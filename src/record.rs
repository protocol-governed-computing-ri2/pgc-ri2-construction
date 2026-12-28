//! The determination record construction writes for each proposal (Architecture §10). The record
//! carries exactly the fields `platform::PPCN_EVIDENCE_ATTESTATION_PROVENANCE` defines, in its two classes. Construction
//! fills a `Determination` while it judges, and turns it into one record at the end, so the
//! consequence and the record stay one value.

use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use pgc_ri2_snapshot_format::{canonical, digest, Map, Value};

use crate::fields::is_identity;

pub struct Determination {
    /// The proposal's name, joined by `@` to the baseline it names, if any.
    pub input_ref: String,
    /// The SHA-256 of the proposal's bytes.
    pub subject_ref: String,
    pub claimed: String,
    /// Each policy artifact in force, with its authority.
    pub closure: Vec<(String, String)>,
    /// Each constitution row the closure supplies, as `<constitution>#<requirement>`.
    pub rules: Vec<String>,
    /// Each violation, under the row that names it.
    pub violations: Vec<(String, String)>,
    /// For a closure failure: the prerequisite that was missing, as one word, and why construction found
    /// it missing (EN-8).
    pub missing: Option<(String, String)>,
    started: Instant,
}

impl Default for Determination {
    fn default() -> Self {
        Determination {
            input_ref: String::new(),
            subject_ref: String::new(),
            claimed: String::new(),
            closure: Vec::new(),
            rules: Vec::new(),
            violations: Vec::new(),
            missing: None,
            started: Instant::now(),
        }
    }
}

impl Determination {
    /// Say that the closure lacks `prerequisite`, and why.
    pub fn lacks(&mut self, prerequisite: &str, basis: impl Into<String>) {
        self.missing = Some((prerequisite.split_whitespace().collect::<Vec<_>>().join("_"), basis.into()));
    }

    fn consequence(&self, code: i32) -> &'static str {
        match (code, self.missing.is_some()) {
            (0, _) => "admitted",
            (_, true) => "refused_closure_failure",
            _ => "refused_by_rule",
        }
    }

    /// Build the record. `state` says what the consequence permitted: `sealed:<snapshot>`,
    /// `admitted_unsealed` or `nothing_proceeded`. Every `word` field holds one token.
    pub fn record(&self, code: i32, state: &str) -> Value {
        let s = |x: &str| Value::Str(x.to_string());
        let mut results = Vec::new();
        let mut named: Vec<&String> = self.rules.iter().collect();
        for (inv, _) in &self.violations {
            if !named.contains(&inv) {
                named.push(inv);
            }
        }
        for inv in named {
            let found: Vec<Value> = self.violations.iter().filter(|(i, _)| i == inv).map(|(_, v)| s(v)).collect();
            let result = if found.is_empty() { "holds" } else { "violated" };
            results.push(map(vec![("rule", s(inv)), ("result", s(result)), ("violations", Value::List(found))]));
        }
        let closure = self.closure.iter().map(|(e, a)| map(vec![("element", s(e)), ("authority", s(a))])).collect();
        let mut determinative = vec![
            ("record_type", s("construction")),
            ("consequence", s(self.consequence(code))),
            ("governing_ref", s(&self.claimed)),
            ("subject_ref", s(&self.subject_ref)),
            ("input_ref", s(&self.input_ref)),
            ("closure", Value::List(closure)),
            ("rules_supplied", Value::List(self.rules.iter().map(|r| s(r)).collect())),
            ("results", Value::List(results)),
            ("resulting_state", s(state)),
            ("captured_inputs", Value::List(Vec::new())),
        ];
        if let (Some((prerequisite, basis)), true) = (&self.missing, code != 0) {
            determinative.push(("missing", map(vec![("prerequisite", s(prerequisite)), ("basis", s(basis))])));
        }
        let determinative = map(determinative);
        let observational = map(vec![
            ("occurred_at", s(&now_utc())),
            ("duration", s(&format!("{}ms", self.started.elapsed().as_millis()))),
            ("node", s("local")),
            ("recorder", s("construction")),
            ("environment_readings", Value::List(vec![s(&pgc_ri2_conditions::evaluator())])),
        ]);
        map(vec![("determinative", determinative), ("observational", observational)])
    }

    /// Write the record into `dir`, named by its digest. Write nothing when the proposal claims no
    /// profile, since the record would have nothing to name as `governing_ref`.
    pub fn write(&self, dir: &Path, code: i32, state: &str) -> Result<String, String> {
        if !is_identity(&self.claimed) {
            return Err("the proposal claims no profile, so the record has no governing_ref".into());
        }
        let bytes = canonical(&self.record(code, state)).map_err(|r| r.0)?;
        let id = digest(&bytes);
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        std::fs::write(dir.join(format!("{id}.json")), &bytes).map_err(|e| e.to_string())?;
        Ok(id)
    }
}

/// One violation as a single token: the artifact, the condition and the field path. The report
/// on standard output carries the prose detail.
pub fn violation(artifact: &str, condition: &str, path: &str) -> String {
    let token = |s: &str| s.split_whitespace().collect::<Vec<_>>().join("_");
    format!("{}#{}@{}", token(artifact), token(condition), token(path))
}

fn map(pairs: Vec<(&str, Value)>) -> Value {
    let mut m = Map::default();
    for (k, v) in pairs {
        m.insert(k.to_string(), v);
    }
    Value::Map(m)
}

/// The current time in UTC, as `YYYY-MM-DDTHH:MM:SSZ`. An observational field, so nothing reads it.
fn now_utc() -> String {
    let secs = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs() as i64).unwrap_or(0);
    let (days, rem) = (secs.div_euclid(86_400), secs.rem_euclid(86_400));
    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!("{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z", rem / 3_600, rem % 3_600 / 60, rem % 60)
}
