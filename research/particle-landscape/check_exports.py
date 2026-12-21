"""Check source declaration names through the public ParticleExtensions import."""

from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[2]
DECL = re.compile(
    r"^(?:@\[.*?\] )?(?:(?:noncomputable|protected) )?"
    r"(?:theorem|def|lemma|abbrev|structure|inductive) ([^ :(\[{]+)"
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def public_names():
    """Follow the namespace and column-zero declarations in the extension sources."""
    libs = tomllib.loads((ROOT / "lakefile.toml").read_text())["lean_lib"]
    library = next(lib for lib in libs if lib["name"] == "ParticleExtensions")
    for module in library["roots"]:
        namespaces = []
        for line in (ROOT / f"{module}.lean").read_text().splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif namespaces and line == f"end {namespaces[-1]}":
                namespaces.pop()
            elif match := DECL.match(line):
                yield ".".join([*namespaces, match[1]])


def main():
    names = list(public_names())
    required = {f"ParticleReview.{name}" for name in (
        "scaleBalls", "scaleDiameter", "scaleNormal_square", "scaleAccepted_nonneg",
        "scaleMinorizes", "scaleRejects", "scaleRejects_large", "scaleStep_lower", "scalePower_lower",
        "scaleProduct_contraction", "scaleSchedule_measurable", "scaleResponse_ordered",
        "fluidLiveMean_scaleResponse", "scaleResponse_eq_first", "scaleClock_covariance",
        "scaleClock_equation", "scaleClock_excess", "scaleBounds_exists", "scaledGaussian_lower",
        "scaledGaussian_growth", "scaledGaussian_large", "scaledGaussian_eventually", "scaledGaussian_ideal",
        "AdaptiveRule.condDistrib_birth", "AdaptiveRule.condExp_birth_history", "gaussianIncrement_law",
        "survivorFit_bounds", "continuous_oracleFit", "oracleFit_posDef", "clippedMatrix_horizon",
        "clippedBirth_law", "clippedBirth_predict", "oracleBirth_law", "oracleClock_equation",
        "clippedRule_eq_oracle", "gaussianRule_equal_clip_select", "adaptiveDifference_quadratic",
        "clippedBirth_fluid_error",
        "rareRemainder_bound", "rareClock_comparison", "rareResponse_limit", "rareVariance_limit",
        "rareCoefficient_integrable", "rareCoefficient_mem_Ioo", "rareThreshold_limit",
        "rareClock_population", "rareHit_population", "rareSurvival_population",
        "rareClock_iterated", "rareHit_iterated", "rareSurvival_iterated",
        "holdingCoefficient_copy", "holdingCoefficient_priorRedraw",
        "mirrorDensity_integral", "mirrorTotal_log_two", "mirrorJump_integral",
        "mirrorRightTotal_log_two", "mirrorRight_derivative_gap",
        "splitTimeGenealogy", "splitTimeGenealogy_integral", "splitProfile_uniform",
        "splitProfileLimit_survival", "splitPairs_zero_rowL2", "splitPairs_no_pair", "differentCov_fixed", "differentCov_hit",
        "differentCov_gaussian", "shellCorrection_rank", "familyMeanSubstitution_rate",
        "g3FounderConcentration_rate", "SeedAudit.mixture_ever_cross", "occupancy_empty_bound",
        "jointCLT", "familyGramLLN", "clockFitConsistency", "genealogicalCovariance",
        "genealogicalInference", "fittedThresholdCov_matrix", "fittedThresholdPivot_standardNormal",
        "fittedThresholdCov_fromLog", "likelihoodCovFit_matrix",
        "jointGenealogicalCovariance", "markedGenealogicalCovariance", "g3Covariance_matrix",
        "jointGenealogicalInference", "g3ReportCov_fromLog", "g3ReportCov_matrix", "g3StoppedCov_matrix",
        "g3ReportedEvidenceVariance_ratio", "g3ReportedEvidence_standardNormal",
        "g3ReportedPosteriorCov_norm_consistent", "g3ReportedPosterior_nonconstant_standardNormal",
    )}
    if not required.issubset(names) or len(set(names)) != len(names):
        raise SystemExit("Invalid source inventory")
    source = "import ParticleExtensions\n" + "".join(f"#print axioms {n}\n" for n in names)
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
        input=source, stdout=subprocess.PIPE,
    )
    if result.returncode:
        raise SystemExit(result.stdout)
    checked = set()
    for name, axioms in re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        result.stdout,
    ):
        extra = {ax.strip() for ax in axioms.split(",") if ax.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms in {name} {extra}")
        checked.add(name)
    if checked != set(names):
        raise SystemExit(f"Unmatched declarations {checked ^ set(names)}")
    print(f"Checked {len(checked)} public declarations through ParticleExtensions.")


if __name__ == "__main__":
    main()
