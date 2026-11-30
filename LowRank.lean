import LowRank.FixedCenter
import LowRank.OffAxis
import Lean.Util.CollectAxioms

/-! Public entry point and a transitive kernel-axiom audit. -/
namespace LowRank

example (W : Input 2 2) (σ : ℝ) (hσ : 0 < σ) :
    IdentifiesAt W 1 2 σ ∧ ¬ IdentifiesAt W 1 3 σ := by
  have h (D : ℕ) := arbitrary_center_gaussian_cutoff W (D := D) (r := 1)
    (by decide) (by decide) (by decide) σ hσ
  constructor
  · simpa using (h 2).mpr (by decide)
  · simpa using (mt (h 3).mp (by decide))

end LowRank

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``LowRank.arbitrary_center_gaussian_cutoff,
      ``LowRank.Obstruction.exists_gaussian_obstruction,
      ``LowRank.hasDerivAt_smoothed, ``LowRank.normalized_witness_magnitude,
      ``LowRank.normalized_witness_gradient] do
    let used ← collectAxioms decl
    for ax in used do
      unless allowed.contains ax do
        throwError "Unapproved axiom {ax} in {decl}"
    logInfo m!"{decl} passed the axiom audit: {used}"
