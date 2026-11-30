import LowRank.Cutoff
import LowRank.DeterminantMoment

noncomputable section
open MeasureTheory
namespace LowRank

/-- The nonzero component for the explicit minor times its (0,0) cofactor. -/
theorem witness_partial_magnitude {m n r : ℕ} (row : Fin (r+1) ↪ Fin m)
    (col : Fin (r+1) ↪ Fin n) (c : ℝ) :
    smoothedPartial (r := r) c (Obstruction.witnessPolynomial row col) (row 0,col 0) =
      c^(2*r) * (r.factorial : ℝ)^2 := by
  rw [smoothedPartial_eq, Obstruction.gaussian_witness_partial]
  simp_rw [Obstruction.cofactor_factorDraw, mul_pow]
  rw [integral_const_mul]
  have he := Moments.gaussian_det_pair_sq ((Fin.succEmb r).trans row) ((Fin.succEmb r).trans col)
  change (c^r)^2 * _ = _
  rw [show (c^r)^2 = c^(2*r) by rw [← pow_mul, Nat.mul_comm]]
  simpa only [mul_pow] using congrArg (fun u => c^(2*r) * u) he

theorem normalized_witness_magnitude {m n r : ℕ} (row : Fin (r+1) ↪ Fin m)
    (col : Fin (r+1) ↪ Fin n) (σ : ℝ) :
    smoothedPartial (r := r) (σ / Real.sqrt r) (Obstruction.witnessPolynomial row col)
      (row 0,col 0) = σ^(2*r) * (r.factorial : ℝ)^2 / (r : ℝ)^r := by
  rw [witness_partial_magnitude, div_pow, pow_mul (Real.sqrt (r : ℝ)), Real.sq_sqrt (by positivity)]
  ring

end LowRank
