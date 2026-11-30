import LowRank.Identifiability
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open MvPolynomial MeasureTheory Finset

namespace LowRank
variable {m n : ℕ}

def entryShift (ij : Entry m n) (t : ℝ) (x : Input m n) : Input m n :=
  fun i j => x i j + (if (i,j) = ij then t else 0)

private def line (ij : Entry m n) : Poly m n →+* Polynomial (Poly m n) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun k => Polynomial.C (X k) + if k = ij then Polynomial.X else 0)

private theorem line_coeffs (ij : Entry m n) (p : Poly m n) :
    ((line ij p).coeff 0 = p) ∧ ((line ij p).coeff 1 = pderiv ij p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k ih =>
    have h : line ij (X k) = Polynomial.C (X k) + if k = ij then Polynomial.X else 0 := by
      simp [line]
    rw [map_mul, h]
    by_cases hk : k = ij
    · subst k
      simp [mul_add, ih, Derivation.leibniz, mul_comm, add_comm]
    · simp [hk, ih, Derivation.leibniz, pderiv_X_of_ne hk, mul_comm]

private theorem eval_line (ij : Entry m n) (p : Poly m n) (x : Input m n) (t : ℝ) :
    value p (entryShift ij t x) = (line ij p).eval₂ (eval (fun k => x k.1 k.2)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [value, line]
  | add p q hp hq => simpa only [value, map_add, Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p k ih =>
    rw [map_mul, Polynomial.eval₂_mul, ← ih]
    simp only [value, map_mul, eval_X]
    congr 1
    by_cases hk : k = ij <;> simp [line, hk, entryShift]

/-- The ordinary scalar derivative of the translated expected loss at zero along
one matrix entry. The finite polynomial expansion permits integration term by term. -/
theorem hasDerivAt_smoothed {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (draw : Ω → Input m n)
    (hInt : ∀ p : Poly m n, Integrable (fun x => value p (draw x)) μ)
    (p : Poly m n) (ij : Entry m n) :
    HasDerivAt (fun t : ℝ => ∫ x, value p (entryShift ij t (draw x)) ∂μ)
      (∫ x, value (pderiv ij p) (draw x) ∂μ) 0 := by
  classical
  let P := line ij p
  let a := fun k : ℕ => ∫ x, value (P.coeff k) (draw x) ∂μ
  let Q : Polynomial ℝ := ∑ k ∈ P.support, Polynomial.monomial k (a k)
  have he (t : ℝ) : (∫ x, value p (entryShift ij t (draw x)) ∂μ) = Q.eval t := by
    simp_rw [eval_line, Polynomial.eval₂_eq_sum, Polynomial.sum]
    rw [integral_finset_sum]
    · simp [Q, a, P, value, Polynomial.eval_finset_sum, integral_mul_const]
    · intro k _
      exact (hInt (P.coeff k)).mul_const _
  have h1 : Q.coeff 1 = a 1 := by
    by_cases hk : 1 ∈ P.support
    · simp [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hk]
    · have hz : P.coeff 1 = 0 := by simpa using hk
      simp [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hk, a, hz, value]
  simp_rw [he]
  apply (Q.hasDerivAt 0).congr_deriv
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp [h1, a, P, (line_coeffs ij p).2]

end LowRank
