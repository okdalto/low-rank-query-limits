import LowRank.Obstruction
import LowRank.SmoothedDerivative
import LowRank.GaussianUpper

noncomputable section
open MeasureTheory MvPolynomial
namespace LowRank

/-- Ordinary derivative of the expected translated loss in one ambient entry. -/
def smoothedPartial {m n r : ℕ} (c : ℝ) (p : Poly m n) (ij : Entry m n) :=
  deriv (fun t : ℝ => ∫ x : Axis m n r → ℝ, value p (entryShift ij t (gaussianDraw c x))
    ∂stdProduct _) 0

theorem smoothedPartial_eq {m n r : ℕ} (c : ℝ) (p : Poly m n) (ij : Entry m n) :
    smoothedPartial (r := r) c p ij =
      ∫ x : Axis m n r → ℝ, value (pderiv ij p) (gaussianDraw c x) ∂stdProduct _ :=
  (hasDerivAt_smoothed _ _ (gaussian_integrable (r := r) c) p ij).deriv

/-- Identifiability means identical exact loss values on the entire fixed rank
cone determine the same ambient coordinate derivatives of the smoothed loss. -/
def Identifies (m n r D : ℕ) (c : ℝ) : Prop :=
  ∀ (p q : Poly m n), p.totalDegree ≤ D → q.totalDegree ≤ D →
    (∀ x : Input m n, x.rank ≤ r → value p x = value q x) →
    ∀ ij, smoothedPartial (r := r) c p ij = smoothedPartial (r := r) c q ij

theorem identifies_iff {m n r D : ℕ} (hm : r < m) (hn : r < n) (c : ℝ) (hc : c ≠ 0) :
    Identifies m n r D c ↔ D ≤ 2 * r := by
  constructor
  · intro hid
    by_contra! h
    obtain ⟨p, hdeg, hcone, ij, hpos⟩ := Obstruction.exists_gaussian_obstruction hm hn c hc
    have he := hid p 0 (by omega) (by simp) (fun x hx => by simpa [value] using hcone x hx) ij
    simp only [smoothedPartial_eq] at he
    exact hpos.ne' (by simpa [value] using he)
  · intro hD p q hp hq he ij
    simpa only [smoothedPartial_eq] using
      gaussian_identifiable (r := r) c p q (hp.trans hD) (hq.trans hD) he ij

/-- The standard normalization for positive radius σ and rank r ≥ 1. The random
entries of both factors have law N(0,1) and are mutually independent. -/
theorem fixedCenter_gaussian_cutoff {m n r D : ℕ} (hr : 0 < r) (hm : r < m)
    (hn : r < n) (σ : ℝ) (hσ : 0 < σ) :
    Identifies m n r D (σ / Real.sqrt (r : ℝ)) ↔ D ≤ 2 * r := by
  apply identifies_iff hm hn
  positivity

end LowRank
