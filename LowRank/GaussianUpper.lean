import LowRank.Identifiability
import LowRank.GaussianLaw

noncomputable section
open MvPolynomial MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace LowRank
abbrev Axis (m n r : ℕ) := (Fin m ⊕ Fin n) × Fin r

def gaussianDraw {m n r : ℕ} (c : ℝ) (x : Axis m n r → ℝ) : Input m n :=
  fun i j => c * ∑ k, x (.inl i,k) * x (.inr j,k)

def factorPoly {m n r : ℕ} (c : ℝ) (ij : Entry m n) : MvPolynomial (Axis m n r) ℝ :=
  C c * ∑ k, X (.inl ij.1,k) * X (.inr ij.2,k)

theorem eval_factorPoly {m n r : ℕ} (c : ℝ) (x : Axis m n r → ℝ) (ij : Entry m n) :
    eval x (factorPoly c ij) = gaussianDraw c x ij.1 ij.2 := by
  simp [factorPoly, gaussianDraw]

private theorem subst_eval {m n r : ℕ} (c : ℝ) (p : Poly m n) (x : Axis m n r → ℝ) :
    value p (gaussianDraw c x) = eval x (eval₂ C (factorPoly c) p) := by
  rw [← eval_assoc]
  simp only [Function.comp_def, eval_factorPoly]
  rfl

theorem gaussian_integrable {m n r : ℕ} (c : ℝ) (p : Poly m n) :
    Integrable (fun x : Axis m n r → ℝ => value p (gaussianDraw c x)) (stdProduct _) := by
  simp_rw [subst_eval]
  exact integrable_stdPoly _

def axisSign {m n r : ℕ} (u : Fin m) (k : Axis m n r) (x : ℝ) : ℝ :=
  if k.1 = .inl u then -x else x

private theorem flip_measure {m n r : ℕ} (u : Fin m) :
    MeasurePreserving (fun (x : Axis m n r → ℝ) k => axisSign u k (x k))
      (stdProduct _) (stdProduct _) := by
  apply measurePreserving_pi (fun _ : Axis m n r => gaussianReal 0 1) (fun _ => gaussianReal 0 1) (f := axisSign u)
  intro k
  change MeasurePreserving (fun t => if k.1 = .inl u then -t else t) (gaussianReal 0 1) (gaussianReal 0 1)
  by_cases h : k.1 = .inl u
  · simp only [if_pos h]
    exact ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
  · simp only [if_neg h]
    exact MeasurePreserving.id _

private theorem flip_draw {m n r : ℕ} (c : ℝ) (u : Fin m) (x : Axis m n r → ℝ) :
    gaussianDraw c (fun k => axisSign u k (x k)) = scaleRows (flip u) (gaussianDraw c x) := by
  ext i j
  by_cases h : i = u
  · subst i
    simp [gaussianDraw, axisSign, scaleRows, flip, Finset.sum_neg_distrib]
  · simp [gaussianDraw, axisSign, scaleRows, flip, h]

theorem gaussian_symmetric {m n r : ℕ} (c : ℝ) (u : Fin m) (p : Poly m n) :
    (∫ x : Axis m n r → ℝ, value p (scaleRows (flip u) (gaussianDraw c x)) ∂stdProduct _) =
      ∫ x : Axis m n r → ℝ, value p (gaussianDraw c x) ∂stdProduct _ := by
  let g := fun x : Axis m n r → ℝ => value p (gaussianDraw c x)
  have hg : Continuous g := by
    change Continuous (fun x : Axis m n r → ℝ => value p (gaussianDraw c x))
    simp_rw [subst_eval]
    exact continuous_eval _
  have hp := flip_measure (n := n) (r := r) u
  simp_rw [← flip_draw]
  change (∫ x, g (fun k => axisSign u k (x k)) ∂stdProduct _) = ∫ x, g x ∂stdProduct _
  calc
    _ = ∫ x, g x ∂((stdProduct _).map (fun (x : Axis m n r → ℝ) k => axisSign u k (x k))) :=
      (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]

/-- Through total degree 2r the complete fixed-center rank-r oracle determines
every component of the expected ambient gradient of the polynomial. -/
theorem gaussian_identifiable {m n r : ℕ} (c : ℝ) (p q : Poly m n)
    (hp : p.totalDegree ≤ 2 * r) (hq : q.totalDegree ≤ 2 * r)
    (h : ∀ x : Input m n, x.rank ≤ r → value p x = value q x)
    (ij : Entry m n) :
    (∫ x : Axis m n r → ℝ, value (pderiv ij p) (gaussianDraw c x) ∂stdProduct _) =
      ∫ x : Axis m n r → ℝ, value (pderiv ij q) (gaussianDraw c x) ∂stdProduct _ := by
  have hd := (totalDegree_sub p q).trans (max_le hp hq)
  have hz (x : Input m n) (hx : x.rank ≤ r) : value (p-q) x = 0 := by
    simpa [value] using sub_eq_zero.mpr (h x hx)
  have he := expected_partial_zero (stdProduct (Axis m n r)) (gaussianDraw c)
    (gaussian_symmetric c) (gaussian_integrable c) (p-q) hd hz ij
  simp only [map_sub, value] at he
  change (∫ x : Axis m n r → ℝ, value (pderiv ij p) (gaussianDraw c x) - value (pderiv ij q) (gaussianDraw c x) ∂stdProduct _) = 0 at he
  rw [integral_sub (gaussian_integrable (r := r) c (pderiv ij p)) (gaussian_integrable (r := r) c (pderiv ij q))] at he
  exact sub_eq_zero.mp he
end LowRank
