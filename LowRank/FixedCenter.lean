import LowRank.Cutoff

noncomputable section
open MeasureTheory MvPolynomial Finset

namespace LowRank
variable {m n : ℕ}

/-- Translation by a fixed matrix acts on the polynomial variables. -/
def translate (W : Input m n) : Poly m n →+* Poly m n :=
  eval₂Hom C (fun k => C (W k.1 k.2) + X k)

theorem value_translate (W : Input m n) (p : Poly m n) (x : Input m n) :
    value (translate W p) x = value p (W+x) := by
  unfold value translate
  change eval _ (eval₂ C _ p) = _
  rw [← eval_assoc]
  simp [Function.comp_def, Matrix.add_apply]

theorem degree_translate_le (W : Input m n) (p : Poly m n) :
    (translate W p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  change (eval₂ C _ (monomial d (coeff d p))).totalDegree ≤ _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod ..).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun k => d k) (fun k _ => ?_)) ?_
  · refine (totalDegree_pow _ _).trans ?_
    have h : (C (W k.1 k.2) + X k : Poly m n).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (d k) h
  · simpa only [Finsupp.sum_fintype d (fun _ a => a) (fun _ => rfl)] using le_totalDegree hd

private theorem translate_cancel (W : Input m n) (p : Poly m n) :
    translate W (translate (-W) p) = p := by
  apply MvPolynomial.funext
  intro f
  change value _ (fun i j => f (i,j)) = value _ (fun i j => f (i,j))
  simp [value_translate]

/-- A query at W+Z limits the rank of the total displacement Z. Every loss
and every smoothing evaluation uses the same W. -/
def IdentifiesAt (W : Input m n) (r D : ℕ) (c : ℝ) : Prop :=
  ∀ (p q : Poly m n), p.totalDegree ≤ D → q.totalDegree ≤ D →
    (∀ x : Input m n, x.rank ≤ r → value p (W+x) = value q (W+x)) →
    ∀ ij, smoothedPartial (r := r) c (translate W p) ij =
      smoothedPartial (r := r) c (translate W q) ij

theorem identifiesAt_iff_origin (W : Input m n) (r D : ℕ) (c : ℝ) :
    IdentifiesAt W r D c ↔ Identifies m n r D c := by
  constructor
  · intro h p q hp hq he ij
    have e := h (translate (-W) p) (translate (-W) q) ((degree_translate_le _ _).trans hp)
      ((degree_translate_le _ _).trans hq) (fun x hx => by simpa [value_translate] using he x hx) ij
    simpa [translate_cancel] using e
  · intro h p q hp hq he
    apply h (translate W p) (translate W q) ((degree_translate_le _ _).trans hp)
      ((degree_translate_le _ _).trans hq)
    simp only [value_translate]
    exact he

/-- The exact degree boundary at any fixed center, for the requested Gaussian
ABᵀ/√r law and positive finite smoothing radius. -/
theorem arbitrary_center_gaussian_cutoff (W : Input m n) {r D : ℕ} (hr : 0 < r)
    (hm : r < m) (hn : r < n) (σ : ℝ) (hσ : 0 < σ) :
    IdentifiesAt W r D (σ / Real.sqrt r) ↔ D ≤ 2*r :=
  (identifiesAt_iff_origin ..).trans (fixedCenter_gaussian_cutoff hr hm hn σ hσ)

end LowRank
