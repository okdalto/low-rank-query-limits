import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A fixed-center rank oracle and a row-sign-symmetric smoothing law. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial MeasureTheory
namespace LowRank
variable {m n : ℕ}
abbrev Entry (m n : ℕ) := Fin m × Fin n
abbrev Input (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Poly (m n : ℕ) := MvPolynomial (Entry m n) ℝ
abbrev Exp (m n : ℕ) := Entry m n →₀ ℕ

def value (p : Poly m n) (x : Input m n) : ℝ := eval (fun ij => x ij.1 ij.2) p

def rowDeg (d : Exp m n) (u : Fin m) : ℕ := ∑ j, d (u,j)
def rows (d : Exp m n) := univ.filter fun u => rowDeg d u ≠ 0
def charWeight (w : Fin m → ℝ) (d : Exp m n) := ∏ u, w u ^ rowDeg d u

def scaleRows (w : Fin m → ℝ) (x : Input m n) : Input m n := fun i j => w i * x i j

def scalePoly (w : Fin m → ℝ) (p : Poly m n) : Poly m n :=
  ∑ d ∈ p.support, monomial d (coeff d p * charWeight w d)

theorem coeff_scalePoly (w : Fin m → ℝ) (p : Poly m n) (d : Exp m n) :
    coeff d (scalePoly w p) = coeff d p * charWeight w d := by
  classical
  simp [scalePoly, coeff_sum, coeff_monomial, mem_support_iff]
  exact Or.inl

private theorem monomial_scaled (w : Fin m → ℝ) (d : Exp m n) (a : ℝ) (x : Input m n) :
    value (monomial d a) (scaleRows w x) =
      value (monomial d (a * charWeight w d)) x := by
  classical
  simp only [value, eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [scaleRows, mul_pow, Finset.prod_mul_distrib, charWeight, rowDeg]
  rw [Fintype.prod_prod_type (fun (ij : Entry m n) => w ij.1 ^ d ij)]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  ring

theorem value_scalePoly (w : Fin m → ℝ) (p : Poly m n) (x : Input m n) :
    value (scalePoly w p) x = value p (scaleRows w x) := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [scalePoly, value, map_sum]
  exact sum_congr rfl fun d _ => (monomial_scaled w d _ x).symm

def mask (s : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ s then 1 else 0

theorem mask_rank (s : Finset (Fin m)) (x : Input m n) :
    (scaleRows (mask s) x).rank ≤ s.card := by
  classical
  let U : Matrix (Fin m) s ℝ := fun i t => if t.val = i then 1 else 0
  let V : Matrix s (Fin n) ℝ := fun t j => x t.val j
  have he : scaleRows (mask s) x = U * V := by
    ext i j
    by_cases hi : i ∈ s
    · let t : s := ⟨i, hi⟩
      change _ = ∑ a : s, U i a * V a j
      rw [Finset.sum_eq_single t]
      · simp [scaleRows, mask, hi, U, V, t]
      · intro a _ ha
        have h : a.val ≠ i := fun eq => ha (Subtype.ext eq)
        simp [U, h]
      · simp
    · have h : ∀ a : s, a.val ≠ i := fun a eq => hi (eq ▸ a.property)
      simp [scaleRows, mask, hi, Matrix.mul_apply, U, h]
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

theorem weight_mask (d : Exp m n) : charWeight (mask (rows d)) d = 1 := by
  apply Finset.prod_eq_one
  intro i _
  by_cases h : rowDeg d i = 0 <;> simp [mask, rows, h]

theorem coeff_zero_on_cone {r : ℕ} (p : Poly m n)
    (hz : ∀ x : Input m n, x.rank ≤ r → value p x = 0)
    (d : Exp m n) (hc : (rows d).card ≤ r) : coeff d p = 0 := by
  have he : scalePoly (mask (rows d)) p = 0 := by
    apply MvPolynomial.funext
    intro x
    change value (scalePoly _ p) (fun i j => x (i,j)) = _
    rw [value_scalePoly, hz _ ((mask_rank ..).trans hc), map_zero]
  simpa [coeff_scalePoly, weight_mask] using congrArg (coeff d) he

private theorem total_eq (d : Exp m n) : d.sum (fun _ e => e) = ∑ i, rowDeg d i := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rfl

def flip (u i : Fin m) : ℝ := if i = u then -1 else 1

private theorem odd_weight (d : Exp m n) (u : Fin m) (h : Odd (rowDeg d u)) :
    charWeight (flip u) d = -1 := by
  unfold charWeight
  rw [Finset.prod_eq_single u]
  · simp [flip, h.neg_one_pow]
  · intro i _ hi
    simp [flip, hi]
  · simp

/-- Deleting the differentiated entry from an even-row monomial costs one degree.
The original monomial then uses at most r rows if its degree is at most 2r. -/
theorem few_rows {r : ℕ} (d : Exp m n) (ij : Entry m n) (hne : d ij ≠ 0)
    (hdeg : d.sum (fun _ e => e) ≤ 2*r)
    (heven : ∀ u, Even (rowDeg (d - Finsupp.single ij 1) u)) :
    (rows d).card ≤ r := by
  classical
  let e := d - Finsupp.single ij 1
  have hsplit : e + Finsupp.single ij 1 = d := Finsupp.sub_add_single_one_cancel hne
  have hrow (u : Fin m) : rowDeg d u = rowDeg e u + (if u = ij.1 then 1 else 0) := by
    obtain ⟨i,j⟩ := ij
    conv_lhs => rw [← hsplit]
    simp only [rowDeg, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    by_cases h : u = i
    · subst u; simp
    · simp [h, Ne.symm h]
  have htotal : (∑ u, rowDeg e u) + 1 ≤ 2*r := by
    rw [total_eq] at hdeg
    simpa [hrow, Finset.sum_add_distrib] using hdeg
  have hcount : 2 * (rows e).card ≤ ∑ u, rowDeg e u := calc
    2 * (rows e).card = ∑ _u ∈ rows e, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ rows e, rowDeg e u := by
      apply Finset.sum_le_sum
      intro u hu
      have hn : rowDeg e u ≠ 0 := (Finset.mem_filter.mp hu).2
      obtain ⟨v,hv⟩ := heven u
      change rowDeg e u = _ at hv
      omega
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsub : rows d ⊆ insert ij.1 (rows e) := by
    intro u hu
    by_cases h : u = ij.1
    · simp [h]
    · have hn := (Finset.mem_filter.mp hu).2
      simp_all [rows]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
  omega

/-- Every polynomial vanishing on the rank cone has zero expected coordinate
derivative through degree 2r for a row-reflection-invariant, moment-finite law. -/
theorem expected_partial_zero {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (draw : Ω → Input m n)
    (hsym : ∀ u (p : Poly m n), (∫ x, value p (scaleRows (flip u) (draw x)) ∂μ) =
      ∫ x, value p (draw x) ∂μ)
    (hInt : ∀ p : Poly m n, Integrable (fun x => value p (draw x)) μ)
    (p : Poly m n) (hd : p.totalDegree ≤ 2*r)
    (hz : ∀ x : Input m n, x.rank ≤ r → value p x = 0) (ij : Entry m n) :
    (∫ x, value (pderiv ij p) (draw x) ∂μ) = 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, value]
  rw [integral_finset_sum]
  rotate_left
  · intro i _; exact hInt (pderiv ij (monomial i (coeff i p)))
  apply Finset.sum_eq_zero
  intro d hdmem
  have hn := MvPolynomial.mem_support_iff.mp hdmem
  by_cases hh : d ij = 0
  · simp [pderiv_monomial, hh]
  let e := d - Finsupp.single ij 1
  by_cases h : ∀ u, Even (rowDeg e u)
  · exact (hn (coeff_zero_on_cone p hz d (few_rows d ij hh ((le_totalDegree hdmem).trans hd) h))).elim
  push_neg at h
  obtain ⟨u, hu⟩ := h
  have hw := odd_weight e u (Nat.not_even_iff_odd.mp hu)
  let a : ℝ := coeff d p * (d ij : ℝ)
  have hf (x : Input m n) : value (monomial e a) (scaleRows (flip u) x) =
      -value (monomial e a) x := by
    rw [monomial_scaled, hw]
    simp [value, eval_monomial]
  have hs := hsym u (monomial e a)
  simp_rw [hf, integral_neg] at hs
  change (∫ x, value (pderiv ij (monomial d (coeff d p))) (draw x) ∂μ) = 0
  rw [pderiv_monomial]
  change (∫ x, value (monomial e a) (draw x) ∂μ) = 0
  linarith

end LowRank
