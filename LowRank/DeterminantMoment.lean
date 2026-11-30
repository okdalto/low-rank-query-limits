import LowRank.GaussianUpper
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact Gaussian normalization by orthogonality of square-free monomials. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial MeasureTheory ProbabilityTheory
namespace LowRank.Moments

private theorem std_sq : (∫ x : ℝ, x*x ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [integral_id_gaussianReal, pow_two] using h

private def squarefree {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ := ∏ i ∈ s, x i

private theorem squarefree_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    (∫ x, squarefree s x * squarefree t x ∂stdProduct ι) = if s=t then 1 else 0 := by
  let f (i : ι) (v : ℝ) := (if i ∈ s then v else 1) * (if i ∈ t then v else 1)
  have he (x : ι → ℝ) : squarefree s x * squarefree t x = ∏ i, f i (x i) := by
    simp only [f, Finset.prod_mul_distrib, squarefree]
    simp
  simp_rw [he]
  rw [stdProduct, integral_fintype_prod_eq_prod f]
  by_cases h : s = t
  · subst t
    rw [if_pos (show s = s from rfl)]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ s <;> simp [f, hi, std_sq]
  · simp only [if_neg h]
    have hd : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! hc
      exact h (Finset.ext hc)
    obtain ⟨i, hi⟩ := hd
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [f, integral_id_gaussianReal]

private theorem orthogonal_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (hs : Function.Injective s) (a : κ → ℝ) :
    (∫ x, (∑ k, a k * squarefree (s k) x)^2 ∂stdProduct ι) = ∑ k, (a k)^2 := by
  classical
  have hInt (k l : κ) : Integrable (fun x => (a k * a l) * (squarefree (s k) x * squarefree (s l) x)) (stdProduct ι) := by
    have hp := integrable_stdPoly ((C (a k * a l)) * ((∏ i ∈ s k, X i) * (∏ i ∈ s l, X i)) : MvPolynomial ι ℝ)
    simpa [squarefree] using hp
  have hex (x : ι → ℝ) : (∑ k, a k * squarefree (s k) x)^2 =
      ∑ k, ∑ l, (a k * a l) * (squarefree (s k) x * squarefree (s l) x) := by
    simp [pow_two, Finset.sum_mul, Finset.mul_sum, mul_mul_mul_comm]
    exact Finset.sum_comm
  simp_rw [hex]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hInt k l))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finset_sum _ (fun l _ => hInt k l)]
  simp [integral_const_mul, squarefree_pair, hs.eq_iff, mul_ite, pow_two]

variable {m n r : ℕ}
private abbrev Perms (r : ℕ) := Equiv.Perm (Fin r) × Equiv.Perm (Fin r)

private def pattern (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin n) (p : Perms r) :
    Finset (Axis m n r) :=
  (univ.image fun k => (Sum.inl (row (p.1 k)),k)) ∪
    (univ.image fun k => (Sum.inr (col (p.2 k)),k))

private theorem pattern_inj (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin n) :
    Function.Injective (pattern row col) := by
  intro p q he
  apply Prod.ext
  · apply Equiv.ext
    intro k
    apply row.injective
    have hm : (Sum.inl (row (p.1 k)), k) ∈ pattern row col q := he ▸ (by simp [pattern])
    symm
    simpa [pattern] using hm
  · apply Equiv.ext
    intro k
    apply col.injective
    have hm : (Sum.inr (col (p.2 k)), k) ∈ pattern row col q := he ▸ (by simp [pattern])
    symm
    simpa [pattern] using hm

private theorem squarefree_pattern (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin n)
    (p : Perms r) (x : Axis m n r → ℝ) :
    squarefree (pattern row col p) x =
      (∏ k, x (.inl (row (p.1 k)), k)) * ∏ k, x (.inr (col (p.2 k)),k) := by
  unfold squarefree pattern
  rw [Finset.prod_union (by simp [Finset.disjoint_left])]
  rw [Finset.prod_image (by intro a _ b _ eq; exact congrArg Prod.snd eq),
      Finset.prod_image (by intro a _ b _ eq; exact congrArg Prod.snd eq)]

private def signR (p : Equiv.Perm (Fin r)) : ℝ := ((Equiv.Perm.sign p : ℤ) : ℝ)

private theorem sign_sq (p : Equiv.Perm (Fin r)) : signR p ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [signR, h]

/-- A product of two independent square Gaussian determinants has squared mean
in the sense E[(det A · det B)^2] = (r!)^2. The selected factor rows can be
any embeddings, and all unused ambient factor coordinates are integrated out. -/
theorem gaussian_det_pair_sq (row : Fin r ↪ Fin m) (col : Fin r ↪ Fin n) :
    (∫ x : Axis m n r → ℝ,
      ((Matrix.of (fun i k => x (.inl (row i),k))).det *
       (Matrix.of (fun j k => x (.inr (col j),k))).det)^2 ∂stdProduct _) =
      (r.factorial : ℝ)^2 := by
  classical
  let w := fun p : Perms r => signR p.1 * signR p.2
  have hex (x : Axis m n r → ℝ) :
      (Matrix.of (fun i k => x (.inl (row i),k))).det *
      (Matrix.of (fun j k => x (.inr (col j),k))).det =
      ∑ p, w p * squarefree (pattern row col p) x := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.det_apply', w, signR, squarefree_pattern, Finset.sum_mul,
      Finset.mul_sum, mul_mul_mul_comm]
    exact Finset.sum_comm
  simp_rw [hex]
  rw [orthogonal_sum _ (pattern_inj row col)]
  simp only [w, mul_pow, sign_sq, one_mul]
  simp [Perms, Fintype.card_prod, Fintype.card_perm, pow_two]
end LowRank.Moments
