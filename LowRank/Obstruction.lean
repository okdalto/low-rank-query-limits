import LowRank.GaussianUpper
import LowRank.SmoothedDerivative
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
# The minor–cofactor obstruction to a fixed-center rank oracle

The witness is the determinant of an (r+1)-minor multiplied by its (0,0) cofactor.
The entry line is exactly affine, so its expected derivative follows without
interchanging an integral and a limit.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LowRank.Obstruction

noncomputable section

abbrev Square (r : ℕ) := Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ

/-- Delete row and column zero. Its determinant is the positive-sign (0,0) cofactor. -/
def cofactor {r : ℕ} (Y : Square r) : ℝ :=
  (Y.submatrix Fin.succ Fin.succ).det

def witness {r : ℕ} (Y : Square r) : ℝ := Y.det * cofactor Y

theorem det_zero_of_rank_le {r : ℕ} (Y : Square r) (hy : Y.rank ≤ r) :
    Y.det = 0 := by
  by_contra h
  have hr : Y.rank = r + 1 := by
    simpa only [Fintype.card_fin] using
      Y.rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr h))
  omega

theorem witness_zero_of_rank_le {r : ℕ} (Y : Square r) (hy : Y.rank ≤ r) :
    witness Y = 0 := by
  simp [witness, det_zero_of_rank_le Y hy]

/-- Select a possibly rectangular ambient matrix's minor after factoring through Fin r. -/
theorem witness_zero_on_factors {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n)
    (A : Matrix m (Fin r) ℝ) (B : Matrix (Fin r) n ℝ) :
    witness ((A * B).submatrix row col) = 0 := by
  change witness (A.submatrix row id * B.submatrix id col) = 0
  apply witness_zero_of_rank_le
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Only the (0,0) entry changes, by t. -/
def entryLine {r : ℕ} (Y : Square r) (t : ℝ) : Square r :=
  Y.updateRow 0 (Y 0 + t • (Pi.single 0 1 : Fin (r + 1) → ℝ))

theorem det_entryLine {r : ℕ} (Y : Square r) (t : ℝ) :
    (entryLine Y t).det = Y.det + t * cofactor Y := by
  rw [entryLine, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [cofactor]

theorem cofactor_entryLine {r : ℕ} (Y : Square r) (t : ℝ) :
    cofactor (entryLine Y t) = cofactor Y := by
  unfold cofactor
  apply congrArg Matrix.det
  ext i j
  simp [entryLine, Matrix.submatrix_apply, Fin.succ_ne_zero]

theorem witness_entryLine {r : ℕ} (Y : Square r) (t : ℝ) :
    witness (entryLine Y t) = witness Y + t * (cofactor Y) ^ 2 := by
  rw [witness, det_entryLine, cofactor_entryLine, witness]
  ring

theorem hasDerivAt_witness_entryLine {r : ℕ} (Y : Square r) (t : ℝ) :
    HasDerivAt (fun h => witness (entryLine Y h)) (cofactor Y ^ 2) t := by
  simpa only [witness_entryLine, id_eq, zero_add, one_mul] using
    (hasDerivAt_const t (witness Y)).add ((hasDerivAt_id t).mul_const (cofactor Y ^ 2))

/-- Symbolic determinant with any choice of entry names. The names may repeat. -/
def namedDet {α : Type*} {k : ℕ} (names : Fin k → Fin k → α) : MvPolynomial α ℝ :=
  Matrix.det (n := Fin k) (fun i j => (MvPolynomial.X (names i j) : MvPolynomial α ℝ))

theorem degree_namedDet_le {α : Type*} {k : ℕ} (names : Fin k → Fin k → α) :
    (namedDet names).totalDegree ≤ k := by
  classical
  rw [namedDet, Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  have hp : (∏ i, (MvPolynomial.X (names (e i) i) : MvPolynomial α ℝ)).totalDegree ≤ k := by
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs
  · simpa only [hs, one_smul] using hp
  · simpa only [hs, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg] using hp

theorem eval_namedDet {α : Type*} {k : ℕ} (names : Fin k → Fin k → α) (x : α → ℝ) :
    MvPolynomial.eval x (namedDet names) =
      Matrix.det (n := Fin k) (fun i j => x (names i j)) := by
  rw [namedDet, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

def witnessPolynomial {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) : MvPolynomial (m × n) ℝ :=
  namedDet (fun i j => (row i, col j)) *
    namedDet (fun (i j : Fin r) => (row i.succ, col j.succ))

theorem degree_witnessPolynomial_le {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) :
    (witnessPolynomial row col).totalDegree ≤ 2 * r + 1 := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have h := add_le_add (degree_namedDet_le (fun i j => (row i, col j)))
    (degree_namedDet_le (fun (i j : Fin r) => (row i.succ, col j.succ)))
  simpa only [two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem eval_witnessPolynomial {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) (Y : Matrix m n ℝ) :
    MvPolynomial.eval (fun ij : m × n => Y ij.1 ij.2) (witnessPolynomial row col) =
      witness (Y.submatrix row col) := by
  rw [witnessPolynomial, map_mul, eval_namedDet, eval_namedDet]
  rfl

theorem witness_zero_on_rank_cone {r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) (Y : Matrix m n ℝ)
    (hr : Y.rank ≤ r) : witness (Y.submatrix row col) = 0 := by
  classical
  let Z := Y.submatrix row (Equiv.refl n)
  have h₁ : Z.rank ≤ Y.rank := Matrix.rank_submatrix_le row (Equiv.refl n) Y
  have h₂ := Matrix.rank_submatrix_le col (Equiv.refl (Fin (r + 1))) Z.transpose
  rw [Matrix.rank_transpose] at h₂
  apply witness_zero_of_rank_le
  rw [← Matrix.rank_transpose]
  exact h₂.trans (h₁.trans hr)

theorem submatrix_add_entry {r : ℕ} {m n : Type*} [DecidableEq m] [DecidableEq n]
    (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n) (Y : Matrix m n ℝ) (t : ℝ) :
    (Y + Matrix.single (row 0) (col 0) t).submatrix row col =
      entryLine (Y.submatrix row col) t := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [entryLine, Matrix.submatrix_apply, Matrix.single, Matrix.add_apply, hi, hj, eq_comm]

/-- Independent left and right factor entries live on disjoint coordinates of one finite
standard Gaussian product. The scalar c includes the target radius and normalization. -/
def factorDraw {m n : Type*} {r : ℕ} (c : ℝ) (x : ((m ⊕ n) × Fin r) → ℝ) :
    Matrix m n ℝ :=
  fun i j => c * ∑ k, x (Sum.inl i, k) * x (Sum.inr j, k)

/-- The cofactor factors into determinants of the two selected square Gaussian arrays. -/
theorem cofactor_factorDraw {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) (c : ℝ)
    (x : ((m ⊕ n) × Fin r) → ℝ) :
    cofactor ((factorDraw c x).submatrix row col) =
      c ^ r * ((Matrix.of (fun (i k : Fin r) => x (.inl (row i.succ), k))).det *
        (Matrix.of (fun (j k : Fin r) => x (.inr (col j.succ), k))).det) := by
  let A : Matrix (Fin r) (Fin r) ℝ := fun i k => x (.inl (row i.succ), k)
  let B : Matrix (Fin r) (Fin r) ℝ := fun j k => x (.inr (col j.succ), k)
  change (c • (A * B.transpose)).det = c ^ r * (A.det * B.det)
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]

theorem witness_factorDraw {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) (c : ℝ)
    (x : ((m ⊕ n) × Fin r) → ℝ) : witness ((factorDraw c x).submatrix row col) = 0 := by
  let A : Matrix m (Fin r) ℝ := fun i k => x (.inl i, k)
  let B : Matrix (Fin r) n ℝ := fun k j => x (.inr j, k)
  have h : factorDraw c x = (c • A) * B := by
    rw [Matrix.smul_mul]
    rfl
  rw [h]
  exact witness_zero_on_factors row col _ _

private def factorCofactorPoly {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) (c : ℝ) :
    MvPolynomial ((m ⊕ n) × Fin r) ℝ :=
  Matrix.det (n := Fin r) (fun i j => MvPolynomial.C c *
    ∑ k : Fin r, MvPolynomial.X (Sum.inl (row i.succ), k) *
      MvPolynomial.X (Sum.inr (col j.succ), k))

private theorem eval_factorCofactorPoly {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) → m) (col : Fin (r + 1) → n) (c : ℝ) (x : ((m ⊕ n) × Fin r) → ℝ) :
    MvPolynomial.eval x (factorCofactorPoly row col c) =
      cofactor ((factorDraw c x).submatrix row col) := by
  rw [factorCofactorPoly, RingHom.map_det, cofactor]
  apply congrArg Matrix.det
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, factorDraw]

/-- The nondegenerate scalar Gaussian gives positive measure to every nonempty open set.
The property passes to any finite product. -/
theorem stdProduct_openPos (ι : Type*) [Fintype ι] : (LowRank.stdProduct ι).IsOpenPosMeasure := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).isOpenPosMeasure
  unfold LowRank.stdProduct
  infer_instance

private theorem exists_nonzero_factorCofactor {r : ℕ} {m n : Type*}
    (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n) (c : ℝ) (hc : c ≠ 0) :
    ∃ x : ((m ⊕ n) × Fin r) → ℝ, cofactor ((factorDraw c x).submatrix row col) ≠ 0 := by
  classical
  let x : ((m ⊕ n) × Fin r) → ℝ := fun q =>
    Sum.elim (fun i => if i = row q.2.succ then 1 else 0)
      (fun j => if j = col q.2.succ then 1 else 0) q.1
  refine ⟨x, ?_⟩
  have hx : ((factorDraw c x).submatrix row col).submatrix Fin.succ Fin.succ =
      c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, factorDraw, x, Sum.elim_inl, Sum.elim_inr,
      EmbeddingLike.apply_eq_iff_eq, Fin.succ_inj, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    congr 1
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [cofactor, hx, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hc

theorem gaussian_cofactor_sq_pos {r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n) (c : ℝ) (hc : c ≠ 0) :
    0 < ∫ x : ((m ⊕ n) × Fin r) → ℝ, cofactor ((factorDraw c x).submatrix row col) ^ 2
      ∂LowRank.stdProduct ((m ⊕ n) × Fin r) := by
  letI := stdProduct_openPos ((m ⊕ n) × Fin r)
  let p := factorCofactorPoly row col c
  have heval (x) : MvPolynomial.eval x (p ^ 2) =
      cofactor ((factorDraw c x).submatrix row col) ^ 2 := by
    rw [map_pow, eval_factorCofactorPoly]
  obtain ⟨x₀, h₀⟩ := exists_nonzero_factorCofactor row col c hc
  simp_rw [← heval]
  apply integral_pos_of_integrable_nonneg_nonzero (x := x₀) (p ^ 2).continuous_eval
    (LowRank.integrable_stdPoly (p ^ 2))
  · intro x
    change (0 : ℝ) ≤ MvPolynomial.eval x (p ^ 2)
    rw [heval]
    exact sq_nonneg _
  · rw [heval]
    exact pow_ne_zero _ h₀

/-- An actual derivative of the translated smoothed polynomial at the fixed zero center.
For the normalized model take c = σ / √r. Both factors are genuine independent Gaussian
arrays, and no integrability or support hypothesis is imposed on the user. -/
theorem smoothed_witness_hasDerivAt {r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n)
    (c : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∫ x : ((m ⊕ n) × Fin r) → ℝ,
        MvPolynomial.eval
          (fun ij : m × n => (factorDraw c x + Matrix.single (row 0) (col 0) t) ij.1 ij.2)
          (witnessPolynomial row col) ∂LowRank.stdProduct ((m ⊕ n) × Fin r))
      (∫ x : ((m ⊕ n) × Fin r) → ℝ, cofactor ((factorDraw c x).submatrix row col) ^ 2
        ∂LowRank.stdProduct ((m ⊕ n) × Fin r)) 0 := by
  simp_rw [eval_witnessPolynomial, submatrix_add_entry, witness_entryLine,
    witness_factorDraw, zero_add, integral_const_mul]
  simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const
    (∫ x : ((m ⊕ n) × Fin r) → ℝ, cofactor ((factorDraw c x).submatrix row col) ^ 2
      ∂LowRank.stdProduct ((m ⊕ n) × Fin r))

theorem smoothed_witness_hasDerivAt_pos {r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (row : Fin (r + 1) ↪ m) (col : Fin (r + 1) ↪ n)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ g : ℝ, 0 < g ∧ HasDerivAt
      (fun t : ℝ => ∫ x : ((m ⊕ n) × Fin r) → ℝ,
        MvPolynomial.eval
          (fun ij : m × n => (factorDraw c x + Matrix.single (row 0) (col 0) t) ij.1 ij.2)
          (witnessPolynomial row col) ∂LowRank.stdProduct ((m ⊕ n) × Fin r)) g 0 :=
  ⟨_, gaussian_cofactor_sq_pos row col c hc, smoothed_witness_hasDerivAt row col c⟩

/-- The same partial derivative as in the upper theorem, in its algebraic notation. -/
theorem gaussian_witness_partial {m n r : ℕ} (row : Fin (r + 1) ↪ Fin m)
    (col : Fin (r + 1) ↪ Fin n) (c : ℝ) :
    (∫ x : Axis m n r → ℝ,
      value (MvPolynomial.pderiv (row 0, col 0) (witnessPolynomial row col))
        (gaussianDraw c x) ∂stdProduct _) =
    ∫ x : Axis m n r → ℝ, cofactor ((factorDraw c x).submatrix row col) ^ 2 ∂stdProduct _ := by
  have hshift (Y : Input m n) (t : ℝ) :
      entryShift (row 0, col 0) t Y = Y + Matrix.single (row 0) (col 0) t := by
    ext i j
    simp [entryShift, Matrix.single, Matrix.add_apply, Prod.mk.injEq, eq_comm]
  have h := hasDerivAt_smoothed (stdProduct (Axis m n r)) (gaussianDraw c)
    (gaussian_integrable c) (witnessPolynomial row col) (row 0, col 0)
  simp_rw [hshift] at h
  exact h.unique (smoothed_witness_hasDerivAt row col c)

/-- A witness of exact degree 2r+1 on every rectangle with spare matrix rank.
It is zero on the full rank-r query cone and has a strictly positive component of the
Gaussian-smoothed gradient under the very same draw and partial derivative as the upper bound.
-/
theorem exists_gaussian_obstruction {m n r : ℕ} (hm : r < m) (hn : r < n)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ p : Poly m n, p.totalDegree = 2 * r + 1 ∧
      (∀ Y : Input m n, Y.rank ≤ r → value p Y = 0) ∧
      ∃ ij : Entry m n, 0 < ∫ x : Axis m n r → ℝ,
        value (MvPolynomial.pderiv ij p) (gaussianDraw c x) ∂stdProduct _ := by
  let row := Fin.castLEEmb hm
  let col := Fin.castLEEmb hn
  let p := witnessPolynomial row col
  have hvan (Y : Input m n) (hY : Y.rank ≤ r) : value p Y = 0 := by
    exact (eval_witnessPolynomial row col Y).trans (witness_zero_on_rank_cone row col Y hY)
  have hpos : 0 < ∫ x : Axis m n r → ℝ,
      value (MvPolynomial.pderiv (row 0, col 0) p) (gaussianDraw c x) ∂stdProduct _ := by
    rw [show p = witnessPolynomial row col from rfl, gaussian_witness_partial]
    exact gaussian_cofactor_sq_pos row col c hc
  refine ⟨p, ?_, hvan, (row 0, col 0), hpos⟩
  have hub : p.totalDegree ≤ 2 * r + 1 := degree_witnessPolynomial_le row col
  have hnot : ¬p.totalDegree ≤ 2 * r := by
    intro hle
    have he := gaussian_identifiable (r := r) c p 0 hle (by simp)
      (fun Y hY => by simpa [value] using hvan Y hY) (row 0, col 0)
    have hezero : (∫ x : Axis m n r → ℝ,
        value (MvPolynomial.pderiv (row 0, col 0) p) (gaussianDraw c x) ∂stdProduct _) = 0 := by
      simpa [value] using he
    exact hpos.ne' hezero
  omega

end
end LowRank.Obstruction
