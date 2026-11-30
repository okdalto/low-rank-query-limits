import LowRank.Normalization

/-!
# Off-axis entries of the Gaussian minor–cofactor gradient

Reflect one latent row or column of the Gaussian factors. At an off-axis coordinate the
perturbation changes sign, while the selected determinant and cofactor together keep
their product unchanged. The translated scalar expectation is thus even on that line.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LowRank.Obstruction

private def scaled {m n : Type*} (u : m → ℝ) (v : n → ℝ) (Y : Matrix m n ℝ) :
    Matrix m n ℝ := fun i j => u i * Y i j * v j

private theorem det_scaled {m n : Type*} {s : ℕ} (u : m → ℝ) (v : n → ℝ)
    (Y : Matrix m n ℝ) (row : Fin s → m) (col : Fin s → n) :
    ((scaled u v Y).submatrix row col).det =
      (∏ i, u (row i)) * (∏ j, v (col j)) * (Y.submatrix row col).det := by
  have he : (scaled u v Y).submatrix row col =
      Matrix.diagonal (fun i => u (row i)) * Y.submatrix row col *
        Matrix.diagonal (fun j => v (col j)) := by
    ext i j
    simp [scaled, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  ring

private theorem witness_scaled {m n : Type*} {r : ℕ} (u : m → ℝ) (v : n → ℝ)
    (hu : ∀ i, u i * u i = 1) (hv : ∀ j, v j * v j = 1)
    (Y : Matrix m n ℝ) (row : Fin (r+1) → m) (col : Fin (r+1) → n) :
    witness ((scaled u v Y).submatrix row col) =
      (u (row 0) * v (col 0)) * witness (Y.submatrix row col) := by
  let a := ∏ i : Fin r, u (row i.succ)
  let b := ∏ j : Fin r, v (col j.succ)
  have ha : a * a = 1 := by
    unfold a
    rw [← Finset.prod_mul_distrib]
    simp [hu]
  have hb : b * b = 1 := by
    unfold b
    rw [← Finset.prod_mul_distrib]
    simp [hv]
  have hco : cofactor ((scaled u v Y).submatrix row col) =
      a * b * cofactor (Y.submatrix row col) :=
    det_scaled u v Y (fun i : Fin r => row i.succ) (fun j : Fin r => col j.succ)
  rw [witness, hco, det_scaled, Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => v (col j))]
  change (u (row 0) * a * (v (col 0) * b) * _) * (a * b * _) = _
  calc
    _ = ((u (row 0) * v (col 0)) * witness (Y.submatrix row col)) * (a*a) * (b*b) := by
      unfold witness
      ring
    _ = _ := by rw [ha, hb, mul_one, mul_one]

private def signAt {α : Type*} [DecidableEq α] (a b : α) : ℝ :=
  if b = a then -1 else 1

private theorem signAt_sq {α : Type*} [DecidableEq α] (a b : α) :
    signAt a b * signAt a b = 1 := by
  by_cases h : b = a <;> simp [signAt, h]

private def flipLatent {m n r : ℕ} (a : Fin m ⊕ Fin n) (x : Axis m n r → ℝ) :
    Axis m n r → ℝ := fun k => signAt a k.1 * x k

private theorem flip_preserves {m n r : ℕ} (a : Fin m ⊕ Fin n) :
    MeasurePreserving (flipLatent (r := r) a) (stdProduct _) (stdProduct _) := by
  apply measurePreserving_pi (fun _ : Axis m n r => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1) (f := fun k t => signAt a k.1 * t)
  intro k
  by_cases h : k.1 = a
  · simpa [signAt, h] using
      (show MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) from
        ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩)
  · simpa [signAt, h] using (MeasurePreserving.id (gaussianReal 0 1))

private theorem draw_flip {m n r : ℕ} (a : Fin m ⊕ Fin n) (c : ℝ)
    (x : Axis m n r → ℝ) :
    gaussianDraw c (flipLatent a x) = scaled (fun i => signAt a (.inl i))
      (fun j => signAt a (.inr j)) (gaussianDraw c x) := by
  ext i j
  change c * (∑ k, (signAt a (.inl i) * x (.inl i,k)) *
      (signAt a (.inr j) * x (.inr j,k))) =
    signAt a (.inl i) * (c * ∑ k, x (.inl i,k) * x (.inr j,k)) * signAt a (.inr j)
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem shift_scaled {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (ij : Entry m n) (Y : Input m n) (t : ℝ) :
    scaled u v (entryShift ij t Y) = entryShift ij (u ij.1 * v ij.2 * t) (scaled u v Y) := by
  ext i j
  by_cases h : (i,j) = ij
  · subst ij
    simp [scaled, entryShift]
    ring
  · simp [scaled, entryShift, h]

private theorem derivative_zero_of_even {f : ℝ → ℝ} {g : ℝ} (h : HasDerivAt f g 0)
    (he : ∀ t, f (-t) = f t) : g = 0 := by
  have hg : HasDerivAt (fun t : ℝ => f (-t)) (-g) 0 := by
    simpa [Function.comp_def] using
      h.comp_of_eq (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg (by simp)
  rw [show (fun t : ℝ => f (-t)) = f from funext he] at hg
  linarith [h.unique hg]

/-- All coordinates other than the designated entry have zero expected partial derivative. -/
theorem gaussian_witness_partial_off_axis {m n r : ℕ}
    (row : Fin (r+1) ↪ Fin m) (col : Fin (r+1) ↪ Fin n) (c : ℝ)
    (ij : Entry m n) (hne : ij ≠ (row 0, col 0)) :
    (∫ x : Axis m n r → ℝ, value (MvPolynomial.pderiv ij (witnessPolynomial row col))
      (gaussianDraw c x) ∂stdProduct _) = 0 := by
  obtain ⟨a, hanchor, hij⟩ : ∃ a : Fin m ⊕ Fin n,
      signAt a (.inl (row 0)) * signAt a (.inr (col 0)) = 1 ∧
      signAt a (.inl ij.1) * signAt a (.inr ij.2) = -1 := by
    by_cases hr : ij.1 = row 0
    · have hcol : ij.2 ≠ col 0 := fun hh => hne (Prod.ext hr hh)
      exact ⟨.inr ij.2, by simp [signAt, Ne.symm hcol], by simp [signAt]⟩
    · exact ⟨.inl ij.1, by simp [signAt, Ne.symm hr], by simp [signAt]⟩
  let p := witnessPolynomial row col
  let g := fun (t : ℝ) (x : Axis m n r → ℝ) => value p (entryShift ij t (gaussianDraw c x))
  have hg (t : ℝ) : Continuous (g t) := by
    apply p.continuous_eval.comp
    apply continuous_pi
    intro k
    change Continuous fun x : Axis m n r → ℝ =>
      c * (∑ l, x (.inl k.1,l) * x (.inr k.2,l)) + (if (k.1,k.2) = ij then t else 0)
    fun_prop
  have hf (t : ℝ) (x : Axis m n r → ℝ) : g (-t) (flipLatent a x) = g t x := by
    dsimp only [g]
    rw [draw_flip]
    have hs := shift_scaled (fun i => signAt a (.inl i)) (fun j => signAt a (.inr j))
      ij (gaussianDraw c x) t
    simp only [hij, neg_one_mul] at hs
    rw [← hs]
    change MvPolynomial.eval _ (witnessPolynomial row col) = MvPolynomial.eval _ _
    rw [eval_witnessPolynomial, eval_witnessPolynomial,
      witness_scaled _ _ (fun i => signAt_sq a (.inl i)) (fun j => signAt_sq a (.inr j)),
      hanchor, one_mul]
  apply derivative_zero_of_even (hasDerivAt_smoothed _ _ (gaussian_integrable c) p ij)
  intro t
  change (∫ x, g (-t) x ∂stdProduct _) = ∫ x, g t x ∂stdProduct _
  have hm := flip_preserves (r := r) a
  calc
    _ = ∫ x, g (-t) x ∂((stdProduct _).map (flipLatent (r := r) a)) := by rw [hm.map_eq]
    _ = ∫ x, g (-t) (flipLatent a x) ∂stdProduct _ :=
      integral_map hm.measurable.aemeasurable (hg (-t)).aestronglyMeasurable
    _ = _ := by simp_rw [hf]

end LowRank.Obstruction

namespace LowRank

/-- The complete ambient gradient matrix of the explicit witness at the fixed zero center
under normalized Gaussian-product smoothing. -/
theorem normalized_witness_gradient {m n r : ℕ} (row : Fin (r+1) ↪ Fin m)
    (col : Fin (r+1) ↪ Fin n) (σ : ℝ) :
    Matrix.of (fun i j => smoothedPartial (r := r) (σ / Real.sqrt r)
        (Obstruction.witnessPolynomial row col) (i,j)) =
      Matrix.single (row 0) (col 0) (σ^(2*r) * (r.factorial : ℝ)^2 / (r : ℝ)^r) := by
  ext i j
  change smoothedPartial (r := r) (σ / Real.sqrt r) (Obstruction.witnessPolynomial row col)
    (i,j) = if row 0 = i ∧ col 0 = j then _ else 0
  by_cases h : (i,j) = (row 0,col 0)
  · obtain ⟨hi, hj⟩ := Prod.mk.inj h
    subst i
    subst j
    simpa using normalized_witness_magnitude row col σ
  · have hn : ¬(row 0 = i ∧ col 0 = j) := fun hp => h (Prod.ext hp.1.symm hp.2.symm)
    rw [if_neg hn, smoothedPartial_eq]
    exact Obstruction.gaussian_witness_partial_off_axis row col _ _ h

end LowRank
