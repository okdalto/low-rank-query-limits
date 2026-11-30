import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators

namespace LowRank

def stdProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

theorem integrable_stdPoly {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => eval x p) (stdProduct ι) := by
  classical
  conv => arg 1; ext x; rw [p.as_sum, map_sum]
  apply integrable_finset_sum
  intro d _
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Integrable.const_mul
  apply Integrable.fintype_prod (μ := fun _ => gaussianReal 0 1) (f := fun i (x : ℝ) => x ^ d i)
  intro i
  apply (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ d i) _)).mp
  simpa [norm_pow] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) (d i : NNReal)).integrable_norm_pow' (p := d i)

end LowRank
