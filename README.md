# What can low-rank loss queries identify?

For a real polynomial loss of degree at most D, knowledge of every value at W+Z with rank(Z) ≤ r determines the ambient coordinate derivatives of the Gaussian-product smoothed loss **if and only if D ≤ 2r**. This holds for any fixed real m × n center W, 1 ≤ r < min(m,n), and σ > 0. Both factors have r columns. All entries of the two factors are mutually independent standard real normals.

The declaration `LowRank.arbitrary_center_gaussian_cutoff` uses the two-loss definition of identifiability. If any two losses agree at every allowed query, they must produce identical derivatives in every entry. Above the cutoff an explicit polynomial agrees everywhere with zero and has a nonzero smoothed derivative. There is no bound on the number of evaluations or on the conditioning of a numerical interpolation scheme in this statement.

## The rank-one example

Take a 2 × 2 matrix Z. Both the zero loss and the cubic loss f(Z) = det(Z) Z₂₂ return zero at every rank-one matrix. Yet the derivative of f in entry (1,1) equals Z₂₂². Under a perturbation Z = σabᵀ with independent standard Gaussian vectors, its expectation is σ². Knowing every allowed loss value therefore leaves this component undetermined.

The [research note](NOTE.md) gives the general argument, assumptions, and related work. The [Lean theorem](LowRank/FixedCenter.lean) covers arbitrary fixed centers and real rectangular matrices.

## Reproduce

With Elan installed, run these commands from the repository root. The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake build
```

The default target builds the proofs, checks the worked 2 × 2 rank-one case, and checks the transitive axiom dependencies of the main declarations. It fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, including an admitted proof. The recorded output is in [VERIFICATION.txt](VERIFICATION.txt).

## Proof map

| Result | Lean source |
| --- | --- |
| Restrict an invisible polynomial to its active rows. Row reflection kills each surviving odd moment. The even terms through degree 2r touch at most r rows before differentiation. | [Identifiability](LowRank/Identifiability.lean) |
| Each polynomial is integrable for the finite product of standard normal measures. Reflecting one row of the left factor preserves this distribution. The complete pairwise positive result follows. | [Gaussian law](LowRank/GaussianLaw.lean) and [Gaussian upper bound](LowRank/GaussianUpper.lean) |
| The actual derivative of the expected loss under translation in one ambient coordinate equals the expected formal partial. The argument integrates finitely many polynomial coefficients. | [Smoothed derivative](LowRank/SmoothedDerivative.lean) |
| An (r+1)-minor times its signed cofactor vanishes on the rank cone. Its degree is exactly 2r+1, and the Gaussian expectation of its chosen partial is strictly positive. | [Obstruction](LowRank/Obstruction.lean) |
| The two directions give the exact threshold at zero. Translation preserves the bounded-degree loss class and proves the result at any fixed W. | [Cutoff](LowRank/Cutoff.lean) and [arbitrary center](LowRank/FixedCenter.lean) |
| Two distinct square-free Gaussian monomials are orthogonal. The determinant expansions give E[(det A · det B)²] = (r!)² for square, independent r × r factor minors. The witness derivative in the distinguished coordinate is σ^(2r)(r!)²/r^r. | [Determinant moments](LowRank/DeterminantMoment.lean) and [normalization](LowRank/Normalization.lean) |

[Off-axis symmetry](LowRank/OffAxis.lean) proves that every other component of this witness gradient is zero.

The statements concern exact polynomial loss observations at one fixed center and a finite-radius target. Priority in the literature, training efficiency, rates under noisy observations and moving-center algorithms require separate evidence.
