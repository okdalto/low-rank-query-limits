# What can fixed-center low-rank queries identify about a smoothed gradient?

Research note accompanying the Lean formalization · November 2026

## Observation model

Let W be a fixed real m × n matrix. A query returns the exact scalar f(W + Z) for any matrix Z of rank at most r. We allow every such query. Let A and B have dimensions m × r and n × r, with all entries independent standard real normal variables. Fix σ > 0 and put X = ABᵀ/√r. At this same center the target is the ambient gradient of F(W) = E[f(W + σX)], with the law of X held fixed when W varies. For a polynomial, differentiation under this expectation follows by integrating finitely many coefficients.

Say a class is identifiable if any two losses in it that give identical answers to every allowed query have the same target. This is a question about the information in the entire restriction of f. An affirmative answer supplies no bound on how many evaluations a practical reconstruction needs.

## Sharp polynomial cutoff

**Theorem.** Suppose 1 ≤ r < min(m,n). For the class of all real polynomials of total degree at most D, the smoothed gradient at W is identifiable if and only if D ≤ 2r.

**Through degree 2r.** Translate W to zero. Suppose that f vanishes on the rank cone. Restrict it to a matrix supported on a set of at most r rows. Every such matrix has rank at most r, so this restricted polynomial vanishes identically. Consequently all coefficients of monomials supported on those rows are zero.

Now differentiate a monomial in coordinate (i,j) and take its expectation. The law of X is invariant under changing the sign of each row separately. A nonzero expectation thus requires the original monomial to have odd degree in row i and even degree in each other occupied row. If it occupies s rows, its degree is at least 1 + 2(s−1). For degree at most 2r this implies s ≤ r. Its coefficient was already seen to be zero. Applying the same argument to the difference of two losses proves the positive direction.

**First failure.** Let p be the determinant of an (r+1) × (r+1) corner and c its signed cofactor at entry (1,1). The degree-(2r+1) polynomial f = pc vanishes on every allowed displacement. Nevertheless ∂₁₁f = c² because c is independent of that entry. At σX the r × r cofactor factors into the determinants of two independent square Gaussian matrices times (σ/√r)ʳ. For either square matrix, expanding its determinant over permutations gives expected squared determinant r!: distinct permutation products are orthogonal, and each squared product has mean one. It follows that the (1,1) coordinate of the smoothed gradient is

$$
\frac{\sigma^{2r}(r!)^2}{r^r}.
$$

All other components have zero expectation by row and column sign symmetry. The zero loss and f give exactly the same query responses, including to adaptive choices at this center. Translating the witness yields the result for any W.

## Relation to prior work and scope

Low-rank evolution strategies motivate the query model. *EGGROLL, Unrolled* analyzes the population field of a specified update rule. Here the comparison is between objectives that agree on the whole allowed set, so it applies to any decoder of those observations. The target is the finite-radius smoothed gradient. The clean gradient at W can be identified by infinitesimal coordinate probes, and moving the query center changes the accessible set. [EGGROLL](https://arxiv.org/abs/2511.16652) · [EGGROLL, Unrolled](https://arxiv.org/abs/2609.10980)

The vanishing ideal of the low-rank matrix variety is classical. Closely related criteria in interpolatory cubature ask whether a functional vanishes on polynomials invisible at the prescribed nodes. These facts give another short route to the positive direction. The priority of the specific cutoff in this observation model is open. References to equivalent earlier formulations are welcome. [Bruns and Vetter, Theorem 7.2](https://www.home.uni-osnabrueck.de/wbruns/brunsw/detrings.pdf#page=82) · [Fassino and Riccomagno, Theorem 2](https://repository.iit.edu/islandora/object/islandora%3A1007815/datastream/OBJ/download/The_precision_space_of_interpolatory_cubature_formul__.pdf)

## Formal verification

The repository includes the polynomial and probability arguments over the actual finite product of standard normal laws, the derivative of the expected translated polynomial, the sharp iff statement, and the full gradient of the witness. The default build audits the axiom dependencies of the main declarations. AI assistance was used in the derivation, drafting, and Lean implementation. The checked declarations and reproducible build specify the scope of formal verification. [Build instructions and proof map](README.md)
