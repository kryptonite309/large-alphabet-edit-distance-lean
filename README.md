# The large-alphabet limit for mean edit distance

For independent uniform words of equal length on an alphabet of size $q\ge 2$, let $\alpha_q$ be the limit of their mean unit-cost edit distance divided by the length. Then $q(1-\alpha_q)$ tends to a finite constant $\kappa$ as $q$ grows. The comparison includes $3.360893325\le\kappa\le 57/(50\log(4/3))<3.962708$. Each edit is a single insertion, deletion or substitution at an arbitrary position.

## Comparison

The comparison starts with unrestricted single-symbol edits. It covers the large-alphabet limit after the length limit, the rational interval and its logarithmic refinement.

The length limits are stated for $q\ge 2$. The one-letter case has zero edit distance and does not affect the limit as $q\to\infty$. In Solution.LStates, the proof of Book.init now unfolds the initial state explicitly. The statement is unchanged.

- `Words.BS.explicit_edit_distance`   The large-alphabet limit exists for independent words and unit-cost edits.
- `Words.BS.Lift.explicit_interval`   The same scaled limit lies in the stated half-open interval. Each endpoint is rational.
- `Words.BS.Lift.paper_interval`   The numerical theorem, including the intermediate logarithmic bound and the strict comparison with the upper rational endpoint.

## Local check

Use the pinned Lean toolchain and Lake manifest. Run the following commands in the project root.

    lake exe cache get
    lake build Challenge Solution

The independent statement in [Challenge.lean](Challenge.lean) uses intentional proof holes. The proofs imported by [Solution.lean](Solution.lean) have no such holes. The [Comparator configuration](comparator.json) lists the claims and permitted axioms. A local build alone does not establish that Comparator has accepted a submission.

## Source and attribution

Adapted from [Jiarui Xu, The large-alphabet limit for mean edit distance](https://doi.org/10.5281/zenodo.25617254), [Lean supplement](https://zenodo.org/records/25617254/files/supplement.zip), 25 December 2026, Section 1, Theorems 1.1 and 1.2. The proof sources are organized as public modules under Solution. The original diagnostic entry point is omitted. The additional declaration paper_interval presents the two comparisons from the numerical theorem together, including the intermediate logarithmic upper bound. It uses the same edit operations and limits as the paper.

The original supplements for [the LCS paper](https://doi.org/10.5281/zenodo.25617200) and [the edit distance paper](https://doi.org/10.5281/zenodo.25617254) share Draws.lean and Uniform.lean. Their main proofs are separate.

The source and this adaptation retain [CC BY 4.0](LICENSE). Separately installed dependencies retain their own licenses. The comparison scope, sources, automation and review are recorded in [formalization.yaml](formalization.yaml).
