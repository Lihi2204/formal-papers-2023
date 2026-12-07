# The Existence of Ground State Solutions for Nonlinear $p$-Laplacian Equations on Lattice Graphs (`arXiv:2310.08119v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bobo Hua and Wendi Xu, *"The Existence of ground state solutions for nonlinear $p$-Laplacian equations on lattice graphs"* (`arXiv:2310.08119v1`, `arXiv:2310.08119v1`, single compiled source `p-laplacian.tex`).

## Formalization Notes

Target source: Bobo Hua and Wendi Xu, *"The Existence of ground state solutions for nonlinear $p$-Laplacian equations on lattice graphs"*, `arXiv:2310.08119v1` (`arXiv:2310.08119v1`, submitted `2023-10-12`, `p-laplacian.tex`).

None.

## Source & Attribution

- **Title**: *The existence of ground state solutions for nonlinear p-Laplacian equations on lattice graphs*
- **Author(s)**: Bobo Hua, Wendi Xu
- **Copyright**: Copyright © 2023 Bobo Hua, Wendi Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.08119 (`arXiv:2310.08119v1`, `arXiv:2310.08119v1`, submitted `2023-10-12`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, lemma, proposition, corollary, and main theorem (`\label{thm1}`, `theorem_1`) in `p-laplacian.tex` is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no additional axioms, external megatheorems, or conditional hypotheses are used.

All definitions and theorems are built on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- Sequence, normed-space, and Banach-manifold carriers from `Mathlib` and `TauCeti`: `lp`, `WithLp`, `Finsupp`, `Metric.sphere`, `ChartedSpace`, `IsManifold`, `ContMDiff`, `WeakSpace`, `TauCeti.Analysis.Normed.Lp.{Dual,Reflexive}`, and `TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact`.
- Integer lattice graph and discrete $p$-Laplacian from `PaperLib.Combinatorics.Grid.IntLattice` and `PaperLib.Combinatorics.GraphCurvature.BakryEmery`: `SimpleGraph.intLatticeGraph`, `Combinatorics.Grid.intAxisPoint`, and `SimpleGraph.pLaplacian`.
- Nehari manifold and Ekeland variational framework from `PaperLib.Analysis.CalculusOfVariations.Nehari` and `PaperLib.Analysis.Variational.Ekeland`: `TauCeti.nehariManifold`, `TauCeti.nehariInfimum`, `TauCeti.IsPalaisSmaleSeqAt`, `TauCeti.exists_isApproxMin`, and `TauCeti.ekeland_sqrt`.

## Module Structure

1. [`LpSmoothness.lean`](Papers/arxiv_2310_08119/LpSmoothness.lean): signed power `signedRpow`, Gateaux-to-Fréchet $C^1$ criterion, Hölder conjugates and estimates, and $C^1$ smoothness of $\frac{1}{p}\|u\|_{\ell^p}^p$ for $1 < p < \infty$.
2. [`LatticeSpace.lean`](Papers/arxiv_2310_08119/LatticeSpace.lean): lattice graph $\mathbb{Z}^N$, $T$-periodicity, discrete $p$-Laplacian and $p$-Dirichlet functional, weighted energy space `EnergySpace`, norm equivalence $\ell^p(\mathbb{V}) \sim W^{1,p}(\mathbb{V}) \sim E$ (`lem2_1_norm_equiv`), reflexivity (`energySpace_reflexive`), discrete integration by parts (`integration_by_parts`), $\ell^p \hookrightarrow \ell^q$ embeddings, weak/pointwise compactness (`energySpace_weak_subseq`), and $T$-period shift isometries (`shiftEnergy`).
3. [`VariationalFunctional.lean`](Papers/arxiv_2310_08119/VariationalFunctional.lean): hypotheses `(A₁)`–`(A₅)`, $\varepsilon$–$C_\varepsilon$ bound (`lemma_epsilon`), superquadratic antiderivative inequality (`lemma_f_antideriv`), $C^1$ regularity of `energyFunctional` ($\Phi$), shift invariance, weak/pointwise solution predicates (`IsWeakSolution`, `IsPointwiseSolution`), and ground states (`IsGroundState`).
4. [`NehariReduction.lean`](Papers/arxiv_2310_08119/NehariReduction.lean): radial fiber maximization (`existsUnique_isMaxOn_rayEnergy`, `existsUnique_rayScale`, `rayScale`), positive lower and compact upper bounds on ray scales, continuity of the radial Nehari projection `hatNehariProj`, homeomorphism $S \simeq_t \mathcal{N}$ (`nehariHomeo`), and $C^1$ regularity of $\hat{\Psi}$ on $E \setminus \{0\}$.
5. [`SpherePalaisSmale.lean`](Papers/arxiv_2310_08119/SpherePalaisSmale.lean): tangent spaces $T_w S = \ker \phi'(w)$, $C^\infty$ stereographic charts, `ChartedSpace` / `IsManifold` Banach-manifold structure (`sphereChartedSpace`, `isManifold_sphere`) and `ContMDiff` $C^1$ regularity (`contMDiff_spherePsi`) on the unit sphere $S$, coercivity of $\Phi$ on $\mathcal{N}$ (`tendsto_energyFunctional_nehariManifold`), and Palais--Smale and critical-point equivalence between $\Psi$ on $S$ and $\Phi$ on $\mathcal{N}$.
6. [`GroundState.lean`](Papers/arxiv_2310_08119/GroundState.lean): weak-versus-pointwise equivalence (`isWeakSolution_iff_isPointwiseSolution`), sphere barrier and $0 < c$ (`exists_sphere_barrier_energyFunctional`, `nehariInfimum_pos`), Ekeland Palais--Smale sequences on $S$ and $\mathcal{N}$, discrete Fatou and shift compactness (`weak_limit_attains_nehariInfimum`), main theorem `theorem_1`, and the intended-domain witness `groundState_witness_z2_p3` ($\mathbb{Z}^2$, $T = 2$, $p = 3$, non-constant $2$-periodic potential $V(x) = 2 + [x_0 \text{ even}]$, and $f(x, u) = V(x) u^3$).
7. `## Formalization Notes`: `None.` (no compiled source statement discrepancies).
