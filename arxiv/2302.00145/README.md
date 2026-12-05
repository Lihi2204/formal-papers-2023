# Formalization of `arXiv:2302.00145v6`

Lean 4 formalization of **Controllability of discrete-time linear systems on solvable Lie groups**
(`arXiv:2302.00145v6`).

## Source & Attribution

- **Title**: *Controllability of discrete-time linear systems on solvable Lie groups*
- **Author(s)**: Thiago Cavalheiro, Alexandre Santana, João Cossich, Victor Ayala
- **Copyright**: Copyright © 2023 Thiago Cavalheiro, Alexandre Santana, João Cossich, Victor Ayala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.00145 (`arXiv:2302.00145v6`); arXiv math.OC (2023; v6 updated 2024-06-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every sound compiled definition, construction, lemma, proposition, theorem, corollary, remark, and
example of `arXiv:2302.00145v6` is formalized and proved faithfully under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Three
compiled claims in `arXiv:2302.00145v6` are mathematically false as stated under the paper's
hypotheses (`Proposition compactsubgroup`, its immediate `Corollary`, and `Example heisenberg`); for
each, explicit public disproof theorems, standing-hypothesis non-vacuity witnesses, and verified
sharp repairs are proved and recorded in `## Refuted Key Results` and `## Formalization Notes` below.

Version `v6` (`2024-06-09`) revised Section 3.2 by adding explicit derivative hypotheses
$-a h'(0) \neq g'(0)(d - 1)$ and $h'(0) \neq 0$ to `Proposition opennessofR` (`main.tex:956-957`),
replacing the unguarded openness equivalence from `v1`, and updating the final controllability
theorem (`main.tex:986-991`) to assume inner drift $f_0$, $d = 1$, and $a h'(0) \neq 0$. All
sound `v6` results in Sections 3.1, 3.2, and 4—including `Proposition propnilpotent`, `Lemma G+0inreach`
for nilpotent subgroups, `Proposition solvableteorema`, `Theorem teoG^+0`, `Theorem theoremcontrol`,
`Proposition opennessofR`, the Section 3.2 controllability theorem, `Proposition propreachablefrome`,
and `Theorem controlnilpotent` (excluding the refuted `Example heisenberg`, which is disproved and
sharply repaired below)—are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via the verified repairs for `Proposition compactsubgroup`, while
`AffineCounterexample.lean` proves sharpness of `Proposition opennessofR` against accessibility
alone.

## Refuted Key Results

- Proposition 4 (`compactsubgroup`, `main.tex:241-255`, `arXiv:2302.00145v6`): disproved by `Papers.arxiv_2302_00145.proposition_compactsubgroup_false` (witnessed by `Papers.arxiv_2302_00145.torus_catMap_counterexample`); sharp compact repairs proved in `CompactRepairs.lean` and Section 4 proved via global Malcev coordinates in `NilpotentExp.lean` (all downstream claims proved).
- Corollary 5 (`main.tex:259-261`, `arXiv:2302.00145v6`): disproved by `Papers.arxiv_2302_00145.corollary_compact_aut_eigenvalues_false`; sharp centerless repair proved in `Papers.arxiv_2302_00145.corollary_compact_aut_eigenvalues_of_center_eq_bot` (all downstream claims proved).
- Example 35 (`heisenberg`, `main.tex:1087-1108`, `arXiv:2302.00145v6`): disproved by `Papers.arxiv_2302_00145.heisenbergExampleSystem_not_isOpen_reachable` and `Papers.arxiv_2302_00145.heisenbergExampleSystem_not_isControllable` (standing-hypothesis witness `Papers.arxiv_2302_00145.heisenbergExampleSystem_valid`); sharp repaired controllable system proved in `Papers.arxiv_2302_00145.heisenbergRepairedSystem_isControllable` (terminal example; all downstream claims proved).

No downstream results are omitted (zero downstream claims depend irreversibly on refuted
Proposition 4, Corollary 5, or Example 35): Section 4 invokes `Proposition compactsubgroup` only
inside connected, simply connected nilpotent Lie groups where triviality of compact subgroups holds
unconditionally via Malcev coordinates (`isCompact_subgroup_iff_eq_bot_of_nilpotent`), while
Corollary 5 and Example 35 are terminal.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2302_00145/Defs.lean) | `DiscreteControlSystem`, `ControlSeq`, `traj` and cocycle law, reachable/controllable sets, regular reachable sets, `LinearControlSystem`, integer automorphism powers `autPow`, reversed system `reverse`, quotient action `quotient` |
| [`Subgroups.lean`](Papers/arxiv_2302_00145/Subgroups.lean) | `SigmaCompactSpace` for connected Lie groups, `lieAut`, dynamical Lie subgroups `G⁺`, `G⁻`, `G⁰`, `G⁺⁰`, `G⁻⁰`, reversal and invariance properties, `Lemma invdyngroup`, `Lemma lema212`, and Arnold's cat map counterexamples (`torus_catMap_counterexample`, `proposition_compactsubgroup_false`, `corollary_compact_aut_eigenvalues_false`) |
| [`CompactRepairs.lean`](Papers/arxiv_2302_00145/CompactRepairs.lean) | Sharp compact Lie group repairs for `Proposition compactsubgroup` and its `Corollary` (`derivedSeries_one_le_centerSubalgebra_of_compactSpace`, `corollary_compact_aut_eigenvalues_of_center_eq_bot`, `compact_subgroup_derived_le_centerSubalgebra`, `compact_subgroup_le_centerSubgroup_of_center_eq_bot`) |
| [`Reachability.lean`](Papers/arxiv_2302_00145/Reachability.lean) | `Proposition prop52`, `Proposition reachablesetprop` (items 1–6), `Lemma setsinvsys`, `Lemma AginA` (`f₀^(-k)(g) ∈ ℛ(1)` for all `k ∈ ℤ`), `Corollary` (`main.tex:532`), `Corollary corBinv`, Baire-category accessibility (`isOpen_reachable_and_controllable_imp_isAccessible`), and sharp equivalence `isOpen_reachable_and_controllable_iff` |
| [`SolvableQuotient.lean`](Papers/arxiv_2302_00145/SolvableQuotient.lean) | Finite-dimensionality of left-invariant derivations, quotient Lie group structure `exists_quotient_lieGroup_data`, exponential coset inclusion in ideals, global center characterization `centerSubgroup_eq_top_of_centerSubalgebra_eq_top` |
| [`Decomposable.lean`](Papers/arxiv_2302_00145/Decomposable.lean) | `Proposition decomposable`: `G = G⁺⁰ * G⁻` and `G = G⁻⁰ * G⁺` for connected solvable Lie groups |
| [`CenterReachabilityBase.lean`](Papers/arxiv_2302_00145/CenterReachabilityBase.lean) | Unit-circle sequence approximations (`exists_tendsto_circle_pow_one`), norm bounds on unit-circle complexifications, and Lie-ideal commutator containment for center reachability |
| [`CenterReachability.lean`](Papers/arxiv_2302_00145/CenterReachability.lean) | `Lemma G+0inreach` (`center_nilpotent_subgroup_subset_reachable_one`) and `Proposition solvableteorema` (`center_subgroup_subset_reachable_one`): any connected `f₀`-invariant nilpotent or solvable Lie subgroup `H ≤ G⁰` lies in `ℛ(1)` when `ℛ(1)` is open |
| [`Solvable.lean`](Papers/arxiv_2302_00145/Solvable.lean) | `Proposition propnilpotent` (`subgroup_subset_reachable_one_of_exp_derivations` and witness `example_subgroup_subset_reachable_one_of_exp_derivations`), `Theorem teoG^+0` (`centerUnstableSubgroup_subset_reachable_one`), dual `centerStableSubgroup_subset_controllable_one`, and `Theorem theoremcontrol` (`isControllable_of_isOpen_of_eigenvalues_norm_one` and `isControllable_of_isOpen_of_centerSubgroup_eq_top`) |
| [`Affine.lean`](Papers/arxiv_2302_00145/Affine.lean) | `Aff2` ($\mathrm{Aff}(2,\mathbb{R})$) Lie group instance and solvability, `aff2Aut`, `aff2LinearSystem`, explicit `n`-step trajectories, and `Remark` (`main.tex:817-822`) on non-accessibility when `h ≡ 1` |
| [`Accessibility.lean`](Papers/arxiv_2302_00145/Accessibility.lean) | Smooth discrete-time systems `smoothControlSystem` and the Jakubczyk–Sontag accessibility criterion (`jakubczykSontag_forward`, `jakubczykSontag_backward`, `jakubczykSontag_accessible`) with joint non-vacuity witness `example_jakubczykSontag` |
| [`AffineCriteria.lean`](Papers/arxiv_2302_00145/AffineCriteria.lean) | `Proposition accesscriteria`, `Proposition opennessofR` (`aff2_isOpen_reachable_and_controllable_of_deriv`), exact intersection characterization (`aff2_isOpen_reachable_and_controllable_iff`), and Section 3.2 controllability theorems (`aff2_isControllable_of_deriv_of_d_eq_one`, `aff2Aut_isInner_of_d_eq_one`, `aff2_isControllable_of_inner_of_d_eq_one`) with witnesses `example_aff2_controllable` and `example_aff2_controllable_inner` |
| [`AffineCounterexample.lean`](Papers/arxiv_2302_00145/AffineCounterexample.lean) | Duality `aff2_controllable_eq_reverse_reachable`, validation `aff2_openness_counterexample_valid`, and sharpness theorems `aff2_proposition_openness_false` and `aff2_theorem_opennessOfR_false` showing why the derivative conditions of `Proposition opennessofR` cannot be replaced by accessibility alone |
| [`NilpotentExp.lean`](Papers/arxiv_2302_00145/NilpotentExp.lean) | Malcev bases, BCH law, global exponential diffeomorphism `lieExp_homeomorph_of_nilpotent`, closedness and triviality of compact subgroups (`isCompact_subgroup_iff_eq_bot_of_nilpotent`), global center `center_eq_lieExp_center`, and quotients |
| [`NilpotentQuotient.lean`](Papers/arxiv_2302_00145/NilpotentQuotient.lean) | `Lemma relativelycompact` (`isCompact_closure_reachable_one_inter_stableSubgroup`) on `G ⧸ G⁰` with a `G`-invariant Riemannian metric, and nilpotent specialization without normality |
| [`Nilpotent.lean`](Papers/arxiv_2302_00145/Nilpotent.lean) | Induced quotient system `quotientLinear`, `Proposition propreachablefrome` (`reachable_one_eq_univ_iff_centerUnstableSubgroup_eq_top`), and `Theorem controlnilpotent` (`isControllable_iff_isOpen_centerSubgroup_eq_top_of_nilpotent`) |
| [`Examples.lean`](Papers/arxiv_2302_00145/Examples.lean) | `Example Example2` (`euclideanLinearSystem`, trajectory formula, reversed system), 3-dimensional Heisenberg Lie group `Heisenberg3` (`TauCeti.HeisenbergGroup ℝ`) with 2-step nilpotency, `heisenbergExampleSystem` (`main.tex:1087-1108`) with standing-hypothesis witness `heisenbergExampleSystem_valid`, Lyapunov refutations `heisenbergExampleSystem_not_isOpen_reachable` and `heisenbergExampleSystem_not_isControllable`, and sharp repair `heisenbergRepairedSystem_isControllable` |

## Upstream Reusable Mathematical Foundations

The formalization reuses `Mathlib`, `TauCeti`, and the following paper-independent `PaperLib`
modules:

- `PaperLib.Algebra.Lie.DynamicalDecomposition`: complexified generalized eigenspace
  decomposition `𝔤 = 𝔤⁺ ⊕ 𝔤⁰ ⊕ 𝔤⁻`, nilpotency of `𝔤⁺` and `𝔤⁻`, ideal inclusions, reversal
  symmetries, and naturality under surjective Lie homomorphisms.
- `PaperLib.Algebra.Lie.DynamicalLayers`: derived-series dynamical layer decompositions and
  complexified Jordan-block estimates used in center reachability.
- `PaperLib.Dynamics.NilfactorGowers.MalcevCoords`: Malcev coordinates and nilpotent Lie group
  exponential machinery.

## Formalization Notes

Each item below records a mathematical discrepancy identified during formalization of
`arXiv:2302.00145v6` (`main.tex`), backed by a compiling
counterexample on genuine Lie-group carriers satisfying all standing hypotheses of the paper,
together with verified sharp repairs.

### 1. Compact invariant Lie subgroups and eigenvalues of compact Lie group automorphisms
**Compiled locations**: `Proposition compactsubgroup` (`main.tex:241–255`) and the immediately
following `Corollary` (`main.tex:259–261`), in `arXiv:2302.00145v6`.

- **Stated claims**: `Proposition compactsubgroup` (`main.tex:241–243`) claims that every compact,
  connected, and $\phi$-invariant Lie subgroup $H$ of a connected Lie group $G$ satisfies
  $H \subset G^0$. The immediate `Corollary` (`main.tex:259–261`) claims that for any automorphism
  $\phi$ of a compact Lie group $G$, all eigenvalues of $d\phi_e$ have absolute value equal to $1$.
- **Mathematical discrepancy**: In the proof (`main.tex:248–252`), from $(\exp X)^k = e$ and
  $\phi((\exp X)^k) = \exp((d\phi_e)^k X) = e$, the text infers that $(d\phi_e)^k X = 0$ and
  hence $X = 0$, treating $\exp$ on a compact abelian group as globally injective rather than a
  covering homomorphism. On a compact torus, hyperbolic automorphisms preserve the entire group
  while having eigenvalues off the unit circle.
- **Compiling counterexample** ([`Subgroups.lean`](Papers/arxiv_2302_00145/Subgroups.lean)):
  `torusCatMap` on `Circle × Circle` ($\mathbb{T}^2$, Arnold's cat map $(z_1, z_2) \mapsto
  (z_1^2 z_2, z_1 z_2)$) is a continuous Lie-group automorphism of a compact connected abelian
  Lie group (`Papers.arxiv_2302_00145.torus_catMap_counterexample`) whose differential has
  eigenvalue $(3 + \sqrt{5})/2 > 1$ and whose center subgroup is trivial ($G^0 = \{e\}$), giving
  $\mathbb{T}^2 \not\subseteq G^0$ (`Papers.arxiv_2302_00145.proposition_compactsubgroup_false`)
  and refuting the modulus-$1$ eigenvalue claim
  (`Papers.arxiv_2302_00145.corollary_compact_aut_eigenvalues_false`).
- **Sharp repairs**:
  - In [`CompactRepairs.lean`](Papers/arxiv_2302_00145/CompactRepairs.lean), we prove that for any compact Lie group and
    automorphism $\phi$, the derived ideal satisfies $[\mathfrak{g}, \mathfrak{g}] \subseteq
    \mathfrak{g}^0$ (`Papers.arxiv_2302_00145.derivedSeries_one_le_centerSubalgebra_of_compactSpace`),
    and when $\mathfrak{z}(\mathfrak{g}) = 0$ (e.g. compact semisimple groups), $\mathfrak{g}^0 =
    \mathfrak{g}$ and every eigenvalue of $d\phi_e$ has modulus $1$
    (`Papers.arxiv_2302_00145.corollary_compact_aut_eigenvalues_of_center_eq_bot`), with
    corresponding subgroup theorems `compact_subgroup_derived_le_centerSubalgebra` and
    `compact_subgroup_le_centerSubgroup_of_center_eq_bot`.
  - In Section 4 (`main.tex:1067`), the paper invokes `Proposition compactsubgroup` exclusively
    inside a connected, simply connected nilpotent Lie group to deduce that a compact connected
    subgroup $G^-$ must be trivial. In [`NilpotentExp.lean`](Papers/arxiv_2302_00145/NilpotentExp.lean), we prove
    `Papers.arxiv_2302_00145.isCompact_subgroup_iff_eq_bot_of_nilpotent` directly from the global
    Malcev exponential homeomorphism `lieExp_homeomorph_of_nilpotent`: every compact subgroup of
    a connected, simply connected nilpotent real Lie group is trivial. This keeps
    `Proposition propreachablefrome` and `Theorem controlnilpotent` completely valid
    ([`Nilpotent.lean`](Papers/arxiv_2302_00145/Nilpotent.lean)).

### 2. Polynomial linear control system on the 3-dimensional Heisenberg group
**Compiled location**: `Example heisenberg` (`main.tex:1087–1108`, Example 35), in `arXiv:2302.00145v6`.

- **Stated system and claims**: For any compact connected neighborhood $U$ of $0 \in \mathbb{R}$,
  `Example heisenberg` (`main.tex:1087–1108`) considers the discrete-time linear system on $\mathbb{H}
  \cong \mathbb{R}^3$ with product $(x_1, x_2, x_3)(y_1, y_2, y_3) = (x_1 + y_1 + x_2 y_3,
  x_2 + y_2, x_3 + y_3)$ and transition map (`main.tex:1098–1100`):
  $$f_u(x_1, x_2, x_3) = \left(x_1 + x_2 + \frac{x_2^2}{2} + u x_2 + u x_3 - \frac{u}{2} -
    \frac{u^2}{3},\ x_2 + u,\ x_2 + x_3 - \frac{u}{2}\right).$$
  The text prints a formula for $f_u^{-1}(x_1, x_2, x_3)$ (`main.tex:1106`) with $-2u^2/2$ in the
  first coordinate and $-3u/2$ in the third coordinate, argues (`main.tex:1107`) that $B_\varepsilon(0,0,0) \subset
  f_{\mathrm{int}\,U}(0,0,0) \cap f_{\mathrm{int}\,U}^{-1}(0,0,0)$ makes $\mathcal{R}$ and
  $\mathcal{C}$ open, and concludes (`main.tex:1107`) that the system is controllable.
- **Mathematical discrepancies**:
  1. In `main.tex:1106`, the actual inverse map $f_u^{-1}(x_1, x_2, x_3)$ is
     $\left(x_1 - x_2 - \frac{x_2^2}{2} + u x_2 - u x_3 + \frac{3u}{2} - \frac{2u^2}{3},\ x_2 - u,\
     -x_2 + x_3 + \frac{3u}{2}\right)$
     (`Papers.arxiv_2302_00145.heisenbergExampleSystem_reverse_f_apply`).
  2. In `main.tex:1107`, since $U \subset \mathbb{R}$ is $1$-dimensional, the image curve
     $f_{\mathrm{int}\,U}(0,0,0) \subset \mathbb{R}^3$ cannot contain a $3$-dimensional open ball
     $B_\varepsilon(0,0,0)$.
  3. More fundamentally, the system defined in `main.tex:1098–1100` fails both openness of
     $\mathcal{R}(e)$ and controllability for **every** compact neighborhood $U = [-r, r]$
     ($r > 0$). Indeed, the polynomial invariant
     $$V(x_1, x_2, x_3) := x_1 - x_3 - x_2 x_3 - \frac{x_2^2}{4}$$
     (`heisenbergLyapunov`) satisfies
     $$V(f_u(x_1, x_2, x_3)) = V(x_1, x_2, x_3) - \frac{x_2^2}{2} - \frac{u^2}{12} \le V(x_1, x_2, x_3)$$
     for all $(x_1, x_2, x_3, u) \in \mathbb{R}^4$. Starting from $e = (0, 0, 0)$ where $V(e) = 0$,
     every reachable point satisfies $V(p) \le 0$, so $(\varepsilon, 0, 0) \notin \mathcal{R}(e)$ for
     every $\varepsilon > 0$.
- **Compiling counterexample** ([`Examples.lean`](Papers/arxiv_2302_00145/Examples.lean)):
  `heisenbergExampleSystem r hr` (with $U = [-r, r]$, $r > 0$) satisfies all hypotheses of a
  linear system on `Heisenberg3` with $G^0 = G$ (`heisenbergExampleSystem_centerSubgroup_eq_top`;
  joint standing-hypothesis witness `Papers.arxiv_2302_00145.heisenbergExampleSystem_valid`),
  yet `Papers.arxiv_2302_00145.heisenbergExampleSystem_not_isOpen_reachable` and
  `Papers.arxiv_2302_00145.heisenbergExampleSystem_not_isControllable` prove
  $\neg\,\mathrm{IsOpen}(\mathcal{R}(1))$ and $\neg\,\mathrm{IsControllable}$ for every $r > 0$.
- **Sharp repair** ([`Examples.lean`](Papers/arxiv_2302_00145/Examples.lean)):
  Changing $-u^2/3$ to $+u^2/3$ in the first coordinate defines `heisenbergRepairedMap` and
  `heisenbergRepairedSystem r hr` with the same unipotent drift $f_0$
  (`heisenbergRepairedSystem_centerSubgroup_eq_top`). By the Inverse Function Theorem applied to
  $7$-step return loops around $(0,0,0)$ in both forward and reverse time (with non-vanishing
  $3 \times 3$ Jacobian determinant $\pm \frac{13}{2} c$ at $c = r/4$), both $\mathcal{R}(1)$ and
  $\mathcal{C}(1)$ are open
  (`Papers.arxiv_2302_00145.heisenbergRepairedSystem_isOpen_reachable_and_controllable`), and
  `Theorem controlnilpotent` yields global controllability
  (`Papers.arxiv_2302_00145.heisenbergRepairedSystem_isControllable`) for every $r > 0$.
