# Elastic Bounds of the Coupling Tensor of Anisotropic Composite Laminates: A Polar Approach

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2309.17312v3` (`arXiv:2309.17312`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement and proof-step observations encountered while
formalizing P. Vannucci, *"Elastic bounds of the coupling tensor of anisotropic composite
laminates: a polar approach"* (`arXiv:2309.17312v3`).

### 1. Sign of $\delta_A$ (and $\delta_D$) in the Fourth-Degree $M3$ Interaction Term

- **Source location (`arXiv:2309.17312v3`)**: Section 4.2, Eqs. (25)–(31), dual bending condition
  Eq. (32), and Section 5 general summary Eq. (36).
- **Note**: Starting from Eq. (21),
  $$
    T_1\bigl[T_0 + R_0^A \cos 4(\Phi_A + \alpha)\bigr]
      - 2{R_1^A}^2 \cos^2 2\alpha - 6{R_1^B}^2 \cos^2 2(\delta_A + \alpha) > 0 \quad \forall \alpha,
  $$
  using $2\cos^2 2(\delta_A + \alpha) = 1 + \cos 4\delta_A \cos 4\alpha - \sin 4\delta_A \sin 4\alpha$
  gives a $+3{R_1^B}^2 \sin 4\delta_A \sin 4\alpha$ term on the left-hand side, and hence
  $\bigl(T_1 R_0^A \sin 4\Phi_A - 3{R_1^B}^2 \sin 4\delta_A\bigr)\sin 4\alpha$ when moved to the
  right-hand side (Eqs. (25)–(30) print $+3{R_1^B}^2 \sin 4\delta_A$). Squaring and
  combining via $\cos 4\Phi_A \cos 4\delta_A + \sin 4\Phi_A \sin 4\delta_A = \cos 4(\Phi_A - \delta_A)$
  produces $+6 T_1 R_0^A {R_1^B}^2 \cos 4(\Phi_A - \delta_A)$ in Eq. (31) and Eq. (36) (and analogously
  $\cos 4(\Phi_D - \delta_D)$ in Eq. (32)) rather than the printed
  $+6 T_1 R_0^A {R_1^B}^2 \cos 4(\Phi_A + \delta_A)$.
  Whenever $\sin 4\Phi_A = 0$ or $\sin 4\delta_A = 0$, both expressions coincide
  (`Papers.arxiv_2309_17312.exactCondM3_4_eq_paperCondM3_4_of_sin_eq_zero`), so none of the
  special cases in Sections 5.1–5.5 are affected.
- **Lean counterexamples (`Papers/arxiv_2309_17312/GeneralSolution.lean`)**:
  - *Insufficiency of the printed sign*:
    `Papers.arxiv_2309_17312.exists_laminate_paperCondM3_pos_not_minorM3_pos` exhibits a
    completely anisotropic coupled identical-layer laminate with all six anisotropic polar moduli
    strictly positive ($T_0 = 10$, $T_1 = 1$, $h = 1$, $R_0^A = 6$, $R_1^A = 1$,
    $\Phi_0^A = \pi/4$, $\Phi_1^A = \pi/8$, $R_0^D = R_1^D = R_0^B = 1$, $R_1^B = 3/2$,
    $\Phi_0^D = \Phi_1^D = \Phi_0^B = \Phi_1^B = 0$) satisfying `HasNonnegAnisoModuli`, `condM2`,
    `condM2D`, and the printed `paperCondM3` (`paperCondM3_4 L = 7 / 2 > 0`) for which
    `minorM3 L 0 = -387072 < 0`, so `[M(0, 0)]` is not positive definite.
  - *Unnecessity of the printed sign*:
    `Papers.arxiv_2309_17312.exists_laminate_posDef_not_paperCondM3` exhibits a completely
    anisotropic coupled identical-layer laminate with all six anisotropic polar moduli strictly
    positive ($T_0 = 10$, $T_1 = 1$, $h = 1$, $R_0^A = 8$, $R_1^A = 1/100$, $\Phi_0^A = 0$,
    $\Phi_1^A = -\pi/8$, $R_0^D = R_1^D = R_0^B = 1/100$, $R_1^B = 6/5$,
    $\Phi_0^D = \Phi_1^D = \Phi_0^B = \Phi_1^B = 0$) satisfying `HasNonnegAnisoModuli` and uniform
    positive definiteness of `[M(\varphi_\varepsilon, \varphi_\kappa)]` (hence strict positivity of
    the strain-energy density $U$ on all nonzero symmetric pairs
    $(\boldsymbol{\varepsilon}, \boldsymbol{\kappa})$) for which
    `paperCondM3_4 L = -7470071 / 62500 < 0`.
- **Amended Lean statements (`Papers/arxiv_2309_17312/GeneralSolution.lean`)**:
  `Papers.arxiv_2309_17312.exactCondM3_4`, `condM3`, `forall_minorM3_pos_iff`, `condM3D`,
  `forall_posDef_imp_condM3D`, `condGeneral`, and `forall_posDef_iff_condGeneral`.

### 2. Intermediate Stationary-Point Step in Section 5.1 ($\nabla M4 = 0$) vs. Exactness of Eq. (46)

- **Source location (`arXiv:2309.17312v3`)**: Section 5.1, Eqs. (39)–(41).
- **Note**: Under aligned orthotropy (Eq. (38)), Section 5.1 states the equivalence (Eq. (39))
  $$
    \nabla M4 = 0 \iff \varphi_\varepsilon = h_\varepsilon \frac{\pi}{4},\;
      \varphi_\kappa = h_\kappa \frac{\pi}{4},\quad h_\varepsilon, h_\kappa \in \{0, 1\},
  $$
  and concludes that the global minimum of $M4(\varphi_\varepsilon, \varphi_\kappa)$ can occur only
  at one of the four corner points (Eq. (40))
  $P_1 = (0, 0)$, $P_2 = (\pi/4, 0)$, $P_3 = (0, \pi/4)$, $P_4 = (\pi/4, \pi/4)$.
  While every quarter-turn grid point is indeed a stationary point of $M4$, mixed coupling terms in
  Eq. (35) allow additional off-grid stationary points and even interior global minima
  strictly below $\min\{M4_1, M4_2, M4_3, M4_4\}$ on positive-definite aligned orthotropic
  laminates. Nevertheless, the paper's final bound system Eq. (46) is **exact as stated**: in
  Cartesian-deviatoric coordinates
  $(t_\varepsilon, x_1, x_2, t_\kappa, y_1, y_2)$, aligned orthotropy block-diagonalizes the
  $6 \times 6$ energy matrix into the $4 \times 4$ normal/extension-bending block $[M(0, 0)]$
  (governed by $M1$, $M2(0)$, $M3(0)$, and $M4_1$) and a $2 \times 2$ shear block (governed by
  $T_0 - (-1)^{k_A} R_0^A > 0$ and $M4_4 > 0$), so Eq. (46) remains both
  necessary and sufficient for uniform positive definiteness of $[M(\varphi_\varepsilon, \varphi_\kappa)]$.
- **Lean counterexamples (`Papers/arxiv_2309_17312/AlignedOrthotropic.lean`)**:
  - *Off-grid stationary point*:
    `Papers.arxiv_2309_17312.exists_alignedOrthotropic_posDef_stationary_off_grid` exhibits a
    uniformly positive-definite aligned orthotropic laminate ($T_0 = 10$, $T_1 = 1$, $h = 1$,
    $R_0^A = R_0^D = R_1^A = R_1^D = R_1^B = 1$, $R_0^B = 5$, all polar angles $0$) for which both
    partial derivatives of `normM4` vanish (`HasDerivAt ... 0`) at
    $(\varphi_\varepsilon, \varphi_\kappa) = (\pi/8, -\pi/8) \notin (\mathbb{Z}\cdot \frac{\pi}{4})^2$.
  - *Interior value strictly below the four-corner minimum*:
    `Papers.arxiv_2309_17312.exists_alignedOrthotropic_posDef_interior_lt_corner_min` exhibits a
    uniformly positive-definite aligned orthotropic laminate ($T_0 = 10$, $T_1 = 1$, $h = 1$,
    $R_0^A = 5$, $R_1^A = 1$, $R_0^D = 1/2$, $R_1^D = 3/2$, $R_0^B = 11/4$, $R_1^B = 1/2$,
    $\lambda_A = 0$, $\lambda_D = 1$, $k_A = k_B = k_D = 0$) with
    $\min\{M4_1, M4_2, M4_3, M4_4\} = 321/16 = 20.0625$, whereas
    $\mathrm{normM4}(\pi/6, -\pi/12) = 571/32 = 17.84375 < 321/16$.
- **Amended Lean statements (`Papers/arxiv_2309_17312/AlignedOrthotropic.lean`)**:
  `Papers.arxiv_2309_17312.hasDerivAt_normM4_shifted_grid_zero` (reverse stationary-point
  implication on $(\mathbb{Z}\cdot\frac{\pi}{4})^2$) and
  `Papers.arxiv_2309_17312.forall_posDef_iff_condAlignedOrthotropic` (unconditional necessity and
  sufficiency of Eq. (46) via $6 \times 6$ block decoupling).

### 3. Minor Typographical Note in Section 5.3

- In `arXiv:2309.17312v3`, Section 5.3, Eq. (52), $\min\{M4_1, MA_2, M4_3, M4_4\} > 0$
  prints $MA_2$ for $M4_2$ (defined in Eq. (53)).

## Source & Attribution

- **Title**: *Elastic bounds of the coupling tensor of anisotropic composite laminates: a polar approach*
- **Author(s)**: P. Vannucci
- **Copyright**: Copyright © 2024 P. Vannucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.17312 (`arXiv:2309.17312`, `arXiv:2309.17312v3`); DOI: https://doi.org/10.1098/rspa.2024.0050; Proceedings of the Royal Society A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache-2.0 (preserving CC BY 4.0 attribution for the adapted mathematical statements and proofs)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an autonomous AI-generated mathematical formalization (produced with Gemini 4 at Google DeepMind) adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algebraic and trigonometric derivations, positive-definiteness
equivalence theorems, symmetry specializations, and multi-ply composite stacking examples in
Sections 1–6 of `arXiv:2309.17312v3` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

Planar fourth-order Hooke tensors and symmetric `2 × 2` strain/curvature tensors are represented on
`Elasticity.FourthOrderTensor (Fin 2)` and `Matrix (Fin 2) (Fin 2) ℝ` via the paper-independent
Verchery polar module `PaperLib/Analysis/Elasticity/PlanarPolar.lean`. All paper-specific
constructions and theorems reside inside `namespace Papers.arxiv_2309_17312`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2309.17312v3`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 (polar formalism) | `PaperLib/Analysis/Elasticity/PlanarPolar.lean` | Planar rotation matrix `polarRotMatrix2`, Mohr-circle matrix `polarSymmMatrix2`, Verchery fourth-order Hooke tensor `polarFourthOrder`, frame-rotation equivariance, elastic symmetry predicates, and exact double-contraction formula |
| Sections 1–3 (constitutive law, CLT stacking, `[M]` & minors) | `Papers/arxiv_2309_17312/Basic.lean`, `Papers/arxiv_2309_17312/PlyStacking.lean` | `IdenticalLayerLaminate`, `BasicPly`, `laminateOfPlyStack` (`T₀^A = T₀^D = T₀`, `T₁^A = T₁^D = T₁`, `T₀^B = T₁^B = 0`), `membraneForce`, `bendingMoment`, `laminateEnergyDensity`, `laminateEnergyDensity_eq_half_work`, `couplingMatrix` (`[M(φ_ε, φ_κ)]`), `energy_pos_iff_forall_posDef`, leading principal minors `minorM1`–`minorM4`, Sylvester criterion `posDef_couplingMatrix_iff_minors_pos`, `(A ↔ D)` swap `posDef_couplingMatrix_swapAD_iff`, and `6 × 6` representation `cartesianEnergyMatrix6` |
| Section 4 (`4.1`–`4.3`) & Section 5 opening (`M2`, `M3`, `M4`, general & `B = 0` bounds) | `Papers/arxiv_2309_17312/GeneralSolution.lean` | `condM2`, `forall_minorM2_pos_iff`, `condM2D`; exact `M3` criterion `exactCondM3_4`, `condM3`, `forall_minorM3_pos_iff`, `condM3D` (plus printed `paperCondM3` comparison and counterexamples); shifted `M4` formula `normM4_shifted`; general inequality system `condGeneral`, `forall_posDef_iff_condGeneral`; uncoupled `B = 0` system `condGeneralDecoupled`, `forall_posDef_iff_condGeneralDecoupled_of_tensorB_eq_zero` |
| Section 5.1 (aligned orthotropic tensors) | `Papers/arxiv_2309_17312/AlignedOrthotropic.lean` | `IsAlignedOrthotropic`, corner values `alignedM4_1`–`alignedM4_4` at `P₁..P₄`, orthotropic `M2`/`M3` reductions, exact block-decoupling proof of `forall_posDef_iff_condAlignedOrthotropic`, grid stationarity `hasDerivAt_normM4_shifted_grid_zero`, and off-grid stationary / interior-minimum counterexamples |
| Sections 5.2–5.5 & Section 6 (special symmetries, 18-ply plate, indefiniteness of `B`) | `Papers/arxiv_2309_17312/SpecialSymmetries.lean`, `Papers/arxiv_2309_17312/PlyStacking.lean` | Indefiniteness of nonzero `B` (`tensorB_indefinite_of_ne_zero`); square-symmetric `B` (`forall_posDef_iff_of_R₁B_eq_zero`, `forall_posDef_iff_condSquareSymmBAligned`); fully square-symmetric laminates (`IsFullySquareSymmetric`, `forall_posDef_iff_condFullySquareSymmAligned`); `R₀`-orthotropic laminates (`IsR0OrthotropicLaminate`, `forall_posDef_iff_condR0Orthotropic`, `forall_posDef_iff_condR0OrthotropicAligned`); coupled isotropic laminates (`IsExtensionBendingIsotropic`, `forall_posDef_iff_condCoupledIsotropic`, `forall_posDef_iff_condCoupledIsotropicOrthotropic`); and the 18-ply `[0°, 60°, -60°₂, ...]` Werren–Norris stacking sequence (`werrenNorrisAngles18`, `laminateOfPlyStack_werrenNorris18`, `glassEpoxy18_satisfies_condCoupledIsotropic`) |
