module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Ichiki, "Non-density of C0-Stable
   Mappings on Non-compact Manifolds", arXiv:2301.01553, https://arxiv.org/abs/2301.01553, DOI:
   https://doi.org/10.1093/imrn/rnad288. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability
public import Papers.arxiv_2301_01553.NormalCrossingsAvoidance
public import Papers.arxiv_2301_01553.PerturbationDensity

/-!
# Non-Density of $C^0$-Stable Mappings on Non-Compact Manifolds (Main Results)

This module formalizes the main theorems, propositions, corollaries, and remarks of Shunsuke
Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v1`),
together with sharp zero-dimensional-target counterexamples showing the necessity of $\dim P \ge 1$.
The two combined compact/non-compact characterizations in Section 1 (`corollary_1_4`,
`corollary_1_7`) take Mather's 1971 and 1973 compact-manifold stability density theorems as
explicit hypotheses (`hMather`) so that every declaration in this module depends only on
standard Lean axioms.

## Main declarations

- Remark 2.1 (`\label{rem:top}`, `\label{rem:top_p}`):
  `Papers.«arxiv-2301.01553».remark_2_1_part1`,
  `Papers.«arxiv-2301.01553».remark_2_1_part2`,
  `Papers.«arxiv-2301.01553».remark_2_1_part3`,
  `Papers.«arxiv-2301.01553».remark_2_1_part3_critical_not_preserved`.
- Theorem 2.2 (`\label{thm:main_a}`): `Papers.«arxiv-2301.01553».theorem_2_2`.
- Theorem 1.6 (`\label{thm:main}`): `Papers.«arxiv-2301.01553».theorem_1_6`.
- Remark 1.8 (`(2)`): `Papers.«arxiv-2301.01553».remark_1_8_part2`.
- Theorem 1.3 (`\label{thm:main2}`): `Papers.«arxiv-2301.01553».theorem_1_3`.
- Proposition 1.2 (`\label{thm:dimca}`): `Papers.«arxiv-2301.01553».proposition_1_2`.
- Mather combined characterizations (`\label{thm:combine}`, unlabelled Corollary on line 223):
  `Papers.«arxiv-2301.01553».corollary_1_4`,
  `Papers.«arxiv-2301.01553».corollary_1_7`.
- Sharpness counterexamples at $\dim P = 0$ (`N = ℝ`, `P = EuclideanSpace ℝ (Fin 0)`):
  `Papers.«arxiv-2301.01553».counterexample_dim_target_zero_theorem_1_6`,
  `Papers.«arxiv-2301.01553».counterexample_dim_target_zero_theorem_1_3`,
  `Papers.«arxiv-2301.01553».counterexample_dim_target_zero_theorem_2_2`,
  `Papers.«arxiv-2301.01553».counterexample_dim_target_zero_corollary_1_4`,
  `Papers.«arxiv-2301.01553».counterexample_dim_target_zero_corollary_1_7`.

## Source correspondence

- `main.tex`:
  - `\label{thm:mather}` (Theorem 1.1):
    `Manifold.mather_1971_proper_smooth_stability_dense`
    (in `PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability`).
  - `\label{thm:dimca}` (Proposition 1.2): `proposition_1_2`.
  - `\label{thm:main2}` (Theorem 1.3): `theorem_1_3`.
  - `\label{thm:combine}` (Corollary 1.4): `corollary_1_4`.
  - `\label{thm:mather_t}` (Theorem 1.5):
    `Manifold.mather_1973_proper_topological_stability_dense`
    (in `PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability`).
  - `\label{thm:main}` (Theorem 1.6): `theorem_1_6`.
  - Unlabelled Corollary (Corollary 1.7, line 223): `corollary_1_7`.
  - Unlabelled Remark (Remark 1.8, line 227, item 2): `remark_1_8_part2`.
  - `\label{rem:top}` (Remark 2.1): `remark_2_1_part1`, `remark_2_1_part2`,
    `remark_2_1_part3`, `remark_2_1_part3_critical_not_preserved`.
  - `\label{thm:main_a}` (Theorem 2.2): `theorem_2_2`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Manifold.WhitneyCInf Topology

namespace Papers.arxiv_2301_01553

/-! ### Remark 2.1: Basic properties of topologically critical points -/

section Remark21

/-- **Remark 2.1 (1) (`\label{rem:top}`).** Every topologically critical point of a smooth map
$f : N \to P$ between finite-dimensional boundaryless smooth manifolds is a differential critical
point ($\mathrm{rank}\, df_q < \dim P$). -/
theorem remark_2_1_part1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]
    (f : C^∞⟮IN, N; IP, P⟯) {q : N}
    (hq : Manifold.IsTopologicallyCriticalPoint (f : N → P) q) :
    ¬ TauCeti.IsRegularPoint IN IP (f : N → P) q ∧
      TauCeti.mfderivRank IN IP (f : N → P) q < Module.finrank ℝ F :=
  ⟨hq.not_isRegularPoint (f.contMDiff q) (by simp),
    hq.mfderivRank_lt (f.contMDiff q) (by simp)⟩

/-- **Remark 2.1 (2) (`\label{rem:top}`).** A differential critical point need not be topologically
critical: for $f(x) = x^3$ on $\mathbb{R}$, $0$ is a differential critical point that is not
topologically critical. -/
theorem remark_2_1_part2 :
    ¬ TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0 ∧
      ¬ Manifold.IsTopologicallyCriticalPoint (fun x : ℝ ↦ x ^ 3) 0 :=
  ⟨Manifold.not_isRegularPoint_cube_zero, Manifold.not_isTopologicallyCriticalPoint_cube_zero⟩

/-- **Remark 2.1 (3) (`\label{rem:top}`, `\label{rem:top_p}`).** Topological criticality is
preserved by $C^0$-equivalence: if $g = \Psi \circ f \circ \Phi^{-1}$ for homeomorphisms
$\Phi : N \simeq_t N$ and $\Psi : P \simeq_t P$, then $q$ is a topologically critical point of $f$
if and only if $\Phi(q)$ is a topologically critical point of $g$. -/
theorem remark_2_1_part3
    {N P : Type*} [TopologicalSpace N] [TopologicalSpace P]
    {f g : N → P} (Φ : N ≃ₜ N) (Ψ : P ≃ₜ P) (hfg : g = Ψ ∘ f ∘ Φ.symm) (q : N) :
    Manifold.IsTopologicallyCriticalPoint f q ↔
      Manifold.IsTopologicallyCriticalPoint g (Φ q) := by
  rw [hfg]
  exact (Manifold.isTopologicallyCriticalPoint_conj_homeomorph_iff Φ Ψ f q).symm

/-- **Remark 2.1 (3), contrast clause (`\label{rem:top}`, `\label{rem:top_p}`).** Usual
differential critical points are not necessarily preserved by homeomorphisms: for
$f(x) = x^3$ and $g(x) = x$ on $\mathbb{R}$, there exist homeomorphisms
$\Phi, \Psi : \mathbb{R} \simeq_t \mathbb{R}$ with $g = \Psi \circ f \circ \Phi^{-1}$ such
that $0$ is a differential critical point of $f$ while $\Phi(0)$ is regular for $g$. -/
theorem remark_2_1_part3_critical_not_preserved :
    ∃ (Φ Ψ : ℝ ≃ₜ ℝ),
      (fun x : ℝ ↦ x) = Ψ ∘ (fun x : ℝ ↦ x ^ 3) ∘ Φ.symm ∧
        ¬ TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0 ∧
        TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x) (Φ 0) := by
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3) := (by decide : Odd 3).strictMono_pow
  have hsurj : Surjective (fun x : ℝ ↦ x ^ 3) := fun y ↦ by
    let r : ℝ := max |y| 1
    have hr1 : 1 ≤ r := le_max_right _ _
    have hr_abs : |y| ≤ r := le_max_left _ _
    have hr3 : r ≤ r ^ 3 := le_self_pow₀ hr1 (by decide)
    have hy_le : y ≤ r ^ 3 := ((le_abs_self y).trans hr_abs).trans hr3
    have hneg_le : (-r) ^ 3 ≤ y := by
      have h1 : -r ≤ y := neg_le.mp ((neg_le_abs y).trans hr_abs)
      have h2 : (-r) ^ 3 = -(r ^ 3) := by ring
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -r ≤ r)
      (continuous_pow 3).continuousOn ⟨hneg_le, hy_le⟩
    exact ⟨x, hx⟩
  let Φ : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective _ hsurj).toHomeomorph
  refine ⟨Φ, Homeomorph.refl ℝ, ?_, Manifold.not_isRegularPoint_cube_zero, ?_⟩
  · funext y
    exact (Φ.apply_symm_apply y).symm
  · rw [TauCeti.isRegularPoint_iff]
    change Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) (Φ 0))
    rw [mfderiv_id]
    exact surjective_id

end Remark21

/-! ### Main Theorem (Theorem 2.2) and Non-Density Theorems (Section 1) -/

section MainResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]

/-- **Theorem 2.2 (`\label{thm:main_a}`).** Let $N$ be a non-compact finite-dimensional
boundaryless second-countable Hausdorff smooth manifold, and let $P$ be a nonempty
finite-dimensional boundaryless Hausdorff smooth manifold with $\dim P \ge 1$. Then there exists
a nonempty strong-Whitney-open subset $\mathscr{U} \subseteq C^\infty(N, P)$ such that:
1. For every integer $d \ge 2$, the set $\mathscr{U}_d$ of maps in $\mathscr{U}$ admitting $d$
   distinct topologically critical points with the same image is dense in $\mathscr{U}$.
2. No mapping in $\mathscr{U}$ is $C^0$-stable.

The dimension assumption $1 \le \dim P$ is necessary (see `README.md#formalization-notes` and
`counterexample_dim_target_zero_theorem_2_2`). -/
theorem theorem_2_2 [T2Space N] [SecondCountableTopology N] [NoncompactSpace N]
    [T2Space P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F) :
    ∃ U : Set C^∞⟮IN, N; IP, P⟯,
      IsOpen U ∧ U.Nonempty ∧
        (∀ d : ℕ, 2 ≤ d →
          Dense { g : U | Manifold.HasDistinctTopCriticalFiber (g.1 : N → P) d }) ∧
        (∀ g ∈ U, ¬ Manifold.IsTopologicallyStable IN IP g) := by
  obtain ⟨D⟩ := exists_exhaustionBumpFamily (IN := IN) (IP := IP) hp N P
  refine ⟨D.openU, D.isOpen_openU, D.nonempty_openU, ?_, ?_⟩
  · intro d hd
    rw [dense_iff_inter_open]
    intro S hS hSne
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hS
    obtain ⟨⟨g, hgU⟩, hgW⟩ := hSne
    obtain ⟨h, ⟨hhW, hhU⟩, hh_crit⟩ := D.dense_U_d hd W hW ⟨g, hgW, hgU⟩
    exact ⟨⟨h, hhU⟩, hhW, hh_crit⟩
  · intro g hgU hg_stable
    obtain ⟨W, hW_open, hgW, hW_equiv⟩ := (Manifold.isTopologicallyStable_def IN IP g).mp hg_stable
    have hp2 : 2 ≤ Module.finrank ℝ F + 1 := by omega
    obtain ⟨h₁, ⟨hh₁W, _⟩, hh₁_crit⟩ := D.dense_U_d hp2 W hW_open ⟨g, hgW, hgU⟩
    have hg_crit : Manifold.HasDistinctTopCriticalFiber (g : N → P) (Module.finrank ℝ F + 1) :=
      ((hW_equiv h₁ hh₁W).hasDistinctTopCriticalFiber_iff (Module.finrank ℝ F + 1)).mpr hh₁_crit
    obtain ⟨h₂, hh₂W, hh₂_not_crit⟩ :=
      exists_mem_nhds_not_hasDistinctTopCriticalFiber_of_diffeomorph D.ψ g
        (D.mapsTo_V_of_mem_openU hgU) (hW_open.mem_nhds hgW)
    exact hh₂_not_crit
      (((hW_equiv h₂ hh₂W).hasDistinctTopCriticalFiber_iff (Module.finrank ℝ F + 1)).mp hg_crit)

/-- **Theorem 1.6 (`\label{thm:main}`).** If $N$ is a non-compact second-countable Hausdorff
manifold and $P$ is a nonempty Hausdorff manifold of dimension $\dim P \ge 1$, then the set of
$C^0$-stable mappings is not dense in $C^\infty(N, P)$ endowed with the strong Whitney
$C^\infty$-topology. -/
theorem theorem_1_6 [T2Space N] [SecondCountableTopology N] [NoncompactSpace N]
    [T2Space P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F) :
    ¬ Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsTopologicallyStable IN IP f } := by
  intro hdense
  obtain ⟨U, hU_open, hU_ne, _, hU_not_stable⟩ := theorem_2_2 (IN := IN) (IP := IP) (N := N)
    (P := P) hp
  obtain ⟨g, hgU, hg_stable⟩ := (dense_iff_inter_open.mp hdense) U hU_open hU_ne
  exact hU_not_stable g hgU hg_stable

omit [IsManifold IN ∞ N] in
/-- **Remark 1.8 (2).** Every $C^\infty$-stable mapping is $C^0$-stable, so non-density of
$C^0$-stable mappings immediately implies non-density of $C^\infty$-stable mappings. -/
theorem remark_1_8_part2 [T2Space P]
    (h : ¬ Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsTopologicallyStable IN IP f }) :
    ¬ Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsSmoothlyStable IN IP f } := by
  intro hdense
  exact h (hdense.mono fun _ hf ↦ Manifold.IsSmoothlyStable.isTopologicallyStable hf)

/-- **Theorem 1.3 (`\label{thm:main2}`, Ichiki 2023).** If $N$ is a non-compact second-countable
Hausdorff manifold and $P$ is a nonempty Hausdorff manifold of dimension $\dim P \ge 1$, then the
set of $C^\infty$-stable mappings is not dense in $C^\infty(N, P)$. -/
theorem theorem_1_3 [T2Space N] [SecondCountableTopology N] [NoncompactSpace N]
    [T2Space P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F) :
    ¬ Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsSmoothlyStable IN IP f } :=
  remark_1_8_part2 (theorem_1_6 hp)

/-- **Proposition 1.2 (`\label{thm:dimca}`, Dimca 1979).** If $N$ is a non-compact
second-countable Hausdorff manifold, then the set of $C^\infty$-stable functions is not dense in
$C^\infty(N, \mathbb{R})$. -/
theorem proposition_1_2 [T2Space N] [SecondCountableTopology N] [NoncompactSpace N] :
    ¬ Dense { f : C^∞⟮IN, N; 𝓘(ℝ, ℝ), ℝ⟯ | Manifold.IsSmoothlyStable IN 𝓘(ℝ, ℝ) f } :=
  theorem_1_3 (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (by simp)

end MainResults

/-! ### Mather Combined Characterizations (Section 1) -/

section MatherCombinations

/-- **Corollary 1.4 (`\label{thm:combine}`).** Combining Mather's 1971 compact-manifold
smooth-stability density theorem (`hMather`) with Theorem 1.3 (`theorem_1_3`), for a
nonempty second-countable Hausdorff manifold $N$ and a nonempty second-countable Hausdorff
manifold $P$ of dimension $\dim P \ge 1$, the set of $C^\infty$-stable mappings is dense in
$C^\infty(N, P)$ if and only if $N$ is compact and $(\dim N, \dim P)$ is a nice dimension pair. -/
theorem corollary_1_4
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
    [T2Space N] [SecondCountableTopology N] [Nonempty N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]
    [T2Space P] [SecondCountableTopology P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F)
    (hMather : CompactSpace N →
      (Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsSmoothlyStable IN IP f } ↔
        Manifold.IsNiceDimension (Module.finrank ℝ E) (Module.finrank ℝ F))) :
    Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsSmoothlyStable IN IP f } ↔
      CompactSpace N ∧ Manifold.IsNiceDimension (Module.finrank ℝ E) (Module.finrank ℝ F) := by
  constructor
  · intro hdense
    have hcomp : CompactSpace N := by
      by_contra hnc
      have : NoncompactSpace N := not_compactSpace_iff.mp hnc
      exact theorem_1_3 (IN := IN) (IP := IP) (N := N) (P := P) hp hdense
    exact ⟨hcomp, (hMather hcomp).mp hdense⟩
  · rintro ⟨hcomp, hnice⟩
    exact (hMather hcomp).mpr hnice

/-- **Corollary 1.7 (unlabelled Corollary, Section 1, line 223).** Combining Mather's 1973
compact-manifold topological-stability density theorem (`hMather`) with Theorem 1.6
(`theorem_1_6`), for a second-countable Hausdorff manifold $N$ and a nonempty second-countable
Hausdorff manifold $P$ of dimension $\dim P \ge 1$, the set of $C^0$-stable mappings is dense in
$C^\infty(N, P)$ if and only if $N$ is compact. -/
theorem corollary_1_7
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
    [T2Space N] [SecondCountableTopology N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]
    [T2Space P] [SecondCountableTopology P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F)
    (hMather : CompactSpace N →
      Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsTopologicallyStable IN IP f }) :
    Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsTopologicallyStable IN IP f } ↔
      CompactSpace N := by
  constructor
  · intro hdense
    by_contra hnc
    have : NoncompactSpace N := not_compactSpace_iff.mp hnc
    exact theorem_1_6 (IN := IN) (IP := IP) (N := N) (P := P) hp hdense
  · intro hcomp
    exact hMather hcomp

end MatherCombinations

/-! ### Sharpness counterexamples when $\dim P = 0$ (see `README.md#formalization-notes`) -/

section ZeroDimTargetCounterexamples

private theorem finrank_euclideanSpace_fin_zero :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := by
  simp

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Theorem 1.6 (`\label{thm:main}`):
for the non-compact $1$-manifold $N = \mathbb{R}$ and the nonempty $0$-manifold
$P = \mathbb{R}^0$, every smooth map is $C^0$-stable, so the set of $C^0$-stable maps equals
`Set.univ` and is dense in $C^\infty(\mathbb{R}, \mathbb{R}^0)$. -/
theorem counterexample_dim_target_zero_theorem_1_6 :
    NoncompactSpace ℝ ∧ Nonempty (EuclideanSpace ℝ (Fin 0)) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 ∧
      Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯ |
        Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f } := by
  refine ⟨inferInstance, ⟨0⟩, finrank_euclideanSpace_fin_zero, ?_⟩
  have huniv :
      { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯ |
        Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦
      Manifold.isTopologicallyStable_of_finrank_target_eq_zero finrank_euclideanSpace_fin_zero f
  rw [huniv]
  exact dense_univ

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Theorem 1.3
(`\label{thm:main2}`): for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, every smooth map is
$C^\infty$-stable, so the set of $C^\infty$-stable maps is dense in
$C^\infty(\mathbb{R}, \mathbb{R}^0)$. -/
theorem counterexample_dim_target_zero_theorem_1_3 :
    Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯ |
      Manifold.IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f } := by
  have huniv :
      { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯ |
        Manifold.IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦
      Manifold.isSmoothlyStable_of_finrank_target_eq_zero finrank_euclideanSpace_fin_zero f
  rw [huniv]
  exact dense_univ

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Theorem 2.2
(`\label{thm:main_a}`): for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, no nonempty subset of
$C^\infty(\mathbb{R}, \mathbb{R}^0)$ consists of non-$C^0$-stable maps, and no map admits any
topologically critical point. -/
theorem counterexample_dim_target_zero_theorem_2_2 :
    ¬ ∃ U : Set C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯,
      U.Nonempty ∧
        ∀ g ∈ U, ¬ Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) g := by
  rintro ⟨U, ⟨g, hgU⟩, hnot⟩
  exact hnot g hgU
    (Manifold.isTopologicallyStable_of_finrank_target_eq_zero finrank_euclideanSpace_fin_zero g)

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Corollary 1.4
(`\label{thm:combine}`): for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, the $C^\infty$-stable maps
are dense and $(1, 0)$ is nice, yet $\mathbb{R}$ is not compact. -/
theorem counterexample_dim_target_zero_corollary_1_4 :
    ¬ (Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯ |
        Manifold.IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f } ↔
      CompactSpace ℝ ∧
        Manifold.IsNiceDimension (Module.finrank ℝ ℝ)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
  intro hiff
  have hcomp : CompactSpace ℝ := (hiff.mp counterexample_dim_target_zero_theorem_1_3).1
  exact not_compactSpace_iff.mpr inferInstance hcomp

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Corollary 1.7 (unlabelled
Corollary on line 223): for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, the $C^0$-stable maps are
dense yet $\mathbb{R}$ is not compact. -/
theorem counterexample_dim_target_zero_corollary_1_7 :
    ¬ (Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯ |
        Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f } ↔
      CompactSpace ℝ) := by
  intro hiff
  have hcomp : CompactSpace ℝ := hiff.mp counterexample_dim_target_zero_theorem_1_6.2.2.2
  exact not_compactSpace_iff.mpr inferInstance hcomp

end ZeroDimTargetCounterexamples

end Papers.arxiv_2301_01553
