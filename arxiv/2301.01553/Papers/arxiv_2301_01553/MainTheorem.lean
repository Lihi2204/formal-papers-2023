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

public import PaperLib.Geometry.Manifold.WhitneyTopology.Stability

import PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability
import Papers.arxiv_2301_01553.NormalCrossingsAvoidance
import Papers.arxiv_2301_01553.PerturbationDensity

/-!
# Non-Density of $C^0$-Stable Mappings on Non-Compact Manifolds (Main Results)

This module formalizes the main theorems, propositions, corollaries, and remarks of Shunsuke
Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v1`),
together with sharp zero-dimensional-target and empty-manifold counterexamples showing the
necessity of $\dim P \ge 1$ and manifold nonemptiness. The two combined compact/non-compact
characterizations in Section 1 (`corollary_1_4`, `corollary_1_7`) directly invoke Mather's 1971
and 1973 compact-manifold stability density theorems from
`PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability`.

## Main declarations

- Remark 2.1 (`main.tex:245-261`):
  `Papers.arxiv_2301_01553.remark_2_1_part1`,
  `Papers.arxiv_2301_01553.remark_2_1_part2`,
  `Papers.arxiv_2301_01553.remark_2_1_part3`,
  `Papers.arxiv_2301_01553.remark_2_1_part3_critical_not_preserved`.
- Theorem 2.2: `Papers.arxiv_2301_01553.theorem_2_2`.
- Theorem 1.6: `Papers.arxiv_2301_01553.theorem_1_6`.
- Remark 1.8 (`(2)`): `Papers.arxiv_2301_01553.remark_1_8_part2`.
- Theorem 1.3: `Papers.arxiv_2301_01553.theorem_1_3`.
- Proposition 1.2: `Papers.arxiv_2301_01553.proposition_1_2`.
- Mather combined characterizations (Corollary 1.4, and unlabelled Corollary 1.7 on line 223):
  `Papers.arxiv_2301_01553.corollary_1_4`,
  `Papers.arxiv_2301_01553.corollary_1_7`.
- Sharpness counterexamples at $\dim P = 0$ (`N = ℝ`, `P = EuclideanSpace ℝ (Fin 0)`) and empty
  target/source manifolds:
  `Papers.arxiv_2301_01553.counterexample_dim_target_zero_theorem_1_6`,
  `Papers.arxiv_2301_01553.counterexample_dim_target_zero_theorem_1_3`,
  `Papers.arxiv_2301_01553.counterexample_dim_target_zero_theorem_2_2`,
  `Papers.arxiv_2301_01553.counterexample_dim_target_zero_corollary_1_4`,
  `Papers.arxiv_2301_01553.counterexample_dim_target_zero_corollary_1_7`,
  `Papers.arxiv_2301_01553.counterexample_isEmpty_target_theorem_1_6`,
  `Papers.arxiv_2301_01553.counterexample_isEmpty_target_theorem_1_3`,
  `Papers.arxiv_2301_01553.counterexample_isEmpty_target_theorem_2_2`,
  `Papers.arxiv_2301_01553.counterexample_isEmpty_target_corollary_1_4`,
  `Papers.arxiv_2301_01553.counterexample_isEmpty_target_corollary_1_7`,
  `Papers.arxiv_2301_01553.counterexample_isEmpty_source_corollary_1_4`.

## Source correspondence

- `main.tex`:
  - Theorem 1.1 (`main.tex:174-189`):
    `PaperLib.Manifold.mather_1971_proper_smooth_stability_dense`
    (in `PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability`).
  - Proposition 1.2 (`main.tex:195-198`): `proposition_1_2`.
  - Theorem 1.3 (`main.tex:200-203`): `theorem_1_3`.
  - Corollary 1.4 (`main.tex:205-208`): `corollary_1_4`.
  - Theorem 1.5 (`main.tex:211-214`):
    `PaperLib.Manifold.mather_1973_proper_topological_stability_dense`
    (in `PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability`).
  - Theorem 1.6 (`main.tex:218-221`): `theorem_1_6`.
  - Unlabelled Corollary (Corollary 1.7, `main.tex:223-226`): `corollary_1_7`.
  - Unlabelled Remark (Remark 1.8, `main.tex:227-235`, item 2): `remark_1_8_part2`.
  - Remark 2.1 (`main.tex:245-261`): `remark_2_1_part1`, `remark_2_1_part2`,
    `remark_2_1_part3`, `remark_2_1_part3_critical_not_preserved`.
  - Theorem 2.2 (`main.tex:263-271`): `theorem_2_2`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff EuclideanSpace Manifold Manifold.WhitneyCInf Topology

namespace Papers.arxiv_2301_01553

/-! ### Remark 2.1: Basic properties of topologically critical points -/

section Remark21

/-- **Remark 2.1 (1).** Every topologically critical point of a smooth map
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

/-- **Remark 2.1 (2).** A differential critical point need not be topologically
critical: for $f(x) = x^3$ on $\mathbb{R}$, $0$ is a differential critical point that is not
topologically critical. -/
theorem remark_2_1_part2 :
    ¬ TauCeti.IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 3) 0 ∧
      ¬ Manifold.IsTopologicallyCriticalPoint (fun x : ℝ ↦ x ^ 3) 0 :=
  ⟨Manifold.not_isRegularPoint_cube_zero, Manifold.not_isTopologicallyCriticalPoint_cube_zero⟩

/-- **Remark 2.1 (3).** Topological criticality is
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

/-- **Remark 2.1 (3), contrast clause.** Usual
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

/-- **Theorem 2.2.** Let $N$ be a non-compact finite-dimensional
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

/-- **Theorem 1.6.** If $N$ is a non-compact second-countable Hausdorff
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

/-- **Theorem 1.3 (Ichiki 2023).** If $N$ is a non-compact second-countable
Hausdorff manifold and $P$ is a nonempty Hausdorff manifold of dimension $\dim P \ge 1$, then the
set of $C^\infty$-stable mappings is not dense in $C^\infty(N, P)$. -/
theorem theorem_1_3 [T2Space N] [SecondCountableTopology N] [NoncompactSpace N]
    [T2Space P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F) :
    ¬ Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsSmoothlyStable IN IP f } :=
  remark_1_8_part2 (theorem_1_6 hp)

/-- **Proposition 1.2 (Dimca 1979).** If $N$ is a non-compact
second-countable Hausdorff manifold, then the set of $C^\infty$-stable functions is not dense in
$C^\infty(N, \mathbb{R})$. -/
theorem proposition_1_2 [T2Space N] [SecondCountableTopology N] [NoncompactSpace N] :
    ¬ Dense { f : C^∞⟮IN, N; 𝓘(ℝ, ℝ), ℝ⟯ | Manifold.IsSmoothlyStable IN 𝓘(ℝ, ℝ) f } :=
  theorem_1_3 (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (by simp)

end MainResults

/-! ### Mather Combined Characterizations (Section 1) -/

section MatherCombinations

/-- **Corollary 1.4.** Combining Mather's 1971 compact-manifold
smooth-stability density theorem
(`PaperLib.Manifold.mather_1971_smooth_stability_dense_of_compactSpace`) with Theorem 1.3
(`theorem_1_3`), for a nonempty second-countable Hausdorff manifold $N$ and a nonempty
second-countable Hausdorff manifold $P$ of dimension $\dim P \ge 1$, the set of $C^\infty$-stable
mappings is dense in $C^\infty(N, P)$ if and only if $N$ is compact and $(\dim N, \dim P)$ is a
nice dimension pair. -/
theorem corollary_1_4
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
    [T2Space N] [SecondCountableTopology N] [Nonempty N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]
    [T2Space P] [SecondCountableTopology P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F) :
    Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsSmoothlyStable IN IP f } ↔
      CompactSpace N ∧ Manifold.IsNiceDimension (Module.finrank ℝ E) (Module.finrank ℝ F) := by
  constructor
  · intro hdense
    have hcomp : CompactSpace N := by
      by_contra hnc
      have : NoncompactSpace N := not_compactSpace_iff.mp hnc
      exact theorem_1_3 (IN := IN) (IP := IP) (N := N) (P := P) hp hdense
    exact ⟨hcomp,
      (PaperLib.Manifold.mather_1971_smooth_stability_dense_of_compactSpace (IM := IN) (IN := IP)
        (M := N) (N := P)).mp hdense⟩
  · rintro ⟨hcomp, hnice⟩
    exact (PaperLib.Manifold.mather_1971_smooth_stability_dense_of_compactSpace (IM := IN)
      (IN := IP) (M := N) (N := P)).mpr hnice

/-- **Corollary 1.7 (unlabelled Corollary, Section 1, line 223).** Combining Mather's 1973
compact-manifold topological-stability density theorem
(`PaperLib.Manifold.mather_1973_topological_stability_dense_of_compactSpace`) with Theorem 1.6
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
    [T2Space P] [SecondCountableTopology P] [Nonempty P] (hp : 1 ≤ Module.finrank ℝ F) :
    Dense { f : C^∞⟮IN, N; IP, P⟯ | Manifold.IsTopologicallyStable IN IP f } ↔
      CompactSpace N := by
  constructor
  · intro hdense
    by_contra hnc
    have : NoncompactSpace N := not_compactSpace_iff.mp hnc
    exact theorem_1_6 (IN := IN) (IP := IP) (N := N) (P := P) hp hdense
  · intro hcomp
    exact PaperLib.Manifold.mather_1973_topological_stability_dense_of_compactSpace
      (IM := IN) (IN := IP) (M := N) (N := P)

end MatherCombinations

/-! ### Sharpness counterexamples when $\dim P = 0$ (see `README.md#formalization-notes`) -/

section ZeroDimTargetCounterexamples

private theorem finrank_euclideanSpace_fin_zero :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := by
  simp

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Theorem 1.6:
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

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Theorem 1.3:
for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, every smooth map is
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

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Theorem 2.2:
for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, no nonempty subset of
$C^\infty(\mathbb{R}, \mathbb{R}^0)$ consists of non-$C^0$-stable maps, and no map admits any
topologically critical point. -/
theorem counterexample_dim_target_zero_theorem_2_2 :
    ¬ ∃ U : Set C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), EuclideanSpace ℝ (Fin 0)⟯,
      U.Nonempty ∧
        ∀ g ∈ U, ¬ Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) g := by
  rintro ⟨U, ⟨g, hgU⟩, hnot⟩
  exact hnot g hgU
    (Manifold.isTopologicallyStable_of_finrank_target_eq_zero finrank_euclideanSpace_fin_zero g)

/-- Counterexample showing that `1 ≤ dim P` cannot be dropped from Corollary 1.4:
for $N = \mathbb{R}$ and $P = \mathbb{R}^0$, the $C^\infty$-stable maps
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

/-! ### Sharpness counterexamples for empty target and source manifolds -/

section EmptyManifoldCounterexamples

private theorem dense_of_isEmpty_contMDiffMap
    {E H F G N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [Nonempty N]
    [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P] [T2Space P]
    [IsEmpty P] (Q : C^∞⟮IN, N; IP, P⟯ → Prop) :
    Dense { f : C^∞⟮IN, N; IP, P⟯ | Q f } := by
  rw [dense_iff_inter_open]
  intro U _ ⟨f, _⟩
  exact False.elim (IsEmpty.false (f (Classical.arbitrary N)))

/-- Counterexample showing that `[Nonempty P]` cannot be dropped from Theorem 1.6:
for $N = \mathbb{R}$ and the empty $1$-manifold $P = \emptyset$, the
mapping space $C^\infty(\mathbb{R}, \emptyset)$ is empty, so $C^0$-stable maps are vacuously
dense. -/
theorem counterexample_isEmpty_target_theorem_1_6 :
    let _ : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty
    NoncompactSpace ℝ ∧ IsEmpty Empty ∧ 1 ≤ Module.finrank ℝ ℝ ∧
      Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), Empty⟯ |
        Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f } := by
  intro _
  refine ⟨inferInstance, inferInstance, by simp, ?_⟩
  exact dense_of_isEmpty_contMDiffMap (IN := 𝓘(ℝ, ℝ)) (IP := 𝓘(ℝ, ℝ))
    (Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))

/-- Counterexample showing that `[Nonempty P]` cannot be dropped from Theorem 1.3:
for $N = \mathbb{R}$ and $P = \emptyset$, $C^\infty$-stable maps are
vacuously dense in $C^\infty(\mathbb{R}, \emptyset)$. -/
theorem counterexample_isEmpty_target_theorem_1_3 :
    let _ : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty
    Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), Empty⟯ |
      Manifold.IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f } := by
  intro _
  exact dense_of_isEmpty_contMDiffMap (IN := 𝓘(ℝ, ℝ)) (IP := 𝓘(ℝ, ℝ))
    (Manifold.IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))

/-- Counterexample showing that `[Nonempty P]` cannot be dropped from Theorem 2.2:
for $N = \mathbb{R}$ and $P = \emptyset$, no nonempty subset of
$C^\infty(\mathbb{R}, \emptyset)$ exists. -/
theorem counterexample_isEmpty_target_theorem_2_2 :
    let _ : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty
    ¬ ∃ U : Set C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), Empty⟯,
      U.Nonempty ∧
        ∀ g ∈ U, ¬ Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g := by
  rintro _ ⟨U, ⟨g, _⟩, _⟩
  exact IsEmpty.false (g (0 : ℝ))

/-- Counterexample showing that `[Nonempty P]` cannot be dropped from Corollary 1.4. -/
theorem counterexample_isEmpty_target_corollary_1_4 :
    let _ : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty
    ¬ (Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), Empty⟯ |
        Manifold.IsSmoothlyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f } ↔
      CompactSpace ℝ ∧ Manifold.IsNiceDimension (Module.finrank ℝ ℝ) (Module.finrank ℝ ℝ)) := by
  intro _ hiff
  have hcomp : CompactSpace ℝ := (hiff.mp counterexample_isEmpty_target_theorem_1_3).1
  exact not_compactSpace_iff.mpr inferInstance hcomp

/-- Counterexample showing that `[Nonempty P]` cannot be dropped from Corollary 1.7. -/
theorem counterexample_isEmpty_target_corollary_1_7 :
    let _ : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty
    ¬ (Dense { f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), Empty⟯ |
        Manifold.IsTopologicallyStable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f } ↔
      CompactSpace ℝ) := by
  intro _ hiff
  have hcomp : CompactSpace ℝ := hiff.mp counterexample_isEmpty_target_theorem_1_6.2.2.2
  exact not_compactSpace_iff.mpr inferInstance hcomp

/-- Counterexample showing that `[Nonempty N]` cannot be dropped from Corollary 1.4:
for the empty $9$-manifold $N = \emptyset$ and $P = \mathbb{R}^9$,
every map is smoothly stable so density holds, while $(9, 9)$ is not nice. -/
theorem counterexample_isEmpty_source_corollary_1_4 :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 9)) Empty :=
      ChartedSpace.empty (EuclideanSpace ℝ (Fin 9)) Empty
    ¬ (Dense { f : C^∞⟮𝓡 9, Empty; 𝓡 9, EuclideanSpace ℝ (Fin 9)⟯ |
        Manifold.IsSmoothlyStable (𝓡 9) (𝓡 9) f } ↔
      CompactSpace Empty ∧
        Manifold.IsNiceDimension (Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 9)))) := by
  intro _ hiff
  have huniv :
      { f : C^∞⟮𝓡 9, Empty; 𝓡 9, EuclideanSpace ℝ (Fin 9)⟯ |
        Manifold.IsSmoothlyStable (𝓡 9) (𝓡 9) f } = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦
      Manifold.isSmoothlyStable_of_isEmpty_source (IM := 𝓡 9) (IN := 𝓡 9) f
  have hdense : Dense { f : C^∞⟮𝓡 9, Empty; 𝓡 9, EuclideanSpace ℝ (Fin 9)⟯ |
      Manifold.IsSmoothlyStable (𝓡 9) (𝓡 9) f } := by
    rw [huniv]
    exact dense_univ
  have hnice : Manifold.IsNiceDimension 9 9 := by
    simpa [finrank_euclideanSpace_fin] using (hiff.mp hdense).2
  rw [Manifold.isNiceDimension_def] at hnice
  omega

end EmptyManifoldCounterexamples

end Papers.arxiv_2301_01553
