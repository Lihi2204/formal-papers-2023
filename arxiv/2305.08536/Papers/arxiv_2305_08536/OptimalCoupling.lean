module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_08536.GeneralizedCoupling

/-!
# Optimal Continuous Couplings, Circle-Orbit Max-Cut Uniqueness, and Benchmarks

Formalization of optimal continuous coupling random-rounding guarantees, global-minimizer
characterizations, circle-orbit uniqueness up to uniform phase rotation, rotational counterexamples
on $K_2$, and a non-degenerate benchmark on $P_3$ from Section 4 (Theorem 6, lines 582–623) of
Tong Guanchun and Michael Muehlebach, *A Dynamical Systems
Perspective on Discrete Optimization* (`arXiv:2305.08536v1`).

For any continuous even coupling $g$ (`Papers.arxiv_2305_08536.IsContinuousCoupling`), random
hyperplane rounding satisfies
$$\mathbb{E}[W_\theta] \ge \mathrm{couplingApproxRatio}(g) \cdot
  \frac{1}{2}\bigl(|E| - L(\theta; A, g)\bigr),$$
specializing to $\mathbb{E}[W_\theta] \ge \frac{1}{2}\bigl(|E| - L(\theta; A, g)\bigr)$ when $g$
belongs to the continuous optimal coupling class
(`Papers.arxiv_2305_08536.IsOptimalContinuousCoupling`). Every maximum-cut phase encoding
$\theta^*$ (`Papers.arxiv_2305_08536.cutAngleConfig`) achieves the global minimum value
$|E| - 2 W_{\mathrm{mc}}$, and whenever $G$ admits a unique maximum-cut vertex bipartition
$\{V_1^*, V_2^*\}$ (`Papers.arxiv_2305_08536.HasUniqueMaxCutPair`), the global minimizers on the
torus are precisely the circle orbit $\theta_i = \theta_i^* + c$ ($c \in \mathbb{S}^1$), so all
pairwise phase differences lie in $\{0, \pi\}$.

## Main declarations

- **Unique maximum-cut pairs and discrete phase encodings**:
  `Papers.arxiv_2305_08536.HasUniqueMaxCutPair`,
  `Papers.arxiv_2305_08536.hasUniqueMaxCutPair_def`,
  `Papers.arxiv_2305_08536.hasUniqueMaxCutPair_iff`,
  `Papers.arxiv_2305_08536.HasUniqueMaxCutPair.isMaxCut`,
  `Papers.arxiv_2305_08536.HasUniqueMaxCutPair.symm`,
  `Papers.arxiv_2305_08536.cutAngleConfig`,
  `Papers.arxiv_2305_08536.cutAngleConfig_def`,
  `Papers.arxiv_2305_08536.cutAngleConfig_of_mem`,
  `Papers.arxiv_2305_08536.cutAngleConfig_of_notMem`,
  `Papers.arxiv_2305_08536.isPolarAngleConstrained_cutAngleConfig`,
  `Papers.arxiv_2305_08536.cutAngleConfig_eq_spinToAngle_cutSpinVec`,
  `Papers.arxiv_2305_08536.expectedRandomCut_cutAngleConfig_of_isMaxCut`.
- **Random-rounding bounds and circle-orbit global-minimizer characterization**:
  `Papers.arxiv_2305_08536.IsContinuousCoupling.expectedRandomCut_ge_couplingApproxRatio_mul`,
  `Papers.arxiv_2305_08536.expectedRandomCut_ge_half_card_sub_generalizedCouplingObj`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_cutAngleConfig_of_isBipartition`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_cutAngleConfig`,
  `Papers.arxiv_2305_08536.isMinOn_generalizedCouplingObj_cutAngleConfig`,
  `Papers.arxiv_2305_08536.expectedRandomCut_eq_maxCutSize_of_isMinOn_generalizedCouplingObj`,
  `Papers.arxiv_2305_08536.isMinOn_generalizedCouplingObj_iff`,
  `Papers.arxiv_2305_08536.sub_eq_zero_or_pi_of_isMinOn_generalizedCouplingObj`,
  `Papers.arxiv_2305_08536.pairwiseAngleDiffs_subset_of_isMinOn_generalizedCouplingObj`.
- **Rotational counterexamples on $K_2$ and non-degenerate benchmark on $P_3$**:
  `Papers.arxiv_2305_08536.hasUniqueMaxCutPair_top_fin_two`,
  `Papers.arxiv_2305_08536.exists_ne_cutAngleConfig_isMinOn_top_fin_two`,
  `Papers.arxiv_2305_08536.pathGraphFin3`,
  `Papers.arxiv_2305_08536.instDecidableRelPathGraphFin3Adj`,
  `Papers.arxiv_2305_08536.pathGraphFin3_adj_def`,
  `Papers.arxiv_2305_08536.pathGraphFin3_adj`,
  `Papers.arxiv_2305_08536.maxCutSize_pathGraphFin3`,
  `Papers.arxiv_2305_08536.hasUniqueMaxCutPair_pathGraphFin3`,
  `Papers.arxiv_2305_08536.isMinOn_generalizedCouplingObj_pathGraphFin3_quadraticCoupling_iff`.

## Source correspondence

Corresponds to `l4dc2023-dsco.tex` (`arXiv:2305.08536v1`):
- Section 4, Theorem 6 (`\label{thm:optimal coupling}`, lines 582–623), including Eq. (13)
  (lines 606–611): `HasUniqueMaxCutPair`, `cutAngleConfig`,
  `IsContinuousCoupling.expectedRandomCut_ge_couplingApproxRatio_mul`,
  `expectedRandomCut_ge_half_card_sub_generalizedCouplingObj`,
  `generalizedCouplingObj_cutAngleConfig_of_isBipartition`,
  `generalizedCouplingObj_cutAngleConfig`, `isMinOn_generalizedCouplingObj_cutAngleConfig`,
  `isMinOn_generalizedCouplingObj_iff`,
  `sub_eq_zero_or_pi_of_isMinOn_generalizedCouplingObj`,
  `pairwiseAngleDiffs_subset_of_isMinOn_generalizedCouplingObj`,
  `expectedRandomCut_eq_maxCutSize_of_isMinOn_generalizedCouplingObj`,
  `hasUniqueMaxCutPair_top_fin_two`, `exists_ne_cutAngleConfig_isMinOn_top_fin_two`,
  `pathGraphFin3`, `maxCutSize_pathGraphFin3`, `hasUniqueMaxCutPair_pathGraphFin3`,
  `isMinOn_generalizedCouplingObj_pathGraphFin3_quadraticCoupling_iff`.

## Formalization Notes

2. **Global rotational invariance of minimizers in Theorem 6 (lines 585–588)**: Because
   $L(\theta; A, g)$ depends only on pairwise phase differences
   (`Papers.arxiv_2305_08536.generalizedCouplingObj_add_const`), shifting every coordinate of
   $\theta^*$ by any constant angle $c \in \mathbb{S}^1$ preserves global minimality — including
   $c = \pi$ (interchanging the two sides of $\{V_1^*, V_2^*\}$) and non-binarized shifts such as
   $c = \pi / 2$ (`Papers.arxiv_2305_08536.exists_ne_cutAngleConfig_isMinOn_top_fin_two`). Up to
   this global circle shift, global minimizers are uniquely characterized as the orbit
   $\theta_i = \theta_i^* + c$ (`Papers.arxiv_2305_08536.isMinOn_generalizedCouplingObj_iff`), so
   all pairwise phase differences lie in $\{0, \pi\}$
   (`Papers.arxiv_2305_08536.sub_eq_zero_or_pi_of_isMinOn_generalizedCouplingObj`).
-/

public section

namespace Papers.arxiv_2305_08536

open scoped Papers.arxiv_2305_08536

/-! ### 1. Optimal Continuous Couplings and Circle-Orbit Max-Cut Uniqueness -/

noncomputable section

private lemma double_sum_adjMatrix_eq_two_mul_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j = 2 * (G.edgeFinset.card : ℝ) := by
  have hdeg : ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := fun i ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, Nat.cast_inj]
    congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Predicate asserting that `(V₁, V₂)` is the unique maximum-cut bipartition of `G` up to
interchanging the two parts `V₁` and `V₂`. -/
def HasUniqueMaxCutPair {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (V₁ V₂ : Finset V) : Prop :=
  G.IsMaxCut V₁ V₂ ∧
    ∀ A B : Finset V, G.IsMaxCut A B → (A = V₁ ∧ B = V₂) ∨ (A = V₂ ∧ B = V₁)

/-- Definitional unfolding of `HasUniqueMaxCutPair`. -/
theorem hasUniqueMaxCutPair_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (V₁ V₂ : Finset V) :
    HasUniqueMaxCutPair G V₁ V₂ =
      (G.IsMaxCut V₁ V₂ ∧
        ∀ A B : Finset V, G.IsMaxCut A B → (A = V₁ ∧ B = V₂) ∨ (A = V₂ ∧ B = V₁)) := by
  rw [HasUniqueMaxCutPair]

@[simp, grind =]
theorem hasUniqueMaxCutPair_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} :
    HasUniqueMaxCutPair G V₁ V₂ ↔
      G.IsMaxCut V₁ V₂ ∧
        ∀ A B : Finset V, G.IsMaxCut A B → (A = V₁ ∧ B = V₂) ∨ (A = V₂ ∧ B = V₁) := by
  rw [hasUniqueMaxCutPair_def]

/-- Every unique maximum-cut pair is in particular a maximum cut of `G`. -/
theorem HasUniqueMaxCutPair.isMaxCut {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} (h : HasUniqueMaxCutPair G V₁ V₂) :
    G.IsMaxCut V₁ V₂ :=
  h.1

/-- Symmetry of `HasUniqueMaxCutPair` under swapping `(V₁, V₂)`. -/
theorem HasUniqueMaxCutPair.symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} (h : HasUniqueMaxCutPair G V₁ V₂) :
    HasUniqueMaxCutPair G V₂ V₁ :=
  ⟨h.1.symm, fun A B hAB ↦ (h.2 A B hAB).symm⟩

/-- Discrete `{0, π}` phase configuration associated to a vertex subset `V₁`, assigning `0` to
vertices in `V₁` and `π` to vertices outside `V₁`. -/
def cutAngleConfig {V : Type*} (V₁ : Finset V) (i : V) : Real.Angle :=
  @ite Real.Angle (i ∈ V₁) (Classical.propDecidable _) 0 (Real.pi : Real.Angle)

/-- Definitional unfolding of `cutAngleConfig`. -/
theorem cutAngleConfig_def {V : Type*} [DecidableEq V] (V₁ : Finset V) (i : V) :
    cutAngleConfig V₁ i = if i ∈ V₁ then 0 else (Real.pi : Real.Angle) := by
  simp only [cutAngleConfig]
  congr

@[simp, grind =]
theorem cutAngleConfig_of_mem {V : Type*} {V₁ : Finset V} {i : V} (hi : i ∈ V₁) :
    cutAngleConfig V₁ i = 0 := by
  simp [cutAngleConfig, hi]

@[simp, grind =]
theorem cutAngleConfig_of_notMem {V : Type*} {V₁ : Finset V} {i : V} (hi : i ∉ V₁) :
    cutAngleConfig V₁ i = (Real.pi : Real.Angle) := by
  simp [cutAngleConfig, hi]

/-- Every `cutAngleConfig V₁` satisfies `IsPolarAngleConstrained`. -/
theorem isPolarAngleConstrained_cutAngleConfig {V : Type*} (V₁ : Finset V) :
    IsPolarAngleConstrained (cutAngleConfig V₁) := by
  rw [isPolarAngleConstrained_iff_eq_zero_or_pi]
  intro i
  by_cases hi : i ∈ V₁
  · exact Or.inl (cutAngleConfig_of_mem hi)
  · exact Or.inr (cutAngleConfig_of_notMem hi)

/-- `cutAngleConfig V₁` coincides with `spinToAngle ∘ cutSpinVec V₁`. -/
theorem cutAngleConfig_eq_spinToAngle_cutSpinVec {V : Type*} (V₁ : Finset V) :
    cutAngleConfig V₁ = fun i ↦ spinToAngle (cutSpinVec V₁ i) := by
  ext i
  by_cases hi : i ∈ V₁
  · rw [cutAngleConfig_of_mem hi, cutSpinVec_apply_of_mem hi, spinToAngle_one]
  · rw [cutAngleConfig_of_notMem hi, cutSpinVec_apply_of_notMem hi, spinToAngle_neg_one]

/-- For any maximum cut `(V₁, V₂)` of `G`, random hyperplane rounding applied to `cutAngleConfig V₁`
achieves expected cut size equal to `G.maxCutSize`. -/
theorem expectedRandomCut_cutAngleConfig_of_isMaxCut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V} (hmax : G.IsMaxCut V₁ V₂) :
    expectedRandomCut G (cutAngleConfig V₁) = (G.maxCutSize : ℝ) := by
  rw [cutAngleConfig_eq_spinToAngle_cutSpinVec,
    expectedRandomCut_spinToAngle_cutSpinVec G hmax.1,
    (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hmax).2]

/-- **Random-rounding lower bound for continuous couplings**: for every finite simple graph `G`,
continuous coupling `g`, and phase configuration `θ : V → Real.Angle`,
$$\mathbb{E}[W_\theta] \ge \mathrm{couplingApproxRatio}(g) \cdot
  \frac{1}{2}\bigl(|E(G)| - L(\theta; A, g)\bigr).$$ -/
theorem IsContinuousCoupling.expectedRandomCut_ge_couplingApproxRatio_mul
    {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle) :
    expectedRandomCut G θ ≥
      couplingApproxRatio g *
        ((1 / 2 : ℝ) * ((G.edgeFinset.card : ℝ) - generalizedCouplingObj G g θ)) := by
  have hrewrite :
      couplingApproxRatio g *
          ((1 / 2 : ℝ) * ((G.edgeFinset.card : ℝ) - generalizedCouplingObj G g θ)) =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          G.adjMatrix ℝ i j * (couplingApproxRatio g * ((1 - g (θ i - θ j)) / 2)) := by
    rw [generalizedCouplingObj_def]
    have hsplit :
        (∑ i : V, ∑ j : V,
            G.adjMatrix ℝ i j * (couplingApproxRatio g * ((1 - g (θ i - θ j)) / 2))) =
          (couplingApproxRatio g / 2) * (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j) -
            (couplingApproxRatio g / 2) *
              ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * g (θ i - θ j) := by
      simp_rw [show ∀ i j : V,
          G.adjMatrix ℝ i j * (couplingApproxRatio g * ((1 - g (θ i - θ j)) / 2)) =
            (couplingApproxRatio g / 2) * G.adjMatrix ℝ i j -
              (couplingApproxRatio g / 2) * (G.adjMatrix ℝ i j * g (θ i - θ j))
        from fun i j ↦ by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, double_sum_adjMatrix_eq_two_mul_edges]
    ring
  rw [expectedRandomCut_eq_half_sum, hrewrite]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hadj : 0 ≤ G.adjMatrix ℝ i j := by by_cases h : G.Adj i j <;> simp [h]
  exact mul_le_mul_of_nonneg_left (hg.couplingApproxRatio_mul_one_sub_div_two_le (θ i - θ j)) hadj

/-- **Random-rounding lower bound for optimal continuous couplings**: for every finite simple graph
`G`, optimal continuous coupling `g`, and phase configuration `θ : V → Real.Angle`,
$$\mathbb{E}[W_\theta] \ge \frac{1}{2}\bigl(|E(G)| - L(\theta; A, g)\bigr).$$ -/
theorem expectedRandomCut_ge_half_card_sub_generalizedCouplingObj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {g : Real.Angle → ℝ}
    (hg : IsOptimalContinuousCoupling g) (θ : V → Real.Angle) :
    expectedRandomCut G θ ≥
      (1 / 2 : ℝ) * ((G.edgeFinset.card : ℝ) - generalizedCouplingObj G g θ) := by
  simpa only [hg.couplingApproxRatio_eq_one, one_mul] using
    hg.isContinuousCoupling.expectedRandomCut_ge_couplingApproxRatio_mul G θ

/-- For any vertex bipartition `(V₁, V₂)` and continuous coupling `g`, evaluating
`generalizedCouplingObj G g` at `cutAngleConfig V₁` yields
`|E(G)| - 2 * G.cutEdgeCount V₁ V₂`. -/
theorem generalizedCouplingObj_cutAngleConfig_of_isBipartition {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    {g : Real.Angle → ℝ} (hbip : SimpleGraph.IsBipartition V₁ V₂) (hg : IsContinuousCoupling g) :
    generalizedCouplingObj G g (cutAngleConfig V₁) =
      (G.edgeFinset.card : ℝ) - 2 * (G.cutEdgeCount V₁ V₂ : ℝ) := by
  rw [← isingMaxCutObj_cutSpinVec G hbip, generalizedCouplingObj_def, isingMaxCutObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc]
  congr 1
  by_cases hi : i ∈ V₁ <;> by_cases hj : j ∈ V₁
  · simp [hi, hj, hg.map_zero]
  · simp [hi, hj, Real.Angle.neg_coe_pi, hg.map_pi]
  · simp [hi, hj, hg.map_pi]
  · simp [hi, hj, hg.map_zero]

/-- For any maximum cut `(V₁, V₂)` of `G` and continuous coupling `g`, evaluating
`generalizedCouplingObj G g` at `cutAngleConfig V₁` gives `|E(G)| - 2 * G.maxCutSize`. -/
theorem generalizedCouplingObj_cutAngleConfig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V} {g : Real.Angle → ℝ}
    (hmax : G.IsMaxCut V₁ V₂) (hg : IsContinuousCoupling g) :
    generalizedCouplingObj G g (cutAngleConfig V₁) =
      (G.edgeFinset.card : ℝ) - 2 * (G.maxCutSize : ℝ) := by
  rw [generalizedCouplingObj_cutAngleConfig_of_isBipartition G hmax.1 hg,
    (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hmax).2]

/-- For any maximum cut `(V₁, V₂)` of `G` and optimal continuous coupling `g`, `cutAngleConfig V₁`
is a global minimizer of `generalizedCouplingObj G g` on `Set.univ`. -/
theorem isMinOn_generalizedCouplingObj_cutAngleConfig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V} {g : Real.Angle → ℝ}
    (hmax : G.IsMaxCut V₁ V₂) (hg : IsOptimalContinuousCoupling g) :
    IsMinOn (generalizedCouplingObj G g) Set.univ (cutAngleConfig V₁) := by
  rw [isMinOn_iff, generalizedCouplingObj_cutAngleConfig hmax hg.isContinuousCoupling]
  intro θ _
  have hlow := expectedRandomCut_ge_half_card_sub_generalizedCouplingObj G hg θ
  have hhi := expectedRandomCut_le_maxCutSize G θ
  linarith

/-- At any global minimizer `θ` of `generalizedCouplingObj G g` for an optimal continuous coupling
`g`, the expected random-rounding cut size equals `G.maxCutSize`. -/
theorem expectedRandomCut_eq_maxCutSize_of_isMinOn_generalizedCouplingObj {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : Real.Angle → ℝ}
    (hg : IsOptimalContinuousCoupling g) {θ : V → Real.Angle}
    (hmin : IsMinOn (generalizedCouplingObj G g) Set.univ θ) :
    expectedRandomCut G θ = (G.maxCutSize : ℝ) := by
  obtain ⟨V₁, V₂, hmax⟩ := G.exists_isMaxCut
  have hle_val : generalizedCouplingObj G g θ ≤
      (G.edgeFinset.card : ℝ) - 2 * (G.maxCutSize : ℝ) := by
    rw [← generalizedCouplingObj_cutAngleConfig hmax hg.isContinuousCoupling]
    exact hmin (Set.mem_univ _)
  have hlow := expectedRandomCut_ge_half_card_sub_generalizedCouplingObj G hg θ
  have hhi := expectedRandomCut_le_maxCutSize G θ
  linarith

private lemma measurableSet_separated_angle (α β : Real.Angle) :
    MeasurableSet {γ : Real.Angle | AreHalfSpaceSeparated α β γ} := by
  have hhalf : ∀ φ : Real.Angle, MeasurableSet {γ : Real.Angle | 0 ≤ Real.Angle.cos (φ - γ)} :=
    fun φ ↦ measurableSet_Ici.preimage
      (Real.Angle.continuous_cos.comp (continuous_const.sub continuous_id)).measurable
  have heq : {γ : Real.Angle | AreHalfSpaceSeparated α β γ} =
      ({γ : Real.Angle | 0 ≤ Real.Angle.cos (α - γ)} \
          {γ : Real.Angle | 0 ≤ Real.Angle.cos (β - γ)}) ∪
        ({γ : Real.Angle | 0 ≤ Real.Angle.cos (β - γ)} \
          {γ : Real.Angle | 0 ≤ Real.Angle.cos (α - γ)}) := by
    ext γ
    simp only [Set.mem_ofPred_eq, areHalfSpaceSeparated_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [heq]
  exact ((hhalf α).diff (hhalf β)).union ((hhalf β).diff (hhalf α))

private lemma measurableSet_halfSpaceCut_eq {V : Type*} [Fintype V]
    (θ : V → Real.Angle) (S : Finset V) :
    MeasurableSet {γ : Real.Angle | halfSpaceCut θ γ = S} := by
  classical
  have hhalf : ∀ i : V, MeasurableSet {γ : Real.Angle | 0 ≤ Real.Angle.cos (θ i - γ)} :=
    fun i ↦ measurableSet_Ici.preimage
      (Real.Angle.continuous_cos.comp (continuous_const.sub continuous_id)).measurable
  have heq : {γ : Real.Angle | halfSpaceCut θ γ = S} =
      (⋂ i ∈ S, {γ : Real.Angle | 0 ≤ Real.Angle.cos (θ i - γ)}) ∩
        (⋂ i ∈ Sᶜ, {γ : Real.Angle | 0 ≤ Real.Angle.cos (θ i - γ)}ᶜ) := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_compl_iff, ← mem_halfSpaceCut]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hi ↦ hi, fun _ hi ↦ hi⟩,
      fun ⟨hin, hout⟩ ↦ Finset.ext fun i ↦ ⟨fun hi ↦ by_contra fun hn ↦ hout i hn hi, hin i⟩⟩
  rw [heq]
  exact (S.measurableSet_biInter fun i _ ↦ hhalf i).inter
    (Sᶜ.measurableSet_biInter fun i _ ↦ (hhalf i).compl)

private lemma integrable_randomCutCount_angle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle) :
    MeasureTheory.Integrable (fun γ : Real.Angle ↦ (randomCutCount G θ γ : ℝ))
      angleUniformMeasure := by
  have hsum : (fun γ : Real.Angle ↦ (randomCutCount G θ γ : ℝ)) = fun γ ↦ ∑ S : Finset V,
      {γ' : Real.Angle | halfSpaceCut θ γ' = S}.indicator
        (fun _ ↦ (G.cutEdgeCount S Sᶜ : ℝ)) γ := by
    ext γ; rw [Finset.sum_eq_single (halfSpaceCut θ γ)]
    · rw [Set.indicator_of_mem rfl, randomCutCount_def]
    · exact fun _ _ hne ↦ Set.indicator_of_notMem hne.symm _
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hsum]
  exact MeasureTheory.integrable_finsetSum _ fun S _ ↦
    (MeasureTheory.integrable_const _).indicator (measurableSet_halfSpaceCut_eq θ S)

private lemma one_le_maxCutSize_sub_randomCutCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (huniq : HasUniqueMaxCutPair G V₁ V₂) {θ : V → Real.Angle} {γ : Real.Angle}
    (hne₁ : halfSpaceCut θ γ ≠ V₁) (hne₂ : halfSpaceCut θ γ ≠ V₂) :
    (1 : ℝ) ≤ (G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ) := by
  have hnot_mc : ¬ G.IsMaxCut (halfSpaceCut θ γ) (halfSpaceCut θ γ)ᶜ := fun hmc ↦
    (huniq.2 _ _ hmc).elim (fun h ↦ hne₁ h.1) (fun h ↦ hne₂ h.1)
  have hne_sz : randomCutCount G θ γ ≠ G.maxCutSize := fun heq ↦
    hnot_mc (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mpr
      ⟨SimpleGraph.isBipartition_compl _, by rwa [← randomCutCount_def]⟩)
  have hle_nat : randomCutCount G θ γ + 1 ≤ G.maxCutSize :=
    lt_of_le_of_ne (randomCutCount_le_maxCutSize G θ γ) hne_sz
  have hle_real : ((randomCutCount G θ γ + 1 : ℕ) : ℝ) ≤ (G.maxCutSize : ℝ) := by
    exact_mod_cast hle_nat
  push_cast at hle_real; linarith

private lemma measureReal_le_zero_of_disjoint_maxCut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (huniq : HasUniqueMaxCutPair G V₁ V₂) {θ : V → Real.Angle}
    (hgap_int : MeasureTheory.Integrable
      (fun γ : Real.Angle ↦ (G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) angleUniformMeasure)
    (hgap_zero : ∫ γ : Real.Angle,
      ((G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) ∂angleUniformMeasure = 0)
    {T : Set Real.Angle} (hT : MeasurableSet T)
    (hdisj : ∀ γ ∈ T, halfSpaceCut θ γ ≠ V₁ ∧ halfSpaceCut θ γ ≠ V₂) :
    angleUniformMeasure.real T ≤ 0 := by
  have hind_le : ∀ γ : Real.Angle,
      T.indicator (1 : Real.Angle → ℝ) γ ≤ (G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ) := by
    intro γ
    by_cases hγ : γ ∈ T
    · rw [Set.indicator_of_mem hγ, Pi.one_apply]
      exact one_le_maxCutSize_sub_randomCutCount huniq (hdisj γ hγ).1 (hdisj γ hγ).2
    · rw [Set.indicator_of_notMem hγ]
      exact sub_nonneg.mpr (by exact_mod_cast randomCutCount_le_maxCutSize G θ γ)
  have hint_le : ∫ γ : Real.Angle, T.indicator (1 : Real.Angle → ℝ) γ ∂angleUniformMeasure ≤
      ∫ γ : Real.Angle, ((G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) ∂angleUniformMeasure :=
    MeasureTheory.integral_mono ((MeasureTheory.integrable_const _).indicator hT) hgap_int hind_le
  rwa [MeasureTheory.integral_indicator_one hT, hgap_zero] at hint_le

private lemma eq_of_same_side_of_integral_gap_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (huniq : HasUniqueMaxCutPair G V₁ V₂) {θ : V → Real.Angle}
    (hgap_int : MeasureTheory.Integrable
      (fun γ : Real.Angle ↦ (G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) angleUniformMeasure)
    (hgap_zero : ∫ γ : Real.Angle,
      ((G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) ∂angleUniformMeasure = 0)
    {u v : V} (huv : u ∈ V₁ ↔ v ∈ V₁) :
    θ u = θ v := by
  let S : Set Real.Angle := {γ : Real.Angle | AreHalfSpaceSeparated (θ u) (θ v) γ}
  have hV₂_eq : V₂ = V₁ᶜ := huniq.1.1.compl_eq.symm
  have hle := measureReal_le_zero_of_disjoint_maxCut huniq hgap_int hgap_zero
    (measurableSet_separated_angle (θ u) (θ v)) fun γ hγ ↦ by
      have hsep : (u ∈ halfSpaceCut θ γ) ↔ ¬ (v ∈ halfSpaceCut θ γ) := by
        simpa only [S, Set.mem_ofPred_eq, areHalfSpaceSeparated_iff, ← mem_halfSpaceCut] using hγ
      exact ⟨fun h1 ↦ by rw [h1] at hsep; tauto,
        fun h2 ↦ by rw [h2, hV₂_eq, Finset.mem_compl, Finset.mem_compl] at hsep; tauto⟩
  rw [angleUniformMeasure_real_separated] at hle
  have hnorm_zero : ‖θ u - θ v‖ = 0 := le_antisymm
    (by
      have := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
      rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at this)
    (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

private lemma sub_eq_pi_of_opp_side_of_integral_gap_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (huniq : HasUniqueMaxCutPair G V₁ V₂) {θ : V → Real.Angle}
    (hgap_int : MeasureTheory.Integrable
      (fun γ : Real.Angle ↦ (G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) angleUniformMeasure)
    (hgap_zero : ∫ γ : Real.Angle,
      ((G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) ∂angleUniformMeasure = 0)
    {u v : V} (huv : ¬ (u ∈ V₁ ↔ v ∈ V₁)) :
    θ u - θ v = (Real.pi : Real.Angle) := by
  let S : Set Real.Angle := {γ : Real.Angle | AreHalfSpaceSeparated (θ u) (θ v) γ}
  have hS_meas : MeasurableSet S := measurableSet_separated_angle (θ u) (θ v)
  have hV₂_eq : V₂ = V₁ᶜ := huniq.1.1.compl_eq.symm
  have hle := measureReal_le_zero_of_disjoint_maxCut huniq hgap_int hgap_zero hS_meas.compl
    fun γ hγ ↦ by
      have hns : ¬ ((u ∈ halfSpaceCut θ γ) ↔ ¬ (v ∈ halfSpaceCut θ γ)) := by
        simpa only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, areHalfSpaceSeparated_iff,
          ← mem_halfSpaceCut] using hγ
      have hnotsep : u ∈ halfSpaceCut θ γ ↔ v ∈ halfSpaceCut θ γ := by tauto
      refine ⟨fun h1 ↦ huv (h1 ▸ hnotsep), fun h2 ↦ ?_⟩
      rw [h2, hV₂_eq, Finset.mem_compl, Finset.mem_compl] at hnotsep
      exact huv ⟨fun hu ↦ by_contra fun hv ↦ (hnotsep.mpr hv) hu,
        fun hv ↦ by_contra fun hu ↦ (hnotsep.mp hu) hv⟩
  have hS_int : MeasureTheory.Integrable (S.indicator (1 : Real.Angle → ℝ))
      angleUniformMeasure := (MeasureTheory.integrable_const _).indicator hS_meas
  have hSc_int : MeasureTheory.Integrable (Sᶜ.indicator (1 : Real.Angle → ℝ))
      angleUniformMeasure := (MeasureTheory.integrable_const _).indicator hS_meas.compl
  have hsum : angleUniformMeasure.real S + angleUniformMeasure.real Sᶜ = 1 := by
    rw [← MeasureTheory.integral_indicator_one hS_meas,
      ← MeasureTheory.integral_indicator_one hS_meas.compl,
      ← MeasureTheory.integral_add hS_int hSc_int,
      show (fun γ : Real.Angle ↦ S.indicator (1 : Real.Angle → ℝ) γ +
        Sᶜ.indicator (1 : Real.Angle → ℝ) γ) = fun _ ↦ (1 : ℝ) by
        ext γ; by_cases hγ : γ ∈ S <;> simp [hγ],
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [angleUniformMeasure_real_separated] at hsum
  have hdiv_ge : 1 ≤ ‖θ u - θ v‖ / Real.pi := by linarith
  have hpi_le : Real.pi ≤ ‖θ u - θ v‖ := by rwa [le_div_iff₀ Real.pi_pos, one_mul] at hdiv_ge
  exact norm_angle_eq_pi_iff.mp (le_antisymm (norm_angle_le_pi _) hpi_le)

/-- **Circle-orbit global-minimizer characterization for optimal continuous couplings**: when `G`
has a unique maximum-cut bipartition `(V₁, V₂)` and `g` is an optimal continuous coupling, a phase
configuration `θ : V → Real.Angle` globally minimizes `generalizedCouplingObj G g` on `Set.univ`
if and only if `θ` lies in the rotational circle orbit `θ i = cutAngleConfig V₁ i + c` for some
constant angle `c : Real.Angle`. -/
theorem isMinOn_generalizedCouplingObj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V} {g : Real.Angle → ℝ}
    (huniq : HasUniqueMaxCutPair G V₁ V₂) (hg : IsOptimalContinuousCoupling g)
    (θ : V → Real.Angle) :
    IsMinOn (generalizedCouplingObj G g) Set.univ θ ↔
      ∃ c : Real.Angle, ∀ i : V, θ i = cutAngleConfig V₁ i + c := by
  constructor
  · intro hmin
    by_cases hemp : IsEmpty V
    · exact ⟨0, fun i ↦ (hemp.false i).elim⟩
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hemp
      have hexp := expectedRandomCut_eq_maxCutSize_of_isMinOn_generalizedCouplingObj hg hmin
      have hgap_int : MeasureTheory.Integrable
          (fun γ : Real.Angle ↦ (G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ))
          angleUniformMeasure :=
        (MeasureTheory.integrable_const _).sub (integrable_randomCutCount_angle G θ)
      have hgap_zero : ∫ γ : Real.Angle,
          ((G.maxCutSize : ℝ) - (randomCutCount G θ γ : ℝ)) ∂angleUniformMeasure = 0 := by
        rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _)
          (integrable_randomCutCount_angle G θ), MeasureTheory.integral_const,
          MeasureTheory.probReal_univ, one_smul, ← expectedRandomCut_def, hexp, sub_self]
      refine ⟨θ i₀ - cutAngleConfig V₁ i₀, fun i ↦ ?_⟩
      by_cases hiff : (i ∈ V₁ ↔ i₀ ∈ V₁)
      · have hcfg : cutAngleConfig V₁ i = cutAngleConfig V₁ i₀ := by
          by_cases hi₀ : i₀ ∈ V₁
          · rw [cutAngleConfig_of_mem (hiff.mpr hi₀), cutAngleConfig_of_mem hi₀]
          · rw [cutAngleConfig_of_notMem (mt hiff.mp hi₀), cutAngleConfig_of_notMem hi₀]
        rw [eq_of_same_side_of_integral_gap_zero huniq hgap_int hgap_zero hiff, hcfg,
          add_sub_cancel]
      · have hθ_diff : θ i = θ i₀ + (Real.pi : Real.Angle) :=
          eq_add_of_sub_eq' (sub_eq_pi_of_opp_side_of_integral_gap_zero huniq hgap_int hgap_zero
            hiff)
        by_cases hi₀ : i₀ ∈ V₁
        · have hi : i ∉ V₁ := fun h ↦ hiff ⟨fun _ ↦ hi₀, fun _ ↦ h⟩
          rw [hθ_diff, cutAngleConfig_of_notMem hi, cutAngleConfig_of_mem hi₀, sub_zero, add_comm]
        · have hi : i ∈ V₁ := by_contra fun h ↦ hiff ⟨fun h' ↦ (h h').elim, fun h' ↦ (hi₀ h').elim⟩
          rw [hθ_diff, cutAngleConfig_of_mem hi, cutAngleConfig_of_notMem hi₀, zero_add,
            sub_eq_add_neg, Real.Angle.neg_coe_pi]
  · rintro ⟨c, hc⟩
    rw [show θ = fun i ↦ cutAngleConfig V₁ i + c from funext hc, isMinOn_iff]
    intro θ' hθ'
    rw [generalizedCouplingObj_add_const]
    exact isMinOn_generalizedCouplingObj_cutAngleConfig huniq.isMaxCut hg hθ'

/-- **Antipodal pairwise binarization of global minimizers**: when `G` admits a unique maximum-cut
pair `(V₁, V₂)` and `g` is an optimal continuous coupling, every global minimizer `θ` of
`generalizedCouplingObj G g` has `θ i - θ j ∈ {0, π}` for all `i, j : V`. -/
theorem sub_eq_zero_or_pi_of_isMinOn_generalizedCouplingObj {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    {g : Real.Angle → ℝ} (huniq : HasUniqueMaxCutPair G V₁ V₂)
    (hg : IsOptimalContinuousCoupling g) {θ : V → Real.Angle}
    (hmin : IsMinOn (generalizedCouplingObj G g) Set.univ θ) (i j : V) :
    θ i - θ j = 0 ∨ θ i - θ j = (Real.pi : Real.Angle) := by
  obtain ⟨c, hc⟩ := (isMinOn_generalizedCouplingObj_iff huniq hg θ).mp hmin
  rw [hc i, hc j, add_sub_add_right_eq_sub]
  by_cases hi : i ∈ V₁ <;> by_cases hj : j ∈ V₁
  · left; simp [hi, hj]
  · right; simp [hi, hj, Real.Angle.neg_coe_pi]
  · right; simp [hi, hj]
  · left; simp [hi, hj]

/-- Under a unique maximum-cut pair `(V₁, V₂)` and an optimal continuous coupling `g`, all
distinct-vertex geodesic angle distances of any global minimizer `θ` lie in `{0, π}`. -/
theorem pairwiseAngleDiffs_subset_of_isMinOn_generalizedCouplingObj {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    {g : Real.Angle → ℝ} (huniq : HasUniqueMaxCutPair G V₁ V₂)
    (hg : IsOptimalContinuousCoupling g) {θ : V → Real.Angle}
    (hmin : IsMinOn (generalizedCouplingObj G g) Set.univ θ) :
    pairwiseAngleDiffs θ ⊆ {0, Real.pi} := by
  intro x hx
  obtain ⟨i, j, -, rfl⟩ := mem_pairwiseAngleDiffs.mp hx
  rcases sub_eq_zero_or_pi_of_isMinOn_generalizedCouplingObj huniq hg hmin i j with h0 | hpi
  · left; rw [h0, norm_zero]
  · right; rw [hpi, norm_angle_coe_pi]; exact Set.mem_singleton Real.pi

end

/-! ### 2. Rotational Counterexamples on $K_2$ and Non-Degenerate Benchmark on $P_3$ -/

/-- The single-edge complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) has unique maximum-cut pair
`({0}, {1})`. -/
theorem hasUniqueMaxCutPair_top_fin_two :
    HasUniqueMaxCutPair (⊤ : SimpleGraph (Fin 2)) {0} {1} := by
  rw [hasUniqueMaxCutPair_iff]
  simp_rw [(⊤ : SimpleGraph (Fin 2)).isMaxCut_iff_cutEdgeCount_eq_maxCutSize]
  decide

/-- On $K_2$ (`⊤ : SimpleGraph (Fin 2)`) with `quadraticCoupling`, both the swapped `{0, π}`
configuration `i ↦ cutAngleConfig {0} i + π` and the rotated non-`{0, π}` configuration
`i ↦ cutAngleConfig {0} i + π / 2` differ from `cutAngleConfig {0}` yet globally minimize
`generalizedCouplingObj` on `Set.univ`. -/
theorem exists_ne_cutAngleConfig_isMinOn_top_fin_two :
    ((fun i : Fin 2 ↦ cutAngleConfig ({0} : Finset (Fin 2)) i + (Real.pi : Real.Angle)) ≠
        cutAngleConfig ({0} : Finset (Fin 2)) ∧
      IsPolarAngleConstrained
        (fun i : Fin 2 ↦ cutAngleConfig ({0} : Finset (Fin 2)) i + (Real.pi : Real.Angle)) ∧
      IsMinOn (generalizedCouplingObj (⊤ : SimpleGraph (Fin 2)) quadraticCoupling) Set.univ
        (fun i : Fin 2 ↦ cutAngleConfig ({0} : Finset (Fin 2)) i + (Real.pi : Real.Angle))) ∧
    ((fun i : Fin 2 ↦
          cutAngleConfig ({0} : Finset (Fin 2)) i + ((Real.pi / 2 : ℝ) : Real.Angle)) ≠
        cutAngleConfig ({0} : Finset (Fin 2)) ∧
      ¬ IsPolarAngleConstrained
        (fun i : Fin 2 ↦
          cutAngleConfig ({0} : Finset (Fin 2)) i + ((Real.pi / 2 : ℝ) : Real.Angle)) ∧
      IsMinOn (generalizedCouplingObj (⊤ : SimpleGraph (Fin 2)) quadraticCoupling) Set.univ
        (fun i : Fin 2 ↦
          cutAngleConfig ({0} : Finset (Fin 2)) i + ((Real.pi / 2 : ℝ) : Real.Angle))) := by
  have hswap_ne :
      (fun i : Fin 2 ↦ cutAngleConfig ({0} : Finset (Fin 2)) i + (Real.pi : Real.Angle)) ≠
        cutAngleConfig ({0} : Finset (Fin 2)) := fun heq ↦ by
    have h0 := congrArg Norm.norm (congrFun heq 0)
    simp only [Finset.mem_singleton, cutAngleConfig_of_mem, zero_add, norm_angle_coe_pi,
      norm_zero] at h0
    exact Real.pi_ne_zero h0
  have hswap_polar :
      IsPolarAngleConstrained
        (fun i : Fin 2 ↦ cutAngleConfig ({0} : Finset (Fin 2)) i + (Real.pi : Real.Angle)) :=
    isPolarAngleConstrained_iff.mpr fun i ↦ by
      rw [Real.Angle.sin_add_pi,
        isPolarAngleConstrained_iff.mp (isPolarAngleConstrained_cutAngleConfig _) i,
        neg_zero]
  have hrot_not_polar :
      ¬ IsPolarAngleConstrained
        (fun i : Fin 2 ↦
          cutAngleConfig ({0} : Finset (Fin 2)) i + ((Real.pi / 2 : ℝ) : Real.Angle)) := fun hp ↦ by
    have h0 := isPolarAngleConstrained_iff.mp hp 0
    simp only [Finset.mem_singleton, cutAngleConfig_of_mem, zero_add, Real.Angle.sin_coe,
      Real.sin_pi_div_two, one_ne_zero] at h0
  exact ⟨⟨hswap_ne, hswap_polar,
      (isMinOn_generalizedCouplingObj_iff hasUniqueMaxCutPair_top_fin_two
        isOptimalContinuousCoupling_quadraticCoupling _).mpr ⟨Real.pi, fun _ ↦ rfl⟩⟩,
    ⟨fun heq ↦ hrot_not_polar (by rw [heq]; exact isPolarAngleConstrained_cutAngleConfig _),
      hrot_not_polar,
      (isMinOn_generalizedCouplingObj_iff hasUniqueMaxCutPair_top_fin_two
        isOptimalContinuousCoupling_quadraticCoupling _).mpr ⟨(Real.pi / 2 : ℝ), fun _ ↦ rfl⟩⟩⟩

/-- Three-vertex path graph $P_3$ on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
@[expose] def pathGraphFin3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency in `pathGraphFin3`. -/
instance instDecidableRelPathGraphFin3Adj : DecidableRel pathGraphFin3.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Definitional unfolding of adjacency in `pathGraphFin3`. -/
theorem pathGraphFin3_adj_def (i j : Fin 3) :
    pathGraphFin3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  Iff.rfl

@[simp, grind =]
theorem pathGraphFin3_adj {i j : Fin 3} :
    pathGraphFin3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  Iff.rfl

/-- The maximum cut size of the three-vertex path graph `pathGraphFin3` is `2`. -/
theorem maxCutSize_pathGraphFin3 : pathGraphFin3.maxCutSize = 2 := by
  decide

/-- `pathGraphFin3` has unique maximum-cut vertex bipartition `({0, 2}, {1})`. -/
theorem hasUniqueMaxCutPair_pathGraphFin3 :
    HasUniqueMaxCutPair pathGraphFin3 {0, 2} {1} := by
  rw [hasUniqueMaxCutPair_iff]
  simp_rw [pathGraphFin3.isMaxCut_iff_cutEdgeCount_eq_maxCutSize]
  decide

/-- Concrete joint instantiation of `isMinOn_generalizedCouplingObj_iff` on `(pathGraphFin3,
quadraticCoupling)`: a phase configuration `θ : Fin 3 → Real.Angle` globally minimizes
`generalizedCouplingObj pathGraphFin3 quadraticCoupling` on `Set.univ` iff it is a uniform circle
shift of `cutAngleConfig {0, 2}`. -/
theorem isMinOn_generalizedCouplingObj_pathGraphFin3_quadraticCoupling_iff
    (θ : Fin 3 → Real.Angle) :
    IsMinOn (generalizedCouplingObj pathGraphFin3 quadraticCoupling) Set.univ θ ↔
      ∃ c : Real.Angle, ∀ i : Fin 3, θ i = cutAngleConfig ({0, 2} : Finset (Fin 3)) i + c :=
  isMinOn_generalizedCouplingObj_iff hasUniqueMaxCutPair_pathGraphFin3
    isOptimalContinuousCoupling_quadraticCoupling θ

end Papers.arxiv_2305_08536
