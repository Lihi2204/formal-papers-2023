module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.Defs
public import Papers.arxiv_2308_00434.Continuity
public import Papers.arxiv_2308_00434.Singleton
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Comonotonicity and Active Regimes in Singleton Congestion Games

This module formalizes the core Section 4 theory of Roberto Cominetti, Valerio Dose, and Marco
Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`),
covering cost ranking regions, cost classes, restricted single-commodity singleton games,
comonotonicity of equilibrium loads within cost classes, active-regime sub-regions, break
points, and active-regime cardinality bounds. Concrete examples and counterexamples live in
`Papers.arxiv_2308_00434.RegimesExamples`.

## Main declarations

- `Papers.arxiv_2308_00434.IsWeakOrder`, `Papers.arxiv_2308_00434.relEquiv`,
  `Papers.arxiv_2308_00434.relStrict`, `Papers.arxiv_2308_00434.IsCostClass`:
  weak orders on commodities, induced indifference and strict orders, and cost classes.
- `Papers.arxiv_2308_00434.CongestionGame.costOrderRegion`,
  `Papers.arxiv_2308_00434.CongestionGame.costOrderRegion_eq_empty_of_singletonResources_subset`,
  `Papers.arxiv_2308_00434.CongestionGame.costClassResources`,
  `Papers.arxiv_2308_00434.CongestionGame.costClassResources_nonempty_of_mem_costOrderRegion`,
  `Papers.arxiv_2308_00434.CongestionGame.costClassGame`,
  `Papers.arxiv_2308_00434.costClassDemand`: cost ranking regions `Γ^≾`, emptiness under
  nested singleton resource sets, cost-class resource sets `R_C`, and the restricted
  single-commodity game `G_C`.
- `Papers.arxiv_2308_00434.CongestionGame.isEquilibriumLoad_costClassGame`,
  `Papers.arxiv_2308_00434.CongestionGame.sum_costClassResources_eq_sum_demand`,
  `Papers.arxiv_2308_00434.CongestionGame.costClassGame_eqCost_eq`,
  `Papers.arxiv_2308_00434.CongestionGame.exists_monotone_of_unique_costClassGame`,
  `Papers.arxiv_2308_00434.CongestionGame.isComonotonic_on_costOrderRegion_of_unique`,
  `Papers.arxiv_2308_00434.CongestionGame.isComonotonic_on_costOrderRegion_of_no_shared_plateau`,
  `Papers.arxiv_2308_00434.CongestionGame.isComonotonic_on_costOrderRegion_of_strictMonoOn`,
  `Papers.arxiv_2308_00434.CongestionGame.strictMono_eqCost_and_active_load_of_strictMonoOn`,
  `Papers.arxiv_2308_00434.CongestionGame.eqLoad_mono_on_costOrderRegion_pair`:
  reduction of equilibrium loads on `R_C` to `G_C`, comonotonicity on `Γ^≾` under uniqueness or
  the no-shared-plateau condition, strict monotonicity on active resources, and same-direction
  cross-class monotonicity.
- `Papers.arxiv_2308_00434.CongestionGame.activeRegimeSubregion`,
  `Papers.arxiv_2308_00434.IsSingleBreakPoint`,
  `Papers.arxiv_2308_00434.CongestionGame.IsSubregionBoundaryPoint`,
  `Papers.arxiv_2308_00434.CongestionGame.exists_isSingleBreakPoint_of_isSubregionBoundaryPoint`,
  `Papers.arxiv_2308_00434.CongestionGame.isSubregionBoundaryPoint_of_isSingleBreakPoint`,
  `Papers.arxiv_2308_00434.CongestionGame.ncard_range_activeRegime_le_prod`,
  `Papers.arxiv_2308_00434.CongestionGame.ncard_range_activeStrategies_le_two_of_card_two`,
  `Papers.arxiv_2308_00434.CongestionGame.ncard_range_activeRegime_le_two_of_two_strategies`:
  active-regime sub-regions, break points, Theorem 12(c), and Remark 17 cardinality bounds.

## Source correspondence

- Section 4: Eqs. (4.1)–(4.2); Definitions 9–10; Theorem 12; Remark 14;
  Remark 15; and Remark 17.

## Formalization Notes

- In Remark 14, strict monotonicity of
  equilibrium loads as `∑_{h ∈ C} μ^h` strictly increases holds for all active resources of `G_C`
  (those with `c_r(0) ≤ eqCost μ₁ h₀`), whereas inactive resources in `R_C` can remain at zero
  load (`remark4_erratum_counterexample` in `RegimesExamples.lean`).
- In Theorem 12(c), the compiled proof establishes the forward
  inclusion (every relative boundary point between active-regime sub-regions inside `Γ^≾` has
  aggregate demand `∑_{h ∈ C} μ^h = m_bar` at a break point `m_bar` of `G_C` for some cost class
  `C`). The reverse inclusion requires local variation of `∑_{h ∈ C} μ'^h` inside `Γ^≾`;
  `thm6CounterexampleGame` in `RegimesExamples.lean` shows that a point `μ₀ ∈ Γ^≾` can lie on a
  break-point hyperplane while `R̂(μ')` is constant across all `μ' ∈ Γ^≾`.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators

/-! ### Weak Orders and Cost Classes -/

/-- A binary relation `rel` on `H` is a weak order (total preorder) if it is transitive and total.
-/
def IsWeakOrder {H : Type*} (rel : H → H → Prop) : Prop :=
  (∀ a b c, rel a b → rel b c → rel a c) ∧ ∀ a b, rel a b ∨ rel b a

theorem isWeakOrder_def {H : Type*} (rel : H → H → Prop) :
    IsWeakOrder rel ↔ (∀ a b c, rel a b → rel b c → rel a c) ∧ ∀ a b, rel a b ∨ rel b a :=
  Iff.rfl

theorem IsWeakOrder.trans {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel)
    {a b c : H} (hab : rel a b) (hbc : rel b c) : rel a c :=
  hrel.1 a b c hab hbc

theorem IsWeakOrder.total {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel) (a b : H) :
    rel a b ∨ rel b a :=
  hrel.2 a b

theorem IsWeakOrder.refl {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel) (a : H) :
    rel a a := by
  rcases hrel.total a a with h | h <;> exact h

/-- The indifference (equivalence) relation `h₁ ~ h₂` associated with `rel`. -/
def relEquiv {H : Type*} (rel : H → H → Prop) (h₁ h₂ : H) : Prop :=
  rel h₁ h₂ ∧ rel h₂ h₁

theorem relEquiv_def {H : Type*} (rel : H → H → Prop) (h₁ h₂ : H) :
    relEquiv rel h₁ h₂ ↔ rel h₁ h₂ ∧ rel h₂ h₁ :=
  Iff.rfl

instance instDecidableRelRelEquiv {H : Type*} (rel : H → H → Prop) [DecidableRel rel] :
    DecidableRel (relEquiv rel) :=
  fun h₁ h₂ ↦ decidable_of_iff (rel h₁ h₂ ∧ rel h₂ h₁) (relEquiv_def rel h₁ h₂).symm

theorem relEquiv_symm {H : Type*} {rel : H → H → Prop} {h₁ h₂ : H} (h : relEquiv rel h₁ h₂) :
    relEquiv rel h₂ h₁ :=
  ⟨h.2, h.1⟩

theorem IsWeakOrder.relEquiv_refl {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel)
    (h : H) : relEquiv rel h h :=
  ⟨hrel.refl h, hrel.refl h⟩

theorem IsWeakOrder.relEquiv_trans {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel)
    {h₁ h₂ h₃ : H} (h₁₂ : relEquiv rel h₁ h₂) (h₂₃ : relEquiv rel h₂ h₃) : relEquiv rel h₁ h₃ :=
  ⟨hrel.trans h₁₂.1 h₂₃.1, hrel.trans h₂₃.2 h₁₂.2⟩

/-- The strict order `h₁ ≺ h₂` (`h₂ ≻ h₁`) associated with `rel`. -/
def relStrict {H : Type*} (rel : H → H → Prop) (h₁ h₂ : H) : Prop :=
  rel h₁ h₂ ∧ ¬ rel h₂ h₁

theorem relStrict_def {H : Type*} (rel : H → H → Prop) (h₁ h₂ : H) :
    relStrict rel h₁ h₂ ↔ rel h₁ h₂ ∧ ¬ rel h₂ h₁ :=
  Iff.rfl

instance instDecidableRelRelStrict {H : Type*} (rel : H → H → Prop) [DecidableRel rel] :
    DecidableRel (relStrict rel) :=
  fun h₁ h₂ ↦ decidable_of_iff (rel h₁ h₂ ∧ ¬ rel h₂ h₁) (relStrict_def rel h₁ h₂).symm

/-- A finite set of commodities `C` is a cost class for `rel` if it is nonempty and consists of
the equivalence class under `relEquiv rel` of some `h₀ ∈ C`. -/
def IsCostClass {H : Type*} (rel : H → H → Prop) (C : Finset H) : Prop :=
  C.Nonempty ∧ ∃ h₀ ∈ C, ∀ h, h ∈ C ↔ relEquiv rel h₀ h

theorem isCostClass_def {H : Type*} (rel : H → H → Prop) (C : Finset H) :
    IsCostClass rel C ↔ C.Nonempty ∧ ∃ h₀ ∈ C, ∀ h, h ∈ C ↔ relEquiv rel h₀ h :=
  Iff.rfl

theorem IsCostClass.mem_iff_relEquiv {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel)
    {C : Finset H} (hC : IsCostClass rel C) {h₁ : H} (hh₁ : h₁ ∈ C) (h₂ : H) :
    h₂ ∈ C ↔ relEquiv rel h₁ h₂ := by
  rcases hC.2 with ⟨h₀, _, hC₀⟩
  have h₀₁ : relEquiv rel h₀ h₁ := (hC₀ h₁).mp hh₁
  rw [hC₀ h₂]
  exact ⟨fun h₀₂ ↦ hrel.relEquiv_trans (relEquiv_symm h₀₁) h₀₂,
    fun h₁₂ ↦ hrel.relEquiv_trans h₀₁ h₁₂⟩

theorem IsCostClass.relEquiv_of_mem {H : Type*} {rel : H → H → Prop} (hrel : IsWeakOrder rel)
    {C : Finset H} (hC : IsCostClass rel C) {h₁ h₂ : H} (hh₁ : h₁ ∈ C) (hh₂ : h₂ ∈ C) :
    relEquiv rel h₁ h₂ :=
  (hC.mem_iff_relEquiv hrel hh₁ h₂).mp hh₂

/-- The equivalence class of `h₀` under `relEquiv rel` as a finite set. -/
def equivCostClass {H : Type*} [Fintype H] (rel : H → H → Prop) [DecidableRel rel] (h₀ : H) :
    Finset H :=
  Finset.univ.filter (fun h ↦ relEquiv rel h₀ h)

theorem mem_equivCostClass_iff {H : Type*} [Fintype H] (rel : H → H → Prop) [DecidableRel rel]
    (h₀ h : H) : h ∈ equivCostClass rel h₀ ↔ relEquiv rel h₀ h := by
  simp [equivCostClass]

theorem IsWeakOrder.isCostClass_equivCostClass {H : Type*} [Fintype H] {rel : H → H → Prop}
    [DecidableRel rel] (hrel : IsWeakOrder rel) (h₀ : H) :
    IsCostClass rel (equivCostClass rel h₀) := by
  have hh₀ : h₀ ∈ equivCostClass rel h₀ :=
    (mem_equivCostClass_iff rel h₀ h₀).mpr (hrel.relEquiv_refl h₀)
  exact ⟨⟨h₀, hh₀⟩, h₀, hh₀, fun h ↦ mem_equivCostClass_iff rel h₀ h⟩

namespace CongestionGame

variable {R H : Type*}

/-! ### Singleton Congestion Game Helpers -/

theorem IsFeasibleFlow.eq_zero_of_demand_zero {G : CongestionGame R H} {μ : H → ℝ}
    {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) {h : H} (hμ : μ h = 0)
    (s : Finset R) : f h s = 0 := by
  classical
  by_cases hs : s ∈ G.strategies h
  · exact le_antisymm ((Finset.single_le_sum (fun s' _ ↦ hf.nonneg h s') hs).trans_eq
      ((hf.sum_eq h).trans hμ)) (hf.nonneg h s)
  · exact hf.eq_zero_of_not_mem hs

theorem IsSingletonGame.strategies_eq_image [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) (h : H) :
    G.strategies h = (G.singletonResources h).image (fun r ↦ {r}) := by
  ext s
  rw [hG.mem_strategies_iff, Finset.mem_image]
  exact ⟨fun ⟨r, hr, hs⟩ ↦ ⟨r, hr, hs.symm⟩, fun ⟨r, hr, hs⟩ ↦ ⟨r, hr, hs.symm⟩⟩

theorem IsSingletonGame.sum_strategies [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) (h : H) (g : Finset R → ℝ) :
    ∑ s ∈ G.strategies h, g s = ∑ r ∈ G.singletonResources h, g {r} := by
  rw [hG.strategies_eq_image h, Finset.sum_image]
  intro r₁ _ r₂ _ h₁₂
  exact Finset.singleton_injective h₁₂

theorem IsSingletonGame.sum_singletonResources_flow_eq [DecidableEq R] {G : CongestionGame R H}
    (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) :
    ∑ r ∈ G.singletonResources h, f h {r} = μ h := by
  rw [← hG.sum_strategies h (f h), hf.sum_eq h]

/-- In a singleton congestion game, a resource `r` is active for commodity `h` at demand `μ` if and
only if `r ∈ G.singletonResources h` and `G.eqResourceCost μ r = G.eqCost μ h`. -/
theorem IsSingletonGame.mem_activeResources_iff [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ : H → ℝ) (h : H) (r : R) :
    r ∈ G.activeResources μ h ↔
      r ∈ G.singletonResources h ∧ G.eqResourceCost μ r = G.eqCost μ h := by
  rw [CongestionGame.mem_activeResources_iff]
  constructor
  · rintro ⟨s, hs, hrs⟩
    rw [G.mem_activeStrategies_iff] at hs
    obtain ⟨r', hr', rfl⟩ := (hG.mem_strategies_iff h s).mp hs.1
    rcases Finset.mem_singleton.mp hrs with rfl
    exact ⟨hr', by simpa using hs.2⟩
  · rintro ⟨hr, heq⟩
    refine ⟨{r}, ?_, Finset.mem_singleton_self r⟩
    rw [G.mem_activeStrategies_iff]
    exact ⟨(hG.singleton_mem_strategies_iff h r).mpr hr, by simpa using heq⟩

theorem IsSingletonGame.activeResources_nonempty [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ : H → ℝ) (h : H) :
    (G.activeResources μ h).Nonempty := by
  obtain ⟨r, hr, heq⟩ := hG.exists_mem_singletonResources_eqResourceCost_eq_eqCost μ h
  exact ⟨r, (hG.mem_activeResources_iff μ h r).mpr ⟨hr, heq⟩⟩

theorem IsSingletonGame.mem_activeResources_of_flow_pos [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {r : R} (hpos : 0 < f h {r}) :
    r ∈ G.activeResources μ h ∧ G.cost r (G.flowLoad f r) = G.eqCost μ h := by
  have hs : ({r} : Finset R) ∈ G.strategies h := by
    by_contra hnot
    linarith [hf.isFeasibleFlow.eq_zero_of_not_mem hnot]
  have hcost : G.cost r (G.flowLoad f r) = G.eqCost μ h := by
    simpa [G.strategyCost_def] using G.strategyCost_eq_eqCost_of_pos hf hs hpos
  exact ⟨(hG.mem_activeResources_iff μ h r).mpr ⟨(hG.singleton_mem_strategies_iff h r).mp hs,
    (G.eqResourceCost_eq_of_isWardropEquilibrium hf r).trans hcost⟩, hcost⟩

/-- In a singleton congestion game, a nonnegative commodity-resource flow table `g : H → R → ℝ`
that vanishes on infeasible resources, sums to `μ h` for each commodity `h`, and satisfies
`G.cost r (x r) ≤ G.cost r' (x r')` whenever `0 < g h r` and `{r'} ∈ G.strategies h` induces an
equilibrium load `x r = ∑ h, g h r`. -/
theorem IsSingletonGame.isEquilibriumLoad_of_table [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {μ : H → ℝ} {x : R → ℝ}
    (g : H → R → ℝ) (hnn : ∀ h r, 0 ≤ g h r) (hvan : ∀ h r, {r} ∉ G.strategies h → g h r = 0)
    (hsum : ∀ h, ∑ r : R, g h r = μ h) (hx : ∀ r, ∑ h : H, g h r = x r)
    (hmin : ∀ h r, 0 < g h r → ∀ r', {r'} ∈ G.strategies h → G.cost r (x r) ≤ G.cost r' (x r')) :
    G.IsEquilibriumLoad μ x := by
  rw [G.isEquilibriumLoad_def]
  let f : H → Finset R → ℝ := fun h s ↦ if s ∈ G.strategies h then ∑ r ∈ s, g h r else 0
  have hf_sing : ∀ h r, f h {r} = g h r := fun h r ↦ by
    dsimp [f]
    split_ifs with hs
    · simp
    · exact (hvan h r hs).symm
  have hf_feas : G.IsFeasibleFlow μ f := by
    rw [G.isFeasibleFlow_def]
    refine ⟨fun h s ↦ ?_, fun h s hs ↦ by simp [f, hs], fun h ↦ ?_⟩
    · dsimp [f]
      split_ifs
      · exact Finset.sum_nonneg fun r _ ↦ hnn h r
      · exact le_rfl
    · rw [hG.sum_strategies h, ← hsum h]
      simp_rw [hf_sing]
      exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
        hvan h r (by simpa [hG.singleton_mem_strategies_iff] using hr)
  have hload : G.flowLoad f = x := by
    ext r
    rw [hG.flowLoad_eq_sum_singleton hf_feas r, ← hx r]
    exact Finset.sum_congr rfl fun h _ ↦ hf_sing h r
  refine ⟨f, ?_, hload⟩
  rw [G.isWardropEquilibrium_def]
  refine ⟨hf_feas, fun h s hs hpos s' hs' ↦ ?_⟩
  obtain ⟨r, _, rfl⟩ := (hG.mem_strategies_iff h s).mp hs
  obtain ⟨r', _, rfl⟩ := (hG.mem_strategies_iff h s').mp hs'
  rw [hf_sing] at hpos
  simpa [G.strategyCost_def, hload] using hmin h r hpos r' hs'

/-! ### Cost Ranking Regions and Cost-Class Resource Sets -/

/-- The cost ranking region `Γ^≾` of demands `μ ≥ 0` that rank the commodities by equilibrium
cost according to `rel`. -/
def costOrderRegion [Fintype H] [DecidableEq R] (G : CongestionGame R H) (rel : H → H → Prop) :
    Set (H → ℝ) :=
  {μ | IsDemand μ ∧ ∀ h h' : H, G.eqCost μ h ≤ G.eqCost μ h' ↔ rel h h'}

theorem costOrderRegion_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) :
    G.costOrderRegion rel =
      {μ | IsDemand μ ∧ ∀ h h' : H, G.eqCost μ h ≤ G.eqCost μ h' ↔ rel h h'} := by rfl

@[simp]
theorem mem_costOrderRegion_iff [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) (μ : H → ℝ) :
    μ ∈ G.costOrderRegion rel ↔
      IsDemand μ ∧ ∀ h h' : H, G.eqCost μ h ≤ G.eqCost μ h' ↔ rel h h' := by rfl

theorem eqCost_eq_iff_relEquiv_of_mem_costOrderRegion [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {rel : H → H → Prop} {μ : H → ℝ} (hμ : μ ∈ G.costOrderRegion rel)
    (h h' : H) : G.eqCost μ h = G.eqCost μ h' ↔ relEquiv rel h h' := by
  rw [le_antisymm_iff, relEquiv_def, hμ.2 h h', hμ.2 h' h]

theorem eqCost_lt_iff_relStrict_of_mem_costOrderRegion [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {rel : H → H → Prop} {μ : H → ℝ} (hμ : μ ∈ G.costOrderRegion rel)
    (h h' : H) : G.eqCost μ h < G.eqCost μ h' ↔ relStrict rel h h' := by
  rw [lt_iff_le_not_ge, relStrict_def, hμ.2 h h', hμ.2 h' h]

theorem IsSingletonGame.eqCost_le_of_singletonResources_subset [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) (μ : H → ℝ) {h h' : H}
    (hsub : G.singletonResources h ⊆ G.singletonResources h') :
    G.eqCost μ h' ≤ G.eqCost μ h := by
  obtain ⟨r, hr, heq⟩ := hG.exists_mem_singletonResources_eqResourceCost_eq_eqCost μ h
  rw [← heq]
  exact hG.eqCost_le_eqResourceCost μ (hsub hr)

/-- Following Definition 10: if `G` is a singleton congestion game and `G.singletonResources h ⊆
G.singletonResources h'` while `relStrict rel h h'`, then the cost ranking region
`G.costOrderRegion rel` is empty. -/
theorem costOrderRegion_eq_empty_of_singletonResources_subset [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} {h h' : H}
    (hsub : G.singletonResources h ⊆ G.singletonResources h') (hstrict : relStrict rel h h') :
    G.costOrderRegion rel = ∅ := by
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hμ
  exact hstrict.2 ((hμ.2 h' h).mp (hG.eqCost_le_of_singletonResources_subset μ hsub))

/-- The subset of resources `R_C = (⋃_{h ∈ C} R^h) \ (⋃_{h' ≻ C} R^{h'})` associated to a cost
class `C`. -/
def costClassResources [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H) : Finset R :=
  (C.biUnion G.singletonResources) \
    ((Finset.univ.filter (fun h' : H ↦ ∀ h ∈ C, relStrict rel h h')).biUnion G.singletonResources)

theorem costClassResources_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H) :
    G.costClassResources rel C =
      (C.biUnion G.singletonResources) \
        ((Finset.univ.filter (fun h' : H ↦ ∀ h ∈ C, relStrict rel h h')).biUnion
          G.singletonResources) := by rfl

@[simp]
theorem mem_costClassResources_iff [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H) (r : R) :
    r ∈ G.costClassResources rel C ↔
      (∃ h ∈ C, r ∈ G.singletonResources h) ∧
        ¬ ∃ h' : H, (∀ h ∈ C, relStrict rel h h') ∧ r ∈ G.singletonResources h' := by
  simp [costClassResources]

theorem IsSingletonGame.activeResources_subset_costClassResources [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    {C : Finset H} {μ : H → ℝ} (hμ : μ ∈ G.costOrderRegion rel) {h : H} (hh : h ∈ C) :
    G.activeResources μ h ⊆ G.costClassResources rel C := by
  intro r hr
  rw [hG.mem_activeResources_iff] at hr
  rw [G.mem_costClassResources_iff]
  refine ⟨⟨h, hh, hr.1⟩, fun ⟨h', hh', hr'⟩ ↦ ?_⟩
  have hlt := (eqCost_lt_iff_relStrict_of_mem_costOrderRegion hμ h h').mpr (hh' h hh)
  linarith [hG.eqCost_le_eqResourceCost μ hr', hr.2]

/-- If `G` is a singleton congestion game, `C` is a cost class for `rel`, and
`μ ∈ G.costOrderRegion rel`, then `G.costClassResources rel C` is nonempty. -/
theorem costClassResources_nonempty_of_mem_costOrderRegion [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ} (hμ : μ ∈ G.costOrderRegion rel) :
    (G.costClassResources rel C).Nonempty := by
  rcases hC.1 with ⟨h₀, hh₀⟩
  exact (hG.activeResources_nonempty μ h₀).mono
    (hG.activeResources_subset_costClassResources hμ hh₀)

end CongestionGame

/-- The aggregate demand `μ_C = ∑_{h ∈ C} μ^h` of a cost class `C` viewed as a single-commodity
demand vector on `Unit`. -/
def costClassDemand {H : Type*} (C : Finset H) (μ : H → ℝ) : Unit → ℝ :=
  fun _ ↦ ∑ h ∈ C, μ h

theorem costClassDemand_def {H : Type*} (C : Finset H) (μ : H → ℝ) :
    costClassDemand C μ = fun _ ↦ ∑ h ∈ C, μ h := by
  rfl

@[simp]
theorem costClassDemand_apply {H : Type*} (C : Finset H) (μ : H → ℝ) (u : Unit) :
    costClassDemand C μ u = ∑ h ∈ C, μ h := by
  rfl

theorem IsDemand.costClassDemand {H : Type*} {μ : H → ℝ} (hμ : IsDemand μ) (C : Finset H) :
    IsDemand (costClassDemand C μ) :=
  (isDemand_def _).mpr fun _ ↦ Finset.sum_nonneg fun h _ ↦ hμ.nonneg h

namespace CongestionGame

variable {R H : Type*}

/-- The restricted single-commodity singleton congestion game `G_C` on the resource set
`G.costClassResources rel C`. -/
def costClassGame [Fintype H] [DecidableEq R] (G : CongestionGame R H) (rel : H → H → Prop)
    [DecidableRel rel] (C : Finset H) (hne : (G.costClassResources rel C).Nonempty) :
    CongestionGame {r : R // r ∈ G.costClassResources rel C} Unit where
  cost r x := G.cost r.1 x
  cost_continuousOn r := G.cost_continuousOn r.1
  cost_monotoneOn r := G.cost_monotoneOn r.1
  cost_nonneg r _ hx := G.cost_nonneg r.1 hx
  strategies _ :=
    (Finset.univ : Finset {r : R // r ∈ G.costClassResources rel C}).image (fun r ↦ {r})
  strategies_nonempty _ := by
    rcases hne with ⟨r, hr⟩
    exact ⟨{⟨r, hr⟩}, Finset.mem_image_of_mem _
      (Finset.mem_univ (⟨r, hr⟩ : {r : R // r ∈ G.costClassResources rel C}))⟩
  strategy_nonempty _ s hs := by
    rw [Finset.mem_image] at hs
    rcases hs with ⟨r, _, rfl⟩
    exact Finset.singleton_nonempty r

@[simp]
theorem costClassGame_cost [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H)
    (hne : (G.costClassResources rel C).Nonempty)
    (r : {r : R // r ∈ G.costClassResources rel C}) (x : ℝ) :
    (G.costClassGame rel C hne).cost r x = G.cost r.1 x := by rfl

@[simp]
theorem costClassGame_strategies [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H)
    (hne : (G.costClassResources rel C).Nonempty) (u : Unit) :
    (G.costClassGame rel C hne).strategies u =
      (Finset.univ : Finset {r : R // r ∈ G.costClassResources rel C}).image
        (fun r ↦ {r}) := by rfl

theorem isSingletonGame_costClassGame [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H)
    (hne : (G.costClassResources rel C).Nonempty) :
    (G.costClassGame rel C hne).IsSingletonGame := by
  rw [isSingletonGame_def]
  intro _ s hs
  rw [costClassGame_strategies, Finset.mem_image] at hs
  rcases hs with ⟨r, _, rfl⟩
  exact Finset.card_singleton r

@[simp]
theorem singletonResources_costClassGame [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) [DecidableRel rel] (C : Finset H)
    (hne : (G.costClassResources rel C).Nonempty) :
    (G.costClassGame rel C hne).singletonResources () = Finset.univ := by
  ext r
  rw [← (G.isSingletonGame_costClassGame rel C hne).singleton_mem_strategies_iff]
  simp

/-! ### Single-Commodity Full-Singleton Game Characterizations -/

/-- A single-commodity congestion game `G₀` on `R₀` is a full-singleton game if its strategy set
is the family of all singletons `{r}` for `r ∈ R₀`. -/
def IsFullSingletonSingleGame {R₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    (G₀ : CongestionGame R₀ Unit) : Prop :=
  G₀.strategies () = (Finset.univ : Finset R₀).image (fun r ↦ {r})

theorem isFullSingletonSingleGame_def {R₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    (G₀ : CongestionGame R₀ Unit) :
    G₀.IsFullSingletonSingleGame ↔
      G₀.strategies () = (Finset.univ : Finset R₀).image (fun r ↦ {r}) :=
  Iff.rfl

theorem IsFullSingletonSingleGame.isSingletonGame {R₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame) :
    G₀.IsSingletonGame := by
  rw [isSingletonGame_def]
  intro ⟨⟩ s hs
  rw [hG₀, Finset.mem_image] at hs
  rcases hs with ⟨r, _, rfl⟩
  exact Finset.card_singleton r

@[simp]
theorem IsFullSingletonSingleGame.singletonResources_eq_univ {R₀ : Type*} [Fintype R₀]
    [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame) :
    G₀.singletonResources () = Finset.univ := by
  ext r
  rw [← hG₀.isSingletonGame.singleton_mem_strategies_iff, hG₀]
  simp

theorem isFullSingletonSingleGame_costClassGame [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (rel : H → H → Prop) [DecidableRel rel] (C : Finset H)
    (hne : (G.costClassResources rel C).Nonempty) :
    (G.costClassGame rel C hne).IsFullSingletonSingleGame := by rfl

/-- Characterization of equilibrium load profiles in a single-commodity full-singleton game `G₀`:
a load vector `y : R₀ → ℝ` is an equilibrium load for demand `m` if and only if `y ≥ 0`,
`∑ r, y r = m ()`, and every resource `r` with `y r > 0` minimizes `G₀.cost r (y r)`. -/
theorem IsFullSingletonSingleGame.isEquilibriumLoad_iff {R₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame) (m : Unit → ℝ)
    (y : R₀ → ℝ) :
    G₀.IsEquilibriumLoad m y ↔
      (∀ r, 0 ≤ y r) ∧ (∑ r : R₀, y r = m ()) ∧
        ∀ r, 0 < y r → ∀ r', G₀.cost r (y r) ≤ G₀.cost r' (y r') := by
  have hsing := hG₀.isSingletonGame
  constructor
  · intro hy
    rcases (G₀.isEquilibriumLoad_def m y).mp hy with ⟨f, hf, rfl⟩
    have hload : ∀ r, G₀.flowLoad f r = f () {r} := fun r ↦ by
      simpa using hsing.flowLoad_eq_sum_singleton hf.isFeasibleFlow r
    refine ⟨fun r ↦ hf.isFeasibleFlow.flowLoad_nonneg r, ?_, ?_⟩
    · simp_rw [hload]
      simpa [hG₀.singletonResources_eq_univ] using
        hsing.sum_singletonResources_flow_eq hf.isFeasibleFlow ()
    · intro r hpos r'
      rw [hload r] at hpos
      have hr : ({r} : Finset R₀) ∈ G₀.strategies () := by rw [hG₀]; simp
      have hr' : ({r'} : Finset R₀) ∈ G₀.strategies () := by rw [hG₀]; simp
      simpa [G₀.strategyCost_def] using hf.strategyCost_le hr hpos hr'
  · rintro ⟨hnonneg, hsum, hmin⟩
    exact hsing.isEquilibriumLoad_of_table (fun _ r ↦ y r) (fun _ r ↦ hnonneg r)
      (fun ⟨⟩ r hs ↦ False.elim (hs (by rw [hG₀]; simp)))
      (fun ⟨⟩ ↦ hsum) (fun r ↦ by simp) (fun ⟨⟩ r hpos r' _ ↦ hmin r hpos r')

theorem IsFullSingletonSingleGame.cost_eq_eqCost_of_pos {R₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame) {m : Unit → ℝ}
    {y : R₀ → ℝ} (hy : G₀.IsEquilibriumLoad m y) :
    (∀ r, G₀.eqCost m () ≤ G₀.cost r (y r)) ∧
      (∀ r, 0 < y r → G₀.cost r (y r) = G₀.eqCost m ()) := by
  have hsing := hG₀.isSingletonGame
  have hres : ∀ r, G₀.eqResourceCost m r = G₀.cost r (y r) :=
    G₀.eqResourceCost_eq_of_isEquilibriumLoad hy
  have hle : ∀ r, G₀.eqCost m () ≤ G₀.cost r (y r) := fun r ↦ by
    rw [← hres r]
    exact hsing.eqCost_le_eqResourceCost m (by simp [hG₀.singletonResources_eq_univ])
  refine ⟨hle, fun r hpos ↦ le_antisymm ?_ (hle r)⟩
  obtain ⟨r₀, _, heq₀⟩ := hsing.exists_mem_singletonResources_eqResourceCost_eq_eqCost m ()
  rw [← heq₀, hres r₀]
  exact ((hG₀.isEquilibriumLoad_iff m y).mp hy).2.2 r hpos r₀

theorem IsFullSingletonSingleGame.mem_activeResources_iff {R₀ : Type*} [Fintype R₀]
    [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame)
    (m : Unit → ℝ) (r : R₀) :
    r ∈ G₀.activeResources m () ↔ G₀.eqResourceCost m r = G₀.eqCost m () := by
  rw [hG₀.isSingletonGame.mem_activeResources_iff, hG₀.singletonResources_eq_univ]
  simp

theorem IsFullSingletonSingleGame.mem_activeResources_iff_cost_zero_le {R₀ : Type*} [Fintype R₀]
    [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame)
    {m : Unit → ℝ} (hm : IsDemand m) (r : R₀) :
    r ∈ G₀.activeResources m () ↔ G₀.cost r 0 ≤ G₀.eqCost m () := by
  rw [hG₀.mem_activeResources_iff]
  have hy : G₀.IsEquilibriumLoad m (G₀.eqLoad m) := G₀.isEquilibriumLoad_eqLoad hm
  have hcost := hG₀.cost_eq_eqCost_of_pos hy
  constructor
  · intro hact
    rw [← hact, G₀.eqResourceCost_def]
    exact G₀.cost_le_cost_of_le r le_rfl (G₀.eqLoad_nonneg m r)
  · intro hle
    rcases eq_or_lt_of_le (G₀.eqLoad_nonneg m r) with hzero | hpos
    · exact le_antisymm (by simpa [G₀.eqResourceCost_def, ← hzero] using hle)
        (by simpa [G₀.eqResourceCost_def] using hcost.1 r)
    · simpa [G₀.eqResourceCost_def] using hcost.2 r hpos

theorem IsFullSingletonSingleGame.mem_activeResources_iff_of_isEquilibriumLoad {R₀ : Type*}
    [Fintype R₀] [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit}
    (hG₀ : G₀.IsFullSingletonSingleGame) {m : Unit → ℝ} {y : R₀ → ℝ}
    (hy : G₀.IsEquilibriumLoad m y) {r₀ : R₀} (hpos : 0 < y r₀) (r : R₀) :
    r ∈ G₀.activeResources m () ↔ G₀.cost r (y r) = G₀.cost r₀ (y r₀) := by
  rw [hG₀.mem_activeResources_iff, G₀.eqResourceCost_eq_of_isEquilibriumLoad hy r,
    (hG₀.cost_eq_eqCost_of_pos hy).2 r₀ hpos]

theorem IsFullSingletonSingleGame.mem_activeResources_iff_of_min {R₀ : Type*} [Fintype R₀]
    [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame)
    {m : Unit → ℝ} {y : R₀ → ℝ} (hy : G₀.IsEquilibriumLoad m y) {r₀ : R₀}
    (hmin : ∀ r, G₀.cost r₀ (y r₀) ≤ G₀.cost r (y r)) (r : R₀) :
    r ∈ G₀.activeResources m () ↔ G₀.cost r (y r) = G₀.cost r₀ (y r₀) := by
  have hsing := hG₀.isSingletonGame
  have hres := G₀.eqResourceCost_eq_of_isEquilibriumLoad hy
  have heq : G₀.eqCost m () = G₀.cost r₀ (y r₀) := by
    apply le_antisymm
    · rw [← hres r₀]
      exact hsing.eqCost_le_eqResourceCost m (by simp [hG₀.singletonResources_eq_univ])
    · obtain ⟨r₁, _, heq₁⟩ := hsing.exists_mem_singletonResources_eqResourceCost_eq_eqCost m ()
      rw [← heq₁, hres r₁]
      exact hmin r₁
  rw [hG₀.mem_activeResources_iff, hres r, heq]

/-- In a single-commodity full-singleton game `G₀`, if `m₁ () ≤ m₂ ()` and `y₁` is the unique
equilibrium load at `m₁` while `y₂` is an equilibrium load at `m₂`, then `y₁ r ≤ y₂ r` for every
resource `r`. -/
theorem IsFullSingletonSingleGame.le_of_isEquilibriumLoad_of_unique {R₀ : Type*} [Fintype R₀]
    [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit} (hG₀ : G₀.IsFullSingletonSingleGame)
    {m₁ m₂ : Unit → ℝ} {y₁ y₂ : R₀ → ℝ} (hy₁ : G₀.IsEquilibriumLoad m₁ y₁)
    (hy₂ : G₀.IsEquilibriumLoad m₂ y₂) (hm : m₁ () ≤ m₂ ())
    (huniq₁ : ∀ y', G₀.IsEquilibriumLoad m₁ y' → y' = y₁) (r : R₀) :
    y₁ r ≤ y₂ r := by
  have h₁ := (hG₀.isEquilibriumLoad_iff m₁ y₁).mp hy₁
  have h₂ := (hG₀.isEquilibriumLoad_iff m₂ y₂).mp hy₂
  have hc₁ := hG₀.cost_eq_eqCost_of_pos hy₁
  have hc₂ := hG₀.cost_eq_eqCost_of_pos hy₂
  rcases lt_trichotomy (G₀.eqCost m₁ ()) (G₀.eqCost m₂ ()) with hlt | heq | hgt
  · rcases eq_or_lt_of_le (h₁.1 r) with hzero | hpos
    · rw [← hzero]; exact h₂.1 r
    · by_contra! hry
      linarith [G₀.cost_le_cost_of_le r (h₂.1 r) hry.le, hc₁.2 r hpos, hc₂.1 r]
  · by_contra! hry
    let z : R₀ → ℝ := fun r' ↦ min (y₁ r') (y₂ r')
    have hz_nonneg : ∀ r', 0 ≤ z r' := fun r' ↦ le_min (h₁.1 r') (h₂.1 r')
    have hz_le₁ : ∀ r', z r' ≤ y₁ r' := fun r' ↦ min_le_left _ _
    have hz_le₂ : ∀ r', z r' ≤ y₂ r' := fun r' ↦ min_le_right _ _
    have hsum_z_lt₁ : ∑ r' : R₀, z r' < m₁ () := by
      rw [← h₁.2.1]
      exact Finset.sum_lt_sum (fun r' _ ↦ hz_le₁ r') ⟨r, Finset.mem_univ r, by simp [z, hry]⟩
    have hsum_z_lt₂ : ∑ r' : R₀, z r' < m₂ () := hsum_z_lt₁.trans_le hm
    let t : ℝ := (m₁ () - ∑ r' : R₀, z r') / (m₂ () - ∑ r' : R₀, z r')
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsum_z_lt₁.le) (sub_nonneg.mpr hsum_z_lt₂.le)
    have ht₁ : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hsum_z_lt₂)).mpr (by linarith)
    let y₁' : R₀ → ℝ := fun r' ↦ (1 - t) * z r' + t * y₂ r'
    have hy₁'_ge_z : ∀ r', z r' ≤ y₁' r' := fun r' ↦ by
      have : y₁' r' - z r' = t * (y₂ r' - z r') := by dsimp [y₁']; ring
      nlinarith [hz_le₂ r']
    have hy₁'_le_y₂ : ∀ r', y₁' r' ≤ y₂ r' := fun r' ↦ by
      have : y₂ r' - y₁' r' = (1 - t) * (y₂ r' - z r') := by dsimp [y₁']; ring
      nlinarith [hz_le₂ r']
    have hcost_z : ∀ r', G₀.eqCost m₁ () ≤ G₀.cost r' (z r') := fun r' ↦ by
      rcases min_cases (y₁ r') (y₂ r') with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [show z r' = y₁ r' from hmin]; exact hc₁.1 r'
      · rw [show z r' = y₂ r' from hmin, heq]; exact hc₂.1 r'
    have hcost_y₁'_ge : ∀ r', G₀.eqCost m₁ () ≤ G₀.cost r' (y₁' r') := fun r' ↦
      (hcost_z r').trans (G₀.cost_le_cost_of_le r' (hz_nonneg r') (hy₁'_ge_z r'))
    have hy₁'_eq : G₀.IsEquilibriumLoad m₁ y₁' := by
      rw [hG₀.isEquilibriumLoad_iff]
      refine ⟨fun r' ↦ (hz_nonneg r').trans (hy₁'_ge_z r'), ?_, ?_⟩
      · dsimp [y₁', t]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₂.2.1]
        have hpos : m₂ () - ∑ r' : R₀, z r' ≠ 0 := (sub_pos.mpr hsum_z_lt₂).ne'
        field_simp [hpos]
        ring
      · intro r₁ hpos₁ r₂
        have hy₂_pos : 0 < y₂ r₁ := hpos₁.trans_le (hy₁'_le_y₂ r₁)
        have hcost_le : G₀.cost r₁ (y₁' r₁) ≤ G₀.eqCost m₁ () :=
          (G₀.cost_le_cost_of_le r₁ ((hz_nonneg r₁).trans (hy₁'_ge_z r₁))
            (hy₁'_le_y₂ r₁)).trans_eq ((hc₂.2 r₁ hy₂_pos).trans heq.symm)
        exact hcost_le.trans (hcost_y₁'_ge r₂)
    have hy₁'r : y₁' r = y₂ r := by
      dsimp [y₁']
      rw [show z r = y₂ r from min_eq_right hry.le]
      ring
    have : y₂ r = y₁ r := by
      rw [← hy₁'r, huniq₁ y₁' hy₁'_eq]
    linarith
  · have hle_all : ∀ r', y₂ r' ≤ y₁ r' := fun r' ↦ by
      rcases eq_or_lt_of_le (h₂.1 r') with hzero | hpos
      · rw [← hzero]; exact h₁.1 r'
      · by_contra! hry
        linarith [G₀.cost_le_cost_of_le r' (h₁.1 r') hry.le, hc₂.2 r' hpos, hc₁.1 r']
    have hsum_eq : ∑ r' : R₀, y₂ r' = ∑ r' : R₀, y₁ r' :=
      le_antisymm (Finset.sum_le_sum fun r' _ ↦ hle_all r') (by linarith [h₁.2.1, h₂.2.1])
    exact ((Finset.sum_eq_sum_iff_of_le fun r' _ ↦ hle_all r').mp hsum_eq r
      (Finset.mem_univ r)).symm.le

/-! ### Theorem 12(a)–(b): Single-Commodity Reduction and Comonotonicity on Cost Classes -/

private theorem flow_vanishes_off_costClassResources [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) :
    (∀ h ∈ C, ∀ r ∉ G.costClassResources rel C, f h {r} = 0) ∧
      (∀ h' ∉ C, ∀ r ∈ G.costClassResources rel C, f h' {r} = 0) := by
  constructor
  · intro h hh r hr
    by_contra hne
    have hpos := lt_of_le_of_ne (hf.isFeasibleFlow.nonneg h {r}) (Ne.symm hne)
    exact hr (hG.activeResources_subset_costClassResources hμ hh
      (hG.mem_activeResources_of_flow_pos hf hpos).1)
  · intro h' hh' r hr
    by_contra hne
    have hpos := lt_of_le_of_ne (hf.isFeasibleFlow.nonneg h' {r}) (Ne.symm hne)
    have hact' :=
      (hG.mem_activeResources_iff μ h' r).mp (hG.mem_activeResources_of_flow_pos hf hpos).1
    rcases (G.mem_costClassResources_iff rel C r).mp hr with ⟨⟨h₁, hh₁, hrh₁⟩, hnot⟩
    refine hnot ⟨h', fun h hh ↦ ?_, hact'.1⟩
    have heq₁ : G.eqCost μ h = G.eqCost μ h₁ :=
      (eqCost_eq_iff_relEquiv_of_mem_costOrderRegion hμ h h₁).mpr (hC.relEquiv_of_mem hrel hh hh₁)
    have hle₁ : G.eqCost μ h₁ ≤ G.eqCost μ h' := by
      rw [← hact'.2]
      exact hG.eqCost_le_eqResourceCost μ hrh₁
    have hne₁ : G.eqCost μ h₁ ≠ G.eqCost μ h' := fun heq' ↦
      hh' ((hC.mem_iff_relEquiv hrel hh₁ h').mpr
        ((eqCost_eq_iff_relEquiv_of_mem_costOrderRegion hμ h₁ h').mp heq'))
    exact (eqCost_lt_iff_relStrict_of_mem_costOrderRegion hμ h h').mp
      (heq₁.trans_lt (lt_of_le_of_ne hle₁ hne₁))

/-- For any demand `μ ∈ G.costOrderRegion rel`, cost class `C`, and equilibrium load `x` of
`(G, μ)`, the total load on `G.costClassResources rel C` equals the aggregate demand
`∑ h ∈ C, μ h`. -/
theorem sum_costClassResources_eq_sum_demand [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x) :
    ∑ r ∈ G.costClassResources rel C, x r = ∑ h ∈ C, μ h := by
  classical
  rcases (G.isEquilibriumLoad_def μ x).mp hx with ⟨f, hf, rfl⟩
  have hvan := flow_vanishes_off_costClassResources hG hrel hC hμ hf
  have hload_on : ∀ r ∈ G.costClassResources rel C, G.flowLoad f r = ∑ h ∈ C, f h {r} :=
    fun r hr ↦ by
      rw [hG.flowLoad_eq_sum_singleton hf.isFeasibleFlow r]
      exact (Finset.sum_subset (Finset.subset_univ C) fun h' _ hh' ↦ hvan.2 h' hh' r hr).symm
  calc
    ∑ r ∈ G.costClassResources rel C, G.flowLoad f r
      = ∑ r ∈ G.costClassResources rel C, ∑ h ∈ C, f h {r} := Finset.sum_congr rfl hload_on
    _ = ∑ h ∈ C, ∑ r ∈ G.costClassResources rel C, f h {r} := Finset.sum_comm
    _ = ∑ h ∈ C, μ h := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [← hG.sum_singletonResources_flow_eq hf.isFeasibleFlow h]
      have h1 : ∑ r ∈ G.costClassResources rel C, f h {r} =
          ∑ r ∈ G.costClassResources rel C ∪ G.singletonResources h, f h {r} :=
        Finset.sum_subset Finset.subset_union_left fun r _ hr ↦ hvan.1 h hh r hr
      have h2 : ∑ r ∈ G.singletonResources h, f h {r} =
          ∑ r ∈ G.costClassResources rel C ∪ G.singletonResources h, f h {r} :=
        Finset.sum_subset Finset.subset_union_right fun r _ hr ↦
          hf.isFeasibleFlow.eq_zero_of_not_mem (by simpa [hG.singleton_mem_strategies_iff] using hr)
      exact h1.trans h2.symm

/-- Theorem 12(a): For every `μ ∈ G.costOrderRegion rel` and every equilibrium load `x` of `(G, μ)`,
the restriction `fun r ↦ x r.1` to `G.costClassResources rel C` is an equilibrium load of the
single-commodity game `G.costClassGame rel C hne` with aggregate demand `costClassDemand C μ`. -/
theorem isEquilibriumLoad_costClassGame [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x) :
    (G.costClassGame rel C hne).IsEquilibriumLoad (costClassDemand C μ) (fun r ↦ x r.1) := by
  cases nonempty_fintype R
  rw [(G.isFullSingletonSingleGame_costClassGame rel C hne).isEquilibriumLoad_iff]
  refine ⟨fun r ↦ hx.nonneg r.1, ?_, ?_⟩
  · simp_rw [costClassDemand_apply, ← G.sum_costClassResources_eq_sum_demand hG hrel hC hμ hx]
    exact Finset.sum_attach (G.costClassResources rel C) x
  · rintro ⟨r, hr⟩ hpos ⟨r', hr'⟩
    rcases (G.isEquilibriumLoad_def μ x).mp hx with ⟨f, hf, rfl⟩
    have hvan := flow_vanishes_off_costClassResources hG hrel hC hμ hf
    have hload : G.flowLoad f r = ∑ h ∈ C, f h {r} := by
      rw [hG.flowLoad_eq_sum_singleton hf.isFeasibleFlow r]
      exact (Finset.sum_subset (Finset.subset_univ C) fun h' _ hh' ↦ hvan.2 h' hh' r hr).symm
    rw [hload] at hpos
    obtain ⟨h₁, hh₁, hpos₁⟩ : ∃ h₁ ∈ C, 0 < f h₁ {r} := by
      by_contra! hle
      exact not_lt_of_ge (Finset.sum_nonpos hle) hpos
    have hcost₁ := (hG.mem_activeResources_of_flow_pos hf hpos₁).2
    rcases (G.mem_costClassResources_iff rel C r').mp hr' with ⟨⟨h₂, hh₂, hr'₂⟩, _⟩
    have heq₁₂ := (eqCost_eq_iff_relEquiv_of_mem_costOrderRegion hμ h₁ h₂).mpr
      (hC.relEquiv_of_mem hrel hh₁ hh₂)
    have hle₂ : G.eqCost μ h₂ ≤ G.cost r' (G.flowLoad f r') := by
      rw [← G.eqResourceCost_eq_of_isWardropEquilibrium hf r']
      exact hG.eqCost_le_eqResourceCost μ hr'₂
    simp only [costClassGame_cost]
    linarith

theorem costClassGame_eqResourceCost_eq [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    (r : {r : R // r ∈ G.costClassResources rel C}) :
    (G.costClassGame rel C hne).eqResourceCost (costClassDemand C μ) r =
      G.eqResourceCost μ r.1 := by
  have hy := G.isEquilibriumLoad_costClassGame hG hrel hC hμ hne (G.isEquilibriumLoad_eqLoad hμ.1)
  rw [(G.costClassGame rel C hne).eqResourceCost_eq_of_isEquilibriumLoad hy r, costClassGame_cost,
    G.eqResourceCost_def]

/-- On `G.costOrderRegion rel`, the equilibrium cost of `G.costClassGame rel C hne` at
`costClassDemand C μ` coincides with `G.eqCost μ h` for every commodity `h ∈ C`. -/
theorem costClassGame_eqCost_eq [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    {h : H} (hh : h ∈ C) :
    (G.costClassGame rel C hne).eqCost (costClassDemand C μ) () = G.eqCost μ h := by
  have hfull := G.isFullSingletonSingleGame_costClassGame rel C hne
  apply le_antisymm
  · obtain ⟨r₀, hr₀⟩ := hG.activeResources_nonempty μ h
    have hr₀_C := hG.activeResources_subset_costClassResources hμ hh hr₀
    calc
      (G.costClassGame rel C hne).eqCost (costClassDemand C μ) ()
        ≤ (G.costClassGame rel C hne).eqResourceCost (costClassDemand C μ) ⟨r₀, hr₀_C⟩ :=
          hfull.isSingletonGame.eqCost_le_eqResourceCost _ (by simp)
      _ = G.eqCost μ h :=
          (G.costClassGame_eqResourceCost_eq hG hrel hC hμ hne ⟨r₀, hr₀_C⟩).trans
            ((hG.mem_activeResources_iff μ h r₀).mp hr₀).2
  · obtain ⟨r, _, heq⟩ :=
      hfull.isSingletonGame.exists_mem_singletonResources_eqResourceCost_eq_eqCost
        (costClassDemand C μ) ()
    rw [← heq, G.costClassGame_eqResourceCost_eq hG hrel hC hμ hne r]
    rcases (G.mem_costClassResources_iff rel C r.1).mp r.2 with ⟨⟨h', hh', hr'⟩, _⟩
    rw [(eqCost_eq_iff_relEquiv_of_mem_costOrderRegion hμ h h').mpr
      (hC.relEquiv_of_mem hrel hh hh')]
    exact hG.eqCost_le_eqResourceCost μ hr'

/-- Theorem 12(b), functional form: If `G.costClassGame rel C hne` has a unique equilibrium load
for each nonnegative demand, then for any family of equilibrium loads `x μ` on
`G.costOrderRegion rel`, the resource loads on `G.costClassResources rel C` are nondecreasing
functions of the aggregate demand `∑ h ∈ C, μ h`. -/
theorem exists_monotone_of_unique_costClassGame [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C)
    (hne : (G.costClassResources rel C).Nonempty)
    (huniq : ∀ m : Unit → ℝ, IsDemand m → ∀ y₁ y₂,
      (G.costClassGame rel C hne).IsEquilibriumLoad m y₁ →
      (G.costClassGame rel C hne).IsEquilibriumLoad m y₂ → y₁ = y₂)
    {x : (H → ℝ) → R → ℝ} (hx : ∀ μ ∈ G.costOrderRegion rel, G.IsEquilibriumLoad μ (x μ)) :
    ∃ F : {r : R // r ∈ G.costClassResources rel C} → ℝ → ℝ,
      (∀ r, Monotone (F r)) ∧
      ∀ μ ∈ G.costOrderRegion rel,
        ∀ r : {r : R // r ∈ G.costClassResources rel C}, x μ r.1 = F r (∑ h ∈ C, μ h) := by
  cases nonempty_fintype R
  let G_C := G.costClassGame rel C hne
  have hfull : G_C.IsFullSingletonSingleGame := G.isFullSingletonSingleGame_costClassGame rel C hne
  let F : {r : R // r ∈ G.costClassResources rel C} → ℝ → ℝ :=
    fun r z ↦ if 0 ≤ z then G_C.eqLoad (fun _ ↦ z) r else 0
  refine ⟨F, ?_, ?_⟩
  · intro r z₁ z₂ hz
    dsimp [F]
    split_ifs with h₁ h₂ h₂
    · have hm₁ : IsDemand (fun _ : Unit ↦ z₁) := (isDemand_def _).mpr fun _ ↦ h₁
      have hm₂ : IsDemand (fun _ : Unit ↦ z₂) := (isDemand_def _).mpr fun _ ↦ h₂
      exact hfull.le_of_isEquilibriumLoad_of_unique (G_C.isEquilibriumLoad_eqLoad hm₁)
        (G_C.isEquilibriumLoad_eqLoad hm₂) hz
        (fun y' hy' ↦ huniq _ hm₁ y' _ hy' (G_C.isEquilibriumLoad_eqLoad hm₁)) r
    · exact False.elim (h₂ (h₁.trans hz))
    · exact G_C.eqLoad_nonneg (fun _ ↦ z₂) r
    · exact le_rfl
  · intro μ hμ r
    have hsum_nonneg : 0 ≤ ∑ h ∈ C, μ h := Finset.sum_nonneg fun h _ ↦ hμ.1.nonneg h
    have hm : IsDemand (costClassDemand C μ) := hμ.1.costClassDemand C
    have hy₁ := G.isEquilibriumLoad_costClassGame hG hrel hC hμ hne (hx μ hμ)
    have hy₂ := G_C.isEquilibriumLoad_eqLoad hm
    have heq := congr_fun (huniq (costClassDemand C μ) hm _ _ hy₁ hy₂) r
    dsimp [F]
    split_ifs
    exact heq

/-- Theorem 12(b), comonotonicity form: If `G.costClassGame rel C hne` has a unique equilibrium
load for each nonnegative demand, then for any family of equilibrium loads `x μ` on
`G.costOrderRegion rel`, the resource loads on `G.costClassResources rel C` are comonotonic on
`G.costOrderRegion rel`. -/
theorem isComonotonic_on_costOrderRegion_of_unique [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C)
    (hne : (G.costClassResources rel C).Nonempty)
    (huniq : ∀ m : Unit → ℝ, IsDemand m → ∀ y₁ y₂,
      (G.costClassGame rel C hne).IsEquilibriumLoad m y₁ →
      (G.costClassGame rel C hne).IsEquilibriumLoad m y₂ → y₁ = y₂)
    {x : (H → ℝ) → R → ℝ} (hx : ∀ μ ∈ G.costOrderRegion rel, G.IsEquilibriumLoad μ (x μ)) :
    IsComonotonic
      (fun (r : {r : R // r ∈ G.costClassResources rel C}) (μ : G.costOrderRegion rel) ↦
        x μ.1 r.1) := by
  cases nonempty_fintype R
  rw [isComonotonic_iff_exists_monotone_sum]
  obtain ⟨F, hF, hFeq⟩ := G.exists_monotone_of_unique_costClassGame hG hrel hC hne huniq hx
  refine ⟨F, hF, fun r ⟨μ, hμ⟩ ↦ ?_⟩
  have hsum : (∑ r' : {r : R // r ∈ G.costClassResources rel C}, x μ r'.1) = ∑ h ∈ C, μ h := by
    change ∑ r' ∈ (G.costClassResources rel C).attach, x μ r'.1 = ∑ h ∈ C, μ h
    rw [Finset.sum_attach (G.costClassResources rel C) (x μ)]
    exact G.sum_costClassResources_eq_sum_demand hG hrel hC hμ (hx μ hμ)
  rw [hsum]
  exact hFeq μ hμ r

/-- Remark 14: When all resource cost functions are strictly increasing on `[0, ∞)`, the
equilibrium loads on `G.costClassResources rel C` are comonotonic on `G.costOrderRegion rel`. -/
theorem isComonotonic_on_costOrderRegion_of_strictMonoOn [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0)) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C)
    (hne : (G.costClassResources rel C).Nonempty) {x : (H → ℝ) → R → ℝ}
    (hx : ∀ μ ∈ G.costOrderRegion rel, G.IsEquilibriumLoad μ (x μ)) :
    IsComonotonic
      (fun (r : {r : R // r ∈ G.costClassResources rel C}) (μ : G.costOrderRegion rel) ↦
        x μ.1 r.1) :=
  G.isComonotonic_on_costOrderRegion_of_unique hG hrel hC hne
    (fun _ _ _ _ hy₁ hy₂ ↦
      (G.costClassGame rel C hne).eq_of_isEquilibriumLoad_of_strictMonoOn
        (fun r ↦ hstrict r.1) hy₁ hy₂)
    hx

/-- Remark 14 (weakened uniqueness condition for full-singleton single-commodity games): if no two
distinct resources have cost functions constant and equal on non-degenerate intervals in `[0, ∞)`,
then every demand admits at most one equilibrium load profile. -/
theorem IsFullSingletonSingleGame.eq_of_isEquilibriumLoad_of_no_shared_plateau
    {R₀ : Type*} [Fintype R₀] [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit}
    (hG₀ : G₀.IsFullSingletonSingleGame)
    (hno : ¬ ∃ r₁ r₂ : R₀, r₁ ≠ r₂ ∧ ∃ a₁ b₁ a₂ b₂ c : ℝ,
      0 ≤ a₁ ∧ a₁ < b₁ ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧
        (∀ x ∈ Set.Icc a₁ b₁, G₀.cost r₁ x = c) ∧
        (∀ x ∈ Set.Icc a₂ b₂, G₀.cost r₂ x = c))
    {m : Unit → ℝ} {y₁ y₂ : R₀ → ℝ}
    (hy₁ : G₀.IsEquilibriumLoad m y₁) (hy₂ : G₀.IsEquilibriumLoad m y₂) : y₁ = y₂ := by
  by_contra hne
  have h₁ := (hG₀.isEquilibriumLoad_iff m y₁).mp hy₁
  have h₂ := (hG₀.isEquilibriumLoad_iff m y₂).mp hy₂
  have hc₁ := hG₀.cost_eq_eqCost_of_pos hy₁
  have hc₂ := hG₀.cost_eq_eqCost_of_pos hy₂
  have hex₁ : ∃ r₁ : R₀, y₁ r₁ < y₂ r₁ := by
    by_contra! hle
    have hsum : ∑ r : R₀, y₂ r = ∑ r : R₀, y₁ r := by linarith [h₁.2.1, h₂.2.1]
    exact hne (funext fun r ↦
      ((Finset.sum_eq_sum_iff_of_le fun r' _ ↦ hle r').mp hsum r (Finset.mem_univ r)).symm)
  have hex₂ : ∃ r₂ : R₀, y₂ r₂ < y₁ r₂ := by
    by_contra! hle
    have hsum : ∑ r : R₀, y₁ r = ∑ r : R₀, y₂ r := by linarith [h₁.2.1, h₂.2.1]
    exact hne (funext fun r ↦
      (Finset.sum_eq_sum_iff_of_le fun r' _ ↦ hle r').mp hsum r (Finset.mem_univ r))
  rcases hex₁ with ⟨r₁, hr₁⟩
  rcases hex₂ with ⟨r₂, hr₂⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ by subst h; linarith
  have hpos₁ : 0 < y₂ r₁ := (h₁.1 r₁).trans_lt hr₁
  have hpos₂ : 0 < y₁ r₂ := (h₂.1 r₂).trans_lt hr₂
  have hceq₁ : G₀.cost r₁ (y₂ r₁) = G₀.eqCost m () := hc₂.2 r₁ hpos₁
  have hceq₁' : G₀.cost r₁ (y₁ r₁) = G₀.eqCost m () :=
    (G₀.cost_eq_of_isEquilibriumLoad hy₁ hy₂ r₁).trans hceq₁
  have hceq₂ : G₀.cost r₂ (y₁ r₂) = G₀.eqCost m () := hc₁.2 r₂ hpos₂
  have hceq₂' : G₀.cost r₂ (y₂ r₂) = G₀.eqCost m () :=
    (G₀.cost_eq_of_isEquilibriumLoad hy₁ hy₂ r₂).symm.trans hceq₂
  refine hno ⟨r₁, r₂, hrne, y₁ r₁, y₂ r₁, y₂ r₂, y₁ r₂, G₀.eqCost m (), h₁.1 r₁, hr₁,
    h₂.1 r₂, hr₂, fun x hx ↦ le_antisymm ?_ ?_, fun x hx ↦ le_antisymm ?_ ?_⟩
  · exact (G₀.cost_le_cost_of_le r₁ ((h₁.1 r₁).trans hx.1) hx.2).trans_eq hceq₁
  · exact hceq₁'.symm.trans_le (G₀.cost_le_cost_of_le r₁ (h₁.1 r₁) hx.1)
  · exact (G₀.cost_le_cost_of_le r₂ ((h₂.1 r₂).trans hx.1) hx.2).trans_eq hceq₂
  · exact hceq₂'.symm.trans_le (G₀.cost_le_cost_of_le r₂ (h₂.1 r₂) hx.1)

/-- Remark 14 (weakened uniqueness for `G_C`): if no two distinct resources in
`G.costClassResources rel C` have cost functions that are constant and equal on non-degenerate
intervals in `[0, ∞)`, then `G.costClassGame rel C hne` has a unique equilibrium load for every
demand. -/
theorem eq_of_isEquilibriumLoad_costClassGame_of_no_shared_plateau
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} {rel : H → H → Prop} [DecidableRel rel]
    {C : Finset H} (hne : (G.costClassResources rel C).Nonempty)
    (hno : ¬ ∃ r₁ r₂ : R, r₁ ∈ G.costClassResources rel C ∧
      r₂ ∈ G.costClassResources rel C ∧ r₁ ≠ r₂ ∧
      ∃ a₁ b₁ a₂ b₂ c : ℝ, 0 ≤ a₁ ∧ a₁ < b₁ ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧
        (∀ x ∈ Set.Icc a₁ b₁, G.cost r₁ x = c) ∧
        (∀ x ∈ Set.Icc a₂ b₂, G.cost r₂ x = c))
    {m : Unit → ℝ} {y₁ y₂ : {r : R // r ∈ G.costClassResources rel C} → ℝ}
    (hy₁ : (G.costClassGame rel C hne).IsEquilibriumLoad m y₁)
    (hy₂ : (G.costClassGame rel C hne).IsEquilibriumLoad m y₂) : y₁ = y₂ := by
  cases nonempty_fintype R
  refine (G.isFullSingletonSingleGame_costClassGame rel C
    hne).eq_of_isEquilibriumLoad_of_no_shared_plateau ?_ hy₁ hy₂
  rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, hrne, a₁, b₁, a₂, b₂, c, ha₁, hab₁, ha₂, hab₂, hc₁, hc₂⟩
  exact hno ⟨r₁, r₂, hr₁, hr₂, fun h ↦ hrne (Subtype.ext h),
    a₁, b₁, a₂, b₂, c, ha₁, hab₁, ha₂, hab₂, hc₁, hc₂⟩

/-- Remark 14 (comonotonicity under no shared plateau): if no two distinct resources in
`G.costClassResources rel C` share a constant cost plateau on non-degenerate intervals, then the
equilibrium loads on `G.costClassResources rel C` are comonotonic on `G.costOrderRegion rel`. -/
theorem isComonotonic_on_costOrderRegion_of_no_shared_plateau
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    {rel : H → H → Prop} [DecidableRel rel] (hrel : IsWeakOrder rel)
    {C : Finset H} (hC : IsCostClass rel C) (hne : (G.costClassResources rel C).Nonempty)
    (hno : ¬ ∃ r₁ r₂ : R, r₁ ∈ G.costClassResources rel C ∧
      r₂ ∈ G.costClassResources rel C ∧ r₁ ≠ r₂ ∧
      ∃ a₁ b₁ a₂ b₂ c : ℝ, 0 ≤ a₁ ∧ a₁ < b₁ ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧
        (∀ x ∈ Set.Icc a₁ b₁, G.cost r₁ x = c) ∧
        (∀ x ∈ Set.Icc a₂ b₂, G.cost r₂ x = c))
    {x : (H → ℝ) → R → ℝ} (hx : ∀ μ ∈ G.costOrderRegion rel, G.IsEquilibriumLoad μ (x μ)) :
    IsComonotonic
      (fun (r : {r : R // r ∈ G.costClassResources rel C}) (μ : G.costOrderRegion rel) ↦
        x μ.1 r.1) :=
  G.isComonotonic_on_costOrderRegion_of_unique hG hrel hC hne
    (fun _ _ _ _ hy₁ hy₂ ↦
      G.eq_of_isEquilibriumLoad_costClassGame_of_no_shared_plateau hne hno hy₁ hy₂)
    hx

theorem mem_activeResources_costClassGame_iff_cost_zero_le
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    {rel : H → H → Prop} [DecidableRel rel] (hrel : IsWeakOrder rel)
    {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    {h₀ : H} (hh₀ : h₀ ∈ C) (r : {r : R // r ∈ G.costClassResources rel C}) :
    r ∈ (G.costClassGame rel C hne).activeResources (costClassDemand C μ) () ↔
      G.cost r.1 0 ≤ G.eqCost μ h₀ := by
  cases nonempty_fintype R
  rw [(G.isFullSingletonSingleGame_costClassGame rel C hne).mem_activeResources_iff_cost_zero_le
    (hμ.1.costClassDemand C) r, costClassGame_cost,
    G.costClassGame_eqCost_eq hG hrel hC hμ hne hh₀]

/-- Remark 14 (repaired strict monotonicity on active resources): when all resource costs are
strictly increasing on `[0, ∞)` and `μ₁, μ₂ ∈ G.costOrderRegion rel` satisfy
`∑ h ∈ C, μ₁ h < ∑ h ∈ C, μ₂ h` with `h₀ ∈ C`, the equilibrium cost `G.eqCost · h₀` strictly
increases and every resource `r ∈ G.costClassResources rel C` that is active for `G_C` at `μ₁`
(`G.cost r 0 ≤ G.eqCost μ₁ h₀`) experiences a strict increase in equilibrium load. -/
theorem strictMono_eqCost_and_active_load_of_strictMonoOn
    [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {rel : H → H → Prop} [DecidableRel rel] (hrel : IsWeakOrder rel)
    {C : Finset H} (hC : IsCostClass rel C) {μ₁ μ₂ : H → ℝ}
    (hμ₁ : μ₁ ∈ G.costOrderRegion rel) (hμ₂ : μ₂ ∈ G.costOrderRegion rel)
    (hlt : ∑ h ∈ C, μ₁ h < ∑ h ∈ C, μ₂ h) {h₀ : H} (hh₀ : h₀ ∈ C) :
    G.eqCost μ₁ h₀ < G.eqCost μ₂ h₀ ∧
      ∀ r ∈ G.costClassResources rel C, G.cost r 0 ≤ G.eqCost μ₁ h₀ →
        G.eqLoad μ₁ r < G.eqLoad μ₂ r := by
  cases nonempty_fintype R
  have hne : (G.costClassResources rel C).Nonempty :=
    G.costClassResources_nonempty_of_mem_costOrderRegion hG hC hμ₁
  let G_C := G.costClassGame rel C hne
  have hfull : G_C.IsFullSingletonSingleGame := G.isFullSingletonSingleGame_costClassGame rel C hne
  have hx₁ : G.IsEquilibriumLoad μ₁ (G.eqLoad μ₁) := G.isEquilibriumLoad_eqLoad hμ₁.1
  have hx₂ : G.IsEquilibriumLoad μ₂ (G.eqLoad μ₂) := G.isEquilibriumLoad_eqLoad hμ₂.1
  have hy₁ : G_C.IsEquilibriumLoad (costClassDemand C μ₁) (fun r ↦ G.eqLoad μ₁ r.1) :=
    G.isEquilibriumLoad_costClassGame hG hrel hC hμ₁ hne hx₁
  have hy₂ : G_C.IsEquilibriumLoad (costClassDemand C μ₂) (fun r ↦ G.eqLoad μ₂ r.1) :=
    G.isEquilibriumLoad_costClassGame hG hrel hC hμ₂ hne hx₂
  have hc₁ := hfull.cost_eq_eqCost_of_pos hy₁
  have hc₂ := hfull.cost_eq_eqCost_of_pos hy₂
  have hsum₁ := G.sum_costClassResources_eq_sum_demand hG hrel hC hμ₁ hx₁
  have hsum₂ := G.sum_costClassResources_eq_sum_demand hG hrel hC hμ₂ hx₂
  obtain ⟨r₀, hr₀, hr₀_lt⟩ :
      ∃ r₀ ∈ G.costClassResources rel C, G.eqLoad μ₁ r₀ < G.eqLoad μ₂ r₀ := by
    by_contra! hle
    have := Finset.sum_le_sum fun r hr ↦ hle r hr
    linarith
  have hpos₀ : 0 < G.eqLoad μ₂ r₀ := (G.eqLoad_nonneg μ₁ r₀).trans_lt hr₀_lt
  have heq_lt : G.eqCost μ₁ h₀ < G.eqCost μ₂ h₀ := by
    rw [← G.costClassGame_eqCost_eq hG hrel hC hμ₁ hne hh₀,
      ← G.costClassGame_eqCost_eq hG hrel hC hμ₂ hne hh₀]
    have hlow : G_C.eqCost (costClassDemand C μ₁) () ≤ G.cost r₀ (G.eqLoad μ₁ r₀) :=
      hc₁.1 ⟨r₀, hr₀⟩
    have hmid : G.cost r₀ (G.eqLoad μ₁ r₀) < G.cost r₀ (G.eqLoad μ₂ r₀) :=
      hstrict r₀ (G.eqLoad_nonneg μ₁ r₀) (G.eqLoad_nonneg μ₂ r₀) hr₀_lt
    have hhigh : G.cost r₀ (G.eqLoad μ₂ r₀) = G_C.eqCost (costClassDemand C μ₂) () :=
      hc₂.2 ⟨r₀, hr₀⟩ hpos₀
    linarith
  refine ⟨heq_lt, fun r hr hact ↦ ?_⟩
  have hmem₁ : ⟨r, hr⟩ ∈ G_C.activeResources (costClassDemand C μ₁) () :=
    (G.mem_activeResources_costClassGame_iff_cost_zero_le hG hrel hC hμ₁ hne hh₀
      ⟨r, hr⟩).mpr hact
  rw [hfull.mem_activeResources_iff, G.costClassGame_eqResourceCost_eq hG hrel hC hμ₁ hne ⟨r, hr⟩,
    G.costClassGame_eqCost_eq hG hrel hC hμ₁ hne hh₀, G.eqResourceCost_def] at hmem₁
  have hle₂ : G.eqCost μ₂ h₀ ≤ G.cost r (G.eqLoad μ₂ r) := by
    rw [← G.costClassGame_eqCost_eq hG hrel hC hμ₂ hne hh₀]
    exact hc₂.1 ⟨r, hr⟩
  by_contra! hle_load
  linarith [G.cost_le_cost_of_le r (G.eqLoad_nonneg μ₂ r) hle_load]

/-- Remark 15 (same-direction cross-class monotonicity): if `G_C` and `G_{C'}` both have unique
equilibrium loads and `μ₁, μ₂ ∈ G.costOrderRegion rel` satisfy `∑ h ∈ C, μ₁ h ≤ ∑ h ∈ C, μ₂ h`
and `∑ h ∈ C', μ₁ h ≤ ∑ h ∈ C', μ₂ h`, then every resource in `R_C ∪ R_{C'}` has nondecreasing
equilibrium load from `μ₁` to `μ₂`. -/
theorem eqLoad_mono_on_costOrderRegion_pair [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame)
    {rel : H → H → Prop} [DecidableRel rel] (hrel : IsWeakOrder rel)
    {C C' : Finset H} (hC : IsCostClass rel C) (hC' : IsCostClass rel C')
    (hne₁ : (G.costClassResources rel C).Nonempty)
    (hne₂ : (G.costClassResources rel C').Nonempty)
    (huniq₁ : ∀ m : Unit → ℝ, IsDemand m → ∀ y₁ y₂,
      (G.costClassGame rel C hne₁).IsEquilibriumLoad m y₁ →
      (G.costClassGame rel C hne₁).IsEquilibriumLoad m y₂ → y₁ = y₂)
    (huniq₂ : ∀ m : Unit → ℝ, IsDemand m → ∀ y₁ y₂,
      (G.costClassGame rel C' hne₂).IsEquilibriumLoad m y₁ →
      (G.costClassGame rel C' hne₂).IsEquilibriumLoad m y₂ → y₁ = y₂)
    {x : (H → ℝ) → R → ℝ} (hx : ∀ μ ∈ G.costOrderRegion rel, G.IsEquilibriumLoad μ (x μ))
    {μ₁ μ₂ : H → ℝ} (hμ₁ : μ₁ ∈ G.costOrderRegion rel) (hμ₂ : μ₂ ∈ G.costOrderRegion rel)
    (hle₁ : ∑ h ∈ C, μ₁ h ≤ ∑ h ∈ C, μ₂ h) (hle₂ : ∑ h ∈ C', μ₁ h ≤ ∑ h ∈ C', μ₂ h) :
    ∀ r ∈ G.costClassResources rel C ∪ G.costClassResources rel C', x μ₁ r ≤ x μ₂ r := by
  obtain ⟨F₁, hF₁, hFeq₁⟩ := G.exists_monotone_of_unique_costClassGame hG hrel hC hne₁ huniq₁ hx
  obtain ⟨F₂, hF₂, hFeq₂⟩ := G.exists_monotone_of_unique_costClassGame hG hrel hC' hne₂ huniq₂ hx
  intro r hr
  rcases Finset.mem_union.mp hr with hr₁ | hr₂
  · rw [hFeq₁ μ₁ hμ₁ ⟨r, hr₁⟩, hFeq₁ μ₂ hμ₂ ⟨r, hr₁⟩]
    exact hF₁ ⟨r, hr₁⟩ hle₁
  · rw [hFeq₂ μ₁ hμ₁ ⟨r, hr₂⟩, hFeq₂ μ₂ hμ₂ ⟨r, hr₂⟩]
    exact hF₂ ⟨r, hr₂⟩ hle₂

end CongestionGame

/-! ### Active-Regime Sub-regions, Break Points, and Theorem 12(c) -/

/-- A demand `m_bar ≥ 0` is a break point of a single-commodity congestion game `G₀` if the set of
active resources is not locally constant at `m_bar` within `[0, ∞)`. -/
def IsSingleBreakPoint {R₀ : Type*} [DecidableEq R₀] (G₀ : CongestionGame R₀ Unit)
    (m_bar : ℝ) : Prop :=
  0 ≤ m_bar ∧ ∀ ε > 0, ∃ m ≥ 0, |m - m_bar| < ε ∧
    G₀.activeResources (fun _ ↦ m) () ≠ G₀.activeResources (fun _ ↦ m_bar) ()

theorem isSingleBreakPoint_def {R₀ : Type*} [DecidableEq R₀] (G₀ : CongestionGame R₀ Unit)
    (m_bar : ℝ) :
    IsSingleBreakPoint G₀ m_bar ↔
      0 ≤ m_bar ∧ ∀ ε > 0, ∃ m ≥ 0, |m - m_bar| < ε ∧
        G₀.activeResources (fun _ ↦ m) () ≠ G₀.activeResources (fun _ ↦ m_bar) () :=
  Iff.rfl

theorem isSingleBreakPoint_of_left {R₀ : Type*} [DecidableEq R₀] {G₀ : CongestionGame R₀ Unit}
    {a m_bar : ℝ} (ha : 0 ≤ a) (hab : a < m_bar)
    (hne : ∀ m, a ≤ m → m < m_bar →
      G₀.activeResources (fun _ ↦ m) () ≠ G₀.activeResources (fun _ ↦ m_bar) ()) :
    IsSingleBreakPoint G₀ m_bar := by
  refine ⟨ha.trans hab.le, fun ε hε ↦ ⟨max a (m_bar - ε / 2), ha.trans (le_max_left _ _), ?_,
    hne _ (le_max_left _ _) (max_lt hab (by linarith))⟩⟩
  rw [abs_of_neg (sub_neg.mpr (max_lt hab (by linarith)))]
  linarith [le_max_right a (m_bar - ε / 2)]

namespace CongestionGame

variable {R H : Type*}

/-- The active-regime sub-region `Γ^≾_ρ = {μ ∈ Γ^≾ | R̂(μ) = ρ}`. -/
def activeRegimeSubregion [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) (ρ : H → Finset R) : Set (H → ℝ) :=
  {μ ∈ G.costOrderRegion rel | G.activeRegime μ = ρ}

theorem activeRegimeSubregion_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) (ρ : H → Finset R) :
    G.activeRegimeSubregion rel ρ =
      {μ ∈ G.costOrderRegion rel | G.activeRegime μ = ρ} := by rfl

@[simp]
theorem mem_activeRegimeSubregion_iff [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) (ρ : H → Finset R) (μ : H → ℝ) :
    μ ∈ G.activeRegimeSubregion rel ρ ↔
      μ ∈ G.costOrderRegion rel ∧ G.activeRegime μ = ρ := by rfl

/-- A demand `μ ∈ Γ^≾` is a boundary point between active-regime sub-regions inside `Γ^≾` if every
relative neighborhood of `μ` in `Γ^≾` contains a demand `μ'` with a different active regime. -/
def IsSubregionBoundaryPoint [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) (μ : H → ℝ) : Prop :=
  μ ∈ G.costOrderRegion rel ∧
    ∀ ε > 0, ∃ μ' ∈ G.costOrderRegion rel, dist μ' μ < ε ∧ G.activeRegime μ' ≠ G.activeRegime μ

theorem isSubregionBoundaryPoint_def [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (rel : H → H → Prop) (μ : H → ℝ) :
    G.IsSubregionBoundaryPoint rel μ ↔
      μ ∈ G.costOrderRegion rel ∧
        ∀ ε > 0, ∃ μ' ∈ G.costOrderRegion rel, dist μ' μ < ε ∧
          G.activeRegime μ' ≠ G.activeRegime μ := by rfl

theorem mem_activeResources_costClassGame_iff_eqResourceCost_eq [Finite R] [Fintype H]
    [DecidableEq R] {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop}
    [DecidableRel rel] (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C)
    {μ : H → ℝ} (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    {h : H} (hh : h ∈ C) (r : {r : R // r ∈ G.costClassResources rel C}) :
    r ∈ (G.costClassGame rel C hne).activeResources (costClassDemand C μ) () ↔
      G.eqResourceCost μ r.1 = G.eqCost μ h := by
  cases nonempty_fintype R
  rw [(G.isFullSingletonSingleGame_costClassGame rel C hne).mem_activeResources_iff,
    G.costClassGame_eqResourceCost_eq hG hrel hC hμ hne r,
    G.costClassGame_eqCost_eq hG hrel hC hμ hne hh]

theorem activeResources_eq_filter_costClassGame [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    {h : H} (hh : h ∈ C) :
    G.activeResources μ h = (G.singletonResources h).filter (fun r ↦
      r ∈ ((G.costClassGame rel C hne).activeResources (costClassDemand C μ) ()).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  ext r
  rw [Finset.mem_filter, Finset.mem_map, hG.mem_activeResources_iff]
  constructor
  · rintro ⟨hr_sing, hr_eq⟩
    have hr_C : r ∈ G.costClassResources rel C :=
      hG.activeResources_subset_costClassResources hμ hh
        ((hG.mem_activeResources_iff μ h r).mpr ⟨hr_sing, hr_eq⟩)
    refine ⟨hr_sing, ⟨r, hr_C⟩, ?_, rfl⟩
    rwa [G.mem_activeResources_costClassGame_iff_eqResourceCost_eq hG hrel hC hμ hne hh]
  · rintro ⟨hr_sing, ⟨r', hr'⟩, hact, rfl⟩
    rw [G.mem_activeResources_costClassGame_iff_eqResourceCost_eq hG hrel hC hμ hne hh] at hact
    exact ⟨hr_sing, hact⟩

theorem mem_activeResources_costClassGame_iff [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    (r : {r : R // r ∈ G.costClassResources rel C}) :
    r ∈ (G.costClassGame rel C hne).activeResources (costClassDemand C μ) () ↔
      r.1 ∈ C.biUnion (G.activeResources μ) := by
  rw [Finset.mem_biUnion]
  constructor
  · intro hact
    rcases (G.mem_costClassResources_iff rel C r.1).mp r.2 with ⟨⟨h, hh, hr_sing⟩, _⟩
    rw [G.mem_activeResources_costClassGame_iff_eqResourceCost_eq hG hrel hC hμ hne hh] at hact
    exact ⟨h, hh, (hG.mem_activeResources_iff μ h r.1).mpr ⟨hr_sing, hact⟩⟩
  · rintro ⟨h, hh, hr_act⟩
    rw [G.mem_activeResources_costClassGame_iff_eqResourceCost_eq hG hrel hC hμ hne hh]
    exact ((hG.mem_activeResources_iff μ h r.1).mp hr_act).2

/-- Theorem 12(c) (forward direction): If `μ` is a relative boundary point between active-regime
sub-regions inside `G.costOrderRegion rel`, then there exists a cost class `C` for `rel` such that
`∑ h ∈ C, μ h` is a break point of the single-commodity game `G.costClassGame rel C hne`. -/
theorem exists_isSingleBreakPoint_of_isSubregionBoundaryPoint [Finite R] [Fintype H]
    [DecidableEq R] {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop}
    [DecidableRel rel] (hrel : IsWeakOrder rel) {μ : H → ℝ}
    (hbd : G.IsSubregionBoundaryPoint rel μ) :
    ∃ C : Finset H, ∃ (_ : IsCostClass rel C) (hne : (G.costClassResources rel C).Nonempty),
      IsSingleBreakPoint (G.costClassGame rel C hne) (∑ h ∈ C, μ h) := by
  by_contra! hnot
  have hH_ne : Nonempty H := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    obtain ⟨μ', _, _, hne_reg⟩ := hbd.2 1 one_pos
    exact hne_reg (Subsingleton.elim _ _)
  let C : H → Finset H := equivCostClass rel
  have hC : ∀ h, IsCostClass rel (C h) := fun h ↦ hrel.isCostClass_equivCostClass h
  have hne : ∀ h, (G.costClassResources rel (C h)).Nonempty := fun h ↦
    G.costClassResources_nonempty_of_mem_costOrderRegion hG (hC h) hbd.1
  have hloc : ∀ h : H, ∃ ε > 0, ∀ m ≥ 0, |m - ∑ h' ∈ C h, μ h'| < ε →
      (G.costClassGame rel (C h) (hne h)).activeResources (fun _ ↦ m) () =
        (G.costClassGame rel (C h) (hne h)).activeResources (costClassDemand (C h) μ) () := by
    intro h
    have hnbp := hnot (C h) (hC h) (hne h)
    rw [isSingleBreakPoint_def, not_and_or] at hnbp
    rcases hnbp with hneg | hnbp
    · exact False.elim (hneg (Finset.sum_nonneg fun h' _ ↦ hbd.1.1.nonneg h'))
    · push Not at hnbp
      exact hnbp
  choose ε hε_pos hε_eq using hloc
  let ε_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
  have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun h _ ↦ hε_pos h
  let δ : ℝ := ε_min / (Fintype.card H + 1 : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card H + 1 : ℝ) := by positivity
  obtain ⟨μ', hμ', hdist, hne_reg⟩ := hbd.2 δ (div_pos hε_min_pos hcard_pos)
  apply hne_reg
  ext h r
  have hh_mem : h ∈ C h := (mem_equivCostClass_iff rel h h).mpr (hrel.relEquiv_refl h)
  have hsum_diff : |(∑ h' ∈ C h, μ' h') - (∑ h' ∈ C h, μ h')| < ε h := by
    calc
      |(∑ h' ∈ C h, μ' h') - (∑ h' ∈ C h, μ h')|
        = |∑ h' ∈ C h, (μ' h' - μ h')| := by rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ h' ∈ C h, |μ' h' - μ h'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h' ∈ C h, dist μ' μ :=
          Finset.sum_le_sum fun h' _ ↦ by simpa [Real.dist_eq] using dist_le_pi_dist μ' μ h'
      _ = ((C h).card : ℝ) * dist μ' μ := by simp
      _ ≤ (Fintype.card H : ℝ) * dist μ' μ := by
          gcongr
          exact Nat.cast_le.mpr (Finset.card_le_univ (C h))
      _ ≤ (Fintype.card H + 1 : ℝ) * dist μ' μ := by nlinarith [dist_nonneg (x := μ') (y := μ)]
      _ < (Fintype.card H + 1 : ℝ) * δ := by gcongr
      _ = ε_min := mul_div_cancel₀ _ hcard_pos.ne'
      _ ≤ ε h := Finset.inf'_le ε (Finset.mem_univ h)
  have hm'_nonneg : 0 ≤ ∑ h' ∈ C h, μ' h' := Finset.sum_nonneg fun h' _ ↦ hμ'.1.nonneg h'
  have hact_eq : (G.costClassGame rel (C h) (hne h)).activeResources (costClassDemand (C h) μ') () =
      (G.costClassGame rel (C h) (hne h)).activeResources (costClassDemand (C h) μ) () := by
    rw [costClassDemand_def (C h) μ']
    exact hε_eq h (∑ h' ∈ C h, μ' h') hm'_nonneg hsum_diff
  simp only [G.activeRegime_apply]
  rw [G.activeResources_eq_filter_costClassGame hG hrel (hC h) hμ' (hne h) hh_mem,
    G.activeResources_eq_filter_costClassGame hG hrel (hC h) hbd.1 (hne h) hh_mem, hact_eq]

/-- Theorem 12(c) (reverse direction under local aggregate-demand variation): If `μ ∈ Γ^≾`,
`∑ h ∈ C, μ h` is a break point of `G.costClassGame rel C hne`, and aggregate demands near
`∑ h ∈ C, μ h` are realized by demands `μ' ∈ Γ^≾` arbitrarily close to `μ`, then `μ` is a
relative boundary point between active-regime sub-regions inside `Γ^≾`. -/
theorem isSubregionBoundaryPoint_of_isSingleBreakPoint [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) {rel : H → H → Prop} [DecidableRel rel]
    (hrel : IsWeakOrder rel) {C : Finset H} (hC : IsCostClass rel C) {μ : H → ℝ}
    (hμ : μ ∈ G.costOrderRegion rel) (hne : (G.costClassResources rel C).Nonempty)
    (hbp : IsSingleBreakPoint (G.costClassGame rel C hne) (∑ h ∈ C, μ h))
    (hsurj : ∀ ε > 0, ∃ δ > 0, ∀ m ≥ 0, |m - ∑ h ∈ C, μ h| < δ →
      ∃ μ' ∈ G.costOrderRegion rel, dist μ' μ < ε ∧ ∑ h ∈ C, μ' h = m) :
    G.IsSubregionBoundaryPoint rel μ := by
  refine ⟨hμ, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hreal⟩ := hsurj ε hε
  obtain ⟨m, hm_nonneg, hm_dist, hm_act⟩ := hbp.2 δ hδ
  obtain ⟨μ', hμ', hdist, hsum⟩ := hreal m hm_nonneg hm_dist
  refine ⟨μ', hμ', hdist, fun hreg_eq ↦ hm_act ?_⟩
  ext r
  have hfun : (fun _ : Unit ↦ m) = costClassDemand C μ' := by ext ⟨⟩; exact hsum.symm
  have hfun₀ : (fun _ : Unit ↦ ∑ h ∈ C, μ h) = costClassDemand C μ := rfl
  rw [hfun, hfun₀, G.mem_activeResources_costClassGame_iff hG hrel hC hμ' hne r,
    G.mem_activeResources_costClassGame_iff hG hrel hC hμ hne r]
  have hact_eq : ∀ h, G.activeResources μ' h = G.activeResources μ h :=
    fun h ↦ by simpa using congr_fun hreg_eq h
  simp [hact_eq]

/-! ### Remark 17: Active-Regime Cardinality Bounds -/

theorem IsSingletonGame.activeResources_subset_singletonResources
    [Fintype H] [DecidableEq R] {G : CongestionGame R H} (hG : G.IsSingletonGame)
    (μ : H → ℝ) (h : H) : G.activeResources μ h ⊆ G.singletonResources h := fun _ hr ↦
  ((hG.mem_activeResources_iff μ h _).mp hr).1

/-- Remark 17 (multi-commodity upper bound): in any finite singleton congestion game `G`, the
number of distinct active regimes attained by `G.activeRegime` is at most
`∏ h : H, (2 ^ (G.singletonResources h).card - 1)`. -/
theorem ncard_range_activeRegime_le_prod [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) :
    Nat.card (Set.range G.activeRegime) ≤
      ∏ h : H, (2 ^ (G.singletonResources h).card - 1) := by
  classical
  cases nonempty_fintype R
  let P := Π h : H, {s : Finset R // s ∈ (G.singletonResources h).powerset.erase ∅}
  let φ : Set.range G.activeRegime → P := fun ⟨ρ, hρ⟩ h ↦
    ⟨ρ h, Finset.mem_erase.mpr ⟨(by
      rcases hρ with ⟨μ, rfl⟩
      simpa [CongestionGame.activeRegime_apply] using (hG.activeResources_nonempty μ h).ne_empty),
      Finset.mem_powerset.mpr (by
        rcases hρ with ⟨μ, rfl⟩
        simpa [CongestionGame.activeRegime_apply] using
          hG.activeResources_subset_singletonResources μ h)⟩⟩
  have hφ : Function.Injective φ := by
    rintro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, hρ₂⟩ h12
    apply Subtype.ext; ext h r
    exact iff_of_eq (congrArg (fun s ↦ r ∈ s) (congrArg (fun f ↦ (f h).1) h12))
  have hcardP : Nat.card P = ∏ h : H, (2 ^ (G.singletonResources h).card - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    rw [Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset]
  exact (Nat.card_le_card_of_injective φ hφ).trans_eq hcardP

/-- Remark 17 (demand-restricted multi-commodity upper bound): in any finite singleton congestion
game `G`, at most `∏ h : H, (2 ^ (G.singletonResources h).card - 1)` active regimes are attained
over nonnegative demands `{m : H → ℝ // IsDemand m}`. -/
theorem ncard_range_activeRegime_on_demand_le_prod [Finite R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : G.IsSingletonGame) :
    Nat.card (Set.range (fun μ : {m : H → ℝ // IsDemand m} ↦ G.activeRegime μ.1)) ≤
      ∏ h : H, (2 ^ (G.singletonResources h).card - 1) := by
  let ι : Set.range (fun μ : {m : H → ℝ // IsDemand m} ↦ G.activeRegime μ.1) →
      Set.range G.activeRegime := fun ⟨ρ, hρ⟩ ↦
    ⟨ρ, by rcases hρ with ⟨μ, hρ⟩; exact ⟨μ.1, hρ⟩⟩
  have hι : Function.Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
  exact (Nat.card_le_card_of_injective ι hι).trans (G.ncard_range_activeRegime_le_prod hG)

private theorem freeCost_lt_of_activeStrategies_eq_singleton {R₀ : Type*}
    [Finite R₀] [DecidableEq R₀] (G₀ : CongestionGame R₀ Unit) {a b : Finset R₀} (hab : a ≠ b)
    (hstr : G₀.strategies () = {a, b}) {μ : Unit → ℝ} (hμ : IsDemand μ)
    (hact : G₀.activeStrategies μ () = {a}) :
    ∑ r ∈ a \ b, G₀.cost r 0 < ∑ r ∈ b \ a, G₀.cost r 0 := by
  cases nonempty_fintype R₀
  rcases (G₀.isEquilibriumLoad_def μ (G₀.eqLoad μ)).mp (G₀.isEquilibriumLoad_eqLoad hμ) with
    ⟨f, hf, hfl⟩
  have hfb : f () b = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (hf.isFeasibleFlow.nonneg () b) (Ne.symm hne)
    have hmem : b ∈ G₀.activeStrategies μ () :=
      G₀.mem_activeStrategies_of_pos hf (by rw [hstr]; simp) hpos
    rw [hact, Finset.mem_singleton] at hmem; exact hab hmem.symm
  have hfa : f () a = μ () := by
    have hsum := hf.isFeasibleFlow.sum_eq ()
    rw [hstr, Finset.sum_pair hab, hfb, add_zero] at hsum; exact hsum
  have hload : ∀ r : R₀, G₀.eqLoad μ r = if r ∈ a then μ () else 0 := fun r ↦ by
    rw [← hfl, G₀.flowLoad_def, Fintype.sum_unique, hstr, Finset.sum_pair hab, hfb, hfa]
    split_ifs <;> simp
  have ha_cost : ∑ r ∈ a, G₀.eqResourceCost μ r = G₀.eqCost μ () :=
    ((G₀.mem_activeStrategies_iff μ () a).mp (by rw [hact]; exact Finset.mem_singleton_self a)).2
  have hb_mem : b ∈ G₀.strategies () := by rw [hstr]; simp
  have hb_le : G₀.eqCost μ () ≤ ∑ r ∈ b, G₀.eqResourceCost μ r :=
    G₀.eqCost_le_sum_eqResourceCost μ hb_mem
  have hb_ne : ∑ r ∈ b, G₀.eqResourceCost μ r ≠ G₀.eqCost μ () := fun h ↦ by
    have hmem := (G₀.mem_activeStrategies_iff μ () b).mpr ⟨hb_mem, h⟩
    rw [hact, Finset.mem_singleton] at hmem; exact hab hmem.symm
  have hlt_eq : ∑ r ∈ a, G₀.cost r (G₀.eqLoad μ r) < ∑ r ∈ b, G₀.cost r (G₀.eqLoad μ r) := by
    simp only [← G₀.eqResourceCost_def]
    exact lt_of_eq_of_lt ha_cost (lt_of_le_of_ne hb_le hb_ne.symm)
  have hsplit_a : ∑ r ∈ a, G₀.cost r (G₀.eqLoad μ r) =
      (∑ r ∈ a \ b, G₀.cost r (μ ())) + ∑ r ∈ a ∩ b, G₀.cost r (μ ()) := by
    have hdisj : Disjoint (a \ b) (a ∩ b) := Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
      (Finset.mem_sdiff.mp hr₁).2 (Finset.mem_inter.mp hr₂).2
    conv_lhs => rw [← Finset.sdiff_union_inter a b]
    rw [Finset.sum_union hdisj]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r hr ↦ by simp [hload r, (Finset.mem_sdiff.mp hr).1])
      (Finset.sum_congr rfl fun r hr ↦ by simp [hload r, (Finset.mem_inter.mp hr).1])
  have hsplit_b : ∑ r ∈ b, G₀.cost r (G₀.eqLoad μ r) =
      (∑ r ∈ b \ a, G₀.cost r 0) + ∑ r ∈ a ∩ b, G₀.cost r (μ ()) := by
    have hdisj : Disjoint (b \ a) (a ∩ b) := Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
      (Finset.mem_sdiff.mp hr₁).2 (Finset.mem_inter.mp hr₂).1
    have hun : (b \ a) ∪ (a ∩ b) = b := by
      rw [Finset.inter_comm]; exact Finset.sdiff_union_inter b a
    conv_lhs => rw [← hun]
    rw [Finset.sum_union hdisj]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r hr ↦ by simp [hload r, (Finset.mem_sdiff.mp hr).2])
      (Finset.sum_congr rfl fun r hr ↦ by simp [hload r, (Finset.mem_inter.mp hr).1])
  rw [hsplit_a, hsplit_b] at hlt_eq
  have hle_zero : ∑ r ∈ a \ b, G₀.cost r 0 ≤ ∑ r ∈ a \ b, G₀.cost r (μ ()) :=
    Finset.sum_le_sum fun r _ ↦ G₀.cost_le_cost_of_le r le_rfl (hμ.nonneg ())
  linarith

private theorem subset_pair_cases {α : Type*} [DecidableEq α] {S : Finset α}
    (hne : S.Nonempty) {a b : α} (hsub : S ⊆ {a, b}) :
    S = {a} ∨ S = {b} ∨ S = {a, b} := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · right; right; exact le_antisymm hsub fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        [exact ha; exact (Finset.mem_singleton.mp hx) ▸ hb]
  · left; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ ha⟩
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
    · exact Finset.mem_singleton_self x
    · exact False.elim (hb ((Finset.mem_singleton.mp hx') ▸ hx))
  · right; left; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hb⟩
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
    · exact False.elim (ha hx)
    · exact hx'
  · exfalso; rcases hne with ⟨x, hx⟩
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
    · exact ha hx
    · exact hb ((Finset.mem_singleton.mp hx') ▸ hx)

/-- Remark 17 (two-strategy single-commodity active-strategies bound): for any single-commodity
congestion game `G₀` with two strategies, `G₀.activeStrategies · ()` attains at most two distinct
values as the nonnegative demand varies. -/
theorem ncard_range_activeStrategies_le_two_of_card_two {R₀ : Type*} [Finite R₀] [DecidableEq R₀]
    {G₀ : CongestionGame R₀ Unit} (hcard : (G₀.strategies ()).card = 2) :
    Nat.card (Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦
      G₀.activeStrategies μ.1 ())) ≤ 2 := by
  rcases Finset.card_eq_two.mp hcard with ⟨s₁, s₂, hne, hstr⟩
  have hnot_both : ¬ ((∃ μ₁ : {m : Unit → ℝ // IsDemand m}, G₀.activeStrategies μ₁.1 () = {s₁}) ∧
      (∃ μ₂ : {m : Unit → ℝ // IsDemand m}, G₀.activeStrategies μ₂.1 () = {s₂})) := by
    rintro ⟨⟨μ₁, h₁⟩, ⟨μ₂, h₂⟩⟩
    have hlt₁ := freeCost_lt_of_activeStrategies_eq_singleton G₀ hne hstr μ₁.2 h₁
    have hlt₂ := freeCost_lt_of_activeStrategies_eq_singleton G₀ hne.symm
      (by rw [hstr, Finset.pair_comm]) μ₂.2 h₂
    linarith
  have hbound : ∀ (T : Finset (Finset (Finset R₀))), T.card ≤ 2 →
      (∀ μ : {m : Unit → ℝ // IsDemand m}, G₀.activeStrategies μ.1 () ∈ T) →
      Nat.card (Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦
        G₀.activeStrategies μ.1 ())) ≤ 2 := by
    intro T hT hmem
    let φ : Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦
        G₀.activeStrategies μ.1 ()) → {S : Finset (Finset R₀) // S ∈ T} :=
      fun ⟨S, hS⟩ ↦ ⟨S, by rcases hS with ⟨μ, rfl⟩; exact hmem μ⟩
    have hφ : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (by simpa [φ] using congrArg Subtype.val h)
    calc
      Nat.card (Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦ G₀.activeStrategies μ.1 ()))
        ≤ Nat.card {S : Finset (Finset R₀) // S ∈ T} := Nat.card_le_card_of_injective φ hφ
      _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ 2 := hT
  by_cases h₁ : ∃ μ₁ : {m : Unit → ℝ // IsDemand m}, G₀.activeStrategies μ₁.1 () = {s₁}
  · have h₂ : ¬ ∃ μ₂ : {m : Unit → ℝ // IsDemand m}, G₀.activeStrategies μ₂.1 () = {s₂} :=
      fun h₂ ↦ hnot_both ⟨h₁, h₂⟩
    refine hbound {{s₁}, {s₁, s₂}} Finset.card_le_two fun μ ↦ ?_
    rcases subset_pair_cases (G₀.activeStrategies_nonempty μ.1 ())
        (by rw [← hstr]; exact G₀.activeStrategies_subset_strategies μ.1 ()) with h | h | h
    · simp [h]
    · exact False.elim (h₂ ⟨μ, h⟩)
    · simp [h]
  · refine hbound {{s₂}, {s₁, s₂}} Finset.card_le_two fun μ ↦ ?_
    rcases subset_pair_cases (G₀.activeStrategies_nonempty μ.1 ())
        (by rw [← hstr]; exact G₀.activeStrategies_subset_strategies μ.1 ()) with h | h | h
    · exact False.elim (h₁ ⟨μ, h⟩)
    · simp [h]
    · simp [h]

/-- Remark 17 (two-strategy single-commodity active-regime bound): for any single-commodity
congestion game `G₀` with two strategies, `G₀.activeRegime` attains at most two distinct regimes
over nonnegative demands `{m : Unit → ℝ // IsDemand m}`. -/
theorem ncard_range_activeRegime_le_two_of_two_strategies {R₀ : Type*} [Finite R₀] [DecidableEq R₀]
    {G₀ : CongestionGame R₀ Unit} (hcard : (G₀.strategies ()).card = 2) :
    Nat.card (Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦ G₀.activeRegime μ.1)) ≤ 2 := by
  cases nonempty_fintype R₀
  let f : Finset (Finset R₀) → (Unit → Finset R₀) := fun S _ ↦ S.biUnion id
  have himg : Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦ G₀.activeRegime μ.1) =
      f '' Set.range (fun μ : {m : Unit → ℝ // IsDemand m} ↦ G₀.activeStrategies μ.1 ()) := by
    ext ρ
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor <;> rintro ⟨μ, rfl⟩ <;> refine ⟨μ, ?_⟩
    · ext ⟨⟩ r; simp [f, CongestionGame.activeResources_def]
    · ext ⟨⟩ r; simp [f, CongestionGame.activeResources_def]
  rw [himg]
  exact (Nat.card_image_le (Set.toFinite _)).trans
    (ncard_range_activeStrategies_le_two_of_card_two hcard)

end CongestionGame

attribute [nolint defsWithUnderscore] IsWeakOrder relEquiv instDecidableRelRelEquiv relStrict
  instDecidableRelRelStrict IsCostClass equivCostClass CongestionGame.costOrderRegion
  CongestionGame.costClassResources costClassDemand CongestionGame.costClassGame
  CongestionGame.IsFullSingletonSingleGame IsSingleBreakPoint
  CongestionGame.activeRegimeSubregion CongestionGame.IsSubregionBoundaryPoint

end Papers.arxiv_2308_00434
