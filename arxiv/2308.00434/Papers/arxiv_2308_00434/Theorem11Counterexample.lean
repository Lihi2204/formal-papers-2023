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

public import Papers.arxiv_2308_00434.ProductUnionExamples

/-!
# Example 21, Remarks 24 and 28, Section 6 Note, and Theorem 27 Counterexample

This module completes Sections 5–6 of Roberto Cominetti, Valerio Dose, and Marco Scarsini,
*"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.bypassBraessCRG` and its properties
  (`_isCommonOD`, `_isSeriesParallelGraph`, `_hasFixedVertexSequence`,
  `_not_hasEdgeExchangeClosure`, `_not_hasMES`, `_not_isCarrierProductUnionGame`,
  `_not_gameEquiv_of_isProductUnionGame`, `braessGame_not_gameEquiv_of_isProductUnionGame`):
  Example 21, Remark 28 clause 3, and non-product-union
  impossibility results via `HasBraessTriple`.
- `Papers.arxiv_2308_00434.braessGame_strategies_card`,
  `Papers.arxiv_2308_00434.bypassBraessCRG_strategies_card`,
  `Papers.arxiv_2308_00434.braessGame_not_gameEquiv_of_isTwoLinkSeriesGame`,
  `Papers.arxiv_2308_00434.bypassBraessCRG_not_gameEquiv_of_isTwoLinkSeriesGame`:
  Remark 24 impossibility results via `IsTwoLinkSeriesGame.strategies_card_ne_three`.
- `Papers.arxiv_2308_00434.sec6SingletonGame`, `_isSingletonGame`, `_isProductUnionGame`,
  `Papers.arxiv_2308_00434.sec6SingletonGame_bypassCRG_not_hasEdgeExchangeClosure`:
  Section 6 counterexample (`MonoFlows20240107.tex`, line 1835) showing `bypassCRG`
  does not preserve edge-exchange closure even for single-commodity singleton games.
- `Papers.arxiv_2308_00434.thm11CounterexampleCRG` and its properties (`_isCommonOD`,
  `_isSeriesParallelGraph`, `_hasFixedVertexSequence`, `_hasEdgeExchangeClosure`,
  `_hasPathSplicingClosure`, `_not_gameEquiv_of_isProductUnionGame`):
  two-commodity common-OD series-parallel game on `chainSPGraph 1` satisfying conditions
  (i)–(iii) of Theorem 27 while admitting no
  `GameEquiv` from any product-union congestion game.

## Source correspondence

- Section 5: Example 21, Remark 24, Remark 28 clause 3, Theorem 27.
- Section 6, line 1835: `sec6SingletonGame` recognition note.

## Formalization Notes

- In Theorem 27 (`MonoFlows20240107.tex:1745–1779`), the routing converse requires the
  single-commodity restriction (`|H| = 1`); `thm11CounterexampleCRG` refutes the multi-commodity
  converse.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame ConstrainedRoutingGame

attribute [local instance] Classical.propDecidable

universe u v

/-! ### Unit-Strategy Flows and Product-Union Structural Invariants -/

private noncomputable def unitStratFlow {R H : Type*} (h : H) (s : Finset R) :
    H → Finset R → ℝ := fun h' s' ↦
  if h' = h ∧ s' = s then 1 else 0

private noncomputable def unitDemand {H : Type*} (h : H) : H → ℝ := fun h' ↦
  if h' = h then 1 else 0

private theorem isFeasibleFlow_unitStratFlow {R H : Type*} (G : CongestionGame R H)
    {h : H} {s : Finset R} (hs : s ∈ G.strategies h) :
    G.IsFeasibleFlow (unitDemand h) (unitStratFlow h s) := by
  rw [G.isFeasibleFlow_def]
  refine ⟨fun h' s' ↦ ?_, fun h' s' hs' ↦ ?_, fun h' ↦ ?_⟩
  · dsimp [unitStratFlow]; split_ifs <;> norm_num
  · dsimp [unitStratFlow]; split_ifs with heq
    · exact False.elim (hs' (heq.1 ▸ heq.2 ▸ hs))
    · rfl
  · dsimp [unitStratFlow, unitDemand]
    by_cases hh : h' = h
    · subst hh; simp [hs]
    · simp [hh]

private theorem isFeasibleFlow_zero {R H : Type*} (G : CongestionGame R H) :
    G.IsFeasibleFlow (0 : H → ℝ) (0 : H → Finset R → ℝ) := by
  rw [G.isFeasibleFlow_def]
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp⟩

private theorem mapFlow_eval_of_mem {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (e : GameEquiv G₁ G₂) (f : H₁ → Finset R₁ → ℝ) {h₂ : H₂} {s₂ : Finset R₂}
    (hs₂ : s₂ ∈ G₂.strategies h₂) :
    ∃ s₁ ∈ G₁.strategies (e.commodityEquiv.symm h₂),
      e.mapFlow f h₂ s₂ = f (e.commodityEquiv.symm h₂) s₁ := by
  let h₁ := e.commodityEquiv.symm h₂
  have hcom : e.commodityEquiv h₁ = h₂ := e.commodityEquiv.apply_symm_apply h₂
  have hs₂' : s₂ ∈ G₂.strategies (e.commodityEquiv h₁) := hcom.symm ▸ hs₂
  let s₁ := (e.strategyEquiv h₁).symm ⟨s₂, hs₂'⟩
  have hback : (e.strategyEquiv h₁ s₁).1 = s₂ :=
    congrArg Subtype.val ((e.strategyEquiv h₁).apply_symm_apply ⟨s₂, hs₂'⟩)
  refine ⟨s₁.1, s₁.2, ?_⟩
  have hmap := e.mapFlow_apply f h₁ s₁
  rwa [hback, hcom] at hmap

private theorem mapFlow_zero {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (e : GameEquiv G₁ G₂) : e.mapFlow 0 = 0 := by
  ext h₂ s₂
  by_cases hs₂ : s₂ ∈ G₂.strategies h₂
  · obtain ⟨_, _, hs₁⟩ := mapFlow_eval_of_mem e 0 hs₂; rw [hs₁]; rfl
  · exact (e.isFeasibleFlow_mapFlow (isFeasibleFlow_zero G₁)).eq_zero_of_not_mem hs₂

private theorem mapFlow_unitStratFlow {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (e : GameEquiv G₁ G₂) {h : H₁} {s : Finset R₁} (hs : s ∈ G₁.strategies h) :
    e.mapFlow (unitStratFlow h s) =
      unitStratFlow (e.commodityEquiv h) (e.strategyEquiv h ⟨s, hs⟩).1 := by
  ext h₂ s₂
  by_cases hh : h₂ = e.commodityEquiv h
  · subst hh
    by_cases hs₂ : s₂ ∈ G₂.strategies (e.commodityEquiv h)
    · let s₁ := (e.strategyEquiv h).symm ⟨s₂, hs₂⟩
      have hback : (e.strategyEquiv h s₁).1 = s₂ :=
        congrArg Subtype.val ((e.strategyEquiv h).apply_symm_apply ⟨s₂, hs₂⟩)
      have hmap : e.mapFlow (unitStratFlow h s) (e.commodityEquiv h) s₂ =
          unitStratFlow h s h s₁.1 := by
        have hm := e.mapFlow_apply (unitStratFlow h s) h s₁; rwa [hback] at hm
      rw [hmap]; dsimp [unitStratFlow]
      have heq : s₁.1 = s ↔ s₂ = (e.strategyEquiv h ⟨s, hs⟩).1 := by
        constructor
        · intro h1; rw [← hback]; exact congrArg Subtype.val (congrArg _ (Subtype.ext h1))
        · intro h2
          exact congrArg Subtype.val
            ((e.strategyEquiv h).injective (Subtype.ext (hback.trans h2)))
      split_ifs with hL hR hR
      · rfl
      · exact False.elim (hR ⟨rfl, heq.mp hL.2⟩)
      · exact False.elim (hL ⟨rfl, heq.mpr hR.2⟩)
      · rfl
    · rw [(e.isFeasibleFlow_mapFlow (isFeasibleFlow_unitStratFlow G₁ hs)).eq_zero_of_not_mem hs₂]
      dsimp [unitStratFlow]
      split_ifs with h22
      · exact False.elim (hs₂ (h22.2 ▸ (e.strategyEquiv h ⟨s, hs⟩).2))
      · rfl
  · have hne : e.commodityEquiv.symm h₂ ≠ h :=
      fun h1 ↦ hh (by rw [← h1, e.commodityEquiv.apply_symm_apply])
    by_cases hs₂ : s₂ ∈ G₂.strategies h₂
    · obtain ⟨_, _, hs₁⟩ := mapFlow_eval_of_mem e (unitStratFlow h s) hs₂
      rw [hs₁]; dsimp [unitStratFlow]; simp [hh, hne]
    · rw [(e.isFeasibleFlow_mapFlow (isFeasibleFlow_unitStratFlow G₁ hs)).eq_zero_of_not_mem hs₂]
      dsimp [unitStratFlow]; simp [hh]

private theorem GameEquiv.strategyCost_zero {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (e : GameEquiv G₁ G₂) (h : H₁) (s : {t // t ∈ G₁.strategies h}) :
    G₂.strategyCost 0 (e.strategyEquiv h s).1 = G₁.strategyCost 0 s.1 := by
  rw [← mapFlow_zero e]; exact e.strategyCost_mapFlow (isFeasibleFlow_zero G₁) h s

private theorem GameEquiv.strategyCost_unitStratFlow {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (e : GameEquiv G₁ G₂)
    {h₀ h₁ : H₁} {c : Finset R₁} (hc : c ∈ G₁.strategies h₀) (a : {t // t ∈ G₁.strategies h₁}) :
    G₂.strategyCost (unitStratFlow (e.commodityEquiv h₀) (e.strategyEquiv h₀ ⟨c, hc⟩).1)
        (e.strategyEquiv h₁ a).1 =
      G₁.strategyCost (unitStratFlow h₀ c) a.1 := by
  rw [← mapFlow_unitStratFlow e hc]
  exact e.strategyCost_mapFlow (isFeasibleFlow_unitStratFlow G₁ hc) h₁ a

private theorem flowLoad_zero {R H : Type*} [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (r : R) : G.flowLoad 0 r = 0 := by
  rw [G.flowLoad_def]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp

private theorem flowLoad_unitStratFlow {R H : Type*} [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {h : H} {s : Finset R} (hs : s ∈ G.strategies h) (r : R) :
    G.flowLoad (unitStratFlow h s) r = if r ∈ s then 1 else 0 := by
  rw [G.flowLoad_def, Finset.sum_eq_single h
    (fun h' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [unitStratFlow, hne])
    (fun hm ↦ False.elim (hm (Finset.mem_univ h))),
    Finset.sum_eq_single s (fun s' _ hne ↦ by simp [unitStratFlow, hne])
    (fun hm ↦ False.elim (hm hs))]
  simp [unitStratFlow]

private theorem sum_joinStrat_local {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) (g : R₁ ⊕ R₂ → ℝ) :
    ∑ r ∈ joinStrat s₁ s₂, g r =
      (∑ r₁ ∈ s₁, g (Sum.inl r₁)) + (∑ r₂ ∈ s₂, g (Sum.inr r₂)) := by
  have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  have hjoin : joinStrat s₁ s₂ =
      s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; rcases x with r₁ | r₂ <;> simp
  rw [hjoin, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl

private theorem productGame_strategyCost_joinStrat {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ) (s₁ : Finset R₁) (s₂ : Finset R₂) :
    (productGame G₁ G₂).strategyCost f (joinStrat s₁ s₂) =
      (∑ r₁ ∈ s₁, G₁.cost r₁ ((productGame G₁ G₂).flowLoad f (Sum.inl r₁))) +
        (∑ r₂ ∈ s₂, G₂.cost r₂ ((productGame G₁ G₂).flowLoad f (Sum.inr r₂))) := by
  rw [CongestionGame.strategyCost_def, sum_joinStrat_local]; simp [productGame_cost]

private theorem unionGame_strategyCost_inl {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ) (s₁ : Finset R₁) :
    (unionGame G₁ G₂).strategyCost f (joinStrat s₁ ∅) =
      ∑ r₁ ∈ s₁, G₁.cost r₁ ((unionGame G₁ G₂).flowLoad f (Sum.inl r₁)) := by
  rw [CongestionGame.strategyCost_def, sum_joinStrat_local]; simp [unionGame_cost]

private theorem unionGame_strategyCost_inr {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ) (s₂ : Finset R₂) :
    (unionGame G₁ G₂).strategyCost f (joinStrat ∅ s₂) =
      ∑ r₂ ∈ s₂, G₂.cost r₂ ((unionGame G₁ G₂).flowLoad f (Sum.inr r₂)) := by
  rw [CongestionGame.strategyCost_def, sum_joinStrat_local]; simp [unionGame_cost]

private theorem union_strategyCost_inl_unitStratFlow {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) {i₀ : H₁} {c : Finset (R₁ ⊕ R₂)}
    (hc : c ∈ (unionGame G₁ G₂).strategies (Sum.inl i₀)) (hcL : projL c ∈ G₁.strategies i₀)
    (s₁ : Finset R₁) :
    (unionGame G₁ G₂).strategyCost (unitStratFlow (Sum.inl i₀) c) (joinStrat s₁ ∅) =
      G₁.strategyCost (unitStratFlow i₀ (projL c)) s₁ := by
  rw [unionGame_strategyCost_inl, G₁.strategyCost_def]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  simp only [flowLoad_unitStratFlow _ hc, flowLoad_unitStratFlow _ hcL, mem_projL_iff]

private theorem union_strategyCost_inr_unitStratFlow {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) {j₀ : H₂} {c : Finset (R₁ ⊕ R₂)}
    (hc : c ∈ (unionGame G₁ G₂).strategies (Sum.inr j₀)) (hcR : projR c ∈ G₂.strategies j₀)
    (s₂ : Finset R₂) :
    (unionGame G₁ G₂).strategyCost (unitStratFlow (Sum.inr j₀) c) (joinStrat ∅ s₂) =
      G₂.strategyCost (unitStratFlow j₀ (projR c)) s₂ := by
  rw [unionGame_strategyCost_inr, G₂.strategyCost_def]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [flowLoad_unitStratFlow _ hc, flowLoad_unitStratFlow _ hcR, mem_projR_iff]

private theorem product_strategyCost_unitStratFlow_sub_right {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) {i₀ : H₁} {j₀ : H₂}
    {c : Finset (R₁ ⊕ R₂)} (hc : c ∈ (productGame G₁ G₂).strategies (i₀, j₀))
    (hcR : projR c ∈ G₂.strategies j₀) (s₁ : Finset R₁) (s₂ t₂ : Finset R₂) :
    (productGame G₁ G₂).strategyCost (unitStratFlow (i₀, j₀) c) (joinStrat s₁ s₂) -
      (productGame G₁ G₂).strategyCost (unitStratFlow (i₀, j₀) c) (joinStrat s₁ t₂) =
    G₂.strategyCost (unitStratFlow j₀ (projR c)) s₂ -
      G₂.strategyCost (unitStratFlow j₀ (projR c)) t₂ := by
  have hload : ∀ r₂, (productGame G₁ G₂).flowLoad (unitStratFlow (i₀, j₀) c) (Sum.inr r₂) =
      G₂.flowLoad (unitStratFlow j₀ (projR c)) r₂ := fun r₂ ↦ by
    simp only [flowLoad_unitStratFlow _ hc, flowLoad_unitStratFlow _ hcR, mem_projR_iff]
  rw [productGame_strategyCost_joinStrat, productGame_strategyCost_joinStrat,
    G₂.strategyCost_def, G₂.strategyCost_def]
  simp_rw [hload]; ring

private theorem product_strategyCost_zero_sub_right {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (s₁ : Finset R₁) (s₂ t₂ : Finset R₂) :
    (productGame G₁ G₂).strategyCost 0 (joinStrat s₁ s₂) -
      (productGame G₁ G₂).strategyCost 0 (joinStrat s₁ t₂) =
    G₂.strategyCost 0 s₂ - G₂.strategyCost 0 t₂ := by
  rw [productGame_strategyCost_joinStrat, productGame_strategyCost_joinStrat,
    G₂.strategyCost_def, G₂.strategyCost_def]
  simp [flowLoad_zero]

private theorem product_strategyCost_unitStratFlow_sub_left {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) {i₀ : H₁} {j₀ : H₂}
    {c : Finset (R₁ ⊕ R₂)} (hc : c ∈ (productGame G₁ G₂).strategies (i₀, j₀))
    (hcL : projL c ∈ G₁.strategies i₀) (s₁ t₁ : Finset R₁) (s₂ : Finset R₂) :
    (productGame G₁ G₂).strategyCost (unitStratFlow (i₀, j₀) c) (joinStrat s₁ s₂) -
      (productGame G₁ G₂).strategyCost (unitStratFlow (i₀, j₀) c) (joinStrat t₁ s₂) =
    G₁.strategyCost (unitStratFlow i₀ (projL c)) s₁ -
      G₁.strategyCost (unitStratFlow i₀ (projL c)) t₁ := by
  have hload : ∀ r₁, (productGame G₁ G₂).flowLoad (unitStratFlow (i₀, j₀) c) (Sum.inl r₁) =
      G₁.flowLoad (unitStratFlow i₀ (projL c)) r₁ := fun r₁ ↦ by
    simp only [flowLoad_unitStratFlow _ hc, flowLoad_unitStratFlow _ hcL, mem_projL_iff]
  rw [productGame_strategyCost_joinStrat, productGame_strategyCost_joinStrat,
    G₁.strategyCost_def, G₁.strategyCost_def]
  simp_rw [hload]; ring

private theorem product_strategyCost_zero_sub_left {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (s₁ t₁ : Finset R₁) (s₂ : Finset R₂) :
    (productGame G₁ G₂).strategyCost 0 (joinStrat s₁ s₂) -
      (productGame G₁ G₂).strategyCost 0 (joinStrat t₁ s₂) =
    G₁.strategyCost 0 s₁ - G₁.strategyCost 0 t₁ := by
  rw [productGame_strategyCost_joinStrat, productGame_strategyCost_joinStrat,
    G₁.strategyCost_def, G₁.strategyCost_def]
  simp [flowLoad_zero]

private theorem productGame_strategies_card {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (i : H₁) (j : H₂) :
    ((productGame G₁ G₂).strategies (i, j)).card =
      (G₁.strategies i).card * (G₂.strategies j).card := by
  have hstr : (productGame G₁ G₂).strategies (i, j) =
      (G₁.strategies i ×ˢ G₂.strategies j).image (fun q ↦ joinStrat q.1 q.2) := by
    ext s; rw [mem_productGame_strategies_iff, Finset.mem_image]
    exact ⟨fun ⟨hL, hR⟩ ↦ ⟨(projL s, projR s), Finset.mem_product.mpr ⟨hL, hR⟩,
      joinStrat_projL_projR s⟩,
      fun ⟨⟨_, _⟩, hm, h⟩ ↦ by rcases h with rfl; rw [Finset.mem_product] at hm; simp [hm.1, hm.2]⟩
  rw [hstr, Finset.card_image_of_injective _ (fun _ _ h ↦ joinStrat_injective h),
    Finset.card_product]

private theorem unionGame_strategies_inl_card {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (i : H₁) :
    ((unionGame G₁ G₂).strategies (Sum.inl i)).card = (G₁.strategies i).card := by
  have hstr : (unionGame G₁ G₂).strategies (Sum.inl i) =
      (G₁.strategies i).image (fun s₁ ↦ joinStrat s₁ (∅ : Finset R₂)) := by
    ext s; rw [mem_unionGame_strategies_inl_iff, Finset.mem_image]
    exact ⟨fun ⟨hL, hR⟩ ↦ ⟨projL s, hL, hR ▸ joinStrat_projL_projR s⟩,
      fun ⟨_, hs, h⟩ ↦ h ▸ by simp [hs]⟩
  rw [hstr, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (joinStrat_injective h)).1)]

private theorem unionGame_strategies_inr_card {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (j : H₂) :
    ((unionGame G₁ G₂).strategies (Sum.inr j)).card = (G₂.strategies j).card := by
  have hstr : (unionGame G₁ G₂).strategies (Sum.inr j) =
      (G₂.strategies j).image (fun s₂ ↦ joinStrat (∅ : Finset R₁) s₂) := by
    ext s; rw [mem_unionGame_strategies_inr_iff, Finset.mem_image]
    exact ⟨fun ⟨hL, hR⟩ ↦ ⟨projR s, hR, hL ▸ joinStrat_projL_projR s⟩,
      fun ⟨_, hs, h⟩ ↦ h ▸ by simp [hs]⟩
  rw [hstr, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (joinStrat_injective h)).2)]

private def HasBraessTriple {R H : Type*} [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (h : H) : Prop :=
  ∃ a ∈ G.strategies h, ∃ b ∈ G.strategies h, ∃ c ∈ G.strategies h,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    G.strategyCost (unitStratFlow h c) a - G.strategyCost (unitStratFlow h c) b ≠
      G.strategyCost 0 a - G.strategyCost 0 b

private theorem HasBraessTriple.map {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (e : GameEquiv G₁ G₂) {h : H₁} (ht : HasBraessTriple G₁ h) :
    HasBraessTriple G₂ (e.commodityEquiv h) := by
  rcases ht with ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hdiff⟩
  have inj : ∀ {x y : {t // t ∈ G₁.strategies h}},
      (e.strategyEquiv h x).1 = (e.strategyEquiv h y).1 → x.1 = y.1 :=
    fun hxy ↦ congrArg Subtype.val ((e.strategyEquiv h).injective (Subtype.ext hxy))
  refine ⟨_, (e.strategyEquiv h ⟨a, ha⟩).2, _, (e.strategyEquiv h ⟨b, hb⟩).2,
    _, (e.strategyEquiv h ⟨c, hc⟩).2,
    fun h1 ↦ hab (inj h1), fun h1 ↦ hac (inj h1), fun h1 ↦ hbc (inj h1), ?_⟩
  rw [e.strategyCost_unitStratFlow hc ⟨a, ha⟩, e.strategyCost_unitStratFlow hc ⟨b, hb⟩,
    e.strategyCost_zero h ⟨a, ha⟩, e.strategyCost_zero h ⟨b, hb⟩]
  exact hdiff

private theorem isProductUnionGame_not_hasBraessTriple
    {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hPU : IsProductUnionGame G) :
    ∀ {h : H}, Fintype.card H = 1 → (G.strategies h).card = 3 → ¬ HasBraessTriple G h := by
  induction hPU with
  | @singleton R H _ _ _ G hSing =>
    rintro h _ _ ⟨a, ha, b, hb, c, hc, _, hac, hbc, hdiff⟩
    obtain ⟨ra, _, rfl⟩ := (hSing.mem_strategies_iff h a).mp ha
    obtain ⟨rb, _, rfl⟩ := (hSing.mem_strategies_iff h b).mp hb
    obtain ⟨rc, _, rfl⟩ := (hSing.mem_strategies_iff h c).mp hc
    have hcost : ∀ {rx : R}, rx ≠ rc →
        G.strategyCost (unitStratFlow h {rc}) {rx} = G.strategyCost 0 {rx} := fun hne ↦ by
      rw [G.strategyCost_def, G.strategyCost_def, Finset.sum_singleton, Finset.sum_singleton,
        flowLoad_unitStratFlow G hc, flowLoad_zero]
      simp [hne]
    rw [hcost (fun heq ↦ hac (by rw [heq])), hcost (fun heq ↦ hbc (by rw [heq]))] at hdiff
    exact hdiff rfl
  | @union R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rintro (i | j) hHcard hScard ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hdiff⟩
    · have hH1 : Fintype.card H₁ = 1 := by
        have := Fintype.card_pos_iff.mpr ⟨i⟩; rw [Fintype.card_sum] at hHcard; omega
      rw [unionGame_strategies_inl_card] at hScard
      have ⟨haL, haR⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i a).mp ha
      have ⟨hbL, hbR⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i b).mp hb
      have ⟨hcL, hcR⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i c).mp hc
      have ha_eq : joinStrat (projL a) (∅ : Finset R₂) = a := haR ▸ joinStrat_projL_projR a
      have hb_eq : joinStrat (projL b) (∅ : Finset R₂) = b := hbR ▸ joinStrat_projL_projR b
      have hc_eq : joinStrat (projL c) (∅ : Finset R₂) = c := hcR ▸ joinStrat_projL_projR c
      refine ih₁ hH1 hScard ⟨projL a, haL, projL b, hbL, projL c, hcL,
        fun h1 ↦ hab (by rw [← ha_eq, ← hb_eq, h1]),
        fun h1 ↦ hac (by rw [← ha_eq, ← hc_eq, h1]),
        fun h1 ↦ hbc (by rw [← hb_eq, ← hc_eq, h1]), ?_⟩
      have hu := union_strategyCost_inl_unitStratFlow G₁ G₂ hc hcL
      have h0 : ∀ s₁, (unionGame G₁ G₂).strategyCost 0 (joinStrat s₁ ∅) = G₁.strategyCost 0 s₁ :=
        fun s₁ ↦ by rw [unionGame_strategyCost_inl, G₁.strategyCost_def]; simp [flowLoad_zero]
      rwa [← hu (projL a), ← hu (projL b), ← h0 (projL a), ← h0 (projL b), ha_eq, hb_eq]
    · have hH2 : Fintype.card H₂ = 1 := by
        have := Fintype.card_pos_iff.mpr ⟨j⟩; rw [Fintype.card_sum] at hHcard; omega
      rw [unionGame_strategies_inr_card] at hScard
      have ⟨haL, haR⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j a).mp ha
      have ⟨hbL, hbR⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j b).mp hb
      have ⟨hcL, hcR⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j c).mp hc
      have ha_eq : joinStrat (∅ : Finset R₁) (projR a) = a := haL ▸ joinStrat_projL_projR a
      have hb_eq : joinStrat (∅ : Finset R₁) (projR b) = b := hbL ▸ joinStrat_projL_projR b
      have hc_eq : joinStrat (∅ : Finset R₁) (projR c) = c := hcL ▸ joinStrat_projL_projR c
      refine ih₂ hH2 hScard ⟨projR a, haR, projR b, hbR, projR c, hcR,
        fun h1 ↦ hab (by rw [← ha_eq, ← hb_eq, h1]),
        fun h1 ↦ hac (by rw [← ha_eq, ← hc_eq, h1]),
        fun h1 ↦ hbc (by rw [← hb_eq, ← hc_eq, h1]), ?_⟩
      have hu := union_strategyCost_inr_unitStratFlow G₁ G₂ hc hcR
      have h0 : ∀ s₂, (unionGame G₁ G₂).strategyCost 0 (joinStrat ∅ s₂) = G₂.strategyCost 0 s₂ :=
        fun s₂ ↦ by rw [unionGame_strategyCost_inr, G₂.strategyCost_def]; simp [flowLoad_zero]
      rwa [← hu (projR a), ← hu (projR b), ← h0 (projR a), ← h0 (projR b), ha_eq, hb_eq]
  | @product R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rintro ⟨i, j⟩ hHcard hScard ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hdiff⟩
    rw [Fintype.card_prod] at hHcard; rw [productGame_strategies_card] at hScard
    have hH1pos := Fintype.card_pos_iff.mpr ⟨i⟩; have hH2pos := Fintype.card_pos_iff.mpr ⟨j⟩
    have hH1 : Fintype.card H₁ = 1 := by nlinarith
    have hH2 : Fintype.card H₂ = 1 := by nlinarith
    have ha' := (mem_productGame_strategies_iff G₁ G₂ (i, j) a).mp ha
    have hb' := (mem_productGame_strategies_iff G₁ G₂ (i, j) b).mp hb
    have hc' := (mem_productGame_strategies_iff G₁ G₂ (i, j) c).mp hc
    have h1pos := Finset.card_pos.mpr (G₁.strategies_nonempty i)
    have h2pos := Finset.card_pos.mpr (G₂.strategies_nonempty j)
    by_cases h1 : (G₁.strategies i).card = 1
    · have h2 : (G₂.strategies j).card = 3 := by nlinarith
      have ha_eq : joinStrat (projL c) (projR a) = a :=
        (Finset.card_le_one.mp h1.le _ ha'.1 _ hc'.1) ▸ joinStrat_projL_projR a
      have hb_eq : joinStrat (projL c) (projR b) = b :=
        (Finset.card_le_one.mp h1.le _ hb'.1 _ hc'.1) ▸ joinStrat_projL_projR b
      have hc_eq : joinStrat (projL c) (projR c) = c := joinStrat_projL_projR c
      refine ih₂ hH2 h2 ⟨projR a, ha'.2, projR b, hb'.2, projR c, hc'.2,
        fun h12 ↦ hab (by rw [← ha_eq, ← hb_eq, h12]),
        fun h12 ↦ hac (by rw [← ha_eq, h12, hc_eq]),
        fun h12 ↦ hbc (by rw [← hb_eq, h12, hc_eq]), ?_⟩
      have hu := product_strategyCost_unitStratFlow_sub_right G₁ G₂ hc hc'.2
        (projL c) (projR a) (projR b)
      have h0 := product_strategyCost_zero_sub_right G₁ G₂ (projL c) (projR a) (projR b)
      rw [ha_eq, hb_eq] at hu h0; rwa [← hu, ← h0]
    · have h1ge : 2 ≤ (G₁.strategies i).card := by omega
      have h2 : (G₂.strategies j).card = 1 := by nlinarith
      have h1_3 : (G₁.strategies i).card = 3 := by nlinarith
      have ha_eq : joinStrat (projL a) (projR c) = a :=
        (Finset.card_le_one.mp h2.le _ ha'.2 _ hc'.2) ▸ joinStrat_projL_projR a
      have hb_eq : joinStrat (projL b) (projR c) = b :=
        (Finset.card_le_one.mp h2.le _ hb'.2 _ hc'.2) ▸ joinStrat_projL_projR b
      have hc_eq : joinStrat (projL c) (projR c) = c := joinStrat_projL_projR c
      refine ih₁ hH1 h1_3 ⟨projL a, ha'.1, projL b, hb'.1, projL c, hc'.1,
        fun h12 ↦ hab (by rw [← ha_eq, ← hb_eq, h12]),
        fun h12 ↦ hac (by rw [← ha_eq, h12, hc_eq]),
        fun h12 ↦ hbc (by rw [← hb_eq, h12, hc_eq]), ?_⟩
      have hu := product_strategyCost_unitStratFlow_sub_left G₁ G₂ hc hc'.1
        (projL a) (projL b) (projR c)
      have h0 := product_strategyCost_zero_sub_left G₁ G₂ (projL a) (projL b) (projR c)
      rw [ha_eq, hb_eq] at hu h0; rwa [← hu, ← h0]

private def HasCrossingPattern {R H : Type*} [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (h₀ h₁ : H) : Prop :=
  ∃ a₀ ∈ G.strategies h₀, ∃ b₀ ∈ G.strategies h₀,
    ∃ a₁ ∈ G.strategies h₁, ∃ b₁ ∈ G.strategies h₁,
      a₀ ≠ b₀ ∧ a₁ ≠ b₁ ∧
      G.strategyCost 0 a₀ = G.strategyCost 0 b₀ ∧
      G.strategyCost 0 a₁ = G.strategyCost 0 b₁ ∧
      G.strategyCost (unitStratFlow h₀ a₀) b₀ < G.strategyCost (unitStratFlow h₀ a₀) a₀ ∧
      G.strategyCost (unitStratFlow h₀ a₀) b₁ < G.strategyCost (unitStratFlow h₀ a₀) a₁ ∧
      G.strategyCost (unitStratFlow h₀ b₀) a₀ < G.strategyCost (unitStratFlow h₀ b₀) b₀ ∧
      G.strategyCost (unitStratFlow h₀ b₀) b₁ < G.strategyCost (unitStratFlow h₀ b₀) a₁

private theorem HasCrossingPattern.map {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (e : GameEquiv G₁ G₂) {h₀ h₁ : H₁} (hc : HasCrossingPattern G₁ h₀ h₁) :
    HasCrossingPattern G₂ (e.commodityEquiv h₀) (e.commodityEquiv h₁) := by
  rcases hc with ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁,
    h0ne, h1ne, h00, h01, hlt1, hlt2, hlt3, hlt4⟩
  have inj : ∀ {h} {x y : {t // t ∈ G₁.strategies h}},
      (e.strategyEquiv h x).1 = (e.strategyEquiv h y).1 → x.1 = y.1 :=
    fun hxy ↦ congrArg Subtype.val ((e.strategyEquiv _).injective (Subtype.ext hxy))
  let hu {h₀ h₁ : H₁} {c : Finset R₁} (hc : c ∈ G₁.strategies h₀)
      (x : {t // t ∈ G₁.strategies h₁}) := e.strategyCost_unitStratFlow hc x
  refine ⟨_, (e.strategyEquiv h₀ ⟨a₀, ha₀⟩).2, _, (e.strategyEquiv h₀ ⟨b₀, hb₀⟩).2,
    _, (e.strategyEquiv h₁ ⟨a₁, ha₁⟩).2, _, (e.strategyEquiv h₁ ⟨b₁, hb₁⟩).2,
    fun h ↦ h0ne (inj h), fun h ↦ h1ne (inj h),
    by rw [e.strategyCost_zero h₀ ⟨a₀, ha₀⟩, e.strategyCost_zero h₀ ⟨b₀, hb₀⟩]; exact h00,
    by rw [e.strategyCost_zero h₁ ⟨a₁, ha₁⟩, e.strategyCost_zero h₁ ⟨b₁, hb₁⟩]; exact h01,
    by rw [hu ha₀ ⟨b₀, hb₀⟩, hu ha₀ ⟨a₀, ha₀⟩]; exact hlt1,
    by rw [hu ha₀ ⟨b₁, hb₁⟩, hu ha₀ ⟨a₁, ha₁⟩]; exact hlt2,
    by rw [hu hb₀ ⟨a₀, ha₀⟩, hu hb₀ ⟨b₀, hb₀⟩]; exact hlt3,
    by rw [hu hb₀ ⟨b₁, hb₁⟩, hu hb₀ ⟨a₁, ha₁⟩]; exact hlt4⟩

private theorem product_crossing_reduce_right {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} {i₀ i₁ : H₁} {j₀ j₁ : H₂}
    (hS0 : (G₁.strategies i₀).card = 1) (hS1 : (G₁.strategies i₁).card = 1)
    (hc : HasCrossingPattern (productGame G₁ G₂) (i₀, j₀) (i₁, j₁)) :
    HasCrossingPattern G₂ j₀ j₁ := by
  rcases hc with ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁,
    h0ne, h1ne, h00, h01, hlt1, hlt2, hlt3, hlt4⟩
  have ha₀' := (mem_productGame_strategies_iff G₁ G₂ (i₀, j₀) a₀).mp ha₀
  have hb₀' := (mem_productGame_strategies_iff G₁ G₂ (i₀, j₀) b₀).mp hb₀
  have ha₁' := (mem_productGame_strategies_iff G₁ G₂ (i₁, j₁) a₁).mp ha₁
  have hb₁' := (mem_productGame_strategies_iff G₁ G₂ (i₁, j₁) b₁).mp hb₁
  have ha₀_eq : joinStrat (projL a₀) (projR a₀) = a₀ := joinStrat_projL_projR a₀
  have hb₀_eq : joinStrat (projL a₀) (projR b₀) = b₀ :=
    (Finset.card_le_one.mp hS0.le _ hb₀'.1 _ ha₀'.1) ▸ joinStrat_projL_projR b₀
  have ha₁_eq : joinStrat (projL a₁) (projR a₁) = a₁ := joinStrat_projL_projR a₁
  have hb₁_eq : joinStrat (projL a₁) (projR b₁) = b₁ :=
    (Finset.card_le_one.mp hS1.le _ hb₁'.1 _ ha₁'.1) ▸ joinStrat_projL_projR b₁
  have hz := product_strategyCost_zero_sub_right G₁ G₂
  have hua := product_strategyCost_unitStratFlow_sub_right G₁ G₂ ha₀ ha₀'.2
  have hub := product_strategyCost_unitStratFlow_sub_right G₁ G₂ hb₀ hb₀'.2
  refine ⟨projR a₀, ha₀'.2, projR b₀, hb₀'.2, projR a₁, ha₁'.2, projR b₁, hb₁'.2,
    fun h ↦ h0ne (by rw [← ha₀_eq, ← hb₀_eq, h]), fun h ↦ h1ne (by rw [← ha₁_eq, ← hb₁_eq, h]),
    by have h := hz (projL a₀) (projR a₀) (projR b₀); rw [ha₀_eq, hb₀_eq] at h; linarith,
    by have h := hz (projL a₁) (projR a₁) (projR b₁); rw [ha₁_eq, hb₁_eq] at h; linarith,
    by have h := hua (projL a₀) (projR b₀) (projR a₀); rw [hb₀_eq, ha₀_eq] at h; linarith,
    by have h := hua (projL a₁) (projR b₁) (projR a₁); rw [hb₁_eq, ha₁_eq] at h; linarith,
    by have h := hub (projL a₀) (projR a₀) (projR b₀); rw [ha₀_eq, hb₀_eq] at h; linarith,
    by have h := hub (projL a₁) (projR b₁) (projR a₁); rw [hb₁_eq, ha₁_eq] at h; linarith⟩

private theorem product_crossing_reduce_left {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} {i₀ i₁ : H₁} {j₀ j₁ : H₂}
    (hS0 : (G₂.strategies j₀).card = 1) (hS1 : (G₂.strategies j₁).card = 1)
    (hc : HasCrossingPattern (productGame G₁ G₂) (i₀, j₀) (i₁, j₁)) :
    HasCrossingPattern G₁ i₀ i₁ := by
  rcases hc with ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁,
    h0ne, h1ne, h00, h01, hlt1, hlt2, hlt3, hlt4⟩
  have ha₀' := (mem_productGame_strategies_iff G₁ G₂ (i₀, j₀) a₀).mp ha₀
  have hb₀' := (mem_productGame_strategies_iff G₁ G₂ (i₀, j₀) b₀).mp hb₀
  have ha₁' := (mem_productGame_strategies_iff G₁ G₂ (i₁, j₁) a₁).mp ha₁
  have hb₁' := (mem_productGame_strategies_iff G₁ G₂ (i₁, j₁) b₁).mp hb₁
  have ha₀_eq : joinStrat (projL a₀) (projR a₀) = a₀ := joinStrat_projL_projR a₀
  have hb₀_eq : joinStrat (projL b₀) (projR a₀) = b₀ :=
    (Finset.card_le_one.mp hS0.le _ hb₀'.2 _ ha₀'.2) ▸ joinStrat_projL_projR b₀
  have ha₁_eq : joinStrat (projL a₁) (projR a₁) = a₁ := joinStrat_projL_projR a₁
  have hb₁_eq : joinStrat (projL b₁) (projR a₁) = b₁ :=
    (Finset.card_le_one.mp hS1.le _ hb₁'.2 _ ha₁'.2) ▸ joinStrat_projL_projR b₁
  have hz := product_strategyCost_zero_sub_left G₁ G₂
  have hua := product_strategyCost_unitStratFlow_sub_left G₁ G₂ ha₀ ha₀'.1
  have hub := product_strategyCost_unitStratFlow_sub_left G₁ G₂ hb₀ hb₀'.1
  refine ⟨projL a₀, ha₀'.1, projL b₀, hb₀'.1, projL a₁, ha₁'.1, projL b₁, hb₁'.1,
    fun h ↦ h0ne (by rw [← ha₀_eq, ← hb₀_eq, h]), fun h ↦ h1ne (by rw [← ha₁_eq, ← hb₁_eq, h]),
    by have h := hz (projL a₀) (projL b₀) (projR a₀); rw [ha₀_eq, hb₀_eq] at h; linarith,
    by have h := hz (projL a₁) (projL b₁) (projR a₁); rw [ha₁_eq, hb₁_eq] at h; linarith,
    by have h := hua (projL b₀) (projL a₀) (projR a₀); rw [hb₀_eq, ha₀_eq] at h; linarith,
    by have h := hua (projL b₁) (projL a₁) (projR a₁); rw [hb₁_eq, ha₁_eq] at h; linarith,
    by have h := hub (projL a₀) (projL b₀) (projR a₀); rw [ha₀_eq, hb₀_eq] at h; linarith,
    by have h := hub (projL b₁) (projL a₁) (projR a₁); rw [hb₁_eq, ha₁_eq] at h; linarith⟩

private theorem isProductUnionGame_not_hasCrossingPattern
    {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hPU : IsProductUnionGame G) :
    ∀ {h₀ h₁ : H}, Fintype.card H ≤ 2 →
      (G.strategies h₀).card = 2 → (G.strategies h₁).card = 2 → ¬ HasCrossingPattern G h₀ h₁ := by
  induction hPU with
  | @singleton R H _ _ _ G hSing =>
    rintro h₀ h₁ _ _ _ ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, h0ne, _, _, h01, _, hlt2, _, hlt4⟩
    obtain ⟨ra₀, _, rfl⟩ := (hSing.mem_strategies_iff h₀ a₀).mp ha₀
    obtain ⟨rb₀, _, rfl⟩ := (hSing.mem_strategies_iff h₀ b₀).mp hb₀
    obtain ⟨ra₁, _, rfl⟩ := (hSing.mem_strategies_iff h₁ a₁).mp ha₁
    obtain ⟨rb₁, _, rfl⟩ := (hSing.mem_strategies_iff h₁ b₁).mp hb₁
    have h01' : G.cost ra₁ 0 = G.cost rb₁ 0 := by
      simpa [CongestionGame.strategyCost_def, flowLoad_zero] using h01
    have hEq : ∀ {rx : R}, {rx} ∈ G.strategies h₀ →
        G.strategyCost (unitStratFlow h₀ {rx}) {rb₁} <
          G.strategyCost (unitStratFlow h₀ {rx}) {ra₁} → ra₁ = rx := by
      intro rx hrx hlt; by_contra hne
      have hla : G.strategyCost (unitStratFlow h₀ {rx}) {ra₁} = G.cost ra₁ 0 := by
        rw [G.strategyCost_def, Finset.sum_singleton, flowLoad_unitStratFlow G hrx]; simp [hne]
      have hlb : G.cost rb₁ 0 ≤ G.strategyCost (unitStratFlow h₀ {rx}) {rb₁} := by
        rw [G.strategyCost_def, Finset.sum_singleton]
        exact G.cost_le_cost_of_le rb₁ le_rfl (G.flowLoad_nonneg (fun _ _ ↦ by
          dsimp [unitStratFlow]; split_ifs <;> norm_num) rb₁)
      linarith
    exact h0ne (by rw [← hEq ha₀ hlt2, ← hEq hb₀ hlt4])
  | @union R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rintro (i₀ | j₀) (i₁ | j₁) hHcard hS0 hS1
      ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, h0ne, h1ne, h00, h01, hlt1, hlt2, hlt3, hlt4⟩
    · have hH1 : Fintype.card H₁ ≤ 2 := by rw [Fintype.card_sum] at hHcard; omega
      rw [unionGame_strategies_inl_card] at hS0 hS1
      have ⟨ha₀L, ha₀R⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i₀ a₀).mp ha₀
      have ⟨hb₀L, hb₀R⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i₀ b₀).mp hb₀
      have ⟨ha₁L, ha₁R⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i₁ a₁).mp ha₁
      have ⟨hb₁L, hb₁R⟩ := (mem_unionGame_strategies_inl_iff G₁ G₂ i₁ b₁).mp hb₁
      have ha₀_eq : joinStrat (projL a₀) (∅ : Finset R₂) = a₀ := ha₀R ▸ joinStrat_projL_projR a₀
      have hb₀_eq : joinStrat (projL b₀) (∅ : Finset R₂) = b₀ := hb₀R ▸ joinStrat_projL_projR b₀
      have ha₁_eq : joinStrat (projL a₁) (∅ : Finset R₂) = a₁ := ha₁R ▸ joinStrat_projL_projR a₁
      have hb₁_eq : joinStrat (projL b₁) (∅ : Finset R₂) = b₁ := hb₁R ▸ joinStrat_projL_projR b₁
      have h0 : ∀ s₁, (unionGame G₁ G₂).strategyCost 0 (joinStrat s₁ ∅) = G₁.strategyCost 0 s₁ :=
        fun s₁ ↦ by rw [unionGame_strategyCost_inl, G₁.strategyCost_def]; simp [flowLoad_zero]
      have ha_u := union_strategyCost_inl_unitStratFlow G₁ G₂ ha₀ ha₀L
      have hb_u := union_strategyCost_inl_unitStratFlow G₁ G₂ hb₀ hb₀L
      refine ih₁ hH1 hS0 hS1 ⟨projL a₀, ha₀L, projL b₀, hb₀L, projL a₁, ha₁L, projL b₁, hb₁L,
        fun h ↦ h0ne (by rw [← ha₀_eq, ← hb₀_eq, h]),
        fun h ↦ h1ne (by rw [← ha₁_eq, ← hb₁_eq, h]),
        by rwa [← h0 (projL a₀), ← h0 (projL b₀), ha₀_eq, hb₀_eq],
        by rwa [← h0 (projL a₁), ← h0 (projL b₁), ha₁_eq, hb₁_eq],
        by rwa [← ha_u (projL b₀), ← ha_u (projL a₀), ha₀_eq, hb₀_eq],
        by rwa [← ha_u (projL b₁), ← ha_u (projL a₁), ha₁_eq, hb₁_eq],
        by rwa [← hb_u (projL a₀), ← hb_u (projL b₀), ha₀_eq, hb₀_eq],
        by rwa [← hb_u (projL b₁), ← hb_u (projL a₁), ha₁_eq, hb₁_eq]⟩
    · have ha₀' := (mem_unionGame_strategies_inl_iff G₁ G₂ i₀ a₀).mp ha₀
      have ha₁' := (mem_unionGame_strategies_inr_iff G₁ G₂ j₁ a₁).mp ha₁
      have hb₁' := (mem_unionGame_strategies_inr_iff G₁ G₂ j₁ b₁).mp hb₁
      have hload0 : ∀ s : Finset (R₁ ⊕ R₂), projL s = ∅ →
          (unionGame G₁ G₂).strategyCost (unitStratFlow (Sum.inl i₀) a₀) s =
            (unionGame G₁ G₂).strategyCost 0 s := fun s hsL ↦ by
        have hseq : joinStrat (∅ : Finset R₁) (projR s) = s := hsL ▸ joinStrat_projL_projR s
        rw [← hseq, unionGame_strategyCost_inr, unionGame_strategyCost_inr]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        have hnot : Sum.inr r₂ ∉ a₀ := by
          rw [← mem_projR_iff, ha₀'.2]; exact Finset.notMem_empty r₂
        rw [flowLoad_unitStratFlow _ ha₀, flowLoad_zero]; simp [hnot]
      rw [hload0 a₁ ha₁'.1, hload0 b₁ hb₁'.1, h01] at hlt2; exact lt_irrefl _ hlt2
    · have ha₀' := (mem_unionGame_strategies_inr_iff G₁ G₂ j₀ a₀).mp ha₀
      have ha₁' := (mem_unionGame_strategies_inl_iff G₁ G₂ i₁ a₁).mp ha₁
      have hb₁' := (mem_unionGame_strategies_inl_iff G₁ G₂ i₁ b₁).mp hb₁
      have hload0 : ∀ s : Finset (R₁ ⊕ R₂), projR s = ∅ →
          (unionGame G₁ G₂).strategyCost (unitStratFlow (Sum.inr j₀) a₀) s =
            (unionGame G₁ G₂).strategyCost 0 s := fun s hsR ↦ by
        have hseq : joinStrat (projL s) (∅ : Finset R₂) = s := hsR ▸ joinStrat_projL_projR s
        rw [← hseq, unionGame_strategyCost_inl, unionGame_strategyCost_inl]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        have hnot : Sum.inl r₁ ∉ a₀ := by
          rw [← mem_projL_iff, ha₀'.1]; exact Finset.notMem_empty r₁
        rw [flowLoad_unitStratFlow _ ha₀, flowLoad_zero]; simp [hnot]
      rw [hload0 a₁ ha₁'.2, hload0 b₁ hb₁'.2, h01] at hlt2; exact lt_irrefl _ hlt2
    · have hH2 : Fintype.card H₂ ≤ 2 := by rw [Fintype.card_sum] at hHcard; omega
      rw [unionGame_strategies_inr_card] at hS0 hS1
      have ⟨ha₀L, ha₀R⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j₀ a₀).mp ha₀
      have ⟨hb₀L, hb₀R⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j₀ b₀).mp hb₀
      have ⟨ha₁L, ha₁R⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j₁ a₁).mp ha₁
      have ⟨hb₁L, hb₁R⟩ := (mem_unionGame_strategies_inr_iff G₁ G₂ j₁ b₁).mp hb₁
      have ha₀_eq : joinStrat (∅ : Finset R₁) (projR a₀) = a₀ := ha₀L ▸ joinStrat_projL_projR a₀
      have hb₀_eq : joinStrat (∅ : Finset R₁) (projR b₀) = b₀ := hb₀L ▸ joinStrat_projL_projR b₀
      have ha₁_eq : joinStrat (∅ : Finset R₁) (projR a₁) = a₁ := ha₁L ▸ joinStrat_projL_projR a₁
      have hb₁_eq : joinStrat (∅ : Finset R₁) (projR b₁) = b₁ := hb₁L ▸ joinStrat_projL_projR b₁
      have h0 : ∀ s₂, (unionGame G₁ G₂).strategyCost 0 (joinStrat ∅ s₂) = G₂.strategyCost 0 s₂ :=
        fun s₂ ↦ by rw [unionGame_strategyCost_inr, G₂.strategyCost_def]; simp [flowLoad_zero]
      have ha_u := union_strategyCost_inr_unitStratFlow G₁ G₂ ha₀ ha₀R
      have hb_u := union_strategyCost_inr_unitStratFlow G₁ G₂ hb₀ hb₀R
      refine ih₂ hH2 hS0 hS1 ⟨projR a₀, ha₀R, projR b₀, hb₀R, projR a₁, ha₁R, projR b₁, hb₁R,
        fun h ↦ h0ne (by rw [← ha₀_eq, ← hb₀_eq, h]),
        fun h ↦ h1ne (by rw [← ha₁_eq, ← hb₁_eq, h]),
        by rwa [← h0 (projR a₀), ← h0 (projR b₀), ha₀_eq, hb₀_eq],
        by rwa [← h0 (projR a₁), ← h0 (projR b₁), ha₁_eq, hb₁_eq],
        by rwa [← ha_u (projR b₀), ← ha_u (projR a₀), ha₀_eq, hb₀_eq],
        by rwa [← ha_u (projR b₁), ← ha_u (projR a₁), ha₁_eq, hb₁_eq],
        by rwa [← hb_u (projR a₀), ← hb_u (projR b₀), ha₀_eq, hb₀_eq],
        by rwa [← hb_u (projR b₁), ← hb_u (projR a₁), ha₁_eq, hb₁_eq]⟩
  | @product R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rintro ⟨i₀, j₀⟩ ⟨i₁, j₁⟩ hHcard hS0 hS1 hc
    rw [Fintype.card_prod] at hHcard; rw [productGame_strategies_card] at hS0 hS1
    have hH1pos := Fintype.card_pos_iff.mpr ⟨i₀⟩; have hH2pos := Fintype.card_pos_iff.mpr ⟨j₀⟩
    have hpos : ∀ {R' H'} [DecidableEq R'] (G' : CongestionGame R' H') (h' : H'),
        1 ≤ (G'.strategies h').card := fun G' h' ↦ Finset.card_pos.mpr (G'.strategies_nonempty h')
    have := hpos G₁ i₀; have := hpos G₂ j₀; have := hpos G₁ i₁; have := hpos G₂ j₁
    by_cases hH1 : Fintype.card H₁ = 1
    · have hi_eq : i₀ = i₁ := Fintype.card_le_one_iff.mp hH1.le i₀ i₁; subst hi_eq
      have hH2le : Fintype.card H₂ ≤ 2 := by nlinarith
      by_cases h1 : (G₁.strategies i₀).card = 1
      · exact ih₂ hH2le (by nlinarith) (by nlinarith) (product_crossing_reduce_right h1 h1 hc)
      · have h1ge : 2 ≤ (G₁.strategies i₀).card := by omega
        exact ih₁ (by omega) (by nlinarith) (by nlinarith)
          (product_crossing_reduce_left (by nlinarith) (by nlinarith) hc)
    · have hH1ge : 2 ≤ Fintype.card H₁ := by omega
      have hH2 : Fintype.card H₂ = 1 := by nlinarith
      have hj_eq : j₀ = j₁ := Fintype.card_le_one_iff.mp hH2.le j₀ j₁; subst hj_eq
      have hH1le : Fintype.card H₁ ≤ 2 := by nlinarith
      by_cases h2 : (G₂.strategies j₀).card = 1
      · exact ih₁ hH1le (by nlinarith) (by nlinarith) (product_crossing_reduce_left h2 h2 hc)
      · have h2ge : 2 ≤ (G₂.strategies j₀).card := by omega
        exact ih₂ (by omega) (by nlinarith) (by nlinarith)
          (product_crossing_reduce_right (by nlinarith) (by nlinarith) hc)

/-! ### Part 1: Example 21, Remark 24 Link, and Remark 28 Clause 3 -/

/-- The common-OD series-parallel bypass representation of Braess' Wheatstone network. -/
noncomputable abbrev bypassBraessCRG := bypassCRG braessGame

/-- All commodities in `bypassBraessCRG` share origin `0` and destination `Fin.last 6`. -/
theorem bypassBraessCRG_isCommonOD : bypassBraessCRG.IsCommonOD 0 (Fin.last 6) :=
  (bypassBraessCRG.isCommonOD_def 0 (Fin.last 6)).mpr fun _ ↦
    ⟨bypassCRG_origin braessGame (),
      by rw [bypassCRG_destination]; exact Fin.ext (by simp [Fintype.card_fin])⟩

/-- The underlying multigraph of `bypassBraessCRG` is a two-terminal series-parallel graph from
`0` to `Fin.last 6`. -/
theorem bypassBraessCRG_isSeriesParallelGraph :
    IsSeriesParallelGraph bypassBraessCRG.graph 0 (Fin.last 6) := by
  have hlast :
      Fin.last (Fintype.card (Fin 5) + 1) = (Fin.last 6 : Fin (Fintype.card (Fin 5) + 2)) :=
    Fin.ext (by simp [Fintype.card_fin])
  rw [bypassCRG_graph, ← hlast]
  exact chainSPGraph_isSeriesParallelGraph (Fintype.card (Fin 5))

private theorem walkVertices_chainSPGraph_eq_aux {n : ℕ} {u v₁ : Fin (n + 2)}
    {p₁ : List (Fin (n + 1) × Bool)} (hw₁ : IsDirectedWalk (chainSPGraph n) u v₁ p₁) :
    v₁ = Fin.last (n + 1) →
      ∀ {v₂ : Fin (n + 2)} {p₂ : List (Fin (n + 1) × Bool)},
        IsDirectedWalk (chainSPGraph n) u v₂ p₂ → v₂ = Fin.last (n + 1) →
          walkVertices (chainSPGraph n) u p₁ = walkVertices (chainSPGraph n) u p₂ := by
  induction hw₁ with
  | nil u =>
    rintro rfl v₂ p₂ hw₂ _
    cases hw₂ with
    | nil _ => rfl
    | cons e _ hsrc _ _ =>
      rw [chainSPGraph_src] at hsrc
      have heq := congrArg Fin.val hsrc; simp only [Fin.val_castSucc, Fin.val_last] at heq
      have := e.1.2; omega
  | @cons a b _ e₁ q₁ hsrc₁ hdst₁ _ ih =>
    rintro rfl v₂ p₂ hw₂ hv₂
    cases hw₂ with
    | nil _ =>
      subst hv₂
      rw [chainSPGraph_src] at hsrc₁
      have heq := congrArg Fin.val hsrc₁; simp only [Fin.val_castSucc, Fin.val_last] at heq
      have := e₁.1.2; omega
    | @cons _ b₂ _ e₂ q₂ hsrc₂ hdst₂ hrest₂ =>
      have hsrc₁' := hsrc₁; have hsrc₂' := hsrc₂
      rw [chainSPGraph_src] at hsrc₁' hsrc₂'
      have he12 : e₁.1 = e₂.1 := Fin.castSucc_injective _ (hsrc₁'.trans hsrc₂'.symm)
      have hb : b = b₂ := by
        rw [← hdst₁, ← hdst₂, chainSPGraph_tgt, chainSPGraph_tgt, he12]
      subst hb
      rw [walkVertices_cons, walkVertices_cons, hdst₁, hdst₂]
      exact congrArg (a :: ·) (ih rfl hrest₂ hv₂)

/-- Every bypass representation `bypassCRG G` satisfies condition (ii) (`HasFixedVertexSequence`),
because all walks in `chainSPGraph (Fintype.card R)` from `0` to `Fin.last (Fintype.card R + 1)`
visit the same vertex sequence. -/
theorem bypassCRG_hasFixedVertexSequence {R H : Type*} [Fintype R] [DecidableEq R]
    (G : CongestionGame R H) : (bypassCRG G).HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def]
  intro h p₁ hp₁ p₂ hp₂
  have hw₁ := ((bypassCRG G).routes_isDirectedPath h p₁ hp₁).walk
  have hw₂ := ((bypassCRG G).routes_isDirectedPath h p₂ hp₂).walk
  rw [bypassCRG_graph, bypassCRG_origin] at hw₁ hw₂ ⊢
  rw [bypassCRG_destination] at hw₁ hw₂
  exact walkVertices_chainSPGraph_eq_aux hw₁ rfl hw₂ rfl

/-- `bypassBraessCRG` satisfies condition (ii) (`HasFixedVertexSequence`). -/
theorem bypassBraessCRG_hasFixedVertexSequence : bypassBraessCRG.HasFixedVertexSequence :=
  bypassCRG_hasFixedVertexSequence braessGame

private theorem chainSPGraph_walk_length_and_fst_aux {n : ℕ} {u v : Fin (n + 2)}
    {q : List (Fin (n + 1) × Bool)} (hw : IsDirectedWalk (chainSPGraph n) u v q) :
    v = Fin.last (n + 1) →
      q.length + u.1 = n + 1 ∧ ∀ (i : ℕ) (hi : i < q.length), (q[i]'hi).1.1 = u.1 + i := by
  induction hw with
  | nil _ =>
    rintro rfl; exact ⟨by simp, fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩
  | @cons a b _ e p hsrc hdst _ ih =>
    intro hv
    rw [chainSPGraph_src] at hsrc; rw [chainSPGraph_tgt] at hdst
    have ha : e.1.1 = a.1 := by simpa using congrArg Fin.val hsrc
    have hb : b.1 = a.1 + 1 := by
      have hb' := congrArg Fin.val hdst; simp only [Fin.val_succ] at hb'; omega
    obtain ⟨hlen, hget⟩ := ih hv
    refine ⟨by simp only [List.length_cons]; omega, fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa using ha
    | succ i' => have ih2 := hget i' (by simpa using hi); simp only [List.getElem_cons_succ]; omega

private theorem bypassRoute_length_and_get {R : Type*} [Fintype R] [DecidableEq R]
    {G : CongestionGame R Unit} {s : Finset R} (hs : s ∈ G.strategies ()) :
    (bypassRoute s).length = Fintype.card R + 1 ∧
      (∀ (i : ℕ) (hi : i < (bypassRoute s).length), ((bypassRoute s)[i]'hi).1.1 = i) ∧
      ∀ (r : R) (hi : (Fintype.equivFin R r).1 < (bypassRoute s).length),
        (bypassRoute s)[(Fintype.equivFin R r).1]'hi =
          ((Fintype.equivFin R r).castSucc, decide (r ∈ s)) := by
  have hp : bypassRoute s ∈ (bypassCRG G).routes () := by
    rw [bypassCRG_routes]; exact Finset.mem_image_of_mem _ hs
  have hw := ((bypassCRG G).routes_isDirectedPath () (bypassRoute s) hp).walk
  rw [bypassCRG_graph, bypassCRG_origin, bypassCRG_destination] at hw
  have hlg := chainSPGraph_walk_length_and_fst_aux hw rfl
  have hlen : (bypassRoute s).length = Fintype.card R + 1 := by simpa using hlg.1
  have hfst : ∀ (i : ℕ) (hi : i < (bypassRoute s).length),
      ((bypassRoute s)[i]'hi).1.1 = i := fun i hi ↦ by simpa using hlg.2 i hi
  refine ⟨hlen, hfst, fun r hi ↦ ?_⟩
  let k : Fin (Fintype.card R + 1) := (Fintype.equivFin R r).castSucc
  have hfst_r : ((bypassRoute s)[(Fintype.equivFin R r).1]'hi).1 = k := by
    ext; simpa [k] using hfst _ hi
  have hmem_top : (k, true) ∈ bypassRoute s ↔ r ∈ s := mem_bypassRoute_top_iff s r
  rcases hprod : (bypassRoute s)[(Fintype.equivFin R r).1]'hi with ⟨k', b⟩
  have hk' : k' = k := by rw [← hfst_r, hprod]
  subst hk'
  cases b
  · have hnot : r ∉ s := fun hr ↦ by
      obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp (hmem_top.mpr hr)
      have hm_eq : m = (Fintype.equivFin R r).1 := by
        have := congrArg (fun x : Fin (Fintype.card R + 1) × Bool ↦ x.1.1) hmeq
        rw [hfst m hm] at this; exact this
      subst hm_eq; rw [hprod] at hmeq
      exact Bool.false_ne_true (Prod.mk.inj hmeq).2
    simp [k, hnot]
  · simp [k, hmem_top.mp (hprod ▸ List.getElem_mem hi)]

private theorem bypass_exchange_single {R : Type*} [Fintype R] [DecidableEq R]
    {G : CongestionGame R Unit} (hexch : (bypassCRG G).HasEdgeExchangeClosure)
    {X Y : Finset R} (hX : X ∈ G.strategies ()) (hY : Y ∈ G.strategies ()) (r : R) :
    ∃ Z ∈ G.strategies (), (r ∈ Z ↔ r ∈ Y) ∧ ∀ r' ≠ r, (r' ∈ Z ↔ r' ∈ X) := by
  let p₁ := bypassRoute X; let p₂ := bypassRoute Y
  have hp₁ : p₁ ∈ (bypassCRG G).routes () := by
    rw [bypassCRG_routes]; exact Finset.mem_image_of_mem _ hX
  have hp₂ : p₂ ∈ (bypassCRG G).routes () := by
    rw [bypassCRG_routes]; exact Finset.mem_image_of_mem _ hY
  obtain ⟨hlen₁, hfst₁, hget₁⟩ := bypassRoute_length_and_get hX
  obtain ⟨hlen₂, _, hget₂⟩ := bypassRoute_length_and_get hY
  let i := (Fintype.equivFin R r).1
  have hi₁ : i < p₁.length := by rw [hlen₁]; exact Nat.lt_succ_of_lt (Fintype.equivFin R r).2
  have hi₂ : i < p₂.length := by rw [hlen₂]; exact Nat.lt_succ_of_lt (Fintype.equivFin R r).2
  have hp1i : p₁[i]'hi₁ = ((Fintype.equivFin R r).castSucc, decide (r ∈ X)) := hget₁ r hi₁
  have hp2i : p₂[i]'hi₂ = ((Fintype.equivFin R r).castSucc, decide (r ∈ Y)) := hget₂ r hi₂
  have hsrc : (bypassCRG G).graph.src (p₁[i]'hi₁) = (bypassCRG G).graph.src (p₂[i]'hi₂) := by
    rw [bypassCRG_graph, hp1i, hp2i, chainSPGraph_src, chainSPGraph_src]
  have hdst : (bypassCRG G).graph.tgt (p₁[i]'hi₁) = (bypassCRG G).graph.tgt (p₂[i]'hi₂) := by
    rw [bypassCRG_graph, hp1i, hp2i, chainSPGraph_tgt, chainSPGraph_tgt]
  have hmem := (hasEdgeExchangeClosure_def _).mp hexch () p₁ hp₁ p₂ hp₂ ⟨i, hi₁⟩ ⟨i, hi₂⟩ hsrc hdst
  rw [bypassCRG_routes, Finset.mem_image] at hmem
  rcases hmem with ⟨Z, hZ, hZeq⟩
  dsimp only [Fin.getElem_fin] at hZeq
  refine ⟨Z, hZ, ?_, fun r' hr' ↦ ?_⟩
  · rw [← mem_bypassRoute_top_iff Z r, hZeq]
    constructor
    · intro h
      obtain ⟨m, hm_lt, hmeq⟩ := List.mem_iff_getElem.mp h
      have hm_len : m < p₁.length := by simpa using hm_lt
      by_cases hm : m = i
      · subst hm; rw [List.getElem_set_self, hp2i] at hmeq
        exact of_decide_eq_true (Prod.mk.inj hmeq).2
      · rw [List.getElem_set_ne (Ne.symm hm) (by simpa using hm_len)] at hmeq
        have hc := congrArg (fun x : Fin (Fintype.card R + 1) × Bool ↦ x.1.1) hmeq
        rw [hfst₁ m hm_len] at hc
        exact False.elim (hm (by simpa [i] using hc))
    · intro hrY
      have heq : ((Fintype.equivFin R r).castSucc, true) =
          (p₁.set i (p₂[i]'hi₂))[i]'(by simpa using hi₁) := by
        rw [List.getElem_set_self, hp2i]; simp [hrY]
      exact heq ▸ List.getElem_mem _
  · let i' := (Fintype.equivFin R r').1
    have hi'₁ : i' < p₁.length := by rw [hlen₁]; exact Nat.lt_succ_of_lt (Fintype.equivFin R r').2
    have hi'i : i' ≠ i := fun h ↦ hr' ((Fintype.equivFin R).injective (Fin.ext h))
    rw [← mem_bypassRoute_top_iff Z r', hZeq]
    constructor
    · intro h
      obtain ⟨m, hm_lt, hmeq⟩ := List.mem_iff_getElem.mp h
      have hm_len : m < p₁.length := by simpa using hm_lt
      by_cases hm : m = i
      · subst hm; rw [List.getElem_set_self, hp2i] at hmeq
        have hc := congrArg (fun x : Fin (Fintype.card R + 1) × Bool ↦ x.1.1) hmeq
        exact False.elim (hi'i (by simpa [i, i'] using hc.symm))
      · rw [List.getElem_set_ne (Ne.symm hm) (by simpa using hm_len)] at hmeq
        exact (mem_bypassRoute_top_iff X r').mp (hmeq ▸ List.getElem_mem hm_len)
    · intro hrX
      have hget := hget₁ r' hi'₁; simp only [hrX, decide_true] at hget
      have heq : ((Fintype.equivFin R r').castSucc, true) =
          (p₁.set i (p₂[i]'hi₂))[i']'(by simpa using hi'₁) := by
        rw [List.getElem_set_ne (Ne.symm hi'i) (by simpa using hi'₁), hget]
      exact heq ▸ List.getElem_mem _

private noncomputable def braessWeight (r : Fin 5) : ℝ := if r = 0 ∨ r = 4 then 1 else 0

private noncomputable def braessBase (s : Finset (Fin 5)) : ℝ := ∑ r ∈ s, braessGame.cost r 0

private noncomputable def braessOverlap (s t : Finset (Fin 5)) : ℝ :=
  ∑ r ∈ s, if r ∈ t then braessWeight r else 0

private theorem braessOverlap_symm (s t : Finset (Fin 5)) :
    braessOverlap s t = braessOverlap t s := by
  simp only [braessOverlap, Finset.sum_ite_mem, Finset.inter_comm]

private theorem braessOverlap_le (s t : Finset (Fin 5)) :
    braessOverlap s t ≤ braessOverlap s s := by
  simp only [braessOverlap, Finset.sum_ite_mem, Finset.inter_self]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun r _ _ ↦ by
    dsimp [braessWeight]; split_ifs <;> norm_num

private theorem braessGame_cost_decomp (r : Fin 5) (y : ℝ) :
    braessGame.cost r y = braessGame.cost r 0 + braessWeight r * y := by
  fin_cases r <;> simp [braessGame_cost, braessWeight]

private theorem braessGame_strategyCost_eq_sum (f : Unit → Finset (Fin 5) → ℝ)
    (s : Finset (Fin 5)) :
    braessGame.strategyCost f s =
      braessBase s + ∑ t ∈ braessGame.strategies (), braessOverlap s t * f () t := by
  rw [braessGame.strategyCost_def]
  have h1 : ∑ r ∈ s, braessGame.cost r (braessGame.flowLoad f r) =
      ∑ r ∈ s, (braessGame.cost r 0 + braessWeight r *
        ∑ t ∈ braessGame.strategies (), if r ∈ t then f () t else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [braessGame_cost_decomp, braessGame.flowLoad_def, Fintype.sum_unique]
  rw [h1, Finset.sum_add_distrib]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp [braessOverlap]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring

private theorem braessGame_strategyCost_unitStratFlow {z : Finset (Fin 5)}
    (hz : z ∈ braessGame.strategies ()) (s : Finset (Fin 5)) :
    braessGame.strategyCost (unitStratFlow () z) s = braessBase s + braessOverlap s z := by
  rw [braessGame_strategyCost_eq_sum, Finset.sum_eq_single z]
  · simp [unitStratFlow]
  · intro t _ htz; simp [unitStratFlow, htz]
  · intro h; exact False.elim (h hz)

private theorem braessGame_strategyCost_zero (s : Finset (Fin 5)) :
    braessGame.strategyCost 0 s = braessBase s := by
  simp [braessGame_strategyCost_eq_sum]

private theorem braessGame_sum_two_eq_flowLoad (f : Unit → Finset (Fin 5) → ℝ) :
    (∑ t ∈ braessGame.strategies (), if (2 : Fin 5) ∈ t then f () t else 0) =
      braessGame.flowLoad f 2 := by
  rw [braessGame.flowLoad_def, Fintype.sum_unique]

private theorem braessGame_sum_eq (f : Unit → Finset (Fin 5) → ℝ) {r : ℝ}
    (hf : braessGame.IsFeasibleFlow (braessDemand r) f) :
    ∑ s ∈ braessGame.strategies (), f () s = r := by
  have hs := hf.sum_eq (); rwa [braessDemand_apply] at hs

/-- Remark 24: the single commodity of `braessGame` has exactly `3` feasible strategies. -/
theorem braessGame_strategies_card : (braessGame.strategies ()).card = 3 := by
  have hle3 : (braessGame.strategies ()).card ≤ 3 := by
    rw [braessGame_strategies]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hpos := Finset.card_pos.mpr (braessGame.strategies_nonempty ())
  have hne1 : (braessGame.strategies ()).card ≠ 1 := by
    intro h1; obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
    obtain ⟨hw1, hl1⟩ := braessGame_isWardropEquilibrium_low (r := 1) (by norm_num) le_rfl
    obtain ⟨hw2, hl2⟩ := braessGame_isWardropEquilibrium_high (r := 2) le_rfl
    have hs1 := braessGame_sum_eq _ hw1.isFeasibleFlow
    have hs2 := braessGame_sum_eq _ hw2.isFeasibleFlow
    rw [hA, Finset.sum_singleton] at hs1 hs2
    rw [← braessGame_sum_two_eq_flowLoad, hA, Finset.sum_singleton, hs1] at hl1
    rw [← braessGame_sum_two_eq_flowLoad, hA, Finset.sum_singleton, hs2] at hl2
    by_cases h2 : (2 : Fin 5) ∈ A <;> simp [h2] at hl1 hl2
  have hne2 : (braessGame.strategies ()).card ≠ 2 := by
    intro h2; obtain ⟨A, B, hAB_init, hS_init⟩ := Finset.card_eq_two.mp h2
    have h2_ex : ∃ (A' B' : Finset (Fin 5)), A' ≠ B' ∧
        braessGame.strategies () = {A', B'} ∧ (2 : Fin 5) ∈ A' ∧ (2 : Fin 5) ∉ B' := by
      obtain ⟨hw1, hl1⟩ := braessGame_isWardropEquilibrium_low (r := 1) (by norm_num) le_rfl
      obtain ⟨hw2, hl2⟩ := braessGame_isWardropEquilibrium_high (r := 2) le_rfl
      have hfl1 := braessGame_sum_two_eq_flowLoad (braessFlow 1 0 0)
      rw [hS_init, Finset.sum_pair hAB_init, hl1] at hfl1
      have hfl2 := braessGame_sum_two_eq_flowLoad (braessFlow 0 (2 / 2) (2 / 2))
      rw [hS_init, Finset.sum_pair hAB_init, hl2] at hfl2
      have hs2 := braessGame_sum_eq _ hw2.isFeasibleFlow
      rw [hS_init, Finset.sum_pair hAB_init] at hs2
      by_cases hA2 : (2 : Fin 5) ∈ A <;> by_cases hB2 : (2 : Fin 5) ∈ B
      · simp [hA2, hB2] at hfl2; linarith
      · exact ⟨A, B, hAB_init, hS_init, hA2, hB2⟩
      · exact ⟨B, A, hAB_init.symm, by rw [hS_init, Finset.pair_comm], hB2, hA2⟩
      · simp [hA2, hB2] at hfl1
    rcases h2_ex with ⟨A, B, hAB, hS, h2A, h2B⟩
    have hAmem : A ∈ braessGame.strategies () := by rw [hS]; simp
    have hBmem : B ∈ braessGame.strategies () := by rw [hS]; simp
    have hcost_diff : ∀ f : Unit → Finset (Fin 5) → ℝ,
        braessGame.strategyCost f A - braessGame.strategyCost f B =
          (braessBase A - braessBase B) + (braessOverlap A A - braessOverlap B A) * f () A +
            (braessOverlap A B - braessOverlap B B) * f () B := fun f ↦ by
      simp_rw [braessGame_strategyCost_eq_sum, hS, Finset.sum_pair hAB]; ring
    have hAB_eq : ∀ {r : ℝ} {f : Unit → Finset (Fin 5) → ℝ},
        braessGame.IsWardropEquilibrium (braessDemand r) f →
        braessGame.flowLoad f 2 = 2 - r → 1 < r → r < 2 →
        braessGame.strategyCost f A = braessGame.strategyCost f B ∧
          f () A = 2 - r ∧ f () B = 2 * r - 2 := by
      intro r f hf hfl hr1 hr2
      have hsum := braessGame_sum_eq f hf.isFeasibleFlow
      rw [hS, Finset.sum_pair hAB] at hsum
      have hload2 : braessGame.flowLoad f 2 = f () A := by
        rw [← braessGame_sum_two_eq_flowLoad, hS, Finset.sum_pair hAB]; simp [h2A, h2B]
      exact ⟨le_antisymm (hf.strategyCost_le hAmem (by linarith) hBmem)
        (hf.strategyCost_le hBmem (by linarith) hAmem), by linarith, by linarith⟩
    obtain ⟨hw_a, hl_a⟩ := braessGame_isWardropEquilibrium_mid (r := 5 / 4)
      (by norm_num) (by norm_num)
    obtain ⟨hce_a, hfa_A, hfa_B⟩ := hAB_eq hw_a hl_a (by norm_num) (by norm_num)
    obtain ⟨hw_b, hl_b⟩ := braessGame_isWardropEquilibrium_mid (r := 3 / 2)
      (by norm_num) (by norm_num)
    obtain ⟨hce_b, hfb_A, hfb_B⟩ := hAB_eq hw_b hl_b (by norm_num) (by norm_num)
    have hdiff_a := hcost_diff (braessFlow (2 - 5 / 4) (5 / 4 - 1) (5 / 4 - 1))
    have hdiff_b := hcost_diff (braessFlow (2 - 3 / 2) (3 / 2 - 1) (3 / 2 - 1))
    rw [hce_a, sub_self, hfa_A, hfa_B] at hdiff_a
    rw [hce_b, sub_self, hfb_A, hfb_B] at hdiff_b
    have hu_nn : 0 ≤ braessOverlap A A - braessOverlap B A := by
      linarith [braessOverlap_le A B, braessOverlap_symm A B]
    have hv_np : braessOverlap A B - braessOverlap B B ≤ 0 := by
      linarith [braessOverlap_le B A, braessOverlap_symm A B]
    let f' : Unit → Finset (Fin 5) → ℝ := fun _ s ↦ if s = A ∨ s = B then 1 else 0
    have hf'_feas : braessGame.IsFeasibleFlow (braessDemand 2) f' := by
      rw [braessGame.isFeasibleFlow_def]
      refine ⟨fun _ s ↦ by dsimp [f']; split_ifs <;> norm_num, fun _ s hs ↦ ?_, fun _ ↦ ?_⟩
      · rw [hS, Finset.mem_insert, Finset.mem_singleton] at hs; simp [f', hs]
      · rw [hS, Finset.sum_pair hAB, braessDemand_apply]; simp [f']; norm_num
    have hf'_cost : braessGame.strategyCost f' A = braessGame.strategyCost f' B := by
      have h := hcost_diff f'
      simp only [f', true_or, or_true, ↓reduceIte, mul_one] at h; linarith
    have hf'_eq : braessGame.IsWardropEquilibrium (braessDemand 2) f' := by
      rw [braessGame.isWardropEquilibrium_def]
      refine ⟨hf'_feas, fun _ s hs _ s' hs' ↦ ?_⟩
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hs hs'
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> linarith [hf'_cost]
    have h2_0 := braessGame_eqLoad_edge_two_high le_rfl
      ((braessGame.isEquilibriumLoad_def _ _).mpr ⟨f', hf'_eq, rfl⟩)
    have h2_1 : braessGame.flowLoad f' 2 = 1 := by
      rw [← braessGame_sum_two_eq_flowLoad, hS, Finset.sum_pair hAB]; simp [f', h2A, h2B]
    linarith
  omega

private theorem not_hasEdgeExchangeClosure_of_strategies_card_three
    {R : Type*} [Fintype R] [DecidableEq R] {G : CongestionGame R Unit}
    (hcard : (G.strategies ()).card = 3) : ¬ (bypassCRG G).HasEdgeExchangeClosure := by
  intro hexch
  have hsingle : ∀ X ∈ G.strategies (), ∀ Y ∈ G.strategies (), X ≠ Y →
      ∀ r₁ r₂ : R, r₁ ≠ r₂ → (r₁ ∈ X ↔ r₁ ∉ Y) → (r₂ ∈ X ↔ r₂ ∉ Y) → False := by
    intro X hX Y hY hXY r₁ r₂ hr12 hr1 hr2
    obtain ⟨Z₁, hZ₁, hZ₁_r1, hZ₁_other⟩ := bypass_exchange_single hexch hX hY r₁
    obtain ⟨Z₂, hZ₂, hZ₂_r2, hZ₂_other⟩ := bypass_exchange_single hexch hX hY r₂
    have hZ₁_r2 := hZ₁_other r₂ hr12.symm; have hZ₂_r1 := hZ₂_other r₁ hr12
    have hXZ₁ : X ≠ Z₁ := fun h ↦ by rw [← h] at hZ₁_r1; tauto
    have hYZ₁ : Y ≠ Z₁ := fun h ↦ by rw [← h] at hZ₁_r2; tauto
    have hXZ₂ : X ≠ Z₂ := fun h ↦ by rw [← h] at hZ₂_r2; tauto
    have hYZ₂ : Y ≠ Z₂ := fun h ↦ by rw [← h] at hZ₂_r1; tauto
    have hZ₁₂ : Z₁ ≠ Z₂ := fun h ↦ by rw [← h] at hZ₂_r1; tauto
    have hsub : {X, Y, Z₁, Z₂} ⊆ G.strategies () := fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({X, Y, Z₁, Z₂} : Finset (Finset R)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hXY, hXZ₁, hXZ₂]),
        Finset.card_insert_of_notMem (by simp [hYZ₁, hYZ₂]), Finset.card_pair hZ₁₂]
    have := Finset.card_le_card hsub; omega
  have hpar : ∀ X ∈ G.strategies (), ∀ Y ∈ G.strategies (), X ≠ Y →
      X.card % 2 ≠ Y.card % 2 := by
    intro X hX Y hY hXY
    obtain ⟨r, hr⟩ : ∃ r : R, r ∈ X ↔ r ∉ Y := by
      by_contra hno; push Not at hno
      exact hXY (Finset.ext fun r ↦ by have := hno r; tauto)
    have huniq : ∀ r' ≠ r, r' ∈ X ↔ r' ∈ Y := fun r' hr' ↦ by
      by_contra hne; exact hsingle X hX Y hY hXY r' r hr' (by tauto) hr
    by_cases hrX : r ∈ X
    · have hrY : r ∉ Y := fun h ↦ (hr.mp hrX) h
      have hins : X = insert r Y := by
        ext x; by_cases hx : x = r
        · subst hx; simp [hrX]
        · simp [hx, huniq x hx]
      rw [hins, Finset.card_insert_of_notMem hrY]; omega
    · have hrY : r ∈ Y := by tauto
      have hins : Y = insert r X := by
        ext x; by_cases hx : x = r
        · subst hx; simp [hrY]
        · simp [hx, (huniq x hx).symm]
      rw [hins, Finset.card_insert_of_notMem hrX]; omega
  obtain ⟨A, B, C, hAB, hAC, hBC, hS⟩ := Finset.card_eq_three.mp hcard
  have pAB := hpar A (by rw [hS]; simp) B (by rw [hS]; simp) hAB
  have pAC := hpar A (by rw [hS]; simp) C (by rw [hS]; simp) hAC
  have pBC := hpar B (by rw [hS]; simp) C (by rw [hS]; simp) hBC
  omega

/-- Remark 28 clause 3: `bypassBraessCRG` fails condition (iii) (`HasEdgeExchangeClosure`), since
the single-commodity game `braessGame` has `3` distinct feasible strategies. -/
theorem bypassBraessCRG_not_hasEdgeExchangeClosure : ¬ bypassBraessCRG.HasEdgeExchangeClosure :=
  not_hasEdgeExchangeClosure_of_strategies_card_three braessGame_strategies_card

/-- Example 21: the common-OD series-parallel bypass routing game `bypassBraessCRG.toCongestionGame`
admits no monotonic equilibrium selection (MES), since the bridge edge load drops from `1` at
demand `1` to `0` at demand `2`. -/
theorem bypassBraessCRG_not_hasMES : ¬ bypassBraessCRG.toCongestionGame.HasMES := by
  refine (bypassCRGEquiv braessGame).not_hasMES_of_load_drop
    (r₁ := (2 : Fin 5)) (r₂ := ((Fintype.equivFin (Fin 5) 2).castSucc, true))
    (fun _ s ↦ (mem_bypassCRGEquiv_strategyEquiv_top_iff braessGame () s 2).symm)
    (isDemand_braessDemand (by norm_num : (0 : ℝ) ≤ 1))
    (isDemand_braessDemand (by norm_num : (0 : ℝ) ≤ 2))
    (fun _ ↦ by norm_num) (c₁ := 1) (c₂ := 0) (by norm_num)
    (fun _ hx ↦ braessGame_eqLoad_edge_two_low (by norm_num) le_rfl hx)
    (fun _ hx ↦ braessGame_eqLoad_edge_two_high le_rfl hx)

/-- `braessGame` exhibits a `HasBraessTriple` witness on its three feasible strategies. -/
private theorem braessGame_hasBraessTriple : HasBraessTriple braessGame () := by
  by_contra hno
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp braessGame_strategies_card
  have ha : a ∈ braessGame.strategies () := by rw [hS]; simp
  have hb : b ∈ braessGame.strategies () := by rw [hS]; simp
  have hc : c ∈ braessGame.strategies () := by rw [hS]; simp
  have hsumS : ∀ g : Finset (Fin 5) → ℝ,
      ∑ t ∈ braessGame.strategies (), g t = g a + g b + g c := fun g ↦ by
    rw [hS, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  have hcost_eq : ∀ (f : Unit → Finset (Fin 5) → ℝ) (s : Finset (Fin 5)),
      braessGame.strategyCost f s = braessBase s + braessOverlap s a * f () a +
        braessOverlap s b * f () b + braessOverlap s c * f () c := fun f s ↦ by
    rw [braessGame_strategyCost_eq_sum, hsumS]; ring
  have htriple : ∀ {x y z : Finset (Fin 5)},
      x ∈ braessGame.strategies () → y ∈ braessGame.strategies () →
      z ∈ braessGame.strategies () → x ≠ y → x ≠ z → y ≠ z →
      braessOverlap x z = braessOverlap y z := fun {x y z} hx hy hz hxy hxz hyz ↦ by
    have heq : braessGame.strategyCost (unitStratFlow () z) x -
        braessGame.strategyCost (unitStratFlow () z) y =
        braessGame.strategyCost 0 x - braessGame.strategyCost 0 y := by
      by_contra hne; exact hno ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hne⟩
    rw [braessGame_strategyCost_unitStratFlow hz x, braessGame_strategyCost_unitStratFlow hz y,
      braessGame_strategyCost_zero x, braessGame_strategyCost_zero y] at heq
    linarith
  have hab_c := htriple ha hb hc hab hac hbc
  have hbc_a := htriple hb hc ha hbc hab.symm hac.symm
  let K : ℝ := braessOverlap a b
  have hKab : braessOverlap a b = K := rfl
  have hKba : braessOverlap b a = K := (braessOverlap_symm b a).trans hKab
  have hKca : braessOverlap c a = K := hbc_a.symm.trans hKba
  have hKac : braessOverlap a c = K := (braessOverlap_symm a c).trans hKca
  have hKbc : braessOverlap b c = K := hab_c.symm.trans hKac
  have hKcb : braessOverlap c b = K := (braessOverlap_symm c b).trans hKbc
  let d : Finset (Fin 5) → ℝ := fun s ↦ braessOverlap s s - K
  have hd_nn : ∀ s ∈ braessGame.strategies (), 0 ≤ d s := fun s hs ↦ by
    rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h <;> rw [h]
    · exact sub_nonneg.mpr (hKab ▸ braessOverlap_le a b)
    · exact sub_nonneg.mpr (hKba ▸ braessOverlap_le b a)
    · exact sub_nonneg.mpr (hKca ▸ braessOverlap_le c a)
  have hcost_sep : ∀ (r : ℝ) (f : Unit → Finset (Fin 5) → ℝ),
      braessGame.IsFeasibleFlow (braessDemand r) f → ∀ s ∈ braessGame.strategies (),
        braessGame.strategyCost f s = braessBase s + d s * f () s + K * r := by
    intro r f hf s hs
    have hsum : f () a + f () b + f () c = r := by
      have hs' := braessGame_sum_eq f hf; rwa [hsumS] at hs'
    rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h <;> rw [h]
    · rw [hcost_eq f a, hKab, hKac, ← hsum]; dsimp [d]; ring
    · rw [hcost_eq f b, hKba, hKbc, ← hsum]; dsimp [d]; ring
    · rw [hcost_eq f c, hKca, hKcb, ← hsum]; dsimp [d]; ring
  obtain ⟨hw1, hl1⟩ := braessGame_isWardropEquilibrium_low (r := 1) (by norm_num) le_rfl
  obtain ⟨hw2, hl2⟩ := braessGame_isWardropEquilibrium_high (r := 2) le_rfl
  let f₁ := braessFlow 1 0 0; let f₂ := braessFlow 0 (2 / 2) (2 / 2)
  have hl1' : braessGame.flowLoad f₁ 2 = 1 := hl1
  have hl2' : braessGame.flowLoad f₂ 2 = 0 := hl2
  have hmem2_1 : ∀ s ∈ braessGame.strategies (), 0 < f₁ () s → (2 : Fin 5) ∈ s := by
    intro s hs hpos; by_contra h2n
    have hs1 := braessGame_sum_eq f₁ hw1.isFeasibleFlow
    have hf2 := (braessGame_sum_two_eq_flowLoad f₁).trans hl1'
    have hcomb : (∑ t ∈ braessGame.strategies (), if (2 : Fin 5) ∈ t then 0 else f₁ () t) +
        (∑ t ∈ braessGame.strategies (), if (2 : Fin 5) ∈ t then f₁ () t else 0) =
        ∑ t ∈ braessGame.strategies (), f₁ () t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
    have hle : f₁ () s ≤ ∑ t ∈ braessGame.strategies (),
        if (2 : Fin 5) ∈ t then 0 else f₁ () t := by
      simpa [h2n] using Finset.single_le_sum
        (f := fun t ↦ if (2 : Fin 5) ∈ t then (0 : ℝ) else f₁ () t)
        (fun t _ ↦ by split_ifs <;> [exact le_rfl; exact hw1.isFeasibleFlow.nonneg () t]) hs
    linarith
  have hnot2_2 : ∀ s, 0 < f₂ () s → (2 : Fin 5) ∉ s := fun s hpos h2m ↦ by
    by_cases hs : s ∈ braessGame.strategies ()
    · have hle : f₂ () s ≤ braessGame.flowLoad f₂ 2 := by
        rw [← braessGame_sum_two_eq_flowLoad]
        simpa [h2m] using Finset.single_le_sum
          (f := fun t ↦ if (2 : Fin 5) ∈ t then f₂ () t else (0 : ℝ))
          (fun t _ ↦ by split_ifs <;> [exact hw2.isFeasibleFlow.nonneg () t; exact le_rfl]) hs
      linarith [hl2']
    · exact absurd (hw2.isFeasibleFlow.eq_zero_of_not_mem hs) hpos.ne'
  obtain ⟨s₁, hs₁, hp₁⟩ : ∃ s₁ ∈ braessGame.strategies (), 0 < f₁ () s₁ := by
    by_contra! h; linarith [Finset.sum_nonpos h, braessGame_sum_eq f₁ hw1.isFeasibleFlow]
  obtain ⟨s₂, hs₂, hp₂⟩ : ∃ s₂ ∈ braessGame.strategies (), 0 < f₂ () s₂ := by
    by_contra! h; linarith [Finset.sum_nonpos h, braessGame_sum_eq f₂ hw2.isFeasibleFlow]
  let m : ℝ := braessBase s₁
  have h12_eq : ∀ x ∈ braessGame.strategies (), ∀ y ∈ braessGame.strategies (),
      0 < f₁ () x → 0 < f₂ () y → braessBase x = braessBase y ∧ d x = 0 ∧ d y = 0 := by
    intro x hx y hy hpx hpy
    have hf1_y : f₁ () y = 0 := le_antisymm (not_lt.mp fun hp ↦
      hnot2_2 y hpy (hmem2_1 y hy hp)) (hw1.isFeasibleFlow.nonneg () y)
    have hf2_x : f₂ () x = 0 := le_antisymm (not_lt.mp fun hp ↦
      hnot2_2 x hp (hmem2_1 x hx hpx)) (hw2.isFeasibleFlow.nonneg () x)
    have hw_xy := hw1.strategyCost_le hx hpx hy
    rw [hcost_sep 1 f₁ hw1.isFeasibleFlow x hx, hcost_sep 1 f₁ hw1.isFeasibleFlow y hy,
      hf1_y, mul_zero, add_zero] at hw_xy
    have hw_yx := hw2.strategyCost_le hy hpy hx
    rw [hcost_sep 2 f₂ hw2.isFeasibleFlow y hy, hcost_sep 2 f₂ hw2.isFeasibleFlow x hx,
      hf2_x, mul_zero, add_zero] at hw_yx
    have hdx_nn := hd_nn x hx; have hdy_nn := hd_nn y hy
    have hdx_mul : d x * f₁ () x = 0 := by nlinarith
    have hdy_mul : d y * f₂ () y = 0 := by nlinarith
    exact ⟨by linarith, (mul_eq_zero.mp hdx_mul).resolve_right hpx.ne',
      (mul_eq_zero.mp hdy_mul).resolve_right hpy.ne'⟩
  have hm_base := h12_eq s₁ hs₁ s₂ hs₂ hp₁ hp₂
  have hm_le_all : ∀ s ∈ braessGame.strategies (), m ≤ braessBase s := by
    intro s hs
    by_cases hps1 : 0 < f₁ () s
    · exact ((h12_eq s hs s₂ hs₂ hps1 hp₂).1.trans hm_base.1.symm).ge
    · have hf1_s : f₁ () s = 0 := le_antisymm (not_lt.mp hps1) (hw1.isFeasibleFlow.nonneg () s)
      have hle := hw1.strategyCost_le hs₁ hp₁ hs
      rw [hcost_sep 1 f₁ hw1.isFeasibleFlow s₁ hs₁, hcost_sep 1 f₁ hw1.isFeasibleFlow s hs,
        hm_base.2.1, zero_mul, add_zero, hf1_s, mul_zero, add_zero] at hle; linarith
  let f' : Unit → Finset (Fin 5) → ℝ := fun h s ↦ f₁ h s + (1 / 2) * f₂ h s
  have hf'_feas : braessGame.IsFeasibleFlow (braessDemand 2) f' := by
    rw [braessGame.isFeasibleFlow_def]
    refine ⟨fun h s ↦ add_nonneg (hw1.isFeasibleFlow.nonneg h s)
        (mul_nonneg (by norm_num) (hw2.isFeasibleFlow.nonneg h s)),
      fun h s hs ↦ by
        dsimp only [f', f₁, f₂]
        rw [hw1.isFeasibleFlow.eq_zero_of_not_mem hs,
          hw2.isFeasibleFlow.eq_zero_of_not_mem hs]; ring,
      fun _ ↦ ?_⟩
    simp_rw [f', Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [braessGame_sum_eq f₁ hw1.isFeasibleFlow, braessGame_sum_eq f₂ hw2.isFeasibleFlow,
      braessDemand_apply]; norm_num
  have hf'_eq : braessGame.IsWardropEquilibrium (braessDemand 2) f' := by
    rw [braessGame.isWardropEquilibrium_def]
    refine ⟨hf'_feas, fun _ s hs hpos s' hs' ↦ ?_⟩
    rw [hcost_sep 2 f' hf'_feas s hs, hcost_sep 2 f' hf'_feas s' hs']
    have hsm : braessBase s = m ∧ d s = 0 := by
      dsimp [f'] at hpos
      by_cases h1 : 0 < f₁ () s
      · have h := h12_eq s hs s₂ hs₂ h1 hp₂; exact ⟨h.1.trans hm_base.1.symm, h.2.1⟩
      · have hf1_0 : f₁ () s = 0 := le_antisymm (not_lt.mp h1) (hw1.isFeasibleFlow.nonneg () s)
        have h := h12_eq s₁ hs₁ s hs hp₁ (by linarith); exact ⟨h.1.symm, h.2.2⟩
    have hnn' : 0 ≤ d s' * f' () s' := mul_nonneg (hd_nn s' hs') (hf'_feas.nonneg () s')
    have hm_s' := hm_le_all s' hs'
    rw [hsm.1, hsm.2, zero_mul, add_zero]; linarith
  have h2_0 := braessGame_eqLoad_edge_two_high le_rfl
    ((braessGame.isEquilibriumLoad_def _ _).mpr ⟨f', hf'_eq, rfl⟩)
  have h2_1 : braessGame.flowLoad f' 2 = 1 := by
    rw [← braessGame_sum_two_eq_flowLoad]
    have hsplit : (∑ s ∈ braessGame.strategies (), if (2 : Fin 5) ∈ s then f' () s else 0) =
        (∑ s ∈ braessGame.strategies (), if (2 : Fin 5) ∈ s then f₁ () s else 0) +
          (1 / 2) * ∑ s ∈ braessGame.strategies (), if (2 : Fin 5) ∈ s then f₂ () s else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp [f']; split_ifs <;> ring
    rw [hsplit, braessGame_sum_two_eq_flowLoad, braessGame_sum_two_eq_flowLoad, hl1', hl2']
    norm_num
  linarith

/-- No product-union congestion game `G'` is equivalent to `braessGame`. -/
theorem braessGame_not_gameEquiv_of_isProductUnionGame
    {R' : Type u} {H' : Type v} [Fintype R'] [Fintype H'] [DecidableEq R']
    {G' : CongestionGame R' H'} (hPU : IsProductUnionGame G') :
    IsEmpty (GameEquiv braessGame G') := by
  refine ⟨fun e ↦ ?_⟩
  have hHcard : Fintype.card H' = 1 := by
    rw [← Fintype.card_congr e.commodityEquiv]; exact Fintype.card_unit
  have hScard : (G'.strategies (e.commodityEquiv ())).card = 3 := by
    rw [← Fintype.card_coe (G'.strategies (e.commodityEquiv ())),
      ← Fintype.card_congr (e.strategyEquiv ()), Fintype.card_coe, braessGame_strategies_card]
  exact isProductUnionGame_not_hasBraessTriple hPU hHcard hScard (braessGame_hasBraessTriple.map e)

/-- No product-union congestion game `G'` is equivalent to `bypassBraessCRG.toCongestionGame`. -/
theorem bypassBraessCRG_not_gameEquiv_of_isProductUnionGame
    {R' : Type u} {H' : Type v} [Fintype R'] [Fintype H'] [DecidableEq R']
    {G' : CongestionGame R' H'} (hPU : IsProductUnionGame G') :
    IsEmpty (GameEquiv bypassBraessCRG.toCongestionGame G') :=
  ⟨fun e ↦ (braessGame_not_gameEquiv_of_isProductUnionGame hPU).false
    ((bypassCRGEquiv braessGame).trans e)⟩

/-- `bypassBraessCRG.toCongestionGame` is not an on-carrier product-union congestion game. -/
theorem bypassBraessCRG_not_isCarrierProductUnionGame :
    ¬ IsCarrierProductUnionGame bypassBraessCRG.toCongestionGame :=
  fun hPU ↦ bypassBraessCRG_not_hasMES hPU.hasMES

/-- Remark 24: the single commodity of `bypassBraessCRG.toCongestionGame` has `3` strategies. -/
theorem bypassBraessCRG_strategies_card :
    (bypassBraessCRG.toCongestionGame.strategies ()).card = 3 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr ((bypassCRGEquiv braessGame).strategyEquiv ()),
    Fintype.card_coe, braessGame_strategies_card]

/-- Remark 24: no congestion game `G'` built from at-most-two-strategy singleton games via product
and union operations admits a `GameEquiv` from `braessGame`. -/
theorem braessGame_not_gameEquiv_of_isTwoLinkSeriesGame
    {R' : Type u} {H' : Type v} [Fintype R'] [Fintype H'] [DecidableEq R']
    {G' : CongestionGame R' H'} (h2 : IsTwoLinkSeriesGame G') :
    IsEmpty (GameEquiv braessGame G') := by
  refine ⟨fun e ↦ h2.strategies_card_ne_three (e.commodityEquiv ()) ?_⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr (e.strategyEquiv ()), Fintype.card_coe,
    braessGame_strategies_card]

/-- Remark 24: no congestion game `G'` built from at-most-two-strategy singleton games via product
and union operations admits a `GameEquiv` from `bypassBraessCRG.toCongestionGame`. -/
theorem bypassBraessCRG_not_gameEquiv_of_isTwoLinkSeriesGame
    {R' : Type u} {H' : Type v} [Fintype R'] [Fintype H'] [DecidableEq R']
    {G' : CongestionGame R' H'} (h2 : IsTwoLinkSeriesGame G') :
    IsEmpty (GameEquiv bypassBraessCRG.toCongestionGame G') :=
  ⟨fun e ↦ (braessGame_not_gameEquiv_of_isTwoLinkSeriesGame h2).false
    ((bypassCRGEquiv braessGame).trans e)⟩

/-! ### Part 2: Section 6 Recognition Counterexample (`MonoFlows20240107.tex:1835`) -/

/-- Two-resource single-commodity singleton congestion game used in Section 6 to show that
product-union structure and edge-exchange closure are not preserved by `bypassCRG`. -/
def sec6SingletonGame : CongestionGame (Fin 2) Unit where
  cost _ x := x
  cost_continuousOn _ := continuousOn_id
  cost_monotoneOn _ := monotoneOn_id
  cost_nonneg _ _ hx := hx
  strategies _ := {{0}, {1}}
  strategies_nonempty _ := ⟨{0}, by simp⟩
  strategy_nonempty _ s hs := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.singleton_nonempty _
    · exact (Finset.mem_singleton.mp hs) ▸ Finset.singleton_nonempty _

@[simp] theorem sec6SingletonGame_cost (r : Fin 2) (x : ℝ) :
    sec6SingletonGame.cost r x = x := by rfl

@[simp] theorem sec6SingletonGame_strategies (h : Unit) :
    sec6SingletonGame.strategies h = {{0}, {1}} := by rfl

/-- `sec6SingletonGame` is a singleton congestion game. -/
theorem sec6SingletonGame_isSingletonGame : sec6SingletonGame.IsSingletonGame := by
  rw [sec6SingletonGame.isSingletonGame_def]
  intro _ s hs
  simp only [sec6SingletonGame_strategies, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> rfl

/-- `sec6SingletonGame` is a product-union congestion game. -/
theorem sec6SingletonGame_isProductUnionGame : IsProductUnionGame sec6SingletonGame :=
  IsProductUnionGame.singleton sec6SingletonGame_isSingletonGame

/-- The bypass routing representation of `sec6SingletonGame` is equivalent to
`sec6SingletonGame`, common-OD, series-parallel, and satisfies condition (ii)
(`HasFixedVertexSequence`), yet fails condition (iii) (`HasEdgeExchangeClosure`). -/
theorem sec6SingletonGame_bypassCRG_not_hasEdgeExchangeClosure :
    ¬ (bypassCRG sec6SingletonGame).HasEdgeExchangeClosure := by
  intro hexch
  have h0_mem : ({0} : Finset (Fin 2)) ∈ sec6SingletonGame.strategies () := by simp
  have h1_mem : ({1} : Finset (Fin 2)) ∈ sec6SingletonGame.strategies () := by simp
  obtain ⟨Z, hZ, h0Z, h1Z⟩ := bypass_exchange_single hexch h1_mem h0_mem 0
  have h0_in : (0 : Fin 2) ∈ Z := h0Z.mpr (by decide)
  have h1_in : (1 : Fin 2) ∈ Z := (h1Z 1 (by decide)).mpr (by decide)
  simp only [sec6SingletonGame_strategies, Finset.mem_insert, Finset.mem_singleton] at hZ
  rcases hZ with rfl | rfl
  · exact (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) h1_in
  · exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) h0_in

/-! ### Part 3: Theorem 27 Multi-Commodity Counterexample -/

/-- Route sets for the two-commodity counterexample to the multi-commodity converse of Theorem 27
on `chainSPGraph 1`: commodity `0` uses `{[(0, false), (1, false)], [(0, true), (1, false)]}`
and commodity `1` uses `{[(0, true), (1, false)], [(0, true), (1, true)]}`. -/
def thm11CounterexampleRoutes (h : Fin 2) : Finset (List (Fin 2 × Bool)) :=
  match h with
  | 0 => {[(0, false), (1, false)], [(0, true), (1, false)]}
  | 1 => {[(0, true), (1, false)], [(0, true), (1, true)]}

/-- Two-commodity common-OD constrained routing game on `chainSPGraph 1` with unit linear edge
costs `c_e(x) = x`, origin `0`, destination `2`, and routes `thm11CounterexampleRoutes`. -/
def thm11CounterexampleCRG : ConstrainedRoutingGame (Fin 3) (Fin 2 × Bool) (Fin 2) where
  graph := chainSPGraph 1
  cost _ x := x
  cost_continuousOn _ := continuousOn_id
  cost_monotoneOn _ := monotoneOn_id
  cost_nonneg _ _ hx := hx
  origin _ := 0
  destination _ := 2
  routes := thm11CounterexampleRoutes
  routes_nonempty h := by fin_cases h <;> simp [thm11CounterexampleRoutes]
  routes_isDirectedPath h p hp := by
    rw [isDirectedPath_def]
    fin_cases h <;>
      simp only [thm11CounterexampleRoutes, Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl <;>
      refine ⟨IsDirectedWalk.cons (v := 1) _ _ (by rw [chainSPGraph_src]; rfl)
        (by rw [chainSPGraph_tgt]; rfl)
        (IsDirectedWalk.cons (v := 2) _ _ (by rw [chainSPGraph_src]; rfl)
          (by rw [chainSPGraph_tgt]; rfl) (IsDirectedWalk.nil 2)), ?_⟩ <;>
      simp [walkVertices_def, chainSPGraph_tgt]
  routes_ne_nil h p hp := by
    fin_cases h <;>
      simp only [thm11CounterexampleRoutes, Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl <;> simp
  routes_toFinset_injOn h p₁ hp₁ p₂ hp₂ hfin := by
    fin_cases h <;>
      simp only [thm11CounterexampleRoutes, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂ <;>
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
      first | rfl | (exfalso; revert hfin; decide)

@[simp] theorem thm11CounterexampleCRG_graph :
    thm11CounterexampleCRG.graph = chainSPGraph 1 := by rfl
@[simp] theorem thm11CounterexampleCRG_cost (e : Fin 2 × Bool) (x : ℝ) :
    thm11CounterexampleCRG.cost e x = x := by rfl
@[simp] theorem thm11CounterexampleCRG_origin (h : Fin 2) :
    thm11CounterexampleCRG.origin h = 0 := by rfl
@[simp] theorem thm11CounterexampleCRG_destination (h : Fin 2) :
    thm11CounterexampleCRG.destination h = 2 := by rfl
@[simp] theorem thm11CounterexampleCRG_routes :
    thm11CounterexampleCRG.routes = thm11CounterexampleRoutes := by rfl

/-- All commodities of `thm11CounterexampleCRG` share common origin `0` and destination `2`. -/
theorem thm11CounterexampleCRG_isCommonOD : thm11CounterexampleCRG.IsCommonOD 0 2 :=
  (thm11CounterexampleCRG.isCommonOD_def 0 2).mpr fun h ↦
    ⟨thm11CounterexampleCRG_origin h, thm11CounterexampleCRG_destination h⟩

/-- Theorem 27 condition (i): `thm11CounterexampleCRG.graph` is series-parallel from `0` to `2`. -/
theorem thm11CounterexampleCRG_isSeriesParallelGraph :
    IsSeriesParallelGraph thm11CounterexampleCRG.graph 0 2 := by
  rw [thm11CounterexampleCRG_graph]; exact chainSPGraph_isSeriesParallelGraph 1

/-- Theorem 27 condition (ii): every route in `thm11CounterexampleCRG` visits `[0, 1, 2]`. -/
theorem thm11CounterexampleCRG_hasFixedVertexSequence :
    thm11CounterexampleCRG.HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def]
  intro h p₁ hp₁ p₂ hp₂
  have hw₁ := (thm11CounterexampleCRG.routes_isDirectedPath h p₁ hp₁).walk
  have hw₂ := (thm11CounterexampleCRG.routes_isDirectedPath h p₂ hp₂).walk
  rw [thm11CounterexampleCRG_graph, thm11CounterexampleCRG_origin] at hw₁ hw₂ ⊢
  rw [thm11CounterexampleCRG_destination] at hw₁ hw₂
  exact walkVertices_chainSPGraph_eq_aux hw₁ rfl hw₂ rfl

/-- Theorem 27 condition (iii): `thm11CounterexampleCRG` satisfies `HasEdgeExchangeClosure`. -/
theorem thm11CounterexampleCRG_hasEdgeExchangeClosure :
    thm11CounterexampleCRG.HasEdgeExchangeClosure := by
  rw [hasEdgeExchangeClosure_def]
  intro h p₁ hp₁ p₂ hp₂ i j hsrc hdst
  rw [thm11CounterexampleCRG_graph] at hsrc hdst
  rw [thm11CounterexampleCRG_routes] at hp₁ hp₂ ⊢
  fin_cases h <;>
    simp only [thm11CounterexampleRoutes, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂ <;>
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    (simp only [chainSPGraph_src, chainSPGraph_tgt] at hsrc hdst
     first | decide | (exfalso; revert hsrc hdst; decide))

/-- By Remark 29, `thm11CounterexampleCRG` also satisfies path-splicing closure. -/
theorem thm11CounterexampleCRG_hasPathSplicingClosure :
    thm11CounterexampleCRG.HasPathSplicingClosure :=
  (thm11CounterexampleCRG.hasPathSplicingClosure_iff_hasEdgeExchangeClosure
    thm11CounterexampleCRG_isCommonOD thm11CounterexampleCRG_isSeriesParallelGraph
    thm11CounterexampleCRG_hasFixedVertexSequence).mpr
    thm11CounterexampleCRG_hasEdgeExchangeClosure

private theorem thm11Counterexample_strategies_eq :
    thm11CounterexampleCRG.toCongestionGame.strategies 0 =
        {{(0, false), (1, false)}, {(0, true), (1, false)}} ∧
      thm11CounterexampleCRG.toCongestionGame.strategies 1 =
        {{(0, true), (1, false)}, {(0, true), (1, true)}} := by
  simp only [toCongestionGame_strategies, thm11CounterexampleCRG_routes, thm11CounterexampleRoutes]
  decide

private theorem thm11CounterexampleCRG_hasCrossingPattern :
    HasCrossingPattern thm11CounterexampleCRG.toCongestionGame 0 1 := by
  let a₀ : Finset (Fin 2 × Bool) := {(0, false), (1, false)}
  let b₀ : Finset (Fin 2 × Bool) := {(0, true), (1, false)}
  let a₁ : Finset (Fin 2 × Bool) := {(0, true), (1, false)}
  let b₁ : Finset (Fin 2 × Bool) := {(0, true), (1, true)}
  have ha₀ : a₀ ∈ thm11CounterexampleCRG.toCongestionGame.strategies 0 := by
    rw [thm11Counterexample_strategies_eq.1]; simp [a₀]
  have hb₀ : b₀ ∈ thm11CounterexampleCRG.toCongestionGame.strategies 0 := by
    rw [thm11Counterexample_strategies_eq.1]; simp [b₀]
  have ha₁ : a₁ ∈ thm11CounterexampleCRG.toCongestionGame.strategies 1 := by
    rw [thm11Counterexample_strategies_eq.2]; simp [a₁]
  have hb₁ : b₁ ∈ thm11CounterexampleCRG.toCongestionGame.strategies 1 := by
    rw [thm11Counterexample_strategies_eq.2]; simp [b₁]
  have h0cost : ∀ s : Finset (Fin 2 × Bool),
      thm11CounterexampleCRG.toCongestionGame.strategyCost 0 s = 0 := fun s ↦ by
    rw [CongestionGame.strategyCost_def]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [flowLoad_zero]; simp
  have hloadA := flowLoad_unitStratFlow thm11CounterexampleCRG.toCongestionGame ha₀
  have hloadB := flowLoad_unitStratFlow thm11CounterexampleCRG.toCongestionGame hb₀
  have hpair : ∀ (f : Fin 2 → Finset (Fin 2 × Bool) → ℝ) (e₁ e₂ : Fin 2 × Bool),
      e₁ ≠ e₂ → thm11CounterexampleCRG.toCongestionGame.strategyCost f {e₁, e₂} =
        thm11CounterexampleCRG.toCongestionGame.flowLoad f e₁ +
          thm11CounterexampleCRG.toCongestionGame.flowLoad f e₂ := fun f e₁ e₂ hne ↦ by
    rw [CongestionGame.strategyCost_def, Finset.sum_pair hne]; simp
  refine ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, by decide, by decide,
    by rw [h0cost, h0cost], by rw [h0cost, h0cost], ?_, ?_, ?_, ?_⟩ <;>
    rw [hpair _ _ _ (by decide), hpair _ _ _ (by decide)]
  · simp_rw [hloadA]; simp [a₀]
  · simp_rw [hloadA]; simp [a₀]
  · simp_rw [hloadB]; simp [b₀]
  · simp_rw [hloadB]; simp [b₀]

/-- Theorem 27 multi-commodity counterexample: `thm11CounterexampleCRG` satisfies conditions
(i)–(iii) of Theorem 27, yet no product-union congestion game `G'` admits a `GameEquiv` from
`thm11CounterexampleCRG.toCongestionGame`. -/
theorem thm11CounterexampleCRG_not_gameEquiv_of_isProductUnionGame
    {R' : Type u} {H' : Type v} [Fintype R'] [Fintype H'] [DecidableEq R']
    {G' : CongestionGame R' H'} (hPU : IsProductUnionGame G') :
    IsEmpty (GameEquiv thm11CounterexampleCRG.toCongestionGame G') := by
  refine ⟨fun e ↦ ?_⟩
  have hHcard : Fintype.card H' ≤ 2 := by
    rw [← Fintype.card_congr e.commodityEquiv, Fintype.card_fin]
  have hS0 : (G'.strategies (e.commodityEquiv 0)).card = 2 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (e.strategyEquiv 0), Fintype.card_coe,
      thm11Counterexample_strategies_eq.1]; decide
  have hS1 : (G'.strategies (e.commodityEquiv 1)).card = 2 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (e.strategyEquiv 1), Fintype.card_coe,
      thm11Counterexample_strategies_eq.2]; decide
  exact isProductUnionGame_not_hasCrossingPattern hPU hHcard hS0 hS1
    (thm11CounterexampleCRG_hasCrossingPattern.map e)

attribute [nolint defsWithUnderscore]
  bypassBraessCRG sec6SingletonGame thm11CounterexampleRoutes thm11CounterexampleCRG

end Papers.arxiv_2308_00434
