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
public import Papers.arxiv_2308_00434.Singleton

/-!
# Product and Union of Congestion Games (Definition 22 & Theorem 23)

This module formalizes product and union operations on congestion games (Definition 22), the
inductive class of product-union congestion games, existence of monotonic equilibrium selections
(Theorem 23), and equilibrium cost monotonicity from Section 5 of Roberto Cominetti, Valerio Dose,
and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"*
(`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.projL`,
  `Papers.arxiv_2308_00434.projR`,
  `Papers.arxiv_2308_00434.joinStrat`,
  `Papers.arxiv_2308_00434.productGame`,
  `Papers.arxiv_2308_00434.unionGame`: resource projections, disjoint strategy joins, and
  product and union operations on congestion game structures.
- `Papers.arxiv_2308_00434.CongestionGame.IsEquilibriumLoad.product`,
  `Papers.arxiv_2308_00434.CongestionGame.IsMES.product`,
  `Papers.arxiv_2308_00434.CongestionGame.HasMES.product`,
  `Papers.arxiv_2308_00434.CongestionGame.IsEquilibriumLoad.union`,
  `Papers.arxiv_2308_00434.CongestionGame.IsMES.union`,
  `Papers.arxiv_2308_00434.CongestionGame.HasMES.union`: closure of equilibrium loads and
  monotonic equilibrium selections under `productGame` and `unionGame`.
- `Papers.arxiv_2308_00434.IsProductUnionGame`,
  `Papers.arxiv_2308_00434.IsCarrierProductUnionGame`,
  `Papers.arxiv_2308_00434.IsProductUnionGame.hasMES`,
  `Papers.arxiv_2308_00434.IsProductUnionGame.eqCost_mono`,
  `Papers.arxiv_2308_00434.IsCarrierProductUnionGame.hasMES`: Theorem 23 (`HasMES` for all
  product-union congestion games) and monotonicity of equilibrium commodity costs.

## Source correspondence

- Section 5, Definition 22, and
  Theorem 23.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u v

/-! ### Product and Union of Congestion Games (Definition 22 & Theorem 23) -/

/-- Left resource projection `s ↦ {r₁ ∈ R₁ | Sum.inl r₁ ∈ s}`. -/
noncomputable def projL {R₁ R₂ : Type*} (s : Finset (R₁ ⊕ R₂)) : Finset R₁ :=
  s.preimage Sum.inl Sum.inl_injective.injOn

/-- Right resource projection `s ↦ {r₂ ∈ R₂ | Sum.inr r₂ ∈ s}`. -/
noncomputable def projR {R₁ R₂ : Type*} (s : Finset (R₁ ⊕ R₂)) : Finset R₂ :=
  s.preimage Sum.inr Sum.inr_injective.injOn

/-- Disjoint union of strategies `s₁ ⊆ R₁` and `s₂ ⊆ R₂` in `R₁ ⊕ R₂`. -/
def joinStrat {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) : Finset (R₁ ⊕ R₂) :=
  s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp] theorem mem_projL_iff {R₁ R₂ : Type*} (s : Finset (R₁ ⊕ R₂)) (r₁ : R₁) :
    r₁ ∈ projL s ↔ Sum.inl r₁ ∈ s := Finset.mem_preimage

@[simp] theorem mem_projR_iff {R₁ R₂ : Type*} (s : Finset (R₁ ⊕ R₂)) (r₂ : R₂) :
    r₂ ∈ projR s ↔ Sum.inr r₂ ∈ s := Finset.mem_preimage

@[simp] theorem inl_mem_joinStrat_iff {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) (r₁ : R₁) :
    Sum.inl r₁ ∈ joinStrat s₁ s₂ ↔ r₁ ∈ s₁ := by simp [joinStrat]

@[simp] theorem inr_mem_joinStrat_iff {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) (r₂ : R₂) :
    Sum.inr r₂ ∈ joinStrat s₁ s₂ ↔ r₂ ∈ s₂ := by simp [joinStrat]

@[simp] theorem projL_joinStrat {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) : projL (joinStrat s₁ s₂) = s₁ := by ext; simp

@[simp] theorem projR_joinStrat {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) : projR (joinStrat s₁ s₂) = s₂ := by ext; simp

@[simp] theorem joinStrat_projL_projR {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s : Finset (R₁ ⊕ R₂)) : joinStrat (projL s) (projR s) = s := by ext (r₁ | r₂) <;> simp

theorem joinStrat_injective {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂] :
    Function.Injective (fun p : Finset R₁ × Finset R₂ ↦ joinStrat p.1 p.2) := by
  rintro ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h
  have h₁ := congrArg projL h; have h₂ := congrArg projR h
  simp only [projL_joinStrat, projR_joinStrat] at h₁ h₂; exact Prod.ext h₁ h₂

/-- The product congestion game `G₁ ⊗ G₂` on disjoint resources `R₁ ⊕ R₂` and product commodities
`H₁ × H₂`, where each commodity `(i, j)` has strategy set `{s₁ ∪ s₂ | (s₁, s₂) ∈ S₁^i × S₂^j}`. -/
def productGame {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) :
    CongestionGame (R₁ ⊕ R₂) (H₁ × H₂) where
  cost := Sum.elim G₁.cost G₂.cost
  cost_continuousOn := Sum.rec G₁.cost_continuousOn G₂.cost_continuousOn
  cost_monotoneOn := Sum.rec G₁.cost_monotoneOn G₂.cost_monotoneOn
  cost_nonneg := Sum.rec G₁.cost_nonneg G₂.cost_nonneg
  strategies p := (G₁.strategies p.1 ×ˢ G₂.strategies p.2).image (fun s ↦ joinStrat s.1 s.2)
  strategies_nonempty p :=
    ((G₁.strategies_nonempty p.1).product (G₂.strategies_nonempty p.2)).image _
  strategy_nonempty p s hs := by
    rcases Finset.mem_image.mp hs with ⟨⟨s₁, s₂⟩, hprod, rfl⟩
    rcases Finset.mem_product.mp hprod with ⟨hs₁, _⟩
    rcases G₁.strategy_nonempty p.1 s₁ hs₁ with ⟨r₁, hr₁⟩
    exact ⟨Sum.inl r₁, by simp [hr₁]⟩

@[simp] theorem productGame_cost {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) :
    (productGame G₁ G₂).cost = Sum.elim G₁.cost G₂.cost := by rfl

theorem productGame_strategies {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) (p : H₁ × H₂) :
    (productGame G₁ G₂).strategies p =
      (G₁.strategies p.1 ×ˢ G₂.strategies p.2).image (fun s ↦ joinStrat s.1 s.2) := by rfl

/-- The union congestion game `G₁ ∪ G₂` on disjoint resources `R₁ ⊕ R₂` and disjoint union of
commodities `H₁ ⊕ H₂`, where commodities from `H₁` and `H₂` retain their original strategy sets. -/
def unionGame {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) :
    CongestionGame (R₁ ⊕ R₂) (H₁ ⊕ H₂) where
  cost := Sum.elim G₁.cost G₂.cost
  cost_continuousOn := Sum.rec G₁.cost_continuousOn G₂.cost_continuousOn
  cost_monotoneOn := Sum.rec G₁.cost_monotoneOn G₂.cost_monotoneOn
  cost_nonneg := Sum.rec G₁.cost_nonneg G₂.cost_nonneg
  strategies := Sum.elim (fun i ↦ (G₁.strategies i).image (fun s ↦ joinStrat s ∅))
    (fun j ↦ (G₂.strategies j).image (fun s ↦ joinStrat ∅ s))
  strategies_nonempty := Sum.rec (fun i ↦ (G₁.strategies_nonempty i).image _)
    (fun j ↦ (G₂.strategies_nonempty j).image _)
  strategy_nonempty := by
    rintro (i | j) s hs
    · rcases Finset.mem_image.mp hs with ⟨s₁, hs₁, rfl⟩
      rcases G₁.strategy_nonempty i s₁ hs₁ with ⟨r₁, hr₁⟩
      exact ⟨Sum.inl r₁, by simp [hr₁]⟩
    · rcases Finset.mem_image.mp hs with ⟨s₂, hs₂, rfl⟩
      rcases G₂.strategy_nonempty j s₂ hs₂ with ⟨r₂, hr₂⟩
      exact ⟨Sum.inr r₂, by simp [hr₂]⟩

@[simp] theorem unionGame_cost {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) :
    (unionGame G₁ G₂).cost = Sum.elim G₁.cost G₂.cost := by rfl

theorem unionGame_strategies_inl {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) (i : H₁) :
    (unionGame G₁ G₂).strategies (Sum.inl i) =
      (G₁.strategies i).image (fun s ↦ joinStrat s ∅) := by rfl

theorem unionGame_strategies_inr {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) (j : H₂) :
    (unionGame G₁ G₂).strategies (Sum.inr j) =
      (G₂.strategies j).image (fun s ↦ joinStrat ∅ s) := by rfl

@[simp] theorem mem_productGame_strategies_iff {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (p : H₁ × H₂) (s : Finset (R₁ ⊕ R₂)) :
    s ∈ (productGame G₁ G₂).strategies p ↔
      projL s ∈ G₁.strategies p.1 ∧ projR s ∈ G₂.strategies p.2 := by
  simp only [productGame, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨s₁, s₂, ⟨hs₁, hs₂⟩, h⟩ ↦ by subst h; simp [hs₁, hs₂],
    fun ⟨hL, hR⟩ ↦ ⟨projL s, projR s, ⟨hL, hR⟩, joinStrat_projL_projR s⟩⟩

@[simp] theorem mem_unionGame_strategies_inl_iff {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (i : H₁) (s : Finset (R₁ ⊕ R₂)) :
    s ∈ (unionGame G₁ G₂).strategies (Sum.inl i) ↔
      projL s ∈ G₁.strategies i ∧ projR s = ∅ := by
  simp only [unionGame, Sum.elim_inl, Finset.mem_image]
  exact ⟨fun ⟨s₁, hs₁, h⟩ ↦ by subst h; simp [hs₁],
    fun ⟨hL, hR⟩ ↦ ⟨projL s, hL, by have := joinStrat_projL_projR s; rwa [hR] at this⟩⟩

@[simp] theorem mem_unionGame_strategies_inr_iff {R₁ H₁ R₂ H₂ : Type*}
    [DecidableEq R₁] [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (j : H₂) (s : Finset (R₁ ⊕ R₂)) :
    s ∈ (unionGame G₁ G₂).strategies (Sum.inr j) ↔
      projL s = ∅ ∧ projR s ∈ G₂.strategies j := by
  simp only [unionGame, Sum.elim_inr, Finset.mem_image]
  exact ⟨fun ⟨s₂, hs₂, h⟩ ↦ by subst h; simp [hs₂],
    fun ⟨hL, hR⟩ ↦ ⟨projR s, hR, by have := joinStrat_projL_projR s; rwa [hL] at this⟩⟩

private theorem sum_joinStrat {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) (g : R₁ ⊕ R₂ → ℝ) :
    ∑ r ∈ joinStrat s₁ s₂, g r = (∑ r₁ ∈ s₁, g (Sum.inl r₁)) + (∑ r₂ ∈ s₂, g (Sum.inr r₂)) := by
  dsimp [joinStrat]
  have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨r₂, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl

private noncomputable def normFlow {R H : Type*} [DecidableEq R] (G : CongestionGame R H)
    (μ : H → ℝ) (f : H → Finset R → ℝ) (h : H) (s : Finset R) : ℝ :=
  if μ h = 0 then if s = (G.strategies_nonempty h).choose then 1 else 0 else f h s / μ h

private theorem normFlow_nonneg {R H : Type*} [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) (h : H) (s : Finset R) :
    0 ≤ normFlow G μ f h s := by
  dsimp [normFlow]; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hf.nonneg h s) (hf.isDemand.nonneg h)

private theorem normFlow_eq_zero_of_not_mem {R H : Type*} [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) {h : H} {s : Finset R}
    (hs : s ∉ G.strategies h) : normFlow G μ f h s = 0 := by
  dsimp [normFlow]; split_ifs with h0 hch
  · subst hch; exact False.elim (hs (G.strategies_nonempty h).choose_spec)
  · rfl
  · simp [hf.eq_zero_of_not_mem hs]

private theorem sum_normFlow {R H : Type*} [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) (h : H) :
    ∑ s ∈ G.strategies h, normFlow G μ f h s = 1 := by
  dsimp [normFlow]; by_cases h0 : μ h = 0
  · simp [h0, (G.strategies_nonempty h).choose_spec]
  · simp [h0, ← Finset.sum_div, hf.sum_eq h]

private theorem mul_normFlow {R H : Type*} [DecidableEq R] {G : CongestionGame R H}
    {μ : H → ℝ} {f : H → Finset R → ℝ} (hf : G.IsFeasibleFlow μ f) (h : H) (s : Finset R) :
    μ h * normFlow G μ f h s = f h s := by
  dsimp [normFlow]; by_cases h0 : μ h = 0
  · have hfs : f h s = 0 := le_antisymm ((hf.le_demand h s).trans (by rw [h0])) (hf.nonneg h s)
    simp [h0, hfs]
  · simp [h0, mul_div_cancel₀ _ h0]

namespace CongestionGame

/-- Superposition of equilibrium loads for `productGame G₁ G₂`. -/
theorem IsEquilibriumLoad.product {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {μ : H₁ × H₂ → ℝ} (hμ : IsDemand μ) {x₁ : R₁ → ℝ} {x₂ : R₂ → ℝ}
    (hx₁ : G₁.IsEquilibriumLoad (fun i ↦ ∑ j : H₂, μ (i, j)) x₁)
    (hx₂ : G₂.IsEquilibriumLoad (fun j ↦ ∑ i : H₁, μ (i, j)) x₂) :
    (productGame G₁ G₂).IsEquilibriumLoad μ (Sum.elim x₁ x₂) := by
  set μ₁ : H₁ → ℝ := fun i ↦ ∑ j : H₂, μ (i, j)
  set μ₂ : H₂ → ℝ := fun j ↦ ∑ i : H₁, μ (i, j)
  rcases ((G₁.isEquilibriumLoad_def μ₁ x₁).mp hx₁) with ⟨f₁, hf₁, rfl⟩
  rcases ((G₂.isEquilibriumLoad_def μ₂ x₂).mp hx₂) with ⟨f₂, hf₂, rfl⟩
  let f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ := fun p s ↦
    μ p * normFlow G₁ μ₁ f₁ p.1 (projL s) * normFlow G₂ μ₂ f₂ p.2 (projR s)
  have hf_feas : (productGame G₁ G₂).IsFeasibleFlow μ f := by
    rw [(productGame G₁ G₂).isFeasibleFlow_def]
    refine ⟨fun p s ↦ mul_nonneg
      (mul_nonneg (hμ.nonneg p) (normFlow_nonneg hf₁.isFeasibleFlow p.1 (projL s)))
      (normFlow_nonneg hf₂.isFeasibleFlow p.2 (projR s)), fun p s hs ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
    · rw [mem_productGame_strategies_iff, not_and_or] at hs
      rcases hs with hL | hR
      · simp [f, normFlow_eq_zero_of_not_mem hf₁.isFeasibleFlow hL]
      · simp [f, normFlow_eq_zero_of_not_mem hf₂.isFeasibleFlow hR]
    · change ∑ s ∈ (G₁.strategies i ×ˢ G₂.strategies j).image (fun q ↦ joinStrat q.1 q.2),
          f (i, j) s = μ (i, j)
      rw [Finset.sum_image (fun _ _ _ _ h12 ↦ joinStrat_injective h12), Finset.sum_product]
      simp_rw [f, projL_joinStrat, projR_joinStrat, ← Finset.mul_sum,
        sum_normFlow hf₂.isFeasibleFlow j, mul_one, ← Finset.mul_sum,
        sum_normFlow hf₁.isFeasibleFlow i, mul_one]
  have hload : (productGame G₁ G₂).flowLoad f = Sum.elim (G₁.flowLoad f₁) (G₂.flowLoad f₂) := by
    ext (r₁ | r₂)
    · rw [(productGame G₁ G₂).flowLoad_def, Fintype.sum_prod_type, Sum.elim_inl, G₁.flowLoad_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∀ j : H₂,
          ∑ s ∈ (productGame G₁ G₂).strategies (i, j),
            (if Sum.inl r₁ ∈ s then f (i, j) s else 0) =
          ∑ s₁ ∈ G₁.strategies i,
            if r₁ ∈ s₁ then μ (i, j) * normFlow G₁ μ₁ f₁ i s₁ else 0 := fun j ↦ by
        change ∑ s ∈ (G₁.strategies i ×ˢ G₂.strategies j).image (fun q ↦ joinStrat q.1 q.2),
            (if Sum.inl r₁ ∈ s then f (i, j) s else 0) = _
        rw [Finset.sum_image (fun _ _ _ _ h12 ↦ joinStrat_injective h12), Finset.sum_product]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        simp_rw [inl_mem_joinStrat_iff, f, projL_joinStrat, projR_joinStrat]
        split_ifs
        · rw [← Finset.mul_sum, sum_normFlow hf₂.isFeasibleFlow j, mul_one]
        · simp
      simp_rw [hinner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      split_ifs
      · rw [← Finset.sum_mul, mul_normFlow hf₁.isFeasibleFlow i s₁]
      · simp
    · rw [(productGame G₁ G₂).flowLoad_def, Fintype.sum_prod_type_right, Sum.elim_inr,
        G₂.flowLoad_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∀ i : H₁,
          ∑ s ∈ (productGame G₁ G₂).strategies (i, j),
            (if Sum.inr r₂ ∈ s then f (i, j) s else 0) =
          ∑ s₂ ∈ G₂.strategies j,
            if r₂ ∈ s₂ then μ (i, j) * normFlow G₂ μ₂ f₂ j s₂ else 0 := fun i ↦ by
        change ∑ s ∈ (G₁.strategies i ×ˢ G₂.strategies j).image (fun q ↦ joinStrat q.1 q.2),
            (if Sum.inr r₂ ∈ s then f (i, j) s else 0) = _
        rw [Finset.sum_image (fun _ _ _ _ h12 ↦ joinStrat_injective h12), Finset.sum_product,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        simp_rw [inr_mem_joinStrat_iff, f, projL_joinStrat, projR_joinStrat]
        split_ifs
        · have : ∑ s₁ ∈ G₁.strategies i,
              μ (i, j) * normFlow G₁ μ₁ f₁ i s₁ * normFlow G₂ μ₂ f₂ j s₂ =
              μ (i, j) * (∑ s₁ ∈ G₁.strategies i, normFlow G₁ μ₁ f₁ i s₁) *
                normFlow G₂ μ₂ f₂ j s₂ := by rw [Finset.mul_sum, Finset.sum_mul]
          rw [this, sum_normFlow hf₁.isFeasibleFlow i, mul_one]
        · simp
      simp_rw [hinner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      split_ifs
      · rw [← Finset.sum_mul, mul_normFlow hf₂.isFeasibleFlow j s₂]
      · simp
  have hcost : ∀ s : Finset (R₁ ⊕ R₂),
      (productGame G₁ G₂).strategyCost f s =
        G₁.strategyCost f₁ (projL s) + G₂.strategyCost f₂ (projR s) := fun s ↦ by
    rw [(productGame G₁ G₂).strategyCost_def, G₁.strategyCost_def, G₂.strategyCost_def, hload]
    conv_lhs => rw [← joinStrat_projL_projR s]
    exact sum_joinStrat (projL s) (projR s) _
  rw [(productGame G₁ G₂).isEquilibriumLoad_def]
  refine ⟨f, (productGame G₁ G₂).isWardropEquilibrium_def _ _ |>.mpr ⟨hf_feas, ?_⟩, hload⟩
  rintro ⟨i, j⟩ s hs hpos s' hs'
  rw [mem_productGame_strategies_iff] at hs hs'
  have hμ_pos : 0 < μ (i, j) := by
    by_contra! hle; have h0 := le_antisymm hle (hμ.nonneg (i, j))
    dsimp [f] at hpos; rw [h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hnf₁_pos : 0 < normFlow G₁ μ₁ f₁ i (projL s) := by
    by_contra! hle; have h0 := le_antisymm hle (normFlow_nonneg hf₁.isFeasibleFlow i (projL s))
    dsimp [f] at hpos; rw [h0, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hnf₂_pos : 0 < normFlow G₂ μ₂ f₂ j (projR s) := by
    by_contra! hle; have h0 := le_antisymm hle (normFlow_nonneg hf₂.isFeasibleFlow j (projR s))
    dsimp [f] at hpos; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hf₁_pos : 0 < f₁ i (projL s) := by
    rw [← mul_normFlow hf₁.isFeasibleFlow i (projL s)]
    exact mul_pos (lt_of_lt_of_le hμ_pos
      (Finset.single_le_sum (fun j' _ ↦ hμ.nonneg (i, j')) (Finset.mem_univ j))) hnf₁_pos
  have hf₂_pos : 0 < f₂ j (projR s) := by
    rw [← mul_normFlow hf₂.isFeasibleFlow j (projR s)]
    exact mul_pos (lt_of_lt_of_le hμ_pos
      (Finset.single_le_sum (fun i' _ ↦ hμ.nonneg (i', j)) (Finset.mem_univ i))) hnf₂_pos
  rw [hcost s, hcost s']
  exact add_le_add (hf₁.strategyCost_le hs.1 hf₁_pos hs'.1)
    (hf₂.strategyCost_le hs.2 hf₂_pos hs'.2)

/-- If `x₁` is a MES for `G₁` and `x₂` is a MES for `G₂`, then their superposition evaluated at
the marginal demands is a MES for `productGame G₁ G₂`. -/
theorem IsMES.product {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {x₁ : (H₁ → ℝ) → R₁ → ℝ} {x₂ : (H₂ → ℝ) → R₂ → ℝ}
    (hx₁ : G₁.IsMES x₁) (hx₂ : G₂.IsMES x₂) :
    (productGame G₁ G₂).IsMES
      (fun μ ↦ Sum.elim (x₁ (fun i ↦ ∑ j : H₂, μ (i, j))) (x₂ (fun j ↦ ∑ i : H₁, μ (i, j)))) := by
  rw [(productGame G₁ G₂).isMES_def]
  have hmarg₁ : ∀ {μ : H₁ × H₂ → ℝ}, IsDemand μ → IsDemand (fun i ↦ ∑ j : H₂, μ (i, j)) :=
    fun hμ ↦ (isDemand_def _).mpr fun i ↦ Finset.sum_nonneg fun j _ ↦ hμ.nonneg (i, j)
  have hmarg₂ : ∀ {μ : H₁ × H₂ → ℝ}, IsDemand μ → IsDemand (fun j ↦ ∑ i : H₁, μ (i, j)) :=
    fun hμ ↦ (isDemand_def _).mpr fun j ↦ Finset.sum_nonneg fun i _ ↦ hμ.nonneg (i, j)
  refine ⟨fun μ hμ ↦ IsEquilibriumLoad.product hμ
    (hx₁.isEquilibriumLoad (hmarg₁ hμ)) (hx₂.isEquilibriumLoad (hmarg₂ hμ)), ?_⟩
  rintro μ₁ μ₂ hμ₁ hμ₂ hle (r₁ | r₂)
  · exact hx₁.monotone (hmarg₁ hμ₁) (hmarg₁ hμ₂)
      (fun i ↦ Finset.sum_le_sum fun j _ ↦ hle (i, j)) r₁
  · exact hx₂.monotone (hmarg₂ hμ₁) (hmarg₂ hμ₂)
      (fun j ↦ Finset.sum_le_sum fun i _ ↦ hle (i, j)) r₂

/-- If `G₁` and `G₂` have monotonic equilibrium selections, then so does `productGame G₁ G₂`. -/
theorem HasMES.product {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (h₁ : G₁.HasMES) (h₂ : G₂.HasMES) : (productGame G₁ G₂).HasMES := by
  rcases (G₁.hasMES_def).mp h₁ with ⟨x₁, hx₁⟩; rcases (G₂.hasMES_def).mp h₂ with ⟨x₂, hx₂⟩
  exact ((productGame G₁ G₂).hasMES_def).mpr ⟨_, hx₁.product hx₂⟩

/-- Superposition of equilibrium loads for `unionGame G₁ G₂`. -/
theorem IsEquilibriumLoad.union {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {μ : H₁ ⊕ H₂ → ℝ} {x₁ : R₁ → ℝ} {x₂ : R₂ → ℝ}
    (hx₁ : G₁.IsEquilibriumLoad (μ ∘ Sum.inl) x₁)
    (hx₂ : G₂.IsEquilibriumLoad (μ ∘ Sum.inr) x₂) :
    (unionGame G₁ G₂).IsEquilibriumLoad μ (Sum.elim x₁ x₂) := by
  rcases ((G₁.isEquilibriumLoad_def _ x₁).mp hx₁) with ⟨f₁, hf₁, rfl⟩
  rcases ((G₂.isEquilibriumLoad_def _ x₂).mp hx₂) with ⟨f₂, hf₂, rfl⟩
  let f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ :=
    Sum.elim (fun i s ↦ if projR s = ∅ then f₁ i (projL s) else 0)
      (fun j s ↦ if projL s = ∅ then f₂ j (projR s) else 0)
  have hinj₁ : Function.Injective (fun s₁ : Finset R₁ ↦ joinStrat (R₂ := R₂) s₁ ∅) :=
    fun s₁ t₁ h ↦ (Prod.mk.inj (joinStrat_injective h)).1
  have hinj₂ : Function.Injective (fun s₂ : Finset R₂ ↦ joinStrat (R₁ := R₁) ∅ s₂) :=
    fun s₂ t₂ h ↦ (Prod.mk.inj (joinStrat_injective h)).2
  have hf_feas : (unionGame G₁ G₂).IsFeasibleFlow μ f := by
    rw [(unionGame G₁ G₂).isFeasibleFlow_def]
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | j) s <;> dsimp [f] <;> split_ifs
      · exact hf₁.isFeasibleFlow.nonneg i _
      · exact le_rfl
      · exact hf₂.isFeasibleFlow.nonneg j _
      · exact le_rfl
    · rintro (i | j) s hs
      · rw [mem_unionGame_strategies_inl_iff, not_and_or] at hs; dsimp [f]
        rcases hs with hL | hR
        · split_ifs
          · exact hf₁.isFeasibleFlow.eq_zero_of_not_mem hL
          · rfl
        · simp [hR]
      · rw [mem_unionGame_strategies_inr_iff, not_and_or] at hs; dsimp [f]
        rcases hs with hL | hR
        · simp [hL]
        · split_ifs
          · exact hf₂.isFeasibleFlow.eq_zero_of_not_mem hR
          · rfl
    · rintro (i | j)
      · change ∑ s ∈ (G₁.strategies i).image (fun s₁ ↦ joinStrat s₁ ∅), f (Sum.inl i) s =
            μ (Sum.inl i)
        rw [Finset.sum_image (fun _ _ _ _ h12 ↦ hinj₁ h12)]
        simp [f, hf₁.isFeasibleFlow.sum_eq i]
      · change ∑ s ∈ (G₂.strategies j).image (fun s₂ ↦ joinStrat ∅ s₂), f (Sum.inr j) s =
            μ (Sum.inr j)
        rw [Finset.sum_image (fun _ _ _ _ h12 ↦ hinj₂ h12)]
        simp [f, hf₂.isFeasibleFlow.sum_eq j]
  have hload : (unionGame G₁ G₂).flowLoad f = Sum.elim (G₁.flowLoad f₁) (G₂.flowLoad f₂) := by
    ext (r₁ | r₂)
    · rw [(unionGame G₁ G₂).flowLoad_def, Fintype.sum_sum_type, Sum.elim_inl, G₁.flowLoad_def]
      have hzero : ∑ j : H₂, ∑ s ∈ (unionGame G₁ G₂).strategies (Sum.inr j),
          (if Sum.inl r₁ ∈ s then f (Sum.inr j) s else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_
        rw [mem_unionGame_strategies_inr_iff] at hs
        have hnot : Sum.inl r₁ ∉ s := by rw [← mem_projL_iff, hs.1]; exact Finset.notMem_empty r₁
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ s ∈ (G₁.strategies i).image (fun s₁ ↦ joinStrat s₁ ∅),
          (if Sum.inl r₁ ∈ s then f (Sum.inl i) s else 0) = _
      rw [Finset.sum_image (fun _ _ _ _ h12 ↦ hinj₁ h12)]
      exact Finset.sum_congr rfl fun s₁ _ ↦ by simp [f]
    · rw [(unionGame G₁ G₂).flowLoad_def, Fintype.sum_sum_type, Sum.elim_inr, G₂.flowLoad_def]
      have hzero : ∑ i : H₁, ∑ s ∈ (unionGame G₁ G₂).strategies (Sum.inl i),
          (if Sum.inr r₂ ∈ s then f (Sum.inl i) s else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_
        rw [mem_unionGame_strategies_inl_iff] at hs
        have hnot : Sum.inr r₂ ∉ s := by rw [← mem_projR_iff, hs.2]; exact Finset.notMem_empty r₂
        simp [hnot]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∑ s ∈ (G₂.strategies j).image (fun s₂ ↦ joinStrat ∅ s₂),
          (if Sum.inr r₂ ∈ s then f (Sum.inr j) s else 0) = _
      rw [Finset.sum_image (fun _ _ _ _ h12 ↦ hinj₂ h12)]
      exact Finset.sum_congr rfl fun s₂ _ ↦ by simp [f]
  have hcost : ∀ s : Finset (R₁ ⊕ R₂),
      (unionGame G₁ G₂).strategyCost f s =
        G₁.strategyCost f₁ (projL s) + G₂.strategyCost f₂ (projR s) := fun s ↦ by
    rw [(unionGame G₁ G₂).strategyCost_def, G₁.strategyCost_def, G₂.strategyCost_def, hload]
    conv_lhs => rw [← joinStrat_projL_projR s]
    exact sum_joinStrat (projL s) (projR s) _
  rw [(unionGame G₁ G₂).isEquilibriumLoad_def]
  refine ⟨f, (unionGame G₁ G₂).isWardropEquilibrium_def _ _ |>.mpr ⟨hf_feas, ?_⟩, hload⟩
  rintro (i | j) s hs hpos s' hs'
  · rw [mem_unionGame_strategies_inl_iff] at hs hs'
    dsimp [f] at hpos; simp only [hs.2, ↓reduceIte] at hpos
    rw [hcost s, hcost s', hs.2, hs'.2]; linarith [hf₁.strategyCost_le hs.1 hpos hs'.1]
  · rw [mem_unionGame_strategies_inr_iff] at hs hs'
    dsimp [f] at hpos; simp only [hs.1, ↓reduceIte] at hpos
    rw [hcost s, hcost s', hs.1, hs'.1]; linarith [hf₂.strategyCost_le hs.2 hpos hs'.2]

/-- If `x₁` is a MES for `G₁` and `x₂` is a MES for `G₂`, then their superposition is a MES for
`unionGame G₁ G₂`. -/
theorem IsMES.union {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {x₁ : (H₁ → ℝ) → R₁ → ℝ} {x₂ : (H₂ → ℝ) → R₂ → ℝ}
    (hx₁ : G₁.IsMES x₁) (hx₂ : G₂.IsMES x₂) :
    (unionGame G₁ G₂).IsMES (fun μ ↦ Sum.elim (x₁ (μ ∘ Sum.inl)) (x₂ (μ ∘ Sum.inr))) := by
  rw [(unionGame G₁ G₂).isMES_def]
  have hinl : ∀ {μ : H₁ ⊕ H₂ → ℝ}, IsDemand μ → IsDemand (μ ∘ Sum.inl) :=
    fun hμ ↦ (isDemand_def _).mpr fun i ↦ hμ.nonneg (Sum.inl i)
  have hinr : ∀ {μ : H₁ ⊕ H₂ → ℝ}, IsDemand μ → IsDemand (μ ∘ Sum.inr) :=
    fun hμ ↦ (isDemand_def _).mpr fun j ↦ hμ.nonneg (Sum.inr j)
  refine ⟨fun μ hμ ↦ IsEquilibriumLoad.union
    (hx₁.isEquilibriumLoad (hinl hμ)) (hx₂.isEquilibriumLoad (hinr hμ)), ?_⟩
  rintro μ₁ μ₂ hμ₁ hμ₂ hle (r₁ | r₂)
  · exact hx₁.monotone (hinl hμ₁) (hinl hμ₂) (fun i ↦ hle (Sum.inl i)) r₁
  · exact hx₂.monotone (hinr hμ₁) (hinr hμ₂) (fun j ↦ hle (Sum.inr j)) r₂

/-- If `G₁` and `G₂` have monotonic equilibrium selections, then so does `unionGame G₁ G₂`. -/
theorem HasMES.union {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (h₁ : G₁.HasMES) (h₂ : G₂.HasMES) : (unionGame G₁ G₂).HasMES := by
  rcases (G₁.hasMES_def).mp h₁ with ⟨x₁, hx₁⟩; rcases (G₂.hasMES_def).mp h₂ with ⟨x₂, hx₂⟩
  exact ((unionGame G₁ G₂).hasMES_def).mpr ⟨_, hx₁.union hx₂⟩

end CongestionGame

/-- Inductive predicate characterizing product-union congestion games built from singleton
congestion games by applying a finite number of `productGame` and `unionGame` operations. -/
inductive IsProductUnionGame :
    {R : Type u} → {H : Type v} → [Fintype R] → [Fintype H] → [DecidableEq R] →
      CongestionGame R H → Prop
  | singleton {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
      {G : CongestionGame R H} (hG : G.IsSingletonGame) : IsProductUnionGame G
  | product {R₁ R₂ : Type u} {H₁ H₂ : Type v}
      [Fintype R₁] [Fintype H₁] [DecidableEq R₁] [Fintype R₂] [Fintype H₂] [DecidableEq R₂]
      {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
      (h₁ : IsProductUnionGame G₁) (h₂ : IsProductUnionGame G₂) :
      IsProductUnionGame (productGame G₁ G₂)
  | union {R₁ R₂ : Type u} {H₁ H₂ : Type v}
      [Fintype R₁] [Fintype H₁] [DecidableEq R₁] [Fintype R₂] [Fintype H₂] [DecidableEq R₂]
      {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
      (h₁ : IsProductUnionGame G₁) (h₂ : IsProductUnionGame G₂) :
      IsProductUnionGame (unionGame G₁ G₂)

/-- Every product-union congestion game admits a monotonic equilibrium selection (MES). -/
theorem IsProductUnionGame.hasMES {R : Type u} {H : Type v}
    [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsProductUnionGame G) : G.HasMES := by
  induction hG with
  | singleton hSing => exact hSing.hasMES
  | product _ _ ih₁ ih₂ => exact ih₁.product ih₂
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂

private theorem eqCost_product_eq {R₁ R₂ H₁ H₂ : Type*}
    [Finite R₁] [Finite R₂] [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    {μ : H₁ × H₂ → ℝ} (hμ : IsDemand μ) (i : H₁) (j : H₂) :
    (productGame G₁ G₂).eqCost μ (i, j) =
      G₁.eqCost (fun i' ↦ ∑ j' : H₂, μ (i', j')) i +
        G₂.eqCost (fun j' ↦ ∑ i' : H₁, μ (i', j')) j := by
  cases nonempty_fintype R₁; cases nonempty_fintype R₂
  let μL : H₁ → ℝ := fun i' ↦ ∑ j' : H₂, μ (i', j')
  let μR : H₂ → ℝ := fun j' ↦ ∑ i' : H₁, μ (i', j')
  have hμL : IsDemand μL := (isDemand_def _).mpr fun i' ↦ Finset.sum_nonneg fun j' _ ↦ hμ.nonneg _
  have hμR : IsDemand μR := (isDemand_def _).mpr fun j' ↦ Finset.sum_nonneg fun i' _ ↦ hμ.nonneg _
  obtain ⟨x₁, hx₁⟩ := G₁.exists_isEquilibriumLoad hμL
  obtain ⟨x₂, hx₂⟩ := G₂.exists_isEquilibriumLoad hμR
  have hp := CongestionGame.IsEquilibriumLoad.product hμ hx₁ hx₂
  have hres₁ : ∀ r₁, (productGame G₁ G₂).eqResourceCost μ (Sum.inl r₁) =
      G₁.eqResourceCost μL r₁ := fun r₁ ↦ by
    rw [(productGame G₁ G₂).eqResourceCost_eq_of_isEquilibriumLoad hp,
      G₁.eqResourceCost_eq_of_isEquilibriumLoad hx₁]; rfl
  have hres₂ : ∀ r₂, (productGame G₁ G₂).eqResourceCost μ (Sum.inr r₂) =
      G₂.eqResourceCost μR r₂ := fun r₂ ↦ by
    rw [(productGame G₁ G₂).eqResourceCost_eq_of_isEquilibriumLoad hp,
      G₂.eqResourceCost_eq_of_isEquilibriumLoad hx₂]; rfl
  apply le_antisymm
  · obtain ⟨s₁, _, hc₁⟩ := G₁.exists_mem_strategies_sum_eqResourceCost_eq_eqCost μL i
    obtain ⟨s₂, _, hc₂⟩ := G₂.exists_mem_strategies_sum_eqResourceCost_eq_eqCost μR j
    have hs : joinStrat s₁ s₂ ∈ (productGame G₁ G₂).strategies (i, j) :=
      (mem_productGame_strategies_iff G₁ G₂ (i, j) _).mpr ⟨by simpa, by simpa⟩
    have hle' := (productGame G₁ G₂).eqCost_le_sum_eqResourceCost μ hs
    rw [sum_joinStrat] at hle'; simp only [hres₁, hres₂] at hle'; linarith
  · obtain ⟨s, hs, hcs⟩ :=
      (productGame G₁ G₂).exists_mem_strategies_sum_eqResourceCost_eq_eqCost μ (i, j)
    rw [mem_productGame_strategies_iff] at hs
    rw [← hcs, ← joinStrat_projL_projR s, sum_joinStrat]; simp only [hres₁, hres₂]
    exact add_le_add (G₁.eqCost_le_sum_eqResourceCost μL hs.1)
      (G₂.eqCost_le_sum_eqResourceCost μR hs.2)

private theorem eqCost_union_eq {R₁ R₂ H₁ H₂ : Type*}
    [Finite R₁] [Finite R₂] [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    {μ : H₁ ⊕ H₂ → ℝ} (hμ : IsDemand μ) :
    (∀ i : H₁, (unionGame G₁ G₂).eqCost μ (Sum.inl i) = G₁.eqCost (μ ∘ Sum.inl) i) ∧
      (∀ j : H₂, (unionGame G₁ G₂).eqCost μ (Sum.inr j) = G₂.eqCost (μ ∘ Sum.inr) j) := by
  cases nonempty_fintype R₁; cases nonempty_fintype R₂
  have hdemL : IsDemand (μ ∘ Sum.inl) := (isDemand_def _).mpr fun i' ↦ hμ.nonneg (Sum.inl i')
  have hdemR : IsDemand (μ ∘ Sum.inr) := (isDemand_def _).mpr fun j' ↦ hμ.nonneg (Sum.inr j')
  obtain ⟨x₁, hx₁⟩ := G₁.exists_isEquilibriumLoad hdemL
  obtain ⟨x₂, hx₂⟩ := G₂.exists_isEquilibriumLoad hdemR
  have hp := CongestionGame.IsEquilibriumLoad.union hx₁ hx₂
  have hresL : ∀ r₁, (unionGame G₁ G₂).eqResourceCost μ (Sum.inl r₁) =
      G₁.eqResourceCost (μ ∘ Sum.inl) r₁ := fun r₁ ↦ by
    rw [(unionGame G₁ G₂).eqResourceCost_eq_of_isEquilibriumLoad hp,
      G₁.eqResourceCost_eq_of_isEquilibriumLoad hx₁]; rfl
  have hresR : ∀ r₂, (unionGame G₁ G₂).eqResourceCost μ (Sum.inr r₂) =
      G₂.eqResourceCost (μ ∘ Sum.inr) r₂ := fun r₂ ↦ by
    rw [(unionGame G₁ G₂).eqResourceCost_eq_of_isEquilibriumLoad hp,
      G₂.eqResourceCost_eq_of_isEquilibriumLoad hx₂]; rfl
  refine ⟨fun i ↦ le_antisymm ?_ ?_, fun j ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨s₁, _, hc₁⟩ := G₁.exists_mem_strategies_sum_eqResourceCost_eq_eqCost (μ ∘ Sum.inl) i
    have hs : joinStrat s₁ ∅ ∈ (unionGame G₁ G₂).strategies (Sum.inl i) :=
      (mem_unionGame_strategies_inl_iff G₁ G₂ i _).mpr ⟨by simpa, by simp⟩
    have hle' := (unionGame G₁ G₂).eqCost_le_sum_eqResourceCost μ hs
    rw [sum_joinStrat, Finset.sum_empty, add_zero] at hle'; simp only [hresL] at hle'; linarith
  · obtain ⟨s, hs, hcs⟩ :=
      (unionGame G₁ G₂).exists_mem_strategies_sum_eqResourceCost_eq_eqCost μ (Sum.inl i)
    rw [mem_unionGame_strategies_inl_iff] at hs
    rw [← hcs, ← joinStrat_projL_projR s, sum_joinStrat, hs.2, Finset.sum_empty, add_zero]
    simp only [hresL]; exact G₁.eqCost_le_sum_eqResourceCost (μ ∘ Sum.inl) hs.1
  · obtain ⟨s₂, _, hc₂⟩ := G₂.exists_mem_strategies_sum_eqResourceCost_eq_eqCost (μ ∘ Sum.inr) j
    have hs : joinStrat ∅ s₂ ∈ (unionGame G₁ G₂).strategies (Sum.inr j) :=
      (mem_unionGame_strategies_inr_iff G₁ G₂ j _).mpr ⟨by simp, by simpa⟩
    have hle' := (unionGame G₁ G₂).eqCost_le_sum_eqResourceCost μ hs
    rw [sum_joinStrat, Finset.sum_empty, zero_add] at hle'; simp only [hresR] at hle'; linarith
  · obtain ⟨s, hs, hcs⟩ :=
      (unionGame G₁ G₂).exists_mem_strategies_sum_eqResourceCost_eq_eqCost μ (Sum.inr j)
    rw [mem_unionGame_strategies_inr_iff] at hs
    rw [← hcs, ← joinStrat_projL_projR s, sum_joinStrat, hs.1, Finset.sum_empty, zero_add]
    simp only [hresR]; exact G₂.eqCost_le_sum_eqResourceCost (μ ∘ Sum.inr) hs.2

/-- In any product-union congestion game, equilibrium commodity costs are nondecreasing with respect
to demand. -/
theorem IsProductUnionGame.eqCost_mono {R : Type u} {H : Type v}
    [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsProductUnionGame G)
    {μ₁ μ₂ : H → ℝ} (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) (hle : μ₁ ≤ μ₂) :
    ∀ h : H, G.eqCost μ₁ h ≤ G.eqCost μ₂ h := by
  induction hG with
  | singleton hSing => exact fun h ↦ hSing.eqCost_mono hμ₁ hμ₂ hle h
  | @product R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rintro ⟨i, j⟩
    rw [eqCost_product_eq G₁ G₂ hμ₁ i j, eqCost_product_eq G₁ G₂ hμ₂ i j]
    refine add_le_add ?_ ?_
    · exact ih₁ ((isDemand_def _).mpr fun i' ↦ Finset.sum_nonneg fun j' _ ↦ hμ₁.nonneg _)
        ((isDemand_def _).mpr fun i' ↦ Finset.sum_nonneg fun j' _ ↦ hμ₂.nonneg _)
        (fun i' ↦ Finset.sum_le_sum fun j' _ ↦ hle _) i
    · exact ih₂ ((isDemand_def _).mpr fun j' ↦ Finset.sum_nonneg fun i' _ ↦ hμ₁.nonneg _)
        ((isDemand_def _).mpr fun j' ↦ Finset.sum_nonneg fun i' _ ↦ hμ₂.nonneg _)
        (fun j' ↦ Finset.sum_le_sum fun i' _ ↦ hle _) j
  | @union R₁ R₂ H₁ H₂ _ _ _ _ _ _ G₁ G₂ _ _ ih₁ ih₂ =>
    rintro (i | j)
    · rw [(eqCost_union_eq G₁ G₂ hμ₁).1 i, (eqCost_union_eq G₁ G₂ hμ₂).1 i]
      exact ih₁ ((isDemand_def _).mpr fun i' ↦ hμ₁.nonneg (Sum.inl i'))
        ((isDemand_def _).mpr fun i' ↦ hμ₂.nonneg (Sum.inl i'))
        (fun i' ↦ hle (Sum.inl i')) i
    · rw [(eqCost_union_eq G₁ G₂ hμ₁).2 j, (eqCost_union_eq G₁ G₂ hμ₂).2 j]
      exact ih₂ ((isDemand_def _).mpr fun j' ↦ hμ₁.nonneg (Sum.inr j'))
        ((isDemand_def _).mpr fun j' ↦ hμ₂.nonneg (Sum.inr j'))
        (fun j' ↦ hle (Sum.inr j')) j

/-- On-carrier disjoint-resource product-union predicate for a congestion game `G`. -/
def IsCarrierProductUnionGame {R : Type u} {H : Type v} (G : CongestionGame R H) : Prop :=
  ∃ (R' : Type u) (H' : Type v) (_ : Fintype R') (_ : Fintype H') (_ : DecidableEq R')
    (G' : CongestionGame R' H') (eR : R ≃ R') (eH : H ≃ H'),
    IsProductUnionGame G' ∧ (∀ r x, G'.cost (eR r) x = G.cost r x) ∧
      ∀ h, G'.strategies (eH h) = (G.strategies h).image (Finset.map eR.toEmbedding)

theorem isCarrierProductUnionGame_def {R : Type u} {H : Type v} (G : CongestionGame R H) :
    IsCarrierProductUnionGame G ↔
      ∃ (R' : Type u) (H' : Type v) (_ : Fintype R') (_ : Fintype H') (_ : DecidableEq R')
        (G' : CongestionGame R' H') (eR : R ≃ R') (eH : H ≃ H'),
        IsProductUnionGame G' ∧ (∀ r x, G'.cost (eR r) x = G.cost r x) ∧
          ∀ h, G'.strategies (eH h) =
            (G.strategies h).image (Finset.map eR.toEmbedding) := by rfl

/-- Every congestion game satisfying `IsCarrierProductUnionGame` admits a monotonic equilibrium
selection (MES). -/
theorem IsCarrierProductUnionGame.hasMES {R : Type u} {H : Type v}
    [Fintype H] [DecidableEq R] {G : CongestionGame R H}
    (hG : IsCarrierProductUnionGame G) : G.HasMES := by
  rcases hG with ⟨R', H', _, _, _, G', eR, eH, hPU, hcost, hstrat⟩
  rcases (G'.hasMES_def).mp hPU.hasMES with ⟨x', hx'⟩
  let x : (H → ℝ) → R → ℝ := fun μ r ↦ x' (fun h' ↦ μ (eH.symm h')) (eR r)
  have hdem : ∀ {μ : H → ℝ}, IsDemand μ → IsDemand (fun h' ↦ μ (eH.symm h')) :=
    fun hμ ↦ (isDemand_def _).mpr fun h' ↦ hμ.nonneg (eH.symm h')
  refine (G.hasMES_def).mpr ⟨x, (G.isMES_def x).mpr ⟨fun μ hμ ↦ ?_, ?_⟩⟩
  · rcases (G'.isEquilibriumLoad_def _ _).mp (hx'.isEquilibriumLoad (hdem hμ)) with
      ⟨f', hf', hx'eq⟩
    let f : H → Finset R → ℝ := fun h s ↦
      if s ∈ G.strategies h then f' (eH h) (s.map eR.toEmbedding) else 0
    have hinv : ∀ s : Finset R, (s.map eR.toEmbedding).map eR.symm.toEmbedding = s := by
      intro s; ext r; simp
    have hmap_inj : Function.Injective (Finset.map eR.toEmbedding) := by
      intro s₁ s₂ h; rw [← hinv s₁, ← hinv s₂, h]
    have hfeas : G.IsFeasibleFlow μ f := by
      rw [G.isFeasibleFlow_def]
      refine ⟨fun h s ↦ ?_, fun h s hs ↦ by simp [f, hs], fun h ↦ ?_⟩
      · dsimp [f]; split_ifs
        · exact hf'.isFeasibleFlow.nonneg _ _
        · exact le_rfl
      · have hsum : ∑ s ∈ G.strategies h, f h s =
            ∑ s ∈ G.strategies h, f' (eH h) (s.map eR.toEmbedding) :=
          Finset.sum_congr rfl fun s hs ↦ by simp [f, hs]
        rw [hsum, ← Finset.sum_image (f := f' (eH h)) (fun _ _ _ _ h12 ↦ hmap_inj h12),
          ← hstrat h, hf'.isFeasibleFlow.sum_eq (eH h), eH.symm_apply_apply]
    have hload : G.flowLoad f = x μ := by
      ext r; rw [G.flowLoad_def]
      have hsum_h : ∀ h : H, (∑ s ∈ G.strategies h, if r ∈ s then f h s else 0) =
          ∑ s' ∈ G'.strategies (eH h), if eR r ∈ s' then f' (eH h) s' else 0 := fun h ↦ by
        rw [hstrat h, Finset.sum_image (fun _ _ _ _ h12 ↦ hmap_inj h12)]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq,
          exists_eq_right, f, hs, ↓reduceIte]
      simp_rw [hsum_h]
      rw [Fintype.sum_equiv eH
        (fun h ↦ ∑ s' ∈ G'.strategies (eH h), if eR r ∈ s' then f' (eH h) s' else 0)
        (fun h' ↦ ∑ s' ∈ G'.strategies h', if eR r ∈ s' then f' h' s' else 0)
        (fun _ ↦ rfl), ← G'.flowLoad_def]
      exact congrFun hx'eq (eR r)
    refine (G.isEquilibriumLoad_def _ _).mpr ⟨f, ?_, hload⟩
    rw [G.isWardropEquilibrium_def]
    refine ⟨hfeas, fun h s hs hpos s₂ hs₂ ↦ ?_⟩
    have hpos' : 0 < f' (eH h) (s.map eR.toEmbedding) := by simpa [f, hs] using hpos
    have hs' : s.map eR.toEmbedding ∈ G'.strategies (eH h) := by
      rw [hstrat h]; exact Finset.mem_image_of_mem _ hs
    have hs₂' : s₂.map eR.toEmbedding ∈ G'.strategies (eH h) := by
      rw [hstrat h]; exact Finset.mem_image_of_mem _ hs₂
    have hsc : ∀ t : Finset R,
        G.strategyCost f t = G'.strategyCost f' (t.map eR.toEmbedding) := fun t ↦ by
      rw [G.strategyCost_def, G'.strategyCost_def, Finset.sum_map, hload]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [x]; rw [← congrFun hx'eq (eR r), hcost r]
    rw [hsc s, hsc s₂]; exact hf'.strategyCost_le hs' hpos' hs₂'
  · intro μ₁ μ₂ hμ₁ hμ₂ hle r
    exact hx'.monotone (hdem hμ₁) (hdem hμ₂) (fun h' ↦ hle (eH.symm h')) (eR r)

attribute [nolint defsWithUnderscore]
  projL projR joinStrat productGame unionGame IsCarrierProductUnionGame

end Papers.arxiv_2308_00434
