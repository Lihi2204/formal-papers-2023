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

public import Papers.arxiv_2308_00434.ConstrainedRouting
public import Papers.arxiv_2308_00434.ProductUnion

/-!
# Congruence and Embedding Transport for Product-Union Congestion Games

This module formalizes game equivalence transport along resource embeddings and congruence of
`GameEquiv` under `productGame` and `unionGame` for Section 5 of Roberto Cominetti, Valerio Dose,
and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"*
(`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.gameEquivOfEmbedding`: congestion-game equivalence induced by a
  commodity bijection and a cost-preserving resource embedding matching strategy images.
- `Papers.arxiv_2308_00434.hasMES_of_embedding_equiv`: transport of monotonic equilibrium
  selections along commodity bijections and resource embeddings.
- `Papers.arxiv_2308_00434.gameEquivOfEq`: equivalence on identical carriers with equal costs
  and strategy sets.
- `Papers.arxiv_2308_00434.GameEquiv.product`,
  `Papers.arxiv_2308_00434.GameEquiv.union`: congruence of `GameEquiv` under `productGame` and
  `unionGame`.

## Source correspondence

- Section 5, Theorem 27.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame ConstrainedRoutingGame
attribute [local instance] Classical.propDecidable

/-! ### Game Equivalence Transport and Congruence under Product and Union -/

section GameEquivCongruence

private theorem sum_joinStrat {R₁ R₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (s₁ : Finset R₁) (s₂ : Finset R₂) (g : R₁ ⊕ R₂ → ℝ) :
    ∑ r ∈ joinStrat s₁ s₂, g r = (∑ r₁ ∈ s₁, g (Sum.inl r₁)) + (∑ r₂ ∈ s₂, g (Sum.inr r₂)) := by
  have heq : joinStrat s₁ s₂ =
      s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (r₁ | r₂) <;> simp
  have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨r₂, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl

private noncomputable def embedStratEquiv {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂) (ι : R₁ ↪ R₂)
    (hstrat : ∀ h₁, G₂.strategies (eH h₁) = (G₁.strategies h₁).image (Finset.map ι)) (h₁ : H₁) :
    {s // s ∈ G₁.strategies h₁} ≃ {s' // s' ∈ G₂.strategies (eH h₁)} :=
  Equiv.ofBijective (fun s ↦ ⟨s.1.map ι, by rw [hstrat h₁]; exact Finset.mem_image_of_mem _ s.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext ((Finset.map_inj (f := ι)).mp (congrArg Subtype.val h)),
     fun ⟨_, hs₂⟩ ↦ by rw [hstrat h₁, Finset.mem_image] at hs₂
                       rcases hs₂ with ⟨s₁, hs₁, rfl⟩; exact ⟨⟨s₁, hs₁⟩, rfl⟩⟩

private theorem flowLoad_embedding_aux {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂) (ι : R₁ ↪ R₂)
    (hstrat : ∀ h₁, G₂.strategies (eH h₁) = (G₁.strategies h₁).image (Finset.map ι))
    (f : H₁ → Finset R₁ → ℝ) (g : H₂ → Finset R₂ → ℝ)
    (hg : ∀ h s, s ∈ G₁.strategies h → g (eH h) (s.map ι) = f h s) (r₁ : R₁) :
    G₂.flowLoad g (ι r₁) = G₁.flowLoad f r₁ := by
  rw [G₂.flowLoad_def, G₁.flowLoad_def, ← eH.sum_comp]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hstrat h, Finset.sum_image (fun _ _ _ _ h12 ↦ (Finset.map_inj (f := ι)).mp h12)]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [hg h s hs]; simp only [Finset.mem_map']

/-- Explicit game equivalence induced by a commodity bijection `eH : H₁ ≃ H₂` and a resource
embedding `ι : R₁ ↪ R₂` matching costs and pushing strategies forward via `Finset.map ι`. -/
noncomputable def gameEquivOfEmbedding {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂) (ι : R₁ ↪ R₂)
    (hcost : ∀ r₁ x, G₂.cost (ι r₁) x = G₁.cost r₁ x)
    (hstrat : ∀ h₁, G₂.strategies (eH h₁) = (G₁.strategies h₁).image (Finset.map ι)) :
    GameEquiv G₁ G₂ where
  commodityEquiv := eH; strategyEquiv := embedStratEquiv eH ι hstrat
  strategyCost_transferFlow {_ f} _ _ s₁ := by
    let eS := embedStratEquiv eH ι hstrat
    change G₂.strategyCost (transferFlow eH eS f) (s₁.1.map ι) = G₁.strategyCost f s₁.1
    rw [G₂.strategyCost_def, G₁.strategyCost_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun r₁ _ ↦ by
      rw [flowLoad_embedding_aux eH ι hstrat f _
        (fun h s hs ↦ transferFlow_apply eH eS f h ⟨s, hs⟩) r₁, hcost r₁]

/-- Transfer a monotonic equilibrium selection (MES) forward along a commodity bijection `eH`
and a resource embedding `ι : R₁ ↪ R₂`, assigning zero load to unused resources outside the
range of `ι`. -/
theorem hasMES_of_embedding_equiv {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂) (ι : R₁ ↪ R₂)
    (hcost : ∀ r₁ x, G₂.cost (ι r₁) x = G₁.cost r₁ x)
    (hstrat : ∀ h₁, G₂.strategies (eH h₁) = (G₁.strategies h₁).image (Finset.map ι))
    (hMES : G₁.HasMES) : G₂.HasMES := by
  classical
  let e := gameEquivOfEmbedding eH ι hcost hstrat; rcases (G₁.hasMES_def).mp hMES with ⟨x₁, hx₁⟩
  let x₂ : (H₂ → ℝ) → R₂ → ℝ := fun μ₂ r₂ ↦
    if hr : ∃ r₁ : R₁, ι r₁ = r₂ then x₁ (μ₂ ∘ eH) (Classical.choose hr) else 0
  have hdem : ∀ {μ₂ : H₂ → ℝ}, IsDemand μ₂ → IsDemand (μ₂ ∘ eH) :=
    fun hμ₂ ↦ (isDemand_def _).mpr fun h₁ ↦ hμ₂.nonneg (eH h₁)
  refine (G₂.hasMES_def).mpr
    ⟨x₂, (G₂.isMES_def x₂).mpr ⟨fun μ₂ hμ₂ ↦ ?_, fun _ _ hμ hμ' hle r ↦ ?_⟩⟩
  · rcases (G₁.isEquilibriumLoad_def _ _).mp (hx₁.isEquilibriumLoad (hdem hμ₂)) with ⟨f₁, hf₁, hx⟩
    have hc : (μ₂ ∘ eH) ∘ e.commodityEquiv.symm = μ₂ := by ext h₂; simp [e, gameEquivOfEmbedding]
    refine (G₂.isEquilibriumLoad_def _ _).mpr ⟨e.mapFlow f₁,
      hc ▸ (e.isWardropEquilibrium_mapFlow_iff hf₁.isFeasibleFlow).mpr hf₁, ?_⟩
    ext r₂; dsimp [x₂]; split_ifs with hr
    · have hch := flowLoad_embedding_aux eH ι hstrat f₁ _
        (fun h s hs ↦ e.mapFlow_apply f₁ h ⟨s, hs⟩) (Classical.choose hr)
      rw [Classical.choose_spec hr] at hch; rw [hch, hx]
    · rw [G₂.flowLoad_def]
      refine Finset.sum_eq_zero fun h₂ _ ↦ Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
      obtain ⟨h₁, rfl⟩ := eH.surjective h₂; rw [hstrat h₁, Finset.mem_image] at hs₂
      rcases hs₂ with ⟨s₁, _, rfl⟩
      simp [show r₂ ∉ s₁.map ι from fun h ↦ let ⟨r₁, _, hr₁⟩ := Finset.mem_map.mp h; hr ⟨r₁, hr₁⟩]
  · dsimp [x₂]; split_ifs with hr
    · exact hx₁.monotone (hdem hμ) (hdem hμ') (fun h₁ ↦ hle (eH h₁)) (Classical.choose hr)
    · exact le_rfl

/-- Game equivalence between two congestion games on identical carriers with equal resource costs
and equal strategy sets. -/
noncomputable def gameEquivOfEq {R H : Type*} [Fintype H] [DecidableEq R]
    {G₁ G₂ : CongestionGame R H} (hcost : ∀ r x, G₂.cost r x = G₁.cost r x)
    (hstrat : ∀ h, G₂.strategies h = G₁.strategies h) : GameEquiv G₁ G₂ :=
  gameEquivOfEmbedding (Equiv.refl H) (Function.Embedding.refl R) hcost fun h ↦ by
    ext s; simp [hstrat h]

private theorem strategyCost_eq_mapFlow {R H R' H' : Type*} [Fintype H] [Fintype H']
    [DecidableEq R] [DecidableEq R'] {G : CongestionGame R H} {G' : CongestionGame R' H'}
    (e : GameEquiv G G') (f : H → Finset R → ℝ) (g' : H' → Finset R' → ℝ)
    (h : ∀ (i : H) (s' : {t // t ∈ G'.strategies (e.commodityEquiv i)}),
      g' (e.commodityEquiv i) s'.1 = f i ((e.strategyEquiv i).symm s').1)
    (s' : Finset R') : G'.strategyCost g' s' = G'.strategyCost (e.mapFlow f) s' := by
  rw [G'.strategyCost_def, G'.strategyCost_def]
  refine Finset.sum_congr rfl fun r' _ ↦ congrArg (G'.cost r') ?_
  rw [G'.flowLoad_def, G'.flowLoad_def, ← e.commodityEquiv.sum_comp, ← e.commodityEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_attach (G'.strategies _), ← Finset.sum_attach (G'.strategies _)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    have hmf := e.mapFlow_apply f i ((e.strategyEquiv i).symm t)
    rw [Equiv.apply_symm_apply] at hmf; rw [h i t, hmf]

private theorem sum_productGame_strategies {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) (i : H₁) (j : H₂)
    (g : Finset (R₁ ⊕ R₂) → ℝ) : ∑ t ∈ (productGame G₁ G₂).strategies (i, j), g t =
      ∑ s₁ ∈ G₁.strategies i, ∑ s₂ ∈ G₂.strategies j, g (joinStrat s₁ s₂) := by
  rw [productGame_strategies, Finset.sum_image (fun _ _ _ _ h12 ↦ joinStrat_injective h12),
    Finset.sum_product]

private noncomputable def prodStratEquiv {R₁ H₁ R₁' H₁' R₂ H₂ R₂' H₂' : Type*}
    [Fintype H₁] [Fintype H₁'] [Fintype H₂] [Fintype H₂']
    [DecidableEq R₁] [DecidableEq R₁'] [DecidableEq R₂] [DecidableEq R₂']
    {G₁ : CongestionGame R₁ H₁} {G₁' : CongestionGame R₁' H₁'}
    {G₂ : CongestionGame R₂ H₂} {G₂' : CongestionGame R₂' H₂'}
    (e₁ : GameEquiv G₁ G₁') (e₂ : GameEquiv G₂ G₂') (p : H₁ × H₂) :
    {s // s ∈ (productGame G₁ G₂).strategies p} ≃ {s' // s' ∈ (productGame G₁' G₂').strategies
      (Equiv.prodCongr e₁.commodityEquiv e₂.commodityEquiv p)} where
  toFun s := ⟨joinStrat (e₁.strategyEquiv p.1
      ⟨projL s.1, ((mem_productGame_strategies_iff G₁ G₂ p s.1).mp s.2).1⟩).1
    (e₂.strategyEquiv p.2
      ⟨projR s.1, ((mem_productGame_strategies_iff G₁ G₂ p s.1).mp s.2).2⟩).1,
    (mem_productGame_strategies_iff G₁' G₂' _ _).mpr ⟨by simp [(e₁.strategyEquiv p.1 _).2],
      by simp [(e₂.strategyEquiv p.2 _).2]⟩⟩
  invFun s' := ⟨joinStrat ((e₁.strategyEquiv p.1).symm
      ⟨projL s'.1, ((mem_productGame_strategies_iff G₁' G₂' _ s'.1).mp s'.2).1⟩).1
    ((e₂.strategyEquiv p.2).symm
      ⟨projR s'.1, ((mem_productGame_strategies_iff G₁' G₂' _ s'.1).mp s'.2).2⟩).1,
    (mem_productGame_strategies_iff G₁ G₂ p _).mpr ⟨by simp [((e₁.strategyEquiv p.1).symm _).2],
      by simp [((e₂.strategyEquiv p.2).symm _).2]⟩⟩
  left_inv s := Subtype.ext <| by
    simp only [projL_joinStrat, projR_joinStrat]
    rw [congrArg Subtype.val ((e₁.strategyEquiv p.1).symm_apply_apply _),
      congrArg Subtype.val ((e₂.strategyEquiv p.2).symm_apply_apply _), joinStrat_projL_projR]
  right_inv s' := Subtype.ext <| by
    simp only [projL_joinStrat, projR_joinStrat]
    rw [congrArg Subtype.val ((e₁.strategyEquiv p.1).apply_symm_apply _),
      congrArg Subtype.val ((e₂.strategyEquiv p.2).apply_symm_apply _), joinStrat_projL_projR]

private noncomputable def prodMargL {R₁ H₁ R₂ H₂ : Type*} [Fintype H₂] [DecidableEq R₁]
    [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ) (i : H₁) (s₁ : Finset R₁) : ℝ :=
  if s₁ ∈ G₁.strategies i then
    ∑ j : H₂, ∑ s₂ ∈ G₂.strategies j, f (i, j) (joinStrat s₁ s₂) else 0

private noncomputable def prodMargR {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [DecidableEq R₁]
    [DecidableEq R₂] (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ) (j : H₂) (s₂ : Finset R₂) : ℝ :=
  if s₂ ∈ G₂.strategies j then
    ∑ i : H₁, ∑ s₁ ∈ G₁.strategies i, f (i, j) (joinStrat s₁ s₂) else 0

private theorem prodMargL_isFeasibleFlow {R₁ H₁ R₂ H₂ : Type*} [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {μ : H₁ × H₂ → ℝ} {f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ}
    (hf : (productGame G₁ G₂).IsFeasibleFlow μ f) :
    G₁.IsFeasibleFlow (fun i ↦ ∑ j : H₂, μ (i, j)) (prodMargL G₁ G₂ f) := by
  refine (G₁.isFeasibleFlow_def _ _).mpr ⟨fun i s₁ ↦ by dsimp [prodMargL]; split_ifs <;> first
    | exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s₂ _ ↦ hf.nonneg (i, j) _
    | exact le_rfl, fun i s₁ hs₁ ↦ by simp [prodMargL, hs₁], fun i ↦ ?_⟩
  trans ∑ s₁ ∈ G₁.strategies i, ∑ j : H₂, ∑ s₂ ∈ G₂.strategies j, f (i, j) (joinStrat s₁ s₂)
  · exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by simp [prodMargL, hs₁]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← sum_productGame_strategies, hf.sum_eq (i, j)]

private theorem prodMargR_isFeasibleFlow {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁]
    [DecidableEq R₁] [DecidableEq R₂] {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {μ : H₁ × H₂ → ℝ} {f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ}
    (hf : (productGame G₁ G₂).IsFeasibleFlow μ f) :
    G₂.IsFeasibleFlow (fun j ↦ ∑ i : H₁, μ (i, j)) (prodMargR G₁ G₂ f) := by
  refine (G₂.isFeasibleFlow_def _ _).mpr ⟨fun j s₂ ↦ by dsimp [prodMargR]; split_ifs <;> first
    | exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s₁ _ ↦ hf.nonneg (i, j) _
    | exact le_rfl, fun j s₂ hs₂ ↦ by simp [prodMargR, hs₂], fun j ↦ ?_⟩
  trans ∑ s₂ ∈ G₂.strategies j, ∑ i : H₁, ∑ s₁ ∈ G₁.strategies i, f (i, j) (joinStrat s₁ s₂)
  · exact Finset.sum_congr rfl fun s₂ hs₂ ↦ by simp [prodMargR, hs₂]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm, ← sum_productGame_strategies, hf.sum_eq (i, j)]

private theorem strategyCost_productGame_joinStrat {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ × H₂ → Finset (R₁ ⊕ R₂) → ℝ) (s₁ : Finset R₁) (s₂ : Finset R₂) :
    (productGame G₁ G₂).strategyCost f (joinStrat s₁ s₂) =
      G₁.strategyCost (prodMargL G₁ G₂ f) s₁ + G₂.strategyCost (prodMargR G₁ G₂ f) s₂ := by
  have hl₁ : ∀ r₁, (productGame G₁ G₂).flowLoad f (Sum.inl r₁) =
      G₁.flowLoad (prodMargL G₁ G₂ f) r₁ := fun r₁ ↦ by
    rw [(productGame G₁ G₂).flowLoad_def, Fintype.sum_prod_type, G₁.flowLoad_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [sum_productGame_strategies, inl_mem_joinStrat_iff]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by split_ifs <;> simp [prodMargL, hs₁]
  have hl₂ : ∀ r₂, (productGame G₁ G₂).flowLoad f (Sum.inr r₂) =
      G₂.flowLoad (prodMargR G₁ G₂ f) r₂ := fun r₂ ↦ by
    rw [(productGame G₁ G₂).flowLoad_def, Fintype.sum_prod_type_right, G₂.flowLoad_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [sum_productGame_strategies, inr_mem_joinStrat_iff]
    rw [Finset.sum_congr rfl (fun i _ ↦ Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₂ hs₂ ↦ by split_ifs <;> simp [prodMargR, hs₂]
  rw [(productGame G₁ G₂).strategyCost_def, G₁.strategyCost_def, G₂.strategyCost_def, sum_joinStrat]
  simp only [productGame_cost, Sum.elim_inl, Sum.elim_inr, hl₁, hl₂]

/-- Congruence of `GameEquiv` under `productGame`. -/
noncomputable def GameEquiv.product {R₁ H₁ R₁' H₁' R₂ H₂ R₂' H₂' : Type*}
    [Fintype H₁] [Fintype H₁'] [Fintype H₂] [Fintype H₂']
    [DecidableEq R₁] [DecidableEq R₁'] [DecidableEq R₂] [DecidableEq R₂']
    {G₁ : CongestionGame R₁ H₁} {G₁' : CongestionGame R₁' H₁'}
    {G₂ : CongestionGame R₂ H₂} {G₂' : CongestionGame R₂' H₂'}
    (e₁ : GameEquiv G₁ G₁') (e₂ : GameEquiv G₂ G₂') :
    GameEquiv (productGame G₁ G₂) (productGame G₁' G₂') := by
  let eH := Equiv.prodCongr e₁.commodityEquiv e₂.commodityEquiv; let eS := prodStratEquiv e₁ e₂
  refine ⟨eH, eS, fun {μ f} hf p s ↦ ?_⟩; let f' := transferFlow eH eS f
  have htf_join : ∀ i j (s₁' : {t // t ∈ G₁'.strategies (e₁.commodityEquiv i)})
      (s₂' : {t // t ∈ G₂'.strategies (e₂.commodityEquiv j)}),
      f' (e₁.commodityEquiv i, e₂.commodityEquiv j) (joinStrat s₁'.1 s₂'.1) = f (i, j)
        (joinStrat ((e₁.strategyEquiv i).symm s₁').1 ((e₂.strategyEquiv j).symm s₂').1) :=
    fun i j s₁' s₂' ↦ by
      let s₁ := (e₁.strategyEquiv i).symm s₁'; let s₂ := (e₂.strategyEquiv j).symm s₂'
      have hm : joinStrat s₁.1 s₂.1 ∈ (productGame G₁ G₂).strategies (i, j) :=
        (mem_productGame_strategies_iff G₁ G₂ (i, j) _).mpr ⟨by simp [s₁.2], by simp [s₂.2]⟩
      have hval : (eS (i, j) ⟨joinStrat s₁.1 s₂.1, hm⟩).1 = joinStrat s₁'.1 s₂'.1 := by
        dsimp [eS, prodStratEquiv]; simp only [projL_joinStrat, projR_joinStrat]
        rw [congrArg Subtype.val ((e₁.strategyEquiv i).apply_symm_apply s₁'),
          congrArg Subtype.val ((e₂.strategyEquiv j).apply_symm_apply s₂')]
      rw [← hval]; exact transferFlow_apply eH eS f (i, j) ⟨joinStrat s₁.1 s₂.1, hm⟩
  have hm₁ : ∀ i s₁', prodMargL G₁' G₂' f' (e₁.commodityEquiv i) s₁'.1 =
      prodMargL G₁ G₂ f i ((e₁.strategyEquiv i).symm s₁').1 := fun i s₁' ↦ by
    simp only [prodMargL, s₁'.2, ((e₁.strategyEquiv i).symm s₁').2, ↓reduceIte]
    rw [← e₂.commodityEquiv.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_attach (G₂'.strategies _), ← Finset.sum_attach (G₂.strategies j)]
    exact Fintype.sum_equiv (e₂.strategyEquiv j).symm _ _ fun s₂' ↦ htf_join i j s₁' s₂'
  have hm₂ : ∀ j s₂', prodMargR G₁' G₂' f' (e₂.commodityEquiv j) s₂'.1 =
      prodMargR G₁ G₂ f j ((e₂.strategyEquiv j).symm s₂').1 := fun j s₂' ↦ by
    simp only [prodMargR, s₂'.2, ((e₂.strategyEquiv j).symm s₂').2, ↓reduceIte]
    rw [← e₁.commodityEquiv.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_attach (G₁'.strategies _), ← Finset.sum_attach (G₁.strategies i)]
    exact Fintype.sum_equiv (e₁.strategyEquiv i).symm _ _ fun s₁' ↦ htf_join i j s₁' s₂'
  have hsm := (mem_productGame_strategies_iff G₁ G₂ p s.1).mp s.2
  let s₁ : {t // t ∈ G₁.strategies p.1} := ⟨projL s.1, hsm.1⟩
  let s₂ : {t // t ∈ G₂.strategies p.2} := ⟨projR s.1, hsm.2⟩
  change (productGame G₁' G₂').strategyCost f' (eS p s).1 = (productGame G₁ G₂).strategyCost f s.1
  rw [show (eS p s).1 = joinStrat (e₁.strategyEquiv p.1 s₁).1 (e₂.strategyEquiv p.2 s₂).1
    from rfl, strategyCost_productGame_joinStrat]
  conv_rhs => rw [← joinStrat_projL_projR s.1, strategyCost_productGame_joinStrat]
  rw [strategyCost_eq_mapFlow e₁ _ _ hm₁, strategyCost_eq_mapFlow e₂ _ _ hm₂,
    e₁.strategyCost_mapFlow (prodMargL_isFeasibleFlow hf) p.1 s₁,
    e₂.strategyCost_mapFlow (prodMargR_isFeasibleFlow hf) p.2 s₂]

private noncomputable def unionLStrat {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) (i : H₁) :
    {s // s ∈ (unionGame G₁ G₂).strategies (Sum.inl i)} ≃ {s₁ // s₁ ∈ G₁.strategies i} where
  toFun s := ⟨projL s.1, ((mem_unionGame_strategies_inl_iff G₁ G₂ i s.1).mp s.2).1⟩
  invFun s₁ := ⟨joinStrat s₁.1 ∅,
    (mem_unionGame_strategies_inl_iff G₁ G₂ i _).mpr ⟨by simp [s₁.2], by simp⟩⟩
  left_inv s := Subtype.ext <| by
    simpa [((mem_unionGame_strategies_inl_iff G₁ G₂ i s.1).mp s.2).2] using
      joinStrat_projL_projR s.1
  right_inv s₁ := Subtype.ext (projL_joinStrat s₁.1 ∅)

private noncomputable def unionRStrat {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) (j : H₂) :
    {s // s ∈ (unionGame G₁ G₂).strategies (Sum.inr j)} ≃ {s₂ // s₂ ∈ G₂.strategies j} where
  toFun s := ⟨projR s.1, ((mem_unionGame_strategies_inr_iff G₁ G₂ j s.1).mp s.2).2⟩
  invFun s₂ := ⟨joinStrat ∅ s₂.1,
    (mem_unionGame_strategies_inr_iff G₁ G₂ j _).mpr ⟨by simp, by simp [s₂.2]⟩⟩
  left_inv s := Subtype.ext <| by
    simpa [((mem_unionGame_strategies_inr_iff G₁ G₂ j s.1).mp s.2).1] using
      joinStrat_projL_projR s.1
  right_inv s₂ := Subtype.ext (projR_joinStrat ∅ s₂.1)

private noncomputable def unionStratEquiv {R₁ H₁ R₁' H₁' R₂ H₂ R₂' H₂' : Type*}
    [Fintype H₁] [Fintype H₁'] [Fintype H₂] [Fintype H₂']
    [DecidableEq R₁] [DecidableEq R₁'] [DecidableEq R₂] [DecidableEq R₂']
    {G₁ : CongestionGame R₁ H₁} {G₁' : CongestionGame R₁' H₁'}
    {G₂ : CongestionGame R₂ H₂} {G₂' : CongestionGame R₂' H₂'}
    (e₁ : GameEquiv G₁ G₁') (e₂ : GameEquiv G₂ G₂') : (h : H₁ ⊕ H₂) →
    {s // s ∈ (unionGame G₁ G₂).strategies h} ≃ {s' // s' ∈ (unionGame G₁' G₂').strategies
      (Equiv.sumCongr e₁.commodityEquiv e₂.commodityEquiv h)}
  | Sum.inl i => (unionLStrat G₁ G₂ i).trans
      ((e₁.strategyEquiv i).trans (unionLStrat G₁' G₂' (e₁.commodityEquiv i)).symm)
  | Sum.inr j => (unionRStrat G₁ G₂ j).trans
      ((e₂.strategyEquiv j).trans (unionRStrat G₁' G₂' (e₂.commodityEquiv j)).symm)

private noncomputable def unionProjL {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (_G₂ : CongestionGame R₂ H₂)
    (f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ) (i : H₁) (s₁ : Finset R₁) : ℝ :=
  if s₁ ∈ G₁.strategies i then f (Sum.inl i) (joinStrat s₁ ∅) else 0

private noncomputable def unionProjR {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    (_G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ) (j : H₂) (s₂ : Finset R₂) : ℝ :=
  if s₂ ∈ G₂.strategies j then f (Sum.inr j) (joinStrat ∅ s₂) else 0

private theorem unionProjL_isFeasibleFlow {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {μ : H₁ ⊕ H₂ → ℝ} {f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ}
    (hf : (unionGame G₁ G₂).IsFeasibleFlow μ f) :
    G₁.IsFeasibleFlow (μ ∘ Sum.inl) (unionProjL G₁ G₂ f) := by
  refine (G₁.isFeasibleFlow_def _ _).mpr ⟨fun i s₁ ↦ by
    dsimp [unionProjL]; split_ifs <;> first | exact hf.nonneg _ _ | exact le_rfl,
    fun i s₁ hs₁ ↦ by simp [unionProjL, hs₁], fun i ↦ ?_⟩
  trans ∑ s₁ ∈ G₁.strategies i, f (Sum.inl i) (joinStrat s₁ ∅)
  · exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by simp [unionProjL, hs₁]
  · rw [← Finset.sum_image (fun _ _ _ _ h12 ↦ (Prod.mk.inj (joinStrat_injective h12)).1),
      ← unionGame_strategies_inl]; exact hf.sum_eq (Sum.inl i)

private theorem unionProjR_isFeasibleFlow {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    {μ : H₁ ⊕ H₂ → ℝ} {f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ}
    (hf : (unionGame G₁ G₂).IsFeasibleFlow μ f) :
    G₂.IsFeasibleFlow (μ ∘ Sum.inr) (unionProjR G₁ G₂ f) := by
  refine (G₂.isFeasibleFlow_def _ _).mpr ⟨fun j s₂ ↦ by
    dsimp [unionProjR]; split_ifs <;> first | exact hf.nonneg _ _ | exact le_rfl,
    fun j s₂ hs₂ ↦ by simp [unionProjR, hs₂], fun j ↦ ?_⟩
  trans ∑ s₂ ∈ G₂.strategies j, f (Sum.inr j) (joinStrat ∅ s₂)
  · exact Finset.sum_congr rfl fun s₂ hs₂ ↦ by simp [unionProjR, hs₂]
  · rw [← Finset.sum_image (fun _ _ _ _ h12 ↦ (Prod.mk.inj (joinStrat_injective h12)).2),
      ← unionGame_strategies_inr]; exact hf.sum_eq (Sum.inr j)

private theorem flowLoad_unionGame_inl {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ) (r₁ : R₁) :
    (unionGame G₁ G₂).flowLoad f (Sum.inl r₁) = G₁.flowLoad (unionProjL G₁ G₂ f) r₁ := by
  have hzero : (∑ j : H₂, ∑ t ∈ (unionGame G₁ G₂).strategies (Sum.inr j),
      if Sum.inl r₁ ∈ t then f (Sum.inr j) t else 0) = 0 := Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun t ht ↦ by
      have hn : Sum.inl r₁ ∉ t := by
        rw [← mem_projL_iff, ((mem_unionGame_strategies_inr_iff G₁ G₂ j t).mp ht).1]; simp
      simp [hn]
  rw [(unionGame G₁ G₂).flowLoad_def, Fintype.sum_sum_type, G₁.flowLoad_def, hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unionGame_strategies_inl,
    Finset.sum_image (fun _ _ _ _ h12 ↦ (Prod.mk.inj (joinStrat_injective h12)).1)]
  exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by simp [unionProjL, hs₁]

private theorem flowLoad_unionGame_inr {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂)
    (f : H₁ ⊕ H₂ → Finset (R₁ ⊕ R₂) → ℝ) (r₂ : R₂) :
    (unionGame G₁ G₂).flowLoad f (Sum.inr r₂) = G₂.flowLoad (unionProjR G₁ G₂ f) r₂ := by
  have hzero : (∑ i : H₁, ∑ t ∈ (unionGame G₁ G₂).strategies (Sum.inl i),
      if Sum.inr r₂ ∈ t then f (Sum.inl i) t else 0) = 0 := Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun t ht ↦ by
      have hn : Sum.inr r₂ ∉ t := by
        rw [← mem_projR_iff, ((mem_unionGame_strategies_inl_iff G₁ G₂ i t).mp ht).2]; simp
      simp [hn]
  rw [(unionGame G₁ G₂).flowLoad_def, Fintype.sum_sum_type, G₂.flowLoad_def, hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unionGame_strategies_inr,
    Finset.sum_image (fun _ _ _ _ h12 ↦ (Prod.mk.inj (joinStrat_injective h12)).2)]
  exact Finset.sum_congr rfl fun s₂ hs₂ ↦ by simp [unionProjR, hs₂]

/-- Congruence of `GameEquiv` under `unionGame`. -/
noncomputable def GameEquiv.union {R₁ H₁ R₁' H₁' R₂ H₂ R₂' H₂' : Type*}
    [Fintype H₁] [Fintype H₁'] [Fintype H₂] [Fintype H₂']
    [DecidableEq R₁] [DecidableEq R₁'] [DecidableEq R₂] [DecidableEq R₂']
    {G₁ : CongestionGame R₁ H₁} {G₁' : CongestionGame R₁' H₁'}
    {G₂ : CongestionGame R₂ H₂} {G₂' : CongestionGame R₂' H₂'}
    (e₁ : GameEquiv G₁ G₁') (e₂ : GameEquiv G₂ G₂') :
    GameEquiv (unionGame G₁ G₂) (unionGame G₁' G₂') := by
  let eH := Equiv.sumCongr e₁.commodityEquiv e₂.commodityEquiv; let eS := unionStratEquiv e₁ e₂
  refine ⟨eH, eS, fun {μ f} hf h s ↦ ?_⟩; let f' := transferFlow eH eS f
  have hm₁ : ∀ i s₁', unionProjL G₁' G₂' f' (e₁.commodityEquiv i) s₁'.1 =
      unionProjL G₁ G₂ f i ((e₁.strategyEquiv i).symm s₁').1 := fun i s₁' ↦ by
    let s₁ := (e₁.strategyEquiv i).symm s₁'
    have hm : joinStrat s₁.1 ∅ ∈ (unionGame G₁ G₂).strategies (Sum.inl i) :=
      (mem_unionGame_strategies_inl_iff G₁ G₂ i _).mpr ⟨by simp [s₁.2], by simp⟩
    have hv : (eS (Sum.inl i) ⟨joinStrat s₁.1 ∅, hm⟩).1 = joinStrat s₁'.1 ∅ := by
      change joinStrat (e₁.strategyEquiv i ⟨projL (joinStrat s₁.1 ∅), _⟩).1 ∅ = joinStrat s₁'.1 ∅
      rw [show (⟨projL (joinStrat s₁.1 (∅ : Finset R₂)), _⟩ : {t // t ∈ G₁.strategies i}) = s₁
        from Subtype.ext (projL_joinStrat _ _), (e₁.strategyEquiv i).apply_symm_apply s₁']
    simp only [unionProjL, s₁'.2, ((e₁.strategyEquiv i).symm s₁').2, ↓reduceIte]; rw [← hv]
    exact transferFlow_apply eH eS f (Sum.inl i) ⟨joinStrat s₁.1 ∅, hm⟩
  have hm₂ : ∀ j s₂', unionProjR G₁' G₂' f' (e₂.commodityEquiv j) s₂'.1 =
      unionProjR G₁ G₂ f j ((e₂.strategyEquiv j).symm s₂').1 := fun j s₂' ↦ by
    let s₂ := (e₂.strategyEquiv j).symm s₂'
    have hm : joinStrat ∅ s₂.1 ∈ (unionGame G₁ G₂).strategies (Sum.inr j) :=
      (mem_unionGame_strategies_inr_iff G₁ G₂ j _).mpr ⟨by simp, by simp [s₂.2]⟩
    have hv : (eS (Sum.inr j) ⟨joinStrat ∅ s₂.1, hm⟩).1 = joinStrat ∅ s₂'.1 := by
      change joinStrat ∅ (e₂.strategyEquiv j ⟨projR (joinStrat ∅ s₂.1), _⟩).1 = joinStrat ∅ s₂'.1
      rw [show (⟨projR (joinStrat (∅ : Finset R₁) s₂.1), _⟩ : {t // t ∈ G₂.strategies j}) = s₂
        from Subtype.ext (projR_joinStrat _ _), (e₂.strategyEquiv j).apply_symm_apply s₂']
    simp only [unionProjR, s₂'.2, ((e₂.strategyEquiv j).symm s₂').2, ↓reduceIte]; rw [← hv]
    exact transferFlow_apply eH eS f (Sum.inr j) ⟨joinStrat ∅ s₂.1, hm⟩
  rcases h with i | j
  · have hsm := (mem_unionGame_strategies_inl_iff G₁ G₂ i s.1).mp s.2
    let s₁ : {t // t ∈ G₁.strategies i} := ⟨projL s.1, hsm.1⟩
    change (unionGame G₁' G₂').strategyCost f' (eS (Sum.inl i) s).1 =
      (unionGame G₁ G₂).strategyCost f s.1
    rw [(unionGame G₁' G₂').strategyCost_def, (unionGame G₁ G₂).strategyCost_def,
      show (eS (Sum.inl i) s).1 = joinStrat (e₁.strategyEquiv i s₁).1 ∅ from rfl,
      sum_joinStrat, Finset.sum_empty, add_zero]
    conv_rhs => rw [← joinStrat_projL_projR s.1, hsm.2, sum_joinStrat, Finset.sum_empty, add_zero]
    simp only [unionGame_cost, Sum.elim_inl, flowLoad_unionGame_inl]
    rw [← G₁'.strategyCost_def, strategyCost_eq_mapFlow e₁ _ _ hm₁, ← G₁.strategyCost_def]
    exact e₁.strategyCost_mapFlow (unionProjL_isFeasibleFlow hf) i s₁
  · have hsm := (mem_unionGame_strategies_inr_iff G₁ G₂ j s.1).mp s.2
    let s₂ : {t // t ∈ G₂.strategies j} := ⟨projR s.1, hsm.2⟩
    change (unionGame G₁' G₂').strategyCost f' (eS (Sum.inr j) s).1 =
      (unionGame G₁ G₂).strategyCost f s.1
    rw [(unionGame G₁' G₂').strategyCost_def, (unionGame G₁ G₂).strategyCost_def,
      show (eS (Sum.inr j) s).1 = joinStrat ∅ (e₂.strategyEquiv j s₂).1 from rfl,
      sum_joinStrat, Finset.sum_empty, zero_add]
    conv_rhs => rw [← joinStrat_projL_projR s.1, hsm.1, sum_joinStrat, Finset.sum_empty, zero_add]
    simp only [unionGame_cost, Sum.elim_inr, flowLoad_unionGame_inr]
    rw [← G₂'.strategyCost_def, strategyCost_eq_mapFlow e₂ _ _ hm₂, ← G₂.strategyCost_def]
    exact e₂.strategyCost_mapFlow (unionProjR_isFeasibleFlow hf) j s₂

end GameEquivCongruence

attribute [nolint defsWithUnderscore]
  gameEquivOfEmbedding gameEquivOfEq GameEquiv.product GameEquiv.union

end Papers.arxiv_2308_00434
