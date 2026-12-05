module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carmon, Amir Yehudayoff, "Dual
   Systolic Graphs", arXiv:2304.05456, https://arxiv.org/abs/2304.05456. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_05456.WeakDefs

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Isoperimetry of Pseudo-Cubes and Weak Pseudo-Cubes

Implications from strong to weak pseudo-cube / dual systolic structure, and the
information-theoretic isoperimetric lower bound for weak pseudo-cubes (`thm:weakIso`,
`main.tex:866-870`) and pseudo-cubes (Theorem 1, `main.tex:763-766`):

- `IsPseudoCube.isWeakPseudoCube`: every `d`-dimensional pseudo-cube (`1 ≤ d`) is a weak
  pseudo-cube.
- `IsDualSystolic.restrictColoringLast` and `IsDualSystolic.isWeaklyDualSystolic`: every
  `d`-dimensional dual systolic graph (`1 ≤ d`) is weakly dual systolic.
- `edgeExpansion_ge_sub_logb_of_isWeakPseudoCube`,
  `isoProfile_ge_sub_logb_of_isWeakPseudoCube`,
  `isoProfileReal_ge_sub_logb_of_isWeakPseudoCube`: $P_G(s) \ge d - \log_2 s$ for weak
  pseudo-cubes.
- `edgeExpansion_ge_sub_logb_of_isPseudoCube`, `isoProfile_ge_sub_logb_of_isPseudoCube`,
  `isoProfileReal_ge_sub_logb_of_isPseudoCube`: Theorem 1 for all `d : ℕ` (including `d = 0`).

## Main declarations

- `Papers.arxiv_2304_05456.IsPseudoCube.isWeakPseudoCube`
- `Papers.arxiv_2304_05456.IsDualSystolic.restrictColoringLast`
- `Papers.arxiv_2304_05456.IsDualSystolic.isWeaklyDualSystolic`
- `Papers.arxiv_2304_05456.edgeExpansion_ge_sub_logb_of_isWeakPseudoCube`
- `Papers.arxiv_2304_05456.isoProfile_ge_sub_logb_of_isWeakPseudoCube`
- `Papers.arxiv_2304_05456.isoProfileReal_ge_sub_logb_of_isWeakPseudoCube`
- `Papers.arxiv_2304_05456.edgeExpansion_ge_sub_logb_of_isPseudoCube`
- `Papers.arxiv_2304_05456.isoProfile_ge_sub_logb_of_isPseudoCube`
- `Papers.arxiv_2304_05456.isoProfileReal_ge_sub_logb_of_isPseudoCube`

## Source correspondence

- `main.tex:763-766` (Theorem 1): `edgeExpansion_ge_sub_logb_of_isPseudoCube`,
  `isoProfile_ge_sub_logb_of_isPseudoCube`, `isoProfileReal_ge_sub_logb_of_isPseudoCube`.
- `main.tex:866-870`, proof `main.tex:1091-1146`:
  `edgeExpansion_ge_sub_logb_of_isWeakPseudoCube`,
  `isoProfile_ge_sub_logb_of_isWeakPseudoCube`,
  `isoProfileReal_ge_sub_logb_of_isWeakPseudoCube`.
- `main.tex:845-883`: `IsPseudoCube.isWeakPseudoCube`, `IsDualSystolic.restrictColoringLast`,
  `IsDualSystolic.isWeaklyDualSystolic`.

## Formalization Notes

None.
-/

universe u

public section

open scoped ENNReal
open Finset SimpleGraph InformationTheory MeasureTheory

namespace Papers.arxiv_2304_05456

/-! ### 1. From Pseudo-Cubes and Dual Systolic Graphs to Weak Variants -/

section StrongToWeak

private lemma prefixColorSubgraph_le_deleteColor {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    prefixColorSubgraph χ i ≤ deleteColor χ i := by
  intro u v huv
  obtain ⟨hadj, hlt⟩ := prefixColorSubgraph_adj.mp huv
  exact deleteColor_adj.mpr ⟨hadj, hlt.ne⟩

/-- Every `d`-dimensional pseudo-cube with `1 ≤ d` is a weak pseudo-cube. -/
theorem IsPseudoCube.isWeakPseudoCube {V : Type u} [Finite V] {G : SimpleGraph V} {d : ℕ}
    {χ : G.EdgeLabeling (Fin d)} (hd : 1 ≤ d) (h : IsPseudoCube G d χ) :
    IsWeakPseudoCube G d χ := by
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rw [isPseudoCube_def] at h
  rw [isWeakPseudoCube_iff_weakColorIndep]
  obtain ⟨hreg, hprop, hloop⟩ := h
  refine ⟨hd, hreg, hprop, fun i u v hadj hcol hr ↦ ?_⟩
  exact (loopless_contractExceptColor_iff_not_reachable χ i).mp (hloop i) hadj hcol
    (hr.mono (prefixColorSubgraph_le_deleteColor χ i))

private def deleteColorRestrictHom {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (χ : G.EdgeLabeling (Fin (d + 1)))
    (C : (deleteColor χ (Fin.last d)).ConnectedComponent) (j : Fin d) :
    deleteColor (restrictColoringLast χ C) j →g deleteColor χ j.castSucc where
  toFun := Subtype.val
  map_rel' := by
    intro u v huv
    obtain ⟨hdel, hne⟩ := deleteColor_adj.mp huv
    have hadj : G.Adj u.1 v.1 := deleteColor_le χ (Fin.last d) hdel
    refine deleteColor_adj.mpr ⟨hadj, ?_⟩
    rw [← restrictColoringLast_get χ C u v hdel]
    exact fun h ↦ hne (Fin.castSucc_injective d h)

/-- Restricting a `(d + 1)`-dimensional dual systolic graph to any connected component of
`deleteColor χ (Fin.last d)` produces a `d`-dimensional dual systolic graph. -/
theorem IsDualSystolic.restrictColoringLast {V : Type u} [Finite V] {G : SimpleGraph V} {d : ℕ}
    {χ : G.EdgeLabeling (Fin (d + 1))} (h : IsDualSystolic G (d + 1) χ)
    (C : (deleteColor χ (Fin.last d)).ConnectedComponent) :
    IsDualSystolic C.toSimpleGraph d (restrictColoringLast χ C) := by
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let _ : C.toSimpleGraph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  rw [isDualSystolic_def] at h ⊢
  obtain ⟨hpseudo, hsimp⟩ := h
  rw [isPseudoCube_def] at hpseudo
  obtain ⟨hreg, hprop, _⟩ := hpseudo
  let χ' := Papers.arxiv_2304_05456.restrictColoringLast χ C
  have hsimp_res : ∀ j : Fin d, (contractExceptColor χ' j).Simple := by
    intro j
    rw [simple_contractExceptColor_iff]
    have hloop_j : (contractExceptColor χ' j).Loopless := by
      rw [loopless_contractExceptColor_iff_not_reachable]
      intro u v huv hcol hr
      have hadj : G.Adj u.1 v.1 := deleteColor_le χ (Fin.last d) huv
      have hcol' : χ.get u.1 v.1 hadj = j.castSucc := by
        rw [← restrictColoringLast_get χ C u v huv]
        exact congrArg Fin.castSucc hcol
      have hsimp_j := (simple_contractExceptColor_iff χ j.castSucc).mp (hsimp j.castSucc)
      exact (loopless_contractExceptColor_iff_not_reachable χ j.castSucc).mp hsimp_j.1
        hadj hcol' (hr.map (deleteColorRestrictHom χ C j))
    refine ⟨hloop_j, fun u₁ v₁ u₂ v₂ h₁ h₂ hc₁ hc₂ hu hv ↦ ?_⟩
    have h₁' : G.Adj u₁.1 v₁.1 := deleteColor_le χ (Fin.last d) h₁
    have h₂' : G.Adj u₂.1 v₂.1 := deleteColor_le χ (Fin.last d) h₂
    have hc₁' : χ.get u₁.1 v₁.1 h₁' = j.castSucc := by
      rw [← restrictColoringLast_get χ C u₁ v₁ h₁]
      exact congrArg Fin.castSucc hc₁
    have hc₂' : χ.get u₂.1 v₂.1 h₂' = j.castSucc := by
      rw [← restrictColoringLast_get χ C u₂ v₂ h₂]
      exact congrArg Fin.castSucc hc₂
    have hu_r : (deleteColor χ j.castSucc).Reachable u₁.1 u₂.1 :=
      (SimpleGraph.ConnectedComponent.exact hu).map (deleteColorRestrictHom χ C j)
    have hv_r : (deleteColor χ j.castSucc).Reachable v₁.1 v₂.1 :=
      (SimpleGraph.ConnectedComponent.exact hv).map (deleteColorRestrictHom χ C j)
    have hsym := ((simple_contractExceptColor_iff χ j.castSucc).mp (hsimp j.castSucc)).2
      h₁' h₂' hc₁' hc₂'
      (SimpleGraph.ConnectedComponent.eq.mpr hu_r)
      (SimpleGraph.ConnectedComponent.eq.mpr hv_r)
    rw [Sym2.eq_iff] at hsym ⊢
    rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩
    · exact Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩
  refine ⟨?_, hsimp_res⟩
  rw [isPseudoCube_def]
  refine ⟨isRegularOfDegree_toSimpleGraph_deleteColor hreg hprop C,
    isProperEdgeColoring_restrictColoringLast hprop C, fun j ↦ ?_⟩
  exact ((simple_contractExceptColor_iff χ' j).mp (hsimp_res j)).1

private theorem isWeaklyDualSystolic_of_isDualSystolic_aux :
    ∀ {d : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin d)},
      1 ≤ d → IsDualSystolic G d χ → IsWeaklyDualSystolic G d χ
  | 0, _, _, _, _, hd, _ => by omega
  | 1, _, _, G, χ, _, h => by
    rw [isDualSystolic_def] at h
    rw [isWeaklyDualSystolic_one]
    exact h.1.isWeakPseudoCube le_rfl
  | d + 2, _, _, G, χ, _, h => by
    rw [isWeaklyDualSystolic_succ_succ]
    have h' := (isDualSystolic_def G (d + 2) χ).mp h
    refine ⟨h'.1.isWeakPseudoCube (by omega), h'.2 (Fin.last (d + 1)), fun C ↦ ?_⟩
    exact isWeaklyDualSystolic_of_isDualSystolic_aux (by omega) (h.restrictColoringLast C)

/-- Every `d`-dimensional dual systolic graph with `1 ≤ d` is weakly dual systolic. -/
theorem IsDualSystolic.isWeaklyDualSystolic {V : Type u} [Finite V] {G : SimpleGraph V} {d : ℕ}
    {χ : G.EdgeLabeling (Fin d)} (hd : 1 ≤ d) (h : IsDualSystolic G d χ) :
    IsWeaklyDualSystolic G d χ :=
  isWeaklyDualSystolic_of_isDualSystolic_aux hd h

end StrongToWeak

/-! ### 2. Entropy and Monochromatic-Neighborhood Helpers -/

section EntropyAndNeighborhood

private lemma shannonEntropyRVReal_uniform_of_injective {Ω Y : Type*}
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : Ω → Y} (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    shannonEntropyRVReal f (PMF.uniformFintype Ω).toMeasure = Real.log (Fintype.card Ω) := by
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map f (PMF.uniformFintype Ω) hf_meas,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hf_inj,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]

private lemma condEntropyRVReal_eq_of_pair_injective {Ω X Y Z : Type*}
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {W : Ω → Z} {V : Ω → Y}
    (hU : Measurable U) (hW : Measurable W) (hV : Measurable V)
    (hUV : Function.Injective fun ω ↦ (U ω, V ω))
    (hWV : Function.Injective fun ω ↦ (W ω, V ω)) :
    condEntropyRVReal U V (PMF.uniformFintype Ω).toMeasure =
      condEntropyRVReal W V (PMF.uniformFintype Ω).toMeasure := by
  let P := (PMF.uniformFintype Ω).toMeasure
  have h1 := shannonEntropyRVReal_prod_eq_right (P := P) hU.aemeasurable hV.aemeasurable
  have h2 := shannonEntropyRVReal_prod_eq_right (P := P) hW.aemeasurable hV.aemeasurable
  have he1 : shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P = Real.log (Fintype.card Ω) :=
    shannonEntropyRVReal_uniform_of_injective (hU.prodMk hV) hUV
  have he2 : shannonEntropyRVReal (fun ω ↦ (W ω, V ω)) P = Real.log (Fintype.card Ω) :=
    shannonEntropyRVReal_uniform_of_injective (hW.prodMk hV) hWV
  linarith

private lemma condEntropyRVReal_eq_sub_of_comp {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} (hU : Measurable U)
    {g : X → Y} (hg : Measurable g) :
    condEntropyRVReal U (g ∘ U) P =
      shannonEntropyRVReal U P - shannonEntropyRVReal (g ∘ U) P := by
  have h1 := shannonEntropyRVReal_prod_eq_right (P := P) hU.aemeasurable (hg.comp hU).aemeasurable
  have h2 := shannonEntropyRVReal_prod_eq_left (P := P) hU.aemeasurable (hg.comp hU).aemeasurable
  have h3 := condEntropyRVReal_comp_self (P := P) hg hU.aemeasurable
  linarith

private lemma uniform_measureReal_finset {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (s : Finset Ω) :
    (PMF.uniformFintype Ω).toMeasure.real (s : Set Ω) =
      (s.card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  have hterm : ∀ x ∈ s, ((PMF.uniformFintype Ω).toMeasure {x}).toReal =
      (Fintype.card Ω : ℝ)⁻¹ := fun x _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma reachable_singleton_colorSubgraph_iff_eq_or_adj {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {χ : G.EdgeLabeling (Fin d)} (hprop : G.IsProperEdgeColoring χ) (i : Fin d)
    {u v : V} (hr : (χ.colorSubgraph {i}).Reachable u v) :
    u = v ∨ ∃ h : G.Adj u v, χ.get u v h = i := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b c hab _ ih =>
    obtain ⟨hab_adj, hab_col⟩ := SimpleGraph.EdgeLabeling.colorSubgraph_adj.mp hab
    rw [Set.mem_singleton_iff] at hab_col
    rcases ih with rfl | ⟨hbc_adj, hbc_col⟩
    · exact Or.inr ⟨hab_adj, hab_col⟩
    · have hba_col : χ.get b a hab_adj.symm = i := by
        rw [SimpleGraph.EdgeLabeling.get_comm]
        exact hab_col
      have hac : a = c :=
        (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) b a c hab_adj.symm hbc_adj
          (hba_col.trans hbc_col.symm)
      exact Or.inl hac

private noncomputable def colorNbr {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (u : V) (i : Fin d) : V :=
  (existsUnique_color_neighbor hreg hprop u i).choose

private lemma colorNbr_spec {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (u : V) (i : Fin d) :
    ∃ h : G.Adj u (colorNbr hreg hprop u i),
      χ.get u (colorNbr hreg hprop u i) h = i :=
  (existsUnique_color_neighbor hreg hprop u i).choose_spec.1

private lemma colorNbr_ne {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (u : V) (i : Fin d) :
    colorNbr hreg hprop u i ≠ u :=
  (colorNbr_spec hreg hprop u i).1.ne.symm

private lemma colorNbr_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (u v : V) (i : Fin d) :
    (∃ h : G.Adj u v, χ.get u v h = i) ↔ v = colorNbr hreg hprop u i := by
  refine ⟨fun hv ↦ (existsUnique_color_neighbor hreg hprop u i).choose_spec.2 v hv, ?_⟩
  rintro rfl
  exact colorNbr_spec hreg hprop u i

private lemma reachable_singleton_colorSubgraph_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (u v : V) (i : Fin d) :
    (χ.colorSubgraph {i}).Reachable u v ↔ v = u ∨ v = colorNbr hreg hprop u i := by
  constructor
  · intro hr
    rcases reachable_singleton_colorSubgraph_iff_eq_or_adj hprop i hr with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr ((colorNbr_eq_iff hreg hprop u v i).mp hv)
  · rintro (rfl | rfl)
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨hadj, hcol⟩ := colorNbr_spec hreg hprop _ i
      exact (SimpleGraph.EdgeLabeling.colorSubgraph_adj.mpr
        ⟨hadj, Set.mem_singleton_iff.mpr hcol⟩).reachable

private lemma colorNbr_inj_color {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) {u : V} {i₁ i₂ : Fin d}
    (heq : colorNbr hreg hprop u i₁ = colorNbr hreg hprop u i₂) : i₁ = i₂ := by
  obtain ⟨h₁, hc₁⟩ := colorNbr_spec hreg hprop u i₁
  obtain ⟨h₂, hc₂⟩ := colorNbr_spec hreg hprop u i₂
  have h : ∀ {v₁ v₂ : V}, v₁ = v₂ → ∀ (a₁ : G.Adj u v₁) (a₂ : G.Adj u v₂),
      χ.get u v₁ a₁ = χ.get u v₂ a₂ := by
    rintro v _ rfl a₁ a₂
    rfl
  exact hc₁.symm.trans ((h heq h₁ h₂).trans hc₂)

private noncomputable def innerVerts {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (U : Finset V) (i : Fin d) : Finset V :=
  U.filter fun u ↦ colorNbr hreg hprop u i ∈ U

private lemma edgeCutCount_add_sum_card_innerVerts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {χ : G.EdgeLabeling (Fin d)} (hprop : G.IsProperEdgeColoring χ) (U : Finset V) :
    G.edgeCutCount U + ∑ i : Fin d, (innerVerts hreg hprop U i).card = d * U.card := by
  classical
  let S : Finset (V × Fin d) := U ×ˢ Finset.univ
  let S_in := S.filter fun p ↦ colorNbr hreg hprop p.1 p.2 ∈ U
  let S_out := S.filter fun p ↦ colorNbr hreg hprop p.1 p.2 ∉ U
  have hpart : S_in.card + S_out.card = S.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _ ∈ S, 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : colorNbr hreg hprop p.1 p.2 ∈ U <;> simp [hp]
    · simp
  have hS : S.card = d * U.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hS_in : S_in.card = ∑ i : Fin d, (innerVerts hreg hprop U i).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [innerVerts, Finset.card_filter]
  have hS_out : S_out.card = G.edgeCutCount U := by
    rw [G.edgeCutCount_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ (p.1, colorNbr hreg hprop p.1 p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hp_out⟩ := Finset.mem_filter.mp hp
      have hpU : p.1 ∈ U := (Finset.mem_product.mp hpS).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpU, hp_out, (colorNbr_spec hreg hprop p.1 p.2).1⟩
    · rintro ⟨u₁, i₁⟩ _ ⟨u₂, i₂⟩ _ heq
      obtain ⟨rfl, hv⟩ := Prod.mk.inj heq
      dsimp only at hv
      exact Prod.ext rfl (colorNbr_inj_color hreg hprop hv)
    · rintro ⟨u, v⟩ hq
      obtain ⟨_, hu, hv, hadj⟩ := Finset.mem_filter.mp hq
      let i := χ.get u v hadj
      have hvn : v = colorNbr hreg hprop u i :=
        (colorNbr_eq_iff hreg hprop u v i).mp ⟨hadj, rfl⟩
      refine ⟨(u, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩, hvn ▸ hv⟩, Prod.ext rfl hvn.symm⟩
  omega

private lemma condEntropyRVReal_id_singleton {V : Type u} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {χ : G.EdgeLabeling (Fin d)} (hprop : G.IsProperEdgeColoring χ) {U : Finset V}
    [Nonempty {u : V // u ∈ U}] (i : Fin d) :
    let Ω := {u : V // u ∈ U}
    let _ : MeasurableSpace Ω := ⊤
    let _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (χ.colorSubgraph {i}).ConnectedComponent := ⊤
    let _ : MeasurableSingletonClass (χ.colorSubgraph {i}).ConnectedComponent := ⟨fun _ ↦ trivial⟩
    let _ : Fintype (χ.colorSubgraph {i}).ConnectedComponent := Fintype.ofFinite _
    condEntropyRVReal id
      (fun ω : Ω ↦ (χ.colorSubgraph {i}).connectedComponentMk ω.1)
      (PMF.uniformFintype Ω).toMeasure =
        ((innerVerts hreg hprop U i).card : ℝ) / (U.card : ℝ) * Real.log 2 := by
  classical
  intro Ω _ _ _ _ _
  let P := (PMF.uniformFintype Ω).toMeasure
  let Y : Ω → (χ.colorSubgraph {i}).ConnectedComponent :=
    fun ω ↦ (χ.colorSubgraph {i}).connectedComponentMk ω.1
  let ρ := P.map fun ω : Ω ↦ (ω, Y ω)
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := hcard_pos.ne'
  have hP_sing : ∀ ω₀ : Ω, P.real {ω₀} = (Fintype.card Ω : ℝ)⁻¹ := fun ω₀ ↦ by
    simpa [Finset.card_singleton] using uniform_measureReal_finset ({ω₀} : Finset Ω)
  have hρ_sing : ∀ (ω₀ : Ω) (c : (χ.colorSubgraph {i}).ConnectedComponent),
      ρ.real {(ω₀, c)} = if Y ω₀ = c then (Fintype.card Ω : ℝ)⁻¹ else 0 := fun ω₀ c ↦ by
    rw [Measure.real, Measure.map_apply measurable_from_top (measurableSet_singleton (ω₀, c))]
    by_cases hc : Y ω₀ = c
    · have hpre : (fun ω : Ω ↦ (ω, Y ω)) ⁻¹' {(ω₀, c)} = {ω₀} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hc⟩⟩
      rw [hpre, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      exact hP_sing ω₀
    · have hpre : (fun ω : Ω ↦ (ω, Y ω)) ⁻¹' {(ω₀, c)} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact hc
      rw [hpre, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), measure_empty, ENNReal.toReal_zero]
  have hρ_snd : ρ.snd = P.map Y :=
    Measure.snd_map_prodMk₀ measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  have hfib : ∀ ω₀ : Ω,
      ρ.snd.real {Y ω₀} =
        if colorNbr hreg hprop ω₀.1 i ∈ U then 2 / (Fintype.card Ω : ℝ)
        else 1 / (Fintype.card Ω : ℝ) := fun ω₀ ↦ by
    rw [hρ_snd, Measure.real, Measure.map_apply measurable_from_top (measurableSet_singleton _)]
    let fib : Finset Ω := Finset.univ.filter fun ω ↦ Y ω = Y ω₀
    have hpre : Y ⁻¹' {Y ω₀} = (fib : Set Ω) := by
      ext ω
      simp [fib]
    rw [hpre, ← Measure.real, uniform_measureReal_finset fib]
    by_cases hmem : colorNbr hreg hprop ω₀.1 i ∈ U
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      let ω₁ : Ω := ⟨colorNbr hreg hprop ω₀.1 i, hmem⟩
      have hne : ω₀ ≠ ω₁ := fun h ↦
        colorNbr_ne hreg hprop ω₀.1 i (congrArg Subtype.val h).symm
      have hfib_eq : fib = {ω₀, ω₁} := by
        ext ω
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        change (χ.colorSubgraph {i}).connectedComponentMk ω.1 =
          (χ.colorSubgraph {i}).connectedComponentMk ω₀.1 ↔ ω = ω₀ ∨ ω = ω₁
        rw [eq_comm, SimpleGraph.ConnectedComponent.eq,
          reachable_singleton_colorSubgraph_iff hreg hprop ω₀.1 ω.1 i,
          Subtype.ext_iff, Subtype.ext_iff]
      rw [hfib_eq, Finset.card_pair hne, Nat.cast_ofNat]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      have hfib_eq : fib = {ω₀} := by
        ext ω
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change (χ.colorSubgraph {i}).connectedComponentMk ω.1 =
          (χ.colorSubgraph {i}).connectedComponentMk ω₀.1 ↔ ω = ω₀
        rw [eq_comm, SimpleGraph.ConnectedComponent.eq,
          reachable_singleton_colorSubgraph_iff hreg hprop ω₀.1 ω.1 i, Subtype.ext_iff]
        exact ⟨fun h ↦ h.resolve_right fun hw ↦ hmem (hw ▸ ω.2), Or.inl⟩
      rw [hfib_eq, Finset.card_singleton, Nat.cast_one]
  rw [condEntropyRVReal_def, condEntropyReal_def, Finset.sum_comm]
  have hω_term : ∀ ω₀ : Ω,
      (∑ c : (χ.colorSubgraph {i}).ConnectedComponent,
        ρ.real {(ω₀, c)} * Real.log (ρ.snd.real {c} / ρ.real {(ω₀, c)})) =
      if colorNbr hreg hprop ω₀.1 i ∈ U then (Fintype.card Ω : ℝ)⁻¹ * Real.log 2 else 0 := by
    intro ω₀
    rw [Finset.sum_eq_single (Y ω₀)]
    · rw [hρ_sing ω₀ (Y ω₀), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hfib ω₀]
      split_ifs with hmem
      · rw [show (2 / (Fintype.card Ω : ℝ)) / (Fintype.card Ω : ℝ)⁻¹ = 2 by field_simp]
      · rw [one_div, div_self (inv_ne_zero hcard_ne), Real.log_one, mul_zero]
    · intro c _ hc
      rw [hρ_sing ω₀ c, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hc), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ (Y ω₀)) hnot
  change (∑ ω₀ : Ω, ∑ c : (χ.colorSubgraph {i}).ConnectedComponent,
      ρ.real {(ω₀, c)} * Real.log (ρ.snd.real {c} / ρ.real {(ω₀, c)})) = _
  rw [Finset.sum_congr rfl fun ω₀ _ ↦ hω_term ω₀]
  have hfilter_card :
      (Finset.univ.filter fun ω₀ : Ω ↦ colorNbr hreg hprop ω₀.1 i ∈ U).card =
        (innerVerts hreg hprop U i).card := by
    refine Finset.card_bij (fun ω _ ↦ ω.1) ?_ ?_ ?_
    · intro ω hω
      obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hω
      exact Finset.mem_filter.mpr ⟨ω.2, hmem⟩
    · intro ω₁ _ ω₂ _ h
      exact Subtype.ext h
    · intro u hu
      obtain ⟨huU, hmem⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilter_card,
    Fintype.card_coe, ← mul_assoc, ← div_eq_mul_inv]

end EntropyAndNeighborhood

/-! ### 3. Isoperimetric Inequality for Weak Pseudo-Cubes and Pseudo-Cubes -/

section IsoperimetricInequality

private def compMono {V : Type*} {G : SimpleGraph V} {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    {I J : Set (Fin d)} (hIJ : I ⊆ J) :
    (χ.colorSubgraph I).ConnectedComponent → (χ.colorSubgraph J).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (χ.colorSubgraph_mono hIJ))

private lemma compMono_mk {V : Type*} {G : SimpleGraph V} {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    {I J : Set (Fin d)} (hIJ : I ⊆ J) (v : V) :
    compMono hIJ ((χ.colorSubgraph I).connectedComponentMk v) =
      (χ.colorSubgraph J).connectedComponentMk v :=
  rfl

/-- **Weak pseudo-cube edge-expansion lower bound** (`thm:weakIso`, `main.tex:866-870`):
for any `d`-dimensional weak pseudo-cube `(G, χ)` and any nonempty `U : Finset V`,
`d - log₂ |U| ≤ edgeExpansion G U`. -/
theorem edgeExpansion_ge_sub_logb_of_isWeakPseudoCube {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsWeakPseudoCube G d χ) {U : Finset V} (hU : U.Nonempty) :
    (d : ℝ) - Real.logb 2 (U.card : ℝ) ≤ edgeExpansion G U := by
  classical
  rw [isWeakPseudoCube_iff_weakColorIndep] at h
  obtain ⟨_, hreg, hprop, hweak⟩ := h
  let Ω := {u : V // u ∈ U}
  have _ : Nonempty Ω := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let _ : ∀ I : Set (Fin d), MeasurableSpace (χ.colorSubgraph I).ConnectedComponent := fun _ ↦ ⊤
  have _ : ∀ I : Set (Fin d),
      MeasurableSingletonClass (χ.colorSubgraph I).ConnectedComponent :=
    fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ : ∀ I : Set (Fin d), Fintype (χ.colorSubgraph I).ConnectedComponent :=
    fun _ ↦ Fintype.ofFinite _
  let P := (PMF.uniformFintype Ω).toMeasure
  let pref : ℕ → Set (Fin d) := fun k ↦ {j : Fin d | j.val < k}
  let X : ∀ I : Set (Fin d), Ω → (χ.colorSubgraph I).ConnectedComponent :=
    fun I ω ↦ (χ.colorSubgraph I).connectedComponentMk ω.1
  have hstep : ∀ i : Fin d,
      condEntropyRVReal id (X {i}) P ≤
        shannonEntropyRVReal (X (pref i.val)) P -
          shannonEntropyRVReal (X (pref (i.val + 1))) P := by
    intro i
    have hinj : Function.Injective fun ω : Ω ↦ (X (pref i.val) ω, X {i} ω) := by
      intro ω₁ ω₂ heq
      obtain ⟨hpref, hsing⟩ := Prod.mk.inj heq
      have hr_pref : (prefixColorSubgraph χ i).Reachable ω₁.1 ω₂.1 := by
        rw [prefixColorSubgraph_def]
        exact SimpleGraph.ConnectedComponent.exact hpref
      have hr_sing : (χ.colorSubgraph {i}).Reachable ω₁.1 ω₂.1 :=
        SimpleGraph.ConnectedComponent.exact hsing
      rcases reachable_singleton_colorSubgraph_iff_eq_or_adj hprop i hr_sing with
        hvv | ⟨hadj, hcol⟩
      · exact Subtype.ext hvv
      · exact False.elim (hweak i hadj hcol hr_pref)
    have hswap : condEntropyRVReal id (X {i}) P =
        condEntropyRVReal (X (pref i.val)) (X {i}) P :=
      condEntropyRVReal_eq_of_pair_injective measurable_from_top measurable_from_top
        measurable_from_top (fun _ _ heq ↦ (Prod.mk.inj heq).1) hinj
    have hsub1 : ({i} : Set (Fin d)) ⊆ pref (i.val + 1) := by
      intro j hj
      rw [Set.mem_singleton_iff] at hj
      rw [hj]
      exact Nat.lt_succ_self i.val
    have hsub2 : pref i.val ⊆ pref (i.val + 1) := fun j hj ↦ Nat.lt_succ_of_lt hj
    have hcomp1 : X (pref (i.val + 1)) = compMono hsub1 ∘ X {i} := by
      funext ω
      exact (compMono_mk hsub1 ω.1).symm
    have hcomp2 : X (pref (i.val + 1)) = compMono hsub2 ∘ X (pref i.val) := by
      funext ω
      exact (compMono_mk hsub2 ω.1).symm
    have hdp : condEntropyRVReal (X (pref i.val)) (X {i}) P ≤
        condEntropyRVReal (X (pref i.val)) (X (pref (i.val + 1))) P := by
      rw [hcomp1]
      exact condEntropyRVReal_le_comp_right measurable_from_top.aemeasurable
        measurable_from_top.aemeasurable measurable_from_top
    have hchain : condEntropyRVReal (X (pref i.val)) (X (pref (i.val + 1))) P =
        shannonEntropyRVReal (X (pref i.val)) P -
          shannonEntropyRVReal (X (pref (i.val + 1))) P := by
      rw [hcomp2]
      exact condEntropyRVReal_eq_sub_of_comp measurable_from_top measurable_from_top
    linarith
  have hsum_le : ∑ i : Fin d, condEntropyRVReal id (X {i}) P ≤
      shannonEntropyRVReal (X (pref 0)) P - shannonEntropyRVReal (X (pref d)) P := by
    calc ∑ i : Fin d, condEntropyRVReal id (X {i}) P
        ≤ ∑ i : Fin d, (shannonEntropyRVReal (X (pref i.val)) P -
            shannonEntropyRVReal (X (pref (i.val + 1))) P) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = ∑ k ∈ Finset.range d, (shannonEntropyRVReal (X (pref k)) P -
            shannonEntropyRVReal (X (pref (k + 1))) P) :=
          Fin.sum_univ_eq_sum_range
            (fun k ↦ shannonEntropyRVReal (X (pref k)) P -
              shannonEntropyRVReal (X (pref (k + 1))) P) d
      _ = shannonEntropyRVReal (X (pref 0)) P - shannonEntropyRVReal (X (pref d)) P :=
          Finset.sum_range_sub' (fun k ↦ shannonEntropyRVReal (X (pref k)) P) d
  have hp0 : pref 0 = ∅ := by
    ext j
    simp [pref]
  have hX0_inj : Function.Injective (X (pref 0)) := by
    intro ω₁ ω₂ heq
    have hr : (χ.colorSubgraph (pref 0)).Reachable ω₁.1 ω₂.1 :=
      SimpleGraph.ConnectedComponent.exact heq
    rw [hp0, χ.colorSubgraph_empty, SimpleGraph.reachable_bot] at hr
    exact Subtype.ext hr
  have hH0 : shannonEntropyRVReal (X (pref 0)) P = Real.log (U.card : ℝ) := by
    simpa [Ω, Fintype.card_coe] using
      shannonEntropyRVReal_uniform_of_injective measurable_from_top hX0_inj
  have hHd_nn : 0 ≤ shannonEntropyRVReal (X (pref d)) P := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_nonneg _
  have hsum_log : ∑ i : Fin d, condEntropyRVReal id (X {i}) P ≤ Real.log (U.card : ℝ) := by
    linarith
  have heval : ∀ i : Fin d,
      condEntropyRVReal id (X {i}) P =
        ((innerVerts hreg hprop U i).card : ℝ) / (U.card : ℝ) * Real.log 2 :=
    fun i ↦ condEntropyRVReal_id_singleton hreg hprop i
  simp_rw [heval, ← Finset.sum_mul, ← Finset.sum_div] at hsum_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hdiv_logb :
      (∑ i : Fin d, ((innerVerts hreg hprop U i).card : ℝ)) / (U.card : ℝ) ≤
        Real.logb 2 (U.card : ℝ) := by
    rw [← Real.log_div_log, le_div_iff₀ hlog2_pos]
    exact hsum_log
  have hcut_real :
      (G.edgeCutCount U : ℝ) + ∑ i : Fin d, ((innerVerts hreg hprop U i).card : ℝ) =
        (d : ℝ) * (U.card : ℝ) := by
    have hnat := edgeCutCount_add_sum_card_innerVerts hreg hprop U
    exact_mod_cast hnat
  have hexp_eq :
      edgeExpansion G U +
          (∑ i : Fin d, ((innerVerts hreg hprop U i).card : ℝ)) / (U.card : ℝ) =
        (d : ℝ) := by
    rw [edgeExpansion_def, ← add_div, hcut_real, mul_div_cancel_right₀ _ hU_pos.ne']
  linarith

/-- **Weak pseudo-cube isoperimetric profile lower bound** (`WithTop ℝ` form, `thm:weakIso`,
`main.tex:866-870`): for any `d`-dimensional weak pseudo-cube `(G, χ)` and `s > 0`,
`(d - log₂ s : WithTop ℝ) ≤ isoProfile G s`. -/
theorem isoProfile_ge_sub_logb_of_isWeakPseudoCube {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsWeakPseudoCube G d χ) {s : ℕ} (hs : 0 < s) :
    ((d : ℝ) - Real.logb 2 (s : ℝ) : WithTop ℝ) ≤ isoProfile G s := by
  change (((d : ℝ) - Real.logb 2 (s : ℝ) : ℝ) : WithTop ℝ) ≤ isoProfile G s
  rw [le_isoProfile_iff]
  intro U hUs
  have hU : U.Nonempty := Finset.card_pos.mp (hUs ▸ hs)
  simpa [hUs] using edgeExpansion_ge_sub_logb_of_isWeakPseudoCube h hU

/-- **Weak pseudo-cube isoperimetric profile lower bound** (`ℝ` form, `thm:weakIso`,
`main.tex:866-870`): for any `d`-dimensional weak pseudo-cube `(G, χ)` and `s > 0` realized by
some subset `U`, `d - log₂ s ≤ isoProfileReal G s`. -/
theorem isoProfileReal_ge_sub_logb_of_isWeakPseudoCube {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsWeakPseudoCube G d χ) {s : ℕ} (hs : 0 < s) (hex : ∃ U : Finset V, U.card = s) :
    (d : ℝ) - Real.logb 2 (s : ℝ) ≤ isoProfileReal G s := by
  rw [le_isoProfileReal_iff G hex]
  intro U hUs
  have hU : U.Nonempty := Finset.card_pos.mp (hUs ▸ hs)
  simpa [hUs] using edgeExpansion_ge_sub_logb_of_isWeakPseudoCube h hU

/-- **Pseudo-cube edge-expansion lower bound** (`main.tex:763-766`, for all `d : ℕ` including
`d = 0`): for every `d`-dimensional pseudo-cube `(G, χ)` and every nonempty vertex subset `U`,
`d - log₂ |U| ≤ edgeExpansion G U`. -/
theorem edgeExpansion_ge_sub_logb_of_isPseudoCube {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsPseudoCube G d χ) {U : Finset V} (hU : U.Nonempty) :
    (d : ℝ) - Real.logb 2 (U.card : ℝ) ≤ edgeExpansion G U := by
  cases d with
  | zero =>
    have hlog : 0 ≤ Real.logb 2 (U.card : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt hU.card_pos)
    have hexp : 0 ≤ edgeExpansion G U := edgeExpansion_nonneg G U
    simp only [Nat.cast_zero, zero_sub]
    linarith
  | succ d' =>
    exact edgeExpansion_ge_sub_logb_of_isWeakPseudoCube (h.isWeakPseudoCube (by omega)) hU

/-- **Pseudo-cube isoperimetric profile lower bound** (`main.tex:763-766`, `WithTop ℝ` form,
for all `d : ℕ`): for every `d`-dimensional pseudo-cube `(G, χ)` and every `s > 0`,
`(d - log₂ s : WithTop ℝ) ≤ isoProfile G s`. -/
theorem isoProfile_ge_sub_logb_of_isPseudoCube {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsPseudoCube G d χ) {s : ℕ} (hs : 0 < s) :
    ((d : ℝ) - Real.logb 2 (s : ℝ) : WithTop ℝ) ≤ isoProfile G s := by
  change (((d : ℝ) - Real.logb 2 (s : ℝ) : ℝ) : WithTop ℝ) ≤ isoProfile G s
  rw [le_isoProfile_iff]
  intro U hUs
  have hU : U.Nonempty := Finset.card_pos.mp (hUs ▸ hs)
  simpa [hUs] using edgeExpansion_ge_sub_logb_of_isPseudoCube h hU

/-- **Pseudo-cube isoperimetric profile lower bound** (`main.tex:763-766`, `ℝ` form,
for all `d : ℕ`): for every `d`-dimensional pseudo-cube `(G, χ)` and every `s > 0` realized
by some subset `U`, `d - log₂ s ≤ isoProfileReal G s`. -/
theorem isoProfileReal_ge_sub_logb_of_isPseudoCube {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsPseudoCube G d χ) {s : ℕ} (hs : 0 < s) (hex : ∃ U : Finset V, U.card = s) :
    (d : ℝ) - Real.logb 2 (s : ℝ) ≤ isoProfileReal G s := by
  rw [le_isoProfileReal_iff G hex]
  intro U hUs
  have hU : U.Nonempty := Finset.card_pos.mp (hUs ▸ hs)
  simpa [hUs] using edgeExpansion_ge_sub_logb_of_isPseudoCube h hU

end IsoperimetricInequality

end Papers.arxiv_2304_05456
