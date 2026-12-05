module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessGadgetDefs

import Papers.arxiv_2308_07396.HardnessGadgetPerturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literal Paper Bound Erratum Disproof and Repaired Subset Sum Reduction Correctness

Formalizes the literal bound discrepancy disproof and the repaired reduction equivalence for Section
4.2 (`thm:rep_prop_hard`, `fig:rep_prop_hard`) of Brandenberg and Stursberg, *Extremal solutions for
Network Flow with Differential Constraints -- A Generalization of Spanning Trees*
(`arXiv:2308.07396v1`), under standard Lean axioms:

1. **Literal paper bound discrepancy**:
   `literalPaperHardnessNetwork_not_mem_degenerateAlphaTreeLanguage` and
   `mkLiteralPaperHardnessNetwork_yesWitness_not_mem` prove that `mkLiteralPaperHardnessNetwork`
   never belongs to `degenerateAlphaTreeLanguage` for any positive `(xs, β)`.
2. **Repaired reduction correctness**: `subsetSumToRatNetwork_mem_iff` proves exact many-one
   equivalence
   `subsetSumToRatNetwork I ∈ degenerateAlphaTreeLanguage ↔ I ∈ posSubsetSumPairLanguage`
   together with concrete positive and negative witness theorems.

## Main declarations

- `Papers.arxiv_2308_07396.literalPaperHardnessNetwork_not_mem_degenerateAlphaTreeLanguage`,
  `Papers.arxiv_2308_07396.mkLiteralPaperHardnessNetwork_yesWitness_not_mem`.
- `Papers.arxiv_2308_07396.subsetSumToRatNetwork_mem_iff`,
  `Papers.arxiv_2308_07396.subsetSumToRatNetwork_yesWitness_mem`,
  `Papers.arxiv_2308_07396.subsetSumToRatNetwork_noWitness_not_mem`.

## Source correspondence

Section 4.2 (`sec:hardness`, `thm:rep_prop_hard`, `fig:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

In the proof of `thm:rep_prop_hard` (`Paper-Flows.tex`,
line 1439), the dashed edges and vertices are assigned upper capacity bound `1` (`f⁺ = 1`,
`f⁻ = -∞`) and balance bounds `p_v = (-β, β)`, `p_w = p_{v_i} = (0, ∞)`. Under those bounds,
every conforming non-extremal α-tree satisfies `f(v, w) = 1`, `f(v, v_i) = 1` for `i ∉ S`,
`f(v, v_i) = α_i ψ_t` for `i ∈ S`, and `f(s, v) = β ψ_t - 3β` (with `∑_{i ∈ S} α_i = β`), forcing
net outflow `-(Af)_v = 1 + (n - |S|) + 3β > β`, which violates `p⁺_v = β`. Replacing the finite
upper bounds on dashed edges and at `v` with lower bounds `0` (`[0, ∞)` on dashed edges and
`{v, w, v_i}`, `(-∞, ∞)` elsewhere) restores exact equivalence with `posSubsetSumPairLanguage`.
-/

public section

namespace Papers.arxiv_2308_07396

open Computability Matrix SubsetSumGadget

/-! ### 1. Literal Paper Bound Erratum Disproof -/

section LiteralPaperErratum

/-- Under the literal paper bounds (`Paper-Flows.tex:1439`), `mkLiteralPaperHardnessNetwork` never
belongs to `degenerateAlphaTreeLanguage` for any positive `(xs, β)`. -/
theorem literalPaperHardnessNetwork_not_mem_degenerateAlphaTreeLanguage
    (xs : List ℕ) (β : ℕ) (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) :
    mkLiteralPaperHardnessNetwork xs β hxs hβ ∉ degenerateAlphaTreeLanguage := by
  rw [mem_degenerateAlphaTreeLanguage_iff]
  rintro ⟨F₀, f₀, hf₀, hF₀, hconf₀, hnot₀⟩
  let G : Network (Fin (xs.length + 4)) (Fin (2 * xs.length + 4)) :=
    (mkLiteralPaperHardnessNetwork xs β hxs hβ).toNetwork
  let F : AlphaForest (Fin (xs.length + 4)) (Fin (2 * xs.length + 4)) := F₀
  let f : Fin (2 * xs.length + 4) → ℝ := f₀
  have hf : f ∈ G.diffFlowPolytope := hf₀
  have hF : IsAlphaTree G F := hF₀
  have hconf : ConformsWith G F f := hconf₀
  have hnot : f ∉ Set.extremePoints ℝ G.diffFlowPolytope := hnot₀
  have hsrc : G.src = gadgetSrc xs.length := rfl
  have hdst : G.dst = gadgetDst xs.length := rfl
  have hb : ∀ e, G.b e = (gadgetB xs β e : ℝ) := fun _ ↦ rfl
  have hfL := mkLiteralPaperHardnessNetwork_toNetwork_fLower xs β hxs hβ
  have hfU := mkLiteralPaperHardnessNetwork_toNetwork_fUpper xs β hxs hβ
  have hpL := mkLiteralPaperHardnessNetwork_toNetwork_pLower xs β hxs hβ
  have hpU := mkLiteralPaperHardnessNetwork_toNetwork_pUpper xs β hxs hβ
  have hE_sub : ∀ e ∈ F.edgeSet, e = eVW xs.length ∨ ∃ i : Fin xs.length, e = eVVi i :=
    fun e he ↦ (hconf.1 e he).elim (fun h ↦ by rw [hfL] at h; simp at h) fun h ↦ by
      rw [hfU] at h
      rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        first | exact Or.inl rfl | exact Or.inr ⟨i, rfl⟩ | simp at h
  have hV_sub : ∀ v ∈ F.vertexSet, v ≠ vS xs.length ∧ v ≠ vT xs.length := fun v hv ↦ by
    rcases hconf.2 v hv with hlo | hhi
    · rw [hpL] at hlo; constructor <;> rintro rfl <;> simp at hlo
    · rw [hpU] at hhi; constructor <;> rintro rfl <;> simp at hhi
  obtain ⟨_, S, hS_sum, hevw_in, _, hvW_in, hS_iff, hS_not_iff⟩ :=
    gadget_perturbation_dichotomy xs β hxs hβ hsrc hdst hb hf hF hconf hnot hE_sub hV_sub
  rcases (Network.mem_diffFlowPolytope_iff G f).mp hf with ⟨⟨ψ₀, hψ₀⟩, hp_feas, _⟩
  let ψ : Fin (xs.length + 4) → ℝ := fun u ↦ ψ₀ u - ψ₀ (vV xs.length)
  have hψ0 : ψ (vV xs.length) = 0 := sub_self _
  have hf_eq : ∀ e, f e = (gadgetB xs β e : ℝ) * (ψ (G.dst e) - ψ (G.src e)) := fun e ↦ by
    have := congrFun hψ₀ e; rw [G.elasticityMatrix_transpose_mulVec_apply, hb] at this
    simp only [ψ, ← this]; ring
  have hf_vw : f (eVW xs.length) = 1 :=
    (hconf.1 (eVW xs.length) hevw_in).elim (fun h ↦ by rw [hfL] at h; simp at h)
      (fun h ↦ by rw [hfU] at h; simpa using h)
  have hψw : ψ (vW xs.length) = 1 := by
    have heq := hf_eq (eVW xs.length)
    simp only [hsrc, hdst, gadgetB_eVW, gadgetDst_eVW, gadgetSrc_eVW, hψ0, hf_vw,
      Rat.cast_one, one_mul, sub_zero] at heq
    exact heq.symm
  have hbal_w : -(G.incidenceMatrix *ᵥ f) (vW xs.length) = 0 :=
    (hconf.2 (vW xs.length) hvW_in).elim (fun h ↦ by rw [hpL] at h; simpa using h)
      (fun h ↦ by rw [hpU] at h; simp at h)
  have hψs : ψ (vS xs.length) = 3 - ψ (vT xs.length) := by
    rw [neg_incidence_vW hsrc hdst] at hbal_w
    have hwt := hf_eq (eWT xs.length); have hsw := hf_eq (eSW xs.length)
    simp only [hsrc, hdst, gadgetB_eWT, gadgetDst_eWT, gadgetSrc_eWT, gadgetB_eSW, gadgetDst_eSW,
      gadgetSrc_eSW, hψw, Rat.cast_one, one_mul] at hwt hsw
    linarith
  have hf_sv : f (eSV xs.length) = (β : ℝ) * (ψ (vT xs.length) - 3) := by
    have hsv := hf_eq (eSV xs.length)
    simp only [hsrc, hdst, gadgetB_eSV, gadgetDst_eSV, gadgetSrc_eSV, hψ0, hψs,
      Rat.cast_natCast] at hsv
    linarith
  have hf_vvi_in : ∀ i ∈ S, f (eVVi i) = (xs[i] : ℝ) * ψ (vT xs.length) := fun i hi ↦ by
    have hbal_i : -(G.incidenceMatrix *ᵥ f) (vI i) = 0 :=
      (hconf.2 (vI i) ((hS_iff i).mp hi)).elim (fun h ↦ by rw [hpL] at h; simpa using h)
        (fun h ↦ by rw [hpU] at h; simp at h)
    rw [neg_incidence_vI hsrc hdst, hf_eq (eViT i), hf_eq (eVVi i)] at hbal_i
    simp only [hsrc, hdst, gadgetB_eViT, gadgetDst_eViT, gadgetSrc_eViT, gadgetB_eVVi,
      gadgetDst_eVVi, gadgetSrc_eVVi, hψ0, sub_zero] at hbal_i
    push_cast at hbal_i
    have ha_pos : (0 : ℝ) < xs[i] := Nat.cast_pos.mpr (hxs _ (List.getElem_mem i.isLt))
    have hmul : (2 * (xs[i] : ℝ)) * (ψ (vT xs.length) - 2 * ψ (vI i)) = 0 := by linarith
    have hψi : ψ (vI i) = ψ (vT xs.length) / 2 :=
      (mul_eq_zero.mp hmul).elim (fun h2 ↦ absurd h2 (by linarith)) (fun hd ↦ by linarith)
    rw [hf_eq (eVVi i), hsrc, hdst, gadgetB_eVVi, gadgetDst_eVVi, gadgetSrc_eVVi, hψ0, sub_zero,
      hψi]
    push_cast; ring
  have hf_vvi_out : ∀ i ∉ S, f (eVVi i) = 1 := fun i hi ↦
    (hconf.1 (eVVi i) ((hS_not_iff i).mp hi)).elim (fun h ↦ by rw [hfL] at h; simp at h)
      (fun h ↦ by rw [hfU] at h; simpa using h)
  have hsum_vvi : (∑ i : Fin xs.length, f (eVVi i)) =
      (β : ℝ) * ψ (vT xs.length) + ((xs.length - S.card : ℕ) : ℝ) := by
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length ↦ i ∈ S), f (eVVi i) =
        (β : ℝ) * ψ (vT xs.length) := by
      rw [show Finset.univ.filter (fun i : Fin xs.length ↦ i ∈ S) = S by ext; simp,
        Finset.sum_congr rfl fun i hi ↦ hf_vvi_in i hi, ← Finset.sum_mul,
        show (∑ i ∈ S, (xs[i] : ℝ)) = (β : ℝ) by exact_mod_cast hS_sum]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length ↦ i ∉ S), f (eVVi i) =
        ((xs.length - S.card : ℕ) : ℝ) := by
      rw [show Finset.univ.filter (fun i : Fin xs.length ↦ i ∉ S) = Finset.univ \ S by ext; simp,
        Finset.sum_congr rfl fun i hi ↦ hf_vvi_out i (Finset.mem_sdiff.mp hi).2]
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    linarith [Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin xs.length))
      (fun i ↦ i ∈ S) (fun i ↦ f (eVVi i))]
  have hbal_v_val : -(G.incidenceMatrix *ᵥ f) (vV xs.length) =
      1 + ((xs.length - S.card : ℕ) : ℝ) + 3 * (β : ℝ) := by
    rw [neg_incidence_vV hsrc hdst, hf_vw, hsum_vvi, hf_sv]; ring
  have hbal_v_le : -(G.incidenceMatrix *ᵥ f) (vV xs.length) ≤ (β : ℝ) := by
    have hup := (hp_feas (vV xs.length)).2
    rw [hpU] at hup; simp only [vV_val, withTopToEReal_coe, EReal.coe_le_coe_iff] at hup
    exact hup
  have hβ_real : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hcard_nn : (0 : ℝ) ≤ ((xs.length - S.card : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Concrete instantiation of the literal paper bound discrepancy on
`yesWitnessSubsetSumPair = ([2, 3, 5], 5)`. -/
theorem mkLiteralPaperHardnessNetwork_yesWitness_not_mem :
    mkLiteralPaperHardnessNetwork yesWitnessSubsetSumPair.1 yesWitnessSubsetSumPair.2
      (fun _ ha ↦ by simp [yesWitnessSubsetSumPair] at ha; omega) (by decide) ∉
      degenerateAlphaTreeLanguage :=
  literalPaperHardnessNetwork_not_mem_degenerateAlphaTreeLanguage _ _ _ _

end LiteralPaperErratum

/-! ### 2. Repaired Reduction Correctness and Concrete Witnesses -/

section RepairedGadget

private lemma mkSubsetSumRatNetwork_sound (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β)
    (hmem : mkSubsetSumRatNetwork xs β hxs hβ ∈ degenerateAlphaTreeLanguage) :
    (xs, β) ∈ posSubsetSumPairLanguage := by
  rw [mem_degenerateAlphaTreeLanguage_iff] at hmem
  rcases hmem with ⟨F₀, f₀, hf₀, hF₀, hconf₀, hnot₀⟩
  let G : Network (Fin (xs.length + 4)) (Fin (2 * xs.length + 4)) :=
    (mkSubsetSumRatNetwork xs β hxs hβ).toNetwork
  let F : AlphaForest (Fin (xs.length + 4)) (Fin (2 * xs.length + 4)) := F₀
  let f : Fin (2 * xs.length + 4) → ℝ := f₀
  have hf : f ∈ G.diffFlowPolytope := hf₀
  have hF : IsAlphaTree G F := hF₀
  have hconf : ConformsWith G F f := hconf₀
  have hnot : f ∉ Set.extremePoints ℝ G.diffFlowPolytope := hnot₀
  have hfL := mkSubsetSumRatNetwork_toNetwork_fLower xs β hxs hβ
  have hpL := mkSubsetSumRatNetwork_toNetwork_pLower xs β hxs hβ
  have hfU : ∀ e, G.fUpper e = ⊤ := fun _ ↦ rfl
  have hpU : ∀ v, G.pUpper v = ⊤ := fun _ ↦ rfl
  have hE_sub : ∀ e ∈ F.edgeSet, e = eVW xs.length ∨ ∃ i : Fin xs.length, e = eVVi i :=
    fun e he ↦ (hconf.1 e he).elim (fun hlo ↦ by
      rw [hfL] at hlo
      rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        first | exact Or.inl rfl | exact Or.inr ⟨i, rfl⟩ | simp at hlo)
      (fun hhi ↦ by rw [hfU] at hhi; simp at hhi)
  have hV_sub : ∀ v ∈ F.vertexSet, v ≠ vS xs.length ∧ v ≠ vT xs.length := fun v hv ↦ by
    rcases hconf.2 v hv with hlo | hhi
    · rw [hpL] at hlo; constructor <;> rintro rfl <;> simp at hlo
    · rw [hpU] at hhi; simp at hhi
  obtain ⟨hlen, S, hsum, _⟩ := gadget_perturbation_dichotomy xs β hxs hβ
    (rfl : G.src = gadgetSrc xs.length) (rfl : G.dst = gadgetDst xs.length) (fun _ ↦ rfl)
    hf hF hconf hnot hE_sub hV_sub
  exact mem_posSubsetSumPairLanguage_iff.mpr ⟨hlen, hxs, hβ, S, hsum⟩

private lemma mkSubsetSumRatNetwork_complete (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β)
    (S : Finset (Fin xs.length)) (hsum : ∑ i ∈ S, xs[i] = β) :
    mkSubsetSumRatNetwork xs β hxs hβ ∈ degenerateAlphaTreeLanguage := by
  rw [mem_degenerateAlphaTreeLanguage_iff]
  let G : Network (Fin (xs.length + 4)) (Fin (2 * xs.length + 4)) :=
    (mkSubsetSumRatNetwork xs β hxs hβ).toNetwork
  have hsrc : G.src = gadgetSrc xs.length := rfl
  have hdst : G.dst = gadgetDst xs.length := rfl
  have hb : ∀ e, G.b e = (gadgetB xs β e : ℝ) := fun _ ↦ rfl
  have hfL := mkSubsetSumRatNetwork_toNetwork_fLower xs β hxs hβ
  have hpL := mkSubsetSumRatNetwork_toNetwork_pLower xs β hxs hβ
  have hfU : ∀ e, G.fUpper e = ⊤ := fun _ ↦ rfl
  have hpU : ∀ v, G.pUpper v = ⊤ := fun _ ↦ rfl
  let ψ : Fin (xs.length + 4) → ℝ := fun u ↦
    match u.1 with
    | 0 | 1 => 0 | 2 => -1 | 3 => 1
    | k + 4 =>
      if h : k < xs.length then (if (⟨k, h⟩ : Fin xs.length) ∈ S then 1 / 2 else 0) else 0
  have hψ_vI : ∀ i : Fin xs.length, ψ (vI i) = if i ∈ S then 1 / 2 else 0 := fun i ↦ by
    simp [ψ, vI, i.isLt]
  let f : Fin (2 * xs.length + 4) → ℝ := G.elasticityMatrixᵀ *ᵥ ψ
  have hf_eq : ∀ e, f e = (gadgetB xs β e : ℝ) * (ψ (gadgetDst xs.length e) -
      ψ (gadgetSrc xs.length e)) := fun e ↦ by
    simp only [f, G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb]
  have hf_vw : f (eVW xs.length) = 0 := by rw [hf_eq]; simp [ψ, vW, vV]
  have hf_wt : f (eWT xs.length) = 1 := by rw [hf_eq]; simp [ψ, vT, vW]
  have hf_sv : f (eSV xs.length) = (β : ℝ) := by rw [hf_eq]; simp [ψ, vV, vS]
  have hf_sw : f (eSW xs.length) = 1 := by rw [hf_eq]; simp [ψ, vW, vS]
  have hf_vvi : ∀ i : Fin xs.length, f (eVVi i) = if i ∈ S then (xs[i] : ℝ) else 0 := fun i ↦ by
    rw [hf_eq, gadgetB_eVVi, gadgetDst_eVVi, gadgetSrc_eVVi, hψ_vI,
      show ψ (vV xs.length) = 0 by rfl]
    push_cast; split_ifs <;> ring
  have hf_vit : ∀ i : Fin xs.length,
      f (eViT i) = if i ∈ S then (xs[i] : ℝ) else 2 * (xs[i] : ℝ) := fun i ↦ by
    rw [hf_eq, gadgetB_eViT, gadgetDst_eViT, gadgetSrc_eViT, show ψ (vT xs.length) = 1 by rfl,
      hψ_vI]
    push_cast; split_ifs <;> ring
  have hf_nonneg : ∀ e, 0 ≤ f e := fun e ↦ by
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hf_vw]
    · rw [hf_wt]; norm_num
    · rw [hf_sv]; exact Nat.cast_nonneg β
    · rw [hf_sw]; norm_num
    · rw [hf_vvi i]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    · rw [hf_vit i]; split_ifs <;> positivity
  have hbal_vV : -(G.incidenceMatrix *ᵥ f) (vV xs.length) = 0 := by
    rw [neg_incidence_vV hsrc hdst, hf_vw, hf_sv]
    have hsum_eq : (∑ i : Fin xs.length, f (eVVi i)) = (β : ℝ) := by
      calc (∑ i : Fin xs.length, f (eVVi i))
          = ∑ i : Fin xs.length, if i ∈ S then (xs[i] : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ hf_vvi i
        _ = ∑ i ∈ S, (xs[i] : ℝ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (β : ℝ) := by exact_mod_cast hsum
    linarith only [hsum_eq]
  have hbal_vW : -(G.incidenceMatrix *ᵥ f) (vW xs.length) = 0 := by
    rw [neg_incidence_vW hsrc hdst, hf_wt, hf_vw, hf_sw]; ring
  have hbal_vI : ∀ i : Fin xs.length, -(G.incidenceMatrix *ᵥ f) (vI i) =
      if i ∈ S then 0 else 2 * (xs[i] : ℝ) := fun i ↦ by
    rw [neg_incidence_vI hsrc hdst, hf_vit i, hf_vvi i]; split_ifs <;> ring
  have hsmul_feas : ∀ c : ℝ, 0 ≤ c → c • f ∈ G.diffFlowPolytope := fun c hc ↦ by
    refine ⟨⟨c • ψ, by rw [Matrix.mulVec_smul]⟩,
      fun u ↦ ⟨?_, by rw [hpU]; simp⟩, fun e ↦ ⟨?_, by rw [hfU]; simp⟩⟩
    · have hmul : ∀ w : Fin (xs.length + 4), 0 ≤ -(G.incidenceMatrix *ᵥ f) w →
          (((0 : ℝ) : WithBot ℝ) : EReal) ≤
            ((-(c * (G.incidenceMatrix *ᵥ f) w) : ℝ) : EReal) :=
        fun w hw ↦ by simp only [withBotToEReal_coe, EReal.coe_le_coe_iff]; nlinarith
      rw [hpL, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      match hu : u.1 with
      | 0 => rw [show u = vV xs.length from Fin.ext hu]; exact hmul _ hbal_vV.ge
      | 1 => rw [show u = vW xs.length from Fin.ext hu]; exact hmul _ hbal_vW.ge
      | 2 | 3 => simp
      | k + 4 =>
        let i : Fin xs.length := ⟨k, by have := u.isLt; omega⟩
        rw [show u = vI i from Fin.ext hu]
        exact hmul _ (by rw [hbal_vI i]; split_ifs <;> positivity)
    · rw [hfL]
      have he_nn : 0 ≤ (c • f) e := mul_nonneg hc (hf_nonneg e)
      match he : e.1 with
      | 0 => simp only [withBotToEReal_coe, EReal.coe_le_coe_iff]; exact he_nn
      | 1 | 2 | 3 => simp
      | k + 4 =>
        by_cases hk : k % 2 = 0
        · simp only [hk, ↓reduceIte, withBotToEReal_coe, EReal.coe_le_coe_iff]; exact he_nn
        · simp [hk]
  have hf_mem : f ∈ G.diffFlowPolytope := by simpa using hsmul_feas 1 (by norm_num)
  let F : AlphaForest (Fin (xs.length + 4)) (Fin (2 * xs.length + 4)) :=
    ⟨insert (eVW xs.length) ((Finset.univ.filter (· ∉ S)).image eVVi),
     {vV xs.length, vW xs.length} ∪ (S.image vI)⟩
  have hconf : ConformsWith G F f := by
    refine ⟨fun e he ↦ ?_, fun u hu ↦ ?_⟩
    · left; rw [hfL]
      rcases Finset.mem_insert.mp he with rfl | heImg
      · simpa using hf_vw
      · rcases Finset.mem_image.mp heImg with ⟨i, hi, rfl⟩
        simp [hf_vvi i, (Finset.mem_filter.mp hi).2]
    · left; rw [hpL]
      rcases Finset.mem_union.mp hu with hvw | hS
      · rcases Finset.mem_insert.mp hvw with rfl | hw
        · simpa using hbal_vV
        · rw [Finset.mem_singleton.mp hw]; simpa using hbal_vW
      · rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩; simp [hbal_vI i, hi]
  let α : F.vertexSet → Fin (2 * xs.length + 4) := fun u ↦
    match hu : u.1.1 with
    | 0 => eSV xs.length | 1 => eWT xs.length
    | k + 4 => eViT ⟨k, by have := u.1.isLt; omega⟩ | _ => eVW xs.length
  have hα0 : ∀ h, α ⟨vV xs.length, h⟩ = eSV xs.length := fun _ ↦ rfl
  have hα1 : ∀ h, α ⟨vW xs.length, h⟩ = eWT xs.length := fun _ ↦ rfl
  have hαI : ∀ (i : Fin xs.length) h, α ⟨vI i, h⟩ = eViT i := fun _ _ ↦ rfl
  have hu_cases : ∀ u : F.vertexSet, (∃ h, u = ⟨vV xs.length, h⟩) ∨
      (∃ h, u = ⟨vW xs.length, h⟩) ∨ (∃ i : Fin xs.length, ∃ h, u = ⟨vI i, h⟩) :=
    fun ⟨u, hu⟩ ↦ by
    rcases Finset.mem_union.mp hu with hvw | hS
    · rcases Finset.mem_insert.mp hvw with rfl | hw
      · exact Or.inl ⟨hu, rfl⟩
      · rw [Finset.mem_singleton] at hw; subst hw; exact Or.inr (Or.inl ⟨hu, rfl⟩)
    · rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩; exact Or.inr (Or.inr ⟨i, hu, rfl⟩)
  have hα_inj : Function.Injective α := fun u₁ u₂ h ↦ by
    rcases hu_cases u₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i, _, rfl⟩ <;>
      rcases hu_cases u₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j, _, rfl⟩ <;>
      simp only [hα0, hα1, hαI, Fin.ext_iff, eSV_val, eWT_val, eViT_val] at h <;>
      first | rfl | (exfalso; omega) | (apply Subtype.ext; apply Fin.ext; simp; omega)
  have hnotF : ∀ e, (e = eSV xs.length ∨ e = eWT xs.length ∨ ∃ i, e = eViT i) → e ∉ F.edgeSet :=
    fun e he hmem ↦ by
    rcases Finset.mem_insert.mp hmem with hvw | hImg
    · rcases he with rfl | rfl | ⟨i, rfl⟩ <;> exact absurd (congrArg Fin.val hvw) (by simp)
    · rcases Finset.mem_image.mp hImg with ⟨j, _, rfl⟩
      rcases he with h | h | ⟨i, h⟩
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact absurd (congrArg Fin.val h) (by simp; omega)
  have hα_inc : ∀ u : F.vertexSet,
      α u ∉ F.edgeSet ∧ (G.src (α u) = u.1 ∨ G.dst (α u) = u.1) := fun u ↦ by
    rcases hu_cases u with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨i, _, rfl⟩
    · rw [hα0]; exact ⟨hnotF _ (Or.inl rfl), Or.inr (by simp [hdst])⟩
    · rw [hα1]; exact ⟨hnotF _ (Or.inr (Or.inl rfl)), Or.inl (by simp [hsrc])⟩
    · rw [hαI]; exact ⟨hnotF _ (Or.inr (Or.inr ⟨i, rfl⟩)), Or.inl (by simp [hsrc])⟩
  let S_edge := F.edgeSet ∪ Finset.univ.image α
  have hS_conn : (edgeInducedGraph G S_edge).Connected := by
    have hadj : ∀ e u v, e ∈ S_edge → gadgetSrc xs.length e = u → gadgetDst xs.length e = v →
        u ≠ v → (edgeInducedGraph G S_edge).Adj u v := fun e u v heS hs hd hne ↦
      (edgeInducedGraph_adj G S_edge _ _).mpr ⟨hne, e, heS, Or.inl ⟨hsrc ▸ hs, hdst ▸ hd⟩⟩
    have hvV_F : vV xs.length ∈ F.vertexSet := by simp [F]
    have hvW_F : vW xs.length ∈ F.vertexSet := by simp [F]
    have h01 := hadj (eVW xs.length) (vV xs.length) (vW xs.length)
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) (gadgetSrc_eVW _) (gadgetDst_eVW _)
      (by simp [Fin.ext_iff])
    have h20 := hadj (eSV xs.length) (vS xs.length) (vV xs.length)
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨vV xs.length, hvV_F⟩, Finset.mem_univ _, hα0 hvV_F⟩))
      (gadgetSrc_eSV _) (gadgetDst_eSV _) (by simp [Fin.ext_iff])
    have h13 := hadj (eWT xs.length) (vW xs.length) (vT xs.length)
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨vW xs.length, hvW_F⟩, Finset.mem_univ _, hα1 hvW_F⟩))
      (gadgetSrc_eWT _) (gadgetDst_eWT _) (by simp [Fin.ext_iff])
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨vV xs.length, fun u ↦ ?_⟩
    match hu : u.1 with
    | 0 => rw [show u = vV xs.length from Fin.ext hu]
    | 1 => rw [show u = vW xs.length from Fin.ext hu]; exact h01.reachable
    | 2 => rw [show u = vS xs.length from Fin.ext hu]; exact h20.symm.reachable
    | 3 => rw [show u = vT xs.length from Fin.ext hu]; exact h01.reachable.trans h13.reachable
    | k + 4 =>
      let i : Fin xs.length := ⟨k, by have := u.isLt; omega⟩
      rw [show u = vI i from Fin.ext hu]
      by_cases hi : i ∈ S
      · have hvI_F : vI i ∈ F.vertexSet :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
        have h_vit := hadj (eViT i) (vI i) (vT xs.length) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨vI i, hvI_F⟩, Finset.mem_univ _, hαI i hvI_F⟩))
          (gadgetSrc_eViT i) (gadgetDst_eViT i) (by simp [Fin.ext_iff])
        exact (h01.reachable.trans h13.reachable).trans h_vit.symm.reachable
      · exact (hadj (eVVi i) (vV xs.length) (vI i) (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hi]))))
          (gadgetSrc_eVVi i) (gadgetDst_eVVi i) (by simp [Fin.ext_iff])).reachable
  have hF_sz : F.size = Fintype.card (Fin (xs.length + 4)) - 1 := by
    have hnot_vw : eVW xs.length ∉ (Finset.univ.filter (· ∉ S)).image eVVi := by
      rintro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact absurd (congrArg Fin.val hi) (by simp)
    have hdisj : Disjoint ({vV xs.length, vW xs.length} : Finset _) (S.image vI) :=
      Finset.disjoint_left.mpr fun u hu hS ↦ by
        rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
        rcases Finset.mem_insert.mp hu with h | h <;>
          [exact absurd (congrArg Fin.val h) (by simp);
           exact absurd (congrArg Fin.val (Finset.mem_singleton.mp h)) (by simp)]
    have hcE : F.edgeSet.card = 1 + (xs.length - S.card) := by
      simp only [F]; rw [Finset.card_insert_of_notMem hnot_vw,
        Finset.card_image_of_injective _ (eVVi_injective xs.length),
        show (Finset.univ.filter (· ∉ S)) = Finset.univ \ S from by ext; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    have hcV : F.vertexSet.card = 2 + S.card := by
      simp only [F]; rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_pair (by simp [Fin.ext_iff]),
        Finset.card_image_of_injective _ (vI_injective _)]
    have hSle : S.card ≤ xs.length := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    rw [AlphaForest.size_def, hcE, hcV, Fintype.card_fin]; omega
  have hS_acyc : (edgeInducedGraph G S_edge).IsAcyclic := by
    have hcard : Nat.card (edgeInducedGraph G S_edge).edgeSet + 1 =
        Nat.card (Fin (xs.length + 4)) := by
      change (edgeInducedGraph G S_edge).edgeSet.ncard + 1 = Nat.card (Fin (xs.length + 4))
      rw [ncard_edgeSet_edgeInducedGraph, card_union_image_eq_size hα_inj (fun w ↦ (hα_inc w).1),
        hF_sz, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hS_conn, hcard⟩).isAcyclic
  have hf_not_ext : f ∉ Set.extremePoints ℝ G.diffFlowPolytope := by
    rw [not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation G hf_mem]
    refine ⟨(1 / 2 : ℝ) • f, fun h0 ↦ by
        have := congrFun h0 (eWT xs.length)
        rw [Pi.smul_apply, smul_eq_mul, hf_wt] at this; norm_num at this,
      ⟨(1 / 2 : ℝ) • ψ, fun e ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hf_eq, hsrc, hdst, hb]; ring⟩,
      by rw [show f + (1 / 2 : ℝ) • f = (3 / 2 : ℝ) • f by ext e; simp; ring]
         exact hsmul_feas (3 / 2) (by norm_num),
      by rw [show f - (1 / 2 : ℝ) • f = (1 / 2 : ℝ) • f by ext e; simp; ring]
         exact hsmul_feas (1 / 2) (by norm_num)⟩
  exact ⟨F, f, hf_mem, (isAlphaTree_iff_size_eq G F).mpr ⟨⟨α, hα_inj, hα_inc, hS_acyc⟩, hF_sz⟩,
    hconf, hf_not_ext⟩

/-- Exact many-one reduction equivalence between `degenerateAlphaTreeLanguage` and
`posSubsetSumPairLanguage`. -/
theorem subsetSumToRatNetwork_mem_iff (I : SubsetSumPairInstance) :
    subsetSumToRatNetwork I ∈ degenerateAlphaTreeLanguage ↔ I ∈ posSubsetSumPairLanguage := by
  by_cases h : 1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2
  · rw [subsetSumToRatNetwork_of_pos h]
    refine ⟨fun hm ↦ mkSubsetSumRatNetwork_sound I.1 I.2 h.2.1 h.2.2 hm, fun hm ↦ ?_⟩
    rw [mem_posSubsetSumPairLanguage_iff, mem_subsetSumPairLanguage_iff] at hm
    rcases hm.2.2.2 with ⟨S, hsum⟩
    exact mkSubsetSumRatNetwork_complete I.1 I.2 h.2.1 h.2.2 S hsum
  · rw [subsetSumToRatNetwork_of_not_pos h, mem_posSubsetSumPairLanguage_iff]
    exact ⟨fun hm ↦ absurd hm unitK2RatNetwork_not_mem_degenerateAlphaTreeLanguage,
      fun hm ↦ absurd ⟨hm.1, hm.2.1, hm.2.2.1⟩ h⟩

/-- Concrete positive witness: `subsetSumToRatNetwork yesWitnessSubsetSumPair` belongs to
`degenerateAlphaTreeLanguage`. -/
theorem subsetSumToRatNetwork_yesWitness_mem :
    subsetSumToRatNetwork yesWitnessSubsetSumPair ∈ degenerateAlphaTreeLanguage :=
  (subsetSumToRatNetwork_mem_iff yesWitnessSubsetSumPair).mpr
    yesWitnessSubsetSumPair_mem_posSubsetSumPairLanguage

/-- Concrete negative witness: `subsetSumToRatNetwork noWitnessSubsetSumPair` does not belong to
`degenerateAlphaTreeLanguage`. -/
theorem subsetSumToRatNetwork_noWitness_not_mem :
    subsetSumToRatNetwork noWitnessSubsetSumPair ∉ degenerateAlphaTreeLanguage := fun h ↦
  noWitnessSubsetSumPair_not_mem_posSubsetSumPairLanguage
    ((subsetSumToRatNetwork_mem_iff noWitnessSubsetSumPair).mp h)

end RepairedGadget

end Papers.arxiv_2308_07396

end
