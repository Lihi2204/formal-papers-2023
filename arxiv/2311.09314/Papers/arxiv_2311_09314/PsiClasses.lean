module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.ColoredFan
public import Papers.arxiv_2311_09314.ColoredChow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Psi-Classes on the Stellahedral Fan and Geometric Proofs of Special Cases

Formalizes Section 6 of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and Rational Curves
with Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`).

## Geometric scope

Following Remark 6.1 (`rem:M(T)geometric`), the Hassett moduli space `M̄^1_S` is the smooth
projective toric variety of the stellahedral fan `Σ_st(S)`, and by `eq:LrnSigmapi` the Chow ring
of `L̄^r_n` is identified with `A^*(Σ^r_n)` (`A^*(Σ^π)` for general colorings `π : E → ι` with
fiber sizes `≥ 2`). We realize `Σ_st(α)` directly as a `SimplicialFan`, construct the forgetful
pullbacks `f^* : A^*(Σ_st(S \ {a})) →ₐ[ℝ] A^*(Σ_st(S))` and
`F_S^* : A^*(Σ_st(S)) →ₐ[ℝ] A^*(Σ^π)` via `SimplicialFan.liftChowHom`, characterize `ψ_y` uniquely
from `ψ_y(∅) = 0` and the comparison formula `eq:psiycomparison`, and prove Lemma 6.2, Remark 6.3,
Lemma 6.4, Proposition 6.5 (with Remark 6.6), Lemma 6.8, and Proposition 6.9 directly in `A^*(Σ^π)`
and `A^*(Σ_st(S))`.

## Main declarations

- `StellaRay`, `IsStellaCone`, `stellaFanLinMap`, `stellaFan`, `stellaDivisor`,
  `stellaCoordDivisor`, `stellaCoordDivisor_eq_sum`, `psiY`, `psiY_mul_stellaDivisor_singleton`,
  `stellaFanIso`, `stellaForgetPull`, `stellaForgetPull_psiY`, `stellaForgetPullErase`,
  `psiY_eq_of_comparison` (`eq:psiyBD`, `eq:psiycomparison`, `eq:DTcomparison`).
- `hClass_singleton_eq_of_color_eq`, `hClass_singleton_mul_rayClass_eq_zero` (`lem:xTtimeshS`).
- `psiPullback`, `psiPullback_comp_stellaForgetPullErase`, `psiPullback_psiY`
  (`lem:hS-pullback-psi`), `psiPullback_zero_of_forget_invariant`,
  `psiPullback_neg_stellaCoordDivisor` (Remark 6.3).
- `forgetColorPull`, `forgetColorPull_hClass`, `hClass_singleton_mul_forgetColorPull_rayClass`,
  `coloredDeg_hSingleton_mul_forgetColorPull`, `coloredDeg_hSingleton_mul_prod_hClass`
  (`eq:induction`).
- `coloredDeg_prod_hClass_of_strictlyNestedColors`, `coloredDeg_prod_hClass_of_strictMono`
  (`prop:strict`, Remark 6.6).
- `hClass_sq` (`lem:hSsquared`), `coloredDeg_prod_hClass_of_monotone` (`prop:nonstrictlynested`).
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

/-! ### 1. The Stellahedral Fan `Σ_st(α)` and `ψ_y` -/

section StellahedralFan

/-- The ray set of the stellahedral fan `Σ_st(α)`: `Sum.inl a` is the negative coordinate ray
`-e_a` (divisor `E_a`), and `Sum.inr T` is the positive subset ray `u_T = ∑_{a ∈ T} e_a`
(boundary divisor `D^1_T`). -/
abbrev StellaRay (α : Type) := Sum α {T : Finset α // T.Nonempty}

/-- A finite set `σ` of stellahedral rays forms a cone of `Σ_st(α)` iff its positive subset rays
form a chain under inclusion and every negative coordinate ray `Sum.inl a ∈ σ` satisfies
`a ∉ T` for every `Sum.inr T ∈ σ`. -/
def IsStellaCone (α : Type) (σ : Finset (StellaRay α)) : Prop :=
  (∀ T₁ T₂ : {T : Finset α // T.Nonempty},
    Sum.inr T₁ ∈ σ → Sum.inr T₂ ∈ σ → T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1) ∧
  (∀ (a : α) (T : {T : Finset α // T.Nonempty}),
    Sum.inl a ∈ σ → Sum.inr T ∈ σ → a ∉ T.1)

/-- Decidability of `IsStellaCone α`. -/
noncomputable instance instDecidablePredIsStellaCone {α : Type} :
    DecidablePred (IsStellaCone α) := by
  classical
  exact inferInstance

section StellaCombinatorics

@[simp] theorem isStellaCone_empty {α : Type} : IsStellaCone α ∅ :=
  ⟨fun _ _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩

@[simp] theorem isStellaCone_singleton {α : Type} (v : StellaRay α) : IsStellaCone α {v} := by
  refine ⟨fun T₁ T₂ h₁ h₂ ↦ ?_, fun a T ha hT ↦ ?_⟩
  · have hEq : T₁ = T₂ := Sum.inr.inj ((Finset.mem_singleton.mp h₁).trans
      (Finset.mem_singleton.mp h₂).symm)
    exact Or.inl hEq.le
  · exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hT).symm)
      Sum.inl_ne_inr

theorem IsStellaCone.subset {α : Type} {σ τ : Finset (StellaRay α)} (hσ : IsStellaCone α σ)
    (hτσ : τ ⊆ σ) : IsStellaCone α τ :=
  ⟨fun T₁ T₂ h₁ h₂ ↦ hσ.1 T₁ T₂ (hτσ h₁) (hτσ h₂),
   fun a T ha hT ↦ hσ.2 a T (hτσ ha) (hτσ hT)⟩

private def stellaNegRays {α : Type} [Fintype α] [DecidableEq α] (σ : Finset (StellaRay α)) :
    Finset α :=
  Finset.univ.filter (fun a : α ↦ Sum.inl a ∈ σ)

private def stellaPosRays {α : Type} [Fintype α] [DecidableEq α] (σ : Finset (StellaRay α)) :
    Finset {T : Finset α // T.Nonempty} :=
  Finset.univ.filter (fun T : {T : Finset α // T.Nonempty} ↦ Sum.inr T ∈ σ)

private lemma card_stellaRay_eq {α : Type} [Fintype α] [DecidableEq α] (σ : Finset (StellaRay α)) :
    σ.card = (stellaNegRays σ).card + (stellaPosRays σ).card := by
  have hEq : σ = (stellaNegRays σ).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (stellaPosRays σ).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v; cases v with
    | inl a => simp [stellaNegRays]
    | inr T => simp [stellaPosRays]
  have hdisj : Disjoint ((stellaNegRays σ).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((stellaPosRays σ).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨T, _, hEq'⟩ := Finset.mem_map.mp h2
    exact Sum.inr_ne_inl hEq'
  conv_lhs => rw [hEq]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma stellaPosRays_injOn_card {α : Type} [Fintype α] [DecidableEq α]
    {σ : Finset (StellaRay α)} (hσ : IsStellaCone α σ) :
    Set.InjOn (fun T : {T : Finset α // T.Nonempty} ↦ T.1.card) (stellaPosRays σ : Set _) := by
  intro T₁ h₁ T₂ h₂ hc
  have hm₁ : Sum.inr T₁ ∈ σ := (Finset.mem_filter.mp h₁).2
  have hm₂ : Sum.inr T₂ ∈ σ := (Finset.mem_filter.mp h₂).2
  exact Subtype.ext ((hσ.1 T₁ T₂ hm₁ hm₂).elim
    (fun h ↦ Finset.eq_of_subset_of_card_le h hc.ge)
    (fun h ↦ (Finset.eq_of_subset_of_card_le h hc.le).symm))

private lemma stellaPosRays_subset_compl {α : Type} [Fintype α] [DecidableEq α]
    {σ : Finset (StellaRay α)} (hσ : IsStellaCone α σ)
    {T : {T : Finset α // T.Nonempty}} (hT : T ∈ stellaPosRays σ) :
    T.1 ⊆ Finset.univ \ stellaNegRays σ := by
  intro a ha
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun hneg ↦ ?_⟩
  exact hσ.2 a T (Finset.mem_filter.mp hneg).2 (Finset.mem_filter.mp hT).2 ha

private lemma stellaPosRays_card_le {α : Type} [Fintype α] [DecidableEq α]
    {σ : Finset (StellaRay α)} (hσ : IsStellaCone α σ) :
    (stellaPosRays σ).card ≤ (Finset.univ \ stellaNegRays σ).card := by
  have hsub : (stellaPosRays σ).image (fun T : {T : Finset α // T.Nonempty} ↦ T.1.card) ⊆
      Finset.Icc 1 (Finset.univ \ stellaNegRays σ).card := fun k hk ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr T.2,
      Finset.card_le_card (stellaPosRays_subset_compl hσ hT)⟩
  calc (stellaPosRays σ).card
      = ((stellaPosRays σ).image (fun T : {T : Finset α // T.Nonempty} ↦ T.1.card)).card :=
        (Finset.card_image_of_injOn (stellaPosRays_injOn_card hσ)).symm
    _ ≤ (Finset.Icc 1 (Finset.univ \ stellaNegRays σ).card).card := Finset.card_le_card hsub
    _ = (Finset.univ \ stellaNegRays σ).card := by simp

theorem IsStellaCone.card_le {α : Type} [Fintype α] {σ : Finset (StellaRay α)}
    (hσ : IsStellaCone α σ) : σ.card ≤ Fintype.card α := by
  classical
  rw [card_stellaRay_eq]
  have h1 := stellaPosRays_card_le hσ
  have h2 : (Finset.univ \ stellaNegRays σ).card = Fintype.card α - (stellaNegRays σ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have h3 : (stellaNegRays σ).card ≤ Fintype.card α := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ (stellaNegRays σ))
  omega

private lemma exists_max_stellaChain {α : Type} {C : Finset {T : Finset α // T.Nonempty}}
    (hC : ∀ T₁ ∈ C, ∀ T₂ ∈ C, T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1) (hne : C.Nonempty) :
    ∃ M ∈ C, ∀ T ∈ C, T.1 ⊆ M.1 := by
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image C (fun T ↦ T.1.card) hne
  exact ⟨M, hM, fun T hT ↦ (hC T hT M hM).elim id fun hMT ↦
    (Finset.eq_of_subset_of_card_le hMT (hmax T hT)).symm.subset⟩

private lemma exists_min_stellaChain {α : Type} {C : Finset {T : Finset α // T.Nonempty}}
    (hC : ∀ T₁ ∈ C, ∀ T₂ ∈ C, T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1) (hne : C.Nonempty) :
    ∃ m ∈ C, ∀ T ∈ C, m.1 ⊆ T.1 := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image C (fun T ↦ T.1.card) hne
  exact ⟨m, hm, fun T hT ↦ (hC m hm T hT).elim id fun hTm ↦
    (Finset.eq_of_subset_of_card_le hTm (hmin T hT)).symm.subset⟩

private lemma exists_insert_stellaCone_of_card_lt {α : Type} [Fintype α] [DecidableEq α]
    {σ : Finset (StellaRay α)} (hσ : IsStellaCone α σ) (hlt : σ.card < Fintype.card α) :
    ∃ v : StellaRay α, v ∉ σ ∧ IsStellaCone α (insert v σ) := by
  let U : Finset α := Finset.univ \ stellaNegRays σ
  let C := stellaPosRays σ
  have hCch : ∀ T₁ ∈ C, ∀ T₂ ∈ C, T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1 := fun T₁ h₁ T₂ h₂ ↦
    hσ.1 T₁ T₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hC_lt : C.card < U.card := by
    have h1 := card_stellaRay_eq σ
    have h2 : U.card = Fintype.card α - (stellaNegRays σ).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h3 : (stellaNegRays σ).card ≤ Fintype.card α := by
      simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ (stellaNegRays σ))
    change (stellaPosRays σ).card < U.card
    omega
  have hsub : C.image (fun T : {T : Finset α // T.Nonempty} ↦ T.1.card) ⊆ Finset.Icc 1 U.card :=
    fun k hk ↦ by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr T.2,
        Finset.card_le_card (stellaPosRays_subset_compl hσ hT)⟩
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc,
      Finset.card_image_of_injOn (stellaPosRays_injOn_card hσ)]
    change 0 < U.card + 1 - 1 - C.card
    omega)
  obtain ⟨hk_icc, hk_not⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨hk1, hku⟩ := Finset.mem_Icc.mp hk_icc
  let lo := C.filter (fun T ↦ T.1.card < k)
  let hi := C.filter (fun T ↦ k < T.1.card)
  obtain ⟨A, hA_sub_U, hA_card, hA_ge, hA_le_hi⟩ :
      ∃ A : Finset α, A ⊆ U ∧ A.card < k ∧ (∀ T ∈ lo, T.1 ⊆ A) ∧ ∀ B ∈ hi, A ⊆ B.1 := by
    by_cases hlo : lo.Nonempty
    · obtain ⟨A, hAm, hAmax⟩ := exists_max_stellaChain
        (fun T₁ h₁ T₂ h₂ ↦ hCch T₁ (Finset.mem_of_mem_filter _ h₁) T₂
          (Finset.mem_of_mem_filter _ h₂)) hlo
      refine ⟨A.1, stellaPosRays_subset_compl hσ (Finset.mem_filter.mp hAm).1,
        (Finset.mem_filter.mp hAm).2, hAmax, fun B hB ↦ ?_⟩
      have hAc := (Finset.mem_filter.mp hAm).2
      have hBc := (Finset.mem_filter.mp hB).2
      exact (hCch A (Finset.mem_filter.mp hAm).1 B (Finset.mem_filter.mp hB).1).elim id fun h2 ↦
        absurd (Finset.card_le_card h2) (by omega)
    · exact ⟨∅, Finset.empty_subset U, by simp; omega, fun T hT ↦ False.elim (hlo ⟨T, hT⟩),
        fun _ _ ↦ Finset.empty_subset _⟩
  obtain ⟨B, hB_sub_U, hAB, hBk, hB_le⟩ :
      ∃ B : Finset α, B ⊆ U ∧ A ⊆ B ∧ k ≤ B.card ∧ ∀ T ∈ hi, B ⊆ T.1 := by
    by_cases hhi : hi.Nonempty
    · obtain ⟨B, hBm, hBmin⟩ := exists_min_stellaChain
        (fun T₁ h₁ T₂ h₂ ↦ hCch T₁ (Finset.mem_of_mem_filter _ h₁) T₂
          (Finset.mem_of_mem_filter _ h₂)) hhi
      exact ⟨B.1, stellaPosRays_subset_compl hσ (Finset.mem_filter.mp hBm).1, hA_le_hi B hBm,
        by have := (Finset.mem_filter.mp hBm).2; omega, hBmin⟩
    · exact ⟨U, Finset.Subset.rfl, hA_sub_U, hku, fun T hT ↦ False.elim (hhi ⟨T, hT⟩)⟩
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_sdiff_of_subset hAB]; omega : k - A.card ≤ (B \ A).card)
  have hAD_sub : A ∪ D ⊆ B := Finset.union_subset hAB (hD_sub.trans Finset.sdiff_subset)
  have hAD_card : (A ∪ D).card = k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hD_sub), hD_card]; omega
  let R : {T : Finset α // T.Nonempty} := ⟨A ∪ D, Finset.card_pos.mp (hAD_card.symm ▸ hk1)⟩
  have hR_not : Sum.inr R ∉ σ := fun hR ↦
    hk_not (Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, hAD_card⟩)
  refine ⟨Sum.inr R, hR_not, ?_, ?_⟩
  · intro T₁ T₂ h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
    · exact Or.inl (Sum.inr.inj (h1.trans h2.symm)).le
    · have hT₂ : T₂ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rw [Sum.inr.inj h1]
      rcases lt_or_gt_of_ne (fun h ↦ hk_not (Finset.mem_image.mpr ⟨T₂, hT₂, h⟩)) with hlt' | hgt'
      · exact Or.inr ((hA_ge T₂ (Finset.mem_filter.mpr ⟨hT₂, hlt'⟩)).trans Finset.subset_union_left)
      · exact Or.inl (hAD_sub.trans (hB_le T₂ (Finset.mem_filter.mpr ⟨hT₂, hgt'⟩)))
    · have hT₁ : T₁ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [Sum.inr.inj h2]
      rcases lt_or_gt_of_ne (fun h ↦ hk_not (Finset.mem_image.mpr ⟨T₁, hT₁, h⟩)) with hlt' | hgt'
      · exact Or.inl ((hA_ge T₁ (Finset.mem_filter.mpr ⟨hT₁, hlt'⟩)).trans Finset.subset_union_left)
      · exact Or.inr (hAD_sub.trans (hB_le T₁ (Finset.mem_filter.mpr ⟨hT₁, hgt'⟩)))
    · exact hσ.1 T₁ T₂ h1 h2
  · intro a T ha hT
    have ha' : Sum.inl a ∈ σ := (Finset.mem_insert.mp ha).resolve_left Sum.inl_ne_inr
    rcases Finset.mem_insert.mp hT with hTR | hTσ
    · rw [Sum.inr.inj hTR]
      intro haR
      exact (Finset.mem_sdiff.mp (hB_sub_U (hAD_sub haR))).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'⟩)
    · exact hσ.2 a T ha' hTσ

private lemma exists_max_stellaCone {α : Type} [Fintype α] {σ : Finset (StellaRay α)}
    (hσ : IsStellaCone α σ) :
    ∃ τ : Finset (StellaRay α), IsStellaCone α τ ∧ σ ⊆ τ ∧ τ.card = Fintype.card α := by
  classical
  suffices h : ∀ d σ, IsStellaCone α σ → Fintype.card α - σ.card = d →
      ∃ τ, IsStellaCone α τ ∧ σ ⊆ τ ∧ τ.card = Fintype.card α from
    h (Fintype.card α - σ.card) σ hσ rfl
  intro d; induction d with
  | zero => intro σ hσ hd; exact ⟨σ, hσ, Finset.Subset.rfl, by have := hσ.card_le; omega⟩
  | succ d ih =>
    intro σ hσ hd
    obtain ⟨v, hv, hins⟩ := exists_insert_stellaCone_of_card_lt hσ (by omega)
    obtain ⟨τ, hτ, hsub, hc⟩ := ih (insert v σ) hins
      (by rw [Finset.card_insert_of_notMem hv]; omega)
    exact ⟨τ, hτ, (Finset.subset_insert v σ).trans hsub, hc⟩

private lemma exists_dual_weight_stellaChain {α : Type} :
    ∀ (m : ℕ) (I : Finset α) (C : Finset {T : Finset α // T.Nonempty}),
      C.card = m →
      (∀ T₁ ∈ C, ∀ T₂ ∈ C, T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1) →
      (∀ a ∈ I, ∀ T ∈ C, a ∉ T.1) →
      ∀ (v : α → ℝ) (g : {T : Finset α // T.Nonempty} → ℝ),
        ∃ w : α → ℝ, (∀ a ∈ I, w a = v a) ∧ (∀ T ∈ C, ∑ a ∈ T.1, w a = g T) := by
  classical
  intro m; induction m with
  | zero =>
    intro I C hC _ _ v _
    exact ⟨v, fun _ _ ↦ rfl,
      fun T hT ↦ absurd hT (Finset.card_eq_zero.mp hC ▸ Finset.notMem_empty T)⟩
  | succ m ih =>
    intro I C hC hch hdisj v g
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨M, hMC, hMmax⟩ := exists_max_stellaChain hch hne
    let C' := C.erase M
    have hC'_card : C'.card = m := by rw [Finset.card_erase_of_mem hMC, hC]; omega
    obtain ⟨w', hw'I, hw'C⟩ := ih I C' hC'_card
      (fun T₁ h₁ T₂ h₂ ↦ hch T₁ (Finset.mem_of_mem_erase h₁) T₂ (Finset.mem_of_mem_erase h₂))
      (fun a ha T hT ↦ hdisj a ha T (Finset.mem_of_mem_erase hT)) v g
    obtain ⟨a₀, ha₀M, ha₀_not⟩ : ∃ a₀ ∈ M.1, ∀ T ∈ C', a₀ ∉ T.1 := by
      by_cases hC'ne : C'.Nonempty
      · obtain ⟨P, hPC', hPmax⟩ := exists_max_stellaChain
          (fun T₁ h₁ T₂ h₂ ↦ hch T₁ (Finset.mem_of_mem_erase h₁) T₂
            (Finset.mem_of_mem_erase h₂)) hC'ne
        have hPM_ss : P.1 ⊂ M.1 := lt_of_le_of_ne (hMmax P (Finset.mem_of_mem_erase hPC'))
          fun hEq ↦ (Finset.mem_erase.mp hPC').1 (Subtype.ext hEq)
        obtain ⟨a₀, ha₀M, ha₀P⟩ := Finset.exists_of_ssubset hPM_ss
        exact ⟨a₀, ha₀M, fun T hT ha₀T ↦ ha₀P (hPmax T hT ha₀T)⟩
      · obtain ⟨a₀, ha₀M⟩ := M.2
        exact ⟨a₀, ha₀M, fun T hT _ ↦ hC'ne ⟨T, hT⟩⟩
    let δ : ℝ := g M - ∑ a ∈ M.1, w' a
    refine ⟨Function.update w' a₀ (w' a₀ + δ), fun a haI ↦ ?_, fun T hT ↦ ?_⟩
    · have hne' : a ≠ a₀ := fun h ↦ hdisj a haI M hMC (h ▸ ha₀M)
      rw [Function.update_of_ne hne', hw'I a haI]
    · by_cases hTM : T = M
      · rw [hTM, ← Finset.add_sum_erase _ _ ha₀M, Function.update_self]
        have hrest : ∑ x ∈ M.1.erase a₀, Function.update w' a₀ (w' a₀ + δ) x =
            ∑ x ∈ M.1.erase a₀, w' x :=
          Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
        rw [hrest]
        have hsumM := Finset.add_sum_erase M.1 w' ha₀M
        dsimp only [δ]; linarith
      · have hTC' : T ∈ C' := Finset.mem_erase.mpr ⟨hTM, hT⟩
        have hcongr : ∑ a ∈ T.1, Function.update w' a₀ (w' a₀ + δ) a = ∑ a ∈ T.1, w' a :=
          Finset.sum_congr rfl fun a ha ↦
            Function.update_of_ne (fun (h : a = a₀) ↦ ha₀_not T hTC' (h ▸ ha)) _ _
        rw [hcongr, hw'C T hTC']

/-- The linear evaluation map `(α → ℝ) →ₗ[ℝ] (StellaRay α → ℝ)` sending `w` to `-w a` on negative
coordinate rays `Sum.inl a` and `∑_{a ∈ T} w a` on positive subset rays `Sum.inr T`. -/
def stellaFanLinMap (α : Type) : (α → ℝ) →ₗ[ℝ] (StellaRay α → ℝ) where
  toFun w := Sum.elim (fun a ↦ -w a) (fun T ↦ ∑ a ∈ T.1, w a)
  map_add' u v := by
    ext x; cases x with
    | inl a => simp only [Sum.elim_inl, Pi.add_apply]; ring
    | inr T => simp [Finset.sum_add_distrib]
  map_smul' r u := by
    ext x; cases x with
    | inl a => simp
    | inr T => simp [Finset.mul_sum]

@[simp] theorem stellaFanLinMap_inl {α : Type} (w : α → ℝ) (a : α) :
    stellaFanLinMap α w (Sum.inl a) = -w a := rfl

@[simp] theorem stellaFanLinMap_inr {α : Type} (w : α → ℝ) (T : {T : Finset α // T.Nonempty}) :
    stellaFanLinMap α w (Sum.inr T) = ∑ a ∈ T.1, w a := rfl

/-- The stellahedral simplicial fan `Σ_st(α)` on `StellaRay α`, whose smooth projective toric
variety is the Hassett moduli space `M̄^1_α` (Remark 6.1). -/
noncomputable def stellaFan (α : Type) [Fintype α] [DecidableEq α] :
    SimplicialFan (StellaRay α) where
  dim := Fintype.card α
  cones := Finset.univ.filter (IsStellaCone α)
  empty_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isStellaCone_empty⟩
  singleton_mem v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isStellaCone_singleton v⟩
  down_closed hσ hτσ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.subset hτσ⟩
  card_le_dim hσ := (Finset.mem_filter.mp hσ).2.card_le
  pure hσ := by
    obtain ⟨τ, hτ, hsub, hc⟩ := exists_max_stellaCone (Finset.mem_filter.mp hσ).2
    exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, hsub, hc⟩
  linForms := LinearMap.range (stellaFanLinMap α)
  simplicial {σ} hσ c := by
    have hst : IsStellaCone α σ := (Finset.mem_filter.mp hσ).2
    obtain ⟨w, hwI, hwC⟩ := exists_dual_weight_stellaChain (stellaPosRays σ).card
      (stellaNegRays σ) (stellaPosRays σ) rfl
      (fun T₁ h₁ T₂ h₂ ↦ hst.1 T₁ T₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
      (fun a ha T hT ↦ hst.2 a T (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hT).2)
      (fun a ↦ -c (Sum.inl a)) (fun T ↦ c (Sum.inr T))
    refine ⟨stellaFanLinMap α w, ⟨w, rfl⟩, fun v hv ↦ ?_⟩
    cases v with
    | inl a =>
      have ha : a ∈ stellaNegRays σ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv⟩
      simp [hwI a ha]
    | inr T =>
      have hT : T ∈ stellaPosRays σ := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hv⟩
      exact hwC T hT

section StellaFanDef

variable {α : Type} [Fintype α] [DecidableEq α]

@[simp] theorem stellaFan_dim : (stellaFan α).dim = Fintype.card α := rfl

@[simp] theorem mem_stellaFan_cones_iff {σ : Finset (StellaRay α)} :
    σ ∈ (stellaFan α).cones ↔ IsStellaCone α σ := by simp [stellaFan]

theorem mem_stellaFan_linForms_iff {f : StellaRay α → ℝ} :
    f ∈ (stellaFan α).linForms ↔ ∃ w : α → ℝ, stellaFanLinMap α w = f := Iff.rfl

/-- The boundary divisor class `D^1_T ∈ A^1(Σ_st(α))` for a nonempty subset `T ⊆ α`. -/
noncomputable def stellaDivisor (T : {T : Finset α // T.Nonempty}) : (stellaFan α).ChowRing :=
  (stellaFan α).rayClass (Sum.inr T)

/-- The negative coordinate ray divisor class `E_a ∈ A^1(Σ_st(α))` for `a : α`. -/
noncomputable def stellaCoordDivisor (a : α) : (stellaFan α).ChowRing :=
  (stellaFan α).rayClass (Sum.inl a)

theorem stellaDivisor_mem_piece_one (T : {T : Finset α // T.Nonempty}) :
    stellaDivisor T ∈ (stellaFan α).piece 1 := (stellaFan α).rayClass_mem_one _

theorem stellaCoordDivisor_mem_piece_one (a : α) :
    stellaCoordDivisor a ∈ (stellaFan α).piece 1 := (stellaFan α).rayClass_mem_one _

/-- Linear relation on `Σ_st(α)`: `E_a = ∑_{T ∋ a} D^1_T`. -/
theorem stellaCoordDivisor_eq_sum (a : α) :
    stellaCoordDivisor a =
      ∑ T : {T : Finset α // T.Nonempty} with a ∈ T.1, stellaDivisor T := by
  have hlin := (stellaFan α).sum_smul_rayClass_eq_zero
    (f := stellaFanLinMap α (Pi.single a (1 : ℝ))) ⟨Pi.single a 1, rfl⟩
  rw [Fintype.sum_sum_type] at hlin
  have h1 : ∑ b : α, stellaFanLinMap α (Pi.single a (1 : ℝ)) (Sum.inl b) •
      (stellaFan α).rayClass (Sum.inl b) = -stellaCoordDivisor a := by
    rw [Finset.sum_eq_single a]
    · simp [stellaCoordDivisor]
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h2 : ∑ T : {T : Finset α // T.Nonempty},
        stellaFanLinMap α (Pi.single a (1 : ℝ)) (Sum.inr T) •
          (stellaFan α).rayClass (Sum.inr T) =
      ∑ T : {T : Finset α // T.Nonempty} with a ∈ T.1, stellaDivisor T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hs : ∑ b ∈ T.1, Pi.single (M := fun _ ↦ ℝ) a 1 b = if a ∈ T.1 then 1 else 0 := by
      simp [Pi.single_apply]
    simp only [stellaFanLinMap_inr, hs, stellaDivisor]
    split_ifs <;> simp
  rw [h1, h2] at hlin
  exact neg_add_eq_zero.mp hlin

/-- Quadratic Stanley–Reisner relation on `Σ_st(α)`: `D^1_{T₁} · D^1_{T₂} = 0` when `T₁` and `T₂`
are incomparable. -/
theorem stellaDivisor_mul_eq_zero_of_incomp {T₁ T₂ : {T : Finset α // T.Nonempty}}
    (hinc : ¬ (T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1)) :
    stellaDivisor T₁ * stellaDivisor T₂ = 0 := by
  have hne : (Sum.inr T₁ : StellaRay α) ≠ Sum.inr T₂ := fun h ↦
    hinc (Or.inl (Sum.inr.inj h).le)
  have hnot : ({Sum.inr T₁, Sum.inr T₂} : Finset (StellaRay α)) ∉ (stellaFan α).cones := by
    rw [mem_stellaFan_cones_iff]; intro h
    exact hinc (h.1 T₁ T₂ (by simp) (by simp))
  simpa [SimplicialFan.coneMonomial_def, Finset.prod_pair hne, stellaDivisor] using
    (stellaFan α).coneMonomial_eq_zero_of_notMem hnot

/-- Mixed Stanley–Reisner relation on `Σ_st(α)`: `E_a · D^1_T = 0` whenever `a ∈ T`. -/
theorem stellaCoordDivisor_mul_stellaDivisor_eq_zero {a : α} {T : {T : Finset α // T.Nonempty}}
    (ha : a ∈ T.1) : stellaCoordDivisor a * stellaDivisor T = 0 := by
  have hnot : ({Sum.inl a, Sum.inr T} : Finset (StellaRay α)) ∉ (stellaFan α).cones := by
    rw [mem_stellaFan_cones_iff]; intro h
    exact h.2 a T (by simp) (by simp) ha
  simpa [SimplicialFan.coneMonomial_def, Finset.prod_pair Sum.inl_ne_inr, stellaCoordDivisor,
    stellaDivisor] using (stellaFan α).coneMonomial_eq_zero_of_notMem hnot

end StellaFanDef

/-- The psi-class `ψ_y = ∑_{∅ ≠ T ⊆ α} D^1_T ∈ A^1(Σ_st(α))` (`eq:psiyBD`). -/
noncomputable def psiY (α : Type) [Fintype α] [DecidableEq α] : (stellaFan α).ChowRing :=
  ∑ T : {T : Finset α // T.Nonempty}, stellaDivisor T

section StellaFanDef

variable {α : Type} [Fintype α] [DecidableEq α]

theorem psiY_eq_zero_of_isEmpty [IsEmpty α] : psiY α = 0 := by
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  obtain ⟨a, _⟩ := T.2
  exact IsEmpty.elim ‹IsEmpty α› a

/-- Key vanishing identity used in Lemma 6.8: `ψ_y · D^1_{\{a\}} = 0` in `A^*(Σ_st(α))`. -/
theorem psiY_mul_stellaDivisor_singleton (a : α) :
    psiY α * stellaDivisor ⟨{a}, Finset.singleton_nonempty a⟩ = 0 := by
  have hsplit : psiY α =
      (∑ T : {T : Finset α // T.Nonempty} with a ∈ T.1, stellaDivisor T) +
      (∑ T : {T : Finset α // T.Nonempty} with a ∉ T.1, stellaDivisor T) := by
    rw [psiY, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit, add_mul, ← stellaCoordDivisor_eq_sum a,
    stellaCoordDivisor_mul_stellaDivisor_eq_zero (Finset.mem_singleton_self a), zero_add,
    Finset.sum_mul]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have haT : a ∉ T.1 := (Finset.mem_filter.mp hT).2
  refine stellaDivisor_mul_eq_zero_of_incomp fun h ↦ h.elim (fun h1 ↦ ?_) (fun h2 ↦ ?_)
  · obtain ⟨b, hb⟩ := T.2
    exact haT (Finset.mem_singleton.mp (h1 hb) ▸ hb)
  · exact haT (h2 (Finset.mem_singleton_self a))

/-- Fan isomorphism `Σ_st(α) ≃ Σ_st(β)` induced by a bijection `e : α ≃ β`. -/
noncomputable def stellaFanIso {β : Type} [Fintype β] [DecidableEq β] (e : α ≃ β) :
    FanIso (stellaFan α) (stellaFan β) where
  toEquiv := Equiv.sumCongr e
    { toFun := fun T ↦ ⟨T.1.map e.toEmbedding, T.2.map⟩
      invFun := fun T ↦ ⟨T.1.map e.symm.toEmbedding, T.2.map⟩
      left_inv := fun T ↦ Subtype.ext (by ext x; simp)
      right_inv := fun T ↦ Subtype.ext (by ext x; simp) }
  dim_eq := Fintype.card_congr e
  cones_iff σ := by
    simp only [mem_stellaFan_cones_iff, IsStellaCone, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun T₁ T₂ hm₁ hm₂ ↦ ?_, fun b T hb hT ↦ ?_⟩
      · obtain ⟨v₁, hv₁, hEq₁⟩ := hm₁; obtain ⟨v₂, hv₂, hEq₂⟩ := hm₂
        cases v₁ with
        | inl _ => exact absurd hEq₁ Sum.inl_ne_inr
        | inr S₁ =>
          cases v₂ with
          | inl _ => exact absurd hEq₂ Sum.inl_ne_inr
          | inr S₂ =>
            have hT₁ := Sum.inr.inj hEq₁; have hT₂ := Sum.inr.inj hEq₂
            rw [← hT₁, ← hT₂]
            exact (h1 S₁ S₂ hv₁ hv₂).imp (Finset.map_subset_map.mpr) (Finset.map_subset_map.mpr)
      · obtain ⟨v₁, hv₁, hEq₁⟩ := hb; obtain ⟨v₂, hv₂, hEq₂⟩ := hT
        cases v₁ with
        | inr _ => exact absurd hEq₁ Sum.inr_ne_inl
        | inl a =>
          cases v₂ with
          | inl _ => exact absurd hEq₂ Sum.inl_ne_inr
          | inr S =>
            have hb' := Sum.inl.inj hEq₁; have hT' := Sum.inr.inj hEq₂
            rw [← hb', ← hT']
            change e a ∉ S.1.map e.toEmbedding
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
            intro x hx hxe; exact h2 a S hv₁ hv₂ (e.injective hxe ▸ hx)
    · rintro ⟨h1, h2⟩
      refine ⟨fun S₁ S₂ hv₁ hv₂ ↦ ?_, fun a S ha hS ↦ ?_⟩
      · have hsub := h1 ⟨S₁.1.map e.toEmbedding, S₁.2.map⟩
          ⟨S₂.1.map e.toEmbedding, S₂.2.map⟩
          ⟨Sum.inr S₁, hv₁, rfl⟩ ⟨Sum.inr S₂, hv₂, rfl⟩
        exact hsub.imp Finset.map_subset_map.mp Finset.map_subset_map.mp
      · intro haS
        exact h2 (e a) ⟨S.1.map e.toEmbedding, S.2.map⟩ ⟨Sum.inl a, ha, rfl⟩
          ⟨Sum.inr S, hS, rfl⟩ (Finset.mem_map.mpr ⟨a, haS, rfl⟩)
  linForms_iff f := by
    simp only [mem_stellaFan_linForms_iff]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ e, ?_⟩
      ext v; cases v with
      | inl a => rfl
      | inr T => simp [Finset.sum_map]
    · rintro ⟨w, hw⟩
      refine ⟨w ∘ e.symm, ?_⟩
      ext v; cases v with
      | inl b =>
        have := congrFun hw (Sum.inl (e.symm b))
        simpa using this
      | inr T =>
        let T' : {T : Finset α // T.Nonempty} := ⟨T.1.map e.symm.toEmbedding, T.2.map⟩
        have hT_eq : (⟨T'.1.map e.toEmbedding, T'.2.map⟩ : {T : Finset β // T.Nonempty}) = T :=
          Subtype.ext (by ext x; simp [T'])
        have := congrFun hw (Sum.inr T')
        simpa [T', Finset.sum_map, hT_eq] using this

@[simp] theorem stellaFanIso_chowEquiv_stellaDivisor {β : Type} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (T : {T : Finset α // T.Nonempty}) :
    (stellaFanIso e).chowEquiv (stellaDivisor T) =
      stellaDivisor ⟨T.1.map e.toEmbedding, T.2.map⟩ :=
  (stellaFanIso e).chowEquiv_rayClass (Sum.inr T)

@[simp] theorem stellaFanIso_chowEquiv_stellaCoordDivisor {β : Type} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (a : α) :
    (stellaFanIso e).chowEquiv (stellaCoordDivisor a) = stellaCoordDivisor (e a) :=
  (stellaFanIso e).chowEquiv_rayClass (Sum.inl a)

@[simp] theorem stellaFanIso_chowEquiv_psiY {β : Type} [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (stellaFanIso e).chowEquiv (psiY α) = psiY β := by
  rw [psiY, psiY, map_sum]
  refine Finset.sum_nbij (fun T ↦ ⟨T.1.map e.toEmbedding, T.2.map⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun T₁ _ T₂ _ hEq ↦ Subtype.ext (by
      have := congrArg Subtype.val hEq
      ext x; simpa using congrArg (fun s : Finset β ↦ e x ∈ s) this))
    (fun U _ ↦ ⟨⟨U.1.map e.symm.toEmbedding, U.2.map⟩, Finset.mem_univ _,
      Subtype.ext (by ext b; simp)⟩)
    (fun T _ ↦ stellaFanIso_chowEquiv_stellaDivisor e T)

end StellaFanDef

/-- Lift a nonempty subset of `{x : α // x ≠ a}` into `α`. -/
def liftStellaSubset {α : Type} (a : α) (T : {T : Finset {x : α // x ≠ a} // T.Nonempty}) :
    {S : Finset α // S.Nonempty} :=
  ⟨T.1.map (.subtype _), T.2.map⟩

/-- Lift a nonempty subset of `{x : α // x ≠ a}` into `α` and adjoin `a`. -/
def insertStellaSubset {α : Type} [DecidableEq α] (a : α)
    (T : {T : Finset {x : α // x ≠ a} // T.Nonempty}) : {S : Finset α // S.Nonempty} :=
  ⟨insert a (T.1.map (.subtype _)), Finset.insert_nonempty a _⟩

private lemma notMem_liftStellaSubset {α : Type} (a : α)
    (T : {T : Finset {x : α // x ≠ a} // T.Nonempty}) : a ∉ (liftStellaSubset a T).1 := by
  simp only [liftStellaSubset, Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
  exact fun x _ hx ↦ x.2 hx

private lemma liftStellaSubset_injective {α : Type} (a : α) :
    Function.Injective (liftStellaSubset a) := by
  intro T₁ T₂ hEq
  have hval := congrArg Subtype.val hEq
  ext x; simpa [liftStellaSubset, x.2] using congrArg (fun s : Finset α ↦ x.1 ∈ s) hval

private lemma insertStellaSubset_injective {α : Type} [DecidableEq α] (a : α) :
    Function.Injective (insertStellaSubset a) := by
  intro T₁ T₂ hEq
  have hval := congrArg Subtype.val hEq
  ext x
  have hx := congrArg (fun s : Finset α ↦ x.1 ∈ s) hval
  simpa [insertStellaSubset, x.2] using hx

section StellaForgetSection

variable {α : Type} [Fintype α] [DecidableEq α]

private lemma sum_stellaDivisor_split (a : α) (P : {S : Finset α // S.Nonempty} → Prop)
    [DecidablePred P] (hP : ∀ T : {T : Finset {x : α // x ≠ a} // T.Nonempty},
      P (liftStellaSubset a T) ↔ P (insertStellaSubset a T)) :
    (∑ T : {T : Finset {x : α // x ≠ a} // T.Nonempty} with P (liftStellaSubset a T),
        (stellaDivisor (liftStellaSubset a T) + stellaDivisor (insertStellaSubset a T))) =
      (∑ S : {S : Finset α // S.Nonempty} with P S ∧ a ∉ S.1, stellaDivisor S) +
      (∑ S : {S : Finset α // S.Nonempty} with P S ∧ a ∈ S.1 ∧ S.1 ≠ {a}, stellaDivisor S) := by
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_nbij (liftStellaSubset a) ?_
      (fun _ _ _ _ h ↦ liftStellaSubset_injective a h) ?_ (fun _ _ ↦ rfl)
    · intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2,
        notMem_liftStellaSubset a T⟩
    · intro S hS
      obtain ⟨_, hPS, haS⟩ := Finset.mem_filter.mp hS
      let T : Finset {x : α // x ≠ a} := Finset.univ.filter (fun x ↦ x.1 ∈ S.1)
      have hTmap : T.map (.subtype _) = S.1 := by
        ext x; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ haS (h ▸ hx), hx⟩⟩
      have hTne : T.Nonempty := by
        obtain ⟨x, hx⟩ := S.2
        exact ⟨⟨x, fun h ↦ haS (h ▸ hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have hEq : liftStellaSubset a ⟨T, hTne⟩ = S := Subtype.ext hTmap
      exact ⟨⟨T, hTne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ hPS⟩, hEq⟩
  · refine Finset.sum_nbij (insertStellaSubset a) ?_
      (fun _ _ _ _ h ↦ insertStellaSubset_injective a h) ?_ (fun _ _ ↦ rfl)
    · intro T hT
      have hne : (insertStellaSubset a T).1 ≠ {a} := by
        obtain ⟨x, hx⟩ := T.2
        intro hEq
        have hm : x.1 ∈ ({a} : Finset α) := hEq ▸ Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        exact x.2 (Finset.mem_singleton.mp hm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP T).mp (Finset.mem_filter.mp hT).2,
        Finset.mem_insert_self a _, hne⟩
    · intro S hS
      obtain ⟨_, hPS, haS, hne⟩ := Finset.mem_filter.mp hS
      let T : Finset {x : α // x ≠ a} := Finset.univ.filter (fun x ↦ x.1 ∈ S.1)
      have hTmap : insert a (T.map (.subtype _)) = S.1 := by
        ext x; simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
          exists_eq_right]
        constructor
        · rintro (rfl | ⟨_, hx⟩)
          · exact haS
          · exact hx
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hxa, hx⟩
      have hTne : T.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hTmap
        exact hne hTmap.symm
      have hEq : insertStellaSubset a ⟨T, hTne⟩ = S := Subtype.ext hTmap
      exact ⟨⟨T, hTne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP _).mpr (hEq.symm ▸ hPS)⟩,
        hEq⟩

/-- Forgetful Chow-ring pullback `f^* : A^*(Σ_st(α \ {a})) →ₐ[ℝ] A^*(Σ_st(α))` satisfying
`f^*(E_x) = E_x` and `f^*(D^1_T) = D^1_T + D^1_{T ∪ {a}}` (`eq:DTcomparison`). -/
noncomputable def stellaForgetPull (a : α) :
    (stellaFan {x : α // x ≠ a}).ChowRing →ₐ[ℝ] (stellaFan α).ChowRing :=
  (stellaFan {x : α // x ≠ a}).liftChowHom
    (Sum.elim (fun x ↦ stellaCoordDivisor x.1)
      (fun T ↦ stellaDivisor (liftStellaSubset a T) + stellaDivisor (insertStellaSubset a T)))
    (fun τ hτ ↦ by
      rw [mem_stellaFan_cones_iff, IsStellaCone] at hτ
      push Not at hτ
      by_cases h1 : ∃ T₁ T₂ : {T : Finset {x : α // x ≠ a} // T.Nonempty},
          Sum.inr T₁ ∈ τ ∧ Sum.inr T₂ ∈ τ ∧ ¬ (T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1)
      · obtain ⟨T₁, T₂, hT₁, hT₂, hinc⟩ := h1
        have hne : (Sum.inr T₁ : StellaRay {x : α // x ≠ a}) ≠ Sum.inr T₂ := fun h ↦
          hinc (Or.inl (Sum.inr.inj h).le)
        have hT₂_er : Sum.inr T₂ ∈ τ.erase (Sum.inr T₁) := Finset.mem_erase.mpr ⟨hne.symm, hT₂⟩
        rw [← Finset.mul_prod_erase τ _ hT₁, ← Finset.mul_prod_erase (τ.erase _) _ hT₂_er,
          ← mul_assoc]
        have hinc4 : ∀ (S₁ S₂ : {S : Finset α // S.Nonempty}),
            (S₁ = liftStellaSubset a T₁ ∨ S₁ = insertStellaSubset a T₁) →
            (S₂ = liftStellaSubset a T₂ ∨ S₂ = insertStellaSubset a T₂) →
            ¬ (S₁.1 ⊆ S₂.1 ∨ S₂.1 ⊆ S₁.1) := fun S₁ S₂ hS₁ hS₂ hcomp ↦ by
          have hsub : ∀ {A B : {T : Finset {x : α // x ≠ a} // T.Nonempty}}
              {U V : {S : Finset α // S.Nonempty}},
              (U = liftStellaSubset a A ∨ U = insertStellaSubset a A) →
              (V = liftStellaSubset a B ∨ V = insertStellaSubset a B) →
              U.1 ⊆ V.1 → A.1 ⊆ B.1 := fun {A B U V} hU hV hUV x hx ↦ by
            have hxU : x.1 ∈ U.1 := hU.elim (fun h ↦ h ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
              (fun h ↦ h ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
            have hxV := hUV hxU
            rcases hV with rfl | rfl
            · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hxV; exact Subtype.ext hyx ▸ hy
            · have hxV' := (Finset.mem_insert.mp hxV).resolve_left x.2
              obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hxV'; exact Subtype.ext hyx ▸ hy
          exact hinc (hcomp.imp (hsub hS₁ hS₂) (hsub hS₂ hS₁))
        have hmul0 : (stellaDivisor (liftStellaSubset a T₁) +
            stellaDivisor (insertStellaSubset a T₁)) *
            (stellaDivisor (liftStellaSubset a T₂) +
              stellaDivisor (insertStellaSubset a T₂)) = 0 := by
          simp only [add_mul, mul_add]
          rw [stellaDivisor_mul_eq_zero_of_incomp (hinc4 _ _ (Or.inl rfl) (Or.inl rfl)),
            stellaDivisor_mul_eq_zero_of_incomp (hinc4 _ _ (Or.inl rfl) (Or.inr rfl)),
            stellaDivisor_mul_eq_zero_of_incomp (hinc4 _ _ (Or.inr rfl) (Or.inl rfl)),
            stellaDivisor_mul_eq_zero_of_incomp (hinc4 _ _ (Or.inr rfl) (Or.inr rfl))]
          simp
        simp only [Sum.elim_inr, hmul0, zero_mul]
      · push Not at h1
        obtain ⟨x, T, hx, hT, hxT⟩ := hτ h1
        have hT_er : Sum.inr T ∈ τ.erase (Sum.inl x) :=
          Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hT⟩
        rw [← Finset.mul_prod_erase τ _ hx, ← Finset.mul_prod_erase (τ.erase _) _ hT_er,
          ← mul_assoc]
        have hm1 : x.1 ∈ (liftStellaSubset a T).1 := Finset.mem_map.mpr ⟨x, hxT, rfl⟩
        have hm2 : x.1 ∈ (insertStellaSubset a T).1 := Finset.mem_insert_of_mem hm1
        simp only [Sum.elim_inl, Sum.elim_inr, mul_add,
          stellaCoordDivisor_mul_stellaDivisor_eq_zero hm1,
          stellaCoordDivisor_mul_stellaDivisor_eq_zero hm2, add_zero, zero_mul])
    (fun f hf ↦ by
      obtain ⟨w, rfl⟩ := mem_stellaFan_linForms_iff.mp hf
      rw [Fintype.sum_sum_type]
      simp only [stellaFanLinMap_inl, stellaFanLinMap_inr, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_smul]
      have hswap : (∑ T : {T : Finset {x : α // x ≠ a} // T.Nonempty},
            ∑ x ∈ T.1, w x • (stellaDivisor (liftStellaSubset a T) +
              stellaDivisor (insertStellaSubset a T))) =
          ∑ x : {x : α // x ≠ a}, w x •
            ∑ T : {T : Finset {x : α // x ≠ a} // T.Nonempty} with x ∈ T.1,
              (stellaDivisor (liftStellaSubset a T) + stellaDivisor (insertStellaSubset a T)) := by
        simp_rw [Finset.smul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hsplit := sum_stellaDivisor_split a (fun S ↦ x.1 ∈ S.1) (fun T ↦ by
        simp [liftStellaSubset, insertStellaSubset, x.2])
      have hfilt : (Finset.univ.filter
            (fun T : {T : Finset {x : α // x ≠ a} // T.Nonempty} ↦ x ∈ T.1)) =
          Finset.univ.filter (fun T ↦ x.1 ∈ (liftStellaSubset a T).1) := by
        ext T; simp [liftStellaSubset, x.2]
      rw [hfilt, hsplit]
      have hcombine :
          (∑ S : {S : Finset α // S.Nonempty} with x.1 ∈ S.1 ∧ a ∉ S.1, stellaDivisor S) +
          (∑ S : {S : Finset α // S.Nonempty} with x.1 ∈ S.1 ∧ a ∈ S.1 ∧ S.1 ≠ {a},
            stellaDivisor S) =
          ∑ S : {S : Finset α // S.Nonempty} with x.1 ∈ S.1, stellaDivisor S := by
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _, _⟩) <;> exact hx
          · intro hx; by_cases haS : a ∈ S.1
            · refine Or.inr ⟨hx, haS, fun hEq ↦ x.2 (Finset.mem_singleton.mp (hEq ▸ hx))⟩
            · exact Or.inl ⟨hx, haS⟩
        · rw [Finset.disjoint_left]; intro S h1 h2
          exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2.1
      rw [hcombine, ← stellaCoordDivisor_eq_sum x.1, neg_smul, neg_add_cancel])

@[simp] theorem stellaForgetPull_stellaCoordDivisor (a : α) (x : {x : α // x ≠ a}) :
    stellaForgetPull a (stellaCoordDivisor x) = stellaCoordDivisor x.1 :=
  (stellaFan {x : α // x ≠ a}).liftChowHom_rayClass _ _ _ (Sum.inl x)

@[simp] theorem stellaForgetPull_stellaDivisor (a : α)
    (T : {T : Finset {x : α // x ≠ a} // T.Nonempty}) :
    stellaForgetPull a (stellaDivisor T) =
      stellaDivisor (liftStellaSubset a T) + stellaDivisor (insertStellaSubset a T) :=
  (stellaFan {x : α // x ≠ a}).liftChowHom_rayClass _ _ _ (Sum.inr T)

/-- Comparison formula `f^* ψ_y = ψ_y - D^1_{\{a\}}` (`eq:psiycomparison`). -/
theorem stellaForgetPull_psiY (a : α) :
    stellaForgetPull a (psiY {x : α // x ≠ a}) =
      psiY α - stellaDivisor ⟨{a}, Finset.singleton_nonempty a⟩ := by
  rw [psiY, map_sum]
  have h1 : ∑ T : {T : Finset {x : α // x ≠ a} // T.Nonempty},
        stellaForgetPull a (stellaDivisor T) =
      ∑ T : {T : Finset {x : α // x ≠ a} // T.Nonempty} with True,
        (stellaDivisor (liftStellaSubset a T) + stellaDivisor (insertStellaSubset a T)) := by
    simp [stellaForgetPull_stellaDivisor]
  rw [h1, sum_stellaDivisor_split a (fun _ ↦ True) (fun _ ↦ Iff.rfl)]
  let Sa : {S : Finset α // S.Nonempty} := ⟨{a}, Finset.singleton_nonempty a⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun S : {S : Finset α // S.Nonempty} ↦ True ∧ a ∉ S.1))
      (Finset.univ.filter
        (fun S : {S : Finset α // S.Nonempty} ↦ True ∧ a ∈ S.1 ∧ S.1 ≠ {a})) := by
    rw [Finset.disjoint_left]; intro S hs1 hs2
    exact (Finset.mem_filter.mp hs1).2.2 (Finset.mem_filter.mp hs2).2.2.1
  rw [← Finset.sum_union hdisj]
  have hEq : (Finset.univ.filter (fun S : {S : Finset α // S.Nonempty} ↦ True ∧ a ∉ S.1)) ∪
      (Finset.univ.filter (fun S : {S : Finset α // S.Nonempty} ↦ True ∧ a ∈ S.1 ∧ S.1 ≠ {a})) =
      Finset.univ.erase Sa := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, Sa]
    constructor
    · rintro (ha | ⟨_, hne⟩)
      · intro hEq; exact ha (by rw [hEq]; exact Finset.mem_singleton_self a)
      · exact fun hEq ↦ hne (congrArg Subtype.val hEq)
    · intro hne; by_cases haS : a ∈ S.1
      · exact Or.inr ⟨haS, fun hEq ↦ hne (Subtype.ext hEq)⟩
      · exact Or.inl haS
  rw [hEq, eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ Sa)]; rfl

end StellaForgetSection

end StellaCombinatorics

section StellaFinsetForget

variable {E : Type} [DecidableEq E]

/-- Canonical equivalence `↥(S.erase a.1) ≃ {x : ↥S // x ≠ a}` for `a : ↥S`. -/
def subtypeEraseEquiv (S : Finset E) (a : ↥S) : ↥(S.erase a.1) ≃ {x : ↥S // x ≠ a} where
  toFun x := ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun h ↦
    (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
  invFun x := ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forgetful Chow-ring pullback `f^* : A^*(Σ_st(S \ {a})) →ₐ[ℝ] A^*(Σ_st(S))` for `a ∈ S`. -/
noncomputable def stellaForgetPullErase (S : Finset E) (a : ↥S) :
    (stellaFan ↥(S.erase a.1)).ChowRing →ₐ[ℝ] (stellaFan ↥S).ChowRing :=
  (stellaForgetPull a).comp (stellaFanIso (subtypeEraseEquiv S a)).chowEquiv.toAlgHom

theorem stellaForgetPullErase_psiY (S : Finset E) (a : ↥S) :
    stellaForgetPullErase S a (psiY ↥(S.erase a.1)) =
      psiY ↥S - stellaDivisor ⟨{a}, Finset.singleton_nonempty a⟩ := by
  change stellaForgetPull a ((stellaFanIso (subtypeEraseEquiv S a)).chowEquiv (psiY _)) = _
  rw [stellaFanIso_chowEquiv_psiY, stellaForgetPull_psiY]

theorem stellaForgetPullErase_stellaCoordDivisor (S : Finset E) (a : ↥S) (x : ↥(S.erase a.1)) :
    stellaForgetPullErase S a (stellaCoordDivisor x) =
      stellaCoordDivisor ⟨x.1, Finset.mem_of_mem_erase x.2⟩ := by
  change stellaForgetPull a ((stellaFanIso (subtypeEraseEquiv S a)).chowEquiv
    (stellaCoordDivisor x)) = _
  rw [stellaFanIso_chowEquiv_stellaCoordDivisor, stellaForgetPull_stellaCoordDivisor]; rfl

/-- Inductive characterization of `ψ_y` (`eq:psiyBD`): any family of Chow classes on `Σ_st(S)`
vanishing on `∅` and satisfying `f^* ψ(S \ {a}) = ψ(S) - D^1_{\{a\}}` coincides with `psiY`. -/
theorem psiY_eq_of_comparison (ψ : ∀ S : Finset E, (stellaFan ↥S).ChowRing)
    (h0 : ψ ∅ = 0)
    (hstep : ∀ (S : Finset E) (a : ↥S),
      stellaForgetPullErase S a (ψ (S.erase a.1)) =
        ψ S - stellaDivisor ⟨{a}, Finset.singleton_nonempty a⟩)
    (S : Finset E) : ψ S = psiY ↥S := by
  suffices h : ∀ n (S : Finset E), S.card = n → ψ S = psiY ↥S from h S.card S rfl
  intro n; induction n with
  | zero =>
    intro S hS; have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe; rw [h0, psiY_eq_zero_of_isEmpty]
  | succ n ih =>
    intro S hS
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let a : ↥S := ⟨a₀, ha₀⟩
    have hcard : (S.erase a₀).card = n := by rw [Finset.card_erase_of_mem ha₀, hS]; omega
    have h1 := hstep S a
    rw [ih (S.erase a₀) hcard, stellaForgetPullErase_psiY] at h1
    exact sub_left_inj.mp h1.symm

/-- Remark 6.3 (`f^* ψ_{x^±} = ψ_{x^±}`): any forget-invariant family of classes on `Σ_st(S)`
vanishing on `∅` is identically `0`. -/
theorem eq_zero_of_stellaForgetPullErase_invariant (ψ : ∀ S : Finset E, (stellaFan ↥S).ChowRing)
    (h0 : ψ ∅ = 0)
    (hinv : ∀ (S : Finset E) (a : ↥S), stellaForgetPullErase S a (ψ (S.erase a.1)) = ψ S)
    (S : Finset E) : ψ S = 0 := by
  suffices h : ∀ n (S : Finset E), S.card = n → ψ S = 0 from h S.card S rfl
  intro n; induction n with
  | zero =>
    intro S hS; have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe; exact h0
  | succ n ih =>
    intro S hS
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard : (S.erase a₀).card = n := by rw [Finset.card_erase_of_mem ha₀, hS]; omega
    rw [← hinv S ⟨a₀, ha₀⟩, ih (S.erase a₀) hcard, map_zero]

/-- On a singleton `{e}`, `-E_e = -ψ_y` in `A^1(Σ_st({e}))` (Remark 6.3). -/
theorem neg_stellaCoordDivisor_eq_neg_psiY_singleton (e : E) :
    -stellaCoordDivisor (⟨e, Finset.mem_singleton_self e⟩ : ↥({e} : Finset E)) =
      -psiY ↥({e} : Finset E) := by
  congr 1
  rw [stellaCoordDivisor_eq_sum, psiY]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  obtain ⟨x, hx⟩ := T.2
  have hxEq : x = ⟨e, Finset.mem_singleton_self e⟩ :=
    Subtype.ext (Finset.mem_singleton.mp x.2)
  exact hxEq ▸ hx

end StellaFinsetForget

end StellahedralFan

end Papers.arxiv_2311_09314
