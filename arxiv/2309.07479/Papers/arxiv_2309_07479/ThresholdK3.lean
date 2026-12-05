module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.ReducedAccessStructures
public import Papers.arxiv_2309_07479.SecretSharing
public import Papers.arxiv_2309_07479.EntropySubmodularity

/-!
# Threshold Characterization for $k = 3$

Proves the $k = 3$ threshold characterization (`threshold_of_k_eq_three`) unconditionally under
standard Lean axioms by combining 4-subset parity constraints ($1, 3 \notin \Omega(4, \Gamma')$,
$4 \in \Omega(4, \Gamma')$) with the 5-participant Shannon entropy obstructions
`obstructionH_mul_secret_le` and `obstructionH6_mul_secret_le`.
-/

public section

open Finset

namespace Papers.arxiv_2309_07479

open InformationTheory
open SecretSharing (AccessStructure)

section HelpersBasic

variable {Q : Type*} [DecidableEq Q]

private def tuple5Explicit {P : Type*} (x₀ x₁ x₂ x₃ x₄ : P) : Fin 5 → P
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄

private lemma tuple5Explicit_injective {P : Type*} {x₀ x₁ x₂ x₃ x₄ : P}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    Function.Injective (tuple5Explicit x₀ x₁ x₂ x₃ x₄) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp only [tuple5Explicit] at hab
  all_goals first
    | rfl | exact absurd hab h01 | exact absurd hab.symm h01
    | exact absurd hab h02 | exact absurd hab.symm h02
    | exact absurd hab h03 | exact absurd hab.symm h03
    | exact absurd hab h04 | exact absurd hab.symm h04
    | exact absurd hab h12 | exact absurd hab.symm h12
    | exact absurd hab h13 | exact absurd hab.symm h13
    | exact absurd hab h14 | exact absurd hab.symm h14
    | exact absurd hab h23 | exact absurd hab.symm h23
    | exact absurd hab h24 | exact absurd hab.symm h24
    | exact absurd hab h34 | exact absurd hab.symm h34

private lemma triple_ne_of_notMem {a b c x y z : Q}
    (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z) :
    ({a, b, c} : Finset Q) ≠ {x, y, z} := fun hEq ↦ by
  have h : a ∈ ({x, y, z} : Finset Q) := hEq ▸ mem_insert_self a _
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact hx rfl
  · exact hy rfl
  · exact hz rfl

private lemma triple_ne_of_mid_notMem {a b c x y z : Q}
    (hx : b ≠ x) (hy : b ≠ y) (hz : b ≠ z) :
    ({a, b, c} : Finset Q) ≠ {x, y, z} := fun hEq ↦ by
  have h : b ∈ ({x, y, z} : Finset Q) := hEq ▸ mem_insert_of_mem (mem_insert_self b _)
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact hx rfl
  · exact hy rfl
  · exact hz rfl

private lemma triple_ne_of_right_notMem {a b c x y z : Q}
    (hx : c ≠ x) (hy : c ≠ y) (hz : c ≠ z) :
    ({a, b, c} : Finset Q) ≠ {x, y, z} := fun hEq ↦ by
  have h : c ∈ ({x, y, z} : Finset Q) :=
    hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact hx rfl
  · exact hy rfl
  · exact hz rfl

private lemma card4_of_distinct {a b c d : Q}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset Q).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]

private lemma card3_of_distinct {a b c : Q} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset Q).card = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

private lemma triple_subset_of_mems {S : Finset Q} {a b c : Q}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ({a, b, c} : Finset Q) ⊆ S := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

private lemma triple_sub_123 (a b c d : Q) : ({a, b, c} : Finset Q) ⊆ {a, b, c, d} :=
  triple_subset_of_mems (by simp) (by simp) (by simp)

private lemma triple_sub_124 (a b c d : Q) : ({a, b, d} : Finset Q) ⊆ {a, b, c, d} :=
  triple_subset_of_mems (by simp) (by simp) (by simp)

private lemma triple_sub_134 (a b c d : Q) : ({a, c, d} : Finset Q) ⊆ {a, b, c, d} :=
  triple_subset_of_mems (by simp) (by simp) (by simp)

private lemma triple_sub_234 (a b c d : Q) : ({b, c, d} : Finset Q) ⊆ {a, b, c, d} :=
  triple_subset_of_mems (by simp) (by simp) (by simp)

end HelpersBasic

section Helpers4Set

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private lemma wCount_four_eq_filter_card {Γ : AccessStructure Q} (hHom : IsKHomogeneous 3 Γ)
    [DecidablePred (· ∈ Γ)] {T : Finset Q} :
    wCount T Γ = ((T.powersetCard 3).filter (· ∈ Γ)).card := by
  rw [wCount_def]
  congr 1
  ext E
  simp only [mem_filter, mem_powersetCard]
  refine ⟨fun ⟨hM, hMT⟩ ↦ ⟨⟨hMT, hHom E hM⟩, ((Γ.mem_minimalAuthorized E).mp hM).1⟩, ?_⟩
  rintro ⟨⟨hET, hE3⟩, hEq⟩
  exact ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq hE3).mpr hEq, hET⟩

/-- If a `4`-subset `T` of a `3`-homogeneous access structure with `3 ∉ Ω(4, Γ)` has three distinct
authorized `3`-subsets, then every `3`-subset of `T` is authorized. -/
lemma four_set_mem_of_three_mem {Γ : AccessStructure Q} (hHom : IsKHomogeneous 3 Γ)
    (h3 : 3 ∉ omegaSet 4 Γ) {T E₁ E₂ E₃ : Finset Q} (hT : T.card = 4)
    (hE₁ : E₁ ∈ T.powersetCard 3) (hE₂ : E₂ ∈ T.powersetCard 3) (hE₃ : E₃ ∈ T.powersetCard 3)
    (h12 : E₁ ≠ E₂) (h13 : E₁ ≠ E₃) (h23 : E₂ ≠ E₃)
    (hq1 : E₁ ∈ Γ) (hq2 : E₂ ∈ Γ) (hq3 : E₃ ∈ Γ) :
    ∀ E ⊆ T, E.card = 3 → E ∈ Γ := by
  classical
  have hsub :
      ({E₁, E₂, E₃} : Finset (Finset Q)) ⊆ (T.powersetCard 3).filter (· ∈ Γ) := by
    intro E hE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hE₁, hq1⟩
    · exact mem_filter.mpr ⟨hE₂, hq2⟩
    · exact mem_filter.mpr ⟨hE₃, hq3⟩
  have hc3 : ({E₁, E₂, E₃} : Finset (Finset Q)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have h3le : 3 ≤ wCount T Γ := by
    rw [wCount_four_eq_filter_card hHom]
    have hle := card_le_card hsub
    rw [hc3] at hle
    exact hle
  have hle4 : wCount T Γ ≤ 4 := hHom.wCount_le_succ hT
  have hne3 : wCount T Γ ≠ 3 := fun hw ↦ h3 (mem_omegaSet_iff.mpr ⟨T, hT, hw⟩)
  exact (hHom.wCount_eq_succ_iff hT).mp (by omega)

private lemma four_set_notMem_of_two_mem_one_notMem {Γ : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ) (h3 : 3 ∉ omegaSet 4 Γ) {T E₁ E₂ E₃ E₄ : Finset Q}
    (hT : T.card = 4) (hE₁ : E₁ ∈ T.powersetCard 3) (hE₂ : E₂ ∈ T.powersetCard 3)
    (hE₃ : E₃ ∈ T.powersetCard 3) (hE₄ : E₄ ∈ T.powersetCard 3)
    (h12 : E₁ ≠ E₂) (h14 : E₁ ≠ E₄) (h24 : E₂ ≠ E₄)
    (hq1 : E₁ ∈ Γ) (hq2 : E₂ ∈ Γ) (hn3 : E₃ ∉ Γ) :
    E₄ ∉ Γ := by
  intro hq4
  rcases mem_powersetCard.mp hE₃ with ⟨hE₃T, hE₃k⟩
  exact hn3 (four_set_mem_of_three_mem hHom h3 hT hE₁ hE₂ hE₄ h12 h14 h24 hq1 hq2 hq4
    E₃ hE₃T hE₃k)

private lemma four_set_mem_of_one_mem_two_notMem {Γ : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ) (h1 : 1 ∉ omegaSet 4 Γ) {T E₁ E₂ E₃ E₄ : Finset Q}
    (hT : T.card = 4) (hE₁ : E₁ ∈ T.powersetCard 3) (hE₂ : E₂ ∈ T.powersetCard 3)
    (hE₃ : E₃ ∈ T.powersetCard 3) (hE₄ : E₄ ∈ T.powersetCard 3)
    (h23 : E₂ ≠ E₃) (h24 : E₂ ≠ E₄) (h34 : E₃ ≠ E₄)
    (hq1 : E₁ ∈ Γ) (hn2 : E₂ ∉ Γ) (hn3 : E₃ ∉ Γ) :
    E₄ ∈ Γ := by
  classical
  by_contra hn4
  have hsub :
      ({E₂, E₃, E₄} : Finset (Finset Q)) ⊆ (T.powersetCard 3).filter (· ∉ Γ) := by
    intro E hE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hE₂, hn2⟩
    · exact mem_filter.mpr ⟨hE₃, hn3⟩
    · exact mem_filter.mpr ⟨hE₄, hn4⟩
  have hc3 : ({E₂, E₃, E₄} : Finset (Finset Q)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
  have h3bad : 3 ≤ ((T.powersetCard 3).filter (· ∉ Γ)).card := by
    have hle := card_le_card hsub
    rw [hc3] at hle
    exact hle
  have hsplit : ((T.powersetCard 3).filter (· ∈ Γ)).card +
      ((T.powersetCard 3).filter (· ∉ Γ)).card = 4 := by
    rw [card_filter_add_card_filter_not, card_powersetCard, hT]
    decide
  have h1good : 1 ≤ ((T.powersetCard 3).filter (· ∈ Γ)).card :=
    card_pos.mpr ⟨E₁, mem_filter.mpr ⟨hE₁, hq1⟩⟩
  have hw1 : wCount T Γ = 1 := by
    rw [wCount_four_eq_filter_card hHom]
    omega
  exact h1 (mem_omegaSet_iff.mpr ⟨T, hT, hw1⟩)

private lemma four_set_mem_iff_of_two_notMem {Γ : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ) (h1 : 1 ∉ omegaSet 4 Γ) {T E₁ E₂ E₃ E₄ : Finset Q}
    (hT : T.card = 4) (hE₁ : E₁ ∈ T.powersetCard 3) (hE₂ : E₂ ∈ T.powersetCard 3)
    (hE₃ : E₃ ∈ T.powersetCard 3) (hE₄ : E₄ ∈ T.powersetCard 3)
    (h12 : E₁ ≠ E₂) (h14 : E₁ ≠ E₄) (h24 : E₂ ≠ E₄)
    (h13 : E₁ ≠ E₃) (h23 : E₂ ≠ E₃)
    (hn1 : E₁ ∉ Γ) (hn2 : E₂ ∉ Γ) :
    E₃ ∈ Γ ↔ E₄ ∈ Γ :=
  ⟨fun hq3 ↦ four_set_mem_of_one_mem_two_notMem hHom h1 hT hE₃ hE₁ hE₂ hE₄ h12 h14 h24
      hq3 hn1 hn2,
   fun hq4 ↦ four_set_mem_of_one_mem_two_notMem hHom h1 hT hE₄ hE₁ hE₂ hE₃ h12 h13 h23
      hq4 hn1 hn2⟩

end Helpers4Set

section ThresholdK3

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private lemma maximal_threshold_partner [Nonempty Q] {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ') (hConn : ∀ p : Q, Γ'.IsEssential p)
    (h1 : 1 ∉ omegaSet 4 Γ') (h3 : 3 ∉ omegaSet 4 Γ')
    (hrate : (2 : ℝ) / 3 < optimalInfoRate Γ')
    {P' : Finset Q}
    (hP'_qual : ∀ E ⊆ P', E.card = 3 → E ∈ Γ')
    (hP'_max : ∀ S : Finset Q, 4 ≤ S.card →
      (∀ E ⊆ S, E.card = 3 → E ∈ Γ') → S.card ≤ P'.card)
    (hP'_card : 4 ≤ P'.card)
    {b : Q} (hb : b ∉ P') :
    ∃ u ∈ P', ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      (({x, y, b} : Finset Q) ∈ Γ' ↔ x ≠ u ∧ y ≠ u) := by
  classical
  have hnot_all : ¬ ∀ E ⊆ insert b P', E.card = 3 → E ∈ Γ' := by
    intro hall
    have hle := hP'_max (insert b P') (by rw [card_insert_of_notMem hb]; omega) hall
    rw [card_insert_of_notMem hb] at hle
    omega
  push Not at hnot_all
  obtain ⟨E, hEb, hE3, hE_nq⟩ := hnot_all
  have hbE : b ∈ E := by
    by_contra hbE'
    have hEP' : E ⊆ P' := fun z hz ↦ (mem_insert.mp (hEb hz)).resolve_left fun hzb ↦
      hbE' (hzb ▸ hz)
    exact hE_nq (hP'_qual E hEP' hE3)
  have hE_er_card : (E.erase b).card = 2 := by rw [card_erase_of_mem hbE, hE3]
  obtain ⟨u, v, huv, hE_er⟩ := card_eq_two.mp hE_er_card
  have huE : u ∈ E := mem_of_mem_erase (hE_er ▸ mem_insert_self u _)
  have hvE : v ∈ E := mem_of_mem_erase (hE_er ▸ mem_insert_of_mem (mem_singleton_self v))
  have hub : u ≠ b := (mem_erase.mp (hE_er ▸ mem_insert_self u _)).1
  have hvb : v ≠ b := (mem_erase.mp (hE_er ▸ mem_insert_of_mem (mem_singleton_self v))).1
  have huP' : u ∈ P' := (mem_insert.mp (hEb huE)).resolve_left hub
  have hvP' : v ∈ P' := (mem_insert.mp (hEb hvE)).resolve_left hvb
  have huvb_eq : E = {u, v, b} := by
    have h1' : insert b (E.erase b) = E := insert_erase hbE
    rw [← h1', hE_er]
    ext z; simp only [mem_insert, mem_singleton]; tauto
  have huvb_nq : ({u, v, b} : Finset Q) ∉ Γ' := huvb_eq ▸ hE_nq
  let rest := (P'.erase u).erase v
  let A := insert u (rest.filter fun x ↦ ({u, x, b} : Finset Q) ∈ Γ')
  let C := insert v (rest.filter fun x ↦ ({v, x, b} : Finset Q) ∈ Γ')
  have hA_sub : A ⊆ P' := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact huP'
    · exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hx').1)
  have hC_sub : C ⊆ P' := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact hvP'
    · exact mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hx').1)
  have hrest_part : ∀ x ∈ rest,
      (({u, x, b} : Finset Q) ∈ Γ' ↔ ({v, x, b} : Finset Q) ∉ Γ') := by
    intro x hx
    have hxv : x ≠ v := (mem_erase.mp hx).1
    have hxu : x ≠ u := (mem_erase.mp (mem_of_mem_erase hx)).1
    have hxP' : x ∈ P' := mem_of_mem_erase (mem_of_mem_erase hx)
    have hxb : x ≠ b := fun h ↦ hb (h ▸ hxP')
    let T : Finset Q := {u, v, x, b}
    have hT4 : T.card = 4 := card4_of_distinct huv hxu.symm hub hxv.symm hvb hxb
    have huvx_q : ({u, v, x} : Finset Q) ∈ Γ' :=
      hP'_qual {u, v, x} (triple_subset_of_mems huP' hvP' hxP')
        (card3_of_distinct huv hxu.symm hxv.symm)
    have hT_uvx : ({u, v, x} : Finset Q) ∈ T.powersetCard 3 :=
      mem_powersetCard.mpr ⟨triple_sub_123 u v x b, card3_of_distinct huv hxu.symm hxv.symm⟩
    have hT_uvb : ({u, v, b} : Finset Q) ∈ T.powersetCard 3 :=
      mem_powersetCard.mpr ⟨triple_sub_124 u v x b, card3_of_distinct huv hub hvb⟩
    have hT_uxb : ({u, x, b} : Finset Q) ∈ T.powersetCard 3 :=
      mem_powersetCard.mpr ⟨triple_sub_134 u v x b, card3_of_distinct hxu.symm hub hxb⟩
    have hT_vxb : ({v, x, b} : Finset Q) ∈ T.powersetCard 3 :=
      mem_powersetCard.mpr ⟨triple_sub_234 u v x b, card3_of_distinct hxv.symm hvb hxb⟩
    constructor
    · intro huxb_q
      exact four_set_notMem_of_two_mem_one_notMem hHom h3 hT4 hT_uvx hT_uxb hT_uvb hT_vxb
        (triple_ne_of_mid_notMem huv.symm hxv.symm hvb)
        (triple_ne_of_notMem huv hxu.symm hub)
        (triple_ne_of_notMem huv hxu.symm hub) huvx_q huxb_q huvb_nq
    · intro hvxb_nq
      exact four_set_mem_of_one_mem_two_notMem hHom h1 hT4 hT_uvx hT_uvb hT_vxb hT_uxb
        (triple_ne_of_notMem huv hxu.symm hub)
        (triple_ne_of_mid_notMem huv.symm hxv.symm hvb)
        (triple_ne_of_notMem huv.symm hxv.symm hvb) huvx_q huvb_nq hvxb_nq
  have hAC_cov : ∀ x ∈ P', x ∈ A ∨ x ∈ C := by
    intro x hxP'
    by_cases hxu : x = u
    · exact Or.inl (hxu ▸ mem_insert_self u _)
    · by_cases hxv : x = v
      · exact Or.inr (hxv ▸ mem_insert_self v _)
      · have hxrest : x ∈ rest := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxP'⟩⟩
        by_cases huxb : ({u, x, b} : Finset Q) ∈ Γ'
        · exact Or.inl (mem_insert_of_mem (mem_filter.mpr ⟨hxrest, huxb⟩))
        · exact Or.inr (mem_insert_of_mem (mem_filter.mpr
            ⟨hxrest, by_contra fun hn ↦ huxb ((hrest_part x hxrest).mpr hn)⟩))
  have hAC_disj : ∀ x, x ∈ A → x ∉ C := by
    intro x hxA hxC
    rcases mem_insert.mp hxA with hxu | hxA'
    · rw [hxu] at hxC
      rcases mem_insert.mp hxC with hxuv | hxC'
      · exact huv hxuv
      · exact (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hxC').1)).1 rfl
    · rcases mem_filter.mp hxA' with ⟨hxrest, huxb⟩
      rcases mem_insert.mp hxC with hxv | hxC'
      · exact (mem_erase.mp hxrest).1 hxv
      · exact (hrest_part x hxrest).mp huxb (mem_filter.mp hxC').2
  have hA_qual : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ({x, y, b} : Finset Q) ∈ Γ' := by
    intro x hxA y hyA hxy
    rcases mem_insert.mp hxA with hxu | hxA'
    · rw [hxu]
      rcases mem_insert.mp hyA with hyu | hyA'
      · exact absurd (hxu.trans hyu.symm) hxy
      · exact (mem_filter.mp hyA').2
    · rcases mem_insert.mp hyA with hyu | hyA'
      · rw [hyu, insert_comm x u]
        exact (mem_filter.mp hxA').2
      · have hxP' : x ∈ P' := hA_sub hxA
        have hyP' : y ∈ P' := hA_sub hyA
        have hxu : x ≠ u := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hxA').1)).1
        have hyu : y ≠ u := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hyA').1)).1
        have hxb : x ≠ b := fun h ↦ hb (h ▸ hxP')
        have hyb : y ≠ b := fun h ↦ hb (h ▸ hyP')
        let T : Finset Q := {u, x, y, b}
        have hT4 : T.card = 4 := card4_of_distinct hxu.symm hyu.symm hub hxy hxb hyb
        have huxy_q : ({u, x, y} : Finset Q) ∈ Γ' :=
          hP'_qual {u, x, y} (triple_subset_of_mems huP' hxP' hyP')
            (card3_of_distinct hxu.symm hyu.symm hxy)
        exact four_set_mem_of_three_mem hHom h3 hT4
          (mem_powersetCard.mpr ⟨triple_sub_123 u x y b,
            card3_of_distinct hxu.symm hyu.symm hxy⟩)
          (mem_powersetCard.mpr ⟨triple_sub_124 u x y b,
            card3_of_distinct hxu.symm hub hxb⟩)
          (mem_powersetCard.mpr ⟨triple_sub_134 u x y b,
            card3_of_distinct hyu.symm hub hyb⟩)
          (triple_ne_of_right_notMem hyu hxy.symm hyb)
          (triple_ne_of_mid_notMem hxu hxy hxb)
          (triple_ne_of_mid_notMem hxu hxy hxb)
          huxy_q (mem_filter.mp hxA').2 (mem_filter.mp hyA').2 {x, y, b}
          (triple_sub_234 u x y b) (card3_of_distinct hxy hxb hyb)
  have hC_qual : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ({x, y, b} : Finset Q) ∈ Γ' := by
    intro x hxC y hyC hxy
    rcases mem_insert.mp hxC with hxv | hxC'
    · rw [hxv]
      rcases mem_insert.mp hyC with hyv | hyC'
      · exact absurd (hxv.trans hyv.symm) hxy
      · exact (mem_filter.mp hyC').2
    · rcases mem_insert.mp hyC with hyv | hyC'
      · rw [hyv, insert_comm x v]
        exact (mem_filter.mp hxC').2
      · have hxP' : x ∈ P' := hC_sub hxC
        have hyP' : y ∈ P' := hC_sub hyC
        have hxv : x ≠ v := (mem_erase.mp (mem_filter.mp hxC').1).1
        have hyv : y ≠ v := (mem_erase.mp (mem_filter.mp hyC').1).1
        have hxb : x ≠ b := fun h ↦ hb (h ▸ hxP')
        have hyb : y ≠ b := fun h ↦ hb (h ▸ hyP')
        let T : Finset Q := {v, x, y, b}
        have hT4 : T.card = 4 := card4_of_distinct hxv.symm hyv.symm hvb hxy hxb hyb
        have hvxy_q : ({v, x, y} : Finset Q) ∈ Γ' :=
          hP'_qual {v, x, y} (triple_subset_of_mems hvP' hxP' hyP')
            (card3_of_distinct hxv.symm hyv.symm hxy)
        exact four_set_mem_of_three_mem hHom h3 hT4
          (mem_powersetCard.mpr ⟨triple_sub_123 v x y b,
            card3_of_distinct hxv.symm hyv.symm hxy⟩)
          (mem_powersetCard.mpr ⟨triple_sub_124 v x y b,
            card3_of_distinct hxv.symm hvb hxb⟩)
          (mem_powersetCard.mpr ⟨triple_sub_134 v x y b,
            card3_of_distinct hyv.symm hvb hyb⟩)
          (triple_ne_of_right_notMem hyv hxy.symm hyb)
          (triple_ne_of_mid_notMem hxv hxy hxb)
          (triple_ne_of_mid_notMem hxv hxy hxb)
          hvxy_q (mem_filter.mp hxC').2 (mem_filter.mp hyC').2 {x, y, b}
          (triple_sub_234 v x y b) (card3_of_distinct hxy hxb hyb)
  have hAC_nq : ∀ x ∈ A, ∀ y ∈ C, ({x, y, b} : Finset Q) ∉ Γ' := by
    intro x hxA y hyC
    rcases mem_insert.mp hxA with hxu | hxA'
    · rw [hxu]
      rcases mem_insert.mp hyC with hyv | hyC'
      · rw [hyv]; exact huvb_nq
      · exact (hrest_part y (mem_filter.mp hyC').1).not_left.mpr (mem_filter.mp hyC').2
    · rcases mem_insert.mp hyC with hyv | hyC'
      · rw [hyv, insert_comm x v]
        exact (hrest_part x (mem_filter.mp hxA').1).mp (mem_filter.mp hxA').2
      · have hxP' : x ∈ P' := hA_sub hxA
        have hyP' : y ∈ P' := hC_sub hyC
        have hxu : x ≠ u := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hxA').1)).1
        have hyu : y ≠ u := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hyC').1)).1
        have hxy : x ≠ y := fun h ↦ hAC_disj x hxA (h ▸ hyC)
        have hxb : x ≠ b := fun h ↦ hb (h ▸ hxP')
        have hyb : y ≠ b := fun h ↦ hb (h ▸ hyP')
        have huyb_nq : ({u, y, b} : Finset Q) ∉ Γ' :=
          (hrest_part y (mem_filter.mp hyC').1).not_left.mpr (mem_filter.mp hyC').2
        let T : Finset Q := {u, x, y, b}
        have hT4 : T.card = 4 := card4_of_distinct hxu.symm hyu.symm hub hxy hxb hyb
        have huxy_q : ({u, x, y} : Finset Q) ∈ Γ' :=
          hP'_qual {u, x, y} (triple_subset_of_mems huP' hxP' hyP')
            (card3_of_distinct hxu.symm hyu.symm hxy)
        exact four_set_notMem_of_two_mem_one_notMem hHom h3 hT4
          (mem_powersetCard.mpr ⟨triple_sub_123 u x y b,
            card3_of_distinct hxu.symm hyu.symm hxy⟩)
          (mem_powersetCard.mpr ⟨triple_sub_124 u x y b,
            card3_of_distinct hxu.symm hub hxb⟩)
          (mem_powersetCard.mpr ⟨triple_sub_134 u x y b,
            card3_of_distinct hyu.symm hub hyb⟩)
          (mem_powersetCard.mpr ⟨triple_sub_234 u x y b,
            card3_of_distinct hxy hxb hyb⟩)
          (triple_ne_of_right_notMem hyu hxy.symm hyb)
          (triple_ne_of_notMem hxu.symm hyu.symm hub)
          (triple_ne_of_notMem hxu.symm hyu.symm hub)
          huxy_q (mem_filter.mp hxA').2 huyb_nq
  have hnot_both : ¬ (2 ≤ A.card ∧ 2 ≤ C.card) := by
    rintro ⟨hA2, hC2⟩
    obtain ⟨a₁, ha₁A, a₂, ha₂A, ha12⟩ := one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨c₁, hc₁C, c₂, hc₂C, hc12⟩ := one_lt_card.mp (by omega : 1 < C.card)
    have ha₁c₁ : a₁ ≠ c₁ := fun h ↦ hAC_disj a₁ ha₁A (h ▸ hc₁C)
    have ha₁c₂ : a₁ ≠ c₂ := fun h ↦ hAC_disj a₁ ha₁A (h ▸ hc₂C)
    have ha₂c₁ : a₂ ≠ c₁ := fun h ↦ hAC_disj a₂ ha₂A (h ▸ hc₁C)
    have ha₂c₂ : a₂ ≠ c₂ := fun h ↦ hAC_disj a₂ ha₂A (h ▸ hc₂C)
    have ha₁b : a₁ ≠ b := fun h ↦ hb (h ▸ hA_sub ha₁A)
    have ha₂b : a₂ ≠ b := fun h ↦ hb (h ▸ hA_sub ha₂A)
    have hc₁b : c₁ ≠ b := fun h ↦ hb (h ▸ hC_sub hc₁C)
    have hc₂b : c₂ ≠ b := fun h ↦ hb (h ▸ hC_sub hc₂C)
    let p := tuple5Explicit a₁ a₂ c₁ c₂ b
    have hp : Function.Injective p := tuple5Explicit_injective ha12 ha₁c₁ ha₁c₂ ha₁b
      ha₂c₁ ha₂c₂ ha₂b hc12 hc₁b hc₂b
    have h12c : ({a₁, a₂, c₂} : Finset Q) ∈ Γ' :=
      hP'_qual {a₁, a₂, c₂}
        (triple_subset_of_mems (hA_sub ha₁A) (hA_sub ha₂A) (hC_sub hc₂C))
        (card3_of_distinct ha12 ha₁c₂ ha₂c₂)
    have h2c12 : ({a₂, c₁, c₂} : Finset Q) ∈ Γ' :=
      hP'_qual {a₂, c₁, c₂}
        (triple_subset_of_mems (hA_sub ha₂A) (hC_sub hc₁C) (hC_sub hc₂C))
        (card3_of_distinct ha₂c₁ ha₂c₂ hc12)
    have hrate_le : optimalInfoRate Γ' ≤ (2 : ℝ) / 3 := by
      refine rate_le_two_thirds_of_mul hConn fun scheme ↦ ?_
      have hbnd := obstructionH_mul_secret_le scheme hHom hp h12c
        (hA_qual a₁ ha₁A a₂ ha₂A ha12) h2c12
        (hAC_nq a₂ ha₂A c₁ hc₁C) (hAC_nq a₂ ha₂A c₂ hc₂C)
      change 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
        shannonEntropyRVReal (scheme.subsetShares {a₁}) scheme.prob +
          shannonEntropyRVReal (scheme.subsetShares {c₂}) scheme.prob at hbnd
      have hs0 := shannonEntropy_subsetShares_singleton_le scheme a₁
      have hs3 := shannonEntropy_subsetShares_singleton_le scheme c₂
      linarith
    linarith
  have hA1_or_C1 : A.card = 1 ∨ C.card = 1 := by
    have huA : u ∈ A := mem_insert_self u _
    have hvC : v ∈ C := mem_insert_self v _
    have hA_pos : 1 ≤ A.card := card_pos.mpr ⟨u, huA⟩
    have hC_pos : 1 ≤ C.card := card_pos.mpr ⟨v, hvC⟩
    omega
  rcases hA1_or_C1 with hA1 | hC1
  · refine ⟨u, huP', fun x hxP' y hyP' hxy ↦ ?_⟩
    have hA_eq : A = {u} := eq_singleton_iff_unique_mem.mpr ⟨mem_insert_self u _, fun z hzA ↦ by
      by_contra hzu
      have h2 : 2 ≤ A.card :=
        one_lt_card.mpr ⟨u, mem_insert_self u _, z, hzA, fun h ↦ hzu h.symm⟩
      omega⟩
    have h_inC_iff : ∀ z ∈ P', z ∈ C ↔ z ≠ u := fun z hzP' ↦
      ⟨fun hzC hzu ↦ hAC_disj u (mem_insert_self u _) (hzu ▸ hzC),
       fun hzu ↦ (hAC_cov z hzP').resolve_left fun hzA ↦
         hzu (by rw [hA_eq] at hzA; exact mem_singleton.mp hzA)⟩
    constructor
    · intro hq
      refine ⟨fun hxu ↦ ?_, fun hyu ↦ ?_⟩
      · have hyC : y ∈ C := (h_inC_iff y hyP').mpr (fun hy_eq ↦ hxy (hxu.trans hy_eq.symm))
        rw [hxu] at hq
        exact hAC_nq u (mem_insert_self u _) y hyC hq
      · have hxC : x ∈ C := (h_inC_iff x hxP').mpr (fun hx_eq ↦ hxy (hx_eq.trans hyu.symm))
        rw [hyu, insert_comm x u] at hq
        exact hAC_nq u (mem_insert_self u _) x hxC hq
    · rintro ⟨hxu, hyu⟩
      exact hC_qual x ((h_inC_iff x hxP').mpr hxu) y ((h_inC_iff y hyP').mpr hyu) hxy
  · refine ⟨v, hvP', fun x hxP' y hyP' hxy ↦ ?_⟩
    have hC_eq : C = {v} := eq_singleton_iff_unique_mem.mpr ⟨mem_insert_self v _, fun z hzC ↦ by
      by_contra hzv
      have h2 : 2 ≤ C.card :=
        one_lt_card.mpr ⟨v, mem_insert_self v _, z, hzC, fun h ↦ hzv h.symm⟩
      omega⟩
    have h_inA_iff : ∀ z ∈ P', z ∈ A ↔ z ≠ v := fun z hzP' ↦
      ⟨fun hzA hzv ↦ hAC_disj z hzA (hzv ▸ mem_insert_self v _),
       fun hzv ↦ (hAC_cov z hzP').resolve_right fun hzC ↦
         hzv (by rw [hC_eq] at hzC; exact mem_singleton.mp hzC)⟩
    constructor
    · intro hq
      refine ⟨fun hxv ↦ ?_, fun hyv ↦ ?_⟩
      · have hyA : y ∈ A := (h_inA_iff y hyP').mpr (fun hy_eq ↦ hxy (hxv.trans hy_eq.symm))
        rw [hxv, insert_comm v y] at hq
        exact hAC_nq y hyA v (mem_insert_self v _) hq
      · have hxA : x ∈ A := (h_inA_iff x hxP').mpr (fun hx_eq ↦ hxy (hx_eq.trans hyv.symm))
        rw [hyv] at hq
        exact hAC_nq x hxA v (mem_insert_self v _) hq
    · rintro ⟨hxv, hyv⟩
      exact hA_qual x ((h_inA_iff x hxP').mpr hxv) y ((h_inA_iff y hyP').mpr hyv) hxy

private lemma partner_same_bzx_notMem {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ') (h3 : 3 ∉ omegaSet 4 Γ')
    {P' : Finset Q}
    (hP'_qual : ∀ E ⊆ P', E.card = 3 → E ∈ Γ')
    (hP'_max : ∀ S : Finset Q, 4 ≤ S.card →
      (∀ E ⊆ S, E.card = 3 → E ∈ Γ') → S.card ≤ P'.card)
    (hP'_card : 4 ≤ P'.card)
    {b z u : Q} (hbP' : b ∉ P') (hzP' : z ∉ P') (huP' : u ∈ P') (hzb : z ≠ b)
    (hub_iff : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      (({x, y, b} : Finset Q) ∈ Γ' ↔ x ≠ u ∧ y ≠ u))
    (hwz_iff : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      (({x, y, z} : Finset Q) ∈ Γ' ↔ x ≠ u ∧ y ≠ u)) :
    ∀ x ∈ P'.erase u, ({b, z, x} : Finset Q) ∉ Γ' := by
  have hbzx_same : ∀ x ∈ P'.erase u, ∀ y ∈ P'.erase u,
      (({b, z, x} : Finset Q) ∈ Γ' ↔ ({b, z, y} : Finset Q) ∈ Γ') := by
    intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy]
    · have hxu : x ≠ u := (mem_erase.mp hx).1
      have hyu : y ≠ u := (mem_erase.mp hy).1
      have hxP' : x ∈ P' := mem_of_mem_erase hx
      have hyP' : y ∈ P' := mem_of_mem_erase hy
      have hxb : x ≠ b := fun h ↦ hbP' (h ▸ hxP')
      have hyb : y ≠ b := fun h ↦ hbP' (h ▸ hyP')
      have hxz : x ≠ z := fun h ↦ hzP' (h ▸ hxP')
      have hyz : y ≠ z := fun h ↦ hzP' (h ▸ hyP')
      let T : Finset Q := {b, z, x, y}
      have hT4 : T.card = 4 :=
        card4_of_distinct (Ne.symm hzb) hxb.symm hyb.symm hxz.symm hyz.symm hxy
      have hbxy_q : ({b, x, y} : Finset Q) ∈ Γ' := by
        rw [show ({b, x, y} : Finset Q) = {x, y, b} by ext t; simp; tauto]
        exact (hub_iff x hxP' y hyP' hxy).mpr ⟨hxu, hyu⟩
      have hzxy_q : ({z, x, y} : Finset Q) ∈ Γ' := by
        rw [show ({z, x, y} : Finset Q) = {x, y, z} by ext t; simp; tauto]
        exact (hwz_iff x hxP' y hyP' hxy).mpr ⟨hxu, hyu⟩
      have hT_bxy : ({b, x, y} : Finset Q) ∈ T.powersetCard 3 :=
        mem_powersetCard.mpr ⟨triple_sub_134 b z x y, card3_of_distinct hxb.symm hyb.symm hxy⟩
      have hT_zxy : ({z, x, y} : Finset Q) ∈ T.powersetCard 3 :=
        mem_powersetCard.mpr ⟨triple_sub_234 b z x y, card3_of_distinct hxz.symm hyz.symm hxy⟩
      have hT_bzx : ({b, z, x} : Finset Q) ∈ T.powersetCard 3 :=
        mem_powersetCard.mpr ⟨triple_sub_123 b z x y,
          card3_of_distinct (Ne.symm hzb) hxb.symm hxz.symm⟩
      have hT_bzy : ({b, z, y} : Finset Q) ∈ T.powersetCard 3 :=
        mem_powersetCard.mpr ⟨triple_sub_124 b z x y,
          card3_of_distinct (Ne.symm hzb) hyb.symm hyz.symm⟩
      constructor
      · intro hbzx_q
        have hallT := four_set_mem_of_three_mem hHom h3 hT4 hT_bxy hT_zxy hT_bzx
          (triple_ne_of_notMem (Ne.symm hzb) hxb.symm hyb.symm)
          (triple_ne_of_right_notMem hyb hyz (Ne.symm hxy))
          (triple_ne_of_right_notMem hyb hyz (Ne.symm hxy))
          hbxy_q hzxy_q hbzx_q
        exact hallT {b, z, y} (triple_sub_124 b z x y)
          (card3_of_distinct (Ne.symm hzb) hyb.symm hyz.symm)
      · intro hbzy_q
        have hallT := four_set_mem_of_three_mem hHom h3 hT4 hT_bxy hT_zxy hT_bzy
          (triple_ne_of_notMem (Ne.symm hzb) hxb.symm hyb.symm)
          (triple_ne_of_mid_notMem hxb hxz hxy)
          (triple_ne_of_mid_notMem hxb hxz hxy)
          hbxy_q hzxy_q hbzy_q
        exact hallT {b, z, x} (triple_sub_123 b z x y)
          (card3_of_distinct (Ne.symm hzb) hxb.symm hxz.symm)
  intro x hx hbzx_q
  let S := insert b (insert z (P'.erase u))
  have hz_not : z ∉ P'.erase u := fun h ↦ hzP' (mem_of_mem_erase h)
  have hb_not : b ∉ insert z (P'.erase u) := fun h ↦ by
    rcases mem_insert.mp h with hbz | h'
    · exact hzb hbz.symm
    · exact hbP' (mem_of_mem_erase h')
  have hS_card : S.card = P'.card + 1 := by
    rw [card_insert_of_notMem hb_not, card_insert_of_notMem hz_not, card_erase_of_mem huP']
    omega
  have hS_qual : ∀ E ⊆ S, E.card = 3 → E ∈ Γ' := by
    intro E hES hE3
    by_cases hbE : b ∈ E
    · by_cases hzE : z ∈ E
      · obtain ⟨y, hyE, hyb, hyz⟩ : ∃ y ∈ E, y ≠ b ∧ y ≠ z := by
          have hbe : b ∈ E.erase z := mem_erase.mpr ⟨Ne.symm hzb, hbE⟩
          obtain ⟨y, hy⟩ := card_pos.mp
            (by rw [card_erase_of_mem hbe, card_erase_of_mem hzE, hE3]; decide)
          exact ⟨y, mem_of_mem_erase (mem_of_mem_erase hy),
            (mem_erase.mp hy).1, (mem_erase.mp (mem_of_mem_erase hy)).1⟩
        have hy_er : y ∈ P'.erase u := by
          rcases mem_insert.mp (hES hyE) with h' | h'
          · exact absurd h' hyb
          · rcases mem_insert.mp h' with h'' | h''
            · exact absurd h'' hyz
            · exact h''
        have hEq : E = {b, z, y} := (eq_of_subset_of_card_le
          (triple_subset_of_mems hbE hzE hyE)
          (by rw [hE3, card3_of_distinct (Ne.symm hzb) hyb.symm hyz.symm])).symm
        rw [hEq]
        exact (hbzx_same x hx y hy_er).mp hbzx_q
      · have hsub : E.erase b ⊆ P'.erase u := fun t ht ↦ by
          rcases mem_insert.mp (hES (mem_of_mem_erase ht)) with h' | h'
          · exact absurd h' (mem_erase.mp ht).1
          · rcases mem_insert.mp h' with rfl | h''
            · exact absurd (mem_of_mem_erase ht) hzE
            · exact h''
        obtain ⟨x₁, x₂, hx12, hE_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hbE, hE3])
        have hx₁ : x₁ ∈ P'.erase u := hsub (hE_er ▸ mem_insert_self x₁ _)
        have hx₂ : x₂ ∈ P'.erase u := hsub (hE_er ▸ mem_insert_of_mem (mem_singleton_self x₂))
        have hEq : E = {x₁, x₂, b} := by
          have h1' := insert_erase hbE
          rw [← h1', hE_er]
          ext t; simp only [mem_insert, mem_singleton]; tauto
        rw [hEq]
        exact (hub_iff x₁ (mem_of_mem_erase hx₁) x₂ (mem_of_mem_erase hx₂) hx12).mpr
          ⟨(mem_erase.mp hx₁).1, (mem_erase.mp hx₂).1⟩
    · by_cases hzE : z ∈ E
      · have hsub : E.erase z ⊆ P'.erase u := fun t ht ↦ by
          rcases mem_insert.mp (hES (mem_of_mem_erase ht)) with rfl | h'
          · exact absurd (mem_of_mem_erase ht) hbE
          · rcases mem_insert.mp h' with h'' | h''
            · exact absurd h'' (mem_erase.mp ht).1
            · exact h''
        obtain ⟨x₁, x₂, hx12, hE_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hzE, hE3])
        have hx₁ : x₁ ∈ P'.erase u := hsub (hE_er ▸ mem_insert_self x₁ _)
        have hx₂ : x₂ ∈ P'.erase u := hsub (hE_er ▸ mem_insert_of_mem (mem_singleton_self x₂))
        have hEq : E = {x₁, x₂, z} := by
          have h1' := insert_erase hzE
          rw [← h1', hE_er]
          ext t; simp only [mem_insert, mem_singleton]; tauto
        rw [hEq]
        exact (hwz_iff x₁ (mem_of_mem_erase hx₁) x₂ (mem_of_mem_erase hx₂) hx12).mpr
          ⟨(mem_erase.mp hx₁).1, (mem_erase.mp hx₂).1⟩
      · have hsub : E ⊆ P' := fun t ht ↦ by
          rcases mem_insert.mp (hES ht) with rfl | h'
          · exact absurd ht hbE
          · rcases mem_insert.mp h' with rfl | h''
            · exact absurd ht hzE
            · exact mem_of_mem_erase h''
        exact hP'_qual E hsub hE3
  have hle := hP'_max S (by omega) hS_qual
  omega

private lemma partner_diff_ubz_notMem [Nonempty Q] {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ') (hConn : ∀ p : Q, Γ'.IsEssential p)
    (h3 : 3 ∉ omegaSet 4 Γ') (hrate : (2 : ℝ) / 3 < optimalInfoRate Γ')
    {P' : Finset Q} (hP'_qual : ∀ E ⊆ P', E.card = 3 → E ∈ Γ')
    {b z u w : Q} (hbP' : b ∉ P') (hzP' : z ∉ P') (huP' : u ∈ P') (hwP' : w ∈ P')
    (hzb : z ≠ b) (hzu : z ≠ u) (hwu : w ≠ u)
    (hub_iff : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      (({x, y, b} : Finset Q) ∈ Γ' ↔ x ≠ u ∧ y ≠ u))
    (hwz_iff : ∀ x ∈ P', ∀ y ∈ P', x ≠ y →
      (({x, y, z} : Finset Q) ∈ Γ' ↔ x ≠ w ∧ y ≠ w))
    (hP'_card : 4 ≤ P'.card) :
    ({u, b, z} : Finset Q) ∉ Γ' := by
  have hub_ne : u ≠ b := fun h ↦ hbP' (h ▸ huP')
  have huz_ne : u ≠ z := Ne.symm hzu
  have hwu_mem : w ∈ P'.erase u := mem_erase.mpr ⟨hwu, hwP'⟩
  obtain ⟨x, hx⟩ := card_pos.mp
    (by rw [card_erase_of_mem hwu_mem, card_erase_of_mem huP']; omega :
      0 < ((P'.erase u).erase w).card)
  have hxw : x ≠ w := (mem_erase.mp hx).1
  have hxu : x ≠ u := (mem_erase.mp (mem_of_mem_erase hx)).1
  have hxP' : x ∈ P' := mem_of_mem_erase (mem_of_mem_erase hx)
  have hxb : x ≠ b := fun h ↦ hbP' (h ▸ hxP')
  have hxz : x ≠ z := fun h ↦ hzP' (h ▸ hxP')
  have hwb : w ≠ b := fun h ↦ hbP' (h ▸ hwP')
  have hwz : w ≠ z := fun h ↦ hzP' (h ▸ hwP')
  intro hubz_q
  let T : Finset Q := {u, b, z, x}
  have hT4 : T.card = 4 :=
    card4_of_distinct hub_ne huz_ne hxu.symm (Ne.symm hzb) hxb.symm hxz.symm
  have huzx_q : ({u, z, x} : Finset Q) ∈ Γ' := by
    rw [show ({u, z, x} : Finset Q) = {u, x, z} by ext t; simp; tauto]
    exact (hwz_iff u huP' x hxP' hxu.symm).mpr ⟨Ne.symm hwu, hxw⟩
  have hubx_nq : ({u, b, x} : Finset Q) ∉ Γ' := fun hq ↦
    ((hub_iff u huP' x hxP' hxu.symm).mp (by rwa [show ({u, x, b} : Finset Q) =
      {u, b, x} by ext t; simp; tauto])).1 rfl
  have hbzx_nq : ({b, z, x} : Finset Q) ∉ Γ' :=
    four_set_notMem_of_two_mem_one_notMem hHom h3 hT4
      (mem_powersetCard.mpr ⟨triple_sub_123 u b z x,
        card3_of_distinct hub_ne huz_ne (Ne.symm hzb)⟩)
      (mem_powersetCard.mpr ⟨triple_sub_134 u b z x,
        card3_of_distinct huz_ne hxu.symm hxz.symm⟩)
      (mem_powersetCard.mpr ⟨triple_sub_124 u b z x,
        card3_of_distinct hub_ne hxu.symm hxb.symm⟩)
      (mem_powersetCard.mpr ⟨triple_sub_234 u b z x,
        card3_of_distinct (Ne.symm hzb) hxb.symm hxz.symm⟩)
      (triple_ne_of_mid_notMem hub_ne.symm (Ne.symm hzb) hxb.symm)
      (triple_ne_of_notMem hub_ne huz_ne hxu.symm)
      (triple_ne_of_notMem hub_ne huz_ne hxu.symm)
      hubz_q huzx_q hubx_nq
  let p := tuple5Explicit u w x b z
  have hp : Function.Injective p := tuple5Explicit_injective
    (Ne.symm hwu) hxu.symm hub_ne huz_ne hxw.symm hwb hwz hxb hxz (Ne.symm hzb)
  have huwx_q : ({u, w, x} : Finset Q) ∈ Γ' :=
    hP'_qual {u, w, x} (triple_subset_of_mems huP' hwP' hxP')
      (card3_of_distinct (Ne.symm hwu) hxu.symm hxw.symm)
  have hxbz_nq : ({x, b, z} : Finset Q) ∉ Γ' := by
    rw [show ({x, b, z} : Finset Q) = {b, z, x} by ext t; simp; tauto]
    exact hbzx_nq
  have hrate_le : optimalInfoRate Γ' ≤ (2 : ℝ) / 3 := by
    refine rate_le_two_thirds_of_mul hConn fun scheme ↦ ?_
    have hbnd := obstructionH6_mul_secret_le scheme hHom hp huwx_q
      ((hub_iff w hwP' x hxP' hxw.symm).mpr ⟨hwu, hxu⟩)
      ((hwz_iff u huP' x hxP' hxu.symm).mpr ⟨Ne.symm hwu, hxw⟩)
      (fun hq ↦ ((hub_iff u huP' x hxP' hxu.symm).mp hq).1 rfl) hxbz_nq
    change 3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares {u}) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares {w}) scheme.prob at hbnd
    have hs0 := shannonEntropy_subsetShares_singleton_le scheme u
    have hs1 := shannonEntropy_subsetShares_singleton_le scheme w
    linarith
  linarith

private lemma equiv_of_partner_notMem {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ') (h1 : 1 ∉ omegaSet 4 Γ')
    {u b : Q} (hub_ne : u ≠ b) (h_ubz_nq : ∀ z : Q, ({u, b, z} : Finset Q) ∉ Γ') :
    EquivParticipant Γ' b u := by
  refine Or.inr ⟨Ne.symm hub_ne, ?_, ?_⟩
  · intro M hM ⟨hbM, huM⟩
    have hM3 : M.card = 3 := hHom M hM
    have hbu_er : b ∈ M.erase u := mem_erase.mpr ⟨Ne.symm hub_ne, hbM⟩
    have hc1 : ((M.erase u).erase b).card = 1 := by
      rw [card_erase_of_mem hbu_er, card_erase_of_mem huM, hM3]
    obtain ⟨z, hz⟩ := card_eq_one.mp hc1
    have hz_mem : z ∈ (M.erase u).erase b := hz ▸ mem_singleton_self z
    have hzb : z ≠ b := (mem_erase.mp hz_mem).1
    have hzu : z ≠ u := (mem_erase.mp (mem_of_mem_erase hz_mem)).1
    have hzM : z ∈ M := mem_of_mem_erase (mem_of_mem_erase hz_mem)
    have hMeq : M = {u, b, z} := (eq_of_subset_of_card_le
      (triple_subset_of_mems huM hbM hzM)
      (by rw [hM3, card3_of_distinct hub_ne hzu.symm hzb.symm])).symm
    exact h_ubz_nq z (hMeq ▸ ((Γ'.mem_minimalAuthorized M).mp hM).1)
  · intro A hbA huA
    by_cases hA2 : A.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hA2
      have hxb : x ≠ b := fun h ↦ hbA (h ▸ mem_insert_self x _)
      have hyb : y ≠ b := fun h ↦ hbA (h ▸ mem_insert_of_mem (mem_singleton_self y))
      have hxu : x ≠ u := fun h ↦ huA (h ▸ mem_insert_self x _)
      have hyu : y ≠ u := fun h ↦ huA (h ▸ mem_insert_of_mem (mem_singleton_self y))
      have hcb : (insert b ({x, y} : Finset Q)).card = 3 :=
        card3_of_distinct hxb.symm hyb.symm hxy
      have hcu : (insert u ({x, y} : Finset Q)).card = 3 :=
        card3_of_distinct hxu.symm hyu.symm hxy
      rw [hHom.mem_minimalAuthorized_iff_of_card_eq hcb,
        hHom.mem_minimalAuthorized_iff_of_card_eq hcu]
      let T : Finset Q := {u, b, x, y}
      have hT4 : T.card = 4 :=
        card4_of_distinct hub_ne hxu.symm hyu.symm hxb.symm hyb.symm hxy
      exact four_set_mem_iff_of_two_notMem hHom h1 hT4
        (mem_powersetCard.mpr ⟨triple_sub_123 u b x y,
          card3_of_distinct hub_ne hxu.symm hxb.symm⟩)
        (mem_powersetCard.mpr ⟨triple_sub_124 u b x y,
          card3_of_distinct hub_ne hyu.symm hyb.symm⟩)
        (mem_powersetCard.mpr ⟨triple_sub_234 u b x y, hcb⟩)
        (mem_powersetCard.mpr ⟨triple_sub_134 u b x y, hcu⟩)
        (triple_ne_of_right_notMem hxu hxb hxy)
        (triple_ne_of_mid_notMem hub_ne.symm hxb.symm hyb.symm)
        (triple_ne_of_mid_notMem hub_ne.symm hxb.symm hyb.symm)
        (triple_ne_of_notMem hub_ne hxu.symm hyu.symm)
        (triple_ne_of_notMem hub_ne hxu.symm hyu.symm)
        (h_ubz_nq x) (h_ubz_nq y)
    · exact iff_of_false
        (fun hm ↦ hA2 (by have := hHom _ hm; rw [card_insert_of_notMem hbA] at this; omega))
        (fun hm ↦ hA2 (by have := hHom _ hm; rw [card_insert_of_notMem huA] at this; omega))

/-- Case `k = 3` of the threshold characterization: a connected, reduced `3`-homogeneous access
structure `Γ'` with $1, 3 \notin \Omega(4, \Gamma')$, $4 \in \Omega(4, \Gamma')$, and
$\rho^*(\Gamma') > \frac{2}{3}$ is $(3, n)$-threshold. -/
theorem threshold_of_k_eq_three {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 3 Γ') (hConn : ∀ p : Q, Γ'.IsEssential p)
    (hRed : IsReducedAccessStructure Γ')
    (h1 : 1 ∉ omegaSet 4 Γ') (h3 : 3 ∉ omegaSet 4 Γ') (h4 : 4 ∈ omegaSet 4 Γ')
    (hrate : (2 : ℝ) / 3 < optimalInfoRate Γ') :
    Γ' = AccessStructure.threshold Q 3 := by
  classical
  let goodSets : Finset (Finset Q) :=
    univ.powerset.filter fun S ↦ 4 ≤ S.card ∧ ∀ E ⊆ S, E.card = 3 → E ∈ Γ'
  have hgood_ne : goodSets.Nonempty := by
    obtain ⟨S₀, hS₀4, hw₀⟩ := mem_omegaSet_iff.mp h4
    exact ⟨S₀, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S₀), le_of_eq hS₀4.symm,
      (hHom.wCount_eq_succ_iff hS₀4).mp hw₀⟩⟩
  obtain ⟨P', hP'_mem, hP'_max_mem⟩ := Finset.exists_max_image goodSets Finset.card hgood_ne
  have hP'_card : 4 ≤ P'.card := (mem_filter.mp hP'_mem).2.1
  have hP'_qual : ∀ E ⊆ P', E.card = 3 → E ∈ Γ' := (mem_filter.mp hP'_mem).2.2
  have hP'_max : ∀ S : Finset Q, 4 ≤ S.card →
      (∀ E ⊆ S, E.card = 3 → E ∈ Γ') → S.card ≤ P'.card := fun S hS4 hSq ↦
    hP'_max_mem S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS4, hSq⟩)
  obtain ⟨q₀, _⟩ := card_pos.mp (by omega : 0 < P'.card)
  have : Nonempty Q := ⟨q₀⟩
  have hP'_univ : P' = univ := by
    by_contra hne
    obtain ⟨b, _, hbP'⟩ := exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne)
    obtain ⟨u, huP', hub_iff⟩ :=
      maximal_threshold_partner hHom hConn h1 h3 hrate hP'_qual hP'_max hP'_card hbP'
    have hub_ne : u ≠ b := fun h ↦ hbP' (h ▸ huP')
    have h_ubz_nq : ∀ z : Q, ({u, b, z} : Finset Q) ∉ Γ' := by
      intro z
      by_cases hzu : z = u
      · rw [hzu, show ({u, b, u} : Finset Q) = {u, b} by ext t; simp; tauto]
        exact hHom.card_lt_notMem (by
          calc ({u, b} : Finset Q).card ≤ 2 := card_le_two
            _ < 3 := by decide)
      · by_cases hzb : z = b
        · rw [hzb, show ({u, b, b} : Finset Q) = {u, b} by ext t; simp]
          exact hHom.card_lt_notMem (by
            calc ({u, b} : Finset Q).card ≤ 2 := card_le_two
              _ < 3 := by decide)
        · by_cases hzP' : z ∈ P'
          · intro hq
            rw [show ({u, b, z} : Finset Q) = {u, z, b} by ext t; simp; tauto] at hq
            exact ((hub_iff u huP' z hzP' (Ne.symm hzu)).mp hq).1 rfl
          · obtain ⟨w, hwP', hwz_iff⟩ :=
              maximal_threshold_partner hHom hConn h1 h3 hrate hP'_qual hP'_max hP'_card hzP'
            have huz_ne : u ≠ z := Ne.symm hzu
            by_cases hwu : w = u
            · rw [hwu] at hwz_iff
              have hbzx_nq := partner_same_bzx_notMem hHom h3 hP'_qual hP'_max hP'_card
                hbP' hzP' huP' hzb hub_iff hwz_iff
              obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem huP']; omega :
                0 < (P'.erase u).card)
              have hxu : x ≠ u := (mem_erase.mp hx).1
              have hxP' : x ∈ P' := mem_of_mem_erase hx
              have hxb : x ≠ b := fun h ↦ hbP' (h ▸ hxP')
              have hxz : x ≠ z := fun h ↦ hzP' (h ▸ hxP')
              let T : Finset Q := {u, b, z, x}
              have hT4 : T.card = 4 :=
                card4_of_distinct hub_ne huz_ne hxu.symm (Ne.symm hzb) hxb.symm hxz.symm
              have hubx_nq : ({u, b, x} : Finset Q) ∉ Γ' := fun hq ↦
                ((hub_iff u huP' x hxP' hxu.symm).mp (by rwa [show ({u, x, b} : Finset Q) =
                  {u, b, x} by ext t; simp; tauto])).1 rfl
              have huzx_nq : ({u, z, x} : Finset Q) ∉ Γ' := fun hq ↦
                ((hwz_iff u huP' x hxP' hxu.symm).mp (by rwa [show ({u, x, z} : Finset Q) =
                  {u, z, x} by ext t; simp; tauto])).1 rfl
              intro hubz_q
              have hbzx_q : ({b, z, x} : Finset Q) ∈ Γ' :=
                four_set_mem_of_one_mem_two_notMem hHom h1 hT4
                  (mem_powersetCard.mpr ⟨triple_sub_123 u b z x,
                    card3_of_distinct hub_ne huz_ne (Ne.symm hzb)⟩)
                  (mem_powersetCard.mpr ⟨triple_sub_124 u b z x,
                    card3_of_distinct hub_ne hxu.symm hxb.symm⟩)
                  (mem_powersetCard.mpr ⟨triple_sub_134 u b z x,
                    card3_of_distinct huz_ne hxu.symm hxz.symm⟩)
                  (mem_powersetCard.mpr ⟨triple_sub_234 u b z x,
                    card3_of_distinct (Ne.symm hzb) hxb.symm hxz.symm⟩)
                  (triple_ne_of_mid_notMem hub_ne.symm (Ne.symm hzb) hxb.symm)
                  (triple_ne_of_notMem hub_ne huz_ne hxu.symm)
                  (triple_ne_of_notMem hub_ne huz_ne hxu.symm)
                  hubz_q hubx_nq huzx_nq
              exact hbzx_nq x hx hbzx_q
            · exact partner_diff_ubz_notMem hHom hConn h3 hrate hP'_qual
                hbP' hzP' huP' hwP' hzb hzu hwu hub_iff hwz_iff hP'_card
    exact hbP' (hRed b u (equiv_of_partner_notMem hHom h1 hub_ne h_ubz_nq) ▸ huP')
  rw [eq_threshold_iff]
  intro A
  constructor
  · intro hA
    by_contra hlt
    exact hHom.card_lt_notMem (by omega) hA
  · intro hA3
    obtain ⟨E, hEA, hE3⟩ := exists_subset_card_eq hA3
    exact Γ'.mono hEA (hP'_qual E (hP'_univ ▸ subset_univ E) hE3)

end ThresholdK3

end Papers.arxiv_2309_07479
