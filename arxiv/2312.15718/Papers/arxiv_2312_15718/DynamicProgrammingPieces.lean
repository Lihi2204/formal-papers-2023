module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.Defs
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Piecewise Quadratic Complexity Bounds and DP Piece Foundations

Elementary `abab`-free Davenport–Schinzel order-2 bound (`ds2_length_le`), continuous-domain
interval-partitioning machinery (`ordConnected_quad_min_pieces_split_zero_le`), and foundational
dynamic programming objectives (`omegaTerm`, `dpFullObj`, `dpPrefixObj`, `dpH`, `dpP`) used in
Section 3.3 of Wu–Pan–Yang (`arXiv:2312.15718v1`).

## Main declarations

- `Papers.arxiv_2312_15718.ds2_length_le`
- `Papers.arxiv_2312_15718.quad_no_max_three`
- `Papers.arxiv_2312_15718.ordConnected_piece_partition_of_ds2`
- `Papers.arxiv_2312_15718.ordConnected_quad_min_pieces_le`
- `Papers.arxiv_2312_15718.disjoint_piece_partition_append`
- `Papers.arxiv_2312_15718.ordConnected_quad_min_pieces_split_zero_le`
- `Papers.arxiv_2312_15718.omegaTerm`, `dpFullObj`, `mem_proxMap_fused_iff_isMinOn`,
  `prefixVec`, `dpPrefixObj`, `dpH`, `dpH_attained`, `dpP`

## Source correspondence

Formalizes the combinatorial piece-counting argument underlying Lemma `\ref{lemma-pieceofPs}`
(Lemma 3.4) and the DP problem formulation `\eqref{fusedl0-prox}`–`\eqref{Ps-fun}` of
compiled Section 3.3 (`\label{sec3.2}`, `main.tex:361-545`) without external
Davenport–Schinzel axioms.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2312_15718

/-! ### 1. Elementary `abab`-Free Davenport–Schinzel Order-2 Bound -/

private lemma split_first_mem {α : Type*} {a : α} {L : List α} (ha : a ∈ L) :
    ∃ L₁ L₂ : List α, L = L₁ ++ a :: L₂ ∧ a ∉ L₁ := by
  classical
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], xs, rfl, by simp⟩
    · rcases List.mem_cons.mp ha with rfl | hxs
      · exact (hxa rfl).elim
      · obtain ⟨L₁, L₂, heq, hnot⟩ := ih hxs
        exact ⟨x :: L₁, L₂, by rw [heq]; rfl, by simp [Ne.symm hxa, hnot]⟩

private lemma idxOf_append_notMem {α : Type*} [DecidableEq α] {a : α} {L₁ L₂ : List α}
    (ha : a ∉ L₁) : (L₁ ++ a :: L₂).idxOf a = L₁.length := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    have hxa : x ≠ a := fun h ↦ ha (by simp [h])
    have hxs : a ∉ xs := fun h ↦ ha (by simp [h])
    rw [List.cons_append, List.idxOf_cons_ne _ hxa, ih hxs, List.length_cons]

private lemma idxOf_gt_of_notMem {α : Type*} [DecidableEq α] {a b : α} (hab : b ≠ a)
    {L₁ L₂ : List α} (hb : b ∉ L₁) : L₁.length < (L₁ ++ a :: L₂).idxOf b := by
  induction L₁ with
  | nil =>
    rw [List.nil_append, List.idxOf_cons_ne _ hab.symm, List.length_nil]
    exact Nat.succ_pos _
  | cons x xs ih =>
    have hxb : x ≠ b := fun h ↦ hb (by simp [h])
    have hxs : b ∉ xs := fun h ↦ hb (by simp [h])
    rw [List.cons_append, List.idxOf_cons_ne _ hxb, List.length_cons]
    exact Nat.succ_lt_succ (ih hxs)

private lemma list_sublist_of_sublist_sublist {α : Type*} {L₁ L₂ M₁ M₂ : List α}
    (h1 : List.Sublist L₁ M₁) (h2 : List.Sublist L₂ M₂) :
    List.Sublist (L₁ ++ L₂) (M₁ ++ M₂) :=
  List.Sublist.append h1 h2

/-- Elementary Davenport–Schinzel order-2 bound: any adjacent-distinct list over `S : Finset α`
avoiding alternating length-4 sublists `[a, b, a, b]` (`a ≠ b`) has length at most
`2 * S.card - 1`. -/
theorem ds2_length_le {α : Type*} (S : Finset α) (L : List α)
    (hsub : ∀ x ∈ L, x ∈ S)
    (hchain : L.IsChain (· ≠ ·))
    (habab : ∀ a b : α, a ≠ b → ¬ [a, b, a, b].Sublist L) :
    L.length ≤ 2 * S.card - 1 := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset α, S.card = n → ∀ L : List α,
      (∀ x ∈ L, x ∈ S) → L.IsChain (· ≠ ·) →
      (∀ a b : α, a ≠ b → ¬ [a, b, a, b].Sublist L) → L.length ≤ 2 * S.card - 1 from
    h S.card S rfl L hsub hchain habab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard L hsub hchain habab
    cases L with
    | nil => simp
    | cons x₀ xs =>
      have hne : (x₀ :: xs).toFinset.Nonempty := ⟨x₀, by simp⟩
      obtain ⟨a, ha_fin, ha_max⟩ :=
        (x₀ :: xs).toFinset.exists_max_image (fun y ↦ (x₀ :: xs).idxOf y) hne
      have ha_mem : a ∈ x₀ :: xs := List.mem_toFinset.mp ha_fin
      have ha_S : a ∈ S := hsub a ha_mem
      obtain ⟨L₁, L₂, hL, haL₁⟩ := split_first_mem ha_mem
      have hidx_a : (x₀ :: xs).idxOf a = L₁.length := by
        rw [hL]; exact idxOf_append_notMem haL₁
      have haL₂ : a ∉ L₂ := by
        intro ha2
        rcases L₂ with _ | ⟨b, L₂'⟩
        · simp at ha2
        · have hL' : x₀ :: xs = L₁ ++ a :: b :: L₂' := hL
          have hchain' : (L₁ ++ a :: b :: L₂').IsChain (· ≠ ·) := hL' ▸ hchain
          have hab : a ≠ b := (List.isChain_append_cons_cons.mp hchain').2.1
          have ha_tail : a ∈ L₂' := by
            rcases List.mem_cons.mp ha2 with rfl | hmem
            · exact (hab rfl).elim
            · exact hmem
          have hb_mem : b ∈ x₀ :: xs := by rw [hL']; simp
          have hb_le : (x₀ :: xs).idxOf b ≤ L₁.length := by
            rw [← hidx_a]
            exact ha_max b (List.mem_toFinset.mpr hb_mem)
          have hbL₁ : b ∈ L₁ := by
            by_contra hbnot
            have hlt : L₁.length < (x₀ :: xs).idxOf b := by
              rw [hL']; exact idxOf_gt_of_notMem hab.symm hbnot
            omega
          have hsub_bL₁ : List.Sublist [b] L₁ := List.singleton_sublist.mpr hbL₁
          have hsub_aL₂ : List.Sublist [a] L₂' := List.singleton_sublist.mpr ha_tail
          have hsub_4 : List.Sublist [b, a, b, a] (x₀ :: xs) := by
            rw [hL']
            have hmid : List.Sublist ([a, b] ++ [a]) (a :: b :: L₂') := by
              simpa using List.Sublist.cons_cons a (List.Sublist.cons_cons b hsub_aL₂)
            simpa [List.append_assoc] using list_sublist_of_sublist_sublist hsub_bL₁ hmid
          exact habab b a hab.symm hsub_4
      let S' := S.erase a
      have hS'_card : S'.card = n - 1 := by
        rw [← hcard, Finset.card_erase_of_mem ha_S]
      have hS'_lt : S'.card < n := by
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha_S⟩
        omega
      have ih_S' : ∀ L' : List α, List.Sublist L' (x₀ :: xs) → (∀ y ∈ L', y ∈ S') →
          L'.IsChain (· ≠ ·) → L'.length ≤ 2 * S'.card - 1 := by
        intro L' hsubL' hmemL' hchainL'
        have habab' : ∀ u v : α, u ≠ v → ¬ [u, v, u, v].Sublist L' := fun u v huv hsub4 ↦
          habab u v huv (hsub4.trans hsubL')
        exact ih S'.card hS'_lt S' rfl L' hmemL' hchainL' habab'
      have hL₁_sub : ∀ y ∈ L₁, y ∈ S' := fun y hy ↦ by
        refine Finset.mem_erase.mpr ⟨fun hya ↦ haL₁ (hya ▸ hy), hsub y ?_⟩
        rw [hL]; simp [hy]
      have hL₂_sub : ∀ y ∈ L₂, y ∈ S' := fun y hy ↦ by
        refine Finset.mem_erase.mpr ⟨fun hya ↦ haL₂ (hya ▸ hy), hsub y ?_⟩
        rw [hL]; simp [hy]
      have hchain_split := List.isChain_split.mp (hL ▸ hchain)
      rcases L₁.eq_nil_or_concat with rfl | ⟨l₁, y₁, hL₁_eq⟩
      · have hL₂_sublist : List.Sublist L₂ (x₀ :: xs) := by rw [hL]; simp
        have hL₂_chain : L₂.IsChain (· ≠ ·) := hchain_split.2.tail
        have hle := ih_S' L₂ hL₂_sublist hL₂_sub hL₂_chain
        have hlen : (x₀ :: xs).length = L₂.length + 1 := by rw [hL]; simp
        omega
      · rw [List.concat_eq_append] at hL₁_eq
        rcases L₂ with _ | ⟨y₂, l₂⟩
        · have hL₁_sublist : List.Sublist L₁ (x₀ :: xs) := by
            rw [hL]
            exact List.sublist_append_left L₁ [a]
          have hL₁_chain : L₁.IsChain (· ≠ ·) := by
            have hca : (l₁ ++ y₁ :: [a]).IsChain (· ≠ ·) := by
              simpa [hL₁_eq, List.append_assoc] using hchain_split.1
            rw [hL₁_eq]
            exact (List.isChain_append_cons_cons.mp hca).1
          have hle := ih_S' L₁ hL₁_sublist hL₁_sub hL₁_chain
          have hlen : (x₀ :: xs).length = L₁.length + 1 := by rw [hL]; simp
          omega
        · have hS_ge2 : 2 ≤ S.card := by
            have hy₁_mem : y₁ ∈ S' := hL₁_sub y₁ (by rw [hL₁_eq]; simp)
            have hS'_pos : 1 ≤ S'.card := Finset.card_pos.mpr ⟨y₁, hy₁_mem⟩
            have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha_S⟩
            omega
          have hL₁_chain_a : (l₁ ++ [y₁, a]).IsChain (· ≠ ·) := by
            simpa [hL₁_eq, List.append_assoc] using hchain_split.1
          have hL₁_chain_y₁ : (l₁ ++ [y₁]).IsChain (· ≠ ·) :=
            (List.isChain_append_cons_cons.mp hL₁_chain_a).1
          have hL₂_chain : (y₂ :: l₂).IsChain (· ≠ ·) := hchain_split.2.tail
          by_cases hy : y₁ = y₂
          · subst y₂
            let L' := l₁ ++ y₁ :: l₂
            have hL'_sublist : List.Sublist L' (x₀ :: xs) := by
              rw [hL, hL₁_eq]
              simp [L', List.append_assoc]
            have hL'_mem : ∀ u ∈ L', u ∈ S' := fun u hu' ↦ by
              rcases List.mem_append.mp hu' with hu1 | hu2
              · exact hL₁_sub u (by rw [hL₁_eq]; exact List.mem_append_left [y₁] hu1)
              · rcases List.mem_cons.mp hu2 with hu_eq | hu2'
                · rw [hu_eq]; exact hL₁_sub y₁ (by rw [hL₁_eq]; simp)
                · exact hL₂_sub u (List.mem_cons_of_mem y₁ hu2')
            have hL'_chain : L'.IsChain (· ≠ ·) := by
              rcases l₂ with _ | ⟨z, l₂'⟩
              · simpa [L'] using hL₁_chain_y₁
              · have hyz : y₁ ≠ z := (List.isChain_cons_cons.mp hL₂_chain).1
                have hzchain : (z :: l₂').IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hL₂_chain).2
                exact List.isChain_append_cons_cons.mpr ⟨hL₁_chain_y₁, hyz, hzchain⟩
            have hle := ih_S' L' hL'_sublist hL'_mem hL'_chain
            have hlen : (x₀ :: xs).length = L'.length + 2 := by
              rw [hL, hL₁_eq]
              simp [L', List.length_append]
              omega
            omega
          · let L' := l₁ ++ y₁ :: y₂ :: l₂
            have hL'_sublist : List.Sublist L' (x₀ :: xs) := by
              rw [hL, hL₁_eq]
              simp [L', List.append_assoc]
            have hL'_mem : ∀ u ∈ L', u ∈ S' := fun u hu' ↦ by
              rcases List.mem_append.mp hu' with hu1 | hu2
              · exact hL₁_sub u (by rw [hL₁_eq]; exact List.mem_append_left [y₁] hu1)
              · rcases List.mem_cons.mp hu2 with hu_eq | hu2'
                · rw [hu_eq]; exact hL₁_sub y₁ (by rw [hL₁_eq]; simp)
                · exact hL₂_sub u hu2'
            have hL'_chain : L'.IsChain (· ≠ ·) :=
              List.isChain_append_cons_cons.mpr ⟨hL₁_chain_y₁, hy, hL₂_chain⟩
            have hle := ih_S' L' hL'_sublist hL'_mem hL'_chain
            have hlen : (x₀ :: xs).length = L'.length + 1 := by
              rw [hL, hL₁_eq]
              simp [L', List.length_append]
              omega
            omega

/-! ### 2. Continuous `OrdConnected` Piece Partitioning -/

/-- A convex quadratic `a * α^2 + b * α + c` (`0 ≤ a`) cannot be nonpositive at `α₁ < α₃` and
strictly positive at an intermediate point `α₂ ∈ (α₁, α₃)`. -/
theorem quad_no_max_three {a b c α₁ α₂ α₃ : ℝ} (ha : 0 ≤ a)
    (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    (h1 : a * α₁ ^ 2 + b * α₁ + c ≤ 0)
    (h2 : 0 < a * α₂ ^ 2 + b * α₂ + c)
    (h3 : a * α₃ ^ 2 + b * α₃ + c ≤ 0) : False := by
  have hid : (α₃ - α₁) * (a * α₂ ^ 2 + b * α₂ + c) =
      (α₃ - α₂) * (a * α₁ ^ 2 + b * α₁ + c) + (α₂ - α₁) * (a * α₃ ^ 2 + b * α₃ + c) -
        a * (α₃ - α₁) * (α₂ - α₁) * (α₃ - α₂) := by ring
  have hpos1 : 0 < α₃ - α₁ := by linarith
  have hpos2 : 0 < α₂ - α₁ := by linarith
  have hpos3 : 0 < α₃ - α₂ := by linarith
  have hL : 0 < (α₃ - α₁) * (a * α₂ ^ 2 + b * α₂ + c) := mul_pos hpos1 h2
  have hR1 : (α₃ - α₂) * (a * α₁ ^ 2 + b * α₁ + c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos3.le h1
  have hR2 : (α₂ - α₁) * (a * α₃ ^ 2 + b * α₃ + c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos2.le h3
  have hR3 : 0 ≤ a * (α₃ - α₁) * (α₂ - α₁) * (α₃ - α₂) := by positivity
  linarith

private def SamePiece {α : Type*} (T : Set ℝ) (iStar : ℝ → α) (x y : ℝ) : Prop :=
  x ∈ T ∧ y ∈ T ∧ ∀ z ∈ Set.Icc (min x y) (max x y), z ∈ T ∧ iStar z = iStar x

private lemma samePiece_equivalence {α : Type*} (T : Set ℝ) (iStar : ℝ → α) :
    Equivalence (fun x y : {r : ℝ // r ∈ T} ↦ SamePiece T iStar x.1 y.1) where
  refl x := ⟨x.2, x.2, fun z hz ↦ by
    have hzx : z = x.1 := by
      have : z ∈ Set.Icc x.1 x.1 := by simpa using hz
      exact le_antisymm this.2 this.1
    subst hzx
    exact ⟨x.2, rfl⟩⟩
  symm {x y} h := ⟨h.2.1, h.1, fun z hz ↦ by
    have hz' : z ∈ Set.Icc (min x.1 y.1) (max x.1 y.1) := by
      rwa [min_comm, max_comm] at hz
    have hzx := h.2.2 z hz'
    have hyx : iStar y.1 = iStar x.1 :=
      (h.2.2 y.1 ⟨min_le_right x.1 y.1, le_max_right x.1 y.1⟩).2
    exact ⟨hzx.1, hzx.2.trans hyx.symm⟩⟩
  trans {x y w} hxy hyw := ⟨hxy.1, hyw.2.1, fun z hz ↦ by
    have hyx : iStar y.1 = iStar x.1 :=
      (hxy.2.2 y.1 ⟨min_le_right x.1 y.1, le_max_right x.1 y.1⟩).2
    rcases le_total z y.1 with hzy | hyz
    · by_cases hxz : x.1 ≤ z
      · exact hxy.2.2 z ⟨(min_le_left x.1 y.1).trans hxz, hzy.trans (le_max_right x.1 y.1)⟩
      · have hzx : z < x.1 := lt_of_not_ge hxz
        have hwz : w.1 ≤ z := by
          rcases min_le_iff.mp hz.1 with h1 | h2
          · exact absurd hzx (not_lt.mpr h1)
          · exact h2
        have hzw := hyw.2.2 z ⟨(min_le_right y.1 w.1).trans hwz, hzy.trans (le_max_left y.1 w.1)⟩
        exact ⟨hzw.1, hzw.2.trans hyx⟩
    · by_cases hzx : z ≤ x.1
      · exact hxy.2.2 z ⟨(min_le_right x.1 y.1).trans hyz, hzx.trans (le_max_left x.1 y.1)⟩
      · have hxz : x.1 < z := lt_of_not_ge hzx
        have hzw_le : z ≤ w.1 := by
          rcases le_max_iff.mp hz.2 with h1 | h2
          · exact absurd hxz (not_lt.mpr h1)
          · exact h2
        have hzw := hyw.2.2 z
          ⟨(min_le_left y.1 w.1).trans hyz, hzw_le.trans (le_max_right y.1 w.1)⟩
        exact ⟨hzw.1, hzw.2.trans hyx⟩⟩

private lemma refine_strictChain {α : Type*} (T : Set ℝ) (hT : T.OrdConnected) (iStar : ℝ → α)
    (xs : List ℝ) (hxsT : ∀ x ∈ xs, x ∈ T) (hxsLT : xs.IsChain (· < ·))
    (hnotSame : ∀ ⦃a b l₁ l₂⦄, xs = l₁ ++ a :: b :: l₂ → ¬ SamePiece T iStar a b) :
    ∃ ys : List ℝ,
      xs.length ≤ ys.length ∧
      (∀ y ∈ ys, y ∈ T) ∧
      ys.IsChain (· < ·) ∧
      (ys.map iStar).IsChain (· ≠ ·) ∧
      (∀ x l, xs = x :: l → ∃ l', ys = x :: l') := by
  classical
  induction xs with
  | nil => exact ⟨[], le_rfl, by simp, .nil, .nil, fun x l h ↦ by cases h⟩
  | cons x rest ih =>
    rcases rest with _ | ⟨y, tail⟩
    · exact ⟨[x], le_rfl, hxsT, .singleton _, .singleton _, fun x' l h ↦ by
        cases h; exact ⟨[], rfl⟩⟩
    · have hrestT : ∀ z ∈ y :: tail, z ∈ T := fun z hz ↦ hxsT z (by simp [hz])
      have hrestLT : (y :: tail).IsChain (· < ·) := hxsLT.tail
      have hrestNS : ∀ ⦃a b l₁ l₂⦄, y :: tail = l₁ ++ a :: b :: l₂ → ¬ SamePiece T iStar a b :=
        fun a b l₁ l₂ heq ↦ hnotSame (l₁ := x :: l₁) (l₂ := l₂) (by rw [heq]; rfl)
      obtain ⟨ys', hlen', hys'T, hys'LT, hys'Ne, hys'Head⟩ := ih hrestT hrestLT hrestNS
      obtain ⟨tail', hys_eq⟩ := hys'Head y tail rfl
      subst hys_eq
      have hxy : x < y := (List.isChain_cons_cons.mp hxsLT).1
      have hxT : x ∈ T := hxsT x (by simp)
      have hyT : y ∈ T := hxsT y (by simp)
      have hns : ¬ SamePiece T iStar x y := hnotSame (l₁ := []) rfl
      by_cases hij : iStar x = iStar y
      · have hex : ∃ z ∈ Set.Icc x y, iStar z ≠ iStar x := by
          by_contra hall
          push Not at hall
          apply hns
          refine ⟨hxT, hyT, fun z hz ↦ ?_⟩
          have hz' : z ∈ Set.Icc x y := by simpa [min_eq_left hxy.le, max_eq_right hxy.le] using hz
          exact ⟨hT.out hxT hyT hz', hall z hz'⟩
        obtain ⟨z, hzIcc, hz_ne⟩ := hex
        have hxz : x < z := lt_of_le_of_ne hzIcc.1 fun h ↦ hz_ne (h ▸ rfl)
        have hzy : z < y := lt_of_le_of_ne hzIcc.2 fun h ↦ hz_ne (h ▸ hij.symm)
        have hzT : z ∈ T := hT.out hxT hyT hzIcc
        refine ⟨x :: z :: y :: tail', by simp at hlen' ⊢; omega, fun w hw ↦ ?_, ?_, ?_,
          fun x' l h ↦ ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hxT
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact hzT
            · exact hys'T w hw
        · exact List.isChain_cons_cons.mpr ⟨hxz, List.isChain_cons_cons.mpr ⟨hzy, hys'LT⟩⟩
        · simp only [List.map_cons]
          exact List.isChain_cons_cons.mpr
            ⟨hz_ne.symm, List.isChain_cons_cons.mpr ⟨hij ▸ hz_ne, hys'Ne⟩⟩
        · cases h; exact ⟨z :: y :: tail', rfl⟩
      · refine ⟨x :: y :: tail', by simp at hlen' ⊢; omega, fun w hw ↦ ?_, ?_, ?_,
          fun x' l h ↦ ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hxT
          · exact hys'T w hw
        · exact List.isChain_cons_cons.mpr ⟨hxy, hys'LT⟩
        · simp only [List.map_cons]
          exact List.isChain_cons_cons.mpr ⟨hij, hys'Ne⟩
        · cases h; exact ⟨y :: tail', rfl⟩

/-- If `iStar` maps an `OrdConnected` domain `T ⊆ ℝ` into `S : Finset α` and avoids strictly
increasing `a, b, a, b` (`a ≠ b`) patterns on `T`, then `T` admits a partition into at most
`2 * S.card - 1` nonempty pairwise disjoint `OrdConnected` intervals on each of which `iStar` is
constant. -/
theorem ordConnected_piece_partition_of_ds2 {α : Type*}
    (S : Finset α) (T : Set ℝ) (hT : T.OrdConnected) (iStar : ℝ → α)
    (hi_mem : ∀ x ∈ T, iStar x ∈ S)
    (habab : ∀ ⦃x₁ x₂ x₃ x₄ : ℝ⦄, x₁ ∈ T → x₂ ∈ T → x₃ ∈ T → x₄ ∈ T →
      x₁ < x₂ → x₂ < x₃ → x₃ < x₄ →
      ∀ a b : α, a ≠ b → ¬ (iStar x₁ = a ∧ iStar x₂ = b ∧ iStar x₃ = a ∧ iStar x₄ = b)) :
    ∃ (k : ℕ) (P : Fin k → Set ℝ) (idx : Fin k → α),
      k ≤ 2 * S.card - 1 ∧
      (∀ p, (P p).OrdConnected) ∧
      (∀ p, (P p).Nonempty) ∧
      Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
      (⋃ p, P p) = T ∧
      (∀ p, ∀ x ∈ P p, iStar x = idx p) := by
  classical
  let SubT := {r : ℝ // r ∈ T}
  let sSetoid : Setoid SubT := ⟨fun x y ↦ SamePiece T iStar x.1 y.1, samePiece_equivalence T iStar⟩
  let Q := Quotient sSetoid
  have hbound : ∀ F : Finset Q, F.card ≤ 2 * S.card - 1 := by
    intro F
    let f : Q → ℝ := fun q ↦ (Quotient.out q).1
    have hf_inj : Set.InjOn f F := by
      intro q₁ _ q₂ _ heq
      have hsame : SamePiece T iStar (Quotient.out q₁).1 (Quotient.out q₂).1 := by
        change (Quotient.out q₁).1 = (Quotient.out q₂).1 at heq
        rw [heq]
        exact (samePiece_equivalence T iStar).refl (Quotient.out q₂)
      have hq : Quotient.mk sSetoid (Quotient.out q₁) = Quotient.mk sSetoid (Quotient.out q₂) :=
        Quotient.sound hsame
      simpa [Quotient.out_eq] using hq
    let Pts : Finset ℝ := F.image f
    have hPts_card : Pts.card = F.card := Finset.card_image_of_injOn hf_inj
    let xs : List ℝ := Pts.sort (· ≤ ·)
    have hxs_len : xs.length = F.card := by simp [xs, Finset.length_sort, hPts_card]
    have hxsT : ∀ x ∈ xs, x ∈ T := fun x hx ↦ by
      have hxPts : x ∈ Pts := (Finset.mem_sort (· ≤ ·)).mp hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxPts
      exact (Quotient.out q).2
    have hxsLT : xs.IsChain (· < ·) :=
      List.isChain_iff_pairwise.mpr (Pts.sortedLT_sort).pairwise
    have hnotSame : ∀ ⦃a b l₁ l₂⦄, xs = l₁ ++ a :: b :: l₂ → ¬ SamePiece T iStar a b := by
      intro a b l₁ l₂ heq hsp
      have ha_mem : a ∈ Pts := (Finset.mem_sort (· ≤ ·)).mp (by
        change a ∈ xs; rw [heq]; simp)
      have hb_mem : b ∈ Pts := (Finset.mem_sort (· ≤ ·)).mp (by
        change b ∈ xs; rw [heq]; simp)
      obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp ha_mem
      obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hb_mem
      have hab_lt : a < b := by
        have hch := heq ▸ hxsLT
        exact (List.isChain_append_cons_cons.mp hch).2.1
      have hsame_sp : SamePiece T iStar (Quotient.out q₁).1 (Quotient.out q₂).1 := by
        dsimp [f] at hq₁ hq₂
        rw [hq₁, hq₂]
        exact hsp
      have hsame : Quotient.mk sSetoid (Quotient.out q₁) = Quotient.mk sSetoid (Quotient.out q₂) :=
        Quotient.sound hsame_sp
      simp only [Quotient.out_eq] at hsame
      rw [hsame] at hq₁
      exact hab_lt.ne (hq₁.symm.trans hq₂)
    obtain ⟨ys, hlen_ys, hysT, hysLT, hysNe, _⟩ :=
      refine_strictChain T hT iStar xs hxsT hxsLT hnotSame
    have hmap_sub : ∀ c ∈ ys.map iStar, c ∈ S := fun c hc ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact hi_mem x (hysT x hx)
    have hmap_abab : ∀ a b : α, a ≠ b → ¬ [a, b, a, b].Sublist (ys.map iStar) := by
      intro a b hab hsub
      obtain ⟨zs, hzs_sub, hzs_map⟩ := List.sublist_map_iff.mp hsub
      rcases zs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | zs'⟩⟩⟩⟩
      · simp at hzs_map
      · simp at hzs_map
      · simp at hzs_map
      · simp at hzs_map
      · simp only [List.map_cons, List.cons.injEq, List.map_nil, and_true] at hzs_map
        obtain ⟨hx1, hx2, hx3, hx4⟩ := hzs_map
        have hzsLT : [x₁, x₂, x₃, x₄].IsChain (· < ·) := hysLT.sublist hzs_sub
        have h12 : x₁ < x₂ := (List.isChain_cons_cons.mp hzsLT).1
        have h23 : x₂ < x₃ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hzsLT).2).1
        have h34 : x₃ < x₄ :=
          (List.isChain_cons_cons.mp
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hzsLT).2).2).1
        have hm : ∀ x ∈ [x₁, x₂, x₃, x₄], x ∈ T := fun x hx ↦ hysT x (hzs_sub.mem hx)
        exact habab (hm x₁ (by simp)) (hm x₂ (by simp)) (hm x₃ (by simp)) (hm x₄ (by simp))
          h12 h23 h34 a b hab ⟨hx1.symm, hx2.symm, hx3.symm, hx4.symm⟩
      · simp at hzs_map
    have hds := ds2_length_le S (ys.map iStar) hmap_sub hysNe hmap_abab
    rw [List.length_map] at hds
    omega
  have hFin : Finite Q := by
    by_contra hInf
    have : Infinite Q := not_finite_iff_infinite.mp hInf
    obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq Q (2 * S.card + 1)
    have hle := hbound F
    rw [hF] at hle
    omega
  let _ : Fintype Q := Fintype.ofFinite Q
  let k : ℕ := Fintype.card Q
  let e : Q ≃ Fin k := Fintype.equivFin Q
  let P : Fin k → Set ℝ := fun p ↦ {x : ℝ | ∃ hx : x ∈ T, e ⟦⟨x, hx⟩⟧ = p}
  let idx : Fin k → α := fun p ↦ iStar (Quotient.out (e.symm p)).1
  refine ⟨k, P, idx, hbound Finset.univ, fun p ↦ ⟨fun x hx y hy z hz ↦ ?_⟩, fun p ↦ ?_,
    fun p q hpq ↦ ?_, ?_, fun p x hx ↦ ?_⟩
  · rcases hx with ⟨hxT, rfl⟩
    rcases hy with ⟨hyT, hyq⟩
    have hzT : z ∈ T := hT.out hxT hyT hz
    have hxy : SamePiece T iStar x y := Quotient.exact (e.injective hyq.symm)
    have hxz : SamePiece T iStar x z := by
      refine ⟨hxT, hzT, fun w hw ↦ hxy.2.2 w ?_⟩
      rcases le_total x y with hle | hle
      · have hzx : x ≤ z := hz.1
        have hzy : z ≤ y := hz.2
        have hw1 : x ≤ w := by simpa [min_eq_left hzx] using hw.1
        have hw2 : w ≤ z := by simpa [max_eq_right hzx] using hw.2
        exact ⟨(min_eq_left hle).symm ▸ hw1, (max_eq_right hle).symm ▸ (hw2.trans hzy)⟩
      · have hxy_eq : x = y := by linarith [hz.1, hz.2, hle]
        subst hxy_eq
        have hzx : z = x := le_antisymm hz.2 hz.1
        subst hzx
        exact hw
    exact ⟨hzT, congrArg e (Quotient.sound hxz).symm⟩
  · let r := Quotient.out (e.symm p)
    exact ⟨r.1, r.2, by simp [r, Quotient.out_eq]⟩
  · dsimp only
    rw [Set.disjoint_iff]
    intro x ⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩
    exact hpq (hp1.symm.trans hp2)
  · ext x
    simp only [mem_iUnion, P, mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨e ⟦⟨x, hx⟩⟧, hx, rfl⟩⟩
  · rcases hx with ⟨hxT, hxp⟩
    have hq : Quotient.mk sSetoid ⟨x, hxT⟩ = Quotient.mk sSetoid (Quotient.out (e.symm p)) := by
      rw [Quotient.out_eq]
      exact e.injective (by simpa using hxp)
    have hsame : SamePiece T iStar x (Quotient.out (e.symm p)).1 := Quotient.exact hq
    exact (hsame.2.2 _ ⟨min_le_right _ _, le_max_right _ _⟩).2.symm

/-- On an `OrdConnected` domain `T ⊆ ⋃ i, D_i` with nested `OrdConnected` domains
`D_{i₁} ⊆ D_{i₂}` (`i₁ ≤ i₂`) and quadratic pieces whose `α^2` coefficient strictly decreases
with `i`, the minimal envelope `α ↦ ⨅ i, f i α` partitions `T` into at most `2 * s - 1` nonempty
pairwise disjoint `OrdConnected` quadratic pieces. -/
theorem ordConnected_quad_min_pieces_le {s : ℕ} (hs : 1 ≤ s)
    (T : Set ℝ) (hT : T.OrdConnected) (D : Fin s → Set ℝ)
    (hD_ord : ∀ i, (D i).OrdConnected)
    (hD_mono : ∀ ⦃i j : Fin s⦄, i ≤ j → D i ⊆ D j)
    (hT_sub : T ⊆ ⋃ i : Fin s, D i)
    (a b c : Fin s → ℝ) (ha_strict : ∀ ⦃i j : Fin s⦄, i < j → a j < a i)
    (f : Fin s → ℝ → EReal)
    (hf_mem : ∀ i, ∀ α ∈ T ∩ D i, f i α = ((a i * α ^ 2 + b i * α + c i : ℝ) : EReal))
    (hf_top : ∀ i, ∀ α ∈ T \ D i, f i α = ⊤) :
    ∃ (k : ℕ) (P : Fin k → Set ℝ) (ap bp cp : Fin k → ℝ),
      k ≤ 2 * s - 1 ∧
      (∀ p, (P p).OrdConnected) ∧
      (∀ p, (P p).Nonempty) ∧
      Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
      (⋃ p, P p) = T ∧
      (∀ p, ∀ α ∈ P p,
        (⨅ i : Fin s, f i α) = ((ap p * α ^ 2 + bp p * α + cp p : ℝ) : EReal)) := by
  classical
  let q : Fin s → ℝ → ℝ := fun i α ↦ a i * α ^ 2 + b i * α + c i
  let Sα : ℝ → Finset (Fin s) := fun α ↦ Finset.univ.filter fun i ↦ α ∈ D i
  have hSα : ∀ {α : ℝ}, α ∈ T → (Sα α).Nonempty := fun {α} hα ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hT_sub hα)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let Aα (α : ℝ) (hα : α ∈ T) : Finset (Fin s) :=
    (Sα α).filter fun i ↦ q i α = (Sα α).inf' (hSα hα) fun j ↦ q j α
  have hAα : ∀ {α : ℝ} (hα : α ∈ T), (Aα α hα).Nonempty := fun {α} hα ↦ by
    obtain ⟨i, hi, heq⟩ := (Sα α).exists_mem_eq_inf' (hSα hα) fun j ↦ q j α
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  let iStar : ℝ → Fin s := fun α ↦
    if hα : α ∈ T then (Aα α hα).min' (hAα hα) else ⟨0, hs⟩
  have hiStar_mem : ∀ {α : ℝ} (hα : α ∈ T), α ∈ D (iStar α) := fun {α} hα ↦ by
    have hi : iStar α = (Aα α hα).min' (hAα hα) := dite_eq_left hα
    rw [hi]
    exact (Finset.mem_filter.mp
      (Finset.mem_filter.mp (Finset.min'_mem (Aα α hα) (hAα hα))).1).2
  have hiStar_le : ∀ {α : ℝ} (hα : α ∈ T) {i : Fin s}, α ∈ D i →
      q (iStar α) α ≤ q i α := fun {α} hα i hi ↦ by
    have hval : iStar α = (Aα α hα).min' (hAα hα) := dite_eq_left hα
    have hq_eq : q (iStar α) α = (Sα α).inf' (hSα hα) fun j ↦ q j α := by
      rw [hval]
      exact (Finset.mem_filter.mp (Finset.min'_mem (Aα α hα) (hAα hα))).2
    rw [hq_eq]
    exact Finset.inf'_le (fun j : Fin s ↦ q j α) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hiStar_lt : ∀ {α : ℝ} (hα : α ∈ T) {i : Fin s}, α ∈ D i → i < iStar α →
      q (iStar α) α < q i α := fun {α} hα i hi hlt ↦ by
    refine lt_of_le_of_ne (hiStar_le hα hi) fun h_eq ↦ ?_
    have hval : iStar α = (Aα α hα).min' (hAα hα) := dite_eq_left hα
    have hi_A : i ∈ Aα α hα := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
      have hmin : q (iStar α) α = (Sα α).inf' (hSα hα) fun j ↦ q j α := by
        rw [hval]
        exact (Finset.mem_filter.mp (Finset.min'_mem (Aα α hα) (hAα hα))).2
      exact h_eq.symm.trans hmin
    have hle : iStar α ≤ i := by
      rw [hval]
      exact Finset.min'_le (Aα α hα) i hi_A
    exact not_lt_of_ge hle hlt
  have hno_aba : ∀ ⦃α₁ α₂ α₃ : ℝ⦄, α₁ ∈ T → α₂ ∈ T → α₃ ∈ T →
      α₁ < α₂ → α₂ < α₃ → ∀ {i₁ i₂ : Fin s}, i₁ < i₂ →
      ¬ (iStar α₁ = i₁ ∧ iStar α₂ = i₂ ∧ iStar α₃ = i₁) := by
    intro α₁ α₂ α₃ hT1 hT2 hT3 h12 h23 i₁ i₂ hi12 ⟨h1, h2, h3⟩
    have hα₁_D1 : α₁ ∈ D i₁ := h1 ▸ hiStar_mem hT1
    have hα₃_D1 : α₃ ∈ D i₁ := h3 ▸ hiStar_mem hT3
    have hα₂_D1 : α₂ ∈ D i₁ := (hD_ord i₁).out hα₁_D1 hα₃_D1 ⟨h12.le, h23.le⟩
    have hα₁_D2 : α₁ ∈ D i₂ := hD_mono hi12.le hα₁_D1
    have hα₃_D2 : α₃ ∈ D i₂ := hD_mono hi12.le hα₃_D1
    have hq1 : q i₁ α₁ ≤ q i₂ α₁ := h1 ▸ hiStar_le hT1 hα₁_D2
    have hq3 : q i₁ α₃ ≤ q i₂ α₃ := h3 ▸ hiStar_le hT3 hα₃_D2
    have hq2 : q i₂ α₂ < q i₁ α₂ := h2 ▸ hiStar_lt hT2 hα₂_D1 (h2.symm ▸ hi12)
    have ha_diff : 0 ≤ a i₁ - a i₂ := sub_nonneg.mpr (ha_strict hi12).le
    have hd1 : (a i₁ - a i₂) * α₁ ^ 2 + (b i₁ - b i₂) * α₁ + (c i₁ - c i₂) ≤ 0 := by
      dsimp [q] at hq1; linarith
    have hd2 : 0 < (a i₁ - a i₂) * α₂ ^ 2 + (b i₁ - b i₂) * α₂ + (c i₁ - c i₂) := by
      dsimp [q] at hq2; linarith
    have hd3 : (a i₁ - a i₂) * α₃ ^ 2 + (b i₁ - b i₂) * α₃ + (c i₁ - c i₂) ≤ 0 := by
      dsimp [q] at hq3; linarith
    exact quad_no_max_three ha_diff h12 h23 hd1 hd2 hd3
  have habab : ∀ ⦃x₁ x₂ x₃ x₄ : ℝ⦄, x₁ ∈ T → x₂ ∈ T → x₃ ∈ T → x₄ ∈ T →
      x₁ < x₂ → x₂ < x₃ → x₃ < x₄ →
      ∀ u v : Fin s, u ≠ v → ¬ (iStar x₁ = u ∧ iStar x₂ = v ∧ iStar x₃ = u ∧ iStar x₄ = v) := by
    intro x₁ x₂ x₃ x₄ hT1 hT2 hT3 hT4 h12 h23 h34 u v huv ⟨e1, e2, e3, e4⟩
    rcases lt_or_gt_of_ne huv with huv_lt | huv_gt
    · exact hno_aba hT1 hT2 hT3 h12 h23 huv_lt ⟨e1, e2, e3⟩
    · exact hno_aba hT2 hT3 hT4 h23 h34 huv_gt ⟨e2, e3, e4⟩
  obtain ⟨k, P, idx, hk, hP_ord, hP_ne, hP_disj, hP_union, hP_const⟩ :=
    ordConnected_piece_partition_of_ds2 Finset.univ T hT iStar (fun _ _ ↦ Finset.mem_univ _) habab
  refine ⟨k, P, (fun p ↦ a (idx p)), (fun p ↦ b (idx p)), (fun p ↦ c (idx p)), ?_, hP_ord,
    hP_ne, hP_disj, hP_union, fun p α hα ↦ ?_⟩
  · simpa using hk
  · have hαT : α ∈ T := hP_union ▸ mem_iUnion.mpr ⟨p, hα⟩
    have hidx : iStar α = idx p := hP_const p α hα
    have hD_self : α ∈ D (idx p) := hidx ▸ hiStar_mem hαT
    have heq_f : f (idx p) α = ((a (idx p) * α ^ 2 + b (idx p) * α + c (idx p) : ℝ) : EReal) :=
      hf_mem (idx p) α ⟨hαT, hD_self⟩
    rw [← heq_f]
    refine le_antisymm (iInf_le _ (idx p)) (le_iInf fun i ↦ ?_)
    by_cases hiD : α ∈ D i
    · rw [hf_mem i α ⟨hαT, hiD⟩, hf_mem (idx p) α ⟨hαT, hD_self⟩, EReal.coe_le_coe_iff]
      exact hidx ▸ hiStar_le hαT hiD
    · rw [hf_top i α ⟨hαT, hiD⟩]
      exact le_top

/-- Disjoint union of two `OrdConnected` quadratic piece partitions covering `T₁` and `T₂`. -/
theorem disjoint_piece_partition_append {f : ℝ → EReal} {T₁ T₂ : Set ℝ} (hdisj : Disjoint T₁ T₂)
    {k₁ k₂ : ℕ} {P₁ : Fin k₁ → Set ℝ} {P₂ : Fin k₂ → Set ℝ}
    {a₁ b₁ c₁ : Fin k₁ → ℝ} {a₂ b₂ c₂ : Fin k₂ → ℝ}
    (h1_ord : ∀ p, (P₁ p).OrdConnected) (h2_ord : ∀ p, (P₂ p).OrdConnected)
    (h1_disj : Pairwise fun p q ↦ Disjoint (P₁ p) (P₁ q))
    (h2_disj : Pairwise fun p q ↦ Disjoint (P₂ p) (P₂ q))
    (h1_uni : (⋃ p, P₁ p) = T₁) (h2_uni : (⋃ p, P₂ p) = T₂)
    (h1_val : ∀ p, ∀ α ∈ P₁ p, f α = ((a₁ p * α ^ 2 + b₁ p * α + c₁ p : ℝ) : EReal))
    (h2_val : ∀ p, ∀ α ∈ P₂ p, f α = ((a₂ p * α ^ 2 + b₂ p * α + c₂ p : ℝ) : EReal)) :
    ∃ (P : Fin (k₁ + k₂) → Set ℝ) (a b c : Fin (k₁ + k₂) → ℝ),
      (∀ p, (P p).OrdConnected) ∧
      Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
      (⋃ p, P p) = T₁ ∪ T₂ ∧
      (∀ p, ∀ α ∈ P p, f α = ((a p * α ^ 2 + b p * α + c p : ℝ) : EReal)) := by
  refine ⟨Fin.addCases P₁ P₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, Fin.addCases c₁ c₂,
    ?_, ?_, ?_, ?_⟩
  · intro p
    induction p using Fin.addCases with
    | left p₁ => simpa using h1_ord p₁
    | right p₂ => simpa using h2_ord p₂
  · intro p q hpq
    induction p using Fin.addCases with
    | left p₁ =>
      induction q using Fin.addCases with
      | left q₁ =>
        simpa using h1_disj fun h ↦ hpq (congrArg (Fin.castAdd k₂) h)
      | right q₂ =>
        simpa using hdisj.mono (h1_uni ▸ subset_iUnion P₁ p₁) (h2_uni ▸ subset_iUnion P₂ q₂)
    | right p₂ =>
      induction q using Fin.addCases with
      | left q₁ =>
        simpa using hdisj.symm.mono (h2_uni ▸ subset_iUnion P₂ p₂) (h1_uni ▸ subset_iUnion P₁ q₁)
      | right q₂ =>
        simpa using h2_disj fun h ↦ hpq (congrArg (Fin.natAdd k₁) h)
  · ext α
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨p, hp⟩
      induction p using Fin.addCases with
      | left p₁ => exact Or.inl (h1_uni ▸ mem_iUnion.mpr ⟨p₁, by simpa using hp⟩)
      | right p₂ => exact Or.inr (h2_uni ▸ mem_iUnion.mpr ⟨p₂, by simpa using hp⟩)
    · rintro (h | h)
      · obtain ⟨p₁, hp₁⟩ := mem_iUnion.mp (h1_uni.symm ▸ h)
        exact ⟨Fin.castAdd k₂ p₁, by simpa using hp₁⟩
      · obtain ⟨p₂, hp₂⟩ := mem_iUnion.mp (h2_uni.symm ▸ h)
        exact ⟨Fin.natAdd k₁ p₂, by simpa using hp₂⟩
  · intro p α hα
    induction p using Fin.addCases with
    | left p₁ => simpa using h1_val p₁ α (by simpa using hα)
    | right p₂ => simpa using h2_val p₂ α (by simpa using hα)

/-- Splitting an `OrdConnected` domain `Dom` across `(-∞, 0)`, `{0}`, and `(0, ∞)` turns the
`2 * s - 1` quadratic envelope bound into a `4 * s` piece partition over all of `Dom`. -/
theorem ordConnected_quad_min_pieces_split_zero_le {s : ℕ} (hs : 1 ≤ s)
    (Dom : Set ℝ) (hDom_ord : Dom.OrdConnected) (D : Fin s → Set ℝ)
    (hD_ord : ∀ i, (D i).OrdConnected)
    (hD_mono : ∀ ⦃i j : Fin s⦄, i ≤ j → D i ⊆ D j)
    (hDom_sub : Dom ⊆ ⋃ i : Fin s, D i)
    (a b c : Fin s → ℝ) (ha_strict : ∀ ⦃i j : Fin s⦄, i < j → a j < a i)
    (f : Fin s → ℝ → EReal)
    (hf_mem : ∀ i, ∀ α ∈ Dom ∩ D i, α ≠ 0 →
      f i α = ((a i * α ^ 2 + b i * α + c i : ℝ) : EReal))
    (hf_top : ∀ i, ∀ α ∈ Dom \ D i, f i α = ⊤)
    (h0_fin : (0 : ℝ) ∈ Dom → (⨅ i : Fin s, f i 0) ≠ ⊥ ∧ (⨅ i : Fin s, f i 0) ≠ ⊤) :
    ∃ (k : ℕ) (P : Fin k → Set ℝ) (ap bp cp : Fin k → ℝ),
      k ≤ 4 * s ∧
      (∀ p, (P p).OrdConnected) ∧
      Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
      (⋃ p, P p) = Dom ∧
      (∀ p, ∀ α ∈ P p,
        (⨅ i : Fin s, f i α) = ((ap p * α ^ 2 + bp p * α + cp p : ℝ) : EReal)) := by
  let T_pos := Dom ∩ Ioi (0 : ℝ)
  let T_neg := Dom ∩ Iio (0 : ℝ)
  obtain ⟨k₁, P₁, a₁, b₁, c₁, hk₁, h1_ord, _, h1_disj, h1_uni, h1_val⟩ :=
    ordConnected_quad_min_pieces_le hs T_pos (hDom_ord.inter ordConnected_Ioi) D hD_ord hD_mono
      (inter_subset_left.trans hDom_sub) a b c ha_strict f
      (fun i α ⟨⟨hD, hpos⟩, hiD⟩ ↦ hf_mem i α ⟨hD, hiD⟩ (ne_of_gt hpos))
      (fun i α ⟨⟨hD, _⟩, hiD⟩ ↦ hf_top i α ⟨hD, hiD⟩)
  obtain ⟨k₂, P₂, a₂, b₂, c₂, hk₂, h2_ord, _, h2_disj, h2_uni, h2_val⟩ :=
    ordConnected_quad_min_pieces_le hs T_neg (hDom_ord.inter ordConnected_Iio) D hD_ord hD_mono
      (inter_subset_left.trans hDom_sub) a b c ha_strict f
      (fun i α ⟨⟨hD, hneg⟩, hiD⟩ ↦ hf_mem i α ⟨hD, hiD⟩ (ne_of_lt hneg))
      (fun i α ⟨⟨hD, _⟩, hiD⟩ ↦ hf_top i α ⟨hD, hiD⟩)
  have hdisj_pn : Disjoint T_pos T_neg :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ (lt_asymm h1 h2).elim
  obtain ⟨P₁₂, a₁₂, b₁₂, c₁₂, h12_ord, h12_disj, h12_uni, h12_val⟩ :=
    disjoint_piece_partition_append hdisj_pn h1_ord h2_ord h1_disj h2_disj h1_uni h2_uni
      h1_val h2_val
  by_cases h0 : (0 : ℝ) ∈ Dom
  · let P₀ : Fin 1 → Set ℝ := fun _ ↦ {(0 : ℝ)}
    let a₀ : Fin 1 → ℝ := fun _ ↦ 0
    let b₀ : Fin 1 → ℝ := fun _ ↦ 0
    let c₀ : Fin 1 → ℝ := fun _ ↦ (⨅ i : Fin s, f i 0).toReal
    have hdisj_0 : Disjoint (T_pos ∪ T_neg) ({(0 : ℝ)} : Set ℝ) :=
      Set.disjoint_left.mpr fun α hpn h0' ↦ by
        rcases mem_singleton_iff.mp h0' with rfl
        rcases hpn with ⟨_, hgt⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl (0 : ℝ) (by assumption)
    have h0_val : ∀ p : Fin 1, ∀ α ∈ P₀ p,
        (⨅ i : Fin s, f i α) = ((a₀ p * α ^ 2 + b₀ p * α + c₀ p : ℝ) : EReal) := fun p α hα ↦ by
      rcases mem_singleton_iff.mp hα with rfl
      simpa [a₀, b₀, c₀] using (EReal.coe_toReal (h0_fin h0).2 (h0_fin h0).1).symm
    obtain ⟨P, ap, bp, cp, hP_ord, hP_disj, hP_uni, hP_val⟩ :=
      disjoint_piece_partition_append hdisj_0 h12_ord (fun _ ↦ ordConnected_singleton) h12_disj
        (fun p q hpq ↦ absurd (Subsingleton.elim p q) hpq) h12_uni (by simp) h12_val h0_val
    refine ⟨k₁ + k₂ + 1, P, ap, bp, cp, by omega, hP_ord, hP_disj, ?_, hP_val⟩
    rw [hP_uni]
    ext α; constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | rfl) <;> assumption
    · intro hα
      rcases lt_trichotomy 0 α with hpos | rfl | hneg
      · exact Or.inl (Or.inl ⟨hα, hpos⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hα, hneg⟩)
  · refine ⟨k₁ + k₂, P₁₂, a₁₂, b₁₂, c₁₂, by omega, h12_ord, h12_disj, ?_, h12_val⟩
    rw [h12_uni]
    ext α; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hα
      rcases lt_trichotomy 0 α with hpos | rfl | hneg
      · exact Or.inl ⟨hα, hpos⟩
      · exact absurd hα h0
      · exact Or.inr ⟨hα, hneg⟩

/-! ### 3. Dynamic Programming Formulation and Single-Piece Cost -/

section DPDefinitions

open Filter Topology

/-- Scalar penalty `ω_i(α) = λ₂ |α|_0 + δ_{[l_i, u_i]}(α)`. -/
noncomputable def omegaTerm (lam2 l_i u_i α : ℝ) : EReal :=
  ((if α = 0 then (0 : ℝ) else lam2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (Set.Icc l_i u_i) α

/-- Definitional unfolding of `omegaTerm`. -/
theorem omegaTerm_def (lam2 l_i u_i α : ℝ) :
    omegaTerm lam2 l_i u_i α =
      ((if α = 0 then (0 : ℝ) else lam2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Set.Icc l_i u_i) α := by rfl

/-- Evaluation of `omegaTerm` inside the interval `[l_i, u_i]`. -/
@[simp]
theorem omegaTerm_of_mem {lam2 l_i u_i α : ℝ} (hα : α ∈ Set.Icc l_i u_i) :
    omegaTerm lam2 l_i u_i α = ((if α = 0 then (0 : ℝ) else lam2 : ℝ) : EReal) := by
  simp [omegaTerm_def, hα]

/-- Evaluation of `omegaTerm` at `0` when `0 ∈ [l_i, u_i]`. -/
theorem omegaTerm_zero_of_mem {lam2 l_i u_i : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc l_i u_i) :
    omegaTerm lam2 l_i u_i 0 = 0 := by simp [h0]

/-- Outside `[l_i, u_i]`, `omegaTerm` equals `⊤`. -/
@[simp]
theorem omegaTerm_of_notMem {lam2 l_i u_i α : ℝ} (hα : α ∉ Set.Icc l_i u_i) :
    omegaTerm lam2 l_i u_i α = ⊤ := by
  rw [omegaTerm_def, VariationalAnalysis.charIndicator_of_notMem hα, EReal.coe_add_top]

/-- `omegaTerm` never takes the value `⊥`. -/
@[simp]
theorem omegaTerm_ne_bot (lam2 l_i u_i α : ℝ) : omegaTerm lam2 l_i u_i α ≠ ⊥ := by
  by_cases hα : α ∈ Set.Icc l_i u_i <;> simp [hα]

/-- `omegaTerm` is nonnegative when `0 ≤ lam2`. -/
theorem omegaTerm_nonneg {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (l_i u_i α : ℝ) :
    0 ≤ omegaTerm lam2 l_i u_i α := by
  by_cases hα : α ∈ Set.Icc l_i u_i
  · rw [omegaTerm_of_mem hα, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    split_ifs <;> linarith
  · simp [hα]

/-- Full proximal subproblem objective `h(x; z)`. -/
noncomputable def dpFullObj {n : ℕ} (lam1 lam2 : ℝ) (l u z x : EuclideanSpace ℝ (Fin n)) :
    EReal :=
  (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 +
    lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat n) x) : ℝ) +
    lam2 * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (boxSet l u) x

/-- Definitional unfolding of `dpFullObj`. -/
theorem dpFullObj_def {n : ℕ} (lam1 lam2 : ℝ) (l u z x : EuclideanSpace ℝ (Fin n)) :
    dpFullObj lam1 lam2 l u z x =
      (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 +
        lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat n) x) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (boxSet l u) x := by rfl

/-- Evaluation of `dpFullObj` inside `boxSet l u`. -/
@[simp]
theorem dpFullObj_of_mem {n : ℕ} (lam1 lam2 : ℝ) {l u z x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxSet l u) :
    dpFullObj lam1 lam2 l u z x =
      (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 +
        lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat n) x) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) := by
  simp [dpFullObj_def, hx]

/-- Outside `boxSet l u`, `dpFullObj` equals `⊤`. -/
@[simp]
theorem dpFullObj_of_notMem {n : ℕ} (lam1 lam2 : ℝ) {l u z x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ boxSet l u) :
    dpFullObj lam1 lam2 l u z x = ⊤ := by
  rw [dpFullObj_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

/-- Bridge equivalence between `proxMap` of `regFun (fusedDiffMat n) lam1 lam2 l u` at step `μ⁻¹`
and global minimization of `dpFullObj (μ⁻¹ * lam1) (μ⁻¹ * lam2) l u z`. -/
theorem mem_proxMap_fused_iff_isMinOn {n : ℕ} {lam1 lam2 μ : ℝ} (hμ : 0 < μ)
    {l u z x : EuclideanSpace ℝ (Fin n)} :
    x ∈ proxMap (regFun (fusedDiffMat n) lam1 lam2 l u) μ⁻¹ z ↔
      IsMinOn (dpFullObj (μ⁻¹ * lam1) (μ⁻¹ * lam2) l u z) Set.univ x := by
  have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
  rw [mem_proxMap_iff hμinv, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  have hscale : ∀ v : EuclideanSpace ℝ (Fin n),
      μ⁻¹ * (lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat n) v) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm v : ℝ) + ‖v - z‖ ^ 2 / (2 * μ⁻¹)) =
      (1 / 2 : ℝ) * ‖v - z‖ ^ 2 +
        (μ⁻¹ * lam1) * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat n) v) : ℝ) +
        (μ⁻¹ * lam2) * (EuclideanSpace.l0Norm v : ℝ) := fun v ↦ by
    field_simp [hμ.ne']; ring
  by_cases hx : x ∈ boxSet l u <;> by_cases hy : y ∈ boxSet l u
  · simp only [regFun_of_mem _ _ _ hx, regFun_of_mem _ _ _ hy,
      dpFullObj_of_mem _ _ hx, dpFullObj_of_mem _ _ hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← mul_le_mul_iff_right₀ hμinv, hscale x, hscale y]
  · rw [regFun_of_mem _ _ _ hx, dpFullObj_of_mem _ _ hx, regFun_of_notMem _ _ _ hy,
      dpFullObj_of_notMem _ _ hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp only [← EReal.coe_add, le_top]
  · rw [regFun_of_notMem _ _ _ hx, dpFullObj_of_notMem _ _ hx, regFun_of_mem _ _ _ hy,
      dpFullObj_of_mem _ _ hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp only [← EReal.coe_add, top_le_iff, EReal.coe_ne_top]
  · simp [hx, hy]

/-- Prefix restriction `z_{1:s}` of a vector `z ∈ ℝⁿ` for `s ≤ n`. -/
noncomputable def prefixVec {n s : ℕ} (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun j : Fin s ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)

/-- Definitional unfolding of `prefixVec`. -/
theorem prefixVec_def {n s : ℕ} (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    prefixVec hs z = WithLp.toLp 2 (fun j : Fin s ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) := by
  rfl

/-- Coordinate evaluation of `prefixVec`. -/
@[simp]
theorem prefixVec_apply {n s : ℕ} (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n)) (j : Fin s) :
    prefixVec hs z j = z ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩ := by rfl

/-- `prefixVec le_rfl z` equals `z`. -/
@[simp]
theorem prefixVec_self {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : prefixVec le_rfl z = z := by
  ext j; rfl

/-- Prefix DP objective `h_s(y; z_{1:s})`. -/
noncomputable def dpPrefixObj {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) : EReal :=
  (((1 / 2 : ℝ) * ‖y - prefixVec hs z‖ ^ 2 +
    lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) y) : ℝ) : ℝ) : EReal) +
    ∑ j : Fin s,
      omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)
        (u ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) (y j)

/-- Definitional unfolding of `dpPrefixObj`. -/
theorem dpPrefixObj_def {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) :
    dpPrefixObj lam1 lam2 l u z s hs y =
      (((1 / 2 : ℝ) * ‖y - prefixVec hs z‖ ^ 2 +
        lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) y) : ℝ) : ℝ) : EReal) +
        ∑ j : Fin s,
          omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)
            (u ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) (y j) := by rfl

private lemma ereal_sum_ne_bot {ι : Type*} (S : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ S, f i ≠ ⊥) : ∑ i ∈ S, f i ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_top_of_mem {ι : Type*} (S : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ S, f i ≠ ⊥) {a : ι} (ha : a ∈ S) (hfa : f a = ⊤) :
    ∑ i ∈ S, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase S f ha, hfa, EReal.top_add_of_ne_bot]
  exact ereal_sum_ne_bot (S.erase a) f fun i hi ↦ hf i (Finset.erase_subset a S hi)

private lemma ereal_coe_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ S, f i : ℝ) : EReal) = ∑ i ∈ S, (f i : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- `dpPrefixObj` never attains `⊥`. -/
@[simp]
theorem dpPrefixObj_ne_bot {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) :
    dpPrefixObj lam1 lam2 l u z s hs y ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr
    ⟨EReal.coe_ne_bot _, ereal_sum_ne_bot _ _ fun _ _ ↦ omegaTerm_ne_bot _ _ _ _⟩

/-- Finite real formula for `dpPrefixObj` inside the prefix box. -/
theorem dpPrefixObj_of_mem {n : ℕ} (lam1 lam2 : ℝ) {l u z : EuclideanSpace ℝ (Fin n)}
    {s : ℕ} {hs : s ≤ n} {y : EuclideanSpace ℝ (Fin s)}
    (hy : y ∈ boxSet (prefixVec hs l) (prefixVec hs u)) :
    dpPrefixObj lam1 lam2 l u z s hs y =
      (((1 / 2 : ℝ) * ‖y - prefixVec hs z‖ ^ 2 +
        lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) y) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm y : ℝ) : ℝ) : EReal) := by
  classical
  rw [dpPrefixObj_def]
  have hmem := mem_boxSet_iff.mp hy
  have h1 : ∀ j : Fin s,
      omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)
        (u ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) (y j) =
        ((if y j = 0 then (0 : ℝ) else lam2 : ℝ) : EReal) := fun j ↦
    omegaTerm_of_mem (by simpa [prefixVec_apply] using hmem j)
  have hsum : (∑ j : Fin s, omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)
      (u ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) (y j)) =
      ((lam2 * (EuclideanSpace.l0Norm y : ℝ) : ℝ) : EReal) := by
    simp_rw [h1, ← ereal_coe_sum]; congr 1
    have hite : ∑ j : Fin s, (if y j = 0 then (0 : ℝ) else lam2) =
        ∑ j : Fin s, (if y j ≠ 0 then lam2 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : y j = 0 <;> simp [hj]
    rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, EuclideanSpace.l0Norm_def, mul_comm]
  rw [hsum, ← EReal.coe_add, add_assoc]

/-- Outside the prefix box, `dpPrefixObj` equals `⊤`. -/
theorem dpPrefixObj_of_notMem {n : ℕ} (lam1 lam2 : ℝ) {l u z : EuclideanSpace ℝ (Fin n)}
    {s : ℕ} {hs : s ≤ n} {y : EuclideanSpace ℝ (Fin s)}
    (hy : y ∉ boxSet (prefixVec hs l) (prefixVec hs u)) :
    dpPrefixObj lam1 lam2 l u z s hs y = ⊤ := by
  obtain ⟨j, hj⟩ := not_forall.mp (mem_boxSet_iff.not.mp hy)
  rw [dpPrefixObj_def, ereal_sum_eq_top_of_mem Finset.univ _ (fun k _ ↦ omegaTerm_ne_bot _ _ _ _)
    (Finset.mem_univ j) (omegaTerm_of_notMem (by simpa [prefixVec_apply] using hj)),
    EReal.coe_add_top]

/-- At `s = n`, `dpPrefixObj` agrees identically with `dpFullObj`. -/
theorem dpPrefixObj_n_eq_dpFullObj {n : ℕ} (lam1 lam2 : ℝ)
    (l u z x : EuclideanSpace ℝ (Fin n)) :
    dpPrefixObj lam1 lam2 l u z n le_rfl x = dpFullObj lam1 lam2 l u z x := by
  by_cases hx : x ∈ boxSet l u
  · rw [dpPrefixObj_of_mem lam1 lam2 (by simpa [prefixVec_self] using hx),
      dpFullObj_of_mem lam1 lam2 hx, prefixVec_self]
  · rw [dpPrefixObj_of_notMem lam1 lam2 (by simpa [prefixVec_self] using hx),
      dpFullObj_of_notMem lam1 lam2 hx]

/-- Optimal prefix value `H(s)`, with `H(0) = -λ₁`. -/
noncomputable def dpH {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n)) :
    (s : ℕ) → s ≤ n → EReal
  | 0, _ => -(lam1 : EReal)
  | s + 1, hs => ⨅ y : EuclideanSpace ℝ (Fin (s + 1)), dpPrefixObj lam1 lam2 l u z (s + 1) hs y

/-- Base case `H(0) = -λ₁`. -/
@[simp]
theorem dpH_zero {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n)) (hs : 0 ≤ n) :
    dpH lam1 lam2 l u z 0 hs = -(lam1 : EReal) := by rfl

/-- Inductive step formula for `dpH` at `s + 1`. -/
theorem dpH_succ {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s + 1 ≤ n) :
    dpH lam1 lam2 l u z (s + 1) hs =
      ⨅ y : EuclideanSpace ℝ (Fin (s + 1)), dpPrefixObj lam1 lam2 l u z (s + 1) hs y := by rfl

/-- For `1 ≤ s ≤ n`, `dpH` is the infimum of `dpPrefixObj` over `EuclideanSpace ℝ (Fin s)`. -/
theorem dpH_eq_iInf {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    dpH lam1 lam2 l u z s hs =
      ⨅ y : EuclideanSpace ℝ (Fin s), dpPrefixObj lam1 lam2 l u z s hs y := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs1)
  subst hk; rfl

private lemma lowerSemicontinuous_mul_l0Norm_comp {E : Type*} [TopologicalSpace E] {m : ℕ}
    (L : E → EuclideanSpace ℝ (Fin m)) (hL : Continuous L) {c : ℝ} (hc : 0 ≤ c) :
    LowerSemicontinuous (fun y : E ↦ c * (EuclideanSpace.l0Norm (L y) : ℝ)) := by
  classical
  intro y₀ a ha
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (L y₀) i ≠ 0
  let U : Set E := ⋂ i ∈ S, {y : E | (L y) i ≠ 0}
  have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦
    isOpen_ne.preimage ((EuclideanSpace.proj i).continuous.comp hL)
  have hy₀ : y₀ ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq]
    intro i hi; exact (Finset.mem_filter.mp hi).2
  filter_upwards [hU_open.mem_nhds hy₀] with y hy
  have hsub : S ⊆ Finset.univ.filter fun i : Fin m ↦ (L y) i ≠ 0 := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [U] using mem_iInter₂.mp hy i hi
  have hcard : (EuclideanSpace.l0Norm (L y₀) : ℝ) ≤ (EuclideanSpace.l0Norm (L y) : ℝ) := by
    rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
    exact_mod_cast Finset.card_le_card hsub
  exact lt_of_lt_of_le ha (mul_le_mul_of_nonneg_left hcard hc)

/-- Existence of a minimizer attaining `dpH` and finiteness of `dpH` for `1 ≤ s ≤ n`. -/
theorem dpH_attained {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    (∃ yStar : EuclideanSpace ℝ (Fin s),
      dpPrefixObj lam1 lam2 l u z s hs yStar = dpH lam1 lam2 l u z s hs) ∧
    dpH lam1 lam2 l u z s hs ≠ ⊥ ∧ dpH lam1 lam2 l u z s hs ≠ ⊤ := by
  let B : Set (EuclideanSpace ℝ (Fin s)) := boxSet (prefixVec hs l) (prefixVec hs u)
  let fReal : EuclideanSpace ℝ (Fin s) → ℝ := fun y ↦
    (1 / 2 : ℝ) * ‖y - prefixVec hs z‖ ^ 2 +
      lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) y) : ℝ) +
      lam2 * (EuclideanSpace.l0Norm y : ℝ)
  have hf_lsc : LowerSemicontinuous fReal :=
    ((Continuous.lowerSemicontinuous (by fun_prop)).add
      (lowerSemicontinuous_mul_l0Norm_comp (matMulLin (fusedDiffMat s))
        (matMulLin (fusedDiffMat s)).continuous hlam1)).add
      (lowerSemicontinuous_mul_l0Norm_comp (fun y ↦ y) continuous_id hlam2)
  have hB_ne : B.Nonempty := ⟨prefixVec hs l, mem_boxSet_iff.mpr fun j ↦
    ⟨le_rfl, by simpa [prefixVec_apply] using hlu _⟩⟩
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := LowerSemicontinuousOn.exists_isMinOn
    hB_ne (isCompact_boxSet _ _) (hf_lsc.lowerSemicontinuousOn B)
  have hmin : IsMinOn (dpPrefixObj lam1 lam2 l u z s hs) Set.univ yStar := by
    rw [isMinOn_univ_iff]; intro y
    by_cases hy : y ∈ B
    · rw [dpPrefixObj_of_mem lam1 lam2 hyStar_mem, dpPrefixObj_of_mem lam1 lam2 hy,
        EReal.coe_le_coe_iff]
      exact hyStar_min hy
    · rw [dpPrefixObj_of_notMem lam1 lam2 hy]; exact le_top
  have heq : dpPrefixObj lam1 lam2 l u z s hs yStar = dpH lam1 lam2 l u z s hs := by
    rw [dpH_eq_iInf lam1 lam2 l u z hs1 hs]
    exact le_antisymm (le_iInf fun y ↦ isMinOn_univ_iff.mp hmin y) (iInf_le _ yStar)
  refine ⟨⟨yStar, heq⟩, ?_⟩
  rw [← heq, dpPrefixObj_of_mem lam1 lam2 hyStar_mem]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Finiteness of `dpH` for all `s ≤ n` (`s = 0` or `1 ≤ s ≤ n`). -/
theorem dpH_ne_bot_ne_top {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs : s ≤ n) :
    dpH lam1 lam2 l u z s hs ≠ ⊥ ∧ dpH lam1 lam2 l u z s hs ≠ ⊤ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [dpH_zero, EReal.coe_ne_bot, EReal.coe_ne_top]
  · exact (dpH_attained hlam1 hlam2 hlu (Nat.pos_of_ne_zero hs0) hs).2

/-- One-piece candidate cost `P_s(i, α)`. -/
noncomputable def dpP {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (_hs : s ≤ n) (i : ℕ) (hi : i ≤ n) (α : ℝ) : EReal :=
  dpH lam1 lam2 l u z i hi +
    (((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
      lam1 : ℝ) : EReal) +
    ∑ j ∈ Finset.Ico i s, if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0

/-- Definitional unfolding of `dpP`. -/
theorem dpP_def {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (_hs : s ≤ n) (i : ℕ) (hi : i ≤ n) (α : ℝ) :
    dpP lam1 lam2 l u z s _hs i hi α =
      dpH lam1 lam2 l u z i hi +
        (((1 / 2 : ℝ) *
          (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
          lam1 : ℝ) : EReal) +
        ∑ j ∈ Finset.Ico i s,
          if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0 := by rfl

/-- `dpP` never attains `⊥`. -/
theorem dpP_ne_bot {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (_hs : s ≤ n) {i : ℕ} (hi : i ≤ n) (α : ℝ) :
    dpP lam1 lam2 l u z s _hs i hi α ≠ ⊥ := by
  rw [dpP_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr
      ⟨(dpH_ne_bot_ne_top hlam1 hlam2 hlu hi (z := z)).1, EReal.coe_ne_bot _⟩,
      ereal_sum_ne_bot _ _ fun j _ ↦ by split_ifs <;> simp⟩

/-- Recurrence in `s` for `dpP`: advancing `s` to `s + 1` adds the `s`-th quadratic and
`omegaTerm` penalty when `i ≤ s`. -/
theorem dpP_succ_of_le {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs : s + 1 ≤ n) {i : ℕ} (hi : i ≤ s) (α : ℝ) :
    dpP lam1 lam2 l u z (s + 1) hs i (hi.trans (Nat.le_of_succ_le hs)) α =
      dpP lam1 lam2 l u z s (Nat.le_of_succ_le hs) i (hi.trans (Nat.le_of_succ_le hs)) α +
        ((((1 / 2 : ℝ) * (α - z ⟨s, hs⟩) ^ 2 : ℝ) : EReal) +
          omegaTerm lam2 (l ⟨s, hs⟩) (u ⟨s, hs⟩) α) := by
  have hsn : s < n := hs
  have hico1 : ∑ j ∈ Finset.Ico i (s + 1), (if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) =
      (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
        (α - z ⟨s, hs⟩) ^ 2 := by rw [Finset.sum_Ico_succ_top hi, dite_eq_left hsn]
  have hico2 : ∑ j ∈ Finset.Ico i (s + 1),
      (if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0) =
      (∑ j ∈ Finset.Ico i s,
        if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0) +
        omegaTerm lam2 (l ⟨s, hs⟩) (u ⟨s, hs⟩) α := by
    rw [Finset.sum_Ico_succ_top hi, dite_eq_left hsn]
  have hmul : (((1 / 2 : ℝ) *
      ((∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
        (α - z ⟨s, hs⟩) ^ 2) + lam1 : ℝ) : EReal) =
      (((1 / 2 : ℝ) *
        (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) + lam1 : ℝ) :
          EReal) + (((1 / 2 : ℝ) * (α - z ⟨s, hs⟩) ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  rw [dpP_def, dpP_def, hico1, hico2, hmul]; abel

/-- Formula for `dpP` at `i = s` when `s + 1 ≤ n`. -/
theorem dpP_succ_self {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs : s + 1 ≤ n) (α : ℝ) :
    dpP lam1 lam2 l u z (s + 1) hs s (Nat.le_of_succ_le hs) α =
      dpH lam1 lam2 l u z s (Nat.le_of_succ_le hs) + (lam1 : EReal) +
        ((((1 / 2 : ℝ) * (α - z ⟨s, hs⟩) ^ 2 : ℝ) : EReal) +
          omegaTerm lam2 (l ⟨s, hs⟩) (u ⟨s, hs⟩) α) := by
  have hsn : s < n := hs
  have hico1 : ∑ j ∈ Finset.Ico s (s + 1), (if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) =
      (α - z ⟨s, hs⟩) ^ 2 := by rw [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left hsn]
  have hico2 : ∑ j ∈ Finset.Ico s (s + 1),
      (if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0) =
      omegaTerm lam2 (l ⟨s, hs⟩) (u ⟨s, hs⟩) α := by
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left hsn]
  have h1 : (((1 / 2 : ℝ) * (α - z ⟨s, hs⟩) ^ 2 + lam1 : ℝ) : EReal) =
      (lam1 : EReal) + (((1 / 2 : ℝ) * (α - z ⟨s, hs⟩) ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  rw [dpP_def, hico1, hico2, h1]; abel

/-- Explicit characterization of `dpP` inside the intersection interval
`⋂ j ∈ [i..s-1], [l_j, u_j]` for `i < s ≤ n`. -/
theorem dpP_eq_of_lt {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs : s ≤ n) {i : ℕ} (hi : i < s) (α : ℝ) :
    (∀ j ∈ Finset.Ico i s, ∀ hj : j < n, α ∈ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩)) →
      dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α =
        (((dpH lam1 lam2 l u z i (hi.le.trans hs)).toReal +
          (1 / 2 : ℝ) *
            (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
          lam1 +
          (if α = 0 then (0 : ℝ) else ((s - i : ℕ) : ℝ) * lam2) : ℝ) : EReal) := by
  intro hmem
  have hH := dpH_ne_bot_ne_top hlam1 hlam2 hlu (hi.le.trans hs) (z := z)
  set hReal : ℝ := (dpH lam1 lam2 l u z i (hi.le.trans hs)).toReal
  have hH_coe : dpH lam1 lam2 l u z i (hi.le.trans hs) = (hReal : EReal) :=
    (EReal.coe_toReal hH.2 hH.1).symm
  have hterm : ∀ j ∈ Finset.Ico i s,
      (if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0) =
        ((if α = 0 then (0 : ℝ) else lam2 : ℝ) : EReal) := fun j hj ↦ by
    have hjn : j < n := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hs
    rw [dite_eq_left hjn, omegaTerm_of_mem (hmem j hj hjn)]
  have hsum : (∑ j ∈ Finset.Ico i s,
      if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0) =
      ((if α = 0 then (0 : ℝ) else ((s - i : ℕ) : ℝ) * lam2 : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, EReal.nsmul_eq_mul,
      ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    by_cases hα : α = 0 <;> simp [hα]
  rw [dpP_def, hH_coe, hsum, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

/-- Outside `⋂ j ∈ [i..s-1], [l_j, u_j]`, `dpP` equals `⊤`. -/
theorem dpP_eq_top_of_notMem {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (_hs : s ≤ n) {i : ℕ} (hi : i ≤ n) (α : ℝ)
    (hnot : ∃ j ∈ Finset.Ico i s, ∃ hj : j < n, α ∉ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩)) :
    dpP lam1 lam2 l u z s _hs i hi α = ⊤ := by
  obtain ⟨j, hj, hjn, hα⟩ := hnot
  have hH := dpH_ne_bot_ne_top hlam1 hlam2 hlu hi (z := z)
  have hsum : (∑ k ∈ Finset.Ico i s,
      if h : k < n then omegaTerm lam2 (l ⟨k, h⟩) (u ⟨k, h⟩) α else 0) = ⊤ :=
    ereal_sum_eq_top_of_mem (Finset.Ico i s) _ (fun k _ ↦ by split_ifs <;> simp) hj
      (by rw [dite_eq_left hjn, omegaTerm_of_notMem hα])
  rw [dpP_def, hsum, EReal.add_top_of_ne_bot]
  exact EReal.add_ne_bot_iff.mpr ⟨hH.1, EReal.coe_ne_bot _⟩

end DPDefinitions

end Papers.arxiv_2312_15718
