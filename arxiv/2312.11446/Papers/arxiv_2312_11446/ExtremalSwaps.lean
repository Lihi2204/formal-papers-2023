module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2312_11446.ClosedSets

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Edge-Choice Swaps, Cloning on Closed Pairs, and Degree Bounds in Extremal TCMs

This module formalizes the edge-swap machinery and multiplicity-degree bounds from Section 4.2 of
Peaslee, Sali, and Yan, `arXiv:2312.11446v1`, generalized to real bases `α > 1`, under standard
Lean axioms:

- single-triple choice reachability (`TCM.SwapReachable`),
- Lemma 4.3 (`TCM.tcmWeight_le_replaceChoice`, `TCM.tcmWeight_lt_replaceChoice`,
  `TCM.isExtremal_choice_eq_iff`),
- Lemma 4.4 (`TCM.doubleSwap`, `TCM.tcmWeight_doubleSwap_sub`, `TCM.tcmWeight_lt_doubleSwap`) and
  its general two-triple form `TCM.tcmWeight_doubleReplaceChoice_sub`,
- vertex cloning on a closed pair (`TCM.cloneClosedPair`, `TCM.tcmWeight_cloneClosedPair_add_sub`),
- multi-triple consolidation onto a fixed pair (`TCM.consolidatePair`,
  `TCM.mul_tcmWeight_consolidatePair_sub`),
- Lemma 4.6 (`TCM.card_filter_edgeMult_ge_le_of_isExtremal`, `TCM.sum_degAtMult_le_of_isExtremal`)
  together with the 4-vertex non-extremal counterexample
  `TCM.exampleNonExtremalLemma46Counterexample`.

## Source correspondence

- Lemma 4.3 (`mainr_3.tex:601`): `TCM.tcmWeight_le_replaceChoice`,
  `TCM.tcmWeight_lt_replaceChoice`, `TCM.isExtremal_choice_eq_iff`.
- Lemma 4.4 (`mainr_3.tex:618`): `TCM.doubleSwap`, `TCM.tcmWeight_doubleSwap_sub`,
  `TCM.tcmWeight_lt_doubleSwap`.
- Lemma 4.6 (`mainr_3.tex:658`): `TCM.card_filter_edgeMult_ge_le_of_isExtremal`,
  `TCM.sum_degAtMult_le_of_isExtremal`, `TCM.exampleNonExtremalLemma46Counterexample`.
-/

public section

open Set Finset

namespace Papers.arxiv_2312_11446

namespace TCM

section Swaps

variable {V : Type*}

private lemma card_triple_insert [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

private lemma choice_eq_of_eq (G : TCM V) {T₁ T₂ : Finset V}
    (h₁ : T₁.card = 3) (h₂ : T₂.card = 3) (heq : T₁ = T₂) :
    G.choice T₁ h₁ = G.choice T₂ h₂ := by
  subst heq; rfl

private lemma choice_triple_cases [DecidableEq V] (G : TCM V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hT : ({x, y, z} : Finset V).card = 3) :
    G.choice {x, y, z} hT = s(x, y) ∨ G.choice {x, y, z} hT = s(x, z) ∨
      G.choice {x, y, z} hT = s(y, z) := by
  have hmem := G.choice_mem {x, y, z} hT
  have hnd := G.not_isDiag {x, y, z} hT
  generalize G.choice {x, y, z} hT = e at hmem hnd
  induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    have ha := hmem a (Sym2.mem_mk_left a b)
    have hb := hmem b (Sym2.mem_mk_right a b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hab
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact absurd rfl hab

/-! ### Reachability via single-triple choice swaps -/

/-- `SwapReachable G₁ G₂` holds when `G₂` can be obtained from `G₁` by a finite sequence of
single-triple `replaceChoice` swaps. -/
inductive SwapReachable [DecidableEq V] : TCM V → TCM V → Prop
  | refl (G : TCM V) : SwapReachable G G
  | step {G₁ G₂ : TCM V} (T₀ : Finset V) (hT₀ : T₀.card = 3) (e : Sym2 V)
      (hmem : ∀ v ∈ e, v ∈ T₀) (hdiag : ¬ e.IsDiag) :
      SwapReachable (G₁.replaceChoice T₀ e hmem hdiag) G₂ → SwapReachable G₁ G₂

theorem SwapReachable.single [DecidableEq V] (G : TCM V) (T₀ : Finset V) (hT₀ : T₀.card = 3)
    (e : Sym2 V) (hmem : ∀ v ∈ e, v ∈ T₀) (hdiag : ¬ e.IsDiag) :
    G.SwapReachable (G.replaceChoice T₀ e hmem hdiag) :=
  SwapReachable.step T₀ hT₀ e hmem hdiag (SwapReachable.refl _)

theorem SwapReachable.trans [DecidableEq V] {G₁ G₂ G₃ : TCM V}
    (h₁₂ : G₁.SwapReachable G₂) (h₂₃ : G₂.SwapReachable G₃) : G₁.SwapReachable G₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | step T₀ hT₀ e hmem hdiag _ ih => exact SwapReachable.step T₀ hT₀ e hmem hdiag (ih h₂₃)

theorem SwapReachable.of_finite [Finite V] [DecidableEq V] (G₁ G₂ : TCM V) :
    G₁.SwapReachable G₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let diff : TCM V → Finset (Finset V) := fun H ↦
    ((Finset.univ : Finset V).powersetCard 3).filter fun T ↦
      if hT : T.card = 3 then H.choice T hT ≠ G₂.choice T hT else False
  suffices ∀ n (H : TCM V), (diff H).card = n → H.SwapReachable G₂ from
    this (diff G₁).card G₁ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn
    by_cases h0 : n = 0
    · subst h0
      have hemp : diff H = ∅ := Finset.card_eq_zero.mp hn
      have heq : H = G₂ := ext fun T hT ↦ by
        by_contra hne
        have hmem : T ∈ diff H := by
          simp [diff, Finset.mem_powersetCard, hT, hne]
        rw [hemp] at hmem
        exact Finset.notMem_empty T hmem
      exact heq ▸ SwapReachable.refl H
    · obtain ⟨T₀, hT₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (diff H).card)
      have hT₀_filter := Finset.mem_filter.mp hT₀_mem
      have hT₀ : T₀.card = 3 := (Finset.mem_powersetCard.mp hT₀_filter.1).2
      let H' := H.replaceChoice T₀ (G₂.choice T₀ hT₀) (G₂.choice_mem T₀ hT₀)
        (G₂.not_isDiag T₀ hT₀)
      have hsub : diff H' ⊆ (diff H).erase T₀ := by
        intro T hT_mem
        simp only [diff, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, Finset.mem_erase] at hT_mem ⊢
        rcases hT_mem with ⟨hc, hch⟩
        simp only [hc, ↓reduceDIte] at hch
        have hneT : T ≠ T₀ := by
          intro heq; subst heq
          exact hch (H.replaceChoice_choice_of_eq hT₀ _ _ _ rfl)
        rw [H.replaceChoice_choice_of_ne hc _ _ _ hneT] at hch
        exact ⟨hneT, hc, by simp [hc, hch]⟩
      have hlt : (diff H').card < n := by
        calc (diff H').card ≤ ((diff H).erase T₀).card := Finset.card_le_card hsub
          _ < (diff H).card := Finset.card_erase_lt_of_mem hT₀_mem
          _ = n := hn
      exact SwapReachable.step T₀ hT₀ _ _ _ (ih (diff H').card hlt H' rfl)

/-! ### Lemma 4.3: Single-triple swaps and extremal triple choices -/

private lemma one_le_sym2Mult_choice [Finite V] (G : TCM V) {T₀ : Finset V} (hT₀ : T₀.card = 3) :
    1 ≤ G.sym2Mult (G.choice T₀ hT₀) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [sym2Mult_eq_card_filter]
  exact Finset.card_pos.mpr ⟨T₀, by simp [Finset.mem_powersetCard, hT₀]⟩

/-- Factored weight-change identity for a single-triple edge swap: replacing `e₀ = G.choice T₀ hT₀`
with `e ≠ e₀` changes `w(G, α)` by `(α - 1) * (α ^ m_e - α ^ (m_{e₀} - 1))`. -/
theorem tcmWeight_replaceChoice_sub_factor [Fintype V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hne : e ≠ G.choice T₀ hT₀) (α : ℝ) :
    (G.replaceChoice T₀ e hmem hdiag).tcmWeight α - G.tcmWeight α =
      (α - 1) * (α ^ G.sym2Mult e - α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1)) := by
  rw [G.tcmWeight_replaceChoice_sub hT₀ hmem hdiag hne α]
  have hpos := G.one_le_sym2Mult_choice hT₀
  have hpow : α ^ G.sym2Mult (G.choice T₀ hT₀) =
      α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1) * α := by
    conv_lhs => rw [show G.sym2Mult (G.choice T₀ hT₀) =
      (G.sym2Mult (G.choice T₀ hT₀) - 1) + 1 by omega, pow_succ]
  rw [pow_succ, hpow]
  ring

/-- Lemma 4.3 (non-decreasing part, general `e` form): when `1 ≤ α` and `m_{e₀} ≤ m_e + 1`,
replacing `e₀ = G.choice T₀ hT₀` with `e` does not decrease `w(G, α)`. -/
theorem tcmWeight_le_replaceChoice [Fintype V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) {α : ℝ} (hα : 1 ≤ α)
    (hmult : G.sym2Mult (G.choice T₀ hT₀) ≤ G.sym2Mult e + 1) :
    G.tcmWeight α ≤ (G.replaceChoice T₀ e hmem hdiag).tcmWeight α := by
  by_cases hne : e = G.choice T₀ hT₀
  · subst hne; rw [G.replaceChoice_self hT₀]
  · have hdiff := G.tcmWeight_replaceChoice_sub_factor hT₀ hmem hdiag hne α
    have hpow : α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1) ≤ α ^ G.sym2Mult e :=
      pow_le_pow_right₀ hα (by omega)
    have hnonneg : 0 ≤ (α - 1) * (α ^ G.sym2Mult e - α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Weight-preserving swap: if `m_{e₀} = m_e + 1`, replacing `e₀` with `e` leaves `w(G, α)`
unchanged for every `α : ℝ`. -/
theorem tcmWeight_eq_replaceChoice [Fintype V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hmult : G.sym2Mult (G.choice T₀ hT₀) = G.sym2Mult e + 1)
    (α : ℝ) :
    (G.replaceChoice T₀ e hmem hdiag).tcmWeight α = G.tcmWeight α := by
  have hne : e ≠ G.choice T₀ hT₀ := fun h ↦ by rw [h] at hmult; omega
  have hdiff := G.tcmWeight_replaceChoice_sub_factor hT₀ hmem hdiag hne α
  have hsub : G.sym2Mult (G.choice T₀ hT₀) - 1 = G.sym2Mult e := by omega
  rw [hsub, sub_self, mul_zero] at hdiff
  linarith

/-- Lemma 4.3 (strictly increasing part, general `e` form): when `1 < α` and `m_{e₀} ≤ m_e`,
replacing `e₀ = G.choice T₀ hT₀` with `e ≠ e₀` strictly increases `w(G, α)`. -/
theorem tcmWeight_lt_replaceChoice [Fintype V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hne : e ≠ G.choice T₀ hT₀) {α : ℝ} (hα : 1 < α)
    (hmult : G.sym2Mult (G.choice T₀ hT₀) ≤ G.sym2Mult e) :
    G.tcmWeight α < (G.replaceChoice T₀ e hmem hdiag).tcmWeight α := by
  have hpos := G.one_le_sym2Mult_choice hT₀
  have hdiff := G.tcmWeight_replaceChoice_sub_factor hT₀ hmem hdiag hne α
  have hpow : α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1) < α ^ G.sym2Mult e :=
    pow_lt_pow_right₀ hα (by omega)
  have hpos_prod : 0 < (α - 1) * (α ^ G.sym2Mult e - α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Lemma 4.3 (first part, vertex form, `mainr_3.tex:601`): if `x, y, z` are distinct, `xz` is
chosen in `{x, y, z}`, and `m_{xz} ≤ m_{xy} + 1`, then swapping to `xy` does not decrease
`w(G, α)` for `1 ≤ α` (and strictly increases it when `1 < α` and `m_{xz} ≤ m_{xy}`). -/
theorem tcmWeight_le_replaceChoice_triple [Fintype V] [DecidableEq V] (G : TCM V)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ({x, y, z} : Finset V).card = 3) (hch : G.choice {x, y, z} hT = s(x, z))
    {α : ℝ} (hα : 1 ≤ α) (hmult : G.edgeMult x z ≤ G.edgeMult x y + 1) :
    G.tcmWeight α ≤ (G.replaceChoice {x, y, z} s(x, y)
      (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
      (Sym2.mk_isDiag_iff.not.mpr hxy)).tcmWeight α := by
  refine G.tcmWeight_le_replaceChoice hT _ _ hα ?_
  rw [hch, ← edgeMult_def, ← edgeMult_def]
  exact hmult

theorem tcmWeight_lt_replaceChoice_triple [Fintype V] [DecidableEq V] (G : TCM V)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hT : ({x, y, z} : Finset V).card = 3) (hch : G.choice {x, y, z} hT = s(x, z))
    {α : ℝ} (hα : 1 < α) (hmult : G.edgeMult x z ≤ G.edgeMult x y) :
    G.tcmWeight α < (G.replaceChoice {x, y, z} s(x, y)
      (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
      (Sym2.mk_isDiag_iff.not.mpr hxy)).tcmWeight α := by
  have hne : s(x, y) ≠ G.choice {x, y, z} hT := by
    rw [hch]; intro h
    rcases Sym2.eq_iff.mp h with ⟨_, hyz'⟩ | ⟨_, hyx⟩
    · exact hyz hyz'
    · exact hxy hyx.symm
  refine G.tcmWeight_lt_replaceChoice hT _ _ hne hα ?_
  rw [hch, ← edgeMult_def, ← edgeMult_def]
  exact hmult

/-- Lemma 4.3 (second part, `mainr_3.tex:604`): in an extremal TCM for `1 < α`, on any three
distinct vertices `x, y, z`, edge `xy` is chosen in `{x, y, z}` iff `m_{xy} > m_{xz}` and
`m_{xy} > m_{yz}`. -/
theorem isExtremal_choice_eq_iff [Fintype V] [DecidableEq V] {G : TCM V} {α : ℝ}
    (hα : 1 < α) (hG : G.IsExtremal α) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hT : ({x, y, z} : Finset V).card = 3) :
    (G.edgeMult x z < G.edgeMult x y ∧ G.edgeMult y z < G.edgeMult x y) ↔
      G.choice {x, y, z} hT = s(x, y) := by
  have hmax := (G.isExtremal_iff_le α).mp hG
  constructor
  · rintro ⟨hxz_lt, hyz_lt⟩
    rcases G.choice_triple_cases hxy hxz hyz hT with hch | hch | hch
    · exact hch
    · exfalso
      have hlt := G.tcmWeight_lt_replaceChoice_triple hxy hxz hyz hT hch hα hxz_lt.le
      exact not_lt_of_ge (hmax _) hlt
    · exfalso
      have h3' : ({y, x, z} : Finset V).card = 3 := card_triple_insert hxy.symm hyz.symm hxz.symm
      have heq : ({y, x, z} : Finset V) = {x, y, z} := Finset.insert_comm y x {z}
      have hch' : G.choice {y, x, z} h3' = s(y, z) :=
        (G.choice_eq_of_eq h3' hT heq).trans hch
      have hlt := G.tcmWeight_lt_replaceChoice_triple hxy.symm hyz hxz h3' hch' hα
        (by rw [G.edgeMult_comm y x]; exact hyz_lt.le)
      exact not_lt_of_ge (hmax _) hlt
  · intro hch
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have h3' : ({x, z, y} : Finset V).card = 3 := card_triple_insert hxz hxy.symm hyz
      have heq : ({x, z, y} : Finset V) = {x, y, z} := congrArg (insert x) (Finset.pair_comm z y)
      have hch' : G.choice {x, z, y} h3' = s(x, y) := (G.choice_eq_of_eq h3' hT heq).trans hch
      have hlt := G.tcmWeight_lt_replaceChoice_triple hxz hxy hyz.symm h3' hch' hα hle
      exact not_lt_of_ge (hmax _) hlt
    · by_contra hle; push Not at hle
      have h3' : ({y, z, x} : Finset V).card = 3 := card_triple_insert hyz hxy hxz
      have heq : ({y, z, x} : Finset V) = {x, y, z} := by
        rw [Finset.pair_comm z x, Finset.insert_comm y x]
      have hch' : G.choice {y, z, x} h3' = s(y, x) :=
        (G.choice_eq_of_eq h3' hT heq).trans (hch.trans Sym2.eq_swap)
      have hlt := G.tcmWeight_lt_replaceChoice_triple hyz hxy.symm hxz.symm h3' hch' hα
        (by rw [G.edgeMult_comm y x]; exact hle)
      exact not_lt_of_ge (hmax _) hlt

/-! ### Lemma 4.4: Simultaneous two-triple swaps -/

/-- General two-triple swap formula: if `T₁ ≠ T₂` both choose `e₀`, and we replace `T₁`'s choice
with `e₁ ≠ e₀` and `T₂`'s choice with `e₂ ≠ e₀` (`e₁ ≠ e₂`) where `m_{e₀} = m_{e₁} + 1` and
`m_{e₀} = m_{e₂} + 1`, then `w` increases by `α ^ (m_{e₀} - 2) * (α - 1) ^ 2`. -/
theorem tcmWeight_doubleReplaceChoice_sub [Fintype V] [DecidableEq V] (G : TCM V)
    {T₁ T₂ : Finset V} (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3) (hTne : T₁ ≠ T₂)
    {e₀ e₁ e₂ : Sym2 V} (hc₁ : G.choice T₁ hT₁ = e₀) (hc₂ : G.choice T₂ hT₂ = e₀)
    (hm₁ : ∀ v ∈ e₁, v ∈ T₁) (hd₁ : ¬ e₁.IsDiag) (hne₁ : e₁ ≠ e₀)
    (hm₂ : ∀ v ∈ e₂, v ∈ T₂) (hd₂ : ¬ e₂.IsDiag) (hne₂ : e₂ ≠ e₀) (hne₁₂ : e₁ ≠ e₂)
    (hmult₁ : G.sym2Mult e₀ = G.sym2Mult e₁ + 1)
    (hmult₂ : G.sym2Mult e₀ = G.sym2Mult e₂ + 1) (α : ℝ) :
    let G₁ := G.replaceChoice T₁ e₁ hm₁ hd₁
    let G₂ := G₁.replaceChoice T₂ e₂ hm₂ hd₂
    G₂.tcmWeight α - G.tcmWeight α = α ^ (G.sym2Mult e₀ - 2) * (α - 1) ^ 2 := by
  intro G₁ G₂
  have h2_le : 2 ≤ G.sym2Mult e₀ := by
    rw [sym2Mult_eq_card_filter]
    have hsub : ({T₁, T₂} : Finset (Finset V)) ⊆
        ((Finset.univ : Finset V).powersetCard 3).filter
          (fun T ↦ if hT : T.card = 3 then G.choice T hT = e₀ else False) := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · simp [Finset.mem_powersetCard, hT₁, hc₁]
      · rw [Finset.mem_singleton.mp hT']
        simp [Finset.mem_powersetCard, hT₂, hc₂]
    calc 2 = ({T₁, T₂} : Finset (Finset V)).card := (Finset.card_pair hTne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hw₁ : G₁.tcmWeight α = G.tcmWeight α :=
    G.tcmWeight_eq_replaceChoice hT₁ hm₁ hd₁ (hc₁ ▸ hmult₁) α
  have hc₂' : G₁.choice T₂ hT₂ = e₀ :=
    (G.replaceChoice_choice_of_ne hT₂ e₁ hm₁ hd₁ hTne.symm).trans hc₂
  have hm_e₀ : G₁.sym2Mult e₀ = G.sym2Mult e₀ - 1 := by
    have h := G.sym2Mult_replaceChoice_self hT₁ hm₁ hd₁ (hc₁ ▸ hne₁)
    change G₁.sym2Mult (G.choice T₁ hT₁) + 1 = G.sym2Mult (G.choice T₁ hT₁) at h
    rw [hc₁] at h; omega
  have hm_e₂ : G₁.sym2Mult e₂ = G.sym2Mult e₂ :=
    G.sym2Mult_replaceChoice_ne hT₁ hm₁ hd₁ hne₁₂.symm (hc₁ ▸ hne₂)
  have hw₂ := G₁.tcmWeight_replaceChoice_sub_factor hT₂ hm₂ hd₂ (hc₂' ▸ hne₂) α
  rw [hc₂', hm_e₀, hm_e₂] at hw₂
  have heq_m2 : G.sym2Mult e₂ = (G.sym2Mult e₀ - 2) + 1 := by omega
  have heq_m0 : G.sym2Mult e₀ - 1 - 1 = G.sym2Mult e₀ - 2 := by omega
  rw [heq_m0, heq_m2, pow_succ] at hw₂
  linarith [show (α - 1) * (α ^ (G.sym2Mult e₀ - 2) * α - α ^ (G.sym2Mult e₀ - 2)) =
    α ^ (G.sym2Mult e₀ - 2) * (α - 1) ^ 2 by ring]

/-- The two-triple swap of Lemma 4.4 (`mainr_3.tex:618`): swap `xy` to `xz` in `{x, y, z}` and
`xy` to `xw` in `{x, y, w}`. -/
@[expose] def doubleSwap [DecidableEq V] (G : TCM V) (x y z w : V)
    (hxz : x ≠ z) (hxw : x ≠ w) : TCM V :=
  let G₁ := G.replaceChoice {x, y, z} s(x, z)
    (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
    (Sym2.mk_isDiag_iff.not.mpr hxz)
  G₁.replaceChoice {x, y, w} s(x, w)
    (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
    (Sym2.mk_isDiag_iff.not.mpr hxw)

/-- Exact weight gain of `doubleSwap` for arbitrary `α : ℝ`. -/
theorem tcmWeight_doubleSwap_sub [Fintype V] [DecidableEq V] (G : TCM V)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) (hT₁ : ({x, y, z} : Finset V).card = 3)
    (hT₂ : ({x, y, w} : Finset V).card = 3)
    (hc₁ : G.choice {x, y, z} hT₁ = s(x, y)) (hc₂ : G.choice {x, y, w} hT₂ = s(x, y))
    (hm₁ : G.edgeMult x y = G.edgeMult x z + 1)
    (hm₂ : G.edgeMult x y = G.edgeMult x w + 1) (α : ℝ) :
    (G.doubleSwap x y z w hxz hxw).tcmWeight α - G.tcmWeight α =
      α ^ (G.edgeMult x y - 2) * (α - 1) ^ 2 := by
  have hTne : ({x, y, z} : Finset V) ≠ {x, y, w} := by
    intro h
    have hz : z ∈ ({x, y, w} : Finset V) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hxz rfl
    · exact hyz rfl
    · exact hzw rfl
  have hne₁ : s(x, z) ≠ s(x, y) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hyz h2.symm
    · exact hxz h2.symm
  have hne₂ : s(x, w) ≠ s(x, y) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hyw h2.symm
    · exact hxw h2.symm
  have hne₁₂ : s(x, z) ≠ s(x, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hzw h2
    · exact hxz h2.symm
  exact G.tcmWeight_doubleReplaceChoice_sub hT₁ hT₂ hTne hc₁ hc₂
    (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
    (Sym2.mk_isDiag_iff.not.mpr hxz) hne₁
    (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
    (Sym2.mk_isDiag_iff.not.mpr hxw) hne₂ hne₁₂ hm₁ hm₂ α

/-- Lemma 4.4 (`mainr_3.tex:618`): for `1 < α`, if `x, y, z, w` are distinct, `m_{xy} = m_{xz} + 1
= m_{xw} + 1`, and `xy` is chosen in both `{x, y, z}` and `{x, y, w}`, then `doubleSwap` strictly
increases `w(G, α)`. -/
theorem tcmWeight_lt_doubleSwap [Fintype V] [DecidableEq V] (G : TCM V)
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) (hT₁ : ({x, y, z} : Finset V).card = 3)
    (hT₂ : ({x, y, w} : Finset V).card = 3)
    (hc₁ : G.choice {x, y, z} hT₁ = s(x, y)) (hc₂ : G.choice {x, y, w} hT₂ = s(x, y))
    (hm₁ : G.edgeMult x y = G.edgeMult x z + 1)
    (hm₂ : G.edgeMult x y = G.edgeMult x w + 1) {α : ℝ} (hα : 1 < α) :
    G.tcmWeight α < (G.doubleSwap x y z w hxz hxw).tcmWeight α := by
  have hdiff := G.tcmWeight_doubleSwap_sub hxy hxz hxw hyz hyw hzw hT₁ hT₂ hc₁ hc₂ hm₁ hm₂ α
  have hpos : 0 < α ^ (G.edgeMult x y - 2) * (α - 1) ^ 2 :=
    mul_pos (pow_pos (by linarith) _) (sq_pos_of_pos (by linarith))
  linarith

/-! ### Cloning a closed pair (`cloneClosedPair`) -/

private def cloneChoiceAux [DecidableEq V] (G : TCM V) (a b : V) (hab : a ≠ b)
    (T : Finset V) (hT : T.card = 3) :
    {e : Sym2 V // (∀ v ∈ e, v ∈ T) ∧ ¬ e.IsDiag} :=
  if ha : a ∈ T then
    if hb : b ∈ T then
      ⟨s(a, b), fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption,
        Sym2.mk_isDiag_iff.not.mpr hab⟩
    else ⟨G.choice T hT, G.choice_mem T hT, G.not_isDiag T hT⟩
  else if hb : b ∈ T then
    let T' : Finset V := insert a (T.erase b)
    have hT' : T'.card = 3 := by
      have ha' : a ∉ T.erase b := fun hm ↦ ha (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem ha', Finset.card_erase_of_mem hb, hT]
    let f : V → V := fun v ↦ if v = a then b else v
    ⟨(G.choice T' hT').map f,
      fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
        have hvT' := G.choice_mem T' hT' v hv
        rcases Finset.mem_insert.mp hvT' with rfl | hv'
        · simp [f, hb]
        · have hvne : v ≠ a := fun h ↦ ha (h ▸ Finset.mem_of_mem_erase hv')
          simp [f, hvne, Finset.mem_of_mem_erase hv'],
      fun hdiag ↦ by
        obtain ⟨u, v, huv_eq⟩ := Sym2.exists.mp ⟨G.choice T' hT', rfl⟩
        have huT' : u ∈ T' := G.choice_mem T' hT' u (huv_eq ▸ Sym2.mem_mk_left u v)
        have hvT' : v ∈ T' := G.choice_mem T' hT' v (huv_eq ▸ Sym2.mem_mk_right u v)
        have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := huv_eq ▸ G.not_isDiag T' hT'
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        rw [huv_eq, Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
        have hfu : f u = f v := hdiag
        dsimp only [f] at hfu
        split_ifs at hfu with hu hv hv
        · exact huv (hu.trans hv.symm)
        · have hv_er : v ∈ T.erase b := (Finset.mem_insert.mp hvT').resolve_left hv
          exact (Finset.mem_erase.mp hv_er).1 hfu.symm
        · have hu_er : u ∈ T.erase b := (Finset.mem_insert.mp huT').resolve_left hu
          exact (Finset.mem_erase.mp hu_er).1 hfu
        · exact huv hfu⟩
  else ⟨G.choice T hT, G.choice_mem T hT, G.not_isDiag T hT⟩

/-- Given distinct vertices `a ≠ b`, `G.cloneClosedPair a b hab` (`G_a`) chooses `s(a, b)` on every
triple containing both `a` and `b`, copies `G`'s choice on `{a, u, v}` (replacing `a` with `b`)
onto `{b, u, v}` for `u, v ∉ {a, b}`, and leaves all other triples unchanged. -/
def cloneClosedPair [DecidableEq V] (G : TCM V) (a b : V) (hab : a ≠ b) : TCM V where
  choice T hT := (cloneChoiceAux G a b hab T hT).1
  choice_mem T hT := (cloneChoiceAux G a b hab T hT).2.1
  not_isDiag T hT := (cloneChoiceAux G a b hab T hT).2.2

private lemma cloneClosedPair_choice_eq_aux [DecidableEq V] (G : TCM V) (a b : V) (hab : a ≠ b)
    (T : Finset V) (hT : T.card = 3) :
    (G.cloneClosedPair a b hab).choice T hT = (cloneChoiceAux G a b hab T hT).1 :=
  rfl

theorem cloneClosedPair_choice_pair [DecidableEq V] (G : TCM V) {a b : V} (hab : a ≠ b)
    {T : Finset V} (hT : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) :
    (G.cloneClosedPair a b hab).choice T hT = s(a, b) := by
  rw [G.cloneClosedPair_choice_eq_aux]
  simp [cloneChoiceAux, ha, hb]

theorem cloneClosedPair_choice_of_notMem [DecidableEq V] (G : TCM V) {a b : V} (hab : a ≠ b)
    {T : Finset V} (hT : T.card = 3) (hb : b ∉ T) :
    (G.cloneClosedPair a b hab).choice T hT = G.choice T hT := by
  rw [G.cloneClosedPair_choice_eq_aux]
  by_cases ha : a ∈ T <;> simp [cloneChoiceAux, ha, hb]

theorem cloneClosedPair_choice_copy [DecidableEq V] (G : TCM V) {a b u v : V}
    (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hT : ({b, u, v} : Finset V).card = 3) (hT' : ({a, u, v} : Finset V).card = 3) :
    (G.cloneClosedPair a b hab).choice {b, u, v} hT =
      (G.choice {a, u, v} hT').map (fun w ↦ if w = a then b else w) := by
  have ha : a ∉ ({b, u, v} : Finset V) := by simp [hab, hua.symm, hva.symm]
  have hb : b ∈ ({b, u, v} : Finset V) := by simp
  have her : insert a (({b, u, v} : Finset V).erase b) = {a, u, v} := by
    have hb_not : b ∉ ({u, v} : Finset V) := by simp [hub.symm, hvb.symm]
    rw [Finset.erase_insert hb_not]
  rw [G.cloneClosedPair_choice_eq_aux]
  simp only [cloneChoiceAux, ha, ↓reduceDIte, hb]
  congr 1
  exact G.choice_eq_of_eq _ hT' her

private lemma injOn_cloneMap [DecidableEq V] {a b u v : V}
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    Set.InjOn (fun w ↦ if w = a then b else w) ({a, u, v} : Finset V) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [↓reduceIte, hua, hva] at hxy ⊢
  · exact absurd hxy.symm hub
  · exact absurd hxy.symm hvb
  · exact absurd hxy hub
  · exact hxy
  · exact absurd hxy hvb
  · exact hxy

theorem cloneClosedPair_choice_eq_pair_iff [DecidableEq V] (G : TCM V) {a b u v : V}
    (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hT : ({b, u, v} : Finset V).card = 3) (hT' : ({a, u, v} : Finset V).card = 3) :
    (G.cloneClosedPair a b hab).choice {b, u, v} hT = s(u, v) ↔
      G.choice {a, u, v} hT' = s(u, v) := by
  rw [G.cloneClosedPair_choice_copy hab hua hub hva hvb hT hT']
  let f : V → V := fun w ↦ if w = a then b else w
  have hf_inj : Set.InjOn f ({a, u, v} : Finset V) := injOn_cloneMap hua hub hva hvb
  constructor
  · intro hmap
    generalize hc : G.choice {a, u, v} hT' = c at hmap
    have hc_mem : ∀ w ∈ c, w ∈ ({a, u, v} : Finset V) := hc ▸ G.choice_mem {a, u, v} hT'
    induction c using Sym2.ind with | _ x y =>
      rw [Sym2.map_mk] at hmap
      have hx : x ∈ ({a, u, v} : Finset V) := hc_mem x (Sym2.mem_mk_left x y)
      have hy : y ∈ ({a, u, v} : Finset V) := hc_mem y (Sym2.mem_mk_right x y)
      have hfu : f u = u := by simp [f, hua]
      have hfv : f v = v := by simp [f, hva]
      change s(f x, f y) = s(u, v) at hmap
      rw [← hfu, ← hfv] at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf_inj hx (by simp) h1, hf_inj hy (by simp) h2]
      · rw [hf_inj hx (by simp) h1, hf_inj hy (by simp) h2, Sym2.eq_swap]
  · intro hc
    rw [hc, Sym2.map_mk]
    simp [hua, hva]

theorem cloneClosedPair_choice_eq_right_iff [DecidableEq V] (G : TCM V) {a b u v : V}
    (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hT : ({b, u, v} : Finset V).card = 3) (hT' : ({a, u, v} : Finset V).card = 3) :
    (G.cloneClosedPair a b hab).choice {b, u, v} hT = s(b, u) ↔
      G.choice {a, u, v} hT' = s(a, u) := by
  rw [G.cloneClosedPair_choice_copy hab hua hub hva hvb hT hT']
  let f : V → V := fun w ↦ if w = a then b else w
  have hf_inj : Set.InjOn f ({a, u, v} : Finset V) := injOn_cloneMap hua hub hva hvb
  constructor
  · intro hmap
    generalize hc : G.choice {a, u, v} hT' = c at hmap
    have hc_mem : ∀ w ∈ c, w ∈ ({a, u, v} : Finset V) := hc ▸ G.choice_mem {a, u, v} hT'
    induction c using Sym2.ind with | _ x y =>
      rw [Sym2.map_mk] at hmap
      have hx : x ∈ ({a, u, v} : Finset V) := hc_mem x (Sym2.mem_mk_left x y)
      have hy : y ∈ ({a, u, v} : Finset V) := hc_mem y (Sym2.mem_mk_right x y)
      have hfa : f a = b := by simp [f]
      have hfu : f u = u := by simp [f, hua]
      change s(f x, f y) = s(b, u) at hmap
      rw [← hfa, ← hfu] at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf_inj hx (by simp) h1, hf_inj hy (by simp) h2]
      · rw [hf_inj hx (by simp) h1, hf_inj hy (by simp) h2, Sym2.eq_swap]
  · intro hc
    rw [hc, Sym2.map_mk]
    simp [hua]

theorem edgeMult_cloneClosedPair_pair [Fintype V] [DecidableEq V] (G : TCM V) {a b : V}
    (hab : a ≠ b) :
    (G.cloneClosedPair a b hab).edgeMult a b = Fintype.card V - 2 := by
  rw [← isClosedSet_pair_iff _ hab, isClosedSet_iff_choice_pair]
  intro x y z hx hy _ hxy hT
  have hsym : s(x, y) = s(a, b) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy
  have haT : a ∈ ({x, y, z} : Finset V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | simp
  have hbT : b ∈ ({x, y, z} : Finset V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | simp
  rw [G.cloneClosedPair_choice_pair hab hT haT hbT, hsym]

theorem isClosedSet_pair_cloneClosedPair [Finite V] [DecidableEq V] (G : TCM V) {a b : V}
    (hab : a ≠ b) : (G.cloneClosedPair a b hab).IsClosedSet ({a, b} : Set V) := by
  have : Fintype V := Fintype.ofFinite V
  exact (isClosedSet_pair_iff _ hab).mpr (G.edgeMult_cloneClosedPair_pair hab)

theorem edgeMult_cloneClosedPair_left [Finite V] [DecidableEq V] {G : TCM V} {a b u : V}
    (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V)) (hua : u ≠ a) (hub : u ≠ b) :
    (G.cloneClosedPair a b hab).edgeMult a u = G.edgeMult a u := by
  have : Fintype V := Fintype.ofFinite V
  rw [(G.cloneClosedPair a b hab).edgeMult_eq_card_third hua.symm,
    G.edgeMult_eq_card_third hua.symm]
  congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_singleton, not_or, true_and]
  refine and_congr_right fun ⟨hza, hzu⟩ ↦ ?_
  have h3 := card_triple_insert hua.symm hza hzu
  simp only [h3, ↓reduceDIte]
  by_cases hzb : z = b
  · subst z
    have hc1 := G.cloneClosedPair_choice_pair hab h3 (by simp) (by simp)
    have hc2 : G.choice {a, u, b} h3 = s(a, b) :=
      hS {a, u, b} h3 a b u (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp [hua, hub]) hab
    rw [hc1, hc2]
  · rw [G.cloneClosedPair_choice_of_notMem hab h3 (by simp [hab.symm, hub.symm, Ne.symm hzb])]

theorem edgeMult_cloneClosedPair_right [Finite V] [DecidableEq V] {G : TCM V} {a b u : V}
    (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V)) (hua : u ≠ a) (hub : u ≠ b) :
    (G.cloneClosedPair a b hab).edgeMult b u = G.edgeMult a u := by
  have : Fintype V := Fintype.ofFinite V
  rw [(G.cloneClosedPair a b hab).edgeMult_eq_card_third hub.symm,
    G.edgeMult_eq_card_third hua.symm]
  refine Finset.card_bij (fun z _ ↦ z) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and] at hz ⊢
    rcases hz with ⟨⟨hzb, hzu⟩, hch⟩
    have h3b := card_triple_insert hub.symm hzb hzu
    simp only [h3b, ↓reduceDIte] at hch
    have hza : z ≠ a := by
      intro hza_eq; subst z
      rw [G.cloneClosedPair_choice_pair hab h3b (by simp) (by simp)] at hch
      rcases Sym2.eq_iff.mp hch with ⟨hab', _⟩ | ⟨hau, _⟩
      · exact hab hab'
      · exact hua hau.symm
    have h3a := card_triple_insert hua.symm hza hzu
    refine ⟨⟨hza, hzu⟩, ?_⟩
    simp only [h3a, ↓reduceDIte]
    exact (G.cloneClosedPair_choice_eq_right_iff hab hua hub hza hzb h3b h3a).mp hch
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and] at hz
    rcases hz with ⟨⟨hza, hzu⟩, hch⟩
    have h3a := card_triple_insert hua.symm hza hzu
    simp only [h3a, ↓reduceDIte] at hch
    have hzb : z ≠ b := by
      intro hzb_eq; subst z
      have hc2 : G.choice {a, u, b} h3a = s(a, b) :=
        hS {a, u, b} h3a a b u (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp [hua, hub]) hab
      rw [hc2] at hch
      rcases Sym2.eq_iff.mp hch with ⟨_, hbu⟩ | ⟨hau, _⟩
      · exact hub hbu.symm
      · exact hua hau.symm
    have h3b := card_triple_insert hub.symm hzb hzu
    refine ⟨z, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and, hzb, hzu, not_false_eq_true, and_self, h3b,
      ↓reduceDIte]
    exact (G.cloneClosedPair_choice_eq_right_iff hab hua hub hza hzb h3b h3a).mpr hch

private lemma edgeMult_outside_pair_split [Fintype V] [DecidableEq V] (H : TCM V)
    {a b u v : V} (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (huv : u ≠ v) (h3a : ({a, u, v} : Finset V).card = 3)
    (h3b : ({b, u, v} : Finset V).card = 3) :
    H.edgeMult u v =
      (if H.choice {a, u, v} h3a = s(u, v) then 1 else 0) +
      (if H.choice {b, u, v} h3b = s(u, v) then 1 else 0) +
      ((Finset.univ \ {a, b, u, v}).filter fun z ↦
        if h : ({u, v, z} : Finset V).card = 3 then
          H.choice {u, v, z} h = s(u, v) else False).card := by
  rw [H.edgeMult_eq_card_third huv]
  have hset : (Finset.univ \ {u, v} : Finset V) =
      insert a (insert b (Finset.univ \ {a, b, u, v})) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    by_cases hza : z = a
    · subst z; simp [hua.symm, hva.symm]
    · by_cases hzb : z = b
      · subst z; simp [hub.symm, hvb.symm]
      · simp [hza, hzb]
  have ha_not : a ∉ insert b (Finset.univ \ ({a, b, u, v} : Finset V)) := by simp [hab]
  have hb_not : b ∉ Finset.univ \ ({a, b, u, v} : Finset V) := by simp
  have h3ua := card_triple_insert huv hua.symm hva.symm
  have h3ub := card_triple_insert huv hub.symm hvb.symm
  have heqa : ({u, v, a} : Finset V) = {a, u, v} := by
    rw [Finset.pair_comm v a, Finset.insert_comm u a]
  have heqb : ({u, v, b} : Finset V) = {b, u, v} := by
    rw [Finset.pair_comm v b, Finset.insert_comm u b]
  rw [hset, Finset.filter_insert, Finset.filter_insert]
  have hca : H.choice {u, v, a} h3ua = H.choice {a, u, v} h3a := H.choice_eq_of_eq h3ua h3a heqa
  have hcb : H.choice {u, v, b} h3ub = H.choice {b, u, v} h3b := H.choice_eq_of_eq h3ub h3b heqb
  by_cases ha_ch : H.choice {a, u, v} h3a = s(u, v) <;>
    by_cases hb_ch : H.choice {b, u, v} h3b = s(u, v)
  · simp only [h3ua, ↓reduceDIte, hca, ha_ch, ↓reduceIte, h3ub, hcb, hb_ch]
    rw [Finset.card_insert_of_notMem (by
      intro hm; rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hab rfl
      · exact ha_not (Finset.mem_insert_of_mem (Finset.mem_filter.mp hm').1)),
      Finset.card_insert_of_notMem (fun hm ↦ hb_not (Finset.mem_filter.mp hm).1)]
    omega
  · simp only [h3ua, ↓reduceDIte, hca, ha_ch, ↓reduceIte, h3ub, hcb, hb_ch]
    rw [Finset.card_insert_of_notMem (fun hm ↦
      ha_not (Finset.mem_insert_of_mem (Finset.mem_filter.mp hm).1))]
    omega
  · simp only [h3ua, ↓reduceDIte, hca, ha_ch, ↓reduceIte, h3ub, hcb, hb_ch]
    rw [Finset.card_insert_of_notMem (fun hm ↦ hb_not (Finset.mem_filter.mp hm).1)]
    omega
  · simp only [h3ua, ↓reduceDIte, hca, ha_ch, ↓reduceIte, h3ub, hcb, hb_ch, add_zero, zero_add]

theorem edgeMult_cloneClosedPair_other [Fintype V] [DecidableEq V] (G : TCM V)
    {a b u v : V} (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (huv : u ≠ v) (h3a : ({a, u, v} : Finset V).card = 3) :
    (G.cloneClosedPair a b hab).edgeMult u v =
      2 * (if G.choice {a, u, v} h3a = s(u, v) then 1 else 0) +
        ((Finset.univ \ {a, b, u, v}).filter fun z ↦
          if h : ({u, v, z} : Finset V).card = 3 then
            G.choice {u, v, z} h = s(u, v) else False).card := by
  have h3b' : ({b, u, v} : Finset V).card = 3 := card_triple_insert hub.symm hvb huv.symm
  rw [(G.cloneClosedPair a b hab).edgeMult_outside_pair_split hab hua hub hva hvb huv h3a h3b']
  have h_a : (G.cloneClosedPair a b hab).choice {a, u, v} h3a = G.choice {a, u, v} h3a :=
    G.cloneClosedPair_choice_of_notMem hab h3a (by simp [hab.symm, hub.symm, hvb.symm])
  have h_b : ((G.cloneClosedPair a b hab).choice {b, u, v} h3b' = s(u, v)) ↔
      (G.choice {a, u, v} h3a = s(u, v)) :=
    G.cloneClosedPair_choice_eq_pair_iff hab hua hub hva hvb h3b' h3a
  have hfilt : ((Finset.univ \ {a, b, u, v}).filter fun z ↦
        if h : ({u, v, z} : Finset V).card = 3 then
          (G.cloneClosedPair a b hab).choice {u, v, z} h = s(u, v) else False) =
      ((Finset.univ \ {a, b, u, v}).filter fun z ↦
        if h : ({u, v, z} : Finset V).card = 3 then
          G.choice {u, v, z} h = s(u, v) else False) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and]
    refine and_congr_right fun ⟨hza, hzb, hzu, hzv⟩ ↦ ?_
    have h3 := card_triple_insert huv hzu hzv
    simp only [h3, ↓reduceDIte]
    rw [G.cloneClosedPair_choice_of_notMem hab h3 (by simp [hub.symm, hvb.symm, Ne.symm hzb])]
  rw [h_a, hfilt]
  simp only [h_b]
  omega

/-- `G.outsidePairDisagree a b u v` is `true` when `{a, u, v}` and `{b, u, v}` are 3-element sets
on which `G` disagrees about whether `s(u, v)` is chosen. -/
@[expose] def outsidePairDisagree [DecidableEq V] (G : TCM V) (a b u v : V) : Bool :=
  if h : ({a, u, v} : Finset V).card = 3 ∧ ({b, u, v} : Finset V).card = 3 then
    decide (G.choice {a, u, v} h.1 = s(u, v)) != decide (G.choice {b, u, v} h.2 = s(u, v))
  else false

/-- Number of vertices `z ∉ {a, b, u, v}` for which `G` chooses `s(u, v)` in `{u, v, z}`. -/
@[expose] def outsidePairCommonMult [Fintype V] [DecidableEq V] (G : TCM V) (a b u v : V) : ℕ :=
  ((Finset.univ \ {a, b, u, v}).filter fun z ↦
    if h : ({u, v, z} : Finset V).card = 3 then G.choice {u, v, z} h = s(u, v) else False).card

private lemma two_mul_tcmWeight_pair_split [Fintype V] [DecidableEq V] (H : TCM V)
    {a b : V} (hab : a ≠ b) (α : ℝ) :
    2 * H.tcmWeight α =
      2 * α ^ H.edgeMult a b +
        2 * (∑ u ∈ Finset.univ \ {a, b}, (α ^ H.edgeMult a u + α ^ H.edgeMult b u)) +
        ∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
          if u ≠ v then α ^ H.edgeMult u v else 0 := by
  let AB : Finset V := {a, b}
  let U : Finset V := Finset.univ \ {a, b}
  have hdisj : Disjoint AB U := Finset.disjoint_sdiff
  have hunion : AB ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ AB)
  have h2 := H.tcmWeight_eq_half_sum_ne α
  have hsum : 2 * H.tcmWeight α =
      ∑ x ∈ Finset.univ, ∑ y ∈ Finset.univ, if x ≠ y then α ^ H.edgeMult x y else 0 := by
    linarith
  conv_lhs => rw [hsum, ← hunion, Finset.sum_union hdisj]
  have h1 : (∑ x ∈ AB, ∑ y ∈ AB ∪ U, if x ≠ y then α ^ H.edgeMult x y else 0) =
      2 * α ^ H.edgeMult a b +
        ∑ u ∈ U, (α ^ H.edgeMult a u + α ^ H.edgeMult b u) := by
    rw [Finset.sum_pair hab, Finset.sum_union hdisj, Finset.sum_union hdisj,
      Finset.sum_pair hab, Finset.sum_pair hab]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hab, not_false_eq_true, hab.symm, zero_add,
      add_zero, H.edgeMult_comm b a]
    have haU : ∀ u ∈ U, a ≠ u := fun u hu h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hbU : ∀ u ∈ U, b ≠ u := fun u hu h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hsum_a : (∑ y ∈ U, if a ≠ y then α ^ H.edgeMult a y else 0) =
        ∑ u ∈ U, α ^ H.edgeMult a u :=
      Finset.sum_congr rfl fun u hu ↦ by simp [haU u hu]
    have hsum_b : (∑ y ∈ U, if b ≠ y then α ^ H.edgeMult b y else 0) =
        ∑ u ∈ U, α ^ H.edgeMult b u :=
      Finset.sum_congr rfl fun u hu ↦ by simp [hbU u hu]
    rw [hsum_a, hsum_b, Finset.sum_add_distrib]
    ring
  have h2_part : (∑ x ∈ U, ∑ y ∈ AB ∪ U, if x ≠ y then α ^ H.edgeMult x y else 0) =
      (∑ u ∈ U, (α ^ H.edgeMult a u + α ^ H.edgeMult b u)) +
        ∑ u ∈ U, ∑ v ∈ U, if u ≠ v then α ^ H.edgeMult u v else 0 := by
    have hinner : ∀ u ∈ U,
        (∑ y ∈ AB ∪ U, if u ≠ y then α ^ H.edgeMult u y else 0) =
          (α ^ H.edgeMult a u + α ^ H.edgeMult b u) +
            ∑ v ∈ U, if u ≠ v then α ^ H.edgeMult u v else 0 := by
      intro u hu
      have hua : u ≠ a := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
      have hub : u ≠ b := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
      rw [Finset.sum_union hdisj, Finset.sum_pair hab]
      simp [hua, hub, H.edgeMult_comm u a, H.edgeMult_comm u b]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  change (∑ x ∈ AB, ∑ y ∈ AB ∪ U, if x ≠ y then α ^ H.edgeMult x y else 0) +
      (∑ x ∈ U, ∑ y ∈ AB ∪ U, if x ≠ y then α ^ H.edgeMult x y else 0) =
    2 * α ^ H.edgeMult a b + 2 * (∑ u ∈ U, (α ^ H.edgeMult a u + α ^ H.edgeMult b u)) +
      ∑ u ∈ U, ∑ v ∈ U, if u ≠ v then α ^ H.edgeMult u v else 0
  rw [h1, h2_part]
  ring

/-- Exact weight identity for cloning on a closed pair `{a, b}`:
`2 * (w(G_a, α) + w(G_b, α) - 2 * w(G, α))` equals the sum of `α ^ c * (α - 1) ^ 2` over all
ordered pairs `(u, v)` outside `{a, b}` (`u ≠ v`) on which `{a, u, v}` and `{b, u, v}` disagree
about choosing `s(u, v)`. -/
theorem tcmWeight_cloneClosedPair_add_sub [Fintype V] [DecidableEq V] {G : TCM V} {a b : V}
    (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V)) (α : ℝ) :
    2 * ((G.cloneClosedPair a b hab).tcmWeight α +
        (G.cloneClosedPair b a hab.symm).tcmWeight α - 2 * G.tcmWeight α) =
      ∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
        if u ≠ v ∧ G.outsidePairDisagree a b u v then
          α ^ G.outsidePairCommonMult a b u v * (α - 1) ^ 2
        else 0 := by
  let Ga := G.cloneClosedPair a b hab
  let Gb := G.cloneClosedPair b a hab.symm
  have hS_symm : G.IsClosedSet ({b, a} : Set V) := by rwa [Set.pair_comm]
  have hU_eq : (Finset.univ \ {b, a} : Finset V) = Finset.univ \ {a, b} := by
    rw [Finset.pair_comm]
  have hGa := two_mul_tcmWeight_pair_split Ga hab α
  have hGb := two_mul_tcmWeight_pair_split Gb hab.symm α
  have hG := two_mul_tcmWeight_pair_split G hab α
  rw [hU_eq, Gb.edgeMult_comm b a] at hGb
  have hab_Ga : Ga.edgeMult a b = Fintype.card V - 2 := G.edgeMult_cloneClosedPair_pair hab
  have hab_Gb : Gb.edgeMult a b = Fintype.card V - 2 := by
    rw [Gb.edgeMult_comm a b]; exact G.edgeMult_cloneClosedPair_pair hab.symm
  have hab_G : G.edgeMult a b = Fintype.card V - 2 := (G.isClosedSet_pair_iff hab).mp hS
  have hcross_Ga : (∑ u ∈ Finset.univ \ {a, b}, (α ^ Ga.edgeMult a u + α ^ Ga.edgeMult b u)) =
      ∑ u ∈ Finset.univ \ {a, b}, 2 * α ^ G.edgeMult a u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hua : u ≠ a := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hub : u ≠ b := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    rw [edgeMult_cloneClosedPair_left hab hS hua hub,
      edgeMult_cloneClosedPair_right hab hS hua hub]
    ring
  have hcross_Gb : (∑ u ∈ Finset.univ \ {a, b}, (α ^ Gb.edgeMult b u + α ^ Gb.edgeMult a u)) =
      ∑ u ∈ Finset.univ \ {a, b}, 2 * α ^ G.edgeMult b u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hua : u ≠ a := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hub : u ≠ b := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    rw [edgeMult_cloneClosedPair_left hab.symm hS_symm hub hua,
      edgeMult_cloneClosedPair_right hab.symm hS_symm hub hua]
    ring
  have hcross_cancel :
      (∑ u ∈ Finset.univ \ {a, b}, 2 * α ^ G.edgeMult a u) +
        (∑ u ∈ Finset.univ \ {a, b}, 2 * α ^ G.edgeMult b u) =
      2 * ∑ u ∈ Finset.univ \ {a, b}, (α ^ G.edgeMult a u + α ^ G.edgeMult b u) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hcombine :
      2 * (Ga.tcmWeight α + Gb.tcmWeight α - 2 * G.tcmWeight α) =
        ∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
          ((if u ≠ v then α ^ Ga.edgeMult u v else 0) +
            (if u ≠ v then α ^ Gb.edgeMult u v else 0) -
            2 * (if u ≠ v then α ^ G.edgeMult u v else 0)) := by
    have hsum_alg :
        (∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
          ((if u ≠ v then α ^ Ga.edgeMult u v else 0) +
            (if u ≠ v then α ^ Gb.edgeMult u v else 0) -
            2 * (if u ≠ v then α ^ G.edgeMult u v else 0))) =
        (∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
            if u ≠ v then α ^ Ga.edgeMult u v else 0) +
          (∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
            if u ≠ v then α ^ Gb.edgeMult u v else 0) -
          2 * (∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
            if u ≠ v then α ^ G.edgeMult u v else 0) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_alg]
    rw [hab_Ga, hcross_Ga] at hGa
    rw [hab_Gb, hcross_Gb] at hGb
    rw [hab_G] at hG
    linarith [hGa, hGb, hG, hcross_cancel]
  rw [hcombine]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  by_cases huv : u = v
  · simp [huv]
  · have huv' : u ≠ v := huv
    have hua : u ≠ a := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hub : u ≠ b := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hva : v ≠ a := fun h ↦ (Finset.mem_sdiff.mp hv).2 (by simp [h])
    have hvb : v ≠ b := fun h ↦ (Finset.mem_sdiff.mp hv).2 (by simp [h])
    have h3a := card_triple_insert hua.symm hva huv'.symm
    have h3b := card_triple_insert hub.symm hvb huv'.symm
    have hm_Ga := G.edgeMult_cloneClosedPair_other hab hua hub hva hvb huv' h3a
    have hm_Gb := G.edgeMult_cloneClosedPair_other hab.symm hub hua hvb hva huv' h3b
    have hset_ba : (Finset.univ \ {b, a, u, v} : Finset V) = Finset.univ \ {a, b, u, v} := by
      ext z; simp [or_left_comm]
    rw [hset_ba] at hm_Gb
    have hm_G := G.edgeMult_outside_pair_split hab hua hub hva hvb huv' h3a h3b
    change (if u ≠ v then α ^ Ga.edgeMult u v else 0) +
        (if u ≠ v then α ^ Gb.edgeMult u v else 0) -
        2 * (if u ≠ v then α ^ G.edgeMult u v else 0) = _
    simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
    rw [hm_Ga, hm_Gb, hm_G]
    change α ^ (2 * (if G.choice {a, u, v} h3a = s(u, v) then 1 else 0) +
          G.outsidePairCommonMult a b u v) +
        α ^ (2 * (if G.choice {b, u, v} h3b = s(u, v) then 1 else 0) +
          G.outsidePairCommonMult a b u v) -
        2 * α ^ ((if G.choice {a, u, v} h3a = s(u, v) then 1 else 0) +
          (if G.choice {b, u, v} h3b = s(u, v) then 1 else 0) +
          G.outsidePairCommonMult a b u v) = _
    simp only [outsidePairDisagree, h3a, h3b, and_self, ↓reduceDIte]
    by_cases ha_ch : G.choice {a, u, v} h3a = s(u, v) <;>
      by_cases hb_ch : G.choice {b, u, v} h3b = s(u, v) <;>
      simp [ha_ch, hb_ch, pow_add] <;> ring

theorem two_mul_tcmWeight_le_cloneClosedPair_add [Fintype V] [DecidableEq V] {G : TCM V}
    {a b : V} (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V)) {α : ℝ} (hα : 0 ≤ α) :
    2 * G.tcmWeight α ≤
      (G.cloneClosedPair a b hab).tcmWeight α + (G.cloneClosedPair b a hab.symm).tcmWeight α := by
  have hid := G.tcmWeight_cloneClosedPair_add_sub hab hS α
  have hnonneg : 0 ≤ ∑ u ∈ Finset.univ \ {a, b}, ∑ v ∈ Finset.univ \ {a, b},
      if u ≠ v ∧ G.outsidePairDisagree a b u v then
        α ^ G.outsidePairCommonMult a b u v * (α - 1) ^ 2
      else 0 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs
      · exact mul_nonneg (pow_nonneg hα _) (sq_nonneg _)
      · exact le_rfl
  linarith

theorem tcmWeight_le_max_cloneClosedPair [Fintype V] [DecidableEq V] {G : TCM V}
    {a b : V} (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V)) {α : ℝ} (hα : 0 ≤ α) :
    G.tcmWeight α ≤
      max ((G.cloneClosedPair a b hab).tcmWeight α)
        ((G.cloneClosedPair b a hab.symm).tcmWeight α) := by
  have hle := G.two_mul_tcmWeight_le_cloneClosedPair_add hab hS hα
  have hm₁ := le_max_left ((G.cloneClosedPair a b hab).tcmWeight α)
    ((G.cloneClosedPair b a hab.symm).tcmWeight α)
  have hm₂ := le_max_right ((G.cloneClosedPair a b hab).tcmWeight α)
    ((G.cloneClosedPair b a hab.symm).tcmWeight α)
  linarith

/-- When `1 < α`, `{a, b}` is closed in `G`, and neither `G_a` nor `G_b` strictly increases
`w(G, α)`, both clones have weight equal to `w(G, α)` and preserve all edge multiplicities outside
`{a, b}`. -/
theorem eq_and_edgeMult_of_cloneClosedPair_le [Fintype V] [DecidableEq V] {G : TCM V}
    {a b : V} (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V)) {α : ℝ} (hα : 1 < α)
    (hle_a : (G.cloneClosedPair a b hab).tcmWeight α ≤ G.tcmWeight α)
    (hle_b : (G.cloneClosedPair b a hab.symm).tcmWeight α ≤ G.tcmWeight α) :
    (G.cloneClosedPair a b hab).tcmWeight α = G.tcmWeight α ∧
      (G.cloneClosedPair b a hab.symm).tcmWeight α = G.tcmWeight α ∧
      ∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v →
        (G.cloneClosedPair a b hab).edgeMult u v = G.edgeMult u v := by
  have hsum_le := G.two_mul_tcmWeight_le_cloneClosedPair_add hab hS (by linarith : (0 : ℝ) ≤ α)
  have heq_a : (G.cloneClosedPair a b hab).tcmWeight α = G.tcmWeight α := by linarith
  have heq_b : (G.cloneClosedPair b a hab.symm).tcmWeight α = G.tcmWeight α := by linarith
  refine ⟨heq_a, heq_b, fun u v hua hub hva hvb huv ↦ ?_⟩
  have hid := G.tcmWeight_cloneClosedPair_add_sub hab hS α
  rw [heq_a, heq_b] at hid
  have hzero : (∑ x ∈ Finset.univ \ {a, b}, ∑ y ∈ Finset.univ \ {a, b},
      if x ≠ y ∧ G.outsidePairDisagree a b x y then
        α ^ G.outsidePairCommonMult a b x y * (α - 1) ^ 2
      else 0) = 0 := by linarith
  have hterm_nonneg : ∀ x ∈ Finset.univ \ {a, b}, ∀ y ∈ Finset.univ \ {a, b},
      0 ≤ (if x ≠ y ∧ G.outsidePairDisagree a b x y then
        α ^ G.outsidePairCommonMult a b x y * (α - 1) ^ 2 else 0) :=
    fun x _ y _ ↦ by
      split_ifs
      · exact mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
      · exact le_rfl
  have hu_mem : u ∈ Finset.univ \ {a, b} := by simp [hua, hub]
  have hv_mem : v ∈ Finset.univ \ {a, b} := by simp [hva, hvb]
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    Finset.sum_nonneg fun y hy ↦ hterm_nonneg x hx y hy).mp hzero u hu_mem
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
    hterm_nonneg u hu_mem y hy).mp houter v hv_mem
  have hnot_dis : ¬ (G.outsidePairDisagree a b u v = true) := by
    intro hdis
    simp only [ne_eq, huv, not_false_eq_true, hdis, and_self, ↓reduceIte] at hinner
    have hpos : 0 < α ^ G.outsidePairCommonMult a b u v * (α - 1) ^ 2 :=
      mul_pos (pow_pos (by linarith) _) (sq_pos_of_pos (by linarith))
    linarith
  have h3a := card_triple_insert hua.symm hva huv.symm
  have h3b := card_triple_insert hub.symm hvb huv.symm
  simp only [outsidePairDisagree, h3a, h3b, and_self, ↓reduceDIte, bne_iff_ne, ne_eq,
    decide_eq_decide, not_not] at hnot_dis
  rw [G.edgeMult_cloneClosedPair_other hab hua hub hva hvb huv h3a,
    G.edgeMult_outside_pair_split hab hua hub hva hvb huv h3a h3b]
  simp only [hnot_dis]
  omega

/-- Any closed set `C` of `G` disjoint from `{a, b}` remains closed in `G.cloneClosedPair a b hab`.
-/
theorem isClosedSet_cloneClosedPair_of_disjoint [DecidableEq V] {G : TCM V} {a b : V}
    (hab : a ≠ b) {C : Set V} (hC : G.IsClosedSet C) (hdisj : Disjoint C ({a, b} : Set V)) :
    (G.cloneClosedPair a b hab).IsClosedSet C := by
  rw [isClosedSet_iff_choice_pair]
  intro x y z hx hy hz hxy hT
  have hxa : x ≠ a := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hx) (by simp)
  have hxb : x ≠ b := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hx) (by simp)
  have hya : y ≠ a := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hy) (by simp)
  have hyb : y ≠ b := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hy) (by simp)
  have haC : a ∉ C := fun ha ↦ hdisj.notMem_of_mem_left ha (by simp)
  by_cases hzb : z = b
  · subst z
    have h3b := card_triple_insert hxb.symm hyb hxy.symm
    have h3a := card_triple_insert hxa.symm hya hxy.symm
    have heqT : ({x, y, b} : Finset V) = {b, x, y} := by
      rw [Finset.pair_comm y b, Finset.insert_comm x b]
    have heqa : ({a, x, y} : Finset V) = {x, y, a} := by
      rw [Finset.insert_comm a x, Finset.pair_comm a y]
    have h3xy_a := card_triple_insert hxy hxa.symm hya.symm
    have hcG : G.choice {a, x, y} h3a = s(x, y) :=
      (G.choice_eq_of_eq h3a h3xy_a heqa).trans (hC.choice_triple hx hy haC hxy h3xy_a)
    rw [(G.cloneClosedPair a b hab).choice_eq_of_eq hT h3b heqT]
    exact (G.cloneClosedPair_choice_eq_pair_iff hab hxa hxb hya hyb h3b h3a).mpr hcG
  · rw [G.cloneClosedPair_choice_of_notMem hab hT (by simp [hxb.symm, hyb.symm, Ne.symm hzb])]
    exact hC.choice_triple hx hy hz hxy hT

/-! ### Multi-triple consolidation onto a fixed pair (`consolidatePair`) -/

/-- `G.consolidatePair u v huv W` replaces the choice on every triple `{u, v, w}` (`w ∈ W`) with
`s(u, v)`, leaving all other triples unchanged. -/
@[expose] def consolidatePair [DecidableEq V] (G : TCM V) (u v : V) (huv : u ≠ v)
    (W : Finset V) : TCM V where
  choice T hT := if ∃ w ∈ W, T = {u, v, w} then s(u, v) else G.choice T hT
  choice_mem T hT x hx := by
    split_ifs at hx with h
    · obtain ⟨w, _, rfl⟩ := h
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact G.choice_mem T hT x hx
  not_isDiag T hT := by
    split_ifs with h
    · exact Sym2.mk_isDiag_iff.not.mpr huv
    · exact G.not_isDiag T hT

private lemma consolidatePair_choice [DecidableEq V] (G : TCM V) (u v : V) (huv : u ≠ v)
    (W : Finset V) (T : Finset V) (hT : T.card = 3) :
    (G.consolidatePair u v huv W).choice T hT =
      if ∃ w ∈ W, T = {u, v, w} then s(u, v) else G.choice T hT :=
  rfl

@[simp]
theorem consolidatePair_empty [DecidableEq V] (G : TCM V) (u v : V) (huv : u ≠ v) :
    G.consolidatePair u v huv ∅ = G := by
  refine ext fun T hT ↦ ?_
  rw [G.consolidatePair_choice]
  simp

theorem consolidatePair_insert [DecidableEq V] (G : TCM V) {u v w₀ : V} (huv : u ≠ v)
    (W : Finset V) (hw₀u : w₀ ≠ u) (hw₀v : w₀ ≠ v) :
    G.consolidatePair u v huv (insert w₀ W) =
      (G.consolidatePair u v huv W).replaceChoice {u, v, w₀} s(u, v)
        (fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp)
        (Sym2.mk_isDiag_iff.not.mpr huv) := by
  refine ext fun T hT ↦ ?_
  by_cases hT₀ : T = {u, v, w₀}
  · subst T
    rw [(G.consolidatePair u v huv W).replaceChoice_choice_of_eq hT _ _ _ rfl,
      G.consolidatePair_choice]
    have hex : ∃ w ∈ insert w₀ W, ({u, v, w₀} : Finset V) = {u, v, w} :=
      ⟨w₀, Finset.mem_insert_self w₀ W, rfl⟩
    simp only [hex, ↓reduceIte]
  · rw [(G.consolidatePair u v huv W).replaceChoice_choice_of_ne hT _ _ _ hT₀,
      G.consolidatePair_choice, G.consolidatePair_choice]
    have hiff : (∃ w ∈ insert w₀ W, T = {u, v, w}) ↔ (∃ w ∈ W, T = {u, v, w}) := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases Finset.mem_insert.mp hw with rfl | hwW
        · exact absurd rfl hT₀
        · exact ⟨w, hwW, rfl⟩
      · rintro ⟨w, hwW, rfl⟩
        exact ⟨w, Finset.mem_insert_of_mem hwW, rfl⟩
    simp only [hiff]

private lemma insert_disjoint_pair_split [DecidableEq V] {u v w₀ : V} {W : Finset V}
    (huW : u ∉ insert w₀ W) (hvW : v ∉ insert w₀ W) :
    w₀ ≠ u ∧ w₀ ≠ v ∧ u ∉ W ∧ v ∉ W :=
  ⟨fun h ↦ huW (h ▸ Finset.mem_insert_self w₀ W),
   fun h ↦ hvW (h ▸ Finset.mem_insert_self w₀ W),
   fun h ↦ huW (Finset.mem_insert_of_mem h),
   fun h ↦ hvW (Finset.mem_insert_of_mem h)⟩

theorem swapReachable_consolidatePair [DecidableEq V] (G : TCM V) {u v : V} (huv : u ≠ v)
    (W : Finset V) (huW : u ∉ W) (hvW : v ∉ W) :
    G.SwapReachable (G.consolidatePair u v huv W) := by
  induction W using Finset.induction_on with
  | empty => simp [SwapReachable.refl]
  | @insert w₀ W hw₀ ih =>
    obtain ⟨hw₀u, hw₀v, huW', hvW'⟩ := insert_disjoint_pair_split huW hvW
    rw [G.consolidatePair_insert huv W hw₀u hw₀v]
    exact (ih huW' hvW').trans (SwapReachable.single _ _ (card_triple_insert huv hw₀u hw₀v) _ _ _)

/-- Multiplicity in `G` of the edge chosen on `{u, v, w}` (0 if `{u, v, w}` is degenerate). -/
@[expose] noncomputable def tripleChoiceMult [DecidableEq V] (G : TCM V) (u v w : V) : ℕ :=
  if h : ({u, v, w} : Finset V).card = 3 then G.sym2Mult (G.choice {u, v, w} h) else 0

@[simp]
theorem tripleChoiceMult_eq [DecidableEq V] (G : TCM V) {u v w : V}
    (h : ({u, v, w} : Finset V).card = 3) :
    G.tripleChoiceMult u v w = G.sym2Mult (G.choice {u, v, w} h) := by
  simp [tripleChoiceMult, h]

private lemma consolidatePair_choice_of_notMem [DecidableEq V] (G : TCM V) {u v w₀ : V}
    (huv : u ≠ v) (W : Finset V) (hw₀u : w₀ ≠ u) (hw₀v : w₀ ≠ v) (hw₀W : w₀ ∉ W)
    (h3 : ({u, v, w₀} : Finset V).card = 3) :
    (G.consolidatePair u v huv W).choice {u, v, w₀} h3 = G.choice {u, v, w₀} h3 := by
  rw [G.consolidatePair_choice]
  have hno : ¬ ∃ w ∈ W, ({u, v, w₀} : Finset V) = {u, v, w} := by
    rintro ⟨w, hwW, heq⟩
    have hw₀_in : w₀ ∈ ({u, v, w} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_in
    rcases hw₀_in with rfl | rfl | rfl
    · exact hw₀u rfl
    · exact hw₀v rfl
    · exact hw₀W hwW
  simp only [hno, ↓reduceIte]

private lemma sym2Mult_consolidatePair_other [Finite V] [DecidableEq V] (G : TCM V)
    {u v w₀ : V} (huv : u ≠ v) (W : Finset V) (hw₀u : w₀ ≠ u) (hw₀v : w₀ ≠ v) (hw₀W : w₀ ∉ W)
    (h3₀ : ({u, v, w₀} : Finset V).card = 3)
    (hne₀ : G.choice {u, v, w₀} h3₀ ≠ s(u, v)) :
    (G.consolidatePair u v huv W).sym2Mult (G.choice {u, v, w₀} h3₀) =
      G.sym2Mult (G.choice {u, v, w₀} h3₀) := by
  have : Fintype V := Fintype.ofFinite V
  let e₀ := G.choice {u, v, w₀} h3₀
  have hw₀_mem : w₀ ∈ e₀ := by
    rcases G.choice_triple_cases huv hw₀u.symm hw₀v.symm h3₀ with hc | hc | hc
    · exact absurd hc hne₀
    · change w₀ ∈ G.choice {u, v, w₀} h3₀; rw [hc]; simp
    · change w₀ ∈ G.choice {u, v, w₀} h3₀; rw [hc]; simp
  rw [sym2Mult_eq_card_filter, sym2Mult_eq_card_filter]
  congr 1; ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine and_congr_right fun hT ↦ ?_
  simp only [hT, ↓reduceDIte]
  by_cases hex : ∃ w ∈ W, T = {u, v, w}
  · obtain ⟨w, hwW, rfl⟩ := hex
    have hw₀w : w₀ ≠ w := fun h ↦ hw₀W (h ▸ hwW)
    have hw₀T : w₀ ∉ ({u, v, w} : Finset V) := by simp [hw₀u, hw₀v, hw₀w]
    have h1 : (G.consolidatePair u v huv W).choice {u, v, w} hT ≠ e₀ :=
      fun h ↦ hw₀T ((G.consolidatePair u v huv W).choice_mem {u, v, w} hT w₀ (h ▸ hw₀_mem))
    have h2 : G.choice {u, v, w} hT ≠ e₀ :=
      fun h ↦ hw₀T (G.choice_mem {u, v, w} hT w₀ (h ▸ hw₀_mem))
    exact iff_of_false h1 h2
  · have hch : (G.consolidatePair u v huv W).choice T hT = G.choice T hT := by
      rw [G.consolidatePair_choice]
      simp only [hex, ↓reduceIte]
    rw [hch]

theorem edgeMult_consolidatePair_self [Finite V] [DecidableEq V] (G : TCM V)
    {u v : V} (huv : u ≠ v) (W : Finset V) (huW : u ∉ W) (hvW : v ∉ W)
    (hch : ∀ w ∈ W, ∀ hT : ({u, v, w} : Finset V).card = 3, G.choice {u, v, w} hT ≠ s(u, v)) :
    (G.consolidatePair u v huv W).edgeMult u v = G.edgeMult u v + W.card := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert w₀ W hw₀ ih =>
    obtain ⟨hw₀u, hw₀v, huW', hvW'⟩ := insert_disjoint_pair_split huW hvW
    have hch' : ∀ w ∈ W, ∀ hT : ({u, v, w} : Finset V).card = 3,
        G.choice {u, v, w} hT ≠ s(u, v) :=
      fun w hw hT ↦ hch w (Finset.mem_insert_of_mem hw) hT
    have h3₀ := card_triple_insert huv hw₀u hw₀v
    have hne₀ : (G.consolidatePair u v huv W).choice {u, v, w₀} h3₀ ≠ s(u, v) := by
      rw [G.consolidatePair_choice_of_notMem huv W hw₀u hw₀v hw₀ h3₀]
      exact hch w₀ (Finset.mem_insert_self w₀ W) h3₀
    rw [G.consolidatePair_insert huv W hw₀u hw₀v, edgeMult_def,
      (G.consolidatePair u v huv W).sym2Mult_replaceChoice_eq h3₀ _ _ hne₀.symm,
      ← edgeMult_def, ih huW' hvW' hch', Finset.card_insert_of_notMem hw₀]
    omega

/-- Scaled weight-change identity for `consolidatePair`: multiplying by `α` avoids `- 1` in all
exponents. -/
theorem mul_tcmWeight_consolidatePair_sub [Fintype V] [DecidableEq V] (G : TCM V)
    {u v : V} (huv : u ≠ v) (W : Finset V) (huW : u ∉ W) (hvW : v ∉ W)
    (hch : ∀ w ∈ W, ∀ hT : ({u, v, w} : Finset V).card = 3, G.choice {u, v, w} hT ≠ s(u, v))
    (α : ℝ) :
    α * ((G.consolidatePair u v huv W).tcmWeight α - G.tcmWeight α) =
      α * (α ^ (G.edgeMult u v + W.card) - α ^ G.edgeMult u v) -
        (α - 1) * ∑ w ∈ W, α ^ G.tripleChoiceMult u v w := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert w₀ W hw₀ ih =>
    obtain ⟨hw₀u, hw₀v, huW', hvW'⟩ := insert_disjoint_pair_split huW hvW
    have hch' : ∀ w ∈ W, ∀ hT : ({u, v, w} : Finset V).card = 3,
        G.choice {u, v, w} hT ≠ s(u, v) :=
      fun w hw hT ↦ hch w (Finset.mem_insert_of_mem hw) hT
    have h3₀ := card_triple_insert huv hw₀u hw₀v
    have hneG : G.choice {u, v, w₀} h3₀ ≠ s(u, v) := hch w₀ (Finset.mem_insert_self w₀ W) h3₀
    let H := G.consolidatePair u v huv W
    have hcH : H.choice {u, v, w₀} h3₀ = G.choice {u, v, w₀} h3₀ :=
      G.consolidatePair_choice_of_notMem huv W hw₀u hw₀v hw₀ h3₀
    have hneH : s(u, v) ≠ H.choice {u, v, w₀} h3₀ := hcH ▸ hneG.symm
    have hm_uv : H.sym2Mult s(u, v) = G.edgeMult u v + W.card :=
      G.edgeMult_consolidatePair_self huv W huW' hvW' hch'
    have hm_e₀ : H.sym2Mult (H.choice {u, v, w₀} h3₀) = G.tripleChoiceMult u v w₀ := by
      rw [hcH, G.tripleChoiceMult_eq h3₀]
      exact G.sym2Mult_consolidatePair_other huv W hw₀u hw₀v hw₀ h3₀ hneG
    have h1_le : 1 ≤ G.tripleChoiceMult u v w₀ := by
      rw [G.tripleChoiceMult_eq h3₀]
      exact G.one_le_sym2Mult_choice h3₀
    let hm₀ : ∀ x ∈ (s(u, v) : Sym2 V), x ∈ ({u, v, w₀} : Finset V) :=
      fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    let hd₀ : ¬ (s(u, v) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
    have hstep := H.tcmWeight_replaceChoice_sub_factor h3₀ hm₀ hd₀ hneH α
    rw [hm_uv, hm_e₀] at hstep
    have hpow_e₀ : α * α ^ (G.tripleChoiceMult u v w₀ - 1) = α ^ G.tripleChoiceMult u v w₀ := by
      conv_rhs => rw [show G.tripleChoiceMult u v w₀ =
        (G.tripleChoiceMult u v w₀ - 1) + 1 by omega, pow_succ]
      ring
    rw [G.consolidatePair_insert huv W hw₀u hw₀v, Finset.card_insert_of_notMem hw₀,
      Finset.sum_insert hw₀]
    have hih := ih huW' hvW' hch'
    have hstep_mul :
        α * ((H.replaceChoice {u, v, w₀} s(u, v) hm₀ hd₀).tcmWeight α - H.tcmWeight α) =
          α * (α ^ (G.edgeMult u v + (W.card + 1)) - α ^ (G.edgeMult u v + W.card)) -
            (α - 1) * α ^ G.tripleChoiceMult u v w₀ := by
      calc α * ((H.replaceChoice {u, v, w₀} s(u, v) hm₀ hd₀).tcmWeight α - H.tcmWeight α)
          = α * ((α - 1) * (α ^ (G.edgeMult u v + W.card) -
              α ^ (G.tripleChoiceMult u v w₀ - 1))) := by rw [hstep]
        _ = α * (α - 1) * α ^ (G.edgeMult u v + W.card) -
              (α - 1) * (α * α ^ (G.tripleChoiceMult u v w₀ - 1)) := by ring
        _ = α * (α ^ (G.edgeMult u v + (W.card + 1)) - α ^ (G.edgeMult u v + W.card)) -
              (α - 1) * α ^ G.tripleChoiceMult u v w₀ := by
          rw [hpow_e₀, show G.edgeMult u v + (W.card + 1) = (G.edgeMult u v + W.card) + 1 by omega,
            pow_succ]
          ring
    change α * ((H.replaceChoice {u, v, w₀} s(u, v) hm₀ hd₀).tcmWeight α - G.tcmWeight α) = _
    linarith [hih, hstep_mul]

/-- Computable natural-number expression for `G.tcmWeight (k : ℝ)` on finite decidable vertex
types. -/
theorem tcmWeight_natCast [Fintype V] [DecidableEq V] (G : TCM V) (k : ℕ) :
    G.tcmWeight (k : ℝ) =
      ((∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag),
        k ^ (((Finset.univ : Finset V).powersetCard 3).filter fun T ↦
          if hT : T.card = 3 then G.choice T hT = e else False).card : ℕ) : ℝ) := by
  rw [G.tcmWeight_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Nat.cast_pow, G.sym2Mult_eq_card_filter e]

end Swaps

/-! ### Lemma 4.6: Multiplicity-degree bound in extremal TCMs -/

section WeightDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G.degAtMult x j` (`d_j(x)` in `mainr_3.tex:658`) is the number of vertices `y ≠ x` whose edge
multiplicity `m_{xy}` equals `j`. -/
@[expose] noncomputable def degAtMult (G : TCM V) (x : V) (j : ℕ) : ℕ :=
  ((Finset.univ.erase x).filter fun y ↦ G.edgeMult x y = j).card

theorem degAtMult_def (G : TCM V) (x : V) (j : ℕ) :
    G.degAtMult x j = ((Finset.univ.erase x).filter fun y ↦ G.edgeMult x y = j).card :=
  rfl

theorem sum_degAtMult_eq_card_filter (G : TCM V) (x : V) (t : ℕ) :
    ∑ j ∈ Finset.Ico t (Fintype.card V), G.degAtMult x j =
      ((Finset.univ.erase x).filter fun y ↦ t ≤ G.edgeMult x y).card := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hbi : ((Finset.Ico t (Fintype.card V)).biUnion fun j ↦
        (Finset.univ.erase x).filter fun y ↦ G.edgeMult x y = j) =
      (Finset.univ.erase x).filter fun y ↦ t ≤ G.edgeMult x y := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨j, ⟨htj, _⟩, hyx, rfl⟩
      exact ⟨hyx, htj⟩
    · rintro ⟨hyx, hty⟩
      have hle := G.edgeMult_le_card_sub_two (Ne.symm hyx)
      exact ⟨G.edgeMult x y, ⟨hty, by omega⟩, hyx, rfl⟩
  have hdisj : ((Finset.Ico t (Fintype.card V) : Set ℕ)).PairwiseDisjoint
      (fun j ↦ (Finset.univ.erase x).filter fun y ↦ G.edgeMult x y = j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyi hyj
    exact hij (((Finset.mem_filter.mp hyi).2).symm.trans (Finset.mem_filter.mp hyj).2)
  rw [← hbi, Finset.card_biUnion hdisj]
  rfl

/-- Lemma 4.6 (filter form, `mainr_3.tex:658`): in an extremal TCM `G` (`1 < α`), for every vertex
`x` and every `t : ℕ`, at most `|V| - 1 - t` vertices `y ≠ x` satisfy `t ≤ G.edgeMult x y`. -/
theorem card_filter_edgeMult_ge_le_of_isExtremal {G : TCM V} {α : ℝ}
    (hα : 1 < α) (hG : G.IsExtremal α) (x : V) (t : ℕ) :
    ((Finset.univ.erase x).filter fun y ↦ t ≤ G.edgeMult x y).card ≤
      Fintype.card V - 1 - t := by
  let F := (Finset.univ.erase x).filter fun y ↦ t ≤ G.edgeMult x y
  change F.card ≤ Fintype.card V - 1 - t
  rcases F.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨y, hyF, hmin⟩ := F.exists_min_image (G.edgeMult x) hne
    have hy_er : y ∈ Finset.univ.erase x := (Finset.mem_filter.mp hyF).1
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
    have hty : t ≤ G.edgeMult x y := (Finset.mem_filter.mp hyF).2
    have hcard2 : 2 ≤ Fintype.card V := by
      have hsub : ({x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hyx.symm).symm
        _ ≤ Finset.univ.card := Finset.card_le_card hsub
        _ = Fintype.card V := Finset.card_univ
    let Ch := (Finset.univ \ {x, y}).filter fun z ↦
      if h : ({x, y, z} : Finset V).card = 3 then G.choice {x, y, z} h = s(x, y) else False
    have hCh_card : Ch.card = G.edgeMult x y := (G.edgeMult_eq_card_third hyx.symm).symm
    have hdisj : Disjoint (F.erase y) Ch := by
      rw [Finset.disjoint_left]
      intro z hzF hzCh
      have hzy : z ≠ y := (Finset.mem_erase.mp hzF).1
      have hz_in_F : z ∈ F := (Finset.mem_erase.mp hzF).2
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hz_in_F).1).1
      have hle_yz : G.edgeMult x y ≤ G.edgeMult x z := hmin z hz_in_F
      have h3 := card_triple_insert hyx.symm hzx hzy
      have hch : G.choice {x, y, z} h3 = s(x, y) := by
        have h := (Finset.mem_filter.mp hzCh).2
        simpa [h3] using h
      have hlt := ((isExtremal_choice_eq_iff hα hG hyx.symm hzx.symm hzy.symm h3).mpr hch).1
      omega
    have hsub : F.erase y ∪ Ch ⊆ Finset.univ \ {x, y} := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · have hzy : z ≠ y := (Finset.mem_erase.mp hz1).1
        have hzx : z ≠ x :=
          (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hz1).2).1).1
        simp [hzx, hzy]
      · exact (Finset.mem_filter.mp hz2).1
    have hunion_le : (F.erase y).card + Ch.card ≤ (Finset.univ \ {x, y}).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hsdiff_card : (Finset.univ \ {x, y} : Finset V).card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hyx.symm]
    have herase_card : (F.erase y).card = F.card - 1 := Finset.card_erase_of_mem hyF
    have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨y, hyF⟩
    rw [herase_card, hCh_card, hsdiff_card] at hunion_le
    omega

/-- Lemma 4.6 (`mainr_3.tex:658`): in an extremal TCM `G` (`1 < α`), for every vertex `x` and
every `t : ℕ`, `∑_{j ≥ t} d_j(x) ≤ |V| - 1 - t`. -/
theorem sum_degAtMult_le_of_isExtremal {G : TCM V} {α : ℝ}
    (hα : 1 < α) (hG : G.IsExtremal α) (x : V) (t : ℕ) :
    ∑ j ∈ Finset.Ico t (Fintype.card V), G.degAtMult x j ≤ Fintype.card V - 1 - t := by
  rw [G.sum_degAtMult_eq_card_filter x t]
  exact card_filter_edgeMult_ge_le_of_isExtremal hα hG x t

end WeightDegree

/-! ### Non-extremal 4-vertex counterexample to Lemma 4.6 without extremality -/

section CounterexampleLemma46

private def lemma46CounterChoice (T : Finset (Fin 4)) :
    {e : Sym2 (Fin 4) // e = s(0, 1) ∨ e = s(0, 3) ∨ e = s(0, 2) ∨ e = s(1, 2)} :=
  if T = {0, 1, 2} then ⟨s(0, 1), Or.inl rfl⟩
  else if T = {0, 1, 3} then ⟨s(0, 3), Or.inr (Or.inl rfl)⟩
  else if T = {0, 2, 3} then ⟨s(0, 2), Or.inr (Or.inr (Or.inl rfl))⟩
  else ⟨s(1, 2), Or.inr (Or.inr (Or.inr rfl))⟩

private lemma lemma46CounterChoice_valid :
    ∀ T : Finset (Fin 4), T.card = 3 →
      (∀ v ∈ (lemma46CounterChoice T).1, v ∈ T) ∧ ¬ (lemma46CounterChoice T).1.IsDiag := by
  decide

/-- A non-extremal TCM on `Fin 4` (`{0,1,2} ↦ 01`, `{0,1,3} ↦ 03`, `{0,2,3} ↦ 02`,
`{1,2,3} ↦ 12`) in which vertex `0` has three incident edges of multiplicity `1`, showing that the
extremality hypothesis used in the proof of Lemma 4.6 (`mainr_3.tex:664`) cannot be omitted. -/
def exampleNonExtremalLemma46Counterexample : TCM (Fin 4) where
  choice T _ := (lemma46CounterChoice T).1
  choice_mem T hT := (lemma46CounterChoice_valid T hT).1
  not_isDiag T hT := (lemma46CounterChoice_valid T hT).2

theorem exampleNonExtremalLemma46Counterexample_violates_bound :
    ∑ j ∈ Finset.Ico 1 (Fintype.card (Fin 4)),
        exampleNonExtremalLemma46Counterexample.degAtMult 0 j >
      Fintype.card (Fin 4) - 1 - 1 := by
  rw [exampleNonExtremalLemma46Counterexample.sum_degAtMult_eq_card_filter 0 1]
  simp_rw [edgeMult_eq_card_filter]
  decide

theorem not_isExtremal_exampleNonExtremalLemma46Counterexample :
    ¬ exampleNonExtremalLemma46Counterexample.IsExtremal 2 := by
  rw [isExtremal_iff_le]
  push Not
  let G_opt : TCM (Fin 4) :=
    { choice := fun T _ ↦ if (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T then s(0, 1) else s(2, 3)
      choice_mem := by
        have h : ∀ T : Finset (Fin 4), T.card = 3 →
            ∀ v ∈ (if (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T then s(0, 1) else s(2, 3)), v ∈ T := by
          decide
        exact fun T hT ↦ h T hT
      not_isDiag := by
        intro T _
        split_ifs <;> decide }
  refine ⟨G_opt, ?_⟩
  have hw1 : exampleNonExtremalLemma46Counterexample.tcmWeight ((2 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by
    rw [exampleNonExtremalLemma46Counterexample.tcmWeight_natCast 2]
    exact_mod_cast (by decide : _ = 10)
  have hw2 : G_opt.tcmWeight ((2 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by
    rw [G_opt.tcmWeight_natCast 2]
    exact_mod_cast (by decide : _ = 12)
  norm_num at hw1 hw2
  linarith

end CounterexampleLemma46

end TCM

end Papers.arxiv_2312_11446

