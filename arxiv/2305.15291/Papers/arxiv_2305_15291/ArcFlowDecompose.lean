module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.ArcFlowDefs
public import TauCeti.Combinatorics.Network.Augmentation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness, Unblocked Arcs, and Color-Alternating Flow Decomposition (`DecomposeAF`)

Tightness lemmas, blocked-arc characterization, unblocked extension, and repaired slack-aware
color-alternating flow decomposition (`DecomposeAF`) for `AF_ca` from Section 3.2
(`sec-pseudo-caaf`) of Yulle G. F. Borges, Rafael C. S. Schouery, and Flávio K. Miyazawa,
*"Mathematical Models and Exact Algorithms for the Colored Bin Packing Problem"*
(`arXiv:2305.15291`, 2023), under standard Lean axioms.

## Source correspondence

Compiled `tex/pseudo.tex`, lines 70–200:
- Lines 70–94: `lemma:tightness` (`ca_tightness_of_two_eq`) and `corollary:tightness`
  (`ca_card_tight_colors_le_two`).
- Lines 98–134: blocked arcs (`IsBlockedArc`) and `lemma:non-blocked` (`ca_exists_nonBlocked`).
- Lines 136–200: Repaired slack-aware `DecomposeAF` (`ca_exists_weighted_decomposition`,
  `ca_decompose_milp` for `lemma:decompose`).
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

private lemma sum_map_cast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun a ↦ (f a : ℝ)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Nat.cast_add, ih]


/-! ## 3. Tightness, Blocked Arcs, and Color-Alternating Walks -/

private lemma sum_pair_ite_le {I : CBPPInstance} {α : Type*} {β : α → Type*} [Fintype α]
    [∀ a, Fintype (β a)] {a b : Fin (I.Q + 1)} (hab : a ≠ b) (f : ∀ i : α, β i → ℝ)
    (c : ∀ i : α, β i → Fin (I.Q + 1)) (hf : ∀ i e, 0 ≤ f i e) :
    (∑ i, ∑ e, if c i e = a then f i e else 0) +
      (∑ i, ∑ e, if c i e = b then f i e else 0) ≤ ∑ i, ∑ e, f i e := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun e _ ↦ by
    by_cases h1 : c i e = a <;> by_cases h2 : c i e = b <;> simp_all [hf i e]

private lemma sum_pair_eq_imp {I : CBPPInstance} {α : Type*} {β : α → Type*} [Fintype α]
    [∀ a, Fintype (β a)] {a b : Fin (I.Q + 1)} (hab : a ≠ b) (f : ∀ i : α, β i → ℝ)
    (c : ∀ i : α, β i → Fin (I.Q + 1)) (hf : ∀ i e, 0 ≤ f i e)
    (heq : (∑ i, ∑ e, if c i e = a then f i e else 0) +
      (∑ i, ∑ e, if c i e = b then f i e else 0) = ∑ i, ∑ e, f i e) :
    ∀ i e, 0 < f i e → c i e = a ∨ c i e = b := by
  intro i e hpos; by_contra hnot; push Not at hnot
  have hsub : ∀ i' e', 0 ≤ f i' e' -
      ((if c i' e' = a then f i' e' else 0) + (if c i' e' = b then f i' e' else 0)) :=
    fun i' e' ↦ by
      have := hf i' e'; by_cases h1 : c i' e' = a <;> by_cases h2 : c i' e' = b <;> simp_all
  have hz : ∑ i', ∑ e', (f i' e' -
      ((if c i' e' = a then f i' e' else 0) + (if c i' e' = b then f i' e' else 0))) = 0 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    Finset.sum_nonneg fun e' _ ↦ hsub i' e').1 hz i (Finset.mem_univ i)
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hsub i e').1 hi e (Finset.mem_univ e)
  simp only [hnot.1, hnot.2, ↓reduceIte, add_zero, sub_zero] at he; linarith

private lemma exists_pos_of_sum_ite_pos {α : Type*} {β : α → Type*} [Fintype α]
    [∀ a, Fintype (β a)] (p : ∀ a, β a → Prop) [∀ a b, Decidable (p a b)]
    (f : ∀ a, β a → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hpos : 0 < ∑ a, ∑ b, if p a b then f a b else 0) : ∃ a b, p a b ∧ 0 < f a b := by
  by_contra hno; push Not at hno
  have hz : ∑ a, ∑ b, (if p a b then f a b else 0) = 0 := Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun b _ ↦ by
      by_cases hp : p a b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; exact le_antisymm (hno a b hp) (hf a b)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  linarith

/-- Lemma `lemma:tightness`: if at an interior vertex `j` in `G_ca`, two distinct colors `a` and
`b` both satisfy the color-alternating constraint to equality, then every incoming and outgoing
arc with positive flow must have color `a` or `b`. -/
theorem ca_tightness_of_two_eq {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFCore I x z) {j : CAVertex I} (hj0 : 0 < j.1) (hjL : j.1 < I.L)
    {a b : Fin I.Q} (hab : a ≠ b)
    (ha : caInColorSum I x j a.castSucc = caOutOtherSum I x j a.castSucc)
    (hb : caInColorSum I x j b.castSucc = caOutOtherSum I x j b.castSucc) :
    (∀ (i : CAVertex I) (e : CAArc I i j), 0 < x e →
      e.color = a.castSucc ∨ e.color = b.castSucc) ∧
    (∀ (k : CAVertex I) (e : CAArc I j k), 0 < x e →
      e.color = a.castSucc ∨ e.color = b.castSucc) := by
  rcases (isCAAFCore_def _ _ _).1 h with ⟨hnonneg, _, _, hint, _, _⟩
  have hex : TauCeti.excessAt x j = 0 := hint j (Nat.ne_of_gt hj0) (Nat.ne_of_lt hjL)
  rw [ca_excessAt_eq] at hex
  have hflow : caInSum I x j = caOutSum I x j := sub_eq_zero.1 hex
  have hab' : a.castSucc ≠ b.castSucc := fun h' ↦ hab (Fin.castSucc_injective _ h')
  have hin_le := sum_pair_ite_le hab' (fun i (e : CAArc I i j) ↦ x e) (fun _ e ↦ e.color)
    fun i e ↦ hnonneg i j e
  have hout_le := sum_pair_ite_le hab' (fun k (e : CAArc I j k) ↦ x e) (fun _ e ↦ e.color)
    fun k e ↦ hnonneg j k e
  have ha_eq := caOutColorSum_add_caOutOtherSum I x j a.castSucc
  have hb_eq := caOutColorSum_add_caOutOtherSum I x j b.castSucc
  simp only [← caInColorSum_def, ← caOutColorSum_def, ← caInSum_def, ← caOutSum_def]
    at hin_le hout_le
  have hin_eq : caInColorSum I x j a.castSucc + caInColorSum I x j b.castSucc =
      caInSum I x j := by linarith
  have hout_eq : caOutColorSum I x j a.castSucc + caOutColorSum I x j b.castSucc =
      caOutSum I x j := by linarith
  exact ⟨sum_pair_eq_imp hab' _ (fun _ (e : CAArc I _ j) ↦ e.color) (fun i e ↦ hnonneg i j e)
      (by simpa [caInColorSum_def, caInSum_def] using hin_eq),
    sum_pair_eq_imp hab' _ (fun _ (e : CAArc I j _) ↦ e.color) (fun k e ↦ hnonneg j k e)
      (by simpa [caOutColorSum_def, caOutSum_def] using hout_eq)⟩

/-- Corollary `corollary:tightness`: at any interior vertex `j` with positive total inflow, at
most `2` colors satisfy the color-alternating constraint to equality. -/
theorem ca_card_tight_colors_le_two {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ}
    {z : ℝ} (h : IsCAAFCore I x z) {j : CAVertex I} (hj0 : 0 < j.1) (hjL : j.1 < I.L)
    (hpos : 0 < caInSum I x j) :
    (Finset.univ.filter fun q : Fin I.Q ↦
      caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc).card ≤ 2 := by
  classical
  set tight := Finset.univ.filter fun q : Fin I.Q ↦
    caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc
  by_contra hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < tight.card)
  obtain ⟨b, hb'⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨c, hc'⟩ := Finset.card_pos.1
    (by rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega)
  have hab : a ≠ b := (Finset.mem_erase.1 hb').1.symm
  have hb : b ∈ tight := (Finset.mem_erase.1 hb').2
  have hbc : b ≠ c := (Finset.mem_erase.1 hc').1.symm
  have hac : a ≠ c := (Finset.mem_erase.1 (Finset.mem_erase.1 hc').2).1.symm
  have hc : c ∈ tight := (Finset.mem_erase.1 (Finset.mem_erase.1 hc').2).2
  obtain ⟨i, e, _, he⟩ := exists_pos_of_sum_ite_pos (fun _ (_ : CAArc I _ j) ↦ True)
    (fun i e ↦ x e) (fun i e ↦ ((isCAAFCore_def _ _ _).1 h).1 i j e)
    (by simpa [caInSum_def] using hpos)
  have h1 := (ca_tightness_of_two_eq h hj0 hjL hab
    (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2).1 i e he
  have h2 := (ca_tightness_of_two_eq h hj0 hjL hac
    (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hc).2).1 i e he
  have h3 := (ca_tightness_of_two_eq h hj0 hjL hbc
    (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hc).2).1 i e he
  have ha' : e.color = a.castSucc → False := fun hae ↦
    h3.elim (fun h3e ↦ hab (Fin.castSucc_injective _ (hae.symm.trans h3e)))
      (fun h3e ↦ hac (Fin.castSucc_injective _ (hae.symm.trans h3e)))
  have hb' : e.color = b.castSucc → False := fun hbe ↦
    h2.elim (fun h2e ↦ hab (Fin.castSucc_injective _ (h2e.symm.trans hbe)))
      (fun h2e ↦ hbc (Fin.castSucc_injective _ (hbe.symm.trans h2e)))
  exact h1.elim ha' hb'

/-- An outgoing arc `e₂ : CAArc I j k` is blocked for an incoming arc `e₁ : CAArc I i j` at
assignment `x` if they share the same color or some third color `q ∉ {e₁.color, e₂.color}`
satisfies the color-alternating constraint at `j` to equality. -/
def IsBlockedArc (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    {i j k : CAVertex I} (e₁ : CAArc I i j) (e₂ : CAArc I j k) : Prop :=
  e₁.color = e₂.color ∨
    ∃ q : Fin I.Q, q.castSucc ≠ e₁.color ∧ q.castSucc ≠ e₂.color ∧
      caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc

theorem isBlockedArc_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    {i j k : CAVertex I} (e₁ : CAArc I i j) (e₂ : CAArc I j k) :
    IsBlockedArc I x e₁ e₂ ↔ e₁.color = e₂.color ∨ ∃ q : Fin I.Q, q.castSucc ≠ e₁.color ∧
      q.castSucc ≠ e₂.color ∧ caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc := by
  rfl

/-- Lemma `lemma:non-blocked`: for every interior vertex `j` and incoming arc `e₁` with
positive flow, there exists an unblocked outgoing arc `e₂` with positive flow. -/
theorem ca_exists_nonBlocked {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFCore I x z) {i j : CAVertex I} (hj0 : 0 < j.1) (hjL : j.1 < I.L)
    (e₁ : CAArc I i j) (he₁ : 0 < x e₁) :
    ∃ (k : CAVertex I) (e₂ : CAArc I j k), 0 < x e₂ ∧ ¬ IsBlockedArc I x e₁ e₂ := by
  obtain ⟨a, ha_col⟩ := e₁.exists_color_eq_castSucc_of_target_lt hjL
  have hcore := (isCAAFCore_def _ _ _).1 h
  have hnonneg := hcore.1
  have ha_in_pos : 0 < caInColorSum I x j a.castSucc := by
    rw [caInColorSum_def]
    have h1 : x e₁ ≤ ∑ e : CAArc I i j, if e.color = a.castSucc then x e else 0 := by
      simpa [ha_col] using Finset.single_le_sum
        (f := fun e : CAArc I i j ↦ if e.color = a.castSucc then x e else 0)
        (fun e _ ↦ by split_ifs <;> [exact hnonneg i j e; exact le_rfl]) (Finset.mem_univ e₁)
    have h2 : (∑ e : CAArc I i j, if e.color = a.castSucc then x e else 0) ≤
        ∑ i', ∑ e : CAArc I i' j, if e.color = a.castSucc then x e else 0 :=
      Finset.single_le_sum
        (f := fun i' : CAVertex I ↦ ∑ e : CAArc I i' j, if e.color = a.castSucc then x e else 0)
        (fun i' _ ↦ Finset.sum_nonneg fun e _ ↦ by
          split_ifs <;> [exact hnonneg i' j e; exact le_rfl]) (Finset.mem_univ i)
    linarith
  by_cases hall : ∀ q : Fin I.Q,
      caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc → q = a
  · have hout_pos : 0 < caOutOtherSum I x j a.castSucc :=
      lt_of_lt_of_le ha_in_pos (hcore.2.2.2.2.2 j hj0 hjL a)
    obtain ⟨k, e₂, hcol_eq, he₂⟩ := exists_pos_of_sum_ite_pos
      (fun _ (e₂ : CAArc I j _) ↦ e₂.color ≠ a.castSucc) (fun k e₂ ↦ x e₂)
      (fun k e₂ ↦ hnonneg j k e₂) (by simpa [caOutOtherSum_def] using hout_pos)
    refine ⟨k, e₂, he₂, ?_⟩; rw [isBlockedArc_def]; push Not
    exact ⟨ha_col ▸ hcol_eq.symm, fun q hq1 _ hqeq ↦ hq1 (by rw [hall q hqeq, ha_col])⟩
  · push Not at hall; obtain ⟨c, hc_eq, hca⟩ := hall
    have htight_sub : ∀ q : Fin I.Q,
        caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc → q = a ∨ q = c := by
      intro q hq_eq; by_cases hqc : q = c
      · exact Or.inr hqc
      · have hcol := (ca_tightness_of_two_eq h hj0 hjL hqc hq_eq hc_eq).1 i e₁ he₁
        rw [ha_col] at hcol; rcases hcol with hcol | hcol
        · exact Or.inl (Fin.castSucc_injective _ hcol).symm
        · exact absurd (Fin.castSucc_injective _ hcol) hca.symm
    have hex : TauCeti.excessAt x j = 0 := hcore.2.2.2.1 j (Nat.ne_of_gt hj0) (Nat.ne_of_lt hjL)
    rw [ca_excessAt_eq] at hex
    have ha_ne_c : a.castSucc ≠ c.castSucc := fun h' ↦ hca (Fin.castSucc_injective _ h').symm
    have hin_pair := sum_pair_ite_le ha_ne_c (fun i (e : CAArc I i j) ↦ x e) (fun _ e ↦ e.color)
      fun i e ↦ hnonneg i j e
    simp only [← caInColorSum_def, ← caInSum_def] at hin_pair
    have hout_c_pos : 0 < caOutColorSum I x j c.castSucc := by
      linarith [caOutColorSum_add_caOutOtherSum I x j c.castSucc]
    obtain ⟨k, e₂, hcol_eq, he₂⟩ := exists_pos_of_sum_ite_pos
      (fun _ (e₂ : CAArc I j _) ↦ e₂.color = c.castSucc) (fun k e₂ ↦ x e₂)
      (fun k e₂ ↦ hnonneg j k e₂) (by simpa [caOutColorSum_def] using hout_c_pos)
    refine ⟨k, e₂, he₂, ?_⟩; rw [isBlockedArc_def]; push Not
    refine ⟨by rw [ha_col, hcol_eq]; exact ha_ne_c, fun q hq1 hq2 hqeq ↦ ?_⟩
    rcases htight_sub q hqeq with rfl | rfl <;> [exact hq1 ha_col.symm; exact hq2 hcol_eq.symm]

/-- A walk in `G_ca` is color-alternating if consecutive traversed arcs have distinct colors. -/
def IsColorAlternatingCAArcWalk (I : CBPPInstance) {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : Prop :=
  (p.arrows.map fun a ↦ a.2.2.color).IsChain (· ≠ ·)

theorem isColorAlternatingCAArcWalk_def (I : CBPPInstance) {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : IsColorAlternatingCAArcWalk I p ↔
      (p.arrows.map fun a ↦ a.2.2.color).IsChain (· ≠ ·) := by rfl

@[simp] theorem isColorAlternatingCAArcWalk_nil (I : CBPPInstance) (s : CAVertex I) :
    IsColorAlternatingCAArcWalk I
      (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk (CAArc I) s s) := by
  rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_nil]; simp

/-- Predicate stating that two consecutive arrows `(a₁, a₂)` in `G_ca` match at their middle
vertex and are unblocked under assignment `x`. -/
def ArrowPairUnblocked (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (a₁ a₂ : Σ u v, CAArc I u v) : Prop :=
  ∃ h : a₁.2.1 = a₂.1, ¬ IsBlockedArc I x (h ▸ a₁.2.2) a₂.2.2

theorem arrowPairUnblocked_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (a₁ a₂ : Σ u v, CAArc I u v) : ArrowPairUnblocked I x a₁ a₂ ↔
      ∃ h : a₁.2.1 = a₂.1, ¬ IsBlockedArc I x (h ▸ a₁.2.2) a₂.2.2 := by rfl

theorem ArrowPairUnblocked.color_ne {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ}
    {a₁ a₂ : Σ u v, CAArc I u v} (h : ArrowPairUnblocked I x a₁ a₂) :
    a₁.2.2.color ≠ a₂.2.2.color := by
  rw [arrowPairUnblocked_def] at h; obtain ⟨heq, hnb⟩ := h
  rcases a₁ with ⟨u, v, e₁⟩; dsimp only at heq; subst heq; exact fun hc ↦ hnb (Or.inl hc)

theorem isColorAlternatingCAArcWalk_of_isChain_unblocked {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} {s t : CAVertex I}
    {p : TauCeti.ArrowWalk (CAArc I) s t}
    (hchain : p.arrows.IsChain (ArrowPairUnblocked I x)) : IsColorAlternatingCAArcWalk I p := by
  rw [isColorAlternatingCAArcWalk_def, List.isChain_map]
  exact hchain.imp fun {_ _} hab ↦ hab.color_ne

/-- Color-alternation slack `caOutOtherSum - caInColorSum` at vertex `j` and color `q`. -/
def caSlack (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin I.Q) : ℝ :=
  caOutOtherSum I x j q.castSucc - caInColorSum I x j q.castSucc

theorem caSlack_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin I.Q) :
    caSlack I x j q = caOutOtherSum I x j q.castSucc - caInColorSum I x j q.castSucc := by rfl

@[simp] theorem caSlack_sub (I : CBPPInstance) (x y : TauCeti.Assignment (CAArc I) ℝ)
    (j : CAVertex I) (q : Fin I.Q) :
    caSlack I (x - y) j q = caSlack I x j q - caSlack I y j q := by
  simp_rw [caSlack_def, caOutOtherSum_sub, caInColorSum_sub]; ring

theorem caSlack_nonneg_of_core {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFCore I x z) {j : CAVertex I} (hj0 : 0 < j.1) (hjL : j.1 < I.L) (q : Fin I.Q) :
    0 ≤ caSlack I x j q := by
  rw [caSlack_def, sub_nonneg]; exact ((isCAAFCore_def _ _ _).1 h).2.2.2.2.2 j hj0 hjL q

private theorem exists_unblocked_caWalk_extend {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ} (h : IsCAAFCore I x z) :
    ∀ n : ℕ, ∀ (i j : CAVertex I) (p₀ : TauCeti.ArrowWalk (CAArc I) 0 i) (e₁ : CAArc I i j),
      I.L - j.1 = n →
      (∀ a ∈ (TauCeti.ArrowWalk.cons p₀ e₁).arrows, 0 < x a.2.2) →
      (TauCeti.ArrowWalk.cons p₀ e₁).arrows.IsChain (ArrowPairUnblocked I x) →
      ∃ q : TauCeti.ArrowWalk (CAArc I) 0 (caSink I),
        q.arrows ≠ [] ∧ (∀ a ∈ q.arrows, 0 < x a.2.2) ∧
          q.arrows.IsChain (ArrowPairUnblocked I x) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j p₀ e₁ hn hpos hchain
    by_cases hjL : j.1 = I.L
    · obtain rfl : j = caSink I := Fin.ext (hjL.trans (caSink_val I).symm)
      exact ⟨TauCeti.ArrowWalk.cons p₀ e₁, by simp, hpos, hchain⟩
    · have hj_lt : j.1 < I.L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) hjL
      have hj0 : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) e₁.lt
      obtain ⟨k, e₂, he₂, hnb⟩ :=
        ca_exists_nonBlocked h hj0 hj_lt e₁ (hpos ⟨i, j, e₁⟩ (by simp))
      have hlt_n : I.L - k.1 < n := by
        have hjk := e₂.lt; have hkL := Nat.lt_succ_iff.1 k.2; omega
      refine ih (I.L - k.1) hlt_n j k (TauCeti.ArrowWalk.cons p₀ e₁) e₂ rfl ?_ ?_
      · intro a ha; rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl <;> [exact hpos a ha; exact he₂]
      · rw [TauCeti.ArrowWalk.arrows_cons]
        refine List.IsChain.append hchain (List.isChain_singleton _) fun a ha b hb ↦ ?_
        rw [TauCeti.ArrowWalk.arrows_cons, List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_singleton, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb; subst ha hb; exact ⟨rfl, hnb⟩

/-- Existence of a positive, unblocked, color-alternating walk from `0` to `L` in `G_ca`
whenever `z > 0`. -/
theorem exists_unblocked_caWalk_from_zero {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ} (h : IsCAAFCore I x z) (hz : 0 < z) :
    ∃ p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I),
      p.arrows ≠ [] ∧ (∀ a ∈ p.arrows, 0 < x a.2.2) ∧
      IsColorAlternatingCAArcWalk I p ∧ p.arrows.IsChain (ArrowPairUnblocked I x) := by
  have hcore := (isCAAFCore_def _ _ _).1 h
  have hout0 : 0 < caOutSum I x 0 := by
    linarith [ca_excessAt_eq I x 0, caInSum_at_zero I x, hcore.2.2.1]
  rw [caOutSum_def] at hout0
  obtain ⟨j₁, e₀, _, he₀⟩ := exists_pos_of_sum_ite_pos (fun _ (_ : CAArc I 0 _) ↦ True)
    (fun k e ↦ x e) (fun k e ↦ hcore.1 0 k e) (by simpa using hout0)
  obtain ⟨p, hne, hpos, hchain⟩ := exists_unblocked_caWalk_extend h (I.L - j₁.1) 0 j₁
    (TauCeti.ArrowWalk.nil 0) e₀ rfl (by simpa using he₀) (by simp)
  exact ⟨p, hne, hpos, isColorAlternatingCAArcWalk_of_isChain_unblocked hchain, hchain⟩

/-! ## 4. Repaired `DecomposeAF` (LP and MILP Flow Decomposition) -/

theorem caWalk_le {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : s.1 ≤ t.1 := by
  induction p with | nil => exact le_rfl | cons _ e ih => exact le_trans ih (le_of_lt e.lt)

theorem caWalk_arrows_bounds {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) {a : Σ u v, CAArc I u v} (ha : a ∈ p.arrows) :
    s.1 ≤ a.1.1 ∧ a.1.1 < a.2.1.1 ∧ a.2.1.1 ≤ t.1 := by
  induction p with
  | nil => simp at ha
  | @cons _ _ p e ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨h1, h2, h3⟩ := ih ha; exact ⟨h1, h2, le_trans h3 (le_of_lt e.lt)⟩
    · exact ⟨caWalk_le p, e.lt, le_rfl⟩

private theorem caWalk_vertices_le_and_nodup {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : (∀ v ∈ p.vertices, v.1 ≤ t.1) ∧ p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons _ v p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    refine ⟨fun w hw ↦ ?_, ih.2.append (List.nodup_singleton _)
      (List.disjoint_singleton.2 fun hm ↦ by have := ih.1 v hm; have := e.lt; omega)⟩
    rw [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl <;> [exact le_trans (ih.1 w hw) (le_of_lt e.lt); exact le_rfl]

theorem caWalk_isPath {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : p.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def]; exact (caWalk_vertices_le_and_nodup p).2

theorem caWalk_nodup_arrows {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : p.arrows.Nodup := (caWalk_isPath p).nodup_arrows

private theorem caWalk_eq_cons_of_lt {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (hst : s.1 < t.1) :
    ∃ (u : CAVertex I) (p₀ : TauCeti.ArrowWalk (CAArc I) s u) (e : CAArc I u t),
      p = TauCeti.ArrowWalk.cons p₀ e := by
  cases p with | nil => omega | @cons u _ p₀ e => exact ⟨u, p₀, e, rfl⟩

theorem caWalk_eq_cons_of_length_pos {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (hlen : 0 < p.length) :
    ∃ (u : CAVertex I) (p₀ : TauCeti.ArrowWalk (CAArc I) s u) (e : CAArc I u t),
      p = TauCeti.ArrowWalk.cons p₀ e ∧ p₀.length + 1 = p.length := by
  cases p with | nil => simp at hlen | @cons u _ p₀ e => exact ⟨u, p₀, e, rfl, rfl⟩

private theorem walkAssignment_mul_one {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (w : ℝ) {i j : CAVertex I} (e : CAArc I i j) :
    TauCeti.walkAssignment p w e = w * TauCeti.walkAssignment p 1 e := by
  simp only [TauCeti.walkAssignment_apply, nsmul_eq_mul]; ring

private theorem caSlack_walkAssignment_mul {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (w : ℝ) (j : CAVertex I) (q : Fin I.Q) :
    caSlack I (TauCeti.walkAssignment p w) j q =
      w * caSlack I (TauCeti.walkAssignment p 1) j q := by
  have hin : caInColorSum I (TauCeti.walkAssignment p w) j q.castSucc =
      w * caInColorSum I (TauCeti.walkAssignment p 1) j q.castSucc := by
    simp_rw [caInColorSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      split_ifs <;> [exact walkAssignment_mul_one p w e; ring]
  have hout : caOutOtherSum I (TauCeti.walkAssignment p w) j q.castSucc =
      w * caOutOtherSum I (TauCeti.walkAssignment p 1) j q.castSucc := by
    simp_rw [caOutOtherSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      split_ifs <;> [exact walkAssignment_mul_one p w e; ring]
  rw [caSlack_def, caSlack_def, hin, hout]; ring

private theorem caInColorSum_single_one {I : CBPPInstance} {u v : CAVertex I} (e : CAArc I u v)
    (j : CAVertex I) (c : Fin (I.Q + 1)) :
    caInColorSum I (TauCeti.Assignment.single e (1 : ℝ)) j c =
      if v = j ∧ e.color = c then 1 else 0 := by
  rw [caInColorSum_def]; by_cases hvj : v = j
  · subst hvj; rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u),
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp
    · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
    · intro i _ hi; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hi (congrArg Sigma.fst h))]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hvj]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1
      (fun h ↦ hvj (congrArg (fun a : Σ x y, CAArc I x y ↦ a.2.1) h).symm)]; simp

private theorem caOutOtherSum_single_one {I : CBPPInstance} {u v : CAVertex I} (e : CAArc I u v)
    (j : CAVertex I) (c : Fin (I.Q + 1)) :
    caOutOtherSum I (TauCeti.Assignment.single e (1 : ℝ)) j c =
      if u = j ∧ e.color ≠ c then 1 else 0 := by
  rw [caOutOtherSum_def]; by_cases huj : u = j
  · subst huj; rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp
    · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
    · intro k _ hk; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [TauCeti.Assignment.single_apply_of_ne e 1
        (fun h ↦ hk (congrArg (fun a : Σ x y, CAArc I x y ↦ a.2.1) h))]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 huj]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ huj (congrArg Sigma.fst h).symm)]; simp

private theorem caInColorSum_walkAssignment_of_target_lt {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) {j : CAVertex I} (hj : t.1 < j.1)
    (c : Fin (I.Q + 1)) : caInColorSum I (TauCeti.walkAssignment p (1 : ℝ)) j c = 0 := by
  rw [caInColorSum_def]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  have hnot : ⟨i, j, e⟩ ∉ p.arrows := fun hm ↦ by
    have hb := (caWalk_arrows_bounds p hm).2.2; dsimp only at hb; omega
  rw [TauCeti.walkAssignment_eq_zero_of_notMem p 1 hnot]; simp

private theorem caOutOtherSum_walkAssignment_of_target_lt {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) {j : CAVertex I} (hj : t.1 < j.1)
    (c : Fin (I.Q + 1)) : caOutOtherSum I (TauCeti.walkAssignment p (1 : ℝ)) j c = 0 := by
  rw [caOutOtherSum_def]; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  have hnot : ⟨j, k, e⟩ ∉ p.arrows := fun hm ↦ by
    have hb := caWalk_arrows_bounds p hm; dsimp only at hb; omega
  rw [TauCeti.walkAssignment_eq_zero_of_notMem p 1 hnot]; simp

private theorem caWalk_split_at {I : CBPPInstance} {j : CAVertex I} (hj0 : 0 < j.1) :
    ∀ n : ℕ, ∀ {t : CAVertex I} (p : TauCeti.ArrowWalk (CAArc I) 0 t),
      p.length = n → j.1 < t.1 →
      (∀ c, caInColorSum I (TauCeti.walkAssignment p 1) j c = 0 ∧
            caOutOtherSum I (TauCeti.walkAssignment p 1) j c = 0) ∨
      ∃ (i k : CAVertex I) (e₁ : CAArc I i j) (e₂ : CAArc I j k),
        (∀ c, caInColorSum I (TauCeti.walkAssignment p 1) j c = if e₁.color = c then 1 else 0) ∧
        (∀ c, caOutOtherSum I (TauCeti.walkAssignment p 1) j c =
          if e₂.color ≠ c then 1 else 0) ∧
        (∀ r : (Σ u v, CAArc I u v) → (Σ u v, CAArc I u v) → Prop,
          p.arrows.IsChain r → r ⟨i, j, e₁⟩ ⟨j, k, e₂⟩) := by
  intro n; induction n with
  | zero =>
    intro t p hn hjt
    have hst : (0 : CAVertex I) = t := @Quiver.Path.eq_of_length_zero _ ⟨CAArc I⟩ _ _ p hn
    subst hst; simp at hjt
  | succ k ih =>
    intro t p hn hjt
    obtain ⟨u, p', he, rfl, _⟩ := caWalk_eq_cons_of_length_pos p (by omega)
    have hin_e : ∀ c, caInColorSum I (TauCeti.Assignment.single he (1 : ℝ)) j c = 0 := fun c ↦ by
      rw [caInColorSum_single_one]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (fun h' ↦ by subst h'; omega)
    rcases lt_trichotomy j.1 u.1 with hju | hju | huj
    · have hout_e : ∀ c, caOutOtherSum I (TauCeti.Assignment.single he (1 : ℝ)) j c = 0 :=
        fun c ↦ by
          rw [caOutOtherSum_single_one]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (fun h' ↦ by subst h'; omega)
      rcases ih p' (by omega) hju with h0 | ⟨i, k', e₁, e₂, hin', hout', hr'⟩
      · exact Or.inl fun c ↦ by
          rw [TauCeti.walkAssignment_cons, caInColorSum_add, caOutOtherSum_add,
            (h0 c).1, (h0 c).2, hin_e c, hout_e c, add_zero]; exact ⟨rfl, rfl⟩
      · refine Or.inr ⟨i, k', e₁, e₂,
          fun c ↦ by
            rw [TauCeti.walkAssignment_cons, caInColorSum_add, hin' c, hin_e c, add_zero],
          fun c ↦ by
            rw [TauCeti.walkAssignment_cons, caOutOtherSum_add, hout' c, hout_e c, add_zero],
          fun r hr ↦ ?_⟩
        rw [TauCeti.ArrowWalk.arrows_cons, List.isChain_append] at hr; exact hr' r hr.1
    · obtain rfl : u = j := Fin.ext hju.symm
      obtain ⟨i, p₀, e₁, hp_eq⟩ := caWalk_eq_cons_of_lt p' hj0
      refine Or.inr ⟨i, t, e₁, he, fun c ↦ ?_, fun c ↦ ?_, fun r hr ↦ ?_⟩
      · have hp0 := caInColorSum_walkAssignment_of_target_lt p₀ e₁.lt c
        rw [hp_eq, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, caInColorSum_add,
          caInColorSum_add, hp0, hin_e c, caInColorSum_single_one, zero_add, add_zero]; simp
      · have hp0 := caOutOtherSum_walkAssignment_of_target_lt p₀ e₁.lt c
        have he1 : caOutOtherSum I (TauCeti.Assignment.single e₁ (1 : ℝ)) u c = 0 := by
          rw [caOutOtherSum_single_one]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ e₁.lt) (lt_irrefl _)
        rw [hp_eq, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, caOutOtherSum_add,
          caOutOtherSum_add, hp0, he1, caOutOtherSum_single_one]; simp
      · rw [hp_eq, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
          List.isChain_append] at hr
        exact hr.2.2 ⟨i, u, e₁⟩ (by simp) ⟨u, t, he⟩ (by simp)
    · refine Or.inl fun c ↦ ?_
      have hp_in := caInColorSum_walkAssignment_of_target_lt p' huj c
      have hp_out := caOutOtherSum_walkAssignment_of_target_lt p' huj c
      have hout_e : caOutOtherSum I (TauCeti.Assignment.single he (1 : ℝ)) j c = 0 := by
        rw [caOutOtherSum_single_one]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (fun h' ↦ by subst h'; omega)
      rw [TauCeti.walkAssignment_cons, caInColorSum_add, caOutOtherSum_add, hp_in, hp_out,
        hin_e c, hout_e, add_zero]; exact ⟨rfl, rfl⟩

/-- Every color-alternating walk from `0` to `caSink I` induces a unit core flow of value `1`. -/
theorem ca_isCAAFCore_walkAssignment_one {I : CBPPInstance}
    {p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I)} (halt : IsColorAlternatingCAArcWalk I p) :
    IsCAAFCore I (TauCeti.walkAssignment p 1) 1 := by
  refine IsCAAFCore.of_interior
    (fun i j e ↦ TauCeti.walkAssignment_nonneg p (zero_le_one : (0 : ℝ) ≤ 1) i j e)
    zero_le_one ?_ ?_ ?_
  · rw [TauCeti.excessAt_walkAssignment,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ca_zero_ne_sink I)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
  · intro j hj0 hjL
    have hne0 : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
    have hneL : j ≠ caSink I := fun h ↦ hjL (by rw [h]; simp)
    rw [TauCeti.excessAt_walkAssignment, ite_eq_right_iff.mpr (fun h ↦ absurd h hneL),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), sub_self]
  · intro j hj0 hjL q
    rcases caWalk_split_at hj0 p.length p rfl (by simpa using hjL) with
      h0 | ⟨i, k, e₁, e₂, hin, hout, hr⟩
    · rw [(h0 q.castSucc).1, (h0 q.castSucc).2]
    · rw [isColorAlternatingCAArcWalk_def, List.isChain_map] at halt
      have hne : e₁.color ≠ e₂.color := hr (fun a₁ a₂ ↦ a₁.2.2.color ≠ a₂.2.2.color) halt
      rw [hin q.castSucc, hout q.castSucc]; by_cases hc : e₁.color = q.castSucc
      · have hc2 : e₂.color ≠ q.castSucc := fun h' ↦ hne (hc.trans h'.symm); simp [hc, hc2]
      · simp [hc]; split_ifs <;> norm_num

private theorem caSlack_walkAssignment_cases {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} {j : CAVertex I} (hj0 : 0 < j.1) (q : Fin I.Q)
    (hx_slack : 0 ≤ caSlack I x j q) {t : CAVertex I} (p : TauCeti.ArrowWalk (CAArc I) 0 t)
    (hjt : j.1 < t.1) (hchain : p.arrows.IsChain (ArrowPairUnblocked I x)) :
    caSlack I (TauCeti.walkAssignment p 1) j q = 0 ∨
      (caSlack I (TauCeti.walkAssignment p 1) j q = 1 ∧ 0 < caSlack I x j q) := by
  rcases caWalk_split_at hj0 p.length p rfl hjt with h0 | ⟨i, k, e₁, e₂, hin, hout, hr⟩
  · rw [caSlack_def, (h0 q.castSucc).1, (h0 q.castSucc).2, sub_self]; exact Or.inl rfl
  · obtain ⟨heq, hnb'⟩ := hr (ArrowPairUnblocked I x) hchain; dsimp only at heq
    rw [isBlockedArc_def] at hnb'; push Not at hnb'
    rw [caSlack_def, hin q.castSucc, hout q.castSucc]
    by_cases h1 : q.castSucc = e₁.color
    · have h2 : e₂.color ≠ q.castSucc := fun h' ↦ hnb'.1 (h1.symm.trans h'.symm)
      simp [h1.symm, h2]
    · by_cases h2 : q.castSucc = e₂.color
      · simp [Ne.symm h1, h2.symm]
      · exact Or.inr ⟨by simp [Ne.symm h1, Ne.symm h2],
          lt_of_le_of_ne hx_slack (sub_ne_zero.2 (hnb'.2 q h1 h2).symm).symm⟩

private noncomputable def caMeasure (I : CBPPInstance)
    (x : TauCeti.Assignment (CAArc I) ℝ) : ℕ :=
  #{a : Σ i j, CAArc I i j | 0 < x a.2.2} +
    #{pjq : CAVertex I × Fin I.Q | 0 < pjq.1.1 ∧ pjq.1.1 < I.L ∧ 0 < caSlack I x pjq.1 pjq.2}

private theorem caSlack_mem_int_of_integral {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ}
    (hx_int : ∀ i j (e : CAArc I i j), ∃ xn : ℕ, x e = xn)
    (j : CAVertex I) (q : Fin I.Q) : ∃ k : ℤ, caSlack I x j q = (k : ℝ) := by
  choose fn hfn using hx_int
  let sin : ℕ := ∑ i, ∑ e : CAArc I i j, if e.color = q.castSucc then fn i j e else 0
  let sout : ℕ := ∑ k, ∑ e : CAArc I j k, if e.color ≠ q.castSucc then fn j k e else 0
  have hin : caInColorSum I x j q.castSucc = (sin : ℝ) := by
    rw [caInColorSum_def]; dsimp only [sin]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      split_ifs <;> [exact hfn i j e; rfl]
  have hout : caOutOtherSum I x j q.castSucc = (sout : ℝ) := by
    rw [caOutOtherSum_def]; dsimp only [sout]; push_cast
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      split_ifs <;> [exact hfn j k e; rfl]
  refine ⟨(sout : ℤ) - (sin : ℤ), ?_⟩; rw [caSlack_def, hin, hout]; push_cast; ring

private theorem ca_peel_step {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ}
    (h : IsCAAFCore I x z) (hz : 0 < z) :
    ∃ (w : ℝ) (p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I)),
      0 < w ∧ p.arrows ≠ [] ∧ IsColorAlternatingCAArcWalk I p ∧
      IsCAAFCore I (x - TauCeti.walkAssignment p w) (z - w) ∧
      caMeasure I (x - TauCeti.walkAssignment p w) < caMeasure I x ∧
      (IsCAIntegral I x z → ∃ wn : ℕ, 1 ≤ wn ∧ w = wn) := by
  classical
  obtain ⟨p, hne, hpos, halt_p, hchain⟩ := exists_unblocked_caWalk_from_zero h hz
  let slackList := (Finset.univ : Finset (CAVertex I × Fin I.Q)).toList.filter fun pjq ↦
    0 < pjq.1.1 ∧ pjq.1.1 < I.L ∧ caSlack I (TauCeti.walkAssignment p 1) pjq.1 pjq.2 = 1
  let terms := p.arrows.map (fun a ↦ x a.2.2) ++ slackList.map (fun pjq ↦ caSlack I x pjq.1 pjq.2)
  have hterms_ne : terms ≠ [] := by simp [terms, hne]
  let w : ℝ := terms.min hterms_ne
  have hm_cases : (∃ a ∈ p.arrows, w = x a.2.2) ∨
      ∃ (j : CAVertex I) (q : Fin I.Q), 0 < j.1 ∧ j.1 < I.L ∧
        caSlack I (TauCeti.walkAssignment p 1) j q = 1 ∧ 0 < caSlack I x j q ∧
        w = caSlack I x j q := by
    have hm := List.min_mem hterms_ne; dsimp only [terms] at hm; rw [List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨a, ha, ha_eq⟩ := List.mem_map.1 hm; exact Or.inl ⟨a, ha, ha_eq.symm⟩
    · obtain ⟨⟨j, q⟩, hmem, h_eq⟩ := List.mem_map.1 hm
      simp only [slackList, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq] at hmem
      rcases caSlack_walkAssignment_cases hmem.1 q (caSlack_nonneg_of_core h hmem.1 hmem.2.1 q)
          p (by simp [hmem.2.1]) hchain with h0 | ⟨h1, hpos_s⟩
      · linarith [hmem.2.2]
      · exact Or.inr ⟨j, q, hmem.1, hmem.2.1, h1, hpos_s, h_eq.symm⟩
  have hw_pos : 0 < w := by
    rcases hm_cases with ⟨a, ha, ha_eq⟩ | ⟨_, _, _, _, _, hps, h_eq⟩
    · exact ha_eq ▸ hpos a ha
    · exact h_eq ▸ hps
  have hw_le_mem : ∀ y ∈ terms, w ≤ y := (List.le_min_iff (hl := hterms_ne)).1 (le_refl w)
  have hw_le_arrows : ∀ a ∈ p.arrows, w ≤ x a.2.2 := fun a ha ↦
    hw_le_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  have hw_le_slack : ∀ (j : CAVertex I) (q : Fin I.Q), 0 < j.1 → j.1 < I.L →
      caSlack I (TauCeti.walkAssignment p 1) j q = 1 → w ≤ caSlack I x j q :=
    fun j q hj0 hjL h1 ↦ hw_le_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨(j, q),
      List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_univ _), by simp [hj0, hjL, h1]⟩, rfl⟩))
  let x' := x - TauCeti.walkAssignment p w
  have hx'_nonneg : ∀ i j (e : CAArc I i j), 0 ≤ x' e := fun i j e ↦ by
    dsimp only [x', Pi.sub_apply]; by_cases hm : ⟨i, j, e⟩ ∈ p.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows p) w hm]
      linarith [hw_le_arrows ⟨i, j, e⟩ hm]
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem p w hm, sub_zero]
      exact ((isCAAFCore_def _ _ _).1 h).1 i j e
  have hx'_le : ∀ i j (e : CAArc I i j), x' e ≤ x e := fun i j e ↦ by
    have hnn : (0 : ℝ) ≤ TauCeti.walkAssignment p w e :=
      TauCeti.walkAssignment_nonneg p hw_pos.le i j e
    dsimp only [x', Pi.sub_apply]; linarith
  have hz'_nonneg : 0 ≤ z - w := by
    have hex0 := TauCeti.excessAt_nonpos_of_nonneg_of_forall_in_eq_zero
      (show (0 : TauCeti.Assignment (CAArc I) ℝ) ≤ x' from hx'_nonneg)
      (v := (0 : CAVertex I)) (fun i e ↦ absurd e.lt (by simp))
    rw [TauCeti.excessAt_sub, ((isCAAFCore_def _ _ _).1 h).2.2.1, TauCeti.excessAt_walkAssignment,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ca_zero_ne_sink I)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_sub] at hex0; linarith
  have hslack'_bounds : ∀ (j : CAVertex I) (q : Fin I.Q), 0 < j.1 → j.1 < I.L →
      0 ≤ caSlack I x' j q ∧ caSlack I x' j q ≤ caSlack I x j q := fun j q hj0 hjL ↦ by
    rw [caSlack_sub, caSlack_walkAssignment_mul]
    rcases caSlack_walkAssignment_cases hj0 q (caSlack_nonneg_of_core h hj0 hjL q)
        p (by simp [hjL]) hchain with h0 | ⟨h1, _⟩
    · rw [h0, mul_zero, sub_zero]; exact ⟨caSlack_nonneg_of_core h hj0 hjL q, le_rfl⟩
    · rw [h1, mul_one]; exact ⟨by linarith [hw_le_slack j q hj0 hjL h1], by linarith⟩
  have hx'_core : IsCAAFCore I x' (z - w) := by
    refine IsCAAFCore.of_interior hx'_nonneg hz'_nonneg ?_ ?_ fun j hj0 hjL q ↦ by
      rw [← sub_nonneg, ← caSlack_def]; exact (hslack'_bounds j q hj0 hjL).1
    · rw [TauCeti.excessAt_sub, ((isCAAFCore_def _ _ _).1 h).2.2.1,
        TauCeti.excessAt_walkAssignment,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (ca_zero_ne_sink I)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
    · intro j hj0 hjL
      have hne0 : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
      have hneL : j ≠ caSink I := fun h ↦ hjL (by rw [h]; simp)
      rw [TauCeti.excessAt_sub, ((isCAAFCore_def _ _ _).1 h).2.2.2.1 j hj0 hjL,
        TauCeti.excessAt_walkAssignment,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hneL),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]; ring
  let arcsPos := fun y : TauCeti.Assignment (CAArc I) ℝ ↦
    Finset.univ.filter fun a : Σ i j, CAArc I i j ↦ 0 < y a.2.2
  let slacksPos := fun y : TauCeti.Assignment (CAArc I) ℝ ↦
    Finset.univ.filter fun pjq : CAVertex I × Fin I.Q ↦
      0 < pjq.1.1 ∧ pjq.1.1 < I.L ∧ 0 < caSlack I y pjq.1 pjq.2
  have harcs_sub : arcsPos x' ⊆ arcsPos x := fun a ha ↦ by
    simp only [arcsPos, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact lt_of_lt_of_le ha (hx'_le a.1 a.2.1 a.2.2)
  have hslacks_sub : slacksPos x' ⊆ slacksPos x := fun pjq hp ↦ by
    simp only [slacksPos, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 (hslack'_bounds pjq.1 pjq.2 hp.1 hp.2.1).2⟩
  have hmeas_lt : caMeasure I x' < caMeasure I x := by
    have hca := Finset.card_le_card harcs_sub; have hcs := Finset.card_le_card hslacks_sub
    rcases hm_cases with ⟨a, ha, ha_eq⟩ | ⟨j, q, hj0, hjL, h1, hpos_s, h_eq⟩
    · have ha_lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset harcs_sub).2 ⟨a, by
        simp only [arcsPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, x', Pi.sub_apply]
        refine ⟨hpos a ha, ?_⟩
        rw [TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows p) w ha, ← ha_eq, sub_self]⟩)
      dsimp only [caMeasure]; dsimp only [arcsPos, slacksPos] at hca hcs ha_lt; omega
    · have hs_lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hslacks_sub).2
        ⟨(j, q), by simp_all [slacksPos], fun hbad ↦ by
          simp only [slacksPos, Finset.mem_filter, Finset.mem_univ, true_and] at hbad
          rw [caSlack_sub, caSlack_walkAssignment_mul, h1, mul_one, ← h_eq, sub_self] at hbad
          exact lt_irrefl 0 hbad.2.2⟩)
      dsimp only [caMeasure]; dsimp only [arcsPos, slacksPos] at hca hcs hs_lt; omega
  have hint_w : IsCAIntegral I x z → ∃ wn : ℕ, 1 ≤ wn ∧ w = wn := by
    intro hint_xz; rcases (isCAIntegral_def _ _ _).1 hint_xz with ⟨_, hx_int⟩
    have hy_nat : ∃ wn : ℕ, w = wn := by
      rcases hm_cases with ⟨a, _, ha_eq⟩ | ⟨j, q, _, _, _, _, h_eq⟩
      · obtain ⟨xn, hxn⟩ := hx_int a.1 a.2.1 a.2.2; exact ⟨xn, by rw [ha_eq, hxn]⟩
      · obtain ⟨k, hk⟩ := caSlack_mem_int_of_integral hx_int j q
        have hk_pos : (0 : ℤ) < k := by
          exact_mod_cast (by rw [← hk, ← h_eq]; exact hw_pos : (0 : ℝ) < k)
        exact ⟨k.toNat, by rw [h_eq, hk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm⟩
    obtain ⟨wn, hwn⟩ := hy_nat
    exact ⟨wn, by exact_mod_cast (show (0 : ℝ) < wn from hwn ▸ hw_pos), hwn⟩
  exact ⟨w, p, hw_pos, hne, halt_p, hx'_core, hmeas_lt, hint_w⟩

/-- Repaired slack-aware `DecomposeAF`: every `IsCAAFCore I x z` decomposes into a finite
weighted list of positive, non-empty, color-alternating `0 → L` walks summing to `(x, z)`
(and into positive natural weights when `(x, z)` is integral). -/
theorem ca_exists_weighted_decomposition {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} {z : ℝ} (h : IsCAAFCore I x z) :
    ∃ decomp : List (ℝ × TauCeti.ArrowWalk (CAArc I) 0 (caSink I)),
      (∀ wp ∈ decomp, 0 < wp.1 ∧ wp.2.arrows ≠ [] ∧ IsColorAlternatingCAArcWalk I wp.2) ∧
      (decomp.map Prod.fst).sum = z ∧
      x = (decomp.map fun wp ↦ TauCeti.walkAssignment wp.2 wp.1).sum ∧
      (IsCAIntegral I x z → ∀ wp ∈ decomp, ∃ wn : ℕ, 1 ≤ wn ∧ wp.1 = wn) := by
  have haux : ∀ m : ℕ, ∀ (x : TauCeti.Assignment (CAArc I) ℝ) (z : ℝ),
      caMeasure I x = m → IsCAAFCore I x z →
      ∃ decomp : List (ℝ × TauCeti.ArrowWalk (CAArc I) 0 (caSink I)),
        (∀ wp ∈ decomp, 0 < wp.1 ∧ wp.2.arrows ≠ [] ∧ IsColorAlternatingCAArcWalk I wp.2) ∧
        (decomp.map Prod.fst).sum = z ∧
        x = (decomp.map fun wp ↦ TauCeti.walkAssignment wp.2 wp.1).sum ∧
        (IsCAIntegral I x z → ∀ wp ∈ decomp, ∃ wn : ℕ, 1 ≤ wn ∧ wp.1 = wn) := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x z hm hx
      rcases eq_or_lt_of_le ((isCAAFCore_def _ _ _).1 hx).2.1 with hz0 | hz_pos
      · subst hz0; exact ⟨[], by simp, by simp, ca_eq_zero_of_isCAAFCore_zero hx, by simp⟩
      · obtain ⟨w, p, hw_pos, hne, halt_p, hx'_core, hmeas_lt, hint_w⟩ := ca_peel_step hx hz_pos
        obtain ⟨decomp', hvalid', hsum_z', hsum_x', hint'⟩ :=
          ih _ (hm ▸ hmeas_lt) (x - TauCeti.walkAssignment p w) (z - w) rfl hx'_core
        refine ⟨(w, p) :: decomp', fun wp hwp ↦ ?_, by simp [hsum_z'], ?_, ?_⟩
        · rcases List.mem_cons.1 hwp with rfl | hwp
          · exact ⟨hw_pos, hne, halt_p⟩
          · exact hvalid' wp hwp
        · simp only [List.map_cons, List.sum_cons, ← hsum_x']; exact (add_sub_cancel _ _).symm
        · intro hint_xz wp hwp
          obtain ⟨wn, hwn1, hwn_eq⟩ := hint_w hint_xz
          have hx'_int : IsCAIntegral I (x - TauCeti.walkAssignment p w) (z - w) := by
            rw [isCAIntegral_def]
            rcases (isCAIntegral_def _ _ _).1 hint_xz with ⟨⟨zn, hzn⟩, hx_nat⟩
            refine ⟨⟨zn - wn, ?_⟩, fun i j e ↦ ?_⟩
            · have hle : wn ≤ zn := by
                have hnn : (0 : ℝ) ≤ (zn : ℝ) - wn := by
                  rw [← hzn, ← hwn_eq]; exact ((isCAAFCore_def _ _ _).1 hx'_core).2.1
                exact_mod_cast (show (wn : ℝ) ≤ zn by linarith)
              rw [hzn, hwn_eq, Nat.cast_sub hle]
            · obtain ⟨xn, hxn⟩ := hx_nat i j e
              by_cases hm_arr : ⟨i, j, e⟩ ∈ p.arrows
              · have hle : wn ≤ xn := by
                  have hnn := ((isCAAFCore_def _ _ _).1 hx'_core).1 i j e
                  simp only [Pi.sub_apply] at hnn
                  rw [TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows p) w hm_arr,
                    hxn, hwn_eq] at hnn
                  exact_mod_cast (show (wn : ℝ) ≤ xn by linarith)
                refine ⟨xn - wn, ?_⟩; simp only [Pi.sub_apply]
                rw [TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows p) w hm_arr,
                  hxn, hwn_eq, Nat.cast_sub hle]
              · exact ⟨xn, by simp only [Pi.sub_apply,
                  TauCeti.walkAssignment_eq_zero_of_notMem p w hm_arr, sub_zero, hxn]⟩
          rcases List.mem_cons.1 hwp with rfl | hwp
          · exact ⟨wn, hwn1, hwn_eq⟩
          · exact hint' hx'_int wp hwp
  exact haux (caMeasure I x) x z rfl h

/-- Lemma `lemma:decompose`: every integer feasible solution `(x, zn)` of `AF_ca` decomposes
into `zn` color-alternating walks from `0` to `L` in `G_ca`. -/
theorem ca_decompose_milp {I : CBPPInstance} {x : TauCeti.Assignment (CAArc I) ℝ} {zn : ℕ}
    (h : IsCAAFFeasible I x (zn : ℝ)) :
    ∃ paths : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I)),
      paths.length = zn ∧
      (∀ p ∈ paths, p.arrows ≠ [] ∧ IsColorAlternatingCAArcWalk I p) ∧
      x = (paths.map fun p ↦ TauCeti.walkAssignment p 1).sum := by
  classical
  have hf := (isCAAFFeasible_def _ _ _).1 h
  have hlp := (isCAAFLPRelaxFeasible_def _ _ _).1 hf.1
  obtain ⟨decomp, hvalid, hsum_z, hsum_x, hint⟩ := ca_exists_weighted_decomposition hlp.1
  have hwn := hint hf.2
  let wfn : ℝ × TauCeti.ArrowWalk (CAArc I) 0 (caSink I) → ℕ := fun wp ↦
    if hw : ∃ wn : ℕ, 1 ≤ wn ∧ wp.1 = wn then hw.choose else 0
  have hw_eq : ∀ wp ∈ decomp, (wfn wp : ℝ) = wp.1 := fun wp hwp ↦ by
    obtain ⟨wn, h1, hweq⟩ := hwn wp hwp
    have hex : ∃ n : ℕ, 1 ≤ n ∧ wp.1 = n := ⟨wn, h1, hweq⟩
    dsimp only [wfn]; rw [dite_eq_left hex]; exact hex.choose_spec.2.symm
  let paths := decomp.flatMap fun wp ↦ List.replicate (wfn wp) wp.2
  refine ⟨paths, ?_, ?_, ?_⟩
  · have hlen : (decomp.flatMap fun wp ↦ List.replicate (wfn wp) wp.2).length =
        (decomp.map wfn).sum := by induction decomp <;> simp [*]
    exact_mod_cast (show (paths.length : ℝ) = (zn : ℝ) by
      rw [hlen, sum_map_cast, List.map_congr_left hw_eq, hsum_z])
  · intro p hp; obtain ⟨wp, hwp, hpl⟩ := List.mem_flatMap.1 hp
    rw [List.eq_of_mem_replicate hpl]; exact (hvalid wp hwp).2
  · have hflat : ∀ l : List (ℝ × TauCeti.ArrowWalk (CAArc I) 0 (caSink I)),
        ((l.flatMap fun wp ↦ List.replicate (wfn wp) wp.2).map fun p ↦
          TauCeti.walkAssignment p (1 : ℝ)).sum =
        (l.map fun wp ↦ ((List.replicate (wfn wp) wp.2).map fun p ↦
          TauCeti.walkAssignment p (1 : ℝ)).sum).sum := fun l ↦ by
      induction l with | nil => simp | cons _ _ ih => simp [List.map_append, List.sum_append, ih]
    have hrep : (decomp.map fun wp ↦ ((List.replicate (wfn wp) wp.2).map fun p ↦
        TauCeti.walkAssignment p (1 : ℝ)).sum) =
        decomp.map (fun wp ↦ TauCeti.walkAssignment wp.2 wp.1) := by
      refine List.map_congr_left fun wp hwp ↦ ?_
      rw [List.map_replicate, List.sum_replicate]; funext i j e
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, ← walkAssignment_mul_one,
        hw_eq wp hwp]
    rw [hsum_x, hflat decomp, hrep]

/-! ## 5. Equivalence between `AF_ca` and CBPP (`af_ca_models_cbpp`) -/


end Papers.arxiv_2305_15291
