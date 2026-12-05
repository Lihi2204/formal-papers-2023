module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.VectorGame
public import Papers.arxiv_2307_04499.VectorGameBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-!
# Ehrenfeucht–Fraïssé characterization of `FO[~]` on partitioned data words

Establishes that satisfaction of an `FO[~]` sentence of quantifier depth `B` on a partitioned data
word depends only on the capped location histograms `(wordConfS w B, wordConfE w B)` modulo `B`,
and constructs the equivalent parametrised vector game `gameOfFormula aS aE φ`.

## Main definitions

* `cappedCard`, `procLocS`, `procLocE`, `wordConfS`, `wordConfE`: capped location profiles.
* `canonWord`: canonical finite data word realizing a capped location histogram.
* `accOfCap`, `gameOfFormula`: acceptance conditions and parametrised vector game for `φ ∈ FO[~]`.

## Main results

* `foeq_models_congr`: Ehrenfeucht–Fraïssé invariance for `FO[~]`.
* `wordConfS_canonWord`, `wordConfE_canonWord`: exact histograms of `canonWord`.
* `models_iff_gameOfFormula_isWinConf`: `w ⊨ φ ↔ (gameOfFormula aS aE φ).IsWinConf C_S C_E`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Capped cardinalities and process location profiles -/

/-- Cardinality of `{x : α | P x}` capped at `B`: the largest `k ≤ B` such that `P` holds on at
least `k` distinct elements. -/
noncomputable def cappedCard {α : Type*} (B : ℕ) (P : α → Prop) : Fin (B + 1) := by
  classical
  exact ⟨Nat.findGreatest (fun k => ∃ s : Finset α, s.card = k ∧ ∀ x ∈ s, P x) B,
    Nat.lt_succ_of_le (Nat.findGreatest_le B)⟩

theorem le_cappedCard_iff {α : Type*} {B k : ℕ} {P : α → Prop} (hk : k ≤ B) :
    k ≤ (cappedCard B P).val ↔ ∃ s : Finset α, s.card = k ∧ ∀ x ∈ s, P x := by
  classical
  unfold cappedCard
  dsimp only
  constructor
  · intro hle
    have h0 : ∃ s : Finset α, s.card = 0 ∧ ∀ x ∈ s, P x := ⟨∅, rfl, fun _ h => by cases h⟩
    have hspec : ∃ s : Finset α, s.card =
        Nat.findGreatest (fun m => ∃ s : Finset α, s.card = m ∧ ∀ x ∈ s, P x) B ∧
        ∀ x ∈ s, P x :=
      Nat.findGreatest_spec (P := fun m => ∃ s : Finset α, s.card = m ∧ ∀ x ∈ s, P x)
        (Nat.zero_le B) h0
    obtain ⟨s, hcard, hs⟩ := hspec
    obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
    exact ⟨t, htcard, fun x hx => hs x (htsub hx)⟩
  · intro hex
    exact Nat.le_findGreatest hk hex

theorem cappedCard_eq_min_card {α : Type*} [Fintype α] (B : ℕ) (P : α → Prop) [DecidablePred P] :
    (cappedCard B P).val = min B (Finset.univ.filter P).card := by
  apply le_antisymm
  · rw [le_min_iff]
    refine ⟨Nat.le_of_lt_succ (cappedCard B P).isLt, ?_⟩
    obtain ⟨s, hcard, hs⟩ := (le_cappedCard_iff (Nat.le_of_lt_succ (cappedCard B P).isLt)).mp le_rfl
    rw [← hcard]
    exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hs x hx⟩
  · have hleB : min B (Finset.univ.filter P).card ≤ B := Nat.min_le_left _ _
    rw [le_cappedCard_iff hleB]
    obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right B _)
    exact ⟨t, htcard, fun x hx => (Finset.mem_filter.mp (htsub hx)).2⟩

theorem exists_fresh_of_lt_cappedCard {α : Type*} {B : ℕ} {P : α → Prop}
    {used : Finset α} (hlt : used.card < (cappedCard B P).val) :
    ∃ x, P x ∧ x ∉ used := by
  classical
  have hk : used.card + 1 ≤ (cappedCard B P).val := hlt
  have hleB : used.card + 1 ≤ B := hk.trans (Nat.le_of_lt_succ (cappedCard B P).isLt)
  obtain ⟨s, hcard, hs⟩ := (le_cappedCard_iff hleB).mp hk
  have hne : (s \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : s ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxs, hxnot⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x, hs x hxs, hxnot⟩

/-- Capped location of a System process `p` in a partitioned data word `w`. -/
noncomputable def procLocS {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ)
    (p : Fin nS) : Loc aS B :=
  fun a => cappedCard B fun i : w.Pos => w.eventAt i = .inl (a, .inl p)

/-- Capped location of an Environment process `p` in a partitioned data word `w`. -/
noncomputable def procLocE {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ)
    (p : Fin nE) : Loc aE B :=
  fun a => cappedCard B fun i : w.Pos => w.eventAt i = .inr (a, .inl p)

/-- System location histogram `C_S(w)` of a partitioned data word. -/
noncomputable def wordConfS {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ) : Conf aS B :=
  hist (procLocS w B)

/-- Environment location histogram `C_E(w)` of a partitioned data word. -/
noncomputable def wordConfE {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ) : Conf aE B :=
  hist (procLocE w B)

theorem procLocS_apply {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ)
    (p : Fin nS) (a : Fin aS) :
    procLocS w B p a = cappedCard B fun i : w.Pos => w.eventAt i = .inl (a, .inl p) := by rfl

theorem procLocE_apply {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ)
    (p : Fin nE) (a : Fin aE) :
    procLocE w B p a = cappedCard B fun i : w.Pos => w.eventAt i = .inr (a, .inl p) := by rfl

theorem wordConfS_eq_hist {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ) :
    wordConfS w B = hist (procLocS w B) := by rfl

theorem wordConfE_eq_hist {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ) :
    wordConfE w B = hist (procLocE w B) := by rfl

theorem totalPebbles_wordConfS {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ) :
    totalPebbles (wordConfS w B) = nS :=
  totalPebbles_hist _

theorem totalPebbles_wordConfE {aS aE nS nE : ℕ} (w : DataWord aS aE nS nE 0) (B : ℕ) :
    totalPebbles (wordConfE w B) = nE :=
  totalPebbles_hist _

/-! ### Ehrenfeucht–Fraïssé theorem for `FO[~]` on partitioned data words -/

/-- Two functions on a finite set `s` with the same kernel equivalence relation have images of the
same cardinality. -/
private lemma card_image_eq_of_kernel_iff {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ι) (f : ι → α) (g : ι → β)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  refine Finset.card_bij
    (fun a ha => g (Finset.mem_image.mp ha).choose) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_image.mpr ⟨_, (Finset.mem_image.mp ha).choose_spec.1, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hs₁ := (Finset.mem_image.mp ha₁).choose_spec
    have hs₂ := (Finset.mem_image.mp ha₂).choose_spec
    rw [← hs₁.2, ← hs₂.2]
    exact (h _ hs₁.1 _ hs₂.1).mpr heq
  · intro b hb
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hb
    have hfx : f x ∈ s.image f := Finset.mem_image.mpr ⟨x, hxs, rfl⟩
    refine ⟨f x, hfx, ?_⟩
    have hs := (Finset.mem_image.mp hfx).choose_spec
    exact (h _ hs.1 x hxs).mp hs.2

/-- Element-level atomic agreement between elements of two partitioned data words. -/
private def DomMatch {aS aE nS₁ nE₁ nS₂ nE₂ : ℕ}
    (w₁ : DataWord aS aE nS₁ nE₁ 0) (w₂ : DataWord aS aE nS₂ nE₂ 0) (B : ℕ) :
    w₁.Dom → w₂.Dom → Prop
  | .inr (.inl p₁), .inr (.inl p₂) => procLocS w₁ B p₁ = procLocS w₂ B p₂
  | .inr (.inr (.inl p₁)), .inr (.inr (.inl p₂)) => procLocE w₁ B p₁ = procLocE w₂ B p₂
  | .inl i₁, .inl i₂ =>
    match w₁.eventAt i₁, w₂.eventAt i₂ with
    | .inl (a₁, .inl p₁), .inl (a₂, .inl p₂) => a₁ = a₂ ∧ procLocS w₁ B p₁ = procLocS w₂ B p₂
    | .inr (a₁, .inl p₁), .inr (a₂, .inl p₂) => a₁ = a₂ ∧ procLocE w₁ B p₁ = procLocE w₂ B p₂
    | _, _ => False
  | _, _ => False

private lemma domMatch_symm {aS aE nS₁ nE₁ nS₂ nE₂ B : ℕ}
    {w₁ : DataWord aS aE nS₁ nE₁ 0} {w₂ : DataWord aS aE nS₂ nE₂ 0}
    {x : w₁.Dom} {y : w₂.Dom} (h : DomMatch w₁ w₂ B x y) :
    DomMatch w₂ w₁ B y x := by
  rcases x with i₁ | (p₁ | (p₁ | p₁)) <;> rcases y with i₂ | (p₂ | (p₂ | p₂))
  · unfold DomMatch at h ⊢
    dsimp only at h ⊢
    cases h1 : w₁.eventAt i₁ with
    | inl s₁ =>
      cases h2 : w₂.eventAt i₂ with
      | inl s₂ =>
        rcases s₁ with ⟨a₁, q₁ | q₁⟩
        · rcases s₂ with ⟨a₂, q₂ | q₂⟩
          · rw [h1, h2] at h; exact ⟨h.1.symm, h.2.symm⟩
          · exact Fin.elim0 q₂
        · exact Fin.elim0 q₁
      | inr e₂ => rw [h1, h2] at h; simp at h
    | inr e₁ =>
      cases h2 : w₂.eventAt i₂ with
      | inl s₂ => rw [h1, h2] at h; simp at h
      | inr e₂ =>
        rcases e₁ with ⟨a₁, q₁ | q₁⟩
        · rcases e₂ with ⟨a₂, q₂ | q₂⟩
          · rw [h1, h2] at h; exact ⟨h.1.symm, h.2.symm⟩
          · exact Fin.elim0 q₂
        · exact Fin.elim0 q₁
  · exact False.elim h
  · exact False.elim h
  · exact Fin.elim0 p₂
  · exact False.elim h
  · exact h.symm
  · exact False.elim h
  · exact Fin.elim0 p₂
  · exact False.elim h
  · exact False.elim h
  · exact h.symm
  · exact Fin.elim0 p₂
  · exact Fin.elim0 p₁
  · exact Fin.elim0 p₁
  · exact Fin.elim0 p₁
  · exact Fin.elim0 p₁

/-- `DomMatch` implies matching process owner and capped process location. -/
private lemma domMatch_proc_locS {aS aE nS₁ nE₁ nS₂ nE₂ B : ℕ}
    {w₁ : DataWord aS aE nS₁ nE₁ 0} {w₂ : DataWord aS aE nS₂ nE₂ 0}
    {x : w₁.Dom} {y : w₂.Dom} (h : DomMatch w₁ w₂ B x y) {p₁ : Fin nS₁}
    (hp₁ : w₁.domProc x = .inl p₁) :
    ∃ p₂ : Fin nS₂, w₂.domProc y = .inl p₂ ∧ procLocS w₁ B p₁ = procLocS w₂ B p₂ := by
  rcases x with i₁ | (q₁ | (q₁ | q₁)) <;> rcases y with i₂ | (q₂ | (q₂ | q₂))
  · unfold DomMatch at h
    dsimp only at h
    cases h1 : w₁.eventAt i₁ with
    | inl s₁ =>
      cases h2 : w₂.eventAt i₂ with
      | inl s₂ =>
        rcases s₁ with ⟨a₁, r₁ | r₁⟩
        · rcases s₂ with ⟨a₂, r₂ | r₂⟩
          · rw [h1, h2] at h
            simp only [DataWord.domProc_inl, h1, Event.proc_inl_inl, Sum.inl.injEq] at hp₁
            subst hp₁
            exact ⟨r₂, by simp [DataWord.domProc_inl, h2], h.2⟩
          · exact Fin.elim0 r₂
        · exact Fin.elim0 r₁
      | inr e₂ => rw [h1, h2] at h; simp at h
    | inr e₁ =>
      cases h2 : w₂.eventAt i₂ with
      | inl s₂ => rw [h1, h2] at h; simp at h
      | inr e₂ =>
        rcases e₁ with ⟨_, r₁ | r₁⟩
        · simp [DataWord.domProc_inl, h1] at hp₁
        · exact Fin.elim0 r₁
  · exact False.elim h
  · exact False.elim h
  · exact Fin.elim0 q₂
  · exact False.elim h
  · simp only [DataWord.domProc_inr, Sum.inl.injEq] at hp₁
    subst hp₁
    exact ⟨q₂, DataWord.domProc_inr _, h⟩
  · exact False.elim h
  · exact Fin.elim0 q₂
  · exact False.elim h
  · exact False.elim h
  · simp at hp₁
  · exact Fin.elim0 q₂
  · exact Fin.elim0 q₁
  · exact Fin.elim0 q₁
  · exact Fin.elim0 q₁
  · exact Fin.elim0 q₁

private lemma domMatch_proc_locE {aS aE nS₁ nE₁ nS₂ nE₂ B : ℕ}
    {w₁ : DataWord aS aE nS₁ nE₁ 0} {w₂ : DataWord aS aE nS₂ nE₂ 0}
    {x : w₁.Dom} {y : w₂.Dom} (h : DomMatch w₁ w₂ B x y) {p₁ : Fin nE₁}
    (hp₁ : w₁.domProc x = .inr (.inl p₁)) :
    ∃ p₂ : Fin nE₂, w₂.domProc y = .inr (.inl p₂) ∧ procLocE w₁ B p₁ = procLocE w₂ B p₂ := by
  rcases x with i₁ | (q₁ | (q₁ | q₁)) <;> rcases y with i₂ | (q₂ | (q₂ | q₂))
  · unfold DomMatch at h
    dsimp only at h
    cases h1 : w₁.eventAt i₁ with
    | inl s₁ =>
      cases h2 : w₂.eventAt i₂ with
      | inl s₂ =>
        rcases s₁ with ⟨_, r₁ | r₁⟩
        · simp [DataWord.domProc_inl, h1] at hp₁
        · exact Fin.elim0 r₁
      | inr e₂ => rw [h1, h2] at h; simp at h
    | inr e₁ =>
      cases h2 : w₂.eventAt i₂ with
      | inl s₂ => rw [h1, h2] at h; simp at h
      | inr e₂ =>
        rcases e₁ with ⟨a₁, r₁ | r₁⟩
        · rcases e₂ with ⟨a₂, r₂ | r₂⟩
          · rw [h1, h2] at h
            simp only [DataWord.domProc_inl, h1, Event.proc_inr_inl, Sum.inr.injEq,
              Sum.inl.injEq] at hp₁
            subst hp₁
            exact ⟨r₂, by simp [DataWord.domProc_inl, h2], h.2⟩
          · exact Fin.elim0 r₂
        · exact Fin.elim0 r₁
  · exact False.elim h
  · exact False.elim h
  · exact Fin.elim0 q₂
  · exact False.elim h
  · simp at hp₁
  · exact False.elim h
  · exact Fin.elim0 q₂
  · exact False.elim h
  · exact False.elim h
  · simp only [DataWord.domProc_inr, Sum.inr.injEq, Sum.inl.injEq] at hp₁
    subst hp₁
    exact ⟨q₂, DataWord.domProc_inr _, h⟩
  · exact Fin.elim0 q₂
  · exact Fin.elim0 q₁
  · exact Fin.elim0 q₁
  · exact Fin.elim0 q₁
  · exact Fin.elim0 q₁

/-- Partial isomorphism invariant for the Ehrenfeucht–Fraïssé game on `FO[~]`. -/
private def EFInv {aS aE nS₁ nE₁ nS₂ nE₂ : ℕ}
    (w₁ : DataWord aS aE nS₁ nE₁ 0) (w₂ : DataWord aS aE nS₂ nE₂ 0) (B : ℕ)
    (vars : Finset ℕ) (v₁ : ℕ → Option w₁.Dom) (v₂ : ℕ → Option w₂.Dom) : Prop :=
  (∀ x ∈ vars, ∃ d₁ d₂, v₁ x = some d₁ ∧ v₂ x = some d₂ ∧ DomMatch w₁ w₂ B d₁ d₂) ∧
  (∀ x ∈ vars, ∀ y ∈ vars, ∀ d₁ d₁' d₂ d₂',
    v₁ x = some d₁ → v₁ y = some d₁' → v₂ x = some d₂ → v₂ y = some d₂' →
    (d₁ = d₁' ↔ d₂ = d₂') ∧ (w₁.domProc d₁ = w₁.domProc d₁' ↔ w₂.domProc d₂ = w₂.domProc d₂'))

private lemma efInv_symm {aS aE nS₁ nE₁ nS₂ nE₂ B : ℕ}
    {w₁ : DataWord aS aE nS₁ nE₁ 0} {w₂ : DataWord aS aE nS₂ nE₂ 0}
    {vars : Finset ℕ} {v₁ : ℕ → Option w₁.Dom} {v₂ : ℕ → Option w₂.Dom}
    (h : EFInv w₁ w₂ B vars v₁ v₂) : EFInv w₂ w₁ B vars v₂ v₁ := by
  refine ⟨fun x hx => ?_, fun x hx y hy d₂ d₂' d₁ d₁' h2x h2y h1x h1y => ?_⟩
  · obtain ⟨d₁, d₂, h1, h2, hm⟩ := h.1 x hx
    exact ⟨d₂, d₁, h2, h1, domMatch_symm hm⟩
  · have hpair := h.2 x hx y hy d₁ d₁' d₂ d₂' h1x h1y h2x h2y
    exact ⟨hpair.1.symm, hpair.2.symm⟩

private lemma ef_step_forth {aS aE nS₁ nE₁ nS₂ nE₂ B : ℕ}
    (w₁ : DataWord aS aE nS₁ nE₁ 0) (w₂ : DataWord aS aE nS₂ nE₂ 0)
    (hS : ConfEqMod B (wordConfS w₁ B) (wordConfS w₂ B))
    (hE : ConfEqMod B (wordConfE w₁ B) (wordConfE w₂ B))
    {vars : Finset ℕ} {v₁ : ℕ → Option w₁.Dom} {v₂ : ℕ → Option w₂.Dom}
    (hinv : EFInv w₁ w₂ B vars v₁ v₂) (hcard : vars.card < B)
    (z : ℕ) (d₁ : w₁.Dom) :
    ∃ d₂ : w₂.Dom,
      EFInv w₁ w₂ B (insert z vars) (Function.update v₁ z (some d₁))
        (Function.update v₂ z (some d₂)) := by
  classical
  have mkInv : ∀ d₂ : w₂.Dom, DomMatch w₁ w₂ B d₁ d₂ →
      (∀ x ∈ vars, ∀ a₁ a₂, v₁ x = some a₁ → v₂ x = some a₂ →
        (d₁ = a₁ ↔ d₂ = a₂) ∧ (w₁.domProc d₁ = w₁.domProc a₁ ↔ w₂.domProc d₂ = w₂.domProc a₂)) →
      EFInv w₁ w₂ B (insert z vars) (Function.update v₁ z (some d₁))
        (Function.update v₂ z (some d₂)) := by
    intro d₂ hdm hrel
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨d₁, d₂, by simp, by simp, hdm⟩
      · by_cases hxz : x = z
        · subst hxz; exact ⟨d₁, d₂, by simp, by simp, hdm⟩
        · obtain ⟨a₁, a₂, h1, h2, hm⟩ := hinv.1 x hx'
          exact ⟨a₁, a₂, by simp [hxz, h1], by simp [hxz, h2], hm⟩
    · intro x hx y hy a₁ a₁' a₂ a₂' h1x h1y h2x h2y
      by_cases hxz : x = z
      · subst hxz
        simp only [Function.update_self, Option.some.injEq] at h1x h2x
        subst h1x; subst h2x
        by_cases hyz : y = x
        · subst hyz
          simp only [Function.update_self, Option.some.injEq] at h1y h2y
          subst h1y; subst h2y
          exact ⟨iff_of_true rfl rfl, iff_of_true rfl rfl⟩
        · have hy' : y ∈ vars := (Finset.mem_insert.mp hy).resolve_left hyz
          simp only [Function.update_of_ne hyz] at h1y h2y
          exact hrel y hy' a₁' a₂' h1y h2y
      · have hx' : x ∈ vars := (Finset.mem_insert.mp hx).resolve_left hxz
        simp only [Function.update_of_ne hxz] at h1x h2x
        by_cases hyz : y = z
        · subst hyz
          simp only [Function.update_self, Option.some.injEq] at h1y h2y
          subst h1y; subst h2y
          have hr := hrel x hx' a₁ a₂ h1x h2x
          exact ⟨by rw [eq_comm, hr.1, eq_comm], by rw [eq_comm, hr.2, eq_comm]⟩
        · have hy' : y ∈ vars := (Finset.mem_insert.mp hy).resolve_left hyz
          simp only [Function.update_of_ne hyz] at h1y h2y
          exact hinv.2 x hx' y hy' a₁ a₁' a₂ a₂' h1x h1y h2x h2y
  -- Case 1: `d₁` already equals `v₁ x` for some `x ∈ vars`.
  by_cases hhit : ∃ x ∈ vars, v₁ x = some d₁
  · obtain ⟨x₀, hx₀, hvx₀⟩ := hhit
    obtain ⟨a₁, d₂, h1, h2, hdm⟩ := hinv.1 x₀ hx₀
    rw [hvx₀, Option.some.injEq] at h1; subst h1
    exact ⟨d₂, mkInv d₂ hdm fun y hy b₁ b₂ h1y h2y =>
      hinv.2 x₀ hx₀ y hy d₁ b₁ d₂ b₂ hvx₀ h1y h2 h2y⟩
  push Not at hhit
  -- Case 2: `d₁` shares its process with some `v₁ x₀` (`x₀ ∈ vars`).
  by_cases hproc : ∃ x ∈ vars, ∃ a₁, v₁ x = some a₁ ∧ w₁.domProc d₁ = w₁.domProc a₁
  · obtain ⟨x₀, hx₀, a₁, h1x₀, hpeq⟩ := hproc
    obtain ⟨a₁', a₂, h1', h2x₀, hdm₀⟩ := hinv.1 x₀ hx₀
    rw [h1x₀, Option.some.injEq] at h1'; subst h1'
    have hfresh_ne : ∀ y ∈ vars, ∀ b₁, v₁ y = some b₁ → d₁ ≠ b₁ := fun y hy b₁ h1y heq =>
      hhit y hy (heq ▸ h1y)
    have finishSameProc : ∀ d₂ : w₂.Dom, DomMatch w₁ w₂ B d₁ d₂ →
        w₂.domProc d₂ = w₂.domProc a₂ →
        (∀ y ∈ vars, ∀ b₂, v₂ y = some b₂ → d₂ ≠ b₂) →
        EFInv w₁ w₂ B (insert z vars) (Function.update v₁ z (some d₁))
          (Function.update v₂ z (some d₂)) := by
      intro d₂ hdm hp2 hne2
      refine mkInv d₂ hdm fun y hy b₁ b₂ h1y h2y => ⟨?_, ?_⟩
      · exact ⟨fun h => absurd h (hfresh_ne y hy b₁ h1y), fun h => absurd h (hne2 y hy b₂ h2y)⟩
      · rw [hpeq, hp2]
        exact (hinv.2 x₀ hx₀ y hy a₁ b₁ a₂ b₂ h1x₀ h1y h2x₀ h2y).2
    cases d₁ with
    | inr p₁ =>
      let d₂ : w₂.Dom := .inr (w₂.domProc a₂)
      have hne2 : ∀ y ∈ vars, ∀ b₂, v₂ y = some b₂ → d₂ ≠ b₂ := by
        intro y hy b₂ h2y heq
        obtain ⟨b₁, b₂', h1y, h2y', hdmb⟩ := hinv.1 y hy
        rw [h2y, Option.some.injEq] at h2y'; subst h2y'
        have hpeq' : w₁.domProc (.inr p₁) = w₁.domProc b₁ :=
          hpeq.trans ((hinv.2 x₀ hx₀ y hy a₁ b₁ a₂ b₂ h1x₀ h1y h2x₀ h2y).2.mpr
            (by rw [← heq, DataWord.domProc_inr]))
        cases b₁ with
        | inl _ => cases b₂ with
          | inl _ => simp [d₂] at heq
          | inr _ => exact False.elim hdmb
        | inr q₁ =>
          have hq : p₁ = q₁ := by simpa using hpeq'
          exact hfresh_ne y hy (.inr q₁) h1y (congrArg Sum.inr hq)
      have hdm : DomMatch w₁ w₂ B (.inr p₁) d₂ := by
        rcases p₁ with p₁ | (p₁ | p₁)
        · obtain ⟨p₂, hp₂, hloc⟩ := domMatch_proc_locS hdm₀ (by simpa using hpeq.symm)
          change DomMatch w₁ w₂ B (.inr (.inl p₁)) (.inr (w₂.domProc a₂))
          rw [hp₂]; exact hloc
        · obtain ⟨p₂, hp₂, hloc⟩ := domMatch_proc_locE hdm₀ (by simpa using hpeq.symm)
          change DomMatch w₁ w₂ B (.inr (.inr (.inl p₁))) (.inr (w₂.domProc a₂))
          rw [hp₂]; exact hloc
        · exact Fin.elim0 p₁
      exact ⟨d₂, finishSameProc d₂ hdm (DataWord.domProc_inr _) hne2⟩
    | inl i₁ =>
      cases he1 : w₁.eventAt i₁ with
      | inl s₁ =>
        rcases s₁ with ⟨act₁, p₁ | p₁⟩
        · have ha₁_p : w₁.domProc a₁ = .inl p₁ := by
            simpa [DataWord.domProc_inl, he1] using hpeq.symm
          obtain ⟨p₂, hp₂, hlocEq⟩ := domMatch_proc_locS hdm₀ ha₁_p
          let F := vars.filter fun y =>
            ∃ j₁ : w₁.Pos, v₁ y = some (.inl j₁) ∧ w₁.eventAt j₁ = .inl (act₁, .inl p₁)
          have hF_iff : ∀ y ∈ vars, y ∈ F ↔
              ∃ j₂ : w₂.Pos, v₂ y = some (.inl j₂) ∧ w₂.eventAt j₂ = .inl (act₁, .inl p₂) := by
            intro y hy
            simp only [F, Finset.mem_filter, hy, true_and]
            obtain ⟨b₁, b₂, h1y, h2y, hdmb⟩ := hinv.1 y hy
            have hpf := (hinv.2 x₀ hx₀ y hy a₁ b₁ a₂ b₂ h1x₀ h1y h2x₀ h2y).2
            rw [ha₁_p, hp₂] at hpf
            constructor
            · rintro ⟨j₁, h1j, hej1⟩
              rw [h1y, Option.some.injEq] at h1j; subst h1j
              cases b₂ with
              | inr _ => exact False.elim hdmb
              | inl j₂ =>
                unfold DomMatch at hdmb; dsimp only at hdmb; rw [hej1] at hdmb
                cases hj2 : w₂.eventAt j₂ with
                | inr _ => rw [hj2] at hdmb; exact False.elim hdmb
                | inl s₂ =>
                  rcases s₂ with ⟨act₂, q₂ | q₂⟩
                  · rw [hj2] at hdmb
                    have hq₂ : p₂ = q₂ := by
                      have h1p : (.inl p₁ : Proc nS₁ nE₁ 0) = w₁.domProc (.inl j₁) := by
                        simp [DataWord.domProc_inl, hej1]
                      simpa [DataWord.domProc_inl, hj2] using hpf.mp h1p
                    subst hq₂; rw [← hdmb.1] at hj2; exact ⟨j₂, h2y, hj2⟩
                  · exact Fin.elim0 q₂
            · rintro ⟨j₂, h2j, hej2⟩
              rw [h2y, Option.some.injEq] at h2j; subst h2j
              cases b₁ with
              | inr _ => simp [DomMatch] at hdmb
              | inl j₁ =>
                unfold DomMatch at hdmb; dsimp only at hdmb; rw [hej2] at hdmb
                cases hj1 : w₁.eventAt j₁ with
                | inr _ => rw [hj1] at hdmb; simp at hdmb
                | inl s₁' =>
                  rcases s₁' with ⟨act₂, q₁ | q₁⟩
                  · rw [hj1] at hdmb
                    have hq₁ : p₁ = q₁ := by
                      have h2p : (.inl p₂ : Proc nS₂ nE₂ 0) = w₂.domProc (.inl j₂) := by
                        simp [DataWord.domProc_inl, hej2]
                      simpa [DataWord.domProc_inl, hj1] using hpf.mpr h2p
                    subst hq₁; rw [hdmb.1] at hj1; exact ⟨j₁, h1y, hj1⟩
                  · exact Fin.elim0 q₁
          let f₁ : {y // y ∈ F} → w₁.Pos := fun y => (Finset.mem_filter.mp y.2).2.choose
          let f₂ : {y // y ∈ F} → w₂.Pos := fun y =>
            ((hF_iff y.1 (Finset.mem_filter.mp y.2).1).mp y.2).choose
          let S₁ : Finset w₁.Pos := F.attach.image f₁
          let S₂ : Finset w₂.Pos := F.attach.image f₂
          have hS_eq : S₁.card = S₂.card := by
            refine card_image_eq_of_kernel_iff F.attach f₁ f₂ fun y₁ _ y₂ _ => ?_
            have h1a := (Finset.mem_filter.mp y₁.2).2.choose_spec.1
            have h1b := (Finset.mem_filter.mp y₂.2).2.choose_spec.1
            have h2a := ((hF_iff y₁.1 (Finset.mem_filter.mp y₁.2).1).mp y₁.2).choose_spec.1
            have h2b := ((hF_iff y₂.1 (Finset.mem_filter.mp y₂.2).1).mp y₂.2).choose_spec.1
            have hrel := (hinv.2 y₁.1 (Finset.mem_filter.mp y₁.2).1
              y₂.1 (Finset.mem_filter.mp y₂.2).1 _ _ _ _ h1a h1b h2a h2b).1
            simpa [f₁, f₂] using hrel
          have hS₁_le : S₁.card ≤ vars.card :=
            Finset.card_image_le.trans (Finset.card_attach.le.trans (Finset.card_filter_le _ _))
          have hi₁_not : i₁ ∉ S₁ := by
            intro hm
            obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp hm
            have h1y : v₁ y.1 = some (.inl i₁) := hfy ▸ (Finset.mem_filter.mp y.2).2.choose_spec.1
            exact hfresh_ne y.1 (Finset.mem_filter.mp y.2).1 (.inl i₁) h1y rfl
          have hcard_lt : S₂.card < (procLocS w₂ B p₂ act₁).val := by
            rw [← hlocEq, ← hS_eq]
            have hle : S₁.card + 1 ≤ (procLocS w₁ B p₁ act₁).val := by
              rw [procLocS_apply, le_cappedCard_iff (by omega)]
              refine ⟨insert i₁ S₁, by rw [Finset.card_insert_of_notMem hi₁_not], fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact he1
              · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj'
                exact (Finset.mem_filter.mp y.2).2.choose_spec.2
            omega
          obtain ⟨i₂, he2, hi₂_not⟩ := exists_fresh_of_lt_cappedCard hcard_lt
          refine ⟨.inl i₂, finishSameProc (.inl i₂) ?_ ?_ ?_⟩
          · unfold DomMatch; dsimp only; rw [he1, he2]; exact ⟨rfl, hlocEq⟩
          · simp [DataWord.domProc_inl, he2, hp₂]
          · intro y hy b₂ h2y heq; subst heq; apply hi₂_not
            have hyF : y ∈ F := (hF_iff y hy).mpr ⟨i₂, h2y, he2⟩
            refine Finset.mem_image.mpr ⟨⟨y, hyF⟩, Finset.mem_attach _ _, ?_⟩
            have hcho := ((hF_iff y hy).mp hyF).choose_spec.1
            exact Sum.inl.inj (Option.some.inj (h2y.symm.trans hcho)).symm
        · exact Fin.elim0 p₁
      | inr e₁ =>
        rcases e₁ with ⟨act₁, p₁ | p₁⟩
        · have ha₁_p : w₁.domProc a₁ = .inr (.inl p₁) := by
            simpa [DataWord.domProc_inl, he1] using hpeq.symm
          obtain ⟨p₂, hp₂, hlocEq⟩ := domMatch_proc_locE hdm₀ ha₁_p
          let F := vars.filter fun y =>
            ∃ j₁ : w₁.Pos, v₁ y = some (.inl j₁) ∧ w₁.eventAt j₁ = .inr (act₁, .inl p₁)
          have hF_iff : ∀ y ∈ vars, y ∈ F ↔
              ∃ j₂ : w₂.Pos, v₂ y = some (.inl j₂) ∧ w₂.eventAt j₂ = .inr (act₁, .inl p₂) := by
            intro y hy
            simp only [F, Finset.mem_filter, hy, true_and]
            obtain ⟨b₁, b₂, h1y, h2y, hdmb⟩ := hinv.1 y hy
            have hpf := (hinv.2 x₀ hx₀ y hy a₁ b₁ a₂ b₂ h1x₀ h1y h2x₀ h2y).2
            rw [ha₁_p, hp₂] at hpf
            constructor
            · rintro ⟨j₁, h1j, hej1⟩
              rw [h1y, Option.some.injEq] at h1j; subst h1j
              cases b₂ with
              | inr _ => exact False.elim hdmb
              | inl j₂ =>
                unfold DomMatch at hdmb; dsimp only at hdmb; rw [hej1] at hdmb
                cases hj2 : w₂.eventAt j₂ with
                | inl _ => rw [hj2] at hdmb; exact False.elim hdmb
                | inr s₂ =>
                  rcases s₂ with ⟨act₂, q₂ | q₂⟩
                  · rw [hj2] at hdmb
                    have hq₂ : p₂ = q₂ := by
                      have h1p : (.inr (.inl p₁) : Proc nS₁ nE₁ 0) = w₁.domProc (.inl j₁) := by
                        simp [DataWord.domProc_inl, hej1]
                      simpa [DataWord.domProc_inl, hj2] using hpf.mp h1p
                    subst hq₂; rw [← hdmb.1] at hj2; exact ⟨j₂, h2y, hj2⟩
                  · exact Fin.elim0 q₂
            · rintro ⟨j₂, h2j, hej2⟩
              rw [h2y, Option.some.injEq] at h2j; subst h2j
              cases b₁ with
              | inr _ => simp [DomMatch] at hdmb
              | inl j₁ =>
                unfold DomMatch at hdmb; dsimp only at hdmb; rw [hej2] at hdmb
                cases hj1 : w₁.eventAt j₁ with
                | inl _ => rw [hj1] at hdmb; simp at hdmb
                | inr s₁' =>
                  rcases s₁' with ⟨act₂, q₁ | q₁⟩
                  · rw [hj1] at hdmb
                    have hq₁ : p₁ = q₁ := by
                      have h2p : (.inr (.inl p₂) : Proc nS₂ nE₂ 0) = w₂.domProc (.inl j₂) := by
                        simp [DataWord.domProc_inl, hej2]
                      simpa [DataWord.domProc_inl, hj1] using hpf.mpr h2p
                    subst hq₁; rw [hdmb.1] at hj1; exact ⟨j₁, h1y, hj1⟩
                  · exact Fin.elim0 q₁
          let f₁ : {y // y ∈ F} → w₁.Pos := fun y => (Finset.mem_filter.mp y.2).2.choose
          let f₂ : {y // y ∈ F} → w₂.Pos := fun y =>
            ((hF_iff y.1 (Finset.mem_filter.mp y.2).1).mp y.2).choose
          let S₁ : Finset w₁.Pos := F.attach.image f₁
          let S₂ : Finset w₂.Pos := F.attach.image f₂
          have hS_eq : S₁.card = S₂.card := by
            refine card_image_eq_of_kernel_iff F.attach f₁ f₂ fun y₁ _ y₂ _ => ?_
            have h1a := (Finset.mem_filter.mp y₁.2).2.choose_spec.1
            have h1b := (Finset.mem_filter.mp y₂.2).2.choose_spec.1
            have h2a := ((hF_iff y₁.1 (Finset.mem_filter.mp y₁.2).1).mp y₁.2).choose_spec.1
            have h2b := ((hF_iff y₂.1 (Finset.mem_filter.mp y₂.2).1).mp y₂.2).choose_spec.1
            have hrel := (hinv.2 y₁.1 (Finset.mem_filter.mp y₁.2).1
              y₂.1 (Finset.mem_filter.mp y₂.2).1 _ _ _ _ h1a h1b h2a h2b).1
            simpa [f₁, f₂] using hrel
          have hS₁_le : S₁.card ≤ vars.card :=
            Finset.card_image_le.trans (Finset.card_attach.le.trans (Finset.card_filter_le _ _))
          have hi₁_not : i₁ ∉ S₁ := by
            intro hm
            obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp hm
            have h1y : v₁ y.1 = some (.inl i₁) := hfy ▸ (Finset.mem_filter.mp y.2).2.choose_spec.1
            exact hfresh_ne y.1 (Finset.mem_filter.mp y.2).1 (.inl i₁) h1y rfl
          have hcard_lt : S₂.card < (procLocE w₂ B p₂ act₁).val := by
            rw [← hlocEq, ← hS_eq]
            have hle : S₁.card + 1 ≤ (procLocE w₁ B p₁ act₁).val := by
              rw [procLocE_apply, le_cappedCard_iff (by omega)]
              refine ⟨insert i₁ S₁, by rw [Finset.card_insert_of_notMem hi₁_not], fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact he1
              · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj'
                exact (Finset.mem_filter.mp y.2).2.choose_spec.2
            omega
          obtain ⟨i₂, he2, hi₂_not⟩ := exists_fresh_of_lt_cappedCard hcard_lt
          refine ⟨.inl i₂, finishSameProc (.inl i₂) ?_ ?_ ?_⟩
          · unfold DomMatch; dsimp only; rw [he1, he2]; exact ⟨rfl, hlocEq⟩
          · simp [DataWord.domProc_inl, he2, hp₂]
          · intro y hy b₂ h2y heq; subst heq; apply hi₂_not
            have hyF : y ∈ F := (hF_iff y hy).mpr ⟨i₂, h2y, he2⟩
            refine Finset.mem_image.mpr ⟨⟨y, hyF⟩, Finset.mem_attach _ _, ?_⟩
            have hcho := ((hF_iff y hy).mp hyF).choose_spec.1
            exact Sum.inl.inj (Option.some.inj (h2y.symm.trans hcho)).symm
        · exact Fin.elim0 p₁
  -- Case 3: `d₁` lies on an unpebbled process.
  push Not at hproc
  have finishFreshProc : ∀ d₂ : w₂.Dom, DomMatch w₁ w₂ B d₁ d₂ →
      (∀ y ∈ vars, ∀ b₂, v₂ y = some b₂ → w₂.domProc d₂ ≠ w₂.domProc b₂) →
      EFInv w₁ w₂ B (insert z vars) (Function.update v₁ z (some d₁))
        (Function.update v₂ z (some d₂)) := by
    intro d₂ hdm hfp2
    refine mkInv d₂ hdm fun y hy b₁ b₂ h1y h2y => ⟨?_, ?_⟩
    · exact ⟨fun h => absurd (congrArg w₁.domProc h) (hproc y hy b₁ h1y),
        fun h => absurd (congrArg w₂.domProc h) (hfp2 y hy b₂ h2y)⟩
    · exact ⟨fun h => absurd h (hproc y hy b₁ h1y), fun h => absurd h (hfp2 y hy b₂ h2y)⟩
  have pickFreshS : ∀ p₁ : Fin nS₁, w₁.domProc d₁ = .inl p₁ →
      ∃ p₂ : Fin nS₂, procLocS w₁ B p₁ = procLocS w₂ B p₂ ∧
        ∀ y ∈ vars, ∀ b₂, v₂ y = some b₂ → w₂.domProc b₂ ≠ .inl p₂ := by
    intro p₁ hp₁
    let l := procLocS w₁ B p₁
    let F := vars.filter fun y => ∃ b₁, v₁ y = some b₁ ∧
      ∃ q : Fin nS₁, w₁.domProc b₁ = .inl q ∧ procLocS w₁ B q = l
    have hF_iff : ∀ y ∈ vars, y ∈ F ↔ ∃ b₂, v₂ y = some b₂ ∧
        ∃ q : Fin nS₂, w₂.domProc b₂ = .inl q ∧ procLocS w₂ B q = l := by
      intro y hy
      simp only [F, Finset.mem_filter, hy, true_and]
      obtain ⟨b₁, b₂, h1y, h2y, hdmb⟩ := hinv.1 y hy
      constructor
      · rintro ⟨b₁', h1', q₁, hq₁, hl₁⟩
        rw [h1y, Option.some.injEq] at h1'; subst h1'
        obtain ⟨q₂, hq₂, hloc⟩ := domMatch_proc_locS hdmb hq₁
        exact ⟨b₂, h2y, q₂, hq₂, hloc.symm.trans hl₁⟩
      · rintro ⟨b₂', h2', q₂, hq₂, hl₂⟩
        rw [h2y, Option.some.injEq] at h2'; subst h2'
        obtain ⟨q₁, hq₁, hloc⟩ := domMatch_proc_locS (domMatch_symm hdmb) hq₂
        exact ⟨b₁, h1y, q₁, hq₁, hloc.symm.trans hl₂⟩
    let f₁ : {y // y ∈ F} → Fin nS₁ := fun y => (Finset.mem_filter.mp y.2).2.choose_spec.2.choose
    let f₂ : {y // y ∈ F} → Fin nS₂ := fun y =>
      ((hF_iff y.1 (Finset.mem_filter.mp y.2).1).mp y.2).choose_spec.2.choose
    let U₁ : Finset (Fin nS₁) := F.attach.image f₁
    let U₂ : Finset (Fin nS₂) := F.attach.image f₂
    have hU_eq : U₁.card = U₂.card := by
      refine card_image_eq_of_kernel_iff F.attach f₁ f₂ fun y₁ _ y₂ _ => ?_
      have hs₁ := (Finset.mem_filter.mp y₁.2).2.choose_spec
      have hs₂ := (Finset.mem_filter.mp y₂.2).2.choose_spec
      have ht₁ := ((hF_iff y₁.1 (Finset.mem_filter.mp y₁.2).1).mp y₁.2).choose_spec
      have ht₂ := ((hF_iff y₂.1 (Finset.mem_filter.mp y₂.2).1).mp y₂.2).choose_spec
      have hrel := (hinv.2 y₁.1 (Finset.mem_filter.mp y₁.2).1
        y₂.1 (Finset.mem_filter.mp y₂.2).1 _ _ _ _ hs₁.1 hs₂.1 ht₁.1 ht₂.1).2
      rw [hs₁.2.choose_spec.1, hs₂.2.choose_spec.1, ht₁.2.choose_spec.1,
        ht₂.2.choose_spec.1] at hrel
      simpa [f₁, f₂] using hrel
    have hU₁_le : U₁.card ≤ vars.card :=
      Finset.card_image_le.trans (Finset.card_attach.le.trans (Finset.card_filter_le _ _))
    have hp₁_not : p₁ ∉ U₁ := by
      intro hm
      obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp hm
      have hs := (Finset.mem_filter.mp y.2).2.choose_spec
      have hp1y : w₁.domProc (Finset.mem_filter.mp y.2).2.choose = .inl p₁ :=
        hfy ▸ hs.2.choose_spec.1
      exact hproc y.1 (Finset.mem_filter.mp y.2).1 _ hs.1 (hp₁.trans hp1y.symm)
    have hcard₁ : U₁.card + 1 ≤ wordConfS w₁ B l := by
      rw [← Finset.card_insert_of_notMem hp₁_not, wordConfS_eq_hist, hist_apply]
      refine Finset.card_le_card fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rfl
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq'
        exact (Finset.mem_filter.mp y.2).2.choose_spec.2.choose_spec.2
    have hcard₂ : U₂.card < wordConfS w₂ B l := by have := confEqMod_iff.mp hS l; omega
    have hne : ((Finset.univ.filter fun q : Fin nS₂ => procLocS w₂ B q = l) \ U₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [← hist_apply, ← wordConfS_eq_hist] at hle
      omega
    obtain ⟨p₂, hp₂⟩ := hne
    obtain ⟨hp₂l, hp₂not⟩ := Finset.mem_sdiff.mp hp₂
    have hloc₂ : procLocS w₂ B p₂ = l := (Finset.mem_filter.mp hp₂l).2
    refine ⟨p₂, hloc₂.symm, fun y hy b₂ h2y hbp => ?_⟩
    apply hp₂not
    have hyF : y ∈ F := (hF_iff y hy).mpr ⟨b₂, h2y, p₂, hbp, hloc₂⟩
    refine Finset.mem_image.mpr ⟨⟨y, hyF⟩, Finset.mem_attach _ _, ?_⟩
    have ht := ((hF_iff y hy).mp hyF).choose_spec
    have h1 := Option.some.inj (h2y.symm.trans ht.1)
    have h2' : w₂.domProc b₂ = .inl (f₂ ⟨y, hyF⟩) :=
      (congrArg w₂.domProc h1).trans ht.2.choose_spec.1
    rw [hbp] at h2'
    exact Sum.inl.inj h2'.symm
  have pickFreshE : ∀ p₁ : Fin nE₁, w₁.domProc d₁ = .inr (.inl p₁) →
      ∃ p₂ : Fin nE₂, procLocE w₁ B p₁ = procLocE w₂ B p₂ ∧
        ∀ y ∈ vars, ∀ b₂, v₂ y = some b₂ → w₂.domProc b₂ ≠ .inr (.inl p₂) := by
    intro p₁ hp₁
    let l := procLocE w₁ B p₁
    let F := vars.filter fun y => ∃ b₁, v₁ y = some b₁ ∧
      ∃ q : Fin nE₁, w₁.domProc b₁ = .inr (.inl q) ∧ procLocE w₁ B q = l
    have hF_iff : ∀ y ∈ vars, y ∈ F ↔ ∃ b₂, v₂ y = some b₂ ∧
        ∃ q : Fin nE₂, w₂.domProc b₂ = .inr (.inl q) ∧ procLocE w₂ B q = l := by
      intro y hy
      simp only [F, Finset.mem_filter, hy, true_and]
      obtain ⟨b₁, b₂, h1y, h2y, hdmb⟩ := hinv.1 y hy
      constructor
      · rintro ⟨b₁', h1', q₁, hq₁, hl₁⟩
        rw [h1y, Option.some.injEq] at h1'; subst h1'
        obtain ⟨q₂, hq₂, hloc⟩ := domMatch_proc_locE hdmb hq₁
        exact ⟨b₂, h2y, q₂, hq₂, hloc.symm.trans hl₁⟩
      · rintro ⟨b₂', h2', q₂, hq₂, hl₂⟩
        rw [h2y, Option.some.injEq] at h2'; subst h2'
        obtain ⟨q₁, hq₁, hloc⟩ := domMatch_proc_locE (domMatch_symm hdmb) hq₂
        exact ⟨b₁, h1y, q₁, hq₁, hloc.symm.trans hl₂⟩
    let f₁ : {y // y ∈ F} → Fin nE₁ := fun y => (Finset.mem_filter.mp y.2).2.choose_spec.2.choose
    let f₂ : {y // y ∈ F} → Fin nE₂ := fun y =>
      ((hF_iff y.1 (Finset.mem_filter.mp y.2).1).mp y.2).choose_spec.2.choose
    let U₁ : Finset (Fin nE₁) := F.attach.image f₁
    let U₂ : Finset (Fin nE₂) := F.attach.image f₂
    have hU_eq : U₁.card = U₂.card := by
      refine card_image_eq_of_kernel_iff F.attach f₁ f₂ fun y₁ _ y₂ _ => ?_
      have hs₁ := (Finset.mem_filter.mp y₁.2).2.choose_spec
      have hs₂ := (Finset.mem_filter.mp y₂.2).2.choose_spec
      have ht₁ := ((hF_iff y₁.1 (Finset.mem_filter.mp y₁.2).1).mp y₁.2).choose_spec
      have ht₂ := ((hF_iff y₂.1 (Finset.mem_filter.mp y₂.2).1).mp y₂.2).choose_spec
      have hrel := (hinv.2 y₁.1 (Finset.mem_filter.mp y₁.2).1
        y₂.1 (Finset.mem_filter.mp y₂.2).1 _ _ _ _ hs₁.1 hs₂.1 ht₁.1 ht₂.1).2
      rw [hs₁.2.choose_spec.1, hs₂.2.choose_spec.1, ht₁.2.choose_spec.1,
        ht₂.2.choose_spec.1] at hrel
      simpa [f₁, f₂] using hrel
    have hU₁_le : U₁.card ≤ vars.card :=
      Finset.card_image_le.trans (Finset.card_attach.le.trans (Finset.card_filter_le _ _))
    have hp₁_not : p₁ ∉ U₁ := by
      intro hm
      obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp hm
      have hs := (Finset.mem_filter.mp y.2).2.choose_spec
      have hp1y : w₁.domProc (Finset.mem_filter.mp y.2).2.choose = .inr (.inl p₁) :=
        hfy ▸ hs.2.choose_spec.1
      exact hproc y.1 (Finset.mem_filter.mp y.2).1 _ hs.1 (hp₁.trans hp1y.symm)
    have hcard₁ : U₁.card + 1 ≤ wordConfE w₁ B l := by
      rw [← Finset.card_insert_of_notMem hp₁_not, wordConfE_eq_hist, hist_apply]
      refine Finset.card_le_card fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rfl
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq'
        exact (Finset.mem_filter.mp y.2).2.choose_spec.2.choose_spec.2
    have hcard₂ : U₂.card < wordConfE w₂ B l := by have := confEqMod_iff.mp hE l; omega
    have hne : ((Finset.univ.filter fun q : Fin nE₂ => procLocE w₂ B q = l) \ U₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [← hist_apply, ← wordConfE_eq_hist] at hle
      omega
    obtain ⟨p₂, hp₂⟩ := hne
    obtain ⟨hp₂l, hp₂not⟩ := Finset.mem_sdiff.mp hp₂
    have hloc₂ : procLocE w₂ B p₂ = l := (Finset.mem_filter.mp hp₂l).2
    refine ⟨p₂, hloc₂.symm, fun y hy b₂ h2y hbp => ?_⟩
    apply hp₂not
    have hyF : y ∈ F := (hF_iff y hy).mpr ⟨b₂, h2y, p₂, hbp, hloc₂⟩
    refine Finset.mem_image.mpr ⟨⟨y, hyF⟩, Finset.mem_attach _ _, ?_⟩
    have ht := ((hF_iff y hy).mp hyF).choose_spec
    have h1 := Option.some.inj (h2y.symm.trans ht.1)
    have h2' : w₂.domProc b₂ = .inr (.inl (f₂ ⟨y, hyF⟩)) :=
      (congrArg w₂.domProc h1).trans ht.2.choose_spec.1
    rw [hbp] at h2'
    exact Sum.inl.inj (Sum.inr.inj h2'.symm)
  -- Pick `d₂` on the fresh process `p₂`.
  cases d₁ with
  | inr p₁ =>
    rcases p₁ with p₁ | (p₁ | p₁)
    · obtain ⟨p₂, hloc, hfp⟩ := pickFreshS p₁ (DataWord.domProc_inr _)
      exact ⟨.inr (.inl p₂), finishFreshProc (.inr (.inl p₂)) hloc
        (fun y hy b₂ h2y h => hfp y hy b₂ h2y (h.symm.trans (DataWord.domProc_inr _)))⟩
    · obtain ⟨p₂, hloc, hfp⟩ := pickFreshE p₁ (DataWord.domProc_inr _)
      exact ⟨.inr (.inr (.inl p₂)), finishFreshProc (.inr (.inr (.inl p₂))) hloc
        (fun y hy b₂ h2y h => hfp y hy b₂ h2y (h.symm.trans (DataWord.domProc_inr _)))⟩
    · exact Fin.elim0 p₁
  | inl i₁ =>
    cases he1 : w₁.eventAt i₁ with
    | inl s₁ =>
      rcases s₁ with ⟨act₁, p₁ | p₁⟩
      · obtain ⟨p₂, hloc, hfp⟩ := pickFreshS p₁ (by simp [DataWord.domProc_inl, he1])
        have hpos : 0 < (procLocS w₂ B p₂ act₁).val := by
          rw [← hloc, procLocS_apply]
          have h1 : 1 ≤ (cappedCard B fun i : w₁.Pos =>
              w₁.eventAt i = .inl (act₁, .inl p₁)).val := by
            rw [le_cappedCard_iff (by omega)]
            exact ⟨{i₁}, rfl, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact he1⟩
          omega
        obtain ⟨i₂, he2, _⟩ :=
          exists_fresh_of_lt_cappedCard (used := ∅) (by simpa [procLocS_apply] using hpos)
        refine ⟨.inl i₂, finishFreshProc (.inl i₂) ?_ fun y hy b₂ h2y h => ?_⟩
        · unfold DomMatch; dsimp only; rw [he1, he2]; exact ⟨rfl, hloc⟩
        · exact hfp y hy b₂ h2y (by simpa [DataWord.domProc_inl, he2] using h.symm)
      · exact Fin.elim0 p₁
    | inr e₁ =>
      rcases e₁ with ⟨act₁, p₁ | p₁⟩
      · obtain ⟨p₂, hloc, hfp⟩ := pickFreshE p₁ (by simp [DataWord.domProc_inl, he1])
        have hpos : 0 < (procLocE w₂ B p₂ act₁).val := by
          rw [← hloc, procLocE_apply]
          have h1 : 1 ≤ (cappedCard B fun i : w₁.Pos =>
              w₁.eventAt i = .inr (act₁, .inl p₁)).val := by
            rw [le_cappedCard_iff (by omega)]
            exact ⟨{i₁}, rfl, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact he1⟩
          omega
        obtain ⟨i₂, he2, _⟩ :=
          exists_fresh_of_lt_cappedCard (used := ∅) (by simpa [procLocE_apply] using hpos)
        refine ⟨.inl i₂, finishFreshProc (.inl i₂) ?_ fun y hy b₂ h2y h => ?_⟩
        · unfold DomMatch; dsimp only; rw [he1, he2]; exact ⟨rfl, hloc⟩
        · exact hfp y hy b₂ h2y (by simpa [DataWord.domProc_inl, he2] using h.symm)
      · exact Fin.elim0 p₁

private lemma ef_realizeOpt_iff {aS aE nS₁ nE₁ nS₂ nE₂ B : ℕ}
    (w₁ : DataWord aS aE nS₁ nE₁ 0) (w₂ : DataWord aS aE nS₂ nE₂ 0)
    (hS : ConfEqMod B (wordConfS w₁ B) (wordConfS w₂ B))
    (hE : ConfEqMod B (wordConfE w₁ B) (wordConfE w₂ B)) :
    ∀ (φ : RawFormula) (vars : Finset ℕ) (v₁ : ℕ → Option w₁.Dom) (v₂ : ℕ → Option w₂.Dom),
      (∀ a ∈ φ.atoms, a ∈ vocabSet aS aE false false) →
      (∀ x ∈ φ.freeVars, x ∈ vars) →
      vars.card + φ.quantifierDepth ≤ B →
      EFInv w₁ w₂ B vars v₁ v₂ →
      (realizeOpt w₁.interp φ v₁ ↔ realizeOpt w₂.interp φ v₂)
  | .falsum, _, _, _, _, _, _, _ => by simp [realizeOpt_falsum]
  | .equal x y, vars, v₁, v₂, _, hfv, _, hinv => by
    have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
    have hy : y ∈ vars := hfv y (by simp [RawFormula.freeVars])
    obtain ⟨d₁, d₂, h1x, h2x, _⟩ := hinv.1 x hx
    obtain ⟨d₁', d₂', h1y, h2y, _⟩ := hinv.1 y hy
    have heq := (hinv.2 x hx y hy d₁ d₁' d₂ d₂' h1x h1y h2x h2y).1
    simp only [realizeOpt_equal, h1x, h1y, h2x, h2y, Option.some.injEq]
    exact ⟨fun ⟨_, _, h1, h2, h3⟩ => ⟨d₂, d₂', rfl, rfl, heq.mp (h1 ▸ h2 ▸ h3)⟩,
      fun ⟨_, _, h1, h2, h3⟩ => ⟨d₁, d₁', rfl, rfl, heq.mpr (h1 ▸ h2 ▸ h3)⟩⟩
  | .rel r args, vars, v₁, v₂, hat, hfv, _, hinv => by
    have hmem := mem_vocabSet_foeq_iff.mp (hat (r, args.length) (by simp [RawFormula.atoms]))
    rcases hmem with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ |
        ⟨hlen, h6, hmod, _⟩ | ⟨hlen, h6, hmod, _⟩
    · rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
      have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
      have hy : y ∈ vars := hfv y (by simp [RawFormula.freeVars])
      obtain ⟨d₁, d₂, h1x, h2x, _⟩ := hinv.1 x hx
      obtain ⟨d₁', d₂', h1y, h2y, _⟩ := hinv.1 y hy
      have hsim := (hinv.2 x hx y hy d₁ d₁' d₂ d₂' h1x h1y h2x h2y).2
      simp only [realizeOpt_rel, List.map_cons, List.map_nil, h1x, h1y, h2x, h2y]
      constructor
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        rcases hms with ⟨rfl, rfl⟩
        rw [DataWord.interp_sim] at hI
        exact ⟨[d₂, d₂'], rfl, (DataWord.interp_sim w₂ d₂ d₂').mpr (hsim.mp hI)⟩
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        rcases hms with ⟨rfl, rfl⟩
        rw [DataWord.interp_sim] at hI
        exact ⟨[d₁, d₁'], rfl, (DataWord.interp_sim w₁ d₁ d₁').mpr (hsim.mpr hI)⟩
    · rcases args with _ | ⟨x, _ | _⟩ <;> simp at hlen
      have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
      obtain ⟨d₁, d₂, h1x, h2x, hdm⟩ := hinv.1 x hx
      simp only [realizeOpt_rel, List.map_cons, List.map_nil, h1x, h2x]
      have hiff : w₁.interp DataWord.relProcS [d₁] ↔ w₂.interp DataWord.relProcS [d₂] := by
        rw [DataWord.interp_procS, DataWord.interp_procS]
        rcases d₁ with _ | (p₁ | (p₁ | p₁)) <;> rcases d₂ with _ | (p₂ | (p₂ | p₂)) <;>
          simp [DomMatch] at hdm ⊢
      constructor
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₂], rfl, hiff.mp hI⟩
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₁], rfl, hiff.mpr hI⟩
    · rcases args with _ | ⟨x, _ | _⟩ <;> simp at hlen
      have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
      obtain ⟨d₁, d₂, h1x, h2x, hdm⟩ := hinv.1 x hx
      simp only [realizeOpt_rel, List.map_cons, List.map_nil, h1x, h2x]
      have hiff : w₁.interp DataWord.relProcE [d₁] ↔ w₂.interp DataWord.relProcE [d₂] := by
        rw [DataWord.interp_procE, DataWord.interp_procE]
        rcases d₁ with _ | (p₁ | (p₁ | p₁)) <;> rcases d₂ with _ | (p₂ | (p₂ | p₂)) <;>
          simp [DomMatch] at hdm ⊢
      constructor
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₂], rfl, hiff.mp hI⟩
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₁], rfl, hiff.mpr hI⟩
    · rcases args with _ | ⟨x, _ | _⟩ <;> simp at hlen
      have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
      obtain ⟨d₁, d₂, h1x, h2x, _⟩ := hinv.1 x hx
      simp only [realizeOpt_rel, List.map_cons, List.map_nil, h1x, h2x]
      constructor
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; rw [DataWord.interp_procSE] at hI; obtain ⟨p, _⟩ := hI; exact Fin.elim0 p
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; rw [DataWord.interp_procSE] at hI; obtain ⟨p, _⟩ := hI; exact Fin.elim0 p
    · rcases args with _ | ⟨x, _ | _⟩ <;> simp at hlen
      generalize hact : (r - 6) / 2 = act
      have hr : r = DataWord.relActS act := by rw [DataWord.relActS_eq]; omega
      subst hr
      have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
      obtain ⟨d₁, d₂, h1x, h2x, hdm⟩ := hinv.1 x hx
      simp only [realizeOpt_rel, List.map_cons, List.map_nil, h1x, h2x]
      have hiff : w₁.interp (DataWord.relActS act) [d₁] ↔
          w₂.interp (DataWord.relActS act) [d₂] := by
        rw [DataWord.interp_actS, DataWord.interp_actS]
        cases d₁ <;> cases d₂ <;> try exact False.elim hdm
        · rename_i i₁ i₂
          unfold DomMatch at hdm; dsimp only at hdm
          cases h1 : w₁.eventAt i₁ with
          | inl s₁ =>
            cases h2 : w₂.eventAt i₂ with
            | inl s₂ =>
              rcases s₁ with ⟨a₁, p₁ | p₁⟩
              · rcases s₂ with ⟨a₂, p₂ | p₂⟩
                · rw [h1, h2] at hdm; simp [h1, h2, hdm.1]
                · exact Fin.elim0 p₂
              · exact Fin.elim0 p₁
            | inr _ => rw [h1, h2] at hdm; simp at hdm
          | inr _ =>
            cases h2 : w₂.eventAt i₂ with
            | inl _ => rw [h1, h2] at hdm; simp at hdm
            | inr _ => simp [h1, h2]
        · simp [DomMatch] at hdm
        · simp
      constructor
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₂], rfl, hiff.mp hI⟩
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₁], rfl, hiff.mpr hI⟩
    · rcases args with _ | ⟨x, _ | _⟩ <;> simp at hlen
      generalize hact : (r - 6) / 2 = act
      have hr : r = DataWord.relActE act := by rw [DataWord.relActE_eq]; omega
      subst hr
      have hx : x ∈ vars := hfv x (by simp [RawFormula.freeVars])
      obtain ⟨d₁, d₂, h1x, h2x, hdm⟩ := hinv.1 x hx
      simp only [realizeOpt_rel, List.map_cons, List.map_nil, h1x, h2x]
      have hiff : w₁.interp (DataWord.relActE act) [d₁] ↔
          w₂.interp (DataWord.relActE act) [d₂] := by
        rw [DataWord.interp_actE, DataWord.interp_actE]
        cases d₁ <;> cases d₂ <;> try exact False.elim hdm
        · rename_i i₁ i₂
          unfold DomMatch at hdm; dsimp only at hdm
          cases h1 : w₁.eventAt i₁ with
          | inl _ =>
            cases h2 : w₂.eventAt i₂ with
            | inl _ => simp [h1, h2]
            | inr _ => rw [h1, h2] at hdm; simp at hdm
          | inr e₁ =>
            cases h2 : w₂.eventAt i₂ with
            | inl _ => rw [h1, h2] at hdm; simp at hdm
            | inr e₂ =>
              rcases e₁ with ⟨a₁, p₁ | p₁⟩
              · rcases e₂ with ⟨a₂, p₂ | p₂⟩
                · rw [h1, h2] at hdm; simp [h1, h2, hdm.1]
                · exact Fin.elim0 p₂
              · exact Fin.elim0 p₁
        · simp [DomMatch] at hdm
        · simp
      constructor
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₂], rfl, hiff.mp hI⟩
      · rintro ⟨ms, hms, hI⟩
        rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
          List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
        subst hms; exact ⟨[d₁], rfl, hiff.mpr hI⟩
  | .imp φ ψ, vars, v₁, v₂, hat, hfv, hbd, hinv => by
    have h1 := ef_realizeOpt_iff w₁ w₂ hS hE φ vars v₁ v₂
      (fun a ha => hat a (List.mem_append_left _ ha))
      (fun x hx => hfv x (List.mem_append_left _ hx))
      (by simp only [RawFormula.quantifierDepth] at hbd; omega) hinv
    have h2 := ef_realizeOpt_iff w₁ w₂ hS hE ψ vars v₁ v₂
      (fun a ha => hat a (List.mem_append_right _ ha))
      (fun x hx => hfv x (List.mem_append_right _ hx))
      (by simp only [RawFormula.quantifierDepth] at hbd; omega) hinv
    simp only [realizeOpt_imp, h1, h2]
  | .all x φ, vars, v₁, v₂, hat, hfv, hbd, hinv => by
    simp only [RawFormula.quantifierDepth] at hbd
    have hcard : vars.card < B := by omega
    have hcard_ins : (insert x vars).card + φ.quantifierDepth ≤ B := by
      have := Finset.card_insert_le x vars; omega
    have hfv' : ∀ y ∈ φ.freeVars, y ∈ insert x vars := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hfv y (RawFormula.mem_freeVars_all.2 ⟨hy, hyx⟩))
    simp only [realizeOpt_all]
    constructor
    · intro hall d₂
      obtain ⟨d₁, hinv'⟩ := ef_step_forth w₂ w₁ hS.symm hE.symm (efInv_symm hinv) hcard x d₂
      exact (ef_realizeOpt_iff w₁ w₂ hS hE φ (insert x vars) _ _ hat hfv' hcard_ins
        (efInv_symm hinv')).mp (hall d₁)
    · intro hall d₁
      obtain ⟨d₂, hinv'⟩ := ef_step_forth w₁ w₂ hS hE hinv hcard x d₁
      exact (ef_realizeOpt_iff w₁ w₂ hS hE φ (insert x vars) _ _ hat hfv' hcard_ins
        hinv').mpr (hall d₂)

/-- **Ehrenfeucht–Fraïssé theorem for `FO[~]`**: two partitioned data words whose System and
Environment location histograms agree modulo `B = φ.quantifierDepth` satisfy the same `FO[~]`
sentences of quantifier depth `≤ B`. -/
theorem foeq_models_congr {aS aE nS₁ nE₁ nS₂ nE₂ : ℕ}
    (w₁ : DataWord aS aE nS₁ nE₁ 0) (w₂ : DataWord aS aE nS₂ nE₂ 0)
    {φ : RawFormula} (hφ : IsFOeq aS aE φ)
    (hS : ConfEqMod φ.quantifierDepth (wordConfS w₁ φ.quantifierDepth)
      (wordConfS w₂ φ.quantifierDepth))
    (hE : ConfEqMod φ.quantifierDepth (wordConfE w₁ φ.quantifierDepth)
      (wordConfE w₂ φ.quantifierDepth)) :
    w₁.Models φ ↔ w₂.Models φ := by
  rw [DataWord.models_iff, DataWord.models_iff]
  refine ef_realizeOpt_iff w₁ w₂ hS hE φ ∅ (fun _ => none) (fun _ => none) hφ.atoms_subset ?_
    (by simp) ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  intro x hx
  have hs := hφ.isSentence
  rw [RawFormula.IsSentence] at hs
  rw [hs] at hx
  cases hx

/-! ### Canonical finite data word and parametrised vector game `gameOfFormula` -/

private lemma card_fin_filter_eq_countP {α : Type*} (L : List α) (P : α → Bool) :
    (Finset.univ.filter fun i : Fin L.length => P L[i.val] = true).card = L.countP P := by
  have h1 : (Finset.univ.filter fun i : Fin L.length => P L[i.val] = true).card =
      ((List.finRange L.length).filter fun i => P L[i.val]).length := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
    congr 1; ext i; simp
  rw [h1, List.countP_eq_length_filter]
  have h2 : (List.finRange L.length).map (fun i : Fin L.length => L[i.val]) = L := by
    rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
  have h3 := List.filter_map (f := fun i : Fin L.length => L[i.val]) (p := P)
    (l := List.finRange L.length)
  calc
    ((List.finRange L.length).filter fun i => P L[i.val]).length
        = (((List.finRange L.length).filter fun i => P L[i.val]).map
            (fun i : Fin L.length => L[i.val])).length := (List.length_map _).symm
    _ = (((List.finRange L.length).map (fun i : Fin L.length => L[i.val])).filter P).length :=
          congrArg List.length h3.symm
    _ = (L.filter P).length := congrArg (fun l => (l.filter P).length) h2

/-- Event list underlying `canonWord`. -/
private noncomputable def canonEvents (aS aE B : ℕ)
    (cS : Loc aS B → Fin (B + 1)) (cE : Loc aE B → Fin (B + 1)) :
    List (Event aS aE (∑ l : Loc aS B, (cS l).val) (∑ l : Loc aE B, (cE l).val) 0) :=
  let listS : List (Loc aS B) :=
    (Finset.univ : Finset (Loc aS B)).toList.flatMap fun l => List.replicate (cS l).val l
  let listE : List (Loc aE B) :=
    (Finset.univ : Finset (Loc aE B)).toList.flatMap fun l => List.replicate (cE l).val l
  have hlenS : listS.length = ∑ l : Loc aS B, (cS l).val := by
    simp [listS, List.length_flatMap, Finset.sum_map_toList]
  have hlenE : listE.length = ∑ l : Loc aE B, (cE l).val := by
    simp [listE, List.length_flatMap, Finset.sum_map_toList]
  let eventsS : List (Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0) :=
    (List.finRange (∑ l, (cS l).val)).flatMap fun p =>
      let loc := listS[p.val]'(hlenS.symm ▸ p.isLt)
      (List.finRange aS).flatMap fun a =>
        List.replicate (loc a).val (.inl (a, .inl p))
  let eventsE : List (Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0) :=
    (List.finRange (∑ l, (cE l).val)).flatMap fun p =>
      let loc := listE[p.val]'(hlenE.symm ▸ p.isLt)
      (List.finRange aE).flatMap fun a =>
        List.replicate (loc a).val (.inr (a, .inl p))
  eventsS ++ eventsE

/-- Capped count of positions in a finite data word matching a decidable predicate on events. -/
private lemma cappedCard_fin_event {aS aE nS nE nSE : ℕ}
    (L : List (Event aS aE nS nE nSE)) (B : ℕ) (e : Event aS aE nS nE nSE) :
    (cappedCard B fun i : (DataWord.fin L).Pos => (DataWord.fin L).eventAt i = e).val =
      min B (L.countP fun x => decide (x = e)) := by
  dsimp only [DataWord.pos_fin]
  simp only [DataWord.eventAt_fin]
  rw [cappedCard_eq_min_card]
  congr 1
  have hc := card_fin_filter_eq_countP L (fun x => decide (x = e))
  simpa only [decide_eq_true_eq] using hc

/-- Canonical finite data word realizing a capped location histogram `(cS, cE)` with cap `B`. -/
noncomputable def canonWord (aS aE B : ℕ)
    (cS : Loc aS B → Fin (B + 1)) (cE : Loc aE B → Fin (B + 1)) :
    DataWord aS aE (∑ l : Loc aS B, (cS l).val) (∑ l : Loc aE B, (cE l).val) 0 :=
  .fin (canonEvents aS aE B cS cE)

theorem wordConfS_canonWord (aS aE B : ℕ)
    (cS : Loc aS B → Fin (B + 1)) (cE : Loc aE B → Fin (B + 1)) :
    wordConfS (canonWord aS aE B cS cE) B = fun l => (cS l).val := by
  classical
  let listS : List (Loc aS B) :=
    (Finset.univ : Finset (Loc aS B)).toList.flatMap fun l => List.replicate (cS l).val l
  have hlenS : listS.length = ∑ l : Loc aS B, (cS l).val := by
    simp [listS, List.length_flatMap, Finset.sum_map_toList]
  have hproc : ∀ p : Fin (∑ l, (cS l).val),
      procLocS (canonWord aS aE B cS cE) B p = listS[p.val]'(hlenS.symm ▸ p.isLt) := by
    intro p
    funext a
    apply Fin.ext
    rw [procLocS_apply, canonWord, cappedCard_fin_event]
    have hcount : (canonEvents aS aE B cS cE).countP
        (fun x => decide (x = Sum.inl (a, Sum.inl p))) =
        ((listS[p.val]'(hlenS.symm ▸ p.isLt)) a).val := by
      dsimp only [canonEvents]
      rw [List.countP_append]
      have hEzero : List.countP
          (fun x : Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0 =>
            decide (x = Sum.inl (a, Sum.inl p)))
          ((List.finRange (∑ l, (cE l).val)).flatMap fun q =>
            (List.finRange aE).flatMap fun b =>
              List.replicate ((((Finset.univ : Finset (Loc aE B)).toList.flatMap fun l =>
                List.replicate (cE l).val l)[q.val]'(by
                  simp [List.length_flatMap, Finset.sum_map_toList])) b).val
                (Sum.inr (b, Sum.inl q))) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [List.mem_flatMap, List.mem_replicate] at hx
        obtain ⟨_, _, _, _, _, rfl⟩ := hx
        simp
      rw [hEzero, add_zero, List.countP_flatMap]
      have hinner : ∀ q : Fin (∑ l, (cS l).val),
          ((List.finRange aS).flatMap fun b =>
            List.replicate (((listS[q.val]'(hlenS.symm ▸ q.isLt)) b).val)
              (Sum.inl (b, Sum.inl q) :
                Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0)).countP
              (fun x => decide (x = Sum.inl (a, Sum.inl p))) =
            if q = p then ((listS[p.val]'(hlenS.symm ▸ p.isLt)) a).val else 0 := by
        intro q
        rw [List.countP_flatMap]
        by_cases hqp : q = p
        · subst hqp
          rw [ite_eq_left rfl]
          have hsum : ((List.finRange aS).map fun b =>
              (List.replicate (((listS[q.val]'(hlenS.symm ▸ q.isLt)) b).val)
                (Sum.inl (b, Sum.inl q) :
                  Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0)).countP
                (fun x => decide (x = Sum.inl (a, Sum.inl q)))).sum =
              ∑ b : Fin aS, if b = a then ((listS[q.val]'(hlenS.symm ▸ q.isLt)) b).val else 0 := by
            rw [Fin.sum_univ_def]
            congr 1
            refine List.map_congr_left fun b _ => ?_
            rw [List.countP_replicate]
            by_cases hba : b = a <;> simp [hba]
          simp only [Function.comp_def]
          rw [hsum, Finset.sum_ite_eq' Finset.univ a]
          simp
        · rw [ite_eq_right hqp]
          refine List.sum_eq_zero fun n hn => ?_
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
          simp only [Function.comp_def, List.countP_replicate, decide_eq_true_eq]
          simp [hqp]
      have hmap : ((List.finRange (∑ l, (cS l).val)).map fun q =>
          ((List.finRange aS).flatMap fun b =>
            List.replicate (((listS[q.val]'(hlenS.symm ▸ q.isLt)) b).val)
              (Sum.inl (b, Sum.inl q) :
                Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0)).countP
              (fun x => decide (x = Sum.inl (a, Sum.inl p)))).sum =
          ∑ q : Fin (∑ l, (cS l).val),
            if q = p then ((listS[p.val]'(hlenS.symm ▸ p.isLt)) a).val else 0 := by
        rw [Fin.sum_univ_def]
        congr 1
        exact List.map_congr_left fun q _ => hinner q
      simp only [Function.comp_def]
      rw [hmap, Finset.sum_ite_eq' Finset.univ p]
      simp
    rw [hcount]
    exact Nat.min_eq_right (Nat.le_of_lt_succ ((listS[p.val]'(hlenS.symm ▸ p.isLt)) a).isLt)
  funext l
  rw [wordConfS_eq_hist, hist_apply]
  simp_rw [hproc]
  have hc := card_fin_filter_eq_countP listS (fun x => decide (x = l))
  simp only [decide_eq_true_eq] at hc
  have hcast : (Finset.univ.filter fun p : Fin (∑ l, (cS l).val) =>
      listS[p.val]'(hlenS.symm ▸ p.isLt) = l).card =
      (Finset.univ.filter fun p : Fin listS.length => listS[p.val] = l).card := by
    refine Finset.card_bij (fun p _ => ⟨p.val, hlenS.symm ▸ p.isLt⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro p hp
      refine ⟨⟨p.val, hlenS ▸ p.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  rw [hcast, hc]
  dsimp only [listS]
  rw [List.countP_flatMap]
  have hsum : ((Finset.univ : Finset (Loc aS B)).toList.map fun l' =>
      (List.replicate (cS l').val l').countP (fun x => decide (x = l))).sum =
      ∑ l' : Loc aS B, if l' = l then (cS l').val else 0 := by
    rw [← Finset.sum_map_toList]
    congr 1
    refine List.map_congr_left fun l' _ => ?_
    rw [List.countP_replicate]
    by_cases hll : l' = l <;> simp [hll]
  simp only [Function.comp_def]
  rw [hsum, Finset.sum_ite_eq' Finset.univ l]
  simp

theorem wordConfE_canonWord (aS aE B : ℕ)
    (cS : Loc aS B → Fin (B + 1)) (cE : Loc aE B → Fin (B + 1)) :
    wordConfE (canonWord aS aE B cS cE) B = fun l => (cE l).val := by
  classical
  let listE : List (Loc aE B) :=
    (Finset.univ : Finset (Loc aE B)).toList.flatMap fun l => List.replicate (cE l).val l
  have hlenE : listE.length = ∑ l : Loc aE B, (cE l).val := by
    simp [listE, List.length_flatMap, Finset.sum_map_toList]
  have hproc : ∀ p : Fin (∑ l, (cE l).val),
      procLocE (canonWord aS aE B cS cE) B p = listE[p.val]'(hlenE.symm ▸ p.isLt) := by
    intro p
    funext a
    apply Fin.ext
    rw [procLocE_apply, canonWord, cappedCard_fin_event]
    have hcount : (canonEvents aS aE B cS cE).countP
        (fun x => decide (x = Sum.inr (a, Sum.inl p))) =
        ((listE[p.val]'(hlenE.symm ▸ p.isLt)) a).val := by
      dsimp only [canonEvents]
      rw [List.countP_append]
      have hSzero : List.countP
          (fun x : Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0 =>
            decide (x = Sum.inr (a, Sum.inl p)))
          ((List.finRange (∑ l, (cS l).val)).flatMap fun q =>
            (List.finRange aS).flatMap fun b =>
              List.replicate ((((Finset.univ : Finset (Loc aS B)).toList.flatMap fun l =>
                List.replicate (cS l).val l)[q.val]'(by
                  simp [List.length_flatMap, Finset.sum_map_toList])) b).val
                (Sum.inl (b, Sum.inl q))) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [List.mem_flatMap, List.mem_replicate] at hx
        obtain ⟨_, _, _, _, _, rfl⟩ := hx
        simp
      rw [hSzero, zero_add, List.countP_flatMap]
      have hinner : ∀ q : Fin (∑ l, (cE l).val),
          ((List.finRange aE).flatMap fun b =>
            List.replicate (((listE[q.val]'(hlenE.symm ▸ q.isLt)) b).val)
              (Sum.inr (b, Sum.inl q) :
                Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0)).countP
              (fun x => decide (x = Sum.inr (a, Sum.inl p))) =
            if q = p then ((listE[p.val]'(hlenE.symm ▸ p.isLt)) a).val else 0 := by
        intro q
        rw [List.countP_flatMap]
        by_cases hqp : q = p
        · subst hqp
          rw [ite_eq_left rfl]
          have hsum : ((List.finRange aE).map fun b =>
              (List.replicate (((listE[q.val]'(hlenE.symm ▸ q.isLt)) b).val)
                (Sum.inr (b, Sum.inl q) :
                  Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0)).countP
                (fun x => decide (x = Sum.inr (a, Sum.inl q)))).sum =
              ∑ b : Fin aE, if b = a then ((listE[q.val]'(hlenE.symm ▸ q.isLt)) b).val else 0 := by
            rw [Fin.sum_univ_def]
            congr 1
            refine List.map_congr_left fun b _ => ?_
            rw [List.countP_replicate]
            by_cases hba : b = a <;> simp [hba]
          simp only [Function.comp_def]
          rw [hsum, Finset.sum_ite_eq' Finset.univ a]
          simp
        · rw [ite_eq_right hqp]
          refine List.sum_eq_zero fun n hn => ?_
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
          simp only [Function.comp_def, List.countP_replicate, decide_eq_true_eq]
          simp [hqp]
      have hmap : ((List.finRange (∑ l, (cE l).val)).map fun q =>
          ((List.finRange aE).flatMap fun b =>
            List.replicate (((listE[q.val]'(hlenE.symm ▸ q.isLt)) b).val)
              (Sum.inr (b, Sum.inl q) :
                Event aS aE (∑ l, (cS l).val) (∑ l, (cE l).val) 0)).countP
              (fun x => decide (x = Sum.inr (a, Sum.inl p)))).sum =
          ∑ q : Fin (∑ l, (cE l).val),
            if q = p then ((listE[p.val]'(hlenE.symm ▸ p.isLt)) a).val else 0 := by
        rw [Fin.sum_univ_def]
        congr 1
        exact List.map_congr_left fun q _ => hinner q
      simp only [Function.comp_def]
      rw [hmap, Finset.sum_ite_eq' Finset.univ p]
      simp
    rw [hcount]
    exact Nat.min_eq_right (Nat.le_of_lt_succ ((listE[p.val]'(hlenE.symm ▸ p.isLt)) a).isLt)
  funext l
  rw [wordConfE_eq_hist, hist_apply]
  simp_rw [hproc]
  have hc := card_fin_filter_eq_countP listE (fun x => decide (x = l))
  simp only [decide_eq_true_eq] at hc
  have hcast : (Finset.univ.filter fun p : Fin (∑ l, (cE l).val) =>
      listE[p.val]'(hlenE.symm ▸ p.isLt) = l).card =
      (Finset.univ.filter fun p : Fin listE.length => listE[p.val] = l).card := by
    refine Finset.card_bij (fun p _ => ⟨p.val, hlenE.symm ▸ p.isLt⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro p hp
      refine ⟨⟨p.val, hlenE ▸ p.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  rw [hcast, hc]
  dsimp only [listE]
  rw [List.countP_flatMap]
  have hsum : ((Finset.univ : Finset (Loc aE B)).toList.map fun l' =>
      (List.replicate (cE l').val l').countP (fun x => decide (x = l))).sum =
      ∑ l' : Loc aE B, if l' = l then (cE l').val else 0 := by
    rw [← Finset.sum_map_toList]
    congr 1
    refine List.map_congr_left fun l' _ => ?_
    rw [List.countP_replicate]
    by_cases hll : l' = l <;> simp [hll]
  simp only [Function.comp_def]
  rw [hsum, Finset.sum_ite_eq' Finset.univ l]
  simp

/-- Acceptance condition matching a capped configuration `(cS, cE)` up to threshold `B`. -/
def accOfCap {aS aE B : ℕ} (cS : Loc aS B → Fin (B + 1)) (cE : Loc aE B → Fin (B + 1)) :
    AccCond aS aE B where
  condS := fun l => if (cS l).val < B then .eq (cS l).val else .ge B
  condE := fun l => if (cE l).val < B then .eq (cE l).val else .ge B

theorem accOfCap_holds_iff {aS aE B : ℕ} (cS : Loc aS B → Fin (B + 1))
    (cE : Loc aE B → Fin (B + 1)) (CS : Conf aS B) (CE : Conf aE B) :
    (accOfCap cS cE).Holds CS CE ↔
      (∀ l, min B (CS l) = (cS l).val) ∧ (∀ l, min B (CE l) = (cE l).val) := by
  rw [AccCond.holds_iff]
  unfold accOfCap
  refine and_congr (forall_congr' fun l => ?_) (forall_congr' fun l => ?_)
  · have hlt := (cS l).isLt
    by_cases h : (cS l).val < B <;> simp only [h, ite_true, ite_false, IndCond.holds_eq,
      IndCond.holds_ge] <;> omega
  · have hlt := (cE l).isLt
    by_cases h : (cE l).val < B <;> simp only [h, ite_true, ite_false, IndCond.holds_eq,
      IndCond.holds_ge] <;> omega

theorem accOfCap_maxConst_le {aS aE B : ℕ} (cS : Loc aS B → Fin (B + 1))
    (cE : Loc aE B → Fin (B + 1)) : (accOfCap cS cE).maxConst ≤ B := by
  rw [AccCond.maxConst_le_iff]
  unfold accOfCap
  refine ⟨fun l => ?_, fun l => ?_⟩
  · by_cases h : (cS l).val < B <;> simp [h]; omega
  · by_cases h : (cE l).val < B <;> simp [h]; omega

/-- The parametrised vector game `G_φ` associated with an `FO[~]` formula `φ`, with cap
`B = φ.quantifierDepth` and maximum acceptance constant `≤ B`. -/
noncomputable def gameOfFormula (aS aE : ℕ) (φ : RawFormula) :
    VectorGame aS aE φ.quantifierDepth := by
  classical
  let B := φ.quantifierDepth
  refine ⟨((Finset.univ : Finset ((Loc aS B → Fin (B + 1)) × (Loc aE B → Fin (B + 1)))).filter
    fun p => (canonWord aS aE B p.1 p.2).Models φ).toList.map fun p => accOfCap p.1 p.2⟩

theorem gameOfFormula_maxConst_le (aS aE : ℕ) (φ : RawFormula) :
    (gameOfFormula aS aE φ).maxConst ≤ φ.quantifierDepth := by
  classical
  rw [VectorGame.maxConst_eq]
  unfold gameOfFormula
  dsimp only
  suffices ∀ (l : List (AccCond aS aE φ.quantifierDepth)),
      (∀ c ∈ l, c.maxConst ≤ φ.quantifierDepth) →
      l.foldr (fun c m => max c.maxConst m) 0 ≤ φ.quantifierDepth by
    refine this _ fun c hc => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact accOfCap_maxConst_le p.1 p.2
  intro l
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons c ls ih =>
    intro hall
    exact max_le (hall c (by simp)) (ih fun c' hc' => hall c' (by simp [hc']))

/-- Satisfaction of an `FO[~]` sentence on any partitioned data word `w` is equivalent to
winning-configuration membership in `gameOfFormula aS aE φ`. -/
theorem models_iff_gameOfFormula_isWinConf {aS aE nS nE : ℕ}
    (w : DataWord aS aE nS nE 0) {φ : RawFormula} (hφ : IsFOeq aS aE φ) :
    w.Models φ ↔
      (gameOfFormula aS aE φ).IsWinConf
        (wordConfS w φ.quantifierDepth) (wordConfE w φ.quantifierDepth) := by
  classical
  set B := φ.quantifierDepth
  let cS : Loc aS B → Fin (B + 1) := fun l => ⟨min B (wordConfS w B l), by omega⟩
  let cE : Loc aE B → Fin (B + 1) := fun l => ⟨min B (wordConfE w B l), by omega⟩
  have hcongr : w.Models φ ↔ (canonWord aS aE B cS cE).Models φ := by
    refine foeq_models_congr w (canonWord aS aE B cS cE) hφ ?_ ?_
    · rw [confEqMod_iff]; intro l; rw [wordConfS_canonWord]; simp [cS, B]
    · rw [confEqMod_iff]; intro l; rw [wordConfE_canonWord]; simp [cE, B]
  rw [hcongr, VectorGame.isWinConf_iff]
  unfold gameOfFormula
  dsimp only
  constructor
  · intro hmod
    refine ⟨accOfCap cS cE, ?_, (accOfCap_holds_iff cS cE _ _).mpr ⟨fun _ => rfl, fun _ => rfl⟩⟩
    refine List.mem_map.mpr ⟨(cS, cE), ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hmod⟩
  · rintro ⟨c, hc, hholds⟩
    obtain ⟨⟨cS', cE'⟩, hmem, rfl⟩ := List.mem_map.mp hc
    rw [Finset.mem_toList, Finset.mem_filter] at hmem
    obtain ⟨hS', hE'⟩ := (accOfCap_holds_iff cS' cE' _ _).mp hholds
    have hEqS : cS' = cS := funext fun l => Fin.ext (hS' l).symm
    have hEqE : cE' = cE := funext fun l => Fin.ext (hE' l).symm
    rw [hEqS, hEqE] at hmem
    exact hmem.2

/-- Winning-configuration membership in `gameOfFormula aS aE φ` is equivalent to `φ`-satisfaction
on any partitioned data word whose capped histograms agree with `(CS, CE)` modulo `B`. -/
theorem gameOfFormula_isWinConf_iff_of_confEqMod {aS aE nS nE : ℕ}
    (w : DataWord aS aE nS nE 0) {φ : RawFormula} (hφ : IsFOeq aS aE φ)
    (CS : Conf aS φ.quantifierDepth) (CE : Conf aE φ.quantifierDepth)
    (hS : ConfEqMod φ.quantifierDepth (wordConfS w φ.quantifierDepth) CS)
    (hE : ConfEqMod φ.quantifierDepth (wordConfE w φ.quantifierDepth) CE) :
    (gameOfFormula aS aE φ).IsWinConf CS CE ↔ w.Models φ := by
  classical
  rw [models_iff_gameOfFormula_isWinConf w hφ, VectorGame.isWinConf_iff, VectorGame.isWinConf_iff]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  unfold gameOfFormula at hc
  dsimp only at hc
  obtain ⟨⟨cS, cE⟩, _, rfl⟩ := List.mem_map.mp hc
  rw [accOfCap_holds_iff, accOfCap_holds_iff]
  refine and_congr (forall_congr' fun l => ?_) (forall_congr' fun l => ?_)
  · rw [confEqMod_iff.mp hS l]
  · rw [confEqMod_iff.mp hE l]

end Papers.arxiv_2307_04499
