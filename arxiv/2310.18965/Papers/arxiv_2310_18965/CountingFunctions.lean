module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Papers.arxiv_2310_18965.AutomataNormalForms
import Papers.arxiv_2310_18965.UniqueDisjointnessSep

/-!
# Section 3: Counting Functions, Gap Functions, and Closure Properties

This module formalizes core results from Section 3 of `arXiv:2310.18965v1` (Example 3.1 and
Lemma 3.4 are formalized in `HomomorphismAndExamples.lean`):

* **Lemma 3.2 (`lemma_3_2_inclusion_1F_to_1sharp`)**:
  `(1) 1F_ℕ ⊊ 1# ⊆ 1Gap_{≥ 0}` and `(2) 1F_ℤ ⊈ 1Gap_{≥ 0} ∧ 1F_ℤ ⊆ 1Gap`.
* **Lemma 3.3 (`lemma_3_3_one_gap_character`)**:
  `(1) 1Gap = 1# - 1# = 1# - 1F_ℕ = 1F_ℕ - 1#` and `(2) 1Gap = 1Gap - 1Gap`.
* **Lemma 3.5 (`lemma_3_5_closure_onesharp_add_mul`, `lemma_3_5_closure_onegap_add_mul`)**:
  closure of `1#` and `1Gap` under addition and multiplication.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Core 1NFA combinators (zero-reject restriction, sum, product, constants) -/

/-- Drop all rejecting states from `M` while keeping `acceptCount` unchanged and making
`rejectCount = 0` on every input. -/
def OneNFA.dropReject {Sym : Type*} (M : OneNFA Sym) : OneNFA Sym where
  numStates := M.numStates
  start := M.start
  acc := M.acc
  rej := ∅
  disjoint_acc_rej := Finset.disjoint_empty_right _
  delta := fun q a ↦ if q ∈ M.rej then ∅ else M.delta q a

lemma OneNFA.sc_dropReject {Sym : Type*} (M : OneNFA Sym) : M.dropReject.sc = M.sc := by
  rw [OneNFA.sc_eq_numStates, OneNFA.sc_eq_numStates]; rfl

lemma OneNFA.rejectCount_dropReject {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.dropReject.rejectCount x = 0 := by
  rw [OneNFA.rejectCount_eq_nfaCountFrom]
  exact nfaCountFrom_eq_zero_of_target_empty M.acc ∅ M.dropReject.delta M.start (endmarked x)

lemma OneNFA.acceptCount_dropReject {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.dropReject.acceptCount x = M.acceptCount x := by
  rw [OneNFA.acceptCount_eq_nfaCountFrom, OneNFA.acceptCount_eq_nfaCountFrom]
  have h : ∀ q w, nfaCountFrom M.acc ∅ (fun q a ↦ if q ∈ M.rej then ∅ else M.delta q a) M.acc q w =
      nfaCountFrom M.acc M.rej M.delta M.acc q w := by
    intro q w
    induction w generalizing q with
    | nil =>
      rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
      by_cases ha : q ∈ M.acc
      · simp [ha]
      · by_cases hr : q ∈ M.rej <;> simp [ha, hr]
    | cons a ws ih =>
      rw [nfaCountFrom_cons_eq, nfaCountFrom_cons_eq]
      by_cases ha : q ∈ M.acc
      · simp [ha]
      · by_cases hr : q ∈ M.rej
        · simp [ha, hr]
        · simp only [ha, hr, or_self, ↓reduceIte]
          exact Finset.sum_congr rfl fun q' _ ↦ ih q'
  exact h M.start (endmarked x)

lemma OneNFA.gap_dropReject {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.dropReject.gap x = (M.acceptCount x : ℤ) := by
  simp [OneNFA.gap_eq_sub, acceptCount_dropReject, rejectCount_dropReject]

/-- Disjoint-sum 1nfa `M + N`: branches on `▷` between delayed-halting copies of `M` and `N`,
giving `#(M + N)(x) = #M(x) + #N(x)` and `#(M + N)̄(x) = #M̄(x) + #N̄(x)`. -/
noncomputable def OneNFA.sum {Sym : Type*} (M N : OneNFA Sym) : OneNFA Sym :=
  let M' := M.toDelayedHalting
  let N' := N.toDelayedHalting
  let Q := Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates
  let accS : Finset Q :=
    M'.acc.image (fun q ↦ Sum.inr (Sum.inl q)) ∪
    N'.acc.image (fun q ↦ Sum.inr (Sum.inr q))
  let rejS : Finset Q :=
    M'.rej.image (fun q ↦ Sum.inr (Sum.inl q)) ∪
    N'.rej.image (fun q ↦ Sum.inr (Sum.inr q))
  let deltaS : Q → Endmarked Sym → Finset Q := fun s a ↦
    match s with
    | Sum.inl () =>
      (M'.delta M'.start a).image (fun q ↦ Sum.inr (Sum.inl q)) ∪
      (N'.delta N'.start a).image (fun q ↦ Sum.inr (Sum.inr q))
    | Sum.inr (Sum.inl q) => (M'.delta q a).image (fun r ↦ Sum.inr (Sum.inl r))
    | Sum.inr (Sum.inr q) => (N'.delta q a).image (fun r ↦ Sum.inr (Sum.inr r))
  OneNFA.ofFintype (Sum.inl ()) accS rejS
    (by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [accS, rejS, Finset.mem_union, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨q1, hq1, rfl⟩ | ⟨q1, hq1, rfl⟩ <;>
        rcases hx2 with ⟨q2, hq2, heq⟩ | ⟨q2, hq2, heq⟩
      · have h := Sum.inl.inj (Sum.inr.inj heq); subst h
        exact Finset.disjoint_left.mp M'.disjoint_acc_rej hq1 hq2
      · cases Sum.inr.inj heq
      · cases Sum.inr.inj heq
      · have h := Sum.inr.inj (Sum.inr.inj heq); subst h
        exact Finset.disjoint_left.mp N'.disjoint_acc_rej hq1 hq2)
    deltaS

lemma OneNFA.sc_sum {Sym : Type*} (M N : OneNFA Sym) :
    (M.sum N).sc = 1 + 2 * M.sc + 2 * N.sc := by
  rw [OneNFA.sum, OneNFA.sc_ofFintype, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin, Fintype.card_fin, ← OneNFA.sc_eq_numStates, ← OneNFA.sc_eq_numStates,
    sc_toDelayedHalting, sc_toDelayedHalting]
  ring

private lemma nfaCountFrom_sum_left {Sym : Type*} (M' N' : OneNFA Sym)
    (TM : Finset (Fin M'.numStates)) (TN : Finset (Fin N'.numStates))
    (q : Fin M'.numStates) (w : List (Endmarked Sym)) :
    let Q := Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates
    let accS : Finset Q := M'.acc.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
      N'.acc.image (fun x ↦ Sum.inr (Sum.inr x))
    let rejS : Finset Q := M'.rej.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
      N'.rej.image (fun x ↦ Sum.inr (Sum.inr x))
    let targ : Finset Q := TM.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
      TN.image (fun x ↦ Sum.inr (Sum.inr x))
    let deltaS : Q → Endmarked Sym → Finset Q := fun s a ↦
      match s with
      | Sum.inl () => (M'.delta M'.start a).image (fun x ↦ Sum.inr (Sum.inl x)) ∪
        (N'.delta N'.start a).image (fun x ↦ Sum.inr (Sum.inr x))
      | Sum.inr (Sum.inl x) => (M'.delta x a).image (fun r ↦ Sum.inr (Sum.inl r))
      | Sum.inr (Sum.inr x) => (N'.delta x a).image (fun r ↦ Sum.inr (Sum.inr r))
    nfaCountFrom accS rejS deltaS targ (Sum.inr (Sum.inl q)) w =
      nfaCountFrom M'.acc M'.rej M'.delta TM q w := by
  dsimp only
  induction w generalizing q with
  | nil =>
    rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
    have hm1 : (Sum.inr (Sum.inl q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.acc.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.acc.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ M'.acc := by simp
    have hm2 : (Sum.inr (Sum.inl q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.rej.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.rej.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ M'.rej := by simp
    have hm3 : (Sum.inr (Sum.inl q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        TM.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          TN.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ TM := by simp
    simp [hm1, hm2, hm3]
  | cons a ws ih =>
    rw [nfaCountFrom_cons_eq, nfaCountFrom_cons_eq]
    have hm1 : (Sum.inr (Sum.inl q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.acc.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.acc.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ M'.acc := by simp
    have hm2 : (Sum.inr (Sum.inl q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.rej.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.rej.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ M'.rej := by simp
    have hm3 : (Sum.inr (Sum.inl q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        TM.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          TN.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ TM := by simp
    simp only [hm1, hm2, hm3]
    by_cases h1 : q ∈ M'.acc ∨ q ∈ M'.rej
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inl.inj (Sum.inr.inj h))]
      exact Finset.sum_congr rfl fun r _ ↦ ih r

private lemma nfaCountFrom_sum_right {Sym : Type*} (M' N' : OneNFA Sym)
    (TM : Finset (Fin M'.numStates)) (TN : Finset (Fin N'.numStates))
    (q : Fin N'.numStates) (w : List (Endmarked Sym)) :
    let Q := Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates
    let accS : Finset Q := M'.acc.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
      N'.acc.image (fun x ↦ Sum.inr (Sum.inr x))
    let rejS : Finset Q := M'.rej.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
      N'.rej.image (fun x ↦ Sum.inr (Sum.inr x))
    let targ : Finset Q := TM.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
      TN.image (fun x ↦ Sum.inr (Sum.inr x))
    let deltaS : Q → Endmarked Sym → Finset Q := fun s a ↦
      match s with
      | Sum.inl () => (M'.delta M'.start a).image (fun x ↦ Sum.inr (Sum.inl x)) ∪
        (N'.delta N'.start a).image (fun x ↦ Sum.inr (Sum.inr x))
      | Sum.inr (Sum.inl x) => (M'.delta x a).image (fun r ↦ Sum.inr (Sum.inl r))
      | Sum.inr (Sum.inr x) => (N'.delta x a).image (fun r ↦ Sum.inr (Sum.inr r))
    nfaCountFrom accS rejS deltaS targ (Sum.inr (Sum.inr q)) w =
      nfaCountFrom N'.acc N'.rej N'.delta TN q w := by
  dsimp only
  induction w generalizing q with
  | nil =>
    rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
    have hm1 : (Sum.inr (Sum.inr q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.acc.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.acc.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ N'.acc := by simp
    have hm2 : (Sum.inr (Sum.inr q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.rej.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.rej.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ N'.rej := by simp
    have hm3 : (Sum.inr (Sum.inr q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        TM.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          TN.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ TN := by simp
    simp [hm1, hm2, hm3]
  | cons a ws ih =>
    rw [nfaCountFrom_cons_eq, nfaCountFrom_cons_eq]
    have hm1 : (Sum.inr (Sum.inr q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.acc.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.acc.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ N'.acc := by simp
    have hm2 : (Sum.inr (Sum.inr q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        M'.rej.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          N'.rej.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ N'.rej := by simp
    have hm3 : (Sum.inr (Sum.inr q) : Unit ⊕ Fin M'.numStates ⊕ Fin N'.numStates) ∈
        TM.image (fun x ↦ Sum.inr (Sum.inl x)) ∪
          TN.image (fun x ↦ Sum.inr (Sum.inr x)) ↔ q ∈ TN := by simp
    simp only [hm1, hm2, hm3]
    by_cases h1 : q ∈ N'.acc ∨ q ∈ N'.rej
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [Finset.sum_image (by intro x _ y _ h; exact Sum.inr.inj (Sum.inr.inj h))]
      exact Finset.sum_congr rfl fun r _ ↦ ih r

lemma OneNFA.acceptCount_sum {Sym : Type*} (M N : OneNFA Sym) (x : List Sym) :
    (M.sum N).acceptCount x = M.acceptCount x + N.acceptCount x := by
  rw [OneNFA.sum, acceptCount_ofFintype]
  have h1 : (Sum.inl () : Unit ⊕ Fin M.toDelayedHalting.numStates ⊕
      Fin N.toDelayedHalting.numStates) ∉
      (M.toDelayedHalting.acc.image (fun q ↦ Sum.inr (Sum.inl q)) ∪
        N.toDelayedHalting.acc.image (fun q ↦ Sum.inr (Sum.inr q))) := by simp
  have h2 : (Sum.inl () : Unit ⊕ Fin M.toDelayedHalting.numStates ⊕
      Fin N.toDelayedHalting.numStates) ∉
      (M.toDelayedHalting.rej.image (fun q ↦ Sum.inr (Sum.inl q)) ∪
        N.toDelayedHalting.rej.image (fun q ↦ Sum.inr (Sum.inr q))) := by simp
  rw [endmarked_eq_cons, nfaCountFrom_cons_of_not_halt h1 h2]
  rw [Finset.sum_union (by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
    cases Sum.inr.inj h)]
  rw [Finset.sum_image (by intro a _ b _ h; exact Sum.inl.inj (Sum.inr.inj h)),
    Finset.sum_image (by intro a _ b _ h; exact Sum.inr.inj (Sum.inr.inj h))]
  simp_rw [nfaCountFrom_sum_left, nfaCountFrom_sum_right]
  have hM := M.toDelayedHalting_start_not_halt
  have hN := N.toDelayedHalting_start_not_halt
  rw [← nfaCountFrom_cons_of_not_halt hM.1 hM.2, ← nfaCountFrom_cons_of_not_halt hN.1 hN.2]
  simpa [OneNFA.acceptCount_eq_nfaCountFrom, endmarked_eq_cons] using
    congrArg₂ (· + ·) (M.acceptCount_toDelayedHalting x) (N.acceptCount_toDelayedHalting x)

lemma OneNFA.rejectCount_sum {Sym : Type*} (M N : OneNFA Sym) (x : List Sym) :
    (M.sum N).rejectCount x = M.rejectCount x + N.rejectCount x := by
  rw [OneNFA.sum, rejectCount_ofFintype]
  have h1 : (Sum.inl () : Unit ⊕ Fin M.toDelayedHalting.numStates ⊕
      Fin N.toDelayedHalting.numStates) ∉
      (M.toDelayedHalting.acc.image (fun q ↦ Sum.inr (Sum.inl q)) ∪
        N.toDelayedHalting.acc.image (fun q ↦ Sum.inr (Sum.inr q))) := by simp
  have h2 : (Sum.inl () : Unit ⊕ Fin M.toDelayedHalting.numStates ⊕
      Fin N.toDelayedHalting.numStates) ∉
      (M.toDelayedHalting.rej.image (fun q ↦ Sum.inr (Sum.inl q)) ∪
        N.toDelayedHalting.rej.image (fun q ↦ Sum.inr (Sum.inr q))) := by simp
  rw [endmarked_eq_cons, nfaCountFrom_cons_of_not_halt h1 h2]
  rw [Finset.sum_union (by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
    cases Sum.inr.inj h)]
  rw [Finset.sum_image (by intro a _ b _ h; exact Sum.inl.inj (Sum.inr.inj h)),
    Finset.sum_image (by intro a _ b _ h; exact Sum.inr.inj (Sum.inr.inj h))]
  simp_rw [nfaCountFrom_sum_left, nfaCountFrom_sum_right]
  have hM := M.toDelayedHalting_start_not_halt
  have hN := N.toDelayedHalting_start_not_halt
  rw [← nfaCountFrom_cons_of_not_halt hM.1 hM.2, ← nfaCountFrom_cons_of_not_halt hN.1 hN.2]
  simpa [OneNFA.rejectCount_eq_nfaCountFrom, endmarked_eq_cons] using
    congrArg₂ (· + ·) (M.rejectCount_toDelayedHalting x) (N.rejectCount_toDelayedHalting x)

lemma OneNFA.gap_sum {Sym : Type*} (M N : OneNFA Sym) (x : List Sym) :
    (M.sum N).gap x = M.gap x + N.gap x := by
  simp only [OneNFA.gap_eq_sub, acceptCount_sum, rejectCount_sum]
  push_cast; ring

/-- Product 1nfa `M.prod N` on `Q_M × Q_N` with `#(M.prod N)(x) = #M(x) * #N(x)`. -/
noncomputable def OneNFA.prod {Sym : Type*} (M N : OneNFA Sym) : OneNFA Sym :=
  let accP := M.acc ×ˢ N.acc
  let rejP := (M.acc ×ˢ N.rej) ∪ (M.rej ×ˢ N.acc) ∪ (M.rej ×ˢ N.rej)
  let deltaP : Fin M.numStates × Fin N.numStates → Endmarked Sym →
      Finset (Fin M.numStates × Fin N.numStates) := fun p a ↦
    if p.1 ∈ M.acc ∨ p.1 ∈ M.rej then ({p.1} : Finset _) ×ˢ N.delta p.2 a
    else if p.2 ∈ N.acc ∨ p.2 ∈ N.rej then M.delta p.1 a ×ˢ {p.2}
    else M.delta p.1 a ×ˢ N.delta p.2 a
  OneNFA.ofFintype (M.start, N.start) accP rejP
    (by
      rw [Finset.disjoint_left]
      rintro ⟨q1, q2⟩ h1 h2
      simp only [accP, rejP, Finset.mem_union, Finset.mem_product] at h1 h2
      rcases h2 with (⟨_, hr2⟩ | ⟨hr1, _⟩) | ⟨hr1, _⟩
      · exact Finset.disjoint_left.mp N.disjoint_acc_rej h1.2 hr2
      · exact Finset.disjoint_left.mp M.disjoint_acc_rej h1.1 hr1
      · exact Finset.disjoint_left.mp M.disjoint_acc_rej h1.1 hr1)
    deltaP

lemma OneNFA.sc_prod {Sym : Type*} (M N : OneNFA Sym) : (M.prod N).sc = M.sc * N.sc := by
  rw [OneNFA.prod, OneNFA.sc_ofFintype, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    OneNFA.sc_eq_numStates, OneNFA.sc_eq_numStates]

lemma OneNFA.acceptCount_prod {Sym : Type*} (M N : OneNFA Sym) (x : List Sym) :
    (M.prod N).acceptCount x = M.acceptCount x * N.acceptCount x := by
  rw [OneNFA.prod, acceptCount_ofFintype, OneNFA.acceptCount_eq_nfaCountFrom,
    OneNFA.acceptCount_eq_nfaCountFrom]
  let accP := M.acc ×ˢ N.acc
  let rejP := (M.acc ×ˢ N.rej) ∪ (M.rej ×ˢ N.acc) ∪ (M.rej ×ˢ N.rej)
  let deltaP : Fin M.numStates × Fin N.numStates → Endmarked Sym →
      Finset (Fin M.numStates × Fin N.numStates) := fun p a ↦
    if p.1 ∈ M.acc ∨ p.1 ∈ M.rej then ({p.1} : Finset _) ×ˢ N.delta p.2 a
    else if p.2 ∈ N.acc ∨ p.2 ∈ N.rej then M.delta p.1 a ×ˢ {p.2}
    else M.delta p.1 a ×ˢ N.delta p.2 a
  have hhalt_iff : ∀ p : Fin M.numStates × Fin N.numStates,
      (p ∈ accP ∨ p ∈ rejP) ↔ (p.1 ∈ M.acc ∨ p.1 ∈ M.rej) ∧ (p.2 ∈ N.acc ∨ p.2 ∈ N.rej) := by
    intro p
    simp only [accP, rejP, Finset.mem_union, Finset.mem_product]
    tauto
  have h : ∀ (w : List (Endmarked Sym)) (q1 : Fin M.numStates) (q2 : Fin N.numStates),
      nfaCountFrom accP rejP deltaP accP (q1, q2) w =
        nfaCountFrom M.acc M.rej M.delta M.acc q1 w *
        nfaCountFrom N.acc N.rej N.delta N.acc q2 w := by
    intro w
    induction w with
    | nil =>
      intro q1 q2
      rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
      by_cases h1 : q1 ∈ M.acc ∨ q1 ∈ M.rej <;> by_cases h2 : q2 ∈ N.acc ∨ q2 ∈ N.rej
      · simp only [h1, h2, ↓reduceIte, accP, Finset.mem_product]
        split_ifs <;> simp_all
      · have hhp : ¬ ((q1, q2) ∈ accP ∨ (q1, q2) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
        simp only [hhp, h1, h2, ↓reduceIte, mul_zero]
      · have hhp : ¬ ((q1, q2) ∈ accP ∨ (q1, q2) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
        simp only [hhp, h1, h2, ↓reduceIte, zero_mul]
      · have hhp : ¬ ((q1, q2) ∈ accP ∨ (q1, q2) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
        simp only [hhp, h1, h2, ↓reduceIte, mul_zero]
    | cons a ws ih =>
      intro q1 q2
      by_cases h1 : q1 ∈ M.acc ∨ q1 ∈ M.rej <;> by_cases h2 : q2 ∈ N.acc ∨ q2 ∈ N.rej
      · rw [nfaCountFrom_of_mem_halt ((hhalt_iff (q1, q2)).mpr ⟨h1, h2⟩),
          nfaCountFrom_of_mem_halt h1, nfaCountFrom_of_mem_halt h2]
        simp only [accP, Finset.mem_product]
        split_ifs <;> simp_all
      · have hnh : ¬ ((q1, q2) ∈ accP ∨ (q1, q2) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
        rw [nfaCountFrom_cons_of_not_halt (fun z ↦ hnh (Or.inl z)) (fun z ↦ hnh (Or.inr z))]
        have hdp : deltaP (q1, q2) a = ({q1} : Finset _) ×ˢ N.delta q2 a := by simp [deltaP, h1]
        rw [hdp, Finset.sum_product, Finset.sum_singleton]
        have hih : ∑ y ∈ N.delta q2 a, nfaCountFrom accP rejP deltaP accP (q1, y) ws =
            ∑ y ∈ N.delta q2 a,
              nfaCountFrom M.acc M.rej M.delta M.acc q1 ws *
              nfaCountFrom N.acc N.rej N.delta N.acc y ws :=
          Finset.sum_congr rfl fun y _ ↦ ih q1 y
        rw [hih, ← Finset.mul_sum]
        have hc1 : nfaCountFrom M.acc M.rej M.delta M.acc q1 (a :: ws) =
            nfaCountFrom M.acc M.rej M.delta M.acc q1 ws := by
          rcases h1 with ha1 | hr1
          · rw [nfaCountFrom_of_mem_acc ha1, nfaCountFrom_of_mem_acc ha1]
          · rw [nfaCountFrom_of_mem_rej hr1, nfaCountFrom_of_mem_rej hr1]
        rw [hc1, nfaCountFrom_cons_of_not_halt (fun z ↦ h2 (Or.inl z)) (fun z ↦ h2 (Or.inr z))]
      · have hnh : ¬ ((q1, q2) ∈ accP ∨ (q1, q2) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
        rw [nfaCountFrom_cons_of_not_halt (fun z ↦ hnh (Or.inl z)) (fun z ↦ hnh (Or.inr z))]
        have hdp : deltaP (q1, q2) a = M.delta q1 a ×ˢ {q2} := by simp [deltaP, h1, h2]
        rw [hdp, Finset.sum_product]
        simp only [Finset.sum_singleton]
        have hih : ∑ z ∈ M.delta q1 a, nfaCountFrom accP rejP deltaP accP (z, q2) ws =
            ∑ z ∈ M.delta q1 a,
              nfaCountFrom M.acc M.rej M.delta M.acc z ws *
              nfaCountFrom N.acc N.rej N.delta N.acc q2 ws :=
          Finset.sum_congr rfl fun z _ ↦ ih z q2
        rw [hih, ← Finset.sum_mul]
        have hc2 : nfaCountFrom N.acc N.rej N.delta N.acc q2 (a :: ws) =
            nfaCountFrom N.acc N.rej N.delta N.acc q2 ws := by
          rcases h2 with ha2 | hr2
          · rw [nfaCountFrom_of_mem_acc ha2, nfaCountFrom_of_mem_acc ha2]
          · rw [nfaCountFrom_of_mem_rej hr2, nfaCountFrom_of_mem_rej hr2]
        rw [hc2, nfaCountFrom_cons_of_not_halt (fun z ↦ h1 (Or.inl z)) (fun z ↦ h1 (Or.inr z))]
      · have hnh : ¬ ((q1, q2) ∈ accP ∨ (q1, q2) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
        rw [nfaCountFrom_cons_of_not_halt (fun z ↦ hnh (Or.inl z)) (fun z ↦ hnh (Or.inr z))]
        have hdp : deltaP (q1, q2) a = M.delta q1 a ×ˢ N.delta q2 a := by simp [deltaP, h1, h2]
        rw [hdp, Finset.sum_product]
        have hih : ∑ z ∈ M.delta q1 a, ∑ y ∈ N.delta q2 a,
            nfaCountFrom accP rejP deltaP accP (z, y) ws =
            ∑ z ∈ M.delta q1 a, ∑ y ∈ N.delta q2 a,
              nfaCountFrom M.acc M.rej M.delta M.acc z ws *
              nfaCountFrom N.acc N.rej N.delta N.acc y ws :=
          Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ih z y
        rw [hih]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul,
          nfaCountFrom_cons_of_not_halt (fun z ↦ h1 (Or.inl z)) (fun z ↦ h1 (Or.inr z)),
          nfaCountFrom_cons_of_not_halt (fun z ↦ h2 (Or.inl z)) (fun z ↦ h2 (Or.inr z))]
  exact h (endmarked x) M.start N.start

/-- Constant `c`-path 1nfa with `c + 1` states. -/
noncomputable def OneNFA.constNat (Sym : Type*) (c : ℕ) : OneNFA Sym :=
  OneNFA.ofFintype (Sum.inl () : Unit ⊕ Fin c)
    (Finset.univ.image Sum.inr) ∅ (Finset.disjoint_empty_right _)
    (fun s _ ↦ match s with
      | Sum.inl () => Finset.univ.image Sum.inr
      | Sum.inr _ => ∅)

lemma OneNFA.sc_constNat (Sym : Type*) (c : ℕ) : (OneNFA.constNat Sym c).sc = c + 1 := by
  rw [constNat, OneNFA.sc_ofFintype, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  ring

lemma OneNFA.acceptCount_constNat (Sym : Type*) (c : ℕ) (x : List Sym) :
    (OneNFA.constNat Sym c).acceptCount x = c := by
  rw [constNat, acceptCount_ofFintype]
  have h1 : (Sum.inl () : Unit ⊕ Fin c) ∉ (Finset.univ.image Sum.inr : Finset (Unit ⊕ Fin c)) := by
    simp
  have h2 : (Sum.inl () : Unit ⊕ Fin c) ∉ (∅ : Finset (Unit ⊕ Fin c)) := Finset.notMem_empty _
  rw [endmarked_eq_cons, nfaCountFrom_cons_of_not_halt h1 h2,
    Finset.sum_image (by intro a _ b _ h; exact Sum.inr.inj h)]
  have hacc : ∀ i : Fin c,
      nfaCountFrom (Finset.univ.image Sum.inr) ∅
        (fun (s : Unit ⊕ Fin c) (_ : Endmarked Sym) ↦
          match s with | Sum.inl () => Finset.univ.image Sum.inr | Sum.inr _ => ∅)
        (Finset.univ.image Sum.inr) (Sum.inr i)
        (x.map Endmarked.sym ++ [Endmarked.right]) = 1 := by
    intro i
    have hm : (Sum.inr i : Unit ⊕ Fin c) ∈ Finset.univ.image Sum.inr :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [nfaCountFrom_of_mem_acc hm]; simp [hm]
  simp [hacc]

/-! ### 2. Lemma 3.5: Closure of `1#` and `1Gap` under Addition and Multiplication -/

/-- **Lemma 3.5 (`counting-nfa-2023-web-posting-ver01.tex:812`) — `1#` closure**: `1#` is closed
under pointwise addition and multiplication. -/
theorem lemma_3_5_closure_onesharp_add_mul {Sym : Type*} :
    (∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, addFamily F G ∈ OneSharp Sym) ∧
    (∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, mulFamily F G ∈ OneSharp Sym) := by
  constructor
  · rintro F ⟨p, M, hscM, hFM⟩ G ⟨q, N, hscN, hGN⟩
    refine ⟨Polynomial.C 1 + Polynomial.C 2 * p + Polynomial.C 2 * q,
      fun n ↦ (M n).sum (N n), ?_, ?_⟩
    · intro n
      rw [OneNFA.sc_sum]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := hscM n; have h2 := hscN n; omega
    · intro n x v hv
      simp only [addFamily_apply, binOpFamily_apply] at hv
      cases hF : F n x with
      | none => simp [hF] at hv
      | some a =>
        cases hG : G n x with
        | none => simp [hF, hG] at hv
        | some b =>
          simp only [hF, hG, Option.some.injEq] at hv
          rw [← hv, hFM n x a hF, hGN n x b hG, OneNFA.acceptCount_sum]
          push_cast; rfl
  · rintro F ⟨p, M, hscM, hFM⟩ G ⟨q, N, hscN, hGN⟩
    refine ⟨p * q, fun n ↦ (M n).prod (N n), ?_, ?_⟩
    · intro n
      rw [OneNFA.sc_prod, Polynomial.eval_mul]
      exact Nat.mul_le_mul (hscM n) (hscN n)
    · intro n x v hv
      simp only [mulFamily_apply, binOpFamily_apply] at hv
      cases hF : F n x with
      | none => simp [hF] at hv
      | some a =>
        cases hG : G n x with
        | none => simp [hF, hG] at hv
        | some b =>
          simp only [hF, hG, Option.some.injEq] at hv
          rw [← hv, hFM n x a hF, hGN n x b hG, OneNFA.acceptCount_prod]
          push_cast; rfl

/-- `OneGap = OneSharp - OneSharp` (first part of Lemma 3.3(1), used for Lemma 3.5(2)). -/
theorem oneGap_eq_sub_oneSharp {Sym : Type*} :
    OneGap Sym = subClass (OneSharp Sym) (OneSharp Sym) := by
  ext F
  constructor
  · rintro ⟨p, M, hsc, hF⟩
    let G : PartialIntFamily Sym := fun n x ↦
      (F n x).map (fun _ ↦ ((M n).acceptCount x : ℤ))
    let H : PartialIntFamily Sym := fun n x ↦
      (F n x).map (fun _ ↦ ((M n).rejectCount x : ℤ))
    refine ⟨G, ⟨p, M, hsc, ?_⟩, H,
      ⟨p, fun n ↦ (M n).flip, fun n ↦ by rw [OneNFA.sc_flip]; exact hsc n, ?_⟩, ?_⟩
    · intro n x v hv
      simp only [G] at hv
      cases hFx : F n x with
      | none => simp [hFx] at hv
      | some u => simp only [hFx, Option.map_some, Option.some.injEq] at hv; exact hv.symm
    · intro n x v hv
      simp only [H] at hv
      cases hFx : F n x with
      | none => simp [hFx] at hv
      | some u =>
        simp only [hFx, Option.map_some, Option.some.injEq] at hv
        rw [← hv, OneNFA.acceptCount_flip]
    · funext n x
      simp only [subFamily_apply, binOpFamily_apply, G, H]
      cases hFx : F n x with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        rw [hF n x u hFx, OneNFA.gap_eq_sub]
  · rintro ⟨G, ⟨p, M, hscM, hGM⟩, H, ⟨q, N, hscN, hHN⟩, rfl⟩
    refine ⟨Polynomial.C 1 + Polynomial.C 2 * p + Polynomial.C 2 * q,
      fun n ↦ (M n).dropReject.sum (N n).dropReject.flip, ?_, ?_⟩
    · intro n
      rw [OneNFA.sc_sum, OneNFA.sc_dropReject, OneNFA.sc_flip, OneNFA.sc_dropReject]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := hscM n; have h2 := hscN n; omega
    · intro n x v hv
      simp only [subFamily_apply, binOpFamily_apply] at hv
      cases hG : G n x with
      | none => simp [hG] at hv
      | some a =>
        cases hH : H n x with
        | none => simp [hG, hH] at hv
        | some b =>
          simp only [hG, hH, Option.some.injEq] at hv
          rw [← hv, hGM n x a hG, hHN n x b hH, OneNFA.gap_sum,
            OneNFA.gap_dropReject, OneNFA.gap_flip, OneNFA.gap_dropReject]
          ring

/-- **Lemma 3.5 (`counting-nfa-2023-web-posting-ver01.tex:812`) — `1Gap` closure**: `1Gap` is
closed under pointwise addition and multiplication. -/
theorem lemma_3_5_closure_onegap_add_mul {Sym : Type*} :
    (∀ F ∈ OneGap Sym, ∀ G ∈ OneGap Sym, addFamily F G ∈ OneGap Sym) ∧
    (∀ F ∈ OneGap Sym, ∀ G ∈ OneGap Sym, mulFamily F G ∈ OneGap Sym) := by
  have hadd := lemma_3_5_closure_onesharp_add_mul (Sym := Sym) |>.1
  have hmul := lemma_3_5_closure_onesharp_add_mul (Sym := Sym) |>.2
  constructor
  · intro F hF G hG
    rw [oneGap_eq_sub_oneSharp] at hF hG ⊢
    rcases hF with ⟨F1, hF1, F2, hF2, rfl⟩
    rcases hG with ⟨G1, hG1, G2, hG2, rfl⟩
    refine ⟨addFamily F1 G1, hadd F1 hF1 G1 hG1, addFamily F2 G2, hadd F2 hF2 G2 hG2, ?_⟩
    funext n x
    simp only [addFamily_apply, subFamily_apply, binOpFamily_apply]
    cases F1 n x <;> cases F2 n x <;> cases G1 n x <;> cases G2 n x <;>
      first | rfl | (simp only [Option.some.injEq]; ring)
  · intro F hF G hG
    rw [oneGap_eq_sub_oneSharp] at hF hG ⊢
    rcases hF with ⟨F1, hF1, F2, hF2, rfl⟩
    rcases hG with ⟨G1, hG1, G2, hG2, rfl⟩
    refine ⟨addFamily (mulFamily F1 G1) (mulFamily F2 G2),
      hadd _ (hmul F1 hF1 G1 hG1) _ (hmul F2 hF2 G2 hG2),
      addFamily (mulFamily F1 G2) (mulFamily F2 G1),
      hadd _ (hmul F1 hF1 G2 hG2) _ (hmul F2 hF2 G1 hG1), ?_⟩
    funext n x
    simp only [addFamily_apply, mulFamily_apply, subFamily_apply, binOpFamily_apply]
    cases F1 n x <;> cases F2 n x <;> cases G1 n x <;> cases G2 n x <;>
      first | rfl | (simp only [Option.some.injEq]; ring)

/-! ### 3. Lemma 3.2: Relationships among `1F_ℕ`, `1F_ℤ`, `1#`, `1Gap_{≥0}`, and `1Gap` -/

/-- State space for simulating a 1dft `M : OneDFT Σ Bool` by a 1nfa computing `f(x)` (if `≥ 0`)
and `-f(x)` (if `< 0`) as path counts. -/
private inductive DFTSimState (Q : ℕ) (B : ℕ) where
  | leader (q : Fin Q) (sign : Fin 3) -- 0 = not started, 1 = pos, 2 = neg
  | counter (q : Fin Q) (isPos : Bool) (idx : Fin B)
  | acc (idx : Fin B)
  | rej (idx : Fin B)
  deriving DecidableEq

private def dftSimStateEquiv (Q B : ℕ) :
    DFTSimState Q B ≃ (Fin Q × Fin 3) ⊕ (Fin Q × Bool × Fin B) ⊕ Fin B ⊕ Fin B where
  toFun := fun
    | .leader q s => Sum.inl (q, s)
    | .counter q b i => Sum.inr (Sum.inl (q, b, i))
    | .acc i => Sum.inr (Sum.inr (Sum.inl i))
    | .rej i => Sum.inr (Sum.inr (Sum.inr i))
  invFun := fun
    | Sum.inl (q, s) => .leader q s
    | Sum.inr (Sum.inl (q, b, i)) => .counter q b i
    | Sum.inr (Sum.inr (Sum.inl i)) => .acc i
    | Sum.inr (Sum.inr (Sum.inr i)) => .rej i
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | _ | _) <;> rfl

private instance instFintypeDFTSimState (Q B : ℕ) : Fintype (DFTSimState Q B) :=
  Fintype.ofEquiv _ (dftSimStateEquiv Q B).symm

private noncomputable def dftSimDelta {Sym : Type*} [Fintype Sym] (M : OneDFT Sym Bool) :
    DFTSimState M.numStates (2 ^ M.maxOutLen) → Endmarked Sym →
      Finset (DFTSimState M.numStates (2 ^ M.maxOutLen)) :=
  let B := 2 ^ M.maxOutLen
  fun s a ↦
    match s with
    | .acc _ => ∅
    | .rej _ => ∅
    | .leader q sign =>
      let res := M.delta q a
      let q' := res.1
      let w := res.2
      match a with
      | .right =>
        match sign with
        | 0 =>
          match w with
          | [] => ∅
          | true :: rest =>
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image DFTSimState.acc
          | false :: rest =>
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image DFTSimState.rej
        | 1 =>
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal w).image DFTSimState.acc
        | _ =>
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal w).image DFTSimState.rej
      | _ =>
        match sign with
        | 0 =>
          match w with
          | [] => {.leader q' 0}
          | true :: rest =>
            {.leader q' 1} ∪
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image
              (DFTSimState.counter q' true)
          | false :: rest =>
            {.leader q' 2} ∪
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image
              (DFTSimState.counter q' false)
        | 1 =>
          {.leader q' 1} ∪
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal w).image
            (DFTSimState.counter q' true)
        | _ =>
          {.leader q' 2} ∪
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal w).image
            (DFTSimState.counter q' false)
    | .counter q isPos _ =>
      let res := M.delta q a
      let q' := res.1
      let w := res.2
      let m := 2 ^ w.length
      match a with
      | .right =>
        if isPos then
          (Finset.univ.filter fun i : Fin B ↦ i.val < m).image DFTSimState.acc
        else
          (Finset.univ.filter fun i : Fin B ↦ i.val < m).image DFTSimState.rej
      | _ =>
        (Finset.univ.filter fun i : Fin B ↦ i.val < m).image (DFTSimState.counter q' isPos)

/-- Simulate a 1dft `M : OneDFT Σ Bool` by a 1nfa `H` with `sc(H) ≤ 5 * M.outputSize` such that
whenever `M.output x = trans v`, `#H(x) = v` (if `v ≥ 0`) and `#H̄(x) = -v` (if `v < 0`),
with `H.gap x = v` in all cases! -/
private noncomputable def OneDFT.toGapOneNFA {Sym : Type*} [Fintype Sym] (M : OneDFT Sym Bool) :
    OneNFA Sym :=
  let B := 2 ^ M.maxOutLen
  let accS : Finset (DFTSimState M.numStates B) := Finset.univ.image DFTSimState.acc
  let rejS : Finset (DFTSimState M.numStates B) := Finset.univ.image DFTSimState.rej
  OneNFA.ofFintype (.leader M.start 0) accS rejS
    (by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      cases h)
    (dftSimDelta M)

private lemma card_filter_lt_fin {B m : ℕ} (hm : m ≤ B) :
    (Finset.univ.filter fun i : Fin B ↦ i.val < m).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun (i : Fin B) _ ↦ i.val) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ h; exact Fin.ext h
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩

private lemma dftSim_counts {Sym : Type*} [Fintype Sym] (M : OneDFT Sym Bool) :
    ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
      (hlast : w.getLast hw = Endmarked.right) →
      (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
      let B := 2 ^ M.maxOutLen
      let accS : Finset (DFTSimState M.numStates B) := Finset.univ.image DFTSimState.acc
      let rejS : Finset (DFTSimState M.numStates B) := Finset.univ.image DFTSimState.rej
      (∀ q idx,
        nfaCountFrom accS rejS (dftSimDelta M) accS (.counter q true idx) w =
          2 ^ (M.runFrom q w).2.length ∧
        nfaCountFrom accS rejS (dftSimDelta M) rejS (.counter q true idx) w = 0 ∧
        nfaCountFrom accS rejS (dftSimDelta M) accS (.counter q false idx) w = 0 ∧
        nfaCountFrom accS rejS (dftSimDelta M) rejS (.counter q false idx) w =
          2 ^ (M.runFrom q w).2.length) ∧
      (∀ q,
        nfaCountFrom accS rejS (dftSimDelta M) accS (.leader q 1) w =
          bitsVal (M.runFrom q w).2 ∧
        nfaCountFrom accS rejS (dftSimDelta M) rejS (.leader q 1) w = 0 ∧
        nfaCountFrom accS rejS (dftSimDelta M) accS (.leader q 2) w = 0 ∧
        nfaCountFrom accS rejS (dftSimDelta M) rejS (.leader q 2) w =
          bitsVal (M.runFrom q w).2) ∧
      (∀ q,
        match (M.runFrom q w).2 with
        | [] =>
          nfaCountFrom accS rejS (dftSimDelta M) accS (.leader q 0) w = 0 ∧
          nfaCountFrom accS rejS (dftSimDelta M) rejS (.leader q 0) w = 0
        | true :: rest =>
          nfaCountFrom accS rejS (dftSimDelta M) accS (.leader q 0) w = bitsVal rest ∧
          nfaCountFrom accS rejS (dftSimDelta M) rejS (.leader q 0) w = 0
        | false :: rest =>
          nfaCountFrom accS rejS (dftSimDelta M) accS (.leader q 0) w = 0 ∧
          nfaCountFrom accS rejS (dftSimDelta M) rejS (.leader q 0) w = bitsVal rest) := by
  intro w
  let B := 2 ^ M.maxOutLen
  let accS : Finset (DFTSimState M.numStates B) := Finset.univ.image DFTSimState.acc
  let rejS : Finset (DFTSimState M.numStates B) := Finset.univ.image DFTSimState.rej
  have hnh_c : ∀ q b idx, (DFTSimState.counter q b idx : DFTSimState M.numStates B) ∉ accS ∧
      (DFTSimState.counter q b idx : DFTSimState M.numStates B) ∉ rejS := by
    intro q b idx
    constructor <;> simp only [accS, rejS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      <;> intro i hi <;> cases hi
  have hnh_l : ∀ q s, (DFTSimState.leader q s : DFTSimState M.numStates B) ∉ accS ∧
      (DFTSimState.leader q s : DFTSimState M.numStates B) ∉ rejS := by
    intro q s
    constructor <;> simp only [accS, rejS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      <;> intro i hi <;> cases hi
  dsimp only [accS, rejS] at hnh_c hnh_l
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons a ws ih =>
    intro _ hlast hinit
    cases ws with
    | nil =>
      have ha : a = Endmarked.right := by simpa using hlast
      subst ha
      have hrun : ∀ q, (M.runFrom q [.right]).2 = (M.delta q .right).2 := by
        intro q; simp [OneDFT.runFrom_cons]
      have hlen_le : ∀ q, (M.delta q .right).2.length ≤ M.maxOutLen :=
        fun q ↦ M.output_len_le q .right
      have hpow_le : ∀ q, 2 ^ (M.delta q .right).2.length ≤ B :=
        fun q ↦ Nat.pow_le_pow_right (by norm_num) (hlen_le q)
      have hval_le : ∀ q, bitsVal (M.delta q .right).2 ≤ B :=
        fun q ↦ (le_of_lt (bitsVal_lt_two_pow _)).trans (hpow_le q)
      have hacc1 : ∀ i : Fin B,
          nfaCountFrom (Finset.univ.image DFTSimState.acc) (Finset.univ.image DFTSimState.rej)
            (dftSimDelta M) (Finset.univ.image DFTSimState.acc) (.acc i) [] = 1 := by
        intro i; have hm : DFTSimState.acc i ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [nfaCountFrom_of_mem_acc hm]; simp
      have hacc0 : ∀ i : Fin B,
          nfaCountFrom (Finset.univ.image DFTSimState.acc) (Finset.univ.image DFTSimState.rej)
            (dftSimDelta M) (Finset.univ.image DFTSimState.rej) (.acc i) [] = 0 := by
        intro i; have hm : DFTSimState.acc i ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [nfaCountFrom_of_mem_acc hm]; simp
      have hrej0 : ∀ i : Fin B,
          nfaCountFrom (Finset.univ.image DFTSimState.acc) (Finset.univ.image DFTSimState.rej)
            (dftSimDelta M) (Finset.univ.image DFTSimState.acc) (.rej i) [] = 0 := by
        intro i; have hm : DFTSimState.rej i ∈ rejS := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [nfaCountFrom_of_mem_rej hm]; simp
      have hrej1 : ∀ i : Fin B,
          nfaCountFrom (Finset.univ.image DFTSimState.acc) (Finset.univ.image DFTSimState.rej)
            (dftSimDelta M) (Finset.univ.image DFTSimState.rej) (.rej i) [] = 1 := by
        intro i; have hm : DFTSimState.rej i ∈ rejS := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [nfaCountFrom_of_mem_rej hm]; simp
      have hds_c : ∀ q bp idx, dftSimDelta M (.counter q bp idx) .right =
          if bp then
            (Finset.univ.filter fun i : Fin B ↦ i.val < 2 ^ (M.delta q .right).2.length).image
              DFTSimState.acc
          else
            (Finset.univ.filter fun i : Fin B ↦ i.val < 2 ^ (M.delta q .right).2.length).image
              DFTSimState.rej := fun _ _ _ ↦ rfl
      have hds_l1 : ∀ q, dftSimDelta M (.leader q 1) .right =
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal (M.delta q .right).2).image
            DFTSimState.acc := fun _ ↦ rfl
      have hds_l2 : ∀ q, dftSimDelta M (.leader q 2) .right =
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal (M.delta q .right).2).image
            DFTSimState.rej := fun _ ↦ rfl
      have hds_l0 : ∀ q, dftSimDelta M (.leader q 0) .right =
          match (M.delta q .right).2 with
          | [] => ∅
          | true :: rest =>
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image DFTSimState.acc
          | false :: rest =>
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image DFTSimState.rej :=
        fun _ ↦ rfl
      refine ⟨?_, ?_, ?_⟩
      · intro q idx
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hrun, hds_c]
          simp only [↓reduceIte]
          rw [Finset.sum_image (by intro x _ y _ h; exact DFTSimState.acc.inj h)]
          simp only [hacc1, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin (hpow_le q)]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hds_c]
          simp only [↓reduceIte]
          rw [Finset.sum_image (by intro x _ y _ h; exact DFTSimState.acc.inj h)]
          simp [hacc0]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hds_c]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_image (by intro x _ y _ h; exact DFTSimState.rej.inj h)]
          simp [hrej0]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hrun, hds_c]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_image (by intro x _ y _ h; exact DFTSimState.rej.inj h)]
          simp only [hrej1, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin (hpow_le q)]
      · intro q
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hrun, hds_l1,
            Finset.sum_image (by intro x _ y _ h; exact DFTSimState.acc.inj h)]
          simp only [hacc1, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin (hval_le q)]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l1,
            Finset.sum_image (by intro x _ y _ h; exact DFTSimState.acc.inj h)]
          simp [hacc0]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l2,
            Finset.sum_image (by intro x _ y _ h; exact DFTSimState.rej.inj h)]
          simp [hrej0]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hrun, hds_l2,
            Finset.sum_image (by intro x _ y _ h; exact DFTSimState.rej.inj h)]
          simp only [hrej1, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin (hval_le q)]
      · intro q
        rw [hrun]
        cases hw : (M.delta q .right).2 with
        | nil =>
          constructor <;>
            (rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw]
             simp)
        | cons b rest =>
          have hrest_le : bitsVal rest ≤ B := by
            have := bitsVal_lt_two_pow rest
            have hrl : rest.length ≤ M.maxOutLen := by
              have := hlen_le q; rw [hw] at this; simp only [List.length_cons] at this; omega
            exact (le_of_lt this).trans (Nat.pow_le_pow_right (by norm_num) hrl)
          cases b
          · constructor
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_image (by intro x _ y _ h; exact DFTSimState.rej.inj h)]
              simp [hrej0]
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_image (by intro x _ y _ h; exact DFTSimState.rej.inj h)]
              simp only [hrej1, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin hrest_le]
          · constructor
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_image (by intro x _ y _ h; exact DFTSimState.acc.inj h)]
              simp only [hacc1, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin hrest_le]
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_image (by intro x _ y _ h; exact DFTSimState.acc.inj h)]
              simp [hacc0]
    | cons b bs =>
      have ha : a ≠ Endmarked.right := hinit a (by simp)
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hlast' : (b :: bs).getLast hne = Endmarked.right := by
        simpa [List.getLast_cons hne] using hlast
      have hinit' : ∀ y ∈ (b :: bs).dropLast, y ≠ Endmarked.right := fun y hy ↦
        hinit y (by simp [hy])
      rcases ih hne hlast' hinit' with ⟨ih_c, ih_l, ih_0⟩
      have hds_c : ∀ q bp idx, dftSimDelta M (.counter q bp idx) a =
          (Finset.univ.filter fun i : Fin B ↦ i.val < 2 ^ (M.delta q a).2.length).image
            (DFTSimState.counter (M.delta q a).1 bp) := fun q bp idx ↦ by
        cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
      have hds_l1 : ∀ q, dftSimDelta M (.leader q 1) a =
          {.leader (M.delta q a).1 1} ∪
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal (M.delta q a).2).image
            (DFTSimState.counter (M.delta q a).1 true) := fun q ↦ by
        cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
      have hds_l2 : ∀ q, dftSimDelta M (.leader q 2) a =
          {.leader (M.delta q a).1 2} ∪
          (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal (M.delta q a).2).image
            (DFTSimState.counter (M.delta q a).1 false) := fun q ↦ by
        cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
      have hds_l0 : ∀ q, dftSimDelta M (.leader q 0) a =
          match (M.delta q a).2 with
          | [] => {.leader (M.delta q a).1 0}
          | true :: rest =>
            {.leader (M.delta q a).1 1} ∪
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image
              (DFTSimState.counter (M.delta q a).1 true)
          | false :: rest =>
            {.leader (M.delta q a).1 2} ∪
            (Finset.univ.filter fun i : Fin B ↦ i.val < bitsVal rest).image
              (DFTSimState.counter (M.delta q a).1 false) := fun q ↦ by
        cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
      have hlen_le : ∀ q, (M.delta q a).2.length ≤ M.maxOutLen :=
        fun q ↦ M.output_len_le q a
      have hpow_le : ∀ q, 2 ^ (M.delta q a).2.length ≤ B :=
        fun q ↦ Nat.pow_le_pow_right (by norm_num) (hlen_le q)
      have hval_le : ∀ q, bitsVal (M.delta q a).2 ≤ B :=
        fun q ↦ (le_of_lt (bitsVal_lt_two_pow _)).trans (hpow_le q)
      have hrun_eq : ∀ q, (M.runFrom q (a :: b :: bs)).2 =
          (M.delta q a).2 ++ (M.runFrom (M.delta q a).1 (b :: bs)).2 := fun q ↦ by
        rw [OneDFT.runFrom_cons]
      refine ⟨?_, ?_, ?_⟩
      · intro q idx
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hrun_eq, hds_c,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2)]
          simp only [(ih_c _ _).1, Finset.sum_const, smul_eq_mul, card_filter_lt_fin (hpow_le q),
            List.length_append, pow_add]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hds_c,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2)]
          simp [(ih_c _ _).2.1]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hds_c,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2)]
          simp [(ih_c _ _).2.2.1]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_c _ _ _).1 (hnh_c _ _ _).2, hrun_eq, hds_c,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2)]
          simp only [(ih_c _ _).2.2.2, Finset.sum_const, smul_eq_mul,
            card_filter_lt_fin (hpow_le q), List.length_append, pow_add]
      · intro q
        have hdisj_lc : ∀ (q' : Fin M.numStates) (s0 : Fin 3) (bp : Bool)
            (S : Finset (Fin B)),
            Disjoint ({DFTSimState.leader q' s0} : Finset (DFTSimState M.numStates B))
              (S.image (DFTSimState.counter q' bp)) := by
          intro q' s0 bp S
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_image, not_exists, not_and]
          intro _ _ h; cases h
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hrun_eq, bitsVal_append,
            hds_l1, Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
            (ih_l _).1]
          simp only [(ih_c _ _).1, Finset.sum_const, smul_eq_mul, card_filter_lt_fin (hval_le q)]
          ring
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l1,
            Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
            (ih_l _).2.1]
          simp [(ih_c _ _).2.1]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l2,
            Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
            (ih_l _).2.2.1]
          simp [(ih_c _ _).2.2.1]
        · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hrun_eq, bitsVal_append,
            hds_l2, Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
            Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
            (ih_l _).2.2.2]
          simp only [(ih_c _ _).2.2.2, Finset.sum_const, smul_eq_mul,
            card_filter_lt_fin (hval_le q)]
          ring
      · intro q
        have hdisj_lc : ∀ (q' : Fin M.numStates) (s0 : Fin 3) (bp : Bool)
            (S : Finset (Fin B)),
            Disjoint ({DFTSimState.leader q' s0} : Finset (DFTSimState M.numStates B))
              (S.image (DFTSimState.counter q' bp)) := by
          intro q' s0 bp S
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_image, not_exists, not_and]
          intro _ _ h; cases h
        rw [hrun_eq]
        cases hw : (M.delta q a).2 with
        | nil =>
          simp only [List.nil_append]
          have h0 := ih_0 (M.delta q a).1
          cases hrest : (M.runFrom (M.delta q a).1 (b :: bs)).2 with
          | nil =>
            rw [hrest] at h0
            constructor <;>
              (rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw]
               simp [h0])
          | cons d ds =>
            rw [hrest] at h0
            cases d <;> constructor <;>
              (rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw]
               simp [h0])
        | cons d ds =>
          have hds_le : bitsVal ds ≤ B := by
            have := bitsVal_lt_two_pow ds
            have hrl : ds.length ≤ M.maxOutLen := by
              have := hlen_le q; rw [hw] at this; simp only [List.length_cons] at this; omega
            exact (le_of_lt this).trans (Nat.pow_le_pow_right (by norm_num) hrl)
          simp only [List.cons_append]
          cases d
          · constructor
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
                Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
                (ih_l _).2.2.1]
              simp [(ih_c _ _).2.2.1]
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
                Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
                (ih_l _).2.2.2, bitsVal_append]
              simp only [(ih_c _ _).2.2.2, Finset.sum_const, smul_eq_mul,
                card_filter_lt_fin hds_le]
              ring
          · constructor
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
                Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
                (ih_l _).1, bitsVal_append]
              simp only [(ih_c _ _).1, Finset.sum_const, smul_eq_mul, card_filter_lt_fin hds_le]
              ring
            · rw [nfaCountFrom_cons_of_not_halt (hnh_l _ _).1 (hnh_l _ _).2, hds_l0, hw,
                Finset.sum_union (hdisj_lc _ _ _ _), Finset.sum_singleton,
                Finset.sum_image (by intro x _ y _ h; exact (DFTSimState.counter.inj h).2.2),
                (ih_l _).2.1]
              simp [(ih_c _ _).2.1]

private lemma OneDFT.toGapOneNFA_sc_le {Sym : Type*} [Fintype Sym] (M : OneDFT Sym Bool) :
    M.toGapOneNFA.sc ≤ 7 * M.outputSize := by
  have hB : 2 ^ M.maxOutLen ≤ ∑ i ∈ Finset.range (M.maxOutLen + 1), (Fintype.card Bool) ^ i := by
    simpa [Fintype.card_bool] using M.card_pow_maxOutLen_le
  have hpos : 1 ≤ 2 ^ M.maxOutLen := Nat.one_le_two_pow
  have hQ : M.numStates ≤ M.outputSize := by
    rw [OneDFT.outputSize_eq]
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hpos hB)
  have hQB : M.numStates * 2 ^ M.maxOutLen ≤ M.outputSize := by
    rw [OneDFT.outputSize_eq]
    exact Nat.mul_le_mul_left _ hB
  have hB_le : 2 ^ M.maxOutLen ≤ M.outputSize := by
    have hq1 : 1 ≤ M.numStates := Fin.pos M.start
    calc 2 ^ M.maxOutLen = 1 * 2 ^ M.maxOutLen := (one_mul _).symm
      _ ≤ M.numStates * 2 ^ M.maxOutLen := Nat.mul_le_mul_right _ hq1
      _ ≤ M.outputSize := hQB
  rw [OneDFT.toGapOneNFA, OneNFA.sc_ofFintype, Fintype.card_congr (dftSimStateEquiv M.numStates _)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith

private lemma OneDFT.toGapOneNFA_eval {Sym : Type*} [Fintype Sym] (M : OneDFT Sym Bool)
    (x : List Sym) (v : ℤ) (hv : M.output x = trans v) :
    (0 ≤ v → M.toGapOneNFA.acceptCount x = v.natAbs) ∧
    (M.toGapOneNFA.gap x = v) := by
  have h0 := (dftSim_counts M (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
    (fun _ ha ↦ endmarked_dropLast_ne_right x ha)).2.2 M.start
  have hout : (M.runFrom M.start (endmarked x)).2 = trans v := by
    rw [← OneDFT.output_eq_runFrom, hv]
  rw [hout] at h0
  rw [OneDFT.toGapOneNFA, OneNFA.gap_ofFintype, OneNFA.acceptCount_ofFintype]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [trans_zero] at h0
    refine ⟨fun _ ↦ by simpa using h0.1, ?_⟩
    simp [h0.1, h0.2]
  · by_cases hvp : 0 < v
    · simp only [trans_pos hvp, bitsVal_binNat] at h0
      refine ⟨fun _ ↦ h0.1, ?_⟩
      rw [h0.1, h0.2]
      omega
    · have hvn : v < 0 := lt_of_le_of_ne (not_lt.mp hvp) hv0
      simp only [trans_neg hvn, bitsVal_binNat] at h0
      refine ⟨fun hge ↦ absurd hge (not_le.mpr hvn), ?_⟩
      rw [h0.1, h0.2]
      omega

/-- **Lemma 3.2 (`counting-nfa-2023-web-posting-ver01.tex:743`)**:
`(1) 1F_ℕ ⊊ 1# ⊆ 1Gap_{≥ 0}` and `(2) 1F_ℤ ⊈ 1Gap_{≥ 0}` and `1F_ℤ ⊆ 1Gap`. -/
theorem lemma_3_2_inclusion_1F_to_1sharp :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym],
      OneFNat Sym ⊆ OneSharp Sym ∧ OneSharp Sym ⊆ OneGapNonneg Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), OneFNat Sym ≠ OneSharp Sym) ∧
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym],
      ¬ (OneFInt Sym ⊆ OneGapNonneg Sym) ∧ OneFInt Sym ⊆ OneGap Sym) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Sym _ _
    constructor
    · rintro F ⟨⟨p, M, hsz, hM⟩, hnn⟩
      refine ⟨Polynomial.C 7 * p, fun n ↦ (M n).toGapOneNFA, ?_, ?_⟩
      · intro n
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        exact (M n).toGapOneNFA_sc_le.trans (Nat.mul_le_mul_left 7 (hsz n))
      · intro n x v hv
        have hge := hnn n x v hv
        have hev := ((M n).toGapOneNFA_eval x v (hM n x v hv)).1 hge
        rw [hev]
        exact (Int.natAbs_of_nonneg hge).symm
    · rintro F ⟨p, M, hsc, hM⟩
      refine ⟨⟨p, fun n ↦ (M n).dropReject, fun n ↦ by rw [OneNFA.sc_dropReject]; exact hsc n,
        fun n x v hv ↦ ?_⟩, fun n x v hv ↦ ?_⟩
      · rw [OneNFA.gap_dropReject]; exact hM n x v hv
      · rw [hM n x v hv]; exact Int.natCast_nonneg _
  · -- Strictness 1F_ℕ ≠ 1#: assuming 1F_ℕ = 1# implies 1D = 1N, contradicting oneD_ne_oneN.
    classical
    rcases oneD_ne_oneN with ⟨Sym, hF, hN, hne⟩
    refine ⟨Sym, hF, hN, fun heq ↦ hne ?_⟩
    apply Set.Subset.antisymm (Class1D_subset_Class1U.trans Class1U_subset_Class1N)
    intro L hL
    rw [mem_Class1N_iff_oneNFA] at hL
    rcases hL with ⟨p, M, hsc, hsol⟩
    let F : PartialIntFamily Sym := fun n x ↦
      if x ∈ (L n).yes ∪ (L n).no then some ((M n).acceptCount x : ℤ) else none
    have hFsharp : F ∈ OneSharp Sym :=
      ⟨p, M, hsc, fun n x v hv ↦ by
        simp only [F] at hv
        split_ifs at hv with hx
        exact (Option.some.inj hv).symm⟩
    rw [← heq] at hFsharp
    rcases hFsharp.1 with ⟨q, T, hsz, hT⟩
    -- Build a 1dfa K_n simulating T_n and accepting iff T_n emits any bit.
    let deltaD (n : ℕ) : Fin (T n).numStates × Bool ⊕ Bool → Endmarked Sym →
        Finset (Fin (T n).numStates × Bool ⊕ Bool) := fun s a ↦
      match s with
      | Sum.inr _ => ∅
      | Sum.inl (st, seen) =>
        let r := (T n).delta st a
        let seen' := seen || !r.2.isEmpty
        match a with
        | .right => {Sum.inr seen'}
        | _ => {Sum.inl (r.1, seen')}
    let makeDFA (n : ℕ) : OneNFA Sym :=
      OneNFA.ofFintype (Sum.inl ((T n).start, false))
        {Sum.inr true} {Sum.inr false} (by simp) (deltaD n)
    have hK_det : ∀ n, (makeDFA n).IsOneDFA := by
      intro n s hsa hsr a
      refine OneNFA.card_delta_ofFintype_eq (Sum.inl ((T n).start, false))
        {Sum.inr true} {Sum.inr false} _ _ 1 ?_ s hsa hsr a
      intro u hu1 hu2 a'
      rcases u with ⟨st, seen⟩ | b
      · cases a' <;> simp [deltaD]
      · cases b
        · exact absurd rfl (Finset.mem_singleton.not.mp hu2)
        · exact absurd rfl (Finset.mem_singleton.not.mp hu1)
    have hK_eval : ∀ n x b,
        nfaCountFrom {Sum.inr true} {Sum.inr false} (deltaD n)
          {Sum.inr b} (Sum.inl ((T n).start, false)) (endmarked x) =
        if (!((T n).output x).isEmpty) = b then 1 else 0 := by
      intro n x b
      have hstep : ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
          (hlast : w.getLast hw = Endmarked.right) →
          (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
          ∀ st seen,
            nfaCountFrom {Sum.inr true} {Sum.inr false} (deltaD n) {Sum.inr b}
              (Sum.inl (st, seen)) w =
            if (seen || !((T n).runFrom st w).2.isEmpty) = b then 1 else 0 := by
        intro w
        induction w with
        | nil => intro h; exact absurd rfl h
        | cons a ws ih =>
          intro _ hlast hinit st seen
          have hnh1 : (Sum.inl (st, seen) : Fin (T n).numStates × Bool ⊕ Bool) ∉
              ({Sum.inr true} : Finset _) := by simp
          have hnh2 : (Sum.inl (st, seen) : Fin (T n).numStates × Bool ⊕ Bool) ∉
              ({Sum.inr false} : Finset _) := by simp
          rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
          cases ws with
          | nil =>
            have ha : a = Endmarked.right := by simpa using hlast
            subst ha
            have hds : deltaD n (Sum.inl (st, seen)) .right =
                {Sum.inr (seen || !((T n).delta st .right).2.isEmpty)} := rfl
            rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
            simp only [OneDFT.runFrom_cons, OneDFT.runFrom_nil, List.append_nil]
            cases b <;> cases (seen || !((T n).delta st .right).2.isEmpty) <;> simp
          | cons d ds =>
            have ha : a ≠ Endmarked.right := hinit a (by simp)
            have hne' : d :: ds ≠ [] := List.cons_ne_nil _ _
            have hlast' : (d :: ds).getLast hne' = Endmarked.right := by
              simpa [List.getLast_cons hne'] using hlast
            have hinit' : ∀ y ∈ (d :: ds).dropLast, y ≠ Endmarked.right := fun y hy ↦
              hinit y (by simp [hy])
            have hds : deltaD n (Sum.inl (st, seen)) a =
                {Sum.inl (((T n).delta st a).1, seen || !((T n).delta st a).2.isEmpty)} := by
              cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
            rw [hds, Finset.sum_singleton, ih hne' hlast' hinit']
            simp only [OneDFT.runFrom_cons, List.isEmpty_append, Bool.not_and, Bool.or_assoc]
      simpa [OneDFT.output_eq_runFrom] using
        hstep (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
          (fun _ ha ↦ endmarked_dropLast_ne_right x ha) (T n).start false
    refine ⟨Polynomial.C 2 * q + Polynomial.C 2, makeDFA, ?_, ?_⟩
    · intro n
      have hq : (T n).numStates ≤ (T n).outputSize := by
        rw [OneDFT.outputSize_eq]
        exact Nat.le_mul_of_pos_right _
          (lt_of_lt_of_le (pow_pos (by norm_num) _) (T n).card_pow_maxOutLen_le)
      have hsc_eq : (makeDFA n).sc = 2 * (T n).numStates + 2 := by
        dsimp only [makeDFA]
        rw [OneNFA.sc_ofFintype, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]
        ring
      rw [hsc_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have := hsz n; omega
    · intro n
      refine ⟨hK_det n, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hFx : F n x = some ((M n).acceptCount x : ℤ) := by
          simp [F, hx]
        have hout := hT n x _ hFx
        have hpos := (hsol n).1 x hx
        have hne_tr : trans ((M n).acceptCount x : ℤ) ≠ [] := by
          rw [trans_pos (by exact_mod_cast hpos)]; exact List.cons_ne_nil _ _
        dsimp only [makeDFA]
        rw [OneNFA.acceptCount_ofFintype, hK_eval n x true, hout]
        simp [List.isEmpty_eq_false_iff.mpr hne_tr]
      · have hFx : F n x = some ((M n).acceptCount x : ℤ) := by
          simp [F, hx]
        have hout := hT n x _ hFx
        have hzero := (hsol n).2 x hx
        dsimp only [makeDFA]
        rw [OneNFA.rejectCount_ofFintype, hK_eval n x false, hout, hzero,
          Nat.cast_zero, trans_zero]
        simp
  · intro Sym _ _
    constructor
    · -- Constant -1 family is in 1F_ℤ but not in 1Gap_{≥ 0}.
      intro hsub
      let Fneg : PartialIntFamily Sym := fun _ _ ↦ some (-1)
      have hmem : Fneg ∈ OneFInt Sym := by
        let T : OneDFT Sym Bool :=
          { numStates := 1
            start := 0
            delta := fun _ a ↦ (0, match a with | .left => [false, true] | _ => []) }
        refine ⟨Polynomial.C 10, fun _ ↦ T, fun _ ↦ ?_, fun n x v hv ↦ ?_⟩
        · have hmax : T.maxOutLen ≤ 2 := by
            refine Finset.sup_le fun p _ ↦ ?_
            cases p.2 <;> simp [T]
          have hsum : ∑ i ∈ Finset.range (T.maxOutLen + 1), (Fintype.card Bool) ^ i ≤
              ∑ i ∈ Finset.range 3, 2 ^ i := by
            rw [Fintype.card_bool]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          have h3 : ∑ i ∈ Finset.range 3, 2 ^ i = 7 := by decide
          have hsz_eq : T.outputSize =
              1 * ∑ i ∈ Finset.range (T.maxOutLen + 1), (Fintype.card Bool) ^ i :=
            OneDFT.outputSize_eq T
          rw [hsz_eq, one_mul, Polynomial.eval_C]
          omega
        · have hv' : v = -1 := (Option.some.inj hv).symm
          subst hv'
          have hrun : ∀ (w : List (Endmarked Sym)), (∀ a ∈ w, a ≠ .left) →
            (T.runFrom 0 w).2 = [] := by
            intro w
            induction w with
            | nil => intro _; rw [OneDFT.runFrom_nil]
            | cons a ws ih =>
              intro ha
              have ha' : a ≠ .left := ha a (by simp)
              have hws : ∀ y ∈ ws, y ≠ .left := fun y hy ↦ ha y (by simp [hy])
              simp only [OneDFT.runFrom_cons]
              simp [T, ih hws]
          have hno : ∀ a ∈ x.map Endmarked.sym ++ [Endmarked.right], a ≠ .left := by
            intro a ha
            rcases List.mem_append.mp ha with hx | hr
            · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; intro h; cases h
            · rcases List.mem_singleton.mp hr with rfl; intro h; cases h
          have hout : T.output x = [false, true] := by
            simp only [OneDFT.output_eq_runFrom, endmarked_eq_cons, OneDFT.runFrom_cons, T,
              hrun _ hno, List.append_nil]
          rw [hout, trans_neg (by norm_num : (-1 : ℤ) < 0)]
          have hb1 : binNat 1 = [true] := by
            rw [show (1 : ℕ) = 2 ^ 0 by rfl, binNat_two_pow]; rfl
          simp [hb1]
      have hnn := (hsub hmem).2 0 [] (-1) rfl
      omega
    · rintro F ⟨p, M, hsz, hM⟩
      refine ⟨Polynomial.C 7 * p, fun n ↦ (M n).toGapOneNFA, ?_, ?_⟩
      · intro n
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        exact (M n).toGapOneNFA_sc_le.trans (Nat.mul_le_mul_left 7 (hsz n))
      · intro n x v hv
        exact ((M n).toGapOneNFA_eval x v (hM n x v hv)).2.symm

/-! ### 4. Lemma 3.3: Characterizations of `1Gap` -/

/-- A 1-state 1dft computing `trans(2 ^ (k * (|x| + 2)))` with `outputSize ≤ 16 * (2 ^ k)^2`. -/
private noncomputable def powTwoDFT (Sym : Type*) (k : ℕ) : OneDFT Sym Bool where
  numStates := 1
  start := 0
  delta := fun _ a ↦
    match a with
    | .left => (0, true :: true :: List.replicate (2 * k) false)
    | .sym _ => (0, List.replicate k false)
    | .right => (0, [])

private lemma powTwoDFT_output (Sym : Type*) (k : ℕ) (x : List Sym) :
    (powTwoDFT Sym k).output x = trans ((2 ^ k) ^ (x.length + 2) : ℤ) := by
  have hrun : ∀ (u : List Sym),
      ((powTwoDFT Sym k).runFrom (powTwoDFT Sym k).start
        (u.map Endmarked.sym ++ [Endmarked.right])).2 =
        List.replicate (k * u.length) false := by
    intro u
    induction u with
    | nil => simp [OneDFT.runFrom_cons, OneDFT.runFrom_nil, powTwoDFT]
    | cons c cs ih =>
      simp only [List.map_cons, List.cons_append, OneDFT.runFrom_cons, List.length_cons]
      have hd : (powTwoDFT Sym k).delta (powTwoDFT Sym k).start (.sym c) =
          ((powTwoDFT Sym k).start, List.replicate k false) := rfl
      rw [hd, ih, mul_add, mul_one, add_comm, List.replicate_add]
  have hout : (powTwoDFT Sym k).output x =
      true :: true :: List.replicate (2 * k + k * x.length) false := by
    rw [OneDFT.output_eq_runFrom, endmarked_eq_cons, OneDFT.runFrom_cons]
    have hd : (powTwoDFT Sym k).delta (powTwoDFT Sym k).start .left =
        ((powTwoDFT Sym k).start, true :: true :: List.replicate (2 * k) false) := rfl
    rw [hd, hrun x, List.cons_append, List.cons_append, List.replicate_add]
  have hpos : (0 : ℤ) < ((2 ^ k) ^ (x.length + 2) : ℤ) := by positivity
  rw [hout, trans_pos hpos]
  congr 1
  have hnat : (((2 ^ k) ^ (x.length + 2) : ℤ)).natAbs = 2 ^ (2 * k + k * x.length) := by
    rw [← pow_mul]
    have hexp : k * (x.length + 2) = 2 * k + k * x.length := by ring
    rw [hexp]
    exact_mod_cast Int.natAbs_natCast (2 ^ (2 * k + k * x.length))
  rw [hnat]
  exact (binNat_two_pow _).symm

private lemma powTwoDFT_outputSize_le (Sym : Type*) [Fintype Sym] (k : ℕ) :
    (powTwoDFT Sym k).outputSize ≤ 16 * (2 ^ k) ^ 2 := by
  have hmax : (powTwoDFT Sym k).maxOutLen ≤ 2 * k + 2 := by
    refine Finset.sup_le fun p _ ↦ ?_
    cases p.2 <;>
      simp only [powTwoDFT, List.length_cons, List.length_replicate, List.length_nil] <;> omega
  have hsum : ∑ i ∈ Finset.range ((powTwoDFT Sym k).maxOutLen + 1), (Fintype.card Bool) ^ i ≤
      ∑ i ∈ Finset.range (2 * k + 3), 2 ^ i := by
    rw [Fintype.card_bool]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, pow_succ']
      omega
  have h1 := hsum.trans (hgeom (2 * k + 3))
  have hpow : 2 ^ (2 * k + 3) = 8 * (2 ^ k) ^ 2 := by
    rw [pow_add, mul_comm 2 k, pow_mul]; norm_num; ring
  have hsz_eq : (powTwoDFT Sym k).outputSize =
      1 * ∑ i ∈ Finset.range ((powTwoDFT Sym k).maxOutLen + 1), (Fintype.card Bool) ^ i :=
    OneDFT.outputSize_eq (powTwoDFT Sym k)
  rw [hsz_eq, one_mul]
  omega

/-- **Lemma 3.3 (`counting-nfa-2023-web-posting-ver01.tex:767`)**:
`(1) 1Gap = 1# - 1# = 1# - 1F_ℕ = 1F_ℕ - 1#` and `(2) 1Gap = 1Gap - 1Gap`. -/
theorem lemma_3_3_one_gap_character {Sym : Type*} [Fintype Sym] :
    (OneGap Sym = subClass (OneSharp Sym) (OneSharp Sym) ∧
     OneGap Sym = subClass (OneSharp Sym) (OneFNat Sym) ∧
     OneGap Sym = subClass (OneFNat Sym) (OneSharp Sym)) ∧
    OneGap Sym = subClass (OneGap Sym) (OneGap Sym) := by
  have h1F_sub : OneFNat Sym ⊆ OneSharp Sym := by
    rintro F ⟨⟨p, M, hsz, hM⟩, hnn⟩
    refine ⟨Polynomial.C 7 * p, fun n ↦ (M n).toGapOneNFA, ?_, ?_⟩
    · intro n
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact (M n).toGapOneNFA_sc_le.trans (Nat.mul_le_mul_left 7 (hsz n))
    · intro n x v hv
      have hge := hnn n x v hv
      have hev := ((M n).toGapOneNFA_eval x v (hM n x v hv)).1 hge
      rw [hev]
      exact (Int.natAbs_of_nonneg hge).symm
  have hsub_1F_r :
      subClass (OneSharp Sym) (OneFNat Sym) ⊆ subClass (OneSharp Sym) (OneSharp Sym) := by
    rintro F ⟨G, hG, H, hH, rfl⟩; exact ⟨G, hG, H, h1F_sub hH, rfl⟩
  have hsub_1F_l :
      subClass (OneFNat Sym) (OneSharp Sym) ⊆ subClass (OneSharp Sym) (OneSharp Sym) := by
    rintro F ⟨G, hG, H, hH, rfl⟩; exact ⟨G, h1F_sub hG, H, hH, rfl⟩
  have hsharp_to_r :
      subClass (OneSharp Sym) (OneSharp Sym) ⊆ subClass (OneSharp Sym) (OneFNat Sym) := by
    rintro F ⟨G, ⟨p, M, hscM, hGM⟩, H, ⟨q, N, hscN, hHN⟩, rfl⟩
    -- Put each N n into counting-preserving power-of-two BNF with factor 2^(k n).
    have hbnf := fun n ↦ (N n).exists_counting_pow2_bnf
    choose N' k hN'bnf hN'acc hk_le hN'sc using hbnf
    let G' : PartialIntFamily Sym := fun n x ↦
      match G n x, H n x with
      | some _, some _ => some (((M n).acceptCount x + (N' n).rejectCount x : ℕ) : ℤ)
      | _, _ => none
    let H' : PartialIntFamily Sym := fun n x ↦
      match G n x, H n x with
      | some _, some _ => some (((2 ^ k n) ^ (x.length + 2) : ℕ) : ℤ)
      | _, _ => none
    refine ⟨G', ?_, H', ?_, ?_⟩
    · refine ⟨Polynomial.C 1 + Polynomial.C 2 * p + Polynomial.C 14 * q,
        fun n ↦ (M n).sum (N' n).flip, ?_, ?_⟩
      · intro n
        rw [OneNFA.sc_sum, OneNFA.sc_flip]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        have := hscM n; have := hscN n; have := hN'sc n; omega
      · intro n x v hv
        simp only [G'] at hv
        cases hGx : G n x <;> cases hHx : H n x <;>
          simp only [hGx, hHx, Option.some.injEq, reduceCtorEq] at hv
        rw [← hv, OneNFA.acceptCount_sum, OneNFA.acceptCount_flip]
    · refine ⟨⟨Polynomial.C 64 * q * q, fun n ↦ powTwoDFT Sym (k n), ?_, ?_⟩, ?_⟩
      · intro n
        have h1 := powTwoDFT_outputSize_le Sym (k n)
        have h2 : (2 ^ k n) ^ 2 ≤ (2 * q.eval n) ^ 2 :=
          Nat.pow_le_pow_left ((hk_le n).trans (Nat.mul_le_mul_left 2 (hscN n))) 2
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        nlinarith
      · intro n x v hv
        simp only [H'] at hv
        cases hGx : G n x <;> cases hHx : H n x <;>
          simp only [hGx, hHx, Option.some.injEq, reduceCtorEq] at hv
        rw [← hv, powTwoDFT_output]; push_cast; rfl
      · intro n x v hv
        simp only [H'] at hv
        cases hGx : G n x <;> cases hHx : H n x <;>
          simp only [hGx, hHx, Option.some.injEq, reduceCtorEq] at hv
        rw [← hv]; exact Int.natCast_nonneg _
    · funext n x
      simp only [subFamily_apply, binOpFamily_apply, G', H']
      cases hGx : G n x with
      | none => rfl
      | some a =>
        cases hHx : H n x with
        | none => rfl
        | some b =>
          simp only [Option.some.injEq]
          have ha := hGM n x a hGx
          have hb := hHN n x b hHx
          have htot := (hN'bnf n).2.2 x
          have hacc := hN'acc n x
          omega
  have hsharp_to_l :
      subClass (OneSharp Sym) (OneSharp Sym) ⊆ subClass (OneFNat Sym) (OneSharp Sym) := by
    rintro F ⟨G, ⟨p, M, hscM, hGM⟩, H, ⟨q, N, hscN, hHN⟩, rfl⟩
    have hbnf := fun n ↦ (M n).exists_counting_pow2_bnf
    choose M' k hM'bnf hM'acc hk_le hM'sc using hbnf
    let G' : PartialIntFamily Sym := fun n x ↦
      match G n x, H n x with
      | some _, some _ => some (((2 ^ k n) ^ (x.length + 2) : ℕ) : ℤ)
      | _, _ => none
    let H' : PartialIntFamily Sym := fun n x ↦
      match G n x, H n x with
      | some _, some _ => some (((M' n).rejectCount x + (N n).acceptCount x : ℕ) : ℤ)
      | _, _ => none
    refine ⟨G', ?_, H', ?_, ?_⟩
    · refine ⟨⟨Polynomial.C 64 * p * p, fun n ↦ powTwoDFT Sym (k n), ?_, ?_⟩, ?_⟩
      · intro n
        have h1 := powTwoDFT_outputSize_le Sym (k n)
        have h2 : (2 ^ k n) ^ 2 ≤ (2 * p.eval n) ^ 2 :=
          Nat.pow_le_pow_left ((hk_le n).trans (Nat.mul_le_mul_left 2 (hscM n))) 2
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        nlinarith
      · intro n x v hv
        simp only [G'] at hv
        cases hGx : G n x <;> cases hHx : H n x <;>
          simp only [hGx, hHx, Option.some.injEq, reduceCtorEq] at hv
        rw [← hv, powTwoDFT_output]; push_cast; rfl
      · intro n x v hv
        simp only [G'] at hv
        cases hGx : G n x <;> cases hHx : H n x <;>
          simp only [hGx, hHx, Option.some.injEq, reduceCtorEq] at hv
        rw [← hv]; exact Int.natCast_nonneg _
    · refine ⟨Polynomial.C 1 + Polynomial.C 14 * p + Polynomial.C 2 * q,
        fun n ↦ (M' n).flip.sum (N n), ?_, ?_⟩
      · intro n
        rw [OneNFA.sc_sum, OneNFA.sc_flip]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        have := hscM n; have := hscN n; have := hM'sc n; omega
      · intro n x v hv
        simp only [H'] at hv
        cases hGx : G n x <;> cases hHx : H n x <;>
          simp only [hGx, hHx, Option.some.injEq, reduceCtorEq] at hv
        rw [← hv, OneNFA.acceptCount_sum, OneNFA.acceptCount_flip]
    · funext n x
      simp only [subFamily_apply, binOpFamily_apply, G', H']
      cases hGx : G n x with
      | none => rfl
      | some a =>
        cases hHx : H n x with
        | none => rfl
        | some b =>
          simp only [Option.some.injEq]
          have ha := hGM n x a hGx
          have hb := hHN n x b hHx
          have htot := (hM'bnf n).2.2 x
          have hacc := hM'acc n x
          omega
  refine ⟨⟨oneGap_eq_sub_oneSharp,
    oneGap_eq_sub_oneSharp.trans (Set.Subset.antisymm hsharp_to_r hsub_1F_r),
    oneGap_eq_sub_oneSharp.trans (Set.Subset.antisymm hsharp_to_l hsub_1F_l)⟩, ?_⟩
  -- Part (2): 1Gap = 1Gap - 1Gap
  apply Set.Subset.antisymm
  · intro F hF
    let Z : PartialIntFamily Sym := fun _ _ ↦ some 0
    have hZ : Z ∈ OneGap Sym := by
      refine ⟨Polynomial.C 1, fun _ ↦ OneNFA.constNat Sym 0, fun _ ↦ by simp [OneNFA.sc_constNat],
        fun _ x v hv ↦ ?_⟩
      have hv0 : v = 0 := (Option.some.inj hv).symm
      subst hv0
      have hr : (OneNFA.constNat Sym 0).rejectCount x = 0 := by
        rw [OneNFA.rejectCount_eq_nfaCountFrom]
        exact nfaCountFrom_eq_zero_of_target_empty _ _ _ _ _
      simp [OneNFA.gap_eq_sub, OneNFA.acceptCount_constNat, hr]
    refine ⟨F, hF, Z, hZ, ?_⟩
    funext n x; simp only [subFamily_apply, binOpFamily_apply, Z]; cases F n x <;> simp
  · rintro F ⟨G, hG, H, hH, rfl⟩
    rw [oneGap_eq_sub_oneSharp] at hG hH ⊢
    rcases hG with ⟨G1, hG1, G2, hG2, rfl⟩
    rcases hH with ⟨H1, hH1, H2, hH2, rfl⟩
    have hadd := lemma_3_5_closure_onesharp_add_mul (Sym := Sym) |>.1
    refine ⟨addFamily G1 H2, hadd G1 hG1 H2 hH2, addFamily G2 H1, hadd G2 hG2 H1 hH1, ?_⟩
    funext n x
    simp only [subFamily_apply, addFamily_apply, binOpFamily_apply]
    cases G1 n x <;> cases G2 n x <;> cases H1 n x <;> cases H2 n x <;>
      first | rfl | (simp only [Option.some.injEq]; ring)

end Papers.arxiv_2310_18965
