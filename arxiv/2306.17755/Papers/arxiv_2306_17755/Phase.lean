module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski,
   Agnieszka Tatarczuk, "An Improved Deterministic Algorithm for the Online Min-Sum Set Cover
   Problem", arXiv:2306.17755, https://arxiv.org/abs/2306.17755. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17755.Dynamic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial Phase Evolution for Parameterized `DLM_c` (Appendix A, Lemma 15)

This module formalizes the adversarial phase construction and Lemma 15 (`lem:lower_bound`) from
Appendix A of Basiak, Bienkowski, and Tatarczuk (`arXiv:2306.17755`).

On a universe of `n = r^2 + c * r` elements (`1 ≤ r`, `1 ≤ c`), starting from zero budgets, a
*phase* consists of `c + 1` adaptive requests against `\DLM_c`, each requesting the last `r`
elements of `\DLM_c`'s current list (`lastRReq`). After serving the phase:
1. All budgets return to zero;
2. The first `c + r` positions contain the last `c + r` elements `A` shifted cyclically
   (`A.drop (c + 1) ++ A.take (c + 1)`), and every element not in `A` shifts right by `c + r`;
3. The cost incurred by `\DLM_c` in the phase is at least `(c + r) * (n - r)`;
4. Every element in the last `r - 1` positions `B = A.drop (c + 1)` belongs to all `c + 1`
   requests of the phase.

## Main definitions

* `Papers.arxiv_2306_17755.lastRReq`: adversarial request containing the last `r` elements of
  the current list.
* `Papers.arxiv_2306_17755.phaseRequests`: a single adversarial phase of `c + 1` adaptive
  requests against `\DLM_c`.

## Main results

* `Papers.arxiv_2306_17755.dlmC_phase_spec`: Lemma 15 (`lem:lower_bound`).
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

/-! ### General strategy-append and list helpers -/

section Helpers

variable {P : Problem} (A : DetStrategy P)

/-- Running `DetStrategy.runMem` across concatenated request lists composes sequentially. -/
theorem runMem_append (m : A.Mem) (rs₁ rs₂ : List P.Req) :
    A.runMem m (rs₁ ++ rs₂) = A.runMem (A.runMem m rs₁) rs₂ := by
  induction rs₁ generalizing m with
  | nil => rfl
  | cons R rs ih => exact ih (A.step m R)

/-- `DetStrategy.costFrom` is additive across concatenated request lists. -/
theorem costFrom_append (m : A.Mem) (rs₁ rs₂ : List P.Req) :
    A.costFrom m (rs₁ ++ rs₂) =
      A.costFrom m rs₁ + A.costFrom (A.runMem m rs₁) rs₂ := by
  induction rs₁ generalizing m with
  | nil =>
    change A.costFrom m rs₂ = 0 + A.costFrom m rs₂
    omega
  | cons R rs ih =>
    change P.stepCost (A.project m) R (A.project (A.step m R)) +
        A.costFrom (A.step m R) (rs ++ rs₂) =
      (P.stepCost (A.project m) R (A.project (A.step m R)) + A.costFrom (A.step m R) rs) +
        A.costFrom (A.runMem (A.step m R) rs) rs₂
    rw [ih (A.step m R), Nat.add_assoc]

/-- Appending one more adaptive request to `DetStrategy.adaptiveRequestsFrom`. -/
theorem adaptiveRequestsFrom_succ_right (chooseReq : P.State → P.Req) (m : A.Mem) (k : ℕ) :
    A.adaptiveRequestsFrom chooseReq m (k + 1) =
      A.adaptiveRequestsFrom chooseReq m k ++
        [chooseReq (A.project (A.runMem m (A.adaptiveRequestsFrom chooseReq m k)))] := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change chooseReq (A.project m) ::
        A.adaptiveRequestsFrom chooseReq (A.step m (chooseReq (A.project m))) (k + 1) =
      chooseReq (A.project m) ::
        (A.adaptiveRequestsFrom chooseReq (A.step m (chooseReq (A.project m))) k ++
          [chooseReq (A.project (A.runMem (A.step m (chooseReq (A.project m)))
            (A.adaptiveRequestsFrom chooseReq (A.step m (chooseReq (A.project m))) k)))])
    rw [ih (A.step m (chooseReq (A.project m)))]

end Helpers

section ListHelpers

variable {α : Type} [DecidableEq α]

private theorem idxOf_append_right_of_nodup {P Q : List α} (hnd : (P ++ Q).Nodup) {z : α}
    (hz : z ∈ Q) : (P ++ Q).idxOf z = P.length + Q.idxOf z := by
  have hnot : z ∉ P := fun hzP => (List.nodup_append.1 hnd).2.2 z hzP z hz rfl
  exact List.idxOf_append_of_notMem hnot

private theorem idxOf_append_singleton_append {P Q : List α} {a : α}
    (hnd : (P ++ a :: Q).Nodup) : (P ++ a :: Q).idxOf a = P.length := by
  have h := idxOf_append_right_of_nodup hnd List.mem_cons_self
  simp only [List.idxOf_cons_self, Nat.add_zero] at h
  exact h

private theorem moveToFront_append_cons_of_nodup {P Q : List α} {a : α}
    (hnd : (P ++ a :: Q).Nodup) : moveToFront a (P ++ a :: Q) = a :: (P ++ Q) := by
  have hnot : a ∉ P := fun haP =>
    (List.nodup_append.1 hnd).2.2 a haP a List.mem_cons_self rfl
  simp only [moveToFront, List.erase_append_right _ hnot, List.erase_cons_head]

private theorem firstElem?_append_cons {r : ℕ} {P Q : List α} {a : α} (R : MSSCRequest α r)
    (hdisj : ∀ x ∈ P, x ∉ R.items) (ha : a ∈ R.items) :
    firstElem? (P ++ a :: Q) R = some a := by
  induction P with
  | nil =>
    rw [List.nil_append, firstElem?_cons_of_mem R ha]
  | cons p ps ih =>
    have hp : p ∉ R.items := hdisj p List.mem_cons_self
    rw [List.cons_append, firstElem?_cons_of_notMem R hp]
    exact ih fun x hx => hdisj x (List.mem_cons_of_mem _ hx)

private theorem inversions_block_swap [Fintype α] {X Y Y' : List α}
    (hnd1 : (X ++ Y).Nodup) (hnd2 : (Y' ++ X).Nodup)
    (hmem : ∀ y, y ∈ Y → y ∈ Y') :
    X.length * Y.length ≤ inversions (X ++ Y) (Y' ++ X) := by
  have hsub : X.toFinset ×ˢ Y.toFinset ⊆ inversionSet (X ++ Y) (Y' ++ X) := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hxy : x ∈ X ∧ y ∈ Y := by
      simpa only [Finset.mem_product, List.mem_toFinset] using hp
    rcases hxy with ⟨hx, hy⟩
    have hy' : y ∈ Y' := hmem y hy
    rw [mem_inversionSet]
    refine ⟨?_, ?_⟩
    · rw [List.idxOf_append_of_mem hx, idxOf_append_right_of_nodup hnd1 hy]
      have hxlt : X.idxOf x < X.length := List.idxOf_lt_length_iff.2 hx
      omega
    · rw [List.idxOf_append_of_mem hy', idxOf_append_right_of_nodup hnd2 hx]
      have hylt : Y'.idxOf y < Y'.length := List.idxOf_lt_length_iff.2 hy'
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, List.toFinset_card_of_nodup (List.nodup_append.1 hnd1).1,
    List.toFinset_card_of_nodup (List.nodup_append.1 hnd1).2.1] at hcard
  exact hcard

private theorem rightmostTieBreaker_choose_last [Fintype α] {P : List α} {b : α}
    {st : DLMState α} (hlist : st.list = P ++ [b])
    (hge : (pos st.list b : ℚ) ≤ st.budget b) :
    rightmostTieBreaker.choose st = some b := by
  rw [rightmostTieBreaker_choose]
  simp only [hlist, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.find?_cons]
  rw [← hlist, decide_eq_true hge]

end ListHelpers

/-! ### Adversarial request and Lemma 15 (`lem:lower_bound`) -/

section PhaseLemma

variable {α : Type} [DecidableEq α]

/-- Adversarial request returning the last `r` elements of `l` (when `r ≤ l.length`), or `{x₀}`
as a total fallback. -/
def lastRReq (r : ℕ) (hr : 1 ≤ r) (x₀ : α) (l : List α) : MSSCRequest α r :=
  if h : r ≤ l.length then
    { items := (l.drop (l.length - r)).toFinset
      nonempty := by
        cases hdrop : l.drop (l.length - r) with
        | nil =>
          have hlen := congrArg List.length hdrop
          simp only [List.length_drop, List.length_nil] at hlen
          omega
        | cons a _ =>
          exact ⟨a, List.mem_toFinset.2 List.mem_cons_self⟩
      card_le := (List.toFinset_card_le _).trans (by simp only [List.length_drop]; omega) }
  else
    { items := {x₀}
      nonempty := Finset.singleton_nonempty x₀
      card_le := by simp only [Finset.card_singleton]; exact hr }

/-- When `r ≤ l.length`, `(lastRReq r hr x₀ l).items` is the set of the last `r` elements of `l`.
-/
theorem items_lastRReq {r : ℕ} (hr : 1 ≤ r) (x₀ : α) {l : List α} (hle : r ≤ l.length) :
    (lastRReq r hr x₀ l).items = (l.drop (l.length - r)).toFinset := by
  simp only [lastRReq, hle, ↓reduceDIte]

variable [Fintype α]

/-- One adversarial phase of `c + 1` adaptive requests against `dlmC α r c` starting from state
`st`. -/
def phaseRequests (r c : ℕ) (hr : 1 ≤ r) (x₀ : α) (st : DLMState α) :
    List (MSSCRequest α r) :=
  (dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st (c + 1)

/-- Every adversarial phase consists of exactly `c + 1` requests. -/
theorem length_phaseRequests (r c : ℕ) (hr : 1 ≤ r) (x₀ : α) (st : DLMState α) :
    (phaseRequests r c hr x₀ st).length = c + 1 :=
  DetStrategy.adaptiveRequestsFrom_length _ _ _ _

/-- Intermediate state during the end-of-phase `while` loop, when `m` elements of `B` remain
at the tail with budget `δ` and the last `B.length - m` elements of `B` have already been moved
to the front with budget `0`. -/
private def phaseEndState (A₁ E B : List α) (δ : ℚ) (m : ℕ) : DLMState α where
  list := B.drop m ++ A₁ ++ E ++ B.take m
  budget := fun z => if z ∈ B.take m then δ else 0

omit [Fintype α] in
private theorem perm_phaseEndState (A₁ E B : List α) (δ : ℚ) (m : ℕ) :
    (phaseEndState A₁ E B δ m).list.Perm (A₁ ++ E ++ B) := by
  have h1 : (B.drop m ++ A₁ ++ E ++ B.take m).Perm
      (B.take m ++ (B.drop m ++ (A₁ ++ E))) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := B.drop m ++ A₁ ++ E) (l₂ := B.take m))
  have h2 : (B.take m ++ (B.drop m ++ (A₁ ++ E))).Perm (B ++ (A₁ ++ E)) := by
    rw [← List.append_assoc, List.take_append_drop]
  have h3 : (B ++ (A₁ ++ E)).Perm (A₁ ++ E ++ B) := List.perm_append_comm
  exact (h1.trans h2).trans h3

/-- Trace the end-of-phase `while` loop inductively from `m = 0` up to `m = B.length`. -/
private theorem dlmWhile_phase_end {A₁ E B : List α} {δ : ℚ}
    (harr : IsArrangement (A₁ ++ E ++ B)) (hδ : (Fintype.card α : ℚ) ≤ δ) :
    ∀ m ≤ B.length,
      dlmWhileWith rightmostTieBreaker (phaseEndState A₁ E B δ m) =
        ⟨B ++ A₁ ++ E, fun _ => 0⟩ := by
  intro m hm
  induction m with
  | zero =>
    have hperm := perm_phaseEndState A₁ E B δ 0
    have hl0 : IsArrangement (B ++ A₁ ++ E) := by
      have h0 : (phaseEndState A₁ E B δ 0).list = B ++ A₁ ++ E := by
        simp only [phaseEndState, List.drop_zero, List.take_zero, List.append_nil]
      rw [← h0]
      exact ⟨(List.Perm.nodup_iff hperm).2 harr.1, fun x => hperm.mem_iff.2 (harr.2 x)⟩
    have hst0 : phaseEndState A₁ E B δ 0 = ⟨B ++ A₁ ++ E, fun _ => 0⟩ := by
      ext1
      · simp only [phaseEndState, List.drop_zero, List.take_zero, List.append_nil]
      · funext z
        simp only [phaseEndState, List.take_zero, List.not_mem_nil, ↓reduceIte]
    rw [hst0]
    have hempty : eligible (⟨B ++ A₁ ++ E, fun _ => 0⟩ : DLMState α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_eligible] at hz
      have h1 : (1 : ℚ) ≤ pos (B ++ A₁ ++ E) z := by exact_mod_cast pos_ge_one _ z
      linarith
    have hnone := (rightmostTieBreaker.choose_eq_none_iff _ hl0).2 hempty
    exact dlmWhileWith_of_choose_none rightmostTieBreaker hl0 hnone
  | succ m ih =>
    have hm_lt : m < B.length := by omega
    set stM := phaseEndState A₁ E B δ (m + 1)
    set b := B[m]'hm_lt
    have hperm := perm_phaseEndState A₁ E B δ (m + 1)
    have hlM : IsArrangement stM.list :=
      ⟨(List.Perm.nodup_iff hperm).2 harr.1, fun x => hperm.mem_iff.2 (harr.2 x)⟩
    have htake_split : B.take (m + 1) = B.take m ++ [b] :=
      List.take_succ_eq_append_getElem hm_lt
    have hlist_split : stM.list = (B.drop (m + 1) ++ A₁ ++ E ++ B.take m) ++ [b] := by
      simp only [stM, phaseEndState, htake_split, List.append_assoc]
    have hb_mem : b ∈ B.take (m + 1) := by
      rw [htake_split]
      exact List.mem_append_right _ List.mem_cons_self
    have hb_ge : (pos stM.list b : ℚ) ≤ stM.budget b := by
      have hbud : stM.budget b = δ := by simp only [stM, phaseEndState, hb_mem, ↓reduceIte]
      rw [hbud]
      have hle : (pos stM.list b : ℚ) ≤ (Fintype.card α : ℚ) := by
        exact_mod_cast pos_le_card hlM b
      exact hle.trans hδ
    have hchoose : rightmostTieBreaker.choose stM = some b :=
      rightmostTieBreaker_choose_last hlist_split hb_ge
    change dlmWhileWith rightmostTieBreaker stM = _
    rw [dlmWhileWith_of_choose_some rightmostTieBreaker hlM hchoose]
    have hfetch_eq : dlmFetch stM b = phaseEndState A₁ E B δ m := by
      ext1
      · simp only [list_dlmFetch, phaseEndState]
        have hnd' : ((B.drop (m + 1) ++ A₁ ++ E ++ B.take m) ++ b :: []).Nodup := by
          simpa only [← hlist_split] using hlM.1
        rw [hlist_split, moveToFront_append_cons_of_nodup hnd', List.append_nil]
        have hcons_drop : b :: B.drop (m + 1) = B.drop m :=
          (List.drop_eq_getElem_cons hm_lt).symm
        simp only [← List.cons_append, hcons_drop]
      · funext z
        by_cases hzb : z = b
        · subst hzb
          rw [budget_dlmFetch_self]
          have hnot_take : b ∉ B.take m := by
            have hBnd : B.Nodup := (List.nodup_append.1 harr.1).2.1
            have hnd_take : (B.take m ++ [b]).Nodup := by
              rw [← htake_split]
              exact hBnd.sublist (List.take_sublist _ _)
            exact fun hmem =>
              (List.nodup_append.1 hnd_take).2.2 b hmem b List.mem_cons_self rfl
          simp only [phaseEndState, hnot_take, ↓reduceIte]
        · rw [budget_dlmFetch_of_ne stM hzb]
          simp only [stM, phaseEndState, htake_split, List.mem_append, List.mem_singleton, hzb,
            or_false]
    rw [hfetch_eq]
    exact ih (by omega)

/-- **Lemma 15 (`lem:lower_bound`)**: On a universe of size `n = r^2 + c * r` (`1 ≤ r`, `1 ≤ c`),
starting from any arrangement state `st` with zero budgets, let `A = st.list.drop (n - c - r)` be
the last `c + r` elements (split as `A₁ = A.take (c + 1)` and `B = A.drop (c + 1)`) and
`E = st.list.take (n - c - r)`. After `dlmC α r c` serves the `c + 1` requests of a phase:
1. All budgets return to `0`;
2. The resulting list is `B ++ A₁ ++ E` (so the first `c + r` positions are `A` cyclically
   shifted, and all elements in `E` increase their positions by `c + r`);
3. The cost incurred by `dlmC` in the phase is at least `(c + r) * (n - r)`;
4. Every element of `B` belongs to every request in the phase. -/
theorem dlmC_phase_spec {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hn : Fintype.card α = r ^ 2 + c * r) (x₀ : α) {st : DLMState α}
    (hl : IsArrangement st.list) (hb0 : ∀ z, st.budget z = 0) :
    let n := r ^ 2 + c * r
    let E := st.list.take (n - c - r)
    let A := st.list.drop (n - c - r)
    let A₁ := A.take (c + 1)
    let B := A.drop (c + 1)
    let reqs := phaseRequests r c hr x₀ st
    let stFin := (dlmC α r c).runMem st reqs
    (∀ z, stFin.budget z = 0) ∧
      stFin.list = B ++ A₁ ++ E ∧
      (c + r) * (n - r) ≤ (dlmC α r c).costFrom st reqs ∧
      (∀ R ∈ reqs, ∀ b ∈ B, b ∈ R.items) := by
  intro n E A A₁ B reqs stFin
  have hlen : st.list.length = n := by rw [hl.length_eq, hn]
  have hn_eq : n = r * (c + r) := by simp only [n]; ring
  have hn_ge : c + r ≤ n := by
    rw [hn_eq]
    exact Nat.le_mul_of_pos_left (c + r) hr
  have hE_len : E.length = n - c - r := by simp only [E, List.length_take, hlen]; omega
  have hA_len : A.length = c + r := by simp only [A, List.length_drop, hlen]; omega
  have hA1_len : A₁.length = c + 1 := by simp only [A₁, List.length_take, hA_len]; omega
  have hB_len : B.length = r - 1 := by simp only [B, List.length_drop, hA_len]; omega
  have hsplit : st.list = E ++ A₁ ++ B := by
    have h1 : E ++ A = st.list := List.take_append_drop (n - c - r) st.list
    have h2 : A₁ ++ B = A := List.take_append_drop (c + 1) A
    rw [← h1, ← h2, List.append_assoc]
  -- Step 1: track the first `k` adaptive steps for `0 ≤ k ≤ c`.
  have hfirst_c : ∀ k ≤ c,
      ((dlmC α r c).runMem st
          ((dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st k)).list =
        A₁.drop (c + 1 - k) ++ E ++ A₁.take (c + 1 - k) ++ B ∧
      (∀ z, ((dlmC α r c).runMem st
          ((dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st k)).budget z =
        if z ∈ B then ((k : ℚ) * ((n - r + 1 : ℕ) : ℚ)) / (c : ℚ) else 0) ∧
      k * (n - r) ≤ (dlmC α r c).costFrom st
        ((dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st k) ∧
      (∀ R ∈ (dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st k,
        ∀ b ∈ B, b ∈ R.items) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
      · change st.list = A₁.drop (c + 1 - 0) ++ E ++ A₁.take (c + 1 - 0) ++ B
        rw [Nat.sub_zero, List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
          List.nil_append]
        exact hsplit
      · intro z
        change st.budget z = if z ∈ B then ((0 : ℚ) * ((n - r + 1 : ℕ) : ℚ)) / (c : ℚ) else 0
        simp only [zero_mul, zero_div, ite_self, hb0 z]
      · simp only [Nat.zero_mul, Nat.zero_le]
    | succ k ih =>
      obtain ⟨hlistK, hbudK, hcostK, hmemK⟩ := ih (by omega)
      set reqsK := (dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st k
      set stK := (dlmC α r c).runMem st reqsK
      have hadapt :
          (dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st (k + 1) =
            reqsK ++ [lastRReq r hr x₀ stK.list] :=
        adaptiveRequestsFrom_succ_right (dlmC α r c) (lastRReq r hr x₀) st k
      have hlK : IsArrangement stK.list :=
        ((dlmC α r c).validMem_runMem ⟨hl, fun z => by rw [hb0 z]⟩ reqsK).1
      have hlenK : stK.list.length = n := by rw [hlK.length_eq, hn]
      have hidx_lt : c - k < A₁.length := by omega
      set a := A₁[c - k]'hidx_lt
      have htake_eq : A₁.take (c + 1 - k) = A₁.take (c - k) ++ [a] := by
        rw [show c + 1 - k = (c - k) + 1 by omega]
        exact List.take_succ_eq_append_getElem hidx_lt
      set pref := A₁.drop (c + 1 - k) ++ E ++ A₁.take (c - k)
      have hpref_len : pref.length = n - r := by
        simp only [pref, List.length_append, List.length_drop, List.length_take, hA1_len, hE_len]
        omega
      have hlistK_split : stK.list = pref ++ a :: B := by
        rw [hlistK, htake_eq]
        simp only [pref, List.append_assoc, List.singleton_append]
      set Rk := lastRReq r hr x₀ stK.list
      have hRk_items : Rk.items = (a :: B).toFinset := by
        rw [items_lastRReq hr x₀ (by omega : r ≤ stK.list.length)]
        have hdrop_eq : stK.list.drop (stK.list.length - r) = a :: B := by
          rw [hlenK, hlistK_split, List.drop_append_of_le_length (by omega), ← hpref_len,
            List.drop_length, List.nil_append]
        rw [hdrop_eq]
      have hdisj_pref : ∀ x ∈ pref, x ∉ Rk.items := by
        intro x hxP hxR
        rw [hRk_items, List.mem_toFinset] at hxR
        have hndK := hlK.1
        rw [hlistK_split] at hndK
        exact (List.nodup_append.1 hndK).2.2 x hxP x hxR rfl
      have ha_mem_Rk : a ∈ Rk.items := by
        rw [hRk_items, List.mem_toFinset]
        exact List.mem_cons_self
      have hfirst : firstElem? stK.list Rk = some a := by
        rw [hlistK_split]
        exact firstElem?_append_cons Rk hdisj_pref ha_mem_Rk
      have hidx_a : stK.list.idxOf a = n - r := by
        rw [hlistK_split, idxOf_append_singleton_append (hlistK_split ▸ hlK.1), hpref_len]
      have hpos_a : pos stK.list a = n - r + 1 := by rw [pos_eq_idxOf_add_one, hidx_a]
      set preK := dlmPreWhile stK Rk c
      have hpreK_eq : preK =
          increaseBudgets (dlmFetch stK a) Rk.items a ((pos stK.list a : ℚ) / (c : ℚ)) :=
        dlmPreWhile_of_firstElem?_eq_some hfirst c
      have hpreK_list :
          preK.list = A₁.drop (c + 1 - (k + 1)) ++ E ++ A₁.take (c + 1 - (k + 1)) ++ B := by
        have hcons_drop : a :: A₁.drop (c + 1 - k) = A₁.drop (c - k) := by
          rw [show c + 1 - k = (c - k) + 1 by omega]
          exact (List.drop_eq_getElem_cons hidx_lt).symm
        rw [hpreK_eq, list_increaseBudgets, list_dlmFetch]
        rw [hlistK_split, moveToFront_append_cons_of_nodup (hlistK_split ▸ hlK.1)]
        simp only [pref, List.append_assoc, ← List.cons_append, hcons_drop,
          show c + 1 - (k + 1) = c - k by omega]
      have hpreK_bud : ∀ z, preK.budget z =
          if z ∈ B then (((k + 1 : ℕ) : ℚ) * ((n - r + 1 : ℕ) : ℚ)) / (c : ℚ) else 0 := by
        intro z
        rw [hpreK_eq, hpos_a]
        by_cases hzB : z ∈ B
        · have hza : z ≠ a := by
            have hndK := hlK.1
            rw [hlistK_split] at hndK
            have hnd_aB := (List.nodup_append.1 hndK).2.1
            exact fun heq => (List.nodup_cons.1 hnd_aB).1 (heq ▸ hzB)
          have hzRk : z ∈ Rk.items := by
            rw [hRk_items, List.mem_toFinset]
            exact List.mem_cons_of_mem _ hzB
          rw [budget_increaseBudgets_of_mem _ _ hzRk hza, budget_dlmFetch_of_ne stK hza, hbudK z]
          simp only [hzB, ↓reduceIte]
          push_cast
          ring
        · have hnot : ¬ (z ∈ Rk.items ∧ z ≠ a) := by
            rintro ⟨hzRk, hza⟩
            rw [hRk_items, List.mem_toFinset, List.mem_cons] at hzRk
            rcases hzRk with rfl | hzB'
            · exact hza rfl
            · exact hzB hzB'
          rw [budget_increaseBudgets_of_not _ _ hnot]
          simp only [hzB, ↓reduceIte]
          by_cases hza : z = a
          · subst hza; exact budget_dlmFetch_self stK _
          · rw [budget_dlmFetch_of_ne stK hza, hbudK z]
            simp only [hzB, ↓reduceIte]
      have hpreK_arr : IsArrangement preK.list := isArrangement_dlmPreWhile hlK Rk c
      have hpreK_elig : eligible preK = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_eligible, hpreK_bud z] at hz
        split_ifs at hz with hzB
        · set pref2 := A₁.drop (c + 1 - (k + 1)) ++ E ++ A₁.take (c + 1 - (k + 1))
          have hpref2_len : pref2.length = n - r + 1 := by
            simp only [pref2, List.length_append, List.length_drop, List.length_take, hA1_len,
              hE_len]
            omega
          have hidx_z : preK.list.idxOf z = pref2.length + B.idxOf z := by
            have h1 : preK.list = pref2 ++ B := by simp only [pref2, hpreK_list]
            rw [h1]
            exact idxOf_append_right_of_nodup (h1 ▸ hpreK_arr.1) hzB
          have hpos_ge : n - r + 2 ≤ pos preK.list z := by
            rw [pos_eq_idxOf_add_one, hidx_z, hpref2_len]
            omega
          have hpos_geQ : ((n - r + 2 : ℕ) : ℚ) ≤ (pos preK.list z : ℚ) := by
            exact_mod_cast hpos_ge
          have hk1_le_c : ((k + 1 : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast hk
          have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
          have hnum_nn : (0 : ℚ) ≤ ((n - r + 1 : ℕ) : ℚ) := by positivity
          have hdiv_le : ((k + 1 : ℕ) : ℚ) * ((n - r + 1 : ℕ) : ℚ) / (c : ℚ) ≤
              ((n - r + 1 : ℕ) : ℚ) := by
            rw [div_le_iff₀ hc_pos]
            nlinarith
          have hltQ : ((n - r + 1 : ℕ) : ℚ) < ((n - r + 2 : ℕ) : ℚ) := by
            push_cast
            linarith
          linarith
        · have h1 : (1 : ℚ) ≤ (pos preK.list z : ℚ) := by exact_mod_cast pos_ge_one _ z
          linarith
      have hnone := (rightmostTieBreaker.choose_eq_none_iff preK hpreK_arr).2 hpreK_elig
      have hstep_eq : (dlmC α r c).step stK Rk = preK := by
        change dlmWhileWith rightmostTieBreaker preK = preK
        exact dlmWhileWith_of_choose_none rightmostTieBreaker hpreK_arr hnone
      have hrun_step : (dlmC α r c).runMem st (reqsK ++ [Rk]) = preK := by
        rw [runMem_append (dlmC α r c) st reqsK [Rk]]
        change (dlmC α r c).step stK Rk = preK
        exact hstep_eq
      rw [hadapt, hrun_step, costFrom_append (dlmC α r c) st reqsK [Rk]]
      refine ⟨hpreK_list, hpreK_bud, ?_, ?_⟩
      · have hstep_cost : n - r ≤ (dlmC α r c).costFrom stK [Rk] := by
          change n - r ≤ msscStepCost stK.list Rk ((dlmC α r c).step stK Rk).list + 0
          rw [hstep_eq, msscStepCost_eq]
          have hinv : inversions stK.list preK.list = n - r := by
            have hpl : preK.list = moveToFront a stK.list := by
              rw [hpreK_eq, list_increaseBudgets, list_dlmFetch]
            rw [hpl, inversions_moveToFront hlK a, hidx_a]
          omega
        have hmul : (k + 1) * (n - r) = k * (n - r) + (n - r) := by ring
        change (k + 1) * (n - r) ≤ (dlmC α r c).costFrom st reqsK + (dlmC α r c).costFrom stK [Rk]
        omega
      · intro R hR b hb
        rcases List.mem_append.1 hR with hR1 | hR2
        · exact hmemK R hR1 b hb
        · simp only [List.mem_singleton] at hR2
          subst hR2
          rw [hRk_items, List.mem_toFinset]
          exact List.mem_cons_of_mem _ hb
  -- Step 2: execute the final `(c + 1)`-th request of the phase.
  obtain ⟨hlistC, hbudC, hcostC, hmemC⟩ := hfirst_c c (le_refl c)
  set reqsC := (dlmC α r c).adaptiveRequestsFrom (lastRReq r hr x₀) st c
  set stC := (dlmC α r c).runMem st reqsC
  have hadaptC : reqs = reqsC ++ [lastRReq r hr x₀ stC.list] :=
    adaptiveRequestsFrom_succ_right (dlmC α r c) (lastRReq r hr x₀) st c
  have hlC : IsArrangement stC.list :=
    ((dlmC α r c).validMem_runMem ⟨hl, fun z => by rw [hb0 z]⟩ reqsC).1
  have hlenC : stC.list.length = n := by rw [hlC.length_eq, hn]
  have h0_lt : 0 < A₁.length := by omega
  set a0 := A₁[0]'h0_lt
  have hA1_eq : A₁ = a0 :: A₁.drop 1 := (List.drop_eq_getElem_cons h0_lt)
  have htake1 : A₁.take 1 = [a0] := by
    simpa only [List.take_zero, List.nil_append] using List.take_succ_eq_append_getElem h0_lt
  set X := A₁.drop 1 ++ E
  have hX_len : X.length = n - r := by
    simp only [X, List.length_append, List.length_drop, hA1_len, hE_len]
    omega
  have hlistC_split : stC.list = X ++ a0 :: B := by
    rw [hlistC, show c + 1 - c = 1 by omega, htake1]
    simp only [X, List.append_assoc, List.singleton_append]
  set Rc := lastRReq r hr x₀ stC.list
  have hRc_items : Rc.items = (a0 :: B).toFinset := by
    rw [items_lastRReq hr x₀ (by omega : r ≤ stC.list.length)]
    have hdrop_eq : stC.list.drop (stC.list.length - r) = a0 :: B := by
      rw [hlenC, hlistC_split, List.drop_append_of_le_length (by omega), ← hX_len,
        List.drop_length, List.nil_append]
    rw [hdrop_eq]
  have hdisj_X : ∀ x ∈ X, x ∉ Rc.items := by
    intro x hxX hxR
    rw [hRc_items, List.mem_toFinset] at hxR
    have hndC := hlC.1
    rw [hlistC_split] at hndC
    exact (List.nodup_append.1 hndC).2.2 x hxX x hxR rfl
  have ha0_mem_Rc : a0 ∈ Rc.items := by
    rw [hRc_items, List.mem_toFinset]
    exact List.mem_cons_self
  have hfirstC : firstElem? stC.list Rc = some a0 := by
    rw [hlistC_split]
    exact firstElem?_append_cons Rc hdisj_X ha0_mem_Rc
  have hidx_a0 : stC.list.idxOf a0 = n - r := by
    rw [hlistC_split, idxOf_append_singleton_append (hlistC_split ▸ hlC.1), hX_len]
  have hpos_a0 : pos stC.list a0 = n - r + 1 := by rw [pos_eq_idxOf_add_one, hidx_a0]
  set preC := dlmPreWhile stC Rc c
  have hpreC_eq : preC =
      increaseBudgets (dlmFetch stC a0) Rc.items a0 ((pos stC.list a0 : ℚ) / (c : ℚ)) :=
    dlmPreWhile_of_firstElem?_eq_some hfirstC c
  set δ : ℚ := (((c + 1 : ℕ) : ℚ) * ((n - r + 1 : ℕ) : ℚ)) / (c : ℚ)
  have hpreC_list : preC.list = A₁ ++ E ++ B := by
    rw [hpreC_eq, list_increaseBudgets, list_dlmFetch]
    rw [hlistC_split, moveToFront_append_cons_of_nodup (hlistC_split ▸ hlC.1)]
    simp only [X, List.append_assoc, ← List.cons_append, ← hA1_eq]
  have hpreC_bud : ∀ z, preC.budget z = if z ∈ B then δ else 0 := by
    intro z
    rw [hpreC_eq, hpos_a0]
    by_cases hzB : z ∈ B
    · have hza0 : z ≠ a0 := by
        have hndC := hlC.1
        rw [hlistC_split] at hndC
        have hnd_aB := (List.nodup_append.1 hndC).2.1
        exact fun heq => (List.nodup_cons.1 hnd_aB).1 (heq ▸ hzB)
      have hzRc : z ∈ Rc.items := by
        rw [hRc_items, List.mem_toFinset]
        exact List.mem_cons_of_mem _ hzB
      rw [budget_increaseBudgets_of_mem _ _ hzRc hza0, budget_dlmFetch_of_ne stC hza0, hbudC z]
      simp only [hzB, ↓reduceIte, δ]
      push_cast
      ring
    · have hnot : ¬ (z ∈ Rc.items ∧ z ≠ a0) := by
        rintro ⟨hzRc, hza0⟩
        rw [hRc_items, List.mem_toFinset, List.mem_cons] at hzRc
        rcases hzRc with rfl | hzB'
        · exact hza0 rfl
        · exact hzB hzB'
      rw [budget_increaseBudgets_of_not _ _ hnot]
      simp only [hzB, ↓reduceIte]
      by_cases hza0 : z = a0
      · subst hza0; exact budget_dlmFetch_self stC _
      · rw [budget_dlmFetch_of_ne stC hza0, hbudC z]
        simp only [hzB, ↓reduceIte]
  have hpreC_arr : IsArrangement (A₁ ++ E ++ B) := by
    rw [← hpreC_list]
    exact isArrangement_dlmPreWhile hlC Rc c
  have hδ_ge : (Fintype.card α : ℚ) ≤ δ := by
    rw [hn]
    simp only [δ]
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    rw [le_div_iff₀ hc_pos]
    have hnat : n * c ≤ (c + 1) * (n - r + 1) := by
      have hnr : n - r + r = n := Nat.sub_add_cancel (by omega)
      have hr2 : r ≤ r ^ 2 := by nlinarith
      have hmul1 : (c + 1) * (n - r) + (c + 1) * r = (c + 1) * n := by
        rw [← Nat.mul_add, hnr]
      have hmul2 : n * c + (c + 1) * r ≤ (c + 1) * n := by
        have h1 : (c + 1) * n = n * c + n := by ring
        have h2 : (c + 1) * r = c * r + r := by ring
        have h3 : n = r ^ 2 + c * r := rfl
        omega
      have hmul3 : n * c ≤ (c + 1) * (n - r) := by omega
      have hmul4 : (c + 1) * (n - r) ≤ (c + 1) * (n - r + 1) :=
        Nat.mul_le_mul_left (c + 1) (Nat.le_succ _)
      omega
    have hq : ((n * c : ℕ) : ℚ) ≤ (((c + 1) * (n - r + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul] using hq
  have hpreC_eq_end : preC = phaseEndState A₁ E B δ B.length := by
    ext1
    · simp only [phaseEndState, List.drop_length, List.nil_append, List.take_length, hpreC_list]
    · funext z
      simp only [phaseEndState, List.take_length, hpreC_bud z]
  have hwhile_end : dlmWhileWith rightmostTieBreaker preC = ⟨B ++ A₁ ++ E, fun _ => 0⟩ := by
    rw [hpreC_eq_end]
    exact dlmWhile_phase_end hpreC_arr hδ_ge B.length (le_refl _)
  have hstFin_eq : stFin = ⟨B ++ A₁ ++ E, fun _ => 0⟩ := by
    change (dlmC α r c).runMem st reqs = _
    rw [hadaptC, runMem_append (dlmC α r c) st reqsC [Rc]]
    change dlmWhileWith rightmostTieBreaker preC = _
    exact hwhile_end
  have hfin_arr : IsArrangement (B ++ A₁ ++ E) := by
    have h1 := isArrangement_dlmWhileWith rightmostTieBreaker (hpreC_list ▸ hpreC_arr)
    rw [hwhile_end] at h1
    exact h1
  have hlast_inv : r * (n - r) ≤ inversions stC.list (B ++ A₁ ++ E) := by
    have hsplit2 : B ++ A₁ ++ E = (B ++ [a0]) ++ X := by
      rw [hA1_eq]
      simp only [X, List.append_assoc, List.cons_append, List.nil_append]
    have hinv := inversions_block_swap (X := X) (Y := a0 :: B) (Y' := B ++ [a0])
      (hlistC_split ▸ hlC.1) (hsplit2 ▸ hfin_arr.1) (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hyB
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ hyB)
    rw [← hlistC_split, ← hsplit2, hX_len, List.length_cons, hB_len] at hinv
    have hmul : (n - r) * (r - 1 + 1) = r * (n - r) := by
      rw [Nat.sub_add_cancel hr, Nat.mul_comm]
    omega
  refine ⟨fun z => by rw [hstFin_eq], by rw [hstFin_eq], ?_, ?_⟩
  · rw [hadaptC, costFrom_append (dlmC α r c) st reqsC [Rc]]
    have hlast_cost : r * (n - r) ≤ (dlmC α r c).costFrom stC [Rc] := by
      change r * (n - r) ≤ msscStepCost stC.list Rc (dlmWhileWith rightmostTieBreaker preC).list + 0
      rw [hwhile_end, msscStepCost_eq]
      dsimp only
      omega
    have hsum : (c + r) * (n - r) = c * (n - r) + r * (n - r) := by ring
    change (c + r) * (n - r) ≤ (dlmC α r c).costFrom st reqsC + (dlmC α r c).costFrom stC [Rc]
    omega
  · intro R hR b hb
    rw [hadaptC] at hR
    rcases List.mem_append.1 hR with hR1 | hR2
    · exact hmemC R hR1 b hb
    · simp only [List.mem_singleton] at hR2
      subst hR2
      rw [hRc_items, List.mem_toFinset]
      exact List.mem_cons_of_mem _ hb

end PhaseLemma

end Papers.arxiv_2306_17755
