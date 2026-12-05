module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers

import Mathlib.Order.Sum.Order
import TauCeti.Computability.SingleOracle.Relative

/-!
# Sacks's Embedding Theorem and Counterexample (under standard Lean axioms) for Order-Preserving
Functions

Formalization of Sacks's embedding theorem (`arXiv:2305.19646`, Theorem 6.9, `main.tex:1935–1937`)
and the counterexample (under standard Lean axioms) to Part 1 of Martin's Conjecture for
order-preserving functions
(Theorem 6.10, `main.tex:1939–1958`), proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2305_19646.IsLocallyCountable`,
  `Papers.arxiv_2305_19646.isLocallyCountable_def`.
* `Papers.arxiv_2305_19646.sacks_embedding_locally_countable`.
* `Papers.arxiv_2305_19646.exists_turingInvariant_orderPreserving_zfc_counterexample`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`, Section 6.4):
  L1935–1937 (`sacks_embedding_locally_countable`),
  L1939–1958 (`exists_turingInvariant_orderPreserving_zfc_counterexample`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Set TauCeti.Oracle.Single PaperLib.Oracle.Single

/-! ### Locally countable partial orders and finite Turing joins -/

/-- A partial order `P` is **locally countable** if every element has countably many
predecessors. -/
def IsLocallyCountable (P : Type*) [PartialOrder P] : Prop := ∀ x : P, {y : P | y ≤ x}.Countable

/-- Definitional unfolding of `IsLocallyCountable`. -/
theorem isLocallyCountable_def (P : Type*) [PartialOrder P] :
    IsLocallyCountable P = ∀ x : P, {y : P | y ≤ x}.Countable := rfl

private def listJoin : List (ℕ → Bool) → ℕ → Bool
  | [] => zeroReal | x :: xs => turingJoin x (listJoin xs)

private lemma turingLe_listJoin {xs : List (ℕ → Bool)} {x : ℕ → Bool} (hx : x ∈ xs) :
    turingLe x (listJoin xs) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    exacts [turingLe_turingJoin_left x _, turingLe_trans (ih hm) (turingLe_turingJoin_right _ _)]

private lemma listJoin_eq_of_lt {α : Type*} (L : List α) {f g : α → ℕ → Bool} {M : ℕ}
    (h : ∀ a ∈ L, ∀ m < M, f a m = g a m) :
    ∀ n < M, listJoin (L.map f) n = listJoin (L.map g) n := by
  induction L with
  | nil => intro _ _; rfl
  | cons a as ih =>
    intro n hn; have hd := lt_of_le_of_lt (Nat.div2_val n ▸ Nat.div_le_self n 2) hn
    simp only [List.map_cons, listJoin, turingJoin]; cases n.bodd
    exacts [h a List.mem_cons_self _ hd, ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb)) _ hd]

private lemma turingLe_of_column_eq {a b : ℕ → Bool} {col N : ℕ}
    (h : ∀ m, N ≤ m → b (Nat.pair col m) = a m) : turingLe a b := by
  have hba' : turingLe (fun m ↦ b (Nat.pair col m)) b := turingLe_iff_computableIn.mpr <|
    (turingLe_iff_computableIn.mp (turingLe_refl b)).comp
      (Primrec₂.natPair.comp (Primrec.const col) Primrec.id).computableIn
  have hsymm : (symmDiff (cantorToSet a) (cantorToSet fun m ↦ b (Nat.pair col m))).Finite :=
    (Finset.range N).finite_toSet.subset fun m hm ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr
      (by by_contra hge; have := h m (Nat.le_of_not_lt hge)
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
  exact turingLe_trans
    (le_of_eq (Subtype.ext (TuringDegree.ofSet_eq_ofSet_of_symmDiff_finite hsymm))) hba'

private def IsIndependentEmbedding {P : Type*} [PartialOrder P] (S : Set P) (π : P → ℕ → Bool) :
    Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≤ y → turingLe (π x) (π y)) ∧
  (∀ x ∈ S, ∀ L : List P, (∀ y ∈ L, y ∈ S ∧ ¬ x ≤ y) → ¬ turingLe (π x) (listJoin (L.map π)))

/-! ### Strong-recursion forcing conditions and oracle simulation -/

private lemma computableIn_cond {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {c : α → Bool} {f g : α → σ}
    (hc : ComputableIn O c) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a ↦ bif c a then f a else g a) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hf.pair hg))

private lemma computableIn_listJoin {α : Type*} {O : Set (ℕ →. ℕ)} (L : List α)
    {f : α → ℕ → ℕ → Bool} (hf : ∀ a ∈ L, ComputableIn₂ O (f a)) :
    ComputableIn₂ O (fun t n ↦ listJoin (L.map fun a ↦ f a t) n) := by
  induction L with
  | nil => exact ComputableIn.const false
  | cons a as ih =>
    have hdiv : ComputableIn O (fun p : ℕ × ℕ ↦ (p.1, p.2.div2)) :=
      ComputableIn.fst.pair (Primrec.nat_div2.computableIn.comp ComputableIn.snd)
    exact RecursiveIn.of_eq (computableIn_cond (Primrec.nat_bodd.computableIn.comp ComputableIn.snd)
      ((ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)).comp hdiv)
      ((hf a List.mem_cons_self).comp hdiv)) fun p ↦ by
        cases p.2.bodd <;> simp [listJoin, turingJoin]

private def padRaw (t i m : ℕ) : Bool := ((List.ofNatBool t)[Nat.pair i m]?).getD false

private lemma primrec_padRaw : Primrec (fun q : ℕ × ℕ × ℕ ↦ padRaw q.1 q.2.1 q.2.2) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.list_ofNatBool.comp Primrec.fst)
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
    (Primrec.const false)

private lemma exists_padRaw_eq (Z : ℕ → ℕ → Bool) (s k : ℕ) :
    ∃ t : ℕ, ∀ i < s, ∀ m < k, padRaw t i m = Z i m := by
  let τ := (List.range ((max s k + 1) ^ 2)).map fun p ↦ Z p.unpair.1 p.unpair.2
  refine ⟨Encodable.encode τ, fun i hi m hm ↦ ?_⟩
  have hlt : Nat.pair i m < (max s k + 1) ^ 2 :=
    lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq i m) (Nat.pow_le_pow_left (by omega) 2)
  simp [padRaw, τ, List.ofNatBool_encode, hlt]

private lemma primrec_table (f : ℕ → ℕ → Bool) (A B : ℕ) :
    ∃ g : ℕ → ℕ → Bool, Primrec₂ g ∧ ∀ i < A, ∀ m < B, g i m = f i m :=
  let ⟨t, ht⟩ := exists_padRaw_eq f A B
  ⟨padRaw t, (primrec_padRaw.comp ((Primrec.const t).pair Primrec.id)).to₂, ht⟩

private lemma computableIn₂_table {B : ℕ → Bool} (f : ℕ → ℕ → Bool) (s : ℕ)
    (hf : ∀ k < s, ComputableIn {cantorOracle B} (f k)) :
    ComputableIn₂ {cantorOracle B} (fun k m ↦ if k < s then f k m else false) := by
  induction s with
  | zero => exact RecursiveIn.of_eq (ComputableIn.const false) fun _ ↦ by simp
  | succ s ih =>
    have hc : ComputableIn {cantorOracle B} (fun q : ℕ × ℕ ↦ decide (q.1 = s)) :=
      (Primrec.eq.comp Primrec.fst (Primrec.const s)).decide.computableIn
    refine RecursiveIn.of_eq (computableIn_cond hc
      ((hf s (Nat.lt_succ_self s)).comp ComputableIn.snd) (ih fun k hk ↦ hf k (by omega)))
      fun q ↦ congrArg Part.some ?_
    by_cases h1 : q.1 = s
    · subst h1; simp
    · by_cases h2 : q.1 < s <;> simp [h1, h2, show q.1 < s + 1 ↔ q.1 < s by omega]

section ForcingCore
variable {P : Type} [PartialOrder P]

private noncomputable def relP (p q : ℕ → Option P) (k i : ℕ) : Bool :=
  @decide (∃ a b, p k = some a ∧ q i = some b ∧ a < b) (Classical.propDecidable _)

private noncomputable def relQ (q : ℕ → Option P) (j i : ℕ) : Bool :=
  @decide (∃ a b, q j = some a ∧ q i = some b ∧ a < b) (Classical.propDecidable _)

private def traceStep (rq : ℕ → ℕ → Bool) (s N : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if N ≤ st.2 ∧ 2 ≤ st.2.unpair.1 ∧ st.2.unpair.1 % 2 = 0 ∧
      (st.2.unpair.1 - 2) / 2 < s ∧ rq ((st.2.unpair.1 - 2) / 2) st.1 = true then
    ((st.2.unpair.1 - 2) / 2, st.2.unpair.2) else st

private lemma primrec_traceStep {rq : ℕ → ℕ → Bool} (hrq : Primrec₂ rq) (s N : ℕ) :
    Primrec (traceStep rq s N) := by
  have h1 : Primrec (fun st : ℕ × ℕ ↦ st.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hj := Primrec.nat_div.comp (Primrec.nat_sub.comp h1 (Primrec.const 2)) (Primrec.const 2)
  exact Primrec.ite ((Primrec.nat_le.comp (Primrec.const N) Primrec.snd).and <|
      (Primrec.nat_le.comp (Primrec.const 2) h1).and <|
      (Primrec.eq.comp (Primrec.nat_mod.comp h1 (Primrec.const 2)) (Primrec.const 0)).and <|
      (Primrec.nat_lt.comp hj (Primrec.const s)).and <|
      (Primrec.eq.comp (hrq.comp hj Primrec.fst) (Primrec.const true)))
    (hj.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) Primrec.id

private lemma relQ_preserves_not_le {q : ℕ → Option P} {x : P} {j i : ℕ}
    (hq : relQ q j i = true) (hnot : ∀ b, q i = some b → ¬ x ≤ b) :
    ∀ a, q j = some a → ¬ x ≤ a := fun a ha hxa ↦ by
  rcases (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hq with ⟨a', b', ha', hb', hlt⟩
  exact hnot b' hb' (le_trans hxa (Option.some.inj (ha.symm.trans ha') ▸ le_of_lt hlt))

private lemma traceStep_preserves (rq : ℕ → ℕ → Bool) (s N : ℕ) (R : ℕ → Prop)
    (hR : ∀ j i, j < s → i < s → rq j i = true → R i → R j) :
    ∀ k (st : ℕ × ℕ), st.1 < s → R st.1 → ((traceStep rq s N)^[k] st).1 < s ∧
      ((traceStep rq s N)^[k] st).2 ≤ st.2 ∧ R ((traceStep rq s N)^[k] st).1
  | 0, _, hs, hRs => ⟨hs, le_rfl, hRs⟩
  | k + 1, st, hs, hRs => by
    rw [Function.iterate_succ_apply]; dsimp only [traceStep]; split_ifs with h
    · have ih := traceStep_preserves rq s N R hR k ((st.2.unpair.1 - 2) / 2, st.2.unpair.2)
        h.2.2.2.1 (hR _ _ h.2.2.2.1 hs h.2.2.2.2 hRs)
      have := Nat.unpair_add_le st.2; exact ⟨ih.1, le_trans ih.2.1 (by omega), ih.2.2⟩
    · exact traceStep_preserves rq s N R hR k st hs hRs

private lemma traceStep_congr_rq {rq₁ rq₂ : ℕ → ℕ → Bool} {s N : ℕ}
    (hrq : ∀ j < s, ∀ i < s, rq₁ j i = rq₂ j i) :
    ∀ k (st : ℕ × ℕ), st.1 < s → (traceStep rq₁ s N)^[k] st = (traceStep rq₂ s N)^[k] st
  | 0, _, _ => rfl
  | k + 1, st, hs => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : traceStep rq₁ s N st = traceStep rq₂ s N st := by
      dsimp only [traceStep]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
          (hrq _ h1.2.2.2.1 _ hs).symm.trans h1.2.2.2.2⟩ h2
      · exact absurd ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
          (hrq _ h2.2.2.2.1 _ hs).trans h2.2.2.2.2⟩ h1
      · rfl
    rw [hstep]; refine traceStep_congr_rq hrq k _ ?_
    dsimp only [traceStep]; split_ifs with h <;> [exact h.2.2.2.1; exact hs]

private lemma iterate_fix {α : Type*} (f : α → α) (x : α) (h : f x = x) : ∀ k, f^[k] x = x
  | 0 => rfl | k + 1 => by rw [Function.iterate_succ_apply, h, iterate_fix f x h k]

private lemma traceStep_iter_eq (rq : ℕ → ℕ → Bool) (s N : ℕ) :
    ∀ m k i, m ≤ k → (traceStep rq s N)^[k] (i, m) = (traceStep rq s N)^[m] (i, m) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k i hmk
    by_cases h : N ≤ m ∧ 2 ≤ m.unpair.1 ∧ m.unpair.1 % 2 = 0 ∧
        (m.unpair.1 - 2) / 2 < s ∧ rq ((m.unpair.1 - 2) / 2) i = true
    · have := Nat.unpair_add_le m; have hlt : m.unpair.2 < m := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hstep : traceStep rq s N (i, m' + 1) =
          (((m' + 1).unpair.1 - 2) / 2, (m' + 1).unpair.2) := by simp [traceStep, h]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
      exact (ih _ hlt k' _ (by omega)).trans (ih _ hlt m' _ (by omega)).symm
    · have hfix : traceStep rq s N (i, m) = (i, m) := by dsimp only [traceStep]; rw [ite_eq_right h]
      rw [iterate_fix _ _ hfix k, iterate_fix _ _ hfix m]

private noncomputable def evalCond (p q : ℕ → Option P) (π : P → ℕ → Bool)
    (s N : ℕ) (u raw : ℕ → ℕ → Bool) (i n : ℕ) : Bool :=
  let st := (traceStep (relQ q) s N)^[n] (i, n)
  if st.2 < N then u st.1 st.2
  else if st.2.unpair.1 % 2 = 1 ∧ st.2.unpair.1 / 2 < s ∧
      relP p q (st.2.unpair.1 / 2) st.1 = true then
    (p (st.2.unpair.1 / 2)).elim false fun a ↦ π a st.2.unpair.2
  else raw st.1 st.2

private lemma evalCond_lt {p q : ℕ → Option P} {π : P → ℕ → Bool} {s N : ℕ} {u raw : ℕ → ℕ → Bool}
    {i n : ℕ} (hN : n < N) : evalCond p q π s N u raw i n = u i n := by
  have hfix : traceStep (relQ q) s N (i, n) = (i, n) := by simp [traceStep, Nat.not_le.mpr hN]
  simp [evalCond, iterate_fix _ _ hfix n, hN]

private lemma evalCond_odd {p q : ℕ → Option P} {π : P → ℕ → Bool} {s N : ℕ} {u raw : ℕ → ℕ → Bool}
    {i n : ℕ} (hN : ¬ n < N)
    (h1 : n.unpair.1 % 2 = 1 ∧ n.unpair.1 / 2 < s ∧ relP p q (n.unpair.1 / 2) i = true) :
    evalCond p q π s N u raw i n = (p (n.unpair.1 / 2)).elim false fun a ↦ π a n.unpair.2 := by
  have hfix : traceStep (relQ q) s N (i, n) = (i, n) := by
    simp [traceStep, show ¬ n.unpair.1 % 2 = 0 by omega]
  simp [evalCond, iterate_fix _ _ hfix n, hN, h1]

private lemma evalCond_even {p q : ℕ → Option P} {π : P → ℕ → Bool} {s N : ℕ} {u raw : ℕ → ℕ → Bool}
    {i n : ℕ} (hN : ¬ n < N) (h2 : 2 ≤ n.unpair.1 ∧ n.unpair.1 % 2 = 0 ∧
      (n.unpair.1 - 2) / 2 < s ∧ relQ q ((n.unpair.1 - 2) / 2) i = true) :
    evalCond p q π s N u raw i n = evalCond p q π s N u raw ((n.unpair.1 - 2) / 2) n.unpair.2 := by
  have := Nat.unpair_add_le n; obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep : traceStep (relQ q) s N (i, n) = ((n.unpair.1 - 2) / 2, n.unpair.2) := by
    simp [traceStep, Nat.le_of_not_lt hN, h2]
  have hiter : (traceStep (relQ q) s N)^[n] (i, n) =
      (traceStep (relQ q) s N)^[n.unpair.2] ((n.unpair.1 - 2) / 2, n.unpair.2) := by
    conv_lhs => rw [hm, Function.iterate_succ_apply, ← hm, hstep]
    exact traceStep_iter_eq _ _ _ _ _ _ (by omega)
  simp [evalCond, hiter]

private lemma evalCond_else {p q : ℕ → Option P} {π : P → ℕ → Bool} {s N : ℕ} {u raw : ℕ → ℕ → Bool}
    {i n : ℕ} (hN : ¬ n < N)
    (h1 : ¬ (n.unpair.1 % 2 = 1 ∧ n.unpair.1 / 2 < s ∧ relP p q (n.unpair.1 / 2) i = true))
    (h2 : ¬ (2 ≤ n.unpair.1 ∧ n.unpair.1 % 2 = 0 ∧ (n.unpair.1 - 2) / 2 < s ∧
      relQ q ((n.unpair.1 - 2) / 2) i = true)) : evalCond p q π s N u raw i n = raw i n := by
  have hfix : traceStep (relQ q) s N (i, n) = (i, n) := by
    dsimp only [traceStep]; rw [ite_eq_right]; exact fun h ↦ h2 h.2
  simp [evalCond, iterate_fix _ _ hfix n, hN, h1]

private lemma evalCond_eq_of {p q : ℕ → Option P} {π : P → ℕ → Bool} {s N M : ℕ}
    {u raw₁ raw₂ : ℕ → ℕ → Bool} (R : ℕ → Prop)
    (hR : ∀ j i, j < s → i < s → relQ q j i = true → R i → R j)
    (hraw : ∀ j < s, R j → ∀ m < M, raw₁ j m = raw₂ j m) {n i : ℕ} (hn : n < M) (hi : i < s)
    (hRi : R i) : evalCond p q π s N u raw₁ i n = evalCond p q π s N u raw₂ i n := by
  dsimp only [evalCond]
  obtain ⟨h1, h2, h3⟩ := traceStep_preserves (relQ q) s N R hR n (i, n) hi hRi
  split_ifs <;> [rfl; rfl; exact hraw _ h1 h3 _ (lt_of_le_of_lt h2 hn)]

private lemma computableIn_evalCond_padRaw {p q : ℕ → Option P} {π : P → ℕ → Bool}
    {s N : ℕ} {u : ℕ → ℕ → Bool} {x : P} {B : ℕ → Bool}
    (hB : ∀ k < s, ∀ a, p k = some a → ¬ x ≤ a → turingLe (π a) B)
    {i : ℕ} (hi : i < s) (hnot : ∀ b, q i = some b → ¬ x ≤ b) :
    ComputableIn₂ {cantorOracle B} (fun t n ↦ evalCond p q π s N u (padRaw t) i n) := by
  classical
  obtain ⟨uFun, huFun, hu_ok⟩ := primrec_table u s N
  obtain ⟨rpFun, hrpFun, hrp_ok⟩ := primrec_table (relP p q) s s
  obtain ⟨rqFun, hrqFun, hrq_ok⟩ := primrec_table (relQ q) s s
  let f : ℕ × ℕ → ℕ × ℕ := fun q' ↦ (traceStep rqFun s N)^[q'.2] (i, q'.2)
  have hf : Primrec f := Primrec.nat_iterate Primrec.snd ((Primrec.const i).pair Primrec.snd)
    ((primrec_traceStep hrqFun s N).comp Primrec.snd).to₂
  have hSt1 := Primrec.fst.comp hf; have hSt2 := Primrec.snd.comp hf
  have hFst := Primrec.fst.comp (Primrec.unpair.comp hSt2)
  have hK := Primrec.nat_div.comp hFst (Primrec.const 2)
  let row (k : ℕ) : ℕ → Bool :=
    if h : ∃ a, p k = some a ∧ ¬ x ≤ a then π h.choose else zeroReal
  have hRow : ∀ k < s, ComputableIn {cantorOracle B} (row k) := fun k hk ↦ by
    dsimp only [row]; split_ifs with h
    exacts [turingLe_iff_computableIn.mp (hB k hk h.choose h.choose_spec.1 h.choose_spec.2),
      ComputableIn.const false]
  have hb1 : ComputableIn {cantorOracle B} (fun q' : ℕ × ℕ ↦ decide ((f q').2 < N)) :=
    (Primrec.nat_lt.comp hSt2 (Primrec.const N)).decide.computableIn
  have hb2 : ComputableIn {cantorOracle B} (fun q' : ℕ × ℕ ↦ decide ((f q').2.unpair.1 % 2 = 1 ∧
      (f q').2.unpair.1 / 2 < s ∧ rpFun ((f q').2.unpair.1 / 2) (f q').1 = true)) :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp hFst (Primrec.const 2)) (Primrec.const 1)).and
      ((Primrec.nat_lt.comp hK (Primrec.const s)).and
        (Primrec.eq.comp (hrpFun.comp hK hSt1) (Primrec.const true)))).decide.computableIn
  refine RecursiveIn.of_eq (computableIn_cond hb1 (huFun.comp hSt1 hSt2).computableIn
    (computableIn_cond hb2 ((computableIn₂_table row s hRow).comp
      (hK.pair (Primrec.snd.comp (Primrec.unpair.comp hSt2))).computableIn)
      (primrec_padRaw.comp (Primrec.fst.pair (hSt1.pair hSt2))).computableIn)) fun ⟨t, n⟩ ↦ by
    congr 1; obtain ⟨hst1, _, hstNot⟩ := traceStep_preserves (relQ q) s N _
      (fun _ _ _ _ ↦ relQ_preserves_not_le) n (i, n) hi hnot
    have hstEq : f (t, n) = (traceStep (relQ q) s N)^[n] (i, n) :=
      traceStep_congr_rq hrq_ok n (i, n) hi
    change (bif decide ((f (t, n)).2 < N) then _ else _) = _
    simp only [hstEq, evalCond]; set st := (traceStep (relQ q) s N)^[n] (i, n)
    by_cases hN : st.2 < N
    · simp [hN, hu_ok _ hst1 _ hN]
    · have hrp_st : st.2.unpair.1 / 2 < s →
          rpFun (st.2.unpair.1 / 2) st.1 = relP p q (st.2.unpair.1 / 2) st.1 :=
        fun hk ↦ hrp_ok _ hk _ hst1
      by_cases h1 : st.2.unpair.1 % 2 = 1 ∧ st.2.unpair.1 / 2 < s ∧
          relP p q (st.2.unpair.1 / 2) st.1 = true
      · simp only [hN, decide_false, Bool.cond_false, h1.1, h1.2.1, hrp_st h1.2.1, h1.2.2,
          and_self, decide_true, Bool.cond_true, ↓reduceIte]
        rcases decide_eq_true_eq.mp h1.2.2 with ⟨a, b, ha, hb, hab⟩
        have hex : ∃ a', p (st.2.unpair.1 / 2) = some a' ∧ ¬ x ≤ a' :=
          ⟨a, ha, fun hle ↦ hstNot b hb (le_trans hle (le_of_lt hab))⟩
        have hrow : row (st.2.unpair.1 / 2) = π a := by
          dsimp only [row]; rw [dite_eq_left hex, Option.some.inj (hex.choose_spec.1.symm.trans ha)]
        rw [hrow, ha]; rfl
      · have h1' : ¬ (st.2.unpair.1 % 2 = 1 ∧ st.2.unpair.1 / 2 < s ∧
            rpFun (st.2.unpair.1 / 2) st.1 = true) := fun h ↦ h1 ⟨h.1, h.2.1, hrp_st h.2.1 ▸ h.2.2⟩
        simp [hN, h1, h1']

end ForcingCore

private lemma turingLe_of_evaln_search {B y : ℕ → Bool} {oracle : ℕ → ℕ → Bool} {c : Code}
    (hOracle : ComputableIn₂ {cantorOracle B} oracle)
    (hTotal : ∀ n, ∃ t k d, Code.evaln (fun z ↦ some (Bool.toNat (oracle t z))) k c n = some d)
    (hSound : ∀ t k n d, Code.evaln (fun z ↦ some (Bool.toNat (oracle t z))) k c n = some d →
      d.output = Bool.toNat (y n)) : turingLe y B := by
  have hOracleNat : ComputableIn₂ {cantorOracle B} (fun t z ↦ Bool.toNat (oracle t z)) :=
    (Primrec.dom_bool Bool.toNat).computableIn.comp hOracle
  let sim : ℕ → ℕ → Option Code.Halt := fun n e ↦
    Code.evaln (fun z ↦ some (Bool.toNat (oracle e.unpair.1 z))) e.unpair.2 c n
  have hSim : ComputableIn₂ {cantorOracle B} sim := (Code.computableIn_evaln hOracleNat).comp
    ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
      ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
        ((Primrec.const c).pair Primrec.fst))).computableIn
  let flag : ℕ → ℕ → ℕ := fun n e ↦ bif (sim n e).isSome then 0 else 1
  have hFlag : ComputableIn₂ {cantorOracle B} flag :=
    (Primrec.cond Primrec.option_isSome (Primrec.const 0) (Primrec.const 1)).computableIn.comp hSim
  let out : ℕ → ℕ → ℕ := fun n e ↦ ((sim n e).map Code.Halt.output).getD 0
  have hOut : ComputableIn₂ {cantorOracle B} out := (Primrec.option_getD.comp
    (Primrec.option_map₁ Code.Halt.primrec_output) (Primrec.const 0)).computableIn.comp hSim
  have hComp := Nat.RecursiveIn.comp (ComputableIn₂.iff_nat.mp hOut) (Nat.RecursiveIn.pair
    Nat.Primrec.id.recursiveIn (Nat.RecursiveIn.rfind (ComputableIn₂.iff_nat.mp hFlag)))
  have hNat : ComputableIn {cantorOracle B} (fun n ↦ Bool.toNat (y n)) := by
    refine RecursiveIn.iff_nat.mpr (hComp.of_eq fun n ↦ ?_)
    obtain ⟨t, k, d, hd⟩ := hTotal n
    have hdom : (Nat.rfind fun e ↦ (fun m ↦ decide (m = 0)) <$>
        Part.some (flag (Nat.pair n e).unpair.1 (Nat.pair n e).unpair.2)).Dom :=
      Nat.rfind_dom.mpr ⟨Nat.pair t k, by simp [flag, sim, hd], fun _ ↦ trivial⟩
    obtain ⟨e₀, he₀⟩ := Part.dom_iff_mem.mp hdom
    have hspec := Nat.rfind_spec he₀
    simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some, Part.mem_some_iff] at hspec
    have his : (sim n e₀).isSome = true := by by_contra hf; simp [flag, hf] at hspec
    obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp his
    rw [Part.eq_some_iff.mpr he₀]
    simp [Seq.seq, Part.map_eq_map, Part.bind_eq_bind, out, hd₀,
      hSound e₀.unpair.1 e₀.unpair.2 n d₀ hd₀]
  rw [turingLe_iff_computableIn]
  exact RecursiveIn.of_eq ((Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.computableIn.comp
    hNat) fun n ↦ by cases hy : y n <;> simp [hy]

/-! ### Countable extension lemma (Step 1) -/

private lemma exists_option_enum_of_countable {P : Type} {A : Set P} (hA : A.Countable) :
    ∃ f : ℕ → Option P, (∀ i a, f i = some a → a ∈ A) ∧ (∀ a ∈ A, ∃ i, f i = some a) ∧
      (∀ i j a, f i = some a → f j = some a → i = j) := by
  classical
  have : Countable A := hA.to_subtype; obtain ⟨e, he⟩ := exists_injective_nat A
  refine ⟨fun i ↦ if h : ∃ x : A, e x = i then some h.choose.1 else none, ?_, ?_, ?_⟩
  · intro i a ha; dsimp only at ha; split_ifs at ha with h; exact Option.some.inj ha ▸ h.choose.2
  · intro a ha; have hex : ∃ x : A, e x = e ⟨a, ha⟩ := ⟨⟨a, ha⟩, rfl⟩
    exact ⟨e ⟨a, ha⟩, by simp [hex, congrArg _ (he hex.choose_spec)]⟩
  · intro i j a hi hj; dsimp only at hi hj; split_ifs at hi with h1; split_ifs at hj with h2
    rw [← h1.choose_spec, ← h2.choose_spec,
      Subtype.ext ((Option.some.inj hi).trans (Option.some.inj hj).symm)]

private noncomputable def evalTag {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) (s N : ℕ) (u raw : ℕ → ℕ → Bool) : Sum ℕ ℕ → ℕ → Bool
  | Sum.inl k => (p k).elim zeroReal π | Sum.inr i => evalCond p q π s N u raw i

private noncomputable def tagOracle {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) (s : ℕ) (st : ℕ × (ℕ → ℕ → Bool)) (tagL : List (Sum ℕ ℕ))
    (raw : ℕ → ℕ → Bool) : ℕ → Option ℕ :=
  Code.partAnswers (cantorOracle (listJoin (tagL.map (evalTag p q π s st.1 st.2 raw))))

private def IsValidReq {P : Type} [PartialOrder P] (p q : ℕ → Option P) (s : ℕ)
    (tagX : Sum ℕ ℕ) (tagL : List (Sum ℕ ℕ)) : Prop :=
  tagX.elim id id < s ∧ ∃ x, tagX.elim p q = some x ∧
    ∀ t ∈ tagL, t.elim id id < s ∧ ∃ y, t.elim p q = some y ∧ ¬ x ≤ y

private noncomputable def forcingStep {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) (s : ℕ) (st : ℕ × (ℕ → ℕ → Bool)) : ℕ × (ℕ → ℕ → Bool) := by
  classical
  exact match Encodable.decode (α := Code × Sum ℕ ℕ × List (Sum ℕ ℕ)) s.unpair.1 with
  | some (c, Sum.inr r, tagL) =>
    if IsValidReq p q s (.inr r) tagL then
      let n₀ := Nat.pair 0 st.1
      if h : ∃ raw k d, Code.evaln (tagOracle p q π s st tagL raw) k c n₀ = some d then
        (max (max (st.1 + 1) (n₀ + 1)) h.choose_spec.choose_spec.choose.use,
          fun i n ↦ if i = r ∧ n = n₀ then decide (h.choose_spec.choose_spec.choose.output = 0)
            else h.choose i n)
      else (st.1 + 1, fun _ _ ↦ false)
    else (st.1 + 1, fun _ _ ↦ false)
  | some (c, Sum.inl k₀, tagL) =>
    if IsValidReq p q s (.inl k₀) tagL then
      if h : ∃ raw n k d, Code.evaln (tagOracle p q π s st tagL raw) k c n = some d ∧
          d.output ≠ Bool.toNat ((p k₀).elim zeroReal π n) then
        (max (st.1 + 1) h.choose_spec.choose_spec.choose_spec.choose.use, h.choose)
      else (st.1 + 1, fun _ _ ↦ false)
    else (st.1 + 1, fun _ _ ↦ false)
  | none => (st.1 + 1, fun _ _ ↦ false)

private lemma forcingStep_gt {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) (s : ℕ) (st : ℕ × (ℕ → ℕ → Bool)) : st.1 < (forcingStep p q π s st).1 := by
  classical
  unfold forcingStep
  rcases Encodable.decode (α := Code × Sum ℕ ℕ × List (Sum ℕ ℕ)) s.unpair.1 with _ | ⟨c, _ | _, t⟩
  exacts [Nat.lt_succ_self _, by dsimp only; split_ifs <;> dsimp <;> omega,
    by dsimp only; split_ifs <;> dsimp <;> omega]

private noncomputable def forcingState {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) : ℕ → ℕ × (ℕ → ℕ → Bool)
  | 0 => ⟨1, fun _ _ ↦ false⟩
  | s + 1 => let st := forcingState p q π s; let ch := forcingStep p q π s st
    ⟨ch.1, fun i n ↦ if i < s then evalCond p q π s st.1 st.2 ch.2 i n else false⟩

private lemma forcingState_len_ge {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) : ∀ s, s < (forcingState p q π s).1
  | 0 => Nat.zero_lt_one
  | s + 1 => lt_of_le_of_lt (forcingState_len_ge p q π s) (forcingStep_gt _ _ _ _ _)

private lemma forcingState_pref_stable {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) {s₁ s₂ i n : ℕ} (hs : s₁ ≤ s₂) (hi : i < s₁)
    (hn : n < (forcingState p q π s₁).1) :
    (forcingState p q π s₂).2 i n = (forcingState p q π s₁).2 i n := by
  have hmono : Monotone (fun t ↦ (forcingState p q π t).1) :=
    monotone_nat_of_le_succ fun t ↦ Nat.le_of_lt (forcingStep_gt p q π t (forcingState p q π t))
  induction s₂, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [forcingState]; dsimp only
    rw [ite_eq_left (lt_of_lt_of_le hi hk), evalCond_lt (lt_of_lt_of_le hn (hmono hk)), ih]

private lemma exists_stage_between {f : ℕ → ℕ} (hinc : ∀ k, f k < f (k + 1)) {s n : ℕ}
    (hle : f s ≤ n) : ∃ t, s ≤ t ∧ f t ≤ n ∧ n < f (t + 1) := by
  classical
  have hge : ∀ k, k ≤ f k := fun k ↦ by
    induction k with | zero => exact Nat.zero_le _ | succ k ih => exact lt_of_le_of_lt ih (hinc k)
  have hex : ∃ d, n < f (s + d + 1) := ⟨n, lt_of_lt_of_le (by omega) (hge (s + n + 1))⟩
  refine ⟨s + Nat.find hex, Nat.le_add_right _ _, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rwa [h0, Nat.add_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hd]; exact Nat.le_of_not_lt (Nat.find_min hex (m := d) (by omega))

private noncomputable def forcingReal {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) (i n : ℕ) : Bool := (forcingState p q π (max i n + 1)).2 i n

private lemma forcingReal_eq_pref {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) {s i n : ℕ} (hi : i < s) (hn : n < (forcingState p q π s).1) :
    forcingReal p q π i n = (forcingState p q π s).2 i n :=
  (forcingState_pref_stable p q π (le_max_right s _) (Nat.lt_succ_of_le (le_max_left i n))
    (lt_of_le_of_lt (Nat.le_of_lt (Nat.lt_succ_of_le (le_max_right i n)))
      (forcingState_len_ge p q π (max i n + 1)))).symm.trans
    (forcingState_pref_stable p q π (le_max_left s _) hi hn)

private lemma forcingReal_eq_evalCond {P : Type} [PartialOrder P] (p q : ℕ → Option P)
    (π : P → ℕ → Bool) : ∀ n s i, i < s → forcingReal p q π i n =
      evalCond p q π s (forcingState p q π s).1 (forcingState p q π s).2
        (forcingReal p q π) i n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s i hi
    have hstep {t j m} (hj : j < t) (hm : m < (forcingState p q π (t + 1)).1) :
        forcingReal p q π j m = evalCond p q π t (forcingState p q π t).1
          (forcingState p q π t).2 (forcingStep p q π t (forcingState p q π t)).2 j m := by
      rw [forcingReal_eq_pref p q π (s := t + 1) (by omega) hm, forcingState]
      dsimp only; rw [ite_eq_left hj]
    by_cases hN : n < (forcingState p q π s).1
    · rw [evalCond_lt hN, forcingReal_eq_pref p q π hi hN]
    · obtain ⟨t, hst, htn, htn'⟩ := exists_stage_between
        (fun k ↦ forcingStep_gt p q π k (forcingState p q π k)) (Nat.le_of_not_lt hN)
      by_cases h1 : n.unpair.1 % 2 = 1 ∧ n.unpair.1 / 2 < s ∧ relP p q (n.unpair.1 / 2) i = true
      · rw [evalCond_odd hN h1, hstep (lt_of_lt_of_le hi hst) htn',
          evalCond_odd (Nat.not_lt.mpr htn) ⟨h1.1, lt_of_lt_of_le h1.2.1 hst, h1.2.2⟩]
      · by_cases h2 : 2 ≤ n.unpair.1 ∧ n.unpair.1 % 2 = 0 ∧ (n.unpair.1 - 2) / 2 < s ∧
            relQ q ((n.unpair.1 - 2) / 2) i = true
        · have := Nat.unpair_add_le n; have hlt : n.unpair.2 < n := by omega
          have h2t : 2 ≤ n.unpair.1 ∧ n.unpair.1 % 2 = 0 ∧ (n.unpair.1 - 2) / 2 < t ∧
              relQ q ((n.unpair.1 - 2) / 2) i = true :=
            ⟨h2.1, h2.2.1, lt_of_lt_of_le h2.2.2.1 hst, h2.2.2.2⟩
          rw [evalCond_even hN h2, hstep (lt_of_lt_of_le hi hst) htn',
            evalCond_even (Nat.not_lt.mpr htn) h2t, ← hstep h2t.2.2.1 (lt_trans hlt htn')]
          exact ih n.unpair.2 hlt s _ h2.2.2.1
        · rw [evalCond_else hN h1 h2]

private lemma countable_extension {P : Type} [PartialOrder P] {S S' : Set P}
    (hS_down : ∀ ⦃x y : P⦄, x ∈ S → y ≤ x → y ∈ S) (hS_cnt : S.Countable)
    (hS'_cnt : S'.Countable) {π : P → ℕ → Bool} (hπ : IsIndependentEmbedding S π) :
    ∃ π' : P → ℕ → Bool, (∀ x ∈ S, π' x = π x) ∧ IsIndependentEmbedding S' π' := by
  classical
  obtain ⟨p, hp_mem, hp_surj, _⟩ := exists_option_enum_of_countable hS_cnt
  obtain ⟨q, hq_mem, hq_surj, hq_inj⟩ :=
    exists_option_enum_of_countable (hS'_cnt.mono Set.sdiff_subset)
  let π' : P → ℕ → Bool := fun y ↦ if h : ∃ i, q i = some y then forcingReal p q π h.choose else π y
  have hπ'_S : ∀ y ∈ S, π' y = π y := fun y hy ↦ by
    simp [π', show ¬ ∃ i, q i = some y from fun ⟨i, hi⟩ ↦ (hq_mem i y hi).2 hy]
  have hπ'_Q : ∀ {i y}, q i = some y → π' y = forcingReal p q π i := fun {i y} hi ↦ by
    have hex : ∃ j, q j = some y := ⟨i, hi⟩
    simp only [π', hex, ↓reduceDIte]; rw [hq_inj hex.choose i y hex.choose_spec hi]
  refine ⟨π', hπ'_S, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt; · exact turingLe_refl _
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · rw [hπ'_S x hxS, hπ'_S y hyS]; exact hπ.1 x hxS y hyS hxy
    · obtain ⟨k, hk⟩ := hp_surj x hxS; obtain ⟨i, hi⟩ := hq_surj y ⟨hy, hyS⟩
      rw [hπ'_S x hxS, hπ'_Q hi]
      refine turingLe_of_column_eq (col := 2 * k + 1) (N := (forcingState p q π (max k i + 1)).1)
        fun m hm ↦ ?_
      have hk2 : (2 * k + 1) / 2 = k := by omega
      rw [forcingReal_eq_evalCond p q π (Nat.pair (2 * k + 1) m) (max k i + 1) i (by omega),
        evalCond_odd (Nat.not_lt.mpr (le_trans hm (Nat.right_le_pair _ _)))
          ⟨by simp, by rw [Nat.unpair_pair, hk2]; omega,
            by rw [Nat.unpair_pair, hk2]; exact decide_eq_true_eq.mpr ⟨x, y, hk, hi, hlt⟩⟩]
      simp [hk2, hk]
    · exact absurd (hS_down hyS hxy) hxS
    · obtain ⟨j, hj⟩ := hq_surj x ⟨hx, hxS⟩; obtain ⟨i, hi⟩ := hq_surj y ⟨hy, hyS⟩
      rw [hπ'_Q hj, hπ'_Q hi]
      refine turingLe_of_column_eq (col := 2 * j + 2) (N := (forcingState p q π (max j i + 1)).1)
        fun m hm ↦ ?_
      have hj2 : (2 * j + 2 - 2) / 2 = j := by omega
      rw [forcingReal_eq_evalCond p q π (Nat.pair (2 * j + 2) m) (max j i + 1) i (by omega),
        evalCond_even (Nat.not_lt.mpr (le_trans hm (Nat.right_le_pair _ _)))
          ⟨by simp, by simp, by rw [Nat.unpair_pair, hj2]; omega,
            by rw [Nat.unpair_pair, hj2]; exact decide_eq_true_eq.mpr ⟨x, y, hj, hi, hlt⟩⟩]
      simp only [Nat.unpair_pair, hj2]
      exact (forcingReal_eq_evalCond p q π m (max j i + 1) j (by omega)).symm
  · intro x hx L hL hcomp
    obtain ⟨c, hc⟩ := turingLe_iff_exists_code.mp hcomp
    let toTag (y : P) : Sum ℕ ℕ := if h : ∃ i, p i = some y then Sum.inl h.choose
      else if h : ∃ j, q j = some y then Sum.inr h.choose else Sum.inl 0
    have htoTag : ∀ y ∈ S', (toTag y).elim p q = some y := fun y hy ↦ by
      dsimp only [toTag]; split_ifs with h1 h2
      exacts [h1.choose_spec, h2.choose_spec,
        absurd (hq_surj y ⟨hy, fun hyS ↦ h1 (hp_surj y hyS)⟩) h2]
    let tagX := toTag x; let tagL := L.map toTag
    let M := max (tagX.elim id id + 1) (tagL.toFinset.sup fun t ↦ t.elim id id + 1)
    obtain ⟨s, hsM, hdec⟩ : ∃ s, M ≤ s ∧
        Encodable.decode (α := Code × Sum ℕ ℕ × List (Sum ℕ ℕ)) s.unpair.1 = some (c, tagX, tagL) :=
      ⟨Nat.pair (Encodable.encode (c, tagX, tagL)) M, Nat.right_le_pair _ _, by simp⟩
    have htag_elim : tagX.elim p q = some x := htoTag x hx
    have hLval : ∀ t ∈ tagL, t.elim id id < s ∧ ∃ y, t.elim p q = some y ∧ ¬ x ≤ y := fun t ht ↦ by
      have htM : t.elim id id + 1 ≤ M := le_trans (Finset.le_sup
        (f := fun t : ℕ ⊕ ℕ ↦ t.elim id id + 1) (List.mem_toFinset.mpr ht)) (le_max_right _ _)
      obtain ⟨y, hyL, rfl⟩ := List.mem_map.mp ht
      exact ⟨by omega, y, htoTag y (hL y hyL).1, (hL y hyL).2⟩
    have hval : IsValidReq p q s tagX tagL := ⟨by omega, x, htag_elim, hLval⟩
    set st := forcingState p q π s
    have hmapZ_eq : L.map π' = tagL.map (evalTag p q π s st.1 st.2 (forcingReal p q π)) := by
      simp only [tagL, List.map_map]; refine List.map_congr_left fun y hyL ↦ ?_
      have hi_lt := (hLval _ (List.mem_map_of_mem hyL)).1
      dsimp only [Function.comp_apply, toTag]; split_ifs with h1 h2
      · simp [evalTag, hπ'_S y (hp_mem _ _ h1.choose_spec), h1.choose_spec]
      · rw [hπ'_Q h2.choose_spec]; funext n
        exact forcingReal_eq_evalCond p q π n s _ (by simpa [toTag, h1, h2] using hi_lt)
      · exact absurd (hq_surj y ⟨(hL y hyL).1, fun hyS ↦ h1 (hp_surj y hyS)⟩) h2
    have hZ_step_agree : ∀ raw, forcingStep p q π s st = ((forcingState p q π (s + 1)).1, raw) →
        ∀ t ∈ tagL, ∀ m < (forcingState p q π (s + 1)).1,
          evalTag p q π s st.1 st.2 (forcingReal p q π) t m =
            evalTag p q π s st.1 st.2 raw t m := fun raw hraw t ht m hm ↦ by
      cases t with
      | inl _ => rfl
      | inr i =>
        have hi_lt : i < s := (hLval _ ht).1; simp only [evalTag]
        rw [← forcingReal_eq_evalCond p q π m s i hi_lt, forcingReal_eq_pref p q π (s := s + 1)
          (by omega) hm, forcingState]; dsimp only; rw [ite_eq_left hi_lt, congrArg Prod.snd hraw]
    have heval_of_agree : ∀ {raw k n d}, Code.evaln (tagOracle p q π s st tagL raw) k c n = some d →
        d.use ≤ (forcingState p q π (s + 1)).1 → (∀ t ∈ tagL, ∀ m < (forcingState p q π (s + 1)).1,
          evalTag p q π s st.1 st.2 (forcingReal p q π) t m = evalTag p q π s st.1 st.2 raw t m) →
        d.output ∈ Code.eval (cantorOracle (listJoin (L.map π'))) c n :=
      fun {raw k n d} hd hdu hagr ↦ Code.evaln_sound
        (Code.evaln_eq_some_of_eqOn (τ := Code.partAnswers (cantorOracle (listJoin (L.map π')))) hd
          fun z hz ↦ by
            simp only [tagOracle, partAnswers_cantorOracle]
            rw [congrArg listJoin hmapZ_eq,
              listJoin_eq_of_lt tagL hagr z (lt_of_lt_of_le (Set.mem_Iio.mp hz) hdu)])
        fun _ _ _ hv ↦ Code.partAnswers_eq_some_iff.mp hv
    cases htagX : tagX with
    | inr r =>
      have hqr : q r = some x := by rw [htagX] at htag_elim; exact htag_elim
      have hr_lt : r < s := by have h1 := hval.1; rwa [htagX] at h1
      let n₀ := Nat.pair 0 st.1
      by_cases hHalt : ∃ raw k d, Code.evaln (tagOracle p q π s st tagL raw) k c n₀ = some d
      · let d := hHalt.choose_spec.choose_spec.choose
        let raw' := fun i n ↦ if i = r ∧ n = n₀ then decide (d.output = 0) else hHalt.choose i n
        have hstep : forcingStep p q π s st = (max (max (st.1 + 1) (n₀ + 1)) d.use, raw') := by
          have hdec' := hdec; have hval' := hval; rw [htagX] at hdec' hval'
          unfold forcingStep; rw [hdec']; dsimp only; rw [ite_eq_left hval', dite_eq_left hHalt]
        have hlen_s1 : (forcingState p q π (s + 1)).1 = max (max (st.1 + 1) (n₀ + 1)) d.use := by
          rw [forcingState]; exact congrArg Prod.fst hstep
        have hmem_d := heval_of_agree hHalt.choose_spec.choose_spec.choose_spec
          (hlen_s1 ▸ le_max_right _ _) fun t ht m hm ↦ by
            rw [hZ_step_agree raw' (by rw [hstep, hlen_s1]) t ht m hm]
            cases t with
            | inl _ => rfl
            | inr i =>
              obtain ⟨hi_lt, y, hyq, hnot⟩ := hLval _ ht
              exact evalCond_eq_of (fun j ↦ ∀ a, q j = some a → ¬ x ≤ a)
                (fun _ _ _ _ ↦ relQ_preserves_not_le)
                (fun j _ hj _ _ ↦ by
                  dsimp only [raw']; rw [ite_eq_right]
                  exact fun h ↦ hj x (h.1 ▸ hqr) le_rfl)
                hm hi_lt fun a ha ↦ (Option.some.inj (ha.symm.trans hyq) ▸ hnot)
        have hπ'_n0 : π' x n₀ = decide (d.output = 0) := by
          have hn0_lt : n₀ < (forcingState p q π (s + 1)).1 := hlen_s1 ▸
            lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_left _ _))
          rw [hπ'_Q hqr, forcingReal_eq_pref p q π (s := s + 1) (by omega) hn0_lt, forcingState]
          dsimp only; rw [ite_eq_left hr_lt, congrArg Prod.snd hstep,
            evalCond_else (Nat.not_lt.mpr (Nat.right_le_pair 0 _)) (by simp) (by simp)]
          simp [raw', n₀, st]
        have heq_out : d.output = Bool.toNat (π' x n₀) := Part.mem_unique hmem_d (hc n₀)
        rw [hπ'_n0] at heq_out; cases hd0 : d.output <;> simp [hd0] at heq_out
      · have hmem := hc n₀; rw [congrArg listJoin hmapZ_eq] at hmem
        obtain ⟨k, d, hk, _⟩ := Code.exists_evaln_eq_some_of_mem_eval
          (σ := tagOracle p q π s st tagL (forcingReal p q π))
          (fun _ _ hv ↦ Code.partAnswers_eq_some_iff.mpr hv) hmem
        exact hHalt ⟨forcingReal p q π, k, d, hk⟩
    | inl k₀ =>
      have hpk : p k₀ = some x := by rw [htagX] at htag_elim; exact htag_elim
      have hxS : x ∈ S := hp_mem k₀ x hpk
      by_cases hDiff : ∃ raw n k d, Code.evaln (tagOracle p q π s st tagL raw) k c n = some d ∧
          d.output ≠ Bool.toNat ((p k₀).elim zeroReal π n)
      · have hstep : forcingStep p q π s st = (max (st.1 + 1)
            hDiff.choose_spec.choose_spec.choose_spec.choose.use, hDiff.choose) := by
          have hdec' := hdec; have hval' := hval; rw [htagX] at hdec' hval'
          unfold forcingStep; rw [hdec']; dsimp only; rw [ite_eq_left hval', dite_eq_left hDiff]
        have hlen_s1 : (forcingState p q π (s + 1)).1 =
            max (st.1 + 1) hDiff.choose_spec.choose_spec.choose_spec.choose.use := by
          rw [forcingState]; exact congrArg Prod.fst hstep
        obtain ⟨hd', hne'⟩ := hDiff.choose_spec.choose_spec.choose_spec.choose_spec
        exact hne' ((Part.mem_unique (heval_of_agree hd' (hlen_s1 ▸ le_max_right _ _)
          (hZ_step_agree _ (by rw [hstep, hlen_s1]))) (hc _)).trans (by simp [hπ'_S x hxS, hpk]))
      · let MS : List P := (List.range s).filterMap fun k ↦
          (p k).bind fun a ↦ if ¬ x ≤ a then some a else none
        have hMS : ∀ a ∈ MS, a ∈ S ∧ ¬ x ≤ a := fun a ha ↦ by
          obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp ha
          rcases hpk' : p k with _ | b
          · simp [hpk'] at hk
          · simp only [hpk', Option.bind_some] at hk; split_ifs at hk with hn
            obtain rfl := Option.some.inj hk; exact ⟨hp_mem k b hpk', hn⟩
        let B := listJoin (MS.map π)
        have hB_mem : ∀ k < s, ∀ a, p k = some a → ¬ x ≤ a → turingLe (π a) B :=
          fun k hk a hpa hnot ↦ turingLe_listJoin (List.mem_map.mpr ⟨a, List.mem_filterMap.mpr
            ⟨k, List.mem_range.mpr hk, by simp [hpa, hnot]⟩, rfl⟩)
        have hOracle : ComputableIn₂ {cantorOracle B}
            (fun t m ↦ listJoin (tagL.map (evalTag p q π s st.1 st.2 (padRaw t))) m) := by
          refine computableIn_listJoin tagL fun t ht ↦ ?_
          obtain ⟨ht_lt, y, hy_res, hnot⟩ := hLval t ht
          cases t with
          | inl k =>
            have hpk' : p k = some y := hy_res
            exact RecursiveIn.of_eq ((turingLe_iff_computableIn.mp
              (hB_mem k ht_lt y hpk' hnot)).comp ComputableIn.snd) fun _ ↦ by simp [evalTag, hpk']
          | inr i =>
            exact computableIn_evalCond_padRaw hB_mem ht_lt fun b hb ↦
              (Option.some.inj (hb.symm.trans hy_res) ▸ hnot)
        refine hπ.2 x hxS MS hMS (turingLe_of_evaln_search (c := c) hOracle (fun n ↦ ?_)
          fun t k n d hd ↦ ?_)
        · have hmem := hc n; rw [hπ'_S x hxS, congrArg listJoin hmapZ_eq] at hmem
          obtain ⟨k, d, hd, _⟩ := Code.exists_evaln_eq_some_of_mem_eval
            (σ := tagOracle p q π s st tagL (forcingReal p q π))
            (fun _ _ hv ↦ Code.partAnswers_eq_some_iff.mpr hv) hmem
          obtain ⟨t, ht⟩ := exists_padRaw_eq (forcingReal p q π) s k
          refine ⟨t, k, d, Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_⟩
          simp only [tagOracle, partAnswers_cantorOracle]; congr 2
          refine listJoin_eq_of_lt tagL (fun tg htg m hm ↦ ?_) z
            (lt_of_lt_of_le (Set.mem_Iio.mp hz) (Code.evaln_use_le hd))
          cases tg with
          | inl _ => rfl
          | inr i =>
            exact evalCond_eq_of (fun _ ↦ True) (fun _ _ _ _ _ _ ↦ trivial)
              (fun j hj _ r hr ↦ (ht j hj r hr).symm) hm (hLval _ htg).1 trivial
        · by_contra hne
          exact hDiff ⟨padRaw t, n, k, d, by simpa [tagOracle, partAnswers_cantorOracle] using hd,
            by simp [hpk, hne]⟩

/-! ### Sacks's Embedding Theorem (Theorem 6.9) -/

private theorem sacks_embedding_locally_countable_zero {P : Type} [PartialOrder P]
    (hlc : IsLocallyCountable P) (hcard : Cardinal.mk P ≤ Cardinal.aleph 1) :
    Nonempty (P ↪o TotalTuringDegree) := by
  classical
  by_cases hemp : IsEmpty P
  · exact ⟨⟨⟨isEmptyElim, fun x ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩⟩
  rw [not_isEmpty_iff] at hemp
  let ω₁ : Ordinal.{0} := (Cardinal.aleph 1).ord
  obtain ⟨inj⟩ := (Cardinal.le_def P ω₁.ToType).mp
    (hcard.trans_eq (by simp [ω₁, Cardinal.mk_toType]))
  let enum (α : Ordinal.{0}) : P := if h : α ∈ Set.Iio ω₁ then
    Function.invFun inj (Ordinal.ToType.mk ⟨α, h⟩) else Classical.arbitrary P
  have henum_surj : ∀ x : P, ∃ α < ω₁, enum α = x := fun x ↦
    ⟨(inj x).toOrd.1, (inj x).toOrd.2, by
      dsimp only [enum]; rw [dite_eq_left (inj x).toOrd.2, Ordinal.ToType.mk.apply_symm_apply,
        Function.leftInverse_invFun inj.injective]⟩
  let S (α : Ordinal.{0}) : Set P := {y : P | ∃ β < α, y ≤ enum β}
  have hS_mono : ∀ {α β : Ordinal.{0}}, α ≤ β → S α ⊆ S β :=
    fun hαβ _ ⟨γ, hγα, hle⟩ ↦ ⟨γ, lt_of_lt_of_le hγα hαβ, hle⟩
  have hS_down : ∀ α : Ordinal.{0}, ∀ ⦃x y : P⦄, x ∈ S α → y ≤ x → y ∈ S α :=
    fun _ _ _ ⟨γ, hγ, hle⟩ hyx ↦ ⟨γ, hγ, le_trans hyx hle⟩
  have hS_cnt : ∀ α : Ordinal.{0}, α < ω₁ → (S α).Countable := fun α hα ↦ by
    have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp
      (by rw [Cardinal.mk_toType]; exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hα))
    exact (Set.countable_iUnion fun β : α.ToType ↦ hlc (enum β.toOrd.1)).mono fun y ⟨γ, hγ, h⟩ ↦
      Set.mem_iUnion.mpr ⟨Ordinal.ToType.mk ⟨γ, hγ⟩, by simpa using h⟩
  have hS_succ_cnt : ∀ α : Ordinal.{0}, α < ω₁ → (S (α + 1)).Countable := fun α hα ↦
    ((hS_cnt α hα).union (hlc (enum α))).mono fun y ⟨γ, hγ, h⟩ ↦
      (lt_or_eq_of_le (Order.lt_add_one_iff.mp hγ)).elim
        (fun hlt ↦ Or.inl ⟨γ, hlt, h⟩) (fun heq ↦ Or.inr (heq ▸ h))
  let F : Ordinal.{0} → P → ℕ → Bool := fun α ↦
    Ordinal.limitRecOn (motive := fun _ ↦ P → ℕ → Bool) α (fun _ ↦ zeroReal)
      (fun β prev ↦ if h : β < ω₁ ∧ IsIndependentEmbedding (S β) prev then
        (countable_extension (hS_down β) (hS_cnt β h.1) (hS_succ_cnt β h.1) h.2).choose else prev)
      (fun lam _ ih x ↦
        if h : ∃ β : Set.Iio lam, x ∈ S β.1 then ih h.choose.1 h.choose.2 x else zeroReal)
  have hInv : ∀ α : Ordinal.{0}, α ≤ ω₁ →
      IsIndependentEmbedding (S α) (F α) ∧ ∀ β ≤ α, ∀ x ∈ S β, F α x = F β x :=
    fun α ↦ Ordinal.limitRecOn (motive := fun α ↦ α ≤ ω₁ →
      IsIndependentEmbedding (S α) (F α) ∧ ∀ β ≤ α, ∀ x ∈ S β, F α x = F β x) α
      (fun _ ↦ ⟨⟨fun _ hx ↦ (not_lt_bot hx.choose_spec.1).elim,
        fun _ hx ↦ (not_lt_bot hx.choose_spec.1).elim⟩,
        fun β hβ _ _ ↦ by obtain rfl : β = 0 := le_antisymm hβ bot_le; rfl⟩)
      (fun β ih hβ1 ↦ by
        have hβ_lt : β < ω₁ := lt_of_lt_of_le (Order.lt_succ β) hβ1
        obtain ⟨hInd_β, hAgr_β⟩ := ih (le_of_lt hβ_lt)
        have hF_succ : F (β + 1) = (countable_extension (hS_down β)
            (hS_cnt β hβ_lt) (hS_succ_cnt β hβ_lt) hInd_β).choose := by
          simp only [F, Ordinal.limitRecOn_add_one, hβ_lt, hInd_β, and_self, ↓reduceDIte]
        have hspec := (countable_extension (hS_down β) (hS_cnt β hβ_lt) (hS_succ_cnt β hβ_lt)
          hInd_β).choose_spec
        refine ⟨hF_succ ▸ hspec.2, fun γ hγ x hx ↦ ?_⟩
        rcases lt_or_eq_of_le hγ with hγlt | rfl
        · have hγβ := Order.lt_add_one_iff.mp hγlt
          rw [hF_succ, hspec.1 x (hS_mono hγβ hx), hAgr_β γ hγβ x hx]
        · rfl)
      (fun lam hlim ih hlam ↦ by
        have hAgr : ∀ β ≤ lam, ∀ x ∈ S β, F lam x = F β x := fun β hβ x hx ↦ by
          rcases lt_or_eq_of_le hβ with hβlt | rfl
          · have hex : ∃ γ : Set.Iio lam, x ∈ S γ.1 := ⟨⟨β, hβlt⟩, hx⟩
            have hFl : F lam x = F hex.choose.1 x := by
              simp only [F, Ordinal.limitRecOn_limit _ _ _ _ hlim, hex, ↓reduceDIte]
            rw [hFl]; rcases le_total hex.choose.1 β with hle | hle
            · exact ((ih β hβlt (hβ.trans hlam)).2 _ hle x hex.choose_spec).symm
            · exact (ih hex.choose.1 hex.choose.2 (hex.choose.2.le.trans hlam)).2 β hle x hx
          · rfl
        have hmem_lim : ∀ M : List P, (∀ y ∈ M, y ∈ S lam) → ∃ β < lam, ∀ y ∈ M, y ∈ S β := by
          intro M hM; induction M with
          | nil => exact ⟨0, hlim.pos, fun _ h ↦ by cases h⟩
          | cons a as ihM =>
            obtain ⟨β₁, hβ₁, has⟩ := ihM fun y hy ↦ hM y (List.mem_cons_of_mem a hy)
            obtain ⟨γ, hγ, ha⟩ := hM a List.mem_cons_self
            exact ⟨max β₁ (γ + 1), max_lt hβ₁ (hlim.add_one_lt hγ), fun y hy ↦
              (List.mem_cons.mp hy).elim
                (fun heq ↦ heq ▸ ⟨γ, lt_of_lt_of_le (Order.lt_succ γ) (le_max_right _ _), ha⟩)
                fun hm ↦ hS_mono (le_max_left _ _) (has y hm)⟩
        refine ⟨⟨fun x hx y hy hxy ↦ ?_, fun x hx L hL ↦ ?_⟩, hAgr⟩
        · obtain ⟨β, hβ, hxyβ⟩ := hmem_lim [x, y] (by simp [hx, hy])
          have hxβ := hxyβ x (by simp); have hyβ := hxyβ y (by simp)
          rw [hAgr β hβ.le x hxβ, hAgr β hβ.le y hyβ]
          exact (ih β hβ (hβ.le.trans hlam)).1.1 x hxβ y hyβ hxy
        · obtain ⟨β, hβ, hLβ⟩ := hmem_lim (x :: L) (by simpa [hx] using fun y hy ↦ (hL y hy).1)
          have hxβ := hLβ x List.mem_cons_self
          rw [hAgr β hβ.le x hxβ, show L.map (F lam) = L.map (F β) from
            List.map_congr_left fun y hy ↦ hAgr β hβ.le y (hLβ y (List.mem_cons_of_mem _ hy))]
          exact (ih β hβ (hβ.le.trans hlam)).1.2 x hxβ L
            fun y hy ↦ ⟨hLβ y (List.mem_cons_of_mem _ hy), (hL y hy).2⟩)
  have hS_univ : S ω₁ = Set.univ := by
    ext y; simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨β, hβ, rfl⟩ := henum_surj y; exact ⟨β, hβ, le_rfl⟩
  have hFull := hS_univ ▸ (hInv ω₁ le_rfl).1
  exact ⟨OrderEmbedding.ofMapLEIff (fun x ↦ degT (F ω₁ x)) fun x y ↦
    ⟨fun hle ↦ by
      by_contra hn
      exact hFull.2 x trivial [y] (by simpa using hn)
        (turingLe_trans hle (turingLe_listJoin (by simp))),
     fun hxy ↦ hFull.1 x trivial y trivial hxy⟩⟩

/-- **Sacks's Embedding Theorem** (Sacks 1961; `main.tex:1935–1937`): every locally countable
partial order of cardinality at most $\aleph_1$ order-embeds into `TotalTuringDegree`. -/
theorem sacks_embedding_locally_countable.{u} {P : Type u} [PartialOrder P]
    (hlc : IsLocallyCountable P) (hcard : Cardinal.mk P ≤ Cardinal.aleph.{u} 1) :
    Nonempty (P ↪o TotalTuringDegree) := by
  have hsmall : Small.{0} P := by
    have hle : Cardinal.mk P ≤
        Cardinal.mk (ULift.{u} (Cardinal.aleph.{0} 1).ord.ToType) := by
      simpa [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.lift_aleph] using hcard
    obtain ⟨f⟩ := (Cardinal.le_def P (ULift.{u} (Cardinal.aleph.{0} 1).ord.ToType)).mp hle
    exact small_of_injective (f := fun x ↦ (f x).down) fun x y h ↦ f.injective (ULift.ext h)
  let : PartialOrder (Shrink.{0} P) :=
    PartialOrder.lift (equivShrink P).symm (equivShrink P).symm.injective
  have hlc' : IsLocallyCountable (Shrink.{0} P) := fun x ↦
    (hlc ((equivShrink P).symm x)).preimage (equivShrink P).symm.injective
  have hcard' : Cardinal.mk (Shrink.{0} P) ≤ Cardinal.aleph.{0} 1 := by
    rw [← Cardinal.lift_le.{u}, Cardinal.lift_aleph, Ordinal.lift_one]
    simpa using hcard
  obtain ⟨π⟩ := sacks_embedding_locally_countable_zero hlc' hcard'
  exact ⟨(OrderEmbedding.ofMapLEIff (equivShrink P) fun _ _ ↦ by
    change (equivShrink P).symm (equivShrink P _) ≤ (equivShrink P).symm (equivShrink P _) ↔ _
    simp).trans π⟩

/-! ### counterexample (under standard Lean axioms) for order-preserving functions (Theorem 6.10) -/

/-- **Theorem 6.10** (`main.tex:1939–1958`, counterexample (under standard Lean axioms) for
  order-preserving functions):
there exists a Turing-invariant, order-preserving function $f \colon 2^\omega \to 2^\omega$ that
is neither constant on any cofinal set nor above the identity on any cofinal set, whose range is
disjoint from a Turing cone, and which is therefore not measure-preserving. -/
theorem exists_turingInvariant_orderPreserving_zfc_counterexample :
    ∃ f : (ℕ → Bool) → (ℕ → Bool),
      IsTuringInvariant f ∧ IsOrderPreserving f ∧
      (∀ a : ℕ → Bool, ¬ IsCofinal {x | turingEquiv (f x) a}) ∧
      ¬ IsCofinal {x | turingLe x (f x)} ∧
      (∃ c : ℕ → Bool, ∀ x : ℕ → Bool, ¬ turingLe c (f x)) ∧
      ¬ IsMeasurePreserving f := by
  classical
  let P := (Cardinal.aleph 1).ord.ToType ⊕ Unit
  have hlc : IsLocallyCountable P := fun x ↦ by
    cases x with
    | inr u =>
      exact (Set.countable_singleton (.inr u)).mono fun y hy ↦ by
        cases y with
        | inl _ => exact absurd hy Sum.not_inl_le_inr
        | inr v => simp [Subsingleton.elim v u]
    | inl α =>
      have hlt : {β : (Cardinal.aleph 1).ord.ToType | β < α}.Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Set.coe_ofPred, (Ordinal.card_typein α).symm]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp (Ordinal.typein_lt_self α))
      exact ((hlt.insert α).image Sum.inl).mono fun y hy ↦ by
        cases y with
        | inr _ => exact absurd hy Sum.not_inr_le_inl
        | inl β => exact ⟨β, (eq_or_lt_of_le (Sum.inl_le_inl_iff.mp hy)).elim Or.inl Or.inr, rfl⟩
  have hcard : Cardinal.mk P ≤ Cardinal.aleph 1 := by
    simp [P, Cardinal.mk_sum, Cardinal.mk_toType, Cardinal.add_one_eq (Cardinal.aleph0_le_aleph 1)]
  obtain ⟨π⟩ := sacks_embedding_locally_countable hlc hcard
  have hex : ∀ x : ℕ → Bool,
      ({α : (Cardinal.aleph 1).ord.ToType | ¬ π (.inl α) ≤ degT x}).Nonempty := fun x ↦ by
    by_contra hall
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hall
    simp only [Set.mem_ofPred_eq, not_not] at hall
    have hginj : Function.Injective (fun α ↦ (⟨π (.inl α), hall α⟩ :
        {d : TotalTuringDegree // d ≤ degT x})) :=
      fun α β h ↦ Sum.inl.inj (π.injective (congrArg Subtype.val h))
    exact Cardinal.aleph0_lt_aleph_one.not_ge <| calc
      Cardinal.aleph 1 = Cardinal.mk (Cardinal.aleph 1).ord.ToType := by simp [Cardinal.mk_toType]
      _ ≤ Cardinal.mk {d : TotalTuringDegree // d ≤ degT x} := Cardinal.mk_le_of_injective hginj
      _ ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr (countable_totalTuringDegree_preds (degT x))
  let αOf (x : ℕ → Bool) := WellFounded.min wellFounded_lt {α | ¬ π (.inl α) ≤ degT x} (hex x)
  have hα_notle : ∀ x : ℕ → Bool, ¬ π (.inl (αOf x)) ≤ degT x :=
    fun x ↦ WellFounded.min_mem wellFounded_lt _ (hex x)
  let rep : TotalTuringDegree → ℕ → Bool := fun d ↦ (degT_surjective d).choose
  have hrep : ∀ d : TotalTuringDegree, degT (rep d) = d := fun d ↦ (degT_surjective d).choose_spec
  let f : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ rep (π (.inl (αOf x)))
  have hop : IsOrderPreserving f := fun x y hxy ↦ by
    have hα : αOf x ≤ αOf y := by
      by_contra hlt; exact hα_notle y (le_trans (by
        by_contra hnot; exact WellFounded.not_lt_min wellFounded_lt _ hnot (lt_of_not_ge hlt)) hxy)
    rw [turingLe_def, hrep, hrep]; exact π.monotone (Sum.inl_le_inl_iff.mpr hα)
  have hc : ∀ x : ℕ → Bool, ¬ turingLe (rep (π (.inr ()))) (f x) := fun x hle ↦ by
    rw [turingLe_def, hrep, hrep, π.le_iff_le] at hle; exact Sum.not_inr_le_inl hle
  exact ⟨f, hop.isTuringInvariant, hop, fun a hcof ↦ let ⟨x, hfxa, _⟩ := hcof a
      hα_notle x (by rwa [← hrep (π (.inl (αOf x))), show degT (f x) = degT a from hfxa]),
    fun hcof ↦ let ⟨x, hx, hcx⟩ := hcof (rep (π (.inr ()))); hc x (turingLe_trans hcx hx),
    ⟨rep (π (.inr ())), hc⟩,
    fun hmp ↦ let ⟨b, hb⟩ := hmp (rep (π (.inr ()))); hc b (hb b (turingLe_refl b))⟩

end Papers.arxiv_2305_19646
