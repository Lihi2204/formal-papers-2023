module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02748.Defs
public import Mathlib.Computability.MyhillNerode

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Simulations of BFAs and AFAs by MNFAs, NFAs, and DFAs

Formalization of Section 3 (`main.tex:225-410`) of Galina Jirásková, *Operations on Boolean and
Alternating Finite Automata* (`arXiv:2309.02748`), except the Proposition 8 tightness witness
which lives in `RevMaxWitness.lean`:

* Proposition 2 (`prop:bfa-to-mnfa`, `main.tex:228-249`): `n`-state BFA → `2^n`-state MNFA whose
  reverse is a DFA.
* Corollary 3 (`co:bfa-to-dfa`, `main.tex:254-259`): `n`-state BFA → `2^n`-state DFA for `L^R`.
* Corollary 4 (`co:afa-to-dfa`, `main.tex:265-271`): `n`-state AFA → `2^n`-state DFA for `L^R`
  with `2^(n-1)` final states.
* Proposition 5 (`main.tex:274-294`): `2^n`-state MNFA whose reverse is a DFA → `n`-state BFA.
* Corollary 6 (`co:dfa-to-bfa`, `main.tex:296-301`): `2^n`-state DFA → `n`-state BFA for `L^R`.
* Corollary 7 (`co:dfa-to-afa`, `main.tex:303-309`): `2^n`-state DFA with `2^(n-1)` final states
  → `n`-state AFA for `L^R`.
* Proposition 8 upper bound (`main.tex:314-329`): `n`-state BFA → `2^(2^n)`-state DFA.
* Theorem 9 (`main.tex:342-374`): `n`-state BFA → `(2^n + 1)`-state NFA, tight for `n ≥ 2` via
  a binary `n`-state AFA (Figure `fig:mnfaA`), together with the `n = 1` boundary theorem showing
  every `1`-state BFA is accepted by a `≤ 2`-state NFA (`< 2^1 + 1 = 3`).
-/

public section

namespace Papers.arxiv_2309_02748

universe u v

/-! ### Propositions 2 & 5 and Corollaries 3, 4, 6, 7 -/

namespace BFA

variable {α : Type u} {σ : Type v}

/-- The `2^n`-state reverse DFA associated with a BFA `M` (`main.tex:238-259`):
states are Boolean assignments `σ → Bool`, starting at `M.finalVec`, stepping via `M.revStep`,
and accepting `{ u | M.start u = true }`. -/
noncomputable def toRevDFA (M : BFA α σ) : DFA α (σ → Bool) where
  step := M.revStep
  start := M.finalVec
  accept := { u | M.start u = true }

/-- `M.toRevDFA` accepts `M.accepts.reverse` (`main.tex:248-258`). -/
theorem toRevDFA_accepts (M : BFA α σ) :
    M.toRevDFA.accepts = M.accepts.reverse := by
  ext w
  rw [Language.mem_reverse, mem_accepts, eval_eq_evalBool, evalBool_apply_eq_foldl_revStep,
    DFA.mem_accepts]
  have hrev : w.reverse.reverse = w := List.reverse_reverse w
  rw [hrev]
  rfl

/-- The `2^n`-state MNFA `A'` constructed in Proposition 2 (`main.tex:241-248`), defined as the
reverse of `M.toRevDFA.toNFA`. -/
noncomputable def toMNFA (M : BFA α σ) : NFA α (σ → Bool) :=
  M.toRevDFA.toNFA.reverse

/-- `M.toMNFA` accepts the same language as `M` (`main.tex:248`). -/
theorem toMNFA_accepts (M : BFA α σ) :
    M.toMNFA.accepts = M.accepts := by
  ext w
  rw [toMNFA, NFA.mem_accepts_reverse, DFA.toNFA_correct, toRevDFA_accepts,
    Language.mem_reverse, List.reverse_reverse]

/-- The reverse of `M.toMNFA` is the DFA `M.toRevDFA` (`main.tex:251-252`). -/
theorem toMNFA_reverseIsDFA (M : BFA α σ) : ReverseIsDFA M.toMNFA :=
  (reverseIsDFA_iff _).mpr ⟨M.toRevDFA, NFA.reverse_reverse _⟩

/-- For an AFA `M`, the initial set `{ u | M.start u = true }` of `M.toMNFA` (equivalently the
accepting set of `M.toRevDFA`) has cardinality `2^(n-1)` (`main.tex:261-263`). -/
theorem toRevDFA_accept_card [Fintype σ] (M : BFA α σ) (hAFA : M.IsAFA) :
    Nat.card M.toRevDFA.accept = 2 ^ (Fintype.card σ - 1) := by
  classical
  rcases (isAFA_iff M).mp hAFA with ⟨q₀, hq₀⟩
  have hacc : M.toRevDFA.accept = { u : σ → Bool | u q₀ = true } := by
    ext u
    change M.start u = true ↔ u q₀ = true
    rw [hq₀]
  let e : (M.toRevDFA.accept : Set (σ → Bool)) ≃ ({ q : σ // q ≠ q₀ } → Bool) :=
    { toFun := fun u q ↦ u.1 q.1
      invFun := fun f ↦ ⟨fun q ↦ if h : q = q₀ then true else f ⟨q, h⟩, by
        rw [hacc]; simp⟩
      left_inv := fun u ↦ by
        ext q
        by_cases h : q = q₀
        · subst h
          have hu : u.1 q = true := by simpa [hacc] using u.2
          simp [hu]
        · simp [h]
      right_inv := fun f ↦ by
        ext q; simp [q.2] }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end BFA

/-- **Proposition 2** (`prop:bfa-to-mnfa`, `main.tex:228-249`): if `L` is accepted by an
`n`-state BFA, then `L` is accepted by a `2^n`-state MNFA whose reverse is a DFA. -/
theorem prop_bfa_to_mnfa {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (N : NFA α σ),
      Fintype.card σ = 2 ^ n ∧ ReverseIsDFA N ∧ N.accepts = L := by
  classical
  rcases hasBFA_iff.mp h with ⟨σ, _, _, M, rfl, rfl⟩
  refine ⟨σ → Bool, inferInstance, inferInstance, M.toMNFA, ?_, M.toMNFA_reverseIsDFA,
    M.toMNFA_accepts⟩
  rw [Fintype.card_fun, Fintype.card_bool]

/-- **Corollary 3** (`co:bfa-to-dfa`, `main.tex:254-259`): if `L` is accepted by an `n`-state BFA,
then `L^R` is accepted by a `2^n`-state DFA. -/
theorem co_bfa_to_dfa {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasDFA L.reverse (2 ^ n) := by
  classical
  rcases hasBFA_iff.mp h with ⟨σ, _, _, M, rfl, rfl⟩
  refine hasDFA_iff.mpr ⟨σ → Bool, inferInstance, inferInstance, M.toRevDFA, ?_,
    M.toRevDFA_accepts⟩
  rw [Fintype.card_fun, Fintype.card_bool]

/-- **Corollary 4** (`co:afa-to-dfa`, `main.tex:265-271`): if `L` is accepted by an `n`-state AFA,
then `L^R` is accepted by a `2^n`-state DFA of which `2^(n-1)` are final. -/
theorem co_afa_to_dfa {α : Type u} {L : Language α} {n : ℕ} (h : HasAFA L n) :
    HasDFAWithFinal L.reverse (2 ^ n) (2 ^ (n - 1)) := by
  classical
  rcases hasAFA_iff.mp h with ⟨σ, _, _, M, hAFA, rfl, rfl⟩
  refine hasDFAWithFinal_iff.mpr ⟨σ → Bool, inferInstance, inferInstance, M.toRevDFA, ?_,
    M.toRevDFA_accept_card hAFA, M.toRevDFA_accepts⟩
  rw [Fintype.card_fun, Fintype.card_bool]

/-- Construct an `n`-state BFA accepting `D.accepts.reverse` from a DFA `D` whose state set is
identified with `σ → Bool` via `e` (`main.tex:280-294`). -/
noncomputable def revDFAToBFA {α : Type u} {σ τ : Type*} (e : τ ≃ (σ → Bool))
    (D : DFA α τ) : BFA α σ where
  step q a u := e (D.step (e.symm u) a) q
  start u := by
    classical
    exact decide (e.symm u ∈ D.accept)
  accept := { q | e D.start q = true }

theorem revDFAToBFA_finalVec {α : Type u} {σ τ : Type*} (e : τ ≃ (σ → Bool))
    (D : DFA α τ) : (revDFAToBFA e D).finalVec = e D.start := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [BFA.finalVec_eq_true]
  rfl

theorem revDFAToBFA_foldl_revStep {α : Type u} {σ τ : Type*} (e : τ ≃ (σ → Bool))
    (D : DFA α τ) (w : List α) (s : τ) :
    List.foldl (revDFAToBFA e D).revStep (e s) w = e (D.evalFrom s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons, DFA.evalFrom_cons]
    have hstep : (revDFAToBFA e D).revStep (e s) a = e (D.step s a) := by
      funext q
      rw [BFA.revStep_apply]
      change e (D.step (e.symm (e s)) a) q = e (D.step s a) q
      rw [Equiv.symm_apply_apply]
    rw [hstep]
    exact ih (D.step s a)

theorem revDFAToBFA_accepts {α : Type u} {σ τ : Type*} (e : τ ≃ (σ → Bool))
    (D : DFA α τ) : (revDFAToBFA e D).accepts = D.accepts.reverse := by
  ext w
  rw [BFA.mem_accepts, BFA.eval_eq_evalBool, BFA.evalBool_apply_eq_foldl_revStep,
    revDFAToBFA_finalVec, revDFAToBFA_foldl_revStep, Language.mem_reverse, DFA.mem_accepts,
    DFA.eval]
  classical
  change decide (e.symm (e (D.evalFrom D.start w.reverse)) ∈ D.accept) = true ↔ _
  rw [Equiv.symm_apply_apply, decide_eq_true_eq]

/-- **Proposition 5** (`main.tex:274-294`): if `L` is accepted by a `2^n`-state MNFA (`1 ≤ n`)
whose reverse is a DFA, then `L` is accepted by an `n`-state BFA. -/
theorem prop_mnfa_to_bfa {α : Type u} {τ : Type v} [Fintype τ] {n : ℕ} (hn : 1 ≤ n)
    (N : NFA α τ) (hcard : Fintype.card τ = 2 ^ n) (hrev : ReverseIsDFA N) :
    HasBFA N.accepts n := by
  rcases (reverseIsDFA_iff N).mp hrev with ⟨D, hD⟩
  have hcard' : Fintype.card τ = Fintype.card (Fin n → Bool) := by
    rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard'
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine hasBFA_iff.mpr ⟨Fin n, inferInstance, inferInstance, revDFAToBFA e D, Fintype.card_fin n,
    ?_⟩
  rw [revDFAToBFA_accepts]
  ext w
  rw [Language.mem_reverse, ← DFA.toNFA_correct, ← hD, NFA.mem_accepts_reverse,
    List.reverse_reverse]

/-- **Corollary 6** (`co:dfa-to-bfa`, `main.tex:296-301`): if `L` is accepted by a `2^n`-state
DFA (`1 ≤ n`), then `L^R` is accepted by an `n`-state BFA. -/
theorem co_dfa_to_bfa {α : Type u} {L : Language α} {n : ℕ} (hn : 1 ≤ n)
    (h : HasDFA L (2 ^ n)) : HasBFA L.reverse n := by
  rcases hasDFA_iff.mp h with ⟨τ, _, _, D, hcard, rfl⟩
  have hrev : ReverseIsDFA D.toNFA.reverse :=
    (reverseIsDFA_iff _).mpr ⟨D, NFA.reverse_reverse _⟩
  have hbfa := prop_mnfa_to_bfa hn D.toNFA.reverse hcard hrev
  have hacc : D.toNFA.reverse.accepts = D.accepts.reverse := by
    ext w
    rw [NFA.mem_accepts_reverse, DFA.toNFA_correct, Language.mem_reverse]
  rwa [hacc] at hbfa

/-- **Corollary 7** (`co:dfa-to-afa`, `main.tex:303-309`): if `L` is accepted by a `2^n`-state
DFA (`1 ≤ n`) having `2^(n-1)` final states, then `L^R` is accepted by an `n`-state AFA. -/
theorem co_dfa_to_afa {α : Type u} {L : Language α} {n : ℕ} (hn : 1 ≤ n)
    (h : HasDFAWithFinal L (2 ^ n) (2 ^ (n - 1))) : HasAFA L.reverse n := by
  classical
  rcases hasDFAWithFinal_iff.mp h with ⟨τ, _, _, D, hcard, hfin, rfl⟩
  have hpos : 0 < n := by omega
  let q₀ : Fin n := ⟨0, hpos⟩
  let A : Set (Fin n → Bool) := { u | u q₀ = true }
  have hA_card : Fintype.card A = 2 ^ (n - 1) := by
    let eA : (A : Set (Fin n → Bool)) ≃ ({ q : Fin n // q ≠ q₀ } → Bool) :=
      { toFun := fun u q ↦ u.1 q.1
        invFun := fun f ↦ ⟨fun q ↦ if h : q = q₀ then true else f ⟨q, h⟩, by simp [A]⟩
        left_inv := fun u ↦ by
          ext q
          by_cases h : q = q₀
          · subst h
            have hu : u.1 q₀ = true := u.2
            simp [hu]
          · simp [h]
        right_inv := fun f ↦ by
          ext q; simp [q.2] }
    rw [Fintype.card_congr eA, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hDfin : Fintype.card D.accept = 2 ^ (n - 1) := by
    rwa [← Nat.card_eq_fintype_card]
  have hDcomp : Fintype.card { s : τ // ¬ s ∈ D.accept } =
      Fintype.card { u : Fin n → Bool // ¬ u ∈ A } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard, hDfin, hA_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨e₁⟩ := Fintype.card_eq.mp (hDfin.trans hA_card.symm)
  obtain ⟨e₂⟩ := Fintype.card_eq.mp hDcomp
  let e : τ ≃ (Fin n → Bool) :=
    (Equiv.sumCompl (· ∈ D.accept)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ A)))
  have he_mem : ∀ s : τ, e s ∈ A ↔ s ∈ D.accept := by
    intro s
    by_cases hs : s ∈ D.accept
    · have h1 : e s = (e₁ ⟨s, hs⟩).1 := by
        simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hs,
          Equiv.sumCongr_apply, Sum.map_inl]
        rfl
      rw [h1]
      exact ⟨fun _ ↦ hs, fun _ ↦ (e₁ ⟨s, hs⟩).2⟩
    · have h2 : e s = (e₂ ⟨s, hs⟩).1 := by
        simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hs,
          Equiv.sumCongr_apply, Sum.map_inr]
        rfl
      rw [h2]
      exact ⟨fun hA' ↦ absurd hA' (e₂ ⟨s, hs⟩).2, fun h' ↦ absurd h' hs⟩
  have : Nonempty (Fin n) := ⟨q₀⟩
  refine hasAFA_iff.mpr ⟨Fin n, inferInstance, inferInstance, revDFAToBFA e D, ?_,
    Fintype.card_fin n, revDFAToBFA_accepts e D⟩
  refine (BFA.isAFA_iff _).mpr ⟨q₀, fun u ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  change decide (e.symm u ∈ D.accept) = true ↔ u q₀ = true
  rw [decide_eq_true_eq, ← he_mem, Equiv.apply_symm_apply]
  rfl

/-! ### Padding DFAs and Regularity Equivalence -/

/-- Padding a DFA `D` with unreachable states to achieve `m` total states and `f` final states,
whenever `|D.accept| ≤ f` and `|τ \ D.accept| ≤ m - f` (`f ≤ m`, `1 ≤ m`). -/
theorem hasDFAWithFinal_of_le {α : Type u} {τ : Type v} [Fintype τ] (D : DFA α τ)
    {m f : ℕ} (hm : 1 ≤ m) (hfm : f ≤ m) (hf : Nat.card D.accept ≤ f)
    (hnf : Fintype.card τ - Nat.card D.accept ≤ m - f) :
    HasDFAWithFinal D.accepts m f := by
  classical
  have hDfin : Fintype.card D.accept = Nat.card D.accept := (Nat.card_eq_fintype_card).symm
  have hle : Fintype.card τ ≤ m := by
    have h1 : Nat.card D.accept ≤ Fintype.card τ := by
      rw [← hDfin]
      exact Fintype.card_subtype_le _
    omega
  let pad := m - Fintype.card τ
  let padFin := f - Nat.card D.accept
  have hpadFin_le : padFin ≤ pad := by omega
  let D' : DFA α (τ ⊕ Fin pad) :=
    { step := fun s a ↦ match s with
        | Sum.inl q => Sum.inl (D.step q a)
        | Sum.inr j => Sum.inr j
      start := Sum.inl D.start
      accept := { s | match s with
        | Sum.inl q => q ∈ D.accept
        | Sum.inr j => j.val < padFin } }
  have heval : ∀ (q : τ) (w : List α), D'.evalFrom (Sum.inl q) w = Sum.inl (D.evalFrom q w) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
      exact ih (D.step q a)
  have hacc : D'.accepts = D.accepts := by
    ext w
    rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
    change D'.evalFrom (Sum.inl D.start) w ∈ D'.accept ↔ _
    rw [heval]
    rfl
  have hcard : Fintype.card (τ ⊕ Fin pad) = m := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hcardFin : Nat.card D'.accept = f := by
    rw [Nat.card_eq_fintype_card]
    let eAcc : D'.accept ≃ D.accept ⊕ { j : Fin pad // j.val < padFin } :=
      { toFun := fun s ↦ match s with
          | ⟨Sum.inl q, hq⟩ => Sum.inl ⟨q, hq⟩
          | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, hj⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨q, hq⟩ => ⟨Sum.inl q, hq⟩
          | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
        left_inv := fun ⟨s, hs⟩ ↦ by cases s <;> rfl
        right_inv := fun s ↦ by cases s <;> rfl }
    rw [Fintype.card_congr eAcc, Fintype.card_sum, hDfin]
    have hsub : Fintype.card { j : Fin pad // j.val < padFin } = padFin := by
      let eSub : { j : Fin pad // j.val < padFin } ≃ Fin padFin :=
        { toFun := fun j ↦ ⟨j.1.val, j.2⟩
          invFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hpadFin_le⟩, i.isLt⟩
          left_inv := fun j ↦ by ext; rfl
          right_inv := fun i ↦ by ext; rfl }
      rw [Fintype.card_congr eSub, Fintype.card_fin]
    rw [hsub]
    omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  let eFin : (τ ⊕ Fin pad) ≃ Fin m := (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin hcard))
  refine hasDFAWithFinal_iff.mpr
    ⟨Fin m, inferInstance, inferInstance, DFA.reindex eFin D', Fintype.card_fin m, ?_, ?_⟩
  · have hre : (DFA.reindex eFin D').accept = eFin '' D'.accept := by
      ext x
      simp only [DFA.reindex, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨eFin.symm x, hx, eFin.apply_symm_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, Equiv.symm_apply_apply]⟩
    rw [hre, Nat.card_image_of_injective eFin.injective, hcardFin]
  · rw [DFA.accepts_reindex, hacc]

/-- Every `n`-state BFA language is accepted by an `(n + 1)`-state AFA (`main.tex:588`). -/
theorem hasAFA_succ_of_hasBFA {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasAFA L (n + 1) := by
  classical
  rcases hasDFA_iff.mp (co_bfa_to_dfa h) with ⟨τ, _, _, D, hcard, hacc⟩
  have hle : Nat.card D.accept ≤ 2 ^ n := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hnf : Fintype.card τ - Nat.card D.accept ≤ 2 ^ (n + 1) - 2 ^ n := by
    rw [hcard, Nat.pow_succ]
    omega
  have hpad : HasDFAWithFinal D.accepts (2 ^ (n + 1)) (2 ^ ((n + 1) - 1)) := by
    simpa only [Nat.add_sub_cancel] using
      hasDFAWithFinal_of_le D (m := 2 ^ (n + 1)) (f := 2 ^ n)
        (Nat.one_le_pow _ _ (by omega)) (by rw [Nat.pow_succ]; omega) hle hnf
  rw [hacc] at hpad
  simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hpad

/-- Every `n`-state DFA language can be padded to a `k`-state DFA for any `n ≤ k`. -/
theorem hasDFA_of_le {α : Type u} {L : Language α} {n k : ℕ} (h : HasDFA L n) (hnk : n ≤ k) :
    HasDFA L k := by
  classical
  rcases hasDFA_iff.mp h with ⟨τ, _, _, D, hcard, rfl⟩
  have h1 : 1 ≤ k := le_trans (by rw [← hcard]; exact Fintype.card_pos) hnk
  have hfin : Nat.card D.accept ≤ Fintype.card τ := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hpad := hasDFAWithFinal_of_le D (m := k) (f := Nat.card D.accept) h1
    (le_trans hfin (hcard ▸ hnk)) le_rfl (by omega)
  rcases hasDFAWithFinal_iff.mp hpad with ⟨σ, _, _, D', hc, _, ha⟩
  exact hasDFA_iff.mpr ⟨σ, inferInstance, inferInstance, D', hc, ha⟩

/-- A language is regular iff it is accepted by some BFA. -/
theorem isRegular_iff_exists_hasBFA {α : Type u} {L : Language α} :
    L.IsRegular ↔ ∃ n, HasBFA L n := by
  constructor
  · intro hreg
    have hrev : L.reverse.IsRegular := hreg.reverse
    rw [Language.isRegular_iff.{u, 0}] at hrev
    rcases hrev with ⟨σ, _, D, hD⟩
    by_cases hne : Nonempty σ
    · let k := Nat.clog 2 (Fintype.card σ) + 1
      have hle : Fintype.card σ ≤ 2 ^ k := by
        have h1 : Fintype.card σ ≤ 2 ^ Nat.clog 2 (Fintype.card σ) :=
          Nat.le_pow_clog (by omega) _
        exact le_trans h1 (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      have hdfa : HasDFA L.reverse (2 ^ k) :=
        hasDFA_of_le (hasDFA_iff.mpr ⟨σ, inferInstance, hne, D, rfl, hD⟩) hle
      exact ⟨k, by simpa only [Language.reverse_reverse] using co_dfa_to_bfa (by omega) hdfa⟩
    · have hemp : L = 0 := by
        ext w
        simp only [Language.notMem_zero, iff_false]
        intro hw
        have : w.reverse ∈ D.accepts := by
          rw [hD, Language.mem_reverse, List.reverse_reverse]; exact hw
        exact hne ⟨D.start⟩
      subst hemp
      refine ⟨1, hasBFA_iff.mpr ⟨Unit, inferInstance, inferInstance,
        ⟨fun _ _ _ ↦ false, fun _ ↦ false, ∅⟩, Fintype.card_unit, ?_⟩⟩
      ext w
      simp only [BFA.mem_accepts, BFA.eval_eq_evalBool, BFA.evalBool_apply_eq_foldl_revStep,
        Bool.false_eq_true, Language.notMem_zero]
  · rintro ⟨n, hbfa⟩
    rcases hasDFA_iff.mp (co_bfa_to_dfa hbfa) with ⟨σ, _, _, D, _, hD⟩
    have hrev : L.reverse.IsRegular :=
      Language.isRegular_iff.mpr ⟨σ, inferInstance, D, hD⟩
    exact hrev.of_reverse

/-- A language is regular iff it is accepted by some AFA. -/
theorem isRegular_iff_exists_hasAFA {α : Type u} {L : Language α} :
    L.IsRegular ↔ ∃ n, HasAFA L n := by
  constructor
  · intro hreg
    rcases isRegular_iff_exists_hasBFA.mp hreg with ⟨n, hbfa⟩
    exact ⟨n + 1, hasAFA_succ_of_hasBFA hbfa⟩
  · rintro ⟨n, hafa⟩
    exact isRegular_iff_exists_hasBFA.mpr ⟨n, hafa.hasBFA⟩

/-! ### Myhill–Nerode and Fooling-Set Lower Bound Tools -/

/-- Myhill–Nerode state lower bound: if `w : ι → List α` have pairwise distinct left quotients
in `L`, then every DFA accepting `L` has at least `Fintype.card ι` states. -/
theorem dfa_card_ge_of_pairwise_leftQuotient {α : Type u} {ι σ : Type*} [Fintype ι] [Fintype σ]
    {L : Language α} (D : DFA α σ) (hD : D.accepts = L) (w : ι → List α)
    (hdist : Pairwise fun i j ↦ L.leftQuotient (w i) ≠ L.leftQuotient (w j)) :
    Fintype.card ι ≤ Fintype.card σ := by
  apply Fintype.card_le_of_injective (fun i ↦ D.eval (w i))
  intro i j hij
  dsimp only at hij
  by_contra hne
  apply hdist hne
  rw [← hD, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, hij]

/-- Myhill–Nerode final-state lower bound: if `w : ι → List α` all belong to `L` and have
pairwise distinct left quotients in `L`, then every DFA accepting `L` has at least
`Fintype.card ι` accepting states. -/
theorem dfa_accept_card_ge_of_pairwise_leftQuotient {α : Type u} {ι σ : Type*} [Fintype ι]
    [Finite σ] {L : Language α} (D : DFA α σ) (hD : D.accepts = L) (w : ι → List α)
    (hmem : ∀ i, w i ∈ L)
    (hdist : Pairwise fun i j ↦ L.leftQuotient (w i) ≠ L.leftQuotient (w j)) :
    Fintype.card ι ≤ Nat.card D.accept := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card]
  have heval_mem : ∀ i, D.eval (w i) ∈ D.accept := fun i ↦ by
    have hi : w i ∈ D.accepts := hD ▸ hmem i
    exact (DFA.mem_accepts (M := D)).mp hi
  apply Fintype.card_le_of_injective (fun i ↦ (⟨D.eval (w i), heval_mem i⟩ : D.accept))
  intro i j hij
  by_contra hne
  apply hdist hne
  have heq : D.eval (w i) = D.eval (w j) := congrArg Subtype.val hij
  rw [← hD, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, heq]

/-- BFA lower bound via Corollary 3: if `L^R` has strictly more than `2^(k-1)` pairwise distinct
left quotients, then every BFA accepting `L` has at least `k` states. -/
theorem bfa_card_ge_of_rev_leftQuotient {α : Type u} {ι σ : Type*} [Fintype ι] [Fintype σ]
    {L : Language α} {k : ℕ} (hk : 1 ≤ k) (M : BFA α σ) (hM : M.accepts = L)
    (w : ι → List α)
    (hdist : Pairwise fun i j ↦ L.reverse.leftQuotient (w i) ≠ L.reverse.leftQuotient (w j))
    (hgt : 2 ^ (k - 1) < Fintype.card ι) :
    k ≤ Fintype.card σ := by
  classical
  have hle := dfa_card_ge_of_pairwise_leftQuotient M.toRevDFA (by rw [M.toRevDFA_accepts, hM])
    w hdist
  rw [Fintype.card_fun, Fintype.card_bool] at hle
  by_contra hlt
  push Not at hlt
  have hle' : Fintype.card σ ≤ k - 1 := by omega
  have hpow : 2 ^ Fintype.card σ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hle'
  omega

/-- AFA lower bound via Corollary 4: if `L^R` has strictly more than `2^(k-1)` words in `L^R`
with pairwise distinct left quotients, then every AFA accepting `L` has at least `k + 1` states. -/
theorem afa_card_ge_of_rev_final_leftQuotient {α : Type u} {ι σ : Type*} [Fintype ι] [Fintype σ]
    {L : Language α} {k : ℕ} (hk : 1 ≤ k) (M : BFA α σ) (hAFA : M.IsAFA)
    (hM : M.accepts = L) (w : ι → List α) (hmem : ∀ i, w i ∈ L.reverse)
    (hdist : Pairwise fun i j ↦ L.reverse.leftQuotient (w i) ≠ L.reverse.leftQuotient (w j))
    (hgt : 2 ^ (k - 1) < Fintype.card ι) :
    k + 1 ≤ Fintype.card σ := by
  classical
  have hle := dfa_accept_card_ge_of_pairwise_leftQuotient M.toRevDFA
    (by rw [M.toRevDFA_accepts, hM]) w hmem hdist
  rw [M.toRevDFA_accept_card hAFA] at hle
  by_contra hlt
  push Not at hlt
  have hle' : Fintype.card σ - 1 ≤ k - 1 := by omega
  have hpow : 2 ^ (Fintype.card σ - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hle'
  omega

/-- Single-start NFA lower bound via fooling set + initial-state exclusion: if `(u i, v i)` is a
fooling set for `L` and each `u i` has a word `z i ∈ L` with `u i ++ z i ∉ L`, then every
single-start NFA accepting `L` has at least `Fintype.card ι + 1` states. -/
theorem nfa_card_ge_of_fooling_set_excl_start {α : Type u} {ι σ : Type*} [Fintype ι] [Fintype σ]
    {L : Language α} (N : NFA α σ) (hstart : NFAHasUniqueStart N) (hN : N.accepts = L)
    (u v z : ι → List α)
    (huv : ∀ i, u i ++ v i ∈ L)
    (hfool : ∀ i j, i ≠ j → u i ++ v j ∉ L)
    (hz : ∀ i, z i ∈ L)
    (huz : ∀ i, u i ++ z i ∉ L) :
    Fintype.card ι + 1 ≤ Fintype.card σ := by
  classical
  rcases (nfaHasUniqueStart_iff N).mp hstart with ⟨s₀, hs₀⟩
  have hpick : ∀ i : ι, ∃ q : σ, q ∈ N.evalFrom {s₀} (u i) ∧
      ∃ f ∈ N.accept, f ∈ N.evalFrom {q} (v i) := by
    intro i
    have hi : u i ++ v i ∈ N.accepts := hN ▸ huv i
    rw [NFA.mem_accepts, hs₀, NFA.evalFrom_append] at hi
    rcases hi with ⟨f, hf, hfev⟩
    rcases NFA.mem_evalFrom_iff_exists.mp hfev with ⟨q, hq, hqf⟩
    exact ⟨q, hq, f, hf, hqf⟩
  choose q hq_reach f hf_acc hf_from using hpick
  let emb : Option ι → σ := fun o ↦ match o with
    | none => s₀
    | some i => q i
  have hinj : Function.Injective emb := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        exfalso
        have hqeq : q j = s₀ := hxy.symm
        have hzj : z j ∈ N.accepts := hN ▸ hz j
        rw [NFA.mem_accepts, hs₀] at hzj
        rcases hzj with ⟨t, ht, htz⟩
        have hmem : u j ++ z j ∈ N.accepts := by
          rw [NFA.mem_accepts, hs₀, NFA.evalFrom_append]
          refine ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨q j, hq_reach j, ?_⟩⟩
          rw [hqeq]
          exact htz
        exact huz j (hN ▸ hmem)
    | some i =>
      cases y with
      | none =>
        exfalso
        have hqeq : q i = s₀ := hxy
        have hzi : z i ∈ N.accepts := hN ▸ hz i
        rw [NFA.mem_accepts, hs₀] at hzi
        rcases hzi with ⟨t, ht, htz⟩
        have hmem : u i ++ z i ∈ N.accepts := by
          rw [NFA.mem_accepts, hs₀, NFA.evalFrom_append]
          refine ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨q i, hq_reach i, ?_⟩⟩
          rw [hqeq]
          exact htz
        exact huz i (hN ▸ hmem)
      | some j =>
        congr 1
        by_contra hij
        have hqeq : q i = q j := hxy
        have hmem : u i ++ v j ∈ N.accepts := by
          rw [NFA.mem_accepts, hs₀, NFA.evalFrom_append]
          refine ⟨f j, hf_acc j, NFA.mem_evalFrom_iff_exists.mpr ⟨q i, hq_reach i, ?_⟩⟩
          rw [hqeq]
          exact hf_from j
        exact hfool i j hij (hN ▸ hmem)
  have hle := Fintype.card_le_of_injective emb hinj
  simpa only [Fintype.card_option] using hle

/-! ### Proposition 8 (Upper Bound, `main.tex:314-329`) -/

/-- **Proposition 8 (upper bound)** (`main.tex:314-329`): every `n`-state BFA language is
accepted by a DFA of `2^(2^n)` states. -/
theorem prop_bfa_to_dfa_upper {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasDFA L (2 ^ (2 ^ n)) := by
  classical
  rcases hasBFA_iff.mp h with ⟨σ, _, _, M, rfl, rfl⟩
  refine hasDFA_iff.mpr ⟨Set (σ → Bool), inferInstance, inferInstance, M.toMNFA.toDFA, ?_, ?_⟩
  · rw [Fintype.card_set, Fintype.card_fun, Fintype.card_bool]
  · rw [NFA.toDFA_correct, M.toMNFA_accepts]

/-! ### Theorem 9 (`main.tex:342-374`): BFA to NFA (`2^n + 1`) -/

/-- Convert any `k`-state MNFA `N` to a `(k + 1)`-state NFA with a unique initial state
(`main.tex:352-353`) by adjoining a fresh start state `none`. -/
noncomputable def mnfaToSingleStartNFA {α : Type u} {σ : Type v} (N : NFA α σ) :
    NFA α (Option σ) where
  step q a := match q with
    | none => Option.some '' N.stepSet N.start a
    | some s => Option.some '' N.step s a
  start := {none}
  accept := by
    classical
    exact Option.some '' N.accept ∪ (if [] ∈ N.accepts then {none} else ∅)

private theorem mnfaToSingleStartNFA_evalFrom_some {α : Type u} {σ : Type v} (N : NFA α σ)
    (S : Set σ) (w : List α) :
    (mnfaToSingleStartNFA N).evalFrom (Option.some '' S) w = Option.some '' N.evalFrom S w := by
  induction w generalizing S with
  | nil => simp only [NFA.evalFrom_nil]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    have hstep : (mnfaToSingleStartNFA N).stepSet (Option.some '' S) a =
        Option.some '' N.stepSet S a := by
      ext x
      simp only [NFA.mem_stepSet, Set.mem_image, mnfaToSingleStartNFA]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, t, ht, rfl⟩
        exact ⟨t, ⟨s, hs, ht⟩, rfl⟩
      · rintro ⟨t, ⟨s, hs, ht⟩, rfl⟩
        exact ⟨some s, ⟨s, hs, rfl⟩, t, ht, rfl⟩
    rw [hstep, ih]

theorem mnfaToSingleStartNFA_accepts {α : Type u} {σ : Type v} (N : NFA α σ) :
    (mnfaToSingleStartNFA N).accepts = N.accepts := by
  classical
  ext w
  cases w with
  | nil =>
    rw [NFA.mem_accepts]
    have hstart : (mnfaToSingleStartNFA N).start = {none} := rfl
    rw [hstart, NFA.evalFrom_nil]
    simp only [Set.mem_singleton_iff, exists_eq_right, mnfaToSingleStartNFA, Set.mem_union,
      Set.mem_image, reduceCtorEq, and_false, exists_false, false_or]
    split_ifs with h
    · simp [h]
    · simp [h]
  | cons a w =>
    rw [NFA.mem_accepts, NFA.mem_accepts]
    have hstart : (mnfaToSingleStartNFA N).start = {none} := rfl
    rw [hstart, NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep : (mnfaToSingleStartNFA N).step none a = Option.some '' N.stepSet N.start a := rfl
    rw [hstep, mnfaToSingleStartNFA_evalFrom_some, NFA.evalFrom_cons]
    simp only [mnfaToSingleStartNFA, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨x, hacc, t, ht, rfl⟩
      rcases hacc with ⟨t', ht', heq⟩ | hnone
      · exact ⟨t, Option.some_injective _ heq ▸ ht', ht⟩
      · split_ifs at hnone with h
        · simp at hnone
        · simp at hnone
    · rintro ⟨t, htacc, ht⟩
      exact ⟨some t, Or.inl ⟨t, htacc, rfl⟩, t, ht, rfl⟩

/-- **Theorem 9 (upper bound)** (`main.tex:342-353`): if `L` is accepted by an `n`-state BFA,
then `L` is accepted by an NFA (with unique initial state) of `2^n + 1` states. -/
theorem thm_bfa_to_nfa_upper {α : Type u} {L : Language α} {n : ℕ} (h : HasBFA L n) :
    HasNFA L (2 ^ n + 1) := by
  rcases prop_bfa_to_mnfa h with ⟨σ, _, _, N, hcard, _, rfl⟩
  refine hasNFA_iff.mpr ⟨Option σ, inferInstance, inferInstance, mnfaToSingleStartNFA N,
    (nfaHasUniqueStart_iff _).mpr ⟨none, rfl⟩, ?_, mnfaToSingleStartNFA_accepts N⟩
  rw [Fintype.card_option, hcard]

/-- The `2^n`-state witness MNFA `A` of Theorem 9 (`main.tex:355-365`, Figure `fig:mnfaA`) for
`n ≥ 2` over an alphabet with distinguished symbol `a`. -/
noncomputable def thm9WitnessMNFA {α : Type u} (a : α) (n : ℕ) :
    NFA α (Fin (2 ^ n)) where
  step q sym := by
    classical
    exact if sym = a then {⟨(q.val + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩}
      else if q.val = 0 then {⟨0, Nat.two_pow_pos n⟩}
      else if q.val = 2 ^ n - 1 then { q' : Fin (2 ^ n) | q'.val ≠ 0 }
      else ∅
  start := { q : Fin (2 ^ n) | q.val < 2 ^ (n - 1) }
  accept := {⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by omega)⟩}

private theorem thm9WitnessMNFA_reverse_is_dfa {α : Type u} (a : α) (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : DFA α (Fin (2 ^ n)),
      (thm9WitnessMNFA a n).reverse = D.toNFA ∧ Nat.card D.accept = 2 ^ (n - 1) := by
  classical
  have h2n : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  let D : DFA α (Fin (2 ^ n)) :=
    { step := fun q sym ↦
        if sym = a then ⟨(q.val + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        else if q.val = 0 then ⟨0, Nat.two_pow_pos n⟩
        else ⟨2 ^ n - 1, by omega⟩
      start := ⟨2 ^ n - 1, by omega⟩
      accept := { q : Fin (2 ^ n) | q.val < 2 ^ (n - 1) } }
  refine ⟨D, ?_, ?_⟩
  · cases hN : (thm9WitnessMNFA a n).reverse with
    | mk stepR startR accR =>
      cases hD : D.toNFA with
      | mk stepD startD accD =>
        have hstep : stepR = stepD := by
          funext q sym
          ext t
          have h1 : t ∈ stepR q sym ↔ t ∈ (thm9WitnessMNFA a n).reverse.step q sym := by
            rw [hN]
          have h2 : t ∈ stepD q sym ↔ t ∈ D.toNFA.step q sym := by rw [hD]
          rw [h1, h2]
          simp only [NFA.reverse_step, Set.mem_ofPred_eq, DFA.toNFA_step, Set.mem_singleton_iff,
            thm9WitnessMNFA, D]
          by_cases hsym : sym = a
          · simp only [hsym, ↓reduceIte, Set.mem_singleton_iff]
            constructor
            · intro h
              have hv : (t.val + 1) % 2 ^ n = q.val := congrArg Fin.val h.symm
              ext
              have ht := t.isLt
              change t.val = (q.val + (2 ^ n - 1)) % 2 ^ n
              rw [← hv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show t.val + 1 + (2 ^ n - 1) = t.val + 2 ^ n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt ht]
            · intro h
              have hv : t.val = (q.val + (2 ^ n - 1)) % 2 ^ n := congrArg Fin.val h
              ext
              have hq := q.isLt
              change q.val = (t.val + 1) % 2 ^ n
              rw [hv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show q.val + (2 ^ n - 1) + 1 = q.val + 2 ^ n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hq]
          · simp only [hsym, ↓reduceIte]
            have hlast_ne : 2 ^ n - 1 ≠ 0 := by omega
            by_cases hq0 : q.val = 0
            · simp only [hq0, ↓reduceIte]
              by_cases ht0 : t.val = 0
              · simp only [ht0, ↓reduceIte, Set.mem_singleton_iff]
                exact ⟨fun _ ↦ Fin.ext ht0, fun _ ↦ Fin.ext hq0⟩
              · by_cases htl : t.val = 2 ^ n - 1
                · simp only [htl, hlast_ne, ↓reduceIte, Set.mem_ofPred_eq, hq0]
                  exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) ht0⟩
                · simp only [ht0, htl, ↓reduceIte, Set.mem_empty_iff_false, false_iff]
                  intro h; exact ht0 (congrArg Fin.val h)
            · simp only [hq0, ↓reduceIte]
              by_cases ht0 : t.val = 0
              · simp only [ht0, ↓reduceIte, Set.mem_singleton_iff]
                constructor
                · intro h; exfalso; exact hq0 (congrArg Fin.val h)
                · intro h
                  exfalso
                  have hval : t.val = 2 ^ n - 1 := congrArg Fin.val h
                  omega
              · by_cases htl : t.val = 2 ^ n - 1
                · simp only [htl, hlast_ne, ↓reduceIte, Set.mem_ofPred_eq]
                  exact ⟨fun _ ↦ Fin.ext htl, fun _ ↦ hq0⟩
                · simp only [ht0, htl, ↓reduceIte, Set.mem_empty_iff_false, false_iff]
                  intro h; exact htl (congrArg Fin.val h)
        have hstart : startR = startD := by
          calc startR = (thm9WitnessMNFA a n).reverse.start := by rw [hN]
            _ = D.toNFA.start := rfl
            _ = startD := by rw [hD]
        have hacc : accR = accD := by
          calc accR = (thm9WitnessMNFA a n).reverse.accept := by rw [hN]
            _ = D.toNFA.accept := rfl
            _ = accD := by rw [hD]
        rw [hstep, hstart, hacc]
  · rw [Nat.card_eq_fintype_card]
    have hlt : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
    let e : D.accept ≃ Fin (2 ^ (n - 1)) :=
      { toFun := fun q ↦ ⟨q.1.val, q.2⟩
        invFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hlt⟩, i.isLt⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]

private theorem thm9WitnessMNFA_eval_a_rep {α : Type u} (a : α) (n : ℕ)
    (q : Fin (2 ^ n)) (k : ℕ) :
    (thm9WitnessMNFA a n).evalFrom {q} (List.replicate k a) =
      {⟨(q.val + k) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩} := by
  classical
  induction k generalizing q with
  | zero =>
    simp only [List.replicate_zero, NFA.evalFrom_nil, Nat.add_zero,
      Nat.mod_eq_of_lt q.isLt, Fin.eta]
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep : (thm9WitnessMNFA a n).step q a =
        {⟨(q.val + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩} := by
      simp [thm9WitnessMNFA]
    rw [hstep, ih]
    congr 1; ext
    change ((q.val + 1) % 2 ^ n + k) % 2 ^ n = (q.val + (k + 1)) % 2 ^ n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-- **Theorem 9 (tightness for `n ≥ 2`)** (`main.tex:342-374`): for every `n ≥ 2` and alphabet
`Σ` with `|Σ| ≥ 2`, there is a language `L` accepted by an `n`-state AFA such that every
single-start NFA accepting `L` has at least `2^n + 1` states. -/
theorem thm_bfa_to_nfa_tight {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : Language α, HasAFA L n ∧
      ∀ {σ : Type*} [Fintype σ] (N : NFA α σ),
        NFAHasUniqueStart N → N.accepts = L → 2 ^ n + 1 ≤ Fintype.card σ := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hba : b ≠ a := Ne.symm hab
  have h2n : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hhalf : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hhalf_lt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  let A := thm9WitnessMNFA a n
  have hAFA : HasAFA A.accepts n := by
    rcases thm9WitnessMNFA_reverse_is_dfa a n hn with ⟨D, hD, hfin⟩
    have : Nonempty (Fin (2 ^ n)) := Fin.pos_iff_nonempty.mp (by omega)
    have hDacc : D.accepts.reverse = A.accepts := by
      ext w
      rw [Language.mem_reverse, ← DFA.toNFA_correct, ← hD, NFA.mem_accepts_reverse,
        List.reverse_reverse]
    rw [← hDacc]
    exact co_dfa_to_afa (by omega)
      (hasDFAWithFinal_iff.mpr
        ⟨Fin (2 ^ n), inferInstance, inferInstance, D, Fintype.card_fin _, hfin, rfl⟩)
  refine ⟨A.accepts, hAFA, ?_⟩
  intro σ _ N hstart hN
  have hstep_b : A.stepSet A.start b = {⟨0, Nat.two_pow_pos n⟩} := by
    ext q
    simp only [NFA.mem_stepSet, A, thm9WitnessMNFA, hba, ↓reduceIte, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, hqt⟩
      have htl : t.val ≠ 2 ^ n - 1 := by omega
      by_cases ht0 : t.val = 0
      · simp only [ht0, ↓reduceIte, Set.mem_singleton_iff] at hqt; exact hqt
      · simp [ht0, htl] at hqt
    · rintro rfl
      exact ⟨⟨0, Nat.two_pow_pos n⟩, show (0 : ℕ) < 2 ^ (n - 1) by omega, by simp⟩
  have heval_ba : ∀ k : ℕ,
      A.evalFrom A.start (b :: List.replicate k a) =
        {⟨k % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩} := by
    intro k
    rw [NFA.evalFrom_cons, hstep_b, thm9WitnessMNFA_eval_a_rep]
    simp only [Nat.zero_add]
  have hmem_ba : ∀ k : ℕ,
      (b :: List.replicate k a) ∈ A.accepts ↔ k % 2 ^ n = 2 ^ n - 1 := by
    intro k
    rw [NFA.mem_accepts, heval_ba]
    simp only [A, thm9WitnessMNFA, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h ↦ congrArg Fin.val h.symm, fun h ↦ Fin.ext h.symm⟩
  let u : Fin (2 ^ n) → List α := fun i ↦ b :: List.replicate i.val a
  let v : Fin (2 ^ n) → List α := fun i ↦ List.replicate (2 ^ n - 1 - i.val) a
  let z : Fin (2 ^ n) → List α := fun i ↦
    if i.val = 0 then List.replicate (2 ^ n - 2) a else List.replicate (2 ^ n - 1) a
  have huv : ∀ i : Fin (2 ^ n), u i ++ v i ∈ A.accepts := by
    intro i
    change (b :: (List.replicate i.val a ++ List.replicate (2 ^ n - 1 - i.val) a)) ∈ A.accepts
    rw [← List.replicate_add, hmem_ba, show i.val + (2 ^ n - 1 - i.val) = 2 ^ n - 1 by
      have := i.isLt; omega, Nat.mod_eq_of_lt (by omega)]
  have hfool : ∀ i j : Fin (2 ^ n), i ≠ j → u i ++ v j ∉ A.accepts := by
    intro i j hij
    change (b :: (List.replicate i.val a ++ List.replicate (2 ^ n - 1 - j.val) a)) ∉ A.accepts
    rw [← List.replicate_add, hmem_ba]
    intro hmod
    apply hij; ext
    have hi := i.isLt; have hj := j.isLt
    by_cases hle : j.val ≤ i.val
    · by_cases heq : i.val = j.val
      · exact heq
      · have hsum : i.val + (2 ^ n - 1 - j.val) = (i.val - j.val - 1) + 2 ^ n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hz : ∀ i : Fin (2 ^ n), z i ∈ A.accepts := by
    intro i
    dsimp [z]
    rw [NFA.mem_accepts]
    split_ifs with h0
    · refine ⟨⟨2 ^ n - 1, by omega⟩, rfl, NFA.mem_evalFrom_iff_exists.mpr
        ⟨⟨1, by omega⟩, by change (1 : ℕ) < 2 ^ (n - 1); omega, ?_⟩⟩
      rw [thm9WitnessMNFA_eval_a_rep]
      simp only [Set.mem_singleton_iff]
      ext
      change 2 ^ n - 1 = (1 + (2 ^ n - 2)) % 2 ^ n
      rw [show 1 + (2 ^ n - 2) = 2 ^ n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨⟨2 ^ n - 1, by omega⟩, rfl, NFA.mem_evalFrom_iff_exists.mpr
        ⟨⟨0, Nat.two_pow_pos n⟩, by change (0 : ℕ) < 2 ^ (n - 1); omega, ?_⟩⟩
      rw [thm9WitnessMNFA_eval_a_rep]
      simp only [Set.mem_singleton_iff]
      ext
      change 2 ^ n - 1 = (0 + (2 ^ n - 1)) % 2 ^ n
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have huz : ∀ i : Fin (2 ^ n), u i ++ z i ∉ A.accepts := by
    intro i
    dsimp [u, z]
    split_ifs with h0
    · rw [← List.replicate_add, hmem_ba, h0, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [← List.replicate_add, hmem_ba]
      have hi := i.isLt
      have hsum : i.val + (2 ^ n - 1) = (i.val - 1) + 2 ^ n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hle := nfa_card_ge_of_fooling_set_excl_start N hstart hN u v z huv hfool hz huz
  simpa only [Fintype.card_fin] using hle

/-- **Formalization Note (Theorem 9, `n = 1` boundary)** (`main.tex:342-354`): for `n = 1` over
any alphabet `Σ`, every `1`-state BFA language is accepted by a single-start NFA of at most `2`
states (`< 2^1 + 1 = 3`). Thus tightness of `2^n + 1` requires `n ≥ 2` (as used in `main.tex:354`).
-/
theorem thm_bfa_to_nfa_one_state_bound {α : Type u} {L : Language α} (h : HasBFA L 1) :
    ∃ k ≤ 2, HasNFA L k := by
  classical
  rcases hasDFA_iff.mp (co_bfa_to_dfa h) with ⟨σ, _, _, D, hcard, hacc⟩
  have hcard2 : Fintype.card σ = 2 := by simpa using hcard
  have hfin_le : Fintype.card D.accept ≤ 2 := by
    rw [← hcard2]; exact Fintype.card_subtype_le _
  by_cases h0 : Fintype.card D.accept = 0
  · have hL : L = 0 := by
      ext w
      simp only [Language.notMem_zero, iff_false]
      intro hw
      have hw' : w.reverse ∈ D.accepts := by
        rw [hacc, Language.mem_reverse, List.reverse_reverse]; exact hw
      have hpos : 0 < Fintype.card D.accept := Fintype.card_pos_iff.mpr ⟨⟨D.eval w.reverse, hw'⟩⟩
      omega
    subst hL
    refine ⟨1, by omega, hasNFA_iff.mpr ⟨Unit, inferInstance, inferInstance,
      ⟨fun _ _ ↦ ∅, {()}, ∅⟩, (nfaHasUniqueStart_iff _).mpr ⟨(), rfl⟩, Fintype.card_unit, ?_⟩⟩
    ext w
    simp [NFA.mem_accepts]
  · by_cases h2 : Fintype.card D.accept = 2
    · have hall : ∀ s : σ, s ∈ D.accept := by
        intro s
        by_contra hs
        have hlt : Fintype.card D.accept < Fintype.card σ := Fintype.card_subtype_lt hs
        omega
      have hL : L = Set.univ := by
        ext w
        constructor
        · intro _; exact Set.mem_univ w
        · intro _
          have hw' : w.reverse ∈ D.accepts := hall (D.eval w.reverse)
          rw [hacc, Language.mem_reverse, List.reverse_reverse] at hw'
          exact hw'
      subst hL
      refine ⟨1, by omega, hasNFA_iff.mpr ⟨Unit, inferInstance, inferInstance,
        ⟨fun _ _ ↦ {()}, {()}, {()}⟩, (nfaHasUniqueStart_iff _).mpr ⟨(), rfl⟩,
        Fintype.card_unit, ?_⟩⟩
      ext w
      constructor
      · intro _; exact Set.mem_univ w
      · intro _
        rw [NFA.mem_accepts]
        refine ⟨(), rfl, ?_⟩
        have hreach : ∀ u : List α,
            () ∈ ({ step := fun _ _ ↦ {()}, start := {()}, accept := {()} } :
              NFA α Unit).evalFrom {()} u := by
          intro u
          induction u with
          | nil => simp
          | cons a u ih =>
            rw [NFA.evalFrom_cons]
            have hstep : ({ step := fun _ _ ↦ {()}, start := {()}, accept := {()} } :
                NFA α Unit).stepSet {()} a = {()} := by
              ext x; simp
            rw [hstep]
            exact ih
        exact hreach w
    · have h1 : Fintype.card D.accept = 1 := by omega
      obtain ⟨⟨q₀, hq₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp h1
      have hstart : D.toNFA.reverse.start = {q₀} := by
        ext s
        change s ∈ D.accept ↔ s = q₀
        exact ⟨fun hs ↦ congrArg Subtype.val (huniq ⟨s, hs⟩), fun hsq ↦ hsq ▸ hq₀⟩
      refine ⟨2, le_rfl, hasNFA_iff.mpr ⟨σ, inferInstance, inferInstance, D.toNFA.reverse,
        (nfaHasUniqueStart_iff _).mpr ⟨q₀, hstart⟩, hcard2, ?_⟩⟩
      ext w
      rw [NFA.mem_accepts_reverse, DFA.toNFA_correct, hacc, Language.mem_reverse,
        List.reverse_reverse]

end Papers.arxiv_2309_02748
