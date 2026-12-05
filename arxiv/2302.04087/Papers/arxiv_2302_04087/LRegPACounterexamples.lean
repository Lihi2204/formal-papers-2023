module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04087.LRegPA

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 4): Single-Initial-State Counterexamples to Literal Theorem 5.2

This module proves that both directions of **Theorem 5.2** (`thm:lregpa`, `main.tex:672-683`)
fail as literally stated for single-initial-state SPBAs (`ParikhAutomaton`) equipped only with
`HasUniqueLeafEntry` (property `(a)`) and `HasLeafOnlyNonzeroVec` (property `(b)`):
- `lregpa_literal_mpr_counterexample`: `(2) ⇒ (1)` fails when `q₀` lies in a leaf SCC without
  being its unique accepting state;
- `lregpa_literal_mp_counterexample`: `(1) ⇒ (2)` fails for
  `L = ({a^n b^n | n ≥ 1} ∪ {c})^ω ∪ {d}^ω ∈ 𝓛_{Reg, PA}^ω`.

It also exports the reusable pumping/periodicity criterion `not_isLRegPA_of_an_bn_tail` used in
`Separations.lean`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### Reusable `¬ IsLRegPA` pumping/periodicity helper -/

/-- Helper: DFA pumping on a prefix `List.replicate K a ++ u₂` when `Nat.card Q < K + 1`. -/
private theorem dfa_pump_replicate_prefix {Q α : Type*} [Finite Q]
    (flts : FLTS Q α) (q₀ : Q) (acc : Set Q) (a : α) {K : ℕ}
    (hcard : Nat.card Q < K + 1) {u₂ : List α}
    (hacc : flts.mtr q₀ (List.replicate K a ++ u₂) ∈ acc) :
    ∃ d ≥ 1, flts.mtr q₀ (List.replicate (K + d) a ++ u₂) ∈ acc := by
  have : Fintype Q := Fintype.ofFinite Q
  have hmtr_append : ∀ u v q, flts.mtr q (u ++ v) = flts.mtr (flts.mtr q u) v := by
    intro u; induction u with
    | nil => intros; rfl
    | cons x xs ih => intro v q; exact ih v (flts.tr q x)
  let f : Fin (K + 1) → Q := fun j ↦ flts.mtr q₀ (List.replicate j.val a)
  have hlt : Fintype.card Q < Fintype.card (Fin (K + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hcard
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨p, q, hpq, hfeq⟩
  have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
  wlog hlt_pq : p.val < q.val generalizing p q
  · exact this q p hpq.symm hfeq.symm hne.symm (by omega)
  let d := q.val - p.val
  have hmtr_eq : flts.mtr q₀ (List.replicate (K + d) a) = flts.mtr q₀ (List.replicate K a) := by
    have hsplit1 : List.replicate (K + d) a =
        List.replicate q.val a ++ List.replicate (K - p.val) a := by
      rw [← List.replicate_add]; congr 1; omega
    have hsplit2 : List.replicate K a =
        List.replicate p.val a ++ List.replicate (K - p.val) a := by
      rw [← List.replicate_add]; congr 1; omega
    dsimp only [f] at hfeq
    rw [hsplit1, hmtr_append, ← hfeq, ← hmtr_append, ← hsplit2]
  refine ⟨d, by omega, ?_⟩
  rw [hmtr_append, hmtr_eq, ← hmtr_append]
  exact hacc

/-- Helper: `List.replicate m a ++ω (List.replicate n a ++ List.replicate k b ++ω tail)` equals
`List.replicate (m + n) a ++ List.replicate k b ++ω tail`. -/
private theorem append_replicate_an_bn_tail {α : Type*} (a b : α) (m n k : ℕ)
    (tail : ωSequence α) :
    List.replicate m a ++ω (List.replicate n a ++ List.replicate k b ++ω tail) =
      List.replicate (m + n) a ++ List.replicate k b ++ω tail := by
  rw [← ωSequence_append_append, ← List.append_assoc, List.replicate_add]

/-- General pumping and periodicity criterion showing `L ∉ 𝓛_{Reg, PA}^ω`: if `L` contains
`a^n b^n ++ω tail` (`tail` free of `b`) for every `n ≥ 1`, contains no imbalanced
`a^m b^n ++ω tail` (`m ≠ n`, `n ≥ 1`), and contains no word over `{a, b} ∪ range tail` with
infinitely many occurrences of `b`, then `L ∉ 𝓛_{Reg, PA}^ω`. -/
theorem not_isLRegPA_of_an_bn_tail {α : Type*} [Inhabited α] (a b : α)
    (tail : ωSequence α) (L : ωLanguage α)
    (hmem : ∀ n ≥ 1, List.replicate n a ++ List.replicate n b ++ω tail ∈ L)
    (hne : ∀ m n, m ≠ n → 1 ≤ n → List.replicate m a ++ List.replicate n b ++ω tail ∉ L)
    (hnoinf : ∀ w ∈ L, (∀ j, w j = a ∨ w j = b ∨ ∃ i, tail i = w j) →
      ¬ (∃ᶠ j in atTop, w j = b)) :
    ¬ IsLRegPA L := by
  classical
  intro hL
  rw [isLRegPA_iff, isBuchiForm_iff] at hL
  rcases hL with ⟨N, U, V, hUV, hLeq⟩
  -- Pick a finite DFA for each `U i`
  have hdfa : ∀ i : Fin N, ∃ (Q : Type) (_ : Finite Q) (M : DA.FinAcc Q α),
      Acceptor.language M = U i := fun i ↦ Cslib.Language.IsRegular.iff_dfa.mp (hUV i).1
  let Q : Fin N → Type := fun i ↦ Classical.choose (hdfa i)
  have hQfin : ∀ i : Fin N, Finite (Q i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hdfa i))
  let M : ∀ i : Fin N, DA.FinAcc (Q i) α :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hdfa i)))
  have hMlang : ∀ i : Fin N, Acceptor.language (M i) = U i :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdfa i)))
  let K : ℕ := (∑ i : Fin N, Nat.card (Q i)) + 1
  have hKpos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  let w : ωSequence α := List.replicate K a ++ List.replicate K b ++ω tail
  have hw_mem : w ∈ ⨆ i : Fin N, U i * (V i)^ω := hLeq ▸ hmem K hKpos
  rw [ωLanguage.mem_iSup] at hw_mem
  rcases hw_mem with ⟨i, hi⟩
  rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hi
  rcases hi with ⟨u, hu, z, hz, hw_eq⟩
  dsimp only at hw_eq
  change z ∈ (V i)^ω at hz
  rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
  rcases hz with ⟨vs, rfl, hvs⟩
  have hpos_vs : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
  -- Helper values of `w j` for `j < K` and `K ≤ j < 2 * K`
  have hw_lt_K : ∀ j < K, w j = a := by
    intro j hj
    have h1 : j < (List.replicate K a ++ List.replicate K b).length := by simp; omega
    dsimp only [w]
    rw [ωSequence.get_append_left j _ tail h1, List.getElem_append_left (by simp; omega)]
    simp
  have hw_mid : ∀ j, K ≤ j → j < 2 * K → w j = b := by
    intro j hj1 hj2
    have h1 : j < (List.replicate K a ++ List.replicate K b).length := by simp; omega
    dsimp only [w]
    rw [ωSequence.get_append_left j _ tail h1, List.getElem_append_right (by simp; omega)]
    simp
  have hw_sym : ∀ j, w j = a ∨ w j = b ∨ ∃ r, tail r = w j := by
    intro j
    by_cases h1 : j < 2 * K
    · by_cases h2 : j < K
      · exact Or.inl (hw_lt_K j h2)
      · exact Or.inr (Or.inl (hw_mid j (by omega) h1))
    · right; right
      refine ⟨j - 2 * K, ?_⟩
      dsimp only [w]
      have hlen : (List.replicate K a ++ List.replicate K b).length = 2 * K := by simp; omega
      rw [ωSequence.get_append_right' (xl := List.replicate K a ++ List.replicate K b)
        (xs := tail) (by omega), hlen]
  by_cases hulen : u.length < 2 * K
  · -- Case 1: `u.length < 2 * K`
    let v₀ := vs 0
    have hv₀_pos : 0 < v₀.length := hpos_vs 0
    have hw_split : w = u ++ω (v₀ ++ω (vs.tail).flatten) := by
      rw [← hw_eq]; congr 1
      have hvs_eq : vs = v₀ ::ω vs.tail := (ωSequence.cons_head_tail vs).symm
      conv_lhs => rw [hvs_eq]
      exact (ωSequence.cons_flatten (by intro m; cases m <;> [exact hv₀_pos; exact hpos_vs _])).symm
    by_cases hb : b ∈ v₀
    · -- Subcase 1a: `b ∈ v₀` ⇒ `u ++ω v₀^ω ∈ L` has infinitely many `b`s
      let cseq : ωSequence (List α) := ωSequence.const v₀
      let w' : ωSequence α := u ++ω cseq.flatten
      have hw'_mem : w' ∈ L := by
        rw [hLeq, ωLanguage.mem_iSup]
        refine ⟨i, ?_⟩
        rw [ωLanguage.hmul_def, ωLanguage.mem_def]
        exact ⟨u, hu, cseq.flatten, ⟨cseq, rfl, fun _ ↦ hvs 0⟩, rfl⟩
      have hcum_c : ∀ m, cseq.cumLen m = m * v₀.length := by
        intro m; induction m with
        | zero => simp [ωSequence.cumLen_zero]
        | succ m ih => simp [ωSequence.cumLen_succ, ih, cseq]; ring
      have hw'_sym : ∀ j, w' j = a ∨ w' j = b ∨ ∃ r, tail r = w' j := by
        intro j
        by_cases hj : j < u.length
        · have h1 : w' j = u[j] := ωSequence.get_append_left j u cseq.flatten hj
          have h2 : w j = u[j] := by
            rw [← hw_eq]; exact ωSequence.get_append_left j u vs.flatten hj
          rw [h1, ← h2]; exact hw_sym j
        · have h1 : w' j = cseq.flatten (j - u.length) :=
            ωSequence.get_append_right' (xl := u) (xs := cseq.flatten) (by omega)
          have hpos_c : ∀ m, 0 < (cseq m).length := fun _ ↦ hv₀_pos
          have hmono_c : StrictMono cseq.cumLen :=
            strictMono_nat_of_lt_succ fun m ↦ by simp [ωSequence.cumLen_succ, hpos_c m]
          let m := Nat.segment (fun r ↦ cseq.cumLen r) (j - u.length)
          have hlo : cseq.cumLen m ≤ j - u.length := Nat.segment_lower_bound hmono_c rfl _
          have hhi : j - u.length < cseq.cumLen (m + 1) := Nat.segment_upper_bound hmono_c rfl _
          have hsub : j - u.length - cseq.cumLen m < (cseq m).length := by
            rw [ωSequence.cumLen_succ] at hhi; omega
          have h2 := ωSequence.flatten_get_add cseq hsub hpos_c
          rw [show cseq.cumLen m + (j - u.length - cseq.cumLen m) = j - u.length by omega] at h2
          rw [h1, h2]
          have hsub' : j - u.length - cseq.cumLen m < v₀.length := hsub
          have h3 : w (u.length + (j - u.length - cseq.cumLen m)) =
              v₀[j - u.length - cseq.cumLen m] := by
            rw [hw_split, ωSequence.get_append_right' (xl := u) (xs := v₀ ++ω (vs.tail).flatten)
              (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              ωSequence.get_append_left _ v₀ _ hsub']
          have hcm : (cseq m)[j - u.length - cseq.cumLen m]'hsub =
              v₀[j - u.length - cseq.cumLen m]'hsub' := rfl
          rw [hcm, ← h3]; exact hw_sym _
      have hw'_inf : ∃ᶠ j in atTop, w' j = b := by
        rw [Filter.frequently_atTop]
        rcases List.mem_iff_getElem.mp hb with ⟨p, hp, hbp⟩
        intro N₀
        refine ⟨u.length + (N₀ + 1) * v₀.length + p, by nlinarith, ?_⟩
        rw [ωSequence.get_append_right' (xl := u) (xs := cseq.flatten) (by omega)]
        have hpos_c : ∀ m, 0 < (cseq m).length := fun _ ↦ hv₀_pos
        have hget := ωSequence.flatten_get_add cseq (n := N₀ + 1) (k := p) hp hpos_c
        rw [hcum_c (N₀ + 1)] at hget
        have hidx : u.length + (N₀ + 1) * v₀.length + p - u.length =
            (N₀ + 1) * v₀.length + p := by omega
        rw [hidx, hget]
        exact hbp
      exact hnoinf w' hw'_mem hw'_sym hw'_inf
    · -- Subcase 1b: `b ∉ v₀` ⇒ `u` and `v₀` are both purely `a`s, so inserting an extra `v₀`
      -- shifts `a^K b^K tail` to `a^{v₀.length + K} b^K tail ∈ L`
      have hv₀_get : ∀ (j : ℕ) (hj : j < v₀.length), v₀[j] = w (u.length + j) := by
        intro j hj
        rw [hw_split, ωSequence.get_append_right' (xl := u) (xs := v₀ ++ω (vs.tail).flatten)
          (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ωSequence.get_append_left j v₀ _ hj]
      have hu_lt_K : u.length < K := by
        by_contra hge
        have h0 := hv₀_get 0 hv₀_pos
        rw [Nat.add_zero, hw_mid u.length (by omega) hulen] at h0
        exact hb (h0 ▸ List.getElem_mem hv₀_pos)
      have huv_le_K : u.length + v₀.length ≤ K := by
        by_contra hgt
        have hidx : K - u.length < v₀.length := by omega
        have h0 := hv₀_get (K - u.length) hidx
        rw [show u.length + (K - u.length) = K by omega, hw_mid K le_rfl (by omega)] at h0
        exact hb (h0 ▸ List.getElem_mem hidx)
      have hu_rep : u = List.replicate u.length a := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have h1 : w j = u[j] := by
          rw [← hw_eq]; exact ωSequence.get_append_left j u vs.flatten hj
        rw [← h1, hw_lt_K j (by omega), List.getElem_replicate]
      have hv₀_rep : v₀ = List.replicate v₀.length a := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        rw [hv₀_get j hj, hw_lt_K (u.length + j) (by omega), List.getElem_replicate]
      let vs' : ωSequence (List α) := v₀ ::ω vs
      have hpos_vs' : ∀ m, 0 < (vs' m).length := by
        intro m; cases m with
        | zero => exact hv₀_pos
        | succ m => exact hpos_vs m
      have hw''_mem : u ++ω vs'.flatten ∈ L := by
        rw [hLeq, ωLanguage.mem_iSup]
        refine ⟨i, ?_⟩
        rw [ωLanguage.hmul_def, ωLanguage.mem_def]
        refine ⟨u, hu, vs'.flatten, ⟨vs', rfl, fun m ↦ ?_⟩, rfl⟩
        cases m with
        | zero => exact hvs 0
        | succ m => exact hvs m
      have hw''_eq : u ++ω vs'.flatten =
          List.replicate (v₀.length + K) a ++ List.replicate K b ++ω tail := by
        rw [← ωSequence.cons_flatten hpos_vs']
        change u ++ω (v₀ ++ω vs.flatten) = _
        rw [← ωSequence_append_append]
        have hcomm : u ++ v₀ = v₀ ++ u := by
          rw [hu_rep, hv₀_rep, ← List.replicate_add, ← List.replicate_add, Nat.add_comm]
        rw [hcomm, ωSequence_append_append, hw_eq]
        conv_lhs => rw [hv₀_rep]
        exact append_replicate_an_bn_tail a b v₀.length K K tail
      rw [hw''_eq] at hw''_mem
      exact hne (v₀.length + K) K (by omega) hKpos hw''_mem
  · -- Case 2: `2 * K ≤ u.length` ⇒ pump `a^K` inside `u` using the DFA `M i`
    have hu_split : u = List.replicate K a ++ u.drop K := by
      refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
      by_cases hlt : j < K
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have h1 : w j = u[j] := by
          rw [← hw_eq]; exact ωSequence.get_append_left j u vs.flatten hj
        rw [← h1, hw_lt_K j hlt]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp; omega
    have hcard_lt : Nat.card (Q i) < K + 1 := by
      have hle : Nat.card (Q i) ≤ ∑ j : Fin N, Nat.card (Q j) :=
        Finset.single_le_sum (f := fun j : Fin N ↦ Nat.card (Q j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [K]; omega
    have hacc_u : (M i).toFLTS.mtr (M i).start (List.replicate K a ++ u.drop K) ∈ (M i).accept := by
      rw [← hu_split]
      have : u ∈ Acceptor.language (M i) := by rw [hMlang i]; exact hu
      exact this
    rcases dfa_pump_replicate_prefix (M i).toFLTS (M i).start (M i).accept a hcard_lt hacc_u with
      ⟨d, hd, hacc_u'⟩
    let u' := List.replicate (K + d) a ++ u.drop K
    have hu'_mem : u' ∈ U i := by rw [← hMlang i]; exact hacc_u'
    have hu'_eq : u' = List.replicate d a ++ u := by
      dsimp only [u']
      conv_rhs => rw [hu_split]
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm K d]
    have hw'_mem : u' ++ω vs.flatten ∈ L := by
      rw [hLeq, ωLanguage.mem_iSup]
      refine ⟨i, ?_⟩
      rw [ωLanguage.hmul_def, ωLanguage.mem_def]
      exact ⟨u', hu'_mem, vs.flatten, ⟨vs, rfl, hvs⟩, rfl⟩
    rw [hu'_eq, ωSequence_append_append, hw_eq, append_replicate_an_bn_tail] at hw'_mem
    exact hne (d + K) K (by omega) hKpos hw'_mem

/-! ### Counterexample to literal `(2) ⇒ (1)` of Theorem 5.2 -/

/-- **Counterexample to literal `(2) ⇒ (1)` of Theorem 5.2** (`thm:lregpa`, `main.tex:672-683`):
there exists a 3-state single-initial-state SPBA `A` over `Fin 4` satisfying `HasUniqueLeafEntry`
and `HasLeafOnlyNonzeroVec` with nonempty `A.spbaLanguage` such that `¬ IsLRegPA A.spbaLanguage`.
(Its single SCC is a leaf containing `init = 0 ∉ accept = {2}`.) -/
theorem lregpa_literal_mpr_counterexample :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q (Fin 4) d),
      A.HasUniqueLeafEntry ∧ A.HasLeafOnlyNonzeroVec ∧
        (∃ w, w ∈ A.spbaLanguage) ∧ ¬ IsLRegPA A.spbaLanguage := by
  let e₀ : Fin 2 → ℕ := ![1, 0]
  let e₁ : Fin 2 → ℕ := ![0, 1]
  let e₁₁ : Fin 2 → ℕ := ![1, 1]
  let t₀ : LabeledTransition (Fin 3) (Fin 4) 2 := ⟨0, 0, e₀, 0⟩
  let t₁ : LabeledTransition (Fin 3) (Fin 4) 2 := ⟨0, 1, e₁, 1⟩
  let t₂ : LabeledTransition (Fin 3) (Fin 4) 2 := ⟨1, 1, e₁, 1⟩
  let t₃ : LabeledTransition (Fin 3) (Fin 4) 2 := ⟨1, 2, 0, 2⟩
  let t₄ : LabeledTransition (Fin 3) (Fin 4) 2 := ⟨2, 2, e₁₁, 2⟩
  let t₅ : LabeledTransition (Fin 3) (Fin 4) 2 := ⟨2, 3, 0, 0⟩
  let Δ : Set (LabeledTransition (Fin 3) (Fin 4) 2) := {t₀, t₁, t₂, t₃, t₄, t₅}
  let A : ParikhAutomaton (Fin 3) (Fin 4) 2 := {
    init := 0
    transitions := Δ
    finite_transitions :=
      (((((Set.finite_singleton t₅).insert t₄).insert t₃).insert t₂).insert t₁).insert t₀
    accept := {2}
    target := { v : Fin 2 → ℕ | 1 ≤ v 0 ∧ v 0 = v 1 }
    semilinear_target := isSemilinearSet_diag_pos_nat
  }
  -- `A.underlyingDigraph` is a single SCC (`0 → 1 → 2 → 0`)
  have hadj01 : A.underlyingDigraph.Adj 0 1 :=
    (ParikhAutomaton.underlyingDigraph_adj A 0 1).mpr ⟨1, e₁, Or.inr (Or.inl rfl)⟩
  have hadj12 : A.underlyingDigraph.Adj 1 2 :=
    (ParikhAutomaton.underlyingDigraph_adj A 1 2).mpr ⟨2, 0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hadj20 : A.underlyingDigraph.Adj 2 0 :=
    (ParikhAutomaton.underlyingDigraph_adj A 2 0).mpr
      ⟨3, 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hreach_all : ∀ p q : Fin 3, DigraphReaches A.underlyingDigraph p q := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact digraphReaches_refl _ _
    · exact digraphReaches_single hadj01
    · exact digraphReaches_trans (digraphReaches_single hadj01) (digraphReaches_single hadj12)
    · exact digraphReaches_trans (digraphReaches_single hadj12) (digraphReaches_single hadj20)
    · exact digraphReaches_refl _ _
    · exact digraphReaches_single hadj12
    · exact digraphReaches_single hadj20
    · exact digraphReaches_trans (digraphReaches_single hadj20) (digraphReaches_single hadj01)
    · exact digraphReaches_refl _ _
  have hscc_eq : ∀ p q : Fin 3,
      digraphToSCC A.underlyingDigraph p = digraphToSCC A.underlyingDigraph q := fun p q ↦
    digraphToSCC_eq_iff.mpr ((digraphSameSCC_iff _ _ _).mpr ⟨hreach_all p q, hreach_all q p⟩)
  have hall_leaf : ∀ p : Fin 3,
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph p) := by
    intro p
    rw [digraphIsLeafSCC_mk_iff]
    intro _ w _ _
    exact (digraphSameSCC_iff _ _ _).mpr ⟨hreach_all p w, hreach_all w p⟩
  have huniq : A.HasUniqueLeafEntry := by
    rw [ParikhAutomaton.hasUniqueLeafEntry_iff, ParikhAutomaton.hasLeafAccepting_iff]
    refine ⟨⟨fun f _ ↦ hall_leaf f, fun f₁ hf₁ f₂ hf₂ _ ↦ ?_⟩, fun p _ _ q _ _ hne ↦
      (hne (hscc_eq p q)).elim⟩
    have h1 : f₁ = 2 := hf₁
    have h2 : f₂ = 2 := hf₂
    exact h1.trans h2.symm
  have hLV : A.HasLeafOnlyNonzeroVec := by
    rw [ParikhAutomaton.hasLeafOnlyNonzeroVec_iff]
    exact fun t _ _ ↦ ⟨hall_leaf t.src, hscc_eq t.src t.dst⟩
  -- For every `n ≥ 1`, `a^n b^n c^ω ∈ A.spbaLanguage`
  have hmem_anbn : ∀ n ≥ 1,
      List.replicate n (0 : Fin 4) ++ List.replicate n 1 ++ω ωSequence.const 2 ∈
        A.spbaLanguage := by
    intro n hn
    rw [ParikhAutomaton.mem_spbaLanguage_iff]
    simp_rw [ParikhAutomaton.spbaAccepts_iff]
    let pre : List (LabeledTransition (Fin 3) (Fin 4) 2) :=
      List.replicate n t₀ ++ [t₁] ++ List.replicate (n - 1) t₂ ++ [t₃]
    let r : ωSequence (LabeledTransition (Fin 3) (Fin 4) 2) := pre ++ω ωSequence.const t₄
    have hpre_len : pre.length = 2 * n + 1 := by simp [pre]; omega
    have hpre_run : FinRunFrom Δ 0 2
        (List.replicate n 0 ++ List.replicate n 1 ++ [2]) pre := by
      have ha_all : ∀ m, FinRunFrom Δ 0 0 (List.replicate m 0) (List.replicate m t₀) := by
        intro m; induction m with
        | zero => exact FinRunFrom.nil 0
        | succ m ih => exact FinRunFrom.cons (Or.inl rfl) ih
      have hb_all : ∀ m, FinRunFrom Δ 1 1 (List.replicate m 1) (List.replicate m t₂) := by
        intro m; induction m with
        | zero => exact FinRunFrom.nil 1
        | succ m ih => exact FinRunFrom.cons (Or.inr (Or.inr (Or.inl rfl))) ih
      have hb' : FinRunFrom Δ 0 1 (List.replicate n 1) (t₁ :: List.replicate (n - 1) t₂) := by
        rw [show List.replicate n (1 : Fin 4) = 1 :: List.replicate (n - 1) 1 by
          rw [← List.replicate_succ, Nat.sub_add_cancel hn]]
        exact FinRunFrom.cons (Or.inr (Or.inl rfl)) (hb_all (n - 1))
      have hc : FinRunFrom Δ 1 2 [2] [t₃] :=
        FinRunFrom.cons (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (FinRunFrom.nil 2)
      have h1 := ((ha_all n).append hb').append hc
      simpa [pre, List.append_assoc] using h1
    have hloop : OmegaRun Δ 2 (ωSequence.const 2) (ωSequence.const t₄) :=
      ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    have hw_eq : (List.replicate n (0 : Fin 4) ++ List.replicate n 1 ++ [2]) ++ω ωSequence.const 2 =
        List.replicate n 0 ++ List.replicate n 1 ++ω ωSequence.const 2 := by
      rw [ωSequence_append_append]
      congr 1
      ext j; cases j <;> simp [ωSequence.const]
    have hrun : OmegaRun Δ 0
        (List.replicate n 0 ++ List.replicate n 1 ++ω ωSequence.const 2) r := by
      rw [← hw_eq]
      exact hpre_run.prepend_omegaRun hloop
    let k : ℕ → ℕ := fun m ↦ match m with
      | 0 => 0
      | m + 1 => (2 * n + 1) + m
    have hkmono : StrictMono k :=
      strictMono_nat_of_lt_succ fun m ↦ by cases m <;> simp [k]
    refine ⟨r, hrun, k, rfl, hkmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
    · change runState r i = 2 ↔ _
      by_cases hlt : i < 2 * n + 1
      · have hget : r i = pre[i]'(by omega) := ωSequence.get_append_left i pre _ (by omega)
        rw [runState_apply, hget]
        have hnot2 : (pre[i]'(by omega)).src ≠ 2 := by
          have hmem_pre : pre[i]'(by omega) ∈ pre := List.getElem_mem _
          simp only [pre, List.mem_append, List.mem_replicate, List.mem_singleton] at hmem_pre
          rcases hmem_pre with (((⟨_, h⟩ | h) | ⟨_, h⟩) | h) <;> rw [h] <;> decide
        constructor
        · intro h; exact (hnot2 h).elim
        · rintro ⟨m, hm⟩; simp [k] at hm; omega
      · have hget : r i = t₄ :=
          ωSequence.get_append_right' (xl := pre) (xs := ωSequence.const t₄) (by omega)
        rw [runState_apply, hget]
        exact ⟨fun _ ↦ ⟨i - (2 * n + 1), by simp [k]; omega⟩, fun _ ↦ rfl⟩
    · cases m with
      | zero =>
        simp only [k, Nat.add_zero]
        have hext : r.extract 0 (2 * n + 1) = pre := by
          rw [← hpre_len, extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil,
            List.append_nil]
        rw [hext]
        have hrep : ∀ (t : LabeledTransition (Fin 3) (Fin 4) 2) (l : ℕ) (c : Fin 2),
            parikhImage (List.replicate l t) c = l * t.vec c := by
          intro t l c; induction l with
          | zero => simp
          | succ l ih =>
            rw [List.replicate_succ, parikhImage_cons, Pi.add_apply, ih]; ring
        change 1 ≤ parikhImage pre 0 ∧ parikhImage pre 0 = parikhImage pre 1
        simp only [pre, parikhImage_append, parikhImage_singleton, Pi.add_apply, hrep,
          t₀, t₁, t₂, t₃, e₀, e₁]
        simp; omega
      | succ m =>
        simp only [k]
        have hext : r.extract (2 * n + 1 + m) (2 * n + 1 + (m + 1)) = [t₄] := by
          rw [← Nat.add_assoc, extract_succ_right le_rfl, extract_eq_nil, List.nil_append]
          have hget : r (2 * n + 1 + m) = t₄ :=
            ωSequence.get_append_right' (xl := pre) (xs := ωSequence.const t₄) (by omega)
          rw [hget]
        rw [hext, parikhImage_singleton]
        change 1 ≤ t₄.vec 0 ∧ t₄.vec 0 = t₄.vec 1
        simp [t₄, e₁₁]
  -- Every `3`-free word in `A.spbaLanguage` has the form `a^n b^n c^ω` (`n ≥ 1`)
  have hchar_no3 : ∀ w ∈ A.spbaLanguage, (∀ j, w j ≠ 3) →
      ∃ n ≥ 1, w = List.replicate n 0 ++ List.replicate n 1 ++ω ωSequence.const 2 := by
    intro w hw hno3
    rw [ParikhAutomaton.mem_spbaLanguage_iff] at hw
    simp_rw [ParikhAutomaton.spbaAccepts_iff] at hw
    rcases hw with ⟨r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
    have hk1pos : 0 < k 1 := by have := hkmono (Nat.succ_pos 0); rw [hk0] at this; exact this
    have hst_k1 : runState r (k 1) = 2 := (hkacc (k 1) hk1pos).mpr ⟨0, rfl⟩
    -- After `k 1`, since `w j ≠ 3`, every transition is `t₄`, so `w j = 2`
    have hpost_l : ∀ l, runState r (k 1 + l) = 2 ∧ w (k 1 + l) = 2 := by
      have hfrom2 : ∀ pos, runState r pos = 2 → r pos = t₄ := by
        intro pos hsrc
        have hsrc' : (r pos).src = 2 := hsrc
        rcases hrun.mem pos with h | h | h | h | h | h
        · rw [h] at hsrc'; cases hsrc'
        · rw [h] at hsrc'; cases hsrc'
        · rw [h] at hsrc'; cases hsrc'
        · rw [h] at hsrc'; cases hsrc'
        · exact h
        · exfalso; apply hno3 pos; rw [← hrun.sym pos, h]
      intro l; induction l with
      | zero =>
        rw [Nat.add_zero]
        refine ⟨hst_k1, by rw [← hrun.sym (k 1), hfrom2 (k 1) hst_k1]⟩
      | succ l ih =>
        have hst : runState r (k 1 + (l + 1)) = 2 := by
          rw [← Nat.add_assoc, runState_apply, ← hrun.chain (k 1 + l), hfrom2 _ ih.1]
        exact ⟨hst, by rw [← hrun.sym _, hfrom2 _ hst]⟩
    -- Before `k 1`, state `2` is never visited (except at `k 1` itself)
    have hpre_fin : FinRunFrom Δ 0 2 (w.extract 0 (k 1)) (r.extract 0 (k 1)) := by
      have := hrun.extract_finRunFrom (Nat.zero_le (k 1))
      rwa [hrun.runState_zero, hst_k1] at this
    have hpre_no2 : ∀ (j : ℕ) (hj : j < (r.extract 0 (k 1)).length),
        (r.extract 0 (k 1))[j].src ≠ 2 := by
      intro j hj h2
      have hj' : j < k 1 := by simpa [length_extract] using hj
      rw [get_extract hj', Nat.zero_add] at h2
      cases j with
      | zero => rw [hrun.init] at h2; cases h2
      | succ j =>
        rcases (hkacc (j + 1) (Nat.succ_pos j)).mp h2 with ⟨m, hm⟩
        have hge : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
        omega
    -- Analyze `FinRunFrom Δ` from `1` to `2` without visiting `2` in `src`
    have hfrom1 : ∀ {u : List (Fin 4)} {trs : List (LabeledTransition (Fin 3) (Fin 4) 2)},
        FinRunFrom Δ 1 2 u trs → (∀ t ∈ trs, t.src ≠ 2) →
        ∃ m, u = List.replicate m 1 ++ [2] ∧ parikhImage trs 0 = 0 ∧ parikhImage trs 1 = m := by
      intro u trs h
      generalize hp : (1 : Fin 3) = p at h
      generalize hq : (2 : Fin 3) = q at h
      induction h with
      | nil _ => rw [← hp] at hq; cases hq
      | @cons p' q' r' x v w₁ ts₁ hmem hrest ih =>
        subst hp; subst hq
        intro hno2
        simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
          t₀, t₁, t₂, t₃, t₄, t₅, LabeledTransition.mk.injEq] at hmem
        rcases hmem with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, rfl⟩ |
          ⟨_, rfl, rfl, rfl⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
        · cases h
        · cases h
        · rcases ih rfl rfl (fun t ht ↦ hno2 t (List.mem_cons_of_mem _ ht)) with
            ⟨m, rfl, hpi0, hpi1⟩
          refine ⟨m + 1, by simp [List.replicate_succ], ?_, ?_⟩
          · simp [parikhImage_cons, e₁, hpi0]
          · simp [parikhImage_cons, e₁, hpi1]; omega
        · cases hrest with
          | nil _ => exact ⟨0, rfl, by simp, by simp⟩
          | cons _ _ => exact (hno2 _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl).elim
        · cases h
        · cases h
    have hfrom0 : ∀ {u : List (Fin 4)} {trs : List (LabeledTransition (Fin 3) (Fin 4) 2)},
        FinRunFrom Δ 0 2 u trs → (∀ t ∈ trs, t.src ≠ 2) →
        ∃ n m, u = List.replicate n 0 ++ List.replicate m 1 ++ [2] ∧
          parikhImage trs 0 = n ∧ parikhImage trs 1 = m := by
      intro u trs h
      generalize hp : (0 : Fin 3) = p at h
      generalize hq : (2 : Fin 3) = q at h
      induction h with
      | nil _ => rw [← hp] at hq; cases hq
      | @cons p' q' r' x v w₁ ts₁ hmem hrest ih =>
        subst hp; subst hq
        intro hno2
        simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
          t₀, t₁, t₂, t₃, t₄, t₅, LabeledTransition.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ |
          ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
        · rcases ih rfl rfl (fun t ht ↦ hno2 t (List.mem_cons_of_mem _ ht)) with
            ⟨n, m, rfl, hpi0, hpi1⟩
          refine ⟨n + 1, m, by simp [List.replicate_succ], ?_, ?_⟩
          · simp [parikhImage_cons, e₀, hpi0]; omega
          · simp [parikhImage_cons, e₀, hpi1]
        · rcases hfrom1 hrest (fun t ht ↦ hno2 t (List.mem_cons_of_mem _ ht)) with
            ⟨m, rfl, hpi0, hpi1⟩
          refine ⟨0, m + 1, by simp [List.replicate_succ], ?_, ?_⟩
          · simp [parikhImage_cons, e₁, hpi0]
          · simp [parikhImage_cons, e₁, hpi1]; omega
        · cases h
        · cases h
        · cases h
        · cases h
    rcases hfrom0 hpre_fin (fun t ht ↦ by
        rcases List.mem_iff_getElem.mp ht with ⟨j, hj, rfl⟩; exact hpre_no2 j hj) with
      ⟨n, m, hu_eq, hpi0, hpi1⟩
    have hkpi0 := hkpi 0
    rw [hk0] at hkpi0
    rcases hkpi0 with ⟨h1_le, h01⟩
    rw [hpi0] at h1_le h01
    rw [hpi1] at h01
    subst h01
    refine ⟨n, h1_le, ?_⟩
    rw [← ωSequence.append_extract_drop (n := k 1) (xs := w), hu_eq, ωSequence_append_append]
    congr 1
    apply ωSequence.ext; intro j
    cases j with
    | zero => simp [ωSequence.const]
    | succ j =>
      rw [ωSequence.get_append_right' (xl := [2]) (xs := w.drop (k 1)) (by simp)]
      simp only [List.length_singleton, Nat.add_sub_cancel]
      rw [ωSequence.get_drop]
      exact (hpost_l j).2
  refine ⟨Fin 3, inferInstance, 2, A, huniq, hLV, ⟨_, hmem_anbn 1 le_rfl⟩, ?_⟩
  refine not_isLRegPA_of_an_bn_tail 0 1 (ωSequence.const 2) A.spbaLanguage
    hmem_anbn (fun m n hmn hn hmem' ↦ ?_) (fun w hw hsyms hinf ↦ ?_)
  · have hno3 : ∀ j, (List.replicate m (0 : Fin 4) ++ List.replicate n 1 ++ω ωSequence.const 2) j ≠
        3 := by
      intro j
      by_cases h1 : j < m + n
      · rw [ωSequence.get_append_left j _ _ (by simp; omega)]
        by_cases h2 : j < m
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp
      · rw [ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate n 1)
          (xs := ωSequence.const 2) (by simp; omega)]
        simp [ωSequence.const]
    rcases hchar_no3 _ hmem' hno3 with ⟨k, hk, heq⟩
    have hget : ∀ j, (List.replicate m (0 : Fin 4) ++ List.replicate n 1 ++ω ωSequence.const 2) j =
        (List.replicate k 0 ++ List.replicate k 1 ++ω ωSequence.const 2) j :=
      fun j ↦ congrArg (fun s : ωSequence (Fin 4) ↦ s j) heq
    have hmk : m = k := by
      by_contra hne_mk
      rcases lt_or_gt_of_ne hne_mk with hlt | hgt
      · have h1 := hget m
        rw [ωSequence.get_append_left m _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_replicate,
          ωSequence.get_append_left m _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1
        exact absurd h1 (by simp)
      · have h1 := hget k
        rw [ωSequence.get_append_left k _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate,
          ωSequence.get_append_left k _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_replicate] at h1
        exact absurd h1 (by simp)
    subst hmk
    rcases lt_or_gt_of_ne hmn.symm with hlt | hgt
    · have h1 := hget (m + n)
      rw [ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate n 1)
          (xs := ωSequence.const 2) (by simp),
        ωSequence.get_append_left (m + n) _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate] at h1
      simp [ωSequence.const] at h1
    · have h1 := hget (m + m)
      rw [ωSequence.get_append_left (m + m) _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate,
        ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate m 1)
          (xs := ωSequence.const 2) (by simp)] at h1
      simp [ωSequence.const] at h1
  · have hno3 : ∀ j, w j ≠ 3 := by
      intro j
      rcases hsyms j with h0 | h1 | ⟨_, h2⟩
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [← h2]; simp [ωSequence.const]
    rcases hchar_no3 w hw hno3 with ⟨n, _, rfl⟩
    rw [Filter.frequently_atTop] at hinf
    rcases hinf (2 * n) with ⟨j, hj, hjb⟩
    rw [ωSequence.get_append_right' (xl := List.replicate n 0 ++ List.replicate n 1)
      (xs := ωSequence.const 2) (by simp; omega)] at hjb
    simp [ωSequence.const] at hjb

/-! ### Counterexample to literal `(1) ⇒ (2)` of Theorem 5.2 -/

/-- **Counterexample to literal `(1) ⇒ (2)` of Theorem 5.2** (`thm:lregpa`, `main.tex:672-683`):
`L = ({a^n b^n | n ≥ 1} ∪ {c})^ω ∪ {d}^ω` over `Fin 4` belongs to `𝓛_{Reg, PA}^ω` and is nonempty,
but no single-initial-state SPBA `A` satisfying `HasUniqueLeafEntry` and `HasLeafOnlyNonzeroVec`
recognizes `L`. -/
theorem lregpa_literal_mp_counterexample :
    ∃ L : ωLanguage (Fin 4),
      IsLRegPA L ∧ (∃ w, w ∈ L) ∧
        ¬ ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q (Fin 4) d),
          A.HasUniqueLeafEntry ∧ A.HasLeafOnlyNonzeroVec ∧ A.spbaLanguage = L := by
  classical
  let L_anbn : Language (Fin 4) :=
    { w | ∃ n, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1 }
  let V₀ : Language (Fin 4) := L_anbn + {[2]}
  let V₁ : Language (Fin 4) := {[3]}
  let L : ωLanguage (Fin 4) := V₀^ω ⊔ V₁^ω
  have hV₀_pa : IsParikhRecognizable V₀ :=
    isParikhRecognizable_union (isParikhRecognizable_an_bn (0 : Fin 4) 1 1)
      (isParikhRecognizable_singleton_letter 2)
  have hV₁_pa : IsParikhRecognizable V₁ := isParikhRecognizable_singleton_letter 3
  have hL_regpa : IsLRegPA L := by
    rw [isLRegPA_iff, isBuchiForm_iff]
    refine ⟨2, fun _ ↦ 1, ![V₀, V₁], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨Language.IsRegular.one, hV₀_pa⟩
      · exact ⟨Language.IsRegular.one, hV₁_pa⟩
    · apply ωLanguage.mem_ext
      intro w
      rw [ωLanguage.mem_iSup]
      change (w ∈ V₀^ω ∨ w ∈ V₁^ω) ↔ ∃ i : Fin 2, w ∈ (1 : Language (Fin 4)) * (![V₀, V₁] i)^ω
      simp only [ωLanguage.one_hmul]
      constructor
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
  have hconst2_mem : ωSequence.const (2 : Fin 4) ∈ L :=
    Or.inl (const_mem_omegaPow (Or.inr rfl))
  have hconst3_mem : ωSequence.const (3 : Fin 4) ∈ L :=
    Or.inr (const_mem_omegaPow rfl)
  -- Structural facts on `V₀^ω` and `V₁^ω`
  have hV₁_all3 : ∀ w ∈ V₁^ω, ∀ j, w j = 3 := by
    intro w hw j
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hw
    rcases hw with ⟨vs, rfl, hvs⟩
    have hvs_eq : ∀ m, vs m = [3] := fun m ↦ (hvs m).1
    have hpos : ∀ m, 0 < (vs m).length := fun m ↦ by rw [hvs_eq m]; exact Nat.one_pos
    have hcum : ∀ m, vs.cumLen m = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [ωSequence.cumLen_succ, ih, hvs_eq m]
    have hget := ωSequence.flatten_get_add vs (n := j) (k := 0) (hpos j) hpos
    rw [hcum j, Nat.add_zero] at hget
    rw [hget]
    simp [hvs_eq j]
  have hV₀_head : ∀ w ∈ V₀^ω,
      (w 0 = 2 ∧ w.drop 1 ∈ V₀^ω) ∨
      (∃ n ≥ 1, w.extract 0 (2 * n) = List.replicate n 0 ++ List.replicate n 1 ∧
        w.drop (2 * n) ∈ V₀^ω) := by
    intro w hw
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hw
    rcases hw with ⟨vs, rfl, hvs⟩
    have hpos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
    have hsplit : vs.flatten = vs 0 ++ω (vs.tail).flatten := by
      have hvs_eq : vs = vs 0 ::ω vs.tail := (ωSequence.cons_head_tail vs).symm
      conv_lhs => rw [hvs_eq]
      exact (ωSequence.cons_flatten (by intro m; cases m <;> [exact hpos 0; exact hpos _])).symm
    have htail_mem : (vs.tail).flatten ∈ V₀^ω := ⟨vs.tail, rfl, fun m ↦ hvs (m + 1)⟩
    rcases (hvs 0).1 with ⟨n, hn, hv0⟩ | hv0
    · right
      refine ⟨n, hn, ?_, ?_⟩
      · have hlen : (vs 0).length = 2 * n := by rw [hv0]; simp; omega
        rw [hsplit, ← hlen, extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil,
          List.append_nil, hv0]
      · have hlen : (vs 0).length = 2 * n := by rw [hv0]; simp; omega
        have hdrop : (vs 0 ++ω (vs.tail).flatten).drop (2 * n) = (vs.tail).flatten := by
          rw [← hlen]; exact ωSequence.drop_append_ωSequence _ _
        rw [hsplit, hdrop]
        exact htail_mem
    · left
      have h0 : vs.flatten 0 = 2 := by
        rw [hsplit, hv0]; exact ωSequence.get_append_left 0 [2] _ Nat.one_pos
      have hdrop : vs.flatten.drop 1 = (vs.tail).flatten := by
        rw [hsplit, hv0]; exact ωSequence.drop_append_ωSequence [2] _
      exact ⟨h0, hdrop ▸ htail_mem⟩
  have hget_anbn : ∀ {w : ωSequence (Fin 4)} {n j : ℕ},
      w.extract 0 (2 * n) = List.replicate n 0 ++ List.replicate n 1 → j < 2 * n →
      w j = if j < n then 0 else 1 := by
    intro w n j hext hj
    have h1 : (w.extract 0 (2 * n))[j]'(by rw [length_extract]; omega) =
        (List.replicate n (0 : Fin 4) ++ List.replicate n 1)[j]'(by simp; omega) := by
      simp [hext]
    rw [get_extract hj, Nat.zero_add] at h1
    split_ifs with hjn
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1; exact h1
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at h1; exact h1
  have hV₀_not_1 : ∀ w ∈ V₀^ω, w 0 ≠ 1 := by
    intro w hw h1
    rcases hV₀_head w hw with ⟨h2, _⟩ | ⟨n, hn, hext, _⟩
    · rw [h1] at h2; cases h2
    · have h0 := hget_anbn hext (show 0 < 2 * n by omega)
      simp only [show 0 < n by omega, ↓reduceIte] at h0
      rw [h1] at h0; cases h0
  have hV₀_not_3 : ∀ w ∈ V₀^ω, ∀ j, w j ≠ 3 := by
    intro w hw j
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hw
    rcases hw with ⟨vs, rfl, hvs⟩
    have hpos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
    have hmono : StrictMono vs.cumLen :=
      strictMono_nat_of_lt_succ fun m ↦ by simp [ωSequence.cumLen_succ, hpos m]
    let m := Nat.segment (fun r ↦ vs.cumLen r) j
    have hlo : vs.cumLen m ≤ j := Nat.segment_lower_bound hmono rfl j
    have hhi : j < vs.cumLen (m + 1) := Nat.segment_upper_bound hmono rfl j
    have hsub : j - vs.cumLen m < (vs m).length := by rw [ωSequence.cumLen_succ] at hhi; omega
    have hget := ωSequence.flatten_get_add vs hsub hpos
    rw [show vs.cumLen m + (j - vs.cumLen m) = j by omega] at hget
    rw [hget]
    have hmem : (vs m)[j - vs.cumLen m] ∈ vs m := List.getElem_mem hsub
    rcases (hvs m).1 with ⟨n, _, hv⟩ | hv
    · have hmem' : (vs m)[j - vs.cumLen m] ∈ List.replicate n 0 ++ List.replicate n 1 := hv ▸ hmem
      simp only [List.mem_append, List.mem_replicate] at hmem'
      rcases hmem' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
    · have hmem' : (vs m)[j - vs.cumLen m] ∈ ([2] : List (Fin 4)) := hv ▸ hmem
      simp only [List.mem_singleton] at hmem'
      rw [hmem']; decide
  have hV₀_drop_c : ∀ s (w : ωSequence (Fin 4)), w ∈ V₀^ω →
      (∀ j < s, w j = 2) → w.drop s ∈ V₀^ω := by
    intro s; induction s with
    | zero => intro w hw _; simpa using hw
    | succ s ih =>
      intro w hw hc
      rcases hV₀_head w hw with ⟨_, hdrop1⟩ | ⟨n, hn, hext, _⟩
      · have hc' : ∀ j < s, (w.drop 1) j = 2 := fun j hj ↦ by
          rw [ωSequence.get_drop]; exact hc (1 + j) (by omega)
        have hd := ih (w.drop 1) hdrop1 hc'
        have hdd : (w.drop 1).drop s = w.drop (s + 1) := by
          rw [ωSequence.drop_drop, Nat.add_comm]
        rwa [hdd] at hd
      · exfalso
        have h0 := hget_anbn hext (show 0 < 2 * n by omega)
        simp only [show 0 < n by omega, ↓reduceIte] at h0
        have h2 := hc 0 (Nat.succ_pos s)
        rw [h0] at h2; cases h2
  -- Key incompatibility: no word in `V₀^ω` starts with `a^m b^k` when `m ≠ k` (`1 ≤ m, k`)
  have hV₀_imbalanced : ∀ {w : ωSequence (Fin 4)} {m k : ℕ}, w ∈ V₀^ω → 1 ≤ m → 1 ≤ k →
      (∀ j < m, w j = 0) → (∀ j < k, w (m + j) = 1) →
      (k < m → w (m + k) ≠ 1) → m = k := by
    intro w m k hw hm hk ha hb hstop
    rcases hV₀_head w hw with ⟨h2, _⟩ | ⟨n, hn, hext, hdrop⟩
    · have := ha 0 (by omega); rw [h2] at this; cases this
    · have hex_get : ∀ j < 2 * n, w j = if j < n then 0 else 1 := fun j hj ↦ hget_anbn hext hj
      have hnm : n = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hex_get n (by omega); simp only [lt_irrefl, ↓reduceIte] at h1
          have h2 := ha n hlt; rw [h1] at h2; cases h2
        · have h1 := hex_get m (by omega); simp only [hgt, ↓reduceIte] at h1
          have h2 := hb 0 (by omega); rw [Nat.add_zero, h1] at h2; cases h2
      subst hnm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hV₀_not_1 _ hdrop
        have h2 := hb n (by omega)
        rw [ωSequence.get_drop, Nat.add_zero, show 2 * n = n + n by omega] at h1
        exact h1 h2
      · have h1 := hex_get (n + k) (by omega)
        simp only [show ¬ n + k < n by omega, ↓reduceIte] at h1
        exact hstop hgt h1
  refine ⟨L, hL_regpa, ⟨_, hconst2_mem⟩, ?_⟩
  rintro ⟨Q, hQfin, d, A, hU, hLV, hAlang⟩
  by_cases hinit_leaf :
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init)
  · -- Case 1: `A.init` lies in a leaf SCC ⇒ `c^k d^ω ∈ A.spbaLanguage = L`, contradiction!
    have h2 : ωSequence.const (2 : Fin 4) ∈ A.spbaLanguage := hAlang ▸ hconst2_mem
    have h3 : ωSequence.const (3 : Fin 4) ∈ A.spbaLanguage := hAlang ▸ hconst3_mem
    rw [ParikhAutomaton.mem_spbaLanguage_iff] at h2 h3
    simp_rw [ParikhAutomaton.spbaAccepts_iff] at h2 h3
    rcases h2 with ⟨r₁, hr₁, k₁, hk₁0, hk₁mono, hk₁acc, hk₁pi⟩
    rcases h3 with ⟨r₂, hr₂, k₂, hk₂0, hk₂mono, hk₂acc, hk₂pi⟩
    have hk₁1 : 0 < k₁ 1 := by have := hk₁mono (Nat.succ_pos 0); rw [hk₁0] at this; exact this
    have hk₂1 : 0 < k₂ 1 := by have := hk₂mono (Nat.succ_pos 0); rw [hk₂0] at this; exact this
    let f₁ := runState r₁ (k₁ 1)
    let f₂ := runState r₂ (k₂ 1)
    have hf₁_acc : f₁ ∈ A.accept := (hk₁acc (k₁ 1) hk₁1).mpr ⟨0, rfl⟩
    have hf₂_acc : f₂ ∈ A.accept := (hk₂acc (k₂ 1) hk₂1).mpr ⟨0, rfl⟩
    have hreach₁ : DigraphReaches A.underlyingDigraph A.init f₁ := by
      rw [A.underlyingDigraph_eq, ← hr₁.runState_zero]
      exact (hr₁.extract_finRunFrom (Nat.zero_le (k₁ 1))).reaches
    have hreach₂ : DigraphReaches A.underlyingDigraph A.init f₂ := by
      rw [A.underlyingDigraph_eq, ← hr₂.runState_zero]
      exact (hr₂.extract_finRunFrom (Nat.zero_le (k₂ 1))).reaches
    have hscc₁ := digraphToSCC_eq_iff.mpr (digraphIsLeafSCC_reaches_closed hinit_leaf hreach₁)
    have hscc₂ := digraphToSCC_eq_iff.mpr (digraphIsLeafSCC_reaches_closed hinit_leaf hreach₂)
    have hf_eq : f₁ = f₂ :=
      ((ParikhAutomaton.hasLeafAccepting_iff A).mp
        ((ParikhAutomaton.hasUniqueLeafEntry_iff A).mp hU).1).2
        f₁ hf₁_acc f₂ hf₂_acc (hscc₁.symm.trans hscc₂)
    -- Glue `r₁.extract 0 (k₁ 1)` with `fun n ↦ r₂ (k₂ 1 + n)`
    let pre := r₁.extract 0 (k₁ 1)
    have hpre_len : pre.length = k₁ 1 := by simp [pre, length_extract]
    have hpre_run : FinRunFrom A.transitions A.init f₁
        (List.replicate (k₁ 1) 2) pre := by
      have h1 := hr₁.extract_finRunFrom (Nat.zero_le (k₁ 1))
      rw [hr₁.runState_zero] at h1
      have hw1 : (ωSequence.const (2 : Fin 4)).extract 0 (k₁ 1) = List.replicate (k₁ 1) 2 := by
        refine List.ext_getElem (by simp [length_extract]) fun i hi _ ↦ ?_
        rw [get_extract (by simpa [length_extract] using hi), List.getElem_replicate]; rfl
      rwa [hw1] at h1
    let r₂_suf : ωSequence (LabeledTransition Q (Fin 4) d) := ⟨fun n ↦ r₂ (k₂ 1 + n)⟩
    have hr₂_suf : OmegaRun A.transitions f₁ (ωSequence.const 3) r₂_suf := by
      refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ hr₂.mem (k₂ 1 + n)⟩
      · change (r₂ (k₂ 1 + 0)).src = f₁
        rw [Nat.add_zero, ← runState_apply, hf_eq]
      · change (r₂ (k₂ 1 + n)).dst = (r₂ (k₂ 1 + (n + 1))).src
        rw [← Nat.add_assoc]; exact hr₂.chain (k₂ 1 + n)
      · change (r₂ (k₂ 1 + n)).sym = 3; exact hr₂.sym (k₂ 1 + n)
    let r := pre ++ω r₂_suf
    let w' : ωSequence (Fin 4) := List.replicate (k₁ 1) 2 ++ω ωSequence.const 3
    have hr : OmegaRun A.transitions A.init w' r := hpre_run.prepend_omegaRun hr₂_suf
    let k : ℕ → ℕ := fun m ↦ match m with
      | 0 => 0
      | m + 1 => k₁ 1 + (k₂ (m + 1) - k₂ 1)
    have hkmono : StrictMono k := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      cases m with
      | zero => simp [k, hk₁1]
      | succ m =>
        have h1 : k₂ 1 ≤ k₂ (m + 1) := hk₂mono.monotone (Nat.succ_le_succ (Nat.zero_le m))
        have h2 : k₂ (m + 1) < k₂ (m + 2) := hk₂mono (Nat.lt_succ_self (m + 1))
        change k₁ 1 + (k₂ (m + 1) - k₂ 1) < k₁ 1 + (k₂ (m + 2) - k₂ 1); omega
    have hw'_spba : w' ∈ A.spbaLanguage := by
      rw [ParikhAutomaton.mem_spbaLanguage_iff]
      simp_rw [ParikhAutomaton.spbaAccepts_iff]
      refine ⟨r, hr, k, rfl, hkmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
      · by_cases hle : i ≤ k₁ 1
        · have hidx : i - 1 < pre.length := by omega
          have hget : r (i - 1) = pre[i - 1] := ωSequence.get_append_left (i - 1) pre r₂_suf hidx
          have hdst : runState r i = runState r₁ i := by
            conv_lhs => rw [show i = i - 1 + 1 by omega]
            rw [runState_apply, ← hr.chain (i - 1), hget]
            dsimp only [pre]
            rw [get_extract (by omega), Nat.zero_add, hr₁.chain (i - 1), runState_apply,
              Nat.sub_add_cancel hipos]
          rw [hdst, hk₁acc i hipos]
          constructor
          · rintro ⟨m, hm⟩
            have hge : k₁ 1 ≤ k₁ (m + 1) := hk₁mono.monotone (Nat.succ_le_succ (Nat.zero_le m))
            exact ⟨0, by simp [k]; omega⟩
          · rintro ⟨m, hm⟩
            have hm0 : m = 0 := by
              by_contra hne
              have hlt : k₂ 1 < k₂ (m + 1) := hk₂mono (Nat.succ_lt_succ (Nat.pos_of_ne_zero hne))
              simp only [k] at hm; omega
            subst hm0
            exact ⟨0, by simp only [k, Nat.sub_self, Nat.add_zero] at hm; exact hm⟩
        · have hget : r i = r₂ (k₂ 1 + (i - k₁ 1)) := by
            rw [ωSequence.get_append_right' (xl := pre) (xs := r₂_suf) (by omega), hpre_len]; rfl
          rw [runState_apply, hget, ← runState_apply, hk₂acc (k₂ 1 + (i - k₁ 1)) (by omega)]
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp at hm; omega
            | succ m =>
              have h1 : k₂ 1 ≤ k₂ (m + 2) :=
                hk₂mono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
              exact ⟨m + 1, by simp [k]; omega⟩
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp [k] at hm; omega
            | succ m =>
              have h1 : k₂ 1 ≤ k₂ (m + 2) :=
                hk₂mono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
              exact ⟨m + 1, by simp [k] at hm; omega⟩
      · cases m with
        | zero =>
          simp only [k, Nat.sub_self, Nat.add_zero]
          have hext : r.extract 0 (k₁ 1) = pre := by
            rw [← hpre_len, extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil,
              List.append_nil]
          rw [hext]; dsimp only [pre]; rw [← hk₁0]; exact hk₁pi 0
        | succ m =>
          simp only [k]
          have h1 : k₂ 1 ≤ k₂ (m + 1) := hk₂mono.monotone (Nat.succ_le_succ (Nat.zero_le m))
          have h2 : k₂ 1 ≤ k₂ (m + 2) := hk₂mono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
          have hext : r.extract (k₁ 1 + (k₂ (m + 1) - k₂ 1)) (k₁ 1 + (k₂ (m + 2) - k₂ 1)) =
              r₂.extract (k₂ (m + 1)) (k₂ (m + 2)) := by
            have hlt : k₂ (m + 1) < k₂ (m + 2) := hk₂mono (Nat.lt_succ_self (m + 1))
            refine List.ext_getElem (by simp [length_extract]; omega) fun s hs₁ hs₂ ↦ ?_
            rw [get_extract (by simpa [length_extract] using hs₁),
              get_extract (by simpa [length_extract] using hs₂),
              ωSequence.get_append_right' (xl := pre) (xs := r₂_suf) (by omega), hpre_len]
            change r₂ (k₂ 1 + (k₁ 1 + (k₂ (m + 1) - k₂ 1) + s - k₁ 1)) = r₂ (k₂ (m + 1) + s)
            congr 1; omega
          rw [hext]; exact hk₂pi (m + 1)
    rw [hAlang] at hw'_spba
    rcases hw'_spba with hV0 | hV1
    · have h3 := hV₀_not_3 w' hV0 (k₁ 1)
      have hw3 : w' (k₁ 1) = 3 := by
        dsimp only [w']
        rw [ωSequence.get_append_right' (xl := List.replicate (k₁ 1) 2)
          (xs := ωSequence.const 3) (by simp)]
        rfl
      exact h3 hw3
    · have h0 := hV₁_all3 w' hV1 0
      have hw0 : w' 0 = 2 := by
        dsimp only [w']
        rw [ωSequence.get_append_left 0 _ _ (by simp; omega), List.getElem_replicate]
      rw [hw0] at h0; cases h0
  · -- Case 2: `A.init` is NOT in a leaf SCC ⇒ `L = ⨆ i, U i * (V i)^ω` with `[] ∉ U i`!
    let A' : MultiInitParikhAutomaton Q (Fin 4) d := {
      init := {A.init}
      transitions := A.transitions
      finite_transitions := A.finite_transitions
      accept := A.accept
      target := A.target
      semilinear_target := A.semilinear_target
    }
    have hGeq : A'.underlyingDigraph = A.underlyingDigraph := by
      rw [A'.underlyingDigraph_eq, A.underlyingDigraph_eq]
    have hU' : A'.HasUniqueLeafEntryOrInit := by
      rw [MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff, hGeq]
      rw [ParikhAutomaton.hasUniqueLeafEntry_iff, ParikhAutomaton.hasLeafAccepting_iff] at hU
      refine ⟨hU.1.1, hU.1.2, hU.2, fun q hq hl ↦ ?_⟩
      have hq' : q = A.init := hq
      subst hq'
      exact (hinit_leaf hl).elim
    have hLV' : A'.HasLeafOnlyNonzeroVec := by
      rw [MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff, hGeq]
      exact (ParikhAutomaton.hasLeafOnlyNonzeroVec_iff A).mp hLV
    have hA'_lang : A'.spbaLanguage = L := by
      rw [← hAlang]
      apply ωLanguage.mem_ext; intro w
      rw [MultiInitParikhAutomaton.mem_spbaLanguage_iff, ParikhAutomaton.mem_spbaLanguage_iff]
      simp_rw [MultiInitParikhAutomaton.spbaAccepts_iff, ParikhAutomaton.spbaAccepts_iff]
      constructor
      · rintro ⟨q₀, hq₀, r, hr, hacc⟩
        have hq' : q₀ = A.init := hq₀
        subst hq'
        exact ⟨r, hr, hacc⟩
      · rintro ⟨r, hr, hacc⟩
        exact ⟨A.init, rfl, r, hr, hacc⟩
    rcases buchiForm_of_multiInit A' hU' hLV' with ⟨N, U, V, hUV, hnonempty, hLeq⟩
    have hno_eps : ∀ i : Fin N, [] ∉ U i := hnonempty fun q hq ↦ by
      rw [hGeq]
      have hq' : q = A.init := hq; subst hq'; exact hinit_leaf
    rw [hA'_lang] at hLeq
    -- Pick DFA for each `U i` and take `K = (∑ Nat.card (S i)) + 1`
    have hdfa : ∀ i : Fin N, ∃ (S : Type) (_ : Finite S) (M : DA.FinAcc S (Fin 4)),
        Acceptor.language M = U i := fun i ↦ Cslib.Language.IsRegular.iff_dfa.mp (hUV i).1
    let S : Fin N → Type := fun i ↦ Classical.choose (hdfa i)
    have hSfin : ∀ i : Fin N, Finite (S i) :=
      fun i ↦ Classical.choose (Classical.choose_spec (hdfa i))
    let M : ∀ i : Fin N, DA.FinAcc (S i) (Fin 4) :=
      fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hdfa i)))
    have hMlang : ∀ i : Fin N, Acceptor.language (M i) = U i :=
      fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdfa i)))
    let K : ℕ := (∑ i : Fin N, Nat.card (S i)) + 1
    have hKpos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    let w : ωSequence (Fin 4) :=
      List.replicate K 0 ++ List.replicate K 1 ++ω ωSequence.const 2
    have hw_mem : w ∈ L := by
      left
      change w ∈ V₀^ω
      rw [ωLanguage.omegaPow_def, ωLanguage.mem_def]
      let seq : ωSequence (List (Fin 4)) :=
        (List.replicate K 0 ++ List.replicate K 1) ::ω ωSequence.const [2]
      have hpos_s : ∀ m, 0 < (seq m).length := by
        intro m; cases m with
        | zero => simp [seq]; omega
        | succ m => exact Nat.one_pos
      refine ⟨seq, ?_, fun m ↦ ?_⟩
      · rw [← ωSequence.cons_flatten hpos_s]
        congr 1
        exact flatten_const_singleton (2 : Fin 4)
      · cases m with
        | zero => exact ⟨Or.inl ⟨K, hKpos, rfl⟩, List.ne_nil_of_length_pos (hpos_s 0)⟩
        | succ m => exact ⟨Or.inr rfl, List.cons_ne_nil _ _⟩
    rw [hLeq, ωLanguage.mem_iSup] at hw_mem
    rcases hw_mem with ⟨i, hi⟩
    rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hi
    rcases hi with ⟨u, hu, z, hz, hw_eq⟩
    dsimp only at hw_eq
    have hu_ne : u ≠ [] := fun h0 ↦ hno_eps i (h0 ▸ hu)
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
    change z ∈ (V i)^ω at hz
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
    rcases hz with ⟨vs, rfl, hvs⟩
    have hpos_vs : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
    have hw_val : ∀ j, w j = if j < K then 0 else if j < 2 * K then 1 else 2 := by
      intro j
      dsimp only [w]
      by_cases h2 : j < 2 * K
      · rw [ωSequence.get_append_left j _ _ (by simp; omega)]
        by_cases h1 : j < K
        · simp only [h1, ↓reduceIte]
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · simp only [h1, h2, ↓reduceIte]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      · simp only [show ¬ j < K by omega, h2, ↓reduceIte]
        rw [ωSequence.get_append_right' (xl := List.replicate K 0 ++ List.replicate K 1)
          (xs := ωSequence.const 2) (by simp; omega)]
        rfl
    by_cases hulen : u.length < 2 * K
    · -- `1 ≤ u.length < 2 * K`: consider `w' = u ++ω (vs 0)^ω ∈ L`
      let v₀ := vs 0
      have hv₀_pos : 0 < v₀.length := hpos_vs 0
      let cseq : ωSequence (List (Fin 4)) := ωSequence.const v₀
      let w' : ωSequence (Fin 4) := u ++ω cseq.flatten
      have hw'_mem : w' ∈ L := by
        rw [hLeq, ωLanguage.mem_iSup]
        refine ⟨i, ?_⟩
        rw [ωLanguage.hmul_def, ωLanguage.mem_def]
        exact ⟨u, hu, cseq.flatten, ⟨cseq, rfl, fun _ ↦ hvs 0⟩, rfl⟩
      have hw'_0 : w' 0 = 0 := by
        rw [ωSequence.get_append_left 0 u cseq.flatten hu_pos]
        have h1 : w 0 = u[0] := by
          rw [← hw_eq]; exact ωSequence.get_append_left 0 u vs.flatten hu_pos
        rw [← h1, hw_val 0]; simp [show 0 < K by omega]
      have hw'_V₀ : w' ∈ V₀^ω := by
        rcases hw'_mem with h0 | h1
        · exact h0
        · have := hV₁_all3 w' h1 0; rw [hw'_0] at this; cases this
      have hcum_c : ∀ m, cseq.cumLen m = m * v₀.length := by
        intro m; induction m with
        | zero => simp [ωSequence.cumLen_zero]
        | succ m ih => simp [ωSequence.cumLen_succ, ih, cseq]; ring
      have hw'_pre : ∀ j < u.length, w' j = w j := by
        intro j hj
        rw [ωSequence.get_append_left j u cseq.flatten hj, ← hw_eq,
          ωSequence.get_append_left j u vs.flatten hj]
      have hw'_per : ∀ m (j : ℕ), j < v₀.length →
          w' (u.length + m * v₀.length + j) = w (u.length + j) := by
        intro m j hj
        have hpos_c : ∀ r, 0 < (cseq r).length := fun _ ↦ hv₀_pos
        rw [ωSequence.get_append_right' (xl := u) (xs := cseq.flatten) (by omega)]
        have hidx : u.length + m * v₀.length + j - u.length = m * v₀.length + j := by omega
        rw [hidx]
        have hg := ωSequence.flatten_get_add cseq (n := m) (k := j) hj hpos_c
        rw [hcum_c m] at hg
        rw [hg]
        have hvs_eq : vs = v₀ ::ω vs.tail := (ωSequence.cons_head_tail vs).symm
        have hw_sp : w = u ++ω (v₀ ++ω (vs.tail).flatten) := by
          rw [← hw_eq]; congr 1
          conv_lhs => rw [hvs_eq]
          exact (ωSequence.cons_flatten
            (by intro r; cases r <;> [exact hv₀_pos; exact hpos_vs _])).symm
        rw [hw_sp, ωSequence.get_append_right' (xl := u) (xs := v₀ ++ω (vs.tail).flatten)
          (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ωSequence.get_append_left j v₀ _ hj]
        rfl
      have hdrop2K_of_pref : (∀ j < 2 * K, w' j = w j) → w'.drop (2 * K) ∈ V₀^ω := by
        intro hpref
        rcases hV₀_head w' hw'_V₀ with ⟨h2, _⟩ | ⟨n, hn, hext, hdrop⟩
        · rw [hw'_0] at h2; cases h2
        · have hnm : n = K := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 := hget_anbn hext (show n < 2 * n by omega)
              simp only [lt_irrefl, ↓reduceIte] at h1
              rw [hpref n (by omega), hw_val n] at h1; simp [hlt] at h1
            · have h1 := hget_anbn hext (show K < 2 * n by omega)
              simp only [hgt, ↓reduceIte] at h1
              rw [hpref K (by omega), hw_val K] at h1; simp [show K < 2 * K by omega] at h1
          subst hnm; exact hdrop
      have hdrop_s_of_pref : ∀ s, (∀ j < 2 * K + s, w' j = w j) →
          w'.drop (2 * K + s) ∈ V₀^ω := by
        intro s hpref
        have hdrop2K := hdrop2K_of_pref (fun j hj ↦ hpref j (by omega))
        have h1 := hV₀_drop_c s (w'.drop (2 * K)) hdrop2K (fun j hj ↦ by
          rw [ωSequence.get_drop, hpref (2 * K + j) (by omega), hw_val (2 * K + j)]
          simp [show ¬ 2 * K + j < K by omega, show ¬ 2 * K + j < 2 * K by omega])
        rwa [ωSequence.drop_drop] at h1
      by_cases huK : u.length < K
      · -- Subcase A: `1 ≤ u.length < K`
        by_cases huv : u.length + v₀.length ≤ K
        · -- `w'` is purely `0`s (`a^ω`), contradicting `V₀^ω`!
          have hall0 : ∀ j, w' j = 0 := by
            intro j
            by_cases hj : j < u.length
            · rw [hw'_pre j hj, hw_val j]; simp [show j < K by omega]
            · let q := (j - u.length) / v₀.length
              let r := (j - u.length) % v₀.length
              have hr : r < v₀.length := Nat.mod_lt _ hv₀_pos
              have hdecomp : j = u.length + q * v₀.length + r := by
                dsimp only [q, r]
                have := Nat.div_add_mod (j - u.length) v₀.length
                rw [Nat.mul_comm] at this; omega
              rw [hdecomp, hw'_per q r hr, hw_val (u.length + r)]
              simp [show u.length + r < K by omega]
          rcases hV₀_head w' hw'_V₀ with ⟨h2, _⟩ | ⟨n, hn, hext, _⟩
          · rw [hall0 0] at h2; cases h2
          · have h1 := hget_anbn hext (show n < 2 * n by omega)
            simp only [lt_irrefl, ↓reduceIte, hall0 n] at h1; cases h1
        · -- `u.length < K < u.length + v₀.length`
          by_cases huv2 : u.length + v₀.length < 2 * K
          · -- `w'` starts with `a^K b^q a ...` where `q = u.length + v₀.length - K < K`
            let q := u.length + v₀.length - K
            have hq_pos : 1 ≤ q := by omega
            have hq_lt : q < K := by omega
            have ha : ∀ j < K, w' j = 0 := by
              intro j hj
              by_cases hju : j < u.length
              · rw [hw'_pre j hju, hw_val j]; simp [hj]
              · have h1 := hw'_per 0 (j - u.length) (by omega)
                rw [Nat.zero_mul, Nat.add_zero, show u.length + (j - u.length) = j by omega] at h1
                rw [h1, hw_val j]; simp [hj]
            have hb : ∀ j < q, w' (K + j) = 1 := by
              intro j hj
              have h1 := hw'_per 0 (K + j - u.length) (by omega)
              rw [Nat.zero_mul, Nat.add_zero,
                show u.length + (K + j - u.length) = K + j by omega] at h1
              rw [h1, hw_val (K + j)]
              simp [show ¬ K + j < K by omega, show K + j < 2 * K by omega]
            have hnext : w' (K + q) ≠ 1 := by
              have h1 := hw'_per 1 0 hv₀_pos
              rw [Nat.one_mul, Nat.add_zero, show u.length + v₀.length = K + q by omega] at h1
              rw [h1, Nat.add_zero, hw_val u.length]
              simp [huK]
            have := hV₀_imbalanced hw'_V₀ hKpos hq_pos ha hb (fun _ ↦ hnext)
            omega
          · -- `2 * K ≤ u.length + v₀.length`: `w' = a^K b^K c^s a^{K - u.length} b^K ...`
            let s := u.length + v₀.length - 2 * K
            -- Strip `a^K b^K` and `c^s` from `w'`
            have hpref : ∀ j < 2 * K + s, w' j = w j := by
              intro j hj
              by_cases hju : j < u.length
              · exact hw'_pre j hju
              · have h1 := hw'_per 0 (j - u.length) (by omega)
                rw [Nat.zero_mul, Nat.add_zero,
                  show u.length + (j - u.length) = j by omega] at h1
                exact h1
            -- First block is `a^K b^K`, next `s` symbols are `2`
            have hdrop_s : w'.drop (2 * K + s) ∈ V₀^ω := hdrop_s_of_pref s hpref
            -- `w'.drop (2 * K + s)` starts with `a^{K - u.length} b^K` (`1 ≤ K - u.length < K`)
            let w'' := w'.drop (2 * K + s)
            have ha'' : ∀ j < K - u.length, w'' j = 0 := by
              intro j hj
              dsimp only [w'']
              rw [ωSequence.get_drop]
              have h1 := hw'_per 1 j (by omega)
              rw [Nat.one_mul, show u.length + v₀.length + j = (2 * K + s) + j by omega] at h1
              rw [h1, hw_val (u.length + j)]
              simp [show u.length + j < K by omega]
            have hb'' : ∀ j < K, w'' (K - u.length + j) = 1 := by
              intro j hj
              dsimp only [w'']
              rw [ωSequence.get_drop]
              have h1 := hw'_per 1 (K - u.length + j) (by omega)
              rw [Nat.one_mul,
                show u.length + v₀.length + (K - u.length + j) =
                  (2 * K + s) + (K - u.length + j) by omega] at h1
              rw [h1, hw_val (u.length + (K - u.length + j))]
              simp [show ¬ u.length + (K - u.length + j) < K by omega,
                show u.length + (K - u.length + j) < 2 * K by omega]
            have := hV₀_imbalanced hdrop_s (by omega) hKpos ha'' hb'' (fun h ↦ by omega)
            omega
      · -- Subcase B: `K ≤ u.length < 2 * K`
        by_cases huv2 : u.length + v₀.length ≤ 2 * K
        · -- `w'` is `a^K b^ω`! So `w'.drop (2 * K) ∈ V₀^ω` has `0`-th symbol `1`!
          have hpref : ∀ j < 2 * K, w' j = w j := by
            intro j hj
            by_cases hju : j < u.length
            · exact hw'_pre j hju
            · let q := (j - u.length) / v₀.length
              let r := (j - u.length) % v₀.length
              have hr : r < v₀.length := Nat.mod_lt _ hv₀_pos
              have hdecomp : j = u.length + q * v₀.length + r := by
                dsimp only [q, r]
                have := Nat.div_add_mod (j - u.length) v₀.length
                rw [Nat.mul_comm] at this; omega
              rw [hdecomp, hw'_per q r hr, hw_val (u.length + r),
                hw_val (u.length + q * v₀.length + r)]
              simp [show ¬ u.length + r < K by omega, show u.length + r < 2 * K by omega,
                show ¬ u.length + q * v₀.length + r < K by omega,
                show u.length + q * v₀.length + r < 2 * K by omega]
          have hdrop2K : w'.drop (2 * K) ∈ V₀^ω := hdrop2K_of_pref hpref
          have h2K_eq1 : (w'.drop (2 * K)) 0 = 1 := by
            rw [ωSequence.get_drop, Nat.add_zero]
            let q := (2 * K - u.length) / v₀.length
            let r := (2 * K - u.length) % v₀.length
            have hr : r < v₀.length := Nat.mod_lt _ hv₀_pos
            have hdecomp : 2 * K = u.length + q * v₀.length + r := by
              dsimp only [q, r]
              have := Nat.div_add_mod (2 * K - u.length) v₀.length
              rw [Nat.mul_comm] at this; omega
            rw [hdecomp, hw'_per q r hr, hw_val (u.length + r)]
            simp [show ¬ u.length + r < K by omega, show u.length + r < 2 * K by omega]
          exact hV₀_not_1 _ hdrop2K h2K_eq1
        · -- `2 * K < u.length + v₀.length`: `w' = a^K b^K c^s b ...` (`s ≥ 1`)
          let s := u.length + v₀.length - 2 * K
          have hpref : ∀ j < 2 * K + s, w' j = w j := by
            intro j hj
            by_cases hju : j < u.length
            · exact hw'_pre j hju
            · have h1 := hw'_per 0 (j - u.length) (by omega)
              rw [Nat.zero_mul, Nat.add_zero,
                show u.length + (j - u.length) = j by omega] at h1
              exact h1
          have hdrop_s : w'.drop (2 * K + s) ∈ V₀^ω := hdrop_s_of_pref s hpref
          have hnext_b : (w'.drop (2 * K + s)) 0 = 1 := by
            rw [ωSequence.get_drop, Nat.add_zero]
            have h1 := hw'_per 1 0 hv₀_pos
            rw [Nat.one_mul, Nat.add_zero,
              show u.length + v₀.length = 2 * K + s by omega] at h1
            rw [h1, Nat.add_zero, hw_val u.length]
            simp [show ¬ u.length < K by omega, hulen]
          exact hV₀_not_1 _ hdrop_s hnext_b
    · -- `2 * K ≤ u.length`: DFA-pump `a^K` inside `u`, giving `a^{K + d} b^K c^ω ∈ L`!
      have hu_split : u = List.replicate K 0 ++ u.drop K := by
        refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        by_cases hlt : j < K
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have h1 : w j = u[j] := by
            rw [← hw_eq]; exact ωSequence.get_append_left j u vs.flatten hj
          rw [← h1, hw_val j]; simp [hlt]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          congr 1; simp; omega
      have hcard_lt : Nat.card (S i) < K + 1 := by
        have hle : Nat.card (S i) ≤ ∑ j : Fin N, Nat.card (S j) :=
          Finset.single_le_sum (f := fun j : Fin N ↦ Nat.card (S j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [K]; omega
      have hacc_u :
          (M i).toFLTS.mtr (M i).start (List.replicate K 0 ++ u.drop K) ∈ (M i).accept := by
        rw [← hu_split]
        have : u ∈ Acceptor.language (M i) := by rw [hMlang i]; exact hu
        exact this
      rcases dfa_pump_replicate_prefix (M i).toFLTS (M i).start (M i).accept 0 hcard_lt hacc_u with
        ⟨p, hp, hacc_u'⟩
      let u' := List.replicate (K + p) 0 ++ u.drop K
      have hu'_mem : u' ∈ U i := by rw [← hMlang i]; exact hacc_u'
      have hu'_eq : u' = List.replicate p 0 ++ u := by
        dsimp only [u']; conv_rhs => rw [hu_split]
        rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm K p]
      have hw'_mem : u' ++ω vs.flatten ∈ L := by
        rw [hLeq, ωLanguage.mem_iSup]
        refine ⟨i, ?_⟩
        rw [ωLanguage.hmul_def, ωLanguage.mem_def]
        exact ⟨u', hu'_mem, vs.flatten, ⟨vs, rfl, hvs⟩, rfl⟩
      rw [hu'_eq, ωSequence_append_append, hw_eq, append_replicate_an_bn_tail] at hw'_mem
      let w' := List.replicate (p + K) (0 : Fin 4) ++ List.replicate K 1 ++ω ωSequence.const 2
      have hw'_V₀ : w' ∈ V₀^ω := by
        rcases hw'_mem with h0 | h1
        · exact h0
        · have h0 := hV₁_all3 w' h1 0
          have h0' : w' 0 = 0 := by
            dsimp only [w']
            rw [ωSequence.get_append_left 0 _ _ (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
          rw [h0'] at h0; cases h0
      have ha' : ∀ j < p + K, w' j = 0 := fun j hj ↦ by
        dsimp only [w']
        rw [ωSequence.get_append_left j _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hb' : ∀ j < K, w' (p + K + j) = 1 := fun j hj ↦ by
        dsimp only [w']
        rw [ωSequence.get_append_left (p + K + j) _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_replicate]
      have hstop' : w' (p + K + K) ≠ 1 := by
        dsimp only [w']
        rw [ωSequence.get_append_right' (xl := List.replicate (p + K) 0 ++ List.replicate K 1)
          (xs := ωSequence.const 2) (by simp)]
        simp [ωSequence.const]
      have := hV₀_imbalanced hw'_V₀ (by omega) hKpos ha' hb' (fun _ ↦ hstop')
      omega

end Papers.arxiv_2302_04087
