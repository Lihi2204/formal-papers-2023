module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Mittal, Karthik Mittal, "Determining
   Smallest Path Size of Multiplication Transducers Without a Restricted Digit Set",
   arXiv:2306.14904, https://arxiv.org/abs/2306.14904. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14904.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Restricted-Digit Quotient Sets and Transducer Characterization

This module formalizes Section 4.1 (Equations (6)–(7)) of Aditya Mittal and Karthik Mittal,
*"Determining Smallest Path Size of Multiplication Transducers Without a Restricted Digit Set"*
(`arXiv:2306.14904`): the restricted-digit number set `S(b; D)`, its quotient set `Q(b; D)`,
the unrestricted-digit identity `Q(b; {0, …, b - 1}) = ℕ`, and the exact characterization of
membership `m ∈ Q(b; D)` via closed loops in `T_{m, b}` whose read and write digits lie in `D`.

## Main definitions

* `Papers.arxiv_2306_14904.digitSetNumbers`: `S(b; D)` (Equation (6)).
* `Papers.arxiv_2306_14904.quotientSet`: `Q(b; D)` (Equation (7)).

## Main results

* `Papers.arxiv_2306_14904.mem_digitSetNumbers_iff_finsupp`: equivalence of `digitSetNumbers`
  with the finitely-supported series representation `∑ i, α i * b ^ i` when `0 ∈ D`.
* `Papers.arxiv_2306_14904.digitSetNumbers_full` and
  `Papers.arxiv_2306_14904.quotientSet_full`: `S(b; {0, …, b - 1}) = ℕ` and
  `Q(b; {0, …, b - 1}) = ℕ` for `b ≥ 2`.
* `Papers.arxiv_2306_14904.mem_quotientSet_iff_exists_restricted_loop`: `m ∈ Q(b; D)` iff
  `T_{m, b}` admits a nonzero-read closed loop starting and ending at `0` with all read and write
  digits in `D`.
-/

public section

namespace Papers.arxiv_2306_14904

/-- The restricted-digit number set `S(b; D)` (Section 4.1, Equation (6)): natural numbers
representable in base `b` using digits drawn from `D`. -/
public def digitSetNumbers (b : ℕ) (D : Set ℕ) : Set ℕ :=
  { s : ℕ | ∃ L : List ℕ, (∀ d ∈ L, d ∈ D) ∧ Nat.ofDigits b L = s }

/-- The quotient set `Q(b; D)` (Section 4.1, Equation (7)): natural numbers `x` expressible as
`s / s'` (i.e., `s = x * s'`) for `s, s' ∈ S(b; D)` with `s' ≠ 0`. -/
public def quotientSet (b : ℕ) (D : Set ℕ) : Set ℕ :=
  { x : ℕ | ∃ s ∈ digitSetNumbers b D, ∃ s' ∈ digitSetNumbers b D, s' ≠ 0 ∧ s = x * s' }

private lemma ofDigits_eq_sum_range (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b L = ∑ i ∈ Finset.range L.length, L.getD i 0 * b ^ i := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ',
      ← mul_assoc]
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

private lemma ofDigits_append_replicate_zero (b : ℕ) (L : List ℕ) (n : ℕ) :
    Nat.ofDigits b (L ++ List.replicate n 0) = Nat.ofDigits b L := by
  induction L with
  | nil =>
    simp only [List.nil_append, Nat.ofDigits_nil]
    induction n with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]; simp
  | cons d ds ih =>
    simp [List.cons_append, Nat.ofDigits_cons, ih]

private lemma ofDigits_inj_of_length_eq {b : ℕ} (hb : 0 < b) :
    ∀ {L₁ L₂ : List ℕ}, L₁.length = L₂.length →
      (∀ d ∈ L₁, d < b) → (∀ d ∈ L₂, d < b) →
      Nat.ofDigits b L₁ = Nat.ofDigits b L₂ → L₁ = L₂
  | [], [], _, _, _, _ => rfl
  | d₁ :: t₁, d₂ :: t₂, hlen, h₁, h₂, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [Nat.ofDigits_cons] at heq
    have hd₁ : d₁ < b := h₁ d₁ (List.mem_cons_self ..)
    have hd₂ : d₂ < b := h₂ d₂ (List.mem_cons_self ..)
    have hmod : d₁ = d₂ := by
      have hm := congrArg (· % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hm
      exact hm
    subst hmod
    have htail : Nat.ofDigits b t₁ = Nat.ofDigits b t₂ := by
      have hsub : b * Nat.ofDigits b t₁ = b * Nat.ofDigits b t₂ := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hb hsub
    congr 1
    exact ofDigits_inj_of_length_eq hb hlen
      (fun d hd => h₁ d (List.mem_cons_of_mem _ hd))
      (fun d hd => h₂ d (List.mem_cons_of_mem _ hd)) htail

private lemma ofDigits_ne_zero_of_exists_ne_zero {b : ℕ} (hb : 0 < b) :
    ∀ {L : List ℕ}, (∃ d ∈ L, d ≠ 0) → Nat.ofDigits b L ≠ 0
  | [], ⟨_, h, _⟩ => by cases h
  | d :: ds, ⟨x, hx, hx0⟩ => by
    rw [Nat.ofDigits_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · have hds : Nat.ofDigits b ds ≠ 0 := ofDigits_ne_zero_of_exists_ne_zero hb ⟨x, hx', hx0⟩
      have hpos : 0 < b * Nat.ofDigits b ds := Nat.mul_pos hb (Nat.pos_of_ne_zero hds)
      omega

private lemma exists_ne_zero_of_ofDigits_ne_zero {b : ℕ} :
    ∀ {L : List ℕ}, Nat.ofDigits b L ≠ 0 → ∃ d ∈ L, d ≠ 0
  | [], h => by simp at h
  | d :: ds, h => by
    rw [Nat.ofDigits_cons] at h
    by_cases hd : d = 0
    · subst hd
      simp only [zero_add] at h
      have hds : Nat.ofDigits b ds ≠ 0 := fun h0 => by simp [h0] at h
      rcases exists_ne_zero_of_ofDigits_ne_zero hds with ⟨x, hx, hx0⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hx0⟩
    · exact ⟨d, List.mem_cons_self .., hd⟩

/-- Equivalence of `digitSetNumbers b D` with the finitely-supported series representation
`∑ i, α i * b ^ i` (`main.tex:358`, Equation (6)) whenever `0 ∈ D`. -/
public theorem mem_digitSetNumbers_iff_finsupp {b : ℕ} {D : Set ℕ} (h0 : 0 ∈ D) (s : ℕ) :
    s ∈ digitSetNumbers b D ↔
      ∃ α : ℕ →₀ ℕ, (∀ i, α i ∈ D) ∧ α.sum (fun i d => d * b ^ i) = s := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    let α : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range L.length) (fun i => L.getD i 0) (by
      intro i hi
      rw [Finset.mem_range]
      by_contra hge
      have hle : L.length ≤ i := Nat.le_of_not_lt hge
      have : L.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
      exact hi this)
    refine ⟨α, ?_, ?_⟩
    · intro i
      change L.getD i 0 ∈ D
      by_cases hi : i < L.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hL _ (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none]
        exact h0
    · rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (by intro _ _; simp)]
      simpa [α] using (ofDigits_eq_sum_range b L).symm
  · rintro ⟨α, hα, rfl⟩
    let N : ℕ := α.support.sup id + 1
    let L : List ℕ := List.ofFn (fun i : Fin N => α i.val)
    refine ⟨L, ?_, ?_⟩
    · intro d hd
      rw [List.mem_ofFn] at hd
      rcases hd with ⟨i, rfl⟩
      exact hα i.val
    · rw [ofDigits_eq_sum_range]
      have hlen : L.length = N := List.length_ofFn
      rw [hlen]
      have hsub : α.support ⊆ Finset.range N := by
        intro i hi
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [Finsupp.sum_of_support_subset _ hsub _ (by intro _ _; simp)]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      have hget : L.getD i 0 = α i := by
        have hiL : i < L.length := by simpa [hlen] using hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
        simp only [L, List.getElem_ofFn]
      rw [hget]

/-- For the unrestricted digit set `{0, …, b - 1}` (`b ≥ 2`), `S(b; {0, …, b - 1}) = ℕ`
(`main.tex:354`). -/
public theorem digitSetNumbers_full {b : ℕ} (hb : 2 ≤ b) :
    digitSetNumbers b { d | d < b } = Set.univ := by
  ext s
  simp only [Set.mem_univ, iff_true]
  refine ⟨Nat.digits b s, ?_, Nat.ofDigits_digits b s⟩
  intro d hd
  exact Nat.digits_lt_base hb hd

/-- For the unrestricted digit set `{0, …, b - 1}` (`b ≥ 2`), the quotient set is all of `ℕ`
(`main.tex:373`). -/
public theorem quotientSet_full {b : ℕ} (hb : 2 ≤ b) :
    quotientSet b { d | d < b } = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  change ∃ s ∈ digitSetNumbers b { d | d < b }, ∃ s' ∈ digitSetNumbers b { d | d < b },
    s' ≠ 0 ∧ s = x * s'
  rw [digitSetNumbers_full hb]
  exact ⟨x, trivial, 1, trivial, one_ne_zero, (mul_one x).symm⟩

/-- Any nonzero-read closed loop in `T_{m, b}` whose read and write digits all lie in `D`
witnesses `T.multiplier ∈ Q(b; D)` (`main.tex:366-371`). -/
public theorem mem_quotientSet_of_restricted_loop {b : ℕ} (T : MulTransducer b)
    {D : Set ℕ} {rs : List (Fin b)} (hloop : T.IsNonzeroReadLoop rs)
    (hrs : ∀ r ∈ rs, r.val ∈ D)
    (hws : ∀ w ∈ T.writeDigits T.zeroState rs, w.val ∈ D) :
    T.multiplier ∈ quotientSet b D := by
  refine ⟨Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val), ?_,
    Nat.ofDigits b (rs.map Fin.val), ?_, ?_, T.ofDigits_writeDigits_eq_mul hloop.runCarry_eq⟩
  · refine ⟨(T.writeDigits T.zeroState rs).map Fin.val, ?_, rfl⟩
    intro d hd
    rcases List.mem_map.1 hd with ⟨w, hw, rfl⟩
    exact hws w hw
  · refine ⟨rs.map Fin.val, ?_, rfl⟩
    intro d hd
    rcases List.mem_map.1 hd with ⟨r, hr, rfl⟩
    exact hrs r hr
  · rcases hloop.exists_ne_zero with ⟨r, hr, hr0⟩
    exact ofDigits_ne_zero_of_exists_ne_zero T.hb ⟨r.val, List.mem_map_of_mem hr, hr0⟩

/-- Exact multiplication-transducer characterization of restricted-digit quotient sets
(Section 4.1, `main.tex:366-371`): for `b ≥ 2`, `0 ∈ D ⊆ {0, …, b - 1}`, a multiplier
`m = T.multiplier ≥ 1` lies in `Q(b; D)` if and only if `T_{m, b}` has a nonzero-read closed loop
starting and ending at carry `0` whose read and write digits all lie in `D`. -/
public theorem mem_quotientSet_iff_exists_restricted_loop {b : ℕ} (T : MulTransducer b)
    (hb : 2 ≤ b) {D : Set ℕ} (h0 : 0 ∈ D) (hD : ∀ d ∈ D, d < b) :
    T.multiplier ∈ quotientSet b D ↔
      ∃ rs : List (Fin b),
        T.IsNonzeroReadLoop rs ∧
        (∀ r ∈ rs, r.val ∈ D) ∧
        (∀ w ∈ T.writeDigits T.zeroState rs, w.val ∈ D) := by
  constructor
  · rintro ⟨s, ⟨Lw, hLwD, rfl⟩, s', ⟨Lr, hLrD, rfl⟩, hs'ne, hmul⟩
    let k : ℕ := max Lr.length Lw.length
    let Lr' : List ℕ := Lr ++ List.replicate (k - Lr.length) 0
    let Lw' : List ℕ := Lw ++ List.replicate (k - Lw.length) 0
    have hLr'_len : Lr'.length = k := by
      simp only [Lr', List.length_append, List.length_replicate]
      omega
    have hLw'_len : Lw'.length = k := by
      simp only [Lw', List.length_append, List.length_replicate]
      omega
    have hLr'_D : ∀ d ∈ Lr', d ∈ D := by
      intro d hd
      rcases List.mem_append.1 hd with h | h
      · exact hLrD d h
      · rw [List.mem_replicate] at h
        exact h.2 ▸ h0
    have hLw'_D : ∀ d ∈ Lw', d ∈ D := by
      intro d hd
      rcases List.mem_append.1 hd with h | h
      · exact hLwD d h
      · rw [List.mem_replicate] at h
        exact h.2 ▸ h0
    let rs : List (Fin b) := Lr'.attach.map fun ⟨d, hd⟩ => ⟨d, hD d (hLr'_D d hd)⟩
    have hrs_map : rs.map Fin.val = Lr' := by
      simp [rs]
    have hrs_len : rs.length = k := by
      rw [← List.length_map (f := Fin.val), hrs_map, hLr'_len]
    have hof_r : Nat.ofDigits b (rs.map Fin.val) = Nat.ofDigits b Lr := by
      rw [hrs_map, ofDigits_append_replicate_zero]
    have hof_w : Nat.ofDigits b Lw' = Nat.ofDigits b Lw :=
      ofDigits_append_replicate_zero b Lw (k - Lw.length)
    have hinv := T.ofDigits_writeDigits_add T.zeroState rs
    rw [MulTransducer.val_zeroState, zero_add, hof_r, ← hmul, ← hof_w, hrs_len] at hinv
    have hlt_bk : Nat.ofDigits b Lw' < b ^ k := by
      rw [← hLw'_len]
      exact Nat.ofDigits_lt_base_pow_length (by omega) (fun d hd => hD d (hLw'_D d hd))
    have hc_zero : (T.runCarry T.zeroState rs).val = 0 := by
      by_contra hne
      have hpos : 1 ≤ (T.runCarry T.zeroState rs).val := Nat.pos_of_ne_zero hne
      have hge : b ^ k ≤ (T.runCarry T.zeroState rs).val * b ^ k :=
        Nat.le_mul_of_pos_left (b ^ k) hpos
      omega
    have hrc : T.runCarry T.zeroState rs = T.zeroState := by
      apply Fin.ext
      rw [MulTransducer.val_zeroState]
      exact hc_zero
    have hof_eq : Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val) =
        Nat.ofDigits b Lw' := by
      rw [hc_zero, zero_mul, add_zero] at hinv
      exact hinv
    have hws_map : (T.writeDigits T.zeroState rs).map Fin.val = Lw' := by
      apply ofDigits_inj_of_length_eq T.hb
      · rw [List.length_map, MulTransducer.length_writeDigits, hrs_len, hLw'_len]
      · intro d hd
        rcases List.mem_map.1 hd with ⟨w, _, rfl⟩
        exact w.isLt
      · intro d hd
        exact hD d (hLw'_D d hd)
      · exact hof_eq
    refine ⟨rs, (T.isNonzeroReadLoop_iff rs).2 ⟨hrc, ?_⟩, ?_, ?_⟩
    · have hne' : Nat.ofDigits b (rs.map Fin.val) ≠ 0 := by
        rw [hof_r]
        exact hs'ne
      rcases exists_ne_zero_of_ofDigits_ne_zero hne' with ⟨d, hd, hd0⟩
      rcases List.mem_map.1 hd with ⟨r, hr, rfl⟩
      exact ⟨r, hr, hd0⟩
    · intro r hr
      have : r.val ∈ Lr' := hrs_map ▸ List.mem_map_of_mem hr
      exact hLr'_D r.val this
    · intro w hw
      have : w.val ∈ Lw' := hws_map ▸ List.mem_map_of_mem hw
      exact hLw'_D w.val this
  · rintro ⟨rs, hloop, hrs, hws⟩
    exact mem_quotientSet_of_restricted_loop T hloop hrs hws

/-- Worked example from Section 4.1 (`main.tex:354`): `1, 3, 4, 9 ∈ S(3; {0, 1})` while
`2 ∉ S(3; {0, 1})`. -/
public theorem example_digitSetNumbers_base3 :
    1 ∈ digitSetNumbers 3 ({0, 1} : Set ℕ) ∧
    3 ∈ digitSetNumbers 3 ({0, 1} : Set ℕ) ∧
    4 ∈ digitSetNumbers 3 ({0, 1} : Set ℕ) ∧
    9 ∈ digitSetNumbers 3 ({0, 1} : Set ℕ) ∧
    2 ∉ digitSetNumbers 3 ({0, 1} : Set ℕ) := by
  refine ⟨⟨[1], by simp, by simp [Nat.ofDigits_cons]⟩,
    ⟨[0, 1], by simp, by simp [Nat.ofDigits_cons]⟩,
    ⟨[1, 1], by simp, by simp [Nat.ofDigits_cons]⟩,
    ⟨[0, 0, 1], by simp, by simp [Nat.ofDigits_cons]⟩, ?_⟩
  rintro ⟨L, hL, hof⟩
  cases L with
  | nil => simp at hof
  | cons d ds =>
    rw [Nat.ofDigits_cons] at hof
    have hd : d = 0 ∨ d = 1 := by simpa using hL d (List.mem_cons_self ..)
    rcases hd with rfl | rfl <;> omega

end Papers.arxiv_2306_14904
