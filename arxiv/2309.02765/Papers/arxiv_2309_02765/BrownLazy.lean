module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.Defs
public import Mathlib.Computability.DFA

/-!
# Brown's Lazy Fibonacci Representation (Section 3)

Formalizes Brown's lazy Fibonacci numeration system (Section 3, `main.tex:346-372`, Table 1):
the no-`00`-after-first-`1` condition, its 4-state DFA (`brownLazyDFA`), regularity, completeness,
unambiguity, and canonical encoding (`brownLazyRep`) via bitwise duality with Zeckendorf
representations.

## Main definitions

- `Papers.arxiv_2309_02765.HasNoDoubleZero`, `Papers.arxiv_2309_02765.flipBits`:
  no-`00` predicate and bitwise complement duality.
- `Papers.arxiv_2309_02765.brownLazyLang`, `Papers.arxiv_2309_02765.brownLazyDFA`,
  `Papers.arxiv_2309_02765.brownLazyRep`: language, 4-state DFA, and canonical encoder.

## Main results

- `Papers.arxiv_2309_02765.brownLazyDFA_accepts`,
  `Papers.arxiv_2309_02765.brownLazyLang_isRegular`,
  `Papers.arxiv_2309_02765.isPerfectNat_brownLazy`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Brown's lazy Fibonacci representation (Section 3, `main.tex:346-372`) -/

/-- A binary string has no occurrence of the block `00` (`false :: false`). -/
@[expose]
def HasNoDoubleZero : List Bool → Prop
  | [] => True
  | [_] => True
  | false :: false :: _ => False
  | false :: true :: xs => HasNoDoubleZero (true :: xs)
  | true :: xs => HasNoDoubleZero xs

instance instDecidablePredHasNoDoubleZero : DecidablePred HasNoDoubleZero := fun w ↦ by
  induction w with
  | nil => exact isTrue trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact isTrue trivial
    | cons b ys =>
      cases a <;> cases b
      · exact isFalse id
      · exact ih
      · exact ih
      · exact ih

@[simp]
theorem hasNoDoubleZero_nil : HasNoDoubleZero [] := trivial

@[simp]
theorem hasNoDoubleZero_singleton (b : Bool) : HasNoDoubleZero [b] := trivial

@[simp]
theorem hasNoDoubleZero_cons_true (xs : List Bool) :
    HasNoDoubleZero (true :: xs) ↔ HasNoDoubleZero xs := by
  cases xs <;> simp [HasNoDoubleZero]

@[simp]
theorem hasNoDoubleZero_cons_false_true (xs : List Bool) :
    HasNoDoubleZero (false :: true :: xs) ↔ HasNoDoubleZero xs := by
  simp [HasNoDoubleZero]

@[simp]
theorem hasNoDoubleZero_cons_false_false (xs : List Bool) :
    ¬ HasNoDoubleZero (false :: false :: xs) := by
  simp [HasNoDoubleZero]

/-- Bitwise complement of a binary string. -/
@[expose]
def flipBits (w : List Bool) : List Bool :=
  w.map (!·)

@[simp]
theorem flipBits_nil : flipBits [] = [] := rfl

@[simp]
theorem flipBits_cons (b : Bool) (xs : List Bool) :
    flipBits (b :: xs) = (!b) :: flipBits xs := rfl

@[simp]
theorem flipBits_flipBits (w : List Bool) : flipBits (flipBits w) = w := by
  induction w with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih]

@[simp]
theorem length_flipBits (w : List Bool) : (flipBits w).length = w.length := by
  simp [flipBits]

/-- Duality between `HasNoDoubleZero` and `IsZeckendorfWord` under bitwise complement. -/
theorem hasNoDoubleZero_iff_isZeckendorfWord_flipBits : ∀ (w : List Bool),
    HasNoDoubleZero w ↔ IsZeckendorfWord (flipBits w)
  | [] => by simp
  | [b] => by cases b <;> simp
  | false :: false :: xs => by simp
  | false :: true :: xs => by
    simp only [hasNoDoubleZero_cons_false_true, flipBits_cons, Bool.not_false, Bool.not_true,
      isZeckendorfWord_cons_true_false]
    exact hasNoDoubleZero_iff_isZeckendorfWord_flipBits xs
  | true :: xs => by
    simp only [hasNoDoubleZero_cons_true, flipBits_cons, Bool.not_true,
      isZeckendorfWord_cons_false]
    exact hasNoDoubleZero_iff_isZeckendorfWord_flipBits xs

/-- Complement sum identity: `[w]_F + [flipBits w]_F + 2 = F_{|w| + 3}`. -/
theorem fibVal_add_fibVal_flipBits (w : List Bool) :
    fibVal w + fibVal (flipBits w) + 2 = Nat.fib (w.length + 3) := by
  induction w with
  | nil => simp [Nat.fib]
  | cons b xs ih =>
    have hfib : Nat.fib (xs.length + 1 + 3) =
        Nat.fib (xs.length + 2) + Nat.fib (xs.length + 3) := by
      have heq : xs.length + 1 + 3 = (xs.length + 2) + 2 := by omega
      rw [heq, Nat.fib_add_two]
    cases b <;> simp only [flipBits_cons, Bool.not_false, Bool.not_true, fibVal_cons_false,
      fibVal_cons_true, length_flipBits, List.length_cons] <;> omega

/-- Brown's lazy Fibonacci language (`main.tex:350-351`): binary strings with no `00` after the
first `1` (leading zeros allowed). -/
@[expose]
def brownLazyLang : Language Bool :=
  {w | HasNoDoubleZero (stripLeadingZeros w)}

/-- Exact 4-state DFA for Brown's lazy representation (Figure 2, `main.tex:353-360`):
state `0` = leading `0*`, state `1` = after `1` (last `1`), state `2` = after `1` (last single
`0`), state `3` = dead (`1...00` seen). -/
@[expose]
def brownLazyDFA : DFA Bool (Fin 4) where
  step s b :=
    match s.val, b with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 2
    | 1, true => 1
    | 2, false => 3
    | 2, true => 1
    | _, _ => 3
  start := 0
  accept := {s | s.val ≠ 3}

private theorem brownLazyDFA_evalFrom_three (w : List Bool) :
    brownLazyDFA.evalFrom 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons b ws ih => rw [DFA.evalFrom_cons]; cases b <;> exact ih

private theorem brownLazyDFA_evalFrom_spec (w : List Bool) :
    ((brownLazyDFA.evalFrom 0 w).val ≠ 3 ↔ HasNoDoubleZero (stripLeadingZeros w)) ∧
    ((brownLazyDFA.evalFrom 1 w).val ≠ 3 ↔ HasNoDoubleZero w) ∧
    ((brownLazyDFA.evalFrom 2 w).val ≠ 3 ↔ HasNoDoubleZero (false :: w)) := by
  induction w with
  | nil => simp [brownLazyDFA]
  | cons b ws ih =>
    cases b with
    | false =>
      refine ⟨?_, ?_, ?_⟩
      · rw [DFA.evalFrom_cons]; exact ih.1
      · rw [DFA.evalFrom_cons]; exact ih.2.2
      · rw [DFA.evalFrom_cons]
        change (brownLazyDFA.evalFrom 3 ws).val ≠ 3 ↔ HasNoDoubleZero (false :: false :: ws)
        simp [brownLazyDFA_evalFrom_three]
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · rw [DFA.evalFrom_cons]
        change (brownLazyDFA.evalFrom 1 ws).val ≠ 3 ↔ HasNoDoubleZero (true :: ws)
        rw [hasNoDoubleZero_cons_true]
        exact ih.2.1
      · rw [DFA.evalFrom_cons]
        change (brownLazyDFA.evalFrom 1 ws).val ≠ 3 ↔ HasNoDoubleZero (true :: ws)
        rw [hasNoDoubleZero_cons_true]
        exact ih.2.1
      · rw [DFA.evalFrom_cons]
        change (brownLazyDFA.evalFrom 1 ws).val ≠ 3 ↔ HasNoDoubleZero (false :: true :: ws)
        rw [hasNoDoubleZero_cons_false_true]
        exact ih.2.1

/-- `brownLazyDFA` accepts precisely `brownLazyLang`. -/
theorem brownLazyDFA_accepts : brownLazyDFA.accepts = brownLazyLang := by
  ext w
  exact (brownLazyDFA_evalFrom_spec w).1

/-- Brown's lazy language is regular (`main.tex:350-354`). -/
theorem brownLazyLang_isRegular : brownLazyLang.IsRegular :=
  ⟨Fin 4, inferInstance, brownLazyDFA, brownLazyDFA_accepts⟩

/-- Canonical leading-zero-free Brown lazy representation of `n : ℕ`. -/
@[expose]
def brownLazyRep : ℕ → List Bool
  | 0 => []
  | n + 1 =>
      let g := Nat.greatestFib (n + 2)
      let t := g - 2
      let m := Nat.fib (t + 3) - 2 - (n + 1)
      let z := zeckendorfWord m
      true :: flipBits (List.replicate (t - 1 - z.length) false ++ z)

private theorem fib_three_le_of_pos {n : ℕ} : 3 ≤ Nat.greatestFib (n + 2) := by
  rw [Nat.le_greatestFib]
  simp [Nat.fib]

/-- `brownLazyRep n` has no leading zeros, has no `00`, and evaluates to `n`. -/
theorem brownLazyRep_spec (n : ℕ) :
    NoLeadingZero (brownLazyRep n) ∧ HasNoDoubleZero (brownLazyRep n) ∧
      fibVal (brownLazyRep n) = n := by
  cases n with
  | zero => exact ⟨noLeadingZero_nil, hasNoDoubleZero_nil, rfl⟩
  | succ k =>
    unfold brownLazyRep
    set g := Nat.greatestFib (k + 2)
    have hg : 3 ≤ g := fib_three_le_of_pos
    set t := g - 2
    have ht1 : 1 ≤ t := by omega
    have hgt : t + 2 = g := by omega
    have hlo : Nat.fib (t + 2) ≤ k + 2 := by rw [hgt]; exact Nat.fib_greatestFib_le (k + 2)
    have hhi : k + 2 < Nat.fib (t + 3) := by
      have : t + 3 = g + 1 := by omega
      rw [this]
      exact Nat.lt_fib_greatestFib_add_one (k + 2)
    have hfib_t3 : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := by
      have heq : t + 3 = (t + 1) + 2 := by omega
      rw [heq, Nat.fib_add_two]
    set m := Nat.fib (t + 3) - 2 - (k + 1)
    have hm_lt : m < Nat.fib (t + 1) := by omega
    set z := zeckendorfWord m
    have hzm : fibVal z = m := fibVal_zeckendorfWord m
    have hz_len : z.length ≤ t - 1 := by
      rcases (noLeadingZero_iff_nil_or_cons_true z).mp (noLeadingZero_zeckendorfWord m) with
          hz | ⟨z', hz'⟩
      · simp [hz]
      · have hge : Nat.fib (z'.length + 2) ≤ m := by
          rw [← hzm, hz', fibVal_cons_true]
          omega
        have hlt_idx : z'.length + 2 < t + 1 := by
          by_contra hnot
          push Not at hnot
          have := Nat.fib_mono hnot
          omega
        rw [hz', List.length_cons]
        omega
    let zp := List.replicate (t - 1 - z.length) false ++ z
    have hzp_len : zp.length = t - 1 := by
      simp only [zp, List.length_append, List.length_replicate]
      omega
    have hzp_zk : IsZeckendorfWord zp :=
      (isZeckendorfWord_replicate_false_append _ z).mpr (isZeckendorfWord_zeckendorfWord m)
    have hzp_val : fibVal zp = m := by simp [zp, hzm]
    dsimp only
    refine ⟨noLeadingZero_cons_true _, ?_, ?_⟩
    · rw [hasNoDoubleZero_cons_true, hasNoDoubleZero_iff_isZeckendorfWord_flipBits,
        flipBits_flipBits]
      exact hzp_zk
    · have hsum := fibVal_add_fibVal_flipBits (true :: flipBits zp)
      simp only [flipBits_cons, Bool.not_true, flipBits_flipBits, fibVal_cons_false,
        List.length_cons, length_flipBits, hzp_len, hzp_val] at hsum
      have hlen_eq : t - 1 + 1 + 3 = t + 3 := by omega
      rw [hlen_eq] at hsum
      change fibVal (true :: flipBits zp) = k + 1
      omega

/-- **Brown's Lazy Representation Theorem (Section 3, `main.tex:346-371`)**:
Brown's lazy representation is complete and unambiguous (perfect) for `ℕ`. -/
theorem isPerfectNat_brownLazy : IsPerfectNat brownLazyLang := by
  refine ⟨fun n ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨hno, hndz, hfv⟩ := brownLazyRep_spec n
    refine ⟨brownLazyRep n, ?_, hfv⟩
    change HasNoDoubleZero (stripLeadingZeros (brownLazyRep n))
    rwa [hno]
  · change stripLeadingZeros x = stripLeadingZeros y
    have hnx := noLeadingZero_stripLeadingZeros x
    have hny := noLeadingZero_stripLeadingZeros y
    have hxy' : fibVal (stripLeadingZeros x) = fibVal (stripLeadingZeros y) := by
      simpa using hxy
    have hdx : HasNoDoubleZero (stripLeadingZeros x) := hx
    have hdy : HasNoDoubleZero (stripLeadingZeros y) := hy
    generalize stripLeadingZeros x = u at hnx hxy' hdx
    generalize stripLeadingZeros y = v at hny hxy' hdy
    rcases (noLeadingZero_iff_nil_or_cons_true u).mp hnx with rfl | ⟨u', rfl⟩ <;>
      rcases (noLeadingZero_iff_nil_or_cons_true v).mp hny with rfl | ⟨v', rfl⟩
    · rfl
    · exfalso
      have hpos : 0 < Nat.fib (v'.length + 2) := Nat.fib_pos.mpr (by omega)
      simp only [fibVal_nil, fibVal_cons_true] at hxy'
      omega
    · exfalso
      have hpos : 0 < Nat.fib (u'.length + 2) := Nat.fib_pos.mpr (by omega)
      simp only [fibVal_nil, fibVal_cons_true] at hxy'
      omega
    · have hzk_u : IsZeckendorfWord (flipBits u') :=
        (hasNoDoubleZero_iff_isZeckendorfWord_flipBits u').mp
          ((hasNoDoubleZero_cons_true u').mp hdx)
      have hzk_v : IsZeckendorfWord (flipBits v') :=
        (hasNoDoubleZero_iff_isZeckendorfWord_flipBits v').mp
          ((hasNoDoubleZero_cons_true v').mp hdy)
      have hsum_u := fibVal_add_fibVal_flipBits (true :: u')
      have hsum_v := fibVal_add_fibVal_flipBits (true :: v')
      simp only [flipBits_cons, Bool.not_true, fibVal_cons_false, List.length_cons] at hsum_u hsum_v
      have hlt_u : fibVal (flipBits u') < Nat.fib (u'.length + 2) := by
        simpa [length_flipBits] using fibVal_lt_fib_of_isZeckendorfWord hzk_u
      have hlt_v : fibVal (flipBits v') < Nat.fib (v'.length + 2) := by
        simpa [length_flipBits] using fibVal_lt_fib_of_isZeckendorfWord hzk_v
      have hfib_u : Nat.fib (u'.length + 1 + 3) =
          Nat.fib (u'.length + 2) + Nat.fib (u'.length + 3) := by
        have heq : u'.length + 1 + 3 = (u'.length + 2) + 2 := by omega
        rw [heq, Nat.fib_add_two]
      have hfib_u4 : Nat.fib (u'.length + 4) = Nat.fib (u'.length + 1 + 3) := rfl
      have hfib_v : Nat.fib (v'.length + 1 + 3) =
          Nat.fib (v'.length + 2) + Nat.fib (v'.length + 3) := by
        have heq : v'.length + 1 + 3 = (v'.length + 2) + 2 := by omega
        rw [heq, Nat.fib_add_two]
      have hfib_v4 : Nat.fib (v'.length + 4) = Nat.fib (v'.length + 1 + 3) := rfl
      have hlen : u'.length = v'.length := by
        have hgu : Nat.greatestFib (fibVal (true :: u') + 1) = u'.length + 3 := by
          have h1 : u'.length + 3 ≤ Nat.greatestFib (fibVal (true :: u') + 1) :=
            Nat.le_greatestFib.mpr (by omega)
          have h2 : Nat.greatestFib (fibVal (true :: u') + 1) < u'.length + 4 :=
            Nat.greatestFib_lt.mpr (by omega)
          omega
        have hgv : Nat.greatestFib (fibVal (true :: v') + 1) = v'.length + 3 := by
          have h1 : v'.length + 3 ≤ Nat.greatestFib (fibVal (true :: v') + 1) :=
            Nat.le_greatestFib.mpr (by omega)
          have h2 : Nat.greatestFib (fibVal (true :: v') + 1) < v'.length + 4 :=
            Nat.greatestFib_lt.mpr (by omega)
          omega
        rw [hxy'] at hgu
        omega
      have hflip_val : fibVal (flipBits u') = fibVal (flipBits v') := by
        rw [hlen, hxy'] at hsum_u
        omega
      have hflip_eq : flipBits u' = flipBits v' :=
        (equalUpToLeadingZeros_iff_eq_of_length_eq (by simp [hlen])).mp
          (isPerfectNat_zeckendorf.2 _ hzk_u _ hzk_v hflip_val)
      have hu'_eq : u' = v' := by
        have := congrArg flipBits hflip_eq
        simpa using this
      rw [hu'_eq]

/-- Verification of Table 1 (`main.tex:166-167`) for greedy and lazy representations of
representative values `0, 3, 5, 6, 11`. -/
theorem table1_greedy_and_lazy :
    zeckendorfWord 0 = [] ∧ brownLazyRep 0 = [] ∧
    zeckendorfWord 3 = [true, false, false] ∧ brownLazyRep 3 = [true, true] ∧
    zeckendorfWord 5 = [true, false, false, false] ∧ brownLazyRep 5 = [true, true, false] ∧
    zeckendorfWord 6 = [true, false, false, true] ∧ brownLazyRep 6 = [true, true, true] ∧
    zeckendorfWord 11 = [true, false, true, false, false] ∧
      brownLazyRep 11 = [true, true, true, true] := by
  have hzk : ∀ (n : ℕ) (w : List Bool),
      NoLeadingZero w → IsZeckendorfWord w → fibVal w = n → zeckendorfWord n = w := by
    intro n w hno hzk hfv
    have heq := isPerfectNat_zeckendorf.2 (zeckendorfWord n) (isZeckendorfWord_zeckendorfWord n)
      w hzk (by rw [fibVal_zeckendorfWord, hfv])
    change stripLeadingZeros (zeckendorfWord n) = stripLeadingZeros w at heq
    rwa [noLeadingZero_zeckendorfWord n, hno] at heq
  have hlz : ∀ (n : ℕ) (w : List Bool),
      NoLeadingZero w → HasNoDoubleZero w → fibVal w = n → brownLazyRep n = w := by
    intro n w hno hndz hfv
    have ⟨hno', hndz', hfv'⟩ := brownLazyRep_spec n
    have heq := isPerfectNat_brownLazy.2 (brownLazyRep n) (by change HasNoDoubleZero _; rwa [hno'])
      w (by change HasNoDoubleZero _; rwa [hno]) (by rw [hfv', hfv])
    change stripLeadingZeros (brownLazyRep n) = stripLeadingZeros w at heq
    rwa [hno', hno] at heq
  refine ⟨hzk 0 _ rfl (by decide) rfl, hlz 0 _ rfl (by decide) rfl,
    hzk 3 _ rfl (by decide) (by decide), hlz 3 _ rfl (by decide) (by decide),
    hzk 5 _ rfl (by decide) (by decide), hlz 5 _ rfl (by decide) (by decide),
    hzk 6 _ rfl (by decide) (by decide), hlz 6 _ rfl (by decide) (by decide),
    hzk 11 _ rfl (by decide) (by decide), hlz 11 _ rfl (by decide) (by decide)⟩

end Papers.arxiv_2309_02765
