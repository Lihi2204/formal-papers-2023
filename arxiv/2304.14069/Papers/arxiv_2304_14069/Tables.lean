module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Counting
   unate and balanced monotone Boolean functions", arXiv:2304.14069 (v1),
   https://arxiv.org/abs/2304.14069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14069.Defs

import Papers.arxiv_2304_14069.BinomialTransform
import Papers.arxiv_2304_14069.Concatenation
import Papers.arxiv_2304_14069.VariableEquivalence
import Papers.arxiv_2304_14069.UnateSignature
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Numerical Tables (Tables 1–7) and Exact Small-$n$ Counts

Formalizes exact small-arity counts ($n \le 4$ for function counts and monotone/balanced-monotone
equivalence classes; $n \le 3$ for unate/balanced-unate equivalence classes) via a verified
bitmask enumeration bridge, together with the exact reduction derivations of the remaining entries
in Tables 1–7 of Biswas and Sarkar (`arXiv:2304.14069v1`).

## Main declarations

- `Papers.arxiv_2304_14069.countM_three`, `Papers.arxiv_2304_14069.ndCountM_three`,
  `Papers.arxiv_2304_14069.countM_four`, `Papers.arxiv_2304_14069.ndCountM_four`:
  unconditional Dedekind and non-degenerate monotone counts for $n = 3, 4$.
- `Papers.arxiv_2304_14069.countBM_three`, `Papers.arxiv_2304_14069.ndCountBM_three`,
  `Papers.arxiv_2304_14069.countBM_four`, `Papers.arxiv_2304_14069.ndCountBM_four`,
  `Papers.arxiv_2304_14069.table1_bm_small`,
  `Papers.arxiv_2304_14069.table1_ndCountBM_of_countBM`: Table 1 (`main.tex:519-536`).
- `Papers.arxiv_2304_14069.countU_three`, `Papers.arxiv_2304_14069.ndCountU_three`,
  `Papers.arxiv_2304_14069.countU_four`, `Papers.arxiv_2304_14069.ndCountU_four`,
  `Papers.arxiv_2304_14069.table2_unate_small`,
  `Papers.arxiv_2304_14069.table2_unate_of_dedekind`: Table 2 (`main.tex:547-566`).
- `Papers.arxiv_2304_14069.countBU_three`, `Papers.arxiv_2304_14069.ndCountBU_three`,
  `Papers.arxiv_2304_14069.countBU_four`, `Papers.arxiv_2304_14069.ndCountBU_four`,
  `Papers.arxiv_2304_14069.table3_balUnate_small`,
  `Papers.arxiv_2304_14069.table3_balUnate_of_countBM`: Table 3 (`main.tex:573-590`).
- `Papers.arxiv_2304_14069.equivCountM_three`, `Papers.arxiv_2304_14069.ndEquivCountM_three`,
  `Papers.arxiv_2304_14069.equivCountM_four`, `Papers.arxiv_2304_14069.ndEquivCountM_four`,
  `Papers.arxiv_2304_14069.table4_ndEquivCountM_small`,
  `Papers.arxiv_2304_14069.table4_ndEquivCountM_of_equivCountM`: Table 4 (`main.tex:632-651`).
- `Papers.arxiv_2304_14069.equivCountBM_three`, `Papers.arxiv_2304_14069.ndEquivCountBM_three`,
  `Papers.arxiv_2304_14069.equivCountBM_four`, `Papers.arxiv_2304_14069.ndEquivCountBM_four`,
  `Papers.arxiv_2304_14069.table5_bm_equiv_small`,
  `Papers.arxiv_2304_14069.table5_ndEquivCountBM_of_equivCountBM`: Table 5 (`main.tex:665-682`).
- `Papers.arxiv_2304_14069.equivCountU_three`, `Papers.arxiv_2304_14069.ndEquivCountU_three`,
  `Papers.arxiv_2304_14069.table6_u_equiv_small`,
  `Papers.arxiv_2304_14069.table6_ndEquivCountU_of_equivCountU`: Table 6 (`main.tex:753-769`).
- `Papers.arxiv_2304_14069.equivCountBU_three`, `Papers.arxiv_2304_14069.ndEquivCountBU_three`,
  `Papers.arxiv_2304_14069.ndEquivCountBU_three_lt`,
  `Papers.arxiv_2304_14069.table7_bu_equiv_small`,
  `Papers.arxiv_2304_14069.table7_ndEquivCountBU_of_equivCountBU`: Table 7 (`main.tex:776-792`).

## Source correspondence

`main.tex` (`arXiv:2304.14069v1`):

- Table 1 (`main.tex:519-536`): `table1_bm_small`, `table1_ndCountBM_of_countBM`.
- Table 2 (`main.tex:538-566`): `table2_unate_small`, `table2_unate_of_dedekind`.
- Table 3 (`main.tex:568-590`): `table3_balUnate_small`, `table3_balUnate_of_countBM`.
- Table 4 (`main.tex:628-651`): `table4_ndEquivCountM_small`, `table4_ndEquivCountM_of_equivCountM`.
- Table 5 (`main.tex:653-682`): `table5_bm_equiv_small`, `table5_ndEquivCountBM_of_equivCountBM`.
- Table 6 (`main.tex:746-769`): `table6_u_equiv_small`, `table6_ndEquivCountU_of_equivCountU`.
- Table 7 (`main.tex:771-792`): `table7_bu_equiv_small`, `table7_ndEquivCountBU_of_equivCountBU`.
- Proposition 10 strictness (`main.tex:465`): `ndEquivCountBU_three_lt`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_14069

open BooleanFunction

/-! ### Bitmask Representation and Computable Enumeration Bridge -/

private def cubeIdx : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + cubeIdx n (Fin.tail x)

private def idxToCube : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => fun i ↦ i.elim0
  | n + 1, k => Fin.cons (decide (2 ^ n ≤ k)) (idxToCube n (k % 2 ^ n))

private lemma cubeIdx_lt : ∀ (n : ℕ) (x : Fin n → Bool), cubeIdx n x < 2 ^ n
  | 0, _ => by simp [cubeIdx]
  | n + 1, x => by
    have htail := cubeIdx_lt n (Fin.tail x)
    cases hx : x 0 <;> simp [cubeIdx, hx, Nat.pow_succ, mul_two] <;> omega

private lemma cubeIdx_idxToCube :
    ∀ (n k : ℕ), k < 2 ^ n → cubeIdx n (idxToCube n k) = k
  | 0, k, hk => by simp at hk; simp [cubeIdx, hk]
  | n + 1, k, hk => by
    have hmod : k % 2 ^ n < 2 ^ n := Nat.mod_lt k (Nat.two_pow_pos n)
    have ih := cubeIdx_idxToCube n (k % 2 ^ n) hmod
    simp only [cubeIdx, idxToCube, Fin.cons_zero, Fin.tail_cons, ih]
    by_cases hle : 2 ^ n ≤ k
    · have hk' : k < 2 ^ n + 2 ^ n := by simpa [Nat.pow_succ, mul_two] using hk
      have hmod_eq : k % 2 ^ n = k - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      simp [hle, hmod_eq]
    · have hlt : k < 2 ^ n := Nat.lt_of_not_ge hle
      simp [hle, Nat.mod_eq_of_lt hlt]

private lemma idxToCube_cubeIdx :
    ∀ (n : ℕ) (x : Fin n → Bool), idxToCube n (cubeIdx n x) = x
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, x => by
    have htail_lt := cubeIdx_lt n (Fin.tail x)
    have ih := idxToCube_cubeIdx n (Fin.tail x)
    simp only [cubeIdx, idxToCube]
    by_cases hx : x 0 = true
    · simp only [hx, ↓reduceIte]
      have hge : 2 ^ n ≤ 2 ^ n + cubeIdx n (Fin.tail x) := Nat.le_add_right _ _
      have hmod : (2 ^ n + cubeIdx n (Fin.tail x)) % 2 ^ n = cubeIdx n (Fin.tail x) := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt htail_lt]
      simp only [hge, decide_true, hmod, ih]
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hx]
      · rfl
    · have hxf : x 0 = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.not_le_of_lt htail_lt,
        decide_false, Nat.mod_eq_of_lt htail_lt, ih]
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hxf]
      · rfl

private def evalMask (n m : ℕ) (x : Fin n → Bool) : Bool :=
  m.testBit (cubeIdx n x)

private lemma evalMask_injOn {n m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ (2 ^ n)) (hm₂ : m₂ < 2 ^ (2 ^ n))
    (heq : evalMask n m₁ = evalMask n m₂) : m₁ = m₂ := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 2 ^ n
  · have hfun := congr_fun heq (idxToCube n k)
    simpa [evalMask, cubeIdx_idxToCube n k hk] using hfun
  · have hge : 2 ^ n ≤ k := Nat.le_of_not_lt hk
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by norm_num) hge)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by norm_num) hge))]

private lemma testBit_add_two_pow_of_lt {a k j : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit j = if j = k then true else a.testBit j := by
  by_cases hjk : j = k
  · subst hjk
    have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · by_cases hlt : j < k
    · have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      have h2 : 2 ∣ 2 ^ (k - j) := by
        obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
        rw [hd, Nat.pow_succ]; exact dvd_mul_left 2 _
      have hdiv : (a + 2 ^ k) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      obtain ⟨t, ht⟩ := h2
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, ht, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.add_mul_mod_self_left, hjk, ↓reduceIte]
    · have hge : k + 1 ≤ j := by omega
      have hlt_a : a < 2 ^ j := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hlt_sum : a + 2 ^ k < 2 ^ j := by
        have h1 : a + 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ, mul_two]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hge)
      rw [Nat.testBit_lt_two_pow hlt_a, Nat.testBit_lt_two_pow hlt_sum]
      simp [hjk]

private def maskOfFunAux : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, p => maskOfFunAux k p + if p k then 2 ^ k else 0

private lemma maskOfFunAux_lt : ∀ (k : ℕ) (p : ℕ → Bool), maskOfFunAux k p < 2 ^ k
  | 0, _ => by simp [maskOfFunAux]
  | k + 1, p => by
    have ih := maskOfFunAux_lt k p
    simp only [maskOfFunAux, Nat.pow_succ, mul_two]
    split_ifs <;> omega

private lemma testBit_maskOfFunAux :
    ∀ (k j : ℕ) (p : ℕ → Bool),
      (maskOfFunAux k p).testBit j = (decide (j < k) && p j)
  | 0, j, _ => by simp [maskOfFunAux]
  | k + 1, j, p => by
    have ih := testBit_maskOfFunAux k j p
    have hlt := maskOfFunAux_lt k p
    simp only [maskOfFunAux]
    by_cases hpk : p k = true
    · simp only [hpk, ↓reduceIte, testBit_add_two_pow_of_lt hlt, ih]
      by_cases hjk : j = k
      · subst hjk; simp [hpk]
      · have hiff : j < k + 1 ↔ j < k := by omega
        simp [hjk, hiff]
    · have hpf : p k = false := Bool.eq_false_iff.mpr hpk
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hjk : j = k
      · subst hjk; simp [hpf]
      · have hiff : j < k + 1 ↔ j < k := by omega
        simp [hiff]

private def maskOfFun (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  maskOfFunAux (2 ^ n) (fun k ↦ f (idxToCube n k))

private lemma maskOfFun_lt (n : ℕ) (f : (Fin n → Bool) → Bool) :
    maskOfFun n f < 2 ^ (2 ^ n) :=
  maskOfFunAux_lt (2 ^ n) _

private lemma evalMask_maskOfFun (n : ℕ) (f : (Fin n → Bool) → Bool) :
    evalMask n (maskOfFun n f) = f := by
  ext x; simp [evalMask, maskOfFun, testBit_maskOfFunAux, cubeIdx_lt, idxToCube_cubeIdx]

private lemma evalMask_le_iff {n m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ (2 ^ n)) (hm₂ : m₂ < 2 ^ (2 ^ n)) :
    evalMask n m₁ ≤ evalMask n m₂ ↔ (m₁ &&& m₂ == m₁) = true := by
  constructor
  · intro hle
    refine beq_iff_eq.mpr (Nat.eq_of_testBit_eq fun k ↦ ?_)
    rw [Nat.testBit_and]
    by_cases hk : k < 2 ^ n
    · have hk' := hle (idxToCube n k)
      simp only [evalMask, cubeIdx_idxToCube n k hk] at hk'
      cases h1 : m₁.testBit k <;> cases h2 : m₂.testBit k
      · rfl
      · rfl
      · rw [h1, h2] at hk'
        exact absurd (hk' rfl) Bool.false_ne_true
      · rfl
    · have hge : 2 ^ n ≤ k := Nat.le_of_not_lt hk
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by norm_num) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by norm_num) hge)),
        Bool.and_self]
  · intro hbeq x
    have hand : m₁ &&& m₂ = m₁ := beq_iff_eq.mp hbeq
    have hb := congrArg (fun t ↦ t.testBit (cubeIdx n x)) hand
    rw [Nat.testBit_and] at hb
    simp only [evalMask]
    cases h1 : m₁.testBit (cubeIdx n x) <;> cases h2 : m₂.testBit (cubeIdx n x)
    · exact le_rfl
    · exact Bool.false_le _
    · simp [h1, h2] at hb
    · exact le_rfl

private lemma concatMask_lt {n g h : ℕ} (hg : g < 2 ^ (2 ^ n)) (hh : h < 2 ^ (2 ^ n)) :
    g ||| (h <<< (2 ^ n)) < 2 ^ (2 ^ (n + 1)) := by
  have hshift : h <<< (2 ^ n) < 2 ^ (2 ^ (n + 1)) := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ, mul_two, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos (2 ^ n))
  have hg' : g < 2 ^ (2 ^ (n + 1)) :=
    lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pow_succ]; omega))
  exact Nat.or_lt_two_pow hg' hshift

private lemma evalMask_concat {n g h : ℕ} (hg : g < 2 ^ (2 ^ n)) :
    evalMask (n + 1) (g ||| (h <<< (2 ^ n))) = concatFun (evalMask n g) (evalMask n h) := by
  ext x
  simp only [evalMask, cubeIdx, concatFun_apply, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases hx : x 0
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hlt := cubeIdx_lt n (Fin.tail x)
    simp [Nat.not_le_of_lt hlt]
  · simp only [↓reduceIte]
    have hge : 2 ^ n ≤ 2 ^ n + cubeIdx n (Fin.tail x) := Nat.le_add_right _ _
    have hg0 : g.testBit (2 ^ n + cubeIdx n (Fin.tail x)) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) hge))
    simp [hg0, hge]

private def popCountBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => popCountBits k m + if m.testBit k then 1 else 0

private lemma popCountBits_eq_sum :
    ∀ (k m : ℕ), popCountBits k m = ∑ j ∈ Finset.range k, if m.testBit j then 1 else 0
  | 0, _ => by simp [popCountBits]
  | k + 1, m => by
    rw [popCountBits, popCountBits_eq_sum k m, Finset.sum_range_succ]

private lemma wt_evalMask (n m : ℕ) : wt (evalMask n m) = popCountBits (2 ^ n) m := by
  rw [wt_def, boolSupport_def, popCountBits_eq_sum]
  have e : {x : Fin n → Bool // evalMask n m x = true} ≃
      {k : ℕ // k ∈ Finset.range (2 ^ n) ∧ m.testBit k = true} :=
    { toFun := fun x ↦ ⟨cubeIdx n x.1, Finset.mem_range.mpr (cubeIdx_lt n x.1), x.2⟩
      invFun := fun k ↦ ⟨idxToCube n k.1, by
        simpa [evalMask, cubeIdx_idxToCube n k.1 (Finset.mem_range.mp k.2.1)] using k.2.2⟩
      left_inv := fun x ↦ Subtype.ext (idxToCube_cubeIdx n x.1)
      right_inv := fun k ↦ Subtype.ext (cubeIdx_idxToCube n k.1 (Finset.mem_range.mp k.2.1)) }
  have hcard : (Finset.univ.filter (fun x : Fin n → Bool ↦ evalMask n m x = true)).card =
      ((Finset.range (2 ^ n)).filter (fun k ↦ m.testBit k = true)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact (Equiv.subtypeEquivRight (by simp)).trans
      (e.trans (Equiv.subtypeEquivRight (by simp)))
  rw [hcard, Finset.card_filter]

/-! ### Computable Monotone and Balanced-Monotone Enumerators -/

private def genMonotoneMask : ℕ → List ℕ
  | 0 => [0, 1]
  | n + 1 =>
    let prev := genMonotoneMask n
    prev.flatMap fun g ↦
      (prev.filter fun h ↦ g &&& h == g).map fun h ↦ g ||| (h <<< (2 ^ n))

private lemma mem_genMonotoneMask_lt :
    ∀ {n m : ℕ}, m ∈ genMonotoneMask n → m < 2 ^ (2 ^ n)
  | 0, m, hm => by
    simp only [genMonotoneMask, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> norm_num
  | n + 1, m, hm => by
    simp only [genMonotoneMask, List.mem_flatMap, List.mem_map, List.mem_filter] at hm
    rcases hm with ⟨g, hg, h, ⟨hh, _⟩, rfl⟩
    exact concatMask_lt (mem_genMonotoneMask_lt hg) (mem_genMonotoneMask_lt hh)

private lemma genMonotoneMask_iff_monotone :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      (∃ m ∈ genMonotoneMask n, evalMask n m = f) ↔ Monotone f
  | 0, f => by
    constructor
    · rintro ⟨_, _, rfl⟩; exact monotone_zero _
    · intro _
      cases hf0 : f (fun _ ↦ false)
      · refine ⟨0, by simp [genMonotoneMask], ?_⟩
        ext x; simp [evalMask, hf0, show x = (fun _ ↦ false) from funext fun i ↦ i.elim0]
      · refine ⟨1, by simp [genMonotoneMask], ?_⟩
        ext x
        have hx : x = (fun _ ↦ false) := funext fun i ↦ i.elim0
        simp [evalMask, cubeIdx, hx, hf0]
  | n + 1, f => by
    constructor
    · rintro ⟨m, hm, rfl⟩
      simp only [genMonotoneMask, List.mem_flatMap, List.mem_map, List.mem_filter] at hm
      rcases hm with ⟨g, hg, h, ⟨hh, hle⟩, rfl⟩
      rw [evalMask_concat (mem_genMonotoneMask_lt hg), monotone_concatFun_iff]
      refine ⟨(genMonotoneMask_iff_monotone).mp ⟨g, hg, rfl⟩,
        (genMonotoneMask_iff_monotone).mp ⟨h, hh, rfl⟩,
        (evalMask_le_iff (mem_genMonotoneMask_lt hg) (mem_genMonotoneMask_lt hh)).mpr hle⟩
    · intro hf
      rw [← concatFun_eta f, monotone_concatFun_iff] at hf
      rcases hf with ⟨hg, hh, hgh⟩
      obtain ⟨mg, hmg, hgeq⟩ := (genMonotoneMask_iff_monotone).mpr hg
      obtain ⟨mh, hmh, hheq⟩ := (genMonotoneMask_iff_monotone).mpr hh
      have hle : (mg &&& mh == mg) = true :=
        (evalMask_le_iff (mem_genMonotoneMask_lt hmg) (mem_genMonotoneMask_lt hmh)).mp
          (by simpa [hgeq, hheq] using hgh)
      refine ⟨mg ||| (mh <<< (2 ^ n)), ?_, ?_⟩
      · simp only [genMonotoneMask, List.mem_flatMap, List.mem_map, List.mem_filter]
        exact ⟨mg, hmg, mh, ⟨hmh, hle⟩, rfl⟩
      · rw [evalMask_concat (mem_genMonotoneMask_lt hmg), hgeq, hheq, concatFun_eta]

private lemma concatMask_injOn {n g₁ h₁ g₂ h₂ : ℕ}
    (hg₁ : g₁ < 2 ^ (2 ^ n)) (hh₁ : h₁ < 2 ^ (2 ^ n))
    (hg₂ : g₂ < 2 ^ (2 ^ n)) (hh₂ : h₂ < 2 ^ (2 ^ n))
    (heq : g₁ ||| (h₁ <<< (2 ^ n)) = g₂ ||| (h₂ <<< (2 ^ n))) :
    g₁ = g₂ ∧ h₁ = h₂ := by
  have hfun := congrArg (evalMask (n + 1)) heq
  rw [evalMask_concat hg₁, evalMask_concat hg₂, concatFun_inj] at hfun
  exact ⟨evalMask_injOn hg₁ hg₂ hfun.1, evalMask_injOn hh₁ hh₂ hfun.2⟩

private lemma genMonotoneMask_nodup : ∀ (n : ℕ), (genMonotoneMask n).Nodup
  | 0 => by simp [genMonotoneMask]
  | n + 1 => by
    have hprev := genMonotoneMask_nodup n
    rw [genMonotoneMask, List.nodup_flatMap]
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · refine ((hprev.filter _).map_on fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
      exact (concatMask_injOn (mem_genMonotoneMask_lt hg)
        (mem_genMonotoneMask_lt (List.mem_filter.mp hh₁).1) (mem_genMonotoneMask_lt hg)
        (mem_genMonotoneMask_lt (List.mem_filter.mp hh₂).1) heq).2
    · refine hprev.pairwise_of_forall_ne fun g₁ hg₁ g₂ hg₂ hne m hm₁ hm₂ ↦ ?_
      simp only [List.mem_map, List.mem_filter] at hm₁ hm₂
      rcases hm₁ with ⟨h₁, ⟨hh₁, _⟩, rfl⟩
      rcases hm₂ with ⟨h₂, ⟨hh₂, _⟩, heq⟩
      exact hne (concatMask_injOn (mem_genMonotoneMask_lt hg₁) (mem_genMonotoneMask_lt hh₁)
        (mem_genMonotoneMask_lt hg₂) (mem_genMonotoneMask_lt hh₂) heq.symm).1

private lemma propCount_eq_maskList_length {P : BoolProperty} {n : ℕ}
    {masks : List ℕ} (hnd : masks.Nodup)
    (hlt : ∀ m ∈ masks, m < 2 ^ (2 ^ n))
    (hiff : ∀ f : (Fin n → Bool) → Bool, (∃ m ∈ masks, evalMask n m = f) ↔ f ∈ P n) :
    propCount P n = masks.length := by
  have hbij : {m : ℕ // m ∈ masks} ≃ {f : (Fin n → Bool) → Bool // f ∈ P n} :=
    Equiv.ofBijective
      (fun m ↦ ⟨evalMask n m.1, (hiff _).mp ⟨m.1, m.2, rfl⟩⟩)
      ⟨fun m₁ m₂ h ↦ Subtype.ext (evalMask_injOn (hlt m₁.1 m₁.2) (hlt m₂.1 m₂.2)
          (congrArg Subtype.val h)),
        fun f ↦ by
          obtain ⟨m, hm, hm_eq⟩ := (hiff f.1).mpr f.2
          exact ⟨⟨m, hm⟩, Subtype.ext hm_eq⟩⟩
  rw [propCount_def, ← Nat.card_congr hbij, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype masks.toFinset (fun _ ↦ List.mem_toFinset),
    List.toFinset_card_of_nodup hnd]

private lemma countM_eq_genMonotoneMask_length (n : ℕ) :
    countM n = (genMonotoneMask n).length := by
  rw [countM_def]
  exact propCount_eq_maskList_length (genMonotoneMask_nodup n)
    (fun _ hm ↦ mem_genMonotoneMask_lt hm)
    (fun _ ↦ by simpa [mem_propMonotone_iff] using genMonotoneMask_iff_monotone)

private lemma countM_succ_eq_sum_filter_length (n : ℕ) :
    countM (n + 1) =
      ((genMonotoneMask n).map fun g ↦
        ((genMonotoneMask n).filter fun h ↦ g &&& h == g).length).sum := by
  rw [countM_eq_genMonotoneMask_length, genMonotoneMask]
  simp [List.length_flatMap]

private def genBalancedMonotoneMask (n : ℕ) : List ℕ :=
  (genMonotoneMask n).filter fun m ↦ 2 * popCountBits (2 ^ n) m == 2 ^ n

private lemma countBM_eq_genBalancedMonotoneMask_length (n : ℕ) :
    countBM n = (genBalancedMonotoneMask n).length := by
  rw [countBM_def]
  refine propCount_eq_maskList_length ((genMonotoneMask_nodup n).filter _)
    (fun m hm ↦ mem_genMonotoneMask_lt (List.mem_filter.mp hm).1) fun f ↦ ?_
  simp only [genBalancedMonotoneMask, List.mem_filter, beq_iff_eq, mem_propBalancedMonotone_iff]
  constructor
  · rintro ⟨m, ⟨hm, hbal⟩, rfl⟩
    refine ⟨?_, genMonotoneMask_iff_monotone.mp ⟨m, hm, rfl⟩⟩
    rw [isBalanced_iff_two_mul_wt, wt_evalMask]
    exact hbal
  · rintro ⟨hbal, hmono⟩
    obtain ⟨m, hm, rfl⟩ := genMonotoneMask_iff_monotone.mpr hmono
    refine ⟨m, ⟨hm, ?_⟩, rfl⟩
    rw [isBalanced_iff_two_mul_wt, wt_evalMask] at hbal
    exact hbal

/-! ### Computable Equivalence-Class Counting via Sorted Orbit Representatives -/

private def permTable (n : ℕ) (p : Fin n → Fin n) : List ℕ :=
  (List.range (2 ^ n)).map fun k ↦ cubeIdx n (idxToCube n k ∘ p)

private def applyPermTabAux : ℕ → List ℕ → ℕ → ℕ → ℕ
  | _, [], _, acc => acc
  | k, idx :: rest, m, acc =>
    applyPermTabAux (k + 1) rest m (if m.testBit idx then acc + 2 ^ k else acc)

private def applyPermTab (tab : List ℕ) (m : ℕ) : ℕ :=
  applyPermTabAux 0 tab m 0

private lemma applyPermTabAux_lt (m : ℕ) :
    ∀ (k : ℕ) (tab : List ℕ) (acc : ℕ), acc < 2 ^ k →
      applyPermTabAux k tab m acc < 2 ^ (k + tab.length)
  | k, [], acc, hacc => by simpa [applyPermTabAux] using hacc
  | k, idx :: rest, acc, hacc => by
    have hacc' : (if m.testBit idx then acc + 2 ^ k else acc) < 2 ^ (k + 1) := by
      rw [Nat.pow_succ, mul_two]; split_ifs <;> omega
    have ih := applyPermTabAux_lt m (k + 1) rest _ hacc'
    simpa [applyPermTabAux, Nat.add_assoc, Nat.add_comm 1 rest.length] using ih

private lemma testBit_applyPermTabAux (m : ℕ) :
    ∀ (k : ℕ) (tab : List ℕ) (acc j : ℕ), acc < 2 ^ k →
      (applyPermTabAux k tab m acc).testBit j =
        if j < k then acc.testBit j
        else if j < k + tab.length then m.testBit (tab.getD (j - k) 0)
        else false
  | k, [], acc, j, hacc => by
    simp only [applyPermTabAux, List.length_nil, add_zero]
    by_cases hjk : j < k
    · simp [hjk]
    · have hge : k ≤ j := Nat.le_of_not_lt hjk
      have hlt : acc < 2 ^ j := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) hge)
      simp [hjk, Nat.testBit_lt_two_pow hlt]
  | k, idx :: rest, acc, j, hacc => by
    let acc' := if m.testBit idx then acc + 2 ^ k else acc
    have hacc' : acc' < 2 ^ (k + 1) := by
      dsimp [acc']; rw [Nat.pow_succ, mul_two]; split_ifs <;> omega
    have ih := testBit_applyPermTabAux m (k + 1) rest acc' j hacc'
    simp only [applyPermTabAux, List.length_cons]
    change (applyPermTabAux (k + 1) rest m acc').testBit j = _
    rw [ih]
    by_cases hjk : j < k
    · have hjk1 : j < k + 1 := by omega
      have hacc'_bit : acc'.testBit j = acc.testBit j := by
        dsimp [acc']; split_ifs
        · rw [testBit_add_two_pow_of_lt hacc]; simp [Nat.ne_of_lt hjk]
        · rfl
      simp [hjk, hjk1, hacc'_bit]
    · by_cases hjeq : j = k
      · subst hjeq
        have hlt1 : j < j + 1 := Nat.lt_succ_self j
        have hlt2 : j < j + (rest.length + 1) := by omega
        have hacc'_bit : acc'.testBit j = m.testBit idx := by
          dsimp [acc']; cases hbit : m.testBit idx
          · simp [Nat.testBit_lt_two_pow hacc]
          · simp [testBit_add_two_pow_of_lt hacc]
        simp [hlt1, hlt2, hacc'_bit]
      · have hgt : ¬ (j < k + 1) := by omega
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        have hlen1 : k + 1 + rest.length = k + (rest.length + 1) := by omega
        simp [hjk, hgt, hsub, hlen1]

private lemma applyPermTab_lt {n : ℕ} (π : Fin n → Fin n) (m : ℕ) :
    applyPermTab (permTable n π) m < 2 ^ (2 ^ n) := by
  have hlt := applyPermTabAux_lt m 0 (permTable n π) 0 (by norm_num)
  simpa [applyPermTab, permTable] using hlt

private lemma evalMask_applyPermTab {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) :
    evalMask n (applyPermTab (permTable n π) m) = permVars π (evalMask n m) := by
  ext x
  have h0 : (0 : ℕ) < 2 ^ 0 := by norm_num
  have ht := testBit_applyPermTabAux m 0 (permTable n π) 0 (cubeIdx n x) h0
  have hlt : cubeIdx n x < 2 ^ n := cubeIdx_lt n x
  simp only [permTable, List.length_map, List.length_range, zero_add,
    Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hlt] at ht
  simp only [evalMask, permVars_apply, applyPermTab, permTable]
  rw [ht]
  have hget : ((List.range (2 ^ n)).map (fun k ↦ cubeIdx n (idxToCube n k ∘ π))).getD
      (cubeIdx n x) 0 = cubeIdx n (x ∘ π) := by
    have hidx : cubeIdx n x < ((List.range (2 ^ n)).map
        (fun k ↦ cubeIdx n (idxToCube n k ∘ π))).length := by simp [hlt]
    rw [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      List.getElem_map, List.getElem_range, idxToCube_cubeIdx]
  rw [hget]

private lemma foldl_min_le :
    ∀ (L : List ℕ) (a : ℕ), L.foldl min a ≤ a
  | [], _ => le_rfl
  | b :: L, a => le_trans (foldl_min_le L (min a b)) (min_le_left a b)

private lemma foldl_min_le_mem :
    ∀ (L : List ℕ) (a : ℕ) {x : ℕ}, x ∈ L → L.foldl min a ≤ x
  | [], _, _, hx => by simp at hx
  | b :: L, a, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (foldl_min_le L (min a x)) (min_le_right a x)
    · exact foldl_min_le_mem L (min a b) hx

private lemma foldl_min_mem_of_mem :
    ∀ (L : List ℕ) {a : ℕ}, a ∈ L → L.foldl min a ∈ L
  | [], _, ha => by simp at ha
  | b :: L, a, ha => by
    have hstep : ∀ (R : List ℕ) (x : ℕ), R.foldl min x = x ∨ R.foldl min x ∈ R := by
      intro R
      induction R with
      | nil => intro x; left; rfl
      | cons c R ihR =>
        intro x
        rcases ihR (min x c) with h | h
        · rw [List.foldl_cons, h]
          by_cases hxc : x ≤ c
          · left; exact min_eq_left hxc
          · right; simp [min_eq_right (le_of_not_ge hxc)]
        · right; simp [List.foldl_cons, h]
    rcases hstep L (min a b) with h | h
    · rw [List.foldl_cons, h]
      by_cases hab : a ≤ b
      · rwa [min_eq_left hab]
      · rw [min_eq_right (le_of_not_ge hab)]; simp
    · rw [List.foldl_cons]; exact List.mem_cons_of_mem b h

private def canonOrbit (tabs : List (List ℕ)) (m : ℕ) : ℕ :=
  (tabs.map (fun t ↦ applyPermTab t m)).foldl min m

private lemma canonOrbit_eq_iff {n : ℕ} {perms : List (Fin n → Fin n)}
    (hcover : ∀ π : Equiv.Perm (Fin n), (fun i ↦ π i) ∈ perms)
    (hperm : ∀ p ∈ perms, ∃ π : Equiv.Perm (Fin n), (fun i ↦ π i) = p)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ (2 ^ n)) (hm₂ : m₂ < 2 ^ (2 ^ n)) :
    canonOrbit (perms.map (permTable n)) m₁ = canonOrbit (perms.map (permTable n)) m₂ ↔
      VarsEquiv (evalMask n m₁) (evalMask n m₂) := by
  let tabs := perms.map (permTable n)
  let orbit1 := tabs.map (fun t ↦ applyPermTab t m₁)
  let orbit2 := tabs.map (fun t ↦ applyPermTab t m₂)
  have hrefl : ∀ {m : ℕ}, m < 2 ^ (2 ^ n) → m ∈ tabs.map (fun t ↦ applyPermTab t m) := fun hm ↦
    List.mem_map.mpr ⟨permTable n (Equiv.refl (Fin n)),
      List.mem_map.mpr ⟨_, hcover (Equiv.refl (Fin n)), rfl⟩,
      evalMask_injOn (applyPermTab_lt _ _) hm (by rw [evalMask_applyPermTab, permVars_refl])⟩
  have hm1_mem : m₁ ∈ orbit1 := hrefl hm₁
  have hm2_mem : m₂ ∈ orbit2 := hrefl hm₂
  constructor
  · intro hcanon
    have hc1 : canonOrbit tabs m₁ ∈ orbit1 := foldl_min_mem_of_mem orbit1 hm1_mem
    have hc2 : canonOrbit tabs m₂ ∈ orbit2 := foldl_min_mem_of_mem orbit2 hm2_mem
    rcases List.mem_map.mp hc1 with ⟨t₁, ht₁, hval₁⟩
    rcases List.mem_map.mp ht₁ with ⟨p₁, hp₁, rfl⟩
    rcases hperm p₁ hp₁ with ⟨π₁, rfl⟩
    rcases List.mem_map.mp hc2 with ⟨t₂, ht₂, hval₂⟩
    rcases List.mem_map.mp ht₂ with ⟨p₂, hp₂, rfl⟩
    rcases hperm p₂ hp₂ with ⟨π₂, rfl⟩
    have hev : evalMask n (canonOrbit tabs m₁) = evalMask n (canonOrbit tabs m₂) :=
      congrArg (evalMask n) hcanon
    rw [← hval₁, evalMask_applyPermTab, ← hval₂, evalMask_applyPermTab] at hev
    exact varsEquiv_trans (by rw [varsEquiv_def]; exact ⟨π₁, rfl⟩)
      (varsEquiv_symm (by rw [varsEquiv_def]; exact ⟨π₂, hev.symm⟩))
  · intro hve
    rw [varsEquiv_def] at hve
    rcases hve with ⟨π, hπ⟩
    have hsub1 : ∀ x ∈ orbit1, x ∈ orbit2 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
      rcases hperm p hp with ⟨σ, rfl⟩
      refine List.mem_map.mpr ⟨permTable n (π.symm.trans σ),
        List.mem_map.mpr ⟨_, hcover (π.symm.trans σ), rfl⟩, ?_⟩
      refine evalMask_injOn (applyPermTab_lt _ m₂) (applyPermTab_lt _ m₁) ?_
      rw [evalMask_applyPermTab, evalMask_applyPermTab, ← hπ, permVars_trans]
      simp [← Equiv.trans_assoc]
    have hsub2 : ∀ x ∈ orbit2, x ∈ orbit1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
      rcases hperm p hp with ⟨σ, rfl⟩
      refine List.mem_map.mpr ⟨permTable n (π.trans σ),
        List.mem_map.mpr ⟨_, hcover (π.trans σ), rfl⟩, ?_⟩
      refine evalMask_injOn (applyPermTab_lt _ m₁) (applyPermTab_lt _ m₂) ?_
      rw [evalMask_applyPermTab, evalMask_applyPermTab, ← hπ, permVars_trans]
    have hc1 : canonOrbit tabs m₁ ∈ orbit1 := foldl_min_mem_of_mem orbit1 hm1_mem
    have hc2 : canonOrbit tabs m₂ ∈ orbit2 := foldl_min_mem_of_mem orbit2 hm2_mem
    exact le_antisymm
      (foldl_min_le_mem orbit1 m₁ (hsub2 _ hc2))
      (foldl_min_le_mem orbit2 m₂ (hsub1 _ hc1))

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

private lemma insertSorted_pairwise_lt (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → (insertSorted x l).Pairwise (· < ·)
  | [], _ => by simp [insertSorted]
  | y :: ys, h => by
    simp only [insertSorted]
    split_ifs with hxy heq
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact lt_trans hxy ((List.pairwise_cons.mp h).1 z hz), h⟩
    · exact h
    · have hyz := (List.pairwise_cons.mp h).1
      have ih := insertSorted_pairwise_lt x (List.pairwise_cons.mp h).2
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
      have hmem : ∀ {w : ℕ} {r : List ℕ}, w ∈ insertSorted x r → w = x ∨ w ∈ r := by
        intro w r hw
        induction r with
        | nil => simp only [insertSorted, List.mem_singleton] at hw; exact Or.inl hw
        | cons a as ihas =>
          simp only [insertSorted] at hw
          split_ifs at hw <;> simp only [List.mem_cons] at hw ⊢
          · rcases hw with rfl | rfl | hw
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hw)
          · exact Or.inr hw
          · rcases hw with rfl | hw
            · exact Or.inr (Or.inl rfl)
            · rcases ihas hw with rfl | hw'; exacts [Or.inl rfl, Or.inr (Or.inr hw')]
      rcases hmem hz with rfl | hz
      · omega
      · exact hyz z hz

private lemma mem_insertSorted_iff (x z : ℕ) :
    ∀ (l : List ℕ), z ∈ insertSorted x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertSorted]
  | y :: ys => by
    simp only [insertSorted]
    split_ifs with hxy heq
    · simp
    · subst heq; simp only [List.mem_cons]
      exact ⟨fun h ↦ Or.inr h, by rintro (rfl | h) <;> simp_all⟩
    · simp only [List.mem_cons, mem_insertSorted_iff x z ys]; tauto

private def orbitRepsFold (tabs : List (List ℕ)) (masks acc : List ℕ) : List ℕ :=
  masks.foldl (fun s m ↦ insertSorted (canonOrbit tabs m) s) acc

private lemma orbitRepsFold_pairwise_lt (tabs : List (List ℕ)) (masks acc : List ℕ)
    (hacc : acc.Pairwise (· < ·)) :
    (orbitRepsFold tabs masks acc).Pairwise (· < ·) := by
  induction masks generalizing acc with
  | nil => exact hacc
  | cons m ms ih => exact ih _ (insertSorted_pairwise_lt _ hacc)

private lemma mem_orbitRepsFold_iff (tabs : List (List ℕ)) (masks acc : List ℕ) (z : ℕ) :
    z ∈ orbitRepsFold tabs masks acc ↔ (z ∈ acc ∨ ∃ m ∈ masks, canonOrbit tabs m = z) := by
  induction masks generalizing acc with
  | nil => simp [orbitRepsFold]
  | cons m ms ih =>
    rw [orbitRepsFold, List.foldl_cons]
    change z ∈ orbitRepsFold tabs ms (insertSorted (canonOrbit tabs m) acc) ↔ _
    rw [ih, mem_insertSorted_iff]
    constructor
    · rintro ((rfl | hz) | ⟨m', hm', rfl⟩)
      · exact Or.inr ⟨m, List.mem_cons_self, rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨m', List.mem_cons_of_mem m hm', rfl⟩
    · rintro (hz | ⟨m', hm', rfl⟩)
      · exact Or.inl (Or.inr hz)
      · rcases List.mem_cons.mp hm' with rfl | hm'
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨m', hm', rfl⟩

private lemma orbitRepsFold_flatMap {α : Type*} (tabs : List (List ℕ)) (xs : List α)
    (f : α → List ℕ) (acc : List ℕ) :
    orbitRepsFold tabs (xs.flatMap f) acc =
      xs.foldl (fun s x ↦ orbitRepsFold tabs (f x) s) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.foldl_cons]
    simp only [orbitRepsFold, List.foldl_append]
    exact ih _

private lemma equivPropCount_eq_orbitRepsFold_length {P : BoolProperty} {n : ℕ}
    {perms : List (Fin n → Fin n)}
    (hcover : ∀ π : Equiv.Perm (Fin n), (fun i ↦ π i) ∈ perms)
    (hperm : ∀ p ∈ perms, ∃ π : Equiv.Perm (Fin n), (fun i ↦ π i) = p)
    {masks : List ℕ}
    (hlt : ∀ m ∈ masks, m < 2 ^ (2 ^ n))
    (hiff : ∀ f : (Fin n → Bool) → Bool, (∃ m ∈ masks, evalMask n m = f) ↔ f ∈ P n) :
    equivPropCount P n = (orbitRepsFold (perms.map (permTable n)) masks []).length := by
  let tabs := perms.map (permTable n)
  let reps := orbitRepsFold tabs masks []
  have hnodup : reps.Nodup := (orbitRepsFold_pairwise_lt tabs masks [] List.Pairwise.nil).nodup
  have hmem_reps : ∀ c, c ∈ reps ↔ ∃ m ∈ masks, canonOrbit tabs m = c := fun c ↦ by
    simpa [reps] using mem_orbitRepsFold_iff tabs masks [] c
  let toRep : Quotient ((varsSetoid n).comap (Subtype.val : {f // f ∈ P n} → _)) →
      {c : ℕ // c ∈ reps} :=
    Quotient.lift
      (fun f ↦ ⟨canonOrbit tabs (Classical.choose ((hiff f.1).mpr f.2)),
        (hmem_reps _).mpr ⟨_, (Classical.choose_spec ((hiff f.1).mpr f.2)).1, rfl⟩⟩)
      (fun a b hab ↦ Subtype.ext (by
        have ha := Classical.choose_spec ((hiff a.1).mpr a.2)
        have hb := Classical.choose_spec ((hiff b.1).mpr b.2)
        rw [canonOrbit_eq_iff hcover hperm (hlt _ ha.1) (hlt _ hb.1), ha.2, hb.2]
        exact varsSetoid_r_iff.mp hab))
  have hbij : Function.Bijective toRep := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | _ a => induction q₂ using Quotient.inductionOn with
        | _ b =>
          have ha := Classical.choose_spec ((hiff a.1).mpr a.2)
          have hb := Classical.choose_spec ((hiff b.1).mpr b.2)
          have heq := congrArg Subtype.val hq
          dsimp [toRep] at heq
          rw [canonOrbit_eq_iff hcover hperm (hlt _ ha.1) (hlt _ hb.1), ha.2, hb.2] at heq
          exact Quotient.sound (varsSetoid_r_iff.mpr heq)
    · intro ⟨c, hc⟩
      rcases (hmem_reps c).mp hc with ⟨m, hm, rfl⟩
      refine ⟨⟦⟨evalMask n m, (hiff _).mp ⟨m, hm, rfl⟩⟩⟧, Subtype.ext ?_⟩
      dsimp [toRep]
      have hspec := Classical.choose_spec ((hiff (evalMask n m)).mpr ((hiff _).mp ⟨m, hm, rfl⟩))
      refine (canonOrbit_eq_iff hcover hperm (hlt _ hspec.1) (hlt m hm)).mpr ?_
      rw [hspec.2]; exact varsEquiv_refl _
  rw [equivPropCount_def, Nat.card_congr (Equiv.ofBijective toRep hbij),
    Nat.card_eq_fintype_card,
    Fintype.card_of_subtype reps.toFinset (fun _ ↦ List.mem_toFinset),
    List.toFinset_card_of_nodup hnodup]

/-! ### Exact $n = 3$ and $n = 4$ Permutations and Unate Bitmask Filter -/

private def perm3OfTuple (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

private def s3Tuples : List (Fin 3 × Fin 3 × Fin 3) :=
  [ (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0) ]

private def s3Perms : List (Fin 3 → Fin 3) := s3Tuples.map perm3OfTuple

private lemma s3Perms_cover (π : Equiv.Perm (Fin 3)) : (fun i ↦ π i) ∈ s3Perms := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  have hfin : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → (a, b, c) ∈ s3Tuples := by decide
  refine List.mem_map.mpr ⟨(π 0, π 1, π 2), hfin (π 0) (π 1) (π 2) h01 h02 h12, ?_⟩
  ext i; fin_cases i <;> rfl

private lemma s3Perms_perm (p : Fin 3 → Fin 3) (hp : p ∈ s3Perms) :
    ∃ π : Equiv.Perm (Fin 3), (fun i ↦ π i) = p := by
  have hinj : ∀ t ∈ s3Tuples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by decide
  rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
  obtain ⟨h01, h02, h12⟩ := hinj t ht
  have hpinj : Function.Injective (perm3OfTuple t) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [perm3OfTuple]
  exact ⟨Equiv.ofBijective (perm3OfTuple t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpinj, rfl⟩), rfl⟩

private def perm4OfTuple (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2

private def s4Tuples : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0) ]

private def s4Perms : List (Fin 4 → Fin 4) := s4Tuples.map perm4OfTuple

private lemma s4Perms_cover (π : Equiv.Perm (Fin 4)) : (fun i ↦ π i) ∈ s4Perms := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h03 : π 0 ≠ π 3 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  have h13 : π 1 ≠ π 3 := π.injective.ne (by decide)
  have h23 : π 2 ≠ π 3 := π.injective.ne (by decide)
  have hfin : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (a, b, c, d) ∈ s4Tuples := by decide
  refine List.mem_map.mpr
    ⟨(π 0, π 1, π 2, π 3), hfin (π 0) (π 1) (π 2) (π 3) h01 h02 h03 h12 h13 h23, ?_⟩
  ext i; fin_cases i <;> rfl

private def isPerm4Tuple (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2.1 && t.1 != t.2.2.2 &&
  t.2.1 != t.2.2.1 && t.2.1 != t.2.2.2 && t.2.2.1 != t.2.2.2

private lemma s4Tuples_all_perm : s4Tuples.all isPerm4Tuple = true := by decide

private lemma s4Perms_perm (p : Fin 4 → Fin 4) (hp : p ∈ s4Perms) :
    ∃ π : Equiv.Perm (Fin 4), (fun i ↦ π i) = p := by
  rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
  have hok := List.all_eq_true.mp s4Tuples_all_perm t ht
  simp only [isPerm4Tuple, Bool.and_eq_true, bne_iff_ne] at hok
  rcases hok with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  have hpinj : Function.Injective (perm4OfTuple t) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [perm4OfTuple]
  exact ⟨Equiv.ofBijective (perm4OfTuple t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpinj, rfl⟩), rfl⟩

private def isMonoIncMaskAt (n m : ℕ) (i : Fin n) : Bool :=
  (List.range (2 ^ n)).all fun k ↦
    let x := idxToCube n k
    !m.testBit (cubeIdx n (Function.update x i false)) ||
      m.testBit (cubeIdx n (Function.update x i true))

private def isMonoDecMaskAt (n m : ℕ) (i : Fin n) : Bool :=
  (List.range (2 ^ n)).all fun k ↦
    let x := idxToCube n k
    !m.testBit (cubeIdx n (Function.update x i true)) ||
      m.testBit (cubeIdx n (Function.update x i false))

private def isUnateMask (n m : ℕ) : Bool :=
  (List.finRange n).all fun i ↦ isMonoIncMaskAt n m i || isMonoDecMaskAt n m i

private lemma isMonoIncMaskAt_iff {n m : ℕ} {i : Fin n} :
    isMonoIncMaskAt n m i = true ↔ IsMonoIncAt (evalMask n m) i := by
  simp only [isMonoIncMaskAt, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', isMonoIncAt_iff, evalMask]
  constructor
  · intro h x
    have hk := h (cubeIdx n x) (cubeIdx_lt n x)
    rw [idxToCube_cubeIdx] at hk
    cases h0 : m.testBit (cubeIdx n (Function.update x i false)) <;>
      cases h1 : m.testBit (cubeIdx n (Function.update x i true)) <;> simp_all
  · intro h k _
    have hx := h (idxToCube n k)
    cases h0 : m.testBit (cubeIdx n (Function.update (idxToCube n k) i false)) <;>
      cases h1 : m.testBit (cubeIdx n (Function.update (idxToCube n k) i true)) <;>
      rw [h0, h1] at hx
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact absurd (hx rfl) Bool.false_ne_true
    · exact Or.inr rfl

private lemma isMonoDecMaskAt_iff {n m : ℕ} {i : Fin n} :
    isMonoDecMaskAt n m i = true ↔ IsMonoDecAt (evalMask n m) i := by
  simp only [isMonoDecMaskAt, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', isMonoDecAt_iff, evalMask]
  constructor
  · intro h x
    have hk := h (cubeIdx n x) (cubeIdx_lt n x)
    rw [idxToCube_cubeIdx] at hk
    cases h0 : m.testBit (cubeIdx n (Function.update x i true)) <;>
      cases h1 : m.testBit (cubeIdx n (Function.update x i false)) <;> simp_all
  · intro h k _
    have hx := h (idxToCube n k)
    cases h0 : m.testBit (cubeIdx n (Function.update (idxToCube n k) i true)) <;>
      cases h1 : m.testBit (cubeIdx n (Function.update (idxToCube n k) i false)) <;>
      rw [h0, h1] at hx
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact absurd (hx rfl) Bool.false_ne_true
    · exact Or.inr rfl

private lemma isUnateMask_iff {n m : ℕ} :
    isUnateMask n m = true ↔ IsUnate (evalMask n m) := by
  simp only [isUnateMask, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    isMonoIncMaskAt_iff, isMonoDecMaskAt_iff, isUnate_iff]

private def unateMasks3Grid : List ℕ :=
  (List.range 16).flatMap fun a ↦
    ((List.range 16).map fun b ↦ 16 * a + b).filter (isUnateMask 3)

private def balUnateMasks3Grid : List ℕ :=
  (List.range 16).flatMap fun a ↦
    ((List.range 16).map fun b ↦ 16 * a + b).filter fun m ↦
      isUnateMask 3 m && (2 * popCountBits 8 m == 8)

private lemma equivCountU_three_eq :
    equivCountU 3 =
      ((List.range 16).foldl (fun s a ↦
        orbitRepsFold (s3Perms.map (permTable 3))
          (((List.range 16).map fun b ↦ 16 * a + b).filter (isUnateMask 3)) s) []).length := by
  have h1 : equivCountU 3 =
      (orbitRepsFold (s3Perms.map (permTable 3)) unateMasks3Grid []).length := by
    rw [equivCountU_def]
    refine equivPropCount_eq_orbitRepsFold_length s3Perms_cover s3Perms_perm
      (fun m hm ↦ by
        simp only [unateMasks3Grid, List.mem_flatMap, List.mem_filter, List.mem_map,
          List.mem_range] at hm
        rcases hm with ⟨a, ha, ⟨b, hb, rfl⟩, _⟩; norm_num; omega)
      fun f ↦ ?_
    simp only [unateMasks3Grid, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
      isUnateMask_iff, mem_propUnate_iff]
    constructor
    · rintro ⟨m, ⟨a, _, ⟨b, _, rfl⟩, hu⟩, rfl⟩; exact hu
    · intro hf
      have hlt : maskOfFun 3 f < 256 := by simpa using maskOfFun_lt 3 f
      exact ⟨maskOfFun 3 f, ⟨maskOfFun 3 f / 16, by omega,
        ⟨maskOfFun 3 f % 16, by omega, by omega⟩, by rwa [evalMask_maskOfFun]⟩,
        evalMask_maskOfFun 3 f⟩
  rw [h1, unateMasks3Grid, orbitRepsFold_flatMap]

private lemma equivCountBU_three_eq :
    equivCountBU 3 =
      ((List.range 16).foldl (fun s a ↦
        orbitRepsFold (s3Perms.map (permTable 3))
          (((List.range 16).map fun b ↦ 16 * a + b).filter fun m ↦
            isUnateMask 3 m && (2 * popCountBits 8 m == 8)) s) []).length := by
  have h1 : equivCountBU 3 =
      (orbitRepsFold (s3Perms.map (permTable 3)) balUnateMasks3Grid []).length := by
    rw [equivCountBU_def]
    refine equivPropCount_eq_orbitRepsFold_length s3Perms_cover s3Perms_perm
      (fun m hm ↦ by
        simp only [balUnateMasks3Grid, List.mem_flatMap, List.mem_filter, List.mem_map,
          List.mem_range] at hm
        rcases hm with ⟨a, ha, ⟨b, hb, rfl⟩, _⟩; norm_num; omega)
      fun f ↦ ?_
    simp only [balUnateMasks3Grid, List.mem_flatMap, List.mem_filter, List.mem_map,
      List.mem_range, Bool.and_eq_true, beq_iff_eq, isUnateMask_iff,
      mem_propBalancedUnate_iff]
    constructor
    · rintro ⟨m, ⟨a, _, ⟨b, _, rfl⟩, hu, hbal⟩, rfl⟩
      exact ⟨isBalanced_iff_two_mul_wt.mpr (by rw [wt_evalMask]; exact hbal), hu⟩
    · rintro ⟨hbal, hu⟩
      have hlt : maskOfFun 3 f < 256 := by simpa using maskOfFun_lt 3 f
      refine ⟨maskOfFun 3 f, ⟨maskOfFun 3 f / 16, by omega,
        ⟨maskOfFun 3 f % 16, by omega, by omega⟩, by rwa [evalMask_maskOfFun], ?_⟩,
        evalMask_maskOfFun 3 f⟩
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← wt_evalMask, evalMask_maskOfFun,
        ← isBalanced_iff_two_mul_wt]; exact hbal
  rw [h1, balUnateMasks3Grid, orbitRepsFold_flatMap]

/-! ### Exact Small-$n$ Theorems ($n = 3, 4$) -/

private lemma countM_one_eq : countM 1 = 3 := by
  rw [countM_eq_genMonotoneMask_length]; decide

private lemma countM_two_eq : countM 2 = 6 := by
  rw [countM_eq_genMonotoneMask_length]; decide

/-- The 3rd Dedekind number is $\mathsf{M}_3 = 20$. -/
theorem countM_three : countM 3 = 20 := by
  rw [countM_eq_genMonotoneMask_length]; decide

/-- The 4th Dedekind number is $\mathsf{M}_4 = 168$. -/
theorem countM_four : countM 4 = 168 := by
  rw [countM_succ_eq_sum_filter_length]; decide

/-- Number of 3-variable balanced monotone functions: $\mathsf{BM}_3 = 4$. -/
theorem countBM_three : countBM 3 = 4 := by
  rw [countBM_eq_genBalancedMonotoneMask_length]; decide

/-- Number of 4-variable balanced monotone functions: $\mathsf{BM}_4 = 24$. -/
theorem countBM_four : countBM 4 = 24 := by
  rw [countBM_eq_genBalancedMonotoneMask_length, genBalancedMonotoneMask, genMonotoneMask]
  have hlen :
      (((genMonotoneMask 3).flatMap fun g ↦
        ((genMonotoneMask 3).filter fun h ↦ g &&& h == g).map fun h ↦ g ||| (h <<< 8)).filter
          fun m ↦ 2 * popCountBits 16 m == 16).length =
      ((genMonotoneMask 3).map fun g ↦
        ((((genMonotoneMask 3).filter fun h ↦ g &&& h == g).map fun h ↦ g ||| (h <<< 8)).filter
          fun m ↦ 2 * popCountBits 16 m == 16).length).sum := by
    simp [List.filter_flatMap, List.length_flatMap]
  change (((genMonotoneMask 3).flatMap fun g ↦
      ((genMonotoneMask 3).filter fun h ↦ g &&& h == g).map fun h ↦ g ||| (h <<< 8)).filter
        fun m ↦ 2 * popCountBits 16 m == 16).length = 24
  rw [hlen]
  decide

private lemma sum_range_three_eval (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 4, (-1 : ℤ) ^ (3 - i) * ((3 : ℕ).choose i : ℤ) * f i =
      -f 0 + 3 * f 1 - 3 * f 2 + f 3 := by
  rcases (by decide : (3 : ℕ).choose 0 = 1 ∧ (3 : ℕ).choose 1 = 3 ∧
    (3 : ℕ).choose 2 = 3 ∧ (3 : ℕ).choose 3 = 1) with ⟨c0, c1, c2, c3⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3]; norm_num; ring

private lemma sum_range_four_eval (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 5, (-1 : ℤ) ^ (4 - i) * ((4 : ℕ).choose i : ℤ) * f i =
      f 0 - 4 * f 1 + 6 * f 2 - 4 * f 3 + f 4 := by
  rcases (by decide : (4 : ℕ).choose 0 = 1 ∧ (4 : ℕ).choose 1 = 4 ∧
    (4 : ℕ).choose 2 = 6 ∧ (4 : ℕ).choose 3 = 4 ∧ (4 : ℕ).choose 4 = 1) with ⟨c0, c1, c2, c3, c4⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3, c4]; norm_num; ring

/-- Number of non-degenerate 3-variable monotone functions:
$\mathsf{nd}\text{-}\mathsf{M}_3 = 9$. -/
theorem ndCountM_three : ndCountM 3 = 9 := by
  have hz := ndPropCount_eq_alternating_sum isDummyInvariant_propMonotone 3
  rw [← ndCountM_def, sum_range_three_eval] at hz
  simp only [← countM_def, countM_zero, countM_one_eq, countM_two_eq, countM_three] at hz; omega

/-- Number of non-degenerate 4-variable monotone functions:
$\mathsf{nd}\text{-}\mathsf{M}_4 = 114$. -/
theorem ndCountM_four : ndCountM 4 = 114 := by
  have hz := ndPropCount_eq_alternating_sum isDummyInvariant_propMonotone 4
  rw [← ndCountM_def, sum_range_four_eval] at hz
  simp only [← countM_def, countM_zero, countM_one_eq, countM_two_eq, countM_three,
    countM_four] at hz; omega

/-- Number of non-degenerate 3-variable balanced monotone functions:
$\mathsf{nd}\text{-}\mathsf{BM}_3 = 1$. -/
theorem ndCountBM_three : ndCountBM 3 = 1 := by
  have hz := ndPropCount_eq_alternating_sum isDummyInvariant_propBalancedMonotone 3
  rw [← ndCountBM_def, sum_range_three_eval] at hz
  simp only [← countBM_def, countBM_zero, countBM_one, countBM_two, countBM_three] at hz; omega

/-- Number of non-degenerate 4-variable balanced monotone functions:
$\mathsf{nd}\text{-}\mathsf{BM}_4 = 16$. -/
theorem ndCountBM_four : ndCountBM 4 = 16 := by
  have hz := ndPropCount_eq_alternating_sum isDummyInvariant_propBalancedMonotone 4
  rw [← ndCountBM_def, sum_range_four_eval] at hz
  simp only [← countBM_def, countBM_zero, countBM_one, countBM_two, countBM_three,
    countBM_four] at hz; omega

private lemma sum_scale_two_three (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 4, (-1 : ℤ) ^ (3 - j) * ((3 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      -f 0 + 6 * f 1 - 12 * f 2 + 8 * f 3 := by
  simpa only [mul_assoc] using (sum_range_three_eval (fun j ↦ (2 : ℤ) ^ j * f j)).trans
    (by norm_num; ring)

private lemma sum_scale_two_four (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 5, (-1 : ℤ) ^ (4 - j) * ((4 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      f 0 - 8 * f 1 + 24 * f 2 - 32 * f 3 + 16 * f 4 := by
  simpa only [mul_assoc] using (sum_range_four_eval (fun j ↦ (2 : ℤ) ^ j * f j)).trans
    (by norm_num; ring)

/-- Number of 3-variable unate functions: $\mathsf{U}_3 = 104$. -/
theorem countU_three : countU 3 = 104 := by
  have hz := countU_eq_sum_countM 3
  rw [sum_scale_two_three, countM_zero, countM_one_eq, countM_two_eq, countM_three] at hz
  omega

/-- Number of non-degenerate 3-variable unate functions: $\mathsf{nd}\text{-}\mathsf{U}_3 = 72$. -/
theorem ndCountU_three : ndCountU 3 = 72 := by
  rw [ndCountU_eq 3, ndCountM_three]; norm_num

/-- Number of 4-variable unate functions: $\mathsf{U}_4 = 2170$. -/
theorem countU_four : countU 4 = 2170 := by
  have hz := countU_eq_sum_countM 4
  rw [sum_scale_two_four, countM_zero, countM_one_eq, countM_two_eq, countM_three,
    countM_four] at hz
  omega

/-- Number of non-degenerate 4-variable unate functions:
$\mathsf{nd}\text{-}\mathsf{U}_4 = 1824$. -/
theorem ndCountU_four : ndCountU 4 = 1824 := by
  rw [ndCountU_eq 4, ndCountM_four]; norm_num

/-- Number of 3-variable balanced unate functions: $\mathsf{BU}_3 = 14$. -/
theorem countBU_three : countBU 3 = 14 := by
  have hz := countBU_eq_sum_countBM 3
  rw [sum_scale_two_three, countBM_zero, countBM_one, countBM_two, countBM_three] at hz
  omega

/-- Number of non-degenerate 3-variable balanced unate functions:
$\mathsf{nd}\text{-}\mathsf{BU}_3 = 8$. -/
theorem ndCountBU_three : ndCountBU 3 = 8 := by
  rw [ndCountBU_eq 3, ndCountBM_three]; norm_num

/-- Number of 4-variable balanced unate functions: $\mathsf{BU}_4 = 296$. -/
theorem countBU_four : countBU 4 = 296 := by
  have hz := countBU_eq_sum_countBM 4
  rw [sum_scale_two_four, countBM_zero, countBM_one, countBM_two, countBM_three,
    countBM_four] at hz
  omega

/-- Number of non-degenerate 4-variable balanced unate functions:
$\mathsf{nd}\text{-}\mathsf{BU}_4 = 256$. -/
theorem ndCountBU_four : ndCountBU 4 = 256 := by
  rw [ndCountBU_eq 4, ndCountBM_four]; norm_num

private lemma genBalancedMonotoneMask_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∃ m ∈ genBalancedMonotoneMask n, evalMask n m = f) ↔ f ∈ propBalancedMonotone n := by
  simp only [genBalancedMonotoneMask, List.mem_filter, beq_iff_eq, mem_propBalancedMonotone_iff]
  constructor
  · rintro ⟨m, ⟨hm, hbal⟩, rfl⟩
    exact ⟨isBalanced_iff_two_mul_wt.mpr (by rw [wt_evalMask]; exact hbal),
      genMonotoneMask_iff_monotone.mp ⟨m, hm, rfl⟩⟩
  · rintro ⟨hbal, hmono⟩
    obtain ⟨m, hm, rfl⟩ := genMonotoneMask_iff_monotone.mpr hmono
    exact ⟨m, ⟨hm, by rw [← wt_evalMask, ← isBalanced_iff_two_mul_wt]; exact hbal⟩, rfl⟩

/-- Number of equivalence classes of 3-variable monotone functions: $[M]_3 = 10$. -/
theorem equivCountM_three : equivCountM 3 = 10 := by
  rw [equivCountM_def, equivPropCount_eq_orbitRepsFold_length s3Perms_cover s3Perms_perm
    (fun _ hm ↦ mem_genMonotoneMask_lt hm)
    (fun _ ↦ by simpa [mem_propMonotone_iff] using genMonotoneMask_iff_monotone)]
  decide

/-- Number of equivalence classes of non-degenerate 3-variable monotone functions:
$\mathsf{nd}\text{-}[M]_3 = 5$. -/
theorem ndEquivCountM_three : ndEquivCountM 3 = 5 := by
  rw [ndEquivCountM_succ 2, equivCountM_three, monotone_equiv_small_counts.2.2.2.2.1]

private def s4Tabs4 : List (List ℕ) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15],
    [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15],
    [0, 2, 4, 6, 1, 3, 5, 7, 8, 10, 12, 14, 9, 11, 13, 15],
    [0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 9, 13, 10, 14, 11, 15],
    [0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
    [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15],
    [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15],
    [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15],
    [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15],
    [0, 4, 1, 5, 8, 12, 9, 13, 2, 6, 3, 7, 10, 14, 11, 15],
    [0, 4, 2, 6, 8, 12, 10, 14, 1, 5, 3, 7, 9, 13, 11, 15],
    [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15],
    [0, 2, 8, 10, 1, 3, 9, 11, 4, 6, 12, 14, 5, 7, 13, 15],
    [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15],
    [0, 2, 8, 10, 4, 6, 12, 14, 1, 3, 9, 11, 5, 7, 13, 15],
    [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15],
    [0, 4, 8, 12, 2, 6, 10, 14, 1, 5, 9, 13, 3, 7, 11, 15],
    [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15],
    [0, 8, 2, 10, 1, 9, 3, 11, 4, 12, 6, 14, 5, 13, 7, 15],
    [0, 8, 1, 9, 4, 12, 5, 13, 2, 10, 3, 11, 6, 14, 7, 15],
    [0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
    [0, 8, 4, 12, 1, 9, 5, 13, 2, 10, 6, 14, 3, 11, 7, 15],
    [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15] ]

private lemma s4Tabs4_eq : s4Perms.map (permTable 4) = s4Tabs4 := by decide

private def mono3List : List ℕ :=
  [ 0, 128, 192, 160, 224, 240, 136, 200, 168, 232,
    248, 204, 236, 252, 170, 234, 250, 238, 254, 255 ]

private lemma mono3List_eq : genMonotoneMask 3 = mono3List := by decide

private def mono4Chunk (gs acc : List ℕ) : List ℕ :=
  gs.foldl (fun s g ↦ orbitRepsFold s4Tabs4
    ((mono3List.filter fun h ↦ g &&& h == g).map fun h ↦ g ||| (h <<< 8)) s) acc

private def r0 : List ℕ :=
  [ 0, 32768, 32896, 34944, 34952, 43136, 43144, 43176, 43688, 43690,
    59520, 59528, 59560, 60072, 60074 ]

private def r1Sorted : List ℕ :=
  [ 0, 32768, 32896, 34944, 34952, 43136, 43144, 43176, 43688, 43690, 59520, 59528,
    59560, 59624, 60072, 60074, 60096, 60104, 60136, 60138, 61152, 61160, 61162 ]

/-- Number of equivalence classes of 4-variable monotone functions: $[M]_4 = 30$. -/
theorem equivCountM_four : equivCountM 4 = 30 := by
  have h0 : mono4Chunk [0, 128] [] = r0 := by decide
  have h1 : mono4Chunk [192, 160, 224] r0 = r1Sorted := by decide
  have h2 : mono4Chunk [240, 136, 200, 168, 232] r1Sorted = r1Sorted ++ [61166, 65256, 65258] :=
    by decide
  have h3 : mono4Chunk [248, 204, 236, 252, 170, 234, 250, 238, 254, 255]
      (r1Sorted ++ [61166, 65256, 65258]) =
      r1Sorted ++ [61166, 65256, 65258, 65262, 65278, 65534, 65535] := by decide
  rw [equivCountM_def, equivPropCount_eq_orbitRepsFold_length s4Perms_cover s4Perms_perm
    (fun _ hm ↦ mem_genMonotoneMask_lt hm)
    (fun _ ↦ by simpa [mem_propMonotone_iff] using genMonotoneMask_iff_monotone)]
  rw [genMonotoneMask, orbitRepsFold_flatMap, s4Tabs4_eq, mono3List_eq]
  change (mono4Chunk mono3List []).length = 30
  have hm : mono3List = [0, 128] ++ ([192, 160, 224] ++ ([240, 136, 200, 168, 232] ++
      [248, 204, 236, 252, 170, 234, 250, 238, 254, 255])) := rfl
  rw [hm, mono4Chunk, List.foldl_append, List.foldl_append, List.foldl_append]
  change (mono4Chunk [248, 204, 236, 252, 170, 234, 250, 238, 254, 255]
    (mono4Chunk [240, 136, 200, 168, 232]
      (mono4Chunk [192, 160, 224] (mono4Chunk [0, 128] [])))).length = 30
  rw [h0, h1, h2, h3]; decide

/-- Number of equivalence classes of non-degenerate 4-variable monotone functions:
$\mathsf{nd}\text{-}[M]_4 = 20$. -/
theorem ndEquivCountM_four : ndEquivCountM 4 = 20 := by
  rw [ndEquivCountM_succ 3, equivCountM_four, equivCountM_three]

/-- Number of equivalence classes of 3-variable balanced monotone functions: $[BM]_3 = 2$. -/
theorem equivCountBM_three : equivCountBM 3 = 2 := by
  rw [equivCountBM_def, equivPropCount_eq_orbitRepsFold_length s3Perms_cover s3Perms_perm
    (fun _ hm ↦ mem_genMonotoneMask_lt (List.mem_filter.mp hm).1) genBalancedMonotoneMask_iff]
  decide

/-- Number of equivalence classes of non-degenerate 3-variable balanced monotone functions:
$\mathsf{nd}\text{-}[BM]_3 = 1$. -/
theorem ndEquivCountBM_three : ndEquivCountBM 3 = 1 := by
  rw [ndEquivCountBM_succ 2, equivCountBM_three,
    monotone_equiv_small_counts.2.2.2.2.2.2.2.2.2.2.1]

/-- Number of equivalence classes of 4-variable balanced monotone functions: $[BM]_4 = 4$. -/
theorem equivCountBM_four : equivCountBM 4 = 4 := by
  rw [equivCountBM_def, equivPropCount_eq_orbitRepsFold_length s4Perms_cover s4Perms_perm
    (fun _ hm ↦ mem_genMonotoneMask_lt (List.mem_filter.mp hm).1) genBalancedMonotoneMask_iff]
  rw [genMonotoneMask, List.filter_flatMap, orbitRepsFold_flatMap, s4Tabs4_eq, mono3List_eq]
  decide

/-- Number of equivalence classes of non-degenerate 4-variable balanced monotone functions:
$\mathsf{nd}\text{-}[BM]_4 = 2$. -/
theorem ndEquivCountBM_four : ndEquivCountBM 4 = 2 := by
  rw [ndEquivCountBM_succ 3, equivCountBM_four, equivCountBM_three]

/-- Number of equivalence classes of 3-variable unate functions: $[U]_3 = 34$. -/
theorem equivCountU_three : equivCountU 3 = 34 := by
  rw [equivCountU_three_eq]; decide

/-- Number of equivalence classes of non-degenerate 3-variable unate functions:
$\mathsf{nd}\text{-}[U]_3 = 24$. -/
theorem ndEquivCountU_three : ndEquivCountU 3 = 24 := by
  rw [ndEquivCountU_succ 2, equivCountU_three, unate_equiv_small_counts.2.2.2.2.1]

/-- Number of equivalence classes of 3-variable balanced unate functions: $[BU]_3 = 6$. -/
theorem equivCountBU_three : equivCountBU 3 = 6 := by
  rw [equivCountBU_three_eq]; decide

/-- Number of equivalence classes of non-degenerate 3-variable balanced unate functions:
$\mathsf{nd}\text{-}[BU]_3 = 4$. -/
theorem ndEquivCountBU_three : ndEquivCountBU 3 = 4 := by
  rw [ndEquivCountBU_succ 2, equivCountBU_three,
    unate_equiv_small_counts.2.2.2.2.2.2.2.2.2.2.1]

/-- Strict inequality at $n = 3$ for Eq. (13) of Proposition 10:
$\mathsf{nd}\text{-}[BU]_3 = 4 < 8 = 2^3 \cdot \mathsf{nd}\text{-}[BM]_3$. -/
theorem ndEquivCountBU_three_lt : ndEquivCountBU 3 < 2 ^ 3 * ndEquivCountBM 3 := by
  rw [ndEquivCountBU_three, ndEquivCountBM_three]; norm_num

/-! ### Tables 1–7: Small-$n$ Summaries and Verified Reduction Derivations -/

private lemma sum_range_five_alt (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 6, (-1 : ℤ) ^ (5 - i) * ((5 : ℕ).choose i : ℤ) * f i =
      -f 0 + 5 * f 1 - 10 * f 2 + 10 * f 3 - 5 * f 4 + f 5 := by
  rcases (by decide : (5 : ℕ).choose 0 = 1 ∧ (5 : ℕ).choose 1 = 5 ∧
    (5 : ℕ).choose 2 = 10 ∧ (5 : ℕ).choose 3 = 10 ∧ (5 : ℕ).choose 4 = 5 ∧
    (5 : ℕ).choose 5 = 1) with ⟨c0, c1, c2, c3, c4, c5⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3, c4, c5]; norm_num; ring

private lemma sum_range_six_alt (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 7, (-1 : ℤ) ^ (6 - i) * ((6 : ℕ).choose i : ℤ) * f i =
      f 0 - 6 * f 1 + 15 * f 2 - 20 * f 3 + 15 * f 4 - 6 * f 5 + f 6 := by
  rcases (by decide : (6 : ℕ).choose 0 = 1 ∧ (6 : ℕ).choose 1 = 6 ∧
    (6 : ℕ).choose 2 = 15 ∧ (6 : ℕ).choose 3 = 20 ∧ (6 : ℕ).choose 4 = 15 ∧
    (6 : ℕ).choose 5 = 6 ∧ (6 : ℕ).choose 6 = 1) with ⟨c0, c1, c2, c3, c4, c5, c6⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3, c4, c5, c6]; norm_num; ring

private lemma sum_range_seven_alt (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 8, (-1 : ℤ) ^ (7 - i) * ((7 : ℕ).choose i : ℤ) * f i =
      -f 0 + 7 * f 1 - 21 * f 2 + 35 * f 3 - 35 * f 4 + 21 * f 5 - 7 * f 6 + f 7 := by
  rcases (by decide : (7 : ℕ).choose 0 = 1 ∧ (7 : ℕ).choose 1 = 7 ∧
    (7 : ℕ).choose 2 = 21 ∧ (7 : ℕ).choose 3 = 35 ∧ (7 : ℕ).choose 4 = 35 ∧
    (7 : ℕ).choose 5 = 21 ∧ (7 : ℕ).choose 6 = 7 ∧ (7 : ℕ).choose 7 = 1) with
    ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3, c4, c5, c6, c7]; norm_num; ring

private lemma sum_range_eight_alt (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 9, (-1 : ℤ) ^ (8 - i) * ((8 : ℕ).choose i : ℤ) * f i =
      f 0 - 8 * f 1 + 28 * f 2 - 56 * f 3 + 70 * f 4 - 56 * f 5 + 28 * f 6 - 8 * f 7 + f 8 := by
  rcases (by decide : (8 : ℕ).choose 0 = 1 ∧ (8 : ℕ).choose 1 = 8 ∧
    (8 : ℕ).choose 2 = 28 ∧ (8 : ℕ).choose 3 = 56 ∧ (8 : ℕ).choose 4 = 70 ∧
    (8 : ℕ).choose 5 = 56 ∧ (8 : ℕ).choose 6 = 28 ∧ (8 : ℕ).choose 7 = 8 ∧
    (8 : ℕ).choose 8 = 1) with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3, c4, c5, c6, c7, c8]; norm_num; ring

private lemma sum_range_nine_alt (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range 10, (-1 : ℤ) ^ (9 - i) * ((9 : ℕ).choose i : ℤ) * f i =
      -f 0 + 9 * f 1 - 36 * f 2 + 84 * f 3 - 126 * f 4 + 126 * f 5 - 84 * f 6 + 36 * f 7 -
        9 * f 8 + f 9 := by
  rcases (by decide : (9 : ℕ).choose 0 = 1 ∧ (9 : ℕ).choose 1 = 9 ∧
    (9 : ℕ).choose 2 = 36 ∧ (9 : ℕ).choose 3 = 84 ∧ (9 : ℕ).choose 4 = 126 ∧
    (9 : ℕ).choose 5 = 126 ∧ (9 : ℕ).choose 6 = 84 ∧ (9 : ℕ).choose 7 = 36 ∧
    (9 : ℕ).choose 8 = 9 ∧ (9 : ℕ).choose 9 = 1) with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]; norm_num; ring

private lemma sum_scale_two_five (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 6, (-1 : ℤ) ^ (5 - j) * ((5 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      -f 0 + 10 * f 1 - 40 * f 2 + 80 * f 3 - 80 * f 4 + 32 * f 5 := by
  simpa only [mul_assoc] using
    (sum_range_five_alt (fun j ↦ (2 : ℤ) ^ j * f j)).trans (by norm_num; ring)

private lemma sum_scale_two_six (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 7, (-1 : ℤ) ^ (6 - j) * ((6 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      f 0 - 12 * f 1 + 60 * f 2 - 160 * f 3 + 240 * f 4 - 192 * f 5 + 64 * f 6 := by
  simpa only [mul_assoc] using
    (sum_range_six_alt (fun j ↦ (2 : ℤ) ^ j * f j)).trans (by norm_num; ring)

private lemma sum_scale_two_seven (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 8, (-1 : ℤ) ^ (7 - j) * ((7 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      -f 0 + 14 * f 1 - 84 * f 2 + 280 * f 3 - 560 * f 4 + 672 * f 5 - 448 * f 6 +
        128 * f 7 := by
  simpa only [mul_assoc] using
    (sum_range_seven_alt (fun j ↦ (2 : ℤ) ^ j * f j)).trans (by norm_num; ring)

private lemma sum_scale_two_eight (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 9, (-1 : ℤ) ^ (8 - j) * ((8 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      f 0 - 16 * f 1 + 112 * f 2 - 448 * f 3 + 1120 * f 4 - 1792 * f 5 + 1792 * f 6 -
        1024 * f 7 + 256 * f 8 := by
  simpa only [mul_assoc] using
    (sum_range_eight_alt (fun j ↦ (2 : ℤ) ^ j * f j)).trans (by norm_num; ring)

private lemma sum_scale_two_nine (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 10, (-1 : ℤ) ^ (9 - j) * ((9 : ℕ).choose j : ℤ) * (2 : ℤ) ^ j * f j =
      -f 0 + 18 * f 1 - 144 * f 2 + 672 * f 3 - 2016 * f 4 + 4032 * f 5 - 5376 * f 6 +
        4608 * f 7 - 2304 * f 8 + 512 * f 9 := by
  simpa only [mul_assoc] using
    (sum_range_nine_alt (fun j ↦ (2 : ℤ) ^ j * f j)).trans (by norm_num; ring)

/-- Table 1 (`main.tex:519-536`, $0 \le n \le 4$): unconditional balanced-monotone counts. -/
theorem table1_bm_small :
    countBM 0 = 0 ∧ ndCountBM 0 = 0 ∧ countBM 1 = 1 ∧ ndCountBM 1 = 1 ∧
    countBM 2 = 2 ∧ ndCountBM 2 = 0 ∧ countBM 3 = 4 ∧ ndCountBM 3 = 1 ∧
    countBM 4 = 24 ∧ ndCountBM 4 = 16 :=
  ⟨countBM_zero, ndCountBM_zero, countBM_one, ndCountBM_one, countBM_two, ndCountBM_two,
    countBM_three, ndCountBM_three, countBM_four, ndCountBM_four⟩

/-- Table 1 (`main.tex:519-536`, $5 \le n \le 7$): non-degenerate balanced-monotone counts
derived from $\mathsf{BM}_5, \mathsf{BM}_6, \mathsf{BM}_7$ via Proposition 1. -/
theorem table1_ndCountBM_of_countBM
    (h5 : countBM 5 = 621) (h6 : countBM 6 = 492288) (h7 : countBM 7 = 81203064840) :
    ndCountBM 5 = 526 ∧ ndCountBM 6 = 488866 ∧ ndCountBM 7 = 81199631130 := by
  have s5 := ndPropCount_eq_alternating_sum isDummyInvariant_propBalancedMonotone 5
  have s6 := ndPropCount_eq_alternating_sum isDummyInvariant_propBalancedMonotone 6
  have s7 := ndPropCount_eq_alternating_sum isDummyInvariant_propBalancedMonotone 7
  rw [← ndCountBM_def, sum_range_five_alt] at s5
  rw [← ndCountBM_def, sum_range_six_alt] at s6
  rw [← ndCountBM_def, sum_range_seven_alt] at s7
  simp only [← countBM_def, countBM_zero, countBM_one, countBM_two, countBM_three,
    countBM_four, h5, h6, h7] at s5 s6 s7; omega

/-- Table 2 (`main.tex:547-566`, $0 \le n \le 4$): unconditional exact unate counts. -/
theorem table2_unate_small :
    countU 0 = 2 ∧ ndCountU 0 = 2 ∧ countU 1 = 4 ∧ ndCountU 1 = 2 ∧
    countU 2 = 14 ∧ ndCountU 2 = 8 ∧ countU 3 = 104 ∧ ndCountU 3 = 72 ∧
    countU 4 = 2170 ∧ ndCountU 4 = 1824 := by
  have h := unate_small_counts
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    countU_three, ndCountU_three, countU_four, ndCountU_four⟩

/-- Table 2 (`main.tex:547-566`, $5 \le n \le 9$): exact unate and non-degenerate unate counts
derived from the Dedekind numbers $\mathsf{M}_5, \dots, \mathsf{M}_9$ via Subsection 3.2. -/
theorem table2_unate_of_dedekind
    (h5 : countM 5 = 7581) (h6 : countM 6 = 7828354)
    (h7 : countM 7 = 2414682040998)
    (h8 : countM 8 = 56130437228687557907788)
    (h9 : countM 9 = 286386577668298411128469151667598498812366) :
    countU 5 = 230540 ∧ ndCountU 5 = 220608 ∧
    countU 6 = 499596550 ∧ ndCountU 6 = 498243968 ∧
    countU 7 = 309075799150640 ∧ ndCountU 7 = 309072306743552 ∧
    countU 8 = 14369391928071394429416818 ∧
    ndCountU 8 = 14369391925598802012151296 ∧
    countU 9 = 146629927766168786368451678290041110762316052 ∧
    ndCountU 9 = 146629927766168786239127150948525247729660416 := by
  have u5 := countU_eq_sum_countM 5; rw [sum_scale_two_five] at u5
  have ndu5 := ndCountU_eq_sum_countM 5; rw [sum_range_five_alt] at ndu5
  have u6 := countU_eq_sum_countM 6; rw [sum_scale_two_six] at u6
  have ndu6 := ndCountU_eq_sum_countM 6; rw [sum_range_six_alt] at ndu6
  have u7 := countU_eq_sum_countM 7; rw [sum_scale_two_seven] at u7
  have ndu7 := ndCountU_eq_sum_countM 7; rw [sum_range_seven_alt] at ndu7
  have u8 := countU_eq_sum_countM 8; rw [sum_scale_two_eight] at u8
  have ndu8 := ndCountU_eq_sum_countM 8; rw [sum_range_eight_alt] at ndu8
  have u9 := countU_eq_sum_countM 9; rw [sum_scale_two_nine] at u9
  have ndu9 := ndCountU_eq_sum_countM 9; rw [sum_range_nine_alt] at ndu9
  simp only [countM_zero, countM_one_eq, countM_two_eq, countM_three, countM_four,
    h5, h6, h7, h8, h9] at u5 ndu5 u6 ndu6 u7 ndu7 u8 ndu8 u9 ndu9
  norm_num at ndu5 ndu6 ndu7 ndu8 ndu9
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- Table 3 (`main.tex:573-590`, $0 \le n \le 4$): unconditional balanced-unate counts. -/
theorem table3_balUnate_small :
    countBU 0 = 0 ∧ ndCountBU 0 = 0 ∧ countBU 1 = 2 ∧ ndCountBU 1 = 2 ∧
    countBU 2 = 4 ∧ ndCountBU 2 = 0 ∧ countBU 3 = 14 ∧ ndCountBU 3 = 8 ∧
    countBU 4 = 296 ∧ ndCountBU 4 = 256 := by
  have h := unate_small_counts
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2,
    countBU_three, ndCountBU_three, countBU_four, ndCountBU_four⟩

/-- Table 3 (`main.tex:573-590`, $5 \le n \le 7$): exact balanced-unate and non-degenerate
balanced-unate counts derived from $\mathsf{BM}_5, \mathsf{BM}_6, \mathsf{BM}_7$ via Subsection
3.2. -/
theorem table3_balUnate_of_countBM
    (h5 : countBM 5 = 621) (h6 : countBM 6 = 492288) (h7 : countBM 7 = 81203064840) :
    countBU 5 = 18202 ∧ ndCountBU 5 = 16832 ∧
    countBU 6 = 31392428 ∧ ndCountBU 6 = 31287424 ∧
    countBU 7 = 10393772159334 ∧ ndCountBU 7 = 10393552784640 := by
  have bu5 := countBU_eq_sum_countBM 5; rw [sum_scale_two_five] at bu5
  have ndbu5 := ndCountBU_eq_sum_countBM 5; rw [sum_range_five_alt] at ndbu5
  have bu6 := countBU_eq_sum_countBM 6; rw [sum_scale_two_six] at bu6
  have ndbu6 := ndCountBU_eq_sum_countBM 6; rw [sum_range_six_alt] at ndbu6
  have bu7 := countBU_eq_sum_countBM 7; rw [sum_scale_two_seven] at bu7
  have ndbu7 := ndCountBU_eq_sum_countBM 7; rw [sum_range_seven_alt] at ndbu7
  simp only [countBM_zero, countBM_one, countBM_two, countBM_three, countBM_four,
    h5, h6, h7] at bu5 ndbu5 bu6 ndbu6 bu7 ndbu7
  norm_num at ndbu5 ndbu6 ndbu7
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Table 4 (`main.tex:632-651`, $0 \le n \le 4$): unconditional exact counts of equivalence
classes of non-degenerate monotone functions. -/
theorem table4_ndEquivCountM_small :
    ndEquivCountM 0 = 2 ∧ ndEquivCountM 1 = 1 ∧ ndEquivCountM 2 = 2 ∧
    ndEquivCountM 3 = 5 ∧ ndEquivCountM 4 = 20 :=
  ⟨ndEquivCountM_zero, monotone_equiv_small_counts.2.2.2.1,
    monotone_equiv_small_counts.2.2.2.2.2.1, ndEquivCountM_three, ndEquivCountM_four⟩

/-- Table 4 (`main.tex:632-651`, $5 \le n \le 9$): non-degenerate monotone equivalence counts
derived from $[M]_5, \dots, [M]_9$ via Proposition 9 (`ndEquivCountM_succ`). -/
theorem table4_ndEquivCountM_of_equivCountM
    (h5 : equivCountM 5 = 210) (h6 : equivCountM 6 = 16353)
    (h7 : equivCountM 7 = 490013148)
    (h8 : equivCountM 8 = 1392195548889993358)
    (h9 : equivCountM 9 = 789204635842035040527740846300252680) :
    ndEquivCountM 5 = 180 ∧ ndEquivCountM 6 = 16143 ∧
    ndEquivCountM 7 = 489996795 ∧ ndEquivCountM 8 = 1392195548399980210 ∧
    ndEquivCountM 9 = 789204635842035039135545297410259322 := by
  have d5 := ndEquivCountM_succ 4; rw [equivCountM_four, h5] at d5
  have d6 := ndEquivCountM_succ 5; rw [h5, h6] at d6
  have d7 := ndEquivCountM_succ 6; rw [h6, h7] at d7
  have d8 := ndEquivCountM_succ 7; rw [h7, h8] at d8
  have d9 := ndEquivCountM_succ 8; rw [h8, h9] at d9
  exact ⟨d5, d6, d7, d8, d9⟩

/-- Table 5 (`main.tex:665-682`, $0 \le n \le 4$): unconditional balanced-monotone
equivalence counts. -/
theorem table5_bm_equiv_small :
    equivCountBM 0 = 0 ∧ ndEquivCountBM 0 = 0 ∧ equivCountBM 1 = 1 ∧ ndEquivCountBM 1 = 1 ∧
    equivCountBM 2 = 1 ∧ ndEquivCountBM 2 = 0 ∧ equivCountBM 3 = 2 ∧ ndEquivCountBM 3 = 1 ∧
    equivCountBM 4 = 4 ∧ ndEquivCountBM 4 = 2 := by
  have h := monotone_equiv_small_counts
  exact ⟨equivCountBM_zero, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2,
    equivCountBM_three, ndEquivCountBM_three, equivCountBM_four, ndEquivCountBM_four⟩

/-- Table 5 (`main.tex:665-682`, $5 \le n \le 6$): non-degenerate balanced-monotone equivalence
counts derived from $[BM]_5, [BM]_6$ via Proposition 9. -/
theorem table5_ndEquivCountBM_of_equivCountBM
    (h5 : equivCountBM 5 = 16) (h6 : equivCountBM 6 = 951) :
    ndEquivCountBM 5 = 12 ∧ ndEquivCountBM 6 = 935 := by
  have d5 := ndEquivCountBM_succ 4; rw [equivCountBM_four, h5] at d5
  have d6 := ndEquivCountBM_succ 5; rw [h5, h6] at d6
  exact ⟨d5, d6⟩

/-- Table 6 (`main.tex:753-769`, $0 \le n \le 3$): unconditional unate equivalence counts. -/
theorem table6_u_equiv_small :
    equivCountU 0 = 2 ∧ ndEquivCountU 0 = 2 ∧ equivCountU 1 = 4 ∧ ndEquivCountU 1 = 2 ∧
    equivCountU 2 = 10 ∧ ndEquivCountU 2 = 6 ∧ equivCountU 3 = 34 ∧ ndEquivCountU 3 = 24 := by
  have h := unate_equiv_small_counts
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    equivCountU_three, ndEquivCountU_three⟩

/-- Table 6 (`main.tex:753-769`, $4 \le n \le 6$): non-degenerate unate equivalence counts
derived from $[U]_4, [U]_5, [U]_6$ via Proposition 9. -/
theorem table6_ndEquivCountU_of_equivCountU
    (h4 : equivCountU 4 = 200) (h5 : equivCountU 5 = 3466) (h6 : equivCountU 6 = 829774) :
    ndEquivCountU 4 = 166 ∧ ndEquivCountU 5 = 3266 ∧ ndEquivCountU 6 = 826308 := by
  have d4 := ndEquivCountU_succ 3; rw [equivCountU_three, h4] at d4
  have d5 := ndEquivCountU_succ 4; rw [h4, h5] at d5
  have d6 := ndEquivCountU_succ 5; rw [h5, h6] at d6
  exact ⟨d4, d5, d6⟩

/-- Table 7 (`main.tex:776-792`, $0 \le n \le 3$): unconditional balanced-unate equivalence
counts. -/
theorem table7_bu_equiv_small :
    equivCountBU 0 = 0 ∧ ndEquivCountBU 0 = 0 ∧ equivCountBU 1 = 2 ∧ ndEquivCountBU 1 = 2 ∧
    equivCountBU 2 = 2 ∧ ndEquivCountBU 2 = 0 ∧ equivCountBU 3 = 6 ∧ ndEquivCountBU 3 = 4 := by
  have h := unate_equiv_small_counts
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    equivCountBU_three, ndEquivCountBU_three⟩

/-- Table 7 (`main.tex:776-792`, $4 \le n \le 6$): non-degenerate balanced-unate equivalence
counts derived from $[BU]_4, [BU]_5, [BU]_6$ via Proposition 9. -/
theorem table7_ndEquivCountBU_of_equivCountBU
    (h4 : equivCountBU 4 = 24) (h5 : equivCountBU 5 = 254) (h6 : equivCountBU 6 = 50172) :
    ndEquivCountBU 4 = 18 ∧ ndEquivCountBU 5 = 230 ∧ ndEquivCountBU 6 = 49918 := by
  have d4 := ndEquivCountBU_succ 3; rw [equivCountBU_three, h4] at d4
  have d5 := ndEquivCountBU_succ 4; rw [h4, h5] at d5
  have d6 := ndEquivCountBU_succ 5; rw [h5, h6] at d6
  exact ⟨d4, d5, d6⟩

end Papers.arxiv_2304_14069
