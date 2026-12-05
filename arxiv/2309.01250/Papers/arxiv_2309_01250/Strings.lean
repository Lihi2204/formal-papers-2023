module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Strings, Cyclic Rotations, Sentinel Padding, and Binary Search for LCS and LPS

This module formalizes the combinatorial string foundations of Cantone, Faro, Pavone, and Viola,
*Longest Common Substring and Longest Palindromic Substring in $\tilde{\mathcal{O}}(\sqrt{n})$
Time* (`arXiv:2309.01250`):

- Section 2 (`sec:preliminaries`, `main.tex:175-186`): strings, substrings, palindromes, cyclic
  rightward rotation `rotRight` ($\vv{x}^j$), leftward inverse `rotLeft`, and reversal `revStr`.
- Section 3 (`sec:lcs`, `main.tex:207-302`): common $d$-substrings (`HasCommonSubstr`), LCS length
  (`lcsLength`), sentinel padding to power-of-two length (`padLen`, `padLCSLeft`, `padLCSRight`)
  and exact equivalence between non-circular and circular common substrings, together with the
  oracle predicates `psiPred` (Eq. (1), `main.tex:271-277`) and `phiPred` (Eq. (2),
  `main.tex:295-301`).
- Section 4 (`fig:schema_varphi`, `main.tex:515-539`): the leftward-rotation prefix identity for
  `phiPred` and a concrete counterexample showing that the literal rightward shift $\mathrm{ROT}_i$
  in Fig. 5 computes `phiPred` at index $(-i) \bmod n$ rather than $i$.
- Section 5 (`sec:lps`, `main.tex:555-578`): palindromic $d$-substrings (`HasPalSubstr`), LPS
  length (`lpsLength`, bridged to `Cslib.Algorithms.Lean.Palindrome.longestPalindrome`), the
  palindromic predicate `rhoPred`, the reversal-rotation identity justifying the
  depth-$\mathcal{O}(\log^2 n)$ oracle $U_\rho$, and a 5-sentinel power-of-two padding preserving
  LPS length.
- Binary search: a counterexample showing that the literal floor-midpoint loop of Fig. 1
  (`main.tex:219-245`) stalls at a fixed point when $r = \ell + 1$, the repaired upper-midpoint
  binary search (`binSearchMax`), a counterexample showing that a single binary search over
  palindromic substring lengths fails (`main.tex:563`), and the repaired parity-split binary
  search (`lpsBinSearch`).
-/

public section

namespace Papers.arxiv_2309_01250

open Cslib.Algorithms.Lean.Palindrome

variable {α : Type*} {n : ℕ}

/-! ### Modular Arithmetic Helpers -/

private theorem add_sub_mod_add_modEq (n a b : ℕ) (hn : 0 < n) :
    a + (n - b % n) + b ≡ a [MOD n] := by
  have hb : b % n < n := Nat.mod_lt b hn
  have hdiv : n * (b / n) + b % n = b := Nat.div_add_mod b n
  have hsum : a + (n - b % n) + b = a + n * (b / n + 1) := by
    have : n * (b / n + 1) = n * (b / n) + n := by ring
    omega
  rw [Nat.ModEq, hsum, Nat.add_mul_mod_self_left]

/-! ### Cyclic Rotations and String Reversal -/

/-- Cyclic rightward rotation $\vv{x}^j$ (`main.tex:185`, `main.tex:346`): the character at
position `i` moves to `(i + j) % n`, so position `k` receives `x[(k - j) % n]`. -/
@[expose] def rotRight (x : Fin n → α) (j : ℕ) : Fin n → α :=
  fun k ↦ x ⟨(k.val + (n - j % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Cyclic leftward rotation by `j` positions (the inverse of `rotRight`): position `k` receives
`x[(k + j) % n]`. -/
@[expose] def rotLeft (x : Fin n → α) (j : ℕ) : Fin n → α :=
  fun k ↦ x ⟨(k.val + j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Full reversal of a length-`n` string: position `k` receives `x[n - 1 - k]`. -/
@[expose] def revStr (x : Fin n → α) : Fin n → α :=
  fun k ↦ x ⟨n - 1 - k.val, by omega⟩

/-- Pointwise evaluation of `rotRight x j` at index `k`. -/
theorem rotRight_apply (x : Fin n → α) (j : ℕ) (k : Fin n) :
    rotRight x j k = x ⟨(k.val + (n - j % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ :=
  rfl

/-- `rotRight` depends only on the shift modulo `n`. -/
theorem rotRight_mod (x : Fin n → α) (j : ℕ) : rotRight x (j % n) = rotRight x j := by
  funext k
  simp [rotRight]

/-- Pointwise evaluation of `revStr x` at index `k`. -/
theorem revStr_apply (x : Fin n → α) (k : Fin n) :
    revStr x k = x ⟨n - 1 - k.val, by omega⟩ :=
  rfl

@[simp]
theorem rotRight_zero (x : Fin n → α) : rotRight x 0 = x := by
  funext k
  simp [rotRight, Nat.mod_eq_of_lt k.isLt]

@[simp]
theorem rotLeft_zero (x : Fin n → α) : rotLeft x 0 = x := by
  funext k
  simp [rotLeft, Nat.mod_eq_of_lt k.isLt]

/-- Composing two rightward cyclic rotations adds the shift amounts. -/
theorem rotRight_rotRight (x : Fin n → α) (j i : ℕ) :
    rotRight (rotRight x j) i = rotRight x (j + i) := by
  funext k
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  simp only [rotRight]
  congr 1
  apply Fin.ext
  have h1 : (k.val + (n - i % n)) % n + (n - j % n) ≡
      k.val + (n - i % n) + (n - j % n) [MOD n] :=
    Nat.ModEq.add_right _ (Nat.mod_modEq _ n)
  have hstep1 : k.val + (n - i % n) + (n - j % n) + (j + i) =
      (k.val + (n - i % n) + i) + (n - j % n) + j := by omega
  have h2 : k.val + (n - i % n) + (n - j % n) + (j + i) ≡ k.val [MOD n] := by
    rw [hstep1]
    exact (add_sub_mod_add_modEq n _ j hn).trans (add_sub_mod_add_modEq n k.val i hn)
  have h3 : k.val + (n - (j + i) % n) + (j + i) ≡ k.val [MOD n] :=
    add_sub_mod_add_modEq n k.val (j + i) hn
  exact h1.trans (Nat.ModEq.add_right_cancel' (j + i) (h2.trans h3.symm))

/-- Composing two leftward cyclic rotations adds the shift amounts. -/
theorem rotLeft_rotLeft (x : Fin n → α) (j i : ℕ) :
    rotLeft (rotLeft x j) i = rotLeft x (j + i) := by
  funext k
  simp only [rotLeft]
  congr 1
  apply Fin.ext
  calc ((k.val + i) % n + j) % n = (k.val + i + j) % n := Nat.mod_add_mod _ _ _
    _ = (k.val + (j + i)) % n := by ring_nf

/-- `rotLeft` is the left inverse of `rotRight`. -/
theorem rotLeft_rotRight (x : Fin n → α) (j : ℕ) : rotLeft (rotRight x j) j = x := by
  funext k
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  simp only [rotLeft, rotRight]
  congr 1
  apply Fin.ext
  have h1 : (k.val + j) % n + (n - j % n) ≡ k.val + (n - j % n) + j [MOD n] := by
    have := Nat.ModEq.add_right (n - j % n) (Nat.mod_modEq (k.val + j) n)
    rwa [show k.val + j + (n - j % n) = k.val + (n - j % n) + j by omega] at this
  have h2 := h1.trans (add_sub_mod_add_modEq n k.val j hn)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt k.isLt] using h2

/-- `rotRight` is the left inverse of `rotLeft`. -/
theorem rotRight_rotLeft (x : Fin n → α) (j : ℕ) : rotRight (rotLeft x j) j = x := by
  funext k
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  simp only [rotLeft, rotRight]
  congr 1
  apply Fin.ext
  have h1 : (k.val + (n - j % n)) % n + j ≡ k.val + (n - j % n) + j [MOD n] :=
    Nat.ModEq.add_right j (Nat.mod_modEq _ n)
  have h2 := h1.trans (add_sub_mod_add_modEq n k.val j hn)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt k.isLt] using h2

/-- `rotRight` by `j` moves index `i` to `(i + j) % n`. -/
theorem rotRight_apply_add (x : Fin n → α) (i : Fin n) (j : ℕ) :
    rotRight x j ⟨(i.val + j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = x i := by
  simpa [rotLeft] using congrFun (rotLeft_rotRight x j) i

/-- `rotRight` by `j` agrees with `rotLeft` by `n - j % n`. -/
theorem rotRight_eq_rotLeft (x : Fin n → α) (j : ℕ) :
    rotRight x j = rotLeft x (n - j % n) := rfl

@[simp]
theorem revStr_revStr (x : Fin n → α) : revStr (revStr x) = x := by
  funext k
  simp only [revStr]
  congr 1
  apply Fin.ext
  dsimp only
  have hk := k.isLt
  omega

/-- Key reversal-rotation identity (`main.tex:576`): rotating the reversed string `revStr x`
rightward by `d` places the reversed prefix `x[d - 1], …, x[0]` in positions `0, …, d - 1`. -/
theorem rotRight_revStr_apply (x : Fin n → α) {d t : ℕ} (ht : t < d) (hd : d ≤ n) :
    rotRight (revStr x) d ⟨t, by omega⟩ = x ⟨d - 1 - t, by omega⟩ := by
  simp only [rotRight, revStr]
  congr 1
  apply Fin.ext
  dsimp only
  rcases eq_or_lt_of_le hd with rfl | hlt
  · simp [Nat.mod_eq_of_lt ht]
  · have hmod : d % n = d := Nat.mod_eq_of_lt hlt
    have hlt' : t + (n - d) < n := by omega
    have hval : (t + (n - d % n)) % n = t + (n - d) := by
      rw [hmod, Nat.mod_eq_of_lt hlt']
    rw [hval]
    omega

/-! ### Common Substrings and Longest Common Substring (LCS) -/

/-- `x` and `y` have a common substring of length `d` (`main.tex:111, 185`). -/
def HasCommonSubstr (x y : List α) (d : ℕ) : Prop :=
  ∃ s : List α, s.length = d ∧ s <:+: x ∧ s <:+: y

/-- Index characterization of `HasCommonSubstr`: `x` and `y` share a contiguous `d`-substring
starting at indices `i` and `j` with `i + d ≤ x.length` and `j + d ≤ y.length`. -/
theorem hasCommonSubstr_iff_exists_indices (x y : List α) (d : ℕ) :
    HasCommonSubstr x y d ↔
      ∃ i j : ℕ, i + d ≤ x.length ∧ j + d ≤ y.length ∧
        ∀ t < d, x[i + t]? = y[j + t]? := by
  constructor
  · rintro ⟨s, rfl, ⟨a₁, b₁, hx⟩, ⟨a₂, b₂, hy⟩⟩
    have hxlen : a₁.length + s.length ≤ x.length := by rw [← hx]; simp
    have hylen : a₂.length + s.length ≤ y.length := by rw [← hy]; simp
    refine ⟨a₁.length, a₂.length, hxlen, hylen, fun t ht ↦ ?_⟩
    have h1 : x[a₁.length + t]? = some (s[t]'ht) := by
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      subst hx
      simp [List.getElem_append_right, List.getElem_append_left, ht]
    have h2 : y[a₂.length + t]? = some (s[t]'ht) := by
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      subst hy
      simp [List.getElem_append_right, List.getElem_append_left, ht]
    exact h1.trans h2.symm
  · rintro ⟨i, j, hi, hj, hmatch⟩
    refine ⟨x.extract i (i + d), ?_, ?_, ?_⟩
    · simp [List.extract_eq_take_drop]; omega
    · refine ⟨x.take i, x.drop (i + d), ?_⟩
      rw [List.extract_eq_take_drop, List.append_assoc]
      conv_rhs => rw [← List.take_append_drop i x, ← List.take_append_drop d (x.drop i)]
      rw [List.drop_drop, Nat.add_sub_cancel_left]
    · have heq : x.extract i (i + d) = y.extract j (j + d) := by
        apply List.ext_getElem
        · simp [List.extract_eq_take_drop]; omega
        · intro t ht1 ht2
          have ht : t < d := by
            simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at ht1
            omega
          simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
          have hq := hmatch t ht
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
          exact Option.some.inj hq
      rw [heq]
      refine ⟨y.take j, y.drop (j + d), ?_⟩
      rw [List.extract_eq_take_drop, List.append_assoc]
      conv_rhs => rw [← List.take_append_drop j y, ← List.take_append_drop d (y.drop j)]
      rw [List.drop_drop, Nat.add_sub_cancel_left]

/-- Every pair of strings shares the empty substring of length `0`. -/
theorem hasCommonSubstr_zero (x y : List α) : HasCommonSubstr x y 0 :=
  ⟨[], rfl, List.nil_infix, List.nil_infix⟩

/-- Downward monotonicity of common substring existence: a common `d`-substring yields a common
`d'`-substring for every `d' ≤ d` (`main.tex:216-222`). -/
theorem HasCommonSubstr.mono {x y : List α} {d d' : ℕ} (h : HasCommonSubstr x y d) (hle : d' ≤ d) :
    HasCommonSubstr x y d' := by
  obtain ⟨s, rfl, hx, hy⟩ := h
  refine ⟨s.take d', List.length_take_of_le hle, ?_, ?_⟩
  · exact (List.take_prefix d' s).isInfix.trans hx
  · exact (List.take_prefix d' s).isInfix.trans hy

/-- A common substring cannot be longer than either string. -/
theorem HasCommonSubstr.le_min_length {x y : List α} {d : ℕ} (h : HasCommonSubstr x y d) :
    d ≤ min x.length y.length := by
  obtain ⟨s, rfl, hx, hy⟩ := h
  exact le_min hx.length_le hy.length_le

/-- Decidable check for `HasCommonSubstr x y d` via bounded index search. -/
instance instDecidableHasCommonSubstr [DecidableEq α] (x y : List α) (d : ℕ) :
    Decidable (HasCommonSubstr x y d) :=
  decidable_of_iff
    (∃ i : Fin (x.length + 1), ∃ j : Fin (y.length + 1),
      i.val + d ≤ x.length ∧ j.val + d ≤ y.length ∧
        ∀ t : Fin d, x[i.val + t.val]? = y[j.val + t.val]?)
    (by
      rw [hasCommonSubstr_iff_exists_indices]
      constructor
      · rintro ⟨i, j, hi, hj, h⟩
        exact ⟨i.val, j.val, hi, hj, fun t ht ↦ h ⟨t, ht⟩⟩
      · rintro ⟨i, j, hi, hj, h⟩
        exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hi, hj, fun t ↦ h t.val t.isLt⟩)

/-- The length of the Longest Common Substring (LCS) of `x` and `y`. -/
def lcsLength [DecidableEq α] (x y : List α) : ℕ :=
  Nat.findGreatest (HasCommonSubstr x y) (min x.length y.length)

/-- `x` and `y` have a common `d`-substring iff `d ≤ lcsLength x y`. -/
theorem hasCommonSubstr_iff_le_lcsLength [DecidableEq α] (x y : List α) (d : ℕ) :
    HasCommonSubstr x y d ↔ d ≤ lcsLength x y := by
  constructor
  · intro h
    exact Nat.le_findGreatest h.le_min_length h
  · intro hle
    exact (Nat.findGreatest_spec (Nat.zero_le _) (hasCommonSubstr_zero x y)).mono hle

/-- `lcsLength x y` is bounded by `min x.length y.length`. -/
theorem lcsLength_le_min [DecidableEq α] (x y : List α) :
    lcsLength x y ≤ min x.length y.length :=
  Nat.findGreatest_le _

/-! ### Oracle Predicates $\varphi_{(x,y)}$ (Eq. 2) and $\psi_{(x,y)}$ (Eq. 1) -/

/-- The verification predicate $\varphi_{(x,y)}(i, j, d)$ (`main.tex:295-301`, Eq. (2)):
returns `true` iff the circular $d$-substrings of $\vv{x}^j$ and $y$ starting at position `i`
agree. -/
@[expose] def phiPred [DecidableEq α] (x y : Fin n → α) (i j d : ℕ) : Bool :=
  decide (∀ t : Fin d,
    ∀ (h : 0 < n),
      rotRight x j ⟨(i + t.val) % n, Nat.mod_lt _ h⟩ = y ⟨(i + t.val) % n, Nat.mod_lt _ h⟩)

/-- The search predicate $\psi_{(x,y)}(j, d)$ (`main.tex:271-277`, Eq. (1)):
returns `true` iff $\vv{x}^j$ and $y$ share a circular $d$-substring at some position `i`. -/
@[expose] def psiPred [DecidableEq α] (x y : Fin n → α) (j d : ℕ) : Bool :=
  decide (∃ i : Fin n, phiPred x y i.val j d = true)

/-- Existence of a circular common $d$-substring between `x` and `y` (`main.tex:253`). -/
def HasCircCommonSubstr (x y : Fin n → α) (d : ℕ) : Prop :=
  ∃ i j : Fin n, ∀ t : Fin d,
    x ⟨(i.val + t.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ =
      y ⟨(j.val + t.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Characterization of `phiPred x y i j d = true`. -/
theorem phiPred_eq_true_iff [DecidableEq α] (hn : 0 < n) (x y : Fin n → α) (i j d : ℕ) :
    phiPred x y i j d = true ↔
      ∀ t : Fin d,
        rotRight x j ⟨(i + t.val) % n, Nat.mod_lt _ hn⟩ =
          y ⟨(i + t.val) % n, Nat.mod_lt _ hn⟩ := by
  simp only [phiPred, decide_eq_true_eq]
  exact ⟨fun h t ↦ h t hn, fun h t _ ↦ h t⟩

/-- Characterization of `psiPred x y j d = true`. -/
theorem psiPred_eq_true_iff [DecidableEq α] (x y : Fin n → α) (j d : ℕ) :
    psiPred x y j d = true ↔ ∃ i : Fin n, phiPred x y i.val j d = true := by
  simp [psiPred]

/-- `psiPred x y j d` coincides with `psiPred (rotRight x j) y 0 d`, matching Fig. 3
(`main.tex:431`). -/
theorem psiPred_eq_zero_rotRight [DecidableEq α] (x y : Fin n → α) (j d : ℕ) :
    psiPred x y j d = psiPred (rotRight x j) y 0 d := by
  simp [psiPred, phiPred]

/-- A fixed-prefix check (`FPM`, `main.tex:400`) on `x` and `y` for length `d ≤ n` is
`phiPred x y 0 0 d`. -/
theorem phiPred_zero_zero_iff [DecidableEq α] (x y : Fin n → α) {d : ℕ} (hd : d ≤ n) :
    phiPred x y 0 0 d = true ↔ ∀ (t : ℕ) (ht : t < d), x ⟨t, by omega⟩ = y ⟨t, by omega⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [phiPred]
  · rw [phiPred_eq_true_iff hn]
    constructor
    · intro h t ht
      have := h ⟨t, ht⟩
      simpa [rotRight_zero, Nat.mod_eq_of_lt (by omega : t < n)] using this
    · intro h t
      simpa [rotRight_zero, Nat.mod_eq_of_lt (by omega : t.val < n)] using h t.val t.isLt

/-- Leftward rotation by `i` moves position `i` to position `0`, so `FPM` on
`(rotLeft (rotRight x j) i, rotLeft y i)` computes `phiPred x y i j d` exactly. -/
theorem phiPred_eq_fpm_rotLeft [DecidableEq α] (x y : Fin n → α) (i j : ℕ) {d : ℕ} (hd : d ≤ n) :
    phiPred (rotLeft (rotRight x j) i) (rotLeft y i) 0 0 d = phiPred x y i j d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [phiPred]
  · apply Bool.eq_iff_iff.mpr
    rw [phiPred_zero_zero_iff _ _ hd, phiPred_eq_true_iff hn]
    constructor
    · intro h t
      have := h t.val t.isLt
      simpa [rotLeft, Nat.add_comm] using this
    · intro h t ht
      have := h ⟨t, ht⟩
      simpa [rotLeft, Nat.add_comm] using this

/-- Existence of a shift `j` with `psiPred x y j d = true` is equivalent to
`HasCircCommonSubstr x y d`. -/
theorem exists_psiPred_iff_hasCircCommonSubstr [DecidableEq α] (x y : Fin n → α) (d : ℕ) :
    (∃ j : Fin n, psiPred x y j.val d = true) ↔ HasCircCommonSubstr x y d := by
  constructor
  · rintro ⟨j, hj⟩
    rw [psiPred_eq_true_iff] at hj
    obtain ⟨i, hi⟩ := hj
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    rw [phiPred_eq_true_iff hn] at hi
    refine ⟨⟨(i.val + (n - j.val % n)) % n, Nat.mod_lt _ hn⟩, i, fun t ↦ ?_⟩
    have ht := hi t
    simp only [rotRight] at ht
    convert ht using 2
    apply Fin.ext
    calc ((i.val + (n - j.val % n)) % n + t.val) % n
        = (i.val + (n - j.val % n) + t.val) % n := Nat.mod_add_mod _ _ _
      _ = (i.val + t.val + (n - j.val % n)) % n := by ring_nf
      _ = ((i.val + t.val) % n + (n - j.val % n)) % n := (Nat.mod_add_mod _ _ _).symm
  · rintro ⟨a, b, hmatch⟩
    have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
    set s := (b.val + (n - a.val)) % n with hs_def
    refine ⟨⟨s, Nat.mod_lt _ hn⟩, ?_⟩
    rw [psiPred_eq_true_iff]
    refine ⟨b, ?_⟩
    rw [phiPred_eq_true_iff hn]
    intro t
    have ht := hmatch t
    simp only [rotRight]
    convert ht using 2
    apply Fin.ext
    have hs_lt : s < n := Nat.mod_lt _ hn
    have h1 : (b.val + t.val) % n + (n - s % n) ≡ (b.val + t.val) + (n - s % n) [MOD n] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ n)
    have h2 : (b.val + t.val) + (n - s % n) + s ≡ b.val + t.val [MOD n] :=
      add_sub_mod_add_modEq n (b.val + t.val) s hn
    have h3 : a.val + t.val + s ≡ b.val + t.val [MOD n] := by
      have hba : a.val + t.val + (b.val + (n - a.val)) = b.val + t.val + n := by
        have ha := a.isLt; omega
      have hs_eq : a.val + t.val + s ≡ a.val + t.val + (b.val + (n - a.val)) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ n)
      refine hs_eq.trans ?_
      rw [hba, Nat.ModEq, Nat.add_mod_right]
    exact h1.trans (Nat.ModEq.add_right_cancel' s (h2.trans h3.symm))

/-- Equivalence with the existential test written in Fig. 1 line 4 (`main.tex:241`), which checks
`rotRight x j [i .. i+d-1] = y [j .. j+d-1]`. -/
theorem fig1_line4_iff_hasCircCommonSubstr (x y : Fin n → α) (d : ℕ) :
    (∃ i j : Fin n, ∀ t : Fin d,
      rotRight x j ⟨(i.val + t.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ =
        y ⟨(j.val + t.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) ↔
      HasCircCommonSubstr x y d := by
  constructor
  · rintro ⟨i, j, h⟩
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    refine ⟨⟨(i.val + (n - j.val % n)) % n, Nat.mod_lt _ hn⟩, j, fun t ↦ ?_⟩
    have ht := h t
    simp only [rotRight] at ht
    convert ht using 2
    apply Fin.ext
    calc ((i.val + (n - j.val % n)) % n + t.val) % n
        = (i.val + (n - j.val % n) + t.val) % n := Nat.mod_add_mod _ _ _
      _ = (i.val + t.val + (n - j.val % n)) % n := by ring_nf
      _ = ((i.val + t.val) % n + (n - j.val % n)) % n := (Nat.mod_add_mod _ _ _).symm
  · rintro ⟨a, b, h⟩
    have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
    refine ⟨⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩, b, fun t ↦ ?_⟩
    have ht := h t
    simp only [rotRight]
    convert ht using 2
    apply Fin.ext
    have hb : b.val % n = b.val := Nat.mod_eq_of_lt b.isLt
    have h1 : ((a.val + b.val) % n + t.val) % n + (n - b.val % n) ≡
        (a.val + b.val) % n + t.val + (n - b.val) [MOD n] := by
      rw [hb]
      exact Nat.ModEq.add_right _ (Nat.mod_modEq _ n)
    have h2 : (a.val + b.val) % n + t.val + (n - b.val) ≡
        a.val + b.val + t.val + (n - b.val) [MOD n] := by
      exact Nat.ModEq.add_right _ (Nat.ModEq.add_right _ (Nat.mod_modEq _ n))
    have h3 : a.val + b.val + t.val + (n - b.val) = a.val + t.val + n := by
      have := b.isLt; omega
    refine (h1.trans h2).trans ?_
    rw [h3, Nat.ModEq, Nat.add_mod_right]

/-! ### Discrepancy #3: Rightward `ROT_i` in Fig. 5 vs. Eq. (2) -/

/-- Exact value computed by the literal Fig. 5 register evolution (`main.tex:527-535`):
applying rightward `ROT` by `i` to both `rotRight x j` and `y` and then `FPM` computes
`phiPred x y ((n - i % n) % n) j d`, i.e., position `(-i) mod n` rather than position `i`. -/
theorem fig5_phi_formula_eq_neg_index [DecidableEq α] (x y : Fin n → α) (i j : ℕ)
    {d : ℕ} (hd : d ≤ n) :
    phiPred (rotRight x (j + i)) (rotRight y i) 0 0 d =
      phiPred x y ((n - i % n) % n) j d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [phiPred]
  · rw [← rotRight_rotRight x j i]
    have hrot : ∀ z : Fin n → α, rotRight z i = rotLeft z ((n - i % n) % n) := fun z ↦ by
      funext k
      simp only [rotRight, rotLeft]
      congr 1
      apply Fin.ext
      dsimp only
      exact (Nat.ModEq.add_left k.val (Nat.mod_modEq (n - i % n) n)).symm
    rw [hrot (rotRight x j), hrot y]
    exact phiPred_eq_fpm_rotLeft x y ((n - i % n) % n) j hd

/-- Counterexample for Fig. 5 (`main.tex:527-535`): on length-`4 = 2²` sentinel-padded binary
strings `x = 100$` and `y = 000%` (satisfying all Section 3 assumptions) with `i = 1, j = 0, d = 2`,
Eq. (2) evaluates to `phiPred x y 1 0 2 = true` (since `x[1..2] = 00 = y[1..2]`), whereas the
literal Fig. 5 output `phiPred (rotRight x (0 + 1)) (rotRight y 1) 0 0 2` evaluates to `false`. -/
theorem fig5_phi_ne_eq2_counterexample :
    let x : Fin 4 → Sum Bool Bool :=
      fun k ↦ match k with
        | 0 => Sum.inl true | 1 => Sum.inl false | 2 => Sum.inl false | 3 => Sum.inr false
    let y : Fin 4 → Sum Bool Bool :=
      fun k ↦ match k with
        | 0 => Sum.inl false | 1 => Sum.inl false | 2 => Sum.inl false | 3 => Sum.inr true
    phiPred x y 1 0 2 = true ∧
      phiPred (rotRight x (0 + 1)) (rotRight y 1) 0 0 2 = false := by
  decide

/-! ### Sentinel Padding Reduction for LCS (`main.tex:230-253`) -/

/-- Smallest power of two strictly greater than `m`: `2^(Nat.log 2 m + 1)`. -/
@[expose] def padLen (m : ℕ) : ℕ := 2 ^ (Nat.log 2 m + 1)

theorem padLen_pos (m : ℕ) : 0 < padLen m :=
  Nat.pow_pos (by decide)

theorem lt_padLen (m : ℕ) : m < padLen m :=
  Nat.lt_pow_succ_log_self (by decide) m

theorem padLen_le_two_mul (m : ℕ) : padLen m ≤ 2 * max m 1 := by
  rw [padLen, pow_succ']
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := Nat.pow_log_le_self 2 hm.ne'
    have hmax : max m 1 = m := max_eq_left hm
    rw [hmax]
    omega

/-- Explicit power-of-two form of `padLen_le_two_mul`. -/
theorem two_pow_log_succ_le_two_mul (m : ℕ) : 2 ^ (Nat.log 2 m + 1) ≤ 2 * max m 1 :=
  padLen_le_two_mul m

/-- Left sentinel-padded string of length `n`: appends copies of `Sum.inr false` (`$`). -/
@[expose] def padLCSLeft (x : List α) (n : ℕ) : Fin n → Sum α Bool :=
  fun k ↦ if h : k.val < x.length then Sum.inl (x[k.val]'h) else Sum.inr false

/-- Right sentinel-padded string of length `n`: appends copies of `Sum.inr true` (`%`). -/
@[expose] def padLCSRight (y : List α) (n : ℕ) : Fin n → Sum α Bool :=
  fun k ↦ if h : k.val < y.length then Sum.inl (y[k.val]'h) else Sum.inr true

/-- Sentinel positions of `padLCSLeft` and `padLCSRight` never match each other or any alphabet
symbol. -/
theorem padLCSLeft_eq_padLCSRight_imp {x y : List α} {n : ℕ} {a b : Fin n}
    (h : padLCSLeft x n a = padLCSRight y n b) :
    a.val < x.length ∧ b.val < y.length ∧ x[a.val]? = y[b.val]? := by
  simp only [padLCSLeft, padLCSRight] at h
  split_ifs at h with ha hb
  · refine ⟨ha, hb, ?_⟩
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
    exact congrArg some (Sum.inl.inj h)
  · cases h

/-- Helper: if a nonempty circular interval `{ (a + t) % n | 0 ≤ t < d }` never visits `n - 1`
(because every point in it is `< m < n`), then it does not wrap around, so `a + d ≤ m`. -/
private theorem no_wrap_of_forall_lt_pos {n m a d : ℕ} (ha : a < n) (hm : m < n) (hdpos : 0 < d)
    (hd : d ≤ n) (h : ∀ t < d, (a + t) % n < m) : a + d ≤ m := by
  have ha_lt_m : a < m := by
    have := h 0 hdpos
    simpa [Nat.mod_eq_of_lt ha] using this
  by_contra hgt
  push Not at hgt
  by_cases hwrap : a + d ≤ n
  · have hval := h (d - 1) (by omega)
    rw [Nat.mod_eq_of_lt (by omega : a + (d - 1) < n)] at hval
    omega
  · have hval := h (n - 1 - a) (by omega)
    have heq : a + (n - 1 - a) = n - 1 := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- **Exact sentinel-padding reduction for LCS** (`main.tex:230-253`):
for any strings `x, y` of lengths `< n` and any `d ≤ n`, `x` and `y` have a (non-circular) common
`d`-substring iff their sentinel-padded length-`n` extensions have a circular common
`d`-substring. -/
theorem hasCircCommonSubstr_padLCS_iff {x y : List α} {n d : ℕ}
    (hx : x.length < n) (hy : y.length < n) (hd : d ≤ n) :
    HasCircCommonSubstr (padLCSLeft x n) (padLCSRight y n) d ↔ HasCommonSubstr x y d := by
  rw [hasCommonSubstr_iff_exists_indices]
  constructor
  · rintro ⟨a, b, hmatch⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    · have ha_all : ∀ t < d, (a.val + t) % n < x.length := fun t ht ↦
        (padLCSLeft_eq_padLCSRight_imp (hmatch ⟨t, ht⟩)).1
      have hb_all : ∀ t < d, (b.val + t) % n < y.length := fun t ht ↦
        (padLCSLeft_eq_padLCSRight_imp (hmatch ⟨t, ht⟩)).2.1
      have ha_le : a.val + d ≤ x.length := no_wrap_of_forall_lt_pos a.isLt hx hdpos hd ha_all
      have hb_le : b.val + d ≤ y.length := no_wrap_of_forall_lt_pos b.isLt hy hdpos hd hb_all
      refine ⟨a.val, b.val, ha_le, hb_le, fun t ht ↦ ?_⟩
      have hmt := (padLCSLeft_eq_padLCSRight_imp (hmatch ⟨t, ht⟩)).2.2
      dsimp only at hmt
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmt
  · rintro ⟨i, j, hi, hj, hmatch⟩
    refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, fun t ↦ ?_⟩
    have h1 : (i + t.val) % n = i + t.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (j + t.val) % n = j + t.val := Nat.mod_eq_of_lt (by omega)
    simp only [padLCSLeft, padLCSRight, h1, h2, show i + t.val < x.length by omega,
      show j + t.val < y.length by omega, ↓reduceDIte]
    have hq := hmatch t.val t.isLt
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
    exact congrArg Sum.inl (Option.some.inj hq)

/-- For sentinel-padded strings and `1 ≤ d ≤ n`, circular shared `d`-substrings at any shift `j`
coincide with non-circular shared `d`-substrings (`0 ≤ i` and `i + d ≤ n`), matching the `SFC`
specification (`main.tex:384-390`). -/
theorem psiPred_padLCS_iff_noncirc [DecidableEq α] {x y : List α} {n j d : ℕ}
    (hy : y.length < n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    psiPred (padLCSLeft x n) (padLCSRight y n) j d = true ↔
      ∃ (i : ℕ) (hi : i + d ≤ n),
        ∀ (t : ℕ) (ht : t < d),
          rotRight (padLCSLeft x n) j ⟨i + t, by omega⟩ =
            padLCSRight y n ⟨i + t, by omega⟩ := by
  have hn : 0 < n := by omega
  rw [psiPred_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [phiPred_eq_true_iff hn] at hi
    have hall : ∀ t < d, (i.val + t) % n < y.length := fun t ht ↦
      (padLCSLeft_eq_padLCSRight_imp (hi ⟨t, ht⟩)).2.1
    have hle : i.val + d ≤ y.length := no_wrap_of_forall_lt_pos i.isLt hy hd1 hdn hall
    refine ⟨i.val, by omega, fun t ht ↦ ?_⟩
    have h := hi ⟨t, ht⟩
    have hmod : (i.val + t) % n = i.val + t := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h
  · rintro ⟨i, hi, hmatch⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [phiPred_eq_true_iff hn]
    intro t
    have hmod : (i + t.val) % n = i + t.val := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hmatch t.val t.isLt

/-! ### Palindromic Substrings, LPS Length, and Sentinel Padding (`main.tex:555-578`) -/

/-- `x` has a palindromic substring of length `d` (`main.tex:112, 566`). -/
def HasPalSubstr (x : List α) (d : ℕ) : Prop :=
  ∃ s : List α, s.length = d ∧ s <:+: x ∧ s.Palindrome

/-- Index characterization of `HasPalSubstr`. -/
theorem hasPalSubstr_iff_exists_indices (x : List α) (d : ℕ) :
    HasPalSubstr x d ↔
      ∃ i : ℕ, i + d ≤ x.length ∧
        ∀ t < d, x[i + t]? = x[i + (d - 1 - t)]? := by
  constructor
  · rintro ⟨s, rfl, ⟨a, b, hx⟩, hpal⟩
    have hxlen : a.length + s.length ≤ x.length := by rw [← hx]; simp
    refine ⟨a.length, hxlen, fun t ht ↦ ?_⟩
    have h1 : x[a.length + t]? = some (s[t]'ht) := by
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      subst hx
      simp [List.getElem_append_right, List.getElem_append_left, ht]
    have h2 : x[a.length + (s.length - 1 - t)]? = some (s[s.length - 1 - t]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      subst hx
      simp [List.getElem_append_right, List.getElem_append_left,
        show s.length - 1 - t < s.length by omega]
    rw [h1, h2]
    congr 1
    have hrev := hpal.reverse_eq
    have hget : s[t]'ht = s.reverse[t]'(by simp [ht]) := by simp [hrev]
    rw [hget, List.getElem_reverse]
  · rintro ⟨i, hi, hpal⟩
    refine ⟨x.extract i (i + d), ?_, ?_, ?_⟩
    · simp [List.extract_eq_take_drop]; omega
    · refine ⟨x.take i, x.drop (i + d), ?_⟩
      rw [List.extract_eq_take_drop, List.append_assoc]
      conv_rhs => rw [← List.take_append_drop i x, ← List.take_append_drop d (x.drop i)]
      rw [List.drop_drop, Nat.add_sub_cancel_left]
    · rw [List.Palindrome.iff_getElem?]
      intro t ht
      have hlen : (x.extract i (i + d)).length = d := by
        simp [List.extract_eq_take_drop]; omega
      rw [hlen] at ht ⊢
      rw [List.getElem?_eq_getElem (by rw [hlen]; exact ht),
        List.getElem?_eq_getElem (by rw [hlen]; omega)]
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
      have hq := hpal t ht
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
      exact hq

theorem hasPalSubstr_zero (x : List α) : HasPalSubstr x 0 :=
  ⟨[], rfl, List.nil_infix, List.Palindrome.nil⟩

theorem hasPalSubstr_one {x : List α} (hx : 0 < x.length) : HasPalSubstr x 1 := by
  rw [hasPalSubstr_iff_exists_indices]
  exact ⟨0, hx, fun t ht ↦ by congr 1; omega⟩

/-- Stripping the first and last character from a palindrome of length `d ≥ 2` yields a palindrome
of length `d - 2`. -/
theorem HasPalSubstr.sub_two {x : List α} {d : ℕ} (h : HasPalSubstr x d) (hd : 2 ≤ d) :
    HasPalSubstr x (d - 2) := by
  rw [hasPalSubstr_iff_exists_indices] at h ⊢
  obtain ⟨i, hi, hpal⟩ := h
  refine ⟨i + 1, by omega, fun t ht ↦ ?_⟩
  have h1 := hpal (t + 1) (by omega)
  have e1 : i + (t + 1) = i + 1 + t := by omega
  have e2 : i + (d - 1 - (t + 1)) = i + 1 + (d - 2 - 1 - t) := by omega
  rwa [e1, e2] at h1

/-- Parity-preserving downward monotonicity: if `d' ≤ d` and `d' % 2 = d % 2`, then any
palindromic `d`-substring contains a concentric palindromic `d'`-substring. -/
theorem HasPalSubstr.mono_same_parity {x : List α} {d d' : ℕ}
    (h : HasPalSubstr x d) (hle : d' ≤ d) (hpar : d' % 2 = d % 2) :
    HasPalSubstr x d' := by
  obtain ⟨k, hk⟩ : ∃ k, d = d' + 2 * k := ⟨(d - d') / 2, by omega⟩
  subst hk
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hstep : HasPalSubstr x (d' + 2 * k) := by
      have h2 := h.sub_two (by omega)
      rwa [show d' + 2 * (k + 1) - 2 = d' + 2 * k by omega] at h2
    exact ih hstep (by omega) (by omega)

theorem HasPalSubstr.le_length {x : List α} {d : ℕ} (h : HasPalSubstr x d) : d ≤ x.length := by
  obtain ⟨s, rfl, hx, _⟩ := h
  exact hx.length_le

instance instDecidableHasPalSubstr [DecidableEq α] (x : List α) (d : ℕ) :
    Decidable (HasPalSubstr x d) :=
  decidable_of_iff
    (∃ i : Fin (x.length + 1), i.val + d ≤ x.length ∧
      ∀ t : Fin d, x[i.val + t.val]? = x[i.val + (d - 1 - t.val)]?)
    (by
      rw [hasPalSubstr_iff_exists_indices]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i.val, hi, fun t ht ↦ h ⟨t, ht⟩⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨⟨i, by omega⟩, hi, fun t ↦ h t.val t.isLt⟩)

/-- The length of the Longest Palindromic Substring (LPS) of `x`. -/
def lpsLength [DecidableEq α] (x : List α) : ℕ :=
  Nat.findGreatest (HasPalSubstr x) x.length

/-- Bridge to `Cslib.Algorithms.Lean.Palindrome.longestPalindrome`: `lpsLength x` equals the
length of `longestPalindrome x`. -/
theorem lpsLength_eq_longestPalindrome_length [DecidableEq α] (x : List α) :
    lpsLength x = (longestPalindrome x).length := by
  apply le_antisymm
  · have hspec : HasPalSubstr x (lpsLength x) :=
      Nat.findGreatest_spec (Nat.zero_le _) (hasPalSubstr_zero x)
    obtain ⟨s, hs, hinf, hpal⟩ := hspec
    rw [← hs]
    exact length_le_longestPalindrome hinf hpal
  · have hmem : HasPalSubstr x (longestPalindrome x).length :=
      ⟨longestPalindrome x, rfl, longestPalindrome_isInfix x, palindrome_longestPalindrome x⟩
    exact Nat.le_findGreatest hmem.le_length hmem

/-- Every palindromic substring of `x` has length at most `lpsLength x`. -/
theorem HasPalSubstr.le_lpsLength [DecidableEq α] {x : List α} {d : ℕ}
    (h : HasPalSubstr x d) : d ≤ lpsLength x :=
  Nat.le_findGreatest h.le_length h

/-- `x` actually attains a palindromic substring of length `lpsLength x`. -/
theorem hasPalSubstr_lpsLength [DecidableEq α] (x : List α) :
    HasPalSubstr x (lpsLength x) :=
  Nat.findGreatest_spec (Nat.zero_le _) (hasPalSubstr_zero x)

/-- The circular palindrome predicate $\rho_x(i, d)$ (`main.tex:566-573`): returns `true` iff the
circular $d$-substring of `x` starting at position `i` is a palindrome. -/
@[expose] def rhoPred [DecidableEq α] (x : Fin n → α) (i d : ℕ) : Bool :=
  decide (∀ t : Fin d,
    ∀ (h : 0 < n),
      x ⟨(i + t.val) % n, Nat.mod_lt _ h⟩ =
        x ⟨(i + (d - 1 - t.val)) % n, Nat.mod_lt _ h⟩)

theorem rhoPred_eq_true_iff [DecidableEq α] (hn : 0 < n) (x : Fin n → α) (i d : ℕ) :
    rhoPred x i d = true ↔
      ∀ t : Fin d,
        x ⟨(i + t.val) % n, Nat.mod_lt _ hn⟩ =
          x ⟨(i + (d - 1 - t.val)) % n, Nat.mod_lt _ hn⟩ := by
  simp only [rhoPred, decide_eq_true_eq]
  exact ⟨fun h t ↦ h t hn, fun h t _ ↦ h t⟩

/-- **Algebraic realization of $U_\rho$ via `ROT` and `FPM`** (`main.tex:576`):
for any `d ≤ n`, `rhoPred x i d` equals the `FPM` prefix match between `rotLeft x i` and
`rotRight (revStr (rotLeft x i)) d`. -/
theorem rhoPred_eq_fpm_rotRight_revStr [DecidableEq α] (x : Fin n → α) (i : ℕ)
    {d : ℕ} (hd : d ≤ n) :
    rhoPred x i d = phiPred (rotLeft x i) (rotRight (revStr (rotLeft x i)) d) 0 0 d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [rhoPred, phiPred]
  · apply Bool.eq_iff_iff.mpr
    rw [rhoPred_eq_true_iff hn, phiPred_zero_zero_iff _ _ hd]
    constructor
    · intro h t ht
      rw [rotRight_revStr_apply (rotLeft x i) ht hd]
      have := h ⟨t, ht⟩
      simpa [rotLeft, Nat.add_comm] using this
    · intro h t
      have := h t.val t.isLt
      rw [rotRight_revStr_apply (rotLeft x i) t.isLt hd] at this
      simpa [rotLeft, Nat.add_comm] using this

/-- Five-sentinel LPS padding (`n ≥ x.length + 2`): preserves the original string on `[0, m)`
and fills `[m, n)` with distinct boundary sentinels `0` at `m`, `1` at `n - 1`, and period-3
sentinels `{2, 3, 4}` on `(m, n - 1)`. -/
@[expose] def padLPS (x : List α) (n : ℕ) : Fin n → Sum α (Fin 5) :=
  fun k ↦
    if h : k.val < x.length then
      Sum.inl (x[k.val]'h)
    else if k.val = x.length then
      Sum.inr 0
    else if k.val = n - 1 then
      Sum.inr 1
    else
      Sum.inr ⟨2 + k.val % 3, by omega⟩

/-- Two distinct indices with equal characters in `padLPS x n` cannot occupy either of the unique
boundary sentinel positions `x.length` or `n - 1`. -/
private theorem padLPS_eq_imp_not_boundary {x : List α} {n : ℕ} (hpad : x.length + 2 ≤ n)
    {u v : Fin n} (hne : u ≠ v) (heq : padLPS x n u = padLPS x n v) :
    u.val ≠ x.length ∧ u.val ≠ n - 1 := by
  have huv : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  constructor
  · intro hu
    have hL : padLPS x n u = Sum.inr 0 := by simp [padLPS, hu]
    rw [hL] at heq
    simp only [padLPS] at heq
    split_ifs at heq with hv1 hv2 hv3
    · omega
    · have := congrArg Fin.val (Sum.inr.inj heq); simp at this
    · have := congrArg Fin.val (Sum.inr.inj heq); simp at this; omega
  · intro hu
    have hL : padLPS x n u = Sum.inr 1 := by
      simp [padLPS, hu, show ¬ n - 1 < x.length by omega, show n - 1 ≠ x.length by omega]
    rw [hL] at heq
    simp only [padLPS] at heq
    split_ifs at heq with hv1 hv2 hv3
    · have := congrArg Fin.val (Sum.inr.inj heq); simp at this
    · omega
    · have := congrArg Fin.val (Sum.inr.inj heq); simp at this; omega

/-- No two distinct indices `u, v` at cyclic distance `1` or `2` can carry equal characters in
`padLPS x n` if either index lies in the padding region `[m, n)`, provided `x.length + 2 ≤ n`. -/
private theorem padLPS_center_not_in_padding {x : List α} {n : ℕ} (hpad : x.length + 2 ≤ n)
    {u v : Fin n} (heq : padLPS x n u = padLPS x n v) (hne : u ≠ v)
    (hstep : (u.val + 1) % n = v.val ∨ (u.val + 2) % n = v.val) :
    u.val < x.length ∧ v.val < x.length := by
  have huv_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  have hu_nb := padLPS_eq_imp_not_boundary hpad hne heq
  have hv_nb := padLPS_eq_imp_not_boundary hpad hne.symm heq.symm
  by_cases hu : u.val < x.length
  · by_cases hv : v.val < x.length
    · exact ⟨hu, hv⟩
    · simp only [padLPS, hu, hv, ↓reduceDIte] at heq
      split_ifs at heq
  · by_cases hv : v.val < x.length
    · simp only [padLPS, hu, hv, ↓reduceDIte] at heq
      split_ifs at heq
    · simp only [padLPS, hu, hv, hu_nb.1, hu_nb.2, hv_nb.1, hv_nb.2, ↓reduceDIte, ↓reduceIte] at heq
      have hmod : u.val % 3 = v.val % 3 := by
        have h1 := congrArg Fin.val (Sum.inr.inj heq)
        dsimp only at h1
        omega
      have hu_lt : u.val < n - 1 := by omega
      rcases hstep with h1 | h2
      · rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < n)] at h1
        omega
      · by_cases hu2 : u.val + 2 < n
        · rw [Nat.mod_eq_of_lt hu2] at h2
          omega
        · have : u.val + 2 = n := by omega
          rw [this, Nat.mod_self] at h2
          omega

/-- **Exact sentinel-padding reduction for LPS**: for any nonempty string `x` padded to length
`n ≥ x.length + 2` via `padLPS`, circular palindromic `d`-substrings of `padLPS x n` coincide with
non-circular palindromic `d`-substrings of `x` for every `d ≤ n`. -/
theorem hasCircPalSubstr_padLPS_iff [DecidableEq α] {x : List α} {n d : ℕ}
    (hx : 0 < x.length) (hpad : x.length + 2 ≤ n) (hd : d ≤ n) :
    (∃ i : Fin n, rhoPred (padLPS x n) i.val d = true) ↔ HasPalSubstr x d := by
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨i, hi⟩
    rw [rhoPred_eq_true_iff hn] at hi
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · rcases Nat.eq_zero_or_pos d with rfl | hd1
      · exact hasPalSubstr_zero x
      · have : d = 1 := by omega
        subst this
        exact hasPalSubstr_one hx
    · have hfin_ne : ∀ a b, a < d → b < d → a ≠ b →
          (⟨(i.val + a) % n, Nat.mod_lt _ hn⟩ : Fin n) ≠
            ⟨(i.val + b) % n, Nat.mod_lt _ hn⟩ := by
        intro a b ha hb hab heq
        have hv : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val heq
        have hmod : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' i.val hv
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact hab hmod
      have hcenter : ∀ k, k ≤ (d - 1) / 2 →
          ∀ t, (d - 1) / 2 - k ≤ t → t ≤ d / 2 + k → (i.val + t) % n < x.length := by
        intro k
        induction k with
        | zero =>
          intro _ t ht1 ht2
          by_cases heven : d % 2 = 0
          · have hpair := hi ⟨d / 2 - 1, by omega⟩
            have hsym : d - 1 - (d / 2 - 1) = d / 2 := by omega
            have hpair' : padLPS x n ⟨(i.val + (d / 2 - 1)) % n, Nat.mod_lt _ hn⟩ =
                padLPS x n ⟨(i.val + d / 2) % n, Nat.mod_lt _ hn⟩ := by
              simpa [hsym] using hpair
            have hstep : ((i.val + (d / 2 - 1)) % n + 1) % n = (i.val + d / 2) % n := by
              rw [Nat.mod_add_mod]; congr 1; omega
            have hne := hfin_ne (d / 2 - 1) (d / 2) (by omega) (by omega) (by omega)
            have ⟨hL, hR⟩ := padLPS_center_not_in_padding hpad hpair' hne (Or.inl hstep)
            have ht_cases : t = d / 2 - 1 ∨ t = d / 2 := by omega
            rcases ht_cases with rfl | rfl <;> assumption
          · have hpair := hi ⟨d / 2 - 1, by omega⟩
            have hsym : d - 1 - (d / 2 - 1) = d / 2 + 1 := by omega
            have hpair' : padLPS x n ⟨(i.val + (d / 2 - 1)) % n, Nat.mod_lt _ hn⟩ =
                padLPS x n ⟨(i.val + (d / 2 + 1)) % n, Nat.mod_lt _ hn⟩ := by
              simpa [hsym] using hpair
            have hstep : ((i.val + (d / 2 - 1)) % n + 2) % n = (i.val + (d / 2 + 1)) % n := by
              rw [Nat.mod_add_mod]; congr 1; omega
            have hne := hfin_ne (d / 2 - 1) (d / 2 + 1) (by omega) (by omega) (by omega)
            have ⟨hL, hR⟩ := padLPS_center_not_in_padding hpad hpair' hne (Or.inr hstep)
            dsimp only at hL hR
            have ht_eq : t = d / 2 := by omega
            subst ht_eq
            have h1 : ((i.val + (d / 2 - 1)) % n + 1) % n = (i.val + d / 2) % n := by
              rw [Nat.mod_add_mod]; congr 1; omega
            have h2 : ((i.val + d / 2) % n + 1) % n = (i.val + (d / 2 + 1)) % n := by
              rw [Nat.mod_add_mod]; congr 1
            rw [Nat.mod_eq_of_lt (by omega : (i.val + (d / 2 - 1)) % n + 1 < n)] at h1
            by_contra hge
            push Not at hge
            have hmid_eq : (i.val + d / 2) % n = x.length := by omega
            rw [hmid_eq, Nat.mod_eq_of_lt (by omega : x.length + 1 < n)] at h2
            omega
        | succ k ih =>
          intro hk t ht1 ht2
          by_cases hin : (d - 1) / 2 - k ≤ t ∧ t ≤ d / 2 + k
          · exact ih (by omega) t hin.1 hin.2
          · have hdist_lt : t < d := by omega
            have htsym_ne : t ≠ d - 1 - t := by omega
            have hmirror := hi ⟨t, hdist_lt⟩
            have hne := hfin_ne t (d - 1 - t) hdist_lt (by omega) htsym_ne
            have hnu := padLPS_eq_imp_not_boundary hpad hne hmirror
            have hnu1 : (i.val + t) % n ≠ x.length := hnu.1
            have hnu2 : (i.val + t) % n ≠ n - 1 := hnu.2
            by_cases hleft : t = (d - 1) / 2 - (k + 1)
            · have hnbr := ih (by omega) (t + 1) (by omega) (by omega)
              have hstep : ((i.val + t) % n + 1) % n = (i.val + (t + 1)) % n := by
                rw [Nat.mod_add_mod]; congr 1
              by_cases hwrap : (i.val + t) % n + 1 < n
              · rw [Nat.mod_eq_of_lt hwrap] at hstep; omega
              · have : (i.val + t) % n = n - 1 := by
                  have := Nat.mod_lt (i.val + t) hn; omega
                exact absurd this hnu2
            · have hright : t = d / 2 + (k + 1) := by omega
              have hnbr := ih (by omega) (t - 1) (by omega) (by omega)
              have hstep : ((i.val + (t - 1)) % n + 1) % n = (i.val + t) % n := by
                rw [Nat.mod_add_mod]; congr 1; omega
              rw [Nat.mod_eq_of_lt (by omega : (i.val + (t - 1)) % n + 1 < n)] at hstep
              omega
      have hmid_in : ∀ t < d, (i.val + t) % n < x.length := fun t ht ↦
        hcenter ((d - 1) / 2) le_rfl t (by omega) (by omega)
      have hle : i.val + d ≤ x.length :=
        no_wrap_of_forall_lt_pos i.isLt (by omega) (by omega) hd hmid_in
      rw [hasPalSubstr_iff_exists_indices]
      refine ⟨i.val, hle, fun t ht ↦ ?_⟩
      have hmt := hi ⟨t, ht⟩
      have h1 : (i.val + t) % n = i.val + t := Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + (d - 1 - t)) % n = i.val + (d - 1 - t) := Nat.mod_eq_of_lt (by omega)
      simp only [padLPS, h1, h2, show i.val + t < x.length by omega,
        show i.val + (d - 1 - t) < x.length by omega, ↓reduceDIte] at hmt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some (Sum.inl.inj hmt)
  · intro hpal
    rw [hasPalSubstr_iff_exists_indices] at hpal
    obtain ⟨i, hi, hmatch⟩ := hpal
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [rhoPred_eq_true_iff hn]
    intro t
    have h1 : (i + t.val) % n = i + t.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (i + (d - 1 - t.val)) % n = i + (d - 1 - t.val) := Nat.mod_eq_of_lt (by omega)
    simp only [padLPS, h1, h2, show i + t.val < x.length by omega,
      show i + (d - 1 - t.val) < x.length by omega, ↓reduceDIte]
    have hq := hmatch t.val t.isLt
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
    exact congrArg Sum.inl (Option.some.inj hq)

/-! ### Binary Search: Discrepancies #1 & #4 and Repaired Algorithms -/

/-- One iteration of the literal Fig. 1 (`main.tex:219-245`) binary-search loop using floor
midpoint `d = (l + r) / 2`. -/
@[expose] def fig1Step (P : ℕ → Bool) (l r : ℕ) : ℕ × ℕ :=
  if l < r then
    let d := (l + r) / 2
    if P d then (d, r) else (l, d - 1)
  else (l, r)

/-- **Counterexample for Discrepancy #1 (`main.tex:219-221`, Fig. 1 `main.tex:238-244`)**:
on power-of-two sentinel-padded binary strings `x = 0$` and `y = 0%` (`n = 2 = 2¹`, `lcs = 1`),
the literal Fig. 1 loop starting at `(0, 2)` reaches `(1, 2)` after one step (with `1 < 2`) and
stalls at the fixed point `fig1Step P 1 2 = (1, 2)`, never terminating. -/
theorem fig1Step_fixed_point_counterexample :
    let x : List Bool := [false]
    let y : List Bool := [false]
    let P : ℕ → Bool := fun d ↦ decide (HasCommonSubstr x y d)
    lcsLength x y = 1 ∧
      fig1Step P 0 2 = (1, 2) ∧
      fig1Step P 1 2 = (1, 2) := by
  have h1 : HasCommonSubstr ([false] : List Bool) [false] 1 :=
    ⟨[false], rfl, List.infix_refl _, List.infix_refl _⟩
  have hlcs : lcsLength ([false] : List Bool) [false] = 1 :=
    le_antisymm (lcsLength_le_min _ _) ((hasCommonSubstr_iff_le_lcsLength _ _ 1).mp h1)
  have hP1 : decide (HasCommonSubstr ([false] : List Bool) [false] 1) = true :=
    decide_eq_true h1
  refine ⟨hlcs, ?_, ?_⟩ <;> simp [fig1Step, hP1]

/-- Repaired upper-midpoint binary search (`d = (l + r + 1) / 2`) over `[l, r]`, returning the
final lower bound and the number of predicate evaluations performed. -/
@[expose] def binSearchAux (P : ℕ → Bool) (l r : ℕ) : ℕ × ℕ :=
  if h : l < r then
    let d := (l + r + 1) / 2
    if P d then
      let res := binSearchAux P d r
      (res.1, res.2 + 1)
    else
      let res := binSearchAux P l (d - 1)
      (res.1, res.2 + 1)
  else (l, 0)
termination_by r - l
decreasing_by
  all_goals omega

/-- Repaired binary search for the largest `d ≤ n` with `P d = true`. -/
@[expose] def binSearchMax (P : ℕ → Bool) (n : ℕ) : ℕ :=
  (binSearchAux P 0 n).1

/-- Number of oracle queries used by `binSearchMax P n`. -/
@[expose] def binSearchQueries (P : ℕ → Bool) (n : ℕ) : ℕ :=
  (binSearchAux P 0 n).2

/-- Query count bound for `binSearchAux` on any Boolean predicate `P`. -/
private theorem binSearchAux_queries_le (P : ℕ → Bool) (l r : ℕ) :
    (binSearchAux P l r).2 ≤ Nat.clog 2 (r - l + 1) := by
  induction hdiff : r - l using Nat.strong_induction_on generalizing l r with
  | ind k ih =>
    unfold binSearchAux
    by_cases hlr : l < r
    · simp only [hlr, ↓reduceDIte]
      set d := (l + r + 1) / 2
      cases hd : P d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq := ih ((d - 1) - l) (by omega) l (d - 1) rfl
        have hclog : Nat.clog 2 ((d - 1) - l + 1) + 1 ≤ Nat.clog 2 (r - l + 1) := by
          rw [Nat.clog_of_one_lt (by decide) (by omega : 1 < r - l + 1)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        rw [← hdiff]
        omega
      · simp only [↓reduceIte]
        have hq := ih (r - d) (by omega) d r rfl
        have hclog : Nat.clog 2 (r - d + 1) + 1 ≤ Nat.clog 2 (r - l + 1) := by
          rw [Nat.clog_of_one_lt (by decide) (by omega : 1 < r - l + 1)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        rw [← hdiff]
        omega
    · simp only [hlr, ↓reduceDIte]
      exact Nat.zero_le _

/-- Loop invariant for `binSearchAux`: when `opt ∈ [l, r]` is the threshold
(`P d = true ↔ d ≤ opt`), `binSearchAux P l r` returns `opt`. -/
private theorem binSearchAux_val_eq (P : ℕ → Bool) {opt : ℕ}
    (hP : ∀ d, P d = true ↔ d ≤ opt) (l r : ℕ) (hl : l ≤ opt) (hr : opt ≤ r) :
    (binSearchAux P l r).1 = opt := by
  induction hdiff : r - l using Nat.strong_induction_on generalizing l r with
  | ind k ih =>
    unfold binSearchAux
    by_cases hlr : l < r
    · simp only [hlr, ↓reduceDIte]
      set d := (l + r + 1) / 2
      cases hd : P d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hopt_lt : opt < d := by
          by_contra hge
          have htrue : P d = true := (hP d).mpr (by omega)
          rw [hd] at htrue
          cases htrue
        exact ih ((d - 1) - l) (by omega) l (d - 1) hl (by omega) rfl
      · simp only [↓reduceIte]
        exact ih (r - d) (by omega) d r ((hP d).mp hd) hr rfl
    · simp only [hlr, ↓reduceDIte]
      omega

/-- Correctness and `⌈log₂ (n + 1)⌉` query bound of `binSearchMax` on any threshold predicate. -/
theorem binSearchMax_spec (P : ℕ → Bool) {n opt : ℕ} (hopt : opt ≤ n)
    (hP : ∀ d, P d = true ↔ d ≤ opt) :
    binSearchMax P n = opt ∧ binSearchQueries P n ≤ Nat.clog 2 (n + 1) :=
  ⟨binSearchAux_val_eq P hP 0 n (Nat.zero_le _) hopt, binSearchAux_queries_le P 0 n⟩

/-- Repaired binary search computes `lcsLength x y` in at most `⌈log₂ (n + 1)⌉` calls to the
common-substring test (`main.tex:222`). -/
theorem binSearchMax_lcs [DecidableEq α] (x y : List α) {n : ℕ}
    (hn : min x.length y.length ≤ n) :
    binSearchMax (fun d ↦ decide (HasCommonSubstr x y d)) n = lcsLength x y ∧
      binSearchQueries (fun d ↦ decide (HasCommonSubstr x y d)) n ≤ Nat.clog 2 (n + 1) :=
  binSearchMax_spec _ ((lcsLength_le_min x y).trans hn)
    (fun d ↦ by simp [hasCommonSubstr_iff_le_lcsLength])

/-- **Counterexample for Discrepancy #4 (`main.tex:563`)**:
on the binary string `x = 010` (which has palindromic substring `010` of length `3`, hence
`lpsLength x = 3`, yet no palindromic substring of length `2`), even the repaired single binary
search `binSearchMax` over `[0, 4]` queries `d = 2` first, gets `false`, and returns `1 ≠ 3`. -/
theorem lps_not_monotone_and_binSearch_fails :
    let x : List Bool := [false, true, false]
    let P : ℕ → Bool := fun d ↦ decide (HasPalSubstr x d)
    HasPalSubstr x 3 ∧
      ¬ HasPalSubstr x 2 ∧
      lpsLength x = 3 ∧
      binSearchMax P 4 = 1 := by
  have h3 : HasPalSubstr ([false, true, false] : List Bool) 3 := by
    rw [hasPalSubstr_iff_exists_indices]
    exact ⟨0, le_rfl, fun t ht ↦ by match t with | 0 => rfl | 1 => rfl | 2 => rfl⟩
  have h2 : ¬ HasPalSubstr ([false, true, false] : List Bool) 2 := by
    rw [hasPalSubstr_iff_exists_indices]
    rintro ⟨i, hi, hpal⟩
    have h0 := hpal 0 (by omega)
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp at h0
  have h1 : HasPalSubstr ([false, true, false] : List Bool) 1 := hasPalSubstr_one (by decide)
  have hlps : lpsLength ([false, true, false] : List Bool) = 3 :=
    le_antisymm (hasPalSubstr_lpsLength _).le_length h3.le_lpsLength
  have hP2 : decide (HasPalSubstr ([false, true, false] : List Bool) 2) = false :=
    decide_eq_false h2
  have hP1 : decide (HasPalSubstr ([false, true, false] : List Bool) 1) = true :=
    decide_eq_true h1
  refine ⟨h3, h2, hlps, ?_⟩
  unfold binSearchMax
  rw [binSearchAux]
  simp only [show (0 : ℕ) < 4 by decide, ↓reduceDIte, hP2, Bool.false_eq_true, ↓reduceIte]
  rw [binSearchAux]
  simp only [show (0 : ℕ) < 1 by decide, ↓reduceDIte, hP1, ↓reduceIte]
  rw [binSearchAux]
  simp

/-- Repaired parity-split binary search for LPS (`main.tex:563`): searches even lengths `2k` and
odd lengths `2k + 1` separately and takes the maximum. -/
@[expose] def lpsBinSearch (P : ℕ → Bool) (n : ℕ) : ℕ :=
  let evenLen := 2 * binSearchMax (fun k ↦ P (2 * k)) (n / 2)
  if P 1 then
    max evenLen (2 * binSearchMax (fun k ↦ P (2 * k + 1)) ((n - 1) / 2) + 1)
  else
    evenLen

/-- Total oracle queries made by `lpsBinSearch P n`. -/
@[expose] def lpsBinSearchQueries (P : ℕ → Bool) (n : ℕ) : ℕ :=
  binSearchQueries (fun k ↦ P (2 * k)) (n / 2) +
    1 + binSearchQueries (fun k ↦ P (2 * k + 1)) ((n - 1) / 2)

/-- Correctness and `O(log n)` query bound of the repaired parity-split binary search for LPS. -/
theorem lpsBinSearch_spec [DecidableEq α] (x : List α) {n : ℕ} (hn : x.length ≤ n) :
    lpsBinSearch (fun d ↦ decide (HasPalSubstr x d)) n = lpsLength x ∧
      lpsBinSearchQueries (fun d ↦ decide (HasPalSubstr x d)) n ≤
        2 * Nat.clog 2 (n + 1) + 1 := by
  set P : ℕ → Bool := fun d ↦ decide (HasPalSubstr x d)
  set QEven : ℕ → Prop := fun k ↦ HasPalSubstr x (2 * k)
  set optEven := Nat.findGreatest QEven (n / 2)
  have hEvenSpec : HasPalSubstr x (2 * optEven) :=
    Nat.findGreatest_spec (P := QEven) (Nat.zero_le _) (by simpa [QEven] using hasPalSubstr_zero x)
  have hEvenP : ∀ k, P (2 * k) = true ↔ k ≤ optEven := by
    intro k
    simp only [P, decide_eq_true_eq]
    constructor
    · intro hk
      have hlen : 2 * k ≤ n := hk.le_length.trans hn
      exact Nat.le_findGreatest (P := QEven) (by omega) hk
    · intro hle
      exact hEvenSpec.mono_same_parity (by omega) (by omega)
  have ⟨hEvenVal, hEvenQ⟩ :=
    binSearchMax_spec (fun k ↦ P (2 * k)) (Nat.findGreatest_le _) hEvenP
  have hclogEven : Nat.clog 2 (n / 2 + 1) ≤ Nat.clog 2 (n + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hclogOdd : Nat.clog 2 ((n - 1) / 2 + 1) ≤ Nat.clog 2 (n + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hOddQ : binSearchQueries (fun k ↦ P (2 * k + 1)) ((n - 1) / 2) ≤
      Nat.clog 2 ((n - 1) / 2 + 1) := binSearchAux_queries_le _ 0 ((n - 1) / 2)
  refine ⟨?_, ?_⟩
  · rw [lpsBinSearch, hEvenVal]
    rcases Nat.eq_zero_or_pos x.length with hx0 | hxpos
    · have hP1 : P 1 = false := by
        simp only [P, decide_eq_false_iff_not]
        intro h; have := h.le_length; omega
      have hopt0 : lpsLength x = 0 := by
        have := (hasPalSubstr_lpsLength x).le_length; omega
      have hE0 : optEven = 0 := by
        have := hEvenSpec.le_length; omega
      simp only [hP1, Bool.false_eq_true, ↓reduceIte, hopt0]
      omega
    · have hP1 : P 1 = true := by simp [P, hasPalSubstr_one hxpos]
      set QOdd : ℕ → Prop := fun k ↦ HasPalSubstr x (2 * k + 1)
      set optOdd := Nat.findGreatest QOdd ((n - 1) / 2)
      have hOddSpec : HasPalSubstr x (2 * optOdd + 1) :=
        Nat.findGreatest_spec (P := QOdd) (Nat.zero_le _)
          (by simpa [QOdd] using hasPalSubstr_one hxpos)
      have hOddP : ∀ k, P (2 * k + 1) = true ↔ k ≤ optOdd := by
        intro k
        simp only [P, decide_eq_true_eq]
        constructor
        · intro hk
          have hlen : 2 * k + 1 ≤ n := hk.le_length.trans hn
          exact Nat.le_findGreatest (P := QOdd) (by omega) hk
        · intro hle
          exact hOddSpec.mono_same_parity (by omega) (by omega)
      have ⟨hOddVal, _⟩ :=
        binSearchMax_spec (fun k ↦ P (2 * k + 1)) (Nat.findGreatest_le _) hOddP
      simp only [hP1, ↓reduceIte, hOddVal]
      apply le_antisymm
      · exact max_le hEvenSpec.le_lpsLength hOddSpec.le_lpsLength
      · have hlps := hasPalSubstr_lpsLength x
        by_cases hev : lpsLength x % 2 = 0
        · have hle : lpsLength x / 2 ≤ optEven := by
            have : P (2 * (lpsLength x / 2)) = true := by
              rw [show 2 * (lpsLength x / 2) = lpsLength x by omega]
              simp [P, hlps]
            exact (hEvenP _).mp this
          omega
        · have hle : lpsLength x / 2 ≤ optOdd := by
            have : P (2 * (lpsLength x / 2) + 1) = true := by
              rw [show 2 * (lpsLength x / 2) + 1 = lpsLength x by omega]
              simp [P, hlps]
            exact (hOddP _).mp this
          omega
  · rw [lpsBinSearchQueries]
    omega

end Papers.arxiv_2309_01250
