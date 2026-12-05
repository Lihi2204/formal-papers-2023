module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Schlosser, Nicolas Allen Smoot,
   "A Finite-Bound Partition Equinumerosity Result Generalizing a Solution of a Problem Posed by
   Andrews and Deutsch", arXiv:2312.09973 (v1), https://arxiv.org/abs/2312.09973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2312_09973.Defs

/-!
# Finite Glaisher Bijection and Divisible-Part Conjugation

This module formalizes under standard Lean axioms the constructive subpartition bijections and
multiplicity decompositions underlying the bijective proofs in `arXiv:2312.09973v1`:

1. **Unique $d$-adic scaling exponent and $d$-free decomposition**:
   For $d \ge 2$, $m \ge 1$, and $1 \le j \le md$, proves the unique existence of $L_j \ge 0$
   satisfying $m < j d^{L_j} \le md$, defines `nyirendaExp` in closed form via `Nat.log`, and
   establishes the unique decomposition $i = j d^l$ ($d \nmid j$, $1 \le j < md$) for every
   $1 \le i \le md$ together with the threshold criteria $i \le m \iff l < L_j$ and
   $m < i \iff l = L_j$.
2. **Nyirenda's finite Glaisher bijection and classical Glaisher specialization**:
   Constructs the explicit truncated base-$d$ equivalence `nyirendaEquiv` between partitions of $n$
   into parts $< md$ not divisible by $d$ (`indivisibleBoundedSet`) and partitions of $n$ into
   parts $\le md$ in which parts $\le m$ repeat fewer than $d$ times (`nyirendaTargetSet`), proves
   its part-multiplicity formulas, and specializes at $m = n + 1$ to obtain `glaisherEquiv`.
3. **Conjugation of $d$-divisible $k$-part partitions and the $\mu^\ast = \mu^\ast_0 + \epsilon$
   split**:
   Proves that `Nat.Partition.conjugate` restricts to an explicit equivalence
   `divisibleConjugateEquiv` between `divisibleExactSet n k d` and `conjugateMultSet n k d`, and
   constructs the subpartition multisets `muStarZeroParts` and `epsilonParts` with exact sum,
   positivity, and multiplicity formulas.

## Main declarations

- `Papers.arxiv_2312_09973.nyirendaExp`, `Papers.arxiv_2312_09973.existsUnique_nyirendaExp`,
  `Papers.arxiv_2312_09973.dFreeCore`, `Papers.arxiv_2312_09973.dValuation`,
  `Papers.arxiv_2312_09973.existsUnique_dFree_mul_pow`: unique $d$-adic scaling exponent $L_j$
  and $d$-free decomposition of integers $1 \le i \le md$.
- `Papers.arxiv_2312_09973.indivisibleBoundedSet`, `Papers.arxiv_2312_09973.nyirendaTargetSet`,
  `Papers.arxiv_2312_09973.nyirendaEquiv`, `Papers.arxiv_2312_09973.glaisherEquiv`:
  Nyirenda's finite Glaisher bijection, its multiplicity API, and its specialization to Glaisher's
  classical partition bijection.
- `Papers.arxiv_2312_09973.divisibleExactSet`, `Papers.arxiv_2312_09973.conjugateMultSet`,
  `Papers.arxiv_2312_09973.divisibleConjugateEquiv`,
  `Papers.arxiv_2312_09973.muStarZeroParts`, `Papers.arxiv_2312_09973.epsilonParts`:
  conjugation equivalence on $d$-divisible $k$-part partitions and the $\mu^\ast_0 + \epsilon$
  subpartition decomposition.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09973v1`):

- Section 1, constructive proof of Theorem 1.1 (`main.tex` lines 99–115):
  `glaisherEquiv`, `divisibleConjugateEquiv`.
- Section 2, constructive proof of Theorem 2.3 (`main.tex` lines 188–225, equations (2.4)–(2.5),
  `\label{omapdeltaA}`–`\label{omapdeltaZ}`):
  `existsUnique_nyirendaExp`, `nyirendaExp`, `dFreeCore`, `dValuation`, `indivisibleBoundedSet`,
  `nyirendaTargetSet`, `nyirendaEquiv`, `divisibleExactSet`, `conjugateMultSet`,
  `muStarZeroParts`, `epsilonParts`.
- Section 2, worked examples (`main.tex` lines 251–321):
  `nyirendaExp_examples`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2312_09973

/-! ### Section 1: Unique $d$-adic Scaling Exponent and $d$-Free Decomposition -/

/-- Closed-form exponent $L_j$ such that $m < j d^{L_j} \le m d$ whenever $d \ge 2$, $m \ge 1$,
and $1 \le j \le m d$. -/
def nyirendaExp (d m j : ℕ) : ℕ :=
  if j ≤ m then Nat.log d (m / j) + 1 else 0

/-- Definitional unfolding of `nyirendaExp`. -/
theorem nyirendaExp_def (d m j : ℕ) :
    nyirendaExp d m j = if j ≤ m then Nat.log d (m / j) + 1 else 0 :=
  rfl

/-- When $m < j$, the scaling exponent `nyirendaExp d m j` is `0`. -/
@[simp, grind =]
theorem nyirendaExp_of_gt (d : ℕ) {m j : ℕ} (hj : m < j) :
    nyirendaExp d m j = 0 := by
  rw [nyirendaExp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)]

/-- When $j \le m$, `nyirendaExp d m j` equals `Nat.log d (m / j) + 1`. -/
theorem nyirendaExp_of_le (d : ℕ) {m j : ℕ} (hj : j ≤ m) :
    nyirendaExp d m j = Nat.log d (m / j) + 1 := by
  rw [nyirendaExp_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- For $d \ge 2$ and $1 \le j \le m d$, `nyirendaExp d m j` satisfies
$m < j d^{L_j} \le m d$ (note that $1 \le j \le m d$ automatically implies $1 \le m$). -/
theorem nyirendaExp_spec {d m j : ℕ} (hd : 2 ≤ d) (hj_pos : 1 ≤ j) (hj_le : j ≤ m * d) :
    m < j * d ^ nyirendaExp d m j ∧ j * d ^ nyirendaExp d m j ≤ m * d := by
  by_cases hjm : j ≤ m
  · rw [nyirendaExp_of_le d hjm]
    set r := Nat.log d (m / j)
    have hpow_le : d ^ r ≤ m / j := Nat.pow_log_le_self d (Nat.div_pos hjm hj_pos).ne'
    have hlt_pow : m / j < d ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) (m / j)
    refine ⟨?_, ?_⟩
    · have hdiv_lt : m < j * (m / j + 1) := by
        have hmod := Nat.div_add_mod m j; have hlt := Nat.mod_lt m hj_pos
        rw [Nat.mul_add, mul_one]; omega
      exact hdiv_lt.trans_le (Nat.mul_le_mul_left j hlt_pow)
    · calc
        j * d ^ (r + 1) = (j * d ^ r) * d := by rw [pow_succ, mul_assoc]
        _ ≤ (j * (m / j)) * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left j hpow_le)
        _ ≤ m * d := Nat.mul_le_mul_right d (Nat.mul_div_le m j)
  · have hgt : m < j := Nat.lt_of_not_ge hjm
    rw [nyirendaExp_of_gt d hgt, pow_zero, mul_one]
    exact ⟨hgt, hj_le⟩

private theorem nyirendaExp_unique_aux {d m j L₁ L₂ : ℕ}
    (h₁ : m < j * d ^ L₁ ∧ j * d ^ L₁ ≤ m * d)
    (h₂ : m < j * d ^ L₂ ∧ j * d ^ L₂ ≤ m * d) :
    L₁ = L₂ := by
  have hnot_lt : ∀ a b : ℕ, m < j * d ^ a → j * d ^ b ≤ m * d → ¬ a < b := by
    intro a b ha hb hab
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hb; omega
      · exact hpos
    have hstep : m * d < j * d ^ (a + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right ha hd_pos
    have hmono : j * d ^ (a + 1) ≤ j * d ^ b :=
      Nat.mul_le_mul_left j (Nat.pow_le_pow_right hd_pos hab)
    omega
  rcases lt_trichotomy L₁ L₂ with hlt | rfl | hgt
  · exact absurd hlt (hnot_lt L₁ L₂ h₁.1 h₂.2)
  · rfl
  · exact absurd hgt (hnot_lt L₂ L₁ h₂.1 h₁.2)

/-- For $d \ge 2$ and $1 \le j \le m d$, there exists a unique $L \in \mathbb{N}$ such that
$m < j d^L \le m d$. -/
theorem existsUnique_nyirendaExp {d m j : ℕ} (hd : 2 ≤ d) (hj_pos : 1 ≤ j)
    (hj_le : j ≤ m * d) :
    ∃! L : ℕ, m < j * d ^ L ∧ j * d ^ L ≤ m * d :=
  ⟨nyirendaExp d m j, nyirendaExp_spec hd hj_pos hj_le, fun _ hL ↦
    nyirendaExp_unique_aux hL (nyirendaExp_spec hd hj_pos hj_le)⟩

/-- Characterization of `nyirendaExp d m j = L` by the interval $m < j d^L \le m d$. -/
theorem nyirendaExp_eq_iff {d m j L : ℕ} (hd : 2 ≤ d) (hj_pos : 1 ≤ j)
    (hj_le : j ≤ m * d) :
    nyirendaExp d m j = L ↔ m < j * d ^ L ∧ j * d ^ L ≤ m * d :=
  ⟨fun h ↦ h ▸ nyirendaExp_spec hd hj_pos hj_le, fun h ↦
    nyirendaExp_unique_aux (nyirendaExp_spec hd hj_pos hj_le) h⟩

/-- Concrete evaluations of `nyirendaExp` for $d = 3, m = 4$ and $d = 3, m = 7$. -/
theorem nyirendaExp_examples :
    nyirendaExp 3 4 11 = 0 ∧ nyirendaExp 3 4 8 = 0 ∧ nyirendaExp 3 4 7 = 0 ∧
      nyirendaExp 3 4 5 = 0 ∧ nyirendaExp 3 4 2 = 1 ∧ nyirendaExp 3 4 1 = 2 ∧
      nyirendaExp 3 7 20 = 0 ∧ nyirendaExp 3 7 17 = 0 ∧ nyirendaExp 3 7 14 = 0 ∧
      nyirendaExp 3 7 7 = 1 ∧ nyirendaExp 3 7 2 = 2 ∧ nyirendaExp 3 7 1 = 2 := by
  decide

/-- The $d$-free core of a natural number `i`, obtained by repeatedly dividing out `d` while
`2 ≤ d`, `1 ≤ i`, and `d ∣ i`. -/
def dFreeCore (d i : ℕ) : ℕ :=
  if 2 ≤ d ∧ 1 ≤ i ∧ d ∣ i then dFreeCore d (i / d) else i
termination_by i
decreasing_by
  rename_i h
  exact Nat.div_lt_self h.2.1 h.1

/-- Unfolding equation for `dFreeCore`. -/
theorem dFreeCore_def (d i : ℕ) :
    dFreeCore d i = if 2 ≤ d ∧ 1 ≤ i ∧ d ∣ i then dFreeCore d (i / d) else i := by
  conv_lhs => rw [dFreeCore]

/-- The $d$-adic exponent of a natural number `i`, counting how many times `d` divides `i` when
`2 ≤ d` and `1 ≤ i`. -/
def dValuation (d i : ℕ) : ℕ :=
  if 2 ≤ d ∧ 1 ≤ i ∧ d ∣ i then dValuation d (i / d) + 1 else 0
termination_by i
decreasing_by
  rename_i h
  exact Nat.div_lt_self h.2.1 h.1

/-- Unfolding equation for `dValuation`. -/
theorem dValuation_def (d i : ℕ) :
    dValuation d i = if 2 ≤ d ∧ 1 ≤ i ∧ d ∣ i then dValuation d (i / d) + 1 else 0 := by
  conv_lhs => rw [dValuation]

/-- Exact factorization `dFreeCore d i * d ^ dValuation d i = i` for all `d, i : ℕ`. -/
@[simp, grind =]
theorem dFreeCore_mul_pow_dValuation (d i : ℕ) :
    dFreeCore d i * d ^ dValuation d i = i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [dFreeCore_def, dValuation_def]
    split_ifs with h
    · have hlt : i / d < i := Nat.div_lt_self h.2.1 h.1
      rw [pow_succ, ← mul_assoc, ih (i / d) hlt, Nat.div_mul_cancel h.2.2]
    · simp

/-- For `1 ≤ i`, `1 ≤ dFreeCore d i` and `dFreeCore d i ≤ i`. -/
theorem dFreeCore_bounds {d i : ℕ} (hi : 1 ≤ i) :
    1 ≤ dFreeCore d i ∧ dFreeCore d i ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [dFreeCore_def]
    split_ifs with h
    · have hlt : i / d < i := Nat.div_lt_self h.2.1 h.1
      have hdiv_pos : 1 ≤ i / d :=
        Nat.div_pos (Nat.le_of_dvd h.2.1 h.2.2) (by omega)
      obtain ⟨hpos, hle⟩ := ih (i / d) hlt hdiv_pos
      exact ⟨hpos, hle.trans hlt.le⟩
    · exact ⟨hi, le_rfl⟩

/-- Positivity of `dFreeCore d i` when `1 ≤ i`. -/
theorem dFreeCore_pos (d : ℕ) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ dFreeCore d i :=
  (dFreeCore_bounds hi).1

/-- Upper bound `dFreeCore d i ≤ i` for all `d, i : ℕ`. -/
theorem dFreeCore_le (d i : ℕ) : dFreeCore d i ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [dFreeCore_def]
  · exact (dFreeCore_bounds hi).2

/-- For `2 ≤ d` and `1 ≤ i`, `d` does not divide `dFreeCore d i`. -/
theorem not_dvd_dFreeCore {d i : ℕ} (hd : 2 ≤ d) (hi : 1 ≤ i) :
    ¬ d ∣ dFreeCore d i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [dFreeCore_def]
    split_ifs with h
    · have hlt : i / d < i := Nat.div_lt_self h.2.1 h.1
      have hdiv_pos : 1 ≤ i / d :=
        Nat.div_pos (Nat.le_of_dvd h.2.1 h.2.2) (by omega)
      exact ih (i / d) hlt hdiv_pos
    · intro hdvd
      exact h ⟨hd, hi, hdvd⟩

/-- If `2 ≤ d`, `1 ≤ i`, and `i ≤ m * d`, then `dFreeCore d i < m * d`. -/
theorem dFreeCore_lt_mul {d m i : ℕ} (hd : 2 ≤ d) (hi : 1 ≤ i) (hle : i ≤ m * d) :
    dFreeCore d i < m * d := by
  have hle' : dFreeCore d i ≤ m * d := (dFreeCore_le d i).trans hle
  refine lt_of_le_of_ne hle' fun heq ↦ ?_
  exact not_dvd_dFreeCore hd hi (heq ▸ dvd_mul_left d m)

/-- Computing `dFreeCore` on `j * d ^ l` when `2 ≤ d`, `1 ≤ j`, and `¬ d ∣ j` recovers `j`. -/
@[simp, grind =]
theorem dFreeCore_mul_pow {d j : ℕ} (hd : 2 ≤ d) (hj_pos : 1 ≤ j) (hndvd : ¬ d ∣ j) (l : ℕ) :
    dFreeCore d (j * d ^ l) = j := by
  induction l with
  | zero =>
    rw [pow_zero, mul_one, dFreeCore_def]
    simp [hndvd]
  | succ l ih =>
    have hpos : 1 ≤ j * d ^ (l + 1) :=
      Nat.mul_pos hj_pos (Nat.pow_pos (by omega))
    have hdvd : d ∣ j * d ^ (l + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left d (j * d ^ l)
    have hdiv : j * d ^ (l + 1) / d = j * d ^ l := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel (j * d ^ l) (by omega)
    rw [dFreeCore_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, hpos, hdvd⟩ h, hdiv, ih]

/-- Computing `dValuation` on `j * d ^ l` when `2 ≤ d`, `1 ≤ j`, and `¬ d ∣ j` recovers `l`. -/
@[simp, grind =]
theorem dValuation_mul_pow {d j : ℕ} (hd : 2 ≤ d) (hj_pos : 1 ≤ j) (hndvd : ¬ d ∣ j) (l : ℕ) :
    dValuation d (j * d ^ l) = l := by
  induction l with
  | zero =>
    rw [pow_zero, mul_one, dValuation_def]
    simp [hndvd]
  | succ l ih =>
    have hpos : 1 ≤ j * d ^ (l + 1) :=
      Nat.mul_pos hj_pos (Nat.pow_pos (by omega))
    have hdvd : d ∣ j * d ^ (l + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left d (j * d ^ l)
    have hdiv : j * d ^ (l + 1) / d = j * d ^ l := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel (j * d ^ l) (by omega)
    rw [dValuation_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, hpos, hdvd⟩ h, hdiv, ih]

/-- Uniqueness of the $d$-free decomposition: for `2 ≤ d`, `1 ≤ i`, `1 ≤ j`, and `¬ d ∣ j`,
`j * d ^ l = i` if and only if `j = dFreeCore d i` and `l = dValuation d i`. -/
theorem mul_pow_eq_iff_dFreeCore_and_dValuation {d i j l : ℕ} (hd : 2 ≤ d) (hi : 1 ≤ i) :
    (1 ≤ j ∧ ¬ d ∣ j ∧ j * d ^ l = i) ↔
      j = dFreeCore d i ∧ l = dValuation d i := by
  constructor
  · rintro ⟨hj_pos, hndvd, rfl⟩
    exact ⟨(dFreeCore_mul_pow hd hj_pos hndvd l).symm,
      (dValuation_mul_pow hd hj_pos hndvd l).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨dFreeCore_pos d hi, not_dvd_dFreeCore hd hi, dFreeCore_mul_pow_dValuation d i⟩

/-- For `2 ≤ d` and `1 ≤ i ≤ m * d`, `i ≤ m` holds if and only if
`dValuation d i < nyirendaExp d m (dFreeCore d i)`. -/
theorem le_iff_dValuation_lt_nyirendaExp {d m i : ℕ} (hd : 2 ≤ d)
    (hi_pos : 1 ≤ i) (hi_le : i ≤ m * d) :
    i ≤ m ↔ dValuation d i < nyirendaExp d m (dFreeCore d i) := by
  set j := dFreeCore d i
  set l := dValuation d i
  have hj_pos : 1 ≤ j := dFreeCore_pos d hi_pos
  have hj_le : j ≤ m * d := (dFreeCore_le d i).trans hi_le
  have hspec := nyirendaExp_spec hd hj_pos hj_le
  have hfac : j * d ^ l = i := dFreeCore_mul_pow_dValuation d i
  constructor
  · intro him
    by_contra hge
    have hle_pow : j * d ^ nyirendaExp d m j ≤ j * d ^ l :=
      Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge))
    omega
  · intro hlt
    have hstep : j * d ^ (l + 1) ≤ j * d ^ nyirendaExp d m j :=
      Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) hlt)
    have hmul : (j * d ^ l) * d ≤ m * d := by
      calc
        (j * d ^ l) * d = j * d ^ (l + 1) := by rw [pow_succ, mul_assoc]
        _ ≤ j * d ^ nyirendaExp d m j := hstep
        _ ≤ m * d := hspec.2
    rw [hfac] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For `2 ≤ d` and `1 ≤ i ≤ m * d`, `m < i` holds if and only if
`dValuation d i = nyirendaExp d m (dFreeCore d i)`. -/
theorem lt_iff_dValuation_eq_nyirendaExp {d m i : ℕ} (hd : 2 ≤ d)
    (hi_pos : 1 ≤ i) (hi_le : i ≤ m * d) :
    m < i ↔ dValuation d i = nyirendaExp d m (dFreeCore d i) := by
  set j := dFreeCore d i
  set l := dValuation d i
  have hj_pos : 1 ≤ j := dFreeCore_pos d hi_pos
  have hj_le : j ≤ m * d := (dFreeCore_le d i).trans hi_le
  have hfac : j * d ^ l = i := dFreeCore_mul_pow_dValuation d i
  constructor
  · intro hgt
    exact ((nyirendaExp_eq_iff hd hj_pos hj_le).mpr ⟨hfac ▸ hgt, hfac ▸ hi_le⟩).symm
  · intro heq
    rw [← hfac, heq]
    exact (nyirendaExp_spec hd hj_pos hj_le).1

/-- Unique $d$-free decomposition of any integer `1 ≤ i ≤ m * d` when `2 ≤ d`: there exists a
unique pair `(j, l)` with `1 ≤ j < m * d`, `¬ d ∣ j`, and `j * d ^ l = i`. -/
theorem existsUnique_dFree_mul_pow {d m i : ℕ} (hd : 2 ≤ d) (hi_pos : 1 ≤ i)
    (hi_le : i ≤ m * d) :
    ∃! jl : ℕ × ℕ, (1 ≤ jl.1 ∧ jl.1 < m * d ∧ ¬ d ∣ jl.1) ∧ jl.1 * d ^ jl.2 = i := by
  refine ⟨(dFreeCore d i, dValuation d i),
    ⟨⟨dFreeCore_pos d hi_pos, dFreeCore_lt_mul hd hi_pos hi_le, not_dvd_dFreeCore hd hi_pos⟩,
      dFreeCore_mul_pow_dValuation d i⟩, ?_⟩
  rintro ⟨j, l⟩ ⟨⟨hj_pos, _, hndvd⟩, hmul⟩
  obtain ⟨rfl, rfl⟩ :=
    (mul_pow_eq_iff_dFreeCore_and_dValuation hd hi_pos).mp ⟨hj_pos, hndvd, hmul⟩
  rfl

/-! ### Section 2: Nyirenda's Finite Glaisher Bijection and Classical Specialization -/

/-- The finset of partitions of `n` whose parts are not divisible by `d` and are strictly less than
`m * d`. -/
def indivisibleBoundedSet (n d m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ ∀ j ∈ p.parts, ¬ d ∣ j ∧ j < m * d

/-- Definitional unfolding of `indivisibleBoundedSet`. -/
theorem indivisibleBoundedSet_def (n d m : ℕ) :
    indivisibleBoundedSet n d m =
      Finset.univ.filter fun p ↦ ∀ j ∈ p.parts, ¬ d ∣ j ∧ j < m * d :=
  rfl

/-- Membership characterization for `indivisibleBoundedSet`. -/
@[simp, grind =]
theorem mem_indivisibleBoundedSet {n d m : ℕ} {p : n.Partition} :
    p ∈ indivisibleBoundedSet n d m ↔ ∀ j ∈ p.parts, ¬ d ∣ j ∧ j < m * d := by
  simp [indivisibleBoundedSet_def]

/-- `indivisibleBoundedSet n d m` coincides with the $k = 0$ slice `partSetA n 0 d m`. -/
theorem indivisibleBoundedSet_eq_partSetA_zero (n d m : ℕ) :
    indivisibleBoundedSet n d m = partSetA n 0 d m := by
  ext p
  rw [mem_indivisibleBoundedSet, mem_partSetA, divisiblePartCount_def, Multiset.card_eq_zero,
    Multiset.filter_eq_nil]
  exact ⟨fun h ↦ ⟨fun j hj ↦ (h j hj).1, fun j hj _ ↦ (h j hj).2⟩,
    fun ⟨h₁, h₂⟩ j hj ↦ ⟨h₁ j hj, h₂ j hj (h₁ j hj)⟩⟩

/-- Scoped decidability for bounded closed natural-number quantification `1 ≤ x ≤ hi`. -/
scoped instance decidableOneLe (hi : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Decidable (∀ x, 1 ≤ x → x ≤ hi → P x) :=
  decidable_of_iff (∀ x, 0 < x → x ≤ hi → P x) Iff.rfl

/-- The target finset of Nyirenda's finite Glaisher bijection: partitions of `n` whose parts are at
most `m * d` and in which every integer `1 ≤ i ≤ m` occurs fewer than `d` times. -/
def nyirendaTargetSet (n d m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    (∀ i ∈ p.parts, i ≤ m * d) ∧ ∀ i, 1 ≤ i → i ≤ m → p.parts.count i < d

/-- Definitional unfolding of `nyirendaTargetSet`. -/
theorem nyirendaTargetSet_def (n d m : ℕ) :
    nyirendaTargetSet n d m =
      Finset.univ.filter fun p ↦
        (∀ i ∈ p.parts, i ≤ m * d) ∧ ∀ i, 1 ≤ i → i ≤ m → p.parts.count i < d :=
  rfl

/-- Membership characterization for `nyirendaTargetSet`. -/
@[simp, grind =]
theorem mem_nyirendaTargetSet {n d m : ℕ} {p : n.Partition} :
    p ∈ nyirendaTargetSet n d m ↔
      (∀ i ∈ p.parts, i ≤ m * d) ∧ ∀ i, 1 ≤ i → i ≤ m → p.parts.count i < d := by
  simp [nyirendaTargetSet_def]

private theorem sum_mod_mul_pow_add_div_mul_pow (N d L : ℕ) :
    (∑ l ∈ Finset.range L, ((N / d ^ l) % d) * d ^ l) + (N / d ^ L) * d ^ L = N := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        ((N / d ^ L) % d) * d ^ L + (N / d ^ (L + 1)) * d ^ (L + 1) = (N / d ^ L) * d ^ L := by
      calc
        ((N / d ^ L) % d) * d ^ L + (N / d ^ (L + 1)) * d ^ (L + 1)
          = ((N / d ^ L) % d) * d ^ L + ((N / d ^ L) / d) * (d ^ L * d) := by
              rw [pow_succ, Nat.div_div_eq_div_mul]
        _ = ((N / d ^ L) % d + d * ((N / d ^ L) / d)) * d ^ L := by ring
        _ = (N / d ^ L) * d ^ L := by rw [Nat.mod_add_div]
    rw [hstep, ih]

private theorem div_and_mod_of_truncated_base {d L M N : ℕ} (hd : 1 ≤ d) {a : ℕ → ℕ}
    (ha : ∀ l ∈ Finset.range L, a l < d)
    (hN : N = (∑ l ∈ Finset.range L, a l * d ^ l) + M * d ^ L) :
    N / d ^ L = M ∧ ∀ r < L, (N / d ^ r) % d = a r := by
  induction L generalizing M with
  | zero =>
    subst hN
    simp
  | succ L ih =>
    have haL : a L < d := ha L (Finset.mem_range.mpr (Nat.lt_succ_self L))
    have ha' : ∀ l ∈ Finset.range L, a l < d := fun l hl ↦
      ha l (Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans (Nat.lt_succ_self L)))
    have hN' : N = (∑ l ∈ Finset.range L, a l * d ^ l) + (a L + M * d) * d ^ L := by
      rw [hN, Finset.sum_range_succ, add_assoc, Nat.add_mul, mul_assoc, ← pow_succ']
    obtain ⟨hdivL, hmodL⟩ := ih ha' hN'
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [pow_succ, ← Nat.div_div_eq_div_mul, hdivL, Nat.add_mul_div_right _ _ hd,
        Nat.div_eq_zero_iff.mpr (Or.inr haL), zero_add]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact hmodL r hlt
      · rw [hdivL, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haL]

private theorem multiset_sum_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ x ∈ s, f x).sum = ∑ x ∈ s, (f x).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem multiset_count_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ)
    (i : ℕ) :
    (∑ x ∈ s, f x).count i = ∑ x ∈ s, (f x).count i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The index finset $\{j \in [1, m d) \mid d \nmid j\}$ of admissible $d$-indivisible part
sizes. -/
def indivisibleIndexSet (d m : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (m * d)).filter (¬ d ∣ ·)

/-- Definitional unfolding of `indivisibleIndexSet`. -/
theorem indivisibleIndexSet_def (d m : ℕ) :
    indivisibleIndexSet d m = (Finset.Ico 1 (m * d)).filter (¬ d ∣ ·) :=
  rfl

/-- Membership characterization for `indivisibleIndexSet`. -/
@[simp, grind =]
theorem mem_indivisibleIndexSet {d m j : ℕ} :
    j ∈ indivisibleIndexSet d m ↔ 1 ≤ j ∧ j < m * d ∧ ¬ d ∣ j := by
  simp [indivisibleIndexSet_def, and_assoc]

private theorem two_le_and_one_le_of_mem_indivisibleIndexSet {d m j : ℕ}
    (hj : j ∈ indivisibleIndexSet d m) : 2 ≤ d ∧ 1 ≤ m := by
  rw [mem_indivisibleIndexSet] at hj
  obtain ⟨hj_pos, hj_lt, hndvd⟩ := hj
  refine ⟨?_, ?_⟩
  · by_contra hd
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl
    · simp at hj_lt
    · exact hndvd (one_dvd j)
  · by_contra hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hj_lt

/-- The $l$-th base-$d$ digit $a_{j,l} = \lfloor N_j / d^l \rfloor \bmod d$ of the multiplicity
$N_j$ of part $j$ in a partition `o`. -/
def nyirendaDigit (d : ℕ) {n : ℕ} (o : n.Partition) (j l : ℕ) : ℕ :=
  (o.parts.count j / d ^ l) % d

/-- Definitional unfolding of `nyirendaDigit`. -/
theorem nyirendaDigit_def (d : ℕ) {n : ℕ} (o : n.Partition) (j l : ℕ) :
    nyirendaDigit d o j l = (o.parts.count j / d ^ l) % d :=
  rfl

/-- The truncated base-$d$ quotient $M_j = \lfloor N_j / d^{L_j} \rfloor$ of the multiplicity
$N_j$ of part $j$ in `o` at exponent `nyirendaExp d m j`. -/
def nyirendaQuot (d m : ℕ) {n : ℕ} (o : n.Partition) (j : ℕ) : ℕ :=
  o.parts.count j / d ^ nyirendaExp d m j

/-- Definitional unfolding of `nyirendaQuot`. -/
theorem nyirendaQuot_def (d m : ℕ) {n : ℕ} (o : n.Partition) (j : ℕ) :
    nyirendaQuot d m o j = o.parts.count j / d ^ nyirendaExp d m j :=
  rfl

/-- Truncated base-$d$ decomposition of the multiplicity `o.parts.count j`:
$N_j = \sum_{0 \le l < L_j} a_{j,l} d^l + M_j d^{L_j}$. -/
theorem count_eq_sum_nyirendaDigit_add_nyirendaQuot (d m : ℕ) {n : ℕ} (o : n.Partition) (j : ℕ) :
    o.parts.count j =
      (∑ l ∈ Finset.range (nyirendaExp d m j), nyirendaDigit d o j l * d ^ l) +
        nyirendaQuot d m o j * d ^ nyirendaExp d m j :=
  (sum_mod_mul_pow_add_div_mul_pow (o.parts.count j) d (nyirendaExp d m j)).symm

/-- The multiset of parts of the image partition $\delta$ under Nyirenda's finite Glaisher map. -/
def nyirendaParts (d m : ℕ) {n : ℕ} (o : n.Partition) : Multiset ℕ :=
  (∑ j ∈ indivisibleIndexSet d m,
      ∑ l ∈ Finset.range (nyirendaExp d m j),
        Multiset.replicate (nyirendaDigit d o j l) (j * d ^ l)) +
    ∑ j ∈ indivisibleIndexSet d m,
      Multiset.replicate (nyirendaQuot d m o j) (j * d ^ nyirendaExp d m j)

/-- Definitional unfolding of `nyirendaParts`. -/
theorem nyirendaParts_def (d m : ℕ) {n : ℕ} (o : n.Partition) :
    nyirendaParts d m o =
      (∑ j ∈ indivisibleIndexSet d m,
          ∑ l ∈ Finset.range (nyirendaExp d m j),
            Multiset.replicate (nyirendaDigit d o j l) (j * d ^ l)) +
        ∑ j ∈ indivisibleIndexSet d m,
          Multiset.replicate (nyirendaQuot d m o j) (j * d ^ nyirendaExp d m j) :=
  rfl

private theorem mem_nyirendaParts_bounds {d m n : ℕ} {o : n.Partition} {i : ℕ}
    (hi : i ∈ nyirendaParts d m o) : 1 ≤ i ∧ i ≤ m * d := by
  rw [nyirendaParts_def, Multiset.mem_add] at hi
  rcases hi with h₁ | h₂
  · rw [← Multiset.count_pos, multiset_count_finset_sum] at h₁
    obtain ⟨j, hj, hj_pos⟩ := Finset.sum_pos_iff.mp h₁
    rw [multiset_count_finset_sum] at hj_pos
    obtain ⟨l, hl, hl_pos⟩ := Finset.sum_pos_iff.mp hj_pos
    rw [Multiset.count_pos, Multiset.mem_replicate] at hl_pos
    obtain ⟨_, rfl⟩ := hl_pos
    obtain ⟨hd, _⟩ := two_le_and_one_le_of_mem_indivisibleIndexSet hj
    obtain ⟨hj1, hj_lt, hndvd⟩ := mem_indivisibleIndexSet.mp hj
    have hi_pos : 1 ≤ j * d ^ l := Nat.mul_pos hj1 (Nat.pow_pos (by omega))
    have hstep : j * d ^ (l + 1) ≤ j * d ^ nyirendaExp d m j :=
      Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hl))
    have hspec := (nyirendaExp_spec hd hj1 hj_lt.le).2
    have hle : j * d ^ l ≤ m * d := by
      calc
        j * d ^ l ≤ j * d ^ (l + 1) :=
          Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) (Nat.le_succ l))
        _ ≤ j * d ^ nyirendaExp d m j := hstep
        _ ≤ m * d := hspec
    exact ⟨hi_pos, hle⟩
  · rw [← Multiset.count_pos, multiset_count_finset_sum] at h₂
    obtain ⟨j, hj, hj_pos⟩ := Finset.sum_pos_iff.mp h₂
    rw [Multiset.count_pos, Multiset.mem_replicate] at hj_pos
    obtain ⟨_, rfl⟩ := hj_pos
    obtain ⟨hd, _⟩ := two_le_and_one_le_of_mem_indivisibleIndexSet hj
    obtain ⟨hj1, hj_lt, _⟩ := mem_indivisibleIndexSet.mp hj
    exact ⟨Nat.mul_pos hj1 (Nat.pow_pos (by omega)), (nyirendaExp_spec hd hj1 hj_lt.le).2⟩

private theorem sum_nyirendaParts {n d m : ℕ} {o : n.Partition}
    (ho : o ∈ indivisibleBoundedSet n d m) :
    (nyirendaParts d m o).sum = n := by
  rw [nyirendaParts_def, Multiset.sum_add, multiset_sum_finset_sum, multiset_sum_finset_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ indivisibleIndexSet d m,
      (∑ l ∈ Finset.range (nyirendaExp d m j),
          Multiset.replicate (nyirendaDigit d o j l) (j * d ^ l)).sum +
        (Multiset.replicate (nyirendaQuot d m o j) (j * d ^ nyirendaExp d m j)).sum =
      o.parts.count j * j := by
    intro j _
    rw [multiset_sum_finset_sum]
    have h1 :
        ∑ l ∈ Finset.range (nyirendaExp d m j),
            (Multiset.replicate (nyirendaDigit d o j l) (j * d ^ l)).sum =
          (∑ l ∈ Finset.range (nyirendaExp d m j), nyirendaDigit d o j l * d ^ l) * j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Multiset.sum_replicate, smul_eq_mul]
      ring
    rw [h1, Multiset.sum_replicate, smul_eq_mul]
    calc
      (∑ l ∈ Finset.range (nyirendaExp d m j), nyirendaDigit d o j l * d ^ l) * j +
          nyirendaQuot d m o j * (j * d ^ nyirendaExp d m j)
        = ((∑ l ∈ Finset.range (nyirendaExp d m j), nyirendaDigit d o j l * d ^ l) +
            nyirendaQuot d m o j * d ^ nyirendaExp d m j) * j := by ring
      _ = o.parts.count j * j := by rw [← count_eq_sum_nyirendaDigit_add_nyirendaQuot d m o j]
  rw [Finset.sum_congr rfl hterm]
  have hsub : o.parts.toFinset ⊆ indivisibleIndexSet d m := by
    intro j hj
    have hj_mem : j ∈ o.parts := Multiset.mem_toFinset.mp hj
    obtain ⟨hndvd, hj_lt⟩ := (mem_indivisibleBoundedSet.mp ho) j hj_mem
    exact mem_indivisibleIndexSet.mpr ⟨o.parts_pos hj_mem, hj_lt, hndvd⟩
  rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
    rw [Multiset.mem_toFinset] at hj
    rw [Multiset.count_eq_zero.mpr hj, zero_mul])]
  calc
    ∑ j ∈ o.parts.toFinset, o.parts.count j * j
      = ∑ j ∈ o.parts.toFinset, o.parts.count j • j := by simp [smul_eq_mul]
    _ = o.parts.sum := (Finset.sum_multiset_count o.parts).symm
    _ = n := o.parts_sum

private theorem count_nyirendaParts_of_le {d m n : ℕ} (hd : 2 ≤ d) (o : n.Partition) {i : ℕ}
    (hi_pos : 1 ≤ i) (hi_le : i ≤ m) :
    (nyirendaParts d m o).count i =
      (o.parts.count (dFreeCore d i) / d ^ dValuation d i) % d := by
  have hi_md : i ≤ m * d := hi_le.trans (Nat.le_mul_of_pos_right m (by omega))
  set j₀ := dFreeCore d i
  set l₀ := dValuation d i
  have hj₀_mem : j₀ ∈ indivisibleIndexSet d m :=
    mem_indivisibleIndexSet.mpr
      ⟨dFreeCore_pos d hi_pos, dFreeCore_lt_mul hd hi_pos hi_md, not_dvd_dFreeCore hd hi_pos⟩
  have hl₀_mem : l₀ ∈ Finset.range (nyirendaExp d m j₀) :=
    Finset.mem_range.mpr ((le_iff_dValuation_lt_nyirendaExp hd hi_pos hi_md).mp hi_le)
  rw [nyirendaParts_def, Multiset.count_add, multiset_count_finset_sum,
    multiset_count_finset_sum]
  have hsecond :
      ∑ j ∈ indivisibleIndexSet d m,
        (Multiset.replicate (nyirendaQuot d m o j) (j * d ^ nyirendaExp d m j)).count i = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj1, hj_lt, _⟩ := mem_indivisibleIndexSet.mp hj
    have hgt : m < j * d ^ nyirendaExp d m j := (nyirendaExp_spec hd hj1 hj_lt.le).1
    rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun heq ↦ by omega]
  rw [hsecond, add_zero]
  have hfirst :
      ∀ j ∈ indivisibleIndexSet d m,
        (∑ l ∈ Finset.range (nyirendaExp d m j),
          Multiset.replicate (nyirendaDigit d o j l) (j * d ^ l)).count i =
        if j = j₀ then nyirendaDigit d o j₀ l₀ else 0 := by
    intro j hj
    rw [multiset_count_finset_sum]
    obtain ⟨hj1, _, hndvd⟩ := mem_indivisibleIndexSet.mp hj
    by_cases hjj : j = j₀
    · rw [hjj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hj₀1 : 1 ≤ j₀ := hjj ▸ hj1
      have hj₀_ndvd : ¬ d ∣ j₀ := hjj ▸ hndvd
      calc
        ∑ l ∈ Finset.range (nyirendaExp d m j₀),
            (Multiset.replicate (nyirendaDigit d o j₀ l) (j₀ * d ^ l)).count i
          = ∑ l ∈ Finset.range (nyirendaExp d m j₀),
              if l = l₀ then nyirendaDigit d o j₀ l₀ else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Multiset.count_replicate]
            have heq_iff : j₀ * d ^ l = i ↔ l = l₀ := by
              refine ⟨fun hmul ↦ ?_, fun hl_eq ↦ ?_⟩
              · exact ((mul_pow_eq_iff_dFreeCore_and_dValuation hd hi_pos).mp
                  ⟨hj₀1, hj₀_ndvd, hmul⟩).2
              · rw [hl_eq]
                exact dFreeCore_mul_pow_dValuation d i
            by_cases hll : l = l₀
            · subst hll
              simp [heq_iff.mpr rfl]
            · simp [heq_iff, hll]
        _ = nyirendaDigit d o j₀ l₀ := by simp [hl₀_mem]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjj]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Multiset.count_replicate, ite_eq_right_iff]
      intro heq
      exact absurd (((mul_pow_eq_iff_dFreeCore_and_dValuation hd hi_pos).mp
        ⟨hj1, hndvd, heq⟩).1) hjj
  rw [Finset.sum_congr rfl hfirst]
  simp [hj₀_mem, nyirendaDigit_def, j₀, l₀]

private theorem mul_pow_bounds_of_lt_nyirendaExp {d m j l : ℕ} (hd : 2 ≤ d)
    (hj : j ∈ indivisibleIndexSet d m) (hl : l ∈ Finset.range (nyirendaExp d m j)) :
    1 ≤ j * d ^ l ∧ j * d ^ l ≤ m := by
  obtain ⟨hj1, hj_lt, hndvd⟩ := mem_indivisibleIndexSet.mp hj
  have hpos : 1 ≤ j * d ^ l := Nat.mul_pos hj1 (Nat.pow_pos (by omega))
  have hmd : j * d ^ l ≤ m * d :=
    (Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hl).le)).trans
      (nyirendaExp_spec hd hj1 hj_lt.le).2
  refine ⟨hpos, ?_⟩
  rw [le_iff_dValuation_lt_nyirendaExp hd hpos hmd, dFreeCore_mul_pow hd hj1 hndvd l,
    dValuation_mul_pow hd hj1 hndvd l]
  exact Finset.mem_range.mp hl

private theorem count_nyirendaParts_of_gt_of_le {d m n : ℕ} (hd : 2 ≤ d) (o : n.Partition)
    {i : ℕ} (hi_gt : m < i) (hi_le : i ≤ m * d) :
    (nyirendaParts d m o).count i =
      o.parts.count (dFreeCore d i) / d ^ nyirendaExp d m (dFreeCore d i) := by
  have hi_pos : 1 ≤ i := by omega
  set j₀ := dFreeCore d i
  have hj₀_mem : j₀ ∈ indivisibleIndexSet d m :=
    mem_indivisibleIndexSet.mpr
      ⟨dFreeCore_pos d hi_pos, dFreeCore_lt_mul hd hi_pos hi_le, not_dvd_dFreeCore hd hi_pos⟩
  have hl₀_eq : dValuation d i = nyirendaExp d m j₀ :=
    (lt_iff_dValuation_eq_nyirendaExp hd hi_pos hi_le).mp hi_gt
  rw [nyirendaParts_def, Multiset.count_add, multiset_count_finset_sum,
    multiset_count_finset_sum]
  have hfirst :
      ∑ j ∈ indivisibleIndexSet d m,
        (∑ l ∈ Finset.range (nyirendaExp d m j),
          Multiset.replicate (nyirendaDigit d o j l) (j * d ^ l)).count i = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [multiset_count_finset_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hle_m := (mul_pow_bounds_of_lt_nyirendaExp hd hj hl).2
    rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun heq ↦ by omega]
  rw [hfirst, zero_add]
  have hsecond :
      ∀ j ∈ indivisibleIndexSet d m,
        (Multiset.replicate (nyirendaQuot d m o j) (j * d ^ nyirendaExp d m j)).count i =
          if j = j₀ then nyirendaQuot d m o j₀ else 0 := by
    intro j hj
    obtain ⟨hj1, _, hndvd⟩ := mem_indivisibleIndexSet.mp hj
    rw [Multiset.count_replicate]
    by_cases hjj : j = j₀
    · rw [hjj]
      have heq : j₀ * d ^ nyirendaExp d m j₀ = i :=
        hl₀_eq ▸ dFreeCore_mul_pow_dValuation d i
      simp [heq]
    · simp only [hjj, ↓reduceIte, ite_eq_right_iff]
      intro heq
      exact absurd (((mul_pow_eq_iff_dFreeCore_and_dValuation hd hi_pos).mp
        ⟨hj1, hndvd, heq⟩).1) hjj
  rw [Finset.sum_congr rfl hsecond]
  simp [hj₀_mem, nyirendaQuot_def, j₀]

/-- Reconstructed multiplicity $N_j$ of part $j$ from a target partition `q` under the inverse of
Nyirenda's finite Glaisher map. -/
def nyirendaInvCount (d m : ℕ) {n : ℕ} (q : n.Partition) (j : ℕ) : ℕ :=
  (∑ l ∈ Finset.range (nyirendaExp d m j), q.parts.count (j * d ^ l) * d ^ l) +
    q.parts.count (j * d ^ nyirendaExp d m j) * d ^ nyirendaExp d m j

/-- Definitional unfolding of `nyirendaInvCount`. -/
theorem nyirendaInvCount_def (d m : ℕ) {n : ℕ} (q : n.Partition) (j : ℕ) :
    nyirendaInvCount d m q j =
      (∑ l ∈ Finset.range (nyirendaExp d m j), q.parts.count (j * d ^ l) * d ^ l) +
        q.parts.count (j * d ^ nyirendaExp d m j) * d ^ nyirendaExp d m j :=
  rfl

/-- The multiset of parts of the reconstructed partition $o$ under the inverse of Nyirenda's
finite Glaisher map. -/
def nyirendaInvParts (d m : ℕ) {n : ℕ} (q : n.Partition) : Multiset ℕ :=
  ∑ j ∈ indivisibleIndexSet d m, Multiset.replicate (nyirendaInvCount d m q j) j

/-- Definitional unfolding of `nyirendaInvParts`. -/
theorem nyirendaInvParts_def (d m : ℕ) {n : ℕ} (q : n.Partition) :
    nyirendaInvParts d m q =
      ∑ j ∈ indivisibleIndexSet d m, Multiset.replicate (nyirendaInvCount d m q j) j :=
  rfl

private theorem mem_nyirendaInvParts {d m n : ℕ} {q : n.Partition} {j : ℕ}
    (hj : j ∈ nyirendaInvParts d m q) : 1 ≤ j ∧ ¬ d ∣ j ∧ j < m * d := by
  rw [nyirendaInvParts_def, ← Multiset.count_pos, multiset_count_finset_sum] at hj
  obtain ⟨j', hj', hpos⟩ := Finset.sum_pos_iff.mp hj
  obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp (Multiset.count_pos.mp hpos)
  obtain ⟨h1, hlt, hndvd⟩ := mem_indivisibleIndexSet.mp hj'
  exact ⟨h1, hndvd, hlt⟩

private theorem count_nyirendaInvParts (d m : ℕ) {n : ℕ} (q : n.Partition) (j : ℕ) :
    (nyirendaInvParts d m q).count j =
      if j ∈ indivisibleIndexSet d m then nyirendaInvCount d m q j else 0 := by
  rw [nyirendaInvParts_def, multiset_count_finset_sum]
  by_cases hj : j ∈ indivisibleIndexSet d m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    calc
      ∑ x ∈ indivisibleIndexSet d m,
          (Multiset.replicate (nyirendaInvCount d m q x) x).count j
        = ∑ x ∈ indivisibleIndexSet d m,
            if x = j then nyirendaInvCount d m q x else 0 :=
          Finset.sum_congr rfl fun x _ ↦ Multiset.count_replicate _ _ _
      _ = nyirendaInvCount d m q j := by simp [hj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right_iff]
    rintro rfl
    exact absurd hx hj

private theorem parts_eq_zero_of_d_eq_one_or_m_eq_zero {n d m : ℕ} {q : n.Partition}
    (hq : q ∈ nyirendaTargetSet n d m) (hcase : d = 1 ∨ m = 0) :
    indivisibleIndexSet d m = ∅ ∧ q.parts = 0 := by
  obtain ⟨hq_le, hq_cnt⟩ := mem_nyirendaTargetSet.mp hq
  rcases hcase with rfl | rfl
  · refine ⟨by ext j; simp, Multiset.eq_zero_iff_forall_notMem.mpr fun i hi ↦ ?_⟩
    have hlt1 := hq_cnt i (q.parts_pos hi) (by simpa using hq_le i hi)
    have hpos := Multiset.count_pos.mpr hi
    omega
  · refine ⟨by ext j; simp, Multiset.eq_zero_iff_forall_notMem.mpr fun i hi ↦ ?_⟩
    have hi_le : i ≤ 0 := by simpa using hq_le i hi
    have hpos := q.parts_pos hi
    omega

private theorem sum_nyirendaInvParts {n d m : ℕ} (hd : 1 ≤ d) {q : n.Partition}
    (hq : q ∈ nyirendaTargetSet n d m) :
    (nyirendaInvParts d m q).sum = n := by
  obtain ⟨hq_le, _⟩ := mem_nyirendaTargetSet.mp hq
  by_cases hcase : d = 1 ∨ m = 0
  · obtain ⟨hempty, hq0⟩ := parts_eq_zero_of_d_eq_one_or_m_eq_zero hq hcase
    rw [nyirendaInvParts_def, hempty, Finset.sum_empty, ← hq0, q.parts_sum]
  · have hd2 : 2 ≤ d := by omega
    rw [nyirendaInvParts_def, multiset_sum_finset_sum]
    have hsplit :
        (∑ j ∈ indivisibleIndexSet d m,
            (Multiset.replicate (nyirendaInvCount d m q j) j).sum) =
          (∑ jl ∈ (indivisibleIndexSet d m).sigma (fun j ↦ Finset.range (nyirendaExp d m j)),
              q.parts.count (jl.1 * d ^ jl.2) * (jl.1 * d ^ jl.2)) +
            ∑ j ∈ indivisibleIndexSet d m,
              q.parts.count (j * d ^ nyirendaExp d m j) * (j * d ^ nyirendaExp d m j) := by
      rw [Finset.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Multiset.sum_replicate, smul_eq_mul, nyirendaInvCount_def, Nat.add_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · ring
    rw [hsplit]
    have hbij₁ :
        (∑ jl ∈ (indivisibleIndexSet d m).sigma (fun j ↦ Finset.range (nyirendaExp d m j)),
            q.parts.count (jl.1 * d ^ jl.2) * (jl.1 * d ^ jl.2)) =
          ∑ i ∈ Finset.Icc 1 m, q.parts.count i * i := by
      refine Finset.sum_nbij' (fun jl ↦ jl.1 * d ^ jl.2)
        (fun i ↦ ⟨dFreeCore d i, dValuation d i⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨j, l⟩ hjl
        obtain ⟨hj, hl⟩ := Finset.mem_sigma.mp hjl
        exact Finset.mem_Icc.mpr (mul_pow_bounds_of_lt_nyirendaExp hd2 hj hl)
      · intro i hi
        obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
        have himd : i ≤ m * d := him.trans (Nat.le_mul_of_pos_right m (by omega))
        exact Finset.mem_sigma.mpr
          ⟨mem_indivisibleIndexSet.mpr
            ⟨dFreeCore_pos d hi1, dFreeCore_lt_mul hd2 hi1 himd, not_dvd_dFreeCore hd2 hi1⟩,
           Finset.mem_range.mpr ((le_iff_dValuation_lt_nyirendaExp hd2 hi1 himd).mp him)⟩
      · rintro ⟨j, l⟩ hjl
        obtain ⟨hj1, _, hndvd⟩ := mem_indivisibleIndexSet.mp (Finset.mem_sigma.mp hjl).1
        exact Sigma.ext (dFreeCore_mul_pow hd2 hj1 hndvd l)
          (heq_of_eq (dValuation_mul_pow hd2 hj1 hndvd l))
      · exact fun i _ ↦ dFreeCore_mul_pow_dValuation d i
    have hbij₂ :
        (∑ j ∈ indivisibleIndexSet d m,
            q.parts.count (j * d ^ nyirendaExp d m j) * (j * d ^ nyirendaExp d m j)) =
          ∑ i ∈ Finset.Ioc m (m * d), q.parts.count i * i := by
      refine Finset.sum_nbij' (fun j ↦ j * d ^ nyirendaExp d m j) (dFreeCore d)
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        obtain ⟨hj1, hj_lt, _⟩ := mem_indivisibleIndexSet.mp hj
        exact Finset.mem_Ioc.mpr (nyirendaExp_spec hd2 hj1 hj_lt.le)
      · intro i hi
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hi
        have hi1 : 1 ≤ i := by omega
        exact mem_indivisibleIndexSet.mpr
          ⟨dFreeCore_pos d hi1, dFreeCore_lt_mul hd2 hi1 hle, not_dvd_dFreeCore hd2 hi1⟩
      · intro j hj
        obtain ⟨hj1, _, hndvd⟩ := mem_indivisibleIndexSet.mp hj
        exact dFreeCore_mul_pow hd2 hj1 hndvd (nyirendaExp d m j)
      · intro i hi
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hi
        rw [← (lt_iff_dValuation_eq_nyirendaExp hd2 (by omega) hle).mp hgt]
        exact dFreeCore_mul_pow_dValuation d i
    rw [hbij₁, hbij₂]
    have hunion :
        (∑ i ∈ Finset.Icc 1 m, q.parts.count i * i) +
          (∑ i ∈ Finset.Ioc m (m * d), q.parts.count i * i) =
          ∑ i ∈ Finset.Icc 1 (m * d), q.parts.count i * i := by
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m (m * d)) :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          rw [Finset.mem_Icc] at hx₁; rw [Finset.mem_Ioc] at hx₂; omega
      have heq_set : Finset.Icc 1 m ∪ Finset.Ioc m (m * d) = Finset.Icc 1 (m * d) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
        omega
      rw [← Finset.sum_union hdisj, heq_set]
    rw [hunion]
    have hsub : q.parts.toFinset ⊆ Finset.Icc 1 (m * d) := fun i hi ↦
      Finset.mem_Icc.mpr ⟨q.parts_pos (Multiset.mem_toFinset.mp hi),
        hq_le i (Multiset.mem_toFinset.mp hi)⟩
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [Multiset.mem_toFinset] at hi
      rw [Multiset.count_eq_zero.mpr hi, zero_mul])]
    calc
      ∑ i ∈ q.parts.toFinset, q.parts.count i * i
        = ∑ i ∈ q.parts.toFinset, q.parts.count i • i := by simp [smul_eq_mul]
      _ = q.parts.sum := (Finset.sum_multiset_count q.parts).symm
      _ = n := q.parts_sum

/-- **Nyirenda's finite Glaisher bijection**: for `1 ≤ d`, explicit truncated base-$d$ equivalence
between partitions of `n` into $d$-indivisible parts `< m * d` (`indivisibleBoundedSet n d m`) and
partitions of `n` into parts `≤ m * d` in which parts `≤ m` repeat fewer than `d` times
(`nyirendaTargetSet n d m`). -/
def nyirendaEquiv (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    {p : n.Partition // p ∈ indivisibleBoundedSet n d m} ≃
      {p : n.Partition // p ∈ nyirendaTargetSet n d m} where
  toFun o :=
    ⟨{ parts := nyirendaParts d m o.1
       parts_pos := by exact fun hi ↦ (mem_nyirendaParts_bounds hi).1
       parts_sum := by exact sum_nyirendaParts o.2 },
      by
        rw [mem_nyirendaTargetSet]
        refine ⟨fun i hi ↦ (mem_nyirendaParts_bounds hi).2, fun i hi1 him ↦ ?_⟩
        by_cases hd1 : d = 1
        · subst hd1
          have hempty : indivisibleIndexSet 1 m = ∅ := by ext j; simp
          simp [nyirendaParts_def, hempty]
        · rw [count_nyirendaParts_of_le (by omega) o.1 hi1 him]
          exact Nat.mod_lt _ (by omega)⟩
  invFun q :=
    ⟨{ parts := nyirendaInvParts d m q.1
       parts_pos := by exact fun hj ↦ (mem_nyirendaInvParts hj).1
       parts_sum := by exact sum_nyirendaInvParts hd q.2 },
      by
        rw [mem_indivisibleBoundedSet]
        intro j hj
        obtain ⟨_, hndvd, hlt⟩ := mem_nyirendaInvParts hj
        exact ⟨hndvd, hlt⟩⟩
  left_inv o := by
    apply Subtype.ext; apply Nat.Partition.ext; apply Multiset.ext.mpr; intro j
    change (nyirendaInvParts d m
      { parts := nyirendaParts d m o.1, parts_pos := _, parts_sum := _ }).count j =
      o.1.parts.count j
    rw [count_nyirendaInvParts]
    by_cases hj : j ∈ indivisibleIndexSet d m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, nyirendaInvCount_def]
      obtain ⟨hd2, _⟩ := two_le_and_one_le_of_mem_indivisibleIndexSet hj
      obtain ⟨hj1, hj_lt, hndvd⟩ := mem_indivisibleIndexSet.mp hj
      have hdigits : ∀ l ∈ Finset.range (nyirendaExp d m j),
          (nyirendaParts d m o.1).count (j * d ^ l) = nyirendaDigit d o.1 j l := by
        intro l hl
        obtain ⟨hpos, hle_m⟩ := mul_pow_bounds_of_lt_nyirendaExp hd2 hj hl
        rw [count_nyirendaParts_of_le hd2 o.1 hpos hle_m, dFreeCore_mul_pow hd2 hj1 hndvd l,
          dValuation_mul_pow hd2 hj1 hndvd l, nyirendaDigit_def]
      have hquot : (nyirendaParts d m o.1).count (j * d ^ nyirendaExp d m j) =
          nyirendaQuot d m o.1 j := by
        obtain ⟨hgt, hle_md⟩ := nyirendaExp_spec hd2 hj1 hj_lt.le
        rw [count_nyirendaParts_of_gt_of_le hd2 o.1 hgt hle_md,
          dFreeCore_mul_pow hd2 hj1 hndvd (nyirendaExp d m j), nyirendaQuot_def]
      have hsum_eq :
          ∑ l ∈ Finset.range (nyirendaExp d m j),
              (nyirendaParts d m o.1).count (j * d ^ l) * d ^ l =
            ∑ l ∈ Finset.range (nyirendaExp d m j), nyirendaDigit d o.1 j l * d ^ l :=
        Finset.sum_congr rfl fun l hl ↦ by rw [hdigits l hl]
      change (∑ l ∈ Finset.range (nyirendaExp d m j),
          (nyirendaParts d m o.1).count (j * d ^ l) * d ^ l) +
        (nyirendaParts d m o.1).count (j * d ^ nyirendaExp d m j) * d ^ nyirendaExp d m j =
        o.1.parts.count j
      rw [hsum_eq, hquot, ← count_eq_sum_nyirendaDigit_add_nyirendaQuot d m o.1 j]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      symm
      exact Multiset.count_eq_zero.mpr fun hj_mem ↦
        hj (mem_indivisibleIndexSet.mpr ⟨o.1.parts_pos hj_mem,
          ((mem_indivisibleBoundedSet.mp o.2) j hj_mem).2,
          ((mem_indivisibleBoundedSet.mp o.2) j hj_mem).1⟩)
  right_inv q := by
    obtain ⟨hq_le, hq_cnt⟩ := mem_nyirendaTargetSet.mp q.2
    apply Subtype.ext; apply Nat.Partition.ext; apply Multiset.ext.mpr; intro i
    let o_rec : n.Partition :=
      { parts := nyirendaInvParts d m q.1
        parts_pos := by exact fun hj ↦ (mem_nyirendaInvParts hj).1
        parts_sum := by exact sum_nyirendaInvParts hd q.2 }
    change (nyirendaParts d m o_rec).count i = q.1.parts.count i
    by_cases hcase : d = 1 ∨ m = 0
    · obtain ⟨hempty, hq0⟩ := parts_eq_zero_of_d_eq_one_or_m_eq_zero q.2 hcase
      simp [nyirendaParts_def, hempty, hq0]
    · have hd2 : 2 ≤ d := by omega
      by_cases hi0 : i = 0
      · subst hi0
        rw [q.1.count_parts_zero, Multiset.count_eq_zero]
        exact fun hmem ↦ absurd (mem_nyirendaParts_bounds hmem).1 (by omega)
      · have hi1 : 1 ≤ i := by omega
        by_cases himd : i ≤ m * d
        · set j₀ := dFreeCore d i
          have hj₀_mem : j₀ ∈ indivisibleIndexSet d m :=
            mem_indivisibleIndexSet.mpr
              ⟨dFreeCore_pos d hi1, dFreeCore_lt_mul hd2 hi1 himd, not_dvd_dFreeCore hd2 hi1⟩
          have ha_lt : ∀ l ∈ Finset.range (nyirendaExp d m j₀),
              q.1.parts.count (j₀ * d ^ l) < d := fun l hl ↦
            hq_cnt _ (mul_pow_bounds_of_lt_nyirendaExp hd2 hj₀_mem hl).1
              (mul_pow_bounds_of_lt_nyirendaExp hd2 hj₀_mem hl).2
          obtain ⟨hdiv_eq, hmod_eq⟩ :=
            div_and_mod_of_truncated_base hd ha_lt (nyirendaInvCount_def d m q.1 j₀)
          by_cases him : i ≤ m
          · rw [count_nyirendaParts_of_le hd2 o_rec hi1 him]
            change ((nyirendaInvParts d m q.1).count j₀ / d ^ dValuation d i) % d =
              q.1.parts.count i
            rw [count_nyirendaInvParts, ite_eq_left_iff.mpr fun h ↦ absurd hj₀_mem h,
              hmod_eq (dValuation d i) ((le_iff_dValuation_lt_nyirendaExp hd2 hi1 himd).mp him),
              dFreeCore_mul_pow_dValuation d i]
          · have hgt : m < i := Nat.lt_of_not_ge him
            rw [count_nyirendaParts_of_gt_of_le hd2 o_rec hgt himd]
            change (nyirendaInvParts d m q.1).count j₀ / d ^ nyirendaExp d m j₀ =
              q.1.parts.count i
            rw [count_nyirendaInvParts, ite_eq_left_iff.mpr fun h ↦ absurd hj₀_mem h, hdiv_eq,
              ← (lt_iff_dValuation_eq_nyirendaExp hd2 hi1 himd).mp hgt,
              dFreeCore_mul_pow_dValuation d i]
        · rw [Multiset.count_eq_zero.mpr fun h ↦ himd (mem_nyirendaParts_bounds h).2,
            Multiset.count_eq_zero.mpr fun h ↦ himd (hq_le i h)]

/-- The parts of `(nyirendaEquiv n hd m o).1` equal `nyirendaParts d m o.1`. -/
@[simp, grind =]
theorem nyirendaEquiv_parts {n d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (o : {p : n.Partition // p ∈ indivisibleBoundedSet n d m}) :
    (nyirendaEquiv n hd m o).1.parts = nyirendaParts d m o.1 :=
  rfl

/-- The parts of `((nyirendaEquiv n hd m).symm q).1` equal `nyirendaInvParts d m q.1`. -/
@[simp, grind =]
theorem nyirendaEquiv_symm_parts {n d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (q : {p : n.Partition // p ∈ nyirendaTargetSet n d m}) :
    ((nyirendaEquiv n hd m).symm q).1.parts = nyirendaInvParts d m q.1 :=
  rfl

/-- Multiplicity of a part `1 ≤ i ≤ m` in `(nyirendaEquiv n hd m o).1` when `2 ≤ d`. -/
theorem count_nyirendaEquiv_of_le {n d m : ℕ} (hd : 1 ≤ d) (hd2 : 2 ≤ d)
    (o : {p : n.Partition // p ∈ indivisibleBoundedSet n d m}) {i : ℕ}
    (hi_pos : 1 ≤ i) (hi_le : i ≤ m) :
    (nyirendaEquiv n hd m o).1.parts.count i =
      (o.1.parts.count (dFreeCore d i) / d ^ dValuation d i) % d :=
  count_nyirendaParts_of_le hd2 o.1 hi_pos hi_le

/-- Multiplicity of a part `m < i ≤ m * d` in `(nyirendaEquiv n hd m o).1` when `2 ≤ d`. -/
theorem count_nyirendaEquiv_of_gt_of_le {n d m : ℕ} (hd : 1 ≤ d) (hd2 : 2 ≤ d)
    (o : {p : n.Partition // p ∈ indivisibleBoundedSet n d m}) {i : ℕ}
    (hi_gt : m < i) (hi_le : i ≤ m * d) :
    (nyirendaEquiv n hd m o).1.parts.count i =
      o.1.parts.count (dFreeCore d i) / d ^ nyirendaExp d m (dFreeCore d i) :=
  count_nyirendaParts_of_gt_of_le hd2 o.1 hi_gt hi_le

/-- Multiplicity of any integer `i > m * d` in `(nyirendaEquiv n hd m o).1` is `0`. -/
theorem count_nyirendaEquiv_of_gt {n d m : ℕ} (hd : 1 ≤ d)
    (o : {p : n.Partition // p ∈ indivisibleBoundedSet n d m}) {i : ℕ} (hi_gt : m * d < i) :
    (nyirendaEquiv n hd m o).1.parts.count i = 0 := by
  rw [nyirendaEquiv_parts, Multiset.count_eq_zero]
  intro hmem
  exact (not_le_of_gt hi_gt) (mem_nyirendaParts_bounds hmem).2

/-- Multiplicity of `j` in `((nyirendaEquiv n hd m).symm q).1`. -/
theorem count_nyirendaEquiv_symm {n d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (q : {p : n.Partition // p ∈ nyirendaTargetSet n d m}) (j : ℕ) :
    ((nyirendaEquiv n hd m).symm q).1.parts.count j =
      if j ∈ indivisibleIndexSet d m then nyirendaInvCount d m q.1 j else 0 :=
  count_nyirendaInvParts d m q.1 j

/-- Finite Glaisher equinumerosity: `#(indivisibleBoundedSet n d m) = #(nyirendaTargetSet n d m)`
for all `n, m : ℕ` and `1 ≤ d`. -/
theorem card_indivisibleBoundedSet_eq (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    #(indivisibleBoundedSet n d m) = #(nyirendaTargetSet n d m) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (nyirendaEquiv n hd m)

/-- When `1 ≤ d` and `n < m`, `indivisibleBoundedSet n d m` stabilizes to
`Nat.Partition.restricted n (¬ d ∣ ·)`. -/
theorem indivisibleBoundedSet_eq_restricted_of_lt {n d m : ℕ} (hd : 1 ≤ d) (hnm : n < m) :
    indivisibleBoundedSet n d m = Nat.Partition.restricted n (¬ d ∣ ·) := by
  rw [indivisibleBoundedSet_eq_partSetA_zero, partSetA_eq_divisibleCountSet_of_lt hd hnm,
    divisibleCountSet_zero_mid_eq_restricted]

/-- When `1 ≤ d` and `n ≤ m`, `nyirendaTargetSet n d m` stabilizes to
`Nat.Partition.countRestricted n d`. -/
theorem nyirendaTargetSet_eq_countRestricted_of_le {n d m : ℕ} (hd : 1 ≤ d) (hnm : n ≤ m) :
    nyirendaTargetSet n d m = Nat.Partition.countRestricted n d := by
  ext p
  rw [mem_nyirendaTargetSet, Nat.Partition.countRestricted, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hcnt⟩ i hi
    exact hcnt i (p.parts_pos hi) ((p.le_of_mem_parts hi).trans hnm)
  · intro hcnt
    refine ⟨fun i hi ↦ (p.le_of_mem_parts hi).trans
      (hnm.trans (Nat.le_mul_of_pos_right m hd)), fun i _ _ ↦ ?_⟩
    by_cases hi : i ∈ p.parts
    · exact hcnt i hi
    · rw [Multiset.count_eq_zero.mpr hi]
      exact hd

/-- **Glaisher's classical partition bijection**, obtained constructively by specializing
`nyirendaEquiv` at `m = n + 1`. -/
def glaisherEquiv (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    {p : n.Partition // p ∈ Nat.Partition.restricted n (¬ d ∣ ·)} ≃
      {p : n.Partition // p ∈ Nat.Partition.countRestricted n d} :=
  (Equiv.subtypeEquivRight fun p ↦ by
      rw [← indivisibleBoundedSet_eq_restricted_of_lt hd (Nat.lt_succ_self n)]).trans
    ((nyirendaEquiv n hd (n + 1)).trans
      (Equiv.subtypeEquivRight fun p ↦ by
        rw [nyirendaTargetSet_eq_countRestricted_of_le hd (Nat.le_succ n)]))

/-- The underlying partition of `glaisherEquiv n hd o` has parts `nyirendaParts d (n + 1) o.1`. -/
@[simp, grind =]
theorem glaisherEquiv_parts {n d : ℕ} (hd : 1 ≤ d)
    (o : {p : n.Partition // p ∈ Nat.Partition.restricted n (¬ d ∣ ·)}) :
    (glaisherEquiv n hd o).1.parts = nyirendaParts d (n + 1) o.1 :=
  rfl

/-- The underlying partition of `(glaisherEquiv n hd).symm q` has parts
`nyirendaInvParts d (n + 1) q.1`. -/
@[simp, grind =]
theorem glaisherEquiv_symm_parts {n d : ℕ} (hd : 1 ≤ d)
    (q : {p : n.Partition // p ∈ Nat.Partition.countRestricted n d}) :
    ((glaisherEquiv n hd).symm q).1.parts = nyirendaInvParts d (n + 1) q.1 :=
  rfl

/-! ### Section 3: Conjugation of $d$-Divisible Partitions and the $\mu^\ast_0 + \epsilon$ Split -/

/-- Scoped decidability for divisibility of all part multiplicities in a partition. -/
scoped instance decidableForallDvdCount {n : ℕ} (d : ℕ) (p : n.Partition) :
    Decidable (∀ i, d ∣ p.parts.count i) :=
  decidable_of_iff (∀ i ∈ p.parts.toFinset, d ∣ p.parts.count i)
    ⟨fun h i ↦ by
      by_cases hi : i ∈ p.parts
      · exact h i (Multiset.mem_toFinset.mpr hi)
      · rw [Multiset.count_eq_zero.mpr hi]
        exact dvd_zero d,
     fun h i _ ↦ h i⟩

/-- The finset of partitions of `n` having exactly `k` parts, all divisible by `d`. -/
def divisibleExactSet (n k d : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.parts.card = k ∧ ∀ a ∈ p.parts, d ∣ a

/-- Definitional unfolding of `divisibleExactSet`. -/
theorem divisibleExactSet_def (n k d : ℕ) :
    divisibleExactSet n k d =
      Finset.univ.filter fun p ↦ p.parts.card = k ∧ ∀ a ∈ p.parts, d ∣ a :=
  rfl

/-- Membership characterization for `divisibleExactSet`. -/
@[simp, grind =]
theorem mem_divisibleExactSet {n k d : ℕ} {p : n.Partition} :
    p ∈ divisibleExactSet n k d ↔ p.parts.card = k ∧ ∀ a ∈ p.parts, d ∣ a := by
  simp [divisibleExactSet_def]

/-- The finset of partitions of `n` having largest part `k` and every part multiplicity divisible
by `d`. -/
def conjugateMultSet (n k d : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.largestPart = k ∧ ∀ i, d ∣ p.parts.count i

/-- Definitional unfolding of `conjugateMultSet`. -/
theorem conjugateMultSet_def (n k d : ℕ) :
    conjugateMultSet n k d =
      Finset.univ.filter fun p ↦ p.largestPart = k ∧ ∀ i, d ∣ p.parts.count i :=
  rfl

/-- Membership characterization for `conjugateMultSet`. -/
@[simp, grind =]
theorem mem_conjugateMultSet {n k d : ℕ} {p : n.Partition} :
    p ∈ conjugateMultSet n k d ↔ p.largestPart = k ∧ ∀ i, d ∣ p.parts.count i := by
  simp [conjugateMultSet_def]

private theorem count_conjugate_eq_Ico_card {n : ℕ} (p : n.Partition) {i : ℕ} (hi : 1 ≤ i) :
    p.conjugate.parts.count i =
      (YoungDiagram.ofPartition p).rowLen (i - 1) - (YoungDiagram.ofPartition p).rowLen i := by
  set D := YoungDiagram.ofPartition p
  rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    YoungDiagram.colLen_transpose]
  have heq :
      Finset.filter ((fun x ↦ i = x) ∘ D.transpose.rowLen) (Finset.range (D.rowLen 0)) =
        Finset.Ico (D.rowLen i) (D.rowLen (i - 1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Function.comp_apply,
      YoungDiagram.rowLen_transpose]
    constructor
    · rintro ⟨_, hcol⟩
      have hmem : (i - 1, r) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hnot : (i, r) ∉ D := by
        rw [YoungDiagram.mem_iff_lt_colLen, ← hcol]
        exact lt_irrefl i
      exact ⟨Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot),
        YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩
    · rintro ⟨hge, hlt⟩
      refine ⟨hlt.trans_le (D.rowLen_anti 0 (i - 1) (Nat.zero_le _)), ?_⟩
      have h1 : i - 1 < D.colLen r :=
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
      have h2 : D.colLen r ≤ i :=
        Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_colLen.mpr
          (mt YoungDiagram.mem_iff_lt_rowLen.mp (not_lt_of_ge hge)))
      omega
  rw [heq, Nat.card_Ico]

private theorem forall_dvd_parts_iff_forall_dvd_count_conjugate {n d : ℕ} (p : n.Partition) :
    (∀ a ∈ p.parts, d ∣ a) ↔ ∀ i, d ∣ p.conjugate.parts.count i := by
  set D := YoungDiagram.ofPartition p
  have hrow_dvd_iff : (∀ a ∈ p.parts, d ∣ a) ↔ ∀ r, d ∣ D.rowLen r := by
    constructor
    · intro hdvd r
      rw [YoungDiagram.rowLen_ofPartition]
      by_cases hr : r < (p.parts.sort (· ≥ ·)).length
      · rw [List.getD_eq_getElem _ _ hr]
        exact hdvd _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hr))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]
        exact dvd_zero d
    · intro hrow a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr ha)
      have hlen := hrow r
      rwa [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hr] at hlen
  rw [hrow_dvd_iff]
  constructor
  · intro hrow i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [p.conjugate.count_parts_zero]
      exact dvd_zero d
    · rw [count_conjugate_eq_Ico_card p hi]
      exact Nat.dvd_sub (hrow (i - 1)) (hrow i)
  · intro hcnt r
    have hdesc : ∀ t r : ℕ, D.colLen 0 - r ≤ t → d ∣ D.rowLen r := by
      intro t
      induction t with
      | zero =>
        intro r hr
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
        exact dvd_zero d
      | succ t ih =>
        intro r hr
        by_cases hge : D.colLen 0 ≤ r
        · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hge]
          exact dvd_zero d
        · have hnext : d ∣ D.rowLen (r + 1) := ih (r + 1) (by omega)
          have hdiff := hcnt (r + 1)
          rw [count_conjugate_eq_Ico_card p (by omega), Nat.add_sub_cancel] at hdiff
          exact Nat.sub_add_cancel (D.rowLen_anti r (r + 1) (Nat.le_succ r)) ▸ dvd_add hdiff hnext
    exact hdesc (D.colLen 0 - r) r le_rfl

/-- Partition conjugation restricts to a bijection between `divisibleExactSet n k d` and
`conjugateMultSet n k d`. -/
theorem conjugate_mem_conjugateMultSet_iff {n k d : ℕ} {p : n.Partition} :
    p.conjugate ∈ conjugateMultSet n k d ↔ p ∈ divisibleExactSet n k d := by
  rw [mem_conjugateMultSet, mem_divisibleExactSet, Nat.Partition.largestPart_conjugate,
    ← forall_dvd_parts_iff_forall_dvd_count_conjugate]

/-- Inverse conjugation membership: `q.conjugate ∈ divisibleExactSet n k d` iff
`q ∈ conjugateMultSet n k d`. -/
theorem conjugate_mem_divisibleExactSet_iff {n k d : ℕ} {q : n.Partition} :
    q.conjugate ∈ divisibleExactSet n k d ↔ q ∈ conjugateMultSet n k d := by
  rw [← conjugate_mem_conjugateMultSet_iff, Nat.Partition.conjugate_conjugate]

private theorem conjugate_mem_conjugateMultSet_of_pos {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {p : n.Partition} (hp : p ∈ divisibleExactSet n k d) :
    p.conjugate ∈ conjugateMultSet n k d ∧ d ≤ p.conjugate.parts.count k := by
  have hmem : p.conjugate ∈ conjugateMultSet n k d := conjugate_mem_conjugateMultSet_iff.mpr hp
  obtain ⟨hlargest, hdvd⟩ := mem_conjugateMultSet.mp hmem
  have hk_mem : k ∈ p.conjugate.parts := ((Nat.Partition.largestPart_eq_iff hk).mp hlargest).1
  exact ⟨hmem, Nat.le_of_dvd (lt_of_lt_of_le hd
    (Nat.le_of_dvd (Multiset.count_pos.mpr hk_mem) (hdvd k))) (hdvd k)⟩

/-- Explicit conjugation bijection between `divisibleExactSet n k d` ($k$-part partitions of `n`
whose parts are all divisible by `d`) and `conjugateMultSet n k d` (partitions of `n` with largest
part `k` and all part multiplicities divisible by `d`). -/
def divisibleConjugateEquiv (n : ℕ) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    {p : n.Partition // p ∈ divisibleExactSet n k d} ≃
      {p : n.Partition // p ∈ conjugateMultSet n k d} where
  toFun p := ⟨p.1.conjugate, by exact (conjugate_mem_conjugateMultSet_of_pos hk hd p.2).1⟩
  invFun q := ⟨q.1.conjugate, by exact conjugate_mem_divisibleExactSet_iff.mpr q.2⟩
  left_inv p := Subtype.ext (Nat.Partition.conjugate_conjugate p.1)
  right_inv q := Subtype.ext (Nat.Partition.conjugate_conjugate q.1)

/-- Applying `divisibleConjugateEquiv` takes the conjugate partition. -/
@[simp, grind =]
theorem divisibleConjugateEquiv_val {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (p : {p : n.Partition // p ∈ divisibleExactSet n k d}) :
    (divisibleConjugateEquiv n hk hd p).1 = p.1.conjugate :=
  rfl

/-- Applying `(divisibleConjugateEquiv n hk hd).symm` takes the conjugate partition. -/
@[simp, grind =]
theorem divisibleConjugateEquiv_symm_val {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (q : {p : n.Partition // p ∈ conjugateMultSet n k d}) :
    ((divisibleConjugateEquiv n hk hd).symm q).1 = q.1.conjugate :=
  rfl

/-- Equinumerosity `#(divisibleExactSet n k d) = #(conjugateMultSet n k d)` via conjugation. -/
theorem card_divisibleExactSet_eq (n k d : ℕ) :
    #(divisibleExactSet n k d) = #(conjugateMultSet n k d) := by
  refine Finset.card_bij (fun p _ ↦ p.conjugate)
    (fun _ hp ↦ conjugate_mem_conjugateMultSet_iff.mpr hp)
    (fun p₁ _ p₂ _ h ↦ by
      rw [← Nat.Partition.conjugate_conjugate p₁, h, Nat.Partition.conjugate_conjugate])
    fun q hq ↦ ⟨q.conjugate, conjugate_mem_divisibleExactSet_iff.mpr hq,
      Nat.Partition.conjugate_conjugate q⟩

/-- For `1 ≤ k`, `1 ≤ d`, and `ν ∈ conjugateMultSet n k d`, the largest part `k` occurs with
positive multiplicity divisible by `d` (in particular at least `d` times), and every part `i > k`
has multiplicity `0`. -/
theorem count_mem_conjugateMultSet_properties {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {ν : n.Partition} (hν : ν ∈ conjugateMultSet n k d) :
    d ≤ ν.parts.count k ∧ 0 < ν.parts.count k / d ∧ ∀ i, k < i → ν.parts.count i = 0 := by
  obtain ⟨hlargest, hdvd⟩ := mem_conjugateMultSet.mp hν
  obtain ⟨hk_mem, hle_k⟩ := (Nat.Partition.largestPart_eq_iff hk).mp hlargest
  have hge_d : d ≤ ν.parts.count k := Nat.le_of_dvd (Multiset.count_pos.mpr hk_mem) (hdvd k)
  refine ⟨hge_d, Nat.div_pos hge_d hd, fun i hik ↦ Multiset.count_eq_zero.mpr fun hi ↦ ?_⟩
  exact (not_le_of_gt hik) (hle_k i hi)

/-- Lower subpartition multiset $\mu^\ast_0$, retaining all parts of `ν` that are at most `m`. -/
def muStarZeroParts (m : ℕ) {n : ℕ} (ν : n.Partition) : Multiset ℕ :=
  ν.parts.filter (· ≤ m)

/-- Definitional unfolding of `muStarZeroParts`. -/
theorem muStarZeroParts_def (m : ℕ) {n : ℕ} (ν : n.Partition) :
    muStarZeroParts m ν = ν.parts.filter (· ≤ m) :=
  rfl

/-- Multiplicity of `s` in `muStarZeroParts m ν`. -/
@[simp, grind =]
theorem count_muStarZeroParts (m : ℕ) {n : ℕ} (ν : n.Partition) (s : ℕ) :
    (muStarZeroParts m ν).count s = if s ≤ m then ν.parts.count s else 0 := by
  rw [muStarZeroParts_def, Multiset.count_filter]

/-- When `ν ∈ conjugateMultSet n k d`, `muStarZeroParts m ν` equals
`∑ i ∈ Finset.Icc 1 (min m k), Multiset.replicate (ν.parts.count i) i`. -/
theorem muStarZeroParts_eq_sum_Icc {n k d : ℕ} (m : ℕ) {ν : n.Partition}
    (hν : ν ∈ conjugateMultSet n k d) :
    muStarZeroParts m ν =
      ∑ i ∈ Finset.Icc 1 (min m k), Multiset.replicate (ν.parts.count i) i := by
  obtain ⟨hlargest, _⟩ := mem_conjugateMultSet.mp hν
  apply Multiset.ext.mpr
  intro s
  rw [count_muStarZeroParts, multiset_count_finset_sum]
  by_cases hs_mem : s ∈ Finset.Icc 1 (min m k)
  · have hsm : s ≤ m := (Finset.mem_Icc.mp hs_mem).2.trans (min_le_left m k)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsm h]
    calc
      ν.parts.count s =
          ∑ i ∈ Finset.Icc 1 (min m k), if i = s then ν.parts.count i else 0 := by simp [hs_mem]
      _ = ∑ i ∈ Finset.Icc 1 (min m k), (Multiset.replicate (ν.parts.count i) i).count s :=
        Finset.sum_congr rfl fun i _ ↦ (Multiset.count_replicate _ _ _).symm
  · have hsum0 :
        ∑ i ∈ Finset.Icc 1 (min m k), (Multiset.replicate (ν.parts.count i) i).count s = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Multiset.count_replicate, ite_eq_right_iff]
      rintro rfl
      exact absurd hi hs_mem
    rw [hsum0]
    by_cases hsm : s ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsm h, Multiset.count_eq_zero]
      intro hs_parts
      exact hs_mem (Finset.mem_Icc.mpr
        ⟨ν.parts_pos hs_parts, le_min hsm (hlargest ▸ ν.le_largestPart_of_mem hs_parts)⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsm]

/-- Rescaled upper subpartition multiset $\epsilon = \sum_{m < i \le k} (c_i / d) \cdot (d i)$
associated with `ν : n.Partition`. -/
def epsilonParts (d m k : ℕ) {n : ℕ} (ν : n.Partition) : Multiset ℕ :=
  ∑ i ∈ Finset.Ioc m k, Multiset.replicate (ν.parts.count i / d) (d * i)

/-- Definitional unfolding of `epsilonParts`. -/
theorem epsilonParts_def (d m k : ℕ) {n : ℕ} (ν : n.Partition) :
    epsilonParts d m k ν =
      ∑ i ∈ Finset.Ioc m k, Multiset.replicate (ν.parts.count i / d) (d * i) :=
  rfl

/-- When `k ≤ m`, `epsilonParts d m k ν` is empty (`0`). -/
@[simp, grind =]
theorem epsilonParts_of_le (d : ℕ) {m k : ℕ} (hkm : k ≤ m) {n : ℕ} (ν : n.Partition) :
    epsilonParts d m k ν = 0 := by
  rw [epsilonParts_def, Finset.Ioc_eq_empty (not_lt_of_ge hkm), Finset.sum_empty]

/-- Exact multiplicity formula for `epsilonParts d m k ν` when `1 ≤ d`. -/
theorem count_epsilonParts {d : ℕ} (hd : 1 ≤ d) (m k : ℕ) {n : ℕ} (ν : n.Partition) (s : ℕ) :
    (epsilonParts d m k ν).count s =
      if d ∣ s ∧ m * d < s ∧ s ≤ k * d then ν.parts.count (s / d) / d else 0 := by
  rw [epsilonParts_def, multiset_count_finset_sum]
  by_cases hs : d ∣ s ∧ m * d < s ∧ s ≤ k * d
  · obtain ⟨hdvd, hgt, hle⟩ := hs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hdvd, hgt, hle⟩ h]
    have hmul_eq : (s / d) * d = s := Nat.div_mul_cancel hdvd
    have hi_gt : m < s / d := Nat.lt_of_mul_lt_mul_right (hmul_eq.symm ▸ hgt)
    have hi_le : s / d ≤ k := Nat.le_of_mul_le_mul_right (hmul_eq.symm ▸ hle) hd
    have hs_mem : s / d ∈ Finset.Ioc m k := Finset.mem_Ioc.mpr ⟨hi_gt, hi_le⟩
    calc
      ∑ i ∈ Finset.Ioc m k, (Multiset.replicate (ν.parts.count i / d) (d * i)).count s
        = ∑ i ∈ Finset.Ioc m k, if i = s / d then ν.parts.count i / d else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Multiset.count_replicate]
          have heq : d * i = s ↔ i = s / d :=
            ⟨fun h ↦ by rw [← h, Nat.mul_div_cancel_left i hd],
             fun h ↦ by rw [h, mul_comm, hmul_eq]⟩
          by_cases hii : i = s / d
          · subst hii
            simp [heq.mpr rfl]
          · simp [heq, hii]
      _ = ν.parts.count (s / d) / d := by simp [hs_mem]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hmi, hik⟩ := Finset.mem_Ioc.mp hi
    rw [Multiset.count_replicate, ite_eq_right_iff]
    rintro rfl
    exact absurd ⟨dvd_mul_right d i,
      by rw [mul_comm d i]; exact Nat.mul_lt_mul_of_pos_right hmi hd,
      by rw [mul_comm d i]; exact Nat.mul_le_mul_right d hik⟩ hs

/-- Positivity of all parts in `muStarZeroParts m ν + epsilonParts d m k ν` when `1 ≤ d`. -/
theorem pos_of_mem_muStarZeroParts_add_epsilonParts {d m k n : ℕ} (hd : 1 ≤ d)
    (ν : n.Partition) {s : ℕ}
    (hs : s ∈ muStarZeroParts m ν + epsilonParts d m k ν) : 0 < s := by
  rcases Multiset.mem_add.mp hs with h₁ | h₂
  · exact ν.parts_pos (Multiset.mem_of_mem_filter h₁)
  · rw [epsilonParts_def, ← Multiset.count_pos, multiset_count_finset_sum] at h₂
    obtain ⟨i, hi, hpos⟩ := Finset.sum_pos_iff.mp h₂
    rw [Multiset.count_pos, Multiset.mem_replicate] at hpos
    obtain ⟨_, rfl⟩ := hpos
    exact Nat.mul_pos hd (lt_of_le_of_lt (Nat.zero_le m) (Finset.mem_Ioc.mp hi).1)

/-- Size preservation `(muStarZeroParts m ν + epsilonParts d m k ν).sum = n` whenever
`ν ∈ conjugateMultSet n k d`. -/
theorem sum_muStarZeroParts_add_epsilonParts {n k d : ℕ} (m : ℕ) {ν : n.Partition}
    (hν : ν ∈ conjugateMultSet n k d) :
    (muStarZeroParts m ν + epsilonParts d m k ν).sum = n := by
  obtain ⟨hlargest, hdvd⟩ := mem_conjugateMultSet.mp hν
  rw [Multiset.sum_add, muStarZeroParts_def, epsilonParts_def, multiset_sum_finset_sum]
  have heps :
      ∑ i ∈ Finset.Ioc m k, (Multiset.replicate (ν.parts.count i / d) (d * i)).sum =
        (ν.parts.filter (¬ · ≤ m)).sum := by
    have hupper :
        ν.parts.filter (¬ · ≤ m) =
          ∑ i ∈ Finset.Ioc m k, Multiset.replicate (ν.parts.count i) i := by
      apply Multiset.ext.mpr
      intro s
      rw [Multiset.count_filter, multiset_count_finset_sum]
      by_cases hs_mem : s ∈ Finset.Ioc m k
      · have hnot_le : ¬ s ≤ m := not_le_of_gt (Finset.mem_Ioc.mp hs_mem).1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot_le h]
        calc
          ν.parts.count s =
              ∑ i ∈ Finset.Ioc m k, if i = s then ν.parts.count i else 0 := by simp [hs_mem]
          _ = ∑ i ∈ Finset.Ioc m k, (Multiset.replicate (ν.parts.count i) i).count s :=
            Finset.sum_congr rfl fun i _ ↦ (Multiset.count_replicate _ _ _).symm
      · have hsum0 :
            ∑ i ∈ Finset.Ioc m k, (Multiset.replicate (ν.parts.count i) i).count s = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Multiset.count_replicate, ite_eq_right_iff]
          rintro rfl
          exact absurd hi hs_mem
        rw [hsum0]
        by_cases hle : s ≤ m
        · simp [hle]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Multiset.count_eq_zero]
          intro hs_parts
          exact hs_mem (Finset.mem_Ioc.mpr
            ⟨Nat.lt_of_not_ge hle, hlargest ▸ ν.le_largestPart_of_mem hs_parts⟩)
    rw [hupper, multiset_sum_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Nat.div_mul_cancel (hdvd i)]
  rw [heps, ← Multiset.sum_add, Multiset.filter_add_not (· ≤ m) ν.parts, ν.parts_sum]

end Papers.arxiv_2312_09973
