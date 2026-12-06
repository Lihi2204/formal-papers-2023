module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05632.CSDCount
public import Papers.arxiv_2305_05632.Defs
public import Papers.arxiv_2305_05632.Evasive
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_05632.SmallCases

/-!
# Lexicographic Constructions, CSD Spectrum Exclusions, and Evasive Combinations

This module formalizes the lexicographic point set $\mathcal{L}_m \subseteq \mathbb{F}_2^n$, its
dyadic flat decomposition, binary and canonical signed-digit (CSD) non-forcing exclusions, the
repaired missing-value lower bound for $s_2^*(t)$ (with a counterexample to the unguarded bound at
$s_2^*(t) = 1$), and the additive/subtractive combinations with $(k, c)$-subspace evasive sets
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05632.binVal`, `Papers.arxiv_2305_05632.natToF2Vec`,
  `Papers.arxiv_2305_05632.lexico`, `Papers.arxiv_2305_05632.card_lexico`:
  binary integer value, bit-vector decoding, and the lexicographic set $\mathcal{L}_m$.
* `Papers.arxiv_2305_05632.dyadicSubspace`, `Papers.arxiv_2305_05632.dyadicFlat`,
  `Papers.arxiv_2305_05632.lexico_eq_biUnion_dyadicFlat`:
  dyadic $d$-flats and disjoint dyadic partition of $\mathcal{L}_m$.
* `Papers.arxiv_2305_05632.binalak_not_isForcing`,
  `Papers.arxiv_2305_05632.binalak_profile_card_le`,
  `Papers.arxiv_2305_05632.binalak_intro`:
  binary Hamming-weight exclusions and profile cardinality bound for $\mathcal{L}_m$.
* `Papers.arxiv_2305_05632.bin_nonadjacent_alak`, `Papers.arxiv_2305_05632.th_signed`,
  `Papers.arxiv_2305_05632.th_signed_counterexample`:
  CSD weight non-forcing exclusion, repaired missing-value count under $s_2^*(t) \ge 2$, and
  counterexample at $(n, k, t) = (3, 2, 2)$ where $s_2^*(t) = 1$.
* `Papers.arxiv_2305_05632.combination_addition`, `Papers.arxiv_2305_05632.combin_diff`,
  `Papers.arxiv_2305_05632.combination_final`:
  intervals of non-forcing sizes around $m$ obtained by adding or deleting $(k, c)$-evasive sets.

## Source correspondence

* `lexico` (`main.tex`, lines 392–396): `binVal`, `lexico`,
  `card_lexico`, `mem_lexico_iff`.
* `binalak` (`main.tex`, lines 403–417):
  `lexico_eq_biUnion_dyadicFlat`, `flatProfile_lexico_popcount_le`, `binalak_not_isForcing`,
  `binalak_profile_card_le`.
* `binalak_intro` (`main.tex`, lines 177–179): `binalak_intro`.
* `bin_nonadjacent_alak` (`main.tex`, lines 459–466):
  `flatProfile_lexico_csdWeight_le`, `bin_nonadjacent_alak`.
* `th_signed` (`main.tex`, lines 468–474): `th_signed`,
  `th_signed_counterexample`.
* `combination_addition`, `combin_diff`, `combination_final`
  (`main.tex`, lines 482–513, 196–199): `combination_addition`,
  `combin_diff`, `combination_final`.

## Formalization Notes

* Proposition 3.10 (`th_signed`, `main.tex`, lines 468–474): the
  missing-value lower bound $n + 2 + \frac{1}{2} \sum_{i = 2}^{s_2^*(t) - 1}
  [\binom{n + 1 - i}{i} 2^i + \binom{n + 1 - i}{i - 1} 2^{i - 1}]$ fails when $s_2^*(t) = 1$
  (since $i = 1$ contributes $0$ rather than $n + 1$ values in $[1, 2^n]$); for
  $(n, k, t) = (3, 2, 2)$, $\mathrm{Sp}(3; 2, 2) = [2, 6]$ omits only $4 < 5$ values
  (`th_signed_counterexample`). Repaired in `th_signed` by placing the guard $2 \le s_2^*(t)$
  on the missing-value bound while keeping the first exclusion conjunct unconditional for $t > 0$.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Binary Value Encoding and Lexicographic Construction $\mathcal{L}_m$ -/

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => .inl rfl
  | 1 => .inr rfl

private theorem val_zmod2_zero : (0 : ZMod 2).val = 0 := by decide

private theorem val_zmod2_one : (1 : ZMod 2).val = 1 := by decide

/-- Binary integer value $\sum_{i = 0}^{n - 1} \mathrm{val}(x_i) 2^i \in [0, 2^n)$ of a vector
$x \in \mathbb{F}_2^n$. -/
def binVal {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (x i).val * 2 ^ (i : ℕ)

/-- Definitional unfolding of `binVal`. -/
theorem binVal_def {n : ℕ} (x : Fin n → ZMod 2) :
    binVal x = ∑ i : Fin n, (x i).val * 2 ^ (i : ℕ) := by rfl

private theorem binVal_succ {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    binVal x = (x 0).val + 2 * binVal (fun i : Fin n ↦ x i.succ) := by
  rw [binVal_def, Fin.sum_univ_succ, binVal_def, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']
  ring

/-- Every vector in $\mathbb{F}_2^n$ has binary integer value strictly less than $2^n$. -/
theorem binVal_lt_two_pow {n : ℕ} (x : Fin n → ZMod 2) : binVal x < 2 ^ n := by
  induction n with
  | zero => simp [binVal_def]
  | succ n ih =>
    rw [binVal_succ, pow_succ']
    have h0 : (x 0).val < 2 := ZMod.val_lt (x 0)
    have h1 := ih (fun i : Fin n ↦ x i.succ)
    omega

/-- Decodes a natural number `m` into its `n`-bit vector in $\mathbb{F}_2^n$ (LSB at index `0`). -/
def natToF2Vec (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

/-- Definitional unfolding of `natToF2Vec`. -/
theorem natToF2Vec_def (n m : ℕ) :
    natToF2Vec n m = fun i : Fin n ↦ if m.testBit i.1 then 1 else 0 := by rfl

/-- Coordinate evaluation of `natToF2Vec`. -/
@[simp]
theorem natToF2Vec_apply (n m : ℕ) (i : Fin n) :
    natToF2Vec n m i = if m.testBit i.1 then 1 else 0 := by rfl

private theorem testBit_binVal {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    (binVal x).testBit i.1 = decide (x i = 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · rw [binVal_succ, Fin.val_zero, Nat.testBit_zero]
      rcases zmod2_cases (x 0) with h | h
      · rw [h, val_zmod2_zero, zero_add, Nat.mul_mod_right]
        decide
      · rw [h, val_zmod2_one]
        have hmod : (1 + 2 * binVal (fun r : Fin n ↦ x r.succ)) % 2 = 1 := by omega
        rw [hmod]
        decide
    · intro j
      rw [binVal_succ, Fin.val_succ, Nat.testBit_succ]
      have h0 : (x 0).val < 2 := ZMod.val_lt (x 0)
      have hdiv : ((x 0).val + 2 * binVal (fun r : Fin n ↦ x r.succ)) / 2 =
          binVal (fun r : Fin n ↦ x r.succ) := by omega
      rw [hdiv]
      exact ih (fun r : Fin n ↦ x r.succ) j

/-- Decoding `binVal x` recovers `x`. -/
@[simp]
theorem natToF2Vec_binVal {n : ℕ} (x : Fin n → ZMod 2) : natToF2Vec n (binVal x) = x := by
  funext i
  rw [natToF2Vec_apply, testBit_binVal]
  rcases zmod2_cases (x i) with h | h <;> rw [h] <;> decide

/-- Evaluating `binVal` on `natToF2Vec n m` recovers `m` whenever `m < 2 ^ n`. -/
theorem binVal_natToF2Vec {n m : ℕ} (hm : m < 2 ^ n) : binVal (natToF2Vec n m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm
    simp [binVal_def]
  | succ n ih =>
    rw [binVal_succ]
    have htail : (fun i : Fin n ↦ natToF2Vec (n + 1) m i.succ) = natToF2Vec n (m / 2) := by
      funext i
      simp [natToF2Vec_apply, Nat.testBit_succ]
    have hm_half : m / 2 < 2 ^ n := by
      rw [pow_succ'] at hm
      omega
    rw [htail, ih hm_half, natToF2Vec_apply, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · have h0 : (if decide (m % 2 = 1) = true then (1 : ZMod 2) else 0) = 0 := by
        rw [hmod]
        decide
      rw [h0, val_zmod2_zero]
      omega
    · have h1 : (if decide (m % 2 = 1) = true then (1 : ZMod 2) else 0) = 1 := by
        rw [hmod]
        decide
      rw [h1, val_zmod2_one]
      omega

/-- The lexicographic construction $\mathcal{L}_m \subseteq \mathbb{F}_2^n$ of $m$ points:
all vectors in $\mathbb{F}_2^n$ whose binary integer value is strictly less than $m$. -/
def lexico (n m : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun x ↦ binVal x < m)

/-- Definitional unfolding of `lexico`. -/
theorem lexico_def (n m : ℕ) :
    lexico n m = Finset.univ.filter (fun x ↦ binVal x < m) := by rfl

/-- Membership in `lexico n m` holds iff `binVal x < m`. -/
@[simp]
theorem mem_lexico_iff {n m : ℕ} {x : Fin n → ZMod 2} :
    x ∈ lexico n m ↔ binVal x < m := by
  rw [lexico_def, Finset.mem_filter]
  simp

/-- For $0 \le m \le 2^n$, the lexicographic construction $\mathcal{L}_m \subseteq \mathbb{F}_2^n$
has cardinality $m$. -/
theorem card_lexico {n m : ℕ} (hm : m ≤ 2 ^ n) : (lexico n m).card = m := by
  calc (lexico n m).card
      = (Finset.range m).card := by
        refine Finset.card_bij (fun x _ ↦ binVal x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
          (fun k hk ↦ ?_)
        · exact Finset.mem_range.mpr (mem_lexico_iff.mp hx)
        · rw [← natToF2Vec_binVal x₁, ← natToF2Vec_binVal x₂, h]
        · have hk_lt : k < 2 ^ n := (Finset.mem_range.mp hk).trans_le hm
          exact ⟨natToF2Vec n k, mem_lexico_iff.mpr ((binVal_natToF2Vec hk_lt).trans_lt
            (Finset.mem_range.mp hk)), binVal_natToF2Vec hk_lt⟩
    _ = m := Finset.card_range m

/-- The lexicographic construction of $0$ points is empty. -/
@[simp]
theorem lexico_zero (n : ℕ) : lexico n 0 = ∅ := by
  ext x
  simp

/-- The lexicographic construction of $2^n$ points is all of $\mathbb{F}_2^n$. -/
theorem lexico_two_pow (n : ℕ) : lexico n (2 ^ n) = Finset.univ := by
  ext x
  simp [binVal_lt_two_pow x]

/-- Monotonicity of $\mathcal{L}_m$ in $m$. -/
theorem lexico_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : lexico n m₁ ⊆ lexico n m₂ := by
  intro x hx
  exact mem_lexico_iff.mpr ((mem_lexico_iff.mp hx).trans_le h)

/-! ### Dyadic Flats and Disjoint Decomposition of $\mathcal{L}_m$ -/

/-- The $d$-dimensional coordinate subspace $\{v \in \mathbb{F}_2^n : v_i = 0 \text{ for all }
i \ge d\}$. -/
def dyadicSubspace (n d : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v : Fin n → ZMod 2 | ∀ i : Fin n, d ≤ i.1 → v i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {u v} hu hv i hi ↦ by simp [hu i hi, hv i hi]
  smul_mem' := fun c {u} hu i hi ↦ by simp [hu i hi]

/-- Membership characterization for `dyadicSubspace n d`. -/
@[simp]
theorem mem_dyadicSubspace_iff {n d : ℕ} {v : Fin n → ZMod 2} :
    v ∈ dyadicSubspace n d ↔ ∀ i : Fin n, d ≤ i.1 → v i = 0 := by rfl

private def dyadicSubspaceEquiv (n d : ℕ) (hd : d ≤ n) :
    dyadicSubspace n d ≃ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun v j := v.1 ⟨j.1, lt_of_lt_of_le j.2 hd⟩
  invFun w := ⟨fun i : Fin n ↦ if h : i.1 < d then w ⟨i.1, h⟩ else 0,
    fun i hi ↦ by
      dsimp only
      split_ifs with h
      · omega
      · rfl⟩
  left_inv v := by
    ext i
    by_cases h : i.1 < d
    · simp [h]
    · simp [h, v.2 i (not_lt.mp h)]
  right_inv w := by
    ext j
    simp [j.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For $d \le n$, `dyadicSubspace n d` has dimension $d$ over $\mathbb{F}_2$. -/
theorem finrank_dyadicSubspace {n d : ℕ} (hd : d ≤ n) :
    Module.finrank (ZMod 2) (dyadicSubspace n d) = d := by
  rw [(dyadicSubspaceEquiv n d hd).finrank_eq, Module.finrank_fin_fun]

/-- The dyadic $d$-flat in $\mathbb{F}_2^n$ anchored at the binary vector of `a`. -/
def dyadicFlat (n a d : ℕ) : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
  cosetFlat (dyadicSubspace n d) (natToF2Vec n a)

/-- Definitional unfolding of `dyadicFlat`. -/
theorem dyadicFlat_def (n a d : ℕ) :
    dyadicFlat n a d = cosetFlat (dyadicSubspace n d) (natToF2Vec n a) := by rfl

/-- For $d \le n$, `dyadicFlat n a d` is a $d$-flat in $\mathrm{AG}(n, 2)$. -/
theorem isKFlat_dyadicFlat {n a d : ℕ} (hd : d ≤ n) :
    IsKFlat (ZMod 2) d (dyadicFlat n a d) :=
  isKFlat_cosetFlat_iff.mpr (finrank_dyadicSubspace hd)

private theorem testBit_div_two_pow (m d r : ℕ) :
    (m / 2 ^ d).testBit r = m.testBit (d + r) := by
  induction d generalizing m r with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih (m / 2) r, Nat.add_right_comm, Nat.testBit_succ]

private theorem testBit_eq_false_of_lt_two_pow {m n k : ℕ} (hm : m < 2 ^ n) (hk : n ≤ k) :
    m.testBit k = false := by
  by_contra h
  have htrue : m.testBit k = true := by
    cases hb : m.testBit k <;> simp_all
  have hge : 2 ^ k ≤ m := Nat.ge_two_pow_of_testBit htrue
  have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- When $2^d \mid a$ and $a + 2^d \le 2^n$, a vector $x \in \mathbb{F}_2^n$ lies in
`dyadicFlat n a d` if and only if $a \le \mathrm{binVal}(x) < a + 2^d$. -/
theorem mem_dyadicFlat_iff_binVal {n a d : ℕ} (hdvd : 2 ^ d ∣ a) (had : a + 2 ^ d ≤ 2 ^ n)
    {x : Fin n → ZMod 2} :
    x ∈ dyadicFlat n a d ↔ a ≤ binVal x ∧ binVal x < a + 2 ^ d := by
  have ha_lt : a < 2 ^ n := by have := Nat.two_pow_pos d; omega
  have hx_lt : binVal x < 2 ^ n := binVal_lt_two_pow x
  rw [dyadicFlat_def, mem_cosetFlat_iff, mem_dyadicSubspace_iff]
  have hcoord : (∀ i : Fin n, d ≤ i.1 → (x - natToF2Vec n a) i = 0) ↔
      ∀ k : ℕ, d ≤ k → (binVal x).testBit k = a.testBit k := by
    constructor
    · intro h k hk
      by_cases hkn : k < n
      · have hsub := h ⟨k, hkn⟩ hk
        simp only [Pi.sub_apply, sub_eq_zero, natToF2Vec_apply] at hsub
        change (binVal x).testBit (⟨k, hkn⟩ : Fin n).1 = a.testBit k
        rw [testBit_binVal, hsub]
        cases a.testBit k <;> decide
      · rw [testBit_eq_false_of_lt_two_pow hx_lt (not_lt.mp hkn),
          testBit_eq_false_of_lt_two_pow ha_lt (not_lt.mp hkn)]
    · intro h i hi
      simp only [Pi.sub_apply, sub_eq_zero, natToF2Vec_apply]
      have hbit := h i.1 hi
      rw [testBit_binVal] at hbit
      rcases zmod2_cases (x i) with hxi | hxi <;> rw [hxi] at hbit ⊢
      · have haf : a.testBit i.1 = false := by simpa using hbit.symm
        simp [haf]
      · have hat : a.testBit i.1 = true := by simpa using hbit.symm
        simp [hat]
  rw [hcoord]
  have hdiv_iff : (∀ k : ℕ, d ≤ k → (binVal x).testBit k = a.testBit k) ↔
      binVal x / 2 ^ d = a / 2 ^ d := by
    constructor
    · intro h
      refine Nat.eq_of_testBit_eq fun r ↦ ?_
      rw [testBit_div_two_pow, testBit_div_two_pow]
      exact h (d + r) (Nat.le_add_right d r)
    · intro h k hk
      obtain ⟨r, rfl⟩ : ∃ r, k = d + r := ⟨k - d, by omega⟩
      rw [← testBit_div_two_pow, ← testBit_div_two_pow, h]
  rw [hdiv_iff]
  obtain ⟨q, rfl⟩ := hdvd
  have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have haq : 2 ^ d * q / 2 ^ d = q := Nat.mul_div_right q h2d_pos
  rw [haq]
  have hmod := Nat.div_add_mod (binVal x) (2 ^ d)
  have hmod_lt := Nat.mod_lt (binVal x) h2d_pos
  constructor
  · intro hq
    rw [hq] at hmod
    omega
  · intro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : binVal x / 2 ^ d + 1 ≤ q := hlt
      have : 2 ^ d * (binVal x / 2 ^ d + 1) ≤ 2 ^ d * q := Nat.mul_le_mul_left (2 ^ d) hle
      rw [Nat.mul_add, mul_one] at this
      omega
    · have hge : q + 1 ≤ binVal x / 2 ^ d := hgt
      have : 2 ^ d * (q + 1) ≤ 2 ^ d * (binVal x / 2 ^ d) := Nat.mul_le_mul_left (2 ^ d) hge
      rw [Nat.mul_add, mul_one] at this
      omega

/-- Appending a dyadic block $[a, a + 2^d)$ ($2^d \mid a$, $a + 2^d \le 2^n$) to $\mathcal{L}_a$
adds the disjoint point set of the $d$-flat `dyadicFlat n a d`. -/
theorem lexico_add_two_pow_eq_union {n a d : ℕ} (hdvd : 2 ^ d ∣ a) (had : a + 2 ^ d ≤ 2 ^ n) :
    lexico n (a + 2 ^ d) = lexico n a ∪ flatInter Finset.univ (dyadicFlat n a d) ∧
      Disjoint (lexico n a) (flatInter Finset.univ (dyadicFlat n a d)) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_lexico_iff, Finset.mem_union, mem_flatInter, Finset.mem_univ, true_and,
      mem_dyadicFlat_iff_binVal hdvd had]
    omega
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_lexico_iff] at hx₁
    rw [mem_flatInter, mem_dyadicFlat_iff_binVal hdvd had] at hx₂
    omega

/-- Sum of the binary powers of `m` strictly above bit position `d`. -/
def higherBits (m d : ℕ) : ℕ :=
  ∑ k ∈ (Finset.equivBitIndices m).filter (d < ·), 2 ^ k

/-- Definitional unfolding of `higherBits`. -/
theorem higherBits_def (m d : ℕ) :
    higherBits m d = ∑ k ∈ (Finset.equivBitIndices m).filter (d < ·), 2 ^ k := by rfl

private theorem higherBits_le (m d : ℕ) : higherBits m d ≤ m := by
  rw [higherBits_def]
  calc ∑ k ∈ (Finset.equivBitIndices m).filter (d < ·), 2 ^ k
      ≤ ∑ k ∈ Finset.equivBitIndices m, 2 ^ k :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Finset.equivBitIndices.symm (Finset.equivBitIndices m) := rfl
    _ = m := Finset.equivBitIndices.symm_apply_apply m

private theorem two_pow_succ_dvd_higherBits (m d : ℕ) : 2 ^ (d + 1) ∣ higherBits m d := by
  rw [higherBits_def]
  refine Finset.dvd_sum fun k hk ↦ ?_
  have hdk : d + 1 ≤ k := (Finset.mem_filter.mp hk).2
  exact Nat.pow_dvd_pow 2 hdk

private theorem higherBits_add_two_pow_le {m d : ℕ} (hd : d ∈ Finset.equivBitIndices m) :
    higherBits m d + 2 ^ d ≤ m := by
  rw [higherBits_def]
  have hsub : insert d ((Finset.equivBitIndices m).filter (d < ·)) ⊆ Finset.equivBitIndices m := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hd
    · exact (Finset.mem_filter.mp hk').1
  have hnot : d ∉ (Finset.equivBitIndices m).filter (d < ·) := by simp
  calc ∑ k ∈ (Finset.equivBitIndices m).filter (d < ·), 2 ^ k + 2 ^ d
      = ∑ k ∈ insert d ((Finset.equivBitIndices m).filter (d < ·)), 2 ^ k := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ k ∈ Finset.equivBitIndices m, 2 ^ k := Finset.sum_le_sum_of_subset hsub
    _ = Finset.equivBitIndices.symm (Finset.equivBitIndices m) := rfl
    _ = m := Finset.equivBitIndices.symm_apply_apply m

/-- Disjoint decomposition of $\mathcal{L}_m$ ($m \le 2^n$) into $s_2(m)$ dyadic flats indexed
by the binary support `Finset.equivBitIndices m`. -/
theorem lexico_eq_biUnion_dyadicFlat {n m : ℕ} (hm : m ≤ 2 ^ n) :
    lexico n m =
      (Finset.equivBitIndices m).biUnion
        (fun d ↦ flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hne : (Finset.equivBitIndices m).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hm0 : m = 0 := by
          simpa [hemp] using (Finset.equivBitIndices.symm_apply_apply m).symm
        omega
      let d₀ := (Finset.equivBitIndices m).min' hne
      have hd₀ : d₀ ∈ Finset.equivBitIndices m := Finset.min'_mem _ hne
      let S' := (Finset.equivBitIndices m).erase d₀
      obtain ⟨a, ha_def⟩ : ∃ a, a = Finset.equivBitIndices.symm S' := ⟨_, rfl⟩
      have ha_sum : a = ∑ k ∈ S', 2 ^ k := by
        rw [ha_def, Finset.equivBitIndices_symm_apply]
      have ha_bits : Finset.equivBitIndices a = S' := by
        rw [ha_def, Finset.equivBitIndices.apply_symm_apply]
      have hd₀_not : d₀ ∉ S' := Finset.notMem_erase d₀ _
      have hins : insert d₀ S' = Finset.equivBitIndices m := Finset.insert_erase hd₀
      have hm_eq : m = a + 2 ^ d₀ := by
        have hsymm : Finset.equivBitIndices.symm (insert d₀ S') =
            Finset.equivBitIndices.symm (Finset.equivBitIndices m) := congrArg _ hins
        rw [Finset.equivBitIndices.symm_apply_apply, Finset.equivBitIndices_symm_apply,
          Finset.sum_insert hd₀_not, ← ha_sum] at hsymm
        omega
      have ha_lt : a < m := by have := Nat.two_pow_pos d₀; omega
      have hgt : ∀ k ∈ S', d₀ < k := by
        intro k hk
        have hk_mem : k ∈ Finset.equivBitIndices m := Finset.mem_of_mem_erase hk
        have hk_ne : k ≠ d₀ := Finset.ne_of_mem_erase hk
        have hle : d₀ ≤ k := Finset.min'_le _ k hk_mem
        omega
      have hdvd : 2 ^ d₀ ∣ a := by
        rw [ha_sum]
        exact Finset.dvd_sum fun k hk ↦ Nat.pow_dvd_pow 2 (hgt k hk).le
      have hhigh_d₀ : higherBits m d₀ = a := by
        rw [higherBits_def, ← hins]
        have hfilt : (insert d₀ S').filter (d₀ < ·) = S' := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hk, hlt⟩ ↦ hk.resolve_left (by omega), fun hk ↦ ⟨.inr hk, hgt k hk⟩⟩
        rw [hfilt, ← ha_sum]
      have hhigh_other : ∀ k ∈ S', higherBits m k = higherBits a k := by
        intro k hk
        rw [higherBits_def, higherBits_def, ha_bits, ← hins]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        have hk_gt := hgt k hk
        exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left (by omega), hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨.inr hj, hlt⟩⟩
      have hunion := (lexico_add_two_pow_eq_union hdvd (hm_eq ▸ hm)).1
      rw [← hm_eq] at hunion
      rw [hunion, ih a ha_lt (ha_lt.le.trans hm), ha_bits, ← hins, Finset.biUnion_insert,
        hhigh_d₀, Finset.union_comm]
      congr 1
      refine Finset.biUnion_congr rfl fun k hk ↦ ?_
      rw [hhigh_other k hk]

/-- The dyadic flats in the decomposition of $\mathcal{L}_m$ ($m \le 2^n$) are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicFlat_lexico {n m : ℕ} (hm : m ≤ 2 ^ n) :
    ((Finset.equivBitIndices m : Set ℕ)).PairwiseDisjoint
      (fun d ↦ flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Finset.mem_coe] at hd₁ hd₂
  have hdvd₁ : 2 ^ d₁ ∣ higherBits m d₁ :=
    (Nat.pow_dvd_pow 2 (Nat.le_succ d₁)).trans (two_pow_succ_dvd_higherBits m d₁)
  have hdvd₂ : 2 ^ d₂ ∣ higherBits m d₂ :=
    (Nat.pow_dvd_pow 2 (Nat.le_succ d₂)).trans (two_pow_succ_dvd_higherBits m d₂)
  have had₁ : higherBits m d₁ + 2 ^ d₁ ≤ 2 ^ n :=
    (higherBits_add_two_pow_le hd₁).trans hm
  have had₂ : higherBits m d₂ + 2 ^ d₂ ≤ 2 ^ n :=
    (higherBits_add_two_pow_le hd₂).trans hm
  have hbetween : ∀ {a b : ℕ}, b ∈ Finset.equivBitIndices m → a < b →
      higherBits m b + 2 ^ b ≤ higherBits m a := by
    intro a b hb hlt
    have hsub : insert b ((Finset.equivBitIndices m).filter (b < ·)) ⊆
        (Finset.equivBitIndices m).filter (a < ·) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨hb, hlt⟩
      · have hk_mem := Finset.mem_filter.mp hk'
        exact Finset.mem_filter.mpr ⟨hk_mem.1, hlt.trans hk_mem.2⟩
    have hnot : b ∉ (Finset.equivBitIndices m).filter (b < ·) := by simp
    rw [higherBits_def, higherBits_def]
    calc ∑ k ∈ (Finset.equivBitIndices m).filter (b < ·), 2 ^ k + 2 ^ b
        = ∑ k ∈ insert b ((Finset.equivBitIndices m).filter (b < ·)), 2 ^ k := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ k ∈ (Finset.equivBitIndices m).filter (a < ·), 2 ^ k :=
          Finset.sum_le_sum_of_subset hsub
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_flatInter, mem_dyadicFlat_iff_binVal hdvd₁ had₁] at hx₁
  rw [mem_flatInter, mem_dyadicFlat_iff_binVal hdvd₂ had₂] at hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hbetween hd₂ hlt; omega
  · have := hbetween hd₁ hgt; omega

/-! ### Flat Intersections, Proposition `binalak`, and Theorem `binalak_intro` -/

private theorem card_flatInter_flat_eq_zero_or_two_pow {n k : ℕ}
    {F H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hH : IsKFlat (ZMod 2) k H) :
    (flatInter (flatInter Finset.univ F) H).card = 0 ∨
      ∃ r ≤ k, (flatInter (flatInter Finset.univ F) H).card = 2 ^ r := by
  have heq : flatInter (flatInter Finset.univ F) H = flatInter Finset.univ (H ⊓ F) := by
    ext x
    simp only [mem_flatInter, Finset.mem_univ, true_and, AffineSubspace.mem_inf_iff]
    tauto
  rw [heq]
  by_cases hbot : H ⊓ F = ⊥
  · left
    have hemp : flatInter (Finset.univ : Finset (Fin n → ZMod 2)) (H ⊓ F) = ∅ := by
      ext x
      simp only [mem_flatInter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      exact (AffineSubspace.nonempty_iff_ne_bot (H ⊓ F)).mp ⟨x, hx⟩ hbot
    rw [hemp, Finset.card_empty]
  · right
    have hle : (H ⊓ F).direction ≤ H.direction :=
      (AffineSubspace.direction_inf H F).trans inf_le_left
    let r := Module.finrank (ZMod 2) (H ⊓ F).direction
    have hrk : r ≤ k := by
      have hmono : r ≤ Module.finrank (ZMod 2) H.direction := Submodule.finrank_mono hle
      rwa [hH.finrank_direction] at hmono
    refine ⟨r, hrk, ?_⟩
    simpa [ZMod.card] using
      card_flatInter_univ_of_isKFlat (F := ZMod 2) (isKFlat_iff.mpr ⟨hbot, rfl⟩)

/-- Every $k$-flat meets $\mathcal{L}_m$ ($m \le 2^n$) in a set whose cardinality has binary
Hamming weight at most $s_2(m)$. -/
theorem flatProfile_lexico_popcount_le {n m k : ℕ} (hm : m ≤ 2 ^ n) {z : ℕ}
    (hz : z ∈ flatProfile k (lexico n m)) :
    z.popcount ≤ m.popcount := by
  obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp hz
  have hpart := lexico_eq_biUnion_dyadicFlat hm
  have hdisj := pairwiseDisjoint_dyadicFlat_lexico hm
  have hinter_eq : flatInter (lexico n m) H =
      (Finset.equivBitIndices m).biUnion
        (fun d ↦ flatInter (flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) H) := by
    ext x
    simp only [hpart, mem_flatInter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  have hdisj_H : ((Finset.equivBitIndices m : Set ℕ)).PairwiseDisjoint
      (fun d ↦ flatInter (flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) H) :=
    hdisj.mono fun d ↦
      flatInter_subset (flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) H
  rw [hinter_eq, Finset.card_biUnion hdisj_H]
  calc (∑ d ∈ Finset.equivBitIndices m,
          (flatInter (flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) H).card).popcount
      ≤ ∑ d ∈ Finset.equivBitIndices m,
          ((flatInter (flatInter Finset.univ (dyadicFlat n (higherBits m d) d)) H).card).popcount :=
        popcount_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.equivBitIndices m, 1 := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rcases card_flatInter_flat_eq_zero_or_two_pow hH with h0 | ⟨r, _, hr⟩
        · rw [h0, Nat.popcount_zero]
          exact Nat.zero_le 1
        · rw [hr, Nat.popcount_two_pow]
    _ = m.popcount := by simp [Nat.popcount_def]

/-- Proposition `binalak` (Part 1): if $s_2(t) > s_2(m)$ (with $m \le 2^n$), then
$[n, m] \not\to [k, t]$, witnessed by $\mathcal{L}_m$. -/
theorem binalak_not_isForcing {n m k t : ℕ} (hm : m ≤ 2 ^ n)
    (ht : m.popcount < t.popcount) :
    ¬ IsForcing (ZMod 2) n m k t := by
  rw [← card_lexico hm]
  refine not_isForcing_of_notMem_flatProfile fun hmem ↦ ?_
  have hle := flatProfile_lexico_popcount_le hm hmem
  omega

private theorem card_range_two_pow_filter_popcount (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun z ↦ z.popcount = j)).card = k.choose j := by
  calc ((Finset.range (2 ^ k)).filter (fun z ↦ z.popcount = j)).card
      = ((Finset.range k).powersetCard j).card := by
        refine Finset.card_bij (fun z _ ↦ Finset.equivBitIndices z) (fun z hz ↦ ?_)
          (fun z₁ _ z₂ _ h ↦ Finset.equivBitIndices.injective h) (fun S hS ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_range] at hz
          rw [Finset.mem_powersetCard]
          refine ⟨fun i hi ↦ ?_, by simpa [Nat.popcount_def] using hz.2⟩
          rw [Finset.mem_range]
          have hge : 2 ^ i ≤ z :=
            Nat.two_pow_le_of_mem_bitIndices (by simpa [Finset.equivBitIndices_apply] using hi)
          by_contra hge_k
          have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (not_lt.mp hge_k)
          omega
        · rw [Finset.mem_powersetCard] at hS
          refine ⟨Finset.equivBitIndices.symm S, ?_, Finset.equivBitIndices.apply_symm_apply S⟩
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · have hsum_le : ∑ i ∈ S, 2 ^ i ≤ ∑ i ∈ Finset.range k, 2 ^ i :=
              Finset.sum_le_sum_of_subset hS.1
            have hrange_sum : ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
              have h := Finset.equivBitIndices_two_pow_sub_one k
              have hsymm := congrArg Finset.equivBitIndices.symm h
              rw [Finset.equivBitIndices.symm_apply_apply,
                Finset.equivBitIndices_symm_apply] at hsymm
              exact hsymm.symm
            have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [Finset.equivBitIndices_symm_apply]
            omega
          · rw [Nat.popcount_def, Finset.equivBitIndices.apply_symm_apply S, hS.2]
    _ = k.choose j := by simp

/-- Proposition `binalak` (Part 2): for $m \le 2^n$, the $k$-dimensional flat profile
$\mathrm{pf}_k(\mathcal{L}_m)$ contains at most $1 + \sum_{j = 0}^{s_2(m)} \binom{k}{j}$
values. -/
theorem binalak_profile_card_le {n m k : ℕ} (hm : m ≤ 2 ^ n) :
    (flatProfile k (lexico n m)).card ≤ 1 + ∑ j ∈ Finset.Icc 0 m.popcount, k.choose j := by
  have hsub : flatProfile k (lexico n m) ⊆
      insert (2 ^ k) ((Finset.Icc 0 m.popcount).biUnion
        (fun j ↦ (Finset.range (2 ^ k)).filter (fun z ↦ z.popcount = j))) := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_biUnion]
    by_cases hzk : z = 2 ^ k
    · exact .inl hzk
    · right
      have hle_pow : z ≤ 2 ^ k := flatProfile_le_pow hz
      have hlt_pow : z < 2 ^ k := lt_of_le_of_ne hle_pow hzk
      have hpop : z.popcount ≤ m.popcount := flatProfile_lexico_popcount_le hm hz
      exact ⟨z.popcount, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hpop⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_pow, rfl⟩⟩
  calc (flatProfile k (lexico n m)).card
      ≤ (insert (2 ^ k) ((Finset.Icc 0 m.popcount).biUnion
          (fun j ↦ (Finset.range (2 ^ k)).filter (fun z ↦ z.popcount = j)))).card :=
        Finset.card_le_card hsub
    _ ≤ 1 + ((Finset.Icc 0 m.popcount).biUnion
          (fun j ↦ (Finset.range (2 ^ k)).filter (fun z ↦ z.popcount = j))).card :=
        (Finset.card_insert_le _ _).trans_eq (Nat.add_comm _ 1)
    _ ≤ 1 + ∑ j ∈ Finset.Icc 0 m.popcount,
          ((Finset.range (2 ^ k)).filter (fun z ↦ z.popcount = j)).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1
    _ = 1 + ∑ j ∈ Finset.Icc 0 m.popcount, k.choose j := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ card_range_two_pow_filter_popcount k j

private theorem zero_notMem_forcingSpectrum {n k t : ℕ} (ht0 : 0 < t) :
    0 ∉ forcingSpectrum (ZMod 2) n k t := by
  rw [mem_forcingSpectrum_iff]
  rintro ⟨_, hF⟩
  obtain ⟨H, _, hcard⟩ := isForcing_iff.mp hF ∅ rfl
  simp at hcard
  omega

private theorem two_pow_notMem_forcingSpectrum {n k t : ℕ} (htk : t < 2 ^ k) :
    2 ^ n ∉ forcingSpectrum (ZMod 2) n k t := by
  rw [mem_forcingSpectrum_iff]
  rintro ⟨_, hF⟩
  have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
  obtain ⟨H, hH, hcard⟩ := isForcing_iff.mp hF Finset.univ huniv
  have h2k : (flatInter Finset.univ H).card = 2 ^ k := by
    simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hH
  omega

/-- Theorem 1.5 (`binalak_intro`, `main.tex:177–179`): for $0 < t < 2^k$, no $m \le 2^n$ with
$s_2(m) < s_2(t)$ lies in $\mathrm{Sp}(n; k, t)$, and at least
$1 + \sum_{i = 0}^{s_2(t) - 1} \binom{n}{i}$ values in $[0, 2^n]$ are missing from
$\mathrm{Sp}(n; k, t)$. -/
theorem binalak_intro {n k t : ℕ} (ht0 : 0 < t) (htk : t < 2 ^ k) :
    (∀ m : ℕ, m ≤ 2 ^ n → m.popcount < t.popcount →
      m ∉ forcingSpectrum (ZMod 2) n k t) ∧
    1 + ∑ i ∈ Finset.range t.popcount, n.choose i ≤
      (Finset.Icc 0 (2 ^ n) \ forcingSpectrum (ZMod 2) n k t).card := by
  have hexcl : ∀ m : ℕ, m ≤ 2 ^ n → m.popcount < t.popcount →
      m ∉ forcingSpectrum (ZMod 2) n k t := by
    intro m hm hpop hmem
    exact binalak_not_isForcing hm hpop (mem_forcingSpectrum_iff.mp hmem).2
  refine ⟨hexcl, ?_⟩
  let M : Finset ℕ :=
    insert (2 ^ n) ((Finset.range (2 ^ n)).filter (fun m ↦ m.popcount < t.popcount))
  have hsub : M ⊆ Finset.Icc 0 (2 ^ n) \ forcingSpectrum (ZMod 2) n k t := by
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact ⟨⟨Nat.zero_le _, le_rfl⟩, two_pow_notMem_forcingSpectrum htk⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hm'
      refine ⟨⟨Nat.zero_le _, hm'.1.le⟩, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | _
      · exact zero_notMem_forcingSpectrum ht0
      · exact hexcl m hm'.1.le hm'.2
  have hnot : 2 ^ n ∉ (Finset.range (2 ^ n)).filter (fun m ↦ m.popcount < t.popcount) := by
    simp
  have hpart : (Finset.range (2 ^ n)).filter (fun m ↦ m.popcount < t.popcount) =
      (Finset.range t.popcount).biUnion
        (fun i ↦ (Finset.range (2 ^ n)).filter (fun m ↦ m.popcount = i)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    exact ⟨fun ⟨hm, hp⟩ ↦ ⟨m.popcount, hp, hm, rfl⟩, fun ⟨i, hi, hm, hp⟩ ↦ ⟨hm, hp ▸ hi⟩⟩
  have hdisj : ((Finset.range t.popcount : Set ℕ)).PairwiseDisjoint
      (fun i ↦ (Finset.range (2 ^ n)).filter (fun m ↦ m.popcount = i)) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hij (h₁.2.symm.trans h₂.2)
  have hMcard : M.card = 1 + ∑ i ∈ Finset.range t.popcount, n.choose i := by
    rw [Finset.card_insert_of_notMem hnot, hpart, Finset.card_biUnion hdisj, Nat.add_comm 1]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ card_range_two_pow_filter_popcount n i
  exact hMcard ▸ Finset.card_le_card hsub

/-! ### CSD Weight Non-forcing (`bin_nonadjacent_alak`) and Repaired `th_signed` -/

/-- Every $k$-flat meets $\mathcal{L}_m$ ($m \le 2^n$) in a set whose cardinality has CSD weight
at most $s_2^*(m)$. -/
theorem flatProfile_lexico_csdWeight_le {n m k : ℕ} (hm : m ≤ 2 ^ n) {z : ℕ}
    (hz : z ∈ flatProfile k (lexico n m)) :
    csdWeight (z : ℤ) ≤ csdWeight (m : ℤ) := by
  obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp hz
  obtain ⟨hlen, heval, _, hpref, hdvd⟩ := csdTermsMSB_spec hm
  let ts := csdTermsMSB m
  have hstep : ∀ r ≤ ts.length,
      csdWeight ((flatInter (lexico n (evalCSDTerms (ts.take r)).toNat) H).card : ℤ) ≤ r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hr_lt : r < ts.length := Nat.lt_of_succ_le hr
      have ih_r := ih hr_lt.le
      have htake : ts.take (r + 1) = ts.take r ++ [ts[r]] := List.take_succ_eq_append_getElem hr_lt
      have hev_succ : evalCSDTerms (ts.take (r + 1)) =
          evalCSDTerms (ts.take r) + evalCSDTerm ts[r] := by
        rw [htake, evalCSDTerms_append, evalCSDTerms_cons, evalCSDTerms_nil, add_zero]
      have hp_r := hpref r hr_lt.le
      have hp_s := hpref (r + 1) hr
      have hd_r := hdvd r hr_lt
      let u : ℕ := (evalCSDTerms (ts.take r)).toNat
      let v : ℕ := (evalCSDTerms (ts.take (r + 1))).toNat
      have hu_cast : (u : ℤ) = evalCSDTerms (ts.take r) := Int.toNat_of_nonneg hp_r.1
      have hv_cast : (v : ℤ) = evalCSDTerms (ts.take (r + 1)) := Int.toNat_of_nonneg hp_s.1
      have hv_le : v ≤ 2 ^ n := by
        have : (v : ℤ) ≤ (2 : ℤ) ^ n := hv_cast ▸ hp_s.2
        exact_mod_cast this
      have hu_le : u ≤ 2 ^ n := by
        have : (u : ℤ) ≤ (2 : ℤ) ^ n := hu_cast ▸ hp_r.2
        exact_mod_cast this
      let d : ℕ := ts[r].2
      have hdvd_nat : 2 ^ d ∣ u := by
        have hd_int : ((2 ^ d : ℕ) : ℤ) ∣ (u : ℤ) := by
          simpa [hu_cast] using hd_r.2
        exact Int.ofNat_dvd.mp hd_int
      have hflat_w : csdWeight ((flatInter (flatInter Finset.univ (dyadicFlat n u d)) H).card : ℤ) ≤
          1 := by
        rcases card_flatInter_flat_eq_zero_or_two_pow hH with h0 | ⟨q, _, hq⟩
        · rw [h0, Nat.cast_zero, csdWeight_zero]
          exact Nat.zero_le 1
        · rw [hq, Nat.cast_pow, Nat.cast_ofNat, csdWeight_two_pow]
      cases hs : ts[r].1
      · have hev_sub : (u : ℤ) = (v : ℤ) + (2 : ℤ) ^ d := by
          rw [hu_cast, hv_cast, hev_succ, evalCSDTerm_apply, hs]
          dsimp [d]
          simp
        have hu_eq : u = v + 2 ^ d := by exact_mod_cast hev_sub
        have hdvd_v : 2 ^ d ∣ v := by
          have : 2 ^ d ∣ v + 2 ^ d := hu_eq ▸ hdvd_nat
          exact (Nat.dvd_add_left (dvd_refl _)).mp this
        have hunion := (lexico_add_two_pow_eq_union hdvd_v (hu_eq ▸ hu_le)).1
        rw [← hu_eq] at hunion
        have hdisj := (lexico_add_two_pow_eq_union hdvd_v (hu_eq ▸ hu_le)).2
        have hcard_u : (flatInter (lexico n u) H).card =
            (flatInter (lexico n v) H).card +
              (flatInter (flatInter Finset.univ (dyadicFlat n v d)) H).card := by
          rw [hunion, card_flatInter_union_of_disjoint hdisj H]
        have hcard_v_int : ((flatInter (lexico n v) H).card : ℤ) =
            ((flatInter (lexico n u) H).card : ℤ) -
              ((flatInter (flatInter Finset.univ (dyadicFlat n v d)) H).card : ℤ) := by
          have hcast : ((flatInter (lexico n u) H).card : ℤ) =
              ((flatInter (lexico n v) H).card : ℤ) +
                ((flatInter (flatInter Finset.univ (dyadicFlat n v d)) H).card : ℤ) := by
            exact_mod_cast hcard_u
          linarith
        have hflat_wv :
            csdWeight ((flatInter (flatInter Finset.univ (dyadicFlat n v d)) H).card : ℤ) ≤ 1 := by
          rcases card_flatInter_flat_eq_zero_or_two_pow hH with h0 | ⟨q, _, hq⟩
          · rw [h0, Nat.cast_zero, csdWeight_zero]
            exact Nat.zero_le 1
          · rw [hq, Nat.cast_pow, Nat.cast_ofNat, csdWeight_two_pow]
        calc csdWeight ((flatInter (lexico n v) H).card : ℤ)
            ≤ csdWeight ((flatInter (lexico n u) H).card : ℤ) +
                csdWeight ((flatInter (flatInter Finset.univ (dyadicFlat n v d)) H).card : ℤ) := by
              rw [hcard_v_int]
              exact csdWeight_sub_le _ _
          _ ≤ r + 1 := Nat.add_le_add ih_r hflat_wv
      · have hev_add : (v : ℤ) = (u : ℤ) + (2 : ℤ) ^ d := by
          rw [hu_cast, hv_cast, hev_succ, evalCSDTerm_apply, hs]
          dsimp [d]
          simp
        have hv_eq : v = u + 2 ^ d := by exact_mod_cast hev_add
        have hunion := (lexico_add_two_pow_eq_union hdvd_nat (hv_eq ▸ hv_le)).1
        have hdisj := (lexico_add_two_pow_eq_union hdvd_nat (hv_eq ▸ hv_le)).2
        have hcard_v : (flatInter (lexico n v) H).card =
            (flatInter (lexico n u) H).card +
              (flatInter (flatInter Finset.univ (dyadicFlat n u d)) H).card := by
          rw [hv_eq, hunion, card_flatInter_union_of_disjoint hdisj H]
        calc csdWeight ((flatInter (lexico n v) H).card : ℤ)
            = csdWeight (((flatInter (lexico n u) H).card : ℤ) +
                ((flatInter (flatInter Finset.univ (dyadicFlat n u d)) H).card : ℤ)) := by
              rw [hcard_v, Nat.cast_add]
          _ ≤ csdWeight ((flatInter (lexico n u) H).card : ℤ) +
                csdWeight ((flatInter (flatInter Finset.univ (dyadicFlat n u d)) H).card : ℤ) :=
              csdWeight_add_le _ _
          _ ≤ r + 1 := Nat.add_le_add ih_r hflat_w
  have hfinal := hstep ts.length le_rfl
  rw [List.take_length] at hfinal
  have htoNat : (evalCSDTerms ts).toNat = m := by
    have : evalCSDTerms ts = (m : ℤ) := heval
    rw [this, Int.toNat_natCast]
  rwa [htoNat, hlen] at hfinal

/-- Proposition `bin_nonadjacent_alak`: if $s_2^*(t) > s_2^*(m)$ (with $m \le 2^n$), then
$[n, m] \not\to [k, t]$, witnessed by $\mathcal{L}_m$. -/
theorem bin_nonadjacent_alak {n m k t : ℕ} (hm : m ≤ 2 ^ n)
    (ht : csdWeight (m : ℤ) < csdWeight (t : ℤ)) :
    ¬ IsForcing (ZMod 2) n m k t := by
  rw [← card_lexico hm]
  refine not_isForcing_of_notMem_flatProfile fun hmem ↦ ?_
  have hle := flatProfile_lexico_csdWeight_le hm hmem
  omega

/-- Repaired Proposition 3.10 (`th_signed`, `main.tex:468–474`): for $t > 0$, no $m \in (0, 2^n]$
with $s_2^*(m) < s_2^*(t)$ belongs to $\mathrm{Sp}(n; k, t)$; and provided $s_2^*(t) \ge 2$,
at least $n + 2 + \frac{1}{2} \sum_{i = 2}^{s_2^*(t) - 1} \left[\binom{n + 1 - i}{i} 2^i +
\binom{n + 1 - i}{i - 1} 2^{i - 1}\right]$ values in $[0, 2^n]$ are missing from
$\mathrm{Sp}(n; k, t)$. -/
theorem th_signed {n k t : ℕ} (ht0 : 0 < t) :
    (∀ m : ℕ, 0 < m → m ≤ 2 ^ n → csdWeight (m : ℤ) < csdWeight (t : ℤ) →
      m ∉ forcingSpectrum (ZMod 2) n k t) ∧
    (2 ≤ csdWeight (t : ℤ) →
      (n : ℝ) + 2 + (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (csdWeight (t : ℤ) - 1),
          (((n + 1 - i).choose i : ℝ) * (2 : ℝ) ^ i +
            ((n + 1 - i).choose (i - 1) : ℝ) * (2 : ℝ) ^ (i - 1)) ≤
        ((Finset.Icc 0 (2 ^ n) \ forcingSpectrum (ZMod 2) n k t).card : ℝ)) := by
  have hexcl : ∀ m : ℕ, 0 < m → m ≤ 2 ^ n → csdWeight (m : ℤ) < csdWeight (t : ℤ) →
      m ∉ forcingSpectrum (ZMod 2) n k t := by
    intro m _ hm hlt hmem
    exact bin_nonadjacent_alak hm hlt (mem_forcingSpectrum_iff.mp hmem).2
  refine ⟨hexcl, fun htw ↦ ?_⟩
  let A : Finset ℕ :=
    (Finset.Icc 0 (2 ^ n)).filter (fun m : ℕ ↦ csdWeight (m : ℤ) < csdWeight (t : ℤ))
  have hsub : A ⊆ Finset.Icc 0 (2 ^ n) \ forcingSpectrum (ZMod 2) n k t := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    refine ⟨hm.1, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact zero_notMem_forcingSpectrum ht0
    · exact hexcl m hm_pos hm.1.2 hm.2
  have hcard_le :
      (A.card : ℝ) ≤ ((Finset.Icc 0 (2 ^ n) \ forcingSpectrum (ZMod 2) n k t).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hformula := card_csdWeight_lt_Icc_nat_real (n := n) htw
  change (A.card : ℝ) = _ at hformula
  linarith

/-- Counterexample to the unguarded missing-value lower bound in Proposition `th_signed` when
$s_2^*(t) = 1$: for $(n, k, t) = (3, 2, 2)$, we have $k \le n$, $0 < t < 2^k$, and $s_2^*(2) = 1$,
yet $\mathrm{Sp}(3; 2, 2) = [2, 6]$ omits only $4$ values in $[0, 2^3]$, strictly fewer than the
literal formula $3 + 2 + \frac{1}{2} \sum_{i = 2}^{0} (\cdots) = 5$. -/
theorem th_signed_counterexample :
    2 ≤ 3 ∧ 0 < 2 ∧ 2 < 2 ^ 2 ∧ csdWeight (2 : ℤ) = 1 ∧
      ((Finset.Icc 0 (2 ^ 3) \ forcingSpectrum (ZMod 2) 3 2 2).card : ℝ) <
        (3 : ℝ) + 2 + (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (csdWeight (2 : ℤ) - 1),
          (((3 + 1 - i).choose i : ℝ) * (2 : ℝ) ^ i +
            ((3 + 1 - i).choose (i - 1) : ℝ) * (2 : ℝ) ^ (i - 1)) := by
  have hw2 : csdWeight (2 : ℤ) = 1 := by simpa using csdWeight_two_pow 1
  have hsp : forcingSpectrum (ZMod 2) 3 2 2 = Finset.Icc 2 (2 ^ 3 - 2) :=
    forcingSpectrum_two_two (by decide : 2 ≤ 3)
  have hcard : (Finset.Icc 0 (2 ^ 3) \ forcingSpectrum (ZMod 2) 3 2 2).card = 4 := by
    rw [hsp]
    decide
  refine ⟨by decide, by decide, by decide, hw2, ?_⟩
  rw [hcard, hw2]
  simp
  norm_num

/-! ### Averaging Translates and Combinations with $(k, c)$-Subspace Evasive Sets -/

private theorem exists_translate_sdiff_card_ge {n : ℕ}
    (A B : Finset (Fin n → ZMod 2)) :
    ∃ w : Fin n → ZMod 2,
      A.card * (2 ^ n - B.card) ≤ 2 ^ n * ((A.image (w + ·)) \ B).card := by
  classical
  have hterm : ∀ w : Fin n → ZMod 2,
      ((A.image (w + ·)) \ B).card = (A.filter (fun x ↦ w + x ∉ B)).card := by
    intro w
    refine Finset.card_bij (fun y _ ↦ y - w) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_image] at hy
      obtain ⟨⟨x, hxA, rfl⟩, hnot⟩ := hy
      have heq : (w + x) - w = x := add_sub_cancel_left w x
      rw [heq]
      exact Finset.mem_filter.mpr ⟨hxA, by simpa [heq] using hnot⟩
    · exact sub_left_inj.mp h
    · rw [Finset.mem_filter] at hx
      refine ⟨w + x, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx.1, hx.2⟩,
        add_sub_cancel_left w x⟩
  have hsum : ∑ w : Fin n → ZMod 2, ((A.image (w + ·)) \ B).card =
      A.card * (2 ^ n - B.card) := by
    simp_rw [hterm, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ A,
        (∑ w : Fin n → ZMod 2, if w + x ∉ B then 1 else 0) = 2 ^ n - B.card := by
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ w + x ∉ B)).card =
          (Bᶜ).card := by
        refine Finset.card_bij (fun w _ ↦ w + x) (fun w hw ↦ ?_)
          (fun w₁ _ w₂ _ h ↦ add_right_cancel h) (fun y hy ↦ ?_)
        · exact Finset.mem_compl.mpr (Finset.mem_filter.mp hw).2
        · refine ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y x⟩
          simpa [sub_add_cancel] using Finset.mem_compl.mp hy
      rw [hbij, Finset.card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  by_contra hall
  push Not at hall
  have hlt : ∑ w : Fin n → ZMod 2, 2 ^ n * ((A.image (w + ·)) \ B).card <
      ∑ _w : Fin n → ZMod 2, A.card * (2 ^ n - B.card) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ ↦ hall w
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, smul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

private theorem exists_translate_inter_card_ge {n : ℕ}
    (A B : Finset (Fin n → ZMod 2)) :
    ∃ w : Fin n → ZMod 2,
      A.card * B.card ≤ 2 ^ n * ((A.image (w + ·)) ∩ B).card := by
  classical
  have hterm : ∀ w : Fin n → ZMod 2,
      ((A.image (w + ·)) ∩ B).card = (A.filter (fun x ↦ w + x ∈ B)).card := by
    intro w
    refine Finset.card_bij (fun y _ ↦ y - w) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_inter, Finset.mem_image] at hy
      obtain ⟨⟨x, hxA, rfl⟩, hin⟩ := hy
      have heq : (w + x) - w = x := add_sub_cancel_left w x
      rw [heq]
      exact Finset.mem_filter.mpr ⟨hxA, by simpa [heq] using hin⟩
    · exact sub_left_inj.mp h
    · rw [Finset.mem_filter] at hx
      refine ⟨w + x, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx.1, hx.2⟩,
        add_sub_cancel_left w x⟩
  have hsum : ∑ w : Fin n → ZMod 2, ((A.image (w + ·)) ∩ B).card =
      A.card * B.card := by
    simp_rw [hterm, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ A,
        (∑ w : Fin n → ZMod 2, if w + x ∈ B then 1 else 0) = B.card := by
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun w _ ↦ w + x) (fun w hw ↦ (Finset.mem_filter.mp hw).2)
        (fun w₁ _ w₂ _ h ↦ add_right_cancel h) (fun y hy ↦ ?_)
      exact ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sub_add_cancel] using hy⟩,
        sub_add_cancel y x⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  by_contra hall
  push Not at hall
  have hlt : ∑ w : Fin n → ZMod 2, 2 ^ n * ((A.image (w + ·)) ∩ B).card <
      ∑ _w : Fin n → ZMod 2, A.card * B.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ ↦ hall w
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, smul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

private theorem popcount_le_floor_log_add_one {b c : ℕ} (hc : 1 ≤ c) (hb : b ≤ c) :
    (b.popcount : ℝ) ≤ ((⌊Real.logb 2 (c : ℝ)⌋ : ℤ) : ℝ) + 1 := by
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hlog_nonneg : 0 ≤ Real.logb 2 (c : ℝ) := Real.logb_nonneg (by norm_num) hc_real
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp only [Nat.popcount_zero, Nat.cast_zero]
    have hfl : (0 : ℝ) ≤ ((⌊Real.logb 2 (c : ℝ)⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr hlog_nonneg
    linarith
  · have hpop_le : b.popcount ≤ Nat.log 2 b + 1 := Nat.popcount_le_log_succ b
    have hpow_le : 2 ^ Nat.log 2 b ≤ c := (Nat.pow_log_le_self 2 hb_pos.ne').trans hb
    have hpow_real : (2 : ℝ) ^ (Nat.log 2 b : ℝ) ≤ (c : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_le
    have hlog_ge : ((Nat.log 2 b : ℕ) : ℝ) ≤ Real.logb 2 (c : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr hpow_real
    have hfl_ge : (Nat.log 2 b : ℤ) ≤ ⌊Real.logb 2 (c : ℝ)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hlog_ge)
    have hfl_real : ((Nat.log 2 b : ℕ) : ℝ) ≤ ((⌊Real.logb 2 (c : ℝ)⌋ : ℤ) : ℝ) := by
      exact_mod_cast hfl_ge
    have hpop_real : (b.popcount : ℝ) ≤ ((Nat.log 2 b : ℕ) : ℝ) + 1 := by
      exact_mod_cast hpop_le
    linarith

/-- Theorem `combination_addition`: for fixed $k \ge 1$ and $c \ge 1$, there exists $K > 0$
depending only on $k$ and $c$ such that whenever $m \in [1, 2^n]$ ($k \le n$) and $t \in \mathbb{N}$
satisfy $s_2(t) - s_2(m) > \lfloor \log_2 c \rfloor + 1$ or
$s_2^*(t) - s_2^*(m) > \lceil (\log_2 c + 1) / 2 \rceil$, we have $[n, m'] \not\to [k, t]$ for every
$m' \in [m, m + K \cdot \frac{2^n - m}{2^n} \cdot 2^{n(1 - k / c)}]$. -/
theorem combination_addition {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n t m m' : ℕ}, k ≤ n → 1 ≤ m → m ≤ 2 ^ n →
      (((⌊Real.logb 2 (c : ℝ)⌋ : ℤ) : ℝ) + 1 < (t.popcount : ℝ) - (m.popcount : ℝ) ∨
        ((⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℤ) : ℝ) <
          (csdWeight (t : ℤ) : ℝ) - (csdWeight (m : ℤ) : ℝ)) →
      (m : ℝ) ≤ (m' : ℝ) →
      (m' : ℝ) ≤ (m : ℝ) +
        K * (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) →
      ¬ IsForcing (ZMod 2) n m' k t := by
  obtain ⟨K₀, hK₀, hev⟩ := exists_evasive_F2_pos_const hk hc
  refine ⟨K₀, hK₀, fun {n t m m'} _hk_n _hm1 hm_le hdig hm'_lo hm'_hi ↦ ?_⟩
  obtain ⟨S₀, hS₀_ev, hS₀_card⟩ := hev n
  obtain ⟨w, hw⟩ := exists_translate_sdiff_card_ge S₀ (lexico n m)
  let S₁ : Finset (Fin n → ZMod 2) := (S₀.image (w + ·)) \ lexico n m
  have hS₁_ev : IsSubspaceEvasive (ZMod 2) k c S₁ :=
    (hS₀_ev.translate w).mono Finset.sdiff_subset
  have hS₁_disj : Disjoint (lexico n m) S₁ := disjoint_sdiff_self_right
  have hS₁_card : K₀ * (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) *
      (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤ (S₁.card : ℝ) := by
    rw [card_lexico hm_le] at hw
    have hw_real : (S₀.card : ℝ) * ((2 ^ n - m : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (S₁.card : ℝ) := by
      exact_mod_cast hw
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv : ((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n * (S₀.card : ℝ) ≤ (S₁.card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2n_pos]
      linarith
    have hfrac_nonneg : 0 ≤ ((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
    calc K₀ * (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) *
            (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))
        = (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) *
            (K₀ * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))) := by ring
      _ ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) * (S₀.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS₀_card hfrac_nonneg
      _ ≤ (S₁.card : ℝ) := hdiv
  have hm_le_m' : m ≤ m' := Nat.cast_le.mp hm'_lo
  have hm'_le_add : m' ≤ m + S₁.card := by
    have hreal : (m' : ℝ) ≤ ((m + S₁.card : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      linarith
    exact Nat.cast_le.mp hreal
  let s : ℕ := m' - m
  have hs_le : s ≤ S₁.card := by omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hs_le
  have hS'_ev : IsSubspaceEvasive (ZMod 2) k c S' := hS₁_ev.mono hS'_sub
  have hS'_disj : Disjoint (lexico n m) S' := hS₁_disj.mono_right hS'_sub
  let T : Finset (Fin n → ZMod 2) := lexico n m ∪ S'
  have hT_card : T.card = m' := by
    rw [Finset.card_union_of_disjoint hS'_disj, card_lexico hm_le, hS'_card]
    omega
  rw [← hT_card]
  refine not_isForcing_of_notMem_flatProfile fun ht_mem ↦ ?_
  obtain ⟨a, ha, b, hb, htab⟩ := flatProfile_union_subset_add hS'_disj ht_mem
  have hb_le_c : b ≤ c := by
    obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp hb
    have hevH := (isSubspaceEvasive_iff.mp hS'_ev) H hH
    exact Nat.cast_le.mp hevH
  rcases hdig with hpop_gt | hcsd_gt
  · have ha_pop : a.popcount ≤ m.popcount := flatProfile_lexico_popcount_le hm_le ha
    have hb_pop : (b.popcount : ℝ) ≤ ((⌊Real.logb 2 (c : ℝ)⌋ : ℤ) : ℝ) + 1 :=
      popcount_le_floor_log_add_one hc hb_le_c
    have ht_pop : t.popcount ≤ a.popcount + b.popcount := by
      rw [htab]
      exact Nat.popcount_add_le a b
    have ha_popR : (a.popcount : ℝ) ≤ (m.popcount : ℝ) := by exact_mod_cast ha_pop
    have ht_popR : (t.popcount : ℝ) ≤ (a.popcount : ℝ) + (b.popcount : ℝ) := by
      exact_mod_cast ht_pop
    linarith
  · have ha_csd : csdWeight (a : ℤ) ≤ csdWeight (m : ℤ) :=
      flatProfile_lexico_csdWeight_le hm_le ha
    have hb_csd : (csdWeight (b : ℤ) : ℝ) ≤ ((⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℤ) : ℝ) :=
      csdWeight_le_ceil_half_log_add_one hc hb_le_c
    have ht_csd : csdWeight (t : ℤ) ≤ csdWeight (a : ℤ) + csdWeight (b : ℤ) := by
      rw [htab, Nat.cast_add]
      exact csdWeight_add_le (a : ℤ) (b : ℤ)
    have ha_csdR : (csdWeight (a : ℤ) : ℝ) ≤ (csdWeight (m : ℤ) : ℝ) := by exact_mod_cast ha_csd
    have ht_csdR : (csdWeight (t : ℤ) : ℝ) ≤ (csdWeight (a : ℤ) : ℝ) + (csdWeight (b : ℤ) : ℝ) := by
      exact_mod_cast ht_csd
    linarith

/-- Theorem `combin_diff`: for fixed $k \ge 1$ and $c \ge 1$, there exists $K > 0$ depending only
on $k$ and $c$ such that whenever $m \in [1, 2^n]$ ($k \le n$) and $t \in \mathbb{N}$ satisfy
$s_2^*(t) - s_2^*(m) > \lceil (\log_2 c + 1) / 2 \rceil$, we have $[n, m'] \not\to [k, t]$ for
every $m' \in [m - K \cdot \frac{m}{2^n} \cdot 2^{n(1 - k / c)}, m]$. -/
theorem combin_diff {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n t m m' : ℕ}, k ≤ n → 1 ≤ m → m ≤ 2 ^ n →
      ((⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℤ) : ℝ) <
        (csdWeight (t : ℤ) : ℝ) - (csdWeight (m : ℤ) : ℝ) →
      (m : ℝ) -
        K * ((m : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
        (m' : ℝ) →
      (m' : ℝ) ≤ (m : ℝ) →
      ¬ IsForcing (ZMod 2) n m' k t := by
  obtain ⟨K₀, hK₀, hev⟩ := exists_evasive_F2_pos_const hk hc
  refine ⟨K₀, hK₀, fun {n t m m'} _hk_n _hm1 hm_le hcsd hm'_lo hm'_hi ↦ ?_⟩
  obtain ⟨S₀, hS₀_ev, hS₀_card⟩ := hev n
  obtain ⟨w, hw⟩ := exists_translate_inter_card_ge S₀ (lexico n m)
  let S₁ : Finset (Fin n → ZMod 2) := (S₀.image (w + ·)) ∩ lexico n m
  have hS₁_ev : IsSubspaceEvasive (ZMod 2) k c S₁ :=
    (hS₀_ev.translate w).mono Finset.inter_subset_left
  have hS₁_sub : S₁ ⊆ lexico n m := Finset.inter_subset_right
  have hS₁_card : K₀ * ((m : ℝ) / (2 : ℝ) ^ n) *
      (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤ (S₁.card : ℝ) := by
    rw [card_lexico hm_le] at hw
    have hw_real : (S₀.card : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ n * (S₁.card : ℝ) := by
      exact_mod_cast hw
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv : ((m : ℝ) / (2 : ℝ) ^ n) * (S₀.card : ℝ) ≤ (S₁.card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2n_pos]
      linarith
    have hfrac_nonneg : 0 ≤ (m : ℝ) / (2 : ℝ) ^ n := by positivity
    calc K₀ * ((m : ℝ) / (2 : ℝ) ^ n) *
            (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))
        = ((m : ℝ) / (2 : ℝ) ^ n) *
            (K₀ * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))) := by ring
      _ ≤ ((m : ℝ) / (2 : ℝ) ^ n) * (S₀.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS₀_card hfrac_nonneg
      _ ≤ (S₁.card : ℝ) := hdiv
  have hm'_le_m : m' ≤ m := Nat.cast_le.mp hm'_hi
  have hsub_le : m - m' ≤ S₁.card := by
    have hreal : ((m - m' : ℕ) : ℝ) ≤ (S₁.card : ℝ) := by
      rw [Nat.cast_sub hm'_le_m]
      linarith
    exact Nat.cast_le.mp hreal
  let s : ℕ := m - m'
  obtain ⟨S', hS'_sub1, hS'_card⟩ := Finset.exists_subset_card_eq hsub_le
  have hS'_ev : IsSubspaceEvasive (ZMod 2) k c S' := hS₁_ev.mono hS'_sub1
  have hS'_sub : S' ⊆ lexico n m := hS'_sub1.trans hS₁_sub
  let T : Finset (Fin n → ZMod 2) := lexico n m \ S'
  have hT_card : T.card = m' := by
    rw [Finset.card_sdiff_of_subset hS'_sub, card_lexico hm_le, hS'_card]
    omega
  rw [← hT_card]
  refine not_isForcing_of_notMem_flatProfile fun ht_mem ↦ ?_
  obtain ⟨a, ha, b, hb, hba, htab⟩ := flatProfile_sdiff_subset_sub hS'_sub ht_mem
  have hb_le_c : b ≤ c := by
    obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp hb
    have hevH := (isSubspaceEvasive_iff.mp hS'_ev) H hH
    exact Nat.cast_le.mp hevH
  have ha_csd : csdWeight (a : ℤ) ≤ csdWeight (m : ℤ) :=
    flatProfile_lexico_csdWeight_le hm_le ha
  have hb_csd : (csdWeight (b : ℤ) : ℝ) ≤ ((⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℤ) : ℝ) :=
    csdWeight_le_ceil_half_log_add_one hc hb_le_c
  have ht_csd : csdWeight (t : ℤ) ≤ csdWeight (a : ℤ) + csdWeight (b : ℤ) := by
    have ht_int : (t : ℤ) = (a : ℤ) - (b : ℤ) := by
      rw [htab, Nat.cast_sub hba]
    rw [ht_int]
    exact csdWeight_sub_le (a : ℤ) (b : ℤ)
  have ha_csdR : (csdWeight (a : ℤ) : ℝ) ≤ (csdWeight (m : ℤ) : ℝ) := by exact_mod_cast ha_csd
  have ht_csdR : (csdWeight (t : ℤ) : ℝ) ≤ (csdWeight (a : ℤ) : ℝ) + (csdWeight (b : ℤ) : ℝ) := by
    exact_mod_cast ht_csd
  linarith

/-- Theorem `combination_final`: for fixed $k \ge 1$ and $c \ge 1$, there exists $K > 0$ depending
only on $k$ and $c$ such that whenever $m \in [1, 2^n]$ ($k \le n$) and $t \in \mathbb{N}$ satisfy
$s_2^*(t) - s_2^*(m) > \lceil (\log_2 c + 1) / 2 \rceil$, we have $[n, m'] \not\to [k, t]$
for every $m'$ in $[m - K \cdot \frac{m}{2^n} \cdot 2^{n(1 - k / c)},
m + K \cdot \frac{2^n - m}{2^n} \cdot 2^{n(1 - k / c)}]$. -/
theorem combination_final {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n t m m' : ℕ}, k ≤ n → 1 ≤ m → m ≤ 2 ^ n →
      ((⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℤ) : ℝ) <
        (csdWeight (t : ℤ) : ℝ) - (csdWeight (m : ℤ) : ℝ) →
      (m : ℝ) -
        K * ((m : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
        (m' : ℝ) →
      (m' : ℝ) ≤ (m : ℝ) +
        K * (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) →
      ¬ IsForcing (ZMod 2) n m' k t := by
  obtain ⟨K₁, hK₁, hadd⟩ := combination_addition hk hc
  obtain ⟨K₂, hK₂, hdiff⟩ := combin_diff hk hc
  refine ⟨min K₁ K₂, lt_min hK₁ hK₂, fun {n t m m'} hk_n hm1 hm_le hcsd hm'_lo hm'_hi ↦ ?_⟩
  by_cases hle : m' ≤ m
  · have hm'_leR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    have hK_le : min K₁ K₂ * ((m : ℝ) / (2 : ℝ) ^ n) *
        (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
        K₂ * ((m : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right K₁ K₂) (by positivity)) (by positivity)
    exact hdiff hk_n hm1 hm_le hcsd (by linarith) hm'_leR
  · push Not at hle
    have hm_leR : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hle.le
    have hK_le : min K₁ K₂ * (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
        K₁ * (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) *
          (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left K₁ K₂) (by positivity)) (by positivity)
    exact hadd hk_n hm1 hm_le (Or.inr hcsd) hm_leR (by linarith)

end Papers.arxiv_2305_05632
