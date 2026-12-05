module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02243.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binomid Sequences, Pascal Columns, and Additive Formulations

Formalization of Section 1 of Daniel B. Shapiro's *Divisibility Properties for Integer Sequences*
(`arXiv:2302.02243`, `main.tex:182-548`): Pascal's triangle $\Delta(I)$, basic closure properties
(`bin-basic`), Pascal columns via the v. Zeipel / Gessel--Viennot determinant, level preservation
(`every_level_1`), additive $p$-adic reformulations (`log-bin`), and level-2 counterexamples.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset

/-! ### Pascal's triangle `I = (n)` -/

/-- The identity sequence $I(n) = n$ is never zero on positive indices $n \ge 1$. -/
theorem isNeverZero_id : IsNeverZero (fun n ↦ (n : ℤ)) :=
  isNeverZero_iff.mpr fun _ hn ↦ by omega

/-- The $I$-factorial of $I(n) = n$ is the ordinary factorial $n!$. -/
theorem binomidFactorial_id (n : ℕ) :
    binomidFactorial (fun i ↦ (i : ℤ)) n = (Nat.factorial n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [binomidFactorial_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- The $I$-nomid coefficients of $I(n) = n$ agree with $\binom{n}{k}$ for $k \le n$. -/
theorem binomidCoeff_id {n k : ℕ} (hk : k ≤ n) :
    binomidCoeff (fun i ↦ (i : ℤ)) n k = (Nat.choose n k : ℚ) := by
  have hmul := Nat.choose_mul_factorial_mul_factorial hk
  rw [binomidCoeff_of_le hk, binomidFactorial_id, binomidFactorial_id, binomidFactorial_id]
  push_cast; rw [eq_comm, eq_div_iff (by positivity), ← mul_assoc]; exact_mod_cast hmul

/-- The identity sequence $I = (1, 2, 3, \dots)$ is binomid. -/
theorem isBinomid_id : IsBinomid (fun n ↦ (n : ℤ)) :=
  isBinomid_iff.mpr ⟨isNeverZero_id, fun n k hk ↦
    ⟨(Nat.choose n k : ℤ), by rw [binomidCoeff_id hk]; norm_cast⟩⟩

/-! ### Pointwise products and nonzero scalar multiples -/

/-- The $fg$-factorial splits as the product of the $f$- and $g$-factorials. -/
theorem binomidFactorial_mul (f g : ℕ → ℤ) (n : ℕ) :
    binomidFactorial (fun i ↦ f i * g i) n = binomidFactorial f n * binomidFactorial g n := by
  simp only [binomidFactorial_eq_prod_range, Finset.prod_mul_distrib]

/-- Multiplicativity of nomid coefficients under pointwise multiplication:
$\binom{n}{k}_{fg} = \binom{n}{k}_f \cdot \binom{n}{k}_g$. -/
theorem binomidCoeff_mul {f g : ℕ → ℤ} {n k : ℕ} (hf : IsNeverZeroUpTo n f)
    (hg : IsNeverZeroUpTo n g) (hk : k ≤ n) :
    binomidCoeff (fun i ↦ f i * g i) n k = binomidCoeff f n k * binomidCoeff g n k := by
  have hnz : ∀ {u : ℕ → ℤ} {m : ℕ}, IsNeverZeroUpTo n u → m ≤ n →
      (binomidFactorial u m : ℚ) ≠ 0 :=
    fun hu hm ↦ Int.cast_ne_zero.mpr (hu.binomidFactorial_ne_zero hm)
  have h1 := hnz hf hk; have h2 := hnz hf (Nat.sub_le n k)
  have h3 := hnz hg hk; have h4 := hnz hg (Nat.sub_le n k)
  rw [binomidCoeff_of_le hk, binomidCoeff_of_le hk, binomidCoeff_of_le hk,
    binomidFactorial_mul, binomidFactorial_mul, binomidFactorial_mul]; push_cast; field_simp

/-- The pointwise product of two binomid sequences is binomid. -/
theorem IsBinomid.mul {f g : ℕ → ℤ} (hf : IsBinomid f) (hg : IsBinomid g) :
    IsBinomid (fun i ↦ f i * g i) := by
  rw [isBinomid_iff] at hf hg ⊢
  refine ⟨isNeverZero_iff.mpr fun n hn ↦ mul_ne_zero (hf.1.ne_zero hn) (hg.1.ne_zero hn),
    fun n k hk ↦ ?_⟩
  obtain ⟨zf, hzf⟩ := hf.2 n k hk; obtain ⟨zg, hzg⟩ := hg.2 n k hk
  exact ⟨zf * zg, by rw [binomidCoeff_mul (hf.1.upTo n) (hg.1.upTo n) hk, hzf, hzg]; norm_cast⟩

/-- Scaling a sequence by $c$ scales its $n$-th factorial by $c^n$. -/
theorem binomidFactorial_smul (c : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial (fun i ↦ c * f i) n = c ^ n * binomidFactorial f n := by
  simp only [binomidFactorial_eq_prod_range, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]

/-- Scaling a sequence by $c \ne 0$ leaves all nomid coefficients invariant. -/
theorem binomidCoeff_smul {c : ℤ} (hc : c ≠ 0) (f : ℕ → ℤ) {n k : ℕ} (hk : k ≤ n) :
    binomidCoeff (fun i ↦ c * f i) n k = binomidCoeff f n k := by
  rw [binomidCoeff_of_le hk, binomidCoeff_of_le hk, binomidFactorial_smul,
    binomidFactorial_smul, binomidFactorial_smul]; push_cast
  have hpow : (c : ℚ) ^ k * (c : ℚ) ^ (n - k) = (c : ℚ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [mul_mul_mul_comm, hpow, mul_div_mul_left _ _ (pow_ne_zero n (Int.cast_ne_zero.mpr hc))]

/-- For any nonzero $c \in \mathbb{Z}$, $cf$ is binomid if and only if $f$ is binomid. -/
theorem isBinomid_smul_iff {c : ℤ} (hc : c ≠ 0) (f : ℕ → ℤ) :
    IsBinomid (fun i ↦ c * f i) ↔ IsBinomid f := by
  rw [isBinomid_iff, isBinomid_iff]
  refine ⟨fun ⟨hnz, hbin⟩ ↦ ⟨isNeverZero_iff.mpr fun n hn ↦ right_ne_zero_of_mul (hnz.ne_zero hn),
      fun n k hk ↦ by simpa only [binomidCoeff_smul hc f hk] using hbin n k hk⟩,
    fun ⟨hnz, hbin⟩ ↦ ⟨isNeverZero_iff.mpr fun n hn ↦ mul_ne_zero hc (hnz.ne_zero hn),
      fun n k hk ↦ by rw [binomidCoeff_smul hc f hk]; exact hbin n k hk⟩⟩

/-! ### Divisor-chains -/

/-- A sequence $f$ is a divisor-chain iff $f_n = \langle n \rangle_a!$ on $n \ge 1$ for some
never-zero integer sequence $a$. -/
theorem isDivisorChain_iff_exists_binomidFactorial {f : ℕ → ℤ} :
    IsDivisorChain f ↔
      ∃ a : ℕ → ℤ, IsNeverZero a ∧ ∀ n, 1 ≤ n → f n = binomidFactorial a n := by
  rw [isDivisorChain_iff]; constructor
  · rintro ⟨hnz, hdvd⟩
    let a : ℕ → ℤ := fun n ↦ if n ≤ 1 then f 1 else f n / f (n - 1)
    have ha : IsNeverZero a := isNeverZero_iff.mpr fun n hn ↦ by
      by_cases h1 : n ≤ 1
      · simp [a, h1, hnz.ne_zero le_rfl]
      · have hm := Int.mul_ediv_cancel' (by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hdvd (n - 1) (by omega))
        have hq : f n / f (n - 1) ≠ 0 := fun hz ↦ by
          rw [hz, mul_zero] at hm; exact hnz.ne_zero hn hm.symm
        simpa [a, h1] using hq
    refine ⟨a, ha, fun n hn ↦ ?_⟩
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0; · simp [a]
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [binomidFactorial_succ, ← ih hm1,
        show a (m + 1) = f (m + 1) / f m by simp [a, Nat.not_le.mpr (by omega : 1 < m + 1)]]
      exact (Int.mul_ediv_cancel' (hdvd m hm1)).symm
  · rintro ⟨a, ha, hfa⟩
    exact ⟨isNeverZero_iff.mpr fun n hn ↦ by rw [hfa n hn]; exact ha.binomidFactorial_ne_zero n,
      fun n hn ↦ by
        rw [hfa n hn, hfa (n + 1) (by omega), binomidFactorial_succ]; exact dvd_mul_right _ _⟩

/-- Box-divisibility along any divisor-chain. -/
theorem IsDivisorChain.dvd_prod {f : ℕ → ℤ} (hf : IsDivisorChain f) (m k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, f i) ∣ (∏ i ∈ Finset.Icc 1 k, f (m + i)) :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ hf.dvd_of_le (Finset.mem_Icc.mp hi).1 (by omega)

/-- Every divisor-chain is a binomid sequence. -/
theorem IsDivisorChain.isBinomid {f : ℕ → ℤ} (hf : IsDivisorChain f) : IsBinomid f :=
  isBinomid_iff_dvd.mpr ⟨(isDivisorChain_iff.mp hf).1, fun m k _ _ ↦ hf.dvd_prod m k⟩

/-- Any nonzero exponential sequence $n \mapsto c^n$ is binomid. -/
theorem isBinomid_pow_const {c : ℤ} (hc : c ≠ 0) : IsBinomid (fun n ↦ c ^ n) :=
  IsDivisorChain.isBinomid <| isDivisorChain_iff.mpr
    ⟨isNeverZero_iff.mpr fun n _ ↦ pow_ne_zero n hc, fun _ _ ↦ ⟨c, by ring⟩⟩

/-- The factorial sequence $n \mapsto n!$ is binomid. -/
theorem isBinomid_factorial : IsBinomid (fun n ↦ (Nat.factorial n : ℤ)) :=
  IsDivisorChain.isBinomid <| isDivisorChain_iff.mpr
    ⟨isNeverZero_iff.mpr fun n _ ↦ Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero n),
      fun n _ ↦ ⟨(n + 1 : ℤ), by rw [Nat.factorial_succ]; push_cast; ring⟩⟩

/-! ### Homomorphic (totally multiplicative) compositions -/

/-- A sequence $\psi : \mathbb{N} \to \mathbb{Z}$ is *homomorphic* if it is never-zero on
$n \ge 1$, sends $1 \mapsto 1$, and satisfies $\psi(mn) = \psi(m)\psi(n)$ for $m, n \ge 1$. -/
def IsHomomorphic (ψ : ℕ → ℤ) : Prop :=
  (∀ n, 1 ≤ n → ψ n ≠ 0) ∧ ψ 1 = 1 ∧ ∀ m n, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n
/-- Unfolding equality for `IsHomomorphic`. -/
theorem isHomomorphic_def (ψ : ℕ → ℤ) : IsHomomorphic ψ =
    ((∀ n, 1 ≤ n → ψ n ≠ 0) ∧ ψ 1 = 1 ∧ ∀ m n, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n) := by rfl
/-- Unfolding equivalence for `IsHomomorphic`. -/
@[simp, grind =] theorem isHomomorphic_iff {ψ : ℕ → ℤ} : IsHomomorphic ψ ↔
    (∀ n, 1 ≤ n → ψ n ≠ 0) ∧ ψ 1 = 1 ∧ ∀ m n, 1 ≤ m → 1 ≤ n → ψ (m * n) = ψ m * ψ n := by rfl

/-- A homomorphic sequence $\psi : \mathbb{N} \to \mathbb{Z}$ distributes over finite products. -/
theorem IsHomomorphic.prod {ι : Type*} {ψ : ℕ → ℤ} (hψ : IsHomomorphic ψ)
    (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, 1 ≤ g i) :
    ψ (∏ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(isHomomorphic_iff.mp hψ).2.1]
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, 1 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, (isHomomorphic_iff.mp hψ).2.2 (g a) _
      (hg a (Finset.mem_insert_self a s)) (Finset.one_le_prod fun i hi ↦ hgs i hi), ih hgs]

/-- Composing a positive binomid sequence $f$ with $\psi : \mathbb{N} \to \mathbb{Z}$ preserves
binomidity. -/
theorem IsHomomorphic.comp_isBinomid {ψ : ℕ → ℤ} (hψ : IsHomomorphic ψ) {f : ℕ → ℤ}
    (hf : IsBinomid f) (hpos : ∀ n, 1 ≤ n → 0 < f n) : IsBinomid (fun n ↦ ψ (f n).toNat) := by
  rw [isBinomid_iff_dvd] at hf ⊢
  refine ⟨isNeverZero_iff.mpr fun n hn ↦
    (isHomomorphic_iff.mp hψ).1 _ (Int.lt_toNat.mpr (hpos n hn)), fun m k hm hk ↦ ?_⟩
  let A := ∏ i ∈ Finset.Icc 1 k, (f i).toNat; let B := ∏ i ∈ Finset.Icc 1 k, (f (m + i)).toNat
  have hA : ∀ i ∈ Finset.Icc 1 k, 1 ≤ (f i).toNat :=
    fun i hi ↦ Int.lt_toNat.mpr (hpos i (Finset.mem_Icc.mp hi).1)
  have hB : ∀ i ∈ Finset.Icc 1 k, 1 ≤ (f (m + i)).toNat := fun i hi ↦
    Int.lt_toNat.mpr (hpos (m + i) (by have := (Finset.mem_Icc.mp hi).1; omega))
  have hAc : (A : ℤ) = ∏ i ∈ Finset.Icc 1 k, f i := by
    simpa only [A, Nat.cast_prod] using
      Finset.prod_congr rfl fun i hi ↦ Int.toNat_of_nonneg (hpos i (Finset.mem_Icc.mp hi).1).le
  have hBc : (B : ℤ) = ∏ i ∈ Finset.Icc 1 k, f (m + i) := by
    simpa only [B, Nat.cast_prod] using Finset.prod_congr rfl fun i hi ↦
      Int.toNat_of_nonneg (hpos (m + i) (by have := (Finset.mem_Icc.mp hi).1; omega)).le
  have hAB : A ∣ B := Int.natCast_dvd_natCast.mp (by rw [hAc, hBc]; exact hf.2 m k hm hk)
  obtain ⟨q, hq⟩ := hAB; have hB1 : 1 ≤ B := Finset.one_le_prod hB
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hq; omega
  rw [← hψ.prod _ _ hA, ← hψ.prod _ _ hB]; change ψ A ∣ ψ B
  rw [hq, (isHomomorphic_iff.mp hψ).2.2 A q (Finset.one_le_prod hA) hq1]; exact dvd_mul_right _ _

/-- A multiplicative map $\psi : \mathbb{Z} \to \mathbb{Z}$ is *homomorphic* if it preserves
non-vanishing, sends $1 \mapsto 1$, and satisfies $\psi(ab) = \psi(a)\psi(b)$. -/
def IsHomomorphicZ (ψ : ℤ → ℤ) : Prop :=
  (∀ z, z ≠ 0 → ψ z ≠ 0) ∧ ψ 1 = 1 ∧ ∀ a b, ψ (a * b) = ψ a * ψ b
/-- Unfolding equality for `IsHomomorphicZ`. -/
theorem isHomomorphicZ_def (ψ : ℤ → ℤ) : IsHomomorphicZ ψ =
    ((∀ z, z ≠ 0 → ψ z ≠ 0) ∧ ψ 1 = 1 ∧ ∀ a b, ψ (a * b) = ψ a * ψ b) := by rfl
/-- Unfolding equivalence for `IsHomomorphicZ`. -/
@[simp, grind =] theorem isHomomorphicZ_iff {ψ : ℤ → ℤ} : IsHomomorphicZ ψ ↔
    (∀ z, z ≠ 0 → ψ z ≠ 0) ∧ ψ 1 = 1 ∧ ∀ a b, ψ (a * b) = ψ a * ψ b := by rfl

/-- A homomorphic map $\psi : \mathbb{Z} \to \mathbb{Z}$ distributes over finite products. -/
theorem IsHomomorphicZ.prod {ι : Type*} {ψ : ℤ → ℤ} (hψ : IsHomomorphicZ ψ)
    (s : Finset ι) (g : ι → ℤ) : ψ (∏ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(isHomomorphicZ_iff.mp hψ).2.1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      (isHomomorphicZ_iff.mp hψ).2.2 (g a) (∏ i ∈ s, g i), ih]

/-- Composing any binomid sequence $f$ with $\psi : \mathbb{Z} \to \mathbb{Z}$ is binomid. -/
theorem IsHomomorphicZ.comp_isBinomid {ψ : ℤ → ℤ} (hψ : IsHomomorphicZ ψ) {f : ℕ → ℤ}
    (hf : IsBinomid f) : IsBinomid (fun n ↦ ψ (f n)) := by
  rw [isBinomid_iff_dvd] at hf ⊢
  refine ⟨isNeverZero_iff.mpr fun n hn ↦ (isHomomorphicZ_iff.mp hψ).1 _ (hf.1.ne_zero hn),
    fun m k hm hk ↦ ?_⟩
  obtain ⟨q, hq⟩ := hf.2 m k hm hk
  rw [← hψ.prod, ← hψ.prod, hq, (isHomomorphicZ_iff.mp hψ).2.2]; exact dvd_mul_right _ _

/-! ### Shifts, unit-interleaving, and duplication -/

/-- Prepends a leading $1$ to a sequence $f$: $(1, f_1, f_2, \dots)$. -/
def shiftOneSeq (f : ℕ → ℤ) (n : ℕ) : ℤ := if n ≤ 1 then 1 else f (n - 1)
/-- Unfolding equality for `shiftOneSeq`. -/
theorem shiftOneSeq_def (f : ℕ → ℤ) (n : ℕ) :
    shiftOneSeq f n = if n ≤ 1 then 1 else f (n - 1) := by rfl
/-- Evaluation of `shiftOneSeq`. -/
@[simp, grind =] theorem shiftOneSeq_apply (f : ℕ → ℤ) (n : ℕ) :
    shiftOneSeq f n = if n ≤ 1 then 1 else f (n - 1) := by rfl

/-- Interleaves $1$s in odd positions: $(1, f_1, 1, f_2, \dots)$. -/
def altOneSeq (f : ℕ → ℤ) (n : ℕ) : ℤ := if n % 2 = 1 then 1 else f (n / 2)
/-- Unfolding equality for `altOneSeq`. -/
theorem altOneSeq_def (f : ℕ → ℤ) (n : ℕ) :
    altOneSeq f n = if n % 2 = 1 then 1 else f (n / 2) := by rfl
/-- Evaluation of `altOneSeq`. -/
@[simp, grind =] theorem altOneSeq_apply (f : ℕ → ℤ) (n : ℕ) :
    altOneSeq f n = if n % 2 = 1 then 1 else f (n / 2) := by rfl

/-- Duplicates every term of $f$: $(f_1, f_1, f_2, f_2, \dots)$. -/
def dupSeq (f : ℕ → ℤ) (n : ℕ) : ℤ := f ((n + 1) / 2)
/-- Unfolding equality for `dupSeq`. -/
theorem dupSeq_def (f : ℕ → ℤ) (n : ℕ) : dupSeq f n = f ((n + 1) / 2) := by rfl
/-- Evaluation of `dupSeq`. -/
@[simp, grind =] theorem dupSeq_apply (f : ℕ → ℤ) (n : ℕ) : dupSeq f n = f ((n + 1) / 2) := by rfl

private theorem binomidFactorial_dvd_of_le (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    binomidFactorial f a ∣ binomidFactorial f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [binomidFactorial_add]; exact dvd_mul_right _ _

/-- Factorial of the shifted sequence `shiftOneSeq f`. -/
theorem binomidFactorial_shiftOneSeq (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial (shiftOneSeq f) n = binomidFactorial f (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0; · simp [shiftOneSeq_apply]
    rw [binomidFactorial_succ, ih, shiftOneSeq_apply, ite_eq_right_iff.mpr (by omega),
      show m + 1 - 1 = m by omega, show m = m - 1 + 1 by omega, binomidFactorial_succ,
      show m - 1 + 1 = m by omega]

/-- If $f$ is binomid, then $(1, f_1, f_2, \dots)$ is binomid. -/
theorem IsBinomid.shiftOneSeq {f : ℕ → ℤ} (hf : IsBinomid f) : IsBinomid (shiftOneSeq f) := by
  rw [isBinomid_iff_factorial_dvd] at hf ⊢
  refine ⟨isNeverZero_iff.mpr fun n hn ↦ ?_, fun n k hk ↦ ?_⟩
  · rw [shiftOneSeq_apply]; split_ifs with h <;> [decide; exact hf.1.ne_zero (by omega)]
  · rw [binomidFactorial_shiftOneSeq, binomidFactorial_shiftOneSeq, binomidFactorial_shiftOneSeq]
    rcases eq_or_ne k 0 with rfl | _; · simp
    rcases eq_or_ne k n with rfl | _; · simp
    exact dvd_trans (Int.mul_dvd_mul_left _ (binomidFactorial_dvd_of_le f (by omega)))
      (hf.2 (n - 1) (k - 1) (by omega))

/-- Factorial of the unit-interleaved sequence `altOneSeq f`. -/
theorem binomidFactorial_altOneSeq (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial (altOneSeq f) n = binomidFactorial f (n / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [binomidFactorial_succ, ih, altOneSeq_apply]; split_ifs with h
    · rw [mul_one, show (m + 1) / 2 = m / 2 by omega]
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega, binomidFactorial_succ]

/-- If $f$ is binomid, then $(1, f_1, 1, f_2, \dots)$ is binomid. -/
theorem IsBinomid.altOneSeq {f : ℕ → ℤ} (hf : IsBinomid f) : IsBinomid (altOneSeq f) := by
  rw [isBinomid_iff_factorial_dvd] at hf ⊢
  refine ⟨isNeverZero_iff.mpr fun n hn ↦ ?_, fun n k hk ↦ ?_⟩
  · rw [altOneSeq_apply]; split_ifs with h <;> [decide; exact hf.1.ne_zero (by omega)]
  · rw [binomidFactorial_altOneSeq, binomidFactorial_altOneSeq, binomidFactorial_altOneSeq]
    exact dvd_trans (Int.mul_dvd_mul_left _ (binomidFactorial_dvd_of_le f (by omega)))
      (hf.2 (n / 2) (k / 2) (Nat.div_le_div_right hk))

/-- Factorial of the duplicated sequence `dupSeq f`. -/
theorem binomidFactorial_dupSeq (f : ℕ → ℤ) (n : ℕ) :
    binomidFactorial (dupSeq f) n =
      binomidFactorial f ((n + 1) / 2) * binomidFactorial f (n / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [binomidFactorial_succ, ih, dupSeq_apply]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [show (m + 1) / 2 = m / 2 by omega, show (m + 1 + 1) / 2 = m / 2 + 1 by omega,
        binomidFactorial_succ]; ring
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1 + 1) / 2 = m / 2 + 1 by omega,
        binomidFactorial_succ]; ring

/-- If $f$ is binomid, then $(f_1, f_1, f_2, f_2, \dots)$ is binomid. -/
theorem IsBinomid.dupSeq {f : ℕ → ℤ} (hf : IsBinomid f) : IsBinomid (dupSeq f) := by
  rw [isBinomid_iff_factorial_dvd] at hf ⊢
  refine ⟨isNeverZero_iff.mpr fun n hn ↦ hf.1.ne_zero (by omega), fun n k hk ↦ ?_⟩
  rw [binomidFactorial_dupSeq, binomidFactorial_dupSeq, binomidFactorial_dupSeq]
  have hp : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℕ, a₁ + b₁ = c₁ → a₂ + b₂ = c₂ →
      (binomidFactorial f a₁ * binomidFactorial f a₂) *
        (binomidFactorial f b₁ * binomidFactorial f b₂) ∣
      binomidFactorial f c₁ * binomidFactorial f c₂ := fun a₁ a₂ b₁ b₂ c₁ c₂ h1 h2 ↦ by
    have d1 := hf.2 c₁ a₁ (by omega); have d2 := hf.2 c₂ a₂ (by omega)
    rw [show c₁ - a₁ = b₁ by omega] at d1; rw [show c₂ - a₂ = b₂ by omega] at d2
    simpa only [mul_mul_mul_comm] using Int.mul_dvd_mul d1 d2
  rcases (by omega : ((k + 1) / 2 + (n - k) / 2 = (n + 1) / 2 ∧
      k / 2 + (n - k + 1) / 2 = n / 2) ∨ ((k + 1) / 2 + (n - k + 1) / 2 = (n + 1) / 2 ∧
      k / 2 + (n - k) / 2 = n / 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mul_comm (binomidFactorial f ((n - k + 1) / 2))]; exact hp _ _ _ _ _ _ h1 h2
  · exact hp _ _ _ _ _ _ h1 h2

/-! ### Pascal columns, v. Zeipel / Gessel--Viennot determinant, and motivating examples -/

/-- The $m$-th column sequence $C_m(n) = \binom{n + m - 1}{m}$ of Pascal's triangle. -/
def pascalCol (m n : ℕ) : ℤ := (Nat.choose (n + m - 1) m : ℤ)
/-- Unfolding equality for `pascalCol`. -/
theorem pascalCol_def (m n : ℕ) : pascalCol m n = (Nat.choose (n + m - 1) m : ℤ) := by rfl
/-- Evaluation of `pascalCol`. -/
@[simp, grind =] theorem pascalCol_apply (m n : ℕ) :
    pascalCol m n = (Nat.choose (n + m - 1) m : ℤ) := by rfl

/-- Every Pascal column sequence $C_m$ is never-zero on $n \ge 1$. -/
theorem isNeverZero_pascalCol (m : ℕ) : IsNeverZero (pascalCol m) :=
  isNeverZero_iff.mpr fun n hn ↦ by
    rw [pascalCol_apply, Int.natCast_ne_zero]; exact Nat.ne_of_gt (Nat.choose_pos (by omega))

/-- The triangular-number sequence $T(n) = n(n + 1)/2$. -/
def triangularSeq (n : ℕ) : ℤ := (n * (n + 1) / 2 : ℤ)
/-- Unfolding equality for `triangularSeq`. -/
theorem triangularSeq_def (n : ℕ) : triangularSeq n = (n * (n + 1) / 2 : ℤ) := by rfl
/-- Evaluation of `triangularSeq`. -/
@[simp, grind =] theorem triangularSeq_apply (n : ℕ) :
    triangularSeq n = (n * (n + 1) / 2 : ℤ) := by rfl

/-- Identification $T = C_2$ between the triangular numbers and the second Pascal column. -/
theorem triangularSeq_eq_pascalCol_two (n : ℕ) : triangularSeq n = pascalCol 2 n := by
  rw [triangularSeq_apply, pascalCol_apply, show n + 2 - 1 = n + 1 by omega,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n, Int.natCast_ediv]; norm_cast

/-- The Mersenne sequence $G_2(n) = 2^n - 1$. -/
def mersenneTwo (n : ℕ) : ℤ := 2 ^ n - 1
/-- Unfolding equality for `mersenneTwo`. -/
theorem mersenneTwo_def (n : ℕ) : mersenneTwo n = 2 ^ n - 1 := by rfl
/-- Evaluation of `mersenneTwo`. -/
@[simp, grind =] theorem mersenneTwo_apply (n : ℕ) : mersenneTwo n = 2 ^ n - 1 := by rfl

/-- The Mersenne sequence $G_2(n) = 2^n - 1$ is never zero on $n \ge 1$. -/
theorem isNeverZero_mersenneTwo : IsNeverZero mersenneTwo :=
  isNeverZero_iff.mpr fun n hn ↦ by
    rw [mersenneTwo_apply]; have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    omega

/-- Product-ratio formula for the $C_m$-nomid coefficient $\binom{n}{k}_{C_m}$. -/
theorem pascalCol_binomidCoeff {m n k : ℕ} (hk : k ≤ n) :
    binomidCoeff (pascalCol m) n k =
      (∏ j ∈ Finset.range k, ((Nat.choose (n - k + m + j) m : ℤ) : ℚ)) /
        (∏ j ∈ Finset.range k, ((Nat.choose (m + j) m : ℤ) : ℚ)) := by
  rw [binomidCoeff_eq_prod_div hk ((isNeverZero_pascalCol m).upTo n),
    binomidFactorial_eq_prod_range, Int.cast_prod, Int.cast_prod]
  have hnum : (∏ i ∈ Finset.Icc 1 k, (pascalCol m (n - k + i) : ℚ)) =
      ∏ j ∈ Finset.range k, ((Nat.choose (n - k + m + j) m : ℤ) : ℚ) :=
    Finset.prod_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [pascalCol_apply, show n - k + i + m - 1 = n - k + m + (i - 1) by omega]
  rw [hnum]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pascalCol_apply, show j + 1 + m - 1 = m + j by omega]

private theorem monic_descPochhammer (j : ℕ) : (descPochhammer ℚ j).Monic := by
  induction j with
  | zero => rw [descPochhammer_zero]; exact Polynomial.monic_one
  | succ j ih => rw [descPochhammer_succ_right]; exact ih.mul (Polynomial.monic_X_sub_C _)

private theorem det_vandermonde_nat_shift {k : ℕ} (x : Fin k → ℚ)
    (hx : ∀ i j : Fin k, x j - x i = (j.1 : ℚ) - (i.1 : ℚ)) :
    (Matrix.vandermonde x).det = ∏ j : Fin k, ((j.1).factorial : ℚ) := by
  rw [Matrix.det_vandermonde]
  have hswap : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
      ∏ j : Fin k, ∏ i : Fin k, if i < j then ((j.1 : ℚ) - (i.1 : ℚ)) else 1 := by
    calc
      _ = ∏ i : Fin k, ∏ j : Fin k, if i < j then ((j.1 : ℚ) - (i.1 : ℚ)) else 1 :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [← Finset.prod_filter]
            exact Finset.prod_congr (by ext j; simp [Finset.mem_Ioi]) fun j _ ↦ hx i j
      _ = _ := Finset.prod_comm
  rw [hswap]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_filter, ← Nat.descFactorial_self j.1, ← descPochhammer_eval_eq_descFactorial,
    descPochhammer_eval_eq_prod_range]
  exact Finset.prod_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun s hs ↦ ⟨⟨s, by have := Finset.mem_range.mp hs; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩, rfl⟩) fun _ _ ↦ rfl

/-- The v. Zeipel / Gessel--Viennot binomial determinant identity:
$\det \left[\binom{n+i}{m+j}\right]_{i,j=0}^{k-1} = \binom{n - m + k}{k}_{C_m}$
for $m \le n$ and $k \in \mathbb{N}$. -/
theorem det_choose_eq_binomidCoeff_pascalCol {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin k ↦ ((Nat.choose (n + i.1) (m + j.1) : ℤ) : ℚ)) =
      binomidCoeff (pascalCol m) (n - m + k) k := by
  let x : Fin k → ℚ := fun i ↦ ((n - m + i.1 : ℕ) : ℚ)
  let V : Matrix (Fin k) (Fin k) ℚ := Matrix.vandermonde x
  let U : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun t j ↦ (descPochhammer ℚ j.1).coeff t.1
  let r : Fin k → ℚ := fun i ↦ ((Nat.choose (n + i.1) m : ℤ) : ℚ)
  let c : Fin k → ℚ := fun j ↦ (m.factorial : ℚ) / ((m + j.1).factorial : ℚ)
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun t j hjt ↦ by
      simp only [U, Matrix.of_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [descPochhammer_natDegree]; exact hjt)]
    refine Finset.prod_eq_one fun j _ ↦ ?_; simp only [U, Matrix.of_apply]
    conv_lhs => arg 2; rw [← descPochhammer_natDegree (R := ℚ) j.1]
    exact (monic_descPochhammer j.1).coeff_natDegree
  have hVU : ∀ i j : Fin k, (V * U) i j = (descPochhammer ℚ j.1).eval (x i) := fun i j ↦ by
    rw [Matrix.mul_apply,
      Polynomial.eval_eq_sum_range' (by rw [descPochhammer_natDegree]; exact j.2),
      ← Fin.sum_univ_eq_sum_range _ k]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [V, U, Matrix.vandermonde_apply, Matrix.of_apply]; ring
  have hM : (Matrix.of fun i j : Fin k ↦ ((Nat.choose (n + i.1) (m + j.1) : ℤ) : ℚ)) =
      Matrix.diagonal r * (V * U) * Matrix.diagonal c := by
    ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, hVU]
    have hlhs : ((m + j.1).factorial : ℚ) * ((Nat.choose (n + i.1) (m + j.1) : ℤ) : ℚ) =
        (descPochhammer ℚ (m + j.1)).eval ((n + i.1 : ℕ) : ℚ) := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    have hsub : ((n + i.1 : ℕ) : ℚ) - (m : ℚ) = x i := by
      simp only [x, show n - m + i.1 = n + i.1 - m by omega]
      exact (Nat.cast_sub (by omega : m ≤ n + i.1)).symm
    have hrhs : (descPochhammer ℚ (m + j.1)).eval ((n + i.1 : ℕ) : ℚ) =
        (m.factorial : ℚ) * r i * (descPochhammer ℚ j.1).eval (x i) := by
      rw [← descPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, hsub, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      simp only [r]; push_cast; ring
    have hne : ((m + j.1).factorial : ℚ) ≠ 0 := by positivity
    simp only [c]; rw [← mul_div_assoc, eq_div_iff hne, mul_comm _ ((m + j.1).factorial : ℚ),
      hlhs, hrhs]; ring
  have hV : V.det = ∏ j : Fin k, ((j.1).factorial : ℚ) :=
    det_vandermonde_nat_shift x fun i j ↦ by simp only [x]; push_cast; ring
  have hjc : (∏ j : Fin k, ((j.1).factorial : ℚ)) * (∏ j : Fin k, c j) =
      (∏ j ∈ Finset.range k, ((Nat.choose (m + j) m : ℤ) : ℚ))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ eq_inv_of_mul_eq_one_left ?_
    have hch : (Nat.choose (m + j.1) m : ℚ) * (m.factorial : ℚ) * ((j.1).factorial : ℚ) =
        ((m + j.1).factorial : ℚ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m j.1)
      rw [show m + j.1 - m = j.1 by omega] at h1; exact_mod_cast h1
    have hne : ((m + j.1).factorial : ℚ) ≠ 0 := by positivity
    rw [show ((j.1).factorial : ℚ) * c j * ((Nat.choose (m + j.1) m : ℤ) : ℚ) =
      ((Nat.choose (m + j.1) m : ℚ) * (m.factorial : ℚ) * ((j.1).factorial : ℚ)) /
        ((m + j.1).factorial : ℚ) by simp only [c]; push_cast; ring, hch, div_self hne]
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_mul, hV, hU, mul_one, mul_assoc, hjc,
    pascalCol_binomidCoeff (Nat.le_add_left k (n - m)), Nat.add_sub_cancel,
    Nat.sub_add_cancel hmn,
    Fin.prod_univ_eq_prod_range (fun j ↦ ((Nat.choose (n + j) m : ℤ) : ℚ)) k, div_eq_mul_inv]

/-- Every Pascal column sequence $C_m$ is binomid. -/
theorem isBinomid_pascalCol (m : ℕ) : IsBinomid (pascalCol m) := by
  rw [isBinomid_iff]; refine ⟨isNeverZero_pascalCol m, fun N k hk ↦ ?_⟩
  let n := N - k + m
  let A : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j : Fin k ↦ (Nat.choose (n + i.1) (m + j.1) : ℤ)
  have hdet := det_choose_eq_binomidCoeff_pascalCol (Nat.le_add_left m (N - k)) k
  have hmap : ((Int.castRingHom ℚ).mapMatrix A) =
      Matrix.of fun i j : Fin k ↦ ((Nat.choose (n + i.1) (m + j.1) : ℤ) : ℚ) := by
    ext i j; simp [A]
  rw [show n - m + k = N by omega, ← hmap, ← RingHom.map_det] at hdet
  exact ⟨A.det, hdet.symm⟩

/-- The triangular-number sequence $T(n) = n(n + 1)/2$ is binomid. -/
theorem isBinomid_triangularSeq : IsBinomid triangularSeq := by
  rw [show triangularSeq = pascalCol 2 from funext triangularSeq_eq_pascalCol_two]
  exact isBinomid_pascalCol 2

/-- Sample entry $\binom{3}{2}_T = 6$ in $\Delta(T)$. -/
theorem binomidCoeff_triangularSeq_three_two : binomidCoeff triangularSeq 3 2 = 6 := by
  rw [binomidCoeff_of_le (by norm_num : 2 ≤ 3)]
  norm_num [binomidFactorial_succ, triangularSeq_apply]

/-- Sample entry $\binom{4}{2}_T = 20$ in $\Delta(T)$. -/
theorem binomidCoeff_triangularSeq_four_two : binomidCoeff triangularSeq 4 2 = 20 := by
  rw [binomidCoeff_of_le (by norm_num : 2 ≤ 4)]
  norm_num [binomidFactorial_succ, triangularSeq_apply]

/-- Sample entry $\binom{5}{2}_T = 50$ in $\Delta(T)$. -/
theorem binomidCoeff_triangularSeq_five_two : binomidCoeff triangularSeq 5 2 = 50 := by
  rw [binomidCoeff_of_le (by norm_num : 2 ≤ 5)]
  norm_num [binomidFactorial_succ, triangularSeq_apply]

/-- Sample entry $\binom{6}{3}_{G_2} = 1395$ in $\Delta(G_2)$. -/
theorem binomidCoeff_mersenneTwo_six_three : binomidCoeff mersenneTwo 6 3 = 1395 := by
  rw [binomidCoeff_of_le (by norm_num : 3 ≤ 6)]
  norm_num [binomidFactorial_succ, mersenneTwo_apply]

/-! ### Level preservation -/

private theorem isIntBinomidQ_congr {g₁ g₂ : ℕ → ℚ} (h : ∀ n, 1 ≤ n → g₁ n = g₂ n) :
    IsIntBinomidQ g₁ ↔ IsIntBinomidQ g₂ := by
  have hf : ∀ n, binomidFactorialQ g₁ n = binomidFactorialQ g₂ n := fun n ↦ by
    rw [binomidFactorialQ_def, binomidFactorialQ_def]
    exact Finset.prod_congr rfl fun j _ ↦ h (j + 1) (by omega)
  have hc : ∀ n k, binomidCoeffQ g₁ n k = binomidCoeffQ g₂ n k := fun n k ↦ by
    by_cases hk : k ≤ n
    · rw [binomidCoeffQ_of_le hk, binomidCoeffQ_of_le hk, hf, hf, hf]
    · rw [binomidCoeffQ_of_gt (Nat.lt_of_not_le hk), binomidCoeffQ_of_gt (Nat.lt_of_not_le hk)]
  simp only [isIntBinomidQ_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨fun n hn ↦ h n hn ▸ a n hn, fun n k hk ↦ hc n k ▸ b n k hk⟩,
    fun ⟨a, b⟩ ↦ ⟨fun n hn ↦ (h n hn).symm ▸ a n hn, fun n k hk ↦ (hc n k).symm ▸ b n k hk⟩⟩

private theorem isNeverZero_of_isBinomidAtLevel {f : ℕ → ℤ} {c : ℕ}
    (hf : IsBinomidAtLevel f c) : IsNeverZero f := by
  rw [isBinomidAtLevel_iff, isIntBinomidQ_iff] at hf
  refine isNeverZero_iff.mpr fun i hi ↦ ?_; by_contra h0
  obtain ⟨z, hz0, hz⟩ := hf.1 (i + 1) (by omega)
  have hfac : binomidFactorial f (i + 1 + c - 1) = 0 := by
    rw [binomidFactorial_eq_prod_range]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : i - 1 < i + 1 + c - 1))
      (by rw [show i - 1 + 1 = i by omega, h0])
  rw [colSeq_apply, binomidCoeff_of_le (by omega : c ≤ i + 1 + c - 1), hfac] at hz
  simp only [Int.cast_zero, zero_div] at hz; exact hz0 (Int.cast_eq_zero.mp hz.symm)

private theorem binomidFactorial_eq_mul_of_colSeq {f : ℕ → ℤ} (hf : IsNeverZero f)
    {c N : ℕ} (hN : 1 ≤ N) {z : ℤ} (hz : colSeq f c N = (z : ℚ)) :
    binomidFactorial f (N + c - 1) = z * (binomidFactorial f c * binomidFactorial f (N - 1)) := by
  have hden : (binomidFactorial f c : ℚ) * (binomidFactorial f (N - 1) : ℚ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (hf.binomidFactorial_ne_zero c))
      (Int.cast_ne_zero.mpr (hf.binomidFactorial_ne_zero (N - 1)))
  rw [colSeq_apply, binomidCoeff_of_le (by omega : c ≤ N + c - 1),
    show N + c - 1 - c = N - 1 by omega, div_eq_iff hden] at hz
  exact_mod_cast hz

private theorem colSeq_binomid_witness {f : ℕ → ℤ} {c : ℕ} (hf : IsBinomidAtLevel f c) :
    ∃ G : ℕ → ℤ, IsBinomid G ∧ ∀ N, 1 ≤ N → colSeq f c N = (G N : ℚ) := by
  have hf' := hf; rw [isBinomidAtLevel_iff, isIntBinomidQ_iff] at hf'
  choose g _ hg using fun N (hN : 1 ≤ N) ↦ hf'.1 N hN
  let G : ℕ → ℤ := fun N ↦ if h : 1 ≤ N then g N h else 1
  have hG : ∀ N, 1 ≤ N → colSeq f c N = (G N : ℚ) := fun N hN ↦ by
    simp only [G, hN, ↓reduceDIte]; exact hg N hN
  rw [isBinomidAtLevel_iff, isIntBinomidQ_congr hG, isIntBinomidQ_intCast_iff] at hf
  exact ⟨G, hf, hG⟩

/-- Every column of $\Delta(f)$ for a divisor-chain $f$ is binomid. -/
theorem IsDivisorChain.isBinomidAtLevel {f : ℕ → ℤ} (hf : IsDivisorChain f) (c : ℕ) :
    IsBinomidAtLevel f c := by
  have hfnz : IsNeverZero f := (isDivisorChain_iff.mp hf).1
  let g : ℕ → ℤ := fun N ↦ binomidInt f (N + c - 1) c
  have hgc : ∀ N, 1 ≤ N → colSeq f c N = (g N : ℚ) := fun N hN ↦ by
    rw [colSeq_apply]; exact hf.isBinomid.binomidCoeff_eq_cast_binomidInt (by omega)
  have hg_chain : IsDivisorChain g := by
    rw [isDivisorChain_iff]; refine ⟨isNeverZero_iff.mpr fun N hN ↦ ?_, fun N hN ↦ ?_⟩
    · have hne : colSeq f c N ≠ 0 := by
        rw [colSeq_apply]; exact (hfnz.upTo _).binomidCoeff_ne_zero (by omega) le_rfl
      rw [hgc N hN] at hne; exact Int.cast_ne_zero.mp hne
    · rcases eq_or_ne c 0 with rfl | _
      · have hg0 : ∀ M, 1 ≤ M → g M = 1 := fun M hM ↦ Int.cast_injective (α := ℚ) (by
          rw [← hgc M hM, colSeq_apply, binomidCoeff_zero_right (hfnz.upTo _)]; rfl)
        rw [hg0 N hN, hg0 (N + 1) (by omega)]
      · obtain ⟨q, hq⟩ := hf.dvd_of_le hN (by omega : N ≤ N + c)
        have hN0 := binomidFactorial_eq_mul_of_colSeq hfnz hN (hgc N hN)
        have hN1 := binomidFactorial_eq_mul_of_colSeq hfnz (by omega : 1 ≤ N + 1)
          (hgc (N + 1) (by omega))
        rw [show N + 1 + c - 1 = (N + c - 1) + 1 by omega, binomidFactorial_succ, hN0,
          show N + c - 1 + 1 = N + c by omega, hq, show N + 1 - 1 = (N - 1) + 1 by omega,
          binomidFactorial_succ, show N - 1 + 1 = N by omega] at hN1
        have hden : binomidFactorial f c * (binomidFactorial f (N - 1) * f N) ≠ 0 :=
          mul_ne_zero (hfnz.binomidFactorial_ne_zero c)
            (mul_ne_zero (hfnz.binomidFactorial_ne_zero _) (hfnz.ne_zero hN))
        exact ⟨q, mul_right_cancel₀ hden (by rw [← hN1]; ring)⟩
  rw [isBinomidAtLevel_iff, isIntBinomidQ_congr hgc, isIntBinomidQ_intCast_iff]
  exact hg_chain.isBinomid

/-- Every divisor-chain is binomid at every level. -/
theorem IsDivisorChain.isBinomidAtEveryLevel {f : ℕ → ℤ} (hf : IsDivisorChain f) :
    IsBinomidAtEveryLevel f :=
  isBinomidAtEveryLevel_iff.mpr ⟨(isDivisorChain_iff.mp hf).1, fun c ↦ hf.isBinomidAtLevel c⟩

/-- Composing a sequence binomid at level $c$ with $\psi : \mathbb{Z} \to \mathbb{Z}$
preserves binomidity at level $c$. -/
theorem IsHomomorphicZ.comp_isBinomidAtLevel {ψ : ℤ → ℤ} (hψ : IsHomomorphicZ ψ) {f : ℕ → ℤ}
    {c : ℕ} (hf : IsBinomidAtLevel f c) : IsBinomidAtLevel (fun n ↦ ψ (f n)) c := by
  have hfnz := isNeverZero_of_isBinomidAtLevel hf
  obtain ⟨G, hG_bin, hG⟩ := colSeq_binomid_witness hf
  have hfac : ∀ m, binomidFactorial (fun n ↦ ψ (f n)) m = ψ (binomidFactorial f m) := fun m ↦ by
    rw [binomidFactorial_eq_prod_range, binomidFactorial_eq_prod_range, hψ.prod]
  have hψnz : IsNeverZero (fun n ↦ ψ (f n)) :=
    isNeverZero_iff.mpr fun n hn ↦ (isHomomorphicZ_iff.mp hψ).1 _ (hfnz.ne_zero hn)
  have hcomp : ∀ N, 1 ≤ N → colSeq (fun n ↦ ψ (f n)) c N = (ψ (G N) : ℚ) := fun N hN ↦ by
    have hmulZ := binomidFactorial_eq_mul_of_colSeq hfnz hN (hG N hN)
    have hden : (binomidFactorial (fun n ↦ ψ (f n)) c : ℚ) *
        (binomidFactorial (fun n ↦ ψ (f n)) (N - 1) : ℚ) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (hψnz.binomidFactorial_ne_zero c))
        (Int.cast_ne_zero.mpr (hψnz.binomidFactorial_ne_zero _))
    rw [colSeq_apply, binomidCoeff_of_le (by omega : c ≤ N + c - 1),
      show N + c - 1 - c = N - 1 by omega, hfac, hfac, hfac, hmulZ,
      (isHomomorphicZ_iff.mp hψ).2.2, (isHomomorphicZ_iff.mp hψ).2.2]
    push_cast; rw [← hfac, ← hfac, mul_div_cancel_right₀ _ hden]
  rw [isBinomidAtLevel_iff, isIntBinomidQ_congr hcomp, isIntBinomidQ_intCast_iff]
  exact hψ.comp_isBinomid hG_bin

private theorem binomidFactorial_hom {ψ : ℕ → ℤ} (hψ : IsHomomorphic ψ) {f : ℕ → ℤ}
    (hpos : ∀ n, 1 ≤ n → 0 < f n) (m : ℕ) :
    binomidFactorial (fun n ↦ ψ (f n).toNat) m = ψ (binomidFactorial f m).toNat := by
  induction m with
  | zero => simp [(isHomomorphic_iff.mp hψ).2.1]
  | succ m ih =>
    have hfp : 0 < binomidFactorial f m := by
      rw [binomidFactorial_eq_prod_range]; exact Finset.prod_pos fun j _ ↦ hpos (j + 1) (by omega)
    rw [binomidFactorial_succ, binomidFactorial_succ, ih,
      Int.toNat_mul hfp.le (hpos (m + 1) (by omega)).le, (isHomomorphic_iff.mp hψ).2.2 _ _
        (Int.lt_toNat.mpr hfp) (Int.lt_toNat.mpr (hpos (m + 1) (by omega)))]

/-- Composing a positive sequence binomid at level $c$ with a homomorphic sequence
$\psi : \mathbb{N} \to \mathbb{Z}$ preserves binomidity at level $c$. -/
theorem IsHomomorphic.comp_isBinomidAtLevel {ψ : ℕ → ℤ} (hψ : IsHomomorphic ψ) {f : ℕ → ℤ}
    {c : ℕ} (hf : IsBinomidAtLevel f c) (hpos : ∀ n, 1 ≤ n → 0 < f n) :
    IsBinomidAtLevel (fun n ↦ ψ (f n).toNat) c := by
  have hfnz := isNeverZero_of_isBinomidAtLevel hf
  have hfp : ∀ m, 0 < binomidFactorial f m := fun m ↦ by
    rw [binomidFactorial_eq_prod_range]; exact Finset.prod_pos fun j _ ↦ hpos (j + 1) (by omega)
  obtain ⟨G, hG_bin, hG⟩ := colSeq_binomid_witness hf
  have hGp : ∀ N, 1 ≤ N → 0 < G N := fun N hN ↦ Int.cast_pos.mp <| by
    have hq := hG N hN; rw [colSeq_apply, binomidCoeff_of_le (by omega : c ≤ N + c - 1)] at hq
    rw [← hq]; exact div_pos (Int.cast_pos.mpr (hfp _))
      (mul_pos (Int.cast_pos.mpr (hfp _)) (Int.cast_pos.mpr (hfp _)))
  have hψnz : IsNeverZero (fun n ↦ ψ (f n).toNat) := isNeverZero_iff.mpr fun n hn ↦
    (isHomomorphic_iff.mp hψ).1 _ (Int.lt_toNat.mpr (hpos n hn))
  have hcomp : ∀ N, 1 ≤ N → colSeq (fun n ↦ ψ (f n).toNat) c N = (ψ (G N).toNat : ℚ) :=
    fun N hN ↦ by
      have hmulN : (binomidFactorial f (N + c - 1)).toNat =
          (G N).toNat * ((binomidFactorial f c).toNat * (binomidFactorial f (N - 1)).toNat) := by
        rw [binomidFactorial_eq_mul_of_colSeq hfnz hN (hG N hN),
          Int.toNat_mul (hGp N hN).le (mul_pos (hfp c) (hfp (N - 1))).le,
          Int.toNat_mul (hfp c).le (hfp (N - 1)).le]
      have hden : (binomidFactorial (fun n ↦ ψ (f n).toNat) c : ℚ) *
          (binomidFactorial (fun n ↦ ψ (f n).toNat) (N - 1) : ℚ) ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (hψnz.binomidFactorial_ne_zero c))
          (Int.cast_ne_zero.mpr (hψnz.binomidFactorial_ne_zero _))
      have hmul := (isHomomorphic_iff.mp hψ).2.2
      rw [colSeq_apply, binomidCoeff_of_le (by omega : c ≤ N + c - 1),
        show N + c - 1 - c = N - 1 by omega, binomidFactorial_hom hψ hpos,
        binomidFactorial_hom hψ hpos, binomidFactorial_hom hψ hpos, hmulN,
        hmul _ _ (Int.lt_toNat.mpr (hGp N hN))
          (Nat.mul_pos (Int.lt_toNat.mpr (hfp c)) (Int.lt_toNat.mpr (hfp (N - 1)))),
        hmul _ _ (Int.lt_toNat.mpr (hfp c)) (Int.lt_toNat.mpr (hfp (N - 1)))]
      push_cast; rw [← binomidFactorial_hom hψ hpos c, ← binomidFactorial_hom hψ hpos (N - 1),
        mul_div_cancel_right₀ _ hden]
  rw [isBinomidAtLevel_iff, isIntBinomidQ_congr hcomp, isIntBinomidQ_intCast_iff]
  exact hψ.comp_isBinomid hG_bin hGp

/-! ### Additive ($p$-adic) reformulations -/

private theorem padicValInt_prod_eq_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ) (p : ℕ)
    [Fact p.Prime] (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValInt p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValInt p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ≠ 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValInt.mul
      (hg a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hgs), ih hgs]

private theorem int_pow_dvd_pow_iff {c : ℤ} (hc : 1 < c) {a b : ℕ} :
    c ^ a ∣ c ^ b ↔ a ≤ b := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow]
  exact Nat.pow_dvd_pow_iff_le_right (by omega)

/-- Additive prime-by-prime criterion: a never-zero integer sequence $a$ is binomid if and only
if $(p^{v_p(a_n)})$ is binomid for every prime $p$. -/
theorem isBinomid_iff_forall_prime_padicVal {a : ℕ → ℤ} (ha : IsNeverZero a) :
    IsBinomid a ↔ ∀ p : ℕ, p.Prime → IsBinomid (fun n ↦ (p : ℤ) ^ padicValInt p (a n)) := by
  rw [isBinomid_iff_dvd]
  have hpbin : ∀ p : ℕ, p.Prime → (IsBinomid (fun n ↦ (p : ℤ) ^ padicValInt p (a n)) ↔
      ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
        ∑ i ∈ Finset.Icc 1 k, padicValInt p (a i) ≤
          ∑ i ∈ Finset.Icc 1 k, padicValInt p (a (m + i))) := fun p hp ↦ by
    rw [isBinomid_iff_dvd]
    have hnz : IsNeverZero (fun n ↦ (p : ℤ) ^ padicValInt p (a n)) :=
      isNeverZero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hlt : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
    refine ⟨fun h m k hm hk ↦ ?_, fun h ↦ ⟨hnz, fun m k hm hk ↦ ?_⟩⟩
    · simpa only [Finset.prod_pow_eq_pow_sum, int_pow_dvd_pow_iff hlt] using h.2 m k hm hk
    · simpa only [Finset.prod_pow_eq_pow_sum, int_pow_dvd_pow_iff hlt] using h m k hm hk
  constructor
  · intro h p hp; rw [hpbin p hp]; intro m k hm hk; have : Fact p.Prime := ⟨hp⟩
    have hB : ∀ i ∈ Finset.Icc 1 k, a (m + i) ≠ 0 :=
      fun i hi ↦ ha.ne_zero (by have := (Finset.mem_Icc.mp hi).1; omega)
    rw [← padicValInt_prod_eq_sum _ _ p fun i hi ↦ ha.ne_zero (Finset.mem_Icc.mp hi).1,
      ← padicValInt_prod_eq_sum _ _ p hB]
    exact ((padicValInt_dvd_iff _ _).mp (dvd_trans (padicValInt_dvd _)
      (h.2 m k hm hk))).resolve_left (Finset.prod_ne_zero_iff.mpr hB)
  · intro h; refine ⟨ha, fun m k hm hk ↦ ?_⟩
    have hA : ∀ i ∈ Finset.Icc 1 k, a i ≠ 0 := fun i hi ↦ ha.ne_zero (Finset.mem_Icc.mp hi).1
    have hB : ∀ i ∈ Finset.Icc 1 k, a (m + i) ≠ 0 :=
      fun i hi ↦ ha.ne_zero (by have := (Finset.mem_Icc.mp hi).1; omega)
    rw [← Int.natAbs_dvd_natAbs, ← Nat.factorization_le_iff_dvd
      (Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hA))
      (Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hB))]
    intro p; by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      have hle := (hpbin p hp).mp (h p hp) m k hm hk
      rw [← padicValInt_prod_eq_sum _ _ p hA, ← padicValInt_prod_eq_sum _ _ p hB] at hle
      dsimp only [padicValInt] at hle; simpa only [Nat.factorization_def _ hp] using hle
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Partial sum $s_b(n) = \sum_{i=1}^n b_i$. -/
def partialSum (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, b i
/-- Unfolding equality for `partialSum`. -/
theorem partialSum_def (b : ℕ → ℕ) (n : ℕ) : partialSum b n = ∑ i ∈ Finset.Icc 1 n, b i := by rfl
/-- Evaluation of `partialSum`. -/
theorem partialSum_apply (b : ℕ → ℕ) (n : ℕ) :
    partialSum b n = ∑ i ∈ Finset.Icc 1 n, b i := by rfl
/-- Base case $s_b(0) = 0$. -/
@[simp, grind =] theorem partialSum_zero (b : ℕ → ℕ) : partialSum b 0 = 0 := by
  simp [partialSum_apply]

/-- Recurrence $s_b(n + 1) = s_b(n) + b(n + 1)$. -/
@[simp, grind =] theorem partialSum_succ (b : ℕ → ℕ) (n : ℕ) :
    partialSum b (n + 1) = partialSum b n + b (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [partialSum_apply, partialSum_apply, hIcc, Finset.sum_insert (by simp), add_comm]

/-- Exponential factorial formula $\langle n \rangle_{c^{b(\cdot)}}! = c^{s_b(n)}$. -/
theorem binomidFactorial_pow_eq_pow_partialSum (c : ℤ) (b : ℕ → ℕ) (n : ℕ) :
    binomidFactorial (fun i ↦ c ^ b i) n = c ^ partialSum b n := by
  induction n with
  | zero => simp
  | succ n ih => rw [binomidFactorial_succ, ih, partialSum_succ, pow_add]

/-- Additive superadditivity criterion: for $c > 1$, $(c^{b_n})$ is binomid iff
$s_b(m) + s_b(n) \le s_b(m + n)$ for all $m, n \ge 1$. -/
theorem isBinomid_pow_iff_partialSum {c : ℤ} (hc : 1 < c) (b : ℕ → ℕ) :
    IsBinomid (fun n ↦ c ^ b n) ↔
      ∀ m n, 1 ≤ m → 1 ≤ n → partialSum b m + partialSum b n ≤ partialSum b (m + n) := by
  rw [isBinomid_iff_factorial_dvd]
  have hnz : IsNeverZero (fun n ↦ c ^ b n) :=
    isNeverZero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by omega)
  simp only [binomidFactorial_pow_eq_pow_partialSum, ← pow_add, int_pow_dvd_pow_iff hc]
  refine ⟨fun ⟨_, h⟩ m n _ _ ↦ by
      have h' := h (m + n) m (Nat.le_add_right m n); rwa [Nat.add_sub_cancel_left] at h',
    fun h ↦ ⟨hnz, fun n k hk ↦ ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  rcases eq_or_ne k n with rfl | _; · simp
  simpa only [Nat.add_sub_of_le hk] using h k (n - k) (Nat.one_le_iff_ne_zero.mpr hk0) (by omega)

/-! ### Level-2 counterexamples -/

/-- Value $\binom{4}{2}_{C_2(T)} = 500 / 3$ showing column 2 of $\Delta(T)$ is not binomid. -/
theorem binomidCoeffQ_colSeq_triangularSeq_two_four_two :
    binomidCoeffQ (colSeq triangularSeq 2) 4 2 = 500 / 3 := by
  have h2 : binomidCoeff triangularSeq 2 2 = 1 :=
    binomidCoeff_self ((isBinomid_iff.mp isBinomid_triangularSeq).1.upTo 2)
  rw [binomidCoeffQ_of_le (by norm_num : 2 ≤ 4)]
  simp only [binomidFactorialQ_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    colSeq_apply]
  rw [h2, binomidCoeff_triangularSeq_three_two, binomidCoeff_triangularSeq_four_two,
    binomidCoeff_triangularSeq_five_two]; norm_num

/-- The triangular-number sequence $T$ is binomid at level 1 but not at level 2. -/
theorem not_isBinomidAtLevel_two_triangularSeq : ¬ IsBinomidAtLevel triangularSeq 2 := by
  intro h; rw [isBinomidAtLevel_iff, isIntBinomidQ_iff] at h
  obtain ⟨z, hz⟩ := h.2 4 2 (by norm_num)
  rw [binomidCoeffQ_colSeq_triangularSeq_two_four_two] at hz
  have : (500 : ℤ) = 3 * z := Int.cast_injective (α := ℚ) (by push_cast; linarith)
  omega

/-- Exponent sequence $a = (0, 2, 4, 1, 3, 1, 4, 4, 4, \dots)$. -/
def exLevel2Exp (n : ℕ) : ℕ :=
  match n with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 1 | 5 => 3 | 6 => 1 | _ => 4
/-- Unfolding equality for `exLevel2Exp`. -/
theorem exLevel2Exp_def (n : ℕ) : exLevel2Exp n =
    match n with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 1 | 5 => 3 | 6 => 1 | _ => 4 := by rfl
/-- Evaluation of `exLevel2Exp`. -/
@[simp, grind =] theorem exLevel2Exp_apply (n : ℕ) : exLevel2Exp n =
    match n with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 1 | 5 => 3 | 6 => 1 | _ => 4 := by rfl

/-- Counterexample sequence $f_n = 2^{a_n}$ which is binomid at level 2 but not at level 1. -/
def exLevel2Seq (n : ℕ) : ℤ := (2 : ℤ) ^ exLevel2Exp n
/-- Unfolding equality for `exLevel2Seq`. -/
theorem exLevel2Seq_def (n : ℕ) : exLevel2Seq n = (2 : ℤ) ^ exLevel2Exp n := by rfl
/-- Evaluation of `exLevel2Seq`. -/
@[simp, grind =] theorem exLevel2Seq_apply (n : ℕ) : exLevel2Seq n = (2 : ℤ) ^ exLevel2Exp n := by
  rfl

/-- Exact value $\binom{6}{3}_f = 1/2$ for `exLevel2Seq`. -/
theorem binomidCoeff_exLevel2Seq_six_three : binomidCoeff exLevel2Seq 6 3 = 1 / 2 := by
  rw [binomidCoeff_of_le (by norm_num : 3 ≤ 6)]
  norm_num [binomidFactorial_succ, exLevel2Seq_apply, exLevel2Exp_apply]

/-- `exLevel2Seq` is not binomid at level 1, since $\binom{6}{3}_f = 1/2 \notin \mathbb{Z}$. -/
theorem not_isBinomid_exLevel2Seq : ¬ IsBinomid exLevel2Seq := by
  intro h; rw [isBinomid_iff] at h; obtain ⟨z, hz⟩ := h.2 6 3 (by norm_num)
  rw [binomidCoeff_exLevel2Seq_six_three] at hz
  have : (1 : ℤ) = 2 * z := Int.cast_injective (α := ℚ) (by push_cast; linarith)
  omega

private def exLevel2ColExp (n : ℕ) : ℕ :=
  match n with | 0 => 0 | 1 => 0 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 3 | _ => 6

private theorem colSeq_exLevel2Seq_two (n : ℕ) (hn : 1 ≤ n) :
    colSeq exLevel2Seq 2 n = (((2 : ℤ) ^ exLevel2ColExp n : ℤ) : ℚ) := by
  have hnz : IsNeverZero exLevel2Seq := isNeverZero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num)
  have hexp : exLevel2Exp (n + 1) + exLevel2Exp n = exLevel2ColExp n + 2 := by
    rcases n with _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | simp [exLevel2Exp_apply, exLevel2ColExp]
  have hfac2 : (binomidFactorial exLevel2Seq 2 : ℚ) = 4 := by
    norm_num [binomidFactorial_succ, exLevel2Seq_apply, exLevel2Exp_apply]
  rw [colSeq_apply, show n + 2 - 1 = n + 1 by omega,
    binomidCoeff_eq_prod_div (by omega : 2 ≤ n + 1) (hnz.upTo _),
    show n + 1 - 2 = n - 1 by omega, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide), show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
    hfac2]
  simp only [exLevel2Seq_apply]; push_cast
  rw [← pow_add, add_comm (exLevel2Exp n), hexp, pow_add]; norm_num

private theorem partialSum_exLevel2ColExp_eq (n : ℕ) :
    partialSum exLevel2ColExp n = if n ≤ 6 then match n with
        | 0 => 0 | 1 => 0 | 2 => 4 | 3 => 7 | 4 => 9 | 5 => 11 | _ => 14
      else 6 * n - 22 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [partialSum_succ, ih]; rcases m with _ | _ | _ | _ | _ | _ | _ | k
    all_goals simp [exLevel2ColExp]
    split_ifs <;> omega

/-- `exLevel2Seq` is binomid at level 2. -/
theorem isBinomidAtLevel_two_exLevel2Seq : IsBinomidAtLevel exLevel2Seq 2 := by
  rw [isBinomidAtLevel_iff, isIntBinomidQ_congr colSeq_exLevel2Seq_two,
    isIntBinomidQ_intCast_iff (f := fun n ↦ (2 : ℤ) ^ exLevel2ColExp n),
    isBinomid_pow_iff_partialSum (by norm_num : (1 : ℤ) < 2)]
  intro m n hm hn; wlog hmn : m ≤ n
  · rw [add_comm (partialSum _ m), add_comm m n]; exact this n m hn hm (le_of_not_ge hmn)
  by_cases hn6 : n ≤ 6
  · have hm6 : m ≤ 6 := hmn.trans hn6
    interval_cases m <;> interval_cases n <;>
      simp only [partialSum_exLevel2ColExp_eq] <;> norm_num
  · have hle : partialSum exLevel2ColExp m ≤ 6 * m := by
      rw [partialSum_exLevel2ColExp_eq]; split_ifs <;> [interval_cases m <;> norm_num; omega]
    simp only [partialSum_exLevel2ColExp_eq, hn6, show ¬ (m + n ≤ 6) by omega, ↓reduceIte]
      at hle ⊢; omega

end Papers.arxiv_2302_02243
