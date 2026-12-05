module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Yuka Machino, Pedro
   Soto, "Near-Optimal Fault Tolerance for Efficient Batch Matrix Multiplication via an Additive
   Combinatorics Lens", arXiv:2312.16460, https://arxiv.org/abs/2312.16460. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2312_16460.UpperBound

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoding Complexity of Rook Codes and Comparison with LCC / CSA

This file formalizes Section 5 (`appx:parr_and_comp` and `appx:rook`, `main.tex:424-525`) of
arXiv:2312.16460, covering:
1. Addition chains (`IsAddChain`) and multiplicative straight-line programs (`MulSLP`) defining
   `δ(P, Q)` (`rookDelta`), the minimum number of scalar multiplications needed to compute all
   gap powers `{x^{p_i - p_{i-1}}} ∪ {x^{q_i - q_{i-1}}}`.
2. Lemma 5.1 (`lemma:rook_comp`, `main.tex:482-491`): Horner-rule local matrix encoding using at
   most `δ(P, Q) + (χ + υ) * ζ * n` scalar multiplications.
3. Lemma 5.2 (`main.tex:494-524`): `δ(P, Q) = O(n * √(log n))` for the Behrend Rook Code
   construction `(behrendRookP n, behrendRookP n)`.
4. Algebraic correctness of Lagrange Coded Computation (LCC, `main.tex:428-429`) and Cross
   Subspace Alignment (CSA, `main.tex:431-443`).

## Main definitions

* `Papers.arxiv_2312_16460.IsAddChain`: Addition-chain trace from `[1, 0]` where each step adds
  two previously computed exponents.
* `Papers.arxiv_2312_16460.MulSLP`: Multiplicative straight-line trace in any monoid `R`.
* `Papers.arxiv_2312_16460.rookDelta`: Minimum number of multiplications `δ(P, Q)` to compute
  all gap powers of `(p, q)`.
* `Papers.arxiv_2312_16460.hornerMatrixEval`: Horner-rule evaluation of `∑ i, x^{p_i} • A_i`.

## Main results

* `Papers.arxiv_2312_16460.rook_encoding_mults_le`: Lemma 5.1 (`lemma:rook_comp`,
  `main.tex:482-491`).
* `Papers.arxiv_2312_16460.behrend_rookDelta_isBigO`: Lemma 5.2 (`main.tex:494-496`), proving
  `δ(P_n, Q_n) = O(n * √(log n))`.
* `Papers.arxiv_2312_16460.lccEncodeMatrixPoly_mul_eval` and
  `Papers.arxiv_2312_16460.lccEncodeMatrixPoly_mul_natDegree_le`: LCC recovery threshold
  `≤ 2n - 1` (`main.tex:429`).
* `Papers.arxiv_2312_16460.csa_product_decomposition`: CSA rational product decomposition
  (`main.tex:437`).
-/

public section

open Asymptotics Filter Finset Polynomial Real
open scoped Pointwise

namespace Papers.arxiv_2312_16460

/-! ### Addition chains, multiplicative straight-line programs, and `δ(P, Q)` -/

/-- An addition-chain trace (stored newest-first) starting from `[1, 0]` (representing `x^1 = x`
and `x^0 = 1`), where each prepended entry is the sum of two earlier entries. -/
inductive IsAddChain : List ℕ → Prop
  | init : IsAddChain [1, 0]
  | step {L : List ℕ} {a b : ℕ} :
      IsAddChain L → a ∈ L → b ∈ L → IsAddChain ((a + b) :: L)

/-- A multiplicative straight-line evaluation trace in any monoid `R` starting from `[x, 1]`,
where each step multiplies two previously computed values. -/
inductive MulSLP (R : Type*) [Mul R] [One R] (x : R) : List R → Prop
  | init : MulSLP R x [x, 1]
  | step {T : List R} {u v : R} :
      MulSLP R x T → u ∈ T → v ∈ T → MulSLP R x ((u * v) :: T)

/-- Every valid addition chain has length at least `2`. -/
theorem IsAddChain.two_le_length {L : List ℕ} (h : IsAddChain L) : 2 ≤ L.length := by
  induction h with
  | init => simp
  | step _ _ _ ih => simp; omega

/-- Every valid addition chain contains `0` and `1`. -/
theorem IsAddChain.zero_mem {L : List ℕ} (h : IsAddChain L) : 0 ∈ L := by
  induction h with
  | init => simp
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Every valid addition chain contains `1`. -/
theorem IsAddChain.one_mem {L : List ℕ} (h : IsAddChain L) : 1 ∈ L := by
  induction h with
  | init => simp
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Semantic execution of an addition chain as a genuine multiplicative straight-line program
over any monoid `R`, computing `x ^ e` for every `e ∈ L` in `L.length - 2` multiplications. -/
theorem IsAddChain.mulSLP {R : Type*} [Monoid R] (x : R) {L : List ℕ} (h : IsAddChain L) :
    MulSLP R x (L.map (fun e ↦ x ^ e)) := by
  induction h with
  | init =>
    simpa using (MulSLP.init (R := R) (x := x))
  | @step L a b _ ha hb ih =>
    have hpow : x ^ (a + b) = x ^ a * x ^ b := pow_add x a b
    rw [List.map_cons, hpow]
    exact MulSLP.step ih (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)

private lemma addChain_append_mults {L : List ℕ} (hL : IsAddChain L) {m : ℕ} (hm : m ∈ L)
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ L' : List ℕ, IsAddChain L' ∧ (∀ x ∈ L, x ∈ L') ∧
      L'.length = L.length + (B - 1) ∧ ∀ r ≤ B, r * m ∈ L' := by
  induction B, hB using Nat.le_induction with
  | base =>
    refine ⟨L, hL, fun _ hx ↦ hx, by simp, fun r hr ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa using hL.zero_mem
    · have : r = 1 := by omega
      subst this; simpa using hm
  | succ k hk ih =>
    obtain ⟨L₁, hL₁, hsub, hlen, hmults⟩ := ih
    have hkm : k * m ∈ L₁ := hmults k le_rfl
    have hm' : m ∈ L₁ := hsub m hm
    refine ⟨(k * m + m) :: L₁, IsAddChain.step hL₁ hkm hm',
      fun x hx ↦ List.mem_cons_of_mem _ (hsub x hx), ?_, fun r hr ↦ ?_⟩
    · simp only [List.length_cons, hlen]; omega
    · rcases eq_or_lt_of_le hr with rfl | hlt
      · rw [Nat.succ_mul]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmults r (Nat.lt_succ_iff.mp hlt))

private lemma addChain_base_table {B : ℕ} (hB : 2 ≤ B) (ℓ : ℕ) :
    ∃ L : List ℕ, IsAddChain L ∧ L.length - 2 = ℓ * (B - 1) ∧
      B ^ ℓ ∈ L ∧ ∀ i < ℓ, ∀ r < B, r * B ^ i ∈ L := by
  induction ℓ with
  | zero =>
    exact ⟨[1, 0], IsAddChain.init, by simp, by simp, fun i hi ↦ by omega⟩
  | succ m ih =>
    obtain ⟨L, hL, hlen, hpow, htab⟩ := ih
    obtain ⟨L', hL', hsub, hlen', hmults⟩ := addChain_append_mults hL hpow B (by omega)
    have h2le : 2 ≤ L.length := hL.two_le_length
    refine ⟨L', hL', ?_, ?_, fun i hi r hr ↦ ?_⟩
    · rw [hlen']; rw [Nat.succ_mul]; omega
    · have hBm := hmults B le_rfl
      rwa [← pow_succ'] at hBm
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · exact hmults r hr.le
      · exact hsub _ (htab i hlt r hr)

private lemma addChain_add_base_repr {L : List ℕ} (hL : IsAddChain L) {B ℓ : ℕ} (hB : 2 ≤ B)
    (htab : ∀ i < ℓ, ∀ r < B, r * B ^ i ∈ L) (e : ℕ) (he : e < B ^ ℓ) :
    ∃ L' : List ℕ, IsAddChain L' ∧ (∀ x ∈ L, x ∈ L') ∧ L'.length ≤ L.length + ℓ ∧ e ∈ L' := by
  suffices ∀ k ≤ ℓ, ∀ x < B ^ k,
      ∃ L' : List ℕ, IsAddChain L' ∧ (∀ y ∈ L, y ∈ L') ∧ L'.length ≤ L.length + k ∧ x ∈ L' by
    exact this ℓ le_rfl e he
  intro k hk
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hx)
    subst hx0
    exact ⟨L, hL, fun _ hy ↦ hy, by simp, hL.zero_mem⟩
  | succ m ih =>
    intro x hx
    have hBpos : 0 < B ^ m := pow_pos (by omega) m
    have hq_lt : x / B ^ m < B := by
      rw [Nat.div_lt_iff_lt_mul hBpos]
      rwa [pow_succ'] at hx
    have hr_lt : x % B ^ m < B ^ m := Nat.mod_lt x hBpos
    obtain ⟨L₁, hL₁, hsub, hlen, hrmem⟩ := ih (by omega) (x % B ^ m) hr_lt
    have hqmem : (x / B ^ m) * B ^ m ∈ L₁ := hsub _ (htab m (by omega) (x / B ^ m) hq_lt)
    have hdecomp : (x / B ^ m) * B ^ m + x % B ^ m = x := by
      simpa [mul_comm] using Nat.div_add_mod x (B ^ m)
    refine ⟨((x / B ^ m) * B ^ m + x % B ^ m) :: L₁, IsAddChain.step hL₁ hqmem hrmem,
      fun y hy ↦ List.mem_cons_of_mem _ (hsub y hy), ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · rw [hdecomp]; exact List.mem_cons_self

private lemma exists_addChain_finset_le {B ℓ : ℕ} (hB : 2 ≤ B) {S : Finset ℕ}
    (hS : ∀ e ∈ S, e < B ^ ℓ) :
    ∃ L : List ℕ, IsAddChain L ∧ L.length - 2 ≤ ℓ * (B - 1) + S.card * ℓ ∧ ∀ e ∈ S, e ∈ L := by
  classical
  obtain ⟨L₀, hL₀, hlen₀, -, htab₀⟩ := addChain_base_table hB ℓ
  have h2₀ : 2 ≤ L₀.length := hL₀.two_le_length
  suffices ∀ T : Finset ℕ, (∀ e ∈ T, e < B ^ ℓ) →
      ∃ L : List ℕ, IsAddChain L ∧ (∀ x ∈ L₀, x ∈ L) ∧
        L.length ≤ L₀.length + T.card * ℓ ∧ ∀ e ∈ T, e ∈ L by
    obtain ⟨L, hL, -, hlen, hcov⟩ := this S hS
    refine ⟨L, hL, ?_, hcov⟩
    omega
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨L₀, hL₀, fun _ hx ↦ hx, by simp, fun _ he ↦ by simp at he⟩
  | insert a T ha ih =>
    intro hT
    obtain ⟨L₁, hL₁, hsub₁, hlen₁, hcov₁⟩ := ih fun e he ↦ hT e (Finset.mem_insert_of_mem he)
    have ha_lt : a < B ^ ℓ := hT a (Finset.mem_insert_self a T)
    obtain ⟨L₂, hL₂, hsub₂, hlen₂, hamem⟩ :=
      addChain_add_base_repr hL₁ hB (fun i hi r hr ↦ hsub₁ _ (htab₀ i hi r hr)) a ha_lt
    refine ⟨L₂, hL₂, fun x hx ↦ hsub₂ _ (hsub₁ x hx), ?_, fun e he ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
      omega
    · rw [Finset.mem_insert] at he
      rcases he with rfl | heT
      · exact hamem
      · exact hsub₂ _ (hcov₁ e heT)

/-- Minimum number of scalar multiplications needed to compute `{x^e | e ∈ S}` from `{1, x}`
via an addition chain. -/
noncomputable def minPowMults (S : Finset ℕ) : ℕ :=
  sInf { m : ℕ | ∃ L : List ℕ, IsAddChain L ∧ L.length - 2 = m ∧ ∀ e ∈ S, e ∈ L }

private lemma minPowMults_nonempty (S : Finset ℕ) :
    { m : ℕ | ∃ L : List ℕ, IsAddChain L ∧ L.length - 2 = m ∧ ∀ e ∈ S, e ∈ L }.Nonempty := by
  let ℓ : ℕ := S.sup id + 1
  have hS : ∀ e ∈ S, e < 2 ^ ℓ := by
    intro e he
    have hle : e ≤ S.sup id := Finset.le_sup (f := id) he
    have hpow : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
    omega
  obtain ⟨L, hL, -, hcov⟩ := exists_addChain_finset_le (B := 2) (ℓ := ℓ) le_rfl hS
  exact ⟨L.length - 2, L, hL, rfl, hcov⟩

/-- The minimum `minPowMults S` is realized by an explicit valid addition chain covering `S`. -/
theorem exists_addChain_minPowMults (S : Finset ℕ) :
    ∃ L : List ℕ, IsAddChain L ∧ L.length - 2 = minPowMults S ∧ ∀ e ∈ S, e ∈ L :=
  Nat.sInf_mem (minPowMults_nonempty S)

/-- Base-`B` upper bound on `minPowMults S` (`main.tex:516-523`): if every exponent in `S` is
strictly below `B ^ ℓ` (with `B ≥ 2`), then `minPowMults S ≤ ℓ * (B - 1) + #S * ℓ`. -/
theorem minPowMults_le_of_lt_pow {B ℓ : ℕ} (hB : 2 ≤ B) {S : Finset ℕ}
    (hS : ∀ e ∈ S, e < B ^ ℓ) :
    minPowMults S ≤ ℓ * (B - 1) + S.card * ℓ := by
  obtain ⟨L, hL, hlen, hcov⟩ := exists_addChain_finset_le hB hS
  have hmem : L.length - 2 ∈
      { m : ℕ | ∃ L' : List ℕ, IsAddChain L' ∧ L'.length - 2 = m ∧ ∀ e ∈ S, e ∈ L' } :=
    ⟨L, hL, rfl, hcov⟩
  exact (Nat.sInf_le hmem).trans hlen

/-- Successive exponent gap `p_i - p_{i-1}` with convention `p_{-1} = 0` (`main.tex:484`). -/
def gapExp {n : ℕ} (p : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.val = 0 then p i else p i - p ⟨i.val - 1, by omega⟩

/-- Set of all gap exponents `{p_i - p_{i-1} | i ∈ [n]}` (`main.tex:484`). -/
def gapExponents {n : ℕ} (p : Fin n → ℕ) : Finset ℕ :=
  Finset.univ.image (gapExp p)

/-- `δ(P, Q)` (`lemma:rook_comp`, `main.tex:483-484`): minimum number of multiplications needed
to compute `{x^{p_i - p_{i-1}}}_{i ∈ [n]} ∪ {x^{q_i - q_{i-1}}}_{i ∈ [n]}`. -/
noncomputable def rookDelta {n : ℕ} (p q : Fin n → ℕ) : ℕ :=
  minPowMults (gapExponents p ∪ gapExponents q)

/-! ### Horner evaluation and Lemma 5.1 (`lemma:rook_comp`, `main.tex:482-491`) -/

section Horner

variable {R : Type*} [CommSemiring R]

/-- Recursive Horner matrix evaluation (`main.tex:489-490`): given gap powers
`c k = x^{p_k - p_{k-1}}`, evaluates `∑_{j ≥ k} x^{p_j - p_{k-1}} • A_j` using `n - k`
scalar-matrix multiplications (`χ * ζ` scalar multiplications per step). -/
def hornerMatrixAux {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    (c : Fin n → R) (k : ℕ) : Matrix (Fin χ) (Fin ζ) R :=
  if h : k < n then
    c ⟨k, h⟩ • (A ⟨k, h⟩ + hornerMatrixAux A c (k + 1))
  else 0
termination_by n - k

/-- Horner evaluation of the Rook Code matrix polynomial `Ã(x)` (`main.tex:488-490`). -/
def hornerMatrixEval {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    (p : Fin n → ℕ) (x : R) : Matrix (Fin χ) (Fin ζ) R :=
  hornerMatrixAux A (fun i ↦ x ^ gapExp p i) 0

/-- Exact scalar-multiplication count of `hornerMatrixAux` on `χ × ζ` matrices from step `k`. -/
def hornerMatrixAuxMults (n χ ζ k : ℕ) : ℕ :=
  if k < n then χ * ζ + hornerMatrixAuxMults n χ ζ (k + 1) else 0
termination_by n - k

private lemma hornerMatrixAuxMults_eq (n χ ζ k : ℕ) :
    hornerMatrixAuxMults n χ ζ k = χ * ζ * (n - k) := by
  unfold hornerMatrixAuxMults
  split_ifs with h
  · rw [hornerMatrixAuxMults_eq n χ ζ (k + 1)]
    have hsub : n - k = 1 + (n - (k + 1)) := by omega
    rw [hsub, mul_add, mul_one]
  · have hsub : n - k = 0 := by omega
    rw [hsub, mul_zero]
termination_by n - k

/-- `hornerMatrixEval` performs exactly `χ * ζ * n` scalar multiplications. -/
theorem hornerMatrixEval_mults (n χ ζ : ℕ) :
    hornerMatrixAuxMults n χ ζ 0 = χ * ζ * n := by
  simpa using hornerMatrixAuxMults_eq n χ ζ 0

private lemma hornerMatrixAux_correct {n χ ζ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) R) {p : Fin n → ℕ} (hp : Monotone p) (x : R)
    (k : ℕ) (hk : k ≤ n) :
    hornerMatrixAux A (fun i ↦ x ^ gapExp p i) k =
      ∑ j : Fin n,
        if k ≤ j.val then
          (x ^ (p j - if hk0 : k = 0 then 0 else p ⟨k - 1, by omega⟩)) • A j
        else 0 := by
  unfold hornerMatrixAux
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceDIte]
    rw [hornerMatrixAux_correct A hp x (k + 1) (by omega), smul_add, Finset.smul_sum]
    have hgap : gapExp p ⟨k, hkn⟩ =
        p ⟨k, hkn⟩ - if hk0 : k = 0 then 0 else p ⟨k - 1, by omega⟩ := by
      unfold gapExp
      split_ifs with h0
      · simp
      · rfl
    have hprev_le : (if hk0 : k = 0 then 0 else p ⟨k - 1, by omega⟩) ≤ p ⟨k, hkn⟩ := by
      split_ifs with h0
      · exact Nat.zero_le _
      · exact hp (show (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k, hkn⟩ by simp [Fin.le_def])
    have hsplit : ∀ j : Fin n,
        (if k ≤ j.val then
          (x ^ (p j - if hk0 : k = 0 then 0 else p ⟨k - 1, by omega⟩)) • A j else 0) =
        (if j = ⟨k, hkn⟩ then (x ^ gapExp p ⟨k, hkn⟩) • A ⟨k, hkn⟩ else 0) +
        (x ^ gapExp p ⟨k, hkn⟩) •
          (if k + 1 ≤ j.val then
            (x ^ (p j - if hk1 : k + 1 = 0 then 0 else p ⟨k + 1 - 1, by omega⟩)) • A j
          else 0) := by
      intro j
      by_cases hjk : j = ⟨k, hkn⟩
      · subst hjk
        simp [hgap]
      · have hne : j.val ≠ k := fun hv ↦ hjk (Fin.ext hv)
        by_cases hle : k ≤ j.val
        · have hle1 : k + 1 ≤ j.val := by omega
          have hpk_le : p ⟨k, hkn⟩ ≤ p j :=
            hp (show (⟨k, hkn⟩ : Fin n) ≤ j by simp [Fin.le_def]; omega)
          have hexp : gapExp p ⟨k, hkn⟩ + (p j - p ⟨k, hkn⟩) =
              p j - if hk0 : k = 0 then 0 else p ⟨k - 1, by omega⟩ := by
            rw [hgap]
            omega
          simp only [hle, ↓reduceIte, hjk, hle1, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel, zero_add, smul_smul, ← pow_add, hexp]
        · have hnot1 : ¬ (k + 1 ≤ j.val) := by omega
          simp [hle, hjk, hnot1]
    calc
      (x ^ gapExp p ⟨k, hkn⟩) • A ⟨k, hkn⟩ +
          ∑ j : Fin n, (x ^ gapExp p ⟨k, hkn⟩) •
            (if k + 1 ≤ j.val then
              (x ^ (p j - if hk1 : k + 1 = 0 then 0 else p ⟨k + 1 - 1, by omega⟩)) • A j
            else 0)
        = (∑ j : Fin n, if j = ⟨k, hkn⟩ then (x ^ gapExp p ⟨k, hkn⟩) • A ⟨k, hkn⟩ else 0) +
          ∑ j : Fin n, (x ^ gapExp p ⟨k, hkn⟩) •
            (if k + 1 ≤ j.val then
              (x ^ (p j - if hk1 : k + 1 = 0 then 0 else p ⟨k + 1 - 1, by omega⟩)) • A j
            else 0) := by simp
      _ = ∑ j : Fin n,
            ((if j = ⟨k, hkn⟩ then (x ^ gapExp p ⟨k, hkn⟩) • A ⟨k, hkn⟩ else 0) +
            (x ^ gapExp p ⟨k, hkn⟩) •
              (if k + 1 ≤ j.val then
                (x ^ (p j - if hk1 : k + 1 = 0 then 0 else p ⟨k + 1 - 1, by omega⟩)) • A j
              else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ j : Fin n,
            if k ≤ j.val then
              (x ^ (p j - if hk0 : k = 0 then 0 else p ⟨k - 1, by omega⟩)) • A j
            else 0 := Finset.sum_congr rfl fun j _ ↦ (hsplit j).symm
  · simp only [hkn, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (k ≤ j.val) := by omega
    simp [hnot]
termination_by n - k

/-- Correctness of Horner evaluation (`main.tex:488-490`): for any monotone exponent sequence `p`,
`hornerMatrixEval A p x` equals `∑ i, x^{p_i} • A_i`, i.e., entrywise evaluation of
`encodeMatrixPoly A p` at `x`. -/
theorem hornerMatrixEval_eq {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    {p : Fin n → ℕ} (hp : Monotone p) (x : R) :
    hornerMatrixEval A p x = ∑ i : Fin n, (x ^ p i) • A i := by
  unfold hornerMatrixEval
  rw [hornerMatrixAux_correct A hp x 0 (Nat.zero_le n)]
  simp

/-- Entrywise agreement of `hornerMatrixEval` with polynomial evaluation of `encodeMatrixPoly`. -/
theorem hornerMatrixEval_apply_eq_eval {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    {p : Fin n → ℕ} (hp : Monotone p) (x : R) (r : Fin χ) (c : Fin ζ) :
    hornerMatrixEval A p x r c = (encodeMatrixPoly A p r c).eval x := by
  rw [hornerMatrixEval_eq A hp x, encodeMatrixPoly_eval]

/-- Lemma 5.1 (`lemma:rook_comp`, `main.tex:482-491`): given strictly increasing exponent sequences
`p, q : Fin n → ℕ`, there exists a valid addition chain `L` computing all gap powers
`{x^{p_i - p_{i-1}}} ∪ {x^{q_i - q_{i-1}}}` in `δ(P, Q)` multiplications such that Horner's rule
computes both `Ã(x)` and `B̃(x)` accurately for all `A_i ∈ M_{χ × ζ}(R)`, `B_i ∈ M_{ζ × υ}(R)`,
and `x ∈ R`, using at most `δ(P, Q) + (χ + υ) * ζ * n` total scalar multiplications. -/
theorem rook_encoding_mults_le {n χ ζ υ : ℕ} {p q : Fin n → ℕ}
    (hp : StrictMono p) (hq : StrictMono q) :
    ∃ L : List ℕ, IsAddChain L ∧
      (∀ i : Fin n, gapExp p i ∈ L) ∧ (∀ j : Fin n, gapExp q j ∈ L) ∧
      (∀ (R : Type*) [CommSemiring R] (x : R)
        (A : Fin n → Matrix (Fin χ) (Fin ζ) R) (B : Fin n → Matrix (Fin ζ) (Fin υ) R),
        MulSLP R x (L.map (fun e ↦ x ^ e)) ∧
        (∀ r c, hornerMatrixEval A p x r c = (encodeMatrixPoly A p r c).eval x) ∧
        (∀ r c, hornerMatrixEval B q x r c = (encodeMatrixPoly B q r c).eval x)) ∧
      (L.length - 2) + hornerMatrixAuxMults n χ ζ 0 + hornerMatrixAuxMults n ζ υ 0 ≤
        rookDelta p q + (χ + υ) * ζ * n := by
  obtain ⟨L, hL, hlen, hcov⟩ := exists_addChain_minPowMults (gapExponents p ∪ gapExponents q)
  refine ⟨L, hL,
    fun i ↦ hcov _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    fun j ↦ hcov _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
    fun R _ x A B ↦ ⟨hL.mulSLP x,
      fun r c ↦ hornerMatrixEval_apply_eq_eval A hp.monotone x r c,
      fun r c ↦ hornerMatrixEval_apply_eq_eval B hq.monotone x r c⟩, ?_⟩
  rw [rookDelta, hlen, hornerMatrixEval_mults, hornerMatrixEval_mults]
  have heq : minPowMults (gapExponents p ∪ gapExponents q) + χ * ζ * n + ζ * υ * n =
      minPowMults (gapExponents p ∪ gapExponents q) + (χ + υ) * ζ * n := by ring
  exact heq.le

end Horner

/-! ### Lemma 5.2: `δ(P, Q) = O(n * √(log n))` for Behrend Rook Codes (`main.tex:494-524`) -/

/-- Explicit bound for Lemma 5.2 (`main.tex:494-524`): for all sufficiently large `n`
(`n ≥ max 2 (⌈exp 70⌉₊ + 1)`), the Behrend Rook Code satisfies
`δ(P_n, Q_n) ≤ 22 * n * √(log n)`. -/
theorem behrend_rookDelta_le {n : ℕ} (hn2 : 2 ≤ n) (hn70 : ⌈Real.exp 70⌉₊ + 1 ≤ n) :
    (rookDelta (behrendRookP n) (behrendRookP n) : ℝ) ≤ 22 * (n : ℝ) * √(Real.log n) := by
  set N := behrendTargetN n
  set ℓ := Behrend.nValue N
  set d := Behrend.dValue N
  have hN4096 : 4096 ≤ N := four_zero_nine_six_le_behrendTargetN hn2
  have hℓpos : 0 < ℓ := Behrend.nValue_pos (by omega)
  have hdpos : 0 < d := Behrend.dValue_pos (by omega)
  -- Step 1: Every gap exponent lies strictly below (2 * d - 1) ^ ℓ, and 2 ≤ 2 * d - 1.
  have hgap_lt : ∀ e ∈ gapExponents (behrendRookP n), e < (2 * d - 1) ^ ℓ := by
    intro e he
    rw [gapExponents, Finset.mem_image] at he
    obtain ⟨i, -, rfl⟩ := he
    have hpi : behrendRookP n i < (2 * d - 1) ^ ℓ :=
      lt_behrend_base_pow_of_mem hn2 (behrendRookP_mem n i)
    have hle : gapExp (behrendRookP n) i ≤ behrendRookP n i := by
      unfold gapExp
      split_ifs
      · exact le_rfl
      · exact Nat.sub_le _ _
    exact lt_of_le_of_lt hle hpi
  have hbase_ge2 : 2 ≤ 2 * d - 1 := by
    have hsub : behrendRookSet n ⊆ Finset.range ((2 * d - 1) ^ ℓ) := fun a ha ↦
      Finset.mem_range.mpr (lt_behrend_base_pow_of_mem hn2 ha)
    have hcard : n ≤ (2 * d - 1) ^ ℓ := by
      calc
        n = (behrendRookSet n).card := (card_behrendRookSet n).symm
        _ ≤ (Finset.range ((2 * d - 1) ^ ℓ)).card := Finset.card_le_card hsub
        _ = (2 * d - 1) ^ ℓ := Finset.card_range _
    by_contra hlt
    have hle1 : 2 * d - 1 ≤ 1 := by omega
    have hpow1 : (2 * d - 1) ^ ℓ ≤ 1 := by
      calc
        (2 * d - 1) ^ ℓ ≤ 1 ^ ℓ := Nat.pow_le_pow_left hle1 ℓ
        _ = 1 := one_pow ℓ
    omega
  -- Step 2: Apply base-(2d - 1) addition chain bound.
  have hdelta_nat : rookDelta (behrendRookP n) (behrendRookP n) ≤
      ℓ * (2 * d - 2) + n * ℓ := by
    unfold rookDelta
    rw [Finset.union_idempotent]
    have hcard_gap : (gapExponents (behrendRookP n)).card ≤ n := by
      calc
        (gapExponents (behrendRookP n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_image_le
        _ = n := Finset.card_fin n
    have h1 := minPowMults_le_of_lt_pow hbase_ge2 hgap_lt
    have h2 : 2 * d - 1 - 1 = 2 * d - 2 := by omega
    rw [h2] at h1
    exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right ℓ hcard_gap) _)
  -- Step 3: Bound ℓ ≤ 11 * √(log n) and 2 * d ≤ n.
  have hlogN_le : Real.log N ≤ 70 * Real.log n := log_behrendTargetN_le hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hhalf : (1 / 2 : ℝ) ≤ √(Real.log n) := by
    apply Real.le_sqrt_of_sq_le
    have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hle : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ 11 * √(Real.log n) := by
    have hceil : (ℓ : ℝ) < √(Real.log N) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hsqrtN : √(Real.log N) ≤ 9 * √(Real.log n) := by
      have hsq : (√(Real.log N)) ^ 2 ≤ (9 * √(Real.log n)) ^ 2 := by
        rw [Real.sq_sqrt hlogN_pos.le, mul_pow, Real.sq_sqrt hlogn_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ)), Real.sqrt_nonneg (Real.log (n : ℝ))]
    linarith
  have h2d_le : (2 * d : ℝ) ≤ (n : ℝ) := by
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hℓposR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓpos
    have hd_floor : (d : ℝ) ≤ (N : ℝ) ^ (ℓ : ℝ)⁻¹ / 2 :=
      Nat.floor_le (by positivity)
    have hℓ_ge : √(Real.log N) ≤ (ℓ : ℝ) := Nat.le_ceil _
    have hlog_div : Real.log N / (ℓ : ℝ) ≤ √(Real.log N) := by
      rw [div_le_iff₀ hℓposR]
      calc
        Real.log N = √(Real.log N) * √(Real.log N) := (Real.mul_self_sqrt hlogN_pos.le).symm
        _ ≤ √(Real.log N) * (ℓ : ℝ) := by gcongr
    have h70_le_logn : (70 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp70 : Real.exp 70 ≤ (n : ℝ) := by
        have h1 : Real.exp 70 ≤ (⌈Real.exp 70⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp 70⌉₊ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : ⌈Real.exp 70⌉₊ ≤ n)
        linarith
      rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
      exact hexp70
    have hsqrtN_le_logn : √(Real.log N) ≤ Real.log n := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hlogn_pos.le, by nlinarith⟩
    have hrpow_le : (N : ℝ) ^ (ℓ : ℝ)⁻¹ ≤ (n : ℝ) := by
      rw [Real.rpow_def_of_pos hNposR, ← div_eq_mul_inv]
      calc
        Real.exp (Real.log N / (ℓ : ℝ)) ≤ Real.exp (Real.log n) :=
          Real.exp_le_exp.mpr (hlog_div.trans hsqrtN_le_logn)
        _ = (n : ℝ) := Real.exp_log (Nat.cast_pos.mpr (by omega))
    linarith
  -- Step 4: Combine into 22 * n * √(log n).
  have h2d2_le : ((2 * d - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 : ((2 * d - 2 : ℕ) : ℝ) ≤ (2 * d : ℝ) := by
      have : 2 * d - 2 ≤ 2 * d := Nat.sub_le _ _
      exact_mod_cast this
    exact h1.trans h2d_le
  calc
    (rookDelta (behrendRookP n) (behrendRookP n) : ℝ)
      ≤ ((ℓ * (2 * d - 2) + n * ℓ : ℕ) : ℝ) := Nat.cast_le.mpr hdelta_nat
    _ = (ℓ : ℝ) * ((2 * d - 2 : ℕ) : ℝ) + (n : ℝ) * (ℓ : ℝ) := by push_cast; rfl
    _ ≤ (ℓ : ℝ) * (n : ℝ) + (n : ℝ) * (ℓ : ℝ) := by gcongr
    _ = 2 * (n : ℝ) * (ℓ : ℝ) := by ring
    _ ≤ 2 * (n : ℝ) * (11 * √(Real.log n)) := by gcongr
    _ = 22 * (n : ℝ) * √(Real.log n) := by ring

/-- Lemma 5.2 (`main.tex:494-496`): for the Behrend Rook Code construction `(behrendRookP n,
behrendRookP n)`, `δ(P, Q) = O(n * √(log n))`. -/
theorem behrend_rookDelta_isBigO :
    (fun n : ℕ ↦ (rookDelta (behrendRookP n) (behrendRookP n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * √(Real.log n)) := by
  refine Asymptotics.IsBigO.of_bound 22 ?_
  rw [Filter.eventually_atTop]
  refine ⟨max 2 (⌈Real.exp 70⌉₊ + 1), fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hle := behrend_rookDelta_le (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)
  linarith

/-! ### Algebraic correctness of LCC and CSA (`main.tex:428-443`) -/

section ComparisonCodes

variable {F : Type*} [Field F]

/-- Lagrange Coded Computation (LCC) matrix polynomial encoding (`main.tex:428-429`): entrywise
Lagrange interpolation of `A_0, ..., A_{n-1}` at distinct nodes `z_0, ..., z_{n-1}`. -/
noncomputable def lccEncodeMatrixPoly {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) F)
    (z : Fin n → F) : Matrix (Fin χ) (Fin ζ) F[X] :=
  Matrix.of fun r c ↦ Lagrange.interpolate Finset.univ z (fun i ↦ A i r c)

/-- LCC evaluation identity (`main.tex:429`): `(Ã * B̃)(z_i) = A_i * B_i` for every `i ∈ [n]`. -/
theorem lccEncodeMatrixPoly_mul_eval {n χ ζ υ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) F) (B : Fin n → Matrix (Fin ζ) (Fin υ) F)
    {z : Fin n → F} (hz : Function.Injective z) (i : Fin n) (r : Fin χ) (c : Fin υ) :
    ((lccEncodeMatrixPoly A z * lccEncodeMatrixPoly B z) r c).eval (z i) = (A i * B i) r c := by
  rw [Matrix.mul_apply]
  have heval_sum : ∀ (s : Finset (Fin ζ)) (f : Fin ζ → F[X]),
      (∑ k ∈ s, f k).eval (z i) = ∑ k ∈ s, (f k).eval (z i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  rw [heval_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul]
  have hA : (lccEncodeMatrixPoly A z r k).eval (z i) = A i r k :=
    Lagrange.eval_interpolate_at_node (fun j ↦ A j r k) hz.injOn (Finset.mem_univ i)
  have hB : (lccEncodeMatrixPoly B z k c).eval (z i) = B i k c :=
    Lagrange.eval_interpolate_at_node (fun j ↦ B j k c) hz.injOn (Finset.mem_univ i)
  rw [hA, hB]

/-- LCC degree bound (`main.tex:429`): for `n ≥ 1`, every entry of `Ã(X) * B̃(X)` has degree at
most `2 * n - 2`, yielding recovery threshold `≤ 2n - 1`. -/
theorem lccEncodeMatrixPoly_mul_natDegree_le {n χ ζ υ : ℕ} (hn : 1 ≤ n)
    (A : Fin n → Matrix (Fin χ) (Fin ζ) F) (B : Fin n → Matrix (Fin ζ) (Fin υ) F)
    {z : Fin n → F} (hz : Function.Injective z) (r : Fin χ) (c : Fin υ) :
    ((lccEncodeMatrixPoly A z * lccEncodeMatrixPoly B z) r c).natDegree ≤ 2 * n - 2 := by
  rw [Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  have hdegA : (lccEncodeMatrixPoly A z r k).degree < n := by
    simpa [lccEncodeMatrixPoly, Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (fun i ↦ A i r k) hz.injOn
  have hdegB : (lccEncodeMatrixPoly B z k c).degree < n := by
    simpa [lccEncodeMatrixPoly, Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (fun i ↦ B i k c) hz.injOn
  have hnatA : (lccEncodeMatrixPoly A z r k).natDegree ≤ n - 1 := by
    rcases eq_or_ne (lccEncodeMatrixPoly A z r k) 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree hne] at hdegA
      have hlt : (lccEncodeMatrixPoly A z r k).natDegree < n := WithBot.coe_lt_coe.mp hdegA
      omega
  have hnatB : (lccEncodeMatrixPoly B z k c).natDegree ≤ n - 1 := by
    rcases eq_or_ne (lccEncodeMatrixPoly B z k c) 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree hne] at hdegB
      have hlt : (lccEncodeMatrixPoly B z k c).natDegree < n := WithBot.coe_lt_coe.mp hdegB
      omega
  exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma mat_sum_apply {ι α β S : Type*} [AddCommMonoid S] (s : Finset ι)
    (M : ι → Matrix α β S) (a : α) (b : β) :
    (∑ i ∈ s, M i) a b = ∑ i ∈ s, M i a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, Matrix.add_apply, ih]

/-- Cross Subspace Alignment (CSA) rational product decomposition (`main.tex:431-439`):
for distinct `z_0, ..., z_{n-1} ∈ F`, letting `f_z(x) = ∏_{k ∈ [n]} (z_k - x)` and
`c_i(z) = ∏_{k ≠ i} (z_k - z_i)`, there exist `x`-independent noise matrices `N_r` (`r < n - 1`)
such that for every `x ∉ range z`,
`Ã(x) * B̃(x) = ∑_i (c_i(z) / (z_i - x)) • (A_i * B_i) + ∑_{r < n - 1} x^r • N_r`. -/
theorem csa_product_decomposition {n χ ζ υ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) F) (B : Fin n → Matrix (Fin ζ) (Fin υ) F)
    {z : Fin n → F} (hz : Function.Injective z) :
    (∀ i : Fin n, (∏ k ∈ Finset.univ.erase i, (z k - z i)) ≠ 0) ∧
    ∃ N : Fin (n - 1) → Matrix (Fin χ) (Fin υ) F,
      ∀ x : F, (∀ i : Fin n, z i ≠ x) →
        ((∏ k : Fin n, (z k - x)) • ∑ i : Fin n, (z i - x)⁻¹ • A i) *
            (∑ j : Fin n, (z j - x)⁻¹ • B j) =
          (∑ i : Fin n, ((∏ k ∈ Finset.univ.erase i, (z k - z i)) * (z i - x)⁻¹) • (A i * B i)) +
          ∑ r : Fin (n - 1), (x ^ r.val) • N r := by
  classical
  refine ⟨fun i ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦
    sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hk)), ?_⟩
  -- Construct the exact noise polynomial matrix Q(X) of degree < n - 1.
  let fPoly (i : Fin n) : F[X] := ∏ k ∈ Finset.univ.erase i, (Polynomial.C (z k) - Polynomial.X)
  let cVal (i : Fin n) : F := ∏ k ∈ Finset.univ.erase i, (z k - z i)
  have hf_eval : ∀ (i : Fin n) (x : F),
      (fPoly i).eval x = ∏ k ∈ Finset.univ.erase i, (z k - x) := by
    intro i x
    simp [fPoly, Polynomial.eval_prod]
  have hf_deg : ∀ i : Fin n, (fPoly i).natDegree ≤ n - 1 := by
    intro i
    calc
      (fPoly i).natDegree ≤ ∑ k ∈ Finset.univ.erase i,
          (Polynomial.C (z k) - Polynomial.X).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase i, 1 :=
        Finset.sum_le_sum (f := fun k ↦ (Polynomial.C (z k) - Polynomial.X).natDegree)
          fun k _ ↦ (Polynomial.natDegree_sub_le _ _).trans (by simp)
      _ = n - 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  -- For each i, (fPoly i - C (cVal i)) vanishes at z i, so it factors as (C (z i) - X) * qDiag i.
  have hdiag_exists : ∀ i : Fin n, ∃ q : F[X],
      fPoly i - Polynomial.C (cVal i) = (Polynomial.C (z i) - Polynomial.X) * q ∧
      (∀ d : ℕ, n - 1 ≤ d → q.coeff d = 0) := by
    intro i
    have hroot : (fPoly i - Polynomial.C (cVal i)).IsRoot (z i) := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, hf_eval, Polynomial.eval_C]
      exact sub_self _
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨-q', ?_, fun d hd ↦ ?_⟩
    · have hneg : (Polynomial.C (z i) - Polynomial.X) * (-q') =
          (Polynomial.X - Polynomial.C (z i)) * q' := by
        ring
      rw [hneg, ← hq']
    · rcases eq_or_ne q' 0 with rfl | hq'ne
      · simp
      · have hdeg_lhs : (fPoly i - Polynomial.C (cVal i)).natDegree ≤ n - 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp [hf_deg i])
        have hdeg_lin : (Polynomial.X - Polynomial.C (z i)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C (z i)
        have hmonic : (Polynomial.X - Polynomial.C (z i)).Monic := Polynomial.monic_X_sub_C (z i)
        have hdeg_prod : ((Polynomial.X - Polynomial.C (z i)) * q').natDegree =
            1 + q'.natDegree := by
          rw [Polynomial.natDegree_mul hmonic.ne_zero hq'ne, hdeg_lin]
        rw [← hq'] at hdeg_prod
        have hlt : q'.natDegree < d := by omega
        rw [Polynomial.coeff_neg, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, neg_zero]
  choose qDiag hqDiag_eq hqDiag_coeff using hdiag_exists
  -- For i ≠ j, off-diagonal polynomial ∏_{k ≠ i, j} (C (z k) - X) has degree ≤ n - 2.
  let qOff (i j : Fin n) : F[X] :=
    if i = j then 0 else
      ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.C (z k) - Polynomial.X)
  have hqOff_coeff : ∀ (i j : Fin n) (d : ℕ), n - 1 ≤ d → (qOff i j).coeff d = 0 := by
    intro i j d hd
    unfold qOff
    split_ifs with hij
    · simp
    · have hdeg : (∏ k ∈ (Finset.univ.erase i).erase j,
          (Polynomial.C (z k) - Polynomial.X)).natDegree ≤ n - 2 := by
        calc
          (∏ k ∈ (Finset.univ.erase i).erase j,
              (Polynomial.C (z k) - Polynomial.X)).natDegree
            ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
                (Polynomial.C (z k) - Polynomial.X).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _k ∈ (Finset.univ.erase i).erase j, 1 :=
            Finset.sum_le_sum (f := fun k ↦ (Polynomial.C (z k) - Polynomial.X).natDegree)
              fun k _ ↦ (Polynomial.natDegree_sub_le _ _).trans (by simp)
          _ = n - 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            omega
      have hn2 : 2 ≤ n := by
        have hcard : ({i, j} : Finset (Fin n)).card ≤ n := by
          simpa using Finset.card_le_univ ({i, j} : Finset (Fin n))
        rw [Finset.card_pair hij] at hcard
        exact hcard
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Assemble noise polynomial matrix P_noise(X) and extract its coefficients N_r for r < n - 1.
  let noisePoly : Matrix (Fin χ) (Fin υ) F[X] :=
    (∑ i : Fin n, (qDiag i) • (A i * B i).map Polynomial.C) +
    (∑ i : Fin n, ∑ j : Fin n, (qOff i j) • (A i * B j).map Polynomial.C)
  let N : Fin (n - 1) → Matrix (Fin χ) (Fin υ) F :=
    fun r ↦ Matrix.of fun a b ↦ (noisePoly a b).coeff r.val
  refine ⟨N, fun x hx ↦ ?_⟩
  have hsub_ne : ∀ i : Fin n, z i - x ≠ 0 := fun i ↦ sub_ne_zero.mpr (hx i)
  have hpoly_sum_eval : ∀ (s : Finset (Fin n)) (f : Fin n → F[X]),
      (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, Polynomial.eval_add, ih]
  have hpoly_sum_coeff : ∀ (s : Finset (Fin n)) (f : Fin n → F[X]) (d : ℕ),
      (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
    intro s f d
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, Polynomial.coeff_add, ih]
  have hnoise_coeff_zero : ∀ a b (d : ℕ), n - 1 ≤ d → (noisePoly a b).coeff d = 0 := by
    intro a b d hd
    dsimp only [noisePoly]
    rw [Matrix.add_apply, Polynomial.coeff_add, mat_sum_apply, mat_sum_apply,
      hpoly_sum_coeff, hpoly_sum_coeff]
    have h1 : ∑ i : Fin n, ((qDiag i • (A i * B i).map Polynomial.C) a b).coeff d = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Polynomial.coeff_mul_C, hqDiag_coeff i d hd, zero_mul]
    have h2 : ∑ i : Fin n, ((∑ j : Fin n, qOff i j • (A i * B j).map Polynomial.C) a b).coeff d =
        0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [mat_sum_apply, hpoly_sum_coeff]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            Polynomial.coeff_mul_C, hqOff_coeff i j d hd, zero_mul]
    rw [h1, h2, add_zero]
  have hnoise_eval : ∀ a b,
      (∑ r : Fin (n - 1), (x ^ r.val) • N r) a b = (noisePoly a b).eval x := by
    intro a b
    rw [mat_sum_apply]
    rcases eq_or_ne (noisePoly a b) 0 with h0 | hne
    · simp [N, h0]
    · have hlt_deg : (noisePoly a b).natDegree < n - 1 := by
        by_contra hge
        push Not at hge
        have hlc : (noisePoly a b).coeff (noisePoly a b).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hne
        exact hlc (hnoise_coeff_zero a b _ hge)
      have heval : (noisePoly a b).eval x =
          ∑ r ∈ Finset.range (n - 1), (noisePoly a b).coeff r * x ^ r :=
        Polynomial.eval_eq_sum_range' hlt_deg x
      rw [heval, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [N, mul_comm]
  -- Compare both sides entrywise!
  ext a b
  rw [Matrix.add_apply, hnoise_eval a b]
  have hlhs :
      (((∏ k : Fin n, (z k - x)) • ∑ i : Fin n, (z i - x)⁻¹ • A i) *
        (∑ j : Fin n, (z j - x)⁻¹ • B j)) a b =
      ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin n, (z k - x)) * (z i - x)⁻¹ * (z j - x)⁻¹) * (A i * B j) a b := by
    rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply, mat_sum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_sum, Matrix.smul_apply, mat_sum_apply, smul_eq_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hlhs]
  have hrhs :
      (∑ i : Fin n, ((cVal i * (z i - x)⁻¹) • (A i * B i))) a b + (noisePoly a b).eval x =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then cVal i * (z i - x)⁻¹ + (qDiag i).eval x else (qOff i j).eval x) *
          (A i * B j) a b) := by
    dsimp only [noisePoly]
    rw [Matrix.add_apply, Polynomial.eval_add, mat_sum_apply, mat_sum_apply, mat_sum_apply,
      hpoly_sum_eval, hpoly_sum_eval]
    have hdiag_sum :
        (∑ i : Fin n, ((cVal i * (z i - x)⁻¹) • (A i * B i)) a b) +
        (∑ i : Fin n, ((qDiag i • (A i * B i).map Polynomial.C) a b).eval x) =
        ∑ i : Fin n, (cVal i * (z i - x)⁻¹ + (qDiag i).eval x) * (A i * B i) a b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring
    have hoff_sum :
        (∑ i : Fin n, ((∑ j : Fin n, qOff i j • (A i * B j).map Polynomial.C) a b).eval x) =
        ∑ i : Fin n, ∑ j : Fin n, (qOff i j).eval x * (A i * B j) a b := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mat_sum_apply, hpoly_sum_eval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.eval_mul,
        Polynomial.eval_C]
    rw [← add_assoc, hdiag_sum, hoff_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : (cVal i * (z i - x)⁻¹ + (qDiag i).eval x) * (A i * B i) a b =
        ∑ j : Fin n, if i = j then
          (cVal i * (z i - x)⁻¹ + (qDiag i).eval x) * (A i * B j) a b else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [qOff]
    · simp [hij]
  change _ = (∑ i : Fin n, ((cVal i * (z i - x)⁻¹) • (A i * B i))) a b + (noisePoly a b).eval x
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hprod_i : (∏ k : Fin n, (z k - x)) = (z i - x) * (fPoly i).eval x := by
      rw [hf_eval, Finset.mul_prod_erase Finset.univ (fun k ↦ z k - x) (Finset.mem_univ i)]
    have hqeval := congrArg (Polynomial.eval x) (hqDiag_eq i)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hqeval
    have hne : z i - x ≠ 0 := hsub_ne i
    rw [hprod_i]
    field_simp [hne]
    linear_combination hqeval
  · simp only [hij, ↓reduceIte]
    have hprod_ij : (∏ k : Fin n, (z k - x)) =
        (z i - x) * ((z j - x) * (qOff i j).eval x) := by
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have h1 := Finset.mul_prod_erase Finset.univ (fun k ↦ z k - x) (Finset.mem_univ i)
      have h2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ z k - x) hjmem
      have hqeval : (qOff i j).eval x =
          ∏ k ∈ (Finset.univ.erase i).erase j, (z k - x) := by
        simp [qOff, hij, Polynomial.eval_prod]
      rw [← h1, ← h2, hqeval]
    rw [hprod_ij]
    have hi_ne : z i - x ≠ 0 := hsub_ne i
    have hj_ne : z j - x ≠ 0 := hsub_ne j
    field_simp [hi_ne, hj_ne]

end ComparisonCodes

/-! ### Non-degenerate concrete witness for addition chains and Lemma 5.1 -/

/-- Non-degenerate concrete witness for `StrictMono`, `IsAddChain`, `MulSLP`, and `rookDelta` at
`n = 4` (`base3RookExp 2 = ![0, 1, 3, 4]`, with gap exponents `{0, 1, 2}` computed in 1
multiplication). -/
theorem rookDelta_nondegenerate_witness :
    StrictMono (base3RookExp 2) ∧ rookDelta (base3RookExp 2) (base3RookExp 2) ≤ 1 := by
  have hvals := base3RookExp_two_vals
  have hmono : StrictMono (base3RookExp 2) := by
    intro i j hij
    rw [hvals i, hvals j]
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hmono, ?_⟩
  unfold rookDelta
  rw [Finset.union_idempotent]
  have hchain : IsAddChain [2, 1, 0] :=
    IsAddChain.step (a := 1) (b := 1) IsAddChain.init (by simp) (by simp)
  have hcov : ∀ e ∈ gapExponents (base3RookExp 2), e ∈ ([2, 1, 0] : List ℕ) := by
    intro e he
    rw [gapExponents, Finset.mem_image] at he
    obtain ⟨i, -, rfl⟩ := he
    fin_cases i
    · have : gapExp (base3RookExp 2) 0 = 0 := by
        simp [gapExp, hvals]
      simp [this]
    · have : gapExp (base3RookExp 2) 1 = 1 := by
        simp [gapExp, hvals]
      simp [this]
    · have : gapExp (base3RookExp 2) 2 = 2 := by
        simp [gapExp, hvals]
      simp [this]
    · have : gapExp (base3RookExp 2) 3 = 1 := by
        simp [gapExp, hvals]
      simp [this]
  have hmem : 1 ∈ { m : ℕ | ∃ L : List ℕ, IsAddChain L ∧ L.length - 2 = m ∧
      ∀ e ∈ gapExponents (base3RookExp 2), e ∈ L } :=
    ⟨[2, 1, 0], hchain, rfl, hcov⟩
  exact Nat.sInf_le hmem

end Papers.arxiv_2312_16460
