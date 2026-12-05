module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v1), https://arxiv.org/abs/2301.02144v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_02144.Correlation
public import Papers.arxiv_2301_02144.GeneralizedBoolean
public import Papers.arxiv_2301_02144.Partition
public import Papers.arxiv_2301_02144.MultipleCCC
public import Papers.arxiv_2301_02144.Errata
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Direct Construction of Near-Optimal Multiple ZCZ Sequence Sets

This module formalizes Section III (`Proposed Construction`: Theorem 1, Remark 1, Corollary 1,
and Remark 2) of Nishant Kumar, Sudhan Majhi, and Ashish K. Upadhyay, *"A Direct and New
Construction of Near-Optimal Multiple ZCZ Sequence Sets"* (`arXiv:2301.02144v1`).

## Main declarations

* `Papers.arxiv_2301_02144.lowerVars`, `upperVars`: projection of a binary vector
  $x \in \mathbb{Z}_2^{m + n}$ onto its lower $m$ and upper $n$ coordinates.
* `Papers.arxiv_2301_02144.proposedZCZGBF`, `proposedZCZSeq`, `proposedZCZSet`,
  `proposedMultipleZCZ`: the generalised Boolean function generating $\Psi(\mathbf{z}_{t_2}^{t_1})$,
  the $t_1$-th $(2^{k+1}, 2^m, 2^{m+k+2})$-ZCZ sequence set $\boldsymbol{\mathscr{Z}}^{t_1}$, and
  the family $\boldsymbol{\mathscr{Z}}$ of $2^s$ ZCZ sequence sets.
* `Papers.arxiv_2301_02144.proposedZCZBlocks`, `proposedZCZSeq_eq_blockConcat`,
  `periodicCrossCorr_proposedZCZSeq_eq_add_paired_crossBlock`,
  `periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum`: block concatenation
  decomposition of $\Psi(\mathbf{z}_{t_2}^{t_1})$ and reduction of its periodic cross-correlation
  to $2 \gamma(S^{(t_1, i)}, S^{(t_1', j)})(\tau)$ via Liu–Guan–Parampalli half-period
  cancellation.
* `Papers.arxiv_2301_02144.isZCZSequenceSet_proposedZCZSet`,
  `periodicCrossCorr_proposedZCZSeq_eq_zero_of_ne_cluster`,
  `isMultipleZCZSequenceSet_proposedMultipleZCZ`: Theorem 1.
* `Papers.arxiv_2301_02144.isZCZSequenceSet_proposedZCZSet_zero`: Remark 1 ($s = 0$).
* `Papers.arxiv_2301_02144.proposedUnionZCZSet`, `isZCZSequenceSet_proposedUnionZCZSet`,
  `card_proposedUnionZCZSet`, `isBinaryNearOptimalZCZParams_proposedUnion`: Corollary 1.
* `Papers.arxiv_2301_02144.binaryZCZPerformanceParam_proposedZCZSet_eq_one`,
  `isBinaryOptimalZCZParams_proposedZCZSet`, `binaryZCZPerformanceParam_proposedUnion_eq`,
  `binaryZCZPerformanceParam_proposedUnion_le_one`,
  `tendsto_binaryZCZPerformanceParam_proposedUnion`: Remark 2 ($\rho_1 = 1$,
  $\rho_2 = 1 - 2^{-(m-s)} \to 1$).

## Source correspondence

* Section II-D / Section III, Equation (8) `\label{eq:15}` (`lines 250–253`):
  `periodicCrossCorr_proposedZCZSeq_eq_add_paired_crossBlock`,
  `periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum`.
* Section III, Theorem 1 `\label{th1}`, Equations (11)–(12) `\label{eq:13}`, and `\label{eq:30}`
  (`lines 274–370`): `proposedZCZGBF`, `proposedZCZGBF_two_apply`, `proposedZCZSeq`,
  `proposedZCZSet`, `proposedMultipleZCZ`, `proposedZCZBlocks`, `proposedZCZSeq_eq_blockConcat`,
  `isZCZSequenceSet_proposedZCZSet`, `periodicCrossCorr_proposedZCZSeq_eq_zero_of_ne_cluster`,
  `isMultipleZCZSequenceSet_proposedMultipleZCZ`.
* Section III, Remark 1 (`lines 377–379`): `isZCZSequenceSet_proposedZCZSet_zero`.
* Section III, Corollary 1 (`lines 380–382`): `proposedUnionZCZSet`,
  `isZCZSequenceSet_proposedUnionZCZSet`, `card_proposedUnionZCZSet`,
  `isBinaryNearOptimalZCZParams_proposedUnion`, `isBinaryNearOptimalZCZParams_proposedUnion_mul`.
* Section III, Remark 2 (`lines 386–388`): `binaryZCZPerformanceParam_proposedZCZSet_eq_one`,
  `isBinaryOptimalZCZParams_proposedZCZSet`, `binaryZCZPerformanceParam_proposedUnion_eq`,
  `binaryZCZPerformanceParam_proposedUnion_le_one`,
  `tendsto_binaryZCZPerformanceParam_proposedUnion`.

## Formalization Notes

In Equation (12), the binary Liu–Guan–Parampalli function
$h : \mathbb{Z}_2^{k+2} \to \mathbb{Z}_2$ is scaled by $\frac{q}{2}$ via `halfScale q` so that
$\omega^{(q/2) h_\mu} = (-1)^{h_\mu}$ holds for every even modulus $q \ge 2$ (and coincides with
the unscaled binary sum at $q = 2$ by `proposedZCZGBF_two_apply`), matching Equation (8); see
`Papers/arxiv_2301_02144/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_02144

open scoped BigOperators
open PaperLib
open InformationTheory.GolayComplementary
  (aperiodicCrossCorr phaseRoot pAryDigits ebfComplexSeq)

/-! ### Variable Splitting and Proposed Multiple ZCZ Generalised Boolean Function -/

/-- The projection of a binary vector $x \in \mathbb{Z}_2^{m + n}$ onto its lower $m$ coordinates
$(x_0, \dots, x_{m-1})$. -/
def lowerVars {m n : ℕ} (x : Fin (m + n) → ZMod 2) : Fin m → ZMod 2 :=
  fun α ↦ x (Fin.castAdd n α)

theorem lowerVars_def {m n : ℕ} (x : Fin (m + n) → ZMod 2) :
    lowerVars x = fun α ↦ x (Fin.castAdd n α) := by
  rfl

@[simp, grind =]
theorem lowerVars_apply {m n : ℕ} (x : Fin (m + n) → ZMod 2) (α : Fin m) :
    lowerVars x α = x (Fin.castAdd n α) := by
  rfl

/-- The projection of a binary vector $x \in \mathbb{Z}_2^{m + n}$ onto its upper $n$ coordinates
$(x_m, \dots, x_{m+n-1})$. -/
def upperVars {m n : ℕ} (x : Fin (m + n) → ZMod 2) : Fin n → ZMod 2 :=
  fun β ↦ x (Fin.natAdd m β)

theorem upperVars_def {m n : ℕ} (x : Fin (m + n) → ZMod 2) :
    upperVars x = fun β ↦ x (Fin.natAdd m β) := by
  rfl

@[simp, grind =]
theorem upperVars_apply {m n : ℕ} (x : Fin (m + n) → ZMod 2) (β : Fin n) :
    upperVars x β = x (Fin.natAdd m β) := by
  rfl

/-- The lower $m$ variables of the $(m + n)$-bit binary representation of $j$ equal the $m$-bit
binary representation of $j \bmod 2^m$. -/
theorem lowerVars_pAryDigits (m n : ℕ) (j : ℕ) :
    lowerVars (pAryDigits 2 (m + n) j) = pAryDigits 2 m (j % 2 ^ m) := by
  ext α
  rw [lowerVars_apply, pAryDigits_castAdd]

/-- The upper $n$ variables of the $(m + n)$-bit binary representation of $j$ equal the $n$-bit
binary representation of $\lfloor j / 2^m \rfloor$. -/
theorem upperVars_pAryDigits (m n : ℕ) (j : ℕ) :
    upperVars (pAryDigits 2 (m + n) j) = pAryDigits 2 n (j / 2 ^ m) := by
  ext β
  rw [upperVars_apply, pAryDigits_natAdd]

/-- The generalised Boolean function on $m + (k + 2)$ binary variables generating the sequence
$\Psi(\mathbf{z}_{t_2}^{t_1})$ for cluster index $t_1 \in \mathrm{Fin}(2^s)$ and sequence index
$t_2 \in \mathrm{Fin}(2^{k+1})$:
$$f(x_0, \dots, x_{m-1}) + \frac{q}{2}\left(h(x_m, \dots, x_{m+k+1})
  + \sum_{\beta=0}^{k-1} x_{m+\beta} x_{j_\beta}
  + \sum_{\alpha=0}^{s-1} x_{m+k-s+\alpha} b_{k+1+\alpha}
  + \sum_{\beta=0}^{k-1} b_\beta x_{j_\beta}
  + x_{m+k} x_{\gamma_1} + b_k x_{\gamma_2}\right),$$
where $(b_0, \dots, b_k) = \mathrm{pAryDigits}\ 2\ (k + 1)\ t_2$ and
$(b_{k+1}, \dots, b_{k+s}) = \mathrm{pAryDigits}\ 2\ s\ t_1$. -/
def proposedZCZGBF {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    GBF (m + (k + 2)) q :=
  fun x ↦
    f (lowerVars x) + halfScale q
      (h (upperVars x) +
        (∑ β : Fin k, upperVars x ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
        (∑ α : Fin s,
          upperVars x ⟨k - s + α.val, by have := P.hs; omega⟩ * pAryDigits 2 s t₁.val α) +
        (∑ β : Fin k,
          pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
        upperVars x ⟨k, by omega⟩ * lowerVars x P.γ₁ +
        pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * lowerVars x P.γ₂)

theorem proposedZCZGBF_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    proposedZCZGBF P f h t₁ t₂ =
      fun x ↦
        f (lowerVars x) + halfScale q
          (h (upperVars x) +
            (∑ β : Fin k, upperVars x ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
            (∑ α : Fin s,
              upperVars x ⟨k - s + α.val, by have := P.hs; omega⟩ * pAryDigits 2 s t₁.val α) +
            (∑ β : Fin k,
              pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
            upperVars x ⟨k, by omega⟩ * lowerVars x P.γ₁ +
            pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * lowerVars x P.γ₂) := by
  rfl

@[simp, grind =]
theorem proposedZCZGBF_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1)))
    (x : Fin (m + (k + 2)) → ZMod 2) :
    proposedZCZGBF P f h t₁ t₂ x =
      f (lowerVars x) + halfScale q
        (h (upperVars x) +
          (∑ β : Fin k, upperVars x ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
          (∑ α : Fin s,
            upperVars x ⟨k - s + α.val, by have := P.hs; omega⟩ * pAryDigits 2 s t₁.val α) +
          (∑ β : Fin k,
            pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
          upperVars x ⟨k, by omega⟩ * lowerVars x P.γ₁ +
          pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * lowerVars x P.γ₂) := by
  rfl

/-- At modulus $q = 2$, `proposedZCZGBF` coincides with the unscaled binary sum in
$\mathbb{Z}_2$. -/
theorem proposedZCZGBF_two_apply {m k s : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m 2) (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1)))
    (x : Fin (m + (k + 2)) → ZMod 2) :
    proposedZCZGBF P f h t₁ t₂ x =
      f (lowerVars x) + h (upperVars x) +
        (∑ β : Fin k, upperVars x ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
        (∑ α : Fin s,
          upperVars x ⟨k - s + α.val, by have := P.hs; omega⟩ * pAryDigits 2 s t₁.val α) +
        (∑ β : Fin k,
          pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * lowerVars x (P.jVar β)) +
        upperVars x ⟨k, by omega⟩ * lowerVars x P.γ₁ +
        pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * lowerVars x P.γ₂ := by
  rw [proposedZCZGBF_apply, halfScale_two]
  ring

/-- The complex sequence $\Psi(\mathbf{z}_{t_2}^{t_1})$ of length $2^{m+k+2}$ generated by
`proposedZCZGBF P f h t₁ t₂`. -/
noncomputable def proposedZCZSeq {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    Fin (2 ^ (m + (k + 2))) → ℂ :=
  ebfComplexSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁ t₂)

theorem proposedZCZSeq_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    proposedZCZSeq P f h t₁ t₂ =
      ebfComplexSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁ t₂) := by
  rfl

@[simp, grind =]
theorem proposedZCZSeq_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1)))
    (n : Fin (2 ^ (m + (k + 2)))) :
    proposedZCZSeq P f h t₁ t₂ n =
      phaseRoot q (proposedZCZGBF P f h t₁ t₂ (pAryDigits 2 (m + (k + 2)) n.val)) := by
  rw [proposedZCZSeq_def, InformationTheory.GolayComplementary.ebfComplexSeq_apply,
    InformationTheory.GolayComplementary.ebfZModSeq_apply]

/-- The $t_1$-th constructed ZCZ sequence set
$\boldsymbol{\mathscr{Z}}^{t_1} = \{\Psi(\mathbf{z}_{t_2}^{t_1}) : 0 \le t_2 < 2^{k+1}\}$ consisting
of $2^{k+1}$ sequences of length $2^{m+k+2}$. -/
noncomputable def proposedZCZSet {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) :
    Fin (2 ^ (k + 1)) → Fin (2 ^ (m + (k + 2))) → ℂ :=
  fun t₂ ↦ proposedZCZSeq P f h t₁ t₂

theorem proposedZCZSet_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) :
    proposedZCZSet P f h t₁ = fun t₂ ↦ proposedZCZSeq P f h t₁ t₂ := by
  rfl

@[simp, grind =]
theorem proposedZCZSet_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    proposedZCZSet P f h t₁ t₂ = proposedZCZSeq P f h t₁ t₂ := by
  rfl

/-- The family $\boldsymbol{\mathscr{Z}} = \{\boldsymbol{\mathscr{Z}}^{t_1} : 0 \le t_1 < 2^s\}$ of
$2^s$ sequence sets, each containing $2^{k+1}$ sequences of length $2^{m+k+2}$. -/
noncomputable def proposedMultipleZCZ {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (h : GBF (k + 2) 2) :
    Fin (2 ^ s) → Fin (2 ^ (k + 1)) → Fin (2 ^ (m + (k + 2))) → ℂ :=
  fun t₁ ↦ proposedZCZSet P f h t₁

theorem proposedMultipleZCZ_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) :
    proposedMultipleZCZ P f h = fun t₁ ↦ proposedZCZSet P f h t₁ := by
  rfl

@[simp, grind =]
theorem proposedMultipleZCZ_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) :
    proposedMultipleZCZ P f h t₁ = proposedZCZSet P f h t₁ := by
  rfl

/-! ### Block Concatenation Decomposition and Cross-Block Phase Cancellation -/

/-- The $2^{k+2}$ constituent blocks of length $2^m$ of $\Psi(\mathbf{z}_{t_2}^{t_1})$, where block
$\mu \in \mathrm{Fin}(2^{k+2})$ is the row sequence $s_{\mu \bmod 2^{k+1}}^{(t_1, t_2)}$ multiplied
by the phase factor $\omega^{(q/2) h_\mu}$. -/
noncomputable def proposedZCZBlocks {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    Fin (2 ^ (k + 2)) → Fin (2 ^ m) → ℂ :=
  fun μ i ↦
    multipleCCCRowSeq P f t₁ t₂
      ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i *
      phaseRoot q (halfScale q (hBitAt h μ.val))

theorem proposedZCZBlocks_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    proposedZCZBlocks P f h t₁ t₂ =
      fun μ i ↦
        multipleCCCRowSeq P f t₁ t₂
          ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i *
          phaseRoot q (halfScale q (hBitAt h μ.val)) := by
  rfl

@[simp, grind =]
theorem proposedZCZBlocks_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (h : GBF (k + 2) 2) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1)))
    (μ : Fin (2 ^ (k + 2))) (i : Fin (2 ^ m)) :
    proposedZCZBlocks P f h t₁ t₂ μ i =
      multipleCCCRowSeq P f t₁ t₂
        ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i *
        phaseRoot q (halfScale q (hBitAt h μ.val)) := by
  rfl

private lemma pAryDigits_succ_castSucc (n : ℕ) (μ : ℕ) (γ : Fin n) :
    pAryDigits 2 (n + 1) μ ⟨γ.val, by omega⟩ = pAryDigits 2 n (μ % 2 ^ n) γ :=
  pAryDigits_castAdd n 1 μ γ

private lemma hBitAt_of_lt {k : ℕ} (h : GBF (k + 2) 2) (μ : Fin (2 ^ (k + 2))) :
    h (pAryDigits 2 (k + 2) μ.val) = hBitAt h μ.val := by
  rw [hBitAt_def, Nat.mod_eq_of_lt μ.isLt]

/-- For even $q$, evaluating `proposedZCZGBF` at the $(m + (k + 2))$-bit binary vector of
$n \in \mathrm{Fin}(2^{m+k+2})$ decomposes as `multipleCCCGBF` at $(n \bmod 2^m)$ and row index
$\lfloor n / 2^m \rfloor \bmod 2^{k+1}$ plus the half-period scaled value
$(q / 2) h_{\lfloor n / 2^m \rfloor}$. -/
theorem proposedZCZGBF_pAryDigits_eq_multipleCCCGBF_add_halfScale_hBitAt {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2) (hq : Even q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (n : Fin (2 ^ (m + (k + 2)))) :
    proposedZCZGBF P f h t₁ t₂ (pAryDigits 2 (m + (k + 2)) n.val) =
      multipleCCCGBF P f t₁ t₂
        ⟨(n.val / 2 ^ m) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        (pAryDigits 2 m (n.val % 2 ^ m)) +
      halfScale q (hBitAt h (n.val / 2 ^ m)) := by
  let μ : Fin (2 ^ (k + 2)) :=
    ⟨n.val / 2 ^ m, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), mul_comm, ← Nat.pow_add]
      exact n.isLt⟩
  let ν : Fin (2 ^ (k + 1)) := ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  rw [proposedZCZGBF_apply, multipleCCCGBF_apply, lowerVars_pAryDigits, upperVars_pAryDigits]
  change f (pAryDigits 2 m (n.val % 2 ^ m)) + halfScale q
      (h (pAryDigits 2 (k + 2) μ.val) +
        (∑ β : Fin k, pAryDigits 2 (k + 2) μ.val ⟨β.val, by omega⟩ *
          pAryDigits 2 m (n.val % 2 ^ m) (P.jVar β)) +
        (∑ α : Fin s, pAryDigits 2 (k + 2) μ.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
          pAryDigits 2 s t₁.val α) +
        (∑ β : Fin k, pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ *
          pAryDigits 2 m (n.val % 2 ^ m) (P.jVar β)) +
        pAryDigits 2 (k + 2) μ.val ⟨k, by omega⟩ * pAryDigits 2 m (n.val % 2 ^ m) P.γ₁ +
        pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * pAryDigits 2 m (n.val % 2 ^ m) P.γ₂) =
    (f (pAryDigits 2 m (n.val % 2 ^ m)) + halfScale q
      ((∑ β : Fin k, pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ *
          pAryDigits 2 m (n.val % 2 ^ m) (P.jVar β)) +
        pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ * pAryDigits 2 m (n.val % 2 ^ m) P.γ₁ +
        (∑ β : Fin k, pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ *
          pAryDigits 2 m (n.val % 2 ^ m) (P.jVar β)) +
        (∑ α : Fin s, pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
          pAryDigits 2 s t₁.val α) +
        pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * pAryDigits 2 m (n.val % 2 ^ m) P.γ₂)) +
      halfScale q (hBitAt h μ.val)
  rw [add_assoc (f (pAryDigits 2 m (n.val % 2 ^ m))), ← halfScale_add hq, hBitAt_of_lt h μ]
  congr 2
  have hβ : ∀ β : Fin k,
      pAryDigits 2 (k + 2) μ.val ⟨β.val, by omega⟩ =
        pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ :=
    fun β ↦ pAryDigits_succ_castSucc (k + 1) μ.val ⟨β.val, by omega⟩
  have hα : ∀ α : Fin s,
      pAryDigits 2 (k + 2) μ.val ⟨k - s + α.val, by have := P.hs; omega⟩ =
        pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ :=
    fun α ↦ pAryDigits_succ_castSucc (k + 1) μ.val ⟨k - s + α.val, by have := P.hs; omega⟩
  have hk : pAryDigits 2 (k + 2) μ.val ⟨k, by omega⟩ =
      pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ :=
    pAryDigits_succ_castSucc (k + 1) μ.val ⟨k, by omega⟩
  simp only [hβ, hα, hk]
  ring

/-- For even $q \ge 2$, the sequence $\Psi(\mathbf{z}_{t_2}^{t_1})$ of length $2^{m+k+2}$ is the
block concatenation of the $2^{k+2}$ length-$2^m$ blocks `proposedZCZBlocks P f h t₁ t₂`. -/
theorem proposedZCZSeq_eq_blockConcat {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (h : GBF (k + 2) 2) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (n : Fin (2 ^ (m + (k + 2)))) :
    proposedZCZSeq P f h t₁ t₂ n =
      blockConcat (proposedZCZBlocks P f h t₁ t₂)
        ⟨n.val, lt_of_lt_of_eq n.isLt (by rw [Nat.pow_add, mul_comm])⟩ := by
  have : NeZero q := ⟨by omega⟩
  rw [proposedZCZSeq_apply,
    proposedZCZGBF_pAryDigits_eq_multipleCCCGBF_add_halfScale_hBitAt P f h hq,
    InformationTheory.GolayComplementary.phaseRoot_add, blockConcat_apply,
    proposedZCZBlocks_apply, multipleCCCRowSeq_apply]

private lemma periodicCrossCorr_congr_cast {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (a₁ a₂ : Fin L₁ → ℂ) (b₁ b₂ : Fin L₂ → ℂ)
    (h₁ : ∀ n : Fin L₁, a₁ n = b₁ (Fin.cast hL n))
    (h₂ : ∀ n : Fin L₁, a₂ n = b₂ (Fin.cast hL n)) (u : ℤ) :
    periodicCrossCorr a₁ a₂ u = periodicCrossCorr b₁ b₂ u := by
  subst hL
  have ha₁ : a₁ = b₁ := funext h₁
  have ha₂ : a₂ = b₂ := funext h₂
  rw [ha₁, ha₂]

private lemma sum_fin_two_pow_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (g : ℕ → α) :
    (∑ μ : Fin (2 ^ (n + 1)), g μ.val) =
      ∑ ν : Fin (2 ^ n), (g ν.val + g (ν.val + 2 ^ n)) := by
  let e : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (by rw [Nat.pow_succ, mul_comm])).toEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  dsimp [e]
  simp [finProdFinEquiv_apply_val]

/-- Pre-cancellation periodic cross-correlation expansion of the proposed sequences for shifts
$0 \le \tau \le 2^m$, expressing $\phi(\Psi(\mathbf{z}_i^{t_1}), \Psi(\mathbf{z}_j^{t_1'}))(\tau)$
as $2 \gamma(S^{(t_1, i)}, S^{(t_1', j)})(\tau)$ plus the paired adjacent-block cross-correlation
terms weighted by $(-1)^{h_\nu + h_{\nu+1}} + (-1)^{h_{\nu+2^{k+1}} + h_{\nu+1+2^{k+1}}}$. -/
theorem periodicCrossCorr_proposedZCZSeq_eq_add_paired_crossBlock
    {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ t₁' : Fin (2 ^ s)) (i j : Fin (2 ^ (k + 1)))
    {τ : ℤ} (hτ₀ : 0 ≤ τ) (hτL : τ ≤ (2 ^ m : ℤ)) :
    periodicCrossCorr (proposedZCZSeq P f h t₁ i) (proposedZCZSeq P f h t₁' j) τ =
      2 * Matrix.aperiodicCrossCorrSum (multipleCCCCode P f t₁ i) (multipleCCCCode P f t₁' j) τ +
        ∑ ν : Fin (2 ^ (k + 1)),
          ((-1 : ℂ) ^ (hBitAt h ν.val + hBitAt h (ν.val + 1)).val +
            (-1 : ℂ) ^
              (hBitAt h (ν.val + 2 ^ (k + 1)) +
                hBitAt h (ν.val + 1 + 2 ^ (k + 1))).val) *
            star
              (aperiodicCrossCorr
                (multipleCCCRowSeq P f t₁' j
                  ⟨(ν.val + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
                (multipleCCCRowSeq P f t₁ i ν)
                ((2 ^ m : ℤ) - τ)) := by
  have hL : 2 ^ (m + (k + 2)) = 2 ^ (k + 2) * 2 ^ m := by rw [Nat.pow_add, mul_comm]
  rw [periodicCrossCorr_congr_cast hL
    (proposedZCZSeq P f h t₁ i) (proposedZCZSeq P f h t₁' j)
    (blockConcat (proposedZCZBlocks P f h t₁ i)) (blockConcat (proposedZCZBlocks P f h t₁' j))
    (proposedZCZSeq_eq_blockConcat P f h hq hq2 t₁ i)
    (proposedZCZSeq_eq_blockConcat P f h hq hq2 t₁' j) τ]
  rw [periodicCrossCorr_blockConcat _ _ hτ₀ hτL]
  congr 1
  · have hterm : ∀ μ : Fin (2 ^ (k + 2)),
        aperiodicCrossCorr
            (proposedZCZBlocks P f h t₁ i μ) (proposedZCZBlocks P f h t₁' j μ) τ =
          aperiodicCrossCorr
            (multipleCCCRowSeq P f t₁ i ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
            (multipleCCCRowSeq P f t₁' j ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
            τ := fun μ ↦ by
      change aperiodicCrossCorr
          (fun r ↦ multipleCCCRowSeq P f t₁ i
            ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ r *
            phaseRoot q (halfScale q (hBitAt h μ.val)))
          (fun r ↦ multipleCCCRowSeq P f t₁' j
            ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ r *
            phaseRoot q (halfScale q (hBitAt h μ.val))) τ = _
      rw [aperiodicCrossCorr_mul_const_left, aperiodicCrossCorr_mul_const_right, ← mul_assoc,
        phaseRoot_mul_star_self, one_mul]
    simp only [hterm]
    let g : ℕ → ℂ := fun n ↦
      aperiodicCrossCorr
        (multipleCCCRowSeq P f t₁ i ⟨n % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
        (multipleCCCRowSeq P f t₁' j ⟨n % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩) τ
    change (∑ μ : Fin (2 ^ ((k + 1) + 1)), g μ.val) = _
    rw [sum_fin_two_pow_succ (k + 1) g, aperiodicCrossCorrSum_eq_sum, two_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    dsimp only [g]
    have hmod1 : (⟨ν.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k + 1))) =
        ν := by
      ext; exact Nat.mod_eq_of_lt ν.isLt
    have hmod2 : (⟨(ν.val + 2 ^ (k + 1)) % 2 ^ (k + 1),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k + 1))) = ν := by
      ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ν.isLt]
    rw [hmod1, hmod2]
    have hrow : ∀ (a : Fin (2 ^ s)) (b : Fin (2 ^ (k + 1))),
        multipleCCCCode P f a b ν = multipleCCCRowSeq P f a b ν :=
      fun a b ↦ funext fun r ↦ multipleCCCCode_apply P f a b ν r
    rw [hrow, hrow]
  · have hdvd : 2 ^ (k + 1) ∣ 2 ^ (k + 2) := ⟨2, by rw [Nat.pow_succ]⟩
    have hterm : ∀ μ : Fin (2 ^ (k + 2)),
        star (aperiodicCrossCorr
          (proposedZCZBlocks P f h t₁' j
            ⟨(μ.val + 1) % 2 ^ (k + 2), Nat.mod_lt _ (Nat.zero_lt_of_lt μ.isLt)⟩)
          (proposedZCZBlocks P f h t₁ i μ) (((2 ^ m : ℕ) : ℤ) - τ)) =
        (-1 : ℂ) ^ (hBitAt h μ.val + hBitAt h (μ.val + 1)).val *
          star (aperiodicCrossCorr
            (multipleCCCRowSeq P f t₁' j
              ⟨(μ.val + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
            (multipleCCCRowSeq P f t₁ i
              ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
            ((2 ^ m : ℤ) - τ)) := fun μ ↦ by
      have hidx : (⟨((μ.val + 1) % 2 ^ (k + 2)) % 2 ^ (k + 1),
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k + 1))) =
          ⟨(μ.val + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
        ext; exact Nat.mod_mod_of_dvd (μ.val + 1) hdvd
      rw [Nat.cast_pow, Nat.cast_ofNat]
      change star (aperiodicCrossCorr
        (fun r ↦ multipleCCCRowSeq P f t₁' j
          ⟨((μ.val + 1) % 2 ^ (k + 2)) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ r *
          phaseRoot q (halfScale q (hBitAt h ((μ.val + 1) % 2 ^ (k + 2)))))
        (fun r ↦ multipleCCCRowSeq P f t₁ i
          ⟨μ.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ r *
          phaseRoot q (halfScale q (hBitAt h μ.val)))
        ((2 ^ m : ℤ) - τ)) = _
      rw [hidx, hBitAt_mod, aperiodicCrossCorr_mul_const_left, aperiodicCrossCorr_mul_const_right,
        ← mul_assoc, star_mul, star_mul, star_star, phaseRoot_halfScale_mul_star hq hq2, mul_comm]
    simp only [hterm]
    let g : ℕ → ℂ := fun n ↦
      (-1 : ℂ) ^ (hBitAt h n + hBitAt h (n + 1)).val *
        star (aperiodicCrossCorr
          (multipleCCCRowSeq P f t₁' j
            ⟨(n + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
          (multipleCCCRowSeq P f t₁ i
            ⟨n % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
          ((2 ^ m : ℤ) - τ))
    change (∑ μ : Fin (2 ^ ((k + 1) + 1)), g μ.val) = _
    rw [sum_fin_two_pow_succ (k + 1) g]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    dsimp only [g]
    have hmod1 : (⟨ν.val % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k + 1))) =
        ν := by
      ext; exact Nat.mod_eq_of_lt ν.isLt
    have hmod2 : (⟨(ν.val + 2 ^ (k + 1)) % 2 ^ (k + 1),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k + 1))) = ν := by
      ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ν.isLt]
    have hmod3 : (⟨(ν.val + 2 ^ (k + 1) + 1) % 2 ^ (k + 1),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k + 1))) =
        ⟨(ν.val + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
      ext; dsimp
      have hadd : ν.val + 2 ^ (k + 1) + 1 = (ν.val + 1) + 2 ^ (k + 1) := by omega
      rw [hadd, Nat.add_mod_right]
    have hadd_idx : ν.val + 2 ^ (k + 1) + 1 = ν.val + 1 + 2 ^ (k + 1) := by omega
    rw [hmod1, hmod2, hmod3, hadd_idx, ← add_mul]

/-- For even $q \ge 2$ and any Liu–Guan–Parampalli Boolean function $h$, the periodic
cross-correlation between $\Psi(\mathbf{z}_i^{t_1})$ and $\Psi(\mathbf{z}_j^{t_1'})$ at any shift
$0 \le \tau \le 2^m$ equals twice the code aperiodic cross-correlation
$2 \gamma(S^{(t_1, i)}, S^{(t_1', j)})(\tau)$. -/
theorem periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum
    {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) {h : GBF (k + 2) 2}
    (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ t₁' : Fin (2 ^ s)) (i j : Fin (2 ^ (k + 1)))
    {τ : ℤ} (hτ₀ : 0 ≤ τ) (hτL : τ ≤ (2 ^ m : ℤ)) :
    periodicCrossCorr (proposedZCZSeq P f h t₁ i) (proposedZCZSeq P f h t₁' j) τ =
      2 * Matrix.aperiodicCrossCorrSum
        (multipleCCCCode P f t₁ i) (multipleCCCCode P f t₁' j) τ := by
  rw [periodicCrossCorr_proposedZCZSeq_eq_add_paired_crossBlock P f h hq hq2 t₁ t₁' i j hτ₀ hτL]
  have hzero :
      (∑ ν : Fin (2 ^ (k + 1)),
        ((-1 : ℂ) ^ (hBitAt h ν.val + hBitAt h (ν.val + 1)).val +
          (-1 : ℂ) ^
            (hBitAt h (ν.val + 2 ^ (k + 1)) +
              hBitAt h (ν.val + 1 + 2 ^ (k + 1))).val) *
          star
            (aperiodicCrossCorr
              (multipleCCCRowSeq P f t₁' j
                ⟨(ν.val + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
              (multipleCCCRowSeq P f t₁ i ν)
              ((2 ^ m : ℤ) - τ))) = 0 := by
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [lgp_phase_cancel hh ν.val, zero_mul]
  rw [hzero, add_zero]

/-! ### Theorem 1: Intra-Set ZCZ and Inter-Set ZCCZ Properties -/

/-- At shift $\tau = 0$, the periodic auto-correlation of any sequence $\Psi(\mathbf{z}_i^{t_1})$ in
the proposed construction equals its sequence length $2^{m+k+2}$. -/
theorem periodicCrossCorr_proposedZCZSeq_zero_self
    {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) {h : GBF (k + 2) 2}
    (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ : Fin (2 ^ s)) (i : Fin (2 ^ (k + 1))) :
    periodicCrossCorr (proposedZCZSeq P f h t₁ i) (proposedZCZSeq P f h t₁ i) 0 =
      (2 ^ (m + (k + 2)) : ℂ) := by
  rw [periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum P f hh hq hq2 t₁ t₁ i i
      le_rfl (by positivity),
    aperiodicCrossCorrSum_multipleCCCCode_zero_self P f hq hq2 t₁ i]
  rw [pow_add, pow_add, pow_add]
  ring

/-- Within the same cluster $t_1$, the periodic cross-correlation between $\Psi(\mathbf{z}_i^{t_1})$
and $\Psi(\mathbf{z}_j^{t_1})$ vanishes at every shift $0 \le \tau \le 2^m$ whenever $i \ne j$ or
$\tau \ne 0$. -/
theorem periodicCrossCorr_proposedZCZSeq_eq_zero_of_same_cluster
    {m k s q : ℕ} (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ : Fin (2 ^ s)) (i j : Fin (2 ^ (k + 1))) {τ : ℤ}
    (hτ₀ : 0 ≤ τ) (hτL : τ ≤ (2 ^ m : ℤ)) (hcond : i ≠ j ∨ τ ≠ 0) :
    periodicCrossCorr (proposedZCZSeq P f h t₁ i) (proposedZCZSeq P f h t₁ j) τ = 0 := by
  rw [periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum P f hh hq hq2 t₁ t₁ i j
      hτ₀ hτL,
    aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_same_cluster P hf hq hq2 t₁ i j τ hcond,
    mul_zero]

/-- For each cluster index $t_1 \in \mathrm{Fin}(2^s)$, the constructed sequence set
$\boldsymbol{\mathscr{Z}}^{t_1}$ is a $(2^{k+1}, 2^m, 2^{m+k+2})$-ZCZ sequence set. -/
theorem isZCZSequenceSet_proposedZCZSet
    {m k s q : ℕ} (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ : Fin (2 ^ s)) :
    IsZCZSequenceSet (2 ^ m) (proposedZCZSet P f h t₁) := by
  refine IsZCZSequenceSet.of_nonneg
    (fun i ↦ by
      simpa using periodicCrossCorr_proposedZCZSeq_zero_self P f hh hq hq2 t₁ i)
    (fun i u hu1 huZ ↦
      periodicCrossCorr_proposedZCZSeq_eq_zero_of_same_cluster P hf hh hq hq2 t₁ i i
        (by omega) (by simpa using huZ) (Or.inr (by omega)))
    (fun i j hij u hu0 huZ ↦
      periodicCrossCorr_proposedZCZSeq_eq_zero_of_same_cluster P hf hh hq hq2 t₁ i j
        hu0 (by simpa using huZ) (Or.inl hij))

/-- For any two distinct cluster indices $t_1 \ne t_1'$ and any sequence indices
$i, j \in \mathrm{Fin}(2^{k+1})$, the periodic cross-correlation between
$\Psi(\mathbf{z}_i^{t_1})$ and $\Psi(\mathbf{z}_j^{t_1'})$ vanishes for all shifts
$|u| \le 2^{m-s} - 1$. -/
theorem periodicCrossCorr_proposedZCZSeq_eq_zero_of_ne_cluster
    {m k s q : ℕ} (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q)
    {t₁ t₁' : Fin (2 ^ s)} (ht₁ : t₁ ≠ t₁') (i j : Fin (2 ^ (k + 1)))
    {u : ℤ} (hu : |u| ≤ ((2 ^ (m - s) - 1 : ℕ) : ℤ)) :
    periodicCrossCorr (proposedZCZSeq P f h t₁ i) (proposedZCZSeq P f h t₁' j) u = 0 := by
  have hpow_pos : 0 < 2 ^ (m - s) := Nat.two_pow_pos (m - s)
  have hpow_le : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m s)
  have hsub_lt : ((2 ^ (m - s) - 1 : ℕ) : ℤ) < (2 ^ (m - s) : ℤ) := by
    have hlt_nat : 2 ^ (m - s) - 1 < 2 ^ (m - s) := Nat.sub_lt hpow_pos (by omega)
    exact_mod_cast hlt_nat
  have hsub_le_m : ((2 ^ (m - s) - 1 : ℕ) : ℤ) ≤ (2 ^ m : ℤ) := by
    have hle_nat : 2 ^ (m - s) - 1 ≤ 2 ^ m := le_trans (Nat.sub_le _ _) hpow_le
    exact_mod_cast hle_nat
  have hu_lt : |u| < (2 ^ (m - s) : ℤ) := lt_of_le_of_lt hu hsub_lt
  rcases le_total 0 u with hu0 | hu0
  · have huL : u ≤ (2 ^ m : ℤ) := by
      have habs : u = |u| := (abs_of_nonneg hu0).symm
      linarith
    rw [periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum P f hh hq hq2
        t₁ t₁' i j hu0 huL,
      aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster P hf hq hq2 ht₁ i j hu_lt,
      mul_zero]
  · have hneg0 : 0 ≤ -u := by omega
    have hnegL : -u ≤ (2 ^ m : ℤ) := by
      have habs : -u = |u| := (abs_of_nonpos hu0).symm
      linarith
    have hneg_lt : |-u| < (2 ^ (m - s) : ℤ) := by simpa [abs_neg] using hu_lt
    rw [← neg_neg u, periodicCrossCorr_neg,
      periodicCrossCorr_proposedZCZSeq_eq_two_mul_aperiodicCrossCorrSum P f hh hq hq2
        t₁' t₁ j i hneg0 hnegL,
      aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster P hf hq hq2 ht₁.symm j i
        hneg_lt,
      mul_zero, star_zero]

/-- Theorem 1: the proposed family
$\boldsymbol{\mathscr{Z}} = \{\boldsymbol{\mathscr{Z}}^{t_1} : 0 \le t_1 < 2^s\}$ is a multiple
ZCZ sequence set consisting of $2^s$ $(2^{k+1}, 2^m, 2^{m+k+2})$-ZCZ sequence sets with inter-set
zero cross-correlation zone (ZCCZ) equal to $2^{m-s} - 1$. -/
theorem isMultipleZCZSequenceSet_proposedMultipleZCZ
    {m k s q : ℕ} (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q) :
    IsMultipleZCZSequenceSet (2 ^ m) (2 ^ (m - s) - 1) (proposedMultipleZCZ P f h) := by
  rw [isMultipleZCZSequenceSet_iff]
  exact ⟨fun t₁ ↦ isZCZSequenceSet_proposedZCZSet P hf hh hq hq2 t₁,
    fun _ _ ht₁ i j _ hu ↦
      periodicCrossCorr_proposedZCZSeq_eq_zero_of_ne_cluster P hf hh hq hq2 ht₁ i j hu⟩

/-! ### Remark 1, Corollary 1, and Remark 2: Specialization, Union, and Optimality -/

/-- Remark 1: when $s = 0$ (no isolated vertices in $J_s$), the proposed construction reduces to a
single $(2^{k+1}, 2^m, 2^{m+k+2})$-ZCZ sequence set $\boldsymbol{\mathscr{Z}}^0$. -/
theorem isZCZSequenceSet_proposedZCZSet_zero
    {m k q : ℕ} (P : PathVariablePartition m k 0) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q) :
    IsZCZSequenceSet (2 ^ m) (proposedZCZSet P f h 0) :=
  isZCZSequenceSet_proposedZCZSet P hf hh hq hq2 0

/-- The flattened union of all $2^s$ sequence sets in `proposedMultipleZCZ P f h`, forming a single
set of $2^s \cdot 2^{k+1} = 2^{k+s+1}$ sequences of length $2^{m+k+2}$. -/
noncomputable def proposedUnionZCZSet {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (h : GBF (k + 2) 2) :
    Fin (2 ^ s * 2 ^ (k + 1)) → Fin (2 ^ (m + (k + 2))) → ℂ :=
  unionMultipleZCZ (proposedMultipleZCZ P f h)

theorem proposedUnionZCZSet_def {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (h : GBF (k + 2) 2) :
    proposedUnionZCZSet P f h = unionMultipleZCZ (proposedMultipleZCZ P f h) := by
  rfl

@[simp, grind =]
theorem proposedUnionZCZSet_apply {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (h : GBF (k + 2) 2) (idx : Fin (2 ^ s * 2 ^ (k + 1))) :
    proposedUnionZCZSet P f h idx =
      proposedZCZSeq P f h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rw [proposedUnionZCZSet_def, unionMultipleZCZ_apply]
  rfl

/-- Corollary 1: the union of all $2^s$ ZCZ sequence sets in the proposed construction is a
$(2^s \cdot 2^{k+1}, 2^{m-s} - 1, 2^{m+k+2})$-ZCZ sequence set. -/
theorem isZCZSequenceSet_proposedUnionZCZSet
    {m k s q : ℕ} (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    {h : GBF (k + 2) 2} (hh : IsLGPBooleanFunction h) (hq : Even q) (hq2 : 2 ≤ q) :
    IsZCZSequenceSet (2 ^ (m - s) - 1) (proposedUnionZCZSet P f h) := by
  have hZc : 2 ^ (m - s) - 1 ≤ 2 ^ m :=
    le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (Nat.sub_le m s))
  exact (isMultipleZCZSequenceSet_proposedMultipleZCZ P hf hh hq hq2).isZCZSequenceSet_union hZc

/-- The total number of sequences in the union of the $2^s$ sequence sets of size $2^{k+1}$ equals
$2^{k+s+1}$. -/
theorem card_proposedUnionZCZSet (k s : ℕ) :
    2 ^ s * 2 ^ (k + 1) = 2 ^ (k + s + 1) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- Corollary 1: the parameter triple $(2^{k+s+1}, 2^{m-s} - 1, 2^{m+k+2})$ of the union ZCZ
sequence set is binary near-optimal (`IsBinaryNearOptimalZCZParams`). -/
theorem isBinaryNearOptimalZCZParams_proposedUnion {m k s : ℕ}
    (P : PathVariablePartition m k s) :
    IsBinaryNearOptimalZCZParams (2 ^ (k + s + 1)) (2 ^ (m - s) - 1) (2 ^ (m + (k + 2))) := by
  rw [isBinaryNearOptimalZCZParams_iff]
  have hpow_pos : 1 ≤ 2 ^ (m - s) := Nat.two_pow_pos (m - s)
  have hsub : ((2 ^ (m - s) - 1 : ℕ) : ℝ) + 1 = ((2 ^ (m - s) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hpow_pos
  rw [hsub]
  have hnum :
      (2 : ℝ) * ((2 ^ (k + s + 1) : ℕ) : ℝ) * ((2 ^ (m - s) : ℕ) : ℝ) =
        ((2 ^ (m + (k + 2)) : ℕ) : ℝ) := by
    have hnat : 2 * 2 ^ (k + s + 1) * 2 ^ (m - s) = 2 ^ (m + (k + 2)) := by
      calc
        2 * 2 ^ (k + s + 1) * 2 ^ (m - s)
          = 2 ^ 1 * 2 ^ (k + s + 1) * 2 ^ (m - s) := by rw [pow_one]
        _ = 2 ^ (1 + (k + s + 1) + (m - s)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (m + (k + 2)) := by
          congr 1
          have := P.hs; have := P.hk; omega
    exact_mod_cast hnat
  rw [hnum, div_self (by positivity)]

/-- The unsimplified parameter triple $(2^s \cdot 2^{k+1}, 2^{m-s} - 1, 2^{m+k+2})$ of
`proposedUnionZCZSet` is binary near-optimal (`IsBinaryNearOptimalZCZParams`). -/
theorem isBinaryNearOptimalZCZParams_proposedUnion_mul {m k s : ℕ}
    (P : PathVariablePartition m k s) :
    IsBinaryNearOptimalZCZParams (2 ^ s * 2 ^ (k + 1)) (2 ^ (m - s) - 1) (2 ^ (m + (k + 2))) := by
  rw [card_proposedUnionZCZSet k s]
  exact isBinaryNearOptimalZCZParams_proposedUnion P

/-- Remark 2: the binary ZCZ performance parameter
$\rho_1 = \frac{2 \cdot 2^{k+1} \cdot 2^m}{2^{m+k+2}}$ of each individual sequence set
$\boldsymbol{\mathscr{Z}}^{t_1}$ equals $1$. -/
theorem binaryZCZPerformanceParam_proposedZCZSet_eq_one (m k : ℕ) :
    binaryZCZPerformanceParam (2 ^ (k + 1)) (2 ^ m) (2 ^ (m + (k + 2))) = 1 := by
  rw [binaryZCZPerformanceParam_def]
  have hnum : (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) =
      ((2 ^ (m + (k + 2)) : ℕ) : ℝ) := by
    have hnat : 2 * 2 ^ (k + 1) * 2 ^ m = 2 ^ (m + (k + 2)) := by
      calc
        2 * 2 ^ (k + 1) * 2 ^ m = 2 ^ 1 * 2 ^ (k + 1) * 2 ^ m := by rw [pow_one]
        _ = 2 ^ (1 + (k + 1) + m) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (m + (k + 2)) := by congr 1; omega
    exact_mod_cast hnat
  rw [hnum, div_self (by positivity)]

/-- Remark 2: each individual sequence set $\boldsymbol{\mathscr{Z}}^{t_1}$ achieves binary-optimal
ZCZ parameters $(2^{k+1}, 2^m, 2^{m+k+2})$ (`IsBinaryOptimalZCZParams`). -/
theorem isBinaryOptimalZCZParams_proposedZCZSet (m k : ℕ) :
    IsBinaryOptimalZCZParams (2 ^ (k + 1)) (2 ^ m) (2 ^ (m + (k + 2))) := by
  rw [isBinaryOptimalZCZParams_iff]
  exact binaryZCZPerformanceParam_proposedZCZSet_eq_one m k

/-- Remark 2: for $s \le m$, the binary ZCZ performance parameter $\rho_2$ of the union ZCZ
sequence set equals $1 - \frac{1}{2^{m-s}}$. -/
theorem binaryZCZPerformanceParam_proposedUnion_eq (m k s : ℕ) (hs : s ≤ m) :
    binaryZCZPerformanceParam (2 ^ (k + s + 1)) (2 ^ (m - s) - 1) (2 ^ (m + (k + 2))) =
      1 - 1 / (2 ^ (m - s) : ℝ) := by
  rw [binaryZCZPerformanceParam_def]
  have hpow_pos : 1 ≤ 2 ^ (m - s) := Nat.two_pow_pos (m - s)
  have hcast_sub : ((2 ^ (m - s) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (m - s) - 1 := by
    rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hden : ((2 ^ (m + (k + 2)) : ℕ) : ℝ) =
      (2 : ℝ) * ((2 ^ (k + s + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (m - s) := by
    have hnat : 2 ^ (m + (k + 2)) = 2 * 2 ^ (k + s + 1) * 2 ^ (m - s) := by
      calc
        2 ^ (m + (k + 2)) = 2 ^ (1 + (k + s + 1) + (m - s)) := by congr 1; omega
        _ = 2 ^ 1 * 2 ^ (k + s + 1) * 2 ^ (m - s) := by rw [Nat.pow_add, Nat.pow_add]
        _ = 2 * 2 ^ (k + s + 1) * 2 ^ (m - s) := by rw [pow_one]
    exact_mod_cast hnat
  rw [hcast_sub, hden]
  have hA : (2 : ℝ) * ((2 ^ (k + s + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hB : (2 : ℝ) ^ (m - s) ≠ 0 := by positivity
  field_simp

/-- Remark 2: for $s \le m$, the binary ZCZ performance parameter $\rho_2$ of the union ZCZ
sequence set satisfies $\rho_2 \le 1$. -/
theorem binaryZCZPerformanceParam_proposedUnion_le_one (m k s : ℕ) (hs : s ≤ m) :
    binaryZCZPerformanceParam (2 ^ (k + s + 1)) (2 ^ (m - s) - 1) (2 ^ (m + (k + 2))) ≤ 1 := by
  rw [binaryZCZPerformanceParam_proposedUnion_eq m k s hs]
  have hpos : (0 : ℝ) ≤ 1 / (2 ^ (m - s) : ℝ) := by positivity
  linarith

/-- Remark 2: as the number of variables $m$ tends to infinity, the binary ZCZ performance
parameter $\rho_2$ of the union ZCZ sequence set converges to $1$. -/
theorem tendsto_binaryZCZPerformanceParam_proposedUnion (k s : ℕ) :
    Filter.Tendsto
      (fun m ↦ binaryZCZPerformanceParam (2 ^ (k + s + 1)) (2 ^ (m - s) - 1) (2 ^ (m + (k + 2))))
      Filter.atTop (nhds 1) := by
  have heq :
      (fun m ↦ binaryZCZPerformanceParam (2 ^ (k + s + 1)) (2 ^ (m - s) - 1) (2 ^ (m + (k + 2))))
        =ᶠ[Filter.atTop]
      (fun m ↦ (1 : ℝ) - ((1 / 2 : ℝ) ^ (m - s))) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨s, fun m hm ↦ ?_⟩
    rw [binaryZCZPerformanceParam_proposedUnion_eq m k s hm, one_div_pow]
  rw [Filter.tendsto_congr' heq]
  have hsub : Filter.Tendsto (fun m : ℕ ↦ m - s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + s, fun m hm ↦ by omega⟩
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcomp : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m - s)) Filter.atTop (nhds 0) :=
    hpow.comp hsub
  simpa using tendsto_const_nhds.sub hcomp

end Papers.arxiv_2301_02144
