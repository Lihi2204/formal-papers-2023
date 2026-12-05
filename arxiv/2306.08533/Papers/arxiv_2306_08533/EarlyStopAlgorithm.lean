module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import Papers.arxiv_2306_08533.ChenLiuDecoding
public import Papers.arxiv_2306_08533.ComplexityAnalysis
public import Papers.arxiv_2306_08533.MalfunctionPartitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Early-Stopped Berlekamp--Massey Algorithms, Latency Bounds, and Malfunction Bridges

This module formalizes Algorithms 1, 2, and 3 (`ES version 1`, `ES version 2`, and
`ES version 3`), their characteristic-$2$ even-step binary Berlekamp--Massey counterparts,
register-length monotonicity, early-stopping latency bounds, exact decoding theorems, the
`Heuristic 1`--`Heuristic 2` supercode malfunction bridge, and the finite-field multiplicative
complexity upper-bound bridge from Hong-fu Chou, *Early-Stopped Technique for BCH Decoding
Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.berlekampMasseyRun_lfsrLen_mono`,
  `Papers.arxiv_2306_08533.binaryBMRun_lfsrLen_mono`,
  `Papers.arxiv_2306_08533.berlekampMasseyRun_sup_lfsrLen_eq`: monotonicity of the BM LFSR
  register length, justifying $\delta_{\max}(j) = L_j$.
* `Papers.arxiv_2306_08533.ConsecutiveZeroDisc`, `Papers.arxiv_2306_08533.ES1StopAt`,
  `Papers.arxiv_2306_08533.ES2StopAt`, `Papers.arxiv_2306_08533.ES3StopAt`,
  `Papers.arxiv_2306_08533.es1StopStep`, `Papers.arxiv_2306_08533.es2StopStep`,
  `Papers.arxiv_2306_08533.es3StopStep`, `Papers.arxiv_2306_08533.es1BMRun`,
  `Papers.arxiv_2306_08533.es2BMRun`, `Papers.arxiv_2306_08533.es3BMRun`,
  `Papers.arxiv_2306_08533.es1Decode`, `Papers.arxiv_2306_08533.es2Decode`,
  `Papers.arxiv_2306_08533.es3Decode`, `Papers.arxiv_2306_08533.BinaryConsecutiveZeroDisc`,
  `Papers.arxiv_2306_08533.binaryES3StopStep`, `Papers.arxiv_2306_08533.binaryES3BMRun`,
  `Papers.arxiv_2306_08533.binaryES3Decode`: early-stopping predicates, stopping steps, BM
  states, and five-step BCH decoders for Algorithms 1, 2, and 3 and binary BM.
* `Papers.arxiv_2306_08533.es3StopStep_le_two_mul_add`,
  `Papers.arxiv_2306_08533.binaryES3StopStep_le_add`,
  `Papers.arxiv_2306_08533.es1Decode_eq_codeword`,
  `Papers.arxiv_2306_08533.es2Decode_eq_codeword`,
  `Papers.arxiv_2306_08533.es3Decode_eq_codeword`,
  `Papers.arxiv_2306_08533.binaryES3Decode_eq_codeword`,
  `Papers.arxiv_2306_08533.es1StopStep_eq_of_two_mul_le`,
  `Papers.arxiv_2306_08533.es2StopStep_eq_of_two_mul_le`,
  `Papers.arxiv_2306_08533.es3Decode_codeword`,
  `Papers.arxiv_2306_08533.es3Decode_of_hammingNorm_eq_one`: termination within $2e + \kappa$
  (and $e + \kappa$ binary steps) and exact recovery, including unconditional exactness for
  $e = 0$ and $e = 1$.
* `Papers.arxiv_2306_08533.es3StopStep_lt_two_mul_of_malfunction`,
  `Papers.arxiv_2306_08533.binaryES3StopStep_lt_hammingNorm_of_malfunction`,
  `Papers.arxiv_2306_08533.hammingNorm_chienErrorVector_le_lfsrLen`,
  `Papers.arxiv_2306_08533.es3_malfunction_mem_supercode_diff`,
  `Papers.arxiv_2306_08533.es3_single_error_hypothesis_supercode_diff`,
  `Papers.arxiv_2306_08533.exists_gf8_es3_malfunction_and_recovery_witness`: bridge from
  premature early stopping to supercode-difference malfunction events and a concrete
  $\mathrm{GF}(2^3)$ witness.
* `Papers.arxiv_2306_08533.bmStepMulCount`, `Papers.arxiv_2306_08533.bmRunMulCount`,
  `Papers.arxiv_2306_08533.bmRunMulCount_le_complexityBM`,
  `Papers.arxiv_2306_08533.bmRunMulCount_le_complexityESBM`,
  `Papers.arxiv_2306_08533.bmRunMulCount_le_complexityES3`,
  `Papers.arxiv_2306_08533.bmRunMulCount_lt_complexityESBM_of_lt`: state-level finite-field
  multiplication counting and upper bounds by `complexityBM`, `complexityESBM`, and
  `complexityES3`.

## Source correspondence

Formalizes Sections 2.1--2.2 (lines 106--115, 139--164) and Section 3 (lines 165--177, Table I)
of `esbm010821.tex` (`arXiv:2306.08533v1`).
-/

public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset InformationTheory Polynomial TauCeti

/-! ### 1. Register-Length Monotonicity and Maximum Error-Locator Degree -/

private lemma lfsrLen_le_step {K : Type*} [Field K] (S : ℕ → K) (k : ℕ) (st : BMState K) :
    st.lfsrLen ≤ (st.step S k).lfsrLen := by
  by_cases hd : st.discrepancy S k = 0
  · rw [BMState.step_of_discrepancy_eq_zero hd]
  · by_cases hk : 2 * st.lfsrLen ≤ k
    · rw [BMState.step_of_discrepancy_ne_zero_of_le hd hk]; dsimp only; omega
    · rw [BMState.step_of_discrepancy_ne_zero_of_lt hd (Nat.lt_of_not_le hk)]

private lemma lfsrLen_le_binaryBMStep {K : Type*} [Field K] (S : ℕ → K) (μ : ℕ)
    (st : BMState K) : st.lfsrLen ≤ (binaryBMStep S μ st).lfsrLen := by
  by_cases hd : st.discrepancy S (2 * μ) = 0
  · rw [binaryBMStep_of_discrepancy_eq_zero hd]
  · by_cases hμ : st.lfsrLen ≤ μ
    · rw [binaryBMStep_of_discrepancy_ne_zero_of_le hd hμ]; dsimp only; omega
    · rw [binaryBMStep_of_discrepancy_ne_zero_of_lt hd (Nat.lt_of_not_le hμ)]

/-- `(berlekampMasseyRun S k).lfsrLen` is monotone nondecreasing in `k`. -/
theorem berlekampMasseyRun_lfsrLen_mono {K : Type*} [Field K] (S : ℕ → K) :
    Monotone (fun k ↦ (berlekampMasseyRun S k).lfsrLen) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [berlekampMasseyRun_succ]; exact lfsrLen_le_step S k (berlekampMasseyRun S k)

/-- `(binaryBMRun S μ).lfsrLen` is monotone nondecreasing in `μ`. -/
theorem binaryBMRun_lfsrLen_mono {K : Type*} [Field K] (S : ℕ → K) :
    Monotone (fun μ ↦ (binaryBMRun S μ).lfsrLen) :=
  monotone_nat_of_le_succ fun μ ↦ by
    rw [binaryBMRun_succ]; exact lfsrLen_le_binaryBMStep S μ (binaryBMRun S μ)

/-- Monotonicity of `lfsrLen` implies $\delta_{\max}(j) = \sup_{k \le j} L_k = L_j$. -/
@[simp]
theorem berlekampMasseyRun_sup_lfsrLen_eq {K : Type*} [Field K] (S : ℕ → K) (j : ℕ) :
    (Finset.range (j + 1)).sup (fun k ↦ (berlekampMasseyRun S k).lfsrLen) =
      (berlekampMasseyRun S j).lfsrLen :=
  le_antisymm
    (Finset.sup_le fun _ hk ↦
      berlekampMasseyRun_lfsrLen_mono S (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (Finset.le_sup (f := fun k ↦ (berlekampMasseyRun S k).lfsrLen)
      (Finset.mem_range.mpr (Nat.lt_succ_self j)))

/-! ### 2. Early-Stopping Predicates, Stopping Steps, and Decoders -/

/-- Consecutive-zero discrepancy window predicate: `κ ≤ j` and `d_{j - κ} = … = d_{j - 1} = 0`.
-/
def ConsecutiveZeroDisc {K : Type*} [Field K] (S : ℕ → K) (j κ : ℕ) : Prop :=
  κ ≤ j ∧ ∀ i, j - κ ≤ i → i < j → berlekampMasseyDisc S i = 0

/-- Definitional expansion of `ConsecutiveZeroDisc`. -/
theorem consecutiveZeroDisc_def {K : Type*} [Field K] (S : ℕ → K) (j κ : ℕ) :
    ConsecutiveZeroDisc S j κ =
      (κ ≤ j ∧ ∀ i, j - κ ≤ i → i < j → berlekampMasseyDisc S i = 0) := by rfl

/-- Logical equivalence expanding `ConsecutiveZeroDisc S j κ`. -/
@[simp, grind =]
theorem consecutiveZeroDisc_iff {K : Type*} [Field K] (S : ℕ → K) (j κ : ℕ) :
    ConsecutiveZeroDisc S j κ ↔
      κ ≤ j ∧ ∀ i, j - κ ≤ i → i < j → berlekampMasseyDisc S i = 0 := by rfl

/-- Hybrid degree-and-four-zero early-stopping predicate (`ES1StopAt`) at BM iteration `j`. -/
def ES1StopAt {K : Type*} [Field K] (S : ℕ → K) (t j : ℕ) : Prop :=
  4 ≤ j ∧ t + (berlekampMasseyRun S j).lfsrLen / 2 = j ∧ ConsecutiveZeroDisc S j 4

/-- Definitional expansion of `ES1StopAt`. -/
theorem es1StopAt_def {K : Type*} [Field K] (S : ℕ → K) (t j : ℕ) :
    ES1StopAt S t j =
      (4 ≤ j ∧ t + (berlekampMasseyRun S j).lfsrLen / 2 = j ∧
        ConsecutiveZeroDisc S j 4) := by rfl

/-- Logical equivalence expanding `ES1StopAt S t j`. -/
@[simp, grind =]
theorem es1StopAt_iff {K : Type*} [Field K] (S : ℕ → K) (t j : ℕ) :
    ES1StopAt S t j ↔
      4 ≤ j ∧ t + (berlekampMasseyRun S j).lfsrLen / 2 = j ∧
        ConsecutiveZeroDisc S j 4 := by rfl

/-- Hybrid degree-and-six-zero early-stopping predicate (`ES2StopAt`) at BM iteration `j`. -/
def ES2StopAt {K : Type*} [Field K] (S : ℕ → K) (t j : ℕ) : Prop :=
  6 ≤ j ∧ t + (berlekampMasseyRun S j).lfsrLen / 2 = j ∧ ConsecutiveZeroDisc S j 6

/-- Definitional expansion of `ES2StopAt`. -/
theorem es2StopAt_def {K : Type*} [Field K] (S : ℕ → K) (t j : ℕ) :
    ES2StopAt S t j =
      (6 ≤ j ∧ t + (berlekampMasseyRun S j).lfsrLen / 2 = j ∧
        ConsecutiveZeroDisc S j 6) := by rfl

/-- Logical equivalence expanding `ES2StopAt S t j`. -/
@[simp, grind =]
theorem es2StopAt_iff {K : Type*} [Field K] (S : ℕ → K) (t j : ℕ) :
    ES2StopAt S t j ↔
      6 ≤ j ∧ t + (berlekampMasseyRun S j).lfsrLen / 2 = j ∧
        ConsecutiveZeroDisc S j 6 := by rfl

/-- Pure `κ`-consecutive-zero early-stopping predicate (`ES3StopAt`) at BM iteration `j`. -/
def ES3StopAt {K : Type*} [Field K] (S : ℕ → K) (j κ : ℕ) : Prop :=
  ConsecutiveZeroDisc S j κ

/-- Definitional expansion of `ES3StopAt`. -/
theorem es3StopAt_def {K : Type*} [Field K] (S : ℕ → K) (j κ : ℕ) :
    ES3StopAt S j κ = ConsecutiveZeroDisc S j κ := by rfl

/-- Logical equivalence expanding `ES3StopAt S j κ`. -/
@[simp, grind =]
theorem es3StopAt_iff {K : Type*} [Field K] (S : ℕ → K) (j κ : ℕ) :
    ES3StopAt S j κ ↔ ConsecutiveZeroDisc S j κ := by rfl

/-- Minimal stopping iteration satisfying `ES1StopAt S t`, capped at `2 * t`. -/
noncomputable def es1StopStep {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) : ℕ := by
  classical exact if h : ∃ j ≤ 2 * t, ES1StopAt S t j then Nat.find h else 2 * t

/-- Definitional expansion of `es1StopStep`. -/
theorem es1StopStep_def {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) :
    es1StopStep S t = by
      classical exact if h : ∃ j ≤ 2 * t, ES1StopAt S t j then Nat.find h else 2 * t := by rfl

/-- Minimal stopping iteration satisfying `ES2StopAt S t`, capped at `2 * t`. -/
noncomputable def es2StopStep {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) : ℕ := by
  classical exact if h : ∃ j ≤ 2 * t, ES2StopAt S t j then Nat.find h else 2 * t

/-- Definitional expansion of `es2StopStep`. -/
theorem es2StopStep_def {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) :
    es2StopStep S t = by
      classical exact if h : ∃ j ≤ 2 * t, ES2StopAt S t j then Nat.find h else 2 * t := by rfl

/-- Minimal stopping iteration satisfying `ES3StopAt` with window `κ`, capped at `2 * t`. -/
noncomputable def es3StopStep {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) : ℕ := by
  classical exact if h : ∃ j ≤ 2 * t, ES3StopAt S j κ then Nat.find h else 2 * t

/-- Definitional expansion of `es3StopStep`. -/
theorem es3StopStep_def {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) :
    es3StopStep S t κ = by
      classical exact if h : ∃ j ≤ 2 * t, ES3StopAt S j κ then Nat.find h else 2 * t := by rfl

/-- Early-stopped BM state at `es1StopStep S t`. -/
noncomputable def es1BMRun {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) : BMState K :=
  berlekampMasseyRun S (es1StopStep S t)

/-- Definitional expansion of `es1BMRun`. -/
@[simp, grind =]
theorem es1BMRun_def {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) :
    es1BMRun S t = berlekampMasseyRun S (es1StopStep S t) := by rfl

/-- Early-stopped BM state at `es2StopStep S t`. -/
noncomputable def es2BMRun {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) : BMState K :=
  berlekampMasseyRun S (es2StopStep S t)

/-- Definitional expansion of `es2BMRun`. -/
@[simp, grind =]
theorem es2BMRun_def {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) :
    es2BMRun S t = berlekampMasseyRun S (es2StopStep S t) := by rfl

/-- Early-stopped BM state at `es3StopStep S t κ`. -/
noncomputable def es3BMRun {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) : BMState K :=
  berlekampMasseyRun S (es3StopStep S t κ)

/-- Definitional expansion of `es3BMRun`. -/
@[simp, grind =]
theorem es3BMRun_def {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) :
    es3BMRun S t κ = berlekampMasseyRun S (es3StopStep S t κ) := by rfl

/-- Five-step BCH decoder stopped at `es1StopStep (bchSyndrome α r) t`. -/
noncomputable def es1Decode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t : ℕ) : Fin n → ZMod 2 :=
  bchDecodeStep α r (es1StopStep (bchSyndrome α r) t)

/-- Definitional expansion of `es1Decode`. -/
theorem es1Decode_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t : ℕ) :
    es1Decode α r t = bchDecodeStep α r (es1StopStep (bchSyndrome α r) t) := by rfl

/-- Coordinatewise evaluation of `es1Decode`. -/
@[simp, grind =]
theorem es1Decode_apply {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t : ℕ) (i : Fin n) :
    es1Decode α r t i = bchDecodeStep α r (es1StopStep (bchSyndrome α r) t) i := by rfl

/-- Five-step BCH decoder stopped at `es2StopStep (bchSyndrome α r) t`. -/
noncomputable def es2Decode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t : ℕ) : Fin n → ZMod 2 :=
  bchDecodeStep α r (es2StopStep (bchSyndrome α r) t)

/-- Definitional expansion of `es2Decode`. -/
theorem es2Decode_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t : ℕ) :
    es2Decode α r t = bchDecodeStep α r (es2StopStep (bchSyndrome α r) t) := by rfl

/-- Coordinatewise evaluation of `es2Decode`. -/
@[simp, grind =]
theorem es2Decode_apply {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t : ℕ) (i : Fin n) :
    es2Decode α r t i = bchDecodeStep α r (es2StopStep (bchSyndrome α r) t) i := by rfl

/-- Five-step BCH decoder stopped at `es3StopStep (bchSyndrome α r) t κ`. -/
noncomputable def es3Decode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t κ : ℕ) : Fin n → ZMod 2 :=
  bchDecodeStep α r (es3StopStep (bchSyndrome α r) t κ)

/-- Definitional expansion of `es3Decode`. -/
theorem es3Decode_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t κ : ℕ) :
    es3Decode α r t κ = bchDecodeStep α r (es3StopStep (bchSyndrome α r) t κ) := by rfl

/-- Coordinatewise evaluation of `es3Decode`. -/
@[simp, grind =]
theorem es3Decode_apply {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t κ : ℕ) (i : Fin n) :
    es3Decode α r t κ i = bchDecodeStep α r (es3StopStep (bchSyndrome α r) t κ) i := by rfl

/-- Consecutive-zero discrepancy predicate for characteristic-$2$ even-step binary BM. -/
def BinaryConsecutiveZeroDisc {K : Type*} [Field K] (S : ℕ → K) (μ κ : ℕ) : Prop :=
  κ ≤ μ ∧ ∀ i, μ - κ ≤ i → i < μ → binaryBMDisc S i = 0

/-- Definitional expansion of `BinaryConsecutiveZeroDisc`. -/
theorem binaryConsecutiveZeroDisc_def {K : Type*} [Field K] (S : ℕ → K) (μ κ : ℕ) :
    BinaryConsecutiveZeroDisc S μ κ =
      (κ ≤ μ ∧ ∀ i, μ - κ ≤ i → i < μ → binaryBMDisc S i = 0) := by rfl

/-- Logical equivalence expanding `BinaryConsecutiveZeroDisc S μ κ`. -/
@[simp, grind =]
theorem binaryConsecutiveZeroDisc_iff {K : Type*} [Field K] (S : ℕ → K) (μ κ : ℕ) :
    BinaryConsecutiveZeroDisc S μ κ ↔
      κ ≤ μ ∧ ∀ i, μ - κ ≤ i → i < μ → binaryBMDisc S i = 0 := by rfl

/-- Minimal binary BM iteration satisfying `BinaryConsecutiveZeroDisc` with window `κ`,
capped at `t`. -/
noncomputable def binaryES3StopStep {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) : ℕ := by
  classical exact if h : ∃ μ ≤ t, BinaryConsecutiveZeroDisc S μ κ then Nat.find h else t

/-- Definitional expansion of `binaryES3StopStep`. -/
theorem binaryES3StopStep_def {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) :
    binaryES3StopStep S t κ = by
      classical
      exact if h : ∃ μ ≤ t, BinaryConsecutiveZeroDisc S μ κ then Nat.find h else t := by rfl

/-- Early-stopped binary BM state at `binaryES3StopStep S t κ`. -/
noncomputable def binaryES3BMRun {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) : BMState K :=
  binaryBMRun S (binaryES3StopStep S t κ)

/-- Definitional expansion of `binaryES3BMRun`. -/
@[simp, grind =]
theorem binaryES3BMRun_def {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) :
    binaryES3BMRun S t κ = binaryBMRun S (binaryES3StopStep S t κ) := by rfl

/-- Five-step binary BCH decoder using `binaryES3StopStep`. -/
noncomputable def binaryES3Decode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t κ : ℕ) : Fin n → ZMod 2 :=
  binaryBCHDecodeStep α r (binaryES3StopStep (bchSyndrome α r) t κ)

/-- Definitional expansion of `binaryES3Decode`. -/
theorem binaryES3Decode_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t κ : ℕ) :
    binaryES3Decode α r t κ =
      binaryBCHDecodeStep α r (binaryES3StopStep (bchSyndrome α r) t κ) := by rfl

/-- Coordinatewise evaluation of `binaryES3Decode`. -/
@[simp, grind =]
theorem binaryES3Decode_apply {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (t κ : ℕ) (i : Fin n) :
    binaryES3Decode α r t κ i =
      binaryBCHDecodeStep α r (binaryES3StopStep (bchSyndrome α r) t κ) i := by rfl

/-! ### 3. Termination Latency Bounds and Exact Decoding Guarantees -/

private lemma find_or_cap_le {P : ℕ → Prop} (B : ℕ) :
    (by classical exact if h : ∃ j ≤ B, P j then Nat.find h else B) ≤ B := by
  classical split_ifs with h; exacts [(Nat.find_spec h).1, le_rfl]

private lemma find_or_cap_le_of {P : ℕ → Prop} {B j : ℕ} (hj : j ≤ B) (hP : P j) :
    (by classical exact if h : ∃ m ≤ B, P m then Nat.find h else B) ≤ j := by
  classical split_ifs with hex; exacts [Nat.find_min' hex ⟨hj, hP⟩, absurd ⟨j, hj, hP⟩ hex]

private lemma le_find_or_cap_of_forall_lt {P : ℕ → Prop} {B M : ℕ} (hMB : M ≤ B)
    (hnot : ∀ j < M, ¬ P j) :
    M ≤ (by classical exact if h : ∃ m ≤ B, P m then Nat.find h else B) := by
  classical
  split_ifs with hex
  · by_contra! hlt; exact hnot (Nat.find hex) hlt (Nat.find_spec hex).2
  · exact hMB

private lemma find_or_cap_eq_min {P : ℕ → Prop} {B M : ℕ}
    (hP : M ≤ B → P M) (hnot : ∀ j < min B M, ¬ P j) :
    (by classical exact if h : ∃ m ≤ B, P m then Nat.find h else B) = min B M := by
  refine le_antisymm ?_ (le_find_or_cap_of_forall_lt (min_le_left B M) hnot)
  by_cases hMB : M ≤ B
  · rw [min_eq_right hMB]; exact find_or_cap_le_of hMB (hP hMB)
  · rw [min_eq_left (by omega)]; exact find_or_cap_le B

private lemma spec_of_find_or_cap_lt {P : ℕ → Prop} {B : ℕ}
    (hlt : (by classical exact if h : ∃ m ≤ B, P m then Nat.find h else B) < B) :
    P (by classical exact if h : ∃ m ≤ B, P m then Nat.find h else B) := by
  classical
  by_cases hex : ∃ m ≤ B, P m
  · simp only [hex, ↓reduceDIte]; exact (Nat.find_spec hex).2
  · simp only [hex, ↓reduceDIte, lt_irrefl] at hlt

private lemma berlekampMasseyRun_eq_of_disc_zero_range {K : Type*} [Field K] (S : ℕ → K)
    {u j : ℕ} (huj : u ≤ j) (hzero : ∀ i, u ≤ i → i < j → berlekampMasseyDisc S i = 0) :
    (berlekampMasseyRun S j).lfsrLen = (berlekampMasseyRun S u).lfsrLen ∧
      (berlekampMasseyRun S j).connPoly = (berlekampMasseyRun S u).connPoly := by
  induction j with
  | zero => obtain rfl : u = 0 := Nat.le_zero.mp huj; exact ⟨rfl, rfl⟩
  | succ m ih =>
    rcases Nat.le_succ_iff.mp huj with hum | rfl
    · have hdm : (berlekampMasseyRun S m).discrepancy S m = 0 :=
        hzero m hum (Nat.lt_succ_self m)
      rw [berlekampMasseyRun_succ, BMState.step_of_discrepancy_eq_zero hdm]
      exact ih hum fun i hi1 hi2 ↦ hzero i hi1 (Nat.lt_succ_of_lt hi2)
    · exact ⟨rfl, rfl⟩

/-- When `ConsecutiveZeroDisc S j κ` holds, the BM state polynomial and length at `j` match
those at `j - κ`, and `(berlekampMasseyRun S j).lfsrLen + κ ≤ j`. -/
theorem berlekampMasseyRun_eq_of_consecutiveZeroDisc {K : Type*} [Field K] {S : ℕ → K}
    {j κ : ℕ} (h : ConsecutiveZeroDisc S j κ) :
    (berlekampMasseyRun S j).lfsrLen = (berlekampMasseyRun S (j - κ)).lfsrLen ∧
      (berlekampMasseyRun S j).connPoly = (berlekampMasseyRun S (j - κ)).connPoly ∧
      (berlekampMasseyRun S j).lfsrLen + κ ≤ j := by
  obtain ⟨hκ, hzero⟩ := (consecutiveZeroDisc_iff S j κ).mp h
  obtain ⟨hlen, hconn⟩ := berlekampMasseyRun_eq_of_disc_zero_range S (Nat.sub_le j κ) hzero
  have hle := berlekampMasseyRun_lfsrLen_le S (j - κ)
  exact ⟨hlen, hconn, by omega⟩

/-- Horizon bounds capping `es1StopStep`, `es2StopStep`, and `es3StopStep` at `2 * t`, and
`binaryES3StopStep` at `t`. -/
theorem esStopStep_le_horizon {K : Type*} [Field K] (S : ℕ → K) (t κ : ℕ) :
    es1StopStep S t ≤ 2 * t ∧ es2StopStep S t ≤ 2 * t ∧
      es3StopStep S t κ ≤ 2 * t ∧ binaryES3StopStep S t κ ≤ t := by
  rw [es1StopStep_def, es2StopStep_def, es3StopStep_def, binaryES3StopStep_def]
  exact ⟨find_or_cap_le (2 * t), find_or_cap_le (2 * t),
    find_or_cap_le (2 * t), find_or_cap_le t⟩

/-- The degree-threshold condition keeps `t ≤ es1StopStep S t` and `t ≤ es2StopStep S t`. -/
theorem le_es1StopStep_and_es2StopStep {K : Type*} [Field K] (S : ℕ → K) (t : ℕ) :
    t ≤ es1StopStep S t ∧ t ≤ es2StopStep S t := by
  rw [es1StopStep_def, es2StopStep_def]
  refine ⟨le_find_or_cap_of_forall_lt (by omega) fun j hj hstop ↦ ?_,
    le_find_or_cap_of_forall_lt (by omega) fun j hj hstop ↦ ?_⟩
  · have hA := ((es1StopAt_iff S t j).mp hstop).2.1; omega
  · have hA := ((es2StopAt_iff S t j).mp hstop).2.1; omega

private lemma charP_two_of_zmod_two_alg {K : Type*} [Field K] [Algebra (ZMod 2) K] :
    CharP K 2 := by
  refine ⟨fun m ↦ ?_⟩
  rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 m, ← map_natCast (algebraMap (ZMod 2) K) m,
    map_eq_zero_iff _ (algebraMap (ZMod 2) K).injective]

private lemma binaryBMDisc_eq_zero_of_bch {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    {μ : ℕ} (hμ1 : hammingNorm e ≤ μ) (hμ2 : μ < t) :
    binaryBMDisc (bchSyndrome α (c + e)) μ = 0 := by
  have : CharP K 2 := charP_two_of_zmod_two_alg
  rw [binaryBMDisc_eq_berlekampMasseyDisc (bchSyndrome_two_mul_add_one_zmod α (c + e)) μ]
  exact berlekampMasseyDisc_eq_zero_of_bch hα hc (by omega) (by omega)

/-- When `2 * hammingNorm e + κ ≤ 2 * t`, `ES3StopAt` holds at `2 * hammingNorm e + κ`. -/
theorem es3StopAt_of_bch {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hκ : 2 * hammingNorm e + κ ≤ 2 * t) :
    ES3StopAt (bchSyndrome α (c + e)) (2 * hammingNorm e + κ) κ := by
  rw [es3StopAt_iff, consecutiveZeroDisc_iff]
  exact ⟨by omega, fun _ _ _ ↦ berlekampMasseyDisc_eq_zero_of_bch hα hc (by omega) (by omega)⟩

/-- Guaranteed `es3StopStep` termination within `min (2 * t) (2 * hammingNorm e + κ)` steps. -/
theorem es3StopStep_le_two_mul_add {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) :
    es3StopStep (bchSyndrome α (c + e)) t κ ≤ min (2 * t) (2 * hammingNorm e + κ) := by
  refine le_min (esStopStep_le_horizon _ t κ).2.2.1 ?_
  by_cases hκ : 2 * hammingNorm e + κ ≤ 2 * t
  · rw [es3StopStep_def]; exact find_or_cap_le_of hκ (es3StopAt_of_bch hα hc hκ)
  · exact (esStopStep_le_horizon _ t κ).2.2.1.trans (by omega)

/-- When `hammingNorm e + κ ≤ t`, `BinaryConsecutiveZeroDisc` holds at `hammingNorm e + κ`. -/
theorem binaryConsecutiveZeroDisc_of_bch {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hκ : hammingNorm e + κ ≤ t) :
    BinaryConsecutiveZeroDisc (bchSyndrome α (c + e)) (hammingNorm e + κ) κ := by
  rw [binaryConsecutiveZeroDisc_iff]
  exact ⟨by omega, fun _ _ _ ↦ binaryBMDisc_eq_zero_of_bch hα hc (by omega) (by omega)⟩

/-- Guaranteed `binaryES3StopStep` termination within `min t (hammingNorm e + κ)` iterations.
-/
theorem binaryES3StopStep_le_add {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) :
    binaryES3StopStep (bchSyndrome α (c + e)) t κ ≤ min t (hammingNorm e + κ) := by
  refine le_min (esStopStep_le_horizon _ t κ).2.2.2 ?_
  by_cases hκ : hammingNorm e + κ ≤ t
  · rw [binaryES3StopStep_def]
    exact find_or_cap_le_of hκ (binaryConsecutiveZeroDisc_of_bch hα hc hκ)
  · exact (esStopStep_le_horizon _ t κ).2.2.2.trans (by omega)

/-- Exact decoding guarantee for `es1Decode` whenever `2 * hammingNorm e ≤ es1StopStep S t`. -/
theorem es1Decode_eq_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hstop : 2 * hammingNorm e ≤ es1StopStep (bchSyndrome α (c + e)) t) :
    es1Decode α (c + e) t = c := by
  rw [es1Decode_def]
  exact bchDecodeStep_eq_codeword hα hc hstop (esStopStep_le_horizon _ t 0).1

/-- Exact decoding guarantee for `es2Decode` whenever `2 * hammingNorm e ≤ es2StopStep S t`. -/
theorem es2Decode_eq_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hstop : 2 * hammingNorm e ≤ es2StopStep (bchSyndrome α (c + e)) t) :
    es2Decode α (c + e) t = c := by
  rw [es2Decode_def]
  exact bchDecodeStep_eq_codeword hα hc hstop (esStopStep_le_horizon _ t 0).2.1

/-- Exact connection polynomial, register length, and codeword recovery for `es3Decode` under
non-premature stopping. -/
theorem es3Decode_eq_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hstop : 2 * hammingNorm e ≤ es3StopStep (bchSyndrome α (c + e)) t κ) :
    (es3BMRun (bchSyndrome α (c + e)) t κ).connPoly = errorLocatorPoly α e ∧
      (es3BMRun (bchSyndrome α (c + e)) t κ).lfsrLen = hammingNorm e ∧
      es3Decode α (c + e) t κ = c := by
  have hle := (esStopStep_le_horizon (bchSyndrome α (c + e)) t κ).2.2.1
  obtain ⟨hconn, hlen⟩ := berlekampMassey_eq_errorLocatorPoly hα hc hstop hle
  rw [es3BMRun_def, es3Decode_def]
  exact ⟨hconn, hlen, bchDecodeStep_eq_codeword hα hc hstop hle⟩

/-- Exact connection polynomial, register length, and codeword recovery for `binaryES3Decode`
under non-premature stopping. -/
theorem binaryES3Decode_eq_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hstop : hammingNorm e ≤ binaryES3StopStep (bchSyndrome α (c + e)) t κ) :
    (binaryES3BMRun (bchSyndrome α (c + e)) t κ).connPoly = errorLocatorPoly α e ∧
      (binaryES3BMRun (bchSyndrome α (c + e)) t κ).lfsrLen = hammingNorm e ∧
      binaryES3Decode α (c + e) t κ = c := by
  have hle := (esStopStep_le_horizon (bchSyndrome α (c + e)) t κ).2.2.2
  obtain ⟨hconn, hlen⟩ := binaryBM_eq_errorLocatorPoly hα hc hstop hle
  rw [binaryES3BMRun_def, binaryES3Decode_def]
  exact ⟨hconn, hlen, binaryBCHDecodeStep_eq_codeword hα hc hstop hle⟩

/-- Unconditional exact decoding for `es1Decode` and `es2Decode` when `2 * hammingNorm e ≤ t`.
-/
theorem es1Decode_and_es2Decode_eq_codeword_of_two_mul_le {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n t : ℕ} {α : K} (hα : IsPrimitiveRoot α n)
    {c e : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he : 2 * hammingNorm e ≤ t) :
    es1Decode α (c + e) t = c ∧ es2Decode α (c + e) t = c := by
  obtain ⟨ht1, ht2⟩ := le_es1StopStep_and_es2StopStep (bchSyndrome α (c + e)) t
  exact ⟨es1Decode_eq_codeword hα hc (he.trans ht1),
    es2Decode_eq_codeword hα hc (he.trans ht2)⟩

private lemma hybrid_stop_eq_of_two_mul_le {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) (he : 2 * hammingNorm e ≤ t)
    (hκ : 2 * hammingNorm e + κ ≤ t + hammingNorm e / 2) {P : ℕ → Prop}
    (hP : ∀ j, P j ↔ κ ≤ j ∧ t + (berlekampMasseyRun (bchSyndrome α (c + e)) j).lfsrLen / 2 = j
      ∧ ConsecutiveZeroDisc (bchSyndrome α (c + e)) j κ) :
    (by classical exact if h : ∃ j ≤ 2 * t, P j then Nat.find h else 2 * t) =
      t + hammingNorm e / 2 := by
  set S := bchSyndrome α (c + e)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : hammingNorm e = 0 := by rw [Subsingleton.elim e 0, hammingNorm_zero]
    rw [h0, Nat.zero_div, add_zero] at hκ ⊢
    have hgen : ∀ N, IsLFSRGenerator S N 1 0 := fun N ↦
      isLFSRGenerator_iff.mpr ⟨by simp, by simp, fun _ _ _ ↦ by simp [S, bchSyndrome_def]⟩
    have hL0 : ∀ j, (berlekampMasseyRun S j).lfsrLen = 0 := fun j ↦
      Nat.le_zero.mp (berlekampMasseyRun_minimal (hgen j))
    have hd0 : ∀ i, berlekampMasseyDisc S i = 0 := fun i ↦
      berlekampMasseyDisc_eq_zero_of_isLFSRGenerator (hgen (i + 1)) (by omega) (by omega)
    rw [find_or_cap_eq_min (M := t)
      (fun _ ↦ (hP t).mpr ⟨by omega, by simp [hL0],
        (consecutiveZeroDisc_iff S t κ).mpr ⟨by omega, fun i _ _ ↦ hd0 i⟩⟩)
      (fun j hj hPj ↦ by have hA := ((hP j).mp hPj).2.1; rw [hL0] at hA; omega)]
    omega
  have hα0 : α ≠ 0 := hα.ne_zero hn.ne'
  rw [find_or_cap_eq_min (M := t + hammingNorm e / 2)
    (fun hj_le ↦ by
      have hlen := (berlekampMassey_eq_errorLocatorPoly hα hc (e := e) (by omega) hj_le).2
      exact (hP _).mpr ⟨by omega, by rw [hlen], (consecutiveZeroDisc_iff _ _ _).mpr ⟨by omega,
        fun _ _ _ ↦ berlekampMasseyDisc_eq_zero_of_bch hα0 hc (by omega) (by omega)⟩⟩)
    (fun j hj hPj ↦ by
      have hA := ((hP j).mp hPj).2.1
      have hlen := (berlekampMassey_eq_errorLocatorPoly (M := j) hα hc (e := e)
        (by omega) (by omega)).2
      rw [hlen] at hA; omega)]
  omega

/-- Exact stopping step `t + hammingNorm e / 2` for `es1StopStep` when `2 * hammingNorm e ≤ t`
and `2 * hammingNorm e + 4 ≤ t + hammingNorm e / 2`. -/
theorem es1StopStep_eq_of_two_mul_le {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he : 2 * hammingNorm e ≤ t) (h4 : 2 * hammingNorm e + 4 ≤ t + hammingNorm e / 2) :
    es1StopStep (bchSyndrome α (c + e)) t = t + hammingNorm e / 2 := by
  rw [es1StopStep_def]
  exact hybrid_stop_eq_of_two_mul_le hα hc he h4 fun j ↦ es1StopAt_iff _ t j

/-- Exact stopping step `t + hammingNorm e / 2` for `es2StopStep` when `2 * hammingNorm e ≤ t`
and `2 * hammingNorm e + 6 ≤ t + hammingNorm e / 2`. -/
theorem es2StopStep_eq_of_two_mul_le {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he : 2 * hammingNorm e ≤ t) (h6 : 2 * hammingNorm e + 6 ≤ t + hammingNorm e / 2) :
    es2StopStep (bchSyndrome α (c + e)) t = t + hammingNorm e / 2 := by
  rw [es2StopStep_def]
  exact hybrid_stop_eq_of_two_mul_le hα hc he h6 fun j ↦ es2StopAt_iff _ t j

/-- On any valid codeword `c`, `es3StopStep` stops at `min (2 * t) κ`, `binaryES3StopStep`
stops at `min t κ`, and both `es3Decode` and `binaryES3Decode` recover `c` unconditionally. -/
theorem es3Decode_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) :
    es3StopStep (bchSyndrome α c) t κ = min (2 * t) κ ∧
      binaryES3StopStep (bchSyndrome α c) t κ = min t κ ∧
      es3Decode α c t κ = c ∧ binaryES3Decode α c t κ = c := by
  have : CharP K 2 := charP_two_of_zmod_two_alg
  have hc0 : c + 0 = c := add_zero c
  have hgen : IsLFSRGenerator (bchSyndrome α c) (2 * t) 1 0 :=
    isLFSRGenerator_iff.mpr ⟨by simp, by simp, fun k _ _ ↦ by
      simp [mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mp hc k (by omega)]⟩
  have hd0 : ∀ i < 2 * t, berlekampMasseyDisc (bchSyndrome α c) i = 0 := fun i hi ↦
    berlekampMasseyDisc_eq_zero_of_isLFSRGenerator hgen (by omega) hi
  have hbd0 : ∀ i < t, binaryBMDisc (bchSyndrome α c) i = 0 := fun i hi ↦ by
    rw [binaryBMDisc_eq_berlekampMasseyDisc (bchSyndrome_two_mul_add_one_zmod α c) i]
    exact hd0 (2 * i) (by omega)
  have hes_eq : es3StopStep (bchSyndrome α c) t κ = min (2 * t) κ := by
    rw [es3StopStep_def]
    exact find_or_cap_eq_min
      (fun _ ↦ (es3StopAt_iff _ κ κ).mpr
        ((consecutiveZeroDisc_iff _ κ κ).mpr ⟨le_rfl, fun i _ _ ↦ hd0 i (by omega)⟩))
      (fun j _ hst ↦ by
        have := ((consecutiveZeroDisc_iff _ j κ).mp ((es3StopAt_iff _ j κ).mp hst)).1; omega)
  have hbes_eq : binaryES3StopStep (bchSyndrome α c) t κ = min t κ := by
    rw [binaryES3StopStep_def]
    exact find_or_cap_eq_min
      (fun _ ↦ (binaryConsecutiveZeroDisc_iff _ κ κ).mpr
        ⟨le_rfl, fun i _ _ ↦ hbd0 i (by omega)⟩)
      (fun j _ hst ↦ by have := ((binaryConsecutiveZeroDisc_iff _ j κ).mp hst).1; omega)
  exact ⟨hes_eq, hbes_eq,
    by simpa only [hc0] using (es3Decode_eq_codeword (e := 0) (κ := κ) hα hc (by simp)).2.2,
    by simpa only [hc0] using (binaryES3Decode_eq_codeword (e := 0) (κ := κ) hα hc (by simp)).2.2⟩

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private lemma support_pi_single_one {n : ℕ} (i₀ : Fin n) :
    Finset.univ.filter (fun i : Fin n ↦ (Pi.single i₀ 1 : Fin n → ZMod 2) i ≠ 0) = {i₀} := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases h : i = i₀ <;> simp [h]

private lemma single_one_errorLocatorPoly {K : Type*} [Field K] {n : ℕ} (α : K) (i₀ : Fin n) :
    errorLocatorPoly α (Pi.single i₀ 1 : Fin n → ZMod 2) =
      1 - Polynomial.C (α ^ (i₀ : ℕ)) * Polynomial.X := by
  rw [errorLocatorPoly_def, support_pi_single_one, Finset.prod_singleton]

private lemma single_one_hammingNorm {n : ℕ} (i₀ : Fin n) :
    hammingNorm (Pi.single i₀ 1 : Fin n → ZMod 2) = 1 := by
  change (Finset.univ.filter (fun i : Fin n ↦ (Pi.single i₀ 1 : Fin n → ZMod 2) i ≠ 0)).card
    = 1
  rw [support_pi_single_one, Finset.card_singleton]

private lemma exists_eq_single_of_hammingNorm_eq_one {n : ℕ} {e : Fin n → ZMod 2}
    (he : hammingNorm e = 1) : ∃ i₀ : Fin n, e = (Pi.single i₀ 1 : Fin n → ZMod 2) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp he
  refine ⟨i₀, funext fun j ↦ ?_⟩
  by_cases hji : j = i₀
  · subst hji
    have hne := (Finset.mem_filter.mp (hi₀ ▸ Finset.mem_singleton_self j)).2
    rw [Pi.single_eq_same]
    rcases zmod2_cases (e j) with h0 | h1; exacts [absurd h0 hne, h1]
  · have hnot : j ∉ Finset.univ.filter (fun i : Fin n ↦ e i ≠ 0) := by
      rw [hi₀, Finset.mem_singleton]; exact hji
    have he0 : e j = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [he0]; symm; exact Pi.single_eq_of_ne hji 1

private lemma bchSyndrome_pi_single_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (α : K) (i₀ : Fin n) (k : ℕ) :
    bchSyndrome α (Pi.single i₀ 1 : Fin n → ZMod 2) k = (α ^ (i₀ : ℕ)) ^ (k + 1) := by
  rw [bchSyndrome_def, Finset.sum_eq_single i₀]
  · simp [pow_mul']
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- For any `1 ≤ t`, `1 ≤ κ`, and single-bit error `e`, `es3StopStep` stops at
`min (2 * t) (1 + κ)`, `binaryES3StopStep` stops at `min t (1 + κ)`, and both decoders recover
`c` unconditionally. -/
theorem es3Decode_of_hammingNorm_eq_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) (he1 : hammingNorm e = 1) :
    es3StopStep (bchSyndrome α (c + e)) t κ = min (2 * t) (1 + κ) ∧
      binaryES3StopStep (bchSyndrome α (c + e)) t κ = min t (1 + κ) ∧
      es3Decode α (c + e) t κ = c ∧ binaryES3Decode α (c + e) t κ = c := by
  obtain ⟨i₀, he_eq⟩ := exists_eq_single_of_hammingNorm_eq_one he1
  have hα0 : α ≠ 0 := hα.ne_zero (Fin.pos i₀).ne'
  set S := bchSyndrome α (c + e)
  have hS0_ne : S 0 ≠ 0 := by
    dsimp only [S]
    rw [bchSyndrome_add_eq_of_mem_narrowSenseBCHCode hc e (by omega), he_eq,
      bchSyndrome_pi_single_one, zero_add, pow_one]
    exact pow_ne_zero (i₀ : ℕ) hα0
  have hd0_ne : berlekampMasseyDisc S 0 ≠ 0 := by rwa [berlekampMasseyDisc_zero]
  have hbd0_ne : binaryBMDisc S 0 ≠ 0 := by rwa [binaryBMDisc_zero]
  have : CharP K 2 := charP_two_of_zmod_two_alg
  have hd1_zero : berlekampMasseyDisc S 1 = 0 :=
    berlekampMasseyDisc_odd_eq_zero_of_charP_two
      (bchSyndrome_two_mul_add_one_zmod α (c + e)) 0
  have hd_ge1 : ∀ i, 1 ≤ i → i < 2 * t → berlekampMasseyDisc S i = 0 := fun i hi1 hi2 ↦ by
    rcases eq_or_lt_of_le hi1 with rfl | _
    · exact hd1_zero
    · exact berlekampMasseyDisc_eq_zero_of_bch hα0 hc (by omega) hi2
  have hes_eq : es3StopStep S t κ = min (2 * t) (1 + κ) := by
    rw [es3StopStep_def]
    exact find_or_cap_eq_min
      (fun _ ↦ (es3StopAt_iff S (1 + κ) κ).mpr ((consecutiveZeroDisc_iff S (1 + κ) κ).mpr
        ⟨by omega, fun i _ _ ↦ hd_ge1 i (by omega) (by omega)⟩))
      (fun j hj hst ↦ by
        obtain ⟨_, hzero⟩ := (consecutiveZeroDisc_iff S j κ).mp ((es3StopAt_iff S j κ).mp hst)
        obtain rfl : j = κ := by omega
        exact hd0_ne (hzero 0 (by omega) (by omega)))
  have hbes_eq : binaryES3StopStep S t κ = min t (1 + κ) :=
    le_antisymm (by simpa only [he1] using binaryES3StopStep_le_add hα0 hc (e := e) (κ := κ)) <| by
      rw [binaryES3StopStep_def]
      refine le_find_or_cap_of_forall_lt (min_le_left _ _) fun μ _ hst ↦ ?_
      obtain ⟨_, hzero⟩ := (binaryConsecutiveZeroDisc_iff S μ κ).mp hst
      obtain rfl : μ = κ := by omega
      exact hbd0_ne (hzero 0 (by omega) (by omega))
  exact ⟨hes_eq, hbes_eq,
    (es3Decode_eq_codeword hα hc (by rw [hes_eq, he1]; omega)).2.2,
    (binaryES3Decode_eq_codeword hα hc (by rw [hbes_eq, he1]; omega)).2.2⟩

/-! ### 4. Supercode Malfunction Bridge -/

/-- If `es3Decode α (c + ξ) t κ ≠ c`, then `es3StopStep` stopped strictly before
`2 * hammingNorm ξ`, `ES3StopAt` holds at `j`, and `v + κ ≤ j < 2 * t` (when
`hammingNorm ξ ≤ t`). -/
theorem es3StopStep_lt_two_mul_of_malfunction {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c ξ : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) (hξ : hammingNorm ξ ≤ t)
    (hmf : es3Decode α (c + ξ) t κ ≠ c) :
    let S := bchSyndrome α (c + ξ)
    let j := es3StopStep S t κ
    j < 2 * hammingNorm ξ ∧ ES3StopAt S j κ ∧ (es3BMRun S t κ).lfsrLen + κ ≤ j := by
  dsimp only; set S := bchSyndrome α (c + ξ)
  have hlt : es3StopStep S t κ < 2 * hammingNorm ξ := by
    by_contra! hge; exact hmf (es3Decode_eq_codeword hα hc hge).2.2
  have hstop : ES3StopAt S (es3StopStep S t κ) κ := by
    have hlt2 : es3StopStep S t κ < 2 * t := by omega
    rw [es3StopStep_def] at hlt2 ⊢; exact spec_of_find_or_cap_lt hlt2
  rw [es3BMRun_def]
  exact ⟨hlt, hstop,
    (berlekampMasseyRun_eq_of_consecutiveZeroDisc ((es3StopAt_iff _ _ _).mp hstop)).2.2⟩

/-- If `binaryES3Decode α (c + ξ) t κ ≠ c` with `hammingNorm ξ ≤ t`, then `binaryES3StopStep`
stopped at `μ < hammingNorm ξ ≤ t` with `BinaryConsecutiveZeroDisc S μ κ`. -/
theorem binaryES3StopStep_lt_hammingNorm_of_malfunction {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n t κ : ℕ} {α : K} (hα : IsPrimitiveRoot α n)
    {c ξ : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hξ : hammingNorm ξ ≤ t) (hmf : binaryES3Decode α (c + ξ) t κ ≠ c) :
    let S := bchSyndrome α (c + ξ)
    let μ := binaryES3StopStep S t κ
    μ < hammingNorm ξ ∧ BinaryConsecutiveZeroDisc S μ κ := by
  dsimp only; set S := bchSyndrome α (c + ξ)
  have hlt : binaryES3StopStep S t κ < hammingNorm ξ := by
    by_contra! hge; exact hmf (binaryES3Decode_eq_codeword hα hc hge).2.2
  have hltt : binaryES3StopStep S t κ < t := by omega
  refine ⟨hlt, ?_⟩
  rw [binaryES3StopStep_def] at hltt ⊢; exact spec_of_find_or_cap_lt hltt

/-- At any BM step `j`, the Chien-search error weight is bounded above by
`(berlekampMasseyRun S j).lfsrLen`. -/
theorem hammingNorm_chienErrorVector_le_lfsrLen {K : Type*} [Field K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) (S : ℕ → K) (j : ℕ) :
    hammingNorm (chienErrorVector α n (berlekampMasseyRun S j).connPoly) ≤
      (berlekampMasseyRun S j).lfsrLen := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (chienErrorVector α 0 (berlekampMasseyRun S j).connPoly) 0,
      hammingNorm_zero]; exact Nat.zero_le _
  obtain ⟨hc0, hdeg, -⟩ := isLFSRGenerator_iff.mp (berlekampMasseyRun_isLFSRGenerator S j)
  set Λ := (berlekampMasseyRun S j).connPoly
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by
    change Λ.coeff 0 = 1 at hc0; rw [h0, Polynomial.coeff_zero] at hc0; exact zero_ne_one hc0
  let f : Fin n → K := fun i ↦ (α ^ (i : ℕ))⁻¹
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
    Fin.ext (hα.injOn_pow (Finset.mem_range.mpr i₁.2)
      (Finset.mem_range.mpr i₂.2) (inv_inj.mp heq))
  let supp := Finset.univ.filter (fun i : Fin n ↦ chienErrorVector α n Λ i ≠ 0)
  have hsub : supp.image f ⊆ Λ.roots.toFinset := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hne := (Finset.mem_filter.mp hi).2
    have hev : Λ.eval (f i) = 0 := by
      by_contra hnev; exact hne ((chienErrorVector_apply_eq_zero_iff α n Λ i).mpr hnev)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hΛ_ne).mpr hev)
  calc
    hammingNorm (chienErrorVector α n Λ)
        = (supp.image f).card := (Finset.card_image_of_injective supp hf_inj).symm
    _ ≤ Λ.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Λ.roots := Multiset.toFinset_card_le _
    _ ≤ Λ.natDegree := Polynomial.card_roots' Λ
    _ ≤ (berlekampMasseyRun S j).lfsrLen := hdeg

private lemma zmod_two_add_eq_add_sub {n : ℕ} (c ξ η : Fin n → ZMod 2) :
    (c + ξ) + η = c + (ξ - η) := by
  ext i
  rcases zmod2_cases (c i) with hc | hc <;> rcases zmod2_cases (ξ i) with hξ | hξ <;>
    rcases zmod2_cases (η i) with hη | hη <;>
    simp only [Pi.add_apply, Pi.sub_apply, hc, hξ, hη] <;> decide

private lemma hammingNorm_sub_le_add {n : ℕ} (ξ η : Fin n → ZMod 2) :
    hammingNorm (ξ - η) ≤ hammingNorm ξ + hammingNorm η := by
  have heq : hammingNorm (ξ - η) = hammingDist ξ η := by
    change (Finset.univ.filter fun m ↦ (ξ - η) m ≠ 0).card =
      (Finset.univ.filter fun m ↦ ξ m ≠ η m).card
    congr 1; ext m; simp [sub_eq_zero]
  rw [heq]
  simpa only [hammingDist_zero_right, hammingDist_zero_left] using hammingDist_triangle ξ 0 η

private lemma hammingDist_self_sub {n : ℕ} (ξ η : Fin n → ZMod 2) :
    hammingDist ξ (ξ - η) = hammingNorm η := by
  change (Finset.univ.filter fun m ↦ ξ m ≠ (ξ - η) m).card =
    (Finset.univ.filter fun m ↦ η m ≠ 0).card
  congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply]
  rcases zmod2_cases (ξ m) with hξ | hξ <;> rcases zmod2_cases (η m) with hη | hη <;>
    simp only [hξ, hη] <;> decide

/-- Supercode malfunction bridge: when a hypothesized error vector `η` (`hammingNorm η ≤ t`,
`η ≠ ξ`) matches the first `j ≤ 2 * t` syndromes of `c + ξ` (`hammingNorm ξ ≤ t`), `ξ - η` and
`(c + ξ) + η` lie in `C_sup \ C` and `ξ` belongs to `codeDiffShellEvent C C_sup (hammingNorm η)`
and `codeDiffBallEvent C C_sup (hammingNorm η)`. -/
theorem es3_malfunction_mem_supercode_diff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t j : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c ξ η : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hξ : hammingNorm ξ ≤ t) (hη_wt : hammingNorm η ≤ t) (hj : j ≤ 2 * t)
    (hsynd : ∀ k < j, bchSyndrome α η k = bchSyndrome α (c + ξ) k) (hne : η ≠ ξ) :
    let C := narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)
    let C_sup := narrowSenseBCHCode (ZMod 2) K n α (j + 1)
    (ξ - η ∈ C_sup ∧ ξ - η ∉ C) ∧
      ((c + ξ) + η ∈ C_sup ∧ (c + ξ) + η ∉ C) ∧
      ξ ∈ codeDiffShellEvent C C_sup (hammingNorm η) ∧
      ξ ∈ codeDiffBallEvent C C_sup (hammingNorm η) := by
  dsimp only
  set C := narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)
  set C_sup := narrowSenseBCHCode (ZMod 2) K n α (j + 1)
  have hc_sup : c ∈ C_sup := narrowSenseBCHCode_supercode_le_of_le (ZMod 2) K n α (by omega) hc
  have hdiff_sup : ξ - η ∈ C_sup := earlyStop_malfunction_mem_narrowSenseBCHCode hc_sup hsynd
  have hdiff_notC : ξ - η ∉ C := fun hmem ↦ by
    have hmin := le_hammingNorm_of_mem_narrowSenseBCHCode hα (by omega) hmem
      (sub_ne_zero.mpr hne.symm)
    have hmax : hammingNorm (ξ - η) ≤ 2 * t := (hammingNorm_sub_le_add ξ η).trans (by omega)
    omega
  have hdec_sup : (c + ξ) + η ∈ C_sup := by
    rw [zmod_two_add_eq_add_sub]; exact C_sup.add_mem hc_sup hdiff_sup
  have hdec_notC : (c + ξ) + η ∉ C := fun hmem ↦ by
    rw [zmod_two_add_eq_add_sub] at hmem
    have hsub := C.sub_mem hmem hc; rw [add_sub_cancel_left] at hsub; exact hdiff_notC hsub
  have hdist := hammingDist_self_sub ξ η
  exact ⟨⟨hdiff_sup, hdiff_notC⟩, ⟨hdec_sup, hdec_notC⟩,
    (mem_codeDiffShellEvent_iff C C_sup (hammingNorm η) ξ).mpr
      ⟨ξ - η, hdiff_sup, hdiff_notC, hdist⟩,
    (mem_codeDiffBallEvent_iff C C_sup (hammingNorm η) ξ).mpr
      ⟨ξ - η, hdiff_sup, hdiff_notC, hdist.le⟩⟩

/-- Unconditional single-error hypothesis supercode bridge: when `S 0 = α ^ i₀` and
`d_1 = … = d_{j - 1} = 0` (`1 ≤ j ≤ 2 * t`), `berlekampMasseyRun S j` recovers
`errorLocatorPoly α (Pi.single i₀ 1)`, `Pi.single i₀ 1` matches `S 0 .. S (j - 1)` with no
extra assumption, and if `ξ ≠ Pi.single i₀ 1` (`hammingNorm ξ ≤ t`), `bchDecodeStep α (c + ξ) j`
malfunctions into `C_sup \ C` with `ξ ∈ codeDiffShellEvent C C_sup 1`. -/
theorem es3_single_error_hypothesis_supercode_diff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t j : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c ξ : Fin n → ZMod 2} {i₀ : Fin n}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hξ : hammingNorm ξ ≤ t) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * t)
    (hS0 : bchSyndrome α (c + ξ) 0 = α ^ (i₀ : ℕ))
    (hdisc : ∀ k, 1 ≤ k → k < j → berlekampMasseyDisc (bchSyndrome α (c + ξ)) k = 0)
    (hne : ξ ≠ (Pi.single i₀ 1 : Fin n → ZMod 2)) :
    let S := bchSyndrome α (c + ξ)
    let η : Fin n → ZMod 2 := Pi.single i₀ 1
    let C := narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)
    let C_sup := narrowSenseBCHCode (ZMod 2) K n α (j + 1)
    (berlekampMasseyRun S j).connPoly = errorLocatorPoly α η ∧
      (berlekampMasseyRun S j).lfsrLen = 1 ∧
      (∀ k < j, bchSyndrome α η k = S k) ∧
      bchDecodeStep α (c + ξ) j ≠ c ∧
      bchDecodeStep α (c + ξ) j ∈ C_sup ∧
      bchDecodeStep α (c + ξ) j ∉ C ∧
      ξ ∈ codeDiffShellEvent C C_sup 1 := by
  dsimp only
  set S := bchSyndrome α (c + ξ)
  set η : Fin n → ZMod 2 := Pi.single i₀ 1
  set C := narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)
  set C_sup := narrowSenseBCHCode (ZMod 2) K n α (j + 1)
  have hx_ne : α ^ (i₀ : ℕ) ≠ 0 := pow_ne_zero (i₀ : ℕ) (hα.ne_zero (Fin.pos i₀).ne')
  have hd0 : (BMState.init K).discrepancy S 0 = α ^ (i₀ : ℕ) := by
    rw [BMState.discrepancy_init, hS0]
  have hst1 : berlekampMasseyRun S 1 =
      ⟨1 - Polynomial.C (α ^ (i₀ : ℕ)) * Polynomial.X, 1, 1, 1, α ^ (i₀ : ℕ)⟩ := by
    rw [berlekampMasseyRun_succ, berlekampMasseyRun_zero,
      BMState.step_of_discrepancy_ne_zero_of_le (hd0 ▸ hx_ne) (by simp), hd0]
    ext <;> simp
  obtain ⟨hlen_j, hconn_j⟩ := berlekampMasseyRun_eq_of_disc_zero_range S hj1 hdisc
  rw [hst1] at hlen_j hconn_j; dsimp only at hlen_j hconn_j
  have hconn_η : (berlekampMasseyRun S j).connPoly = errorLocatorPoly α η := by
    rw [hconn_j, single_one_errorLocatorPoly]
  have hgen := (isLFSRGenerator_iff.mp (berlekampMasseyRun_isLFSRGenerator S j)).2.2
  rw [hlen_j, hconn_j] at hgen
  have hc0 : (1 - Polynomial.C (α ^ (i₀ : ℕ)) * Polynomial.X).coeff 0 = 1 := by simp
  have hc1 : (1 - Polynomial.C (α ^ (i₀ : ℕ)) * Polynomial.X).coeff 1 = -(α ^ (i₀ : ℕ)) := by
    rw [← Polynomial.C_1, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), Polynomial.coeff_mul_X,
      Polynomial.coeff_C_zero, zero_sub]
  have hS_pow : ∀ k < j, S k = (α ^ (i₀ : ℕ)) ^ (k + 1) := by
    intro k hk; induction k with
    | zero => simpa using hS0
    | succ m ih =>
      have hrec := hgen (m + 1) (by omega) hk
      rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, tsub_zero,
        Nat.add_sub_cancel, one_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hrec
      rw [hrec, ih (by omega), ← pow_succ']
  have hsynd : ∀ k < j, bchSyndrome α η k = S k := fun k hk ↦ by
    rw [bchSyndrome_pi_single_one, hS_pow k hk]
  have hη_wt : hammingNorm η = 1 := single_one_hammingNorm i₀
  have hdec_eq : bchDecodeStep α (c + ξ) j = (c + ξ) + η := by
    rw [bchDecodeStep_def, hconn_η, chienErrorVector_errorLocatorPoly_eq hα η]
  obtain ⟨-, ⟨hdec_sup, hdec_notC⟩, hshell, -⟩ :=
    es3_malfunction_mem_supercode_diff hα hc hξ (by omega) hj2 hsynd hne.symm
  have hdec_sup' : bchDecodeStep α (c + ξ) j ∈ C_sup := by rwa [hdec_eq]
  have hdec_notC' : bchDecodeStep α (c + ξ) j ∉ C := by rwa [hdec_eq]
  rw [hη_wt] at hshell
  exact ⟨hconn_η, hlen_j, hsynd, fun heq ↦ hdec_notC' (by rwa [heq]),
    hdec_sup', hdec_notC', hshell⟩

/-! ### 5. Multiplicative Complexity Counting Bridge -/

/-- State-level finite-field multiplication count at even-step binary BM iteration `μ`. -/
noncomputable def bmStepMulCount {K : Type*} [Field K] (S : ℕ → K) (μ : ℕ) : ℕ := by
  classical
  let st := binaryBMRun S μ
  exact st.lfsrLen + if st.discrepancy S (2 * μ) = 0 then 0 else 1 + st.prevPoly.natDegree

/-- Definitional expansion of `bmStepMulCount`. -/
theorem bmStepMulCount_def {K : Type*} [Field K] (S : ℕ → K) (μ : ℕ) :
    bmStepMulCount S μ = by
      classical
      let st := binaryBMRun S μ
      exact st.lfsrLen +
        if st.discrepancy S (2 * μ) = 0 then 0 else 1 + st.prevPoly.natDegree := by rfl

/-- Cumulative finite-field multiplication count across `M` binary BM iterations. -/
noncomputable def bmRunMulCount {K : Type*} [Field K] (S : ℕ → K) (M : ℕ) : ℕ :=
  ∑ μ ∈ Finset.range M, bmStepMulCount S μ

/-- Definitional expansion of `bmRunMulCount`. -/
theorem bmRunMulCount_def {K : Type*} [Field K] (S : ℕ → K) (M : ℕ) :
    bmRunMulCount S M = ∑ μ ∈ Finset.range M, bmStepMulCount S μ := by rfl

/-- Zero-iteration evaluation of `bmRunMulCount`. -/
@[simp, grind =]
theorem bmRunMulCount_zero {K : Type*} [Field K] (S : ℕ → K) : bmRunMulCount S 0 = 0 := by
  simp [bmRunMulCount_def]

/-- Stepwise recurrence for `bmRunMulCount`. -/
@[simp, grind =]
theorem bmRunMulCount_succ {K : Type*} [Field K] (S : ℕ → K) (M : ℕ) :
    bmRunMulCount S (M + 1) = bmRunMulCount S M + bmStepMulCount S M := by
  rw [bmRunMulCount_def, Finset.sum_range_succ, ← bmRunMulCount_def]

/-- Monotonicity of `bmRunMulCount S` in `M`. -/
theorem bmRunMulCount_mono {K : Type*} [Field K] (S : ℕ → K) : Monotone (bmRunMulCount S) :=
  monotone_nat_of_le_succ fun _ ↦ by simp

private lemma bmStepMulCount_zero_le_one {K : Type*} [Field K] (S : ℕ → K) :
    bmStepMulCount S 0 ≤ 1 := by
  classical
  rw [bmStepMulCount_def, binaryBMRun_zero]; dsimp only
  simp only [BMState.init_lfsrLen, BMState.init_prevPoly, Polynomial.natDegree_one, add_zero,
    zero_add]
  split_ifs <;> omega

private lemma binaryBMRun_lfsrLen_le_hammingNorm {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t μ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) (hμ : μ ≤ t) :
    (binaryBMRun (bchSyndrome α (c + e)) μ).lfsrLen ≤ hammingNorm e := by
  have : CharP K 2 := charP_two_of_zmod_two_alg
  rw [binaryBMRun_eq_berlekampMasseyRun (bchSyndrome_two_mul_add_one_zmod α (c + e)) μ]
  obtain ⟨hc0, hdeg, hrec⟩ :=
    isLFSRGenerator_iff.mp (isLFSRGenerator_errorLocatorPoly hα e (2 * μ))
  refine berlekampMasseyRun_minimal (isLFSRGenerator_iff.mpr ⟨hc0, hdeg, fun k hk1 hk2 ↦ ?_⟩)
  have hcongr : ∑ i ∈ Finset.range (hammingNorm e + 1),
      (errorLocatorPoly α e).coeff i * bchSyndrome α (c + e) (k - i) =
    ∑ i ∈ Finset.range (hammingNorm e + 1),
      (errorLocatorPoly α e).coeff i * bchSyndrome α e (k - i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_range.mp hi
      rw [bchSyndrome_add_eq_of_mem_narrowSenseBCHCode hc e (by omega)]
  rw [hcongr]; exact hrec k hk1 hk2

private lemma bmStepMulCount_le_two_mul {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t μ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he1 : 1 ≤ hammingNorm e) (hμ : μ ≤ t) :
    bmStepMulCount (bchSyndrome α (c + e)) μ ≤ 2 * hammingNorm e := by
  classical
  have : CharP K 2 := charP_two_of_zmod_two_alg
  have hL_le := binaryBMRun_lfsrLen_le_hammingNorm (e := e) hα hc hμ
  have hbin := binaryBMRun_eq_berlekampMasseyRun (bchSyndrome_two_mul_add_one_zmod α (c + e)) μ
  rw [bmStepMulCount_def, hbin]; dsimp only
  rw [hbin] at hL_le
  rcases berlekampMasseyRun_prev_spec (bchSyndrome α (c + e)) (2 * μ) with
    ⟨hL0, hprev1, -⟩ | ⟨_, _, _, -, -, _, hgen_prev, -⟩
  · rw [hL0, hprev1, Polynomial.natDegree_one]; split_ifs <;> omega
  · have := (isLFSRGenerator_iff.mp hgen_prev).2.1
    split_ifs <;> omega

/-- General `M`-step binary BM multiplication bound (`M ≤ t`, `1 ≤ hammingNorm e`). -/
theorem bmRunMulCount_le_two_mul_sub_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t M : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he1 : 1 ≤ hammingNorm e) (hMt : M ≤ t) :
    bmRunMulCount (bchSyndrome α (c + e)) M ≤ 2 * hammingNorm e * M - 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [bmRunMulCount_succ, bmRunMulCount_zero, zero_add]
      have h0 := bmStepMulCount_zero_le_one (bchSyndrome α (c + e)); omega
    · rw [bmRunMulCount_succ]
      have ihm := ih (by omega)
      have hstep := bmStepMulCount_le_two_mul hα hc he1 (by omega : m ≤ t)
      have hpos : 1 ≤ 2 * hammingNorm e * m := by nlinarith
      have hdist : 2 * hammingNorm e * (m + 1) =
          2 * hammingNorm e * m + 2 * hammingNorm e := by ring
      omega

/-- Conventional binary BM multiplication upper bound: `bmRunMulCount S t ≤
complexityBM t (hammingNorm e)`. -/
theorem bmRunMulCount_le_complexityBM {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)) (he1 : 1 ≤ hammingNorm e) :
    bmRunMulCount (bchSyndrome α (c + e)) t ≤ complexityBM t (hammingNorm e) := by
  rw [complexityBM_def]; exact bmRunMulCount_le_two_mul_sub_one hα hc he1 le_rfl

/-- Conventional early-stopped binary BM multiplication upper bound: `bmRunMulCount S t ≤
complexityESBM t (hammingNorm e)`. -/
theorem bmRunMulCount_le_complexityESBM {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he1 : 1 ≤ hammingNorm e) (het : hammingNorm e ≤ t) :
    bmRunMulCount (bchSyndrome α (c + e)) t ≤ complexityESBM t (hammingNorm e) := by
  classical
  set S := bchSyndrome α (c + e)
  set w := hammingNorm e
  have hsplit : Finset.range t = Finset.range w ∪ Finset.Ico w t := by
    ext μ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range w) (Finset.Ico w t) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [bmRunMulCount_def, hsplit, Finset.sum_union hdisj, ← bmRunMulCount_def]
  have hpre : bmRunMulCount S w ≤ 2 * w * w - 1 :=
    bmRunMulCount_le_two_mul_sub_one hα hc he1 het
  have htail : ∑ μ ∈ Finset.Ico w t, bmStepMulCount S μ ≤ (t - w) * w := by
    calc
      ∑ μ ∈ Finset.Ico w t, bmStepMulCount S μ ≤ ∑ _μ ∈ Finset.Ico w t, w :=
        Finset.sum_le_sum fun μ hμ ↦ by
          obtain ⟨hμ1, hμ2⟩ := Finset.mem_Ico.mp hμ
          have hd0 : (binaryBMRun S μ).discrepancy S (2 * μ) = 0 := by
            rw [← binaryBMDisc_def]; exact binaryBMDisc_eq_zero_of_bch hα hc hμ1 hμ2
          rw [bmStepMulCount_def]; dsimp only; simp only [hd0, ↓reduceIte, add_zero]
          exact binaryBMRun_lfsrLen_le_hammingNorm (e := e) hα hc hμ2.le
      _ = (t - w) * w := by simp
  rw [mul_assoc 2 w w] at hpre
  rw [complexityESBM_def, sq]
  have hpos : 1 ≤ w * w := by nlinarith
  have hsub_mul : (t - w) * w + w * w = t * w := by rw [← Nat.add_mul, Nat.sub_add_cancel het]
  omega

/-- Consecutive-zero early-stopped binary BM multiplication upper bound: stopping at
`binaryES3StopStep S t κ` uses at most `complexityES3 (hammingNorm e) κ` multiplications. -/
theorem bmRunMulCount_le_complexityES3 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he1 : 1 ≤ hammingNorm e) :
    bmRunMulCount (bchSyndrome α (c + e))
        (binaryES3StopStep (bchSyndrome α (c + e)) t κ) ≤
      complexityES3 (hammingNorm e) κ := by
  have hstop := binaryES3StopStep_le_add hα hc (e := e) (κ := κ)
  calc
    bmRunMulCount (bchSyndrome α (c + e)) (binaryES3StopStep (bchSyndrome α (c + e)) t κ)
        ≤ 2 * hammingNorm e * binaryES3StopStep (bchSyndrome α (c + e)) t κ - 1 :=
          bmRunMulCount_le_two_mul_sub_one hα hc he1 (le_trans hstop (min_le_left _ _))
    _ ≤ 2 * hammingNorm e * (hammingNorm e + κ) - 1 :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (le_trans hstop (min_le_right _ _))) 1
    _ = complexityES3 (hammingNorm e) κ := (complexityES3_def _ _).symm

/-- When `1 ≤ hammingNorm e` and `hammingNorm e + 2 * κ < t`, stopping binary BM at
`binaryES3StopStep` uses strictly fewer multiplications than `complexityESBM` and
`complexityBM`. -/
theorem bmRunMulCount_lt_complexityESBM_of_lt {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n t κ : ℕ} {α : K} (hα : α ≠ 0) {c e : Fin n → ZMod 2}
    (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he1 : 1 ≤ hammingNorm e) (hcross : hammingNorm e + 2 * κ < t) :
    bmRunMulCount (bchSyndrome α (c + e))
        (binaryES3StopStep (bchSyndrome α (c + e)) t κ) <
      complexityESBM t (hammingNorm e) ∧
    bmRunMulCount (bchSyndrome α (c + e))
        (binaryES3StopStep (bchSyndrome α (c + e)) t κ) <
      complexityBM t (hammingNorm e) := by
  have hle := bmRunMulCount_le_complexityES3 hα hc he1 (κ := κ)
  exact ⟨lt_of_le_of_lt hle ((complexityES3_lt_complexityESBM_iff he1).mpr hcross),
    lt_of_le_of_lt hle ((complexityES3_lt_complexityBM_iff he1).mpr (by omega))⟩

/-! ### 6. Concrete $\mathrm{GF}(2^3)$ Malfunction and Recovery Witness -/

/-- Concrete `[Nontrivial]` witness over `GaloisField 2 3` (`n = 7, t = 2`): at `κ = 1`,
`es3Decode` stops prematurely at `j = 2 < 4` on a weight-$2$ error `ξ`, malfunctions into
`C_sup \ C`, and places `ξ` in `codeDiffShellEvent C C_sup 1`; increasing `κ` to `2` eliminates
the malfunction while still stopping early at `j = 3 < 4` with zero malfunction on all
single-bit errors. -/
theorem exists_gf8_es3_malfunction_and_recovery_witness :
    ∃ (α : GaloisField 2 3) (ξ : Fin 7 → ZMod 2),
      let C := narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5
      let C_sup := narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3
      IsPrimitiveRoot α 7 ∧ C ≠ ⊥ ∧ hammingNorm ξ = 2 ∧
      es3StopStep (bchSyndrome α ξ) 2 1 = 2 ∧
      es3Decode α ξ 2 1 ≠ 0 ∧ es3Decode α ξ 2 1 ∈ C_sup ∧ es3Decode α ξ 2 1 ∉ C ∧
      ξ ∈ codeDiffShellEvent C C_sup 1 ∧
      es3StopStep (bchSyndrome α ξ) 2 2 = 4 ∧ es3Decode α ξ 2 2 = 0 ∧
      ∀ e₁ : Fin 7 → ZMod 2, hammingNorm e₁ = 1 →
        es3StopStep (bchSyndrome α e₁) 2 2 = 3 ∧ es3Decode α e₁ 2 2 = 0 := by
  obtain ⟨α, ξ, hα, hξ_wt, hlen1, hd1_zero, hd2_ne, -, -, -, -, -, -, -, -⟩ :=
    not_condition1_short_window_of_t_sub_l_sub_one
  set S := bchSyndrome α ξ
  have hα0 : α ≠ 0 := hα.ne_zero (by decide)
  set C := narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5
  have hne5 : C ≠ ⊥ := by
    let ones : Fin 7 → ZMod 2 := fun _ ↦ 1
    have hmem : ones ∈ C := mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mpr fun k hk ↦ by
      rw [bchSyndrome_def]
      have hsum : ∑ i : Fin 7, algebraMap (ZMod 2) (GaloisField 2 3) (ones i) *
          α ^ ((k + 1) * (i : ℕ)) = ∑ i ∈ Finset.range 7, (α ^ (k + 1)) ^ i := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [ones, pow_mul]
      have hne1 : α ^ (k + 1) - 1 ≠ 0 := sub_ne_zero.mpr fun hp ↦ by
        have hdvd := hα.dvd_of_pow_eq_one (k + 1) hp; omega
      have hgeom : (∑ i ∈ Finset.range 7, (α ^ (k + 1)) ^ i) * (α ^ (k + 1) - 1) =
          (α ^ (k + 1)) ^ 7 - 1 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
      refine mul_right_cancel₀ hne1 ?_
      rw [hsum, hgeom, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self,
        zero_mul]
    intro hbot; rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrFun hmem 0)
  have hd0_ne : berlekampMasseyDisc S 0 ≠ 0 := fun hd0 ↦ by
    have hst1 := berlekampMasseyRun_succ S 0
    rw [BMState.step_of_discrepancy_eq_zero
      (by simpa [berlekampMasseyDisc_def] using hd0)] at hst1
    rw [hst1] at hlen1; simp at hlen1
  have hstop_k1 : es3StopStep S 2 1 = 2 := by
    rw [es3StopStep_def]
    exact find_or_cap_eq_min (M := 2)
      (fun _ ↦ (es3StopAt_iff S 2 1).mpr ((consecutiveZeroDisc_iff S 2 1).mpr
        ⟨by decide, fun i _ _ ↦ by obtain rfl : i = 1 := by omega
                                   exact hd1_zero⟩))
      (fun j hj hst ↦ by
        obtain ⟨_, hzero⟩ := (consecutiveZeroDisc_iff S j 1).mp ((es3StopAt_iff S j 1).mp hst)
        obtain rfl : j = 1 := by omega
        exact hd0_ne (hzero 0 (by omega) (by omega)))
  have hi₀_ex : ∃ i₀ : Fin 7, S 0 = α ^ (i₀ : ℕ) := by
    classical
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let powSet := Finset.univ.image (fun i : Fin 7 ↦ α ^ (i : ℕ))
    have hinj : Function.Injective (fun i : Fin 7 ↦ α ^ (i : ℕ)) := fun i₁ i₂ heq ↦
      Fin.ext (hα.injOn_pow (Finset.mem_range.mpr i₁.2) (Finset.mem_range.mpr i₂.2) heq)
    have hcard_pow : powSet.card = 7 := by rw [Finset.card_image_of_injective _ hinj]; rfl
    have hsub_nz : powSet ⊆ Finset.univ.erase 0 := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨pow_ne_zero (i : ℕ) hα0, Finset.mem_univ _⟩
    have hcard_univ : (Finset.univ : Finset (GaloisField 2 3)).card = 8 := by
      change Fintype.card (GaloisField 2 3) = 8
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]; rfl
    have hcard_nz : (Finset.univ.erase (0 : GaloisField 2 3)).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), hcard_univ]
    have heq_set : powSet = Finset.univ.erase 0 :=
      Finset.eq_of_subset_of_card_le hsub_nz (by omega)
    have hS0_ne : S 0 ≠ 0 := by rwa [← berlekampMasseyDisc_zero S]
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp
      (heq_set.symm ▸ Finset.mem_erase.mpr ⟨hS0_ne, Finset.mem_univ _⟩)
    exact ⟨i₀, hi₀.symm⟩
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  have hξ_ne_single : ξ ≠ (Pi.single i₀ 1 : Fin 7 → ZMod 2) := fun heq ↦ by
    have hw := congrArg hammingNorm heq; rw [hξ_wt, single_one_hammingNorm] at hw; omega
  have hc0_mem : (0 : Fin 7 → ZMod 2) ∈ C := C.zero_mem
  have hS0_pow : bchSyndrome α (0 + ξ) 0 = α ^ (i₀ : ℕ) := by rw [zero_add]; exact hi₀
  have hdisc_lt2 : ∀ k, 1 ≤ k → k < 2 →
      berlekampMasseyDisc (bchSyndrome α (0 + ξ)) k = 0 := fun k _ _ ↦ by
    obtain rfl : k = 1 := by omega
    simpa only [zero_add] using hd1_zero
  obtain ⟨-, -, -, hdec2_ne, hdec2_sup, hdec2_notC, hshell⟩ :=
    es3_single_error_hypothesis_supercode_diff (t := 2) (j := 2) hα hc0_mem
      (by omega) (by decide) (by decide) hS0_pow hdisc_lt2 hξ_ne_single
  rw [zero_add] at hdec2_ne hdec2_sup hdec2_notC
  have hes3_dec_eq : es3Decode α ξ 2 1 = bchDecodeStep α ξ 2 := by
    rw [es3Decode_def, hstop_k1]
  have hstop_k2 : es3StopStep S 2 2 = 4 :=
    le_antisymm (esStopStep_le_horizon S 2 2).2.2.1 <| by
      rw [es3StopStep_def]
      refine le_find_or_cap_of_forall_lt le_rfl fun j hj hst ↦ ?_
      obtain ⟨_, hzero⟩ := (consecutiveZeroDisc_iff S j 2).mp ((es3StopAt_iff S j 2).mp hst)
      have hj_cases : j = 2 ∨ j = 3 := by omega
      rcases hj_cases with rfl | rfl
      · exact hd0_ne (hzero 0 (by omega) (by omega))
      · exact hd2_ne (hzero 2 (by omega) (by omega))
  have hdec_k2 : es3Decode α ξ 2 2 = 0 := by
    have h0ξ : (0 : Fin 7 → ZMod 2) + ξ = ξ := zero_add ξ
    rw [← h0ξ]
    exact (es3Decode_eq_codeword hα hc0_mem (by rw [h0ξ, hstop_k2, hξ_wt])).2.2
  refine ⟨α, ξ, hα, hne5, hξ_wt, hstop_k1, hes3_dec_eq ▸ hdec2_ne, hes3_dec_eq ▸ hdec2_sup,
    hes3_dec_eq ▸ hdec2_notC, hshell, hstop_k2, hdec_k2, fun e₁ he₁ ↦ ?_⟩
  have h1 := es3Decode_of_hammingNorm_eq_one (t := 2) (κ := 2) hα hc0_mem
    (by decide) (by decide) he₁
  rw [zero_add] at h1; exact ⟨h1.1, h1.2.2.1⟩

end Papers.arxiv_2306_08533

end
