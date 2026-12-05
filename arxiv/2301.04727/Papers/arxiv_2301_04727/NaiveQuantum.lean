module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "A Quantum Algorithm for Shapley Value Estimation", arXiv:2301.04727 (v1),
   https://arxiv.org/abs/2301.04727v1, DOI: https://doi.org/10.1109/QCE57702.2023.00024. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import PaperLib.LinearAlgebra.Matrix.MonomialPower
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2301_04727.ShapleyValue
public import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive Quantum Representation of Shapley Value Calculation

Formalization of Section V of Iain Burge, Michel Barbeau,
and Joaquin Garcia-Alfaro, *Quantum Algorithms for Shapley Value Calculation*
(`arXiv:2301.04727v1`), on canonical `GameTheory.CooperativeGame`, `Nat.popcount` /
`Nat.bitHammingDist`, `QuantumInformation.hadamardMat`, `Matrix.kroneckerPowerMat`, complex
unitary matrices `Matrix.unitaryGroup _ ℂ`, complex Hilbert spaces `EuclideanSpace ℂ _`, and
canonical Born measurement expectations `QuantumInformation.expectationValue`.

## Main declarations

- `bitCount`, `bitCount_eq_popcount`, `bitCount_eq_bitHammingDist_zero`, `coalitionOfIndex`,
  `coalitionOfIndexEquiv`, `hammingShell`, `card_hammingShell`: Hamming weight $c(k)$, coalition
  encoding $S_k \subseteq F \setminus \{i\}$, and Hamming shells $H_m$ of cardinality
  $\binom{n}{m}$.
- `IsValidWMax`, `normalizedMarginal`, `blockPhi`, `sum_blockPhi_eq_shapleyValue_div`: upper bound
  $W_{\max}$, normalized marginal $\hat{W}(k) = W(S_k)/W_{\max}$, and block weight
  $\phi(k, n) = \gamma(n, c(k)) \cdot \hat{W}(k)$.
- `naiveBlock`, `naiveBlockDiagMatrix`, `naiveBlockDiagMatrix_mem_unitaryGroup`: complex
  $2 \times 2$ Hermitian unitary blocks, $B = \bigoplus_{k=0}^{2^n-1} B_k$, and Theorem 1
  ($B(n) \in \mathrm{U}(2^{n+1})$).
- `zeroKet`, `hadamardZeroState`, `naiveQuantumState`: tensor power
  `Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n` ($H^{\otimes n}$) and quantum
  state $S = B (H^{\otimes n} \otimes I) |0\rangle^{\otimes n+1}$.
- `rightmostQubitProj`, `rightmostQubitExpectation`,
  `rightmostQubitExpectation_naiveQuantumState`: projector
  $I^{\otimes n} \otimes |1\rangle\langle 1|$ via `QuantumInformation.pauliZProjector` and
  Theorem 2 proving the Born expectation equals $\frac{\Phi_i}{2^n \cdot W_{\max}}$.
- `bitCount_two_three_gt_log`, `sum_blockPhi_ne_shapleyValue_chineseFoodGame`,
  `sum_literal_succ_entry_ne`: formal refutations of Section V errata.

## Source correspondence

- `main.tex`, Section V:
  - Equations `\eqref{eq:W}`, `\eqref{eq:Wmax}`, `\eqref{eq:What}` (lines 324–339):
    `marginalContribution`, `IsValidWMax`, `coalitionOfIndex`, `normalizedMarginal`
  - Matrix $B$ and $\phi(k, n)$ (lines 341–357): `bitCount`, `blockPhi`, `naiveBlock`,
    `naiveBlockDiagMatrix`
  - Theorem 1 (lines 358–370): `naiveBlock_mem_unitaryGroup`,
    `naiveBlockDiagMatrix_mem_unitaryGroup`
  - Quantum state $S$ and Theorem 2 (lines 372–409): `QuantumInformation.hadamardMat`,
    `Matrix.kroneckerPowerMat`, `zeroKet`, `hadamardZeroState`, `naiveQuantumState`,
    `rightmostQubitProj`, `rightmostQubitExpectation`, `sum_naiveBlockDiagMatrix_offDiag_normSq`,
    `rightmostQubitExpectation_naiveQuantumState`, `mul_rightmostQubitExpectation_naiveQuantumState`

## Formalization Notes

- Section V (line 357): states that $c(k)$ is the number of ones in the binary representation
  of $k$ "over $\log n$ bits" rather than $n$ bits. For $n = 2$ and $k = 3 < 2^2$,
  `bitCount 2 3 = 2 > 1 = Nat.log 2 2 = Nat.clog 2 2`
  (`bitCount_two_three_gt_log`, `not_bitCount_le_log`).
- Section V (proof of Theorem 2, lines 391–394): writes
  $\sum_{k=0}^{2^n-1} (B_{k+1,k})^2 = \sum_{k=0}^{2^n-1} \phi(k,n) = \sum_{k=0}^{2^n-1}
  \gamma(n,c(k)) \cdot W(k)$, which (i) omits $1 / W_{\max}$ on the middle-right term
  (`sum_blockPhi_ne_shapleyValue_chineseFoodGame`: for `chineseFoodGame`, player $0$, and
  $W_{\max} = 2$, the sum is $1/3 \ne 2/3 = \Phi_0$), and (ii) writes the flat off-diagonal index
  $B_{k+1, k}$ instead of the block off-diagonal entry $B_{(k, 1), (k, 0)} = B_{2k+1, 2k}$
  (`sum_literal_succ_entry_ne`: for $n = 2$, `chineseFoodGame`, $i = 0$, $W_{\max} = 1$,
  $B_{2,1} = 0$ and $\sum_{k=0}^3 \|B_{k+1,k}\|^2 = 1/6 \ne 2/3$).
-/

public section

namespace Papers.arxiv_2301_04727

open scoped Matrix Kronecker InnerProductSpace

/-! ### Binary encoding of coalitions $S_x \subseteq F \setminus \{i\}$ and Hamming shells -/

/-- The subset of bit positions $j \in \{0, \dots, n - 1\}$ where the binary representation of
$k \in \{0, \dots, 2^n - 1\}$ has a $1$. -/
@[expose]
def bitSupport (n : ℕ) (k : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ k.val.testBit j.val

@[simp]
lemma mem_bitSupport {n : ℕ} (k : Fin (2 ^ n)) (j : Fin n) :
    j ∈ bitSupport n k ↔ k.val.testBit j.val = true := by simp [bitSupport]

/-- Injectivity of the bit-support map `k ↦ bitSupport n k` on `Fin (2 ^ n)`. -/
lemma bitSupport_injective (n : ℕ) : Function.Injective (bitSupport n) := by
  intro k₁ k₂ hEq; ext; apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < n
  · have hmem : (⟨j, hj⟩ : Fin n) ∈ bitSupport n k₁ ↔ (⟨j, hj⟩ : Fin n) ∈ bitSupport n k₂ := by
      rw [hEq]
    simp only [mem_bitSupport] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · have hge : n ≤ j := Nat.le_of_not_lt hj
    have hlt₁ := lt_of_lt_of_le k₁.isLt (Nat.pow_le_pow_right (by norm_num) hge)
    have hlt₂ := lt_of_lt_of_le k₂.isLt (Nat.pow_le_pow_right (by norm_num) hge)
    rw [Nat.testBit_lt_two_pow hlt₁, Nat.testBit_lt_two_pow hlt₂]

/-- The bijection between $n$-bit indices `Fin (2 ^ n)` and subsets of `Fin n`. -/
noncomputable def bitSupportEquiv (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) :=
  Equiv.ofBijective (bitSupport n) <|
    (Fintype.bijective_iff_injective_and_card (bitSupport n)).mpr ⟨bitSupport_injective n, by simp⟩

@[simp]
lemma bitSupportEquiv_apply {n : ℕ} (k : Fin (2 ^ n)) :
    bitSupportEquiv n k = bitSupport n k := by rfl

/-- The Hamming weight $c(k)$ of $k \in \{0, \dots, 2^n - 1\}$, i.e., the number of ones in the
$n$-bit binary representation of $k$ (Section V, line 357). -/
@[expose]
def bitCount (n : ℕ) (k : Fin (2 ^ n)) : ℕ := (bitSupport n k).card

lemma bitCount_def (n : ℕ) (k : Fin (2 ^ n)) : bitCount n k = (bitSupport n k).card := by rfl

lemma bitCount_le (n : ℕ) (k : Fin (2 ^ n)) : bitCount n k ≤ n := by
  simpa [bitCount_def] using Finset.card_le_univ (bitSupport n k)

/-- Exact identification of `bitCount n k` with `Nat.popcount k.val` from
`PaperLib.Data.Nat.Popcount`. -/
theorem bitCount_eq_popcount (n : ℕ) (k : Fin (2 ^ n)) :
    bitCount n k = k.val.popcount := by
  rw [bitCount_def, Nat.popcount_eq_card_filter_range]
  refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    fun b hb ↦ ?_
  · rw [mem_bitSupport] at hj
    have hlt_k : j.val < k.val := by
      by_contra hge
      have hlt2 : k.val < 2 ^ j.val :=
        lt_of_le_of_lt (Nat.le_of_not_lt hge) Nat.lt_two_pow_self
      rw [Nat.testBit_lt_two_pow hlt2] at hj
      exact Bool.false_ne_true hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_k, hj⟩
  · rw [Finset.mem_filter] at hb
    have hlt : b < n := by
      by_contra hge
      have hlt2 :=
        lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge))
      rw [Nat.testBit_lt_two_pow hlt2] at hb
      exact Bool.false_ne_true hb.2
    exact ⟨⟨b, hlt⟩, by simpa [mem_bitSupport] using hb.2, rfl⟩

/-- Exact identification of `bitCount n k` with the binary Hamming distance
`Nat.bitHammingDist k.val 0` (Section VI, line 593). -/
theorem bitCount_eq_bitHammingDist_zero (n : ℕ) (k : Fin (2 ^ n)) :
    bitCount n k = Nat.bitHammingDist k.val 0 := by
  rw [bitCount_eq_popcount, Nat.bitHammingDist_zero_right]

/-- The order-preserving embedding of `Fin n` into `Fin (n + 1)` skipping player $i$. -/
@[expose]
def succAboveEmbedding {n : ℕ} (i : Fin (n + 1)) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩

/-- The coalition $S_k \subseteq F \setminus \{i\}$ encoded by $k \in \{0, \dots, 2^n - 1\}$
for an $(n + 1)$-player game on $F = \{0, \dots, n\}$ excluding player $i$
(Section V, lines 333–335). -/
@[expose]
def coalitionOfIndex {n : ℕ} (i : Fin (n + 1)) (k : Fin (2 ^ n)) : Finset (Fin (n + 1)) :=
  (bitSupport n k).map (succAboveEmbedding i)

@[simp]
lemma card_coalitionOfIndex {n : ℕ} (i : Fin (n + 1)) (k : Fin (2 ^ n)) :
    (coalitionOfIndex i k).card = bitCount n k := Finset.card_map _

lemma notMem_coalitionOfIndex {n : ℕ} (i : Fin (n + 1)) (k : Fin (2 ^ n)) :
    i ∉ coalitionOfIndex i k := by
  simp only [coalitionOfIndex, Finset.mem_map, succAboveEmbedding, Function.Embedding.coeFn_mk,
    not_exists, not_and]
  exact fun j _ ↦ Fin.succAbove_ne i j

lemma coalitionOfIndex_subset_erase {n : ℕ} (i : Fin (n + 1)) (k : Fin (2 ^ n)) :
    coalitionOfIndex i k ⊆ Finset.univ.erase i := fun _ hx ↦
  Finset.mem_erase.mpr ⟨fun hxi ↦ notMem_coalitionOfIndex i k (hxi ▸ hx), Finset.mem_univ _⟩

lemma coalitionOfIndex_mem_powerset_erase {n : ℕ} (i : Fin (n + 1)) (k : Fin (2 ^ n)) :
    coalitionOfIndex i k ∈ (Finset.univ.erase i).powerset :=
  Finset.mem_powerset.mpr (coalitionOfIndex_subset_erase i k)

lemma coalitionOfIndex_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (coalitionOfIndex i) := fun _ _ hEq ↦
  bitSupport_injective n (Finset.map_injective (succAboveEmbedding i) hEq)

/-- The bijection between $n$-bit indices $k \in \{0, \dots, 2^n - 1\}$ and coalitions
$S \subseteq F \setminus \{i\}$. -/
noncomputable def coalitionOfIndexEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin (2 ^ n) ≃ ↥((Finset.univ.erase i).powerset) :=
  Equiv.ofBijective
    (fun k ↦ ⟨coalitionOfIndex i k, coalitionOfIndex_mem_powerset_erase i k⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hEq ↦ coalitionOfIndex_injective i (congrArg Subtype.val hEq), by
        rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powerset,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]⟩)

@[simp]
lemma coalitionOfIndexEquiv_coe {n : ℕ} (i : Fin (n + 1)) (k : Fin (2 ^ n)) :
    ((coalitionOfIndexEquiv i k : ↥((Finset.univ.erase i).powerset)) :
      Finset (Fin (n + 1))) = coalitionOfIndex i k := by rfl

/-- Summing any function of $S_k$ over all $k \in \{0, \dots, 2^n - 1\}$ equals summing over all
coalitions $S \subseteq F \setminus \{i\}$. -/
theorem sum_coalitionOfIndex {n : ℕ} {β : Type*} [AddCommMonoid β] (i : Fin (n + 1))
    (g : Finset (Fin (n + 1)) → β) :
    ∑ k : Fin (2 ^ n), g (coalitionOfIndex i k) = ∑ S ∈ (Finset.univ.erase i).powerset, g S := by
  rw [← Finset.sum_coe_sort ((Finset.univ.erase i).powerset)]
  exact Fintype.sum_equiv (coalitionOfIndexEquiv i) _ (fun S ↦ g S.1) (fun _ ↦ rfl)

/-- The Hamming shell $H_m \subseteq \{0, \dots, 2^n - 1\}$ of $n$-bit indices having Hamming
weight $c(h) = m$ (Section VI, line 593). -/
@[expose]
def hammingShell (n m : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun k : Fin (2 ^ n) ↦ bitCount n k = m

@[simp]
lemma mem_hammingShell {n m : ℕ} (k : Fin (2 ^ n)) :
    k ∈ hammingShell n m ↔ bitCount n k = m := by simp [hammingShell]

/-- The cardinality of the Hamming shell $H_m$ is $\binom{n}{m}$. -/
theorem card_hammingShell (n m : ℕ) : (hammingShell n m).card = Nat.choose n m := by
  have hcard :
      (hammingShell n m).card = (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun k _ ↦ bitSupport n k)
      (fun k hk ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_hammingShell k).mp hk⟩)
      (fun _ _ _ _ hEq ↦ bitSupport_injective n hEq) fun S hS ↦ ?_
    refine ⟨(bitSupportEquiv n).symm S, ?_, (bitSupportEquiv n).apply_symm_apply S⟩
    rw [mem_hammingShell, bitCount_def]
    change (bitSupportEquiv n ((bitSupportEquiv n).symm S)).card = m
    rw [(bitSupportEquiv n).apply_symm_apply, (Finset.mem_powersetCard.mp hS).2]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Fiberwise decomposition of a sum over `Fin (2 ^ n)` into sums over the Hamming shells
$H_m$ for $m \in \{0, \dots, n\}$. -/
theorem sum_hammingShell {n : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin (2 ^ n) → β) :
    ∑ m ∈ Finset.range (n + 1), ∑ h ∈ hammingShell n m, f h = ∑ k : Fin (2 ^ n), f k := by
  simpa [hammingShell] using (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (2 ^ n)))) (t := Finset.range (n + 1)) (g := bitCount n)
    (fun k _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitCount_le n k))) f)

/-! ### Normalized marginal contributions and block weights -/

/-- Upper bound predicate for $W_{\max}$: $W_{\max} > 0$ and
$|W(S)| \le W_{\max}$ for every coalition $S \subseteq F \setminus \{i\}$. -/
def IsValidWMax {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) : Prop :=
  0 < Wmax ∧ ∀ S ∈ (Finset.univ.erase i).powerset, |marginalContribution G i S| ≤ Wmax

lemma isValidWMax_def {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) :
    IsValidWMax G i Wmax =
      (0 < Wmax ∧ ∀ S ∈ (Finset.univ.erase i).powerset, |marginalContribution G i S| ≤ Wmax) := by
  rfl

@[simp]
lemma isValidWMax_iff {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) :
    IsValidWMax G i Wmax ↔
      0 < Wmax ∧ ∀ S ∈ (Finset.univ.erase i).powerset, |marginalContribution G i S| ≤ Wmax := by
  rw [isValidWMax_def]

lemma IsValidWMax.pos {n : ℕ} {G : GameTheory.CooperativeGame (Fin (n + 1))}
    {i : Fin (n + 1)} {Wmax : ℝ} (hW : IsValidWMax G i Wmax) : 0 < Wmax :=
  ((isValidWMax_iff G i Wmax).mp hW).1

lemma IsValidWMax.abs_marginalContribution_le {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} {i : Fin (n + 1)} {Wmax : ℝ}
    (hW : IsValidWMax G i Wmax) {S : Finset (Fin (n + 1))}
    (hS : S ∈ (Finset.univ.erase i).powerset) : |marginalContribution G i S| ≤ Wmax :=
  ((isValidWMax_iff G i Wmax).mp hW).2 S hS

/-- Normalized marginal contribution $\hat{W}(k) = \frac{W(S_k)}{W_{\max}}$. -/
noncomputable def normalizedMarginal {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (k : Fin (2 ^ n)) : ℝ :=
  marginalContribution G i (coalitionOfIndex i k) / Wmax

lemma normalizedMarginal_def {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (k : Fin (2 ^ n)) :
    normalizedMarginal G i Wmax k = marginalContribution G i (coalitionOfIndex i k) / Wmax := by
  rfl

lemma normalizedMarginal_nonneg {n : ℕ} {G : GameTheory.CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (k : Fin (2 ^ n)) : 0 ≤ normalizedMarginal G i Wmax k := by
  rw [normalizedMarginal_def]
  exact div_nonneg (isMonotonic_marginalContribution_nonneg hG i (coalitionOfIndex i k))
    (le_of_lt hW.pos)

lemma normalizedMarginal_le_one {n : ℕ} {G : GameTheory.CooperativeGame (Fin (n + 1))}
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (k : Fin (2 ^ n)) :
    normalizedMarginal G i Wmax k ≤ 1 := by
  rw [normalizedMarginal_def]
  exact (div_le_one hW.pos).mpr
    ((le_abs_self _).trans
      (hW.abs_marginalContribution_le (coalitionOfIndex_mem_powerset_erase i k)))

/-- The block parameter $\phi(k, n) = \gamma(n, c(k)) \cdot \hat{W}(k)$
(Section V, line 351). -/
noncomputable def blockPhi {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (k : Fin (2 ^ n)) : ℝ :=
  shapleyWeight n (bitCount n k) * normalizedMarginal G i Wmax k

lemma blockPhi_def {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (k : Fin (2 ^ n)) :
    blockPhi G i Wmax k = shapleyWeight n (bitCount n k) * normalizedMarginal G i Wmax k := by rfl

lemma blockPhi_nonneg {n : ℕ} {G : GameTheory.CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (k : Fin (2 ^ n)) : 0 ≤ blockPhi G i Wmax k := by
  rw [blockPhi_def]
  exact mul_nonneg (shapleyWeight_nonneg n (bitCount n k)) (normalizedMarginal_nonneg hG i hW k)

lemma blockPhi_le_one {n : ℕ} {G : GameTheory.CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (k : Fin (2 ^ n)) : blockPhi G i Wmax k ≤ 1 := by
  rw [blockPhi_def]
  exact (mul_le_mul (shapleyWeight_le_one (bitCount_le n k))
    (normalizedMarginal_le_one i hW k) (normalizedMarginal_nonneg hG i hW k) zero_le_one).trans_eq
    (mul_one 1)

/-- The sum of $\phi(k, n)$ over all $k \in \{0, \dots, 2^n - 1\}$ equals $\Phi_i / W_{\max}$
(Section V, lines 392–394). -/
theorem sum_blockPhi_eq_shapleyValue_div {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) :
    ∑ k : Fin (2 ^ n), blockPhi G i Wmax k = shapleyValue G i / Wmax := by
  have hcard : (Finset.univ.erase i).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  calc
    ∑ k : Fin (2 ^ n), blockPhi G i Wmax k =
        ∑ k : Fin (2 ^ n),
          (shapleyWeight (Finset.univ.erase i).card (coalitionOfIndex i k).card *
            marginalContribution G i (coalitionOfIndex i k)) / Wmax :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [blockPhi_def, normalizedMarginal_def, hcard, card_coalitionOfIndex, mul_div_assoc]
    _ = (∑ k : Fin (2 ^ n),
          shapleyWeight (Finset.univ.erase i).card (coalitionOfIndex i k).card *
            marginalContribution G i (coalitionOfIndex i k)) / Wmax := (Finset.sum_div _ _ _).symm
    _ = shapleyValue G i / Wmax := by
      rw [sum_coalitionOfIndex i
        (fun S ↦ shapleyWeight (Finset.univ.erase i).card S.card * marginalContribution G i S),
        shapleyValue_eq_sum_marginalContribution]

/-! ### Complex $2 \times 2$ blocks, block diagonal matrix $B$, and Theorem 1 -/

/-- The complex $2 \times 2$ reflection-rotation block
$\begin{pmatrix} \sqrt{1 - \varphi} & \sqrt{\varphi} \\
\sqrt{\varphi} & -\sqrt{1 - \varphi} \end{pmatrix}$ in $M_2(\mathbb{C})$
(Section V, lines 344–347). -/
noncomputable def naiveBlock (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => (Real.sqrt (1 - φ) : ℂ)
    | 0, 1 => (Real.sqrt φ : ℂ)
    | 1, 0 => (Real.sqrt φ : ℂ)
    | 1, 1 => -(Real.sqrt (1 - φ) : ℂ)

@[simp] lemma naiveBlock_zero_zero (φ : ℝ) : naiveBlock φ 0 0 = (Real.sqrt (1 - φ) : ℂ) := by rfl
@[simp] lemma naiveBlock_zero_one (φ : ℝ) : naiveBlock φ 0 1 = (Real.sqrt φ : ℂ) := by rfl
@[simp] lemma naiveBlock_one_zero (φ : ℝ) : naiveBlock φ 1 0 = (Real.sqrt φ : ℂ) := by rfl
@[simp] lemma naiveBlock_one_one (φ : ℝ) : naiveBlock φ 1 1 = -(Real.sqrt (1 - φ) : ℂ) := by rfl

lemma naiveBlock_isHermitian (φ : ℝ) : (naiveBlock φ).IsHermitian := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

@[simp]
lemma star_naiveBlock (φ : ℝ) : star (naiveBlock φ) = naiveBlock φ := by
  rw [Matrix.star_eq_conjTranspose]; exact (naiveBlock_isHermitian φ).eq

/-- Each $2 \times 2$ block `naiveBlock φ` satisfies $B_k^2 = I_2$ for $\varphi \in [0, 1]$. -/
theorem naiveBlock_mul_self {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    naiveBlock φ * naiveBlock φ = 1 := by
  have h10 : 0 ≤ 1 - φ := sub_nonneg.mpr h1
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.ofReal_mul, Real.mul_self_sqrt h0,
      Real.mul_self_sqrt h10, mul_comm (Real.sqrt φ)]

/-- Each $2 \times 2$ block of $B$ is unitary in $\mathrm{U}(2)$ for $\varphi \in [0, 1]$
(Section V, proof of Theorem 1, lines 362–369). -/
theorem naiveBlock_mem_unitaryGroup {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    naiveBlock φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_naiveBlock]; exact naiveBlock_mul_self h0 h1

/-- The $2^{n+1} \times 2^{n+1}$ complex block diagonal matrix
$B = \bigoplus_{k=0}^{2^n - 1} B_k$ acting on `Fin (2 ^ n) × Fin 2`
(Section V, lines 342–348). -/
noncomputable def naiveBlockDiagMatrix {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) :
    Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then naiveBlock (blockPhi G i Wmax x.1) x.2 y.2 else 0

lemma naiveBlockDiagMatrix_apply {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (x y : Fin (2 ^ n) × Fin 2) :
    naiveBlockDiagMatrix G i Wmax x y =
      if x.1 = y.1 then naiveBlock (blockPhi G i Wmax x.1) x.2 y.2 else 0 := by rfl

lemma naiveBlockDiagMatrix_isHermitian {n : ℕ}
    (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ) :
    (naiveBlockDiagMatrix G i Wmax).IsHermitian := by
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, naiveBlockDiagMatrix_apply]
  by_cases h : k₁ = k₂
  · subst h
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (naiveBlock_isHermitian (blockPhi G i Wmax k₁)).eq b₁) b₂
  · simp [h, Ne.symm h]

@[simp]
lemma star_naiveBlockDiagMatrix {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) :
    star (naiveBlockDiagMatrix G i Wmax) = naiveBlockDiagMatrix G i Wmax := by
  rw [Matrix.star_eq_conjTranspose]; exact (naiveBlockDiagMatrix_isHermitian G i Wmax).eq

theorem naiveBlockDiagMatrix_mul_self {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    naiveBlockDiagMatrix G i Wmax * naiveBlockDiagMatrix G i Wmax = 1 := by
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [naiveBlockDiagMatrix_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁ (fun x _ hx ↦ by simp [Ne.symm hx])
      (fun h ↦ False.elim (h (Finset.mem_univ k₁)))]
    have hblk := congrFun (congrFun
      (naiveBlock_mul_self (blockPhi_nonneg hG i hW k₁) (blockPhi_le_one hG i hW k₁)) b₁) b₂
    rw [Matrix.mul_apply] at hblk
    simpa [Matrix.one_apply, Prod.ext_iff] using hblk
  · rw [Finset.sum_eq_zero]
    · simp [Prod.ext_iff, hk]
    · intro x _
      by_cases hx : k₁ = x
      · subst hx; simp [hk]
      · simp [hx]

/-- **Theorem 1** (Section V, line 359):
The block diagonal matrix $B(n)$ is unitary in $\mathrm{U}(2^{n+1})$. -/
theorem naiveBlockDiagMatrix_mem_unitaryGroup {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    naiveBlockDiagMatrix G i Wmax ∈ Matrix.unitaryGroup (Fin (2 ^ n) × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_naiveBlockDiagMatrix]
  exact naiveBlockDiagMatrix_mul_self hG i hW

/-! ### Hadamard gate $H$ and $n$-qubit tensor power $H^{\otimes n}$ -/

private lemma kronecker_mem_unitaryGroup {m n : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] {U₁ : Matrix m m ℂ} {U₂ : Matrix n n ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup m ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup n ℂ) :
    U₁ ⊗ₖ U₂ ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU₁ hU₂
  rw [hU₁, hU₂, Matrix.one_kronecker_one]

private lemma kronMat_mem_unitaryGroup {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℂ}
    {B : Matrix (Fin b) (Fin b) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin a) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin b) ℂ) :
    Matrix.kronMat A B ∈ Matrix.unitaryGroup (Fin (a * b)) ℂ := by
  rw [Matrix.kronMat_def, Matrix.reindex_apply]
  exact Matrix.submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitaryGroup hA hB)

/-- The $n$-qubit Hadamard operator $H^{\otimes n} = \mathrm{kroneckerPowerMat}(H, n)$ is unitary
in $\mathrm{U}(2^n)$. -/
theorem kroneckerPowerMat_hadamardMat_mem_unitaryGroup (n : ℕ) :
    Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ∈
      Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  induction n with
  | zero => rw [Matrix.kroneckerPowerMat_zero]; exact Submonoid.one_mem _
  | succ n ih =>
    rw [Matrix.kroneckerPowerMat_succ]
    exact kronMat_mem_unitaryGroup ih QuantumInformation.hadamardMat_mem_unitaryGroup

/-- Every entry in column $0$ of $H^{\otimes n}$ equals $\frac{1}{\sqrt{2^n}}$. -/
theorem kroneckerPowerMat_hadamardMat_apply_zero (n : ℕ) (k : Fin (2 ^ n)) :
    Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n k 0 =
      ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk
    simp [Matrix.kroneckerPowerMat_zero]
  | succ n ih =>
    let k' : Fin (2 ^ n * 2) := ⟨k.val, by rw [← pow_succ]; exact k.isLt⟩
    have h0 : (finProdFinEquiv.symm (0 : Fin (2 ^ n * 2))) =
        ((0 : Fin (2 ^ n)), (0 : Fin 2)) :=
      (Equiv.symm_apply_eq finProdFinEquiv).mpr (by ext; simp)
    have hstep :
        Matrix.kroneckerPowerMat QuantumInformation.hadamardMat (n + 1) k 0 =
          Matrix.kronMat (Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n)
            QuantumInformation.hadamardMat k' (0 : Fin (2 ^ n * 2)) := by
      rw [Matrix.kroneckerPowerMat_succ]; rfl
    rw [hstep, Matrix.kronMat_apply, h0, ih, QuantumInformation.hadamardMat_apply]
    simp only [Fin.zero_ne_one, and_false, ↓reduceIte, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [one_div, one_div, ← mul_inv, ← Real.sqrt_mul (by positivity), pow_succ]

theorem hadamardTensor_one_mem_unitaryGroup (n : ℕ) :
    (Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈
      Matrix.unitaryGroup (Fin (2 ^ n) × Fin 2) ℂ :=
  kronecker_mem_unitaryGroup (kroneckerPowerMat_hadamardMat_mem_unitaryGroup n)
    (Submonoid.one_mem _)

/-! ### Quantum state evolution and Theorem 2 -/

/-- The initial $(n + 1)$-qubit computational basis state $|0\rangle^{\otimes n+1}$ in
`EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2)`. -/
noncomputable def zeroKet (n : ℕ) : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2) :=
  EuclideanSpace.single (0, 0) 1

lemma zeroKet_def (n : ℕ) : zeroKet n = EuclideanSpace.single (0, 0) 1 := by rfl

@[simp]
lemma zeroKet_apply (n : ℕ) (x : Fin (2 ^ n) × Fin 2) :
    (zeroKet n).ofLp x = if x = (0, 0) then 1 else 0 := by simp [zeroKet_def]

theorem isNormalizedState_zeroKet (n : ℕ) : QuantumInformation.IsNormalizedState (zeroKet n) := by
  simp [zeroKet_def, QuantumInformation.isNormalizedState_iff]

/-- The uniform-superposition state
$(H^{\otimes n} \otimes I) |0\rangle^{\otimes n+1} =
\sum_{k=0}^{2^n - 1} \frac{1}{\sqrt{2^n}} |k\rangle |0\rangle$
(Section V, proof of Theorem 2, line 386). -/
noncomputable def hadamardZeroState (n : ℕ) : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2) :=
  (Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin (zeroKet n)

lemma hadamardZeroState_def (n : ℕ) :
    hadamardZeroState n =
      (Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin (zeroKet n) := by rfl

theorem hadamardZeroState_eq_toLp (n : ℕ) :
    hadamardZeroState n =
      WithLp.toLp 2
        ((Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (zeroKet n).ofLp) := by
  rw [hadamardZeroState_def]; exact Matrix.toLpLin_apply 2 2 _ _

lemma hadamardZeroState_eq_unitary (n : ℕ) :
    hadamardZeroState n =
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ),
          hadamardTensor_one_mem_unitaryGroup n⟩ (zeroKet n) := by
  rw [hadamardZeroState_eq_toLp, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

theorem isNormalizedState_hadamardZeroState (n : ℕ) :
    QuantumInformation.IsNormalizedState (hadamardZeroState n) := by
  rw [hadamardZeroState_eq_unitary]; exact (isNormalizedState_zeroKet n).map_linearIsometryEquiv _

lemma hadamardZeroState_apply (n : ℕ) (x : Fin (2 ^ n) × Fin 2) :
    (hadamardZeroState n).ofLp x =
      if x.2 = 0 then ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) else 0 := by
  rw [hadamardZeroState_eq_toLp]
  change (∑ y : Fin (2 ^ n) × Fin 2,
      (Matrix.kroneckerPowerMat QuantumInformation.hadamardMat n ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) x y * (zeroKet n).ofLp y) = _
  rw [Finset.sum_eq_single (0, 0) (fun y _ hy ↦ by simp [zeroKet_apply, hy])
    (fun h0 ↦ False.elim (h0 (Finset.mem_univ (0, 0))))]
  by_cases hx : x.2 = 0 <;>
    simp [hx, kroneckerPowerMat_hadamardMat_apply_zero, Matrix.one_apply]

/-- The quantum state $S = B (H^{\otimes n} \otimes I) |0\rangle^{\otimes n+1}$ in
`EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2)` (Section V, Equation (5), line 374). -/
noncomputable def naiveQuantumState {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2) :=
  (naiveBlockDiagMatrix G i Wmax).toEuclideanLin (hadamardZeroState n)

lemma naiveQuantumState_def {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) :
    naiveQuantumState G i Wmax =
      (naiveBlockDiagMatrix G i Wmax).toEuclideanLin (hadamardZeroState n) := by rfl

theorem naiveQuantumState_eq_toLp {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) :
    naiveQuantumState G i Wmax =
      WithLp.toLp 2 ((naiveBlockDiagMatrix G i Wmax) *ᵥ (hadamardZeroState n).ofLp) := by
  rw [naiveQuantumState_def]; exact Matrix.toLpLin_apply 2 2 _ _

lemma naiveQuantumState_eq_unitary {n : ℕ} {G : GameTheory.CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    naiveQuantumState G i Wmax =
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨naiveBlockDiagMatrix G i Wmax, naiveBlockDiagMatrix_mem_unitaryGroup hG i hW⟩
        (hadamardZeroState n) := by
  rw [naiveQuantumState_eq_toLp, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- The quantum state $S$ is a normalized state vector ($\|S\| = 1$). -/
theorem isNormalizedState_naiveQuantumState {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    QuantumInformation.IsNormalizedState (naiveQuantumState G i Wmax) := by
  rw [naiveQuantumState_eq_unitary hG i hW]
  exact (isNormalizedState_hadamardZeroState n).map_linearIsometryEquiv _

private lemma naiveQuantumState_apply_pair {n : ℕ}
    (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ)
    (k : Fin (2 ^ n)) (b : Fin 2) :
    (naiveQuantumState G i Wmax).ofLp (k, b) =
      naiveBlock (blockPhi G i Wmax k) b 0 * ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
  rw [naiveQuantumState_eq_toLp]
  change (∑ y : Fin (2 ^ n) × Fin 2,
      naiveBlockDiagMatrix G i Wmax (k, b) y * (hadamardZeroState n).ofLp y) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k
    (fun x _ hx ↦ by simp [naiveBlockDiagMatrix_apply, Ne.symm hx])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k))), Fin.sum_univ_two]
  simp [naiveBlockDiagMatrix_apply, hadamardZeroState_apply]

lemma naiveQuantumState_apply_zero {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (k : Fin (2 ^ n)) :
    (naiveQuantumState G i Wmax).ofLp (k, 0) =
      ((Real.sqrt (1 - blockPhi G i Wmax k) / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
  rw [naiveQuantumState_apply_pair, naiveBlock_zero_zero, ← Complex.ofReal_mul]; congr 1; ring

lemma naiveQuantumState_apply_one {n : ℕ} (G : GameTheory.CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (k : Fin (2 ^ n)) :
    (naiveQuantumState G i Wmax).ofLp (k, 1) =
      ((Real.sqrt (blockPhi G i Wmax k) / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
  rw [naiveQuantumState_apply_pair, naiveBlock_one_zero, ← Complex.ofReal_mul]; congr 1; ring

/-- Matrix of the rightmost-qubit computational-basis $|1\rangle\langle 1|$ projector
$I^{\otimes n} \otimes \Pi_1$ built from `QuantumInformation.pauliZProjector`. -/
noncomputable def rightmostQubitProjMat (n : ℕ) :
    Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ :=
  (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ
    (QuantumInformation.pauliZProjector.map Complex.ofReal)

lemma rightmostQubitProjMat_def (n : ℕ) :
    rightmostQubitProjMat n =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ
        (QuantumInformation.pauliZProjector.map Complex.ofReal) := by rfl

private lemma pauliZProjector_ofReal_isHermitian :
    (QuantumInformation.pauliZProjector.map Complex.ofReal).IsHermitian := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [QuantumInformation.pauliZProjector_apply_zero_zero,
      QuantumInformation.pauliZProjector_apply_zero_one,
      QuantumInformation.pauliZProjector_apply_one_zero,
      QuantumInformation.pauliZProjector_apply_one_one]

private lemma pauliZProjector_ofReal_mul_self :
    QuantumInformation.pauliZProjector.map Complex.ofReal *
        QuantumInformation.pauliZProjector.map Complex.ofReal =
      QuantumInformation.pauliZProjector.map Complex.ofReal := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      QuantumInformation.pauliZProjector_apply_zero_zero,
      QuantumInformation.pauliZProjector_apply_zero_one,
      QuantumInformation.pauliZProjector_apply_one_zero,
      QuantumInformation.pauliZProjector_apply_one_one]

lemma rightmostQubitProjMat_isHermitian (n : ℕ) : (rightmostQubitProjMat n).IsHermitian := by
  rw [rightmostQubitProjMat_def]
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  by_cases hk : k₂ = k₁
  · subst hk
    simpa [Matrix.conjTranspose_apply, Matrix.kronecker_apply] using
      congrFun (congrFun pauliZProjector_ofReal_isHermitian.eq b₁) b₂
  · simp [hk, Ne.symm hk]

theorem rightmostQubitProjMat_mul_self (n : ℕ) :
    rightmostQubitProjMat n * rightmostQubitProjMat n = rightmostQubitProjMat n := by
  rw [rightmostQubitProjMat_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    pauliZProjector_ofReal_mul_self]

/-- The Hermitian linear operator $I^{\otimes n} \otimes |1\rangle\langle 1|$ measuring the
rightmost qubit of `EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2)`. -/
noncomputable def rightmostQubitProj (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2) :=
  (rightmostQubitProjMat n).toEuclideanLin

lemma rightmostQubitProj_def (n : ℕ) :
    rightmostQubitProj n = (rightmostQubitProjMat n).toEuclideanLin := by rfl

theorem rightmostQubitProj_isSymmetric (n : ℕ) : (rightmostQubitProj n).IsSymmetric := by
  rw [rightmostQubitProj_def, LinearMap.isSymmetric_iff_isSelfAdjoint]
  change (rightmostQubitProjMat n).toEuclideanLin.adjoint = (rightmostQubitProjMat n).toEuclideanLin
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (rightmostQubitProjMat_isHermitian n).eq]

theorem rightmostQubitProj_comp_self (n : ℕ) :
    rightmostQubitProj n ∘ₗ rightmostQubitProj n = rightmostQubitProj n := by
  rw [rightmostQubitProj_def, ← Matrix.toLpLin_mul_same, rightmostQubitProjMat_mul_self]

lemma rightmostQubitProj_apply_ofLp (n : ℕ) (ψ : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2))
    (k : Fin (2 ^ n)) (b : Fin 2) :
    (rightmostQubitProj n ψ).ofLp (k, b) = if b = 1 then ψ.ofLp (k, 1) else 0 := by
  rw [rightmostQubitProj_def, Matrix.toLpLin_apply 2 2]
  change (∑ y : Fin (2 ^ n) × Fin 2, rightmostQubitProjMat n (k, b) y * ψ.ofLp y) = _
  rw [rightmostQubitProjMat_def, Fintype.sum_prod_type, Finset.sum_eq_single k
    (fun x _ hx ↦ by simp [Ne.symm hx]) (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
    Fin.sum_univ_two]
  fin_cases b <;> simp [QuantumInformation.pauliZProjector_apply_zero_zero,
    QuantumInformation.pauliZProjector_apply_zero_one,
    QuantumInformation.pauliZProjector_apply_one_zero,
    QuantumInformation.pauliZProjector_apply_one_one]

/-- The Born expected value of measuring the rightmost qubit of an $(n + 1)$-qubit state
$\psi \in \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}(2^n) \times \mathrm{Fin}\,2)$
via `QuantumInformation.expectationValue`. -/
noncomputable def rightmostQubitExpectation {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2)) : ℝ :=
  QuantumInformation.expectationValue (rightmostQubitProj n) ψ

lemma rightmostQubitExpectation_def {n : ℕ} (ψ : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2)) :
    rightmostQubitExpectation ψ =
      QuantumInformation.expectationValue (rightmostQubitProj n) ψ := by rfl

theorem rightmostQubitExpectation_eq_sum_normSq {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin (2 ^ n) × Fin 2)) :
    rightmostQubitExpectation ψ = ∑ k : Fin (2 ^ n), ‖ψ.ofLp (k, 1)‖ ^ 2 := by
  rw [rightmostQubitExpectation_def, QuantumInformation.expectationValue_apply,
    PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two, RCLike.inner_apply', RCLike.inner_apply',
    rightmostQubitProj_apply_ofLp, rightmostQubitProj_apply_ofLp]
  simp [Complex.conj_mul', ← Complex.ofReal_pow]

/-- Intermediate identity from the proof of Theorem 2 (Section V, lines 391–394):
$$\sum_{k=0}^{2^n - 1} \|B_{(k, 1),(k, 0)}\|^2 = \sum_{k=0}^{2^n - 1} \phi(k, n) =
  \frac{\Phi_i}{W_{\max}}.$$ -/
theorem sum_naiveBlockDiagMatrix_offDiag_normSq {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    ∑ k : Fin (2 ^ n), ‖naiveBlockDiagMatrix G i Wmax (k, 1) (k, 0)‖ ^ 2 =
      shapleyValue G i / Wmax := by
  have hterm (k : Fin (2 ^ n)) :
      ‖naiveBlockDiagMatrix G i Wmax (k, 1) (k, 0)‖ ^ 2 = blockPhi G i Wmax k := by
    simp only [naiveBlockDiagMatrix_apply, ↓reduceIte, naiveBlock_one_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (blockPhi_nonneg hG i hW k)
  simp_rw [hterm]
  exact sum_blockPhi_eq_shapleyValue_div G i Wmax

/-- **Theorem 2** (Section V, lines 377–405):
The Born expected value of measuring the rightmost qubit of
$S = B (H^{\otimes n} \otimes I) |0\rangle^{\otimes n+1}$ is
$$\frac{\Phi_i}{2^n \cdot W_{\max}}.$$ -/
theorem rightmostQubitExpectation_naiveQuantumState {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    rightmostQubitExpectation (naiveQuantumState G i Wmax) =
      shapleyValue G i / ((2 : ℝ) ^ n * Wmax) := by
  rw [rightmostQubitExpectation_eq_sum_normSq]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hterm (k : Fin (2 ^ n)) :
      ‖(naiveQuantumState G i Wmax).ofLp (k, 1)‖ ^ 2 = blockPhi G i Wmax k / (2 : ℝ) ^ n := by
    rw [naiveQuantumState_apply_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (blockPhi_nonneg hG i hW k), Real.sq_sqrt (le_of_lt hpow_pos)]
  simp_rw [hterm]
  rw [← Finset.sum_div, sum_blockPhi_eq_shapleyValue_div, div_div, mul_comm Wmax ((2 : ℝ) ^ n)]

/-- Scaling the expected value of the rightmost qubit of $S$ by $2^n \cdot W_{\max}$ recovers
the exact Shapley value $\Phi_i$ (Section V, lines 408–409). -/
theorem mul_rightmostQubitExpectation_naiveQuantumState {n : ℕ}
    {G : GameTheory.CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    ((2 : ℝ) ^ n * Wmax) * rightmostQubitExpectation (naiveQuantumState G i Wmax) =
      shapleyValue G i := by
  rw [rightmostQubitExpectation_naiveQuantumState hG i hW]
  exact mul_div_cancel₀ _ (mul_ne_zero (by positivity) (ne_of_gt hW.pos))

/-! ### Non-vacuity witnesses and Section V source discrepancies -/

/-- Non-vacuity witness for `IsValidWMax`: `Wmax = 1 / 2` fails `IsValidWMax chineseFoodGame 0`
even though `0 < 1 / 2`. -/
theorem exists_not_isValidWMax :
    ∃ (G : GameTheory.CooperativeGame (Fin 3)) (i : Fin 3) (Wmax : ℝ), ¬ IsValidWMax G i Wmax := by
  refine ⟨chineseFoodGame, 0, 1 / 2, fun hW ↦ ?_⟩
  have hle := hW.abs_marginalContribution_le
    (show ({1} : Finset (Fin 3)) ∈ (Finset.univ.erase (0 : Fin 3)).powerset by decide)
  have h01 : insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} := by decide
  rw [marginalContribution_def, h01, chineseFoodGame_pair_zero_one,
    chineseFoodGame_singleton_one] at hle
  norm_num at hle

/-- Refutation of the Section V claim (`main.tex:357`) that $c(k)$ is the number of ones in the
$\log n$-bit binary representation of $k$: for $n = 2$ and $k = 3 < 2^2$, `bitCount 2 3 = 2`
strictly exceeds both `Nat.log 2 2 = 1` and `Nat.clog 2 2 = 1`. -/
theorem bitCount_two_three_gt_log :
    bitCount 2 3 = 2 ∧ Nat.log 2 2 = 1 ∧ Nat.clog 2 2 = 1 ∧
      Nat.log 2 2 < bitCount 2 3 ∧ Nat.clog 2 2 < bitCount 2 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem not_bitCount_le_log :
    ¬ (∀ (n : ℕ) (k : Fin (2 ^ n)), bitCount n k ≤ Nat.log 2 n) :=
  fun h ↦ (not_le_of_gt bitCount_two_three_gt_log.2.2.2.1) (h 2 3)

private lemma chineseFoodGame_abs_marginal_zero_le_one (S : Finset (Fin 3))
    (hS : S ∈ (Finset.univ.erase (0 : Fin 3)).powerset) :
    |marginalContribution chineseFoodGame 0 S| ≤ 1 := by
  have hpow : (Finset.univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  have h12 : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [hpow] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl <;> simp [marginalContribution_def, h12]

lemma isValidWMax_chineseFoodGame_zero_one : IsValidWMax chineseFoodGame 0 1 :=
  (isValidWMax_iff _ _ _).mpr ⟨by norm_num, chineseFoodGame_abs_marginal_zero_le_one⟩

lemma isValidWMax_chineseFoodGame_zero_two : IsValidWMax chineseFoodGame 0 2 :=
  (isValidWMax_iff _ _ _).mpr
    ⟨by norm_num, fun S hS ↦ (chineseFoodGame_abs_marginal_zero_le_one S hS).trans (by norm_num)⟩

/-- Refutation of the missing $1 / W_{\max}$ factor in the Section V proof of Theorem 2
(`main.tex:392`): for `chineseFoodGame`, player $0$, and $W_{\max} = 2$,
$\sum_{k=0}^3 \phi(k, 2) = \Phi_0 / 2 = 1/3 \ne 2/3 = \Phi_0$. -/
theorem sum_blockPhi_ne_shapleyValue_chineseFoodGame :
    IsValidWMax chineseFoodGame 0 2 ∧
      ∑ k : Fin (2 ^ 2), blockPhi chineseFoodGame 0 2 k = 1 / 3 ∧
      shapleyValue chineseFoodGame 0 = 2 / 3 ∧
      ∑ k : Fin (2 ^ 2), blockPhi chineseFoodGame 0 2 k ≠ shapleyValue chineseFoodGame 0 := by
  have hsum : ∑ k : Fin (2 ^ 2), blockPhi chineseFoodGame 0 2 k = 1 / 3 := by
    rw [sum_blockPhi_eq_shapleyValue_div, shapleyValue_chineseFoodGame_zero]; norm_num
  refine ⟨isValidWMax_chineseFoodGame_zero_two, hsum, shapleyValue_chineseFoodGame_zero, ?_⟩
  rw [hsum, shapleyValue_chineseFoodGame_zero]; norm_num

/-- Flat $2^{n+1} \times 2^{n+1}$ indexing of `naiveBlockDiagMatrix` via `finProdFinEquiv`. -/
noncomputable def flatNaiveBlockDiagMatrix {n : ℕ}
    (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.reindex (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm))
    (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)) (naiveBlockDiagMatrix G i Wmax)

lemma flatNaiveBlockDiagMatrix_def {n : ℕ}
    (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ) :
    flatNaiveBlockDiagMatrix G i Wmax =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm))
        (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm))
        (naiveBlockDiagMatrix G i Wmax) := by rfl

lemma flatNaiveBlockDiagMatrix_apply {n : ℕ}
    (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ)
    (r c : Fin (2 ^ (n + 1))) :
    flatNaiveBlockDiagMatrix G i Wmax r c =
      naiveBlockDiagMatrix G i Wmax
        ((finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)).symm r)
        ((finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)).symm c) := by rfl

lemma flatNaiveBlockDiagMatrix_apply_block {n : ℕ}
    (G : GameTheory.CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ)
    (k : Fin (2 ^ n)) (a b : Fin 2) :
    flatNaiveBlockDiagMatrix G i Wmax
        ((finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)) (k, a))
        ((finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)) (k, b)) =
      naiveBlockDiagMatrix G i Wmax (k, a) (k, b) := by
  rw [flatNaiveBlockDiagMatrix_apply]; simp

/-- Refutation of the literal flat off-diagonal sum $\sum_{k=0}^{2^n-1} (B_{k+1,k})^2$
in the proof of Theorem 2 (`main.tex:391`): for $n = 2$, `chineseFoodGame`, $i = 0$, and
$W_{\max} = 1$, the entry $B_{2, 1}$ crosses blocks and vanishes, and
$\sum_{k=0}^{3} \|B_{k+1, k}\|^2 = 1/6 \ne 2/3 = \Phi_0 / W_{\max}$. -/
theorem sum_literal_succ_entry_ne :
    IsValidWMax chineseFoodGame 0 1 ∧
      flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      (∑ k : Fin (2 ^ 2),
        ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1
          ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩‖ ^ 2) = 1 / 6 ∧
      shapleyValue chineseFoodGame 0 / 1 = 2 / 3 ∧
      (∑ k : Fin (2 ^ 2),
        ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1
          ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩‖ ^ 2) ≠
        shapleyValue chineseFoodGame 0 / 1 := by
  let e := finProdFinEquiv.trans (finCongr (pow_succ 2 2).symm)
  have hc : coalitionOfIndex (0 : Fin 3) (0 : Fin (2 ^ 2)) = ∅ ∧
      coalitionOfIndex (0 : Fin 3) (1 : Fin (2 ^ 2)) = {1} ∧
      bitCount 2 0 = 0 ∧ bitCount 2 1 = 1 := by decide
  have hphi0 : blockPhi chineseFoodGame 0 1 0 = 0 := by
    simp [blockPhi_def, hc.2.2.1, normalizedMarginal_def, hc.1, marginalContribution_def]
  have hphi1 : blockPhi chineseFoodGame 0 1 1 = 1 / 6 := by
    rw [blockPhi_def, hc.2.2.2, normalizedMarginal_def, hc.2.1, marginalContribution_def,
      show insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} by decide,
      chineseFoodGame_pair_zero_one, chineseFoodGame_singleton_one, shapleyWeight_def]; norm_num
  have hs : e.symm ⟨0, by decide⟩ = (0, 0) ∧ e.symm ⟨1, by decide⟩ = (0, 1) ∧
      e.symm ⟨2, by decide⟩ = (1, 0) ∧ e.symm ⟨3, by decide⟩ = (1, 1) ∧
      e.symm ⟨4, by decide⟩ = (2, 0) := by decide
  have h10 : flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := by
    rw [flatNaiveBlockDiagMatrix_apply]; change naiveBlockDiagMatrix _ _ _ (e.symm _) (e.symm _) = _
    rw [hs.2.1, hs.1, naiveBlockDiagMatrix_apply]; simp [hphi0]
  have h21 : flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := by
    rw [flatNaiveBlockDiagMatrix_apply]; change naiveBlockDiagMatrix _ _ _ (e.symm _) (e.symm _) = _
    rw [hs.2.2.1, hs.2.1, naiveBlockDiagMatrix_apply]; simp
  have h32 :
      ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨3, by decide⟩ ⟨2, by decide⟩‖ ^ 2 = 1 / 6 := by
    rw [flatNaiveBlockDiagMatrix_apply]
    change ‖naiveBlockDiagMatrix _ _ _ (e.symm _) (e.symm _)‖ ^ 2 = _
    rw [hs.2.2.2.1, hs.2.2.1, naiveBlockDiagMatrix_apply]; simp [hphi1, Complex.norm_real, sq_abs]
  have h43 : flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨4, by decide⟩ ⟨3, by decide⟩ = 0 := by
    rw [flatNaiveBlockDiagMatrix_apply]; change naiveBlockDiagMatrix _ _ _ (e.symm _) (e.symm _) = _
    rw [hs.2.2.2.2, hs.2.2.2.1, naiveBlockDiagMatrix_apply]; simp
  have hsum :
      (∑ k : Fin (2 ^ 2),
        ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1
          ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩‖ ^ 2) = 1 / 6 := by
    change (∑ k : Fin 4,
      ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩‖ ^ 2) =
      1 / 6
    rw [Fin.sum_univ_four]
    change ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨1, by decide⟩ ⟨0, by decide⟩‖ ^ 2 +
      ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨2, by decide⟩ ⟨1, by decide⟩‖ ^ 2 +
      ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨3, by decide⟩ ⟨2, by decide⟩‖ ^ 2 +
      ‖flatNaiveBlockDiagMatrix chineseFoodGame 0 1 ⟨4, by decide⟩ ⟨3, by decide⟩‖ ^ 2 = 1 / 6
    rw [h10, h21, h43, h32]; norm_num
  have hdiv : shapleyValue chineseFoodGame 0 / 1 = 2 / 3 := by
    rw [shapleyValue_chineseFoodGame_zero, div_one]
  refine ⟨isValidWMax_chineseFoodGame_zero_one, h21, hsum, hdiv, ?_⟩
  rw [hsum, hdiv]; norm_num

end Papers.arxiv_2301_04727
