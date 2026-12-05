module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v1), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.QuantumGates
public import Papers.arxiv_2310_05013.GroverFramework
public import Papers.arxiv_2310_05013.Combinatorics
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Matrices, Grover Overshooting, Table 1, and W-Cycle Asymptotics

Formalization of the remaining analytical results from Sections 2.1, 2.2, and 3.2 of
`arXiv:2310.05013v1` under standard Lean axioms:
1. Exact `2 × 2` computational-basis matrix representations of `NOT`, `Z`, and `H` (Section 2.1).
2. Non-solution Born probabilities and Grover overshooting bounds (Section 2.2, Figure 4).
3. Full `10 × 10` verification of Table 1 (`oracleCapacity` for `1 ≤ ℓ, m ≤ 10`), existence and
   definition of `minRequiredAncilla`, asymptotic equivalences `N_m^{(ℓ)} ~ C(m-2, ℓ)` and
   `F_m^{(ℓ)} ~ m^ℓ / ℓ!`, `O(R^{1/ℓ})` ancilla scaling (`Asymptotics.IsBigO`), and the
   gate-count-to-capacity asymptotic ratio `G_m^{(ℓ)} / F_m^{(ℓ)} → 2^ℓ` (Section 3.2).

## Main declarations

- **Single-qubit gate matrices**: `pauliX_one_qubit_matrix`, `pauliZ_one_qubit_matrix`,
  `hadamardGate_one_qubit_matrix`.
- **Grover overshooting**: `grover_nonSolution_bornProb`, `grover_overshoot_step`,
  `grover_overshoot_after_optimalIters`.
- **Table 1 & minimum ancillae**: `table1Expected`, `table1_full_verified`,
  `le_oracleCapacity`, `exists_oracleCapacity_ge`, `minRequiredAncilla`,
  `minRequiredAncilla_spec`, `minRequiredAncilla_le`.
- **W-cycle asymptotics**: `uCapacity_tendsto_choose`, `oracleCapacity_tendsto_choose`,
  `oracleCapacity_tendsto_pow_div_factorial`, `minRequiredAncilla_le_explicit`,
  `minRequiredAncilla_isBigO`, `oracleFuncGateCount_div_oracleCapacity_tendsto`.

## Source correspondence

From `main.tex`:
- Section 2.1 (`main.tex:305-424`): `pauliX_one_qubit_matrix`, `pauliZ_one_qubit_matrix`,
  `hadamardGate_one_qubit_matrix`.
- Section 2.2, Figure 4 (`main.tex:566-574`): `grover_nonSolution_bornProb`,
  `grover_overshoot_step`, `grover_overshoot_after_optimalIters`.
- Section 3.2, Table 1 (`main.tex:1049-1073`): `table1Expected`, `table1_full_verified`.
- Section 3.2 (`main.tex:1109-1127`): `uCapacity_tendsto_choose`, `oracleCapacity_tendsto_choose`,
  `oracleCapacity_tendsto_pow_div_factorial`, `minRequiredAncilla`, `minRequiredAncilla_isBigO`,
  `oracleFuncGateCount_div_oracleCapacity_tendsto`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation Filter Topology Asymptotics

/-! ### Section 2.1: Single-Qubit Gate Matrices -/

private lemma oneQubit_fin_cases (i : Fin (2 ^ 1)) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma oneQubit_bitsToFinEquiv_false : bitsToFinEquiv 1 ![false] = 0 := by
  rw [Fin.ext_iff, bitsToFinEquiv_apply]
  decide

private lemma oneQubit_bitsToFinEquiv_true : bitsToFinEquiv 1 ![true] = 1 := by
  rw [Fin.ext_iff, bitsToFinEquiv_apply]
  decide

private lemma oneQubit_bitsToFinEquiv_symm_zero :
    (bitsToFinEquiv 1).symm 0 = ![false] := by
  ext i; fin_cases i
  rw [bitsToFinEquiv_symm_apply]
  decide

private lemma oneQubit_bitsToFinEquiv_symm_one :
    (bitsToFinEquiv 1).symm 1 = ![true] := by
  ext i; fin_cases i
  rw [bitsToFinEquiv_symm_apply]
  decide

/-- Computational-basis `2 × 2` matrix of the single-qubit `NOT` (`X`) gate. -/
theorem pauliX_one_qubit_matrix :
    LinearMap.toMatrix (computationalBasis 1) (computationalBasis 1)
      (((qubitSpaceEquivFin 1).symm.trans (pauliXLinearIsometryEquiv (0 : Fin 1))).trans
        (qubitSpaceEquivFin 1)).toLinearMap =
      (Matrix.of fun
        | 0, 0 => 0 | 0, 1 => 1
        | 1, 0 => 1 | 1, 1 => 0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  have hbf0 : bitFlip (0 : Fin 1) ![false] = ![true] := by decide
  have hbf1 : bitFlip (0 : Fin 1) ![true] = ![false] := by decide
  have h0ne1 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  ext i j
  rw [LinearMap.toMatrix_apply, computationalBasis_repr, computationalBasis_apply]
  change (qubitSpaceEquivFin 1 (pauliXLinearIsometryEquiv (0 : Fin 1)
    ((qubitSpaceEquivFin 1).symm (EuclideanSpace.single j 1)))).ofLp i = _
  rw [qubitSpaceEquivFin_apply, pauliXLinearIsometryEquiv_apply, pauliXOp_apply,
    qubitSpaceEquivFin_symm_apply, PiLp.single_apply]
  rcases oneQubit_fin_cases i with rfl | rfl <;> rcases oneQubit_fin_cases j with rfl | rfl
  · rw [oneQubit_bitsToFinEquiv_symm_zero, hbf0, oneQubit_bitsToFinEquiv_true]
    simp [h0ne1.symm]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_zero, hbf0, oneQubit_bitsToFinEquiv_true]
    simp; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_one, hbf1, oneQubit_bitsToFinEquiv_false]
    simp; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_one, hbf1, oneQubit_bitsToFinEquiv_false]
    simp [h0ne1]; rfl

/-- Computational-basis `2 × 2` matrix of the single-qubit `Z` gate. -/
theorem pauliZ_one_qubit_matrix :
    LinearMap.toMatrix (computationalBasis 1) (computationalBasis 1)
      (((qubitSpaceEquivFin 1).symm.trans (pauliZLinearIsometryEquiv (0 : Fin 1))).trans
        (qubitSpaceEquivFin 1)).toLinearMap =
      (Matrix.of fun
        | 0, 0 => 1 | 0, 1 => 0
        | 1, 0 => 0 | 1, 1 => -1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  have h0ne1 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  ext i j
  rw [LinearMap.toMatrix_apply, computationalBasis_repr, computationalBasis_apply]
  change (qubitSpaceEquivFin 1 (pauliZLinearIsometryEquiv (0 : Fin 1)
    ((qubitSpaceEquivFin 1).symm (EuclideanSpace.single j 1)))).ofLp i = _
  rw [qubitSpaceEquivFin_apply, pauliZLinearIsometryEquiv_apply, pauliZOp_apply,
    qubitSpaceEquivFin_symm_apply, PiLp.single_apply]
  rcases oneQubit_fin_cases i with rfl | rfl <;> rcases oneQubit_fin_cases j with rfl | rfl
  · rw [oneQubit_bitsToFinEquiv_symm_zero, oneQubit_bitsToFinEquiv_false]
    simp [bitSpin_false]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_zero, oneQubit_bitsToFinEquiv_false]
    simp [h0ne1]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_one, oneQubit_bitsToFinEquiv_true]
    simp [h0ne1.symm]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_one, oneQubit_bitsToFinEquiv_true]
    simp [bitSpin_true]; rfl

/-- Computational-basis `2 × 2` matrix of the single-qubit Hadamard (`H`) gate. -/
theorem hadamardGate_one_qubit_matrix :
    LinearMap.toMatrix (computationalBasis 1) (computationalBasis 1)
      (((qubitSpaceEquivFin 1).symm.trans (hadamardGate 1 0)).trans
        (qubitSpaceEquivFin 1)).toLinearMap =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.of fun
        | 0, 0 => 1 | 0, 1 => 1
        | 1, 0 => 1 | 1, 1 => -1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) := by
  have h00 : Function.update (![false] : Fin 1 → Bool) 0 false = ![false] := by decide
  have h01 : Function.update (![false] : Fin 1 → Bool) 0 true = ![true] := by decide
  have h10 : Function.update (![true] : Fin 1 → Bool) 0 false = ![false] := by decide
  have h11 : Function.update (![true] : Fin 1 → Bool) 0 true = ![true] := by decide
  have h0ne1 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  ext i j
  rw [LinearMap.toMatrix_apply, computationalBasis_repr, computationalBasis_apply]
  change (qubitSpaceEquivFin 1 (hadamardGate 1 0
    ((qubitSpaceEquivFin 1).symm (EuclideanSpace.single j 1)))).ofLp i = _
  rw [qubitSpaceEquivFin_apply, hadamardGate_apply, qubitSpaceEquivFin_symm_apply,
    qubitSpaceEquivFin_symm_apply]
  rcases oneQubit_fin_cases i with rfl | rfl <;> rcases oneQubit_fin_cases j with rfl | rfl
  · rw [oneQubit_bitsToFinEquiv_symm_zero, h00, h01,
      oneQubit_bitsToFinEquiv_false, oneQubit_bitsToFinEquiv_true]
    simp [h0ne1.symm]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_zero, h00, h01,
      oneQubit_bitsToFinEquiv_false, oneQubit_bitsToFinEquiv_true]
    simp [h0ne1]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_one, h10, h11,
      oneQubit_bitsToFinEquiv_false, oneQubit_bitsToFinEquiv_true]
    simp [h0ne1.symm]; rfl
  · rw [oneQubit_bitsToFinEquiv_symm_one, h10, h11,
      oneQubit_bitsToFinEquiv_false, oneQubit_bitsToFinEquiv_true]
    simp only [Nat.reducePow, Fin.isValue, one_div, Complex.ofReal_inv, ne_eq, h0ne1,
      not_false_eq_true, PiLp.single_eq_of_ne, Matrix.cons_val_fin_one, ↓reduceIte,
      PiLp.single_eq_same, mul_one, zero_add, mul_neg, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    change -(↑(Real.sqrt 2) : ℂ)⁻¹ = (↑(Real.sqrt 2) : ℂ)⁻¹ * (-1)
    ring

/-! ### Section 2.2: Non-Solution Probabilities and Grover Overshooting -/

private lemma sum_ket_ofLp_mem_local {n : ℕ} (T : Finset (Fin n → Bool)) (y : Fin n → Bool) :
    (∑ x ∈ T, ket x).ofLp y = if y ∈ T then 1 else 0 := by
  classical
  have hsum : (∑ x ∈ T, ket x).ofLp y = ∑ x ∈ T, (ket x).ofLp y := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum]
  simp only [ket_apply]
  by_cases hy : y ∈ T
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy.symm]
    · intro hny; exact absurd hy hny
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro x hx; have hyx : y ≠ x := fun h ↦ hy (h ▸ hx); simp [hyx]

/-- Exact Born probability of measuring a fixed non-solution state `y ∉ S` after `k` Grover
iterations: `cos²((2k+1)θ/2) / (2^n - |S|)`. -/
theorem grover_nonSolution_bornProb {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) (k : ℕ) {y : Fin n → Bool} (hy : y ∉ S) :
    bornProb (((groverOperator S) ^ k) (uniformState n)) y =
      Real.cos ((2 * k + 1 : ℝ) / 2 * groverAngle n S.card) ^ 2 /
        ((2 ^ n - S.card : ℕ) : ℝ) := by
  rw [groverOperator_pow_uniformState hpos hlt k, bornProb_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, nonSolutionState_def, solutionState_def,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, sum_ket_ofLp_mem_local,
    sum_ket_ofLp_mem_local]
  have hyDiff : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
  simp only [hyDiff, ↓reduceIte, hy, mul_zero, add_zero, mul_one]
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    one_div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_one_div]

private lemma groverAngle_pos {n M : ℕ} (hM : 0 < M) (_hMN : M < 2 ^ n) :
    0 < groverAngle n M := by
  rw [groverAngle_def]
  have hpos : 0 < Real.sqrt ((M : ℝ) / (2 ^ n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  linarith [Real.arcsin_pos.mpr hpos]

/-- Overshooting step beyond `π/2`: while `(2k+1)θ/2 ∈ [π/2, π - θ]`, applying one more Grover
iteration strictly decreases the total solution probability and strictly increases the Born
probability of every wrong-solution state `y ∉ S`. -/
theorem grover_overshoot_step {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hlt : S.card < 2 ^ n) (k : ℕ)
    (hpi2 : Real.pi / 2 ≤ (2 * (k : ℝ) + 1) / 2 * groverAngle n S.card)
    (hpi : (2 * ((k + 1 : ℕ) : ℝ) + 1) / 2 * groverAngle n S.card ≤ Real.pi) :
    (∑ x ∈ S, bornProb (((groverOperator S) ^ (k + 1)) (uniformState n)) x) <
        (∑ x ∈ S, bornProb (((groverOperator S) ^ k) (uniformState n)) x) ∧
      ∀ y ∉ S,
        bornProb (((groverOperator S) ^ k) (uniformState n)) y <
          bornProb (((groverOperator S) ^ (k + 1)) (uniformState n)) y := by
  set θ : ℝ := groverAngle n S.card
  have hθ_pos : 0 < θ := groverAngle_pos hpos hlt
  set φ₁ : ℝ := (2 * (k : ℝ) + 1) / 2 * θ
  set φ₂ : ℝ := (2 * ((k + 1 : ℕ) : ℝ) + 1) / 2 * θ
  have hlt_φ : φ₁ < φ₂ := by
    have hdiff : φ₂ - φ₁ = θ := by dsimp [φ₁, φ₂]; push_cast; ring
    linarith
  have hsin_lt : Real.sin φ₂ < Real.sin φ₁ := by
    have h1 : Real.sin φ₁ = Real.cos (φ₁ - Real.pi / 2) := (Real.cos_sub_pi_div_two φ₁).symm
    have h2 : Real.sin φ₂ = Real.cos (φ₂ - Real.pi / 2) := (Real.cos_sub_pi_div_two φ₂).symm
    rw [h1, h2]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hsin2_nn : 0 ≤ Real.sin φ₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hpi
  have hsin_sq : Real.sin φ₂ ^ 2 < Real.sin φ₁ ^ 2 := by nlinarith
  have hcos_sq : Real.cos φ₁ ^ 2 < Real.cos φ₂ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq φ₁, Real.sin_sq_add_cos_sq φ₂]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [grover_solution_prob hpos hlt (k + 1), grover_solution_prob hpos hlt k]
    change Real.sin φ₂ ^ 2 < Real.sin φ₁ ^ 2
    exact hsin_sq
  · rw [grover_nonSolution_bornProb hpos hlt k hy, grover_nonSolution_bornProb hpos hlt (k + 1) hy]
    have hden : (0 : ℝ) < ((2 ^ n - S.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    change Real.cos φ₁ ^ 2 / ((2 ^ n - S.card : ℕ) : ℝ) <
      Real.cos φ₂ ^ 2 / ((2 ^ n - S.card : ℕ) : ℝ)
    exact div_lt_div_of_pos_right hcos_sq hden

/-- Overshooting past `K = groverOptimalIters n S.card` (Figure 4): whenever `0 < S.card` and
`4 * S.card ≤ 2 ^ n`, running `K + 1` Grover iterations strictly decreases total solution
probability and strictly increases the probability of every wrong-solution state `y ∉ S`. -/
theorem grover_overshoot_after_optimalIters {n : ℕ} {S : Finset (Fin n → Bool)}
    (hpos : 0 < S.card) (hle : 4 * S.card ≤ 2 ^ n) :
    let K := groverOptimalIters n S.card
    (∑ x ∈ S, bornProb (((groverOperator S) ^ (K + 1)) (uniformState n)) x) <
        (∑ x ∈ S, bornProb (((groverOperator S) ^ K) (uniformState n)) x) ∧
      ∀ y ∉ S,
        bornProb (((groverOperator S) ^ K) (uniformState n)) y <
          bornProb (((groverOperator S) ^ (K + 1)) (uniformState n)) y := by
  intro K
  have hlt : S.card < 2 ^ n := by omega
  set θ : ℝ := groverAngle n S.card
  have hθ_pos : 0 < θ := groverAngle_pos hpos hlt
  have hθ_le : θ ≤ Real.pi / 3 := by
    have hle_quarter : (S.card : ℝ) / (2 ^ n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show S.card * 4 ≤ 1 * 2 ^ n by omega)
    have hsqrt_half : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; norm_num
    have hsqrt_le : Real.sqrt ((S.card : ℝ) / (2 ^ n : ℝ)) ≤ 1 / 2 := by
      rw [hsqrt_half]
      exact Real.sqrt_le_sqrt hle_quarter
    have harcsin_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have harcsin_le : Real.arcsin (Real.sqrt ((S.card : ℝ) / (2 ^ n : ℝ))) ≤ Real.pi / 6 := by
      rw [← harcsin_half]
      exact Real.arcsin_le_arcsin hsqrt_le
    dsimp [θ]; rw [groverAngle_def]; linarith
  have harccos : Real.arccos (Real.sqrt ((S.card : ℝ) / (2 ^ n : ℝ))) =
      Real.pi / 2 - θ / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    dsimp [θ]; rw [groverAngle_def, mul_div_cancel_left₀ _ (by norm_num)]
  set q : ℝ := Real.arccos (Real.sqrt ((S.card : ℝ) / (2 ^ n : ℝ))) / θ
  have hq_gt : -(1 / 2 : ℝ) < q := by
    dsimp [q]; rw [harccos, lt_div_iff₀ hθ_pos]
    linarith [Real.pi_pos, hθ_le]
  have hround_nn : (0 : ℤ) ≤ round q := by
    have hsub := (abs_le.mp (abs_sub_round q)).2
    have hm1 : (-1 : ℝ) < (round q : ℝ) := by linarith
    have hm1Z : (-1 : ℤ) < round q := by exact_mod_cast hm1
    omega
  have hK_eq : (K : ℝ) = (round q : ℝ) := by
    dsimp [K]; rw [groverOptimalIters_def]
    change ((Int.toNat (round q) : ℤ) : ℝ) = (round q : ℝ)
    rw [Int.toNat_of_nonneg hround_nn]
  have hq_mem := round_eq_iff.mp (rfl : round q = round q)
  rw [Set.mem_Ico, ← hK_eq] at hq_mem
  have hlt_abs : |(K : ℝ) - q| < (K : ℝ) + 1 - q := by
    rw [abs_lt]
    constructor <;> linarith [hq_mem.1, hq_mem.2]
  have hnonneg_next : (1 / 2 : ℝ) < (K : ℝ) + 1 - q := by linarith [hq_mem.2]
  have hle_next : (K : ℝ) + 1 - q ≤ 3 / 2 := by linarith [hq_mem.1]
  have hangle_lt : |((K : ℝ) - q) * θ| < ((K : ℝ) + 1 - q) * θ := by
    rw [abs_mul, abs_of_pos hθ_pos]
    exact mul_lt_mul_of_pos_right hlt_abs hθ_pos
  have hangle_nn : 0 ≤ ((K : ℝ) + 1 - q) * θ :=
    mul_nonneg (by linarith [hnonneg_next]) hθ_pos.le
  have hangle_le : ((K : ℝ) + 1 - q) * θ ≤ Real.pi / 2 := by
    calc ((K : ℝ) + 1 - q) * θ ≤ (3 / 2 : ℝ) * (Real.pi / 3) :=
          mul_le_mul hle_next hθ_le hθ_pos.le (by norm_num)
      _ = Real.pi / 2 := by ring
  have hcos_lt : Real.cos (((K : ℝ) + 1 - q) * θ) < Real.cos (((K : ℝ) - q) * θ) := by
    rw [← Real.cos_abs (((K : ℝ) - q) * θ)]
    exact Real.strictAntiOn_cos
      ⟨abs_nonneg _, (hangle_lt.le.trans hangle_le).trans (by linarith [Real.pi_pos])⟩
      ⟨hangle_nn, hangle_le.trans (by linarith [Real.pi_pos])⟩ hangle_lt
  have hcos_nn : 0 ≤ Real.cos (((K : ℝ) + 1 - q) * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hangle_nn], hangle_le⟩
  have hsin_eq_K :
      Real.sin ((2 * (K : ℝ) + 1) / 2 * θ) = Real.cos (((K : ℝ) - q) * θ) := by
    have harg : (2 * (K : ℝ) + 1) / 2 * θ = ((K : ℝ) - q) * θ + Real.pi / 2 := by
      dsimp [q]; rw [harccos]; field_simp [hθ_pos.ne']; ring
    rw [harg, Real.sin_add_pi_div_two]
  have hsin_eq_K1 :
      Real.sin ((2 * ((K + 1 : ℕ) : ℝ) + 1) / 2 * θ) =
        Real.cos (((K : ℝ) + 1 - q) * θ) := by
    have harg : (2 * ((K + 1 : ℕ) : ℝ) + 1) / 2 * θ =
        ((K : ℝ) + 1 - q) * θ + Real.pi / 2 := by
      dsimp [q]; rw [harccos]; push_cast; field_simp [hθ_pos.ne']; ring
    rw [harg, Real.sin_add_pi_div_two]
  have hsin_sq :
      Real.sin ((2 * ((K + 1 : ℕ) : ℝ) + 1) / 2 * θ) ^ 2 <
        Real.sin ((2 * (K : ℝ) + 1) / 2 * θ) ^ 2 := by
    rw [hsin_eq_K, hsin_eq_K1]
    exact sq_lt_sq' (by linarith) hcos_lt
  have hcos_sq :
      Real.cos ((2 * (K : ℝ) + 1) / 2 * θ) ^ 2 <
        Real.cos ((2 * ((K + 1 : ℕ) : ℝ) + 1) / 2 * θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq ((2 * (K : ℝ) + 1) / 2 * θ),
      Real.sin_sq_add_cos_sq ((2 * ((K + 1 : ℕ) : ℝ) + 1) / 2 * θ)]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [grover_solution_prob hpos hlt (K + 1), grover_solution_prob hpos hlt K]
    exact hsin_sq
  · rw [grover_nonSolution_bornProb hpos hlt K hy,
      grover_nonSolution_bornProb hpos hlt (K + 1) hy]
    have hden : (0 : ℝ) < ((2 ^ n - S.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    exact div_lt_div_of_pos_right hcos_sq hden

/-! ### Section 3.2: Complete Table 1, Minimum Ancillae, and Asymptotic Scaling -/

/-- Reference `10 × 10` matrix of maximum solvable equation counts `F_m^{(ℓ)}` for `1 ≤ ℓ, m ≤ 10`
(indexed by `0`-based `Fin 10` corresponding to `ℓ - 1` and `m - 1`). -/
def table1Expected (ℓ m : Fin 10) : ℕ :=
  let rows : Vector (Vector ℕ 10) 10 :=
    #v[#v[1, 2, 3, 4, 5,  6,  7,   8,   9,   10],
       #v[1, 2, 4, 7, 11, 16, 22,  29,  37,  46],
       #v[1, 2, 4, 8, 15, 26, 42,  64,  93,  130],
       #v[1, 2, 4, 8, 16, 31, 57,  99,  163, 256],
       #v[1, 2, 4, 8, 16, 32, 63,  120, 219, 382],
       #v[1, 2, 4, 8, 16, 32, 64,  127, 247, 466],
       #v[1, 2, 4, 8, 16, 32, 64,  128, 255, 502],
       #v[1, 2, 4, 8, 16, 32, 64,  128, 256, 511],
       #v[1, 2, 4, 8, 16, 32, 64,  128, 256, 512],
       #v[1, 2, 4, 8, 16, 32, 64,  128, 256, 512]]
  (rows.get ℓ).get m

/-- Exhaustive verification of all `100` entries of Table 1 (`1 ≤ ℓ, m ≤ 10`). -/
theorem table1_full_verified (ℓ m : Fin 10) :
    oracleCapacity (ℓ.1 + 1) (m.1 + 1) = table1Expected ℓ m := by
  rw [cor_oraclecapacity (by omega) (by omega)]
  revert ℓ m
  decide

private lemma le_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 1 - 1 = k + 1 by omega, pow_succ]
    have hk : k + 1 ≤ 2 ^ k := ih (by omega)
    omega

/-- Any level `ℓ ≥ 1` W-cycle oracle on `m` ancilla qubits encodes at least `m` equations. -/
theorem le_oracleCapacity {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) : m ≤ oracleCapacity ℓ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [oracleCapacity_zero_right]
  · rw [cor_oraclecapacity hℓ hm]
    split_ifs
    · exact le_two_pow_sub_one hm
    · have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (ℓ + 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_range]
        rcases hj with rfl | rfl <;> omega
      have hsum := Finset.sum_le_sum_of_subset (f := fun j ↦ (m - 1).choose j) hsub
      rw [Finset.sum_pair (by decide), Nat.choose_zero_right, Nat.choose_one_right] at hsum
      omega

/-- Existence of an ancilla count `m` accommodating any target equation count `R` at level
`ℓ ≥ 1`. -/
theorem exists_oracleCapacity_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R : ℕ) :
    ∃ m : ℕ, R ≤ oracleCapacity ℓ m :=
  ⟨R, le_oracleCapacity hℓ⟩

/-- Minimum number of ancilla qubits `m` required at recursion level `ℓ` to encode `R` Boolean
equations (`F_m^{(ℓ)} ≥ R`), defaulting to `0` when `ℓ = 0`. -/
noncomputable def minRequiredAncilla (ℓ R : ℕ) : ℕ := by
  classical exact if h : 1 ≤ ℓ then Nat.find (exists_oracleCapacity_ge h R) else 0

/-- Specification of `minRequiredAncilla`: for `ℓ ≥ 1`, `minRequiredAncilla ℓ R` satisfies
`R ≤ oracleCapacity ℓ m` and is minimal with this property. -/
theorem minRequiredAncilla_spec {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R : ℕ) :
    R ≤ oracleCapacity ℓ (minRequiredAncilla ℓ R) ∧
      ∀ m < minRequiredAncilla ℓ R, oracleCapacity ℓ m < R := by
  classical
  simp only [minRequiredAncilla, hℓ, ↓reduceDIte]
  exact ⟨Nat.find_spec (exists_oracleCapacity_ge hℓ R), fun m hm ↦ by
    by_contra hge
    exact Nat.find_min (exists_oracleCapacity_ge hℓ R) hm (not_lt.mp hge)⟩

/-- Upper minimality bound: any `m` with `R ≤ oracleCapacity ℓ m` satisfies
`minRequiredAncilla ℓ R ≤ m`. -/
theorem minRequiredAncilla_le {ℓ R m : ℕ} (hℓ : 1 ≤ ℓ) (hm : R ≤ oracleCapacity ℓ m) :
    minRequiredAncilla ℓ R ≤ m :=
  not_lt.mp fun hlt ↦ (not_le.mpr ((minRequiredAncilla_spec hℓ R).2 m hlt)) hm

private lemma tendsto_nat_sub_atTop (c : ℕ) :
    Tendsto (fun m : ℕ ↦ m - c) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun _ hm ↦ by omega⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_choose_div_pow_zero {j k : ℕ} (hjk : j < k) :
    Tendsto (fun m : ℕ ↦ (m.choose j : ℝ) / (m : ℝ) ^ k) atTop (nhds 0) := by
  have h1 := (Real.tendsto_choose_div_pow_div_factorial j).mul_const (1 / (j.factorial : ℝ))
  have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ (k - j)) atTop (nhds 0) := by
    have hk : k - j ≠ 0 := by omega
    have hcomp := tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop hk : Tendsto (fun x : ℝ ↦ x ^ (k - j)) atTop atTop).comp
        tendsto_natCast_atTop_atTop)
    refine hcomp.congr fun m ↦ ?_
    simp [one_div]
  have hmul : Tendsto (fun m : ℕ ↦
      ((m.choose j : ℝ) / ((m : ℝ) ^ j / (j.factorial : ℝ)) * (1 / (j.factorial : ℝ))) *
        ((1 : ℝ) / (m : ℝ) ^ (k - j))) atTop (nhds ((1 * (1 / (j.factorial : ℝ))) * 0)) :=
    h1.mul hpow
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpow_eq : (m : ℝ) ^ j * (m : ℝ) ^ (k - j) = (m : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hjk.le]
  rw [← hpow_eq]
  field_simp [hm_ne, hjf_ne]

private lemma tendsto_choose_div_pow_factorial (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (m.choose k : ℝ) / (m : ℝ) ^ k) atTop
      (nhds (1 / (k.factorial : ℝ))) := by
  have h1 := (Real.tendsto_choose_div_pow_div_factorial k).mul_const (1 / (k.factorial : ℝ))
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hm_ne, hkf_ne]

private lemma tendsto_sum_choose_div_pow (ℓ : ℕ) :
    Tendsto (fun m : ℕ ↦
      ((∑ j ∈ Finset.range (ℓ + 1), m.choose j : ℕ) : ℝ) / (m : ℝ) ^ ℓ) atTop
      (nhds (1 / (ℓ.factorial : ℝ))) := by
  have hsum_zero :
      Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range ℓ, (m.choose j : ℝ) / (m : ℝ) ^ ℓ) atTop
        (nhds 0) :=
    tendsto_finset_sum_zero (Finset.range ℓ) _ fun j hj ↦
      tendsto_choose_div_pow_zero (Finset.mem_range.mp hj)
  have htot := hsum_zero.add (tendsto_choose_div_pow_factorial ℓ)
  rw [zero_add] at htot
  refine htot.congr fun m ↦ ?_
  rw [Nat.cast_sum, Finset.sum_range_succ, add_div, Finset.sum_div]

private lemma tendsto_nat_sub_div_pow (c ℓ : ℕ) :
    Tendsto (fun m : ℕ ↦ (((m - c : ℕ) : ℝ) / (m : ℝ)) ^ ℓ) atTop (nhds 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ 1 - (c : ℝ) / (m : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  have hbase : Tendsto (fun m : ℕ ↦ ((m - c : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (c + 1)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self hm_ne]
  simpa [one_pow] using hbase.pow ℓ

/-- Asymptotic equivalence `N_m^{(ℓ)} / \binom{m - 2}{ℓ} → 1` as `m → ∞` for fixed `ℓ ≥ 1`. -/
theorem uCapacity_tendsto_choose {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun m : ℕ ↦ (uCapacity ℓ m : ℝ) / ((m - 2).choose ℓ : ℝ)) atTop (nhds 1) := by
  have hnum : Tendsto (fun m : ℕ ↦
      (uCapacity ℓ m : ℝ) / (((m - 2 : ℕ) : ℝ) ^ ℓ / (ℓ.factorial : ℝ))) atTop (nhds 1) := by
    have hcomp := ((tendsto_sum_choose_div_pow ℓ).comp (tendsto_nat_sub_atTop 2)).mul_const
      (ℓ.factorial : ℝ)
    have hℓf_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    rw [one_div_mul_cancel hℓf_ne] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (ℓ + 4)] with m hm
    rw [thm_Ucapacity hℓ (by omega)]
    have hm1 : m ≠ 1 := by omega
    have hge : ¬ (ℓ ≥ m - 1) := by omega
    simp only [hm1, ↓reduceIte, hge, Function.comp_apply]
    field_simp [hℓf_ne]
  have hden := (Real.tendsto_choose_div_pow_div_factorial ℓ).comp (tendsto_nat_sub_atTop 2)
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (ℓ + 4)] with m hm
  have hm2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
    have : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hm2_pow : ((m - 2 : ℕ) : ℝ) ^ ℓ ≠ 0 :=
    pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by omega))
  have hch_ne : ((m - 2).choose ℓ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp [hm2.ne', hm2_pow, hch_ne]

/-- Asymptotic equivalence `F_m^{(ℓ)} / \binom{m - 1}{ℓ} → 1` as `m → ∞` for fixed `ℓ ≥ 1`. -/
theorem oracleCapacity_tendsto_choose {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun m : ℕ ↦ (oracleCapacity ℓ m : ℝ) / ((m - 1).choose ℓ : ℝ)) atTop (nhds 1) := by
  have hu := (uCapacity_tendsto_choose hℓ).comp (tendsto_add_atTop_nat 1)
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [Function.comp_apply, oracleCapacity_eq_uCapacity_succ hℓ hm,
    show m + 1 - 2 = m - 1 by omega]

/-- Asymptotic scaling `F_m^{(ℓ)} / (m^ℓ / ℓ!) → 1` as `m → ∞` for fixed `ℓ ≥ 1`. -/
theorem oracleCapacity_tendsto_pow_div_factorial {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun m : ℕ ↦ (oracleCapacity ℓ m : ℝ) / ((m : ℝ) ^ ℓ / (ℓ.factorial : ℝ))) atTop
      (nhds 1) := by
  have h1 := oracleCapacity_tendsto_choose hℓ
  have h2 := (Real.tendsto_choose_div_pow_div_factorial ℓ).comp (tendsto_nat_sub_atTop 1)
  have h3 := tendsto_nat_sub_div_pow 1 ℓ
  have hprod := (h1.mul h2).mul h3
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (ℓ + 2)] with m hm
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_ne : ((m - 1).choose ℓ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hℓf_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  simp only [Function.comp_apply]
  rw [div_pow]
  field_simp [hm1_pos.ne', hm_pos.ne', hch_ne, hℓf_ne]

/-- Explicit `O(R^{1/ℓ})` upper bound on `minRequiredAncilla ℓ R` for all `ℓ ≥ 1` and `R ≥ 1`. -/
theorem minRequiredAncilla_le_explicit {ℓ R : ℕ} (hℓ : 1 ≤ ℓ) (hR : 1 ≤ R) :
    (minRequiredAncilla ℓ R : ℝ) ≤ (3 * (ℓ : ℝ) + 2) * (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
  set c : ℕ := ⌈(R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))⌉₊
  set m₀ : ℕ := ℓ * c + ℓ + 2
  have hc_ge : (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤ (c : ℝ) := Nat.le_ceil _
  have hc_lt : (c : ℝ) < (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg R) _)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hdiv_ge : (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤ ((m₀ - 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
    have hm_sub : ((m₀ - 1 : ℕ) : ℝ) = (ℓ : ℝ) * (c : ℝ) + (ℓ : ℝ) + 1 := by
      have : m₀ - 1 = ℓ * c + ℓ + 1 := rfl
      rw [this]; push_cast; ring
    rw [hm_sub, le_div_iff₀ hℓ_pos]
    nlinarith [hc_ge]
  have hpow_ge : (R : ℝ) ≤ (((m₀ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) ^ ℓ := by
    have hrpow_nn : 0 ≤ (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg R) _
    have hpow := pow_le_pow_left₀ hrpow_nn hdiv_ge ℓ
    have hrpow_id : ((R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (R : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R),
        one_div_mul_cancel hℓ_pos.ne', Real.rpow_one]
    rw [hrpow_id] at hpow
    exact hpow
  have hcap_ge : R ≤ oracleCapacity ℓ m₀ := by
    have hm₀_pos : 1 ≤ m₀ := by dsimp [m₀]; omega
    have hlt_m : ¬ (ℓ ≥ m₀ - 1) := by dsimp [m₀]; omega
    rw [cor_oraclecapacity hℓ hm₀_pos, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt_m)]
    have hmem : ℓ ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
    have hch_le : (m₀ - 1).choose ℓ ≤ ∑ j ∈ Finset.range (ℓ + 1), (m₀ - 1).choose j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hchoose_real : (R : ℝ) ≤ ((m₀ - 1).choose ℓ : ℝ) :=
      hpow_ge.trans (Real.div_pow_le_choose hℓ (by dsimp [m₀]; omega))
    have hnat_choose : R ≤ (m₀ - 1).choose ℓ := by exact_mod_cast hchoose_real
    exact hnat_choose.trans hch_le
  have hmin_le : (minRequiredAncilla ℓ R : ℝ) ≤ (m₀ : ℝ) := by
    exact_mod_cast minRequiredAncilla_le hℓ hcap_ge
  have hm₀_cast : (m₀ : ℝ) = (ℓ : ℝ) * (c : ℝ) + (ℓ : ℝ) + 2 := by
    dsimp [m₀]; push_cast; ring
  have hrpow_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    exact Real.one_le_rpow hR1 (by positivity)
  have hm₀_bound : (m₀ : ℝ) ≤ (3 * (ℓ : ℝ) + 2) * (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
    rw [hm₀_cast]
    nlinarith [hc_lt, hrpow_ge1, hℓ_pos]
  exact hmin_le.trans hm₀_bound

/-- Asymptotic `O(R^{1/ℓ})` scaling of the required ancilla count `minRequiredAncilla ℓ R` as
`R → ∞` for any fixed recursion level `ℓ ≥ 1`. -/
theorem minRequiredAncilla_isBigO {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun R : ℕ ↦ (minRequiredAncilla ℓ R : ℝ)) =O[atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3 * (ℓ : ℝ) + 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R) _)]
  exact minRequiredAncilla_le_explicit hℓ hR

/-- Asymptotic gate-count-to-capacity ratio `G_m^{(ℓ)} / F_m^{(ℓ)} → 2^ℓ` as `m → ∞` for any
fixed recursion level `ℓ ≥ 1`. -/
theorem oracleFuncGateCount_div_oracleCapacity_tendsto {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun m : ℕ ↦ (oracleFuncGateCount ℓ m : ℝ) / (oracleCapacity ℓ m : ℝ)) atTop
      (nhds ((2 : ℝ) ^ ℓ)) := by
  have hsum1 :
      Tendsto (fun m : ℕ ↦
        ∑ j ∈ Finset.Icc 1 ℓ,
          (((m - 1).choose (j - 1) : ℝ) * (2 : ℝ) ^ (j - 1)) / ((m - 1 : ℕ) : ℝ) ^ ℓ)
        atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.Icc 1 ℓ) _ fun j hj ↦ by
      have hj_le : j ≤ ℓ := (Finset.mem_Icc.mp hj).2
      have hterm := ((tendsto_choose_div_pow_zero (by omega : j - 1 < ℓ)).comp
        (tendsto_nat_sub_atTop 1)).mul_const ((2 : ℝ) ^ (j - 1))
      rw [zero_mul] at hterm
      refine hterm.congr fun m ↦ ?_
      simp only [Function.comp_apply]
      ring
  have hsum2_pref :
      Tendsto (fun m : ℕ ↦
        ∑ j ∈ Finset.range ℓ,
          (((m - 1).choose j : ℝ) * (2 : ℝ) ^ j) / ((m - 1 : ℕ) : ℝ) ^ ℓ)
        atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.range ℓ) _ fun j hj ↦ by
      have hterm := ((tendsto_choose_div_pow_zero (Finset.mem_range.mp hj)).comp
        (tendsto_nat_sub_atTop 1)).mul_const ((2 : ℝ) ^ j)
      rw [zero_mul] at hterm
      refine hterm.congr fun m ↦ ?_
      simp only [Function.comp_apply]
      ring
  have htop_term :
      Tendsto (fun m : ℕ ↦
        (((m - 1).choose ℓ : ℝ) * (2 : ℝ) ^ ℓ) / ((m - 1 : ℕ) : ℝ) ^ ℓ)
        atTop (nhds ((1 / (ℓ.factorial : ℝ)) * (2 : ℝ) ^ ℓ)) := by
    have hterm := ((tendsto_choose_div_pow_factorial ℓ).comp (tendsto_nat_sub_atTop 1)).mul_const
      ((2 : ℝ) ^ ℓ)
    refine hterm.congr fun m ↦ ?_
    simp only [Function.comp_apply]
    ring
  have hnum :
      Tendsto (fun m : ℕ ↦ (oracleFuncGateCount ℓ m : ℝ) / ((m - 1 : ℕ) : ℝ) ^ ℓ)
        atTop (nhds ((1 / (ℓ.factorial : ℝ)) * (2 : ℝ) ^ ℓ)) := by
    have htot := hsum1.add (hsum2_pref.add htop_term)
    rw [zero_add, zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop (ℓ + 2)] with m hm
    rw [cor_oracledepth_repaired hℓ (by omega),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega : ¬ (ℓ ≥ m)))]
    push_cast
    rw [add_div, Finset.sum_div, Finset.sum_div, Finset.sum_range_succ]
  have hden :
      Tendsto (fun m : ℕ ↦ (oracleCapacity ℓ m : ℝ) / ((m - 1 : ℕ) : ℝ) ^ ℓ)
        atTop (nhds (1 / (ℓ.factorial : ℝ))) := by
    have h0 := (tendsto_sum_choose_div_pow ℓ).comp (tendsto_nat_sub_atTop 1)
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (ℓ + 2)] with m hm
    simp only [Function.comp_apply]
    rw [cor_oraclecapacity hℓ (by omega),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega : ¬ (ℓ ≥ m - 1)))]
  have hℓf_ne : (1 / (ℓ.factorial : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))
  have hdiv := hnum.div hden hℓf_ne
  rw [mul_div_cancel_left₀ _ hℓf_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_ne : ((m - 1 : ℕ) : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by omega))
  simp only [Pi.div_apply]
  field_simp [hm_ne]

end Papers.arxiv_2310_05013
