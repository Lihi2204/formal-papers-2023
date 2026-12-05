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

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_04727.QuantumAlgorithm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Error Bounds, Classical Sampling, and Quantum Amplitude Estimation

Formalization of the error analysis and Step 3 readout procedures from Section VI
(`\label{sec:algorithm}`, lines 690–750) and Section I (`lines 125–128`) of Iain Burge, Michel
Barbeau, and Joaquin Garcia-Alfaro, *Quantum Algorithms for Shapley Value Calculation*
(`arXiv:2301.04727v1`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `multilinearMarginal`, `quantumShapleyEstimator_eq_sum_multilinearMarginal`,
  `shapleyValue_eq_integral_multilinearMarginal`, `abs_multilinearMarginal_sub_le`,
  `abs_quantumShapleyEstimator_sub_shapleyValue_le`,
  `abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog_param`,
  `abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog`: multilinear Bernoulli extension,
  hybrid telescoping Lipschitz bound, and $O(n W_{\max} \pi / 2^{\ell + 1})$ discretization error.
- `bernoulliMeasure`, `sampleMeanEstimator`, `chebyshev_sampleMeanEstimator`,
  `chebyshev_sampleMeanEstimator_sampleComplexity`, `chebyshev_sampleMeanEstimator_total_error_le`:
  Step 3(i) classical Monte Carlo sampling and Chebyshev $O(\varepsilon^{-2})$ sample complexity.
- `psi3GroverOp`, `psi3QpeSlice`, `qae_psi3State_prob_ge`, `qae_psi3State_prob_ge_three_fourths`,
  `qae_psi3State_query_complexity`, `qae_psi3State_total_error_le`,
  `qae_psi3State_total_error_of_param`: Step 3(ii) BHMT Quantum Amplitude Estimation on
  `psi3State` achieving total error $\le W_{\max}(\pi/(2a) + \varepsilon)$ in
  $O(\varepsilon^{-1})$ Grover queries.

## Source correspondence & errata

`main.tex`, Section I (`lines 125–128`) and Section VI
(`\label{sec:algorithm}`, lines 690–750).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2301_04727

open scoped InnerProductSpace MeasureTheory ProbabilityTheory ENNReal
open GameTheory MeasureTheory ProbabilityTheory
open QuantumInformation (isNormalizedState_iff)
open QuantumQuery (phaseFlip phaseFlip_apply reflectUnitVec qftPhase
  grover_qpe_slice_norm_sq bhmt_qpe_prob_ge)

/-! ### Multilinear Bernoulli extension, polynomial error bound, and qubit/gate complexity -/

/-- Multilinear extension $M_i(x) = \sum_h x^{c(h)}(1 - x)^{n - c(h)} W(S_h)$. -/
noncomputable def multilinearMarginal {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  ∑ h : Fin (2 ^ n), x ^ bitCount n h * (1 - x) ^ (n - bitCount n h) *
    marginalContribution G i (coalitionOfIndex i h)
lemma multilinearMarginal_def {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (x : ℝ) : multilinearMarginal G i x = ∑ h : Fin (2 ^ n), x ^ bitCount n h *
      (1 - x) ^ (n - bitCount n h) * marginalContribution G i (coalitionOfIndex i h) := by rfl
lemma continuous_multilinearMarginal {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) : Continuous (multilinearMarginal G i) := by
  rw [show multilinearMarginal G i = fun x ↦ ∑ h : Fin (2 ^ n), x ^ bitCount n h *
      (1 - x) ^ (n - bitCount n h) * marginalContribution G i (coalitionOfIndex i h) from
    funext (multilinearMarginal_def G i)]; fun_prop
lemma intervalIntegrable_multilinearMarginal {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (a b : ℝ) : IntervalIntegrable (multilinearMarginal G i) volume a b :=
  (continuous_multilinearMarginal G i).intervalIntegrable a b
theorem quantumShapleyEstimator_eq_sum_multilinearMarginal {n : ℕ}
    {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    quantumShapleyEstimator G i Wmax ℓ =
      ∑ k ∈ Finset.range (2 ^ ℓ), trigWidth ℓ k * multilinearMarginal G i (trigSample ℓ k) := by
  rw [quantumShapleyEstimator_eq_hammingSum hG i hW ℓ, show (∑ m ∈ Finset.range (n + 1),
      ∑ h ∈ hammingShell n m, betaRiemannApprox ℓ n m *
        marginalContribution G i (coalitionOfIndex i h)) = ∑ h : Fin (2 ^ n),
      betaRiemannApprox ℓ n (bitCount n h) * marginalContribution G i (coalitionOfIndex i h) from
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun h hh ↦ by
      rw [← (mem_hammingShell h).mp hh]).trans (sum_hammingShell _)]
  simp_rw [betaRiemannApprox_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [multilinearMarginal_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [betaIntegrand_def]; ring
theorem shapleyValue_eq_integral_multilinearMarginal {n : ℕ}
    (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) :
    shapleyValue G i = ∫ x in (0 : ℝ)..1, multilinearMarginal G i x := by
  have hcard : (Finset.univ.erase i).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have hphi : shapleyValue G i = ∑ h : Fin (2 ^ n),
      betaIntegral n (bitCount n h) * marginalContribution G i (coalitionOfIndex i h) := by
    rw [shapleyValue_eq_sum_marginalContribution, ← sum_coalitionOfIndex i]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [hcard, card_coalitionOfIndex, betaIntegral_eq_shapleyWeight (bitCount_le n h)]
  rw [hphi]; simp_rw [fun h ↦ show betaIntegral n (bitCount n h) *
      marginalContribution G i (coalitionOfIndex i h) = ∫ x in (0 : ℝ)..1,
        betaIntegrand n (bitCount n h) x * marginalContribution G i (coalitionOfIndex i h) by
      rw [betaIntegral_def, ← intervalIntegral.integral_mul_const]]
  rw [← intervalIntegral.integral_finsetSum fun h _ ↦
    (intervalIntegrable_betaIntegrand n (bitCount n h) 0 1).mul_const _]
  congr 1; funext x; simp_rw [betaIntegrand_def]; exact (multilinearMarginal_def G i x).symm

private noncomputable def boolFunEquivBitIndex (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Equiv.trans ⟨fun f ↦ Finset.univ.filter (fun j ↦ f j = true), fun S j ↦ decide (j ∈ S),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ by ext; simp⟩ (bitSupportEquiv n).symm
private lemma prod_ite_bool {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Bool) (a b : ℝ) :
    (∏ j ∈ s, if f j then a else b) =
      a ^ (s.filter fun j ↦ f j = true).card * b ^ (s.filter fun j ↦ f j = false).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.filter_insert, Finset.filter_insert]
    cases hfj : f j <;>
      simp [Finset.card_insert_of_notMem fun h ↦ hj (Finset.mem_filter.mp h).1, pow_succ'] <;>
      ring
private lemma multilinearMarginal_eq_sum_bool {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (x : ℝ) :
    multilinearMarginal G i x = ∑ f : Fin n → Bool, (∏ j : Fin n, if f j then x else 1 - x) *
      marginalContribution G i (coalitionOfIndex i (boolFunEquivBitIndex n f)) := by
  rw [multilinearMarginal_def]; symm
  refine Fintype.sum_equiv (boolFunEquivBitIndex n) _ _ fun f ↦ ?_
  have hsup : bitSupport n (boolFunEquivBitIndex n f) =
      Finset.univ.filter fun j : Fin n ↦ f j = true := by
    rw [boolFunEquivBitIndex, Equiv.trans_apply, ← bitSupportEquiv_apply,
      (bitSupportEquiv n).apply_symm_apply]; rfl
  have hpart : (Finset.univ.filter fun j : Fin n ↦ f j = true).card +
      (Finset.univ.filter fun j : Fin n ↦ f j = false).card = n := by
    simpa [Bool.not_eq_true, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j ↦ f j = true)
  have hfalse : (Finset.univ.filter fun j : Fin n ↦ f j = false).card =
      n - bitCount n (boolFunEquivBitIndex n f) := by rw [bitCount_def, hsup]; omega
  rw [prod_ite_bool, hfalse, ← hsup, ← bitCount_def]
private noncomputable def hybridMarginal {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (x y : ℝ) (r : ℕ) : ℝ :=
  ∑ f : Fin n → Bool, (∏ j : Fin n, if j.val < r then (if f j then y else 1 - y)
      else (if f j then x else 1 - x)) *
    marginalContribution G i (coalitionOfIndex i (boolFunEquivBitIndex n f))
private def splitBoolFunAt {n : ℕ} (r₀ : Fin n) :
    (Fin n → Bool) ≃ (({j : Fin n // j ≠ r₀} → Bool) × Bool) where
  toFun f := (fun j ↦ f j.1, f r₀)
  invFun p j := if hj : j = r₀ then p.2 else p.1 ⟨j, hj⟩
  left_inv f := funext fun j ↦ by by_cases hj : j = r₀ <;> simp [hj]
  right_inv p := Prod.ext (funext fun j ↦ by simp [j.2]) (by simp)

/-- **Bernoulli hybrid telescoping Lipschitz bound**: `multilinearMarginal G i` is
$(n \cdot W_{\max})$-Lipschitz on $[0, 1]$. -/
theorem abs_multilinearMarginal_sub_le {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |multilinearMarginal G i y - multilinearMarginal G i x| ≤ (n : ℝ) * Wmax * |y - x| := by
  have h0 : hybridMarginal G i x y 0 = multilinearMarginal G i x := by
    rw [hybridMarginal, multilinearMarginal_eq_sum_bool]; simp
  have hn : hybridMarginal G i x y n = multilinearMarginal G i y := by
    rw [hybridMarginal, multilinearMarginal_eq_sum_bool]
    exact Finset.sum_congr rfl fun f _ ↦ congrArg (· * _)
      (Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt])
  rw [← hn, ← h0, ← Finset.sum_range_sub (hybridMarginal G i x y) n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ Wmax * |y - x|) fun r hr_mem ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
  let r₀ : Fin n := ⟨r, Finset.mem_range.mp hr_mem⟩
  let wFun : {j : Fin n // j ≠ r₀} → Bool → ℝ := fun j b ↦
    if j.1.val < r then (if b then y else 1 - y) else (if b then x else 1 - x)
  let S (g : {j : Fin n // j ≠ r₀} → Bool) (b : Bool) : Finset (Fin (n + 1)) :=
    coalitionOfIndex i (boolFunEquivBitIndex n ((splitBoolFunAt r₀).symm (g, b)))
  have hw_sum (j) : (∑ b : Bool, wFun j b) = 1 := by
    rw [Fintype.sum_bool]; by_cases hj : j.1.val < r <;> simp [wFun, hj]
  have hterm_eq (s : ℕ) (hs : s = r ∨ s = r + 1) :
      hybridMarginal G i x y s = ∑ p : ({j : Fin n // j ≠ r₀} → Bool) × Bool,
        (∏ j : {j : Fin n // j ≠ r₀}, wFun j (p.1 j)) *
          (if p.2 then (if s = r + 1 then y else x) else (if s = r + 1 then 1 - y else 1 - x)) *
          marginalContribution G i (S p.1 p.2) := by
    rw [hybridMarginal]; refine Fintype.sum_equiv (splitBoolFunAt r₀) _ _ fun f ↦ ?_
    rw [show coalitionOfIndex i (boolFunEquivBitIndex n f) = S (splitBoolFunAt r₀ f).1
        (splitBoolFunAt r₀ f).2 by dsimp only [S]; rw [(splitBoolFunAt r₀).symm_apply_apply f]]
    congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hsub_prod : (∏ j ∈ Finset.univ.erase r₀, if j.val < s then
          (if f j then y else 1 - y) else (if f j then x else 1 - x)) =
        ∏ j : {j : Fin n // j ≠ r₀}, wFun j (f j.1) := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase r₀)]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ fun j ↦ ?_
      have hne : j.1.val ≠ r := fun hv ↦ (Finset.mem_erase.mp j.2).1 (Fin.ext hv)
      have hlt : j.1.val < s ↔ j.1.val < r := by rcases hs with rfl | rfl <;> [rfl; omega]
      simp [wFun, hlt]
    rw [hsub_prod, mul_comm]; congr 1; rcases hs with rfl | rfl <;> simp [r₀, splitBoolFunAt]
  have hdiff : hybridMarginal G i x y (r + 1) - hybridMarginal G i x y r =
      ∑ g : {j : Fin n // j ≠ r₀} → Bool, (∏ j, wFun j (g j)) * (y - x) *
        (marginalContribution G i (S g true) - marginalContribution G i (S g false)) := by
    rw [hterm_eq (r + 1) (Or.inr rfl), hterm_eq r (Or.inl rfl), ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, show r ≠ r + 1 by omega]; ring
  rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun g ↦ (∏ j, wFun j (g j)) * (Wmax * |y - x|))
    fun g _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, ← Fintype.prod_sum]; simp_rw [hw_sum]; simp)
  have hp_nn : 0 ≤ ∏ j, wFun j (g j) := Finset.prod_nonneg fun j _ ↦ by
    dsimp only [wFun]; split_ifs <;> linarith
  have hmc (b : Bool) : 0 ≤ marginalContribution G i (S g b) ∧
      marginalContribution G i (S g b) ≤ Wmax :=
    ⟨isMonotonic_marginalContribution_nonneg hG i (S g b), (le_abs_self _).trans
      (hW.abs_marginalContribution_le (coalitionOfIndex_mem_powerset_erase i _))⟩
  rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, show (∏ j, wFun j (g j)) * (Wmax * |y - x|) =
    (∏ j, wFun j (g j)) * |y - x| * Wmax by ring]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hmc true, hmc false], by linarith [hmc true, hmc false]⟩)
    (mul_nonneg hp_nn (abs_nonneg _))

/-- **Polynomial approximation error bound**:
$|\tilde{\Phi}_i(\ell) - \Phi_i(G)| \le W_{\max} \cdot \frac{n \pi}{2^{\ell + 1}}$. -/
theorem abs_quantumShapleyEstimator_sub_shapleyValue_le {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    |quantumShapleyEstimator G i Wmax ℓ - shapleyValue G i| ≤
      Wmax * ((n : ℝ) * Real.pi / (2 : ℝ) ^ (ℓ + 1)) := by
  have hadj : (∑ k ∈ Finset.range (2 ^ ℓ),
      ∫ x in trigPartition ℓ k..trigPartition ℓ (k + 1), multilinearMarginal G i x) =
      shapleyValue G i := by
    simpa [trigPartition_zero, trigPartition_two_pow,
      ← shapleyValue_eq_integral_multilinearMarginal G i] using
      intervalIntegral.sum_integral_adjacent_intervals (a := trigPartition ℓ) (n := 2 ^ ℓ)
        fun k _ ↦ intervalIntegrable_multilinearMarginal G i
          (trigPartition ℓ k) (trigPartition ℓ (k + 1))
  rw [quantumShapleyEstimator_eq_sum_multilinearMarginal hG i hW ℓ, ← hadj,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun k ↦ trigWidth ℓ k * (Wmax * ((n : ℝ) * Real.pi / (2 : ℝ) ^ (ℓ + 1))))
    fun k hk_mem ↦ ?_).trans (by rw [← Finset.sum_mul, sum_trigWidth, one_mul]))
  have hk : k < 2 ^ ℓ := Finset.mem_range.mp hk_mem; have hle := trigPartition_le_succ hk
  have hconst : trigWidth ℓ k * multilinearMarginal G i (trigSample ℓ k) =
      ∫ _ in trigPartition ℓ k..trigPartition ℓ (k + 1),
        multilinearMarginal G i (trigSample ℓ k) := by simp [trigWidth_def, smul_eq_mul]
  rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_multilinearMarginal G i (trigPartition ℓ k) (trigPartition ℓ (k + 1)))]
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
    ((intervalIntegral.integral_mono_on hle
      (((continuous_const.sub (continuous_multilinearMarginal G i)).abs).intervalIntegrable _ _)
      intervalIntegrable_const fun x hx ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, trigWidth_def]))
  have hts := trigSample_mem_Icc hk
  have hdiff_le : |trigSample ℓ k - x| ≤ trigWidth ℓ k := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hts.1, hts.2, hx.1, hx.2, trigWidth_def ℓ k]
  exact (abs_multilinearMarginal_sub_le hG i hW ((trigPartition_nonneg ℓ k).trans hx.1)
    (hx.2.trans (trigPartition_le_one ℓ (k + 1))) (trigSample_nonneg ℓ k)
    (trigSample_le_one ℓ k)).trans ((mul_le_mul_of_nonneg_left (hdiff_le.trans (trigWidth_le ℓ k))
      (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hW.pos))).trans_eq (by ring))

/-- Section I/VI parameter form (`main.tex:125–128, 542, 722, 741`): choosing
$\ell = \lceil \log_2 \lceil a n \rceil \rceil$ ($a > 0$) uses $\ell + n + 1$ total qubits and
$n(\ell + 1)$ controlled-rotation gates, and gives discretization error
$|\tilde{\Phi}_i(\ell) - \Phi_i(G)| \le W_{\max} \pi / (2 a)$. -/
theorem abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog_param {n : ℕ}
    {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax a : ℝ} (hW : IsValidWMax G i Wmax) (ha : 0 < a) :
    let ℓ : ℕ := Nat.clog 2 ⌈a * (n : ℝ)⌉₊
    |quantumShapleyEstimator G i Wmax ℓ - shapleyValue G i| ≤ Wmax * Real.pi / (2 * a) ∧
      totalQubitCount ℓ n = ℓ + n + 1 ∧ rotCircuitGateCount ℓ n = n * (ℓ + 1) := by
  intro ℓ
  refine ⟨?_, totalQubitCount_def ℓ n, rotCircuitGateCount_eq ℓ n⟩
  refine (abs_quantumShapleyEstimator_sub_shapleyValue_le hG i hW ℓ).trans ?_
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero]
    exact div_nonneg (mul_nonneg (le_of_lt hW.pos) Real.pi_pos.le) (by positivity)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : a * (n : ℝ) ≤ (2 : ℝ) ^ ℓ :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    have h2pow : 2 * a * (n : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; linarith
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow)
      (le_of_lt hW.pos)).trans_eq (by field_simp [ne_of_gt hn_pos, ne_of_gt ha])

/-- **Logarithmic qubit and $O(n \log(n W_{\max} / \varepsilon))$ gate sufficiency**:
$\ell = \lceil \log_2 \lceil \pi n W_{\max} / (2 \varepsilon) \rceil \rceil$ gives error $\le
\varepsilon$ with $\ell + n + 1$ qubits and $n(\ell + 1)$ controlled-rotation gates. -/
theorem abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog {n : ℕ}
    {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G) (i : Fin (n + 1))
    {Wmax ε : ℝ} (hW : IsValidWMax G i Wmax) (hε : 0 < ε) :
    let ℓ : ℕ := Nat.clog 2 ⌈Real.pi * (n : ℝ) * Wmax / (2 * ε)⌉₊
    |quantumShapleyEstimator G i Wmax ℓ - shapleyValue G i| ≤ ε ∧
      totalQubitCount ℓ n = ℓ + n + 1 ∧ rotCircuitGateCount ℓ n = n * (ℓ + 1) := by
  intro ℓ; refine ⟨?_, totalQubitCount_def ℓ n, rotCircuitGateCount_eq ℓ n⟩
  refine (abs_quantumShapleyEstimator_sub_shapleyValue_le hG i hW ℓ).trans ?_
  have hpow : Real.pi * (n : ℝ) * Wmax / (2 * ε) ≤ (2 : ℝ) ^ ℓ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
  rw [show Wmax * ((n : ℝ) * Real.pi / (2 : ℝ) ^ (ℓ + 1)) =
      Real.pi * (n : ℝ) * Wmax / (2 : ℝ) ^ (ℓ + 1) by ring, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ 2 * ε by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hmul; exact hmul.trans_eq (by rw [pow_succ]; ring)

/-! ### Step 3(i): Classical Monte Carlo sampling and Chebyshev concentration -/

/-- Bernoulli distribution on `Fin 2` with $|1\rangle$-outcome probability $p \in [0, 1]$. -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
lemma bernoulliMeasure_def (p : ℝ) : bernoulliMeasure p =
    ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := by rfl
private lemma bernoulliMeasure_isProbability {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) := ⟨by
  rw [bernoulliMeasure_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩
private lemma integral_bit_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ b : Fin 2, (b.val : ℝ) ∂(bernoulliMeasure p) = p := by
  have := bernoulliMeasure_isProbability hp0 hp1
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [measureReal_def, bernoulliMeasure_def, ENNReal.toReal_ofReal, sub_nonneg.mpr hp1, hp0]
private lemma variance_bit_bernoulliMeasure_le_quarter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[fun b : Fin 2 ↦ (b.val : ℝ); bernoulliMeasure p] ≤ 1 / 4 := by
  have := bernoulliMeasure_isProbability hp0 hp1
  have hv := variance_le_sub_mul_sub (Filter.Eventually.of_forall fun b : Fin 2 ↦ by
    fin_cases b <;> simp : ∀ᵐ b ∂(bernoulliMeasure p), (b.val : ℝ) ∈ Set.Icc 0 1)
    (Measurable.of_discrete).aemeasurable
  rw [integral_bit_bernoulliMeasure hp0 hp1] at hv; nlinarith [sq_nonneg (p - 1 / 2)]

/-- Classical sample-mean estimator $W_{\max} \cdot \frac{1}{N} \sum_{j=1}^N X_j$. -/
noncomputable def sampleMeanEstimator (Wmax : ℝ) (N : ℕ) (ω : Fin N → Fin 2) : ℝ :=
  Wmax * ((∑ j : Fin N, ((ω j).val : ℝ)) / N)
lemma sampleMeanEstimator_def (Wmax : ℝ) (N : ℕ) (ω : Fin N → Fin 2) :
    sampleMeanEstimator Wmax N ω = Wmax * ((∑ j : Fin N, ((ω j).val : ℝ)) / N) := by rfl
private lemma integral_sampleMeanEstimator {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    let μ := Measure.pi (fun _ : Fin N ↦
      bernoulliMeasure (utilityMeasurementExpectation G i Wmax ℓ))
    ∫ ω : Fin N → Fin 2, sampleMeanEstimator Wmax N ω ∂μ =
      quantumShapleyEstimator G i Wmax ℓ := by
  intro μ; have hp0 := utilityMeasurementExpectation_nonneg G i Wmax ℓ
  have hp1 := utilityMeasurementExpectation_le_one hG i hW ℓ
  have := bernoulliMeasure_isProbability hp0 hp1
  have hpi_j (j : Fin N) :
      ∫ ω : Fin N → Fin 2, ((ω j).val : ℝ) ∂μ = utilityMeasurementExpectation G i Wmax ℓ := by
    rw [← (integral_map (f := fun b : Fin 2 ↦ (b.val : ℝ)) (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable), (measurePreserving_eval _ j).map_eq,
      integral_bit_bernoulliMeasure hp0 hp1]
  simp_rw [sampleMeanEstimator_def, div_eq_mul_inv, mul_comm _ (N : ℝ)⁻¹, ← mul_assoc,
    integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), hpi_j,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [quantumShapleyEstimator_def]; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]

/-- **Step 3(i) Chebyshev concentration bound**:
$\mathbb{P}(|\hat{\Phi}_{i,N}(\ell) - \tilde{\Phi}_i(\ell)| \ge \varepsilon) \le
W_{\max}^2 / (4 N \varepsilon^2)$. -/
theorem chebyshev_sampleMeanEstimator {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    let μ := Measure.pi (fun _ : Fin N ↦
      bernoulliMeasure (utilityMeasurementExpectation G i Wmax ℓ))
    μ {ω : Fin N → Fin 2 |
        ε ≤ |sampleMeanEstimator Wmax N ω - quantumShapleyEstimator G i Wmax ℓ|} ≤
      ENNReal.ofReal (Wmax ^ 2 / (4 * (N : ℝ) * ε ^ 2)) := by
  intro μ; have hp0 := utilityMeasurementExpectation_nonneg G i Wmax ℓ
  have hp1 := utilityMeasurementExpectation_le_one hG i hW ℓ
  have := bernoulliMeasure_isProbability hp0 hp1
  let X : (Fin N → Fin 2) → ℝ := sampleMeanEstimator Wmax N
  have hbit : MemLp (fun b : Fin 2 ↦ (b.val : ℝ)) 2
      (bernoulliMeasure (utilityMeasurementExpectation G i Wmax ℓ)) := MemLp.of_discrete
  have hvar_eq : Var[X; μ] = (Wmax / N) ^ 2 *
      Var[∑ j : Fin N, fun ω : Fin N → Fin 2 ↦ ((ω j).val : ℝ); μ] := by
    rw [show X = fun ω ↦ (Wmax / N) *
        (∑ j : Fin N, fun ω' : Fin N → Fin 2 ↦ ((ω' j).val : ℝ)) ω from funext fun ω ↦ by
      simp only [X, sampleMeanEstimator_def, Finset.sum_apply]; ring, variance_const_mul]
  have hvar_le : Var[X; μ] ≤ Wmax ^ 2 / (4 * (N : ℝ)) := by
    rw [hvar_eq, variance_sum_pi (fun _ ↦ hbit)]
    have hsum_var : (∑ _ : Fin N, Var[fun b : Fin 2 ↦ (b.val : ℝ);
        bernoulliMeasure (utilityMeasurementExpectation G i Wmax ℓ)]) ≤ (N : ℝ) / 4 :=
      (Finset.sum_le_sum fun _ _ ↦ variance_bit_bernoulliMeasure_le_quarter hp0 hp1).trans_eq
        (by simp [div_eq_mul_inv])
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)).trans_eq (by field_simp)
  have hcheb := meas_ge_le_variance_div_sq (MemLp.of_discrete : MemLp X 2 μ) hε
  rw [integral_sampleMeanEstimator hG i hW ℓ hN] at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right hvar_le (sq_nonneg ε)).trans_eq (by ring)))

/-- Classical $O(\varepsilon^{-2})$ sample complexity: $N \ge W_{\max}^2 / (4 \delta \varepsilon^2)$
shots suffice for error $\le \varepsilon$ with failure probability $\le \delta$. -/
theorem chebyshev_sampleMeanEstimator_sampleComplexity {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (ℓ : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let N : ℕ := max 1 ⌈Wmax ^ 2 / (4 * δ * ε ^ 2)⌉₊
    let μ := Measure.pi (fun _ : Fin N ↦
      bernoulliMeasure (utilityMeasurementExpectation G i Wmax ℓ))
    μ {ω : Fin N → Fin 2 |
        ε ≤ |sampleMeanEstimator Wmax N ω - quantumShapleyEstimator G i Wmax ℓ|} ≤
      ENNReal.ofReal δ := by
  intro N μ; have hN : 1 ≤ N := le_max_left 1 _
  refine (chebyshev_sampleMeanEstimator hG i hW ℓ hN hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hN_ge : Wmax ^ 2 / (4 * δ * ε ^ 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hmul := mul_le_mul_of_nonneg_right hN_ge (show (0 : ℝ) ≤ 4 * δ * ε ^ 2 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hmul
  exact (div_le_iff₀ (by positivity)).mpr (hmul.trans_eq (by ring))

/-- Step 3(i) end-to-end Monte Carlo error (`main.tex:128, 744–748`): with
$\ell = \lceil \log_2 \lceil a n \rceil \rceil$ and
$N = \max(1, \lceil 1 / (4 \delta \varepsilon^2) \rceil) = O(\varepsilon^{-2})$ shots, the failure
probability that $|\hat{\Phi}_{i,N}(\ell) - \Phi_i(G)| > W_{\max}(\pi/(2a) + \varepsilon) =
O(W_{\max}(a^{-1} + \varepsilon))$ is at most $\delta$. -/
theorem chebyshev_sampleMeanEstimator_total_error_le {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax a ε δ : ℝ} (hW : IsValidWMax G i Wmax)
    (ha : 0 < a) (hε : 0 < ε) (hδ : 0 < δ) :
    let ℓ : ℕ := Nat.clog 2 ⌈a * (n : ℝ)⌉₊
    let N : ℕ := max 1 ⌈1 / (4 * δ * ε ^ 2)⌉₊
    let μ := Measure.pi (fun _ : Fin N ↦
      bernoulliMeasure (utilityMeasurementExpectation G i Wmax ℓ))
    μ {ω : Fin N → Fin 2 |
        Wmax * (Real.pi / (2 * a) + ε) < |sampleMeanEstimator Wmax N ω - shapleyValue G i|} ≤
      ENNReal.ofReal δ := by
  intro ℓ N μ
  have hdisc := (abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog_param hG i hW ha).1
  have hcheb := chebyshev_sampleMeanEstimator_sampleComplexity hG i hW ℓ (mul_pos hW.pos hε) hδ
  have hN_eq : max 1 ⌈Wmax ^ 2 / (4 * δ * (Wmax * ε) ^ 2)⌉₊ = N := by
    have hWne : Wmax ≠ 0 := ne_of_gt hW.pos
    have hdiv : Wmax ^ 2 / (4 * δ * (Wmax * ε) ^ 2) = 1 / (4 * δ * ε ^ 2) := by field_simp
    simp only [N, hdiv]
  rw [hN_eq] at hcheb
  refine (measure_mono fun ω hω ↦ ?_).trans hcheb
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri := abs_sub_le (sampleMeanEstimator Wmax N ω)
    (quantumShapleyEstimator G i Wmax ℓ) (shapleyValue G i)
  linarith [show Wmax * (Real.pi / (2 * a) + ε) = Wmax * Real.pi / (2 * a) + Wmax * ε by ring]

/-! ### Step 3(ii): BHMT Quantum Amplitude Estimation on `psi3State` -/

/-- Grover iterate $S_\chi (2 |\psi_3\rangle\langle\psi_3| - I)$ on `EuclideanSpace ℂ
(ThreeRegIndex ℓ n)`, where $S_\chi$ flips the sign of utility-$|1\rangle$ basis states. -/
noncomputable def psi3GroverOp {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    EuclideanSpace ℂ (ThreeRegIndex ℓ n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  (phaseFlip fun x : ThreeRegIndex ℓ n ↦ x.2.2 = 1).trans (reflectUnitVec (psi3State G i Wmax ℓ)
    ((isNormalizedState_iff _).mp (isNormalizedState_psi3State hG i hW ℓ)))
lemma psi3GroverOp_def {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    psi3GroverOp hG i hW ℓ = (phaseFlip fun x : ThreeRegIndex ℓ n ↦ x.2.2 = 1).trans
      (reflectUnitVec (psi3State G i Wmax ℓ)
        ((isNormalizedState_iff _).mp (isNormalizedState_psi3State hG i hW ℓ))) := by rfl

/-- QPE output amplitude slice on outcome `y : Fin M` using `psi3GroverOp`. -/
noncomputable def psi3QpeSlice {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ M : ℕ) (y : Fin M) :
    EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  ((M : ℝ)⁻¹ : ℂ) • ∑ j : Fin M,
    star (qftPhase M y.val j.val) • ((psi3GroverOp hG i hW ℓ ^ j.val) (psi3State G i Wmax ℓ))
lemma psi3QpeSlice_def {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ M : ℕ) (y : Fin M) :
    psi3QpeSlice hG i hW ℓ M y = ((M : ℝ)⁻¹ : ℂ) • ∑ j : Fin M,
      star (qftPhase M y.val j.val) •
        ((psi3GroverOp hG i hW ℓ ^ j.val) (psi3State G i Wmax ℓ)) := by rfl

/-- **Step 3(ii) BHMT Quantum Amplitude Estimation on $|\psi_3(\ell)\rangle$**: QPE outputs
`y : Fin M` with $|W_{\max} \sin^2(\pi y / M) - \tilde{\Phi}_i(\ell)| \le
W_{\max}(2\pi \sqrt{p} / M + \pi^2 / M^2)$ with probability $\ge 8 / \pi^2$. -/
theorem qae_psi3State_prob_ge {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    let p := utilityMeasurementExpectation G i Wmax ℓ
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 -
            quantumShapleyEstimator G i Wmax ℓ| ≤
            Wmax * (2 * Real.pi * Real.sqrt p / M + Real.pi ^ 2 / (M : ℝ) ^ 2)),
        ‖psi3QpeSlice hG i hW ℓ M y‖ ^ 2 := by
  intro p; let a0 := psi3State G i Wmax ℓ
  have ha0 : ‖a0‖ = 1 := (isNormalizedState_iff _).mp (isNormalizedState_psi3State hG i hW ℓ)
  let Sχ := phaseFlip (fun x : ThreeRegIndex ℓ n ↦ x.2.2 = 1)
  let v1 : EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
    WithLp.toLp 2 fun x : ThreeRegIndex ℓ n ↦ if x.2.2 = 1 then a0.ofLp x else 0
  let v0 : EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
    WithLp.toLp 2 fun x : ThreeRegIndex ℓ n ↦ if x.2.2 = 0 then a0.ofLp x else 0
  have hsplit : a0 = v0 + v1 := by ext ⟨k, h, u⟩; fin_cases u <;> simp [v0, v1]
  have horth : inner ℂ v0 v1 = 0 := by
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun ⟨k, h, u⟩ _ ↦ by fin_cases u <;> simp [v0, v1]
  have hS0 : Sχ v0 = v0 := by ext ⟨k, h, u⟩; rw [phaseFlip_apply]; fin_cases u <;> simp [v0]
  have hS1 : Sχ v1 = -v1 := by ext ⟨k, h, u⟩; rw [phaseFlip_apply]; fin_cases u <;> simp [v1]
  have hp0 := utilityMeasurementExpectation_nonneg G i Wmax ℓ
  have hp1 := utilityMeasurementExpectation_le_one hG i hW ℓ
  have hv1 : ‖v1‖ ^ 2 = p := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ x : ThreeRegIndex ℓ n, ‖v1.ofLp x‖ ^ 2) = utilityMeasurementExpectation G i Wmax ℓ
    rw [utilityMeasurementExpectation_eq_sum_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_prod_type ..).trans
      (Finset.sum_congr rfl fun h _ ↦ by rw [Fin.sum_univ_two]; simp [v1, a0])
  let θ : ℝ := Real.arcsin (Real.sqrt p)
  have hsinθ : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp1)
  have hbhmt := bhmt_qpe_prob_ge hM (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg p))
    (Real.arcsin_le_pi_div_two _)
  dsimp only at hbhmt
  rw [show (Finset.univ.filter (fun y : Fin M ↦
        |Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - Real.sin θ ^ 2| ≤
          2 * Real.pi * Real.sin θ / M + Real.pi ^ 2 / (M : ℝ) ^ 2)) =
      Finset.univ.filter (fun y : Fin M ↦
        |Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - quantumShapleyEstimator G i Wmax ℓ| ≤
          Wmax * (2 * Real.pi * Real.sqrt p / M + Real.pi ^ 2 / (M : ℝ) ^ 2)) by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsinθ, Real.sq_sqrt hp0, quantumShapleyEstimator_def, ← mul_sub, abs_mul, abs_of_pos hW.pos]
    exact (mul_le_mul_iff_right₀ hW.pos).symm] at hbhmt
  refine hbhmt.trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [psi3QpeSlice_def, psi3GroverOp_def,
    grover_qpe_slice_norm_sq a0 v0 v1 ha0 hsplit horth Sχ hS0 hS1 hp0 hp1 hv1 hM y]; simp [p]

/-- Constant-probability $3/4$ version of `qae_psi3State_prob_ge`. -/
theorem qae_psi3State_prob_ge_three_fourths {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (ℓ : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    let p := utilityMeasurementExpectation G i Wmax ℓ
    (3 / 4 : ℝ) ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 -
            quantumShapleyEstimator G i Wmax ℓ| ≤
            Wmax * (2 * Real.pi * Real.sqrt p / M + Real.pi ^ 2 / (M : ℝ) ^ 2)),
        ‖psi3QpeSlice hG i hW ℓ M y‖ ^ 2 := by
  have h8pi : (3 / 4 : ℝ) ≤ 8 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    linarith [sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2]
  exact h8pi.trans (qae_psi3State_prob_ge hG i hW ℓ hM)

/-- **$O(W_{\max} / \varepsilon)$ Grover iteration complexity** on $|\psi_3(\ell)\rangle$:
$M = \max(1, \lceil (2\pi + \pi^2) W_{\max} / \varepsilon \rceil)$ yields error $\le \varepsilon$
with probability $\ge 8 / \pi^2$. -/
theorem qae_psi3State_query_complexity {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax ε : ℝ} (hW : IsValidWMax G i Wmax)
    (ℓ : ℕ) (hε : 0 < ε) :
    let M : ℕ := max 1 ⌈(2 * Real.pi + Real.pi ^ 2) * Wmax / ε⌉₊
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 -
            quantumShapleyEstimator G i Wmax ℓ| ≤ ε),
        ‖psi3QpeSlice hG i hW ℓ M y‖ ^ 2 := by
  intro M; have hM : 1 ≤ M := le_max_left 1 _; have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hM_ge : (2 * Real.pi + Real.pi ^ 2) * Wmax / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have herr_le : Wmax * (2 * Real.pi * Real.sqrt (utilityMeasurementExpectation G i Wmax ℓ) / M +
      Real.pi ^ 2 / (M : ℝ) ^ 2) ≤ ε := by
    have h1 : 2 * Real.pi * Real.sqrt (utilityMeasurementExpectation G i Wmax ℓ) / M ≤
        2 * Real.pi / M := div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.sqrt_le_one.mpr (utilityMeasurementExpectation_le_one hG i hW ℓ))) (le_of_lt hM_pos)
    have h2 : Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ Real.pi ^ 2 / M :=
      div_le_div_of_nonneg_left (sq_nonneg _) hM_pos (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hε)
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (le_of_lt hW.pos)).trans
      ((show Wmax * (2 * Real.pi / M + Real.pi ^ 2 / M) =
          (2 * Real.pi + Real.pi ^ 2) * Wmax / M by ring).le.trans
        ((div_le_iff₀ hM_pos).mpr (hmul.trans_eq (by ring))))
  refine (qae_psi3State_prob_ge hG i hW ℓ hM).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; linarith)
    fun _ _ _ ↦ sq_nonneg _)

/-- **End-to-end quantum Shapley estimation theorem**: combining $\ell = \lceil \log_2 \lceil
\pi n W_{\max} / (2 \varepsilon_1) \rceil \rceil$ and
$M = \max(1, \lceil (2\pi + \pi^2) W_{\max} / \varepsilon_2 \rceil)$ estimates $\Phi_i(G)$ within
$\varepsilon_1 + \varepsilon_2$ with probability $\ge 8 / \pi^2$. -/
theorem qae_psi3State_total_error_le {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax ε₁ ε₂ : ℝ} (hW : IsValidWMax G i Wmax)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    let ℓ : ℕ := Nat.clog 2 ⌈Real.pi * (n : ℝ) * Wmax / (2 * ε₁)⌉₊
    let M : ℕ := max 1 ⌈(2 * Real.pi + Real.pi ^ 2) * Wmax / ε₂⌉₊
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - shapleyValue G i| ≤ ε₁ + ε₂),
        ‖psi3QpeSlice hG i hW ℓ M y‖ ^ 2 := by
  intro ℓ M; have hdisc := (abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog hG i hW hε₁).1
  refine (qae_psi3State_query_complexity hG i hW ℓ hε₂).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun _ _ _ ↦ sq_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  linarith [abs_sub_le (Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2)
    (quantumShapleyEstimator G i Wmax ℓ) (shapleyValue G i)]

/-- Section I/VI total-error bound (`main.tex:125–128, 542, 748`): choosing
$\ell = \lceil \log_2 \lceil a n \rceil \rceil$ and
$M = \max(1, \lceil (2\pi + \pi^2) / \varepsilon \rceil)$ yields total error
$\le W_{\max}(\pi / (2a) + \varepsilon) = O(W_{\max}(a^{-1} + \varepsilon))$
with probability $\ge 8 / \pi^2$. -/
theorem qae_psi3State_total_error_of_param {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax a ε : ℝ} (hW : IsValidWMax G i Wmax)
    (ha : 0 < a) (hε : 0 < ε) :
    let ℓ : ℕ := Nat.clog 2 ⌈a * (n : ℝ)⌉₊
    let M : ℕ := max 1 ⌈(2 * Real.pi + Real.pi ^ 2) / ε⌉₊
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - shapleyValue G i| ≤
            Wmax * (Real.pi / (2 * a) + ε)),
        ‖psi3QpeSlice hG i hW ℓ M y‖ ^ 2 := by
  intro ℓ M
  have hdisc := (abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog_param hG i hW ha).1
  have hM : 1 ≤ M := le_max_left 1 _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hM_ge : (2 * Real.pi + Real.pi ^ 2) / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have herr_le : Wmax * (2 * Real.pi * Real.sqrt (utilityMeasurementExpectation G i Wmax ℓ) / M +
      Real.pi ^ 2 / (M : ℝ) ^ 2) ≤ Wmax * ε := by
    have h1 : 2 * Real.pi * Real.sqrt (utilityMeasurementExpectation G i Wmax ℓ) / M ≤
        2 * Real.pi / M := div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.sqrt_le_one.mpr (utilityMeasurementExpectation_le_one hG i hW ℓ))) (le_of_lt hM_pos)
    have h2 : Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ Real.pi ^ 2 / M :=
      div_le_div_of_nonneg_left (sq_nonneg _) hM_pos (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hε)
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    exact mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans
      ((show 2 * Real.pi / M + Real.pi ^ 2 / M = (2 * Real.pi + Real.pi ^ 2) / M by ring).le.trans
        ((div_le_iff₀ hM_pos).mpr (hmul.trans_eq (by ring))))) (le_of_lt hW.pos)
  refine (qae_psi3State_prob_ge hG i hW ℓ hM).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun _ _ _ ↦ sq_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  have htri := abs_sub_le (Wmax * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2)
    (quantumShapleyEstimator G i Wmax ℓ) (shapleyValue G i)
  linarith [show Wmax * (Real.pi / (2 * a) + ε) = Wmax * Real.pi / (2 * a) + Wmax * ε by ring]

end Papers.arxiv_2301_04727
