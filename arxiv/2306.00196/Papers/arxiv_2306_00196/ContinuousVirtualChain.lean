module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.ContinuousVirtualGenerator

/-!
# Continuous-Time `FTVA-CT` Embedded Chain and Stationary Distributions

This module formalizes the embedded uniformized Markov chain of Algorithm 2 (`FTVA-CT`), virtual
process independence and stationarity preservation (Lemma 6), unconditional existence of
rate-independent
stationary distributions, and induced real stationary occupancy from Section 5 and Appendix F of
`arXiv:2306.00196v1`:

1. **Algorithm 2 embedded uniformized chain and exact uniformization equivalence**:
   `ftvaCTArmStep`, `ftvaCTCoupledStateStep`, `ftvaCTJointMatrix`,
   `ftvaCTJointMatrix_eq_uniformizedChain`, `timerRate_add_realTransitionRate_eq`,
   `ftvaCTArmStep_nonneg`, `ftvaCTCoupledStateStep_nonneg`, `sum_real_ftvaCTArmStep_eq`,
   `sum_virtual_ftvaCTArmStep_eq`, `sum_ftvaCTArmStep_coord`, `sum_ftvaCTArmStep_eq_one`,
   `sum_ftvaCTCoupledStateStep_coord`, `sum_ftvaCTCoupledStateStep_virtual_coord_of_ne`,
   `isStochasticMatrix_ftvaCTJointMatrix`, `sum_real_ftvaCTJointMatrix_eq`, and
   `sum_real_vecMul_ftvaCTJointMatrix`.
2. **Rate-independent stationary distributions and induced real stationary occupancy (Lemma 6)**:
   `IsFTVACTStationaryDist`, `isFTVACTStationaryDist_iff_isStationaryMeasure_ftvaCTJointMatrix`,
   `IsFTVACTStationaryDist.isStationaryMeasure_ftvaCTJointMatrix`,
   `exists_isFTVACTStationaryDist_of_realInit`, `exists_isFTVACTStationaryDist`,
   `exists_isFTVACTStationaryDist_ctPolicyStationary`, and
   `isCTNArmStationaryJointDist_ftvaRealJointDist`.

## Main declarations

* `Papers.arxiv_2306_00196.ftvaCTArmStep`,
  `Papers.arxiv_2306_00196.ftvaCTCoupledStateStep`,
  `Papers.arxiv_2306_00196.ftvaCTJointMatrix`,
  `Papers.arxiv_2306_00196.ftvaCTJointMatrix_eq_uniformizedChain`,
  `Papers.arxiv_2306_00196.timerRate_add_realTransitionRate_eq`,
  `Papers.arxiv_2306_00196.sum_ftvaCTCoupledStateStep_virtual_coord_of_ne`,
  `Papers.arxiv_2306_00196.isStochasticMatrix_ftvaCTJointMatrix`,
  `Papers.arxiv_2306_00196.sum_real_ftvaCTJointMatrix_eq`,
  `Papers.arxiv_2306_00196.sum_real_vecMul_ftvaCTJointMatrix`
* `Papers.arxiv_2306_00196.IsFTVACTStationaryDist`,
  `Papers.arxiv_2306_00196.isFTVACTStationaryDist_iff_isStationaryMeasure_ftvaCTJointMatrix`,
  `Papers.arxiv_2306_00196.exists_isFTVACTStationaryDist`,
  `Papers.arxiv_2306_00196.exists_isFTVACTStationaryDist_ctPolicyStationary`,
  `Papers.arxiv_2306_00196.isCTNArmStationaryJointDist_ftvaRealJointDist`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`: `\label{alg:main-alg-cont}`.
* `CT-proof-neurips23f.tex`:
  `\label{lem:cont-markovian-and-virtual-process-distr}`,
  `\eqref{eq:cont-virtual-independence-intermidiate-1}`,
  `\eqref{eq:cont-virtual-independence-intermidiate-2}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 2: Embedded Uniformized Chain of Algorithm 2 (`FTVA-CT`) -/

section FTVACTMatrix
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Single-arm component of the $N$-armed uniformized coupled transition step in Algorithm 2
(`FTVA-CT`): arm `i` transitions according to
`ctCoupledArmStep G (2 * γ_arm)` while all other arms `j ≠ i` remain unchanged. -/
noncomputable def ftvaCTArmStep {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) : ℝ :=
  ∏ j : Fin N,
    if j = i then
      ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
    else if s' j = s j ∧ sHat' j = sHat j then 1 else 0

lemma ftvaCTArmStep_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ftvaCTArmStep G γ_arm i s a sHat aHat =
      fun s' sHat' ↦
        ∏ j : Fin N,
          if j = i then
            ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
          else if s' j = s j ∧ sHat' j = sHat j then 1 else 0 := rfl

@[simp, grind =]
lemma ftvaCTArmStep_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then
          ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0 := rfl

/-- Exact single-arm uniformization bridge between `ftvaCTArmStep` and
`ftvaCTCoupledArmGenerator`. -/
theorem ftvaCTArmStep_eq_ite_add_inv_mul_ftvaCTCoupledArmGenerator {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' =
      (if s' = s ∧ sHat' = sHat then 1 else 0) +
        (2 * γ_arm)⁻¹ * ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' := by
  have hrest_step :
      (∏ j ∈ Finset.univ.erase i,
        if j = i then
          ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0) =
      ∏ j ∈ Finset.univ.erase i, if s' j = s j ∧ sHat' j = sHat j then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have hrest_gen :
      (∏ j ∈ Finset.univ.erase i,
        if j = i then
          ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0) =
      ∏ j ∈ Finset.univ.erase i, if s' j = s j ∧ sHat' j = sHat j then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [ftvaCTArmStep_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left rfl, hrest_step,
    ctCoupledArmStep_eq_ite_add_inv_mul_ctCoupledArmGenerator hG (2 * γ_arm), add_mul, mul_assoc]
  congr 1
  · rw [← prod_ite_eq_pair, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  · rw [ftvaCTCoupledArmGenerator_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, hrest_gen]

/-- Embedded uniformized coupled transition kernel of Algorithm 2 (`FTVA-CT`, lines 12–29) at
uniformization rate $2 N \gamma_{\mathrm{arm}}$. -/
noncomputable def ftvaCTCoupledStateStep {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) : ℝ :=
  if N = 0 then 1
  else (1 / (N : ℝ)) * ∑ i : Fin N, ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat'

lemma ftvaCTCoupledStateStep_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ftvaCTCoupledStateStep G γ_arm s a sHat aHat =
      fun s' sHat' ↦
        if N = 0 then 1
        else (1 / (N : ℝ)) * ∑ i : Fin N, ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' := rfl

@[simp, grind =]
lemma ftvaCTCoupledStateStep_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTCoupledStateStep G γ_arm s a sHat aHat s' sHat' =
      if N = 0 then 1
      else (1 / (N : ℝ)) * ∑ i : Fin N, ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' := rfl

/-- Exact $N$-arm uniformization bridge between `ftvaCTCoupledStateStep` and
`ftvaCTCoupledStateGenerator`, valid for every `N : ℕ` and `γ_arm : ℝ`. -/
theorem ftvaCTCoupledStateStep_eq_ite_add_inv_mul_ftvaCTCoupledStateGenerator {N : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) (γ_arm : ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTCoupledStateStep G γ_arm s a sHat aHat s' sHat' =
      (if s' = s ∧ sHat' = sHat then 1 else 0) +
        (2 * (N : ℝ) * γ_arm)⁻¹ * ftvaCTCoupledStateGenerator G s a sHat aHat s' sHat' := by
  by_cases hN : N = 0
  · subst hN
    have hs : s' = s := Subsingleton.elim s' s
    have hsHat : sHat' = sHat := Subsingleton.elim sHat' sHat
    simp [ftvaCTCoupledStateStep_apply, ftvaCTCoupledStateGenerator_apply, hs, hsHat]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [ftvaCTCoupledStateStep_apply, ite_eq_right hN, ftvaCTCoupledStateGenerator_apply]
    simp_rw [ftvaCTArmStep_eq_ite_add_inv_mul_ftvaCTCoupledArmGenerator hG γ_arm,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
    congr 1
    rw [one_div, ← mul_inv]
    congr 1
    ring

/-- Embedded uniformized transition matrix of the joint real-and-virtual state process
$(\mathbf{S}(t_k), \widehat{\mathbf{S}}(t_k))$ on `(Fin N → S) × (Fin N → S)` under Algorithm 2
(`FTVA-CT`). -/
noncomputable def ftvaCTJointMatrix {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Matrix ((Fin N → S) × (Fin N → S)) ((Fin N → S) × (Fin N → S)) ℝ :=
  Matrix.of fun ssHat ssHat' ↦
    ∑ aHat : Fin N → Fin 2,
      virtualActionDist π ssHat.2 aHat *
        ftvaCTCoupledStateStep G γ_arm ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
          ssHat'.1 ssHat'.2

lemma ftvaCTJointMatrix_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ftvaCTJointMatrix G π γ_arm sel =
      Matrix.of fun ssHat ssHat' ↦
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π ssHat.2 aHat *
            ftvaCTCoupledStateStep G γ_arm ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
              ssHat'.1 ssHat'.2 := rfl

@[simp, grind =]
lemma ftvaCTJointMatrix_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (ssHat ssHat' : (Fin N → S) × (Fin N → S)) :
    ftvaCTJointMatrix G π γ_arm sel ssHat ssHat' =
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π ssHat.2 aHat *
          ftvaCTCoupledStateStep G γ_arm ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
            ssHat'.1 ssHat'.2 := rfl

/-- Exact matrix uniformization equivalence: for every `N : ℕ` and `γ_arm : ℝ`,
`ftvaCTJointMatrix G π γ_arm sel` equals
`Matrix.uniformizedChain (ftvaCTGenerator G π sel) (2 * (N : ℝ) * γ_arm)`. -/
theorem ftvaCTJointMatrix_eq_uniformizedChain {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ftvaCTJointMatrix G π γ_arm sel =
      Matrix.uniformizedChain (ftvaCTGenerator G π sel) (2 * (N : ℝ) * γ_arm) := by
  ext ⟨s, sHat⟩ ⟨s', sHat'⟩
  rw [ftvaCTJointMatrix_apply, Matrix.uniformizedChain_apply, ftvaCTGenerator_apply,
    Matrix.one_apply]
  simp_rw [ftvaCTCoupledStateStep_eq_ite_add_inv_mul_ftvaCTCoupledStateGenerator hG γ_arm,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    (isProbDist_virtualActionDist hπ sHat).sum_eq_one, one_mul]
  congr 1
  · by_cases h1 : s = s' <;> by_cases h2 : sHat = sHat'
    · subst h1; subst h2; simp
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun aHat _ ↦ by ring

/-- **Lemma 6(1) (`\label{lem:cont-markovian-and-virtual-process-distr}`, constant uniformized
decision epoch rate):** the sum of the exponential timer rate
$2 N \gamma_{\mathrm{arm}} - g_k^{\mathrm{real}}$ and the real state transition rate
$g_k^{\mathrm{real}} = \sum_{i=1}^N G(S_i(t_k), A_i(t_k))$ equals the constant uniformization rate
$2 N \gamma_{\mathrm{arm}}$ independent of states and actions. -/
theorem timerRate_add_realTransitionRate_eq {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) :
    (2 * (N : ℝ) * γ_arm - ∑ i : Fin N, ctExitRate G (s i) (a i)) +
        ∑ i : Fin N, ctExitRate G (s i) (a i) =
      2 * (N : ℝ) * γ_arm :=
  sub_add_cancel _ _

/-- Entrywise nonnegativity of `ftvaCTArmStep G γ_arm i`. -/
theorem ftvaCTArmStep_nonneg {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {γ_arm : ℝ} (hγ_pos : 0 < γ_arm) (hγ : maxExitRate G ≤ γ_arm) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    0 ≤ ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' := by
  rw [ftvaCTArmStep_apply]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact ctCoupledArmStep_nonneg hG (by linarith) (by linarith)
      (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
  · exact zero_le_one
  · exact le_rfl

/-- Entrywise nonnegativity of `ftvaCTCoupledStateStep G γ_arm`. -/
theorem ftvaCTCoupledStateStep_nonneg {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {γ_arm : ℝ} (hγ_pos : 0 < γ_arm) (hγ : maxExitRate G ≤ γ_arm)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    0 ≤ ftvaCTCoupledStateStep G γ_arm s a sHat aHat s' sHat' := by
  rw [ftvaCTCoupledStateStep_apply]
  split_ifs with hN
  · exact zero_le_one
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦
        ftvaCTArmStep_nonneg hG hγ_pos hγ i s a sHat aHat s' sHat')

/-- Marginalizing `ftvaCTArmStep G γ_arm i` over the real next state vector `s'` yields the
virtual transition where arm `i` steps via `uniformizedKernel G (2 * γ_arm)` and all other virtual
arms remain unchanged. -/
theorem sum_real_ftvaCTArmStep_eq {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (sHat' : Fin N → S) :
    ∑ s' : Fin N → S, ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then uniformizedKernel G (2 * γ_arm) (sHat j) (aHat j) (sHat' j)
        else if sHat' j = sHat j then 1 else 0 := by
  simp_rw [ftvaCTArmStep_apply]
  rw [← Fintype.prod_sum (fun j u ↦
    if j = i then ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) u (sHat' j)
    else if u = s j ∧ sHat' j = sHat j then 1 else 0)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    exact sum_real_ctCoupledArmStep_eq G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (sHat' j)
  · by_cases hv : sHat' j = sHat j <;> simp [hji, hv]

/-- Marginalizing `ftvaCTArmStep G γ_arm i` over the virtual next state vector `sHat'` yields the
real transition where arm `i` steps via `uniformizedKernel G (2 * γ_arm)` and all other real arms
remain unchanged. -/
theorem sum_virtual_ftvaCTArmStep_eq {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' : Fin N → S) :
    ∑ sHat' : Fin N → S, ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then uniformizedKernel G (2 * γ_arm) (s j) (a j) (s' j)
        else if s' j = s j then 1 else 0 := by
  simp_rw [ftvaCTArmStep_apply]
  rw [← Fintype.prod_sum (fun j v ↦
    if j = i then ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) v
    else if s' j = s j ∧ v = sHat j then 1 else 0)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    exact sum_virtual_ctCoupledArmStep_eq G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j)
  · by_cases hu : s' j = s j <;> simp [hji, hu]

/-- Expectation of a single-arm function `f (s' k) (sHat' k)` under `ftvaCTArmStep G γ_arm i`. -/
theorem sum_ftvaCTArmStep_coord {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (γ_arm : ℝ) (i k : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (f : S → S → ℝ) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
      if i = k then
        ∑ u : S, ∑ v : S,
          ctCoupledArmStep G (2 * γ_arm) (s k) (a k) (sHat k) (aHat k) u v * f u v
      else f (s k) (sHat k) := by
  let g : Fin N → S → S → ℝ := fun j u v ↦
    (if j = i then ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) u v
     else if u = s j ∧ v = sHat j then 1 else 0) * (if j = k then f u v else 1)
  have hprod_g (s' sHat' : Fin N → S) :
      ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
        ∏ j : Fin N, g j (s' j) (sHat' j) := by
    dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp [ftvaCTArmStep_apply]
  simp_rw [hprod_g]
  have h1 (s' : Fin N → S) :
      ∑ sHat' : Fin N → S, ∏ j : Fin N, g j (s' j) (sHat' j) =
        ∏ j : Fin N, ∑ v : S, g j (s' j) v :=
    (Fintype.prod_sum (fun j v ↦ g j (s' j) v)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u ↦ ∑ v : S, g j u v)]
  rw [Finset.prod_eq_single k]
  · dsimp only [g]
    simp only [↓reduceIte]
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte]
      rw [Finset.sum_eq_single (s k)]
      · rw [Finset.sum_eq_single (sHat k)]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hjk
    dsimp only [g]
    simp only [hjk, ↓reduceIte, mul_one]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      exact sum_ctCoupledArmStep_eq_one hG (2 * γ_arm) (s j) (a j) (sHat j) (aHat j)
    · simp only [hji, ↓reduceIte]
      rw [Finset.sum_eq_single (s j)]
      · rw [Finset.sum_eq_single (sHat j)]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Total transition mass of `ftvaCTArmStep G γ_arm i` over `(s', sHat')` equals `1`. -/
theorem sum_ftvaCTArmStep_eq_one {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (γ_arm : ℝ) (i : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' = 1 := by
  have h := sum_ftvaCTArmStep_coord hG γ_arm i i s a sHat aHat (fun _ _ ↦ 1)
  simp only [mul_one, ↓reduceIte, sum_ctCoupledArmStep_eq_one hG] at h
  exact h

/-- Expectation of a single-arm function `f (s' k) (sHat' k)` under `ftvaCTCoupledStateStep`. -/
theorem sum_ftvaCTCoupledStateStep_coord {N : ℕ} (hN : 0 < N) {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (γ_arm : ℝ) (k : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (f : S → S → ℝ) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTCoupledStateStep G γ_arm s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
      f (s k) (sHat k) +
        (1 / (N : ℝ)) *
          ((∑ u : S, ∑ v : S,
              ctCoupledArmStep G (2 * γ_arm) (s k) (a k) (sHat k) (aHat k) u v * f u v) -
            f (s k) (sHat k)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hstep_def (s' sHat' : Fin N → S) :
      ftvaCTCoupledStateStep G γ_arm s a sHat aHat s' sHat' =
        (1 / (N : ℝ)) * ∑ i : Fin N, ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' := by
    simp [ftvaCTCoupledStateStep_apply, hN.ne']
  simp_rw [hstep_def, Finset.mul_sum, Finset.sum_mul]
  have hswap :
      ∑ s' : Fin N → S, ∑ sHat' : Fin N → S, ∑ i : Fin N,
          1 / (N : ℝ) * ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
          ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' * f (s' k) (sHat' k) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  simp_rw [sum_ftvaCTArmStep_coord hG γ_arm _ k s a sHat aHat f]
  let A := ∑ u : S, ∑ v : S,
    ctCoupledArmStep G (2 * γ_arm) (s k) (a k) (sHat k) (aHat k) u v * f u v
  let B := f (s k) (sHat k)
  have hite (i : Fin N) : (if i = k then A else B) = B + (if i = k then A - B else 0) := by
    split_ifs <;> ring
  change (1 / (N : ℝ)) * ∑ i : Fin N, (if i = k then A else B) = B + (1 / (N : ℝ)) * (A - B)
  simp_rw [hite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq']
  have hk_mem : (if k ∈ (Finset.univ : Finset (Fin N)) then A - B else 0) = A - B := by simp
  rw [hk_mem, mul_add, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul]

/-- **Lemma 6 (`\eqref{eq:cont-virtual-independence-intermidiate-1}`,
`\eqref{eq:cont-virtual-independence-intermidiate-2}`):** for any arm `k : Fin N` and state
`sHat' ≠ sHat k`, the conditional probability that arm `k`'s virtual state transitions to `sHat'`
at the next decision epoch is
$G(\widehat{s}_k, \widehat{a}_k, \widehat{s}') / (2 N \gamma_{\mathrm{arm}})$, independent of
the real states and real actions. -/
theorem sum_ftvaCTCoupledStateStep_virtual_coord_of_ne {N : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) (γ_arm : ℝ) (k : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    {sHat' : S} (hne : sHat' ≠ sHat k) :
    (∑ s' : Fin N → S, ∑ sHat_next : Fin N → S,
        ftvaCTCoupledStateStep G γ_arm s a sHat aHat s' sHat_next *
          (if sHat_next k = sHat' then 1 else 0)) =
      G (sHat k) (aHat k) sHat' / (2 * (N : ℝ) * γ_arm) := by
  rw [sum_ftvaCTCoupledStateStep_coord hN hG γ_arm k s a sHat aHat
    (fun _ v ↦ if v = sHat' then 1 else 0)]
  have hinner :
      ∑ u : S, ∑ v : S,
          ctCoupledArmStep G (2 * γ_arm) (s k) (a k) (sHat k) (aHat k) u v *
            (if v = sHat' then 1 else 0) =
        G (sHat k) (aHat k) sHat' / (2 * γ_arm) := by
    have h1 (u : S) :
        ∑ v : S,
            ctCoupledArmStep G (2 * γ_arm) (s k) (a k) (sHat k) (aHat k) u v *
              (if v = sHat' then 1 else 0) =
          ctCoupledArmStep G (2 * γ_arm) (s k) (a k) (sHat k) (aHat k) u sHat' := by simp
    simp_rw [h1, sum_real_ctCoupledArmStep_eq, uniformizedKernel_apply]
    simp [hne]
  rw [hinner]
  simp only [hne.symm, ↓reduceIte, zero_add, sub_zero]
  ring

/-- **Lemma 6(1):** `ftvaCTJointMatrix` is
a row-stochastic transition matrix whenever `hG : IsCTMDPRateKernel G`, `hπ : IsStochasticMatrix π`,
`0 < γ_arm`, and `maxExitRate G ≤ γ_arm`. -/
theorem isStochasticMatrix_ftvaCTJointMatrix {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ_arm : ℝ} (hγ_pos : 0 < γ_arm) (hγ : maxExitRate G ≤ γ_arm)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsStochasticMatrix (ftvaCTJointMatrix G π γ_arm sel) := by
  rw [ftvaCTJointMatrix_eq_uniformizedChain hG hπ γ_arm sel]
  by_cases hN : N = 0
  · subst hN
    have hQ0 : ftvaCTGenerator G π sel = 0 := by
      ext ssHat ssHat'
      simp [ftvaCTGenerator_apply, ftvaCTCoupledStateGenerator_apply]
    rw [isStochasticMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [hQ0, Matrix.uniformizedChain_apply, Matrix.zero_apply, mul_zero, add_zero,
        Matrix.one_apply]
      split_ifs <;> norm_num
    · simp only [hQ0, Matrix.uniformizedChain_apply, Matrix.zero_apply, mul_zero, add_zero,
        Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    refine Matrix.isStochasticMatrix_uniformizedChain
      (isMarkovGenerator_ftvaCTGenerator hG hπ sel) (by positivity) fun ssHat ↦ ?_
    exact (departureRate_ftvaCTGenerator_le hG hπ sel ssHat).trans
      (mul_le_mul_of_nonneg_left hγ (by positivity))

/-- Marginalizing `ftvaCTJointMatrix G π γ_arm sel` over the real next state vector `s'` yields the
uniformized product virtual transition kernel (Lemma 6(2)). -/
theorem sum_real_ftvaCTJointMatrix_eq {N : ℕ} (hN : 0 < N) (G : S → Fin 2 → S → ℝ)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (γ_arm : ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat sHat' : Fin N → S) :
    ∑ s' : Fin N → S, ftvaCTJointMatrix G π γ_arm sel (s, sHat) (s', sHat') =
      (1 / (N : ℝ)) *
        ∑ i : Fin N,
          ∏ j : Fin N,
            if j = i then mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π
              (sHat j) (sHat' j)
            else if sHat' j = sHat j then 1 else 0 := by
  have hstep_def (aHat : Fin N → Fin 2) (s' : Fin N → S) :
      ftvaCTCoupledStateStep G γ_arm s (sel s sHat aHat) sHat aHat s' sHat' =
        (1 / (N : ℝ)) *
          ∑ i : Fin N, ftvaCTArmStep G γ_arm i s (sel s sHat aHat) sHat aHat s' sHat' := by
    simp [ftvaCTCoupledStateStep_apply, hN.ne']
  simp_rw [ftvaCTJointMatrix_apply, hstep_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin N → S)),
    sum_real_ftvaCTArmStep_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, mul_comm (virtualActionDist π sHat _) (1 / (N : ℝ)), mul_assoc,
    ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : Fin N → Fin 2 → ℝ := fun j b ↦
    π (sHat j) b *
      (if j = i then uniformizedKernel G (2 * γ_arm) (sHat j) b (sHat' j)
       else if sHat' j = sHat j then 1 else 0)
  have hprod_g (aHat : Fin N → Fin 2) :
      virtualActionDist π sHat aHat *
          (∏ j : Fin N,
            if j = i then uniformizedKernel G (2 * γ_arm) (sHat j) (aHat j) (sHat' j)
            else if sHat' j = sHat j then 1 else 0) =
        ∏ j : Fin N, g j (aHat j) := by
    dsimp only [g]; rw [Finset.prod_mul_distrib, virtualActionDist_apply]
  simp_rw [hprod_g, ← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [g]
  split_ifs with hji hv
  · rw [mdpPolicyTransitionMatrix_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  · simp_rw [mul_one, hπ.row_sum]
  · simp

/-- **Lemma 6(2) (`\label{lem:cont-markovian-and-virtual-process-distr}`, preservation of product
virtual stationarity):** if `ν` is stationary for
`mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π`, then one step of
`ftvaCTJointMatrix G π γ_arm sel` preserves the product virtual marginal `prodStateDist N ν`. -/
theorem sum_real_vecMul_ftvaCTJointMatrix {N : ℕ} {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {γ_arm : ℝ} {ν : S → ℝ}
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π) ν)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat)
    (sHat' : Fin N → S) :
    (∑ s' : Fin N → S, (μ ᵥ* ftvaCTJointMatrix G π γ_arm sel) (s', sHat')) =
      prodStateDist N ν sHat' := by
  by_cases hN : N = 0
  · subst hN
    have huniv : (Finset.univ : Finset (Fin 0 → S)) = {sHat'} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x sHat'
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, ftvaCTJointMatrix_apply,
      ftvaCTCoupledStateStep_apply, ↓reduceIte, mul_one,
      (isProbDist_virtualActionDist hπ _).sum_eq_one]
    rw [huniv, Finset.sum_singleton, Finset.sum_comm, Finset.sum_singleton, ← huniv, hvirt sHat']
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hcoord (i : Fin N) :
        ∑ sHat : Fin N → S,
            prodStateDist N ν sHat *
              (∏ j : Fin N,
                if j = i then
                  mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π (sHat j) (sHat' j)
                else if sHat' j = sHat j then 1 else 0) =
          prodStateDist N ν sHat' := by
      simp_rw [prodStateDist_apply, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun j x ↦ ν x *
        (if j = i then mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π x (sHat' j)
         else if sHat' j = x then 1 else 0))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        simpa only [Matrix.vecMul, dotProduct] using congrFun hstat (sHat' j)
      · simp [hji]
    simp_rw [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    have h1 (ssHat : (Fin N → S) × (Fin N → S)) :
        ∑ s' : Fin N → S, μ ssHat * ftvaCTJointMatrix G π γ_arm sel ssHat (s', sHat') =
          μ ssHat * ((1 / (N : ℝ)) *
            ∑ i : Fin N,
              ∏ j : Fin N,
                if j = i then
                  mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π
                    (ssHat.2 j) (sHat' j)
                else if sHat' j = ssHat.2 j then 1 else 0) := by
      rw [← Finset.mul_sum,
        sum_real_ftvaCTJointMatrix_eq hN_pos G hπ γ_arm sel ssHat.1 ssHat.2 sHat']
    simp_rw [h1]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h2 (sHat : Fin N → S) :
        ∑ s : Fin N → S,
            μ (s, sHat) * ((1 / (N : ℝ)) *
              ∑ i : Fin N,
                ∏ j : Fin N,
                  if j = i then
                    mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π
                      (sHat j) (sHat' j)
                  else if sHat' j = sHat j then 1 else 0) =
          (1 / (N : ℝ)) * ∑ i : Fin N,
            prodStateDist N ν sHat *
              ∏ j : Fin N,
                if j = i then
                  mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π
                    (sHat j) (sHat' j)
                else if sHat' j = sHat j then 1 else 0 := by
      rw [← Finset.sum_mul, hvirt, ← mul_assoc, mul_comm (prodStateDist N ν sHat) (1 / (N : ℝ)),
        mul_assoc, Finset.mul_sum]
    simp_rw [h2]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
end FTVACTMatrix

/-! ### Part 3: Rate-Independent Stationary Distributions of `FTVA-CT` -/

section FTVACTStationaryDist
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Rate-independent predicate characterizing a stationary joint state distribution `μ` of the
continuous-time `FTVA-CT` Markov generator `ftvaCTGenerator G π sel` whose virtual state marginal
is the product distribution `prodStateDist N ν` (Lemma 6). -/
def IsFTVACTStationaryDist {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : Prop :=
  IsProbDist μ ∧ μ ᵥ* ftvaCTGenerator G π sel = 0 ∧
    ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat

lemma isFTVACTStationaryDist_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    IsFTVACTStationaryDist G π ν sel μ =
      (IsProbDist μ ∧ μ ᵥ* ftvaCTGenerator G π sel = 0 ∧
        ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat) := rfl

@[simp, grind =]
lemma isFTVACTStationaryDist_iff {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (ν : S → ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    IsFTVACTStationaryDist G π ν sel μ ↔
      IsProbDist μ ∧ μ ᵥ* ftvaCTGenerator G π sel = 0 ∧
        ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat := Iff.rfl

lemma IsFTVACTStationaryDist.isProbDist {N : ℕ} {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {ν : S → ℝ} {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    IsProbDist μ := hμ.1

lemma IsFTVACTStationaryDist.vecMul_ftvaCTGenerator_eq_zero {N : ℕ} {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    μ ᵥ* ftvaCTGenerator G π sel = 0 := hμ.2.1

lemma IsFTVACTStationaryDist.sum_real_eq_prodStateDist {N : ℕ} {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ)
    (sHat : Fin N → S) : (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat :=
  hμ.2.2 sHat

/-- Equivalence between rate-independent `IsFTVACTStationaryDist` and stationarity for the embedded
uniformized chain `ftvaCTJointMatrix G π γ_arm sel` at any nonzero uniformization rate `γ_arm ≠ 0`
(for `0 < N`). -/
theorem isFTVACTStationaryDist_iff_isStationaryMeasure_ftvaCTJointMatrix {N : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {γ_arm : ℝ} (hγ : γ_arm ≠ 0) (ν : S → ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) :
    IsFTVACTStationaryDist G π ν sel μ ↔
      IsProbDist μ ∧ IsStationaryMeasure (ftvaCTJointMatrix G π γ_arm sel) μ ∧
        ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat := by
  have hΛ : 2 * (N : ℝ) * γ_arm ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN.ne')) hγ
  rw [isFTVACTStationaryDist_iff, ftvaCTJointMatrix_eq_uniformizedChain hG hπ γ_arm sel,
    Matrix.isStationaryMeasure_uniformizedChain_iff (ftvaCTGenerator G π sel) hΛ μ]

/-- Any `IsFTVACTStationaryDist` distribution `μ` is stationary for
`ftvaCTJointMatrix G π γ_arm sel` at every nonzero uniformization rate `γ_arm ≠ 0`
(for `0 < N`). -/
theorem IsFTVACTStationaryDist.isStationaryMeasure_ftvaCTJointMatrix {N : ℕ} (hN : 0 < N)
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {γ_arm : ℝ} (hγ : γ_arm ≠ 0) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    IsStationaryMeasure (ftvaCTJointMatrix G π γ_arm sel) μ :=
  ((isFTVACTStationaryDist_iff_isStationaryMeasure_ftvaCTJointMatrix hN hG hπ hγ ν sel μ).mp hμ).2.1

private lemma isProbDist_vecMul_of_isStochastic {Ω : Type*} [Fintype Ω]
    {Q : Matrix Ω Ω ℝ} (hQ : IsStochasticMatrix Q) {p : Ω → ℝ} (hp : IsProbDist p) :
    IsProbDist (p ᵥ* Q) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hQ.nonneg x y), ?_⟩
  simp_rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one, hp.sum_eq_one]

private lemma isProbDist_le_one {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) (ω : Ω) : p ω ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun x _ ↦ hp.nonneg x) (Finset.mem_univ ω)

private lemma exists_isFTVACTStationaryDist_of_initProb {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hstat : ν ᵥ* ctPolicyGenerator G π = 0)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ₀ : (Fin N → S) × (Fin N → S) → ℝ} (hμ₀_prob : IsProbDist μ₀)
    (hμ₀_virt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsFTVACTStationaryDist G π ν sel μ := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨μ₀, hμ₀_prob, ?_, hμ₀_virt⟩
    ext ssHat'
    simp [Matrix.vecMul, dotProduct, ftvaCTGenerator_apply, ftvaCTCoupledStateGenerator_apply]
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    let γ_arm : ℝ := ctCanonicalRate G
    have hγ_pos : 0 < γ_arm := ctCanonicalRate_pos G
    have hγ_le : maxExitRate G ≤ γ_arm := maxExitRate_le_ctCanonicalRate G
    have h2γ_ne : 2 * γ_arm ≠ 0 := mul_ne_zero two_ne_zero hγ_pos.ne'
    have hstat_u :
        IsStationaryMeasure (mdpPolicyTransitionMatrix (uniformizedKernel G (2 * γ_arm)) π) ν :=
      (isStationaryMeasure_mdpPolicyTransitionMatrix_uniformizedKernel_iff hG hπ h2γ_ne ν).mpr hstat
    let Ω := (Fin N → S) × (Fin N → S)
    let Q : Matrix Ω Ω ℝ := ftvaCTJointMatrix G π γ_arm sel
    have hQ : IsStochasticMatrix Q := isStochasticMatrix_ftvaCTJointMatrix hG hπ hγ_pos hγ_le sel
    have hiter (t : ℕ) :
        IsProbDist (μ₀ ᵥ* (Q ^ t)) ∧
          ∀ sHat : Fin N → S,
            (∑ s : Fin N → S, (μ₀ ᵥ* (Q ^ t)) (s, sHat)) = prodStateDist N ν sHat := by
      induction t with
      | zero =>
        simp only [pow_zero, Matrix.vecMul_one]
        exact ⟨hμ₀_prob, hμ₀_virt⟩
      | succ t ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact ⟨isProbDist_vecMul_of_isStochastic hQ ih.1,
          sum_real_vecMul_ftvaCTJointMatrix hπ hstat_u sel ih.2⟩
    let barμ : ℕ → Ω → ℝ := fun n ω ↦
      (1 / ((n : ℝ) + 1)) * ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ t)) ω
    have hbar_nn (n : ℕ) (ω : Ω) : 0 ≤ barμ n ω :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hiter t).1.nonneg ω)
    have hbar_le_one (n : ℕ) (ω : Ω) : barμ n ω ≤ 1 := by
      dsimp only [barμ]
      rw [one_div_mul_eq_div]
      refine (div_le_one (by positivity)).mpr ?_
      calc ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ t)) ω
          ≤ ∑ _t ∈ Finset.range (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ isProbDist_le_one (hiter t).1 ω
        _ = (n : ℝ) + 1 := by simp
    have hbar_sum (n : ℕ) : ∑ ω : Ω, barμ n ω = 1 := by
      dsimp only [barμ]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [(hiter _).1.sum_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      exact one_div_mul_cancel (by positivity)
    have hbar_virt (n : ℕ) (sHat : Fin N → S) :
        (∑ s : Fin N → S, barμ n (s, sHat)) = prodStateDist N ν sHat := by
      dsimp only [barμ]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [(hiter _).2 sHat, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    have hbar_step (n : ℕ) (ω : Ω) :
        (barμ n ᵥ* Q) ω - barμ n ω =
          (1 / ((n : ℝ) + 1)) * ((μ₀ ᵥ* (Q ^ (n + 1))) ω - μ₀ ω) := by
      have hvec :
          (barμ n ᵥ* Q) ω =
            (1 / ((n : ℝ) + 1)) * ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ (t + 1))) ω := by
        rw [Matrix.vecMul, dotProduct]
        dsimp only [barμ]
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
      rw [hvec]
      dsimp only [barμ]
      rw [← mul_sub]
      congr 1
      have h1 := Finset.sum_range_succ (fun t ↦ (μ₀ ᵥ* (Q ^ t)) ω) (n + 1)
      have h2 := Finset.sum_range_succ' (fun t ↦ (μ₀ ᵥ* (Q ^ t)) ω) (n + 1)
      simp only [pow_zero, Matrix.vecMul_one] at h2
      linarith
    let K : Set (Ω → ℝ) := Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨μ, hμ_mem, φ, hφ_mono, hφ_tendsto⟩ :=
      hK_compact.tendsto_subseq fun n ω _ ↦ ⟨hbar_nn n ω, hbar_le_one n ω⟩
    have hω_tendsto (ω : Ω) : Tendsto (fun k : ℕ ↦ barμ (φ k) ω) atTop (𝓝 (μ ω)) :=
      (tendsto_pi_nhds.mp hφ_tendsto) ω
    refine ⟨μ, (isFTVACTStationaryDist_iff_isStationaryMeasure_ftvaCTJointMatrix
      hN_pos hG hπ hγ_pos.ne' ν sel μ).mpr ⟨isProbDist_iff.mpr ⟨fun ω ↦ (hμ_mem ω trivial).1, ?_⟩,
        ?_, fun sHat ↦ ?_⟩⟩
    · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun ω _ ↦ hω_tendsto ω)
        (tendsto_const_nhds.congr fun k ↦ (hbar_sum (φ k)).symm)
    · rw [isStationaryMeasure_iff]
      ext ω
      have hQ_tendsto :
          Tendsto (fun k : ℕ ↦ (barμ (φ k) ᵥ* Q) ω - barμ (φ k) ω)
            atTop (𝓝 ((μ ᵥ* Q) ω - μ ω)) :=
        (tendsto_finsetSum Finset.univ fun x _ ↦
          (hω_tendsto x).mul tendsto_const_nhds).sub (hω_tendsto ω)
      have hdiff_zero :
          Tendsto (fun k : ℕ ↦ (barμ (φ k) ᵥ* Q) ω - barμ (φ k) ω) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        rw [hbar_step (φ k) ω, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1))]
        have hbd : |(μ₀ ᵥ* (Q ^ (φ k + 1))) ω - μ₀ ω| ≤ 1 := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [(hiter (φ k + 1)).1.nonneg ω,
            isProbDist_le_one (hiter (φ k + 1)).1 ω, hμ₀_prob.nonneg ω,
            isProbDist_le_one hμ₀_prob ω]
        simpa using mul_le_mul_of_nonneg_left hbd (by positivity)
      exact sub_eq_zero.mp (tendsto_nhds_unique hQ_tendsto hdiff_zero)
    · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun s _ ↦ hω_tendsto (s, sHat))
        (tendsto_const_nhds.congr fun k ↦ (hbar_virt (φ k) sHat).symm)

/-- Starting from any prescribed deterministic initial real state vector `s₀ : Fin N → S` and
independent stationary virtual state initialization `prodStateDist N ν`, there exists a rate-
independent stationary joint distribution `μ` satisfying `IsFTVACTStationaryDist G π ν sel μ`. -/
theorem exists_isFTVACTStationaryDist_of_realInit {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hν : IsProbDist ν) (hstat : ν ᵥ* ctPolicyGenerator G π = 0)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s₀ : Fin N → S) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsFTVACTStationaryDist G π ν sel μ := by
  let μ₀ : (Fin N → S) × (Fin N → S) → ℝ := fun ssHat ↦
    (if ssHat.1 = s₀ then 1 else 0) * prodStateDist N ν ssHat.2
  have hprod_prob : IsProbDist (prodStateDist N ν) := isProbDist_prodStateDist hν
  have hμ₀_prob : IsProbDist μ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun ssHat ↦ mul_nonneg (by split_ifs <;> norm_num) (hprod_prob.nonneg ssHat.2), ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
    · simp only [μ₀, ↓reduceIte, one_mul]
      exact hprod_prob.sum_eq_one
    · intro s _ hs; simp [μ₀, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  have hμ₀_virt (sHat : Fin N → S) : (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat := by
    rw [Finset.sum_eq_single s₀]
    · simp only [μ₀, ↓reduceIte, one_mul]
    · intro s _ hs; simp [μ₀, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  exact exists_isFTVACTStationaryDist_of_initProb hG hπ hstat sel hμ₀_prob hμ₀_virt

/-- **Unconditional existence of a stationary joint `FTVA-CT` distribution (Lemma 6):** for any
continuous-time rate kernel `G`, stochastic policy `π`, and stationary probability distribution `ν`
satisfying `ν ᵥ* ctPolicyGenerator G π = 0`, there exists a rate-independent stationary joint
distribution `μ` satisfying `IsFTVACTStationaryDist G π ν sel μ`. -/
theorem exists_isFTVACTStationaryDist {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hν : IsProbDist ν) (hstat : ν ᵥ* ctPolicyGenerator G π = 0)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsFTVACTStationaryDist G π ν sel μ := by
  let μ₀ : (Fin N → S) × (Fin N → S) → ℝ := fun ssHat ↦
    prodStateDist N ν ssHat.1 * prodStateDist N ν ssHat.2
  have hprod_prob : IsProbDist (prodStateDist N ν) := isProbDist_prodStateDist hν
  have hμ₀_prob : IsProbDist μ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun ssHat ↦ mul_nonneg (hprod_prob.nonneg ssHat.1) (hprod_prob.nonneg ssHat.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [μ₀, ← Finset.mul_sum, hprod_prob.sum_eq_one, mul_one]
    exact hprod_prob.sum_eq_one
  have hμ₀_virt (sHat : Fin N → S) : (∑ s : Fin N → S, μ₀ (s, sHat)) = prodStateDist N ν sHat := by
    simp_rw [μ₀, ← Finset.sum_mul, hprod_prob.sum_eq_one, one_mul]
  exact exists_isFTVACTStationaryDist_of_initProb hG hπ hstat sel hμ₀_prob hμ₀_virt

/-- For any continuous-time unichain single-armed policy `π`,
`IsFTVACTStationaryDist G π (ctPolicyStationary hUπ) sel` is unconditionally inhabited. -/
theorem exists_isFTVACTStationaryDist_ctPolicyStationary {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hUπ : IsCTUnichainPolicy G π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ,
      IsFTVACTStationaryDist G π (ctPolicyStationary hUπ) sel μ :=
  exists_isFTVACTStationaryDist hG hπ (isProbDist_ctPolicyStationary hUπ)
    (vecMul_ctPolicyGenerator_ctPolicyStationary hUπ) sel

/-- For any rate-independent stationary `FTVA-CT` distribution `μ` and budget-feasible action
selector `sel`, the induced real state-action distribution `ftvaRealJointDist π sel μ` satisfies
`IsCTNArmStationaryJointDist N G B`. -/
theorem isCTNArmStationaryJointDist_ftvaRealJointDist {N B : ℕ}
    {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) {ν : S → ℝ}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsFTVACTStationaryDist G π ν sel μ) :
    IsCTNArmStationaryJointDist N G B (ftvaRealJointDist π sel μ) := by
  rw [isCTNArmStationaryJointDist_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun sa ↦ ?_, ?_⟩, fun sa hpos ↦ ?_, fun k u ↦ ?_⟩
  · rw [ftvaRealJointDist_apply]
    exact Finset.sum_nonneg fun sHat _ ↦
      mul_nonneg (hμ.isProbDist.nonneg (sa.1, sHat))
        (Finset.sum_nonneg fun aHat _ ↦ (isProbDist_virtualActionDist hπ sHat).nonneg aHat)
  · have htot := sum_ftvaRealJointDist_mul π sel μ (fun _ ↦ 1)
    simp_rw [mul_one, (isProbDist_virtualActionDist hπ _).sum_eq_one, mul_one,
      hμ.isProbDist.sum_eq_one] at htot
    exact htot
  · rw [ftvaRealJointDist_apply] at hpos
    by_contra hne
    have h0 :
        ∑ sHat : Fin N → S,
            μ (sa.1, sHat) *
              ∑ aHat : Fin N → Fin 2 with sel sa.1 sHat aHat = sa.2,
                virtualActionDist π sHat aHat = 0 := by
      refine Finset.sum_eq_zero fun sHat _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun aHat haHat ↦ ?_)
      have hbud := (hsel sa.1 sHat aHat).1
      rw [(Finset.mem_filter.mp haHat).2] at hbud
      exact (hne hbud).elim
    linarith
  · have hLHS :
        ∑ s' : S, ∑ a : Fin 2,
            armMarginal (ftvaRealJointDist π sel μ) k (s', a) * G s' a u =
          ∑ ssHat : (Fin N → S) × (Fin N → S),
            μ ssHat *
              ∑ aHat : Fin N → Fin 2,
                virtualActionDist π ssHat.2 aHat *
                  G (ssHat.1 k) (sel ssHat.1 ssHat.2 aHat k) u := by
      calc ∑ s' : S, ∑ a : Fin 2,
              armMarginal (ftvaRealJointDist π sel μ) k (s', a) * G s' a u
          = ∑ s' : S, ∑ a : Fin 2,
              G s' a u * armMarginal (ftvaRealJointDist π sel μ) k (s', a) :=
            Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2),
              ftvaRealJointDist π sel μ x * G (x.1 k) (x.2 k) u :=
            sum_mul_armMarginal (ftvaRealJointDist π sel μ) (fun s' a ↦ G s' a u) k
        _ = _ := sum_ftvaRealJointDist_mul π sel μ (fun x ↦ G (x.1 k) (x.2 k) u)
    rw [hLHS]
    have hstat_u :
        ∑ ssHat' : (Fin N → S) × (Fin N → S),
            (μ ᵥ* ftvaCTGenerator G π sel) ssHat' *
              (if ssHat'.1 k = u then (1 : ℝ) else 0) = 0 := by
      simp [hμ.vecMul_ftvaCTGenerator_eq_zero]
    simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul] at hstat_u
    rw [Finset.sum_comm] at hstat_u
    have hstep (ssHat : (Fin N → S) × (Fin N → S)) :
        ∑ ssHat' : (Fin N → S) × (Fin N → S),
            μ ssHat * ftvaCTGenerator G π sel ssHat ssHat' *
              (if ssHat'.1 k = u then (1 : ℝ) else 0) =
          μ ssHat *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π ssHat.2 aHat *
                G (ssHat.1 k) (sel ssHat.1 ssHat.2 aHat k) u := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [ftvaCTGenerator_apply, Finset.sum_mul, mul_assoc]
      rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
      refine Finset.sum_congr rfl fun aHat _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [sum_ftvaCTCoupledStateGenerator_coord hG k ssHat.1
        (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat (fun u' _ ↦ if u' = u then 1 else 0)]
      simp_rw [← Finset.sum_mul, sum_virtual_ctCoupledArmGenerator_eq hG, mul_boole,
        Finset.sum_ite_eq', Finset.mem_univ]
      simp only [ite_eq_left_iff]
      exact fun h ↦ (h True.intro).elim
    simp_rw [hstep] at hstat_u
    exact hstat_u
end FTVACTStationaryDist

end Papers.arxiv_2306_00196
