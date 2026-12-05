module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03113.Basic
public import Papers.arxiv_2301_03113.SplittingOperators
public import Papers.arxiv_2301_03113.NonAccelerated
public import Papers.arxiv_2301_03113.AcceleratedKey
public import Papers.arxiv_2301_03113.AcceleratedRates
public import Papers.arxiv_2301_03113.AcceleratedAlmostSure
public import Papers.arxiv_2301_03113.FedOG
public import Papers.arxiv_2301_03113.AcFedDR

/-!
# Non-Vacuity Witnesses, Separations, and Verified Errata Counterexamples

This module provides:
1. **Joint intended-domain non-vacuity witnesses** on concrete two-block Euclidean spaces
   (`PiLp 2 (fun _ : Fin 2 ↦ ℝ)`) equipped with the canonical `MeasureTheory.Measure.infinitePi`
   block-sampling space `blockSamplingMeasure`, demonstrating that all hypotheses of the four
   headline convergence theorems — non-accelerated RCOG (`rcog_convergence_globalLipschitz`),
   accelerated ARCOG (`arcog_rate_residual_bigO`,
   `arcog_almost_sure_convergence_of_blockCocoercive`), Federated Optimistic Gradient
   (`fedOG_convergence`), and Accelerated Federated Douglas-Rachford
   (`acFedDR_rate_residual_bigO`, `acFedDR_ae_tendsto_zeroSet`) — are jointly inhabited on
   non-degenerate multi-block problems (with distinct block Lipschitz/cocoercivity constants or
   distinct local user operators $A_0 \ne A_1$).
2. **Strict separations** on $\mathbb{R}^2$ (`separation_globalLipschitz_not_blockLipschitz`,
   `separation_cocoercive_not_blockCocoercive`) confirming that global Lipschitz continuity and
   weighted cocoercivity (`ARBC_Method_AcceptedVersion.tex`, Sections 3–4, lines 566 and 733) are
   strictly weaker than their block-coordinate-wise counterparts for $n \ge 2$.
3. **Compiling counterexamples on genuine carriers** substantiating every mathematical discrepancy
   in `ARBC_Method_AcceptedVersion.tex` (`arXiv:2301.03113v5`,
   DOI `10.1287/moor.2024.0414`) documented in `Papers/arxiv_2301_03113/README.md`
   (`## Formalization Notes`):
   - `erratum1_fbfs_zero_set_counterexample`, `erratum1_fbfs_weakMinty_counterexample`:
      (lines 1884–1898) without $\lambda L < 1$ / $\lambda L \le 1$.
   - `erratum_remark2_sublinear_nu_exponent`:  (line 710) when $0 < \nu < 1$,
     where $\psi_{\min} = L_{\max}^{2\nu - 2} / (16 S_\nu^2) < L_{\min}^{2\nu - 2} / (16 S_\nu^2)$
     requires $L_{\max}^{\nu - 1}$ instead of $L_{\min}^{\nu - 1}$ in the denominator.
   - `erratum_arcog_theta0_tau1_zero`:  (line 875),
      (line 791), and  (line 1488), where
     $\theta_0 = 0$ yields $\tau_1 = 0$ and division by zero at $k = 0$.
   - `erratum5_fedWeakMinty_coordwise_vacuous`:  (line 1373) writing the un-summed
     per-coordinate inequality $\langle u_i + s_i, x_i - x^\star \rangle \ge
     -\rho \|u_i + s_i\|^2$ for all $i \in [n]$, which fails for every operator on $n \ge 2$
     blocks over a non-zero Hilbert space.
   - `erratum6_acFedDR_uncorrected_init_counterexample`:  (line 1476) initializing
     $\bar{z}^0 = 0$ and $\hat{u}^0 = u^0$.
   - `erratum7_acFedDR_distinct_uStar_counterexample`:
     (lines 1520–1534) substituting $n\|u^0 - u^\star\|^2$ for $\sum_i \|u^0 - u_i^\star\|^2$
     despite $u_0^\star \ne u_1^\star$ for distinct $A_0 \ne A_1$.

## Main declarations

- `uniformTwo`, `uniformTwo_pos`, `uniformTwo_sum`, `diagOpTwo`, `diagOpTwo_zero`
- `witness_rcog_convergence`, `witness_arcog_convergence`, `witness_fedOG_convergence`,
  `witness_acFedDR_convergence`
- `erratum1_fbfs_zero_set_counterexample`, `erratum1_fbfs_weakMinty_counterexample`
- `separation_globalLipschitz_not_blockLipschitz`, `separation_cocoercive_not_blockCocoercive`
- `erratum_remark2_sublinear_nu_exponent`, `erratum_arcog_theta0_tau1_zero`
- `erratum5_fedWeakMinty_coordwise_vacuous`, `erratum6_acFedDR_uncorrected_init_counterexample`,
  `erratum7_acFedDR_distinct_uStar_counterexample`
-/

public section

namespace Papers.arxiv_2301_03113

open MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace MeasureTheory

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Uniform probability distribution $p = (1/2, 1/2)$ on two blocks. -/
noncomputable def uniformTwo : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)

/-- Positivity of `uniformTwo` on every block. -/
theorem uniformTwo_pos : ∀ i : Fin 2, 0 < uniformTwo i := fun _ ↦ by
  dsimp only [uniformTwo]; norm_num

/-- Total mass of `uniformTwo` equals $1$. -/
theorem uniformTwo_sum : ∑ i : Fin 2, uniformTwo i = 1 := by
  simp [uniformTwo]

/-- Two-block diagonal operator $G(x_0, x_1) = (x_0 - 1, 2 x_1 + 2)$ on
`PiLp 2 (fun _ : Fin 2 ↦ ℝ)` with distinct block constants. -/
noncomputable def diagOpTwo (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 - 1 else 2 * x 1 + 2)

/-- Unique zero of `diagOpTwo` at $(1, -1)$. -/
theorem diagOpTwo_zero :
    diagOpTwo (WithLp.toLp 2 ![1, -1]) = 0 := by
  ext i
  fin_cases i <;> simp [diagOpTwo]

private lemma isBlockLipschitz_diagOpTwo :
    IsBlockLipschitz diagOpTwo ![1, 2] := by
  rw [isBlockLipschitz_iff]
  intro x y i
  fin_cases i
  · change ‖diagOpTwo x 0 - diagOpTwo y 0‖ ≤ (![1, 2] : Fin 2 → ℝ) 0 * ‖x 0 - y 0‖
    simp only [diagOpTwo, ↓reduceIte, Matrix.cons_val_zero, one_mul, Real.norm_eq_abs]
    have h : x 0 - 1 - (y 0 - 1) = x 0 - y 0 := by ring
    rw [h]
  · change ‖diagOpTwo x 1 - diagOpTwo y 1‖ ≤ (![1, 2] : Fin 2 → ℝ) 1 * ‖x 1 - y 1‖
    simp only [diagOpTwo, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
    have h : 2 * x 1 + 2 - (2 * y 1 + 2) = 2 * (x 1 - y 1) := by ring
    rw [h, abs_mul, abs_of_pos zero_lt_two]

private lemma isBlockCocoercive_diagOpTwo :
    IsBlockCocoercive diagOpTwo ![1, (1 / 2 : ℝ)] := by
  rw [isBlockCocoercive_iff]
  intro x y i
  fin_cases i
  · change (![1, (1 / 2 : ℝ)] : Fin 2 → ℝ) 0 * ‖diagOpTwo x 0 - diagOpTwo y 0‖ ^ 2 ≤
      ⟪diagOpTwo x 0 - diagOpTwo y 0, x 0 - y 0⟫_ℝ
    simp only [diagOpTwo, ↓reduceIte, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    have h : x 0 - 1 - (y 0 - 1) = x 0 - y 0 := by ring
    rw [h]
    nlinarith [sq_nonneg (x 0 - y 0)]
  · change (![1, (1 / 2 : ℝ)] : Fin 2 → ℝ) 1 * ‖diagOpTwo x 1 - diagOpTwo y 1‖ ^ 2 ≤
      ⟪diagOpTwo x 1 - diagOpTwo y 1, x 1 - y 1⟫_ℝ
    simp only [diagOpTwo, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    have h : 2 * x 1 + 2 - (2 * y 1 + 2) = 2 * (x 1 - y 1) := by ring
    rw [h]
    nlinarith [sq_nonneg (x 1 - y 1)]

private lemma isMaximalMonotone_affine_real (c : ℝ) :
    IsMaximalMonotone (ofFun (fun x : ℝ ↦ x + c)) := by
  rw [isMaximalMonotone_iff]
  refine ⟨?_, ?_⟩
  · rw [isSetMonotone_iff]
    intro x₁ y₁ x₂ y₂ h1 h2
    rw [mem_ofFun_iff] at h1 h2
    subst h1; subst h2
    simp only [RCLike.inner_apply, conj_trivial]
    have h : x₁ + c - (y₁ + c) = x₁ - y₁ := by ring
    rw [h]
    nlinarith [sq_nonneg (x₁ - y₁)]
  · intro x u hmono
    rw [mem_ofFun_iff]
    by_contra hne
    have h1 := hmono (y := x + (u - (x + c)) / 2) (v := x + (u - (x + c)) / 2 + c)
      (mem_ofFun_iff.mpr rfl)
    simp only [RCLike.inner_apply, conj_trivial] at h1
    have hsq : 0 < (u - (x + c)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have h2 : (u - (x + (u - (x + c)) / 2 + c)) * (x - (x + (u - (x + c)) / 2)) =
        -(u - (x + c)) ^ 2 / 4 := by ring
    linarith

private lemma isMaximalMonotone_zero_real :
    IsMaximalMonotone (ofFun (fun _ : ℝ ↦ (0 : ℝ))) := by
  rw [isMaximalMonotone_iff]
  refine ⟨?_, ?_⟩
  · rw [isSetMonotone_iff]
    intro x₁ y₁ x₂ y₂ h1 h2
    rw [mem_ofFun_iff] at h1 h2
    subst h1; subst h2
    simp
  · intro x u hmono
    rw [mem_ofFun_iff]
    by_contra hne
    have h1 := hmono (y := x + u) (v := 0) (mem_ofFun_iff.mpr rfl)
    simp only [RCLike.inner_apply, conj_trivial] at h1
    have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hne
    have h2 : (u - 0) * (x - (x + u)) = -(u ^ 2) := by ring
    linarith

private lemma isMaximalMonotone_id_real :
    IsMaximalMonotone (ofFun (fun x : ℝ ↦ x)) := by
  have h := isMaximalMonotone_affine_real 0
  simpa only [add_zero] using h

private lemma resolvent_zero_real {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    resolvent (ofFun (fun _ : ℝ ↦ (0 : ℝ))) lam x = x := by
  symm
  rw [isMaximalMonotone_zero_real.eq_resolvent_iff hlam]
  refine ⟨0, rfl, ?_⟩
  simp

private lemma resolvent_affine_real {c β : ℝ} (hβ : 0 < β) (x : ℝ) :
    resolvent (ofFun (fun y : ℝ ↦ y + c)) β x = (x - β * c) / (1 + β) := by
  symm
  rw [(isMaximalMonotone_affine_real c).eq_resolvent_iff hβ]
  refine ⟨(x - β * c) / (1 + β) + c, rfl, ?_⟩
  have hden : 1 + β ≠ 0 := by linarith
  simp only [smul_eq_mul]
  field_simp [hden]
  ring

private lemma resolvent_id_real {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    resolvent (ofFun (fun y : ℝ ↦ y)) β x = x / (1 + β) := by
  have h := resolvent_affine_real (c := 0) hβ x
  simpa only [add_zero, mul_zero, sub_zero] using h

private lemma half_le_sqrt_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
  have := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using this

/-- Joint intended-domain non-vacuity witness for `rcog_convergence_globalLipschitz` on
`PiLp 2 (Fin 2 → ℝ)` with distinct block Lipschitz constants `(1, 2)` and the canonical
`infinitePi` sampling space. -/
theorem witness_rcog_convergence :
    ∃ (xStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (ω η γ : ℝ),
      0 < ω ∧ 0 < η ∧ 0 < γ ∧ γ < 1 ∧
      diagOpTwo xStar = 0 ∧
      0 < rcogPsi ω η γ 0 (rcogPMin uniformTwo) ∧
      ∀ K : ℕ,
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω' : ℕ → Fin 2,
              ‖diagOpTwo (rcogSeq diagOpTwo uniformTwo ω η γ 0 (fun j ↦ ω' j) k)‖ ^ 2
                ∂(blockSamplingMeasure uniformTwo) ≤
          5 * ‖(0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) - xStar‖ ^ 2 /
            (2 * rcogPsi ω η γ 0 (rcogPMin uniformTwo) * (K + 1 : ℝ)) := by
  let _hProb : MeasureTheory.IsProbabilityMeasure (blockSamplingMeasure uniformTwo) :=
    isProbabilityMeasure_blockSamplingMeasure (fun i ↦ (uniformTwo_pos i).le) uniformTwo_sum
  have hSamp := isBlockSampling_canonical uniformTwo_pos uniformTwo_sum
  have hLPos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hLMax : Finset.univ.sup' Finset.univ_nonempty (![1, 2] : Fin 2 → ℝ) = 2 := by
    obtain ⟨iMax, _, hiMax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (![1, 2] : Fin 2 → ℝ)
    refine le_antisymm ?_ ?_
    · rw [hiMax]; fin_cases iMax <;> norm_num
    · simp
  have hLipGlob : ∀ x y, ‖diagOpTwo x - diagOpTwo y‖ ≤ 2 * ‖x - y‖ := fun x y ↦
    (isBlockLipschitz_diagOpTwo.norm_sub_le_max (fun i ↦ (hLPos i).le) x y).trans_eq
      (by rw [hLMax])
  have hWM : IsWeakMinty diagOpTwo (WithLp.toLp 2 ![1, -1]) 0 := by
    rw [isWeakMinty_iff]
    intro x
    rw [neg_zero, zero_mul, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [diagOpTwo, PiLp.sub_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 + 1)]
  have hρLow : max (0 : ℝ) 0 / 1 < (1 / 10 : ℝ) := by norm_num
  have hγHigh : (1 / 10 : ℝ) ≤ Real.sqrt (rcogPMin uniformTwo) / (2 * 1 * 2) := by
    have hpMin : rcogPMin uniformTwo = (1 / 2 : ℝ) := rcogPMin_const _
    rw [hpMin, le_div_iff₀ (by norm_num)]
    linarith [half_le_sqrt_half]
  have hηLow : (1 / 10 : ℝ) < (11 / 100 : ℝ) := by norm_num
  have hηHigh : (11 / 100 : ℝ) <
      (1 / 10 : ℝ) + ((1 : ℝ) * (1 / 10) - 0) * rcogPMin uniformTwo / (2 * 1) := by
    have hpMin : rcogPMin uniformTwo = (1 / 2 : ℝ) := rcogPMin_const _
    rw [hpMin]; norm_num
  have hConv := rcog_convergence_globalLipschitz hSamp diagOpTwo_zero hLipGlob two_pos hWM
    zero_lt_one hρLow hγHigh hηLow hηHigh 0
  exact ⟨WithLp.toLp 2 ![1, -1], 1, 11 / 100, 1 / 10, zero_lt_one, by norm_num, by norm_num,
    by norm_num, diagOpTwo_zero, hConv.1, hConv.2.2⟩

/-- Joint intended-domain non-vacuity witness for the accelerated ARCOG convergence theorem
(both $\mathcal{O}(1/k^2)$ expectation rate and almost-sure convergence to `zer(G)`) on
`PiLp 2 (Fin 2 → ℝ)` with distinct cocoercivity constants `(1, 1/2)`. -/
theorem witness_arcog_convergence :
    ∃ (xStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (ω ν : ℝ),
      0 < ω ∧ 3 < ν ∧
      diagOpTwo xStar = 0 ∧
      (∀ k : ℕ,
        ∫ ω' : ℕ → Fin 2,
          ‖diagOpTwo (arcogSeq diagOpTwo uniformTwo ω (arcogTheta ν) (arcogEta ν)
            (arcogTheta ν) 0 (fun j ↦ ω' j) k)‖ ^ 2
            ∂(blockSamplingMeasure uniformTwo) ≤
          8 * (arcogC0 uniformTwo ![1, 1 / 2] ![1, 1 / 2] ω ν +
            2 * ω * arcogC2 uniformTwo ![1, 1 / 2] ![1, 1 / 2] ω ν) /
            (ω ^ 2 * ((k : ℝ) + ν) ^ 2) *
            ‖(0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) - xStar‖ ^ 2) ∧
      (∀ᵐ ω' : ℕ → Fin 2 ∂(blockSamplingMeasure uniformTwo),
        ∃ z : PiLp 2 (fun _ : Fin 2 ↦ ℝ), diagOpTwo z = 0 ∧
          Filter.Tendsto
            (fun k ↦ arcogSeq diagOpTwo uniformTwo ω (arcogTheta ν) (arcogEta ν)
              (arcogTheta ν) 0 (fun j ↦ ω' j) k)
            Filter.atTop (nhds z)) := by
  let _hProb : MeasureTheory.IsProbabilityMeasure (blockSamplingMeasure uniformTwo) :=
    isProbabilityMeasure_blockSamplingMeasure (fun i ↦ (uniformTwo_pos i).le) uniformTwo_sum
  have hSamp := isBlockSampling_canonical uniformTwo_pos uniformTwo_sum
  have hβPos : ∀ i : Fin 2, 0 < (![1, (1 / 2 : ℝ)] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hωβ : ∀ i : Fin 2, (1 / 4 : ℝ) < 2 * (![1, (1 / 2 : ℝ)] : Fin 2 → ℝ) i * uniformTwo i := by
    intro i; fin_cases i <;> simp [uniformTwo] <;> norm_num
  have hRate := fun k ↦ arcog_rate_residual_bigO (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) hSamp
    isBlockCocoercive_diagOpTwo.isWeightedCocoercive diagOpTwo_zero hβPos (fun _ ↦ le_rfl)
    (show (3 : ℝ) < 4 by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) hωβ k
  have hAS := (arcog_almost_sure_convergence_of_blockCocoercive (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ))
    hSamp isBlockCocoercive_diagOpTwo diagOpTwo_zero hβPos (fun _ ↦ le_rfl)
    (show (3 : ℝ) < 4 by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) hωβ).2.2.2.2
  exact ⟨WithLp.toLp 2 ![1, -1], 1 / 4, 4, by norm_num, by norm_num, diagOpTwo_zero, hRate, hAS⟩

/-- Joint intended-domain non-vacuity witness for `fedOG_convergence` on a two-user finite-sum
inclusion with distinct affine operators $A_0(x) = x + 1$, $A_1(x) = x - 1$, $B \equiv 0$,
having unique solution $x^\star = 0$ and distinct local values $A_0(0) = 1 \ne -1 = A_1(0)$. -/
theorem witness_fedOG_convergence :
    let A : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x + 1 else x - 1
    let B : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
    ∃ (ω η γ lam : ℝ),
      0 < ω ∧ 0 < η ∧ 0 < γ ∧ γ < 1 ∧ 0 < lam ∧ lam < 1 ∧
      (0 : ℝ) ∈ zeroSet (finiteSumOp (fun i ↦ ofFun (A i)) B) ∧
      0 < rcogPsi ω η γ 0 (rcogPMin uniformTwo) ∧
      ∀ K : ℕ,
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω' : ℕ → Fin 2, (∑ i : Fin 2,
              ‖fedOGX A B uniformTwo ω η γ lam (1 : ℝ) (fun j ↦ ω' j) k i -
                fedOGUHat A B uniformTwo ω η γ lam (1 : ℝ) (fun j ↦ ω' j) k‖ ^ 2)
              ∂(blockSamplingMeasure uniformTwo) ≤
          5 * (2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2 /
            (2 * rcogPsi ω η γ 0 (rcogPMin uniformTwo) * (1 - 1 * lam) ^ 2 * (K + 1 : ℝ)) := by
  let A : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x + 1 else x - 1
  let B : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
  let _hProb : MeasureTheory.IsProbabilityMeasure (blockSamplingMeasure uniformTwo) :=
    isProbabilityMeasure_blockSamplingMeasure (fun i ↦ (uniformTwo_pos i).le) uniformTwo_sum
  have hSamp := isBlockSampling_canonical uniformTwo_pos uniformTwo_sum
  have hZero : (0 : ℝ) ∈ zeroSet (finiteSumOp (fun i ↦ ofFun (A i)) B) := by
    rw [mem_zeroSet_finiteSumOp_iff]
    refine ⟨![1, -1], 0, fun i ↦ ?_, rfl, ?_⟩
    · fin_cases i <;> simp [A, mem_ofFun_iff]
    · simp [Fin.sum_univ_two]
  have hA3 : IsFedWeakMinty A B 1 (1 / 16 : ℝ) 0 := by
    rw [isFedWeakMinty_iff]
    refine ⟨fun i x y ↦ ?_, isMaximalMonotone_zero_real, by norm_num, by norm_num, ?_⟩
    · fin_cases i
      · change ‖(x + 1) - (y + 1)‖ ≤ 1 * ‖x - y‖
        have hdiff : x + 1 - (y + 1) = x - y := by ring
        rw [hdiff, one_mul]
      · change ‖(x - 1) - (y - 1)‖ ≤ 1 * ‖x - y‖
        have hdiff : x - 1 - (y - 1) = x - y := by ring
        rw [hdiff, one_mul]
    · intro x u s hu0 hui hs
      rw [mem_opAdd_iff] at hu0
      obtain ⟨a0, ha0, b0, hb0, hu0eq⟩ := hu0
      rw [mem_ofFun_iff] at ha0
      rw [mem_opSmul_iff] at hb0
      obtain ⟨b0', hb0', rfl⟩ := hb0
      rw [mem_ofFun_iff] at hb0'
      subst hb0'
      have hu0val : u 0 = x + 1 := by
        rw [← hu0eq, ha0]; simp [A]
      have hu1val : u 1 = x - 1 := by
        have h1 := hui 1 (by decide)
        simp only [A, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte] at h1
        exact h1
      have hs01 : s 0 + s 1 = 0 := by simpa [Fin.sum_univ_two] using hs
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hu0val, hu1val, sub_zero, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      have hId : (x + 1 + s 0) * x + (x - 1 + s 1) * x =
          2 * x ^ 2 + (s 0 + s 1) * x := by ring
      have hComm : x * (x + 1 + s 0) + x * (x - 1 + s 1) =
          (x + 1 + s 0) * x + (x - 1 + s 1) * x := by ring
      rw [hComm, hId, hs01, zero_mul, add_zero]
      nlinarith [sq_nonneg (x + 1 + s 0), sq_nonneg (x - 1 + s 1), sq_nonneg x]
  have hlamLow : fbfsLambdaMin 1 (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) := by
    rw [fbfsLambdaMin_def]
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 8 * 1 * (1 / 16 : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hlamHigh : (1 / 4 : ℝ) ≤ fbfsLambdaMax 1 (1 / 16 : ℝ) := by
    rw [fbfsLambdaMax_def]
    have hsqrt : (0 : ℝ) ≤ Real.sqrt (1 - 8 * 1 * (1 / 16 : ℝ)) := Real.sqrt_nonneg _
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hγPos : (0 : ℝ) < (1 / 20 : ℝ) := by norm_num
  have hγHigh : (1 / 20 : ℝ) ≤
      Real.sqrt (rcogPMin uniformTwo) /
        (2 * 1 * ((1 + (1 / 4 : ℝ) * 1) * (2 + (1 / 4 : ℝ) * 1))) := by
    have hpMin : rcogPMin uniformTwo = (1 / 2 : ℝ) := rcogPMin_const _
    have hsqrt := half_le_sqrt_half
    rw [hpMin, le_div_iff₀ (by norm_num)]
    linarith
  have hηLow : (1 / 20 : ℝ) < (11 / 200 : ℝ) := by norm_num
  have hηHigh : (11 / 200 : ℝ) < (1 / 20 : ℝ) * (1 + rcogPMin uniformTwo / 2) := by
    have hpMin : rcogPMin uniformTwo = (1 / 2 : ℝ) := rcogPMin_const _
    rw [hpMin]; norm_num
  have hConv := fedOG_convergence hSamp hZero hA3 zero_lt_one zero_lt_one hlamLow hlamHigh
    hγPos hγHigh hηLow hηHigh (1 : ℝ)
  exact ⟨1, 11 / 200, 1 / 20, 1 / 4, zero_lt_one, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hZero, hConv.1, hConv.2⟩

/-- Joint intended-domain non-vacuity witness for `acFedDR_rate_residual_bigO` and
`acFedDR_ae_tendsto_zeroSet` on the two-user maximally monotone inclusion
$A_0(x) = x + 1$, $A_1(x) = x - 1$, $B(x) = x$, whose Douglas-Rachford fixed point
$\mathbf{u}^\star = (-1, 1)$ has distinct blocks and maps via $J_B(\frac{1}{2}\sum u_i^\star)$
to the solution $x^\star = 0$. -/
theorem witness_acFedDR_convergence :
    let A : Fin 2 → ℝ → Set ℝ := fun i ↦ ofFun (fun x ↦ if i = 0 then x + 1 else x - 1)
    let B : ℝ → Set ℝ := ofFun (fun x ↦ x)
    ∃ (uStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (ω β ν : ℝ),
      0 < ω ∧ 0 < β ∧ 3 < ν ∧ (∀ i : Fin 2, ω < 2 * β * uniformTwo i) ∧
      fedDrOp A B β uStar = 0 ∧
      uStar 0 ≠ uStar 1 ∧
      (∀ k : ℕ,
        ∫ ω' : ℕ → Fin 2, (∑ i : Fin 2,
          ‖acFedDRUHat A B uniformTwo ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) (2 : ℝ)
              (fun j ↦ ω' j) k -
            resolvent (A i) β
              (2 • acFedDRUHat A B uniformTwo ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
                  (2 : ℝ) (fun j ↦ ω' j) k -
                acFedDRU A B uniformTwo ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) (2 : ℝ)
                  (fun j ↦ ω' j) k i)‖ ^ 2)
          ∂(blockSamplingMeasure uniformTwo) ≤
          8 * β ^ 2 *
              (arcogC0 uniformTwo (fun _ ↦ β) (fun _ ↦ β) ω ν +
                2 * ω * arcogC2 uniformTwo (fun _ ↦ β) (fun _ ↦ β) ω ν) /
              (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ∑ i : Fin 2, ‖(2 : ℝ) - uStar i‖ ^ 2) ∧
      (∀ᵐ ω' : ℕ → Fin 2 ∂(blockSamplingMeasure uniformTwo),
        ∃ xStar : ℝ, xStar ∈ zeroSet (finiteSumOp A B) ∧
          Filter.Tendsto
            (fun k ↦ acFedDRUHat A B uniformTwo ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
              (2 : ℝ) (fun j ↦ ω' j) k)
            Filter.atTop (nhds xStar)) := by
  let A : Fin 2 → ℝ → Set ℝ := fun i ↦ ofFun (fun x ↦ if i = 0 then x + 1 else x - 1)
  let B : ℝ → Set ℝ := ofFun (fun x ↦ x)
  let _hProb : MeasureTheory.IsProbabilityMeasure (blockSamplingMeasure uniformTwo) :=
    isProbabilityMeasure_blockSamplingMeasure (fun i ↦ (uniformTwo_pos i).le) uniformTwo_sum
  have hSamp := isBlockSampling_canonical uniformTwo_pos uniformTwo_sum
  have hA : ∀ i : Fin 2, IsMaximalMonotone (A i) := fun i ↦ by
    fin_cases i
    · simpa [A] using isMaximalMonotone_affine_real 1
    · simpa [A, sub_eq_add_neg] using isMaximalMonotone_affine_real (-1)
  have hB : IsMaximalMonotone B := isMaximalMonotone_id_real
  let uStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![-1, 1]
  have hA0 : A 0 = ofFun (fun x : ℝ ↦ x + 1) := by ext x y; simp [A]
  have hA1 : A 1 = ofFun (fun x : ℝ ↦ x + (-1)) := by ext x y; simp [A, sub_eq_add_neg]
  have huStar : fedDrOp A B 1 uStar = 0 := by
    ext i
    rw [fedDrOp_apply hA hB zero_lt_one uStar i]
    have havg : ((2 : ℕ) : ℝ)⁻¹ • ∑ j : Fin 2, uStar j = 0 := by
      simp [uStar, Fin.sum_univ_two]
    rw [havg, resolvent_id_real zero_lt_one]
    fin_cases i
    · change (1 : ℝ)⁻¹ • (0 / (1 + 1) - resolvent (A 0) 1 (2 • (0 / (1 + 1)) - uStar 0)) = 0
      rw [hA0, resolvent_affine_real zero_lt_one]
      simp [uStar]
    · change (1 : ℝ)⁻¹ • (0 / (1 + 1) - resolvent (A 1) 1 (2 • (0 / (1 + 1)) - uStar 1)) = 0
      rw [hA1, resolvent_affine_real zero_lt_one]
      simp [uStar]
  have hne : uStar 0 ≠ uStar 1 := by
    change (![-1, 1] : Fin 2 → ℝ) 0 ≠ (![-1, 1] : Fin 2 → ℝ) 1
    norm_num
  have hωβ : ∀ i : Fin 2, (1 / 2 : ℝ) < 2 * 1 * uniformTwo i := fun _ ↦ by
    simp [uniformTwo]; norm_num
  have hRate := fun k ↦ acFedDR_rate_residual_bigO hSamp hA hB huStar
    (show (3 : ℝ) < 4 by norm_num) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hωβ (2 : ℝ) k
  have hAS := acFedDR_ae_tendsto_zeroSet hSamp hA hB huStar
    (show (3 : ℝ) < 4 by norm_num) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hωβ (2 : ℝ)
  exact ⟨uStar, 1 / 2, 1, 4, by norm_num, zero_lt_one, by norm_num, hωβ, huStar, hne, hRate, hAS⟩

end NonVacuityWitnesses

/-! ### Strict Separations and Verified Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- **FBFS zero-set counterexample** (,
`ARBC_Method_AcceptedVersion.tex`, lines 1884–1898): without $\lambda L < 1$, $S^\lambda x = 0$
does not imply $x \in \mathrm{zer}(A + R)$. Take $H = \mathbb{R}$, $R = 0$ (maximally monotone),
$A(x) = x$ ($1$-Lipschitz, monotone so weak Minty holds with $\rho = 0$ at $x^\star = 0$), and
$\lambda = 1$: then $z = 1 - 1 = 0$ and $S^1(1) = (1 - 0) - 1(1 - 0) = 0$, even though
$1 \notin \mathrm{zer}(A + R) = \{0\}$. -/
theorem erratum1_fbfs_zero_set_counterexample :
    let A : ℝ → ℝ := fun x ↦ x
    let R : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
    IsMaximalMonotone R ∧
      (∀ x y : ℝ, ‖A x - A y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x u : ℝ, u ∈ opAdd (ofFun A) R x → -(0 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, x - 0⟫_ℝ) ∧
      fbfsOp A R 1 (1 : ℝ) = 0 ∧
      (1 : ℝ) ∉ zeroSet (opAdd (ofFun A) R) := by
  let A : ℝ → ℝ := fun x ↦ x
  let R : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
  refine ⟨isMaximalMonotone_zero_real, fun x y ↦ ?_, ?_, ?_, ?_⟩
  · simp only [one_mul, le_refl]
  · refine fun x₀ u hu ↦ ?_
    rw [mem_opAdd_iff] at hu
    obtain ⟨a, ha, r, hr, rfl⟩ := hu
    rw [mem_ofFun_iff] at ha hr
    subst ha; subst hr
    simp only [add_zero, sub_zero, neg_zero, zero_mul, RCLike.inner_apply, conj_trivial]
    exact mul_self_nonneg _
  · rw [fbfsOp_apply, resolvent_zero_real zero_lt_one]
    simp only [smul_eq_mul, one_mul]
    ring
  · rw [mem_zeroSet_iff, mem_opAdd_iff]
    rintro ⟨a, ha, r, hr, har⟩
    rw [mem_ofFun_iff] at ha hr
    subst ha; subst hr
    simp only [add_zero] at har
    exact one_ne_zero har

/-- **FBFS weak-Minty counterexample** (,
`ARBC_Method_AcceptedVersion.tex`, lines 1884–1898): without $\lambda L \le 1$, the
inner-product bound $\langle S^\lambda x, x - x^\star \rangle \ge \hat{\rho} \|S^\lambda x\|^2$
with $\hat{\rho} = \frac{1 - \lambda L}{(1 + \lambda L)^2} - \frac{\rho}{\lambda}$ fails. Take
$H = \mathbb{R}$, $R = 0$, $A(x) = 2x$ ($2$-Lipschitz, monotone so $\rho = 0$ at $x^\star = 0$),
and $\lambda = 1$ (so $\lambda L = 2 > 1$): then $S^1(1) = -2$, $\langle S^1(1), 1 \rangle = -2$,
while $\hat{\rho} \|S^1(1)\|^2 = -\frac{4}{9} > -2$. -/
theorem erratum1_fbfs_weakMinty_counterexample :
    let A : ℝ → ℝ := fun x ↦ 2 * x
    let R : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
    IsMaximalMonotone R ∧
      (∀ x y : ℝ, ‖A x - A y‖ ≤ 2 * ‖x - y‖) ∧
      (∀ x u : ℝ, u ∈ opAdd (ofFun A) R x → -(0 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, x - 0⟫_ℝ) ∧
      ⟪fbfsOp A R 1 (1 : ℝ), (1 : ℝ) - 0⟫_ℝ <
        ((1 - 1 * 2) / (1 + 1 * 2) ^ 2 - (0 : ℝ) / 1) * ‖fbfsOp A R 1 (1 : ℝ)‖ ^ 2 := by
  let A : ℝ → ℝ := fun x ↦ 2 * x
  let R : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
  refine ⟨isMaximalMonotone_zero_real, fun x y ↦ ?_, fun x u hu ↦ ?_, ?_⟩
  · simp only [Real.norm_eq_abs]
    have h : 2 * x - 2 * y = 2 * (x - y) := by ring
    rw [h, abs_mul, abs_of_pos zero_lt_two]
  · rw [mem_opAdd_iff] at hu
    obtain ⟨a, ha, r, hr, rfl⟩ := hu
    rw [mem_ofFun_iff] at ha hr
    subst ha; subst hr
    simp only [add_zero, sub_zero, neg_zero, zero_mul, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg x]
  · rw [fbfsOp_apply, resolvent_zero_real zero_lt_one]
    simp only [smul_eq_mul, one_mul, sub_zero, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    norm_num

/-- **Strict separation: global Lipschitz continuity does not imply `IsBlockLipschitz`**
(`ARBC_Method_AcceptedVersion.tex`, Section 3.1, line 566): while block-coordinate-wise Lipschitz
continuity implies global Lipschitz continuity (`IsBlockLipschitz.norm_sub_le_max`), the
converse fails for $n \ge 2$. The orthogonal swap $G(x_0, x_1) = (x_1, x_0)$ on $\mathbb{R}^2$ is
globally $1$-Lipschitz (an isometry), yet $\|[Gx]_0 - [Gy]_0\| = |x_1 - y_1|$ cannot be bounded
by $L_0 |x_0 - y_0|$. -/
theorem separation_globalLipschitz_not_blockLipschitz :
    let G : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
      fun x ↦ WithLp.toLp 2 ![x 1, x 0]
    (∀ x y, ‖G x - G y‖ ≤ 1 * ‖x - y‖) ∧ ¬ ∃ L : Fin 2 → ℝ, IsBlockLipschitz G L := by
  let G : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
    fun x ↦ WithLp.toLp 2 ![x 1, x 0]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · rw [one_mul]
    have hsq : ‖G x - G y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [G, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le
  · rintro ⟨L, hL⟩
    rw [isBlockLipschitz_iff] at hL
    have h0 := hL (WithLp.toLp 2 ![(0 : ℝ), 1]) (WithLp.toLp 2 ![(0 : ℝ), 0]) 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0

/-- **Strict separation: global / weighted cocoercivity does not imply `IsBlockCocoercive`**
(`ARBC_Method_AcceptedVersion.tex`, Section 4, line 733): as noted in the discussion following
Assumption A.2, summed weighted cocoercivity (`IsWeightedCocoercive`) is strictly weaker than
block-coordinate-wise cocoercivity (`IsBlockCocoercive`) for $n \ge 2$. The coupled symmetric
positive semidefinite map $G(x_0, x_1) = (x_0 + x_1, x_0 + x_1)$ on $\mathbb{R}^2$ is globally
$1/2$-cocoercive, yet for $x = (0, 1)$, $y = (0, 0)$ we have
$\langle [Gx]_0 - [Gy]_0, x_0 - y_0 \rangle = 0$ while $\|[Gx]_0 - [Gy]_0\|^2 = 1 > 0$. -/
theorem separation_cocoercive_not_blockCocoercive :
    let G : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1]
    IsCocoercive (1 / 2 : ℝ) G ∧
      ¬ ∃ β : Fin 2 → ℝ, (∀ i, 0 < β i) ∧ IsBlockCocoercive G β := by
  let G : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
    fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1]
  refine ⟨?_, ?_⟩
  · rw [isCocoercive_iff]
    intro x y
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith
  · rintro ⟨β, hβPos, hCoc⟩
    rw [isBlockCocoercive_iff] at hCoc
    have h0 := hCoc (WithLp.toLp 2 ![(0 : ℝ), 1]) (WithLp.toLp 2 ![(0 : ℝ), 0]) 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
    linarith [hβPos 0]

private lemma rcogBlockPsi_sigma_one_zero_aux {ι : Type*} {p L η γ : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i)
    (hγ : ∀ i, γ i = 4 / (4 + p i))
    (hη : ∀ i, η i = (4 + p i) * Real.sqrt (p i) / (8 * L i)) (i : ι) :
    rcogBlockPsi p η γ 0 (fun _ ↦ 1) i = p i ^ 2 / (16 * L i ^ 2) := by
  have hpi : 0 < p i := hp i
  have hLi : 0 < L i := hL i
  have h4p : (4 : ℝ) + p i ≠ 0 := by linarith
  have hsq : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt hpi.le
  rw [rcogBlockPsi_def, hγ i, hη i]
  have halg :
      2 * (4 / (4 + p i)) * ((4 + p i) * Real.sqrt (p i) / (8 * L i)) * (1 - 4 / (4 + p i)) *
          ((4 + p i) * Real.sqrt (p i) / (8 * L i) - (0 : ι → ℝ) i / (4 / (4 + p i)) -
            (4 + p i) * Real.sqrt (p i) / (8 * L i) * (1 + 1) * (1 - 4 / (4 + p i)) /
              (4 / (4 + p i) * p i)) =
        p i * Real.sqrt (p i) ^ 2 / (16 * L i ^ 2) := by
    simp only [Pi.zero_apply, zero_div, sub_zero]
    field_simp [h4p, hpi.ne', hLi.ne']
    ring
  rw [halg, hsq]
  ring

/-- **Remark 2 sublinear-$\nu$ extremum counterexample** (,
`ARBC_Method_AcceptedVersion.tex`, line 710): when $0 < \nu < 1$, Remark 2 states the denominator
$L_{\min}^{\nu - 1}$ for all $\nu \ne 1$, whereas $2\nu - 2 < 0$ causes
$\psi_i = L_i^{2\nu - 2} / (16 S_\nu^2)$ to be minimized at $L_{\max}$ rather than $L_{\min}$.
Taking $\nu = 1/2$, $L = (1, 4)$, and $p_i = L_i^\nu / S_\nu = (1/3, 2/3)$ gives
$L_{\min} = 1 < 4 = L_{\max}$,
$\psi_{\min} = L_{\max}^{2\nu - 2} / (16 S_\nu^2) = 1/576 < 1/144 =
L_{\min}^{2\nu - 2} / (16 S_\nu^2)$, and $L_{\max}^{\nu - 1} = 1/2 < 1 = L_{\min}^{\nu - 1}$
(inverse factor $(L_{\max}^{\nu - 1})^{-1} = 2 > 1 = (L_{\min}^{\nu - 1})^{-1}$), explaining why
`rcog_nonuniform_stepsize_rate` uses $L_{\max}^{\nu - 1}$ when $\nu < 1$. -/
theorem erratum_remark2_sublinear_nu_exponent :
    let ν : ℝ := 1 / 2
    let L : Fin 2 → ℝ := ![1, 4]
    let Sν : ℝ := ∑ j : Fin 2, L j ^ ν
    let p : Fin 2 → ℝ := fun i ↦ L i ^ ν / Sν
    let γ : Fin 2 → ℝ := fun i ↦ 4 / (4 + p i)
    let η : Fin 2 → ℝ := fun i ↦ (4 + p i) * Real.sqrt (p i) / (8 * L i)
    let LMin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
    let LMax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
    LMin = 1 ∧ LMax = 4 ∧ LMin < LMax ∧
      (∀ i, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧
      rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) = LMax ^ (2 * ν - 2) / (16 * Sν ^ 2) ∧
      LMax ^ (2 * ν - 2) / (16 * Sν ^ 2) < LMin ^ (2 * ν - 2) / (16 * Sν ^ 2) ∧
      LMax ^ (ν - 1) = 1 / 2 ∧ LMin ^ (ν - 1) = 1 ∧ LMax ^ (ν - 1) < LMin ^ (ν - 1) ∧
      (LMin ^ (ν - 1))⁻¹ = 1 ∧ (LMax ^ (ν - 1))⁻¹ = 2 ∧
      (LMin ^ (ν - 1))⁻¹ < (LMax ^ (ν - 1))⁻¹ := by
  let ν : ℝ := 1 / 2
  let L : Fin 2 → ℝ := ![1, 4]
  let Sν : ℝ := ∑ j : Fin 2, L j ^ ν
  let p : Fin 2 → ℝ := fun i ↦ L i ^ ν / Sν
  let γ : Fin 2 → ℝ := fun i ↦ 4 / (4 + p i)
  let η : Fin 2 → ℝ := fun i ↦ (4 + p i) * Real.sqrt (p i) / (8 * L i)
  let LMin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  let LMax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hSν : Sν = 3 := by
    dsimp only [Sν]
    rw [Fin.sum_univ_two]
    simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, ν, Real.one_rpow, h4half]
    norm_num
  have hLPos : ∀ i : Fin 2, 0 < L i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hp0 : p 0 = 1 / 3 := by
    dsimp only [p]
    simp only [L, Matrix.cons_val_zero, ν, Real.one_rpow, hSν]
  have hp1 : p 1 = 2 / 3 := by
    dsimp only [p]
    simp only [L, Matrix.cons_val_one, Matrix.cons_val_zero, ν, h4half, hSν]
  have hpPos : ∀ i : Fin 2, 0 < p i := fun i ↦ by
    fin_cases i <;> [simp [hp0]; simp [hp1]]
  have hpSum : ∑ i : Fin 2, p i = 1 := by
    rw [Fin.sum_univ_two, hp0, hp1]
    norm_num
  have hLMin : LMin = 1 := le_antisymm
    ((Finset.inf'_le L (Finset.mem_univ 0)).trans_eq (by simp [L]))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [L])
  have hLMax : LMax = 4 := by
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty L
    refine le_antisymm ?_ ?_
    · dsimp only [LMax]; rw [hiMax]; fin_cases iMax <;> norm_num [L]
    · simp [L, LMax]
  have hψ0 : rcogBlockPsi p η γ 0 (fun _ ↦ 1) 0 = 1 / 144 := by
    rw [rcogBlockPsi_sigma_one_zero_aux hpPos hLPos (fun _ ↦ rfl) (fun _ ↦ rfl) 0, hp0]
    simp only [L, Matrix.cons_val_zero]
    norm_num
  have hψ1 : rcogBlockPsi p η γ 0 (fun _ ↦ 1) 1 = 1 / 576 := by
    rw [rcogBlockPsi_sigma_one_zero_aux hpPos hLPos (fun _ ↦ rfl) (fun _ ↦ rfl) 1, hp1]
    simp only [L, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hψMin : rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) = 1 / 576 := by
    rw [rcogBlockPsiMin_def]
    refine le_antisymm
      ((Finset.inf'_le (rcogBlockPsi p η γ 0 (fun _ ↦ 1)) (Finset.mem_univ (1 : Fin 2))).trans_eq
        hψ1) ?_
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · dsimp; rw [hψ0]; norm_num
    · dsimp; rw [hψ1]
  have h4sq : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
  have h4exp2 : (4 : ℝ) ^ (2 * ν - 2) = 1 / 4 := by
    have hsub : (2 : ℝ) * ν - 2 = (1 : ℝ) - (2 : ℝ) := by dsimp only [ν]; norm_num
    rw [hsub, Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one, h4sq]
    norm_num
  have h4exp1 : (4 : ℝ) ^ (ν - 1) = 1 / 2 := by
    have hsub : ν - 1 = (1 / 2 : ℝ) - 1 := by dsimp only [ν]
    rw [hsub, Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one, h4half]
    norm_num
  have h1exp2 : (1 : ℝ) ^ (2 * ν - 2) = 1 := Real.one_rpow _
  have h1exp1 : (1 : ℝ) ^ (ν - 1) = 1 := Real.one_rpow _
  dsimp only [LMin, LMax, Sν, ν, L] at hLMin hLMax hSν h4exp2 h4exp1 h1exp2 h1exp1
  refine ⟨hLMin, hLMax, by rw [hLMin, hLMax]; norm_num, hpPos, hpSum, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hψMin, hLMax, hSν, h4exp2]; norm_num
  · rw [hLMax, hLMin, hSν, h4exp2, h1exp2]; norm_num
  · rw [hLMax, h4exp1]
  · rw [hLMin, h1exp1]
  · rw [hLMax, hLMin, h4exp1, h1exp1]; norm_num
  · rw [hLMin, h1exp1]; norm_num
  · rw [hLMax, h4exp1]; norm_num
  · rw [hLMin, hLMax, h1exp1, h4exp1]; norm_num

/-- **Practical-variant / `AcFedDR` zero-denominator counterexample**
(, line 875; , line 791;
, line 1488 of `ARBC_Method_AcceptedVersion.tex`): for any $r > 2$, the source
schedule $\theta_k = \frac{k}{k + r + 2}$ yields $\theta_0 = 0$ and hence
$\tau_1 = \tau_0 \theta_0 = 0$, causing division by zero at $k = 0$ in
$\frac{\eta_0}{p_{i_0}\tau_1}$ for the practical variant and `AcFedDR`. By contrast, the shifted
schedule `arcogTheta ν` satisfies $0 < \theta_k$ and $0 < \tau_k$ for all $\nu > 0$ and
$k \in \mathbb{N}$. -/
theorem erratum_arcog_theta0_tau1_zero {r : ℝ} (hr : 2 < r) :
    let θSrc : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + r + 2)
    (∀ k : ℕ, 0 < (k : ℝ) + r + 2) ∧
      θSrc 0 = 0 ∧
      tauSeq θSrc 1 = 0 ∧
      (∀ {ν : ℝ}, 0 < ν → ∀ k : ℕ, 0 < arcogTheta ν k ∧ 0 < tauSeq (arcogTheta ν) k) := by
  let θSrc : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + r + 2)
  have hden : ∀ k : ℕ, 0 < (k : ℝ) + r + 2 := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hθ0 : θSrc 0 = 0 := by simp [θSrc]
  have hτ1 : tauSeq θSrc 1 = 0 := by
    rw [tauSeq_succ, tauSeq_zero, hθ0, mul_zero]
  refine ⟨hden, hθ0, hτ1, fun {ν} hν k ↦ ⟨arcogTheta_pos hν k, ?_⟩⟩
  induction k with
  | zero => simp [tauSeq_zero]
  | succ m ih =>
    rw [tauSeq_succ]
    exact mul_pos ih (arcogTheta_pos hν m)

/-- **Federated weak Minty coordinatewise counterexample** (,
`ARBC_Method_AcceptedVersion.tex`, line 1373): on any non-zero Hilbert space (here $H = \mathbb{R}$)
with $n = 2$ users, the literal per-coordinate inequality of Assumption A.3 — requiring
$\langle u_i + s_i, x_i - x^\star \rangle \ge -\rho \|u_i + s_i\|^2$ for every block
$i \in \{0, 1\}$, every $(x_0, u_0) \in \mathrm{gra}(A_0 + 2B)$, $(x_1, u_1) \in \mathrm{gra}(A_1)$,
and every $(s_0, s_1)$ with $s_0 + s_1 = 0$ — fails even for the trivial strongly monotone linear
operators $A_0(x) = A_1(x) = x$, $B = 0$, $x^\star = 0$, and every $\rho > 0$. -/
theorem erratum5_fedWeakMinty_coordwise_vacuous (ρ : ℝ) (hρ : 0 < ρ) :
    let A : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let B : ℝ → Set ℝ := ofFun (fun _ ↦ 0)
    ¬ (∀ (x u s : Fin 2 → ℝ),
        u 0 ∈ opAdd (ofFun (A 0)) (opSmul (2 : ℝ) B) (x 0) →
        (∀ i : Fin 2, i ≠ 0 → u i = A i (x i)) →
        ∑ i : Fin 2, s i = 0 →
        ∀ i : Fin 2, -ρ * ‖u i + s i‖ ^ 2 ≤ ⟪u i + s i, x i - 0⟫_ℝ) := by
  intro A B h
  let α : ℝ := 1 / (2 * ρ)
  have hα : 0 < α := by positivity
  let x : Fin 2 → ℝ := ![1, 0]
  let u : Fin 2 → ℝ := ![1, 0]
  let s : Fin 2 → ℝ := ![-(1 + α), 1 + α]
  have hu0 : u 0 ∈ opAdd (ofFun (A 0)) (opSmul (2 : ℝ) B) (x 0) := by
    rw [mem_opAdd_iff]
    refine ⟨1, rfl, 0, ?_, by simp [u]⟩
    rw [mem_opSmul_iff]
    exact ⟨0, rfl, by simp⟩
  have hui : ∀ i : Fin 2, i ≠ 0 → u i = A i (x i) := fun i hi ↦ by
    fin_cases i
    · exact absurd rfl hi
    · rfl
  have hs : ∑ i : Fin 2, s i = 0 := by simp [s, Fin.sum_univ_two]
  have h0 := h x u s hu0 hui hs 0
  simp only [x, u, s, Matrix.cons_val_zero, sub_zero, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs] at h0
  have hval : (1 : ℝ) + -(1 + α) = -α := by ring
  rw [hval] at h0
  have hprod : ρ * α = 1 / 2 := by
    dsimp only [α]
    field_simp [hρ.ne']
  nlinarith

/-- **`AcFedDR` server initialization counterexample** (,
`ARBC_Method_AcceptedVersion.tex`, line 1476): initializing the server at $\bar{z}^0 = 0$ and
$\hat{u}^0 = u^0$ instead of $\bar{z}^0 = u^0$ and $\hat{u}^0 = J_{\beta B}(u^0)$ violates both
server invariants $\bar{z}^0 = \frac{1}{n}\sum_i z_i^0$ and
$\hat{u}^0 = J_{\beta B}(\frac{1}{n}\sum_i u_i^0)$ already at $k = 0$ (for $B(x) = x$,
$\beta = 1$, $u^0 = 2$). -/
theorem erratum6_acFedDR_uncorrected_init_counterexample :
    let B : ℝ → Set ℝ := ofFun (fun x ↦ x)
    let u₀ : ℝ := 2
    let zBarWrong₀ : ℝ := 0
    let zBarRight₀ : ℝ := (2 : ℝ)⁻¹ • ∑ _i : Fin 2, u₀
    let uHatWrong₀ : ℝ := u₀
    let uHatRight₀ : ℝ := resolvent B 1 zBarRight₀
    zBarWrong₀ ≠ zBarRight₀ ∧ uHatWrong₀ ≠ uHatRight₀ := by
  have hz : (0 : ℝ) ≠ (2 : ℝ)⁻¹ • ∑ _i : Fin 2, (2 : ℝ) := by
    simp
  refine ⟨hz, ?_⟩
  have havg : (2 : ℝ)⁻¹ • ∑ _i : Fin 2, (2 : ℝ) = 2 := by simp
  rw [havg, resolvent_id_real zero_lt_one]
  norm_num

/-- **Non-constant `AcFedDR` fixed-point counterexample** (,
`ARBC_Method_AcceptedVersion.tex`, lines 1520–1534): for distinct local operators
$A_0(x) = x + 1$, $A_1(x) = x - 1$, $B(x) = x$ ($\beta = 1$), the unique root
$\mathbf{u}^\star \in \mathrm{zer}(\mathbf{G}^1)$ is $(-1, 1)$, which is not a constant vector
$[u^\star, u^\star]$; starting from $u^0 = x^\star = 0$, the bound $n \|u^0 - x^\star\|^2 = 0$ is
strictly smaller than $\|\mathbf{u}^0 - \mathbf{u}^\star\|^2 = \sum_i \|u^0 - u_i^\star\|^2 = 2$
and is directly violated by the strictly positive $k = 0$ residual term on `acFedDRRec`. -/
theorem erratum7_acFedDR_distinct_uStar_counterexample :
    let A : Fin 2 → ℝ → Set ℝ := fun i ↦ ofFun (fun x ↦ if i = 0 then x + 1 else x - 1)
    let B : ℝ → Set ℝ := ofFun (fun x ↦ x)
    let uStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![-1, 1]
    fedDrOp A B 1 uStar = 0 ∧
      (∀ v : PiLp 2 (fun _ : Fin 2 ↦ ℝ), fedDrOp A B 1 v = 0 → v 0 ≠ v 1) ∧
      (0 : ℝ) ∈ zeroSet (finiteSumOp A B) ∧
      (2 : ℝ) * ‖(0 : ℝ) - 0‖ ^ 2 < ∑ i : Fin 2, ‖(0 : ℝ) - uStar i‖ ^ 2 ∧
      0 < ∑ i : Fin 2,
        ‖resolvent B 1 0 - resolvent (A i) 1 (2 • resolvent B 1 0 - 0)‖ ^ 2 := by
  let A : Fin 2 → ℝ → Set ℝ := fun i ↦ ofFun (fun x ↦ if i = 0 then x + 1 else x - 1)
  let B : ℝ → Set ℝ := ofFun (fun x ↦ x)
  let uStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![-1, 1]
  have hA : ∀ i : Fin 2, IsMaximalMonotone (A i) := fun i ↦ by
    fin_cases i
    · simpa [A] using isMaximalMonotone_affine_real 1
    · simpa [A, sub_eq_add_neg] using isMaximalMonotone_affine_real (-1)
  have hB : IsMaximalMonotone B := isMaximalMonotone_id_real
  have hA0 : A 0 = ofFun (fun x : ℝ ↦ x + 1) := by ext x y; simp [A]
  have hA1 : A 1 = ofFun (fun x : ℝ ↦ x + (-1)) := by ext x y; simp [A, sub_eq_add_neg]
  have huStar : fedDrOp A B 1 uStar = 0 := by
    ext i
    rw [fedDrOp_apply hA hB zero_lt_one uStar i]
    have havg : ((2 : ℕ) : ℝ)⁻¹ • ∑ j : Fin 2, uStar j = 0 := by
      simp [uStar, Fin.sum_univ_two]
    rw [havg, resolvent_id_real zero_lt_one]
    fin_cases i
    · change (1 : ℝ)⁻¹ • (0 / (1 + 1) - resolvent (A 0) 1 (2 • (0 / (1 + 1)) - uStar 0)) = 0
      rw [hA0, resolvent_affine_real zero_lt_one]
      simp [uStar]
    · change (1 : ℝ)⁻¹ • (0 / (1 + 1) - resolvent (A 1) 1 (2 • (0 / (1 + 1)) - uStar 1)) = 0
      rw [hA1, resolvent_affine_real zero_lt_one]
      simp [uStar]
  refine ⟨huStar, ?_, ?_, ?_, ?_⟩
  · intro v hv hEq
    have h0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h1 := congrFun (congrArg WithLp.ofLp hv) 1
    rw [fedDrOp_apply hA hB zero_lt_one v 0, PiLp.zero_apply, inv_one, one_smul, hA0,
      resolvent_affine_real zero_lt_one] at h0
    rw [fedDrOp_apply hA hB zero_lt_one v 1, PiLp.zero_apply, inv_one, one_smul, hA1,
      resolvent_affine_real zero_lt_one] at h1
    set uHat := resolvent B 1 (((2 : ℕ) : ℝ)⁻¹ • ∑ j : Fin 2, v j)
    linarith
  · rw [mem_zeroSet_finiteSumOp_iff]
    refine ⟨![1, -1], 0, fun i ↦ ?_, rfl, ?_⟩
    · fin_cases i <;> simp [mem_ofFun_iff]
    · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two, resolvent_id_real zero_lt_one]
    change 0 < ‖(0 : ℝ) / (1 + 1) - resolvent (A 0) 1 (2 • ((0 : ℝ) / (1 + 1)) - 0)‖ ^ 2 +
      ‖(0 : ℝ) / (1 + 1) - resolvent (A 1) 1 (2 • ((0 : ℝ) / (1 + 1)) - 0)‖ ^ 2
    rw [hA0, hA1, resolvent_affine_real zero_lt_one, resolvent_affine_real zero_lt_one]
    norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2301_03113
