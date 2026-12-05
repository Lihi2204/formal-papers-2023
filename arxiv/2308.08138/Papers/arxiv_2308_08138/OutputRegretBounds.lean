module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.OutputFeedback
public import Papers.arxiv_2308_08138.OutputRegretBoundsAux

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-!
# Output-Feedback Regret Counterexample and Standing Witness (Theorem 4)

This module formalizes an explicit counterexample and standing-hypothesis non-vacuity witness
for the unrestricted statement of Theorem 4 of Liu and Chen (`arXiv:2308.08138v1`,
`paper.tex:629-633`, `\label{thm: output result}`):

1. **`disprove_thm_output_result`**: for every polynomial degree `degN : ℕ`, polylogarithmic
   degree `degLog : ℕ`, constant `C_y > 0`, and minimum exploration count `I_min : ℝ`, constructs a
   controllable, observable, $(1, 1/2)$-exponentially stable $2$-state, $1$-input, $1$-output
   LTI system $(A, B, C)$, $1$-bounded disturbances $(w, e)$ with $e_0 = 0$, smooth convex
   $1$-Lipschitz stage costs $c_t$, logarithmic horizon parameters
   $T = 2^{3k}$, $L = \lceil \log T \rceil$, $N = 4L$, $I_0 = \lceil 2^{2k} / N \rceil$ satisfying
   `IsHorizonRegime 1 2 L N T`, `IsHorizonRegime 1 1 L N T`, $(L : \mathbb{R}) < \log T + 1$,
   $I_0 \ge I_{\min}$, and $T_s = N I_0 \in [T^{2/3}, 2 T^{2/3}]$, a genuine i.i.d. Rademacher
   Stage-1 probability space $(\Omega, P)$, and unit-sphere-scaled
   ($\|u_t^d\|_2 = 1 / \sqrt{N}$) persistently exciting clean reference data $(u^d, x^d, y^d)$ of
   order $L + 2n$ (and $L + 2p$) such that Algorithm 5 (`etcODACPolicy`) incurs regret strictly
   exceeding $C_y N^{\mathrm{degN}} (\log T)^{\mathrm{degLog}} (1 + \delta) T^{2/3}$ with
   probability $1 > 4 \exp(-\delta^2)$ (at $\delta = 2$).
2. **`exists_thm_output_result_standing_witness`**: establishes that all standing and local
   hypotheses of Theorem 4 hold simultaneously with concrete $k = 7$ parameters
   `I₀ = 274`, `L = 15`, `N = 60`, `T = 2 ^ 21`, and `δ = 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_08138

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator InnerProductSpace ProbabilityTheory

/-! ### 3. Adversarial Disturbances, Reference Controller, and Smooth Convex Cost -/

section DisturbancesAndCost

private noncomputable def ceMeasNoise (Ts t : ℕ) : Fin 1 → ℝ :=
  if t ≤ Ts then 0 else if Even (t - Ts) then ![1 / 4] else ![-1 / 4]

private noncomputable def ceStateNoise (Ts t : ℕ) : Fin 2 → ℝ :=
  if t < Ts then 0 else ![-(ceMeasNoise Ts (t + 1) 0), 0]

private lemma ceMeasNoise_abs_le (Ts t : ℕ) : |ceMeasNoise Ts t 0| ≤ 1 / 4 := by
  dsimp only [ceMeasNoise]
  split_ifs <;> norm_num

private lemma ceMeasNoise_bounded (Ts : ℕ) : IsBoundedDisturbance (ceMeasNoise Ts) 1 := by
  refine ⟨zero_le_one, fun t ↦ ?_⟩
  have hsq : euclideanVecNorm (ceMeasNoise Ts t) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have habs := ceMeasNoise_abs_le Ts t
    nlinarith [sq_abs (ceMeasNoise Ts t 0), abs_nonneg (ceMeasNoise Ts t 0)]
  exact (sq_le_sq₀ (euclideanVecNorm_nonneg _) zero_le_one).mp hsq

private lemma ceStateNoise_bounded (Ts : ℕ) : IsBoundedDisturbance (ceStateNoise Ts) 1 := by
  refine ⟨zero_le_one, fun t ↦ ?_⟩
  have hsq : euclideanVecNorm (ceStateNoise Ts t) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    dsimp only [ceStateNoise]
    split_ifs
    · norm_num
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs, abs_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have habs := ceMeasNoise_abs_le Ts (t + 1)
      nlinarith [sq_abs (ceMeasNoise Ts (t + 1) 0), abs_nonneg (ceMeasNoise Ts (t + 1) 0)]
  exact (sq_le_sq₀ (euclideanVecNorm_nonneg _) zero_le_one).mp hsq

private lemma ce_accDisturbance_lt_eq_zero (Ts : ℕ) :
    ∀ t < Ts, accDisturbance ceStateMat (ceStateNoise Ts) t = 0 := by
  intro t ht
  induction t with
  | zero =>
    rw [accDisturbance_zero]
    simp [ceStateNoise, ht]
  | succ t ih =>
    rw [accDisturbance_succ, ih (by omega), mulVec_zero, zero_add]
    simp [ceStateNoise, ht]

private lemma ceStateMat_mulVec_fst_only (a : ℝ) : ceStateMat *ᵥ ![a, 0] = 0 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct]

private lemma ce_accDisturbance_add_eq (Ts k : ℕ) :
    accDisturbance ceStateMat (ceStateNoise Ts) (Ts + k) =
      ![-(ceMeasNoise Ts (Ts + k + 1) 0), 0] := by
  induction k with
  | zero =>
    cases Ts with
    | zero =>
      rw [Nat.zero_add, accDisturbance_zero]
      simp [ceStateNoise]
    | succ Ts' =>
      rw [Nat.add_zero, accDisturbance_succ, ce_accDisturbance_lt_eq_zero (Ts' + 1) Ts' (by omega),
        mulVec_zero, zero_add]
      simp [ceStateNoise]
  | succ k ih =>
    rw [← Nat.add_assoc, accDisturbance_succ, ih, ceStateMat_mulVec_fst_only, zero_add]
    simp [ceStateNoise, show ¬(Ts + k + 1 < Ts) by omega]

private lemma ce_obsAccDisturbance_val (Ts : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    obsAccDisturbance ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts) (Ts + k) =
      if Even k then ![1 / 2] else ![-1 / 2] := by
  rw [obsAccDisturbance_eq_mulVec_add, ceOutSys_A, ce_accDisturbance_add_eq,
    ceOutSys_C, ceOutputMat_mulVec]
  ext i
  fin_cases i
  have hgt1 : ¬(Ts + k ≤ Ts) := by omega
  have hgt2 : ¬(Ts + k + 1 ≤ Ts) := by omega
  have hsub1 : Ts + k - Ts = k := by omega
  have hsub2 : Ts + k + 1 - Ts = k + 1 := by omega
  by_cases hev : Even k
  · have hodd : ¬Even (k + 1) := by
      rwa [Nat.even_add_one, not_not]
    simp only [ceMeasNoise, hgt1, hgt2, hsub1, hsub2, hev, hodd, ↓reduceIte,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
    simp only [ceMeasNoise, hgt1, hgt2, hsub1, hsub2, hev, hev1, ↓reduceIte,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

private def ceMset (L : ℕ) : Set (Fin L → Matrix (Fin 1) (Fin 1) ℝ) :=
  { M | ∀ i : Fin L, ‖M i‖ ≤ 1 }

private lemma isConvexControllerSet_ceMset (L : ℕ) : IsConvexControllerSet L (ceMset L) 1 := by
  refine ⟨⟨0, fun i ↦ by simp⟩, ?_, ?_, zero_lt_one, fun M hM i ↦ hM i⟩
  · have heq : ceMset L = ⋂ i : Fin L, { M | ‖M i‖ ≤ 1 } := by
      ext M; simp [ceMset]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const
  · intro M₁ hM₁ M₂ hM₂ a b ha hb hab i
    calc ‖(a • M₁ + b • M₂) i‖ = ‖a • M₁ i + b • M₂ i‖ := rfl
      _ ≤ ‖a • M₁ i‖ + ‖b • M₂ i‖ := norm_add_le _ _
      _ = a * ‖M₁ i‖ + b * ‖M₂ i‖ := by
          simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hM₁ i) ha)
          (mul_le_mul_of_nonneg_left (hM₂ i) hb)
      _ = 1 := by linarith

private def ceMStar (L : ℕ) : Fin L → Matrix (Fin 1) (Fin 1) ℝ :=
  fun i ↦ if i.1 = 0 then !![1] else 0

private lemma ceMStar_mem (L : ℕ) : ceMStar L ∈ ceMset L := by
  intro i
  dsimp only [ceMStar]
  split_ifs
  · have hdiag : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext r c; fin_cases r; fin_cases c; simp
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    simp
  · simp

private lemma histVec_zero {d : ℕ} (t k : ℕ) :
    histVec (0 : ℕ → Fin d → ℝ) t k = 0 := by
  by_cases hk : k ≤ t
  · rw [histVec_of_le _ hk, Pi.zero_apply]
  · rw [histVec_of_lt _ (Nat.lt_of_not_le hk)]

private lemma adacPolicyControl_zero_accW {n m L : ℕ}
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    adacPolicyControl M (0 : ℕ → Fin n → ℝ) t = 0 := by
  rw [adacPolicyControl_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [histVec_zero, mulVec_zero]

private lemma odacControl_zero_obsAccW {m p L : ℕ}
    (M : Fin L → Matrix (Fin m) (Fin p) ℝ) (t : ℕ) :
    odacControl M (0 : ℕ → Fin p → ℝ) t = 0 := by
  rw [odacControl_eq_adacPolicyControl, adacPolicyControl_zero_accW]

private lemma uStepWindow_zero {m : ℕ} (L t : ℕ) :
    uStepWindow L (0 : ℕ → Fin m → ℝ) t = 0 := by
  ext k j
  rw [uStepWindow_def]
  split_ifs <;> simp [histVec_zero]

private lemma stackedPredictorInput_zero {m n L : ℕ} :
    stackedPredictorInput (0 : Fin L → Fin m → ℝ) (0 : Fin n → ℝ) (0 : Fin n → ℝ) = 0 := by
  rw [stackedPredictorInput_def, sub_self]
  ext idx
  rcases idx with ⟨k, j⟩ | i <;> simp

private lemma policyRegret_eq {n m : ℕ} (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ)
    (policyClass : Set ((ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ))) (T : ℕ) :
    policyRegret c u x policyClass T =
      totalCost c u x T - sInf { J : ℝ | ∃ traj ∈ policyClass, J = totalCost c traj.1 traj.2 T } :=
  rfl

private lemma odacControl_ceMStar (L : ℕ) (hL : 0 < L) (v : ℕ → Fin 1 → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    odacControl (ceMStar L) v t = v (t - 1) := by
  rw [odacControl_eq_adacPolicyControl, adacPolicyControl_def, Finset.sum_eq_single ⟨0, hL⟩]
  · simp only [ceMStar, ↓reduceIte, zero_add, histVec_of_le _ ht]
    ext i
    fin_cases i
    simp [mulVec, dotProduct]
  · intro i _ hi
    have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [ceMStar, hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private noncomputable def ceTargetU (Ts t : ℕ) : ℝ :=
  if Even (t - 1 - Ts) then 1 / 2 else -1 / 2

private lemma odacControl_ceMStar_eq_target (Ts L : ℕ) (hL : 0 < L) {t : ℕ} (ht : Ts + 2 ≤ t) :
    odacControl (ceMStar L) (obsAccDisturbance ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts)) t =
      ![ceTargetU Ts t] := by
  rw [odacControl_ceMStar L hL _ (by omega)]
  have htm1 : t - 1 = Ts + (t - 1 - Ts) := by omega
  rw [htm1, ce_obsAccDisturbance_val Ts (by omega)]
  by_cases h : Even (t - 1 - Ts) <;> simp [ceTargetU, h]

private noncomputable def ceCost (Ts t : ℕ) (u : Fin 1 → ℝ) (_x : Fin 1 → ℝ) : ℝ :=
  if t < Ts + 2 then 0 else (1 / 2 : ℝ) * (Real.sqrt (1 + (u 0 - ceTargetU Ts t) ^ 2) - 1)

private lemma isAdversarialConvexCost_ceCost (Ts : ℕ) : IsAdversarialConvexCost (ceCost Ts) 1 := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
  let coord0 : E →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.ofLp (Sum.inl 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let coord0CLM : E →L[ℝ] ℝ := coord0.toContinuousLinearMap
  have hcoord0_le : ‖coord0CLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul]
    calc ‖coord0CLM p‖ = |p.ofLp (Sum.inl 0)| := Real.norm_eq_abs _
      _ ≤ ‖p‖ := PiLp.norm_apply_le p (Sum.inl 0)
  let psi : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2) - 1
  have hpsi_conv : ConvexOn ℝ Set.univ psi := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    have hsq_le : (Real.sqrt (1 + (a * s₁ + b * s₂) ^ 2)) ^ 2 ≤
        (a * Real.sqrt (1 + s₁ ^ 2) + b * Real.sqrt (1 + s₂ ^ 2)) ^ 2 := by
      have hs1 : (Real.sqrt (1 + s₁ ^ 2)) ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
      have hs2 : (Real.sqrt (1 + s₂ ^ 2)) ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      conv_rhs => rw [add_sq, mul_pow, mul_pow, hs1, hs2]
      have hcs : (a * b) * (2 * (1 + s₁ * s₂)) ≤
          (a * b) * (2 * (Real.sqrt (1 + s₁ ^ 2) * Real.sqrt (1 + s₂ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          (mul_nonneg ha hb)
        have h1 : (1 + s₁ * s₂) ^ 2 ≤
            (Real.sqrt (1 + s₁ ^ 2) * Real.sqrt (1 + s₂ ^ 2)) ^ 2 := by
          rw [mul_pow, hs1, hs2]
          nlinarith [sq_nonneg (s₁ - s₂)]
        exact le_of_sq_le_sq h1 (by positivity)
      have hab_sq : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
        calc a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 := by ring
          _ = 1 := by rw [hab, one_pow]
      nlinarith [sq_nonneg a, sq_nonneg b]
    have hle : Real.sqrt (1 + (a * s₁ + b * s₂) ^ 2) ≤
        a * Real.sqrt (1 + s₁ ^ 2) + b * Real.sqrt (1 + s₂ ^ 2) :=
      le_of_sq_le_sq hsq_le (by positivity)
    dsimp only [psi, smul_eq_mul]
    linarith
  have hpsi_deriv : ∀ s : ℝ, HasDerivAt psi (s / Real.sqrt (1 + s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add (1 : ℝ)
    have h2 : HasDerivAt psi ((2 * s) / (2 * Real.sqrt (1 + s ^ 2))) s :=
      (h1.sqrt (by positivity)).sub_const (1 : ℝ)
    convert h2 using 1
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + s ^ 2)]
  refine ⟨zero_lt_one, fun t u x ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [ceCost]
    split_ifs
    · exact le_rfl
    · have hge1 : Real.sqrt 1 ≤ Real.sqrt (1 + (u 0 - ceTargetU Ts t) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 0 - ceTargetU Ts t)])
      rw [Real.sqrt_one] at hge1
      linarith
  · by_cases ht : t < Ts + 2
    · have hzero : (fun z : E ↦
          ceCost Ts t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) = 0 := by
        ext z
        simp [ceCost, ht]
      rw [hzero]
      refine ⟨convexOn_const 0 convex_univ, differentiable_const 0, fun z ↦ ?_⟩
      simp
    · have hEq : (fun z : E ↦
          ceCost Ts t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) =
          fun z : E ↦ (1 / 2 : ℝ) * psi (coord0CLM z - ceTargetU Ts t) := by
        ext z
        simp only [ceCost, ht, ↓reduceIte, psi]
        rfl
      rw [hEq]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
        have hlin : coord0CLM (a • z₁ + b • z₂) - ceTargetU Ts t =
            a * (coord0CLM z₁ - ceTargetU Ts t) + b * (coord0CLM z₂ - ceTargetU Ts t) := by
          simp only [map_add, map_smul, smul_eq_mul]
          calc a * coord0CLM z₁ + b * coord0CLM z₂ - ceTargetU Ts t
              = a * coord0CLM z₁ + b * coord0CLM z₂ - (a + b) * ceTargetU Ts t := by
                rw [hab, one_mul]
            _ = a * (coord0CLM z₁ - ceTargetU Ts t) + b * (coord0CLM z₂ - ceTargetU Ts t) := by ring
        have hc := hpsi_conv.2 (Set.mem_univ (coord0CLM z₁ - ceTargetU Ts t))
          (Set.mem_univ (coord0CLM z₂ - ceTargetU Ts t)) ha hb hab
        dsimp only [smul_eq_mul] at hc ⊢
        rw [hlin]
        linarith
      · exact fun z ↦
          (((hpsi_deriv (coord0CLM z - ceTargetU Ts t)).comp_hasFDerivAt z
            (coord0CLM.hasFDerivAt.sub_const (ceTargetU Ts t))).const_mul
            (1 / 2 : ℝ)).differentiableAt
      · intro p
        set s : ℝ := coord0CLM p - ceTargetU Ts t
        have hd : HasFDerivAt (fun q : E ↦ (1 / 2 : ℝ) * psi (coord0CLM q - ceTargetU Ts t))
            ((1 / 2 : ℝ) • ((s / Real.sqrt (1 + s ^ 2)) • coord0CLM)) p :=
          ((hpsi_deriv s).comp_hasFDerivAt p
            (coord0CLM.hasFDerivAt.sub_const (ceTargetU Ts t))).const_mul (1 / 2 : ℝ)
        rw [hd.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        have hs_le : |s| / Real.sqrt (1 + s ^ 2) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith)
        calc (1 / 2 : ℝ) * ((|s| / Real.sqrt (1 + s ^ 2)) * ‖coord0CLM‖)
            ≤ (1 / 2 : ℝ) * (1 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hs_le hcoord0_le (norm_nonneg _) zero_le_one) (by norm_num)
          _ ≤ 1 := by norm_num

private lemma ceCost_ceMStar_eq_zero (Ts L : ℕ) (hL : 0 < L) (t : ℕ) :
    ceCost Ts t
      (odacControl (ceMStar L) (obsAccDisturbance ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts)) t)
      (odacPolicyOutput ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts) (ceMStar L)
        (obsAccDisturbance ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts)) t) = 0 := by
  by_cases ht : t < Ts + 2
  · simp [ceCost, ht]
  · rw [odacControl_ceMStar_eq_target Ts L hL (by omega)]
    simp [ceCost, ht]

private lemma ceCost_zero_ge (Ts t : ℕ) (ht : Ts + 2 ≤ t) (y : Fin 1 → ℝ) :
    (1 / 20 : ℝ) ≤ ceCost Ts t 0 y := by
  have hnot : ¬(t < Ts + 2) := by omega
  have hsqTarget : (0 - ceTargetU Ts t) ^ 2 = 1 / 4 := by
    dsimp only [ceTargetU]
    split_ifs <;> norm_num
  simp only [ceCost, hnot, ↓reduceIte, Pi.zero_apply, hsqTarget]
  have hsqrt : (11 / 10 : ℝ) ≤ Real.sqrt (1 + 1 / 4) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma policyRegret_ce_lower_bound (Ts L T : ℕ) (hL : 0 < L) (_hTs : Ts + 2 ≤ T)
    (uAlg : ℕ → Fin 1 → ℝ) (yAlg : ℕ → Fin 1 → ℝ)
    (huAlg : ∀ t, Ts + 2 ≤ t → uAlg t = 0) :
    ((T - Ts - 2 : ℕ) : ℝ) / 20 ≤
      policyRegret (ceCost Ts) uAlg yAlg
        (odacTrajectorySet ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts) (ceMset L)) T := by
  have hc := isAdversarialConvexCost_ceCost Ts
  let S : Set ℝ :=
    { J : ℝ | ∃ traj ∈ odacTrajectorySet ceOutSys (ceStateNoise Ts) (ceMeasNoise Ts) (ceMset L),
      J = totalCost (ceCost Ts) traj.1 traj.2 T }
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨(_, _), ⟨ceMStar L, ceMStar_mem L, rfl⟩, ?_⟩
    rw [totalCost_def]
    symm
    exact Finset.sum_eq_zero fun t _ ↦ ceCost_ceMStar_eq_zero Ts L hL t
  have h0_lb : ∀ J ∈ S, (0 : ℝ) ≤ J := by
    rintro J ⟨traj, _, rfl⟩
    exact Finset.sum_nonneg fun t _ ↦ hc.2.1 t (traj.1 t) (traj.2 t)
  have hsInf0 : sInf S = 0 :=
    le_antisymm (csInf_le ⟨0, h0_lb⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ h0_lb)
  rw [policyRegret_eq, show { J : ℝ | _ } = S from rfl, hsInf0, sub_zero, totalCost_def]
  have hsub : Finset.Ico (Ts + 2) T ⊆ Finset.range T := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    exact Finset.mem_range.mpr ht.2
  calc ((T - Ts - 2 : ℕ) : ℝ) / 20
      = ∑ _t ∈ Finset.Ico (Ts + 2) T, (1 / 20 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hcard : T - (Ts + 2) = T - Ts - 2 := by omega
          rw [hcard]
          ring
    _ ≤ ∑ t ∈ Finset.Ico (Ts + 2) T, ceCost Ts t (uAlg t) (yAlg t) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htGe : Ts + 2 ≤ t := (Finset.mem_Ico.mp ht).1
        rw [huAlg t htGe]
        exact ceCost_zero_ge Ts t htGe (yAlg t)
    _ ≤ ∑ t ∈ Finset.range T, ceCost Ts t (uAlg t) (yAlg t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hc.2.1 t (uAlg t) (yAlg t)

end DisturbancesAndCost

/-! ### 4. Vanishing of Algorithm 5 (`etcODACPolicy`) throughout Stage 2 -/

section Stage2Vanishing

private lemma piTrajPrefix_zero_accW {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (τ : ℕ) :
    piTrajPrefix L N hL uData xData 0 M τ = 0 := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [piTrajPrefix_succ, ih]
    dsimp only
    have huTilde : adacPolicyControl M (0 : ℕ → Fin n → ℝ) = 0 :=
      funext fun s ↦ adacPolicyControl_zero_accW M s
    have huWin : (fun k : Fin L ↦
        histVec (adacPolicyControl M (0 : ℕ → Fin n → ℝ)) (τ + 1) (L - 1 - k.1)) = 0 := by
      rw [huTilde]
      funext k
      exact histVec_zero _ _
    have hxInit : histVec (0 : ℕ → Fin n → ℝ) (τ + 1) (L - 1) = 0 := histVec_zero _ _
    have hwInit : histVec (0 : ℕ → Fin n → ℝ) τ (L - 1) = 0 := histVec_zero _ _
    rw [huWin, hxInit, hwInit, stackedPredictorInput_zero, mulVec_zero, Pi.zero_apply, add_zero]
    ext t i
    by_cases ht : t = τ + 1 <;> simp [ht]

private lemma piTrajAlg_zero_accW {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    piTrajAlg L N hL uData xData 0 M t = 0 := by
  rw [piTrajAlg_def, piTrajPrefix_zero_accW]
  rfl

private lemma cleanTrajODACHistory_ce_zero (Ts T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin 1) (Fin 1) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (h0M : (0 : Fin L → Matrix (Fin 1) (Fin 1) ℝ) ∈ Mset)
    (G : ℝ) (cShift : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
    (uData yData : ℕ → Fin 1 → ℝ) (s : ℕ) :
    let wShift : ℕ → Fin 2 → ℝ := fun k ↦ ceStateNoise Ts (Ts + k)
    let eShift : ℕ → Fin 1 → ℝ := fun k ↦ ceMeasNoise Ts (Ts + k)
    let hO := cleanTrajODACHistory ceOutSys cShift wShift eShift T L N hL hM G uData yData s
    (∀ k ≤ s, hO.1 k 1 = 0) ∧
    hO.2.1 = 0 ∧ hO.2.2.1 = 0 ∧ hO.2.2.2.1 = 0 ∧ hO.2.2.2.2 = 0 := by
  dsimp only
  set wShift : ℕ → Fin 2 → ℝ := fun k ↦ ceStateNoise Ts (Ts + k)
  set eShift : ℕ → Fin 1 → ℝ := fun k ↦ ceMeasNoise Ts (Ts + k)
  induction s with
  | zero =>
    refine ⟨fun _ _ ↦ rfl, ?_, rfl, rfl, rfl⟩
    ext t i
    have he0 : eShift 0 = 0 := by simp [eShift, ceMeasNoise]
    by_cases ht : t = 0
    · subst ht; simp [cleanTrajODACHistory_zero, he0]
    · simp [cleanTrajODACHistory_zero, ht]
  | succ s ih =>
    obtain ⟨hx1, hy, hu, hw, hM0⟩ := ih
    set hO := cleanTrajODACHistory ceOutSys cShift wShift eShift T L N hL hM G uData yData s
    have hu_t : odacControl hO.2.2.2.2 hO.2.2.2.1 s = 0 := by
      rw [hM0, hw]
      exact odacControl_zero_obsAccW 0 s
    have hu_next : Function.update hO.2.2.1 s (odacControl hO.2.2.2.2 hO.2.2.2.1 s) = 0 := by
      rw [hu, hu_t]
      ext t i
      by_cases ht : t = s <;> simp [ht]
    have hAx : ceOutSys.A *ᵥ hO.1 s = 0 := by
      have h1 : hO.1 s 1 = 0 := hx1 s le_rfl
      ext i
      fin_cases i
      · simp [mulVec, dotProduct, h1]
      · simp [mulVec, dotProduct]
    have hx_tp1 : ceOutSys.A *ᵥ hO.1 s + ceOutSys.B *ᵥ odacControl hO.2.2.2.2 hO.2.2.2.1 s +
        wShift s = ![-(ceMeasNoise Ts (Ts + s + 1) 0), 0] := by
      rw [hAx, hu_t, mulVec_zero, zero_add, zero_add]
      simp [wShift, ceStateNoise, Nat.add_assoc]
    have hy_tp1 : ceOutSys.C *ᵥ (ceOutSys.A *ᵥ hO.1 s +
        ceOutSys.B *ᵥ odacControl hO.2.2.2.2 hO.2.2.2.1 s + wShift s) + eShift (s + 1) = 0 := by
      rw [hx_tp1]
      ext i
      fin_cases i
      simp [eShift, Nat.add_assoc]
    have hy_next : Function.update hO.2.1 (s + 1)
        (ceOutSys.C *ᵥ (ceOutSys.A *ᵥ hO.1 s +
          ceOutSys.B *ᵥ odacControl hO.2.2.2.2 hO.2.2.2.1 s + wShift s) + eShift (s + 1)) = 0 := by
      rw [hy, hy_tp1]
      ext t i
      by_cases ht : t = s + 1 <;> simp [ht]
    have hw_t : accNoiseAlg L N hL uData yData (uStepWindow L (0 : ℕ → Fin 1 → ℝ) s)
        (histVec (0 : ℕ → Fin 1 → ℝ) (s + 1) (L - 1)) 0
        (histVec (0 : ℕ → Fin 1 → ℝ) s (L - 1)) = 0 := by
      rw [uStepWindow_zero, histVec_zero, histVec_zero, accNoiseAlg_def,
        stackedPredictorInput_zero, mulVec_zero, sub_zero]
    have hw_next : Function.update hO.2.2.2.1 s
        (accNoiseAlg L N hL uData yData
          (uStepWindow L (Function.update hO.2.2.1 s (odacControl hO.2.2.2.2 hO.2.2.2.1 s)) s)
          (histVec (Function.update hO.2.1 (s + 1)
            (ceOutSys.C *ᵥ (ceOutSys.A *ᵥ hO.1 s +
              ceOutSys.B *ᵥ odacControl hO.2.2.2.2 hO.2.2.2.1 s + wShift s) + eShift (s + 1)))
            (s + 1) (L - 1))
          (ceOutSys.C *ᵥ (ceOutSys.A *ᵥ hO.1 s +
            ceOutSys.B *ᵥ odacControl hO.2.2.2.2 hO.2.2.2.1 s + wShift s) + eShift (s + 1))
          (histVec hO.2.2.2.1 s (L - 1))) = 0 := by
      rw [hu_next, hy_next, hy_tp1, hw, hw_t]
      ext t i
      by_cases ht : t = s <;> simp [ht]
    rw [cleanTrajODACHistory_succ, cleanTrajODACStep_def]
    dsimp only
    refine ⟨?_, hy_next, hu_next, hw_next, ?_⟩
    · intro k hk
      rcases Nat.of_le_succ hk with hle | rfl
      · rw [Function.update_of_ne (by omega : k ≠ s + 1)]
        exact hx1 k hle
      · rw [Function.update_self, hx_tp1]
        simp
    · rw [hw_next, hM0]
      have hconst : (fun v : EuclideanSpace ℝ (Fin L × Fin 1 × Fin 1) ↦
          cShift s (odacControl ((controllerVecEquiv L 1 1).symm v) 0 s)
            (piTrajAlg L N hL uData yData 0 ((controllerVecEquiv L 1 1).symm v) s)) =
          fun _ ↦ cShift s 0 0 := by
        ext v
        have hodac : odacControl ((controllerVecEquiv L 1 1).symm v) 0 s = 0 :=
          odacControl_zero_obsAccW _ s
        rw [hodac, piTrajAlg_zero_accW]
      have hfderiv : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin L × Fin 1 × Fin 1) ↦ cShift s 0 0)
          ((controllerVecEquiv L 1 1) 0) = 0 := by simp
      rw [hconst, hfderiv, map_zero, map_zero, smul_zero, sub_zero]
      have h0img : (0 : EuclideanSpace ℝ (Fin L × Fin 1 × Fin 1)) ∈
          (controllerVecEquiv L 1 1) '' Mset :=
        ⟨0, h0M, map_zero _⟩
      rw [GameTheory.hilbertProjection_eq_self _ _ _ h0img, map_zero]

private lemma etcODACPolicy_ce_eq_zero (N I₀ T L : ℕ) (hL : 0 < L) (hN : 0 < N)
    {Mset : Set (Fin L → Matrix (Fin 1) (Fin 1) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (h0M : (0 : Fin L → Matrix (Fin 1) (Fin 1) ℝ) ∈ Mset)
    (G : ℝ) (c : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
    (uRollouts : Fin I₀ → ℕ → Fin 1 → ℝ) (yRollouts : Fin I₀ → ℕ → Fin 1 → ℝ)
    (uData : ℕ → Fin 1 → ℝ) {t : ℕ} (ht : N * I₀ ≤ t) :
    etcODACPolicy ceOutSys c (ceStateNoise (N * I₀)) (ceMeasNoise (N * I₀))
      T I₀ L N hL hN hM G uRollouts yRollouts uData t = 0 := by
  rw [etcODACPolicy_def, dite_eq_right (Nat.not_lt.mpr ht), cleanTrajODACPolicy_def]
  have h := (cleanTrajODACHistory_ce_zero (N * I₀) T L N hL hM h0M G
    (fun s ↦ c (N * I₀ + s)) uData
    (estimatedCleanTrajectory N I₀ yRollouts uRollouts uData) (t - N * I₀ + 1)).2.2.1
  exact congr_fun h (t - N * I₀)

end Stage2Vanishing

/-! ### 5. Reference Data and Stage-1 Rademacher Probability Space -/

section ReferenceDataAndRollouts

private noncomputable def ceUData (K N t : ℕ) : Fin 1 → ℝ :=
  if t < K - 1 then ![-(1 / Real.sqrt (N : ℝ))] else ![1 / Real.sqrt (N : ℝ)]

private lemma ceUData_norm_eq (K N : ℕ) (hN : 0 < N) (t : ℕ) :
    euclideanVecNorm (ceUData K N t) = 1 / Real.sqrt (N : ℝ) := by
  have _hN : 0 < N := hN
  have hsq : euclideanVecNorm (ceUData K N t) ^ 2 = (1 / Real.sqrt (N : ℝ)) ^ 2 := by
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, ceUData]
    split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (euclideanVecNorm_nonneg _) (by positivity)).mp hsq

private lemma ceUData_norm_sq_sum_le (K N : ℕ) (hN : 0 < N) :
    ∑ t : Fin N, euclideanVecNorm (ceUData K N t.1) ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ t : Fin N, euclideanVecNorm (ceUData K N t.1) ^ 2 = (N : ℝ)⁻¹ := fun t ↦ by
    rw [ceUData_norm_eq K N hN t.1, one_div, inv_pow, Real.sq_sqrt hNpos.le]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hNpos.ne', le_rfl]

private lemma ceUData_pe (K N : ℕ) (hK : 2 ≤ K) (hKN : 2 * K - 1 ≤ N) :
    Matrix.IsSeqPersistentlyExciting K N (ceUData K N) := by
  have hNpos : 0 < N := by omega
  have hsqrtPos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  intro y
  let α : Fin (N - K + 1) → ℝ := fun j ↦
    if hjLt : j.1 < K - 1 then
      (Real.sqrt N / 2) * (y (⟨K - 1 - j.1, by omega⟩, 0) - y (⟨K - 2 - j.1, by omega⟩, 0))
    else if hjEq : j.1 = K - 1 then
      (Real.sqrt N / 2) * (y (⟨0, by omega⟩, 0) + y (⟨K - 1, by omega⟩, 0))
    else 0
  refine ⟨α, ?_⟩
  ext ⟨k, i⟩
  fin_cases i
  have hkLt : k.1 < K := k.2
  simp only [mulVec, dotProduct, Matrix.seqBlockHankel_apply]
  let β : ℕ → ℝ := fun j ↦
    if hjLt : j < K - 1 then
      (Real.sqrt N / 2) * (y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0))
    else (Real.sqrt N / 2) * (y (⟨0, by omega⟩, 0) + y (⟨K - 1, by omega⟩, 0))
  have hsumRange :
      (∑ j : Fin (N - K + 1), ceUData K N (j.1 + k.1) 0 * α j) =
        ∑ j ∈ Finset.range K, ceUData K N (j + k.1) 0 * β j := by
    have hKle : K ≤ N - K + 1 := by omega
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ceUData K N (j + k.1) 0 *
      (if hjLt : j < K - 1 then
        (Real.sqrt N / 2) * (y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0))
      else if hjEq : j = K - 1 then
        (Real.sqrt N / 2) * (y (⟨0, by omega⟩, 0) + y (⟨K - 1, by omega⟩, 0))
      else 0))]
    rw [← Finset.sum_range_add_sum_Ico _ hKle]
    have hzeroIco :
        ∑ j ∈ Finset.Ico K (N - K + 1), ceUData K N (j + k.1) 0 *
          (if hjLt : j < K - 1 then
            (Real.sqrt N / 2) * (y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0))
          else if hjEq : j = K - 1 then
            (Real.sqrt N / 2) * (y (⟨0, by omega⟩, 0) + y (⟨K - 1, by omega⟩, 0))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjGe : K ≤ j := (Finset.mem_Ico.mp hj).1
      simp [show ¬(j < K - 1) by omega, show j ≠ K - 1 by omega]
    rw [hzeroIco, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjK : j < K := Finset.mem_range.mp hj
    by_cases hjLt : j < K - 1
    · simp [β, hjLt]
    · simp [β, show j = K - 1 by omega]
  change (∑ j : Fin (N - K + 1), ceUData K N (j.1 + k.1) 0 * α j) = y (k, 0)
  rw [hsumRange]
  have hKeq : K = (K - 1) + 1 := by omega
  have hSplit :
      (∑ j ∈ Finset.range K, ceUData K N (j + k.1) 0 * β j) =
        (∑ j ∈ Finset.range (K - 1), ceUData K N (j + k.1) 0 * β j) +
          ceUData K N ((K - 1) + k.1) 0 * β (K - 1) := by
    nth_rw 1 [hKeq]
    exact Finset.sum_range_succ _ (K - 1)
  rw [hSplit]
  have hinv : (√↑N)⁻¹ * √↑N = 1 := inv_mul_cancel₀ hsqrtPos.ne'
  have hLast :
      ceUData K N ((K - 1) + k.1) 0 * β (K - 1) =
        (y (⟨0, by omega⟩, 0) + y (⟨K - 1, by omega⟩, 0)) / 2 := by
    have hnotLt : ¬(K - 1 < K - 1) := by omega
    have hnotU : ¬((K - 1) + k.1 < K - 1) := by omega
    simp only [β, hnotLt, ↓reduceDIte, ceUData, hnotU, ↓reduceIte, Matrix.cons_val_zero,
      div_eq_mul_inv]
    simp only [one_mul, ← mul_assoc, hinv]
    rw [mul_comm]
  rw [hLast]
  have hPrefixSplit :
      (∑ j ∈ Finset.range (K - 1), ceUData K N (j + k.1) 0 * β j) =
      (∑ j ∈ Finset.range (K - 1 - k.1),
        -(y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0)) / 2) +
      (∑ j ∈ Finset.Ico (K - 1 - k.1) (K - 1),
        (y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0)) / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : K - 1 - k.1 ≤ K - 1)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < K - 1 - k.1 := Finset.mem_range.mp hj
      simp only [β, show j < K - 1 by omega, ↓reduceDIte, ceUData,
        show j + k.1 < K - 1 by omega, ↓reduceIte, Matrix.cons_val_zero, div_eq_mul_inv]
      rw [neg_mul]
      simp only [one_mul, ← mul_assoc, hinv]
      rw [neg_mul, mul_comm]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjIco := Finset.mem_Ico.mp hj
      simp only [β, hjIco.2, ↓reduceDIte, ceUData,
        show ¬(j + k.1 < K - 1) by omega, ↓reduceIte, Matrix.cons_val_zero, div_eq_mul_inv]
      simp only [one_mul, ← mul_assoc, hinv]
      rw [mul_comm]
  let g : ℕ → ℝ := fun idx ↦ if h : idx < K then y (⟨idx, h⟩, 0) else 0
  have hg_eq : ∀ idx (h : idx < K), y (⟨idx, h⟩, 0) = g idx := fun idx h ↦ by simp [g, h]
  have htele : ∀ n : ℕ, n ≤ K - 1 →
      (∑ j ∈ Finset.range n, (g (K - 1 - j) - g (K - 2 - j))) = g (K - 1) - g (K - 1 - n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ihn =>
      intro hn
      rw [Finset.sum_range_succ, ihn (by omega), show K - 2 - n = K - 1 - (n + 1) by omega]
      ring
  have hSum1 :
      (∑ j ∈ Finset.range (K - 1 - k.1),
        -(y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0)) / 2) =
      (g k.1 - g (K - 1)) / 2 := by
    have hre :
        (∑ j ∈ Finset.range (K - 1 - k.1),
          -(y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0)) / 2) =
        -(∑ j ∈ Finset.range (K - 1 - k.1), (g (K - 1 - j) - g (K - 2 - j))) / 2 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j < K - 1 - k.1 := Finset.mem_range.mp hj
      rw [hg_eq _ (by omega), hg_eq _ (by omega)]
    rw [hre, htele (K - 1 - k.1) (by omega), show K - 1 - (K - 1 - k.1) = k.1 by omega]; ring
  have hSum2 :
      (∑ j ∈ Finset.Ico (K - 1 - k.1) (K - 1),
        (y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0)) / 2) =
      (g k.1 - g 0) / 2 := by
    have hre :
        (∑ j ∈ Finset.Ico (K - 1 - k.1) (K - 1),
          (y (⟨K - 1 - j, by omega⟩, 0) - y (⟨K - 2 - j, by omega⟩, 0)) / 2) =
        (∑ j ∈ Finset.Ico (K - 1 - k.1) (K - 1), (g (K - 1 - j) - g (K - 2 - j))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjIco := Finset.mem_Ico.mp hj
      rw [hg_eq _ (by omega), hg_eq _ (by omega)]
    rw [hre, Finset.sum_Ico_eq_sub (fun j ↦ g (K - 1 - j) - g (K - 2 - j))
      (by omega : K - 1 - k.1 ≤ K - 1), htele (K - 1) le_rfl,
      htele (K - 1 - k.1) (by omega), Nat.sub_self,
      show K - 1 - (K - 1 - k.1) = k.1 by omega]
    ring
  rw [hPrefixSplit, hSum1, hSum2, hg_eq 0 (by omega), hg_eq (K - 1) (by omega), hg_eq k.1 hkLt]
  ring

private noncomputable def ceBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma ceBoolMeasure_isProb : IsProbabilityMeasure ceBoolMeasure := by
  refine ⟨?_⟩
  rw [ceBoolMeasure, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul]
  simp [ENNReal.inv_two_add_inv_two]

private lemma ce_master_witness (k L N I₀ T : ℕ) (hk : 7 ≤ k)
    (hL_eq : L = Nat.ceil ((3 * (k : ℝ)) * Real.log 2))
    (hN_eq : N = 4 * L)
    (hI₀_eq : I₀ = (2 ^ (2 * k) + N - 1) / N)
    (hT_eq : T = 2 ^ (3 * k))
    (hL : 0 < L) (hNpos : 0 < N) :
    let hM := isConvexControllerSet_ceMset L
    let c := ceCost (N * I₀)
    let w := ceStateNoise (N * I₀)
    let e := ceMeasNoise (N * I₀)
    let uData := ceUData (L + 4) N
    let xData := controlTrajectory ceOutSys.A ceOutSys.B 0 uData
    let yData := fun t ↦ ceOutSys.C *ᵥ xData t
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (uRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ)
      (wRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ)
      (eRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ)
      (xRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ)
      (yRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ),
      IsControllableStable ceOutSys.toLTIMatrices (1 / 2) ∧
      Matrix.IsControllable ceOutSys.Aᵀ ceOutSys.Cᵀ ∧
      (0 : ℝ) < 1 ∧
      IsBoundedDisturbance w 1 ∧
      IsBoundedDisturbance e 1 ∧
      e 0 = 0 ∧
      IsAdversarialConvexCost c 1 ∧
      IsHorizonRegime 1 2 L N T ∧
      IsHorizonRegime 1 1 L N T ∧
      (L : ℝ) < Real.log (T : ℝ) + 1 ∧
      2 ≤ L ∧ 0 < I₀ ∧ 2 * (N * I₀) ≤ T ∧
      (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ) ∧
      ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3) ∧
      (∀ (kIdx : Fin I₀) (t : Fin N) (j : Fin 1),
        Measurable (fun ω ↦ uRollouts ω kIdx t.1 j)) ∧
      (∀ (kIdx : Fin I₀) (t : Fin N) (r : Fin 2),
        Measurable (fun ω ↦ wRollouts ω kIdx t.1 r)) ∧
      (∀ (kIdx : Fin I₀) (t : Fin (N + 1)) (q : Fin 1),
        Measurable (fun ω ↦ eRollouts ω kIdx t.1 q)) ∧
      iIndepFun
        (fun idx : Fin I₀ × Fin N × Fin 1 ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P ∧
      (∀ (kIdx : Fin I₀) (t : Fin N) (j : Fin 1),
        (∀ ω, uRollouts ω kIdx t.1 j ∈ ({-1, 1} : Set ℝ)) ∧
          ∫ ω, uRollouts ω kIdx t.1 j ∂P = 0) ∧
      IndepFun
        (fun ω (idx : Fin I₀ × Fin N × Fin 1) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
        (fun ω (idx : Fin I₀ × Fin N × (Fin 2 ⊕ Fin (N + 1) × Fin 1)) ↦
          match idx.2.2 with
          | Sum.inl r => wRollouts ω idx.1 idx.2.1.1 r
          | Sum.inr ⟨s, q⟩ => eRollouts ω idx.1 s.1 q) P ∧
      (∀ ω, ∀ kIdx : Fin I₀, IsBoundedDisturbance (wRollouts ω kIdx) 1) ∧
      (∀ ω, ∀ kIdx : Fin I₀, IsBoundedDisturbance (eRollouts ω kIdx) 1) ∧
      (∀ ω, ∀ kIdx : Fin I₀, xRollouts ω kIdx 0 = 0) ∧
      (∀ ω, ∀ kIdx : Fin I₀, eRollouts ω kIdx 0 = 0) ∧
      (∀ ω, ∀ kIdx : Fin I₀, ∀ t : ℕ,
        xRollouts ω kIdx (t + 1) =
          ceOutSys.A *ᵥ xRollouts ω kIdx t +
            ceOutSys.B *ᵥ uRollouts ω kIdx t + wRollouts ω kIdx t) ∧
      (∀ ω, ∀ kIdx : Fin I₀, ∀ t : ℕ,
        yRollouts ω kIdx t = ceOutSys.C *ᵥ xRollouts ω kIdx t + eRollouts ω kIdx t) ∧
      (∀ t < N, euclideanVecNorm (uData t) = 1 / Real.sqrt (N : ℝ)) ∧
      (∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) ∧
      xData 0 = 0 ∧
      Matrix.IsCleanLTITrajectory ceOutSys.A ceOutSys.B (N + 1) uData xData ∧
      (∀ t ≤ N + 1, yData t = ceOutSys.C *ᵥ xData t) ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 2) N uData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData ∧
      (0 : ℝ) < 2 ∧
      (∀ ω : Ω,
        ((T - N * I₀ - 2 : ℕ) : ℝ) / 20 ≤
          policyRegret c
            (etcODACPolicy ceOutSys c w e T I₀ L N hL hNpos hM 1
              (uRollouts ω) (yRollouts ω) uData)
            (noisyOutputTrajectory ceOutSys 0
              (etcODACPolicy ceOutSys c w e T I₀ L N hL hNpos hM 1
                (uRollouts ω) (yRollouts ω) uData) w e)
            (odacTrajectorySet ceOutSys w e (ceMset L)) T) := by
  subst hL_eq hN_eq hI₀_eq hT_eq
  obtain ⟨h11, _, _, hL_lt⟩ := ce_L_bounds k hk
  obtain ⟨hI₀_pos, _, hPow2k_le_NI, hNI_le_twoPow2k, h2NI⟩ := ce_schedule_bounds k hk
  have hSchedLow :
      ((2 ^ (3 * k) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
        (((4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2)) *
          ((2 ^ (2 * k) + 4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2) - 1) /
            (4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2))) : ℕ) : ℝ) := by
    rw [ce_T_rpow_two_thirds]
    exact_mod_cast hPow2k_le_NI
  have hSchedHigh :
      (((4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2)) *
        ((2 ^ (2 * k) + 4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2) - 1) /
          (4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2))) : ℕ) : ℝ) ≤
        2 * ((2 ^ (3 * k) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [ce_T_rpow_two_thirds]
    exact_mod_cast hNI_le_twoPow2k
  let L := Nat.ceil ((3 * (k : ℝ)) * Real.log 2)
  let N := 4 * L
  let I₀ := (2 ^ (2 * k) + N - 1) / N
  let T := 2 ^ (3 * k)
  have hM := isConvexControllerSet_ceMset L
  let c := ceCost (N * I₀)
  let w := ceStateNoise (N * I₀)
  let e := ceMeasNoise (N * I₀)
  let uData := ceUData (L + 4) N
  let xData := controlTrajectory ceOutSys.A ceOutSys.B 0 uData
  let yData := fun t ↦ ceOutSys.C *ᵥ xData t
  let Ω := (Fin I₀ × Fin N × Fin 1) → Bool
  have instProb : IsProbabilityMeasure ceBoolMeasure := ceBoolMeasure_isProb
  let P : Measure Ω := Measure.pi (fun _ : Fin I₀ × Fin N × Fin 1 ↦ ceBoolMeasure)
  let uRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ := fun ω kIdx t j ↦
    if ht : t < N then (if ω (kIdx, ⟨t, ht⟩, j) then 1 else -1) else 0
  let wRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ := 0
  let eRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ := 0
  let xRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ :=
    fun ω kIdx ↦ controlTrajectory ceOutSys.A ceOutSys.B 0 (uRollouts ω kIdx)
  let yRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ :=
    fun ω kIdx t ↦ ceOutSys.C *ᵥ xRollouts ω kIdx t
  have huMeas : ∀ (kIdx : Fin I₀) (t : Fin N) (j : Fin 1),
      Measurable (fun ω : Ω ↦ uRollouts ω kIdx t.1 j) := by
    intro kIdx t j
    have hfun : (fun ω : Ω ↦ uRollouts ω kIdx t.1 j) =
        (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ Function.eval (kIdx, t, j) := by
      ext ω; simp [uRollouts, t.2]
    rw [hfun]
    exact Measurable.comp (measurable_of_countable _) (measurable_pi_apply (kIdx, t, j))
  have hIndep : iIndepFun
      (fun idx : Fin I₀ × Fin N × Fin 1 ↦ fun ω : Ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P := by
    have hpi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin I₀ × Fin N × Fin 1 ↦ ceBoolMeasure)
      (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
    have heq :
        (fun idx : Fin I₀ × Fin N × Fin 1 ↦ fun ω : Ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) =
        (fun idx ω ↦ if ω idx then (1 : ℝ) else -1) := by
      ext idx ω
      simp [uRollouts, idx.2.1.2]
    rw [heq]
    exact hpi
  have huRad : ∀ (kIdx : Fin I₀) (t : Fin N) (j : Fin 1),
      (∀ ω : Ω, uRollouts ω kIdx t.1 j ∈ ({-1, 1} : Set ℝ)) ∧
        ∫ ω : Ω, uRollouts ω kIdx t.1 j ∂P = 0 := by
    intro kIdx t j
    refine ⟨fun ω ↦ ?_, ?_⟩
    · dsimp only [uRollouts]
      rw [dite_eq_left t.2]
      cases ω (kIdx, t, j) <;> simp
    · let f : Bool → ℝ := fun b ↦ if b then 1 else -1
      have hfun : (fun ω : Ω ↦ uRollouts ω kIdx t.1 j) =
          fun ω ↦ f (Function.eval (kIdx, t, j) ω) := by
        ext ω; simp [uRollouts, t.2, f]
      have hmp := measurePreserving_eval
        (fun _ : Fin I₀ × Fin N × Fin 1 ↦ ceBoolMeasure) (kIdx, t, j)
      rw [hfun, ← integral_map (μ := P) (measurable_pi_apply (kIdx, t, j)).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable, hmp.map_eq]
      have hadd : ∫ b : Bool, f b ∂ceBoolMeasure =
          ∫ b : Bool, f b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true) +
          ∫ b : Bool, f b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
        refine MeasureTheory.integral_add_measure ?_ ?_
        · exact (Integrable.of_finite).smul_measure (by simp)
        · exact (Integrable.of_finite).smul_measure (by simp)
      rw [hadd, MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
      simp [f]
  have hpe2 : Matrix.IsSeqPersistentlyExciting (L + 2 * 2) N uData :=
    ceUData_pe (L + 4) N (by omega) (by omega)
  have hpe1 : Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData :=
    isPersistentlyExciting_of_le hpe2 (by omega)
  refine ⟨Ω, inferInstance, P, inferInstance,
    uRollouts, wRollouts, eRollouts, xRollouts, yRollouts,
    isControllableStable_ceOutSys, isObservable_ceOutSys, zero_lt_one,
    ceStateNoise_bounded _, ceMeasNoise_bounded _, ?_,
    isAdversarialConvexCost_ceCost _, ce_isHorizonRegime_state k hk,
    ce_isHorizonRegime_output k hk, hL_lt, by omega, hI₀_pos, h2NI,
    hSchedLow, hSchedHigh, huMeas, fun _ _ _ ↦ measurable_const, fun _ _ _ ↦ measurable_const,
    hIndep, huRad, ?_,
    fun _ _ ↦ ⟨zero_le_one, fun _ ↦ by simp [wRollouts]⟩,
    fun _ _ ↦ ⟨zero_le_one, fun _ ↦ by simp [eRollouts]⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun ω kIdx t ↦ by simp [xRollouts, controlTrajectory_succ, wRollouts],
    fun _ _ _ ↦ by simp [yRollouts, eRollouts],
    fun t _ ↦ ceUData_norm_eq (L + 4) N hNpos t,
    ceUData_norm_sq_sum_le (L + 4) N hNpos, rfl,
    Matrix.isCleanLTITrajectory_controlTrajectory _ _ (N + 1) 0 uData,
    fun _ _ ↦ rfl, hpe2, hpe1, by norm_num, fun ω ↦ ?_⟩
  · simp [ceMeasNoise]
  · have hzero :
        (fun (ω : Ω) (idx : Fin I₀ × Fin N × (Fin 2 ⊕ Fin (N + 1) × Fin 1)) ↦
          match idx.2.2 with
          | Sum.inl r => wRollouts ω idx.1 idx.2.1.1 r
          | Sum.inr ⟨s, q⟩ => eRollouts ω idx.1 s.1 q) = fun _ ↦ 0 := by
      ext ω idx
      rcases idx.2.2 with r | ⟨s, q⟩ <;> rfl
    rw [hzero]
    exact ProbabilityTheory.indepFun_const_right _ _
  · have hpow4 : 4 ≤ 2 ^ (2 * k) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : 2 ≤ N * I₀ := by
      have hlo : 2 ^ (2 * k) ≤ N * I₀ := hPow2k_le_NI
      omega
    have hTs2 : N * I₀ + 2 ≤ T := by
      have hhi : 2 * (N * I₀) ≤ T := h2NI
      omega
    refine policyRegret_ce_lower_bound (N * I₀) L T hL hTs2 _ _ fun t ht ↦ ?_
    exact etcODACPolicy_ce_eq_zero N I₀ T L hL hNpos hM (fun i ↦ by simp) 1 c
      (uRollouts ω) (yRollouts ω) uData (by omega)

end ReferenceDataAndRollouts

/-! ### 6. Public Counterexample and Standing Non-Vacuity Witness (Theorem 4) -/

section PublicTheorems

/-- Counterexample to the unrestricted statement of Theorem 4 (`\label{thm: output result}`,
`paper.tex:629-633`):
for every polynomial degree `degN : ℕ`, polylogarithmic degree `degLog : ℕ`, constant $C_y > 0$,
and minimum exploration count $I_{\min} \in \mathbb{R}$, there exist valid system, disturbance,
cost, logarithmic horizon schedule ($L = \lceil \log T \rceil$, $N = 4 L$,
$T = 2^{3k}$, $I_0 \ge I_{\min}$, $T_s = N I_0 \in [T^{2/3}, 2 T^{2/3}]$), Stage-1 exploration
rollout, and unit-sphere-scaled persistently exciting reference-trajectory data satisfying ALL
standing and local hypotheses of Theorem 4 (including controllability and $(1, \rho)$-stability
of $(A, B)$, observability of $(A, C)$, and $\|u_t^d\|_2 = 1/\sqrt{N}$), together with $\delta = 2 >
0$,
such that Algorithm 5 (`etcODACPolicy`) incurs regret against `odacTrajectorySet` strictly exceeding
$C_y N^{\mathrm{degN}} (\log T)^{\mathrm{degLog}} (1 + \delta) T^{2/3}$ with probability
$1 > 4 \exp(-\delta^2)$. -/
theorem disprove_thm_output_result :
    ∀ (degN degLog : ℕ) (C_y : ℝ), 0 < C_y → ∀ (I_min : ℝ),
      ∃ (L N I₀ T : ℕ) (hL : 0 < L) (hNpos : 0 < N)
        (outSys : OutputLTIMatrices 2 1 1) (ρ ε D G δ : ℝ)
        (c : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
        (w : ℕ → Fin 2 → ℝ) (e : ℕ → Fin 1 → ℝ)
        (Mset : Set (Fin L → Matrix (Fin 1) (Fin 1) ℝ))
        (hM : IsConvexControllerSet L Mset D)
        (uData : ℕ → Fin 1 → ℝ) (xData : ℕ → Fin 2 → ℝ) (yData : ℕ → Fin 1 → ℝ)
        (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (uRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ)
        (wRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ)
        (eRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ)
        (xRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ)
        (yRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ),
        IsControllableStable outSys.toLTIMatrices ρ ∧
        Matrix.IsControllable outSys.Aᵀ outSys.Cᵀ ∧
        0 < ε ∧ IsBoundedDisturbance w ε ∧ IsBoundedDisturbance e ε ∧ e 0 = 0 ∧
        0 < G ∧ IsAdversarialConvexCost c G ∧
        IsHorizonRegime 1 2 L N T ∧ IsHorizonRegime 1 1 L N T ∧
        (L : ℝ) < Real.log (T : ℝ) + 1 ∧ 2 ≤ L ∧
        I_min ≤ (I₀ : ℝ) ∧ 0 < I₀ ∧ 2 * (N * I₀) ≤ T ∧
        (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ) ∧
        ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3) ∧
        (∀ (k : Fin I₀) (t : Fin N) (j : Fin 1), Measurable (fun ω ↦ uRollouts ω k t.1 j)) ∧
        (∀ (k : Fin I₀) (t : Fin N) (r : Fin 2), Measurable (fun ω ↦ wRollouts ω k t.1 r)) ∧
        (∀ (k : Fin I₀) (t : Fin (N + 1)) (q : Fin 1),
          Measurable (fun ω ↦ eRollouts ω k t.1 q)) ∧
        iIndepFun
          (fun idx : Fin I₀ × Fin N × Fin 1 ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P ∧
        (∀ (k : Fin I₀) (t : Fin N) (j : Fin 1),
          (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0) ∧
        IndepFun
          (fun ω (idx : Fin I₀ × Fin N × Fin 1) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
          (fun ω (idx : Fin I₀ × Fin N × (Fin 2 ⊕ Fin (N + 1) × Fin 1)) ↦
            match idx.2.2 with
            | Sum.inl r => wRollouts ω idx.1 idx.2.1.1 r
            | Sum.inr ⟨s, q⟩ => eRollouts ω idx.1 s.1 q) P ∧
        (∀ ω, ∀ k : Fin I₀, IsBoundedDisturbance (wRollouts ω k) ε) ∧
        (∀ ω, ∀ k : Fin I₀, IsBoundedDisturbance (eRollouts ω k) ε) ∧
        (∀ ω, ∀ k : Fin I₀, xRollouts ω k 0 = 0) ∧
        (∀ ω, ∀ k : Fin I₀, eRollouts ω k 0 = 0) ∧
        (∀ ω, ∀ k : Fin I₀, ∀ t : ℕ,
          xRollouts ω k (t + 1) =
            outSys.A *ᵥ xRollouts ω k t + outSys.B *ᵥ uRollouts ω k t + wRollouts ω k t) ∧
        (∀ ω, ∀ k : Fin I₀, ∀ t : ℕ,
          yRollouts ω k t = outSys.C *ᵥ xRollouts ω k t + eRollouts ω k t) ∧
        (∀ t < N, euclideanVecNorm (uData t) = 1 / Real.sqrt (N : ℝ)) ∧
        (∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) ∧
        xData 0 = 0 ∧
        Matrix.IsCleanLTITrajectory outSys.A outSys.B (N + 1) uData xData ∧
        (∀ t ≤ N + 1, yData t = outSys.C *ᵥ xData t) ∧
        Matrix.IsSeqPersistentlyExciting (L + 2 * 2) N uData ∧
        Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData ∧
        0 < δ ∧
        4 * Real.exp (-δ ^ 2) <
          P.real {ω |
            C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog *
                ((1 + δ) * (T : ℝ) ^ ((2 : ℝ) / 3)) <
              policyRegret c
                (etcODACPolicy outSys c w e T I₀ L N hL hNpos hM G
                  (uRollouts ω) (yRollouts ω) uData)
                (noisyOutputTrajectory outSys 0
                  (etcODACPolicy outSys c w e T I₀ L N hL hNpos hM G
                    (uRollouts ω) (yRollouts ω) uData) w e)
                (odacTrajectorySet outSys w e Mset) T} := by
  intro degN degLog C_y _hCy I_min
  let d := degN + degLog
  let K_scale : ℝ := 12 ^ degN * 3 ^ degLog * C_y
  have hKscale : 0 < K_scale := by positivity
  let thresh : ℝ := (1 / 60 : ℝ) / (3 * K_scale)
  have hthresh : 0 < thresh := by positivity
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₀, hK₀⟩ := htend thresh hthresh
  let k : ℕ := max K₀ (max 7 (Nat.ceil I_min))
  have hk_ge_K₀ : K₀ ≤ k := le_max_left _ _
  have hk : 7 ≤ k := (le_max_left 7 _).trans (le_max_right K₀ _)
  have hk_ceil : Nat.ceil I_min ≤ k := (le_max_right 7 _).trans (le_max_right K₀ _)
  obtain ⟨h11, h3k, _, _⟩ := ce_L_bounds k hk
  obtain ⟨_, hk_le_I₀, _, hNI_le_twoPow2k, _⟩ := ce_schedule_bounds k hk
  let L := Nat.ceil ((3 * (k : ℝ)) * Real.log 2)
  let N := 4 * L
  let I₀ := (2 ^ (2 * k) + N - 1) / N
  let T := 2 ^ (3 * k)
  have hL : 0 < L := by omega
  have hNpos : 0 < N := by omega
  have hM := isConvexControllerSet_ceMset L
  have hkI : I_min ≤ (I₀ : ℝ) := by
    have h1 : I_min ≤ (Nat.ceil I_min : ℝ) := Nat.le_ceil I_min
    have h2 : (Nat.ceil I_min : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ceil
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : (k : ℝ) ≤ (I₀ : ℝ) := by
      dsimp [I₀, N, L]
      exact_mod_cast (h3.le.trans hk_le_I₀)
    linarith
  obtain ⟨Ω, _, P, _, uRollouts, wRollouts, eRollouts, xRollouts, yRollouts,
    hCS, hObs, hEpsPos, hwb, heb, he0, hCost, hReg1, hReg2, hL_lt', hL2, hI0, h2NI',
    hSchedLo, hSchedHi, huMeas, hwMeas, heMeas, hIndep, huRad, huweIndep,
    hwRollB, heRollB, hxRoll0, heRoll0, hxRollTraj, hyRollTraj,
    huDataNorm, huDataSum, hxData0, hxDataClean, hyDataClean, hpe2, hpe1, hδPos, hRegret⟩ :=
    ce_master_witness k L N I₀ T hk rfl rfl rfl rfl hL hNpos
  refine ⟨L, N, I₀, T, hL, hNpos, ceOutSys, 1 / 2, 1, 1, 1, 2,
    ceCost (N * I₀), ceStateNoise (N * I₀), ceMeasNoise (N * I₀), ceMset L, hM,
    ceUData (L + 4) N, controlTrajectory ceOutSys.A ceOutSys.B 0 (ceUData (L + 4) N),
    fun t ↦ ceOutSys.C *ᵥ controlTrajectory ceOutSys.A ceOutSys.B 0 (ceUData (L + 4) N) t,
    Ω, inferInstance, P, inferInstance,
    uRollouts, wRollouts, eRollouts, xRollouts, yRollouts,
    hCS, hObs, hEpsPos, hwb, heb, he0, zero_lt_one, hCost, hReg1, hReg2, hL_lt', hL2,
    hkI, hI0, h2NI', hSchedLo, hSchedHi, huMeas, hwMeas, heMeas, hIndep, huRad, huweIndep,
    hwRollB, heRollB, hxRoll0, heRoll0, hxRollTraj, hyRollTraj,
    huDataNorm, huDataSum, hxData0, hxDataClean, hyDataClean, hpe2, hpe1, hδPos, ?_⟩
  have hdist := hK₀ k hk_ge_K₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hpow_lt : (k : ℝ) ^ d < thresh * (2 : ℝ) ^ k := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact (div_lt_iff₀ h2pos).mp hdist
  have hN_le : (N : ℝ) ≤ 12 * (k : ℝ) := by
    have : N ≤ 12 * k := by dsimp [N, L]; omega
    exact_mod_cast this
  have hlogT_le : Real.log (T : ℝ) ≤ 3 * (k : ℝ) := by
    dsimp [T]
    rw [ce_log_T_eq]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := by
    dsimp [T]
    rw [ce_log_T_eq]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hPoly_le :
      C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog ≤
        K_scale * (k : ℝ) ^ d := by
    have hNpow : (N : ℝ) ^ degN ≤ (12 : ℝ) ^ degN * (k : ℝ) ^ degN := by
      calc (N : ℝ) ^ degN ≤ (12 * (k : ℝ)) ^ degN :=
            pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le degN
        _ = (12 : ℝ) ^ degN * (k : ℝ) ^ degN := mul_pow 12 (k : ℝ) degN
    have hLogpow : (Real.log (T : ℝ)) ^ degLog ≤ (3 : ℝ) ^ degLog * (k : ℝ) ^ degLog := by
      calc (Real.log (T : ℝ)) ^ degLog ≤ (3 * (k : ℝ)) ^ degLog :=
            pow_le_pow_left₀ hlogT_nn hlogT_le degLog
        _ = (3 : ℝ) ^ degLog * (k : ℝ) ^ degLog := mul_pow 3 (k : ℝ) degLog
    calc C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog
        ≤ C_y * ((12 : ℝ) ^ degN * (k : ℝ) ^ degN) *
            ((3 : ℝ) ^ degLog * (k : ℝ) ^ degLog) := by gcongr
      _ = K_scale * ((k : ℝ) ^ degN * (k : ℝ) ^ degLog) := by
            dsimp [K_scale]; ring
      _ = K_scale * (k : ℝ) ^ d := by
            rw [← pow_add]
  have hScale_lt :
      C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog * (1 + (2 : ℝ)) <
        (1 / 60 : ℝ) * (2 : ℝ) ^ k := by
    calc C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog * (1 + (2 : ℝ))
        ≤ (K_scale * (k : ℝ) ^ d) * 3 := by nlinarith
      _ = (3 * K_scale) * (k : ℝ) ^ d := by ring
      _ < (3 * K_scale) * (thresh * (2 : ℝ) ^ k) :=
          mul_lt_mul_of_pos_left hpow_lt (by positivity)
      _ = (1 / 60 : ℝ) * (2 : ℝ) ^ k := by
          dsimp [thresh]
          field_simp [hKscale.ne']
  have hT_rpow : (T : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ (2 * k) := by
    dsimp [T]
    rw [ce_T_rpow_two_thirds]
    push_cast
    rfl
  have hGap :
      C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog *
          ((1 + (2 : ℝ)) * (T : ℝ) ^ ((2 : ℝ) / 3)) <
        ((T - N * I₀ - 2 : ℕ) : ℝ) / 20 := by
    have hLhs_lt :
        C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog *
            ((1 + (2 : ℝ)) * (T : ℝ) ^ ((2 : ℝ) / 3)) <
          (1 / 60 : ℝ) * (2 : ℝ) ^ (3 * k) := by
      have hpow2k_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
      calc C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog *
              ((1 + (2 : ℝ)) * (T : ℝ) ^ ((2 : ℝ) / 3))
          = (C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog * (1 + (2 : ℝ))) *
              (2 : ℝ) ^ (2 * k) := by rw [hT_rpow]; ring
        _ < ((1 / 60 : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ (2 * k) :=
            mul_lt_mul_of_pos_right hScale_lt hpow2k_pos
        _ = (1 / 60 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) := by ring
        _ = (1 / 60 : ℝ) * (2 : ℝ) ^ (3 * k) := by
            rw [← pow_add]; congr 2; omega
    have hSubCast :
        ((T - N * I₀ - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (3 * k) - ((N * I₀ : ℕ) : ℝ) - 2 := by
      have hle : N * I₀ + 2 ≤ T := by
        have h1 : 4 ≤ T := by
          dsimp [T]
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        have hNI_leT : 2 * (N * I₀) ≤ T := by
          obtain ⟨_, _, _, _, h2NI_loc⟩ := ce_schedule_bounds k hk
          exact h2NI_loc
        have hNI_pos : 1 ≤ N * I₀ := by
          have hpow4 : 4 ≤ 2 ^ (2 * k) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
          have hPow2k_loc : 2 ^ (2 * k) ≤ N * I₀ :=
            (ce_schedule_bounds k hk).2.2.1
          omega
        omega
      have hNat : ((T - N * I₀ - 2 : ℕ) : ℝ) = (T : ℝ) - ((N * I₀ : ℕ) : ℝ) - 2 := by
        have hsub : T - N * I₀ - 2 + (N * I₀ + 2) = T := by omega
        have hcast : ((T - N * I₀ - 2 : ℕ) : ℝ) + ((N * I₀ + 2 : ℕ) : ℝ) = (T : ℝ) := by
          exact_mod_cast hsub
        rw [Nat.cast_add, Nat.cast_ofNat] at hcast
        linarith
      rw [hNat]
      dsimp [T]
      push_cast
      rfl
    have hNI_leR : ((N * I₀ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * k) := by
      dsimp [N, I₀, L]
      exact_mod_cast hNI_le_twoPow2k
    have h2k_le_3k : 8 * (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (3 * k) := by
      have : 8 * 2 ^ (2 * k) ≤ 2 ^ (3 * k) := by
        calc 8 * 2 ^ (2 * k) = 2 ^ 3 * 2 ^ (2 * k) := by norm_num
          _ = 2 ^ (3 + 2 * k) := (pow_add 2 3 (2 * k)).symm
          _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have h2_le_3k : (2 : ℝ) ≤ (2 : ℝ) ^ (3 * k) / 12 := by
      have : 24 ≤ 2 ^ (3 * k) := by
        calc 24 ≤ 2 ^ 5 := by decide
          _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      have h24 : (24 : ℝ) ≤ (2 : ℝ) ^ (3 * k) := by exact_mod_cast this
      linarith
    have hRhs_ge : (1 / 60 : ℝ) * (2 : ℝ) ^ (3 * k) ≤ ((T - N * I₀ - 2 : ℕ) : ℝ) / 20 := by
      rw [hSubCast]
      linarith
    exact hLhs_lt.trans_le hRhs_ge
  have hSetUniv :
      {ω : Ω |
        C_y * (N : ℝ) ^ degN * (Real.log (T : ℝ)) ^ degLog *
            ((1 + (2 : ℝ)) * (T : ℝ) ^ ((2 : ℝ) / 3)) <
          policyRegret (ceCost (N * I₀))
            (etcODACPolicy ceOutSys (ceCost (N * I₀)) (ceStateNoise (N * I₀))
              (ceMeasNoise (N * I₀)) T I₀ L N hL hNpos hM 1
              (uRollouts ω) (yRollouts ω) (ceUData (L + 4) N))
            (noisyOutputTrajectory ceOutSys 0
              (etcODACPolicy ceOutSys (ceCost (N * I₀)) (ceStateNoise (N * I₀))
                (ceMeasNoise (N * I₀)) T I₀ L N hL hNpos hM 1
                (uRollouts ω) (yRollouts ω) (ceUData (L + 4) N))
              (ceStateNoise (N * I₀)) (ceMeasNoise (N * I₀)))
            (odacTrajectorySet ceOutSys (ceStateNoise (N * I₀)) (ceMeasNoise (N * I₀))
              (ceMset L)) T} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hGap.trans_le (hRegret ω)
  have hPuniv : P.real Set.univ = 1 := by simp [Measure.real]
  rw [hSetUniv, hPuniv]
  have hexp : 4 * Real.exp (-(2 : ℝ) ^ 2) ≤ 4 / 5 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by
      have h1 := Real.add_one_le_exp (4 : ℝ)
      linarith
    have hneg : Real.exp (-(2 : ℝ) ^ 2) = (Real.exp 4)⁻¹ := by
      rw [show -(2 : ℝ) ^ 2 = -(4 : ℝ) by norm_num, Real.exp_neg]
    rw [hneg]
    have hinv : (Real.exp 4)⁻¹ ≤ (5 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h4
    linarith
  exact lt_of_le_of_lt hexp (by norm_num)

private lemma ce_L_seven : Nat.ceil ((3 * ((7 : ℕ) : ℝ)) * Real.log 2) = 15 := by
  rw [Nat.ceil_eq_iff (by decide)]
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  constructor <;> norm_num <;> linarith

private lemma ce_master_witness_at (k L N I₀ T : ℕ) (hk : 7 ≤ k)
    (hL_eq : L = Nat.ceil ((3 * (k : ℝ)) * Real.log 2))
    (hN_eq : N = 4 * L)
    (hI₀_eq : I₀ = (2 ^ (2 * k) + N - 1) / N)
    (hT_eq : T = 2 ^ (3 * k)) :
    let hL : 0 < L := by
      subst hL_eq
      have h11 := (ce_L_bounds k hk).1
      omega
    let hNpos : 0 < N := by
      subst hN_eq hL_eq
      have h11 := (ce_L_bounds k hk).1
      omega
    let hM := isConvexControllerSet_ceMset L
    let c := ceCost (N * I₀)
    let w := ceStateNoise (N * I₀)
    let e := ceMeasNoise (N * I₀)
    let uData := ceUData (L + 4) N
    let xData := controlTrajectory ceOutSys.A ceOutSys.B 0 uData
    let yData := fun t ↦ ceOutSys.C *ᵥ xData t
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (uRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ)
      (wRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ)
      (eRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ)
      (xRollouts : Ω → Fin I₀ → ℕ → Fin 2 → ℝ)
      (yRollouts : Ω → Fin I₀ → ℕ → Fin 1 → ℝ),
      IsControllableStable ceOutSys.toLTIMatrices (1 / 2) ∧
      Matrix.IsControllable ceOutSys.Aᵀ ceOutSys.Cᵀ ∧
      (0 : ℝ) < 1 ∧
      IsBoundedDisturbance w 1 ∧
      IsBoundedDisturbance e 1 ∧
      e 0 = 0 ∧
      IsAdversarialConvexCost c 1 ∧
      IsHorizonRegime 1 2 L N T ∧
      IsHorizonRegime 1 1 L N T ∧
      (L : ℝ) < Real.log (T : ℝ) + 1 ∧
      2 ≤ L ∧ 0 < I₀ ∧ 2 * (N * I₀) ≤ T ∧
      (T : ℝ) ^ ((2 : ℝ) / 3) ≤ ((N * I₀ : ℕ) : ℝ) ∧
      ((N * I₀ : ℕ) : ℝ) ≤ 2 * (T : ℝ) ^ ((2 : ℝ) / 3) ∧
      (∀ (kIdx : Fin I₀) (t : Fin N) (j : Fin 1),
        Measurable (fun ω ↦ uRollouts ω kIdx t.1 j)) ∧
      (∀ (kIdx : Fin I₀) (t : Fin N) (r : Fin 2),
        Measurable (fun ω ↦ wRollouts ω kIdx t.1 r)) ∧
      (∀ (kIdx : Fin I₀) (t : Fin (N + 1)) (q : Fin 1),
        Measurable (fun ω ↦ eRollouts ω kIdx t.1 q)) ∧
      iIndepFun
        (fun idx : Fin I₀ × Fin N × Fin 1 ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P ∧
      (∀ (kIdx : Fin I₀) (t : Fin N) (j : Fin 1),
        (∀ ω, uRollouts ω kIdx t.1 j ∈ ({-1, 1} : Set ℝ)) ∧
          ∫ ω, uRollouts ω kIdx t.1 j ∂P = 0) ∧
      IndepFun
        (fun ω (idx : Fin I₀ × Fin N × Fin 1) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
        (fun ω (idx : Fin I₀ × Fin N × (Fin 2 ⊕ Fin (N + 1) × Fin 1)) ↦
          match idx.2.2 with
          | Sum.inl r => wRollouts ω idx.1 idx.2.1.1 r
          | Sum.inr ⟨s, q⟩ => eRollouts ω idx.1 s.1 q) P ∧
      (∀ ω, ∀ kIdx : Fin I₀, IsBoundedDisturbance (wRollouts ω kIdx) 1) ∧
      (∀ ω, ∀ kIdx : Fin I₀, IsBoundedDisturbance (eRollouts ω kIdx) 1) ∧
      (∀ ω, ∀ kIdx : Fin I₀, xRollouts ω kIdx 0 = 0) ∧
      (∀ ω, ∀ kIdx : Fin I₀, eRollouts ω kIdx 0 = 0) ∧
      (∀ ω, ∀ kIdx : Fin I₀, ∀ t : ℕ,
        xRollouts ω kIdx (t + 1) =
          ceOutSys.A *ᵥ xRollouts ω kIdx t +
            ceOutSys.B *ᵥ uRollouts ω kIdx t + wRollouts ω kIdx t) ∧
      (∀ ω, ∀ kIdx : Fin I₀, ∀ t : ℕ,
        yRollouts ω kIdx t = ceOutSys.C *ᵥ xRollouts ω kIdx t + eRollouts ω kIdx t) ∧
      (∀ t < N, euclideanVecNorm (uData t) = 1 / Real.sqrt (N : ℝ)) ∧
      (∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) ∧
      xData 0 = 0 ∧
      Matrix.IsCleanLTITrajectory ceOutSys.A ceOutSys.B (N + 1) uData xData ∧
      (∀ t ≤ N + 1, yData t = ceOutSys.C *ᵥ xData t) ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 2) N uData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData ∧
      (0 : ℝ) < 2 ∧
      (∀ ω : Ω,
        ((T - N * I₀ - 2 : ℕ) : ℝ) / 20 ≤
          policyRegret c
            (etcODACPolicy ceOutSys c w e T I₀ L N hL hNpos hM 1
              (uRollouts ω) (yRollouts ω) uData)
            (noisyOutputTrajectory ceOutSys 0
              (etcODACPolicy ceOutSys c w e T I₀ L N hL hNpos hM 1
                (uRollouts ω) (yRollouts ω) uData) w e)
            (odacTrajectorySet ceOutSys w e (ceMset L)) T) := by
  subst hL_eq hN_eq hI₀_eq hT_eq
  have hL : 0 < Nat.ceil ((3 * (k : ℝ)) * Real.log 2) := by
    have h11 := (ce_L_bounds k hk).1
    omega
  have hNpos : 0 < 4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2) := by omega
  exact ce_master_witness k (Nat.ceil ((3 * (k : ℝ)) * Real.log 2))
    (4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2))
    ((2 ^ (2 * k) + 4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2) - 1) /
      (4 * Nat.ceil ((3 * (k : ℝ)) * Real.log 2)))
    (2 ^ (3 * k)) hk rfl rfl rfl rfl hL hNpos

/-- Standing-hypothesis non-vacuity witness for Theorem 4 (`\label{thm: output result}`):
all standing and local hypotheses hold simultaneously with concrete $k = 7$ logarithmic parameters
`I₀ = 274`, `L = 15`, `N = 60`, `T = 2 ^ 21`, and `δ = 2` on the non-degenerate controllable
and observable 2-state, 1-output LTI system `ceOutSys`. -/
theorem exists_thm_output_result_standing_witness :
    ∃ (outSys : OutputLTIMatrices 2 1 1) (ρ ε D G δ : ℝ)
      (c : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (w : ℕ → Fin 2 → ℝ) (e : ℕ → Fin 1 → ℝ)
      (Mset : Set (Fin 15 → Matrix (Fin 1) (Fin 1) ℝ))
      (_ : IsConvexControllerSet 15 Mset D)
      (uData : ℕ → Fin 1 → ℝ) (xData : ℕ → Fin 2 → ℝ) (yData : ℕ → Fin 1 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (uRollouts : Ω → Fin 274 → ℕ → Fin 1 → ℝ)
      (wRollouts : Ω → Fin 274 → ℕ → Fin 2 → ℝ)
      (eRollouts : Ω → Fin 274 → ℕ → Fin 1 → ℝ)
      (xRollouts : Ω → Fin 274 → ℕ → Fin 2 → ℝ)
      (yRollouts : Ω → Fin 274 → ℕ → Fin 1 → ℝ),
      IsControllableStable outSys.toLTIMatrices ρ ∧
      Matrix.IsControllable outSys.Aᵀ outSys.Cᵀ ∧
      0 < ε ∧ IsBoundedDisturbance w ε ∧ IsBoundedDisturbance e ε ∧ e 0 = 0 ∧
      0 < G ∧ IsAdversarialConvexCost c G ∧
      IsHorizonRegime 1 2 15 60 (2 ^ 21) ∧
      IsHorizonRegime 1 1 15 60 (2 ^ 21) ∧
      (15 : ℝ) < Real.log ((2 ^ 21 : ℕ) : ℝ) + 1 ∧
      2 ≤ (15 : ℕ) ∧ 0 < (274 : ℕ) ∧ 2 * (60 * 274) ≤ 2 ^ 21 ∧
      ((2 ^ 21 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ ((60 * 274 : ℕ) : ℝ) ∧
      ((60 * 274 : ℕ) : ℝ) ≤ 2 * ((2 ^ 21 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ∧
      (∀ (k : Fin 274) (t : Fin 60) (j : Fin 1), Measurable (fun ω ↦ uRollouts ω k t.1 j)) ∧
      (∀ (k : Fin 274) (t : Fin 60) (r : Fin 2), Measurable (fun ω ↦ wRollouts ω k t.1 r)) ∧
      (∀ (k : Fin 274) (t : Fin 61) (q : Fin 1),
        Measurable (fun ω ↦ eRollouts ω k t.1 q)) ∧
      iIndepFun
        (fun idx : Fin 274 × Fin 60 × Fin 1 ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P ∧
      (∀ (k : Fin 274) (t : Fin 60) (j : Fin 1),
        (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0) ∧
      IndepFun
        (fun ω (idx : Fin 274 × Fin 60 × Fin 1) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
        (fun ω (idx : Fin 274 × Fin 60 × (Fin 2 ⊕ Fin 61 × Fin 1)) ↦
          match idx.2.2 with
          | Sum.inl r => wRollouts ω idx.1 idx.2.1.1 r
          | Sum.inr ⟨s, q⟩ => eRollouts ω idx.1 s.1 q) P ∧
      (∀ ω, ∀ k : Fin 274, IsBoundedDisturbance (wRollouts ω k) ε) ∧
      (∀ ω, ∀ k : Fin 274, IsBoundedDisturbance (eRollouts ω k) ε) ∧
      (∀ ω, ∀ k : Fin 274, xRollouts ω k 0 = 0) ∧
      (∀ ω, ∀ k : Fin 274, eRollouts ω k 0 = 0) ∧
      (∀ ω, ∀ k : Fin 274, ∀ t : ℕ,
        xRollouts ω k (t + 1) =
          outSys.A *ᵥ xRollouts ω k t + outSys.B *ᵥ uRollouts ω k t + wRollouts ω k t) ∧
      (∀ ω, ∀ k : Fin 274, ∀ t : ℕ,
        yRollouts ω k t = outSys.C *ᵥ xRollouts ω k t + eRollouts ω k t) ∧
      (∀ t < 60, euclideanVecNorm (uData t) = 1 / Real.sqrt 60) ∧
      (∑ t : Fin 60, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) ∧
      xData 0 = 0 ∧
      Matrix.IsCleanLTITrajectory outSys.A outSys.B 61 uData xData ∧
      (∀ t ≤ 61, yData t = outSys.C *ᵥ xData t) ∧
      Matrix.IsSeqPersistentlyExciting (15 + 2 * 2) 60 uData ∧
      Matrix.IsSeqPersistentlyExciting (15 + 2 * 1) 60 uData ∧
      δ = 2 ∧ 0 < δ := by
  obtain ⟨Ω, _, P, _, uRollouts, wRollouts, eRollouts, xRollouts, yRollouts,
    hCS, hObs, hEpsPos, hwb, heb, he0, hCost, hReg1, hReg2, hL_lt, hL2, hI0, h2NI,
    hSchedLo, hSchedHi, huMeas, hwMeas, heMeas, hIndep, huRad, _huweIndep,
    hwRollB, heRollB, hxRoll0, heRoll0, hxRollTraj, hyRollTraj,
    huDataNorm, huDataSum, hxData0, hxDataClean, hyDataClean, hpe2, hpe1, hδPos, _⟩ :=
    ce_master_witness_at 7 15 60 274 (2 ^ 21) le_rfl ce_L_seven.symm rfl (by decide) rfl
  refine ⟨ceOutSys, 1 / 2, 1, 1, 1, 2,
    ceCost (60 * 274), ceStateNoise (60 * 274), ceMeasNoise (60 * 274), ceMset 15,
    isConvexControllerSet_ceMset 15,
    ceUData (15 + 4) 60, controlTrajectory ceOutSys.A ceOutSys.B 0 (ceUData (15 + 4) 60),
    fun t ↦ ceOutSys.C *ᵥ controlTrajectory ceOutSys.A ceOutSys.B 0 (ceUData (15 + 4) 60) t,
    Ω, inferInstance, P, inferInstance,
    uRollouts, wRollouts, eRollouts, xRollouts, yRollouts,
    hCS, hObs, hEpsPos, hwb, heb, he0, zero_lt_one, hCost, hReg1, hReg2, hL_lt,
    hL2, hI0, h2NI, hSchedLo, hSchedHi, huMeas, hwMeas, heMeas, hIndep, huRad, ?_,
    hwRollB, heRollB, hxRoll0, heRoll0, hxRollTraj, hyRollTraj,
    huDataNorm, huDataSum, hxData0, hxDataClean, hyDataClean, hpe2, hpe1, rfl, hδPos⟩
  convert _huweIndep using 1
  ext ω ⟨k, t, r | ⟨s, q⟩⟩ <;> rfl

end PublicTheorems

end Papers.arxiv_2308_08138
