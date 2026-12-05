module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Chen, Liliaokeawawa Cothren, Jorge
   Cortes, Emiliano Dall'Anese, "Online Regulation of Dynamical Systems to Solutions of
   Constrained Optimization Problems", arXiv:2311.18020 (v2), https://arxiv.org/abs/2311.18020.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18020.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Intended-Domain Witness and Counterexamples (`arXiv:2311.18020v2`)

This module provides:
1. **Joint intended-domain non-vacuity witness (`exists_joint_intended_domain_witness`)**: a
   non-degenerate $2$-state, $1$-input, $1$-disturbance linear-quadratic regulation instance with
   an active input constraint at $u^* = 2$ and positive KKT multiplier $\lambda^* = 2$,
   simultaneously satisfying `PlantModel`, `HasSteadyStateMap` (Assumption 1), `IsPlantExpStable`
   (Assumption 2), `ControlProblem`, `HasInputSetRegularity` (Assumption 3),
   `HasOptimizerRegularity` (Assumption 4), and `HasControllerFeasibility` (Assumption 5).
2. **Compiling counterexamples for source statement discrepancies
   (`README.md#formalization-notes`)**:
   - `counterexample_prop31_without_mfcq`: Assumption 3 alone ($\nabla \gamma_i(u) \ne 0$
     individually) does not prevent opposing active gradients for $m = 2$; on
     $\mathcal{U}_c = \{u \in \mathbb{R}^2 \mid u_1 \le 0,\; -u_1 + u_2^2 \le 0\} = \{(0, 0)\}$,
     $F_1(0, 0) = (0, 1)^\top \ne 0$, driving any trajectory starting at $u(0) = (0, 0)$ out of
     $\mathcal{U}_c$.
   - `counterexample_prop32_without_cq`: without a polyhedral constraint qualification on the QP
     constraints, $x \mapsto F_1(x, 0)$ jumps discontinuously from $1$ at $x = 0$ to $-x / 2$ for
     $x \in (0, 1)$, refuting local Lipschitz continuity at $x = 0$.
   - `counterexample_lem33_alpha0_denominator`: using $(\ell_{F_x} \ell_{h_u} + d_5)$ instead of
     $(d_4 \ell_{h_u} + d_5)$ in the printed $\alpha_0$ upper bound of Lemma 3.3 yields
     $d_0 > \sqrt{d_1 / d_2}\, r_0$ and $\mathcal{X}_1 \not\subseteq \mathcal{X}_0$ whenever
     $d_4 > \ell_{F_x} > 0$.
   - `counterexample_thm35_lyapunov_spectral_bound`: for a non-normal Hurwitz matrix $E$ with
     eigenvalues $-1, -3$, the Lyapunov equation $P E + E^\top P = -2 I_2$ does not imply
     $v^\top P v \le \frac{2}{2 \cdot 1} \|v\|^2$.

## Main declarations

* `Papers.«arxiv-2311.18020».exists_joint_intended_domain_witness`.
* `Papers.«arxiv-2311.18020».counterexample_prop31_without_mfcq`.
* `Papers.«arxiv-2311.18020».counterexample_prop32_without_cq`.
* `Papers.«arxiv-2311.18020».counterexample_lem33_alpha0_denominator`.
* `Papers.«arxiv-2311.18020».counterexample_thm35_lyapunov_spectral_bound`.

## Source correspondence

* `main_final.tex`:
  - Assumptions 1–5 (`\label{as:steadyStateMap}`, `\label{as:stabilityPlant}`,
    `\label{as:compactnessofUc}`, `\label{as:openloop}`, `\label{as:feasibility}`):
    `exists_joint_intended_domain_witness`.
  - Proposition 3.1 (`\label{forward-invariant-Uc-proposition}`):
    `counterexample_prop31_without_mfcq`.
  - Proposition 3.2 (`\label{LipschitzofF}`):
    `counterexample_prop32_without_cq`.
  - Lemma 3.3 (`\label{forward-invariant-X}`):
    `counterexample_lem33_alpha0_denominator`.
  - Theorem 3.5 (`\label{thm:stability}`, proof Eq. at line 492):
    `counterexample_thm35_lyapunov_spectral_bound`.

See `README.md#formalization-notes` for details.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2311_18020

/-! ### 1. Common Calculus and Linear-Algebra Helpers -/

private abbrev R1 := EuclideanSpace ℝ (Fin 1)
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e1 (i : Fin 1) : R1 := EuclideanSpace.single i (1 : ℝ)
private noncomputable def e2 (i : Fin 2) : R2 := EuclideanSpace.single i (1 : ℝ)

private noncomputable def proj1 (i : Fin 1) : StrongDual ℝ R1 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private noncomputable def proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj1_apply (i : Fin 1) (u : R1) : proj1 i u = u i := rfl
private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma inner_e1_left (i : Fin 1) (u : R1) : ⟪e1 i, u⟫_ℝ = u i := by
  simp [e1, EuclideanSpace.inner_single_left]

private lemma inner_e2_left (i : Fin 2) (x : R2) : ⟪e2 i, x⟫_ℝ = x i := by
  simp [e2, EuclideanSpace.inner_single_left]

private lemma hasGradientAt_proj1 (i : Fin 1) (u : R1) :
    HasGradientAt (fun v : R1 ↦ v i) (e1 i) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ R1 (e1 i) = proj1 i := by
    ext y
    simp [inner_e1_left, proj1_apply]
  rw [hdual]
  exact (proj1 i).hasFDerivAt

private lemma hasGradientAt_proj2 (i : Fin 2) (x : R2) :
    HasGradientAt (fun y : R2 ↦ y i) (e2 i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ R2 (e2 i) = proj2 i := by
    ext y
    simp [inner_e2_left, proj2_apply]
  rw [hdual]
  exact (proj2 i).hasFDerivAt

private lemma hasGradientAt_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {v x : E} (h : HasGradientAt f v x) :
    HasGradientAt (fun y ↦ -f y) (-v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact h.hasFDerivAt.neg

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {u v x : E}
    (hf : HasGradientAt f u x) (hg : HasGradientAt g v x) :
    HasGradientAt (fun y ↦ f y + g y) (u + v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {v x : E} (h : HasGradientAt f v x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y - c) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact h.hasFDerivAt.sub_const c

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {v x : E} (h : HasGradientAt f v x) :
    HasGradientAt (fun y ↦ c * f y) (c • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact h.hasFDerivAt.const_mul c

private lemma hasGradientAt_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    HasGradientAt (fun _ : E ↦ (0 : ℝ)) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_const (0 : ℝ) x

private lemma hasGradientAt_sq_sub1 (i : Fin 1) (c : ℝ) (u : R1) :
    HasGradientAt (fun v : R1 ↦ (v i - c) ^ 2) ((2 * (u i - c)) • e1 i) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun v : R1 ↦ v i - c) (proj1 i) u :=
    (proj1 i).hasFDerivAt.sub_const c
  convert HasFDerivAt.pow h1 2 using 1
  ext y
  simp [pow_one, inner_e1_left, proj1_apply]

private lemma hasGradientAt_sq_sub2 (i : Fin 2) (c : ℝ) (x : R2) :
    HasGradientAt (fun y : R2 ↦ (y i - c) ^ 2) ((2 * (x i - c)) • e2 i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : R2 ↦ y i - c) (proj2 i) x :=
    (proj2 i).hasFDerivAt.sub_const c
  convert HasFDerivAt.pow h1 2 using 1
  ext y
  simp [pow_one, inner_e2_left, proj2_apply]

private lemma locallyLipschitzOn_const {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    (s : Set α) (c : β) : LocallyLipschitzOn s (fun _ : α ↦ c) :=
  fun _ _ ↦ ⟨0, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma locallyLipschitzOn_of_lipschitzWith {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {K : ℝ≥0} {f : α → β} (hf : LipschitzWith K f) (s : Set α) :
    LocallyLipschitzOn s f :=
  fun _ _ ↦ ⟨K, univ, univ_mem, fun _ _ _ _ ↦ hf _ _⟩

private lemma continuous_toLp1 : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : R1)) := by
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : R1)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]
  exact hlip.continuous

private lemma isOpen_coordIoo1 (i : Fin 1) (a b : ℝ) :
    IsOpen {u : R1 | a < u i ∧ u i < b} := by
  have h : {u : R1 | a < u i ∧ u i < b} = (proj1 i) ⁻¹' Ioo a b := by
    ext u; simp [proj1_apply]
  rw [h]
  exact isOpen_Ioo.preimage (proj1 i).continuous

private lemma isOpen_coordIoo2 (i : Fin 2) (a b : ℝ) :
    IsOpen {x : R2 | a < x i ∧ x i < b} := by
  have h : {x : R2 | a < x i ∧ x i < b} = (proj2 i) ⁻¹' Ioo a b := by
    ext x; simp [proj2_apply]
  rw [h]
  exact isOpen_Ioo.preimage (proj2 i).continuous

private lemma isConnected_coordIoo1 (i : Fin 1) {a b : ℝ} (hab : a < b) :
    IsConnected {u : R1 | a < u i ∧ u i < b} := by
  have h : {u : R1 | a < u i ∧ u i < b} = (proj1 i) ⁻¹' Ioo a b := by
    ext u; simp [proj1_apply]
  rw [h]
  refine ⟨⟨WithLp.toLp 2 fun _ ↦ (a + b) / 2, ?_⟩, ?_⟩
  · simp [proj1_apply]; constructor <;> linarith
  · exact ((convex_Ioo a b).linear_preimage (proj1 i).toLinearMap).isPreconnected

private lemma isConnected_coordIoo2 (i : Fin 2) {a b : ℝ} (hab : a < b) :
    IsConnected {x : R2 | a < x i ∧ x i < b} := by
  have h : {x : R2 | a < x i ∧ x i < b} = (proj2 i) ⁻¹' Ioo a b := by
    ext x; simp [proj2_apply]
  rw [h]
  refine ⟨⟨WithLp.toLp 2 fun _ ↦ (a + b) / 2, ?_⟩, ?_⟩
  · simp [proj2_apply]; constructor <;> linarith
  · exact ((convex_Ioo a b).linear_preimage (proj2 i).toLinearMap).isPreconnected

private lemma isCompact_coordIcc1 (a b : ℝ) :
    IsCompact {u : R1 | a ≤ u 0 ∧ u 0 ≤ b} := by
  have h : {u : R1 | a ≤ u 0 ∧ u 0 ≤ b} = (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' Icc a b := by
    ext u
    simp only [mem_ofPred_eq, mem_image, mem_Icc]
    constructor
    · intro hu
      refine ⟨u 0, hu, ?_⟩
      ext i; fin_cases i; simp
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  rw [h]
  exact isCompact_Icc.image continuous_toLp1

private lemma ofLp_eq_zero_iff_fin2 (v : R2) : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;> simp [h0, h1]

/-! ### 2. Intended-Domain Joint Non-Vacuity Witness -/

private noncomputable def witPlantFCLM : (R2 × R1 × R1) →L[ℝ] R2 :=
  let pX0 : StrongDual ℝ (R2 × R1 × R1) := (proj2 0).comp (ContinuousLinearMap.fst ℝ R2 (R1 × R1))
  let pX1 : StrongDual ℝ (R2 × R1 × R1) := (proj2 1).comp (ContinuousLinearMap.fst ℝ R2 (R1 × R1))
  let pU0 : StrongDual ℝ (R2 × R1 × R1) :=
    (proj1 0).comp ((ContinuousLinearMap.fst ℝ R1 R1).comp (ContinuousLinearMap.snd ℝ R2 (R1 × R1)))
  let pW0 : StrongDual ℝ (R2 × R1 × R1) :=
    (proj1 0).comp ((ContinuousLinearMap.snd ℝ R1 R1).comp (ContinuousLinearMap.snd ℝ R2 (R1 × R1)))
  (-pX0 + pU0 + pW0).smulRight (WithLp.toLp 2 ![1, 0]) +
    (-pX1 + pU0).smulRight (WithLp.toLp 2 ![0, 1])

private lemma witPlantFCLM_apply (x : R2) (u w : R1) :
    witPlantFCLM (x, u, w) = WithLp.toLp 2 ![-(x 0 - u 0 - w 0), -(x 1 - u 0)] := by
  ext i; fin_cases i <;> simp [witPlantFCLM, proj1_apply, proj2_apply] <;> ring

private noncomputable def witPlant : PlantModel 2 1 1 where
  X := {x : R2 | -15 < x 0 ∧ x 0 < 15}
  U := {u : R1 | -5 < u 0 ∧ u 0 < 5}
  W := {w : R1 | -5 < w 0 ∧ w 0 < 5}
  Uc := {u : R1 | -2 ≤ u 0 ∧ u 0 ≤ 2}
  Wc := {w : R1 | -1 ≤ w 0 ∧ w 0 ≤ 1}
  f x u w := witPlantFCLM (x, u, w)
  isOpen_X := isOpen_coordIoo2 0 (-15) 15
  isConnected_X := isConnected_coordIoo2 0 (by norm_num)
  isOpen_U := isOpen_coordIoo1 0 (-5) 5
  isConnected_U := isConnected_coordIoo1 0 (by norm_num)
  isOpen_W := isOpen_coordIoo1 0 (-5) 5
  isConnected_W := isConnected_coordIoo1 0 (by norm_num)
  Uc_subset_U _ hu := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  Wc_subset_W _ hw := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  isCompact_Uc := isCompact_coordIcc1 (-2) 2
  isCompact_Wc := isCompact_coordIcc1 (-1) 1
  Uc_nonempty := ⟨0, by simp⟩
  Wc_nonempty := ⟨0, by simp⟩
  contDiff_f := witPlantFCLM.contDiff.of_le le_top
  lipschitz_f := ⟨‖witPlantFCLM‖₊, witPlantFCLM.lipschitzWith⟩

private noncomputable def witHuCLM : R1 →L[ℝ] R2 :=
  (proj1 0).smulRight (WithLp.toLp 2 ![1, 1])

private noncomputable def witHwCLM : R1 →L[ℝ] R2 :=
  (proj1 0).smulRight (WithLp.toLp 2 ![1, 0])

private lemma witHuCLM_apply (u : R1) : witHuCLM u = WithLp.toLp 2 ![u 0, u 0] := by
  ext i; fin_cases i <;> simp [witHuCLM, proj1_apply]

private lemma witHwCLM_apply (w : R1) : witHwCLM w = WithLp.toLp 2 ![w 0, 0] := by
  ext i; fin_cases i <;> simp [witHwCLM, proj1_apply]

private noncomputable def witSS : HasSteadyStateMap witPlant where
  h u w := witHuCLM u + witHwCLM w
  hu := witHuCLM
  hw := witHwCLM
  h_eq_add _ _ := rfl
  mapsTo_X u hu w hw := by
    simp only [witPlant, mem_ofPred_eq, PiLp.add_apply, witHuCLM_apply, witHwCLM_apply,
      Matrix.cons_val_zero] at hu hw ⊢
    constructor <;> linarith [hu.1, hu.2, hw.1, hw.2]
  contDiffOn_hu := witHuCLM.contDiff.contDiffOn.of_le le_top
  contDiffOn_hw := witHwCLM.contDiff.contDiffOn.of_le le_top
  is_equilibrium u _ w _ := by
    ext i; fin_cases i <;>
      simp [witPlant, witPlantFCLM_apply, witHuCLM_apply, witHwCLM_apply]
  unique_equilibrium u _ w _ x _ hfx := by
    have h0 := congr_arg (fun v : R2 ↦ v 0) hfx
    have h1 := congr_arg (fun v : R2 ↦ v 1) hfx
    simp only [witPlant, witPlantFCLM_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext i; fin_cases i <;>
      simp [witHuCLM_apply, witHwCLM_apply] <;> linarith
  locallyLipschitzOn_hw := locallyLipschitzOn_of_lipschitzWith witHwCLM.lipschitzWith _
  locallyLipschitzOn_jac := by
    have hjac : (fun u : R1 ↦ fderiv ℝ (witHuCLM : R1 → R2) u) = fun _ ↦ witHuCLM := by
      ext u; rw [witHuCLM.fderiv]
    rw [hjac]
    exact locallyLipschitzOn_const _ _
  l_hu := ‖witHuCLM‖
  l_hu_nonneg := norm_nonneg _
  norm_jac_le u _ := by
    rw [witHuCLM.fderiv]
  l_hw := ‖witHwCLM‖
  l_hw_nonneg := norm_nonneg _
  lipschitz_hw_Wc w₁ _ w₂ _ := by
    simpa [dist_eq_norm] using witHwCLM.lipschitzWith.dist_le_mul w₁ w₂

private lemma wit_h_apply (u w : R1) :
    witSS.h u w = WithLp.toLp 2 ![u 0 + w 0, u 0] := by
  ext i; fin_cases i <;> simp [witSS, witHuCLM_apply, witHwCLM_apply]

private lemma wit_jacobianH_apply (u θ : R1) :
    jacobianH witSS u θ = WithLp.toLp 2 ![θ 0, θ 0] := by
  change fderiv ℝ witSS.hu u θ = WithLp.toLp 2 ![θ 0, θ 0]
  simp [witSS, witHuCLM.fderiv, witHuCLM_apply]

private lemma wit_diam_xeq_le : Metric.diam (xeq witPlant witSS) ≤ 8 := by
  refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
  rintro x₁ ⟨u₁, hu₁, w₁, hw₁, rfl⟩ x₂ ⟨u₂, hu₂, w₂, hw₂, rfl⟩
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, wit_h_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [witPlant, mem_ofPred_eq] at hu₁ hu₂ hw₁ hw₂
  nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]

private noncomputable def witStab : IsPlantExpStable witPlant witSS where
  a := 1
  k := 1
  r := 10
  r0 := 1
  a_pos := zero_lt_one
  k_pos := zero_lt_one
  r_pos := by norm_num
  r0_pos := zero_lt_one
  r0_lt := by
    have hd := wit_diam_xeq_le
    linarith
  Xr_subset_X := by
    rintro x ⟨x_eq, ⟨u, hu, w, hw, rfl⟩, hx⟩
    have h0 : |x 0 - witSS.h u w 0| < 10 := by
      calc |x 0 - witSS.h u w 0| = ‖(x - witSS.h u w) 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x - witSS.h u w‖ := PiLp.norm_apply_le (x - witSS.h u w) 0
        _ < 10 := hx
    rw [abs_lt] at h0
    simp only [witPlant, mem_ofPred_eq, wit_h_apply, Matrix.cons_val_zero] at hu hw h0 ⊢
    constructor <;> linarith [hu.1, hu.2, hw.1, hw.2, h0.1, h0.2]
  exp_decay uBar _ wBar _ t0 x _ htraj t ht := by
    let g : ℝ → R2 := fun s ↦ Real.exp s • (x s - witSS.h uBar wBar)
    have hderiv : ∀ s ∈ Ici t0, HasDerivWithinAt g 0 (Ici t0) s := by
      intro s hs
      have hx_s : HasDerivWithinAt (fun τ ↦ x τ - witSS.h uBar wBar)
          (witPlant.f (x s) uBar wBar) (Ici t0) s :=
        (htraj.2 s hs).sub_const _
      have hexp : HasDerivWithinAt Real.exp (Real.exp s) (Ici t0) s :=
        (Real.hasDerivAt_exp s).hasDerivWithinAt
      have hprod := hexp.smul hx_s
      have hzero : Real.exp s • witPlant.f (x s) uBar wBar +
          Real.exp s • (x s - witSS.h uBar wBar) = 0 := by
        ext i; fin_cases i <;>
          simp [witPlant, witPlantFCLM_apply, wit_h_apply] <;> ring
      rwa [hzero] at hprod
    have hconst : g t = g t0 :=
      (convex_Ici t0).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hderiv s hs).differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici t0 s hs)]
          simp)
        ht self_mem_Ici
    have hsol : x t - witSS.h uBar wBar =
        Real.exp (-(t - t0)) • (x t0 - witSS.h uBar wBar) := by
      have h1 := congr_arg (fun v : R2 ↦ Real.exp (-t) • v) hconst
      dsimp only [g] at h1
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
        smul_smul, ← Real.exp_add] at h1
      convert h1 using 3
      ring
    rw [hsol, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    ring_nf
    exact le_rfl

private noncomputable def witProb : ControlProblem 2 1 1 2 where
  φ u := (1 / 2 : ℝ) * (u 0) ^ 2
  ψ x := (1 / 2 : ℝ) * ((x 0 - 4) ^ 2 + (x 1 - 4) ^ 2)
  ℓ x := WithLp.toLp 2 ![x 0 - 17]
  γ u := WithLp.toLp 2 ![u 0 - 2, -u 0 - 2]
  contDiff_φ := contDiff_const.mul ((proj1 0).contDiff.pow 2)
  contDiff_ψ := contDiff_const.mul
    ((((proj2 0).contDiff.sub contDiff_const).pow 2).add
      (((proj2 1).contDiff.sub contDiff_const).pow 2))
  contDiff_ℓ := by
    have h : (fun x : R2 ↦ (WithLp.toLp 2 ![x 0 - 17] : R1)) =
        fun x ↦ (x 0 - 17) • e1 0 := by
      ext x i; fin_cases i; simp [e1]
    rw [h]
    exact ((proj2 0).contDiff.sub contDiff_const).smul contDiff_const
  contDiff_γ := by
    have h : (fun u : R1 ↦ (WithLp.toLp 2 ![u 0 - 2, -u 0 - 2] : R2)) =
        fun u ↦ (u 0 - 2) • e2 0 + (-u 0 - 2) • e2 1 := by
      ext u i; fin_cases i <;> simp [e2]
    rw [h]
    exact (((proj1 0).contDiff.sub contDiff_const).smul contDiff_const).add
      (((proj1 0).contDiff.neg.sub contDiff_const).smul contDiff_const)
  locallyLipschitz_grad_φ := by
    have hgrad : (fun u : R1 ↦ gradient (fun v : R1 ↦ (1 / 2 : ℝ) * (v 0) ^ 2) u) =
        fun u ↦ (proj1 0).smulRight (e1 0) u := by
      ext u i
      have hsq : HasGradientAt (fun v : R1 ↦ (v 0) ^ 2) ((2 * u 0) • e1 0) u := by
        simpa using hasGradientAt_sq_sub1 0 0 u
      have hg := hasGradientAt_const_mul (1 / 2 : ℝ) hsq
      rw [hg.gradient]
      fin_cases i; simp [e1, proj1_apply]
    rw [hgrad]
    exact ((proj1 0).smulRight (e1 0)).lipschitzWith.locallyLipschitz
  locallyLipschitz_grad_ψ := by
    let L : R2 →L[ℝ] R2 := (proj2 0).smulRight (e2 0) + (proj2 1).smulRight (e2 1)
    let c : R2 := (-4 : ℝ) • e2 0 + (-4 : ℝ) • e2 1
    have hgrad : (fun x : R2 ↦ gradient
        (fun y : R2 ↦ (1 / 2 : ℝ) * ((y 0 - 4) ^ 2 + (y 1 - 4) ^ 2)) x) =
        fun x ↦ L x + c := by
      ext x i
      have hg := hasGradientAt_const_mul (1 / 2 : ℝ)
        (hasGradientAt_add (hasGradientAt_sq_sub2 0 4 x) (hasGradientAt_sq_sub2 1 4 x))
      rw [hg.gradient]
      fin_cases i <;> simp [L, c, e2, proj2_apply] <;> ring
    rw [hgrad]
    exact (L.lipschitzWith.locallyLipschitz).add (LipschitzWith.const c).locallyLipschitz
  locallyLipschitz_jac_ℓ := by
    let L : R2 →L[ℝ] R1 := (proj2 0).smulRight (e1 0)
    have hfderiv : (fun x : R2 ↦ fderiv ℝ (fun y : R2 ↦ (WithLp.toLp 2 ![y 0 - 17] : R1)) x) =
        fun _ ↦ L := by
      ext x
      have hd : HasFDerivAt (fun y : R2 ↦ (WithLp.toLp 2 ![y 0 - 17] : R1)) L x := by
        have heq : (fun y : R2 ↦ (WithLp.toLp 2 ![y 0 - 17] : R1)) =
            fun y ↦ L y + (-17 : ℝ) • e1 0 := by
          ext y i; fin_cases i; simp [L, e1, proj2_apply]; ring
        rw [heq]
        exact L.hasFDerivAt.add_const _
      rw [hd.fderiv]
    rw [hfderiv]
    exact (LipschitzWith.const L).locallyLipschitz

private lemma wit_fderiv_ℓ_apply (x dx : R2) :
    fderiv ℝ witProb.ℓ x dx 0 = dx 0 := by
  let L : R2 →L[ℝ] R1 := (proj2 0).smulRight (e1 0)
  have hd : HasFDerivAt witProb.ℓ L x := by
    have heq : witProb.ℓ = fun y : R2 ↦ L y + (-17 : ℝ) • e1 0 := by
      ext y i; fin_cases i; simp [witProb, L, e1, proj2_apply]; ring
    rw [heq]
    exact L.hasFDerivAt.add_const _
  rw [hd.fderiv]
  simp [L, e1, proj2_apply]

private lemma wit_fderiv_γ_apply (u du : R1) :
    fderiv ℝ witProb.γ u du = WithLp.toLp 2 ![du 0, -du 0] := by
  let L : R1 →L[ℝ] R2 := (proj1 0).smulRight (WithLp.toLp 2 ![1, -1])
  have hd : HasFDerivAt witProb.γ L u := by
    have heq : witProb.γ = fun v : R1 ↦ L v + WithLp.toLp 2 ![-2, -2] := by
      ext v i; fin_cases i <;> simp [witProb, L, proj1_apply] <;> ring
    rw [heq]
    exact L.hasFDerivAt.add_const _
  rw [hd.fderiv]
  ext i; fin_cases i <;> simp [L, proj1_apply]

private lemma wit_input_reg : HasInputSetRegularity witPlant witProb where
  Uc_eq := by
    ext u
    simp only [witPlant, witProb, mem_ofPred_eq, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  grad_ne_zero i u _ _ := by
    fin_cases i
    · change gradient (fun v : R1 ↦ witProb.γ v 0) u ≠ 0
      have hg : HasGradientAt (fun v : R1 ↦ witProb.γ v 0) (e1 0) u := by
        simpa [witProb] using hasGradientAt_sub_const (hasGradientAt_proj1 0 u) (2 : ℝ)
      rw [hg.gradient]
      intro h0
      have := congr_arg (fun v : R1 ↦ v 0) h0
      simp [e1] at this
    · change gradient (fun v : R1 ↦ witProb.γ v 1) u ≠ 0
      have hg : HasGradientAt (fun v : R1 ↦ witProb.γ v 1) ((-1 : ℝ) • e1 0) u := by
        have h : (fun v : R1 ↦ witProb.γ v 1) = fun v ↦ -(v 0) - 2 := by
          ext v; simp [witProb]
        rw [h]
        simpa using hasGradientAt_sub_const (hasGradientAt_neg (hasGradientAt_proj1 0 u)) (2 : ℝ)
      rw [hg.gradient]
      intro h0
      have := congr_arg (fun v : R1 ↦ v 0) h0
      simp [e1] at this

private noncomputable def witUStar : R1 := WithLp.toLp 2 ![2]
private noncomputable def witW : R1 := WithLp.toLp 2 ![0]

private lemma wit_nlp_obj (u : R1) :
    (targetNonlinearProgram witSS witProb witW).obj u =
      (3 / 2 : ℝ) * (u 0) ^ 2 - 8 * (u 0) + 16 := by
  change witProb.φ u + witProb.ψ (witSS.h u witW) =
    (3 / 2 : ℝ) * (u 0) ^ 2 - 8 * (u 0) + 16
  simp [witProb, wit_h_apply, witW]
  ring

private lemma wit_nlp_ineq0 (u : R1) :
    (targetNonlinearProgram witSS witProb witW).ineqCon (Sum.inl 0) u = 17 - u 0 := by
  change -(witProb.ℓ (witSS.h u witW) 0) = 17 - u 0
  simp [witProb, wit_h_apply, witW]

private lemma wit_nlp_ineq1 (u : R1) :
    (targetNonlinearProgram witSS witProb witW).ineqCon (Sum.inr 0) u = 2 - u 0 := by
  change -(witProb.γ u 0) = 2 - u 0
  simp [witProb]

private lemma wit_nlp_ineq2 (u : R1) :
    (targetNonlinearProgram witSS witProb witW).ineqCon (Sum.inr 1) u = u 0 + 2 := by
  change -(witProb.γ u 1) = u 0 + 2
  simp [witProb]
  ring

private lemma wit_optimizer_reg :
    HasOptimizerRegularity witSS witProb witW witUStar where
  uStar_mem_Uc := by
    simp [witPlant, witUStar]
  isIsolatedLocalMin := by
    let P := targetNonlinearProgram witSS witProb witW
    have hfeas_uStar : P.IsFeasible witUStar := by
      rw [P.isFeasible_iff]
      refine ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩
      rcases j with j | i
      · fin_cases j; simp [P, wit_nlp_ineq0, witUStar]; norm_num
      · fin_cases i <;> simp [P, wit_nlp_ineq1, wit_nlp_ineq2, witUStar]
    have hmin_uStar : IsLocalMinOn P.obj P.feasibleSet witUStar := by
      refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      rw [P.mem_feasibleSet_iff, P.isFeasible_iff] at hy
      have h1 := hy.2 (Sum.inr 0)
      simp only [P, wit_nlp_ineq1] at h1
      simp only [P, wit_nlp_obj, witUStar, Matrix.cons_val_zero]
      nlinarith
    rw [Optimization.isIsolatedLocalMinOn_iff]
    refine ⟨hfeas_uStar, hmin_uStar, Filter.Eventually.of_forall fun y hy hymin ↦ ?_⟩
    rw [P.mem_feasibleSet_iff, P.isFeasible_iff] at hy
    have hy1 := hy.2 (Sum.inr 0)
    have hy2 := hy.2 (Sum.inr 1)
    simp only [P, wit_nlp_ineq1, wit_nlp_ineq2] at hy1 hy2
    by_contra hne
    have hy0_lt : y 0 < 2 := by
      by_contra! hy0_ge
      have hy0_eq : y 0 = 2 := le_antisymm (by linarith) hy0_ge
      exact hne (by ext i; fin_cases i; simpa [witUStar] using hy0_eq)
    obtain ⟨U, hU_nhds, hU_le⟩ := Filter.eventually_iff_exists_mem.1 hymin
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hU_nhds
    let t : ℝ := min (1 / 2) (δ / (2 * (2 - y 0)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    let yt : R1 := (1 - t) • y + t • witUStar
    have hyt_dist : dist yt y < δ := by
      have hdiff : yt - y = t • (witUStar - y) := by
        dsimp only [yt]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hnorm : ‖witUStar - y‖ = 2 - y 0 := by
        rw [EuclideanSpace.norm_eq]
        simp [witUStar, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 - y 0)]
      rw [hnorm]
      calc t * (2 - y 0) ≤ (δ / (2 * (2 - y 0))) * (2 - y 0) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have hyt0 : yt 0 = (1 - t) * y 0 + 2 * t := by
      simp [yt, witUStar]; ring
    have hyt_feas : yt ∈ P.feasibleSet := by
      rw [P.mem_feasibleSet_iff, P.isFeasible_iff]
      refine ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩
      rcases j with j | i
      · fin_cases j; simp [P, wit_nlp_ineq0, hyt0]; nlinarith
      · fin_cases i
        · simp [P, wit_nlp_ineq1, hyt0]; nlinarith
        · simp [P, wit_nlp_ineq2, hyt0]; nlinarith
    have hle := hU_le yt (hball ⟨hyt_dist, hyt_feas⟩)
    simp only [wit_nlp_obj, hyt0] at hle
    have hdiff_id : (3 / 2 : ℝ) * ((1 - t) * y 0 + 2 * t) ^ 2 -
        8 * ((1 - t) * y 0 + 2 * t) + 16 - ((3 / 2 : ℝ) * (y 0) ^ 2 - 8 * y 0 + 16) =
        t * (2 - y 0) * (3 * y 0 - 8 + 3 / 2 * t * (2 - y 0)) := by ring
    have hneg_fac : 3 * y 0 - 8 + 3 / 2 * t * (2 - y 0) < 0 := by nlinarith
    have hprod_neg : t * (2 - y 0) * (3 * y 0 - 8 + 3 / 2 * t * (2 - y 0)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ht_pos (by linarith)) hneg_fac
    linarith
  exists_kkt_licq_sc := by
    let P := targetNonlinearProgram witSS witProb witW
    let lam : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) ![2, 0]
    refine ⟨lam, ?_, ?_, ?_⟩
    · rw [P.isKKTPoint_iff]
      refine ⟨⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · rcases j with j | i
        · fin_cases j; simp [P, wit_nlp_ineq0, witUStar]; norm_num
        · fin_cases i <;> simp [P, wit_nlp_ineq1, wit_nlp_ineq2, witUStar]
      · rcases j with j | i
        · fin_cases j; simp [lam]
        · fin_cases i <;> simp [lam]
      · rcases j with j | i
        · fin_cases j; simp [lam]
        · fin_cases i <;> simp [P, wit_nlp_ineq1, wit_nlp_ineq2, witUStar, lam]
      · ext du
        have hobj_d : fderiv ℝ P.obj witUStar du = (-2 : ℝ) * du 0 := by
          have hd : HasFDerivAt P.obj ((-2 : ℝ) • proj1 0) witUStar := by
            have heq : P.obj = fun u : R1 ↦
                (3 / 2 : ℝ) * (u 0 - 2) ^ 2 + (-2 : ℝ) * (u 0 - 2) + 6 := by
              ext u; simp [P, wit_nlp_obj]; ring
            rw [heq]
            have h0 := ((proj1 0).hasFDerivAt (x := witUStar)).sub_const (2 : ℝ)
            have h1 := HasFDerivAt.pow h0 2
            have h2 := h0.const_mul (-2 : ℝ)
            exact (((h1.const_mul (3 / 2 : ℝ)).add h2).add_const 6).congr_fderiv
              (by ext v; simp [witUStar, proj1_apply])
          rw [hd.fderiv]
          simp [proj1_apply]
        have hineq1_d : fderiv ℝ (P.ineqCon (Sum.inr 0)) witUStar du = -du 0 := by
          have hd : HasFDerivAt (P.ineqCon (Sum.inr 0)) (-(proj1 0)) witUStar := by
            have heq : P.ineqCon (Sum.inr 0) = fun u : R1 ↦ -(u 0) + 2 := by
              ext u; simp [P, wit_nlp_ineq1]; ring
            rw [heq]
            exact (proj1 0).hasFDerivAt.neg.add_const 2
          rw [hd.fderiv]
          simp [proj1_apply]
        simp only [sub_apply, add_apply, zero_apply, Fintype.sum_empty, Fintype.sum_sum_type,
          Fin.sum_univ_one, Fin.sum_univ_two, smul_apply, smul_eq_mul,
          lam, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hobj_d, hineq1_d]
        ring
    · rw [P.hasLICQ_iff_forall_sum_eq_zero]
      intro _ lam' hzero hsum
      have hact0 : (Sum.inl 0 : Fin 1 ⊕ Fin 2) ∉ P.activeSet witUStar := by
        simp [P, P.mem_activeSet_iff, wit_nlp_ineq0, witUStar]; norm_num
      have hact2 : (Sum.inr 1 : Fin 1 ⊕ Fin 2) ∉ P.activeSet witUStar := by
        simp [P, P.mem_activeSet_iff, wit_nlp_ineq2, witUStar]
      have hl0 : lam' (Sum.inl 0) = 0 := hzero _ hact0
      have hl2 : lam' (Sum.inr 1) = 0 := hzero _ hact2
      have heval := congr_arg (fun L : StrongDual ℝ R1 ↦ L (e1 0)) hsum
      have hineq1_d : fderiv ℝ (P.ineqCon (Sum.inr 0)) witUStar (e1 0) = -1 := by
        have hd : HasFDerivAt (P.ineqCon (Sum.inr 0)) (-(proj1 0)) witUStar := by
          have heq : P.ineqCon (Sum.inr 0) = fun u : R1 ↦ -(u 0) + 2 := by
            ext u; simp [P, wit_nlp_ineq1]; ring
          rw [heq]
          exact (proj1 0).hasFDerivAt.neg.add_const 2
        rw [hd.fderiv]
        simp [proj1_apply, e1]
      simp only [Fintype.sum_empty, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
        add_apply, smul_apply, zero_apply, smul_eq_mul, hl0, hl2,
        zero_mul, zero_add, add_zero, hineq1_d] at heval
      have hl1 : lam' (Sum.inr 0) = 0 := by linarith
      refine ⟨funext fun i ↦ Empty.elim i, funext fun j ↦ ?_⟩
      rcases j with j | i
      · fin_cases j; exact hl0
      · fin_cases i
        · exact hl1
        · exact hl2
    · rw [P.hasStrictComplementarity_iff_ineqCon]
      intro j hj
      rcases j with j | i
      · fin_cases j; simp [P, wit_nlp_ineq0, witUStar] at hj; norm_num at hj
      · fin_cases i
        · simp [lam]
        · simp [P, wit_nlp_ineq2, witUStar] at hj
  contDiffAt_two := by
    refine ⟨?_, ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · exact (contDiff_const.mul ((proj1 0).contDiff.pow 2)).contDiffAt.of_le
        (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
    · have h : (fun u : R1 ↦ witProb.ψ (witSS.h u witW)) =
          fun u ↦ (u 0 - 4) ^ 2 := by
        ext u; simp [witProb, wit_h_apply, witW]; ring
      rw [h]
      exact (((proj1 0).contDiff.sub contDiff_const).pow 2).contDiffAt.of_le
        (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
    · fin_cases j
      change ContDiffAt ℝ 2 (fun u : R1 ↦ witProb.ℓ (witSS.h u witW) 0) witUStar
      have h : (fun u : R1 ↦ witProb.ℓ (witSS.h u witW) 0) = fun u ↦ u 0 - 17 := by
        ext u; simp [witProb, wit_h_apply, witW]
      rw [h]
      exact ((proj1 0).contDiff.sub contDiff_const).contDiffAt.of_le
        (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
    · fin_cases i
      · change ContDiffAt ℝ 2 (fun u : R1 ↦ witProb.γ u 0) witUStar
        have h : (fun u : R1 ↦ witProb.γ u 0) = fun u ↦ u 0 - 2 := by
          ext u; simp [witProb]
        rw [h]
        exact ((proj1 0).contDiff.sub contDiff_const).contDiffAt.of_le
          (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
      · change ContDiffAt ℝ 2 (fun u : R1 ↦ witProb.γ u 1) witUStar
        have h : (fun u : R1 ↦ witProb.γ u 1) = fun u ↦ -u 0 - 2 := by
          ext u; simp [witProb]
        rw [h]
        exact ((proj1 0).contDiff.neg.sub contDiff_const).contDiffAt.of_le
          (le_top : (2 : WithTop ℕ∞) ≤ ⊤)
  hessians_posSemidef := by
    have h_quad_hess : ∀ (a b c : ℝ) (f : R1 → ℝ),
        (∀ u : R1, f u = a * (u 0) ^ 2 + b * (u 0) + c) →
        Optimization.hessianMatrix f witUStar = !![2 * a] := by
      intro a b c f hf
      have hf1 : fderiv ℝ f = fun u : R1 ↦ (2 * a * u 0 + b) • proj1 0 := by
        ext u
        have hd : HasFDerivAt f ((2 * a * u 0 + b) • proj1 0) u := by
          have heq : f = fun v : R1 ↦ a * (v 0) ^ 2 + b * (v 0) + c := funext hf
          rw [heq]
          have h1 := (HasFDerivAt.pow ((proj1 0).hasFDerivAt (x := u)) 2).const_mul a
          have h2 := ((proj1 0).hasFDerivAt (x := u)).const_mul b
          exact ((h1.add h2).add_const c).congr_fderiv (by ext v; simp [proj1_apply]; ring)
        rw [hd.fderiv]
      have hf2 : fderiv ℝ (fderiv ℝ f) witUStar =
          ((2 * a) • proj1 0).smulRight (proj1 0) := by
        rw [hf1]
        have hd : HasFDerivAt (fun u : R1 ↦ (2 * a * u 0 + b) • proj1 0)
            (((2 * a) • proj1 0).smulRight (proj1 0)) witUStar := by
          have h1 := (((proj1 0).hasFDerivAt (x := witUStar)).const_mul (2 * a)).add_const b
          exact h1.smul_const (proj1 0)
        rw [hd.fderiv]
      ext j k; fin_cases j; fin_cases k
      simp [Optimization.hessianMatrix_apply, hf2, proj1_apply]
    have hφ_hess : Optimization.hessianMatrix witProb.φ witUStar = !![1] := by
      simpa using h_quad_hess (1 / 2) 0 0 witProb.φ (fun u ↦ by simp [witProb])
    have hψ_hess : Optimization.hessianMatrix (fun u ↦ witProb.ψ (witSS.h u witW)) witUStar =
        !![2] := by
      simpa using h_quad_hess 1 (-8) 16 (fun u ↦ witProb.ψ (witSS.h u witW))
        (fun u ↦ by simp [witProb, wit_h_apply, witW]; ring)
    have hℓ_hess : Optimization.hessianMatrix (fun u ↦ witProb.ℓ (witSS.h u witW) 0) witUStar =
        !![0] := by
      simpa using h_quad_hess 0 1 (-17) (fun u ↦ witProb.ℓ (witSS.h u witW) 0)
        (fun u ↦ by simp [witProb, wit_h_apply, witW]; ring)
    have hγ0_hess : Optimization.hessianMatrix (fun u ↦ witProb.γ u 0) witUStar = !![0] := by
      simpa using h_quad_hess 0 1 (-2) (fun u ↦ witProb.γ u 0)
        (fun u ↦ by simp [witProb]; ring)
    have hγ1_hess : Optimization.hessianMatrix (fun u ↦ witProb.γ u 1) witUStar = !![0] := by
      simpa using h_quad_hess 0 (-1) (-2) (fun u ↦ witProb.γ u 1)
        (fun u ↦ by simp [witProb]; ring)
    have hzero_psd : (!![(0 : ℝ)]).PosSemidef := by
      have hz : !![(0 : ℝ)] = 0 := by ext j k; fin_cases j; fin_cases k; rfl
      rw [hz]; exact Matrix.PosSemidef.zero
    refine ⟨?_, ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [hφ_hess, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext j k; fin_cases j; fin_cases k; rfl, fun v ↦ ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, star_trivial]
      nlinarith [sq_nonneg (v 0)]
    · rw [hψ_hess, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext j k; fin_cases j; fin_cases k; rfl, fun v ↦ ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, star_trivial]
      nlinarith [sq_nonneg (v 0)]
    · fin_cases j
      change (Optimization.hessianMatrix (fun u ↦ witProb.ℓ (witSS.h u witW) 0) witUStar).PosSemidef
      rw [hℓ_hess]; exact hzero_psd
    · fin_cases i
      · change (Optimization.hessianMatrix (fun u ↦ witProb.γ u 0) witUStar).PosSemidef
        rw [hγ0_hess]; exact hzero_psd
      · change (Optimization.hessianMatrix (fun u ↦ witProb.γ u 1) witUStar).PosSemidef
        rw [hγ1_hess]; exact hzero_psd
  hessian_φ_posDef := by
    have hφ_hess : Optimization.hessianMatrix witProb.φ witUStar = !![1] := by
      have hf1 : fderiv ℝ witProb.φ = fun u : R1 ↦ (u 0) • proj1 0 := by
        ext u
        have hd : HasFDerivAt witProb.φ ((u 0) • proj1 0) u := by
          have h1 := (HasFDerivAt.pow ((proj1 0).hasFDerivAt (x := u)) 2).const_mul (1 / 2 : ℝ)
          exact h1.congr_fderiv (by ext v; simp [proj1_apply]; ring)
        rw [hd.fderiv]
      have hf2 : fderiv ℝ (fderiv ℝ witProb.φ) witUStar = (proj1 0).smulRight (proj1 0) := by
        rw [hf1]
        have hd : HasFDerivAt (fun u : R1 ↦ (u 0) • proj1 0)
            ((proj1 0).smulRight (proj1 0)) witUStar :=
          (proj1 0).hasFDerivAt.smul_const (proj1 0)
        rw [hd.fderiv]
      ext j k; fin_cases j; fin_cases k
      simp [Optimization.hessianMatrix_apply, hf2, proj1_apply]
    rw [hφ_hess, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext j k; fin_cases j; fin_cases k; rfl, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, star_trivial, one_mul, ← sq]
    exact sq_pos_of_ne_zero hv0

private lemma wit_feasibility : HasControllerFeasibility witSS witProb 1 := by
  intro x hx u hu
  refine ⟨-u, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j
    change fderiv ℝ witProb.ℓ x (jacobianH witSS u (-u)) 0 ≤ -1 * witProb.ℓ x 0
    rw [wit_fderiv_ℓ_apply, wit_jacobianH_apply]
    simp only [witPlant, mem_ofPred_eq] at hx hu
    simp only [witProb, PiLp.neg_apply, Matrix.cons_val_zero, neg_mul, one_mul]
    linarith [hx.2, hu.1]
  · fin_cases i
    · change fderiv ℝ witProb.γ u (-u) 0 ≤ -1 * witProb.γ u 0
      rw [wit_fderiv_γ_apply]
      simp [witProb]
    · change fderiv ℝ witProb.γ u (-u) 1 ≤ -1 * witProb.γ u 1
      rw [wit_fderiv_γ_apply]
      simp [witProb]

/-- **Joint intended-domain non-vacuity witness**: a non-degenerate $2$-state, $1$-input,
$1$-disturbance linear-quadratic regulation instance with active constraint $\gamma_0(u^*) = 0$ at
$u^* = (2)$, simultaneously satisfying `PlantModel`, `HasSteadyStateMap` (Assumption 1),
`IsPlantExpStable` (Assumption 2), `ControlProblem`, `HasInputSetRegularity` (Assumption 3),
`HasOptimizerRegularity` (Assumption 4), and `HasControllerFeasibility` (Assumption 5). -/
theorem exists_joint_intended_domain_witness :
    ∃ (plant : PlantModel 2 1 1) (ss : HasSteadyStateMap plant)
      (_ : IsPlantExpStable plant ss) (prob : ControlProblem 2 1 1 2)
      (β : ℝ) (uStar w : EuclideanSpace ℝ (Fin 1)),
      0 < β ∧
      uStar ≠ 0 ∧
      prob.γ uStar 0 = 0 ∧
      HasInputSetRegularity plant prob ∧
      HasOptimizerRegularity ss prob w uStar ∧
      HasControllerFeasibility ss prob β := by
  refine ⟨witPlant, witSS, witStab, witProb, 1, witUStar, witW,
    zero_lt_one, ?_, ?_, wit_input_reg, wit_optimizer_reg, wit_feasibility⟩
  · intro h0
    have := congr_arg (fun v : R1 ↦ v 0) h0
    simp [witUStar] at this
  · simp [witProb, witUStar]

/-! ### 3. Counterexample 1: Proposition 3.1 Without MFCQ -/

private noncomputable def ce1PlantFCLM : (R2 × R2 × R1) →L[ℝ] R2 :=
  -(ContinuousLinearMap.fst ℝ R2 (R2 × R1)) +
    (ContinuousLinearMap.fst ℝ R2 R1).comp (ContinuousLinearMap.snd ℝ R2 (R2 × R1))

private noncomputable def ce1Plant : PlantModel 2 2 1 where
  X := univ
  U := univ
  W := univ
  Uc := {0}
  Wc := {0}
  f x u w := ce1PlantFCLM (x, u, w)
  isOpen_X := isOpen_univ
  isConnected_X := isConnected_univ
  isOpen_U := isOpen_univ
  isConnected_U := isConnected_univ
  isOpen_W := isOpen_univ
  isConnected_W := isConnected_univ
  Uc_subset_U := subset_univ _
  Wc_subset_W := subset_univ _
  isCompact_Uc := isCompact_singleton
  isCompact_Wc := isCompact_singleton
  Uc_nonempty := singleton_nonempty _
  Wc_nonempty := singleton_nonempty _
  contDiff_f := ce1PlantFCLM.contDiff.of_le le_top
  lipschitz_f := ⟨‖ce1PlantFCLM‖₊, ce1PlantFCLM.lipschitzWith⟩

private noncomputable def ce1SS : HasSteadyStateMap ce1Plant where
  h u _ := u
  hu := ContinuousLinearMap.id ℝ R2
  hw := 0
  h_eq_add _ _ := by simp
  mapsTo_X _ _ _ _ := mem_univ _
  contDiffOn_hu := (ContinuousLinearMap.id ℝ R2).contDiff.contDiffOn.of_le le_top
  contDiffOn_hw := contDiffOn_const
  is_equilibrium u _ w _ := by simp [ce1Plant, ce1PlantFCLM]
  unique_equilibrium u _ w _ x _ hfx := by
    simp only [ce1Plant, ce1PlantFCLM, add_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd'] at hfx
    exact neg_add_eq_zero.mp hfx
  locallyLipschitzOn_hw := locallyLipschitzOn_const _ _
  locallyLipschitzOn_jac := by
    have hjac : (fun u : R2 ↦ fderiv ℝ (ContinuousLinearMap.id ℝ R2 : R2 → R2) u) =
        fun _ ↦ ContinuousLinearMap.id ℝ R2 := by
      ext u; rw [(ContinuousLinearMap.id ℝ R2).fderiv]
    rw [hjac]
    exact locallyLipschitzOn_const _ _
  l_hu := ‖ContinuousLinearMap.id ℝ R2‖
  l_hu_nonneg := norm_nonneg _
  norm_jac_le u _ := by rw [(ContinuousLinearMap.id ℝ R2).fderiv]
  l_hw := 0
  l_hw_nonneg := le_rfl
  lipschitz_hw_Wc _ _ _ _ := by simp

private noncomputable def ce1Prob : ControlProblem 2 2 1 2 where
  φ u := (1 / 2 : ℝ) * ((u 0) ^ 2 + (u 1 - 1) ^ 2)
  ψ _ := 0
  ℓ _ := WithLp.toLp 2 ![-1]
  γ u := WithLp.toLp 2 ![u 0, -u 0 + (u 1) ^ 2]
  contDiff_φ := contDiff_const.mul
    (((proj2 0).contDiff.pow 2).add (((proj2 1).contDiff.sub contDiff_const).pow 2))
  contDiff_ψ := contDiff_const
  contDiff_ℓ := contDiff_const
  contDiff_γ := by
    have h : (fun u : R2 ↦ (WithLp.toLp 2 ![u 0, -u 0 + (u 1) ^ 2] : R2)) =
        fun u ↦ (u 0) • e2 0 + (-u 0 + (u 1) ^ 2) • e2 1 := by
      ext u i; fin_cases i <;> simp [e2]
    rw [h]
    exact ((proj2 0).contDiff.smul contDiff_const).add
      (((proj2 0).contDiff.neg.add ((proj2 1).contDiff.pow 2)).smul contDiff_const)
  locallyLipschitz_grad_φ := by
    let L : R2 →L[ℝ] R2 := (proj2 0).smulRight (e2 0) + (proj2 1).smulRight (e2 1)
    let c : R2 := (-1 : ℝ) • e2 1
    have hgrad : (fun u : R2 ↦ gradient
        (fun v : R2 ↦ (1 / 2 : ℝ) * ((v 0) ^ 2 + (v 1 - 1) ^ 2)) u) =
        fun u ↦ L u + c := by
      ext u i
      have hsq0 : HasGradientAt (fun v : R2 ↦ (v 0) ^ 2) ((2 * u 0) • e2 0) u := by
        simpa using hasGradientAt_sq_sub2 0 0 u
      have hg := hasGradientAt_const_mul (1 / 2 : ℝ)
        (hasGradientAt_add hsq0 (hasGradientAt_sq_sub2 1 1 u))
      rw [hg.gradient]
      fin_cases i <;> simp [L, c, e2, proj2_apply]; ring
    rw [hgrad]
    exact (L.lipschitzWith.locallyLipschitz).add (LipschitzWith.const c).locallyLipschitz
  locallyLipschitz_grad_ψ := by
    have hgrad : (fun x : R2 ↦ gradient (fun _ : R2 ↦ (0 : ℝ)) x) = fun _ ↦ 0 :=
      funext fun x ↦ (hasGradientAt_const_zero x).gradient
    rw [hgrad]
    exact (LipschitzWith.const (0 : R2)).locallyLipschitz
  locallyLipschitz_jac_ℓ := by
    have hfderiv : (fun x : R2 ↦ fderiv ℝ (fun _ : R2 ↦ (WithLp.toLp 2 ![-1] : R1)) x) =
        fun _ ↦ 0 := by
      ext x; rw [fderiv_const_apply]
    rw [hfderiv]
    exact (LipschitzWith.const (0 : R2 →L[ℝ] R1)).locallyLipschitz

private lemma ce1_fderiv_γ_zero (θ : R2) :
    fderiv ℝ ce1Prob.γ 0 θ = WithLp.toLp 2 ![θ 0, -θ 0] := by
  let L : R2 →L[ℝ] R2 := (proj2 0).smulRight (WithLp.toLp 2 ![1, -1])
  have hd : HasFDerivAt ce1Prob.γ L 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : R2 ↦ ce1Prob.γ (0 + h) - ce1Prob.γ 0 - L h) =
        fun h ↦ (h 1) ^ 2 • e2 1 := by
      ext h i; fin_cases i <;> simp [ce1Prob, L, e2, proj2_apply]
    rw [hrem]
    have hbound : ∀ h : R2, ‖(h 1) ^ 2 • e2 1‖ ≤ ‖h‖ * ‖h‖ := by
      intro h
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have he2 : ‖e2 1‖ = 1 := by simp [e2]
      rw [he2, mul_one, sq]
      have h1 : |h 1| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 1
      exact mul_self_le_mul_self (abs_nonneg _) h1
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : R2) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    calc ‖(h 1) ^ 2 • e2 1‖ ≤ ‖h‖ * ‖h‖ := hbound h
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  rw [hd.fderiv]
  ext i; fin_cases i <;> simp [L, proj2_apply]

private lemma ce1_cbfConstraintSet_zero (x : R2) :
    cbfConstraintSet ce1SS ce1Prob 1 x 0 = {θ : R2 | θ 0 = 0} := by
  ext θ
  have hf0 : fderiv ℝ ce1Prob.γ 0 θ 0 = θ 0 := by
    simpa using congr_arg (fun v : R2 ↦ v 0) (ce1_fderiv_γ_zero θ)
  have hf1 : fderiv ℝ ce1Prob.γ 0 θ 1 = -θ 0 := by
    simpa using congr_arg (fun v : R2 ↦ v 1) (ce1_fderiv_γ_zero θ)
  simp only [ce1Prob] at hf0 hf1
  change ((∀ j : Fin 1, fderiv ℝ ce1Prob.ℓ x (jacobianH ce1SS 0 θ) j ≤ -1 * ce1Prob.ℓ x j) ∧
      (∀ i : Fin 2, fderiv ℝ ce1Prob.γ 0 θ i ≤ -1 * ce1Prob.γ 0 i)) ↔ θ 0 = 0
  simp only [ce1Prob, Fin.forall_fin_one, Fin.forall_fin_two,
    fderiv_const_apply, zero_apply, PiLp.zero_apply, Matrix.cons_val_zero, neg_mul,
    one_mul, neg_neg, zero_le_one, true_and, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_zero]
  rw [hf0, hf1]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; simp [h]

/-- **Counterexample to Proposition 3.1 without MFCQ**:
With $\mathcal{U}_c = \{u \in \mathbb{R}^2 \mid u_1 \le 0,\; -u_1 + u_2^2 \le 0\} = \{(0, 0)\}$ and
$\phi(u) = \frac{1}{2}(u_1^2 + (u_2 - 1)^2)$, both `HasInputSetRegularity` (Assumption 3) and
`HasControllerFeasibility` (Assumption 5) hold, yet $F_1(0, 0) = (0, 1)^\top \ne 0$, so any
closed-loop trajectory starting at $u(0) = (0, 0) \in \mathcal{U}_c$ with $\eta > 0$ exits
$\mathcal{U}_c$ at some $t > 0$. -/
theorem counterexample_prop31_without_mfcq :
    ∃ (plant : PlantModel 2 2 1) (ss : HasSteadyStateMap plant)
      (prob : ControlProblem 2 2 1 2) (w : EuclideanSpace ℝ (Fin 1)),
      HasInputSetRegularity plant prob ∧
      HasControllerFeasibility ss prob 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ plant.Uc ∧
      safeGradientController ss prob 1 0 0 ≠ 0 ∧
      ∀ (η : ℝ) (x u : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < η → u 0 = 0 →
        IsInterconnectedSolOn plant ss prob 1 η w x u (Ici 0) →
        ∃ t > 0, u t ∉ plant.Uc := by
  refine ⟨ce1Plant, ce1SS, ce1Prob, 0, ?_, ?_, mem_singleton 0, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · ext u
      simp only [ce1Plant, ce1Prob, mem_singleton_iff, mem_ofPred_eq, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ofLp_eq_zero_iff_fin2]
      constructor
      · rintro ⟨h0, h1⟩; simp [h0, h1]
      · rintro ⟨h0, h1⟩
        have h1sq : (u 1) ^ 2 ≤ 0 := by linarith
        have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h1sq (sq_nonneg _))
        rw [hu1] at h1
        exact ⟨by linarith, hu1⟩
    · intro i u hu _
      rw [show ce1Plant.Uc = {0} from rfl, mem_singleton_iff] at hu; subst hu
      fin_cases i
      · change gradient (fun v : R2 ↦ ce1Prob.γ v 0) 0 ≠ 0
        have hg : HasGradientAt (fun v : R2 ↦ ce1Prob.γ v 0) (e2 0) 0 := by
          simpa [ce1Prob] using hasGradientAt_proj2 0 0
        rw [hg.gradient]
        intro h0
        have := congr_arg (fun v : R2 ↦ v 0) h0
        simp [e2] at this
      · change gradient (fun v : R2 ↦ ce1Prob.γ v 1) 0 ≠ 0
        have hg : HasGradientAt (fun v : R2 ↦ ce1Prob.γ v 1) ((-1 : ℝ) • e2 0) 0 := by
          have h : (fun v : R2 ↦ ce1Prob.γ v 1) = fun v ↦ -(v 0) + (v 1 - 0) ^ 2 := by
            ext v; simp [ce1Prob]
          rw [h]
          simpa using hasGradientAt_add (hasGradientAt_neg (hasGradientAt_proj2 0 0))
            (hasGradientAt_sq_sub2 1 0 0)
        rw [hg.gradient]
        intro h0
        have := congr_arg (fun v : R2 ↦ v 0) h0
        simp [e2] at this
  · intro x _ u hu
    rw [show ce1Plant.Uc = {0} from rfl, mem_singleton_iff] at hu; subst hu
    rw [ce1_cbfConstraintSet_zero]
    exact ⟨0, rfl⟩
  · have hne : (cbfConstraintSet ce1SS ce1Prob 1 0 0).Nonempty := by
      rw [ce1_cbfConstraintSet_zero]; exact ⟨0, rfl⟩
    have hnom : nominalDescentDir ce1SS ce1Prob 0 0 = e2 1 := by
      have hgφ : HasGradientAt ce1Prob.φ ((-1 : ℝ) • e2 1) 0 := by
        have heq_f : ce1Prob.φ = fun v : R2 ↦ (1 / 2 : ℝ) * ((v 0 - 0) ^ 2 + (v 1 - 1) ^ 2) := by
          ext v; simp [ce1Prob]
        have heq_g : (1 / 2 : ℝ) • ((2 * ((0 : R2) 0 - 0)) • e2 0 +
            (2 * ((0 : R2) 1 - 1)) • e2 1) = (-1 : ℝ) • e2 1 := by
          ext i; fin_cases i <;> simp [e2]
        rw [heq_f, ← heq_g]
        exact hasGradientAt_const_mul (1 / 2 : ℝ)
          (hasGradientAt_add (hasGradientAt_sq_sub2 0 0 0) (hasGradientAt_sq_sub2 1 1 0))
      have hgψ : HasGradientAt ce1Prob.ψ 0 0 := by
        simpa [ce1Prob] using hasGradientAt_const_zero (0 : R2)
      change -(gradient ce1Prob.φ 0 +
        (ContinuousLinearMap.adjoint (jacobianH ce1SS 0)) (gradient ce1Prob.ψ 0)) = e2 1
      simp [hgφ.gradient, hgψ.gradient]
    have hmem : nominalDescentDir ce1SS ce1Prob 0 0 ∈ cbfConstraintSet ce1SS ce1Prob 1 0 0 := by
      rw [hnom, ce1_cbfConstraintSet_zero]
      have he2_0 : (e2 1 : R2) 0 = 0 := by simp [e2]
      simp [he2_0]
    rw [safeGradientController_eq_hilbertProjection ce1SS ce1Prob 1 hne,
      GameTheory.hilbertProjection_eq_self hne
        (isClosed_cbfConstraintSet ce1SS ce1Prob 1 0 0).isComplete
        (convex_cbfConstraintSet ce1SS ce1Prob 1 0 0) hmem, hnom]
    intro h0
    have := congr_arg (fun v : R2 ↦ v 1) h0
    simp [e2] at this
  · intro η x u hη hu0 hsol
    by_contra! hall
    have h2 := hsol.2.2 0 self_mem_Ici
    have heq_const : ∀ t ∈ Ici (0 : ℝ), u t = 0 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; exact hu0
      · exact mem_singleton_iff.mp (hall t (lt_of_le_of_ne ht (Ne.symm ht0)))
    have hderiv_zero : HasDerivWithinAt u 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : R2)).congr
        (fun t ht ↦ heq_const t ht) hu0
    have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) h2 hderiv_zero
    have hF : safeGradientController ce1SS ce1Prob 1 (x 0) (u 0) = 0 := by
      have := smul_eq_zero.mp huniq
      exact this.resolve_left hη.ne'
    rw [hu0] at hF
    have hne : (cbfConstraintSet ce1SS ce1Prob 1 (x 0) 0).Nonempty := by
      rw [ce1_cbfConstraintSet_zero]; exact ⟨0, rfl⟩
    have hnom : nominalDescentDir ce1SS ce1Prob (x 0) 0 = e2 1 := by
      have hgφ : HasGradientAt ce1Prob.φ ((-1 : ℝ) • e2 1) 0 := by
        have heq_f : ce1Prob.φ = fun v : R2 ↦ (1 / 2 : ℝ) * ((v 0 - 0) ^ 2 + (v 1 - 1) ^ 2) := by
          ext v; simp [ce1Prob]
        have heq_g : (1 / 2 : ℝ) • ((2 * ((0 : R2) 0 - 0)) • e2 0 +
            (2 * ((0 : R2) 1 - 1)) • e2 1) = (-1 : ℝ) • e2 1 := by
          ext i; fin_cases i <;> simp [e2]
        rw [heq_f, ← heq_g]
        exact hasGradientAt_const_mul (1 / 2 : ℝ)
          (hasGradientAt_add (hasGradientAt_sq_sub2 0 0 0) (hasGradientAt_sq_sub2 1 1 0))
      have hgψ : HasGradientAt ce1Prob.ψ 0 (x 0) := by
        simpa [ce1Prob] using hasGradientAt_const_zero (x 0)
      change -(gradient ce1Prob.φ 0 +
        (ContinuousLinearMap.adjoint (jacobianH ce1SS 0)) (gradient ce1Prob.ψ (x 0))) = e2 1
      simp [hgφ.gradient, hgψ.gradient]
    have hmem : nominalDescentDir ce1SS ce1Prob (x 0) 0 ∈
        cbfConstraintSet ce1SS ce1Prob 1 (x 0) 0 := by
      rw [hnom, ce1_cbfConstraintSet_zero]
      have he2_0 : (e2 1 : R2) 0 = 0 := by simp [e2]
      simp [he2_0]
    rw [safeGradientController_eq_hilbertProjection ce1SS ce1Prob 1 hne,
      GameTheory.hilbertProjection_eq_self hne
        (isClosed_cbfConstraintSet ce1SS ce1Prob 1 (x 0) 0).isComplete
        (convex_cbfConstraintSet ce1SS ce1Prob 1 (x 0) 0) hmem, hnom] at hF
    have := congr_arg (fun v : R2 ↦ v 1) hF
    simp [e2] at this

/-! ### 4. Counterexample 2: Proposition 3.2 Without Constraint Qualification -/

private noncomputable def ce2PlantFCLM : (R1 × R1 × R1) →L[ℝ] R1 :=
  -(ContinuousLinearMap.fst ℝ R1 (R1 × R1)) +
    (ContinuousLinearMap.fst ℝ R1 R1).comp (ContinuousLinearMap.snd ℝ R1 (R1 × R1))

private noncomputable def ce2Plant : PlantModel 1 1 1 where
  X := univ
  U := univ
  W := univ
  Uc := {u : R1 | -1 ≤ u 0 ∧ u 0 ≤ 1}
  Wc := {0}
  f x u w := ce2PlantFCLM (x, u, w)
  isOpen_X := isOpen_univ
  isConnected_X := isConnected_univ
  isOpen_U := isOpen_univ
  isConnected_U := isConnected_univ
  isOpen_W := isOpen_univ
  isConnected_W := isConnected_univ
  Uc_subset_U := subset_univ _
  Wc_subset_W := subset_univ _
  isCompact_Uc := isCompact_coordIcc1 (-1) 1
  isCompact_Wc := isCompact_singleton
  Uc_nonempty := ⟨0, by simp⟩
  Wc_nonempty := singleton_nonempty _
  contDiff_f := ce2PlantFCLM.contDiff.of_le le_top
  lipschitz_f := ⟨‖ce2PlantFCLM‖₊, ce2PlantFCLM.lipschitzWith⟩

private noncomputable def ce2SS : HasSteadyStateMap ce2Plant where
  h u _ := u
  hu := ContinuousLinearMap.id ℝ R1
  hw := 0
  h_eq_add _ _ := by simp
  mapsTo_X _ _ _ _ := mem_univ _
  contDiffOn_hu := (ContinuousLinearMap.id ℝ R1).contDiff.contDiffOn.of_le le_top
  contDiffOn_hw := contDiffOn_const
  is_equilibrium u _ w _ := by simp [ce2Plant, ce2PlantFCLM]
  unique_equilibrium u _ w _ x _ hfx := by
    simp only [ce2Plant, ce2PlantFCLM, add_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd'] at hfx
    exact neg_add_eq_zero.mp hfx
  locallyLipschitzOn_hw := locallyLipschitzOn_const _ _
  locallyLipschitzOn_jac := by
    have hjac : (fun u : R1 ↦ fderiv ℝ (ContinuousLinearMap.id ℝ R1 : R1 → R1) u) =
        fun _ ↦ ContinuousLinearMap.id ℝ R1 := by
      ext u; rw [(ContinuousLinearMap.id ℝ R1).fderiv]
    rw [hjac]
    exact locallyLipschitzOn_const _ _
  l_hu := ‖ContinuousLinearMap.id ℝ R1‖
  l_hu_nonneg := norm_nonneg _
  norm_jac_le u _ := by rw [(ContinuousLinearMap.id ℝ R1).fderiv]
  l_hw := 0
  l_hw_nonneg := le_rfl
  lipschitz_hw_Wc _ _ _ _ := by simp

private noncomputable def ce2JacL : R1 →L[ℝ] R1 := (proj1 0).smulRight (e1 0)

private lemma ce2_hasFDerivAt_sq (x : R1) :
    HasFDerivAt (fun y : R1 ↦ (WithLp.toLp 2 ![(y 0) ^ 2] : R1)) ((2 * x 0) • ce2JacL) x := by
  have heq : (fun y : R1 ↦ (WithLp.toLp 2 ![(y 0) ^ 2] : R1)) =
      fun y ↦ ((y 0) ^ 2) • e1 0 := by
    ext y i; fin_cases i; simp [e1]
  rw [heq]
  exact ((HasFDerivAt.pow ((proj1 0).hasFDerivAt (x := x)) 2).smul_const (e1 0)).congr_fderiv
    (by ext v i; fin_cases i; simp [ce2JacL, proj1_apply, e1])

private noncomputable def ce2Prob : ControlProblem 1 1 1 1 where
  φ u := -(u 0)
  ψ _ := 0
  ℓ x := WithLp.toLp 2 ![(x 0) ^ 2]
  γ _ := WithLp.toLp 2 ![-1]
  contDiff_φ := (proj1 0).contDiff.neg
  contDiff_ψ := contDiff_const
  contDiff_ℓ := by
    have h : (fun x : R1 ↦ (WithLp.toLp 2 ![(x 0) ^ 2] : R1)) =
        fun x ↦ ((x 0) ^ 2) • e1 0 := by
      ext x i; fin_cases i; simp [e1]
    rw [h]
    exact ((proj1 0).contDiff.pow 2).smul contDiff_const
  contDiff_γ := contDiff_const
  locallyLipschitz_grad_φ := by
    have hgrad : (fun u : R1 ↦ gradient (fun v : R1 ↦ -(v 0)) u) = fun _ ↦ -e1 0 :=
      funext fun u ↦ (hasGradientAt_neg (hasGradientAt_proj1 0 u)).gradient
    rw [hgrad]
    exact (LipschitzWith.const (-e1 0)).locallyLipschitz
  locallyLipschitz_grad_ψ := by
    have hgrad : (fun x : R1 ↦ gradient (fun _ : R1 ↦ (0 : ℝ)) x) = fun _ ↦ 0 :=
      funext fun x ↦ (hasGradientAt_const_zero x).gradient
    rw [hgrad]
    exact (LipschitzWith.const (0 : R1)).locallyLipschitz
  locallyLipschitz_jac_ℓ := by
    have hfderiv : (fun x : R1 ↦ fderiv ℝ (fun y : R1 ↦ (WithLp.toLp 2 ![(y 0) ^ 2] : R1)) x) =
        fun x ↦ (2 * x 0) • ce2JacL :=
      funext fun x ↦ (ce2_hasFDerivAt_sq x).fderiv
    rw [hfderiv]
    have hlip : LipschitzWith (2 * ‖ce2JacL‖₊) (fun x : R1 ↦ (2 * x 0) • ce2JacL) := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro x y
      have hsub : (2 * x 0) • ce2JacL - (2 * y 0) • ce2JacL = (2 * (x 0 - y 0)) • ce2JacL := by
        rw [← sub_smul]; ring_nf
      rw [hsub, norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      calc 2 * |x 0 - y 0| * ‖ce2JacL‖ ≤ 2 * ‖x - y‖ * ‖ce2JacL‖ := by gcongr
        _ = ↑(2 * ‖ce2JacL‖₊) * ‖x - y‖ := by push_cast; ring
    exact hlip.locallyLipschitz

private lemma ce2_fderiv_ℓ_apply (x dx : R1) :
    fderiv ℝ ce2Prob.ℓ x dx 0 = 2 * x 0 * dx 0 := by
  have hd : fderiv ℝ ce2Prob.ℓ x = (2 * x 0) • ce2JacL := (ce2_hasFDerivAt_sq x).fderiv
  rw [hd]
  simp [ce2JacL, e1, proj1_apply]

private lemma ce2_cbfConstraintSet (x u : R1) :
    cbfConstraintSet ce2SS ce2Prob 1 x u = {θ : R1 | 2 * x 0 * θ 0 ≤ -(x 0) ^ 2} := by
  ext θ
  have hjac : jacobianH ce2SS u θ = θ := by
    change fderiv ℝ ce2SS.hu u θ = θ
    simp [ce2SS]
  change ((∀ j : Fin 1, fderiv ℝ ce2Prob.ℓ x (jacobianH ce2SS u θ) j ≤ -1 * ce2Prob.ℓ x j) ∧
      (∀ i : Fin 1, fderiv ℝ ce2Prob.γ u θ i ≤ -1 * ce2Prob.γ u i)) ↔
      2 * x 0 * θ 0 ≤ -(x 0) ^ 2
  simp only [ce2Prob, Fin.forall_fin_one, hjac,
    Matrix.cons_val_zero, neg_mul, one_mul, fderiv_const_apply, zero_apply,
    PiLp.zero_apply, neg_neg, zero_le_one, and_true]
  change fderiv ℝ ce2Prob.ℓ x θ 0 ≤ -(x 0) ^ 2 ↔ 2 * x 0 * θ 0 ≤ -(x 0) ^ 2
  rw [ce2_fderiv_ℓ_apply]

/-- **Counterexample to Proposition 3.2 without QP constraint qualification**:
With $\ell(x) = x^2$, $\phi(u) = -u$, $\psi(x) = 0$, $h(u, w) = u$, and $\beta = 1$,
`HasControllerFeasibility` holds everywhere on $\mathcal{X} = \mathbb{R}$, yet
$F_1(0, 0) = (1)$ while $F_1(x, 0) = (-x_0 / 2)$ for every $x$ with $x_0 \in (0, 1)$, so
$x \mapsto F_1(x, 0)$ is discontinuous (and hence not locally Lipschitz) at $x = 0$. -/
theorem counterexample_prop32_without_cq :
    ∃ (plant : PlantModel 1 1 1) (ss : HasSteadyStateMap plant)
      (prob : ControlProblem 1 1 1 1),
      HasControllerFeasibility ss prob 1 ∧
      safeGradientController ss prob 1 0 0 = WithLp.toLp 2 ![1] ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Ioo (0 : ℝ) 1 →
        safeGradientController ss prob 1 x 0 = WithLp.toLp 2 ![-(x 0 / 2)]) ∧
      ¬ ContinuousAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
        safeGradientController ss prob 1 x 0) 0 := by
  have hfeas : HasControllerFeasibility ce2SS ce2Prob 1 := by
    intro x _ u _
    rw [ce2_cbfConstraintSet]
    refine ⟨WithLp.toLp 2 ![-(x 0 / 2)], ?_⟩
    simp only [mem_ofPred_eq, Matrix.cons_val_zero]
    linarith
  have hnom : ∀ x : R1, nominalDescentDir ce2SS ce2Prob x 0 = WithLp.toLp 2 ![1] := by
    intro x
    have hgφ : HasGradientAt ce2Prob.φ (-e1 0) 0 := by
      simpa [ce2Prob] using hasGradientAt_neg (hasGradientAt_proj1 0 0)
    have hgψ : HasGradientAt ce2Prob.ψ 0 x := by
      simpa [ce2Prob] using hasGradientAt_const_zero x
    change -(gradient ce2Prob.φ 0 +
      (ContinuousLinearMap.adjoint (jacobianH ce2SS 0)) (gradient ce2Prob.ψ x)) =
      WithLp.toLp 2 ![1]
    simp only [hgφ.gradient, hgψ.gradient, map_zero, add_zero, neg_neg]
    ext i; fin_cases i; simp [e1]
  have hF0 : safeGradientController ce2SS ce2Prob 1 0 0 = WithLp.toLp 2 ![1] := by
    have hne : (cbfConstraintSet ce2SS ce2Prob 1 0 0).Nonempty :=
      hfeas 0 (mem_univ _) 0 ⟨by norm_num, by norm_num⟩
    have hmem : nominalDescentDir ce2SS ce2Prob 0 0 ∈ cbfConstraintSet ce2SS ce2Prob 1 0 0 := by
      rw [ce2_cbfConstraintSet]; simp
    rw [safeGradientController_eq_hilbertProjection ce2SS ce2Prob 1 hne,
      GameTheory.hilbertProjection_eq_self hne
        (isClosed_cbfConstraintSet ce2SS ce2Prob 1 0 0).isComplete
        (convex_cbfConstraintSet ce2SS ce2Prob 1 0 0) hmem, hnom]
  have hFx : ∀ x : R1, x 0 ∈ Ioo (0 : ℝ) 1 →
      safeGradientController ce2SS ce2Prob 1 x 0 = WithLp.toLp 2 ![-(x 0 / 2)] := by
    intro x hx
    have hne : (cbfConstraintSet ce2SS ce2Prob 1 x 0).Nonempty :=
      hfeas x (mem_univ _) 0 ⟨by norm_num, by norm_num⟩
    rw [safeGradientController_eq_hilbertProjection ce2SS ce2Prob 1 hne]
    symm
    rw [GameTheory.eq_hilbertProjection_iff hne
      (isClosed_cbfConstraintSet ce2SS ce2Prob 1 x 0).isComplete
      (convex_cbfConstraintSet ce2SS ce2Prob 1 x 0)]
    refine ⟨?_, ?_⟩
    · rw [ce2_cbfConstraintSet]
      simp only [mem_ofPred_eq, Matrix.cons_val_zero]
      linarith
    · intro y hy
      rw [ce2_cbfConstraintSet, mem_ofPred_eq] at hy
      have hy0 : y 0 ≤ -(x 0 / 2) := by
        nlinarith [hx.1]
      rw [hnom, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
      nlinarith [hx.1, hy0]
  refine ⟨ce2Plant, ce2SS, ce2Prob, hfeas, hF0, hFx, ?_⟩
  intro hcont
  have ht : Tendsto (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : R1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : R1) = WithLp.toLp 2 ![0] := by ext i; fin_cases i; simp
    rw [h0]
    exact (continuous_toLp1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ ↦ safeGradientController ce2SS ce2Prob 1 (WithLp.toLp 2 ![t]) 0)
      (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![1])) := by
    rw [← hF0]
    exact hcont.tendsto.comp ht
  have hlim2 : Tendsto (fun t : ℝ ↦ safeGradientController ce2SS ce2Prob 1 (WithLp.toLp 2 ![t]) 0)
      (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![0])) := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        safeGradientController ce2SS ce2Prob 1 (WithLp.toLp 2 ![t]) 0 =
          WithLp.toLp 2 ![-(t / 2)] := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hFx (WithLp.toLp 2 ![t]) ht
    rw [tendsto_congr' hev]
    have hhalf_cont : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![-(t / 2)] : R1)) :=
      continuous_toLp1.comp (continuous_id.div_const 2).neg
    have hlim_half : Tendsto (fun t : ℝ ↦ (WithLp.toLp 2 ![-(t / 2)] : R1))
        (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![-(0 / 2)])) :=
      (hhalf_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hlim_half
  have heq := tendsto_nhds_unique hlim1 hlim2
  have hcoord := congr_arg (fun v : R1 ↦ v 0) heq
  simp at hcoord

/-! ### 5. Counterexample 3: Lemma 3.3 Printed $\alpha_0$ Denominator -/

/-- **Counterexample to the printed $\alpha_0$ upper bound in Lemma 3.3**:
When $d_4 > \ell_{F_x} > 0$, substituting $(\ell_{F_x} \ell_{h_u} + d_5)$ instead of
$(d_4 \ell_{h_u} + d_5)$ in the denominator of the $\alpha_0$ bound yields
$d_0 > \sqrt{d_1 / d_2}\, r_0$ and $\sqrt{d_2 / d_1}\, d_0 > r_0$, violating
$\mathcal{X}_1 \subseteq \mathcal{X}_0$. -/
theorem counterexample_lem33_alpha0_denominator :
    ∃ (d1 d2 d3 d4 d5 l_Fx l_hu l_Fu M_u r0 : ℝ),
      0 < d1 ∧ d1 ≤ d2 ∧ 0 < d3 ∧ 0 < l_Fx ∧ l_Fx < d4 ∧
      0 < d5 ∧ 0 < l_hu ∧ 0 < l_Fu ∧ 0 < M_u ∧ 0 < r0 ∧
      let α0 := d3 / (2 * (l_Fx * l_hu + d5) * l_Fu * M_u) * (Real.sqrt (d1 / d2) * r0)
      let d0 := max (0 : ℝ) (2 * (d4 * l_hu + d5) * l_Fu * M_u / d3 * α0)
      0 < α0 ∧ Real.sqrt (d1 / d2) * r0 < d0 ∧ r0 < Real.sqrt (d2 / d1) * d0 := by
  refine ⟨1, 1, 1, 3, 1, 1, 1, 1, 1, 1, by norm_num⟩

/-! ### 6. Counterexample 4: Theorem 3.5 Non-Normal Lyapunov Spectral Bound -/

private noncomputable def ce4E : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; -2, -3]
private noncomputable def ce4P : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, -1 / 6; -1 / 6, 1 / 3]

/-- **Counterexample to the non-normal Lyapunov spectral bound in Theorem 3.5**:
For the non-normal Hurwitz matrix $E = \begin{pmatrix} -1 & 0 \\ -2 & -3 \end{pmatrix}$ with
real eigenvalues $-1$ and $-3$ ($e_1 = 1$, $e_2 = 3$) and symmetric positive definite
$P = \begin{pmatrix} 4/3 & -1/6 \\ -1/6 & 1/3 \end{pmatrix}$, we have
$P E + E^\top P = -2 I_2$ ($\kappa = 2$), yet for $v = (1, 0)^\top$,
$v^\top P v = \frac{4}{3} > 1 = \frac{2}{2 \cdot 1} \|v\|^2$. -/
theorem counterexample_thm35_lyapunov_spectral_bound :
    ∃ (E P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      Module.End.HasEigenvalue (Matrix.toLin' E) (-1) ∧
      Module.End.HasEigenvalue (Matrix.toLin' E) (-3) ∧
      P.PosDef ∧
      P * E + Eᵀ * P = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (2 / (2 * 1 : ℝ)) * (v ⬝ᵥ v) < v ⬝ᵥ (P *ᵥ v) := by
  refine ⟨ce4E, ce4P, ![1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![-1, 1]) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;>
        simp [ce4E, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; ring
    · intro h0
      have := congr_fun h0 0
      simp at this
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![0, 1]) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;>
        simp [ce4E, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · intro h0
      have := congr_fun h0 1
      simp at this
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! h0
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
      simp only [ce4P, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
      rcases hxne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - 2 * x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (4 * x 0 - x 1)]
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [ce4E, ce4P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  · simp [ce4P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num

end Papers.arxiv_2311_18020
