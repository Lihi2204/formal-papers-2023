module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.AsymptoticConvergence

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coupled Multi-Agent Asynchronous Instantiation and Joint Non-Vacuity

Constructs a genuinely coupled two-agent (`N = 2`), time-varying, partially asynchronous (`B = 3`)
feedback optimization system (`exProblem`, `exSched`) satisfying Assumptions 1--5 and instantiates
all five main results of `arXiv:2312.00646v1` (Theorems 1--4 and Corollary 1) under standard Lean
axioms.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Coupled Two-Agent Plant, Polyhedral Box, and Time-Varying Objective -/

/-- Per-agent input block dimensions $n_0 = n_1 = 1$. -/
abbrev exNBlock : Fin 2 → ℕ := fun _ ↦ 1

/-- Per-agent output block dimensions $m_0 = m_1 = 1$. -/
abbrev exMBlock : Fin 2 → ℕ := fun _ ↦ 1

/-- Two-agent vector $(a, b) \in \mathbb{R}^1 \oplus \mathbb{R}^1$. -/
abbrev exVec (a b : ℝ) : InputSpace exNBlock :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]]

private lemma norm_sq_exInput (x : InputSpace exNBlock) :
    ‖x‖ ^ 2 = (x 0 0) ^ 2 + (x 1 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_one, Fin.sum_univ_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_id_exInput : ‖ContinuousLinearMap.id ℝ (InputSpace exNBlock)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp) ?_
  have h1 : ‖exVec 1 0‖ = 1 := by
    have hsq : ‖exVec 1 0‖ ^ 2 = 1 := by rw [norm_sq_exInput]; simp
    nlinarith [norm_nonneg (exVec 1 0)]
  have h := (ContinuousLinearMap.id ℝ (InputSpace exNBlock)).le_opNorm (exVec 1 0)
  rw [ContinuousLinearMap.id_apply, h1, mul_one] at h; exact h

private noncomputable def exCLinear : InputSpace exNBlock →ₗ[ℝ] OutputSpace exMBlock where
  toFun x := exVec (x 0 0 + (1 / 2 : ℝ) * x 1 0) ((1 / 2 : ℝ) * x 0 0 + x 1 0)
  map_add' x y := PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [PiLp.add_apply] <;> ring
  map_smul' c x := PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [PiLp.smul_apply] <;> ring

private lemma exCLinear_norm_le (x : InputSpace exNBlock) :
    ‖exCLinear x‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
  have hsq : ‖exCLinear x‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖x‖) ^ 2 := by
    rw [norm_sq_exInput, mul_pow, norm_sq_exInput]
    change (x 0 0 + (1 / 2 : ℝ) * x 1 0) ^ 2 + ((1 / 2 : ℝ) * x 0 0 + x 1 0) ^ 2 ≤ _
    nlinarith [sq_nonneg (x 0 0 - x 1 0)]
  nlinarith [norm_nonneg (exCLinear x), norm_nonneg x]

/-- Coupled symmetric plant matrix $C = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$. -/
noncomputable def exC : InputSpace exNBlock →L[ℝ] OutputSpace exMBlock :=
  LinearMap.mkContinuous exCLinear (3 / 2) exCLinear_norm_le

@[simp] theorem exC_apply_zero (x : InputSpace exNBlock) :
    (exC x 0) 0 = x 0 0 + (1 / 2 : ℝ) * x 1 0 := by rfl
@[simp] theorem exC_apply_one (x : InputSpace exNBlock) :
    (exC x 1) 0 = (1 / 2 : ℝ) * x 0 0 + x 1 0 := by rfl

/-- Exact operator norm $\lVert C \rVert = 3 / 2$ of the coupled two-agent plant. -/
theorem norm_exC : ‖exC‖ = 3 / 2 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le exCLinear (by norm_num) _) ?_
  have hv : ‖exVec 1 1‖ ^ 2 = 2 := by rw [norm_sq_exInput]; simp; norm_num
  have hCv : ‖exC (exVec 1 1)‖ ^ 2 = 9 / 2 := by
    rw [norm_sq_exInput, exC_apply_zero, exC_apply_one]; simp; norm_num
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (exC.le_opNorm (exVec 1 1)) 2
  rw [mul_pow, hv, hCv] at h1; nlinarith [norm_nonneg exC]

/-- Non-degeneracy and cross-agent coupling of `exC`. -/
theorem exC_coupled_nondegenerate :
    exC ≠ 0 ∧ 1 ≤ ‖exC‖ ∧ ‖exC‖ ≤ 3 / 2 ∧
      (exC (exVec 0 1) 0) 0 = 1 / 2 ∧ (exC (exVec 1 0) 1) 0 = 1 / 2 :=
  ⟨fun h ↦ by have := norm_exC; rw [h, norm_zero] at this; norm_num at this,
    by rw [norm_exC]; norm_num, by rw [norm_exC], by simp, by simp⟩

/-- Polyhedral constraint blocks $\mathcal{X}_i = [-2, 2] \subset \mathbb{R}^1$. -/
def exXBlock : ∀ i : Fin 2, Set (AgentInputSpace exNBlock i) :=
  fun _ ↦ {u : EuclideanSpace ℝ (Fin 1) | -2 ≤ u 0 ∧ u 0 ≤ 2}

@[simp] theorem mem_exXBlock_iff (i : Fin 2) (u : AgentInputSpace exNBlock i) :
    u ∈ exXBlock i ↔ -2 ≤ u 0 ∧ u 0 ≤ 2 := Iff.rfl

/-- Odd-epoch target shift $(1/4, 0)$. -/
noncomputable def exShiftOne : InputSpace exNBlock := exVec (1 / 4) 0
theorem exShiftOne_def : exShiftOne = exVec (1 / 4) 0 := by rfl

/-- Alternating time-varying target shift: $0$ on even epochs and $(1/4, 0)$ on odd epochs. -/
noncomputable def exShift (ℓ : ℕ) : InputSpace exNBlock := if Even ℓ then 0 else exShiftOne
theorem exShift_def (ℓ : ℕ) : exShift ℓ = if Even ℓ then 0 else exShiftOne := by rfl

/-- Coupled two-agent time-varying quadratic feedback optimization problem (`N = 2`, `p = 1`). -/
noncomputable def exProblem : FeedbackProblem 2 exNBlock exMBlock where
  f ℓ x := (1 / 2 : ℝ) * ‖x - exShift ℓ‖ ^ 2
  g _ y := (1 / 2 : ℝ) * ‖y‖ ^ 2
  C := exC
  xBlock := exXBlock
  t ℓ := (ℓ : ℝ)

@[simp] theorem exProblem_f (ℓ : ℕ) (x : InputSpace exNBlock) :
    exProblem.f ℓ x = (1 / 2 : ℝ) * ‖x - exShift ℓ‖ ^ 2 := by rfl
@[simp] theorem exProblem_g (ℓ : ℕ) (y : OutputSpace exMBlock) :
    exProblem.g ℓ y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl
@[simp] theorem exProblem_C : exProblem.C = exC := by rfl
@[simp] theorem exProblem_xBlock : exProblem.xBlock = exXBlock := by rfl
@[simp] theorem exProblem_t (ℓ : ℕ) : exProblem.t ℓ = (ℓ : ℝ) := by rfl

/-- Nonzero feasible initial state $(1, -1) \in \mathcal{X}$. -/
def exInit : InputSpace exNBlock := exVec 1 (-1)

private lemma zero_mem_exSet : (0 : InputSpace exNBlock) ∈ exProblem.xSet :=
  exProblem.mem_xSet_iff.mpr fun _ ↦ by
    simp only [exProblem_xBlock, mem_exXBlock_iff, PiLp.zero_apply]; norm_num

private lemma exVec_mem_xSet {a b : ℝ} (ha1 : -2 ≤ a) (ha2 : a ≤ 2) (hb1 : -2 ≤ b) (hb2 : b ≤ 2) :
    exVec a b ∈ exProblem.xSet :=
  exProblem.mem_xSet_iff.mpr fun i ↦ by
    fin_cases i <;> simp [exProblem_xBlock, mem_exXBlock_iff, ha1, ha2, hb1, hb2]

theorem exInit_mem_xSet : exInit ∈ exProblem.xSet :=
  exVec_mem_xSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Assumption 1 (unbounded horizon) holds for `exProblem` with `p = 1`. -/
theorem exProblem_hasConvexObjectivesInf : exProblem.HasConvexObjectivesInf 1 := by
  rw [exProblem.hasConvexObjectivesInf_def]
  refine ⟨one_pos, fun ℓ ↦ ⟨contDiff_const.mul ((contDiff_norm_sq ℝ).comp
    (contDiff_id.sub contDiff_const)), contDiff_const.mul (contDiff_norm_sq ℝ), ?_, ?_⟩⟩
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [exProblem_f, smul_eq_mul, one_div]
    rw [norm_sub_sq_real (a • x + b • y), norm_sub_sq_real x, norm_sub_sq_real y,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hc : (2⁻¹ : ℝ) * ‖exShift ℓ‖ ^ 2 =
        a * ((2⁻¹ : ℝ) * ‖exShift ℓ‖ ^ 2) + b * ((2⁻¹ : ℝ) * ‖exShift ℓ‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    linarith only [hc]
  · rw [strongConvexOn_iff_convex]
    simpa [exProblem_g, sub_self] using
      convexOn_const (0 : ℝ) (convex_univ (E := OutputSpace exMBlock))

/-- Assumption 2 holds for `exProblem`: nonempty compact polyhedral box with positive diameter. -/
theorem exProblem_hasPolyhedralConstraints : exProblem.HasPolyhedralConstraints := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let proj0 : E1 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
  let gIneq : Fin 2 → (E1 →ᴬ[ℝ] ℝ) :=
    ![proj0.toContinuousAffineMap - ContinuousAffineMap.const ℝ E1 2,
      (-proj0).toContinuousAffineMap - ContinuousAffineMap.const ℝ E1 2]
  have hbox_eq : {u : E1 | -2 ≤ u 0 ∧ u 0 ≤ 2} = {v : E1 | ∀ j : Fin 2, gIneq j v ≤ 0} := by
    ext v; simp only [mem_ofPred_eq, Fin.forall_fin_two]
    change (-2 ≤ v 0 ∧ v 0 ≤ 2) ↔ (v 0 - 2 ≤ 0 ∧ -v 0 - 2 ≤ 0)
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hbox_comp : IsCompact {u : E1 | -2 ≤ u 0 ∧ u 0 ≤ 2} :=
    (show {u : E1 | -2 ≤ u 0 ∧ u 0 ≤ 2} =
        (WithLp.toLp 2 : (Fin 1 → ℝ) → E1) '' (univ.pi fun _ ↦ Icc (-2 : ℝ) 2) by
      ext v; simp only [mem_ofPred_eq, mem_image, mem_univ_pi, Fin.forall_fin_one, mem_Icc]
      exact ⟨fun hv ↦ ⟨v.ofLp, hv, rfl⟩, fun ⟨w, hw, hvw⟩ ↦ hvw ▸ hw⟩) ▸
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  rw [exProblem.hasPolyhedralConstraints_def]
  refine ⟨by decide, fun _ ↦ Nat.one_pos, fun _ ↦ Nat.one_pos, fun _ ↦
    ⟨⟨0, by simp [exProblem_xBlock, mem_exXBlock_iff]⟩, hbox_comp, by
      rw [exProblem_xBlock, exXBlock, hbox_eq]
      exact TauCeti.isConvexPolyhedron_setOf_forall gIneq⟩,
    ⟨0, zero_mem_exSet, exInit, exInit_mem_xSet, fun h0 ↦ by
      have hc := congrArg (fun v : InputSpace exNBlock ↦ v 0 0) h0; simp [exInit] at hc⟩⟩

private lemma gradient_exProblem_f (ℓ : ℕ) (x : InputSpace exNBlock) :
    gradient (exProblem.f ℓ) x = x - exShift ℓ := by
  have h1 : HasFDerivAt (fun w : InputSpace exNBlock ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ (InputSpace exNBlock) (x - exShift ℓ)) (x - exShift ℓ) := by
    simpa [one_div] using hasGradientAt_iff_hasFDerivAt.mp
      (TauCeti.hasGradientAt_mul_norm_sq_add (E := InputSpace exNBlock) 1 0 (x - exShift ℓ))
  have hc : HasFDerivAt (exProblem.f ℓ)
      (InnerProductSpace.toDual ℝ (InputSpace exNBlock) (x - exShift ℓ)) x := by
    rw [show exProblem.f ℓ = (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) ∘ (· - exShift ℓ) from
      funext fun z ↦ by simp [exProblem_f]]
    simpa [ContinuousLinearMap.comp_id] using h1.comp x ((hasFDerivAt_id x).sub_const (exShift ℓ))
  exact (hasGradientAt_iff_hasFDerivAt.mpr hc).gradient

private lemma gradient_exProblem_g (ℓ : ℕ) (y : OutputSpace exMBlock) :
    gradient (exProblem.g ℓ) y = y := by
  rw [show exProblem.g ℓ = fun w : OutputSpace exMBlock ↦ 2⁻¹ * ‖w‖ ^ 2 from
    funext fun w ↦ by simp [exProblem_g]]
  simpa using TauCeti.gradient_mul_norm_sq_add (E := OutputSpace exMBlock) 1 0 y

/-- Exact input-Hessian Lipschitz constant $L_{x,\ell} = 1$ for every epoch $\ell$. -/
theorem exProblem_Lx (ℓ : ℕ) : exProblem.Lx ℓ = 1 := by
  rw [exProblem.Lx_def]
  have hf : ∀ x : InputSpace exNBlock, ‖fderiv ℝ (gradient (exProblem.f ℓ)) x‖ = 1 := fun x ↦ by
    rw [funext (gradient_exProblem_f ℓ), fderiv_sub_const, fderiv_fun_id, norm_id_exInput]
  rw [show (fun x ↦ ‖fderiv ℝ (gradient (exProblem.f ℓ)) x‖) '' exProblem.xSet = {1} by
    ext r; simp only [mem_image, mem_singleton_iff, hf]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨exInit, exInit_mem_xSet, h.symm⟩⟩, csSup_singleton]

/-- Exact output-Hessian Lipschitz constant $L_{y,\ell} = 1$ for every epoch $\ell$. -/
theorem exProblem_Ly (ℓ : ℕ) : exProblem.Ly ℓ = 1 := by
  rw [exProblem.Ly_def]
  have hf : ∀ y : OutputSpace exMBlock, ‖fderiv ℝ (gradient (exProblem.g ℓ)) y‖ = 1 := fun y ↦ by
    rw [funext (gradient_exProblem_g ℓ), fderiv_fun_id, norm_id_exInput]
  have hy0 : (0 : OutputSpace exMBlock) ∈ exProblem.yBox :=
    exProblem.ySet_subset_yBox (exProblem.mem_ySet_iff.mpr ⟨0, zero_mem_exSet, map_zero _⟩)
  rw [show (fun y ↦ ‖fderiv ℝ (gradient (exProblem.g ℓ)) y‖) '' exProblem.yBox = {1} by
    ext r; simp only [mem_image, mem_singleton_iff, hf]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, hy0, h.symm⟩⟩, csSup_singleton]

/-- Verification of $2 / (B (L_{x,\ell} + L_{y,\ell}\lVert C\rVert^2)) \le 1$ for $B = 3$. -/
theorem exProblem_lip_condition (ℓ : ℕ) :
    2 / ((3 : ℝ) * (exProblem.Lx ℓ + exProblem.Ly ℓ * ‖exProblem.C‖ ^ 2)) ≤ 1 := by
  rw [exProblem_Lx, exProblem_Ly, exProblem_C, norm_exC]; norm_num

/-- At epoch $0$, the unique constrained minimizer is $x^*(t_0) = 0$. -/
theorem exProblem_xStar_zero : exProblem.xStar 0 = 0 := by
  symm
  refine exProblem.eq_xStar_of_isMinOn (exProblem_hasConvexObjectivesInf.toFinite 0)
    exProblem_hasPolyhedralConstraints le_rfl zero_mem_exSet (isMinOn_iff.mpr fun z _ ↦ ?_)
  simp only [exProblem.reducedObj_def, exProblem_f, exProblem_g, exProblem_C, exShift_def,
    Even.zero, ↓reduceIte, sub_zero, map_zero, norm_zero]
  nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖exC z‖]

/-- Genuine time variation: $x^*(t_0) \neq x^*(t_1)$. -/
theorem exProblem_xStar_zero_ne_one : exProblem.xStar 0 ≠ exProblem.xStar 1 := by
  intro heq
  have h1 : exProblem.xStar 1 = 0 := heq.symm.trans exProblem_xStar_zero
  have hle := exProblem.reducedObj_xStar_le (exProblem_hasConvexObjectivesInf.toFinite 1)
    exProblem_hasPolyhedralConstraints le_rfl
    (exVec_mem_xSet (a := 1 / 16) (b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [h1, exProblem.reducedObj_def, exProblem.reducedObj_def] at hle
  simp only [exProblem_f, exProblem_g, exProblem_C, exShift_def, Nat.not_even_one, ↓reduceIte,
    zero_sub, norm_neg, map_zero, norm_zero, exShiftOne_def] at hle
  rw [norm_sq_exInput, norm_sq_exInput, norm_sq_exInput] at hle
  simp only [PiLp.sub_apply, exC_apply_zero, exC_apply_one] at hle; norm_num at hle

/-- Time-variation Lipschitz constant $L_t = 1$. -/
def exLtTime : ℝ := 1
/-- Objective-change sampling interval $\Delta = 1$. -/
def exDelta : ℝ := 1
/-- Uniform minimizer-drift upper bound $\sigma_\ell = 6$. -/
def exSigma : ℕ → ℝ := fun _ ↦ 6

/-- Assumption 3 (unbounded horizon) holds for `exProblem` with `LtTime = 1`, `Δ = 1`, `σ = 6`. -/
theorem exProblem_hasBoundedTimeVariationInf :
    exProblem.HasBoundedTimeVariationInf exLtTime exDelta exSigma := by
  rw [exProblem.hasBoundedTimeVariationInf_def]
  refine ⟨one_pos, one_pos, fun _ ↦ by dsimp [exSigma]; norm_num, fun ℓ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hm : ∀ k ≤ ℓ + 1, exProblem.xStar k ∈ exProblem.xSet := fun k hk ↦
      exProblem.xStar_mem (exProblem_hasConvexObjectivesInf.toFinite (ℓ + 1))
        exProblem_hasPolyhedralConstraints hk
    have h1 := exProblem.mem_xSet_iff.mp (hm (ℓ + 1) le_rfl)
    have h2 := exProblem.mem_xSet_iff.mp (hm ℓ (Nat.le_succ ℓ))
    have ha1 := (mem_exXBlock_iff 0 _).mp (h1 0); have hb1 := (mem_exXBlock_iff 1 _).mp (h1 1)
    have ha2 := (mem_exXBlock_iff 0 _).mp (h2 0); have hb2 := (mem_exXBlock_iff 1 _).mp (h2 1)
    have hsq : ‖exProblem.xStar (ℓ + 1) - exProblem.xStar ℓ‖ ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [norm_sq_exInput]; simp only [PiLp.sub_apply]; nlinarith
    change ‖exProblem.xStar (ℓ + 1) - exProblem.xStar ℓ‖ ≤ 6
    nlinarith [norm_nonneg (exProblem.xStar (ℓ + 1) - exProblem.xStar ℓ)]
  · intro x hx y _
    have hx0 := (mem_exXBlock_iff 0 _).mp (exProblem.mem_xSet_iff.mp hx 0)
    simp only [exProblem.obj_def, exProblem_f, exProblem_g, exProblem_t, exLtTime, one_mul,
      show |((ℓ + 1 : ℕ) : ℝ) - (ℓ : ℝ)| = 1 by push_cast; norm_num]
    have hdiff : |(1 / 2 : ℝ) * ‖x - exShiftOne‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2| ≤ 1 := by
      rw [norm_sq_exInput, norm_sq_exInput]
      simp only [PiLp.sub_apply, exShiftOne_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    by_cases he : Even ℓ
    · simpa [exShift_def, he, show ¬ Even (ℓ + 1) by simpa [Nat.even_add_one] using he] using hdiff
    · simpa [exShift_def, he, show Even (ℓ + 1) by simpa [Nat.even_add_one] using he,
        abs_sub_comm] using hdiff
  · simp only [exProblem_t, exDelta]; push_cast; norm_num

/-! ### Genuinely Asynchronous Two-Agent Schedule (`B = 3`) -/

/-- Alternating computation sets: agent 0 at even ticks, agent 1 at odd ticks. -/
def exCompSet : Fin 2 → Set ℕ := fun i ↦ if i.1 = 0 then {k | Even k} else {k | Odd k}
/-- Alternating measurement sets matching `exCompSet`. -/
def exMeasSet : Fin 2 → Set ℕ := fun i ↦ if i.1 = 0 then {k | Even k} else {k | Odd k}

/-- Genuinely asynchronous packet-passing schedule (`B = 3`) with alternating updates/measurements
and unit communication lag between agents 0 and 1. -/
noncomputable def exSched : AsyncSchedule 2 :=
  packetAsyncSchedule exCompSet exMeasSet (fun _ _ ↦ Set.univ)

private lemma exSched_exists_mem_Ico (i : Fin 2) (k : ℕ) :
    ∃ τ ∈ Finset.Ico k (k + 3), τ ∈ exCompSet i := by
  have hk0 : k ∈ Finset.Ico k (k + 3) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hk1 : k + 1 ∈ Finset.Ico k (k + 3) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  fin_cases i
  · by_cases hk : Even k
    · exact ⟨k, hk0, by simp [exCompSet, hk]⟩
    · exact ⟨k + 1, hk1, by simp [exCompSet, Nat.even_add_one, hk]⟩
  · by_cases hk : Odd k
    · exact ⟨k, hk0, by simp [exCompSet, hk]⟩
    · exact ⟨k + 1, hk1, by simp [exCompSet, Nat.not_odd_iff_even.mp hk]⟩

private lemma exSched_mu_self_bounds (j : Fin 2) (m : ℕ) :
    m ≤ exSched.mu j j m + 2 ∧ exSched.mu j j m ≤ m := by
  refine ⟨?_, exSched.mu_self_le j m⟩
  match m with
  | 0 | 1 => omega
  | k + 2 =>
    rw [exSched.mu_self_succ, exSched.mu_self_succ,
      show exSched.measSet = exMeasSet from packetAsyncSchedule_measSet _ _ _]
    fin_cases j
    · by_cases hk : Even k
      · simp [exMeasSet, hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk]
      · simp [exMeasSet, show Even (k + 1) by simpa [Nat.even_add_one] using hk]
    · by_cases hk : Odd k
      · simp [exMeasSet, hk, show ¬ Odd (k + 1) by simpa [Nat.odd_add_one] using hk]
      · simp [exMeasSet,
          show Odd (k + 1) by simpa [Nat.odd_add_one] using Nat.not_odd_iff_even.mp hk]

/-- Assumption 5 holds for `exSched` with partial asynchrony bound $B = 3$. -/
theorem exSched_isPartiallyAsynchronous : IsPartiallyAsynchronous exSched 3 := by
  rw [isPartiallyAsynchronous_def]
  refine ⟨by decide, fun i k ↦ by simpa [exSched] using exSched_exists_mem_Ico i k,
    fun i k ↦ by simpa [exSched, exCompSet, exMeasSet] using exSched_exists_mem_Ico i k,
    fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [exSched.tau_self]; omega
    · cases k with
      | zero => rw [exSched, packetAsyncSchedule_tau_zero_of_ne _ _ _ hij]; omega
      | succ m => rw [exSched, packetAsyncSchedule_tau_succ_of_ne _ _ _ hij]; simp
  · by_cases hij : i = j
    · subst hij; have := exSched_mu_self_bounds i k; omega
    · cases k with
      | zero => rw [exSched, packetAsyncSchedule_mu_zero_of_ne _ _ _ hij]; omega
      | succ m =>
        have h := exSched_mu_self_bounds j m
        rw [exSched, packetAsyncSchedule_mu_succ_of_ne _ _ _ hij]; simp only [mem_univ, ↓reduceIte]
        rw [exSched] at h; omega

/-- Genuine asynchrony witness: agent 0 skips tick 1 and has communication lag 1 from agent 1. -/
theorem exSched_genuinely_asynchronous :
    1 ∉ exSched.compSet 0 ∧ exSched.tau 0 1 1 = 0 ∧ exSched.tau 0 1 1 ≠ 1 := by
  have htau : exSched.tau 0 1 1 = 0 := by
    rw [exSched, packetAsyncSchedule_tau_succ_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]; simp
  exact ⟨by simp [exSched, exCompSet], htau, by omega⟩

/-! ### Uniform Admissible Stepsize and Joint Instantiation of All Five Main Results -/

private lemma exProblem_const_params (g : ℝ) (ℓ : ℕ) :
    exProblem.DAt 3 (fun _ ↦ g) ℓ = exProblem.DAt 3 (fun _ ↦ g) 0 ∧
      exProblem.EAt 3 ℓ = exProblem.EAt 3 0 ∧ exProblem.FAt 1 3 ℓ = exProblem.FAt 1 3 0 ∧
      exProblem.GAt 1 3 ℓ = exProblem.GAt 1 3 0 ∧
      exProblem.rhoAt 1 3 (fun _ ↦ g) ℓ = exProblem.rhoAt 1 3 (fun _ ↦ g) 0 := by
  have hD : exProblem.DAt 3 (fun _ ↦ g) ℓ = exProblem.DAt 3 (fun _ ↦ g) 0 := by
    simp only [exProblem.DAt_def, exProblem_Lx, exProblem_Ly]
  have hF : exProblem.FAt 1 3 ℓ = exProblem.FAt 1 3 0 := by
    simp only [exProblem.FAt_def, exProblem.Lt_def, exProblem.errBoundLam_def,
      exProblem.KConst_def, exProblem_Lx, exProblem_Ly]
  refine ⟨hD, by simp only [exProblem.EAt_def, exProblem_Lx, exProblem_Ly], hF,
    by simp only [exProblem.GAt_def, exProblem.Lt_def, exProblem.errBoundLam_def,
      exProblem.KConst_def, exProblem_Lx, exProblem_Ly],
    by rw [exProblem.rhoAt_def, exProblem.rhoAt_def, exProblem.cAt_def, exProblem.cAt_def, hD, hF]⟩

private lemma exProblem_VAt_eq_zero_or_one (g : ℝ) (ℓ : ℕ) :
    exProblem.VAt 1 exLtTime exDelta exSigma 3 (fun _ ↦ g) ℓ =
      if Even ℓ then exProblem.VAt 1 exLtTime exDelta exSigma 3 (fun _ ↦ g) 0
      else exProblem.VAt 1 exLtTime exDelta exSigma 3 (fun _ ↦ g) 1 := by
  have hf : exProblem.f ℓ = if Even ℓ then exProblem.f 0 else exProblem.f 1 :=
    funext fun x ↦ by by_cases h : Even ℓ <;> simp [exProblem_f, exShift_def, h]
  have hMx : exProblem.Mx ℓ = if Even ℓ then exProblem.Mx 0 else exProblem.Mx 1 := by
    by_cases h : Even ℓ <;>
      simp only [h, ↓reduceIte, exProblem.Mx_def, exProblem_Lx, by simpa [h] using hf]
  have hMy : exProblem.My ℓ = exProblem.My 0 ∧ exProblem.My 1 = exProblem.My 0 := by
    simp only [exProblem.My_def, exProblem_Ly]; exact ⟨rfl, rfl⟩
  have hLJ : exProblem.LJ ℓ = if Even ℓ then exProblem.LJ 0 else exProblem.LJ 1 := by
    by_cases h : Even ℓ <;> simp [exProblem.LJ_def, hMx, hMy.1, hMy.2, h]
  have hp := exProblem_const_params g ℓ; have hp1 := exProblem_const_params g 1
  by_cases h : Even ℓ <;>
    simp only [h, ↓reduceIte, exProblem.VAt_def, hLJ, hMx, hMy.1, hMy.2, exSigma, exProblem_Lx,
      exProblem_Ly, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1]

private noncomputable def exGammaLB (N B : ℕ) (Lx Ly Cnorm E F G R : ℝ) : ℝ :=
  min (2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * Lx + (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * Cnorm ^ 2 * Ly))
    (min (1 / ((1 + (B : ℝ)) * Lx + (1 + (B : ℝ) * (N : ℝ)) * Cnorm ^ 2 * Ly))
      (min ((1 / 2) / E) (min ((G / F + 2 * E)⁻¹)
        (min (1 / (4 * (G / F + 2 * E))) (min ((1 / 2) / (R + 2 * E + 1)) (1 / 2))))))

private lemma exGammaLB_le_gammaMax {N B : ℕ} {Lx Ly Cnorm D E F G a b R : ℝ}
    (hB : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) (hE : 0 < E) (hF13 : 13 ≤ F) (hG : 0 < G)
    (ha : 0 < a) (hb : 0 < b) (hD_lb : 1 / 2 ≤ D) (hD_ub : D ≤ 1) (hR : a / b ≤ R) (hR0 : 0 ≤ R) :
    exGammaLB N B Lx Ly Cnorm E F G R ≤ gammaMax N B Lx Ly Cnorm D E F G (cConst D F) a b := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hF0 : 0 < F := (by linarith only [hF13])
  have hD0 : 0 < D := (by linarith only [hD_lb])
  have hc0 : 0 < cConst D F := by rw [cConst_def]; positivity
  have hc1 : cConst D F < 1 := by
    rw [cConst_def, div_lt_one (by linarith only [hF0, hD0])]; linarith only [hF13, hD0]
  have hH_ub : G / F + E / D ≤ G / F + 2 * E := by
    have : E / D ≤ 2 * E := by rw [div_le_iff₀ hD0]; nlinarith only [hD_lb, hE]
    linarith only [this]
  have hH0 : 0 < G / F + E / D := by positivity
  rw [exGammaLB, gammaMax_def]; simp only [le_min_iff, min_le_iff]
  refine ⟨Or.inl le_rfl, Or.inr (Or.inl (div_le_div_of_nonneg_right (by norm_num) (by positivity))),
    Or.inr (Or.inr (Or.inl (div_le_div_of_nonneg_right hD_lb hE.le))),
    Or.inr (Or.inr (Or.inr (Or.inl (inv_anti₀ hH0 hH_ub)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hc1])))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))⟩
  · have hcf : D / (8 * F * (G / F + E / D) * cConst D F) =
        (2 * F + 2 * D) / (8 * F * (G / F + E / D)) := by
      rw [cConst_def]; field_simp [hD0.ne', hF0.ne', hH0.ne', (by positivity : 2 * F + 2 * D ≠ 0)]
    rw [hcf, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hF0, hD0, hH0, hH_ub]
  · set Bcoef : ℝ := a / b + 2 * E + D * cConst D F
    have hdisc := gammaMax_disc_pos hD0 hE hc0 ha hb
    have hBpos : 0 < Bcoef := by dsimp only [Bcoef]; positivity
    have hsqrt : Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F) ≤ Bcoef :=
      Real.sqrt_le_iff.mpr ⟨hBpos.le, by nlinarith only [mul_pos hD0 (mul_pos hE hc0)]⟩
    have hden : 0 < Bcoef + Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F) :=
      add_pos_of_pos_of_nonneg hBpos (Real.sqrt_nonneg _)
    rw [show (Bcoef - Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F)) / (2 * E * cConst D F) =
          2 * D / (Bcoef + Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F)) by
        rw [div_eq_div_iff (by positivity) hden.ne']; nlinarith only [Real.sq_sqrt hdisc.le],
      div_le_div_iff₀ (by positivity) hden]
    have hB_ub : Bcoef ≤ R + 2 * E + 1 := by
      dsimp only [Bcoef]; nlinarith only [hR, hD0, hD_ub, hc0, hc1]
    nlinarith only [hD_lb, hB_ub, hsqrt, hR0, hE]

private lemma sSup_range_exProblem_rhoAt (g : ℝ) :
    sSup (Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g))) = exProblem.rhoAt 1 3 (fun _ ↦ g) 0 := by
  rw [show Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g)) = {exProblem.rhoAt 1 3 (fun _ ↦ g) 0} by
    ext r; simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨ℓ, hℓ⟩ ↦ hℓ ▸ (exProblem_const_params g ℓ).2.2.2.2, fun h ↦ ⟨0, h.symm⟩⟩,
    csSup_singleton]

private lemma exists_uniform_admissible_stepsize_above :
    ∃ (g : ℝ) (r_min : ℕ), 0 < g ∧ 2 ≤ r_min ∧
      (∀ r_const : ℕ, r_min ≤ r_const →
        ∀ ℓ : ℕ, 0 < g ∧
          g < exProblem.gammaMaxAt 1 exLtTime exDelta exSigma (fun _ ↦ r_const) 3 (fun _ ↦ g) ℓ) ∧
      BddAbove (Set.range (exProblem.VAt 1 exLtTime exDelta exSigma 3 (fun _ ↦ g))) ∧
      0 < sSup (Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g))) ∧
      sSup (Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g))) < 1 := by
  have hConv := exProblem_hasConvexObjectivesInf; have hC := exProblem_hasPolyhedralConstraints
  have hTime := exProblem_hasBoundedTimeVariationInf; have hB : 0 < (3 : ℕ) := by decide
  have hCf1 := hConv.toFinite 1; have h01 : (0 : ℕ) ≤ 1 := Nat.zero_le 1
  have hLx := exProblem.Lx_pos hCf1 hC h01; have hLy := exProblem.Ly_pos hCf1 hC h01
  have hE := exProblem.EAt_pos hCf1 hC hB h01; have hF := exProblem.FAt_pos hCf1 hC h01 (B := 3)
  have hF13 := exProblem.FAt_ge_thirteen hCf1 hC h01 (B := 3)
  have hG := exProblem.GAt_pos hCf1 hC hB h01
  have hb := exProblem.bAt_pos hC hB; have hdiam := exProblem.diam_xSet_pos hC
  set E := exProblem.EAt 3 0; set F := exProblem.FAt 1 3 0; set G := exProblem.GAt 1 3 0
  set a0_ub := aZero 3 (exProblem.LJ 0) ‖exProblem.C‖ (Metric.diam exProblem.xSet) (1 / 2) E F G
  set V_ub := max
    (VConst 3 exDelta exLtTime (exProblem.LJ 0) (exSigma 0) ‖exProblem.C‖ (exProblem.Mx 0)
      (exProblem.My 0) (Metric.diam exProblem.xSet) (exProblem.Lx 0) (exProblem.Ly 0) (1 / 2) E F G)
    (VConst 3 exDelta exLtTime (exProblem.LJ 1) (exSigma 1) ‖exProblem.C‖ (exProblem.Mx 1)
      (exProblem.My 1) (Metric.diam exProblem.xSet) (exProblem.Lx 1) (exProblem.Ly 1) (1 / 2) E F G)
  set M_a := max a0_ub (2 * V_ub)
  set R0 := 16 * E * (G / F + 2 * E) * F; set R := max R0 (M_a / exProblem.bAt 3)
  have hR_nn : 0 ≤ R := (by dsimp only [R0]; positivity : 0 ≤ R0).trans (le_max_left _ _)
  set L := exGammaLB 2 3 (exProblem.Lx 0) (exProblem.Ly 0) ‖exProblem.C‖ E F G R
  have hLpos : 0 < L := by
    dsimp only [L, exGammaLB]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))))
  set g : ℝ := L / 2; set γ : ℕ → ℝ := fun _ ↦ g; have hg_pos : 0 < g := half_pos hLpos
  have hD_lb : 1 / 2 ≤ exProblem.DAt 3 γ 0 := by
    rw [exProblem.DAt_def, DConst_def]
    have hg_le : g ≤ 1 / ((1 + (3 : ℝ)) * exProblem.Lx 0 +
        (1 + (3 : ℝ) * (2 : ℝ)) * ‖exProblem.C‖ ^ 2 * exProblem.Ly 0) :=
      (half_le_self hLpos.le).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [(le_div_iff₀ (by positivity :
      0 < (1 + (3 : ℝ)) * exProblem.Lx 0 +
        (1 + (3 : ℝ) * (2 : ℝ)) * ‖exProblem.C‖ ^ 2 * exProblem.Ly 0)).mp hg_le]
  have hD_ub := (exProblem.DAt_lt_one (B := 3) (γ := γ) hCf1 hC h01 hg_pos).le
  have hD0 : 0 < exProblem.DAt 3 γ 0 := by linarith only [hD_lb]
  have hc0 := exProblem.cAt_pos hCf1 hC h01 hD0
  have hρ_lt1 := exProblem.rhoAt_lt_one hg_pos hc0
  have hρ_pos : 0 < exProblem.rhoAt 1 3 γ 0 := by
    have hc1 := exProblem.cAt_lt_half hCf1 hC h01 hD0
      (exProblem.DAt_lt_one (B := 3) (γ := γ) hCf1 hC h01 hg_pos)
    have hg_half : g ≤ 1 / 2 := (half_le_self hLpos.le).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    rw [exProblem.rhoAt_def, rhoConst_def]; nlinarith only [hg_pos, hg_half, hc0, hc1]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ_lt1
  refine ⟨g, max 2 (m + 1), hg_pos, le_max_left _ _, ?_, ?_,
    (sSup_range_exProblem_rhoAt g).symm ▸ hρ_pos, (sSup_range_exProblem_rhoAt g).symm ▸ hρ_lt1⟩
  · intro r_const hr_const
    have hpow_half : exProblem.rhoAt 1 3 γ 0 ^ ((r_const : ℤ) - 1) ≤ 1 / 2 := by
      have h1 := (le_max_left 2 (m + 1)).trans hr_const
      have h2 := (le_max_right 2 (m + 1)).trans hr_const
      rw [show ((r_const : ℤ) - 1) = ((r_const - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact (pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)).trans hm.le
    have ha0_le : exProblem.aZeroAt 1 3 γ ≤ a0_ub := by
      rw [exProblem.aZeroAt_def, aZero_def]; dsimp only [a0_ub]; rw [aZero_def]
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (sq_nonneg _))
    have hV_le : ∀ ℓ : ℕ, exProblem.VAt 1 exLtTime exDelta exSigma 3 γ ℓ ≤ V_ub := by
      have hstep : ∀ k ≤ 1, exProblem.VAt 1 exLtTime exDelta exSigma 3 γ k ≤
          VConst 3 exDelta exLtTime (exProblem.LJ k) (exSigma k) ‖exProblem.C‖ (exProblem.Mx k)
            (exProblem.My k) (Metric.diam exProblem.xSet) (exProblem.Lx k) (exProblem.Ly k)
            (1 / 2) E F G := fun k hk ↦ by
        have hp := exProblem_const_params g k
        rw [exProblem.VAt_def, VConst_def, VConst_def, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]
        have hLxk := (exProblem.Lx_pos hCf1 hC hk).le; have hLyk := (exProblem.Ly_pos hCf1 hC hk).le
        have hq : 8 * E * (G / F + E / exProblem.DAt 3 γ 0) * F * (3 : ℝ) ^ 2 *
              Metric.diam exProblem.xSet ^ 2 *
              (exProblem.Lx k + exProblem.Ly k * ‖exProblem.C‖ ^ 2) / (2 * exProblem.DAt 3 γ 0) ≤
            8 * E * (G / F + E / (1 / 2)) * F * (3 : ℝ) ^ 2 * Metric.diam exProblem.xSet ^ 2 *
              (exProblem.Lx k + exProblem.Ly k * ‖exProblem.C‖ ^ 2) / (2 * (1 / 2)) := by gcongr
        linarith only [hq]
      intro ℓ; rw [exProblem_VAt_eq_zero_or_one]; split_ifs
      · exact (hstep 0 h01).trans (le_max_left _ _)
      · exact (hstep 1 le_rfl).trans (le_max_right _ _)
    have ha_bounds : ∀ ℓ : ℕ,
        0 < exProblem.aSeq 1 exLtTime exDelta exSigma (fun _ ↦ r_const) 3 γ ℓ ∧
          exProblem.aSeq 1 exLtTime exDelta exSigma (fun _ ↦ r_const) 3 γ ℓ ≤ M_a := by
      intro ℓ; induction ℓ with
      | zero =>
        rw [exProblem.aSeq_zero]
        exact ⟨exProblem.aZeroAt_pos hCf1 hC, ha0_le.trans (le_max_left _ _)⟩
      | succ k ih =>
        rw [exProblem.aSeq_succ, (exProblem_const_params g k).2.2.2.2]
        have hVk := exProblem.VAt_pos (hConv.toFinite (k + 1)) hC (hTime.toFinite (k + 1)) hB
          le_rfl (by rw [(exProblem_const_params g (k + 1)).1]; exact hD0)
        refine ⟨by linarith only [mul_pos ih.1 (zpow_pos hρ_pos ((r_const : ℤ) - 1)), hVk], ?_⟩
        have hmul := mul_le_mul ih.2 hpow_half (zpow_pos hρ_pos _).le (ih.1.le.trans ih.2)
        linarith only [hmul, hV_le (k + 1), (le_max_right a0_ub (2 * V_ub) : 2 * V_ub ≤ M_a)]
    intro ℓ; refine ⟨hg_pos, ?_⟩
    cases ℓ with
    | zero =>
      rw [exProblem.gammaMaxAt_zero, exProblem.gammaMaxZero_def, exProblem.cAt_def]
      have ha0 := exProblem.aZeroAt_pos hCf1 hC (p := 1) (B := 3) (γ := γ)
      have hb0 := exProblem.bZeroAt_pos hCf1 hC hB hD0 (p := 1)
      have hab_le : exProblem.aZeroAt 1 3 γ / exProblem.bZeroAt 1 3 γ ≤ R := by
        have h1 : exProblem.aZeroAt 1 3 γ / exProblem.bZeroAt 1 3 γ =
            8 * E * (G / F + E / exProblem.DAt 3 γ 0) * F / exProblem.DAt 3 γ 0 := by
          rw [exProblem.bZeroAt_def, bZero_def]; dsimp only [E, F, G]
          field_simp [ha0.ne', hD0.ne', (by positivity :
            8 * exProblem.EAt 3 0 * (exProblem.GAt 1 3 0 / exProblem.FAt 1 3 0 +
              exProblem.EAt 3 0 / exProblem.DAt 3 γ 0) * exProblem.FAt 1 3 0 ≠ 0)]
        have hED : E / exProblem.DAt 3 γ 0 ≤ 2 * E := by
          rw [div_le_iff₀ hD0]; nlinarith only [hD_lb, hE]
        exact (h1 ▸ (by gcongr : 8 * E * (G / F + E / exProblem.DAt 3 γ 0) * F /
          exProblem.DAt 3 γ 0 ≤ 8 * E * (G / F + 2 * E) * F / (1 / 2))).trans
            ((by dsimp only [R0]; ring : _ = R0).trans_le (le_max_left _ _))
      exact (half_lt_self hLpos).trans_le (exGammaLB_le_gammaMax hB hLx hLy hE hF13 hG ha0 hb0
        hD_lb hD_ub hab_le hR_nn)
    | succ k =>
      have hp := exProblem_const_params g (k + 1)
      rw [exProblem.gammaMaxAt_succ, exProblem.cAt_def,
        show exProblem.Lx (k + 1) = exProblem.Lx 0 by rw [exProblem_Lx, exProblem_Lx],
        show exProblem.Ly (k + 1) = exProblem.Ly 0 by rw [exProblem_Ly, exProblem_Ly],
        hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]
      exact (half_lt_self hLpos).trans_le (exGammaLB_le_gammaMax hB hLx hLy hE hF13 hG
        (ha_bounds (k + 1)).1 hb hD_lb hD_ub
        ((div_le_div_of_nonneg_right (ha_bounds (k + 1)).2 hb.le).trans (le_max_right _ _)) hR_nn)
  · refine ⟨max (exProblem.VAt 1 exLtTime exDelta exSigma 3 γ 0)
      (exProblem.VAt 1 exLtTime exDelta exSigma 3 γ 1), ?_⟩
    rintro _ ⟨ℓ, rfl⟩; rw [exProblem_VAt_eq_zero_or_one]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- **Joint Non-Vacuity for Theorem 1**: instantiates `theorem1_static_convergence` on `(exProblem,
exSched)` for every feasible initial state `x₀ ∈ exProblem.xSet` and every block count `r₀`. -/
theorem example_theorem1_instantiation :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < exProblem.gammaMaxZero 1 3 (fun _ ↦ γ₀) ∧
      ∀ x₀ ∈ exProblem.xSet, ∀ r₀ : ℕ,
        alphaMetric exProblem (fun _ ↦ 0) (fun _ ↦ γ₀) exSched x₀ 0 (r₀ * 3) ≤
            exProblem.aZeroAt 1 3 (fun _ ↦ γ₀) *
              exProblem.rhoAt 1 3 (fun _ ↦ γ₀) 0 ^ ((r₀ : ℤ) - 1) ∧
          betaMetric exProblem (fun _ ↦ 0) (fun _ ↦ γ₀) exSched x₀ 3 (r₀ * 3) ≤
            exProblem.bZeroAt 1 3 (fun _ ↦ γ₀) *
              exProblem.rhoAt 1 3 (fun _ ↦ γ₀) 0 ^ ((r₀ : ℤ) - 1) ∧
          deltaMetric exProblem (fun _ ↦ 0) (fun _ ↦ γ₀) exSched x₀ 3 (r₀ * 3) ≤
            exProblem.dZeroAt 1 3 (fun _ ↦ γ₀) *
              exProblem.rhoAt 1 3 (fun _ ↦ γ₀) 0 ^ ((r₀ : ℤ) - 1) := by
  obtain ⟨γ₀, hγ0, hγmax⟩ := exists_admissible_gamma_zero (P := exProblem)
    (exProblem_hasConvexObjectivesInf.toFinite 0) exProblem_hasPolyhedralConstraints (B := 3)
    (by decide)
  exact ⟨γ₀, hγ0, hγmax, fun x₀ hx₀ r₀ ↦
    theorem1_static_convergence (exProblem_hasConvexObjectivesInf.toFinite 0)
      exProblem_hasPolyhedralConstraints exSched_isPartiallyAsynchronous hx₀ r₀ hγ0 hγmax⟩

/-- Existence of a uniform constant stepsize `g > 0` and constant block count `r_const ≥ 2`
satisfying all infinite-horizon stepsize, variation, and contraction hypotheses on `exProblem`. -/
theorem example_uniform_admissible_stepsize :
    ∃ (g : ℝ) (r_const : ℕ), 0 < g ∧ 2 ≤ r_const ∧
      (∀ ℓ : ℕ, 0 < g ∧
        g < exProblem.gammaMaxAt 1 exLtTime exDelta exSigma (fun _ ↦ r_const) 3 (fun _ ↦ g) ℓ) ∧
      BddAbove (Set.range (exProblem.VAt 1 exLtTime exDelta exSigma 3 (fun _ ↦ g))) ∧
      sSup (Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g))) < 1 := by
  obtain ⟨g, r_min, hg, hr2, hadm, hVbdd, _, hρlt⟩ := exists_uniform_admissible_stepsize_above
  exact ⟨g, r_min, hg, hr2, hadm r_min le_rfl, hVbdd, hρlt⟩

/-- **Joint Non-Vacuity for Theorems 2 and 3**: simultaneously instantiates finite-horizon tracking
(`theorem2_time_varying_convergence`, for every `T`) and asymptotic tracking
(`theorem3_asymptotic_tracking`) on `(exProblem, exSched)`. -/
theorem example_theorem2_theorem3_instantiation :
    ∃ (g : ℝ) (r_const : ℕ), 0 < g ∧ 2 ≤ r_const ∧
      ∀ x₀ ∈ exProblem.xSet,
        (∀ T : ℕ, ∀ ℓ ≤ T,
          alphaMetric exProblem (activeEpoch (fun _ ↦ r_const) 3) (fun _ ↦ g) exSched x₀ ℓ
              (etaBefore (fun _ ↦ r_const) 3 ℓ + r_const * 3) ≤
            exProblem.aSeq 1 exLtTime exDelta exSigma (fun _ ↦ r_const) 3 (fun _ ↦ g) ℓ *
              exProblem.rhoAt 1 3 (fun _ ↦ g) ℓ ^ ((r_const : ℤ) - 1)) ∧
        Filter.limsup
          (fun ℓ ↦ alphaMetric exProblem (activeEpoch (fun _ ↦ r_const) 3) (fun _ ↦ g)
            exSched x₀ ℓ (eta (fun _ ↦ r_const) 3 ℓ)) Filter.atTop ≤
          max (exProblem.aZeroAt 1 3 (fun _ ↦ g))
              (sSup (Set.range (exProblem.VAt 1 exLtTime exDelta exSigma 3 (fun _ ↦ g)))) *
            (sSup (Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g))) /
              (1 - sSup (Set.range (exProblem.rhoAt 1 3 (fun _ ↦ g))))) := by
  obtain ⟨g, r_const, hg, hr2, hadm, hVbdd, hρlt⟩ := example_uniform_admissible_stepsize
  have hTS : HasTimescaleSeparationInf (fun _ ↦ r_const) 3 :=
    (hasTimescaleSeparationInf_def _ _).mpr ⟨by decide, fun _ ↦ by omega⟩
  exact ⟨g, r_const, hg, hr2, fun x₀ hx₀ ↦
    ⟨fun T ℓ hℓ ↦ (theorem2_time_varying_convergence (exProblem_hasConvexObjectivesInf.toFinite T)
      exProblem_hasPolyhedralConstraints (exProblem_hasBoundedTimeVariationInf.toFinite T)
      (hTS.toFinite T) exSched_isPartiallyAsynchronous hx₀ (fun j _ ↦ exProblem_lip_condition j)
      (fun j _ ↦ hadm j) ℓ hℓ).1,
    theorem3_asymptotic_tracking exProblem_hasConvexObjectivesInf
      exProblem_hasPolyhedralConstraints exProblem_hasBoundedTimeVariationInf hTS
      exSched_isPartiallyAsynchronous hx₀ exProblem_lip_condition hadm (fun _ ↦ hr2) hVbdd hρlt⟩⟩

/-- **Joint Non-Vacuity for Theorem 4 and Corollary 1**: for any target `φ > 0`, instantiates both
finite-horizon (`theorem4_finite_horizon_operations`) and infinite-horizon
(`corollary1_infinite_horizon_operations`) operation-count bounds on `(exProblem, exSched)`. -/
theorem example_theorem4_corollary1_instantiation {φ : ℝ} (hφ : 0 < φ) :
    ∃ (g : ℝ) (r_const : ℕ), 0 < g ∧ 2 ≤ r_const ∧
      ∀ x₀ ∈ exProblem.xSet,
        (∀ T : ℕ, ∀ ℓ ≤ T,
          alphaMetric exProblem (activeEpoch (fun _ ↦ r_const) 3) (fun _ ↦ g) exSched x₀ ℓ
            (eta (fun _ ↦ r_const) 3 ℓ) ≤ φ) ∧
        (∀ ℓ : ℕ,
          alphaMetric exProblem (activeEpoch (fun _ ↦ r_const) 3) (fun _ ↦ g) exSched x₀ ℓ
            (eta (fun _ ↦ r_const) 3 ℓ) ≤ φ) := by
  obtain ⟨g, r_min, hg, hr2_min, hadm, hVbdd, hρ_pos, hρlt⟩ :=
    exists_uniform_admissible_stepsize_above
  set γ : ℕ → ℝ := fun _ ↦ g
  set V_inf := max (exProblem.aZeroAt 1 3 γ)
    (sSup (Set.range (exProblem.VAt 1 exLtTime exDelta exSigma 3 γ)))
  set ρ_inf := sSup (Set.range (exProblem.rhoAt 1 3 γ))
  set r_const : ℕ := max r_min ⌈1 + Real.log (φ / (V_inf + φ)) / Real.log ρ_inf⌉₊
  have hr2 : 2 ≤ r_const := hr2_min.trans (le_max_left _ _)
  have hγ := hadm r_const (le_max_left _ _)
  have ha0_pos := exProblem.aZeroAt_pos (exProblem_hasConvexObjectivesInf.toFinite 0)
    exProblem_hasPolyhedralConstraints (p := 1) (B := 3) (γ := γ)
  have hV_inf_pos : 0 < V_inf := ha0_pos.trans_le (le_max_left _ _)
  have hr_cor : 1 + Real.log (φ / (V_inf + φ)) / Real.log ρ_inf ≤ (r_const : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right r_min _)
  refine ⟨g, r_const, hg, hr2, fun x₀ hx₀ ↦ ⟨fun T ↦ ?_,
    corollary1_infinite_horizon_operations exProblem_hasConvexObjectivesInf
      exProblem_hasPolyhedralConstraints exProblem_hasBoundedTimeVariationInf
      exSched_isPartiallyAsynchronous hx₀ hφ hr2 exProblem_lip_condition hγ hVbdd hρlt hr_cor⟩⟩
  refine theorem4_finite_horizon_operations (exProblem_hasConvexObjectivesInf.toFinite T)
    exProblem_hasPolyhedralConstraints (exProblem_hasBoundedTimeVariationInf.toFinite T)
    exSched_isPartiallyAsynchronous hx₀ hφ hr2 (fun j _ ↦ exProblem_lip_condition j)
    (fun j _ ↦ hγ j) ?_
  dsimp only
  set hne : (Finset.range (T + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
  set Vmax := max (exProblem.aZeroAt 1 3 γ)
    ((Finset.range (T + 1)).sup' hne (exProblem.VAt 1 exLtTime exDelta exSigma 3 γ))
  set rhomax := (Finset.range (T + 1)).sup' hne (exProblem.rhoAt 1 3 γ)
  have hrhomax_eq : rhomax = ρ_inf := by
    dsimp only [rhomax, ρ_inf]
    rw [Finset.sup'_congr hne rfl fun j _ ↦ (exProblem_const_params g j).2.2.2.2,
      Finset.sup'_const, sSup_range_exProblem_rhoAt]
  have hVmax_pos : 0 < Vmax := ha0_pos.trans_le (le_max_left _ _)
  have hVmax_le : Vmax ≤ V_inf :=
    max_le_max le_rfl (Finset.sup'_le hne _ fun j _ ↦ le_csSup hVbdd ⟨j, rfl⟩)
  have harg_le : φ / (V_inf + φ) ≤
      (Vmax * ρ_inf ^ ((T + 2) * (r_const - 1)) + φ) / (Vmax + φ) :=
    (div_le_div_of_nonneg_left hφ.le (by positivity) (by linarith only [hVmax_le])).trans
      (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hVmax_pos.le (pow_nonneg hρ_pos.le _))) (by positivity))
  have hdiv_le : Real.log ((Vmax * rhomax ^ ((T + 2) * (r_const - 1)) + φ) / (Vmax + φ)) /
        Real.log rhomax ≤ Real.log (φ / (V_inf + φ)) / Real.log ρ_inf := by
    rw [hrhomax_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log (by positivity) harg_le)
      (inv_nonpos.mpr (Real.log_neg hρ_pos hρlt).le)
  linarith only [hdiv_le, hr_cor]

end Papers.arxiv_2312_00646
