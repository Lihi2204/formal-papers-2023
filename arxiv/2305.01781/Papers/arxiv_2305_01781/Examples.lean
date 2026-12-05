module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01781.Superdifferential
public import Papers.arxiv_2305_01781.VariationalReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Examples (`arXiv:2305.01781v1`, Section 9)

Worked verification of Section 9 Examples 1 and 2 (`template.tex:1011–1060`): initial penalties
$I(0, 0) = 1$ and $I(0, 0) = 65/8$, exact BVP solutions and global minimizers with
$I(x^*, z^*) = 0$, joint non-vacuity of the Theorems 5.1–5.2 and 6.1–6.2 hypotheses, and
multi-branch non-singleton superdifferentials on $s(x) = x_1 - x_2 = 0$.
Source correspondence: `template.tex:1011–1060`. Source discrepancies: None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Private calculus, finite-maximum, and $L^2$ singleton helpers -/

private lemma withLp_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    (WithLp.toLp 2 v : PhaseVec n) = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma hasDerivAt_withLp {n : ℕ} {g : ℝ → Fin n → ℝ} {g' : Fin n → ℝ} {t : ℝ}
    (hg : ∀ i : Fin n, HasDerivAt (fun τ ↦ g τ i) (g' i) t) :
    HasDerivAt (fun τ : ℝ ↦ (WithLp.toLp 2 (g τ) : PhaseVec n)) (WithLp.toLp 2 g') t := by
  simp_rw [withLp_eq_sum_single]
  convert HasDerivAt.sum fun i _ ↦ (hg i).smul_const (EuclideanSpace.single i (1 : ℝ))
  ext τ; simp

private lemma continuous_withLp {α : Type*} [TopologicalSpace α] {n : ℕ} {g : α → Fin n → ℝ}
    (hg : ∀ i : Fin n, Continuous (fun a ↦ g a i)) :
    Continuous (fun a : α ↦ (WithLp.toLp 2 (g a) : PhaseVec n)) := by
  classical
  suffices ∀ s : Finset (Fin n),
      Continuous fun a : α ↦ ∑ i ∈ s, g a i • EuclideanSpace.single i (1 : ℝ) by
    simpa only [withLp_eq_sum_single] using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]; exact ((hg i).smul continuous_const).add ih

private lemma isPiecewiseC1Traj_of_hasDerivAt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x z : ℝ → PhaseVec n} (hd : ∀ t : ℝ, HasDerivAt x (z t) t) (hz : Continuous z) :
    (∀ t ∈ Icc 0 T, oneSidedDeriv T x t = z t) ∧ IsPiecewiseC1Traj T x := by
  have hderiv : ∀ t ∈ Icc 0 T, oneSidedDeriv T x t = z t := fun t ht ↦ by
    rcases ht.2.lt_or_eq with hlt | heq
    · simp only [oneSidedDeriv_def, hlt, ↓reduceIte]
      exact (hd t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
    · rw [heq]; simp only [oneSidedDeriv_def, lt_irrefl, ↓reduceIte]
      exact (hd T).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic T)
  refine ⟨hderiv, (isPiecewiseC1Traj_def T x).mpr
    ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn,
      fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩) ▸ (hd t).hasDerivWithinAt,
      (hderiv T ⟨hT, le_rfl⟩) ▸ (hd T).hasDerivWithinAt,
      isPiecewiseContinuousOn_of_continuousOn (hz.continuousOn.congr fun t ht ↦ hderiv t ht),
      fun t ht ↦ by
        rw [intervalIntegral.integral_congr fun τ hτ ↦
            hderiv τ ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans ht.2⟩,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
            (hz.intervalIntegrable (μ := volume) 0 t), add_sub_cancel]⟩⟩

private lemma sup'_fin3 (g : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (max (g 1) (g 2)) :=
  le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by fin_cases p <;> simp [le_max_of_le_right])
    (max_le (Finset.le_sup' g (Finset.mem_univ 0))
      (max_le (Finset.le_sup' g (Finset.mem_univ 1)) (Finset.le_sup' g (Finset.mem_univ 2))))

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma toDual_symm_proj {n : ℕ} (p : Fin n) :
    (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (EuclideanSpace.proj (𝕜 := ℝ) p) =
      phaseBasis p := by
  apply (InnerProductSpace.toDual ℝ (PhaseVec n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext v; simp

private lemma intervalIntegral_sq_norm_zero {n : ℕ} {T : ℝ} {f : ℝ → PhaseVec n}
    (hf : ∀ t, f t = 0) : (2⁻¹ : ℝ) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 = 0 := by simp [hf]

private lemma total_zero_helper {n m : ℕ} (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (hs0 : s 0 = 0) :
    chiFunctional 1 x₀ J xT 0 + (omegaFunctional 1 s 0 + upsilonFunctional 1 x₀ 0 0) =
      2⁻¹ * ∑ j ∈ J, (x₀ j - xT j) ^ 2 + 2⁻¹ * ‖x₀‖ ^ 2 := by
  rw [chiFunctional_def, omegaFunctional_def, upsilonFunctional_def]; simp [hs0]

private lemma totalGeneral_congr_z {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x : ℝ → PhaseVec n) {z₁ z₂ : ℝ → PhaseVec n} (hz : ∀ t ∈ Icc 0 T, z₁ t = z₂ t) :
    totalGeneral T A k aBar f x₀ J xT s x z₁ = totalGeneral T A k aBar f x₀ J xT s x z₂ := by
  have h0T : ∀ τ ∈ uIcc 0 T, z₁ τ = z₂ τ := fun τ hτ ↦ hz τ (uIcc_of_le hT ▸ hτ)
  have hphi : phiGeneral T A k aBar f x z₁ = phiGeneral T A k aBar f x z₂ := by
    simp only [phiGeneral_def]; congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ by rw [h0T t ht]
  have hchi : chiFunctional T x₀ J xT z₁ = chiFunctional T x₀ J xT z₂ := by
    simp only [chiFunctional_def]; refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [intervalIntegral.integral_congr fun τ hτ ↦ by rw [h0T τ hτ]]
  have hups : upsilonFunctional T x₀ x z₁ = upsilonFunctional T x₀ x z₂ := by
    simp only [upsilonFunctional_def]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' := uIcc_of_le hT ▸ ht
    rw [intervalIntegral.integral_congr fun τ hτ ↦
      hz τ ⟨(uIcc_of_le ht'.1 ▸ hτ).1, (uIcc_of_le ht'.1 ▸ hτ).2.trans ht'.2⟩]
  rw [totalGeneral_def, totalGeneral_def, hphi, hchi, hups]

private lemma totalSpecial_congr_z {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x : ℝ → PhaseVec n) {z₁ z₂ : ℝ → PhaseVec n} (hz : ∀ t ∈ Icc 0 T, z₁ t = z₂ t) :
    totalSpecial T A aBar x₀ J xT s x z₁ = totalSpecial T A aBar x₀ J xT s x z₂ := by
  rw [← totalGeneral_specialBranchFun, ← totalGeneral_specialBranchFun]
  exact totalGeneral_congr_z hT A _ _ _ x₀ J xT s x hz

private lemma l2ToWeakDual_toLp_eq_zero_of_eq_on_Icc {n : ℕ} {T : ℝ}
    {f : ℝ → PhasePair n} (hmem : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hf : ∀ t ∈ Icc 0 T, f t = 0) : l2ToWeakDual (hmem.toLp f) = 0 := by
  suffices hmem.toLp f = 0 by rw [this, map_zero]
  ext1; filter_upwards [hmem.coeFn_toLp,
    Lp.coeFn_zero (PhasePair n) 2 (volume.restrict (Icc 0 T)),
    ae_restrict_mem measurableSet_Icc] with t htf htz ht
  rw [htf, hf t ht, htz, Pi.zero_apply]

private lemma phiGeneralSelectorSet_eq_zero_of_h_zero {n r : ℕ} {T : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    {x z : ℝ → PhaseVec n}
    (hh : ∀ t ∈ Icc 0 T, ∀ i : Fin n, hGeneralCoord A k aBar f i (x t) (z t) = 0) :
    phiGeneralSelectorSet T A k aBar f x z = {0} := by
  have hvec0 : ∀ t ∈ Icc 0 T, halfHGeneralVecSuperdiff A k aBar f (x t) (z t) = {0} :=
    fun t ht ↦ by
      have hc : ∀ i, halfHGeneralCoordSuperdiff A k aBar f i (x t) (z t) = {0} := fun i ↦ by
        rw [halfHGeneralCoordSuperdiff_def, hh t ht i]; simp
      rw [halfHGeneralVecSuperdiff_def, Finset.sum_congr rfl fun i _ ↦ hc i]; simp
  rw [phiGeneralSelectorSet_def]; ext φ; simp only [mem_image, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, ?_, map_zero l2ToWeakDual⟩⟩
  · rintro ⟨w, hw, rfl⟩; rw [phiGeneralSelectorSetL2_def, mem_ofPred_eq] at hw
    suffices w = 0 by rw [this, map_zero]
    ext1; filter_upwards [hw, Lp.coeFn_zero (PhasePair n) 2 (volume.restrict (Icc 0 T)),
      ae_restrict_mem measurableSet_Icc] with t hwt htz ht
    rw [hvec0 t ht, mem_singleton_iff] at hwt; rw [hwt, htz, Pi.zero_apply]
  · rw [phiGeneralSelectorSetL2_def, mem_ofPred_eq]
    filter_upwards [Lp.coeFn_zero (PhasePair n) 2 (volume.restrict (Icc 0 T)),
      ae_restrict_mem measurableSet_Icc] with t htz ht
    rw [htz, Pi.zero_apply, hvec0 t ht]; exact mem_singleton 0

private lemma hasFunctionalSuperdiffAt_totalGeneral_of_sol {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hd : ∀ t : ℝ, HasDerivAt x (z t) t) (hz : Continuous z)
    (hsol : IsGeneralBVPSolution T A k aBar f x₀ J xT s x) :
    HasFunctionalSuperdiffAt (T := T) (totalGeneral T A k aBar f x₀ J xT s) x z {0} := by
  obtain ⟨hderiv, hx⟩ := isPiecewiseC1Traj_of_hasDerivAt hT hd hz
  obtain ⟨_, hx0, hxT, hs0, hincl⟩ :=
    (isGeneralBVPSolution_def T A k aBar f x₀ J xT s x).mp hsol
  have hsup := hasFunctionalSuperdiffAt_totalGeneral hT A k ha hf x₀ J xT hs
    ((isPiecewiseC1Traj_def T x).mp hx).1
    (isPiecewiseContinuousOn_of_continuousOn hz.continuousOn)
  have hphi_set : phiGeneralSelectorSet T A k aBar f x z = {0} :=
    phiGeneralSelectorSet_eq_zero_of_h_zero A k aBar f fun t ht i ↦ by
      have hmem := hincl t ht; rw [rhsGeneralSet_def, mem_ofPred_eq] at hmem
      exact (mem_rhsGeneralCoordSet_iff_hGeneralCoord_eq_zero A k aBar f i
        (fun j ↦ ha i j) (x t) (z t)).2.mp (by rw [← hderiv t ht]; exact hmem i)
  have hr (τ : ℝ) : x τ - x₀ - ∫ σ in (0 : ℝ)..τ, z σ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hd σ)
      (hz.intervalIntegrable (μ := volume) 0 τ), hx0]; abel
  rw [hphi_set,
    l2ToWeakDual_toLp_eq_zero_of_eq_on_Icc _ (fun _ _ ↦ by
      rw [chiGradCurve_apply, Finset.sum_eq_zero fun j hj ↦ ?_, mkPhasePair_zero]
      have hint := hz.intervalIntegrable (μ := volume) 0 T
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) hint
      change (x₀ j + (∫ τ in (0 : ℝ)..T, (EuclideanSpace.proj (𝕜 := ℝ) j) (z τ)) - xT j) • _ = 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm hint, hftc, map_sub]
      simp [hx0, hxT j hj]),
    l2ToWeakDual_toLp_eq_zero_of_eq_on_Icc _ (fun t ht ↦ by
      rw [omegaGradCurve_apply, Finset.sum_eq_zero fun i _ ↦ by
        rw [show s (x t) i = 0 from by rw [hs0 t ht]; rfl, zero_smul], mkPhasePair_zero]),
    l2ToWeakDual_toLp_eq_zero_of_eq_on_Icc _ (fun t _ ↦ by
      rw [upsilonGradCurve_apply, hr t, intervalIntegral.integral_congr (fun τ _ ↦ hr τ),
        intervalIntegral.integral_zero, neg_zero, mkPhasePair_zero])] at hsup
  simpa using hsup

/-! ### Example 1 (`template.tex:1014–1037`) -/

/-- State matrix $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ for Example 1
(`template.tex:1015`). -/
def A_ex1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
@[simp] theorem A_ex1_apply (i j : Fin 2) : A_ex1 i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Gain upper bound $\overline a = (2, 2)'$ for Example 1 (`template.tex:1015`). -/
def aBar_ex1 : Fin 2 → ℝ := ![2, 2]
@[simp] theorem aBar_ex1_apply (i : Fin 2) : aBar_ex1 i = 2 := by fin_cases i <;> rfl

/-- Initial state $x_0 = (0, 1)'$ for Example 1 (`template.tex:1017`). -/
noncomputable def x0_ex1 : PhaseVec 2 := WithLp.toLp 2 ![0, 1]
@[simp] theorem x0_ex1_apply (i : Fin 2) : x0_ex1 i = ![0, 1] i := by rfl

/-- Constrained terminal coordinate index set $J = \{1, 2\}$ for Example 1
(`template.tex:1017`). -/
def J_ex1 : Finset (Fin 2) := {0, 1}
@[simp] theorem J_ex1_eq_univ : J_ex1 = Finset.univ := by decide

/-- Desired terminal state $x_T = (0, 2)'$ for Example 1 (`template.tex:1017`). -/
def xT_ex1 : Fin 2 → ℝ := ![0, 2]
@[simp] theorem xT_ex1_apply (i : Fin 2) : xT_ex1 i = ![0, 2] i := by rfl

/-- Phase constraint surface map $s(x) = x_1$ for Example 1 (`template.tex:1018`). -/
noncomputable def s_ex1 (y : PhaseVec 2) : PhaseVec 1 := WithLp.toLp 2 ![y 0]
theorem s_ex1_def : s_ex1 = fun y : PhaseVec 2 ↦ WithLp.toLp 2 ![y 0] := by rfl
@[simp] theorem s_ex1_apply (y : PhaseVec 2) (i : Fin 1) : s_ex1 y i = y 0 := by fin_cases i; rfl

/-- Exact trajectory $x^*(t) = (0, 1 + t)'$ on $[0, 1]$ for Example 1. -/
noncomputable def xSol_ex1 (t : ℝ) : PhaseVec 2 := WithLp.toLp 2 ![0, 1 + t]
theorem xSol_ex1_def : xSol_ex1 = fun t : ℝ ↦ WithLp.toLp 2 ![0, 1 + t] := by rfl
@[simp] theorem xSol_ex1_apply (t : ℝ) (i : Fin 2) : xSol_ex1 t i = ![0, 1 + t] i := by rfl

/-- Exact derivative trajectory $z^*(t) = (0, 1)'$ on $[0, 1]$ for Example 1. -/
noncomputable def zSol_ex1 (_ : ℝ) : PhaseVec 2 := WithLp.toLp 2 ![0, 1]
theorem zSol_ex1_def : zSol_ex1 = fun _ : ℝ ↦ WithLp.toLp 2 ![0, 1] := by rfl
@[simp] theorem zSol_ex1_apply (t : ℝ) (i : Fin 2) : zSol_ex1 t i = ![0, 1] i := by rfl

/-- Exact correspondence between `rhsSpecialSet A_ex1 aBar_ex1` and the differential inclusion
$\dot x_1 \in x_2 + [-2, 2](|x_1| + |x_2|)$, $\dot x_2 \in x_1 + [-2, 2](|x_1| + |x_2|)$
(`template.tex:1015`). -/
theorem mem_rhsSpecialSet_ex1_iff (x v : PhaseVec 2) :
    v ∈ rhsSpecialSet A_ex1 aBar_ex1 x ↔
      (∃ u₁ ∈ Icc (-2 : ℝ) 2, v 0 = x 1 + u₁ * (|x 0| + |x 1|)) ∧
        (∃ u₂ ∈ Icc (-2 : ℝ) 2, v 1 = x 0 + u₂ * (|x 0| + |x 1|)) := by
  rw [rhsSpecialSet_def, mem_ofPred_eq, Fin.forall_fin_two]
  simp [rhsSpecialCoordSet_def, matrixRowDot_def, phaseL1Norm_def, Fin.sum_univ_two]

/-- Initial functional value $I(0, 0) = 1$ at the zero approximation $(x_{(1)}, z_{(1)}) = 0$
in Example 1 (`template.tex:1020`). -/
theorem totalSpecial_ex1_zero :
    totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 0 0 = 1 := by
  have hphi : phiSpecial 1 A_ex1 aBar_ex1 0 0 = 0 := by
    rw [phiSpecial_def]
    exact intervalIntegral_sq_norm_zero fun _ ↦ by
      ext i; simp [hSpecialCoord_def, ellSpecial_def]
  rw [totalSpecial_def, add_assoc, add_assoc,
    total_zero_helper x0_ex1 J_ex1 xT_ex1 s_ex1 (by ext i; fin_cases i; simp),
    hphi, J_ex1_eq_univ, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp; norm_num

private lemma hasDerivAt_xSol_ex1 (t : ℝ) : HasDerivAt xSol_ex1 (zSol_ex1 t) t :=
  hasDerivAt_withLp (g := fun τ : ℝ ↦ ![0, 1 + τ]) (g' := ![0, 1]) (t := t) fun i ↦ by
    fin_cases i <;> [simpa using hasDerivAt_const t (0 : ℝ);
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)]

private lemma continuous_zSol_ex1 : Continuous zSol_ex1 :=
  continuous_withLp (g := fun _ : ℝ ↦ ![0, 1]) fun i ↦ by fin_cases i <;> exact continuous_const

/-- One-sided derivative $\dot x^*(t) = z^*(t) = (0, 1)'$ of the Example 1 solution on
$[0, 1]$. -/
theorem oneSidedDeriv_xSol_ex1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    oneSidedDeriv 1 xSol_ex1 t = zSol_ex1 t :=
  (isPiecewiseC1Traj_of_hasDerivAt zero_le_one hasDerivAt_xSol_ex1 continuous_zSol_ex1).1 t ht

/-- The exact Example 1 trajectory $x^*$ belongs to $C^1_{\mathrm{pw}}[0, 1]$. -/
theorem isPiecewiseC1Traj_xSol_ex1 : IsPiecewiseC1Traj 1 xSol_ex1 :=
  (isPiecewiseC1Traj_of_hasDerivAt zero_le_one hasDerivAt_xSol_ex1 continuous_zSol_ex1).2

/-- Exact boundary-value solution verification for Example 1 (`template.tex:1014–1020`). -/
theorem isSpecialBVPSolution_xSol_ex1 :
    IsSpecialBVPSolution 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 xSol_ex1 := by
  rw [isSpecialBVPSolution_def]
  refine ⟨isPiecewiseC1Traj_xSol_ex1, by ext i; fin_cases i <;> simp,
    fun j _ ↦ by fin_cases j <;> simp; norm_num, fun t _ ↦ by ext i; fin_cases i; simp, ?_⟩
  intro t ht
  rw [oneSidedDeriv_xSol_ex1 ht, mem_rhsSpecialSet_ex1_iff]
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  rw [show |xSol_ex1 t 0| + |xSol_ex1 t 1| = 1 + t from by simp [abs_of_pos ht1]]
  exact ⟨⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩,
    ⟨(1 + t)⁻¹, ⟨by linarith [inv_nonneg.mpr ht1.le],
      (inv_le_one_of_one_le₀ (by linarith [ht.1])).trans (by norm_num)⟩, by simp [ht1.ne']⟩⟩

private lemma contDiff_s_ex1 (i : Fin 1) : ContDiff ℝ 1 (fun y : PhaseVec 2 ↦ s_ex1 y i) := by
  fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

/-- Zero total penalty $I(x^*, z^*) = 0$ at the exact Example 1 solution. -/
theorem totalSpecial_xSol_ex1_eq_zero :
    totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 xSol_ex1 zSol_ex1 = 0 := by
  have hs : Continuous s_ex1 :=
    continuous_withLp (g := fun y : PhaseVec 2 ↦ ![y 0]) fun i ↦ (contDiff_s_ex1 i).continuous
  rw [← totalSpecial_congr_z zero_le_one A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 xSol_ex1
    (fun _ ht ↦ oneSidedDeriv_xSol_ex1 ht)]
  exact (totalSpecial_eq_zero_iff_isSpecialBVPSolution A_ex1 aBar_ex1 zero_lt_one
    (fun _ ↦ by norm_num) x0_ex1 J_ex1 xT_ex1 hs isPiecewiseC1Traj_xSol_ex1).mpr
    isSpecialBVPSolution_xSol_ex1

/-- Global optimality $I(x^*, z^*) \le I(x, z)$ for all trajectory pairs $(x, z)$ in Example 1. -/
theorem isMin_totalSpecial_xSol_ex1 (x z : ℝ → PhaseVec 2) :
    totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 xSol_ex1 zSol_ex1 ≤
      totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 x z :=
  totalSpecial_xSol_ex1_eq_zero.trans_le
    (totalSpecial_nonneg zero_le_one A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 x z)

/-- Theorem 5.1 / 5.2 functional superdifferentiability $\overline\partial I(x^*, z^*) = \{0\}$ at
the exact Example 1 solution (`template.tex:410–445`). -/
theorem hasFunctionalSuperdiffAt_totalSpecial_xSol_ex1 :
    HasFunctionalSuperdiffAt (T := 1)
      (totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1) xSol_ex1 zSol_ex1 {0} := by
  have ha : ∀ i : Fin 2, 0 ≤ aBar_ex1 i := fun _ ↦ by norm_num
  have hsol : IsGeneralBVPSolution 1 A_ex1 (fun _ : Fin 2 ↦ 2) (fun i _ ↦ aBar_ex1 i)
      (fun _ ↦ specialBranchFun 2) x0_ex1 J_ex1 xT_ex1 s_ex1 xSol_ex1 := by
    have hs := isSpecialBVPSolution_xSol_ex1
    rw [isSpecialBVPSolution_def] at hs; rw [isGeneralBVPSolution_def]
    simpa only [rhsGeneralSet_specialBranchFun A_ex1 aBar_ex1 ha] using hs
  have hf_cd : ∀ (_ : Fin 2) (j p : Fin 2), ContDiff ℝ 1 (specialBranchFun 2 j p) := by
    intro _ j p; rw [specialBranchFun_def]
    fin_cases p <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff;
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.neg]
  rw [show totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 =
      totalGeneral 1 A_ex1 (fun _ : Fin 2 ↦ 2) (fun i _ ↦ aBar_ex1 i)
        (fun _ ↦ specialBranchFun 2) x0_ex1 J_ex1 xT_ex1 s_ex1 from
    funext₂ fun x z ↦
      (totalGeneral_specialBranchFun 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 x z).symm]
  exact hasFunctionalSuperdiffAt_totalGeneral_of_sol zero_le_one A_ex1 (fun _ : Fin 2 ↦ 2)
    (fun i _ ↦ ha i) hf_cd x0_ex1 J_ex1 xT_ex1 contDiff_s_ex1
    hasDerivAt_xSol_ex1 continuous_zSol_ex1 hsol

/-- Joint non-vacuity of the Theorem 5.1 / 5.2 hypotheses on Example 1 (`template.tex:260, 415`),
including piecewise constant coordinate signs ($x^*_1(t) = 0$ and $x^*_2(t) > 0$ on $[0, 1]$). -/
theorem ex1_nonvacuity_hypotheses :
    (∀ i : Fin 2, 0 ≤ aBar_ex1 i) ∧ (∀ i : Fin 1, ContDiff ℝ 1 (fun y : PhaseVec 2 ↦ s_ex1 y i)) ∧
      IsPiecewiseC1Traj 1 xSol_ex1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, xSol_ex1 t 0 = 0 ∧ 0 < xSol_ex1 t 1) ∧
      totalSpecial 1 A_ex1 aBar_ex1 x0_ex1 J_ex1 xT_ex1 s_ex1 xSol_ex1 zSol_ex1 = 0 :=
  ⟨fun _ ↦ by norm_num, contDiff_s_ex1, isPiecewiseC1Traj_xSol_ex1,
    fun _ ht ↦ ⟨rfl, by simp; linarith [ht.1]⟩, totalSpecial_xSol_ex1_eq_zero⟩

/-! ### Example 2 (`template.tex:1039–1060`) -/

/-- State matrix $A = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 1 & 1 & 0 \end{pmatrix}$ for
Example 2 (`template.tex:1040`). -/
def A_ex2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 1, 1, 0]
@[simp] theorem A_ex2_apply (i j) : A_ex2 i j = !![0, 0, 0; 0, 0, 0; 1, 1, 0] i j := by rfl

/-- Branch multiplicity $k(0) = 3$ ($r = 1$) for Example 2 (`template.tex:1040`). -/
abbrev k_ex2 : Fin 1 → ℕ := fun _ ↦ 3

/-- Gain weights $\overline a_{11} = 1$, $\overline a_{21} = 1$, $\overline a_{31} = 0$ for
Example 2 (`template.tex:1040`). -/
def aBar_ex2 : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i = 2 then 0 else 1
theorem aBar_ex2_def : aBar_ex2 = fun (i : Fin 3) (_ : Fin 1) ↦ if i = 2 then 0 else 1 := by rfl
@[simp] theorem aBar_ex2_apply (i j) : aBar_ex2 i j = if i = 2 then 0 else 1 := by rfl

/-- Support-generating branch functions $f_{i, 1, p}(x)$ for Example 2 (`template.tex:1040`). -/
noncomputable def f_ex2 (i : Fin 3) (_ : Fin 1) (p : Fin 3) (x : PhaseVec 3) : ℝ :=
  if i = 0 then x p else if i = 1 then (if p = 0 then -2 * x 0 else x 2) else 0
theorem f_ex2_def : f_ex2 = fun (i : Fin 3) (_ : Fin 1) (p : Fin 3) (x : PhaseVec 3) ↦
    if i = 0 then x p else if i = 1 then (if p = 0 then -2 * x 0 else x 2) else 0 := by rfl
@[simp] theorem f_ex2_apply_zero (j p x) : f_ex2 0 j p x = x p := by rfl
@[simp] theorem f_ex2_apply_one (j : Fin 1) (p : Fin 3) (x : PhaseVec 3) :
    f_ex2 1 j p x = if p = 0 then -2 * x 0 else x 2 := by rfl
@[simp] theorem f_ex2_apply_two (j p x) : f_ex2 2 j p x = 0 := by rfl

/-- Initial state $x_0 = (-1, -1, 5/2)'$ for Example 2 (`template.tex:1042`). -/
noncomputable def x0_ex2 : PhaseVec 3 := WithLp.toLp 2 ![-1, -1, 5 / 2]
@[simp] theorem x0_ex2_apply (i : Fin 3) : x0_ex2 i = ![-1, -1, 5 / 2] i := by rfl

/-- Constrained terminal coordinate index set $J = \{1, 2, 3\}$ for Example 2
(`template.tex:1042`). -/
def J_ex2 : Finset (Fin 3) := {0, 1, 2}
@[simp] theorem J_ex2_eq_univ : J_ex2 = Finset.univ := by decide

/-- Desired terminal state $x_T = (1, 1, 5/2)'$ for Example 2 (`template.tex:1042`). -/
noncomputable def xT_ex2 : Fin 3 → ℝ := ![1, 1, 5 / 2]
@[simp] theorem xT_ex2_apply (i : Fin 3) : xT_ex2 i = ![1, 1, 5 / 2] i := by rfl

/-- Phase constraint surface map $s(x) = x_1 - x_2$ for Example 2 (`template.tex:1043`). -/
noncomputable def s_ex2 (y : PhaseVec 3) : PhaseVec 1 := WithLp.toLp 2 ![y 0 - y 1]
theorem s_ex2_def : s_ex2 = fun y : PhaseVec 3 ↦ WithLp.toLp 2 ![y 0 - y 1] := by rfl
@[simp] theorem s_ex2_apply (y i) : s_ex2 y i = y 0 - y 1 := by fin_cases i; rfl

/-- Exact trajectory $x^*(t) = (2t - 1, 2t - 1, 2t^2 - 2t + 5/2)'$ on $[0, 1]$ for Example 2. -/
noncomputable def xSol_ex2 (t : ℝ) : PhaseVec 3 :=
  WithLp.toLp 2 ![2 * t - 1, 2 * t - 1, 2 * t ^ 2 - 2 * t + 5 / 2]
theorem xSol_ex2_def : xSol_ex2 =
    fun t : ℝ ↦ WithLp.toLp 2 ![2 * t - 1, 2 * t - 1, 2 * t ^ 2 - 2 * t + 5 / 2] := by rfl
@[simp] theorem xSol_ex2_apply (t : ℝ) (i : Fin 3) :
    xSol_ex2 t i = ![2 * t - 1, 2 * t - 1, 2 * t ^ 2 - 2 * t + 5 / 2] i := by rfl

/-- Exact derivative trajectory $z^*(t) = (2, 2, 4t - 2)'$ on $[0, 1]$ for Example 2. -/
noncomputable def zSol_ex2 (t : ℝ) : PhaseVec 3 := WithLp.toLp 2 ![2, 2, 4 * t - 2]
theorem zSol_ex2_def : zSol_ex2 = fun t : ℝ ↦ WithLp.toLp 2 ![2, 2, 4 * t - 2] := by rfl
@[simp] theorem zSol_ex2_apply (t : ℝ) (i : Fin 3) : zSol_ex2 t i = ![2, 2, 4 * t - 2] i := by rfl

private lemma generalSupportCoord_ex2_one (i : Fin 3) (x : PhaseVec 3) :
    generalSupportCoord A_ex2 k_ex2 aBar_ex2 f_ex2 i x 1 =
      matrixRowDot A_ex2 i x + (if i = 2 then 0 else 1) *
        max (f_ex2 i 0 0 x) (max (f_ex2 i 0 1 x) (f_ex2 i 0 2 x)) := by
  rw [generalSupportCoord_def, Fin.sum_univ_one, sup'_fin3]; simp

private lemma generalSupportCoord_ex2_neg_one (i : Fin 3) (x : PhaseVec 3) :
    generalSupportCoord A_ex2 k_ex2 aBar_ex2 f_ex2 i x (-1) =
      -matrixRowDot A_ex2 i x + (if i = 2 then 0 else 1) *
        max (-f_ex2 i 0 0 x) (max (-f_ex2 i 0 1 x) (-f_ex2 i 0 2 x)) := by
  rw [generalSupportCoord_def, Fin.sum_univ_one, sup'_fin3]; simp

/-- First coordinate set $F_1(x) = \mathrm{co}\{x_1, x_2, x_3\}$ in Example 2
(`template.tex:1040`). -/
theorem rhsGeneralCoordSet_ex2_zero (x : PhaseVec 3) :
    rhsGeneralCoordSet A_ex2 k_ex2 aBar_ex2 f_ex2 0 x =
      convexHull ℝ ({x 0, x 1, x 2} : Set ℝ) := by
  rw [rhsGeneralCoordSet_eq_Icc, (supportFun_convexHull_three_coords x 0).1,
    generalSupportCoord_ex2_one, generalSupportCoord_ex2_neg_one]
  simp [matrixRowDot_def, Fin.sum_univ_three, ← min_neg_neg]

/-- Second coordinate set $F_2(x) = \mathrm{co}\{-2 x_1, x_3\}$ in Example 2
(`template.tex:1040`). -/
theorem rhsGeneralCoordSet_ex2_one (x : PhaseVec 3) :
    rhsGeneralCoordSet A_ex2 k_ex2 aBar_ex2 f_ex2 1 x =
      convexHull ℝ ({-2 * x 0, x 2} : Set ℝ) := by
  rw [rhsGeneralCoordSet_eq_Icc, convexHull_pair,
    show generalSupportCoord A_ex2 k_ex2 aBar_ex2 f_ex2 1 x 1 = max (-2 * x 0) (x 2) from by
      rw [generalSupportCoord_ex2_one]; simp [matrixRowDot_def, Fin.sum_univ_three],
    show generalSupportCoord A_ex2 k_ex2 aBar_ex2 f_ex2 1 x (-1) = max (2 * x 0) (-x 2) from by
      rw [generalSupportCoord_ex2_neg_one]; simp [matrixRowDot_def, Fin.sum_univ_three]]
  rcases le_total (-2 * x 0) (x 2) with hle | hle
  · rw [segment_eq_Icc hle, max_eq_right hle, max_eq_left (by linarith)]; ring_nf
  · rw [segment_symm, segment_eq_Icc hle, max_eq_left hle, max_eq_right (by linarith)]; ring_nf

/-- Third coordinate set $F_3(x) = \{x_1 + x_2\}$ in Example 2 (`template.tex:1040`). -/
theorem rhsGeneralCoordSet_ex2_two (x : PhaseVec 3) :
    rhsGeneralCoordSet A_ex2 k_ex2 aBar_ex2 f_ex2 2 x = {x 0 + x 1} := by
  rw [rhsGeneralCoordSet_eq_Icc, generalSupportCoord_ex2_one, generalSupportCoord_ex2_neg_one]
  simp [matrixRowDot_def, Fin.sum_univ_three]

/-- Exact equivalence between `rhsGeneralSet A_ex2 k_ex2 aBar_ex2 f_ex2` and the differential
inclusion $\dot x_1 \in \mathrm{co}\{x_1, x_2, x_3\}$, $\dot x_2 \in \mathrm{co}\{-2 x_1, x_3\}$,
$\dot x_3 = x_1 + x_2$ (`template.tex:1040`). -/
theorem mem_rhsGeneralSet_ex2_iff (x v : PhaseVec 3) :
    v ∈ rhsGeneralSet A_ex2 k_ex2 aBar_ex2 f_ex2 x ↔
      v 0 ∈ convexHull ℝ ({x 0, x 1, x 2} : Set ℝ) ∧
        v 1 ∈ convexHull ℝ ({-2 * x 0, x 2} : Set ℝ) ∧ v 2 = x 0 + x 1 := by
  rw [rhsGeneralSet_def, mem_ofPred_eq, forall_fin_three,
    rhsGeneralCoordSet_ex2_zero, rhsGeneralCoordSet_ex2_one, rhsGeneralCoordSet_ex2_two,
    mem_singleton_iff]

/-- Initial functional value $I(0, 0) = 65/8 = 8.125$ at the zero approximation
$(x_{(1)}, z_{(1)}) = 0$ in Example 2 (`template.tex:1045`). -/
theorem totalGeneral_ex2_zero :
    totalGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2 0 0 = 65 / 8 := by
  have hphi : phiGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2 0 0 = 0 := by
    rw [phiGeneral_def]; refine intervalIntegral_sq_norm_zero fun _ ↦ ?_
    ext i; rw [hGeneralVec_apply, hGeneralCoord_def, ellGeneral_def, ellGeneral_def,
      generalSupportCoord_ex2_one, generalSupportCoord_ex2_neg_one]
    fin_cases i <;> simp [matrixRowDot_def]
  rw [totalGeneral_def, add_assoc, add_assoc,
    total_zero_helper x0_ex2 J_ex2 xT_ex2 s_ex2 (by ext i; fin_cases i; simp),
    hphi, J_ex2_eq_univ, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp; norm_num

private lemma hasDerivAt_xSol_ex2 (t : ℝ) : HasDerivAt xSol_ex2 (zSol_ex2 t) t := by
  have h01 : HasDerivAt (fun τ : ℝ ↦ 2 * τ - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ ^ 2 - 2 * τ + 5 / 2) (4 * t - 2) t := by
    convert (((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (2 : ℝ))).add_const (5 / 2 : ℝ) using 1
    · ext τ; simp
    · ring
  exact hasDerivAt_withLp (g := fun τ : ℝ ↦ ![2 * τ - 1, 2 * τ - 1, 2 * τ ^ 2 - 2 * τ + 5 / 2])
    (g' := ![2, 2, 4 * t - 2]) (t := t) fun i ↦ by fin_cases i <;> assumption

private lemma continuous_zSol_ex2 : Continuous zSol_ex2 :=
  continuous_withLp (g := fun t : ℝ ↦ ![2, 2, 4 * t - 2]) fun i ↦ by
    fin_cases i <;> [exact continuous_const; exact continuous_const;
      exact (continuous_const.mul continuous_id).sub continuous_const]

/-- One-sided derivative $\dot x^*(t) = z^*(t) = (2, 2, 4t - 2)'$ of the Example 2 solution on
$[0, 1]$. -/
theorem oneSidedDeriv_xSol_ex2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    oneSidedDeriv 1 xSol_ex2 t = zSol_ex2 t :=
  (isPiecewiseC1Traj_of_hasDerivAt zero_le_one hasDerivAt_xSol_ex2 continuous_zSol_ex2).1 t ht

/-- The exact Example 2 trajectory $x^*$ belongs to $C^1_{\mathrm{pw}}[0, 1]$. -/
theorem isPiecewiseC1Traj_xSol_ex2 : IsPiecewiseC1Traj 1 xSol_ex2 :=
  (isPiecewiseC1Traj_of_hasDerivAt zero_le_one hasDerivAt_xSol_ex2 continuous_zSol_ex2).2

/-- Exact boundary-value solution verification for Example 2 (`template.tex:1039–1045`). -/
theorem isGeneralBVPSolution_xSol_ex2 :
    IsGeneralBVPSolution 1 A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2 xSol_ex2 := by
  rw [isGeneralBVPSolution_def]
  refine ⟨isPiecewiseC1Traj_xSol_ex2, by ext i; fin_cases i <;> simp,
    fun j _ ↦ by fin_cases j <;> simp <;> norm_num, fun t _ ↦ by ext i; fin_cases i; simp, ?_⟩
  intro t ht
  rw [oneSidedDeriv_xSol_ex2 ht, mem_rhsGeneralSet_ex2_iff,
    (supportFun_convexHull_three_coords (xSol_ex2 t) 0).1]
  have hx2 : 2 ≤ 2 * t ^ 2 - 2 * t + 5 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨⟨(min_le_left _ _).trans (by simp; linarith [ht.2]),
    hx2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩, ?_,
    by change 4 * t - 2 = (2 * t - 1) + (2 * t - 1); ring⟩
  change (2 : ℝ) ∈ convexHull ℝ ({-2 * (2 * t - 1), 2 * t ^ 2 - 2 * t + 5 / 2} : Set ℝ)
  rw [convexHull_pair, segment_eq_Icc (by linarith [ht.1, hx2])]
  exact ⟨by linarith [ht.1], hx2⟩

private lemma contDiff_f_ex2 (i j p) : ContDiff ℝ 1 (f_ex2 i j p) := by
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff
  · by_cases hp : p = 0
    · subst hp; exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact (show f_ex2 1 j p = (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : PhaseVec 3 →L[ℝ] ℝ)
        from by ext x; simp [f_ex2, hp]) ▸ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · exact contDiff_const

private lemma contDiff_s_ex2 (i : Fin 1) : ContDiff ℝ 1 (fun y : PhaseVec 3 ↦ s_ex2 y i) := by
  fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

/-- Zero total penalty $I(x^*, z^*) = 0$ at the exact Example 2 solution. -/
theorem totalGeneral_xSol_ex2_eq_zero :
    totalGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2
      x0_ex2 J_ex2 xT_ex2 s_ex2 xSol_ex2 zSol_ex2 = 0 := by
  have hs : Continuous s_ex2 :=
    continuous_withLp (g := fun y : PhaseVec 3 ↦ ![y 0 - y 1]) fun i ↦
      (contDiff_s_ex2 i).continuous
  rw [← totalGeneral_congr_z zero_le_one A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2
    xSol_ex2 (fun _ ht ↦ oneSidedDeriv_xSol_ex2 ht)]
  exact (totalGeneral_eq_zero_iff_isGeneralBVPSolution A_ex2 k_ex2 aBar_ex2 f_ex2 zero_lt_one
    (fun i j p ↦ (contDiff_f_ex2 i j p).continuous) x0_ex2 J_ex2 xT_ex2 hs
    isPiecewiseC1Traj_xSol_ex2).mpr isGeneralBVPSolution_xSol_ex2

/-- Global optimality $I(x^*, z^*) \le I(x, z)$ for all trajectory pairs $(x, z)$ in Example 2. -/
theorem isMin_totalGeneral_xSol_ex2 (x z : ℝ → PhaseVec 3) :
    totalGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2 xSol_ex2 zSol_ex2 ≤
      totalGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2 x z :=
  totalGeneral_xSol_ex2_eq_zero.trans_le
    (totalGeneral_nonneg zero_le_one A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2 x z)

/-- Theorem 6.1 functional superdifferentiability $\overline\partial I(x^*, z^*) = \{0\}$ at
the exact Example 2 solution (`template.tex:660–685`). -/
theorem hasFunctionalSuperdiffAt_totalGeneral_xSol_ex2 :
    HasFunctionalSuperdiffAt (T := 1) (totalGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2
      x0_ex2 J_ex2 xT_ex2 s_ex2) xSol_ex2 zSol_ex2 {0} :=
  hasFunctionalSuperdiffAt_totalGeneral_of_sol zero_le_one A_ex2 k_ex2
    (fun i _ ↦ by simp only [aBar_ex2_apply]; split_ifs <;> norm_num) contDiff_f_ex2
    x0_ex2 J_ex2 xT_ex2 contDiff_s_ex2 hasDerivAt_xSol_ex2 continuous_zSol_ex2
    isGeneralBVPSolution_xSol_ex2

/-- Joint non-vacuity of the Theorem 6.1 / 6.2 hypotheses on Example 2. -/
theorem ex2_nonvacuity_hypotheses :
    (∀ i j, 0 ≤ aBar_ex2 i j) ∧ (∀ i j p, ContDiff ℝ 1 (f_ex2 i j p)) ∧
      (∀ i : Fin 1, ContDiff ℝ 1 (fun y : PhaseVec 3 ↦ s_ex2 y i)) ∧
      IsPiecewiseC1Traj 1 xSol_ex2 ∧
      totalGeneral 1 A_ex2 k_ex2 aBar_ex2 f_ex2 x0_ex2 J_ex2 xT_ex2 s_ex2 xSol_ex2 zSol_ex2 = 0 :=
  ⟨fun i _ ↦ by simp only [aBar_ex2_apply]; split_ifs <;> norm_num,
    contDiff_f_ex2, contDiff_s_ex2, isPiecewiseC1Traj_xSol_ex2, totalGeneral_xSol_ex2_eq_zero⟩

/-! ### Multi-branch non-singleton superdifferential witness (`template.tex:1047`) -/

/-- State witness $y = (2, 2, 1)'$ on $s(y) = y_1 - y_2 = 0$ with $y_1 = y_2 > y_3$
(`template.tex:1047`). -/
noncomputable def yMulti_ex2 : PhaseVec 3 := WithLp.toLp 2 ![2, 2, 1]
@[simp] theorem yMulti_ex2_apply (i : Fin 3) : yMulti_ex2 i = ![2, 2, 1] i := by rfl

/-- Velocity witness $w = (3, 0, 4)'$ yielding $h_1(y, w) = 1 > 0$ (`template.tex:1047`). -/
noncomputable def wMulti_ex2 : PhaseVec 3 := WithLp.toLp 2 ![3, 0, 4]
@[simp] theorem wMulti_ex2_apply (i : Fin 3) : wMulti_ex2 i = ![3, 0, 4] i := by rfl

/-- Active branch coalescence at $(y, w)$ (`template.tex:1047`): $s(y) = 0$, $y_1 = y_2 > y_3$,
$h_1(y, w) = 1 > 0$, $\psi_1^*(y, w) = 1$, and $R_{11}(y) = \{1, 2\}$ (`{0, 1}` in `Fin 3`). -/
theorem multiBranch_active_ex2 :
    s_ex2 yMulti_ex2 = 0 ∧ yMulti_ex2 0 = yMulti_ex2 1 ∧ yMulti_ex2 2 < yMulti_ex2 1 ∧
      hGeneralCoord A_ex2 k_ex2 aBar_ex2 f_ex2 0 yMulti_ex2 wMulti_ex2 = 1 ∧
      activePsiGeneral A_ex2 k_ex2 aBar_ex2 f_ex2 0 yMulti_ex2 wMulti_ex2 = 1 ∧
      activeMaxBranchSet f_ex2 0 0 1 yMulti_ex2 = ({0, 1} : Set (Fin 3)) := by
  have hell1 : ellGeneral A_ex2 k_ex2 aBar_ex2 f_ex2 0 1 yMulti_ex2 wMulti_ex2 = 1 := by
    rw [ellGeneral_def, generalSupportCoord_ex2_one]
    simp [matrixRowDot_def, Fin.sum_univ_three]; norm_num
  have hellm1 : ellGeneral A_ex2 k_ex2 aBar_ex2 f_ex2 0 (-1) yMulti_ex2 wMulti_ex2 = -2 := by
    rw [ellGeneral_def, generalSupportCoord_ex2_neg_one]
    simp [matrixRowDot_def, Fin.sum_univ_three]; norm_num
  refine ⟨by ext i; fin_cases i; simp, rfl, by norm_num,
    by rw [hGeneralCoord_def, hell1, hellm1]; norm_num,
    by rw [activePsiGeneral_def, hell1]; norm_num,
    by ext p; rw [mem_activeMaxBranchSet_iff, sup'_fin3]; fin_cases p <;> simp⟩

/-- Non-singleton pointwise superdifferential in Example 2 (`template.tex:1047`): both
$(-\mathbf{e}_1, \mathbf{e}_1)$ and $(-\mathbf{e}_2, \mathbf{e}_1)$ belong to
$\overline\partial(\frac{1}{2} h_1^2(y, w))$ and
$\overline\partial(\frac{1}{2} \|h(y, w)\|^2)$. -/
theorem multiBranch_pointwise_superdiff_nontrivial_ex2 :
    mkPhasePair (-phaseBasis 0) (phaseBasis 0) ∈
        halfHGeneralCoordSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 0 yMulti_ex2 wMulti_ex2 ∧
      mkPhasePair (-phaseBasis (1 : Fin 3)) (phaseBasis 0) ∈
        halfHGeneralCoordSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 0 yMulti_ex2 wMulti_ex2 ∧
      mkPhasePair (-phaseBasis 0) (phaseBasis 0) ∈
        halfHGeneralVecSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 yMulti_ex2 wMulti_ex2 ∧
      mkPhasePair (-phaseBasis (1 : Fin 3)) (phaseBasis 0) ∈
        halfHGeneralVecSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 yMulti_ex2 wMulti_ex2 ∧
      mkPhasePair (-phaseBasis (0 : Fin 3)) (phaseBasis 0) ≠
        mkPhasePair (-phaseBasis (1 : Fin 3)) (phaseBasis 0) := by
  obtain ⟨_, _, _, hh0, hpsi, hact⟩ := multiBranch_active_ex2
  have hrow0 : matrixRowVec A_ex2 0 = 0 := ext_inner_right ℝ fun x ↦ by
    simp [inner_matrixRowVec, matrixRowDot_def, Fin.sum_univ_three]
  have hmem_coord (p : Fin 3) (hp : p ∈ ({0, 1} : Set (Fin 3))) :
      mkPhasePair (-phaseBasis p) (phaseBasis 0) ∈
        halfHGeneralCoordSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 0 yMulti_ex2 wMulti_ex2 := by
    have hfderiv : (InnerProductSpace.toDual ℝ (PhaseVec 3)).symm
        (fderiv ℝ (f_ex2 0 0 p) yMulti_ex2) = phaseBasis p := by
      rw [show f_ex2 0 0 p = (EuclideanSpace.proj (𝕜 := ℝ) p : PhaseVec 3 →L[ℝ] ℝ) from rfl,
        (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.fderiv, toDual_symm_proj]
    rw [halfHGeneralCoordSuperdiff_def, hh0, hpsi]; dsimp only
    rw [Fin.sum_univ_one, hact,
      show mkPhasePair (-phaseBasis p) (phaseBasis 0) =
        mkPhasePair 0 (phaseBasis 0) + mkPhasePair (-phaseBasis p) 0 from by ext i <;> simp]
    simp only [zero_lt_one, ↓reduceIte, one_smul, hrow0, mkPhasePair_zero, sub_zero,
      show aBar_ex2 0 0 = 1 from rfl, neg_mul, one_mul, neg_one_smul]
    exact Set.add_mem_add (mem_singleton _)
      (subset_convexHull ℝ _ ⟨p, hp, by dsimp only; rw [hfderiv]⟩)
  have h_zero (i : Fin 3) (hi : i ≠ 0) : (0 : PhasePair 3) ∈
      halfHGeneralCoordSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 i yMulti_ex2 wMulti_ex2 := by
    rw [halfHGeneralCoordSuperdiff_def, show hGeneralCoord A_ex2 k_ex2 aBar_ex2 f_ex2 i
      yMulti_ex2 wMulti_ex2 = 0 from by
        rw [hGeneralCoord_def, ellGeneral_def, ellGeneral_def,
          generalSupportCoord_ex2_one, generalSupportCoord_ex2_neg_one]
        fin_cases i <;> [exact absurd rfl hi; simp [matrixRowDot_def, Fin.sum_univ_three];
          (simp [matrixRowDot_def, Fin.sum_univ_three]; norm_num)]]; simp
  have hvec_mem (u : PhasePair 3)
      (hu : u ∈ halfHGeneralCoordSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 0 yMulti_ex2 wMulti_ex2) :
      u ∈ halfHGeneralVecSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 yMulti_ex2 wMulti_ex2 := by
    rw [halfHGeneralVecSuperdiff_def, Fin.sum_univ_three]
    simpa using Set.add_mem_add (Set.add_mem_add hu (h_zero 1 (by decide))) (h_zero 2 (by decide))
  refine ⟨hmem_coord 0 (by simp), hmem_coord 1 (by simp),
    hvec_mem _ (hmem_coord 0 (by simp)), hvec_mem _ (hmem_coord 1 (by simp)), fun heq ↦ ?_⟩
  have h1 := congrArg (fun u : PhaseVec 3 ↦ ⟪u, WithLp.toLp 2 ![1, 0, 0]⟫)
    (neg_injective (congrArg phaseFst heq))
  simp only [inner_phaseBasis_left] at h1; norm_num at h1

/-- Non-singleton weak$^*$ functional superdifferential $\overline\partial \varphi(y, w)$ on
$[0, 1]$ when $y(t) = (2, 2, 1)'$ lies on $s(y) = 0$ with $y_1 = y_2 > y_3$ and $h_1(y, w) > 0$
(`template.tex:1047`). -/
theorem multiBranch_functional_superdiff_nontrivial_ex2 :
    ∃ φ₁ ∈ phiGeneralSelectorSet 1 A_ex2 k_ex2 aBar_ex2 f_ex2
        (fun _ ↦ yMulti_ex2) (fun _ ↦ wMulti_ex2),
      ∃ φ₂ ∈ phiGeneralSelectorSet 1 A_ex2 k_ex2 aBar_ex2 f_ex2
        (fun _ ↦ yMulti_ex2) (fun _ ↦ wMulti_ex2),
      φ₁ ≠ φ₂ := by
  obtain ⟨_, _, hv0, hv1, _⟩ := multiBranch_pointwise_superdiff_nontrivial_ex2
  let u₀ : PhasePair 3 := mkPhasePair (-phaseBasis 0) (phaseBasis 0)
  let u₁ : PhasePair 3 := mkPhasePair (-phaseBasis (1 : Fin 3)) (phaseBasis 0)
  have hlp (u : PhasePair 3) : MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1)) :=
    (isPiecewiseContinuousOn_const u 0 1).memLp_two
  have hmem (u : PhasePair 3)
      (hu : u ∈ halfHGeneralVecSuperdiff A_ex2 k_ex2 aBar_ex2 f_ex2 yMulti_ex2 wMulti_ex2) :
      (hlp u).toLp (fun _ : ℝ ↦ u) ∈ phiGeneralSelectorSetL2 1 A_ex2 k_ex2 aBar_ex2 f_ex2
        (fun _ ↦ yMulti_ex2) (fun _ ↦ wMulti_ex2) := by
    rw [phiGeneralSelectorSetL2_def, mem_ofPred_eq]
    filter_upwards [(hlp u).coeFn_toLp] with t ht; rw [ht]; exact hu
  simp only [phiGeneralSelectorSet_def, mem_image]
  refine ⟨l2ToWeakDual ((hlp u₀).toLp _), ⟨_, hmem u₀ hv0, rfl⟩,
    l2ToWeakDual ((hlp u₁).toLp _), ⟨_, hmem u₁ hv1, rfl⟩, fun heq ↦ ?_⟩
  let g : StateControlSpace 3 1 := StateControlSpace.mkPair (fun _ ↦ phaseBasis 0) 0
    continuousOn_const (isPiecewiseContinuousOn_const 0 0 1)
  have hint (u : PhasePair 3) :
      l2ToWeakDual ((hlp u).toLp _) g = ⟪phaseFst u, phaseBasis 0⟫ := by
    rw [l2ToWeakDual_apply_integral zero_le_one (hlp u) g]
    simp [g, intervalIntegral.integral_const]
  have hval := DFunLike.congr_fun heq g
  rw [hint u₀, hint u₁] at hval
  simp only [u₀, u₁, phaseFst_mkPhasePair, inner_neg_left, inner_phaseBasis_left] at hval
  rw [show phaseBasis (0 : Fin 3) = WithLp.toLp 2 ![1, 0, 0] from ext_inner_right ℝ fun v ↦ by
    rw [inner_phaseBasis_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]] at hval
  norm_num at hval

end Papers.arxiv_2305_01781
