module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PiecewiseLinear.Saltation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Dynamics.PhaseReduction.Isochrons

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Isochrons, Isostables, Adjoint Responses, and Second-Order Phase–Amplitude Jump Laws

Formalization of Section 3 (`\label{sec:iso}`, `\label{sec:response}`,
`\label{sec:Phaseamplitudedynamics}`) and Appendix D (`\label{JumpinB}`) of Coombes, Şayli,
Thul, Nicks, Porter, and Lai, *Oscillatory networks: Insights from piecewise-linear modeling*
(`arXiv:2308.09655`, `SIAMRevMaintex-arxiv.tex`):

1. **Adjoint responses & two-zone formulas (`\label{sec:response}`)**: `iprc_dotProduct_*`,
   `floquetMode`, `hasDerivAt_floquetMode`, `floquetMode_period`, `iirc_dotProduct_*`,
   `jumpOperator_eq_saltation_of_forall_dotProduct`, `iprc_iirc_jump_conservation`,
   `twoZoneIprc`, `twoZoneIirc`, `twoZoneFloquetMode`, `twoZoneIprc_periodic_iff`,
   `twoZoneIirc_periodic_iff`.
2. **Second-order normalization & evolution (`\label{sec:Phaseamplitudedynamics}`)**:
   `secondOrder_phase_normalization_of_hasGradientAt`,
   `secondOrder_isostable_normalization_of_hasGradientAt`, `hessianB_normalization_*`,
   `hessianC_normalization_*`.
3. **Planar jump laws for $\mathcal{B}(t)$ and $\mathcal{C}(t)$ (Section 3.2 & Appendix D
   `\label{JumpinB}`)**: `jumpMatrixC`, `jumpMatrixC_mul_saltation_transpose`, `jumpEta`,
   `jumpZeta`, `hessianB_jump_condition`, `hessianC_jump_condition`, `twoZoneHessianB`,
   `twoZoneHessianC`, `exists_finTwo_hessianBC_jump_witness`.

## Source correspondence

- Section 3.1 (`\label{sec:response}`): `\label{Zadjoint}`, `\label{Iadjoint}`,
  `\label{connstantdeltatheatashowNorm}`–`\label{saltinI}`, `\label{AdjointsolutionZ}`,
  `\label{AdjointsolutionI}`, lines 594–597.
- Section 3.2 (`\label{sec:Phaseamplitudedynamics}`): `\label{Sec:bacgroundDelatx}`,
  `\label{Sec:backBModifiedNormal}`–`\label{Sec:backCmodifiedEvolve}`,
  `\label{BSOrderTaylorphasePlanar8}`, `\label{sigmavectorB}`, `\label{CSOrderTaylorphasePlanar8}`,
  `\label{rhovectorC}`, `\label{AdjointsolutionP}`, `\label{AdjointsolutionB}`,
  `\label{AdjointsolutionC}`.
- Appendix D (`\label{JumpinB}`): `\label{BSOrderTaylorphasePlanar5}`–
  `\label{APPBSOrderTaylorphasePlanar8}`.
-/

@[expose] public section

open Filter Matrix Set
open scoped Matrix.Norms.Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2308_09655

section Helpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def mulVecEvalCLM {m : ℕ} (v : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
  ((LinearMap.applyₗ v).comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private lemma hasDerivAt_exp_smul_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  refine ((mulVecEvalCLM v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)).congr_deriv ?_
  simp only [mulVecEvalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    Matrix.mulVecBilin_apply, LinearMap.applyₗ_apply_apply, Matrix.mulVec_mulVec]

private lemma hasDerivAt_exp_neg_const_mul (κ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (κ * s)) (κ * Real.exp (κ * t)) t := by
  simpa [mul_comm] using (by simpa using (hasDerivAt_id t).const_mul κ :
    HasDerivAt (fun s : ℝ ↦ κ * s) κ t).exp

private lemma hasDerivAt_exp_smul_shifted_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (T₁ : ℝ) (v : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((s - T₁) • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp ((t - T₁) • A) *ᵥ v)) t :=
  (hasDerivAt_exp_smul_mulVec A v (t - T₁)).comp_sub_const t T₁

private lemma hasDerivAt_dotProduct {m : ℕ} {f g : ℝ → Fin m → ℝ} {f' g' : Fin m → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  refine (HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_pi.mp hf) i).mul ((hasDerivAt_pi.mp hg) i)).congr_deriv ?_
  simp only [dotProduct, Finset.sum_add_distrib]

private lemma dotProduct_transpose_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  calc (Aᵀ *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (Aᵀ *ᵥ u) := dotProduct_comm _ _
    _ = (v ᵥ* Aᵀ) ⬝ᵥ u := Matrix.dotProduct_mulVec v Aᵀ u
    _ = u ⬝ᵥ (A *ᵥ v) := by rw [Matrix.vecMul_transpose, dotProduct_comm]

private lemma vec2_eq_iff_iso {u v : Fin 2 → ℝ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma hasDerivAt_piecewise_cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (useLe : Bool) {f₁ f₂ : ℝ → E} {T₁ t : ℝ} {d : E} (ht : t < T₁ ∨ T₁ < t)
    (hf : if t < T₁ then HasDerivAt f₁ d t else HasDerivAt f₂ d t) :
    HasDerivAt (fun s ↦ if (if useLe then s ≤ T₁ else s < T₁) then f₁ s else f₂ s) d t := by
  rcases ht with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hf
    refine hf.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with s hs; cases useLe
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)] at hf
    refine hf.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with s hs; cases useLe
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.le)
      · exact ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h))

private lemma exp_piece_lt_switch {m : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (T₁ : ℝ) (v₁ v₂ : Fin m → ℝ) :
    Tendsto (fun s ↦ if s < T₁ then NormedSpace.exp (s • A₁) *ᵥ v₁
        else NormedSpace.exp ((s - T₁) • A₂) *ᵥ v₂)
      (𝓝[<] T₁) (𝓝 (NormedSpace.exp (T₁ • A₁) *ᵥ v₁)) ∧
      (if T₁ < T₁ then NormedSpace.exp (T₁ • A₁) *ᵥ v₁
        else NormedSpace.exp ((T₁ - T₁) • A₂) *ᵥ v₂) = v₂ := by
  have hc : Continuous fun s ↦ NormedSpace.exp (s • A₁) *ᵥ v₁ :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_mulVec A₁ v₁ s).differentiableAt.continuousAt
  refine ⟨hc.continuousWithinAt.tendsto.congr' ?_, by simp⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm

private lemma exp_piece_le_switch {m : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (T₁ : ℝ) (v₁ v₂ : Fin m → ℝ) :
    (if T₁ ≤ T₁ then NormedSpace.exp (T₁ • A₁) *ᵥ v₁
        else NormedSpace.exp ((T₁ - T₁) • A₂) *ᵥ v₂) = NormedSpace.exp (T₁ • A₁) *ᵥ v₁ ∧
      Tendsto (fun s ↦ if s ≤ T₁ then NormedSpace.exp (s • A₁) *ᵥ v₁
          else NormedSpace.exp ((s - T₁) • A₂) *ᵥ v₂) (𝓝[>] T₁) (𝓝 v₂) := by
  have hc : Continuous fun s ↦ NormedSpace.exp ((s - T₁) • A₂) *ᵥ v₂ :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_shifted_mulVec A₂ T₁ v₂ s).differentiableAt.continuousAt
  have ht : Tendsto (fun s ↦ NormedSpace.exp ((s - T₁) • A₂) *ᵥ v₂) (𝓝[>] T₁) (𝓝 v₂) := by
    simpa only [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
      (hc.continuousWithinAt.tendsto : Tendsto _ (𝓝[>] T₁) _)
  refine ⟨by simp, ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)).symm

private lemma hasDerivAt_exp_smul_piece {m : ℕ} (useLe isFirst : Bool)
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ) (T₁ t : ℝ) (v₁ v₂ : Fin m → ℝ)
    (ht : if isFirst then t < T₁ else T₁ < t) :
    HasDerivAt (fun s ↦ if (if useLe then s ≤ T₁ else s < T₁)
        then NormedSpace.exp (s • A₁) *ᵥ v₁ else NormedSpace.exp ((s - T₁) • A₂) *ᵥ v₂)
      ((if isFirst then A₁ else A₂) *ᵥ
        (if (if useLe then t ≤ T₁ else t < T₁)
          then NormedSpace.exp (t • A₁) *ᵥ v₁ else NormedSpace.exp ((t - T₁) • A₂) *ᵥ v₂)) t := by
  cases useLe <;> cases isFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le)]
    refine hasDerivAt_piecewise_cond false (Or.inr ht) ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le)]
    exact hasDerivAt_exp_smul_shifted_mulVec A₂ T₁ v₂ t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    refine hasDerivAt_piecewise_cond false (Or.inl ht) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact hasDerivAt_exp_smul_mulVec A₁ v₁ t
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)]
    refine hasDerivAt_piecewise_cond true (Or.inr ht) ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le)]
    exact hasDerivAt_exp_smul_shifted_mulVec A₂ T₁ v₂ t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
    refine hasDerivAt_piecewise_cond true (Or.inl ht) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact hasDerivAt_exp_smul_mulVec A₁ v₁ t

private lemma hasDerivAt_exp_smul_neg_piece {m : ℕ} (useLe isFirst : Bool)
    (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ) (T₁ t : ℝ) (v₁ v₂ : Fin m → ℝ)
    (ht : if isFirst then t < T₁ else T₁ < t) :
    HasDerivAt (fun s ↦ if (if useLe then s ≤ T₁ else s < T₁)
        then NormedSpace.exp (s • (-M₁)) *ᵥ v₁ else NormedSpace.exp ((s - T₁) • (-M₂)) *ᵥ v₂)
      (-((if isFirst then M₁ else M₂) *ᵥ
        (if (if useLe then t ≤ T₁ else t < T₁)
          then NormedSpace.exp (t • (-M₁)) *ᵥ v₁
          else NormedSpace.exp ((t - T₁) • (-M₂)) *ᵥ v₂))) t := by
  have h := hasDerivAt_exp_smul_piece useLe isFirst (-M₁) (-M₂) T₁ t v₁ v₂ ht
  cases isFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> rwa [← Matrix.neg_mulVec]

private lemma exp_smul_sub_transpose_eq_aux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (κ t : ℝ) :
    NormedSpace.exp (t • (κ • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ)) =
      Real.exp (κ * t) • NormedSpace.exp (t • (-Aᵀ)) := by
  have hexp := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix (Fin m) (Fin m) ℝ) (κ * t)
  have hscal : NormedSpace.exp ((κ * t) • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Real.exp (κ * t) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simpa [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using hexp.symm
  rw [show t • (κ • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) =
        (κ * t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • (-Aᵀ) by
      rw [smul_sub, smul_smul, mul_comm t κ, sub_eq_add_neg, smul_neg],
    NormedSpace.exp_add_of_commute (((Commute.one_left _).smul_left (κ * t)).smul_right t),
    hscal, Matrix.smul_mul, Matrix.one_mul]

end Helpers

section MonodromyHelpers

private lemma exp_smul_sub_transpose_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (κ t : ℝ) :
    NormedSpace.exp (t • (κ • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ)) =
      Real.exp (κ * t) • NormedSpace.exp (t • (-Aᵀ)) := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin m) (Fin m) ℝ
  have h := exp_smul_sub_transpose_eq_aux A κ t; convert h <;> exact heq.symm

private lemma pwlAdjointMonodromy_two_mulVec {m : ℕ} (A₁ A₂ S₁ S₂ : Matrix (Fin m) (Fin m) ℝ)
    (T₁ T₂ : ℝ) (hS₁ : IsUnit S₁.det) (hS₂ : IsUnit S₂.det) (z₀ : Fin m → ℝ) :
    S₂ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₂ • (-A₂ᵀ)) *ᵥ
      (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀))) =
      (Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ⁻¹ *ᵥ z₀ := by
  have hadj := Dynamics.pwlAdjointMonodromy_eq_inv_transpose ![A₁, A₂] ![S₁, S₂] ![T₁, T₂]
    (fun i ↦ by fin_cases i <;> assumption)
  have hadj2 : Dynamics.pwlAdjointMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂] =
      S₂ᵀ⁻¹ * NormedSpace.exp (T₂ • (-A₂ᵀ)) * (S₁ᵀ⁻¹ * NormedSpace.exp (T₁ • (-A₁ᵀ))) := by
    simp [Dynamics.pwlAdjointMonodromy_def, List.ofFn_succ, smul_neg]
  rw [← hadj, hadj2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private lemma isUnit_det_twoZone_monodromy_transpose {m : ℕ}
    (A₁ A₂ S₁ S₂ : Matrix (Fin m) (Fin m) ℝ) (T₁ T₂ : ℝ)
    (hS₁ : IsUnit S₁.det) (hS₂ : IsUnit S₂.det) :
    IsUnit (Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ.det := by
  rw [Matrix.det_transpose, Dynamics.det_pwlMonodromy, Fin.prod_univ_two]
  exact (hS₁.mul hS₂).mul (Real.exp_pos _).ne'.isUnit

private lemma twoZone_eig_equiv {m : ℕ} (Ψ : Matrix (Fin m) (Fin m) ℝ) (hΨ : IsUnit Ψ.det)
    (c : ℝ) (hc : c ≠ 0) (v : Fin m → ℝ) : v = c • (Ψ⁻¹ *ᵥ v) ↔ Ψ *ᵥ v = c • v :=
  ⟨fun h ↦ by
      have h1 := congrArg (Ψ *ᵥ ·) h
      rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΨ,
        Matrix.one_mulVec] at h1,
    fun h ↦ by
      have h1 := congrArg (Ψ⁻¹ *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      have h2 := congrArg (c⁻¹ • ·) h1; rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
      have h3 := congrArg (c • ·) h2; rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at h3⟩

end MonodromyHelpers

/-! ### 1. Phase Response, Isostable Response, Floquet Modes, and Adjoint Conservation -/

section AdjointConservation

/-- **iPRC adjoint conservation along a linear/affine piece (`\label{Zadjoint}`)**: if $\dot{v} =
A v$ and $\dot{\mathcal{Z}} = -A^{\top}\mathcal{Z}$ at $t$, then
$s \mapsto \mathcal{Z}(s) \cdot v(s)$ has derivative $0$ at $t$. -/
theorem iprc_dotProduct_hasDerivAt_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Z v : ℝ → Fin m → ℝ} {t : ℝ}
    (hZ : HasDerivAt Z (-(Aᵀ *ᵥ Z t)) t) (hv : HasDerivAt v (A *ᵥ v t) t) :
    HasDerivAt (fun s ↦ Z s ⬝ᵥ v s) 0 t := by
  refine (hasDerivAt_dotProduct hZ hv).congr_deriv ?_
  rw [neg_dotProduct, dotProduct_transpose_mulVec, neg_add_cancel]

/-- **Global iPRC conservation on $\mathbb{R}$**: if $\dot{x} = A x + b$ with $v = \dot{x}$
($\dot{v} = A v$) and $\dot{\mathcal{Z}} = -A^{\top}\mathcal{Z}$, then
$\mathcal{Z}(t) \cdot v(t) = \mathcal{Z}(t_0) \cdot v(t_0)$ for all $t, t_0 \in \mathbb{R}$. -/
theorem iprc_dotProduct_const {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Z v : ℝ → Fin m → ℝ}
    (hZ : ∀ t, HasDerivAt Z (-(Aᵀ *ᵥ Z t)) t) (hv : ∀ t, HasDerivAt v (A *ᵥ v t) t)
    (t t₀ : ℝ) : Z t ⬝ᵥ v t = Z t₀ ⬝ᵥ v t₀ := by
  let toE : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  have hinner : ∀ x y : Fin m → ℝ, ⟪toE x, toE y⟫ = x ⬝ᵥ y := fun x y ↦ by
    change ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = x ⬝ᵥ y
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hcons := fun s ↦ Dynamics.inner_adjoint_eq_const (c := 1)
    (J := fun _ w ↦ toE (A *ᵥ w.ofLp)) (fun u ↦ toE.hasFDerivAt.comp_hasDerivAt u (hZ u))
    (fun r ↦ by rw [one_smul]; exact toE.hasFDerivAt.comp_hasDerivAt r (hv r))
    (fun r w ↦ by
      have hLHS : ⟪toE (-(Aᵀ *ᵥ Z r)), w⟫ = -(Aᵀ *ᵥ Z r ⬝ᵥ w.ofLp) := by
        rw [show w = toE w.ofLp from rfl, hinner]; exact neg_dotProduct _ _
      rw [hLHS, show ⟪(toE ∘ Z) r, toE (A *ᵥ w.ofLp)⟫ = Z r ⬝ᵥ (A *ᵥ w.ofLp) from hinner _ _,
        one_mul, dotProduct_transpose_mulVec]) s
  rw [← hinner (Z t) (v t), ← hinner (Z t₀) (v t₀)]; exact (hcons t).trans (hcons t₀).symm

/-- **Floquet mode** $p_k(t) = \mathrm{e}^{-\kappa t} \Phi(t) v_k$ (line 656). -/
noncomputable def floquetMode {m : ℕ} (κ : ℝ) (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (t : ℝ) : Fin m → ℝ := Real.exp (-κ * t) • (Φ t *ᵥ v)

theorem floquetMode_def {m : ℕ} (κ : ℝ) (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (t : ℝ) : floquetMode κ Φ v t = Real.exp (-κ * t) • (Φ t *ᵥ v) := rfl

@[simp, grind =]
theorem floquetMode_zero {m : ℕ} (κ : ℝ) {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hΦ₀ : Φ 0 = 1) (v : Fin m → ℝ) : floquetMode κ Φ v 0 = v := by simp [floquetMode_def, hΦ₀]

/-- **Floquet mode ODE**: if $\dot{\Phi}(t) = A \Phi(t)$, then
$\dot{p}_k = (A - \kappa I_m) p_k$. -/
theorem hasDerivAt_floquetMode {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ)
    {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} (v : Fin m → ℝ) {t : ℝ}
    (hΦ : HasDerivAt Φ (A * Φ t) t) :
    HasDerivAt (floquetMode κ Φ v) ((A - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
      floquetMode κ Φ v t) t := by
  have hΦv : HasDerivAt (fun s ↦ Φ s *ᵥ v) ((A * Φ t) *ᵥ v) t :=
    (mulVecEvalCLM v).hasFDerivAt.comp_hasDerivAt t hΦ
  refine ((hasDerivAt_exp_neg_const_mul (-κ) t).smul hΦv).congr_deriv ?_
  rw [floquetMode_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, smul_smul, sub_eq_add_neg, add_comm]
  ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Floquet mode periodicity**: if $\Phi(t + T) = \Phi(t)\Phi(T)$ and $\Phi(T) v_k =
\mathrm{e}^{\kappa T} v_k$, then $p_k(t + T) = p_k(t)$ and $p_k(T) = p_k(0)$ when $\Phi(0)=1$. -/
theorem floquetMode_period {m : ℕ} (κ T : ℝ) {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {v : Fin m → ℝ} (hΦ_semi : ∀ t, Φ (t + T) = Φ t * Φ T)
    (heig : Φ T *ᵥ v = Real.exp (κ * T) • v) :
    (∀ t, floquetMode κ Φ v (t + T) = floquetMode κ Φ v t) ∧
      (Φ 0 = 1 → floquetMode κ Φ v T = floquetMode κ Φ v 0) := by
  have hper : ∀ t, floquetMode κ Φ v (t + T) = floquetMode κ Φ v t := fun t ↦ by
    simp only [floquetMode_def, hΦ_semi t, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
      smul_smul, ← Real.exp_add]; congr 1; ring_nf
  exact ⟨hper, fun _ ↦ by simpa only [zero_add] using hper 0⟩

/-- **Pointwise iIRC adjoint conservation (`\label{Iadjoint}`)**: if $\dot{\mathcal{I}}_k =
(\kappa I_m - A^{\top})\mathcal{I}_k$ and $\dot{p}_k = (A - \kappa I_m)p_k$, then
$\frac{\mathrm{d}}{\mathrm{d}t}(\mathcal{I}_k \cdot p_k) = 0$. -/
theorem iirc_dotProduct_hasDerivAt_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ}
    {I p : ℝ → Fin m → ℝ} {t : ℝ}
    (hI : HasDerivAt I ((κ • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) *ᵥ I t) t)
    (hp : HasDerivAt p ((A - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ p t) t) :
    HasDerivAt (fun s ↦ I s ⬝ᵥ p s) 0 t := by
  refine (hasDerivAt_dotProduct hI hp).congr_deriv ?_
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.one_mulVec, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, dotProduct_transpose_mulVec]; simp only [smul_eq_mul]; ring

/-- **Global iIRC normalization conservation**: $\mathcal{I}_k(t) \cdot p_k(t) =
\mathcal{I}_k(t_0) \cdot p_k(t_0)$ for all $t, t_0$. -/
theorem iirc_dotProduct_floquetMode_const {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ}
    {I p : ℝ → Fin m → ℝ}
    (hI : ∀ t, HasDerivAt I ((κ • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) *ᵥ I t) t)
    (hp : ∀ t, HasDerivAt p ((A - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ p t) t)
    (t t₀ : ℝ) : I t ⬝ᵥ p t = I t₀ ⬝ᵥ p t₀ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (iirc_dotProduct_hasDerivAt_zero (hI s) (hp s)).differentiableAt)
    (fun s ↦ (iirc_dotProduct_hasDerivAt_zero (hI s) (hp s)).deriv) t t₀

/-- **Weighted iIRC–velocity conservation and periodicity orthogonality**: if
$\dot{\mathcal{I}}_k = (\kappa I_m - A^{\top})\mathcal{I}_k$ and $\dot{v} = A v$, then
$\mathrm{e}^{-\kappa s}(\mathcal{I}_k(s)\cdot v(s))$ is constant, so $T$-periodicity with
$\kappa T \neq 0$ forces $\mathcal{I}_k(t)\cdot v(t) = 0$. -/
theorem iirc_dotProduct_velocity_eq_zero_of_periodic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {κ T : ℝ} {I v : ℝ → Fin m → ℝ}
    (hI : ∀ t, HasDerivAt I ((κ • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) *ᵥ I t) t)
    (hv : ∀ t, HasDerivAt v (A *ᵥ v t) t) :
    (∀ t, HasDerivAt (fun s ↦ Real.exp (-κ * s) * (I s ⬝ᵥ v s)) 0 t) ∧
      (I T = I 0 → v T = v 0 → κ * T ≠ 0 → ∀ t, I t ⬝ᵥ v t = 0) := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ Real.exp (-κ * s) * (I s ⬝ᵥ v s)) 0 t := fun t ↦ by
    refine ((hasDerivAt_exp_neg_const_mul (-κ) t).mul
      (hasDerivAt_dotProduct (hI t) (hv t))).congr_deriv ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, dotProduct_transpose_mulVec]; ring
  refine ⟨hderiv, fun hIT hvT hκT t ↦ ?_⟩
  have hconst : ∀ s, Real.exp (-κ * s) * (I s ⬝ᵥ v s) = I 0 ⬝ᵥ v 0 := fun s ↦ by
    simpa only [mul_zero, Real.exp_zero, one_mul] using is_const_of_deriv_eq_zero
      (fun u ↦ (hderiv u).differentiableAt) (fun u ↦ (hderiv u).deriv) s 0
  have hT := hconst T; rw [hIT, hvT] at hT
  have hfac : (Real.exp (-κ * T) - 1) * (I 0 ⬝ᵥ v 0) = 0 := by linarith
  have hexp_ne : Real.exp (-κ * T) - 1 ≠ 0 := fun hzero ↦
    hκT (by linarith [(Real.exp_eq_one_iff _).mp (sub_eq_zero.mp hzero)])
  have ht := hconst t; rw [(mul_eq_zero.mp hfac).resolve_left hexp_ne] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.exp_pos _).ne'

end AdjointConservation

/-! ### 2. Jump Operator Derivation and Two-Zone Explicit Matrix-Exponential Formulas -/

section JumpAndTwoZone

/-- **Jump operator uniqueness (`\label{connstantdeltatheatashowNorm}`–`\label{saltinI}`)**: if
$z^+ \cdot f^+ = (\mathcal{R}^{\top} z^+) \cdot f^-$ for all $z^+$, then $\mathcal{R} f^- = f^+$. -/
theorem jumpOperator_eq_saltation_of_forall_dotProduct {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} {fMinus fPlus : Fin m → ℝ}
    (hbal : ∀ zPlus : Fin m → ℝ, zPlus ⬝ᵥ fPlus = (Rᵀ *ᵥ zPlus) ⬝ᵥ fMinus) :
    R *ᵥ fMinus = fPlus := by
  ext i; have h := (hbal (Pi.single i 1)).symm
  rwa [dotProduct_transpose_mulVec, single_dotProduct, one_mul, single_dotProduct, one_mul] at h

/-- **iPRC and iIRC jump conservation across a transverse switching manifold (`\label{saltinI}`)**:
setting $\mathcal{Z}^+ = (S^{\top})^{-1}\mathcal{Z}^-$, $\mathcal{I}^+ = (S^{\top})^{-1}
\mathcal{I}^-$, and $p^+ = S p^-$ preserves $\mathcal{Z}\cdot f$ and $\mathcal{I}\cdot p$. -/
theorem iprc_iirc_jump_conservation {m : ℕ} (DJ : Matrix (Fin m) (Fin m) ℝ)
    {fMinus fPlus gradH : Fin m → ℝ} (htrans : gradH ⬝ᵥ fMinus ≠ 0)
    (hS : IsUnit (Dynamics.saltationMatrix DJ fMinus fPlus gradH).det)
    (zMinus iMinus pMinus : Fin m → ℝ) :
    let S := Dynamics.saltationMatrix DJ fMinus fPlus gradH
    S *ᵥ fMinus = fPlus ∧ (Sᵀ⁻¹ *ᵥ zMinus) ⬝ᵥ fPlus = zMinus ⬝ᵥ fMinus ∧
      (Sᵀ⁻¹ *ᵥ iMinus) ⬝ᵥ (S *ᵥ pMinus) = iMinus ⬝ᵥ pMinus :=
  ⟨Dynamics.saltationMatrix_mulVec_pre DJ fPlus htrans,
   Dynamics.dotProduct_saltationMatrix_inv_transpose_mulVec_post htrans hS zMinus,
   Dynamics.dotProduct_inv_transpose_mulVec_saltationMatrix hS iMinus pMinus⟩

/-- Explicit two-zone iPRC solution (`\label{AdjointsolutionZ}`, line 580). -/
noncomputable def twoZoneIprc {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (T₁ : ℝ) (z₀ : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  if t < T₁ then NormedSpace.exp (t • (-A₁ᵀ)) *ᵥ z₀
  else NormedSpace.exp ((t - T₁) • (-A₂ᵀ)) *ᵥ (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀))

theorem twoZoneIprc_def {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (T₁ : ℝ) (z₀ : Fin m → ℝ) (t : ℝ) :
    twoZoneIprc A₁ A₂ S₁ T₁ z₀ t =
      if t < T₁ then NormedSpace.exp (t • (-A₁ᵀ)) *ᵥ z₀
      else NormedSpace.exp ((t - T₁) • (-A₂ᵀ)) *ᵥ
        (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀)) := rfl

/-- Explicit two-zone iIRC solution (`\label{AdjointsolutionI}`, line 587). -/
noncomputable def twoZoneIirc {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (κ T₁ : ℝ) (i₀ : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  let Q₁ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ᵀ
  let Q₂ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₂ᵀ
  if t < T₁ then NormedSpace.exp (t • Q₁) *ᵥ i₀
  else NormedSpace.exp ((t - T₁) • Q₂) *ᵥ (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • Q₁) *ᵥ i₀))

theorem twoZoneIirc_def {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (κ T₁ : ℝ) (i₀ : Fin m → ℝ) (t : ℝ) :
    twoZoneIirc A₁ A₂ S₁ κ T₁ i₀ t =
      let Q₁ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ᵀ
      let Q₂ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₂ᵀ
      if t < T₁ then NormedSpace.exp (t • Q₁) *ᵥ i₀
      else NormedSpace.exp ((t - T₁) • Q₂) *ᵥ (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • Q₁) *ᵥ i₀)) := rfl

/-- Explicit two-zone Floquet mode solution (`\label{AdjointsolutionP}`, line 717). -/
noncomputable def twoZoneFloquetMode {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (κ T₁ : ℝ) (vtilde : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  if t < T₁ then Real.exp (-κ * t) • (NormedSpace.exp (t • A₁) *ᵥ vtilde)
  else Real.exp (-κ * t) •
    (NormedSpace.exp ((t - T₁) • A₂) *ᵥ (S₁ *ᵥ (NormedSpace.exp (T₁ • A₁) *ᵥ vtilde)))

theorem twoZoneFloquetMode_def {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (κ T₁ : ℝ) (vtilde : Fin m → ℝ) (t : ℝ) :
    twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde t =
      if t < T₁ then Real.exp (-κ * t) • (NormedSpace.exp (t • A₁) *ᵥ vtilde)
      else Real.exp (-κ * t) • (NormedSpace.exp ((t - T₁) • A₂) *ᵥ
        (S₁ *ᵥ (NormedSpace.exp (T₁ • A₁) *ᵥ vtilde))) := rfl

/-- On $(0, T_1)$, `twoZoneIprc` satisfies $\dot{\mathcal{Z}} = -A_1^{\top}\mathcal{Z}$. -/
theorem hasDerivAt_twoZoneIprc_first {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    {T₁ t : ℝ} (z₀ : Fin m → ℝ) (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (twoZoneIprc A₁ A₂ S₁ T₁ z₀) (-(A₁ᵀ *ᵥ twoZoneIprc A₁ A₂ S₁ T₁ z₀ t)) t :=
  hasDerivAt_exp_smul_neg_piece false true A₁ᵀ A₂ᵀ T₁ t z₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀)) ht.2

/-- On $(T_1, T)$, `twoZoneIprc` satisfies $\dot{\mathcal{Z}} = -A_2^{\top}\mathcal{Z}$. -/
theorem hasDerivAt_twoZoneIprc_second {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    {T₁ T t : ℝ} (z₀ : Fin m → ℝ) (ht : t ∈ Ioo T₁ T) :
    HasDerivAt (twoZoneIprc A₁ A₂ S₁ T₁ z₀) (-(A₂ᵀ *ᵥ twoZoneIprc A₁ A₂ S₁ T₁ z₀ t)) t :=
  hasDerivAt_exp_smul_neg_piece false false A₁ᵀ A₂ᵀ T₁ t z₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀)) ht.1

/-- At $t = T_1$, for invertible `S₁`, `twoZoneIprc` jumps from $\mathcal{Z}^-$ to
$(S_1^{\top})^{-1}\mathcal{Z}^-$ and satisfies $S_1^{\top} \mathcal{Z}(T_1) = \mathcal{Z}^-$. -/
theorem twoZoneIprc_jump_at_switch {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (hS₁ : IsUnit S₁.det) (T₁ : ℝ) (z₀ : Fin m → ℝ) :
    let zMinus := NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀
    Tendsto (twoZoneIprc A₁ A₂ S₁ T₁ z₀) (𝓝[<] T₁) (𝓝 zMinus) ∧
      twoZoneIprc A₁ A₂ S₁ T₁ z₀ T₁ = S₁ᵀ⁻¹ *ᵥ zMinus ∧
      S₁ᵀ *ᵥ twoZoneIprc A₁ A₂ S₁ T₁ z₀ T₁ = zMinus := by
  have hexp := exp_piece_lt_switch (-A₁ᵀ) (-A₂ᵀ) T₁ z₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀))
  have hS₁T : IsUnit S₁ᵀ.det := by simpa only [Matrix.det_transpose] using hS₁
  have hval : twoZoneIprc A₁ A₂ S₁ T₁ z₀ T₁ = S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀) :=
    hexp.2
  refine ⟨hexp.1, hval, ?_⟩
  rw [hval, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₁ᵀ hS₁T, Matrix.one_mulVec]

/-- **Two-zone iPRC periodicity and monodromy characterization (line 596)**. -/
theorem twoZoneIprc_periodic_iff {m : ℕ} (A₁ A₂ S₁ S₂ : Matrix (Fin m) (Fin m) ℝ)
    (T₁ T₂ : ℝ) (hS₁ : IsUnit S₁.det) (hS₂ : IsUnit S₂.det) (z₀ : Fin m → ℝ) :
    z₀ = S₂ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₂ • (-A₂ᵀ)) *ᵥ
        (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ z₀))) ↔
      (Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ *ᵥ z₀ = z₀ := by
  rw [pwlAdjointMonodromy_two_mulVec A₁ A₂ S₁ S₂ T₁ T₂ hS₁ hS₂ z₀]
  simpa only [one_smul] using twoZone_eig_equiv
    (Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ
    (isUnit_det_twoZone_monodromy_transpose A₁ A₂ S₁ S₂ T₁ T₂ hS₁ hS₂) 1 one_ne_zero z₀

/-- On $(0, T_1)$, `twoZoneIirc` satisfies $\dot{\mathcal{I}} = (\kappa I_m - A_1^{\top})
\mathcal{I}$. -/
theorem hasDerivAt_twoZoneIirc_first {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    {κ T₁ t : ℝ} (i₀ : Fin m → ℝ) (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (twoZoneIirc A₁ A₂ S₁ κ T₁ i₀)
      ((κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ᵀ) *ᵥ twoZoneIirc A₁ A₂ S₁ κ T₁ i₀ t) t :=
  hasDerivAt_exp_smul_piece false true (κ • 1 - A₁ᵀ) (κ • 1 - A₂ᵀ) T₁ t i₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (κ • 1 - A₁ᵀ)) *ᵥ i₀)) ht.2

/-- On $(T_1, T)$, `twoZoneIirc` satisfies $\dot{\mathcal{I}} = (\kappa I_m - A_2^{\top})
\mathcal{I}$. -/
theorem hasDerivAt_twoZoneIirc_second {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    {κ T₁ T t : ℝ} (i₀ : Fin m → ℝ) (ht : t ∈ Ioo T₁ T) :
    HasDerivAt (twoZoneIirc A₁ A₂ S₁ κ T₁ i₀)
      ((κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₂ᵀ) *ᵥ twoZoneIirc A₁ A₂ S₁ κ T₁ i₀ t) t :=
  hasDerivAt_exp_smul_piece false false (κ • 1 - A₁ᵀ) (κ • 1 - A₂ᵀ) T₁ t i₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (κ • 1 - A₁ᵀ)) *ᵥ i₀)) ht.1

/-- At $t = T_1$, for invertible `S₁`, `twoZoneIirc` jumps from $\mathcal{I}^-$ to
$(S_1^{\top})^{-1}\mathcal{I}^-$ and satisfies $S_1^{\top} \mathcal{I}(T_1) = \mathcal{I}^-$. -/
theorem twoZoneIirc_jump_at_switch {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (hS₁ : IsUnit S₁.det) (κ T₁ : ℝ) (i₀ : Fin m → ℝ) :
    let Q₁ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ᵀ
    let iMinus := NormedSpace.exp (T₁ • Q₁) *ᵥ i₀
    Tendsto (twoZoneIirc A₁ A₂ S₁ κ T₁ i₀) (𝓝[<] T₁) (𝓝 iMinus) ∧
      twoZoneIirc A₁ A₂ S₁ κ T₁ i₀ T₁ = S₁ᵀ⁻¹ *ᵥ iMinus ∧
      S₁ᵀ *ᵥ twoZoneIirc A₁ A₂ S₁ κ T₁ i₀ T₁ = iMinus := by
  have hexp := exp_piece_lt_switch (κ • 1 - A₁ᵀ) (κ • 1 - A₂ᵀ) T₁ i₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (κ • 1 - A₁ᵀ)) *ᵥ i₀))
  have hS₁T : IsUnit S₁ᵀ.det := by simpa only [Matrix.det_transpose] using hS₁
  have hval : twoZoneIirc A₁ A₂ S₁ κ T₁ i₀ T₁ =
      S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ᵀ)) *ᵥ i₀) :=
    hexp.2
  refine ⟨hexp.1, hval, ?_⟩
  rw [hval, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₁ᵀ hS₁T, Matrix.one_mulVec]

/-- **Two-zone iIRC periodicity and monodromy characterization (line 597)**. -/
theorem twoZoneIirc_periodic_iff {m : ℕ} (A₁ A₂ S₁ S₂ : Matrix (Fin m) (Fin m) ℝ)
    (κ T₁ T₂ : ℝ) (hS₁ : IsUnit S₁.det) (hS₂ : IsUnit S₂.det) (i₀ : Fin m → ℝ) :
    let Q₁ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ᵀ
    let Q₂ := κ • (1 : Matrix (Fin m) (Fin m) ℝ) - A₂ᵀ
    i₀ = S₂ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₂ • Q₂) *ᵥ
        (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • Q₁) *ᵥ i₀))) ↔
      (Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ *ᵥ i₀ =
        Real.exp (κ * (T₁ + T₂)) • i₀ := by
  intro Q₁ Q₂; dsimp only [Q₁, Q₂]
  have hlhs : S₂ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₂ • (κ • 1 - A₂ᵀ)) *ᵥ
      (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (κ • 1 - A₁ᵀ)) *ᵥ i₀))) =
      Real.exp (κ * (T₁ + T₂)) •
        ((Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ⁻¹ *ᵥ i₀) := by
    rw [exp_smul_sub_transpose_eq A₁ κ T₁, exp_smul_sub_transpose_eq A₂ κ T₂, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, smul_smul, mul_comm (Real.exp (κ * T₂)), ← Real.exp_add, ← mul_add,
      ← pwlAdjointMonodromy_two_mulVec A₁ A₂ S₁ S₂ T₁ T₂ hS₁ hS₂ i₀]
  rw [hlhs]
  exact twoZone_eig_equiv (Dynamics.pwlMonodromy ![A₁, A₂] ![S₁, S₂] ![T₁, T₂])ᵀ
    (isUnit_det_twoZone_monodromy_transpose A₁ A₂ S₁ S₂ T₁ T₂ hS₁ hS₂)
    (Real.exp (κ * (T₁ + T₂))) (Real.exp_pos _).ne' i₀

private lemma hasDerivAt_exp_smul_damped {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ)
    {g : ℝ → Fin m → ℝ} {t : ℝ} (hg : HasDerivAt g (A *ᵥ g t) t) :
    HasDerivAt (fun s ↦ Real.exp (-κ * s) • g s)
      ((A - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (Real.exp (-κ * t) • g t)) t := by
  refine ((hasDerivAt_exp_neg_const_mul (-κ) t).smul hg).congr_deriv ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- On $(0, T_1)$, `twoZoneFloquetMode` satisfies $\dot{p} = (A_1 - \kappa I_m) p$. -/
theorem hasDerivAt_twoZoneFloquetMode_first {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    {κ T₁ t : ℝ} (vtilde : Fin m → ℝ) (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde)
      ((A₁ - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde t) t := by
  rw [show twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde t =
      Real.exp (-κ * t) • (NormedSpace.exp (t • A₁) *ᵥ vtilde) from
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  refine hasDerivAt_piecewise_cond false (Or.inl ht.2) ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  exact hasDerivAt_exp_smul_damped A₁ κ (hasDerivAt_exp_smul_mulVec A₁ vtilde t)

/-- On $(T_1, T)$, `twoZoneFloquetMode` satisfies $\dot{p} = (A_2 - \kappa I_m) p$. -/
theorem hasDerivAt_twoZoneFloquetMode_second {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    {κ T₁ T t : ℝ} (vtilde : Fin m → ℝ) (ht : t ∈ Ioo T₁ T) :
    HasDerivAt (twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde)
      ((A₂ - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde t) t := by
  let w₁ := S₁ *ᵥ (NormedSpace.exp (T₁ • A₁) *ᵥ vtilde)
  rw [show twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde t =
      Real.exp (-κ * t) • (NormedSpace.exp ((t - T₁) • A₂) *ᵥ w₁) from
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1.le)]
  refine hasDerivAt_piecewise_cond false (Or.inr ht.1) ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1.le)]
  exact hasDerivAt_exp_smul_damped A₂ κ (hasDerivAt_exp_smul_shifted_mulVec A₂ T₁ w₁ t)

/-- At $t = T_1$, `twoZoneFloquetMode` jumps by $S_1$: $p(T_1) = S_1 p(T_1^-)$. -/
theorem twoZoneFloquetMode_jump_at_switch {m : ℕ} (A₁ A₂ S₁ : Matrix (Fin m) (Fin m) ℝ)
    (κ T₁ : ℝ) (vtilde : Fin m → ℝ) :
    let pMinus := Real.exp (-κ * T₁) • (NormedSpace.exp (T₁ • A₁) *ᵥ vtilde)
    Tendsto (twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde) (𝓝[<] T₁) (𝓝 pMinus) ∧
      twoZoneFloquetMode A₁ A₂ S₁ κ T₁ vtilde T₁ = S₁ *ᵥ pMinus := by
  intro pMinus
  have hcont : Continuous fun s ↦ Real.exp (-κ * s) • (NormedSpace.exp (s • A₁) *ᵥ vtilde) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (continuous_const.mul continuous_id).rexp.continuousAt.smul
        (hasDerivAt_exp_smul_mulVec A₁ vtilde s).differentiableAt.continuousAt
  refine ⟨hcont.continuousWithinAt.tendsto.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  · simp [twoZoneFloquetMode_def, pMinus, Matrix.mulVec_smul]

end JumpAndTwoZone

/-! ### 3. Second-Order Phase–Amplitude Normalization & Evolution (Section 3.2) -/

section SecondOrderNormalization

private lemma hessian_symm_of_grad {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradφ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Hφ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x p q : EuclideanSpace ℝ (Fin m)}
    (hgrad : ∀ᶠ y in 𝓝 x, HasGradientAt φ (gradφ y) y) (hH : HasFDerivAt gradφ Hφ x) :
    ⟪q, Hφ p⟫ = ⟪p, Hφ q⟫ := by
  let toD := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).toContinuousLinearMap
  have hsymm : ⟪Hφ p, q⟫ = ⟪Hφ q, p⟫ := by
    simpa [toD, InnerProductSpace.toDual_apply_apply] using
      second_derivative_symmetric_of_eventually (hgrad.mono fun _ hy ↦ hy.hasFDerivAt)
        (toD.hasFDerivAt.comp x hH) p q
  exact (real_inner_comm (Hφ p) q).trans (hsymm.trans (real_inner_comm p (Hφ q)))

/-- **Gradient-differentiation origin of `\label{Sec:backBModifiedNormal}`**: differentiating
$y \mapsto \langle\nabla\Theta(y), f(y)\rangle = \omega$ along $p$ yields
$-Z^{\top} Df\, p = f(x)^{\top} (H_\Theta p)$. -/
theorem secondOrder_phase_normalization_of_hasGradientAt {m : ℕ}
    {Θ : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradΘ f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {HΘ Df : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x p : EuclideanSpace ℝ (Fin m)} {ω : ℝ}
    (hΘ_grad : ∀ᶠ y in 𝓝 x, HasGradientAt Θ (gradΘ y) y)
    (hgradΘ_deriv : HasFDerivAt gradΘ HΘ x) (hf_deriv : HasFDerivAt f Df x)
    (hconst : ∀ᶠ y in 𝓝 x, ⟪gradΘ y, f y⟫ = ω) :
    -⟪gradΘ x, Df p⟫ = ⟪f x, HΘ p⟫ ∧ ⟪f x, HΘ p⟫ = ⟪p, HΘ (f x)⟫ := by
  have hzero : HasFDerivAt (fun y ↦ ⟪gradΘ y, f y⟫ - ω)
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hconst.mono fun y hy ↦ by simp [hy])
  have heq := DFunLike.congr_fun
    (((HasFDerivAt.inner ℝ hgradΘ_deriv hf_deriv).sub_const ω).unique hzero) p
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, zero_apply] at heq
  exact ⟨by rw [real_inner_comm (HΘ p) (f x)]; linarith,
    hessian_symm_of_grad hΘ_grad hgradΘ_deriv⟩

/-- **Gradient-differentiation origin of `\label{Sec:backCmodifiedNormal}`**: differentiating
$y \mapsto \langle\nabla\Sigma_k(y), f(y)\rangle = \kappa_k \Sigma_k(y)$ along $p$ yields
$\mathcal{I}_k^{\top}(\kappa_k I_m - Df)\, p = f(x)^{\top}(H_\Sigma p)$. -/
theorem secondOrder_isostable_normalization_of_hasGradientAt {m : ℕ}
    {sigmaK : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradSigma f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {HSigma Df : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x p : EuclideanSpace ℝ (Fin m)} {κ : ℝ}
    (hSigma_grad : ∀ᶠ y in 𝓝 x, HasGradientAt sigmaK (gradSigma y) y)
    (hgradSigma_deriv : HasFDerivAt gradSigma HSigma x) (hf_deriv : HasFDerivAt f Df x)
    (hconst : ∀ᶠ y in 𝓝 x, ⟪gradSigma y, f y⟫ = κ * sigmaK y) :
    ⟪gradSigma x, κ • p - Df p⟫ = ⟪f x, HSigma p⟫ ∧ ⟪f x, HSigma p⟫ = ⟪p, HSigma (f x)⟫ := by
  have hrhs : HasFDerivAt (fun y ↦ κ * sigmaK y)
      (κ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradSigma x))) x :=
    hSigma_grad.self_of_nhds.hasFDerivAt.const_smul κ
  have hzero : HasFDerivAt (fun y ↦ ⟪gradSigma y, f y⟫ - κ * sigmaK y)
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hconst.mono fun y hy ↦ by simp [hy])
  have heq := DFunLike.congr_fun
    (((HasFDerivAt.inner ℝ hgradSigma_deriv hf_deriv).sub hrhs).unique hzero) p
  simp only [sub_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    zero_apply, smul_eq_mul] at heq
  refine ⟨?_, hessian_symm_of_grad hSigma_grad hgradSigma_deriv⟩
  rw [inner_sub_right, inner_smul_right, real_inner_comm (HSigma p) (f x)]; linarith [heq]

private lemma exp_damped_eq_zero_of_ode {φ : ℝ → ℝ} {c t₀ : ℝ}
    (hd : ∀ s, HasDerivAt φ (-c * φ s) s) (h0 : φ t₀ = 0) (t : ℝ) : φ t = 0 := by
  have hψ : ∀ s, HasDerivAt (fun u ↦ Real.exp (c * u) * φ u) 0 s := fun s ↦ by
    refine ((hasDerivAt_exp_neg_const_mul c s).mul (hd s)).congr_deriv ?_; ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hψ s).differentiableAt)
    (fun s ↦ (hψ s).deriv) t t₀
  rw [show Real.exp (c * t₀) * φ t₀ = 0 by rw [h0, mul_zero]] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne'

/-- **Conservation of Eq. `\label{Sec:backBModifiedNormal}` along linear pieces**. -/
theorem hessianB_normalization_hasDerivAt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ}
    {v Z p B : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : HasDerivAt v (A *ᵥ v t) t) (hZ : HasDerivAt Z (-(Aᵀ *ᵥ Z t)) t)
    (hp : HasDerivAt p ((A - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ p t) t)
    (hB : HasDerivAt B (-((Aᵀ + κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ B t)) t) :
    HasDerivAt (fun s ↦ v s ⬝ᵥ B s + Z s ⬝ᵥ (A *ᵥ p s))
      (-κ * (v t ⬝ᵥ B t + Z t ⬝ᵥ (A *ᵥ p t))) t := by
  have hAp : HasDerivAt (fun s ↦ A *ᵥ p s) (A *ᵥ ((A - κ • 1) *ᵥ p t)) t :=
    (LinearMap.toContinuousLinearMap A.mulVecLin).hasFDerivAt.comp_hasDerivAt t hp
  refine ((hasDerivAt_dotProduct hv hB).add (hasDerivAt_dotProduct hZ hAp)).congr_deriv ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul,
    neg_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    show (A *ᵥ v t) ⬝ᵥ B t = v t ⬝ᵥ (Aᵀ *ᵥ B t) by
      rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm],
    dotProduct_transpose_mulVec A (Z t) (A *ᵥ p t)]
  ring

/-- **Global preservation of `\label{Sec:backBModifiedNormal}`** on a linear piece. -/
theorem hessianB_normalization_preserved {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ}
    {v Z p B : ℝ → Fin m → ℝ}
    (hv : ∀ t, HasDerivAt v (A *ᵥ v t) t) (hZ : ∀ t, HasDerivAt Z (-(Aᵀ *ᵥ Z t)) t)
    (hp : ∀ t, HasDerivAt p ((A - κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ p t) t)
    (hB : ∀ t, HasDerivAt B (-((Aᵀ + κ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ B t)) t)
    {t₀ : ℝ} (h0 : v t₀ ⬝ᵥ B t₀ + Z t₀ ⬝ᵥ (A *ᵥ p t₀) = 0) (t : ℝ) :
    v t ⬝ᵥ B t + Z t ⬝ᵥ (A *ᵥ p t) = 0 :=
  exp_damped_eq_zero_of_ode (fun s ↦ hessianB_normalization_hasDerivAt (hv s) (hZ s) (hp s) (hB s))
    h0 t

/-- **Conservation of Eq. `\label{Sec:backCmodifiedNormal}` along linear pieces**. -/
theorem hessianC_normalization_hasDerivAt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {κk κl : ℝ}
    {v I p C : ℝ → Fin m → ℝ} {t : ℝ} (hv : HasDerivAt v (A *ᵥ v t) t)
    (hI : HasDerivAt I ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) *ᵥ I t) t)
    (hp : HasDerivAt p ((A - κl • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ p t) t)
    (hC : HasDerivAt C (-((Aᵀ + (κl - κk) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ C t)) t) :
    HasDerivAt (fun s ↦ v s ⬝ᵥ C s - I s ⬝ᵥ ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - A) *ᵥ p s))
      (-(κl - κk) * (v t ⬝ᵥ C t - I t ⬝ᵥ ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - A) *ᵥ p t)))
      t := by
  let M : Matrix (Fin m) (Fin m) ℝ := κk • 1 - A
  have hMp : HasDerivAt (fun s ↦ M *ᵥ p s) (M *ᵥ ((A - κl • 1) *ᵥ p t)) t :=
    (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt.comp_hasDerivAt t hp
  refine ((hasDerivAt_dotProduct hv hC).sub (hasDerivAt_dotProduct hI hMp)).congr_deriv ?_
  have hM_comm : M *ᵥ (M *ᵥ p t) + M *ᵥ ((A - κl • 1) *ᵥ p t) = -(κl - κk) • (M *ᵥ p t) := by
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdotI : I t ⬝ᵥ (M *ᵥ (M *ᵥ p t)) + I t ⬝ᵥ (M *ᵥ ((A - κl • 1) *ᵥ p t)) =
      -(κl - κk) * (I t ⬝ᵥ (M *ᵥ p t)) := by
    rw [← dotProduct_add, hM_comm, dotProduct_smul, smul_eq_mul]
  rw [show (A *ᵥ v t) ⬝ᵥ C t = v t ⬝ᵥ (Aᵀ *ᵥ C t) by
        rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm],
      show v t ⬝ᵥ -((Aᵀ + (κl - κk) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ C t) =
          -(v t ⬝ᵥ (Aᵀ *ᵥ C t) + (κl - κk) * (v t ⬝ᵥ C t)) by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
          dotProduct_add, dotProduct_smul, smul_eq_mul],
      show ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) *ᵥ I t) ⬝ᵥ (M *ᵥ p t) =
          I t ⬝ᵥ (M *ᵥ (M *ᵥ p t)) by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_dotProduct,
          smul_dotProduct, smul_eq_mul, dotProduct_transpose_mulVec]
        simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]]
  dsimp only [M] at hdotI ⊢; linarith [hdotI]

/-- **Global preservation of `\label{Sec:backCmodifiedNormal}`** on a linear piece. -/
theorem hessianC_normalization_preserved {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {κk κl : ℝ}
    {v I p C : ℝ → Fin m → ℝ}
    (hv : ∀ t, HasDerivAt v (A *ᵥ v t) t)
    (hI : ∀ t, HasDerivAt I ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - Aᵀ) *ᵥ I t) t)
    (hp : ∀ t, HasDerivAt p ((A - κl • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ p t) t)
    (hC : ∀ t, HasDerivAt C (-((Aᵀ + (κl - κk) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ C t)) t)
    {t₀ : ℝ}
    (h0 : v t₀ ⬝ᵥ C t₀ - I t₀ ⬝ᵥ ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - A) *ᵥ p t₀) = 0)
    (t : ℝ) : v t ⬝ᵥ C t - I t ⬝ᵥ ((κk • (1 : Matrix (Fin m) (Fin m) ℝ) - A) *ᵥ p t) = 0 :=
  exp_damped_eq_zero_of_ode (fun s ↦ hessianC_normalization_hasDerivAt (hv s) (hI s) (hp s) (hC s))
    h0 t

end SecondOrderNormalization

/-! ### 4. Planar Jump Conditions for `B(t)` and `C(t)` (Section 3.2 & Appendix D) -/

section PlanarJumpConditions

/-- The planar jump matrix $C(t_i) = \begin{bmatrix} \dot{v}^\gamma(t_i^+) & \dot{w}^\gamma(t_i^+)
\\ 0 & 1 \end{bmatrix}$ (`\label{sigmavectorB}`, line 689). -/
def jumpMatrixC (fPlus : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then fPlus j else if j = 1 then 1 else 0

theorem jumpMatrixC_def (fPlus : Fin 2 → ℝ) :
    jumpMatrixC fPlus =
      Matrix.of fun i j ↦ if i = 0 then fPlus j else if j = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem jumpMatrixC_apply (fPlus : Fin 2 → ℝ) (i j : Fin 2) :
    jumpMatrixC fPlus i j = if i = 0 then fPlus j else if j = 1 then 1 else 0 := rfl

theorem det_jumpMatrixC (fPlus : Fin 2 → ℝ) : (jumpMatrixC fPlus).det = fPlus 0 := by
  rw [Matrix.det_fin_two]; simp

theorem isUnit_det_jumpMatrixC_iff (fPlus : Fin 2 → ℝ) :
    IsUnit (jumpMatrixC fPlus).det ↔ fPlus 0 ≠ 0 := by rw [det_jumpMatrixC, isUnit_iff_ne_zero]

/-- **Key factorization identity**: $C(f^-) S^{\top} = C(f^+)$ for planar vertical switching. -/
theorem jumpMatrixC_mul_saltation_transpose {fMinus : Fin 2 → ℝ} (fPlus : Fin 2 → ℝ)
    (hf₀ : fMinus 0 ≠ 0) :
    jumpMatrixC fMinus * (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ =
      jumpMatrixC fPlus := by
  rw [Dynamics.saltationMatrix_finTwo_fst fPlus hf₀]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hf₀]
  ring

/-- **Inverse jump factorization**: $C(f^+)^{-1} C(f^-) = (S^{\top})^{-1}$. -/
theorem jumpMatrixC_inv_mul_jumpMatrixC {fMinus fPlus : Fin 2 → ℝ}
    (hfMinus₀ : fMinus 0 ≠ 0) (hfPlus₀ : fPlus 0 ≠ 0) :
    (jumpMatrixC fPlus)⁻¹ * jumpMatrixC fMinus =
      (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ⁻¹ := by
  let S := Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0]
  have hCPlus : IsUnit (jumpMatrixC fPlus).det := (isUnit_det_jumpMatrixC_iff fPlus).mpr hfPlus₀
  have hST : IsUnit Sᵀ.det := by
    simpa using (Dynamics.isUnit_det_saltationMatrix_one (fMinus := fMinus) (fPlus := fPlus)
      (gradH := ![1, 0]) (by simpa [dotProduct, Fin.sum_univ_two] using hfMinus₀)).mpr
      (by simpa [dotProduct, Fin.sum_univ_two] using hfPlus₀)
  calc (jumpMatrixC fPlus)⁻¹ * jumpMatrixC fMinus
      = (jumpMatrixC fPlus)⁻¹ * (jumpMatrixC fMinus * Sᵀ * Sᵀ⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hST, Matrix.mul_one]
    _ = Sᵀ⁻¹ := by
          rw [jumpMatrixC_mul_saltation_transpose fPlus hfMinus₀, ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hCPlus, Matrix.one_mul]

/-- The planar jump inhomogeneous vector $\eta(t_i)$ (`\label{sigmavectorB}`, line 689). -/
noncomputable def jumpEta (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (zMinus zPlus pMinus pPlus fMinus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![zMinus ⬝ᵥ (A₁ *ᵥ pMinus) - zPlus ⬝ᵥ (A₂ *ᵥ pPlus),
    (pMinus 0 / fMinus 0) * ((A₁ᵀ *ᵥ zMinus - A₂ᵀ *ᵥ zPlus) ⬝ᵥ ![0, 1])]

theorem jumpEta_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (zMinus zPlus pMinus pPlus fMinus : Fin 2 → ℝ) :
    jumpEta A₁ A₂ zMinus zPlus pMinus pPlus fMinus =
      ![zMinus ⬝ᵥ (A₁ *ᵥ pMinus) - zPlus ⬝ᵥ (A₂ *ᵥ pPlus),
        (pMinus 0 / fMinus 0) * ((A₁ᵀ *ᵥ zMinus - A₂ᵀ *ᵥ zPlus) ⬝ᵥ ![0, 1])] := rfl

/-- The planar jump inhomogeneous vector $\zeta(t_i)$ (`\label{rhovectorC}`, line 707). -/
noncomputable def jumpZeta (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
    (iMinus iPlus pMinus pPlus fMinus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![iPlus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₂) *ᵥ pPlus) -
      iMinus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁) *ᵥ pMinus),
    (pMinus 0 / fMinus 0) *
      (((A₁ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iMinus -
        (A₂ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iPlus) ⬝ᵥ ![0, 1])]

theorem jumpZeta_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
    (iMinus iPlus pMinus pPlus fMinus : Fin 2 → ℝ) :
    jumpZeta A₁ A₂ κ iMinus iPlus pMinus pPlus fMinus =
      ![iPlus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₂) *ᵥ pPlus) -
          iMinus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁) *ᵥ pMinus),
        (pMinus 0 / fMinus 0) *
          (((A₁ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iMinus -
            (A₂ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iPlus) ⬝ᵥ ![0, 1])] := rfl

private lemma jumpMatrixC_eq_iff_jumpFormula {fMinus fPlus xMinus xPlus rhs : Fin 2 → ℝ}
    (hfMinus₀ : fMinus 0 ≠ 0) (hfPlus₀ : fPlus 0 ≠ 0) :
    (fPlus ⬝ᵥ xPlus = fMinus ⬝ᵥ xMinus + rhs 0 ∧ xPlus 1 = xMinus 1 + rhs 1) ↔
      xPlus = (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ⁻¹ *ᵥ xMinus +
        (jumpMatrixC fPlus)⁻¹ *ᵥ rhs := by
  have hCPlus : IsUnit (jumpMatrixC fPlus).det := (isUnit_det_jumpMatrixC_iff fPlus).mpr hfPlus₀
  have hmul : ∀ f v : Fin 2 → ℝ, jumpMatrixC f *ᵥ v = ![f ⬝ᵥ v, v 1] := fun f v ↦ by
    rw [vec2_eq_iff_iso]; constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlin_iff : jumpMatrixC fPlus *ᵥ xPlus = jumpMatrixC fMinus *ᵥ xMinus + rhs ↔
      xPlus = (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ⁻¹ *ᵥ xMinus +
        (jumpMatrixC fPlus)⁻¹ *ᵥ rhs := by
    rw [show (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ⁻¹ *ᵥ xMinus +
          (jumpMatrixC fPlus)⁻¹ *ᵥ rhs =
          (jumpMatrixC fPlus)⁻¹ *ᵥ (jumpMatrixC fMinus *ᵥ xMinus + rhs) by
        rw [Matrix.mulVec_add, ← jumpMatrixC_inv_mul_jumpMatrixC hfMinus₀ hfPlus₀,
          Matrix.mulVec_mulVec]]
    exact ⟨fun h ↦ by
        have h1 := congrArg ((jumpMatrixC fPlus)⁻¹ *ᵥ ·) h
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCPlus, Matrix.one_mulVec] at h1,
      fun h ↦ by
        have h1 := congrArg (jumpMatrixC fPlus *ᵥ ·) h
        rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hCPlus, Matrix.one_mulVec] at h1⟩
  rw [← hlin_iff, hmul, hmul, vec2_eq_iff_iso]
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Appendix D Theorem for $\mathcal{B}(t)$ (`\label{BSOrderTaylorphasePlanar5}`–
`\label{APPBSOrderTaylorphasePlanar8}`)**: equivalence of post-jump normalization + tangential
matching and $\mathcal{B}^+ = (S^{\top})^{-1}\mathcal{B}^- + C(f^+)^{-1}\eta$. -/
theorem hessianB_jump_condition (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {zMinus zPlus pMinus pPlus fMinus fPlus bMinus bPlus : Fin 2 → ℝ}
    (hfMinus₀ : fMinus 0 ≠ 0) (hfPlus₀ : fPlus 0 ≠ 0)
    (hnormMinus : zMinus ⬝ᵥ (A₁ *ᵥ pMinus) + fMinus ⬝ᵥ bMinus = 0) :
    (zPlus ⬝ᵥ (A₂ *ᵥ pPlus) + fPlus ⬝ᵥ bPlus = 0 ∧
      ((pMinus 0 / fMinus 0) • (A₁ᵀ *ᵥ zMinus) + bMinus) 1 =
        ((pMinus 0 / fMinus 0) • (A₂ᵀ *ᵥ zPlus) + bPlus) 1) ↔
    bPlus = (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ⁻¹ *ᵥ bMinus +
      (jumpMatrixC fPlus)⁻¹ *ᵥ jumpEta A₁ A₂ zMinus zPlus pMinus pPlus fMinus := by
  rw [← jumpMatrixC_eq_iff_jumpFormula hfMinus₀ hfPlus₀]
  simp only [jumpEta_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two] at hnormMinus ⊢
  exact ⟨fun ⟨hn, ht⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Planar Jump Theorem for $\mathcal{C}(t)$ (`\label{CSOrderTaylorphasePlanar8}`,
`\label{rhovectorC}`)**: equivalence of post-jump normalization + tangential matching and
$\mathcal{C}^+ = (S^{\top})^{-1}\mathcal{C}^- + C(f^+)^{-1}\zeta$. -/
theorem hessianC_jump_condition (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
    {iMinus iPlus pMinus pPlus fMinus fPlus cMinus cPlus : Fin 2 → ℝ}
    (hfMinus₀ : fMinus 0 ≠ 0) (hfPlus₀ : fPlus 0 ≠ 0)
    (hnormMinus : fMinus ⬝ᵥ cMinus -
      iMinus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁) *ᵥ pMinus) = 0) :
    (fPlus ⬝ᵥ cPlus -
        iPlus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₂) *ᵥ pPlus) = 0 ∧
      ((pMinus 0 / fMinus 0) • ((A₁ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iMinus) +
          cMinus) 1 =
        ((pMinus 0 / fMinus 0) • ((A₂ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iPlus) +
          cPlus) 1) ↔
    cPlus = (Dynamics.saltationMatrix 1 fMinus fPlus ![1, 0])ᵀ⁻¹ *ᵥ cMinus +
      (jumpMatrixC fPlus)⁻¹ *ᵥ jumpZeta A₁ A₂ κ iMinus iPlus pMinus pPlus fMinus := by
  rw [← jumpMatrixC_eq_iff_jumpFormula hfMinus₀ hfPlus₀]
  simp only [jumpZeta_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two] at hnormMinus ⊢
  exact ⟨fun ⟨hn, ht⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Explicit two-zone solution for $\mathcal{B}(t)$ (`\label{AdjointsolutionB}`, line 724). -/
noncomputable def twoZoneHessianB (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ) (κ T₁ : ℝ)
    (fPlus η b₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  let K₁ := -(A₁ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let K₂ := -(A₂ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  if t ≤ T₁ then NormedSpace.exp (t • K₁) *ᵥ b₀
  else NormedSpace.exp ((t - T₁) • K₂) *ᵥ
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • K₁) *ᵥ b₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ η)

theorem twoZoneHessianB_def (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ) (κ T₁ : ℝ)
    (fPlus η b₀ : Fin 2 → ℝ) (t : ℝ) :
    twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀ t =
      let K₁ := -(A₁ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      let K₂ := -(A₂ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      if t ≤ T₁ then NormedSpace.exp (t • K₁) *ᵥ b₀
      else NormedSpace.exp ((t - T₁) • K₂) *ᵥ
        (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • K₁) *ᵥ b₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ η) := rfl

/-- Explicit two-zone solution for $\mathcal{C}(t)$ (`\label{AdjointsolutionC}`, line 731). -/
noncomputable def twoZoneHessianC (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ) (T₁ : ℝ)
    (fPlus ζ c₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ T₁ then NormedSpace.exp (t • (-A₁ᵀ)) *ᵥ c₀
  else NormedSpace.exp ((t - T₁) • (-A₂ᵀ)) *ᵥ
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ)

theorem twoZoneHessianC_def (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ) (T₁ : ℝ)
    (fPlus ζ c₀ : Fin 2 → ℝ) (t : ℝ) :
    twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀ t =
      if t ≤ T₁ then NormedSpace.exp (t • (-A₁ᵀ)) *ᵥ c₀
      else NormedSpace.exp ((t - T₁) • (-A₂ᵀ)) *ᵥ
        (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ) := rfl

/-- On $(0, T_1)$, `twoZoneHessianB` satisfies $\dot{\mathcal{B}} = -(A_1^{\top} + \kappa I_2)
\mathcal{B}$. -/
theorem hasDerivAt_twoZoneHessianB_first (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
    {κ T₁ t : ℝ} (fPlus η b₀ : Fin 2 → ℝ) (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀)
      (-((A₁ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀ t)) t :=
  hasDerivAt_exp_smul_neg_piece true true (A₁ᵀ + κ • 1) (A₂ᵀ + κ • 1) T₁ t b₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-(A₁ᵀ + κ • 1))) *ᵥ b₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ η) ht.2

/-- On $(T_1, T)$, `twoZoneHessianB` satisfies $\dot{\mathcal{B}} = -(A_2^{\top} + \kappa I_2)
\mathcal{B}$. -/
theorem hasDerivAt_twoZoneHessianB_second (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
    {κ T₁ T t : ℝ} (fPlus η b₀ : Fin 2 → ℝ) (ht : t ∈ Ioo T₁ T) :
    HasDerivAt (twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀)
      (-((A₂ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀ t)) t :=
  hasDerivAt_exp_smul_neg_piece true false (A₁ᵀ + κ • 1) (A₂ᵀ + κ • 1) T₁ t b₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-(A₁ᵀ + κ • 1))) *ᵥ b₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ η) ht.1

/-- At $t = T_1$, for invertible `S₁` and `fPlus 0 ≠ 0`, `twoZoneHessianB` jumps from
$\mathcal{B}^-$ to $(S_1^{\top})^{-1}\mathcal{B}^- + C(f^+)^{-1}\eta$. -/
theorem twoZoneHessianB_jump_at_switch (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (hS₁ : IsUnit S₁.det) (κ T₁ : ℝ) {fPlus : Fin 2 → ℝ} (hfPlus₀ : fPlus 0 ≠ 0)
    (η b₀ : Fin 2 → ℝ) :
    let K₁ := -(A₁ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let bMinus := NormedSpace.exp (T₁ • K₁) *ᵥ b₀
    let bPlus := S₁ᵀ⁻¹ *ᵥ bMinus + (jumpMatrixC fPlus)⁻¹ *ᵥ η
    twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀ T₁ = bMinus ∧
      Tendsto (twoZoneHessianB A₁ A₂ S₁ κ T₁ fPlus η b₀) (𝓝[>] T₁) (𝓝 bPlus) ∧
      S₁ᵀ *ᵥ (bPlus - (jumpMatrixC fPlus)⁻¹ *ᵥ η) = bMinus ∧
      jumpMatrixC fPlus *ᵥ (bPlus - S₁ᵀ⁻¹ *ᵥ bMinus) = η := by
  have hexp := exp_piece_le_switch (-(A₁ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (-(A₂ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) T₁ b₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-(A₁ᵀ + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) *ᵥ b₀) +
      (jumpMatrixC fPlus)⁻¹ *ᵥ η)
  have hS₁T : IsUnit S₁ᵀ.det := by simpa only [Matrix.det_transpose] using hS₁
  have hC : IsUnit (jumpMatrixC fPlus).det := (isUnit_det_jumpMatrixC_iff fPlus).mpr hfPlus₀
  refine ⟨hexp.1, hexp.2, ?_, ?_⟩
  · rw [show S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • -(A₁ᵀ + κ • 1)) *ᵥ b₀) +
        (jumpMatrixC fPlus)⁻¹ *ᵥ η - (jumpMatrixC fPlus)⁻¹ *ᵥ η =
        S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • -(A₁ᵀ + κ • 1)) *ᵥ b₀) from add_sub_cancel_right _ _,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₁ᵀ hS₁T, Matrix.one_mulVec]
  · rw [show S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • -(A₁ᵀ + κ • 1)) *ᵥ b₀) +
        (jumpMatrixC fPlus)⁻¹ *ᵥ η - S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • -(A₁ᵀ + κ • 1)) *ᵥ b₀) =
        (jumpMatrixC fPlus)⁻¹ *ᵥ η from add_sub_cancel_left _ _,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (jumpMatrixC fPlus) hC, Matrix.one_mulVec]

/-- On $(0, T_1)$, `twoZoneHessianC` satisfies $\dot{\mathcal{C}} = -A_1^{\top}\mathcal{C}$. -/
theorem hasDerivAt_twoZoneHessianC_first (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
    {T₁ t : ℝ} (fPlus ζ c₀ : Fin 2 → ℝ) (ht : t ∈ Ioo 0 T₁) :
    HasDerivAt (twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀)
      (-(A₁ᵀ *ᵥ twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀ t)) t :=
  hasDerivAt_exp_smul_neg_piece true true A₁ᵀ A₂ᵀ T₁ t c₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ) ht.2

/-- On $(T_1, T)$, `twoZoneHessianC` satisfies $\dot{\mathcal{C}} = -A_2^{\top}\mathcal{C}$. -/
theorem hasDerivAt_twoZoneHessianC_second (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
    {T₁ T t : ℝ} (fPlus ζ c₀ : Fin 2 → ℝ) (ht : t ∈ Ioo T₁ T) :
    HasDerivAt (twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀)
      (-(A₂ᵀ *ᵥ twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀ t)) t :=
  hasDerivAt_exp_smul_neg_piece true false A₁ᵀ A₂ᵀ T₁ t c₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ) ht.1

/-- At $t = T_1$, for invertible `S₁` and `fPlus 0 ≠ 0`, `twoZoneHessianC` jumps from
$\mathcal{C}^-$ to $(S_1^{\top})^{-1}\mathcal{C}^- + C(f^+)^{-1}\zeta$. -/
theorem twoZoneHessianC_jump_at_switch (A₁ A₂ S₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (hS₁ : IsUnit S₁.det) (T₁ : ℝ) {fPlus : Fin 2 → ℝ} (hfPlus₀ : fPlus 0 ≠ 0)
    (ζ c₀ : Fin 2 → ℝ) :
    let cMinus := NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀
    let cPlus := S₁ᵀ⁻¹ *ᵥ cMinus + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ
    twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀ T₁ = cMinus ∧
      Tendsto (twoZoneHessianC A₁ A₂ S₁ T₁ fPlus ζ c₀) (𝓝[>] T₁) (𝓝 cPlus) ∧
      S₁ᵀ *ᵥ (cPlus - (jumpMatrixC fPlus)⁻¹ *ᵥ ζ) = cMinus ∧
      jumpMatrixC fPlus *ᵥ (cPlus - S₁ᵀ⁻¹ *ᵥ cMinus) = ζ := by
  have hexp := exp_piece_le_switch (-A₁ᵀ) (-A₂ᵀ) T₁ c₀
    (S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ)
  have hS₁T : IsUnit S₁ᵀ.det := by simpa only [Matrix.det_transpose] using hS₁
  have hC : IsUnit (jumpMatrixC fPlus).det := (isUnit_det_jumpMatrixC_iff fPlus).mpr hfPlus₀
  refine ⟨hexp.1, hexp.2, ?_, ?_⟩
  · rw [show S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ -
        (jumpMatrixC fPlus)⁻¹ *ᵥ ζ = S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) from
        add_sub_cancel_right _ _,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₁ᵀ hS₁T, Matrix.one_mulVec]
  · rw [show S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) + (jumpMatrixC fPlus)⁻¹ *ᵥ ζ -
        S₁ᵀ⁻¹ *ᵥ (NormedSpace.exp (T₁ • (-A₁ᵀ)) *ᵥ c₀) = (jumpMatrixC fPlus)⁻¹ *ᵥ ζ from
        add_sub_cancel_left _ _,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (jumpMatrixC fPlus) hC, Matrix.one_mulVec]

/-- **Concrete `Fin 2` non-vacuity witness for `hessianB_jump_condition` and
`hessianC_jump_condition`** with nonzero $A_1 \neq A_2$, discontinuous $f^- \neq f^+$,
saltation $S \neq I_2$, and $\kappa = -1$. -/
theorem exists_finTwo_hessianBC_jump_witness :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
      (zMinus zPlus iMinus iPlus pMinus pPlus fMinus fPlus bMinus bPlus cMinus cPlus : Fin 2 → ℝ),
      A₁ ≠ A₂ ∧ fPlus ≠ fMinus ∧ fMinus 0 ≠ 0 ∧ fPlus 0 ≠ 0 ∧
      let S := Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0]
      S ≠ 1 ∧ zPlus = Sᵀ⁻¹ *ᵥ zMinus ∧ iPlus = Sᵀ⁻¹ *ᵥ iMinus ∧ pPlus = S *ᵥ pMinus ∧
      zMinus ⬝ᵥ (A₁ *ᵥ pMinus) + fMinus ⬝ᵥ bMinus = 0 ∧
      zPlus ⬝ᵥ (A₂ *ᵥ pPlus) + fPlus ⬝ᵥ bPlus = 0 ∧
      ((pMinus 0 / fMinus 0) • (A₁ᵀ *ᵥ zMinus) + bMinus) 1 =
        ((pMinus 0 / fMinus 0) • (A₂ᵀ *ᵥ zPlus) + bPlus) 1 ∧
      bPlus = Sᵀ⁻¹ *ᵥ bMinus + (jumpMatrixC fPlus)⁻¹ *ᵥ
        jumpEta A₁ A₂ zMinus zPlus pMinus pPlus fMinus ∧
      fMinus ⬝ᵥ cMinus - iMinus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁) *ᵥ pMinus) = 0 ∧
      fPlus ⬝ᵥ cPlus - iPlus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₂) *ᵥ pPlus) = 0 ∧
      ((pMinus 0 / fMinus 0) • ((A₁ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iMinus) +
          cMinus) 1 =
        ((pMinus 0 / fMinus 0) • ((A₂ᵀ - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ iPlus) +
          cPlus) 1 ∧
      cPlus = Sᵀ⁻¹ *ᵥ cMinus + (jumpMatrixC fPlus)⁻¹ *ᵥ
        jumpZeta A₁ A₂ κ iMinus iPlus pMinus pPlus fMinus := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else -1) else (if j = 0 then 2 else 0)
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -2 else -1) else (if j = 0 then 2 else -1)
  let κ : ℝ := -1; let fMinus : Fin 2 → ℝ := ![1, 1]; let fPlus : Fin 2 → ℝ := ![2, 3]
  let S := Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0]
  let zMinus : Fin 2 → ℝ := ![2, 0]; let zPlus : Fin 2 → ℝ := Sᵀ⁻¹ *ᵥ zMinus
  let iMinus : Fin 2 → ℝ := ![1, 1]; let iPlus : Fin 2 → ℝ := Sᵀ⁻¹ *ᵥ iMinus
  let pMinus : Fin 2 → ℝ := ![1, 1]; let pPlus : Fin 2 → ℝ := S *ᵥ pMinus
  let bMinus : Fin 2 → ℝ := ![4, 0]
  let bPlus : Fin 2 → ℝ :=
    Sᵀ⁻¹ *ᵥ bMinus + (jumpMatrixC fPlus)⁻¹ *ᵥ jumpEta A₁ A₂ zMinus zPlus pMinus pPlus fMinus
  let cMinus : Fin 2 → ℝ := ![2, -4]
  let cPlus : Fin 2 → ℝ :=
    Sᵀ⁻¹ *ᵥ cMinus + (jumpMatrixC fPlus)⁻¹ *ᵥ jumpZeta A₁ A₂ κ iMinus iPlus pMinus pPlus fMinus
  have hfMinus₀ : fMinus 0 ≠ 0 := by simp [fMinus]
  have hfPlus₀ : fPlus 0 ≠ 0 := by simp [fPlus]
  have hA_ne : A₁ ≠ A₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [A₁, A₂] at h00
  have hf_ne : fPlus ≠ fMinus := fun h ↦ by
    have h0 := congrFun h 0; norm_num [fPlus, fMinus] at h0
  have hS_ne : S ≠ 1 := fun h ↦ by
    have h00 : Dynamics.saltationMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) fMinus fPlus ![1, 0] 0 0 =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    rw [Dynamics.saltationMatrix_finTwo_fst fPlus hfMinus₀] at h00; norm_num [fPlus, fMinus] at h00
  have hnormB_minus : zMinus ⬝ᵥ (A₁ *ᵥ pMinus) + fMinus ⬝ᵥ bMinus = 0 := by
    simp only [A₁, zMinus, pMinus, fMinus, bMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hnormC_minus :
      fMinus ⬝ᵥ cMinus - iMinus ⬝ᵥ ((κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁) *ᵥ pMinus) = 0 := by
    simp only [A₁, κ, iMinus, pMinus, fMinus, cMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hB_iff := (hessianB_jump_condition A₁ A₂ (zPlus := zPlus) (pPlus := pPlus)
    (bPlus := bPlus) hfMinus₀ hfPlus₀ hnormB_minus).mpr rfl
  have hC_iff := (hessianC_jump_condition A₁ A₂ κ (iPlus := iPlus) (pPlus := pPlus)
    (cPlus := cPlus) hfMinus₀ hfPlus₀ hnormC_minus).mpr rfl
  exact ⟨A₁, A₂, κ, zMinus, zPlus, iMinus, iPlus, pMinus, pPlus, fMinus, fPlus, bMinus, bPlus,
    cMinus, cPlus, hA_ne, hf_ne, hfMinus₀, hfPlus₀, hS_ne, rfl, rfl, rfl, hnormB_minus,
    hB_iff.1, hB_iff.2, rfl, hnormC_minus, hC_iff.1, hC_iff.2, rfl⟩

end PlanarJumpConditions

end Papers.arxiv_2308_09655
