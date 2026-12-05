module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2305_08613.GeneralizedFrenet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Temporal Evolution and Compatibility Equations in the Generalized Frenet Frame

This module formalizes the temporal generalized Frenet equations and mixed-partial compatibility
identities from Section 3 of Iakunin and Vega (`arXiv:2305.08613v2`). Commuting spatial and
temporal derivatives (`∂_s ∂_t = ∂_t ∂_s`) of `X`, `T`, and `N₁` yields the evolution equations
for `L = ‖X_s‖`, `(κ₁, κ₂)`, `(x₁, n₁, n₂)`, and `ω`, as well as explicit formulas for the
temporal rotation rates `λ₁` and `λ₂`.

## Main declarations

* `Papers.«arxiv-2305.08613».SatisfiesTemporalGeneralizedFrenet`,
  `Papers.«arxiv-2305.08613».temporalLambda₁`, `Papers.«arxiv-2305.08613».temporalLambda₂`,
  `Papers.«arxiv-2305.08613».temporalLambda₃`,
  `Papers.«arxiv-2305.08613».satisfiesTemporalGeneralizedFrenet_canonical`: temporal frame ODEs
  (`\label{eq:time_T}`–`\label{eq:time_N2}`).
* `Papers.«arxiv-2305.08613».deriv_s_frame_velocity`,
  `Papers.«arxiv-2305.08613».deriv_t_tangent_scaled`,
  `Papers.«arxiv-2305.08613».deriv_L_t_eq`, `Papers.«arxiv-2305.08613».lambda₁_eq`,
  `Papers.«arxiv-2305.08613».lambda₂_eq`: mixed partials of `X` and expressions for `L_t`, `λ₁`,
  and `λ₂` (`\label{eq:xst_eq}`–`\label{eq:lambda_2}`).
* `Papers.«arxiv-2305.08613».deriv_kappa₁_t_eq`, `Papers.«arxiv-2305.08613».deriv_kappa₂_t_eq`,
  `Papers.«arxiv-2305.08613».deriv_x1_t_eq`, `Papers.«arxiv-2305.08613».deriv_n1_t_eq`,
  `Papers.«arxiv-2305.08613».deriv_n2_t_eq`: evolution equations for `(κ₁, κ₂)` and `(x₁, n₁, n₂)`
  (`\label{eq:kappa_1_t}`–`\label{eq:n_2_t}`).
* `Papers.«arxiv-2305.08613».deriv_omega_t_eq`: repaired compatibility differential equation for
  `ω_t` (`\label{eq:omega_t}`).

## Source correspondence

* `frenet.tex` (`arXiv:2305.08613v2`), lines 26–32
  (`\label{eq:time_T}`–`\label{eq:time_N2}`), lines 43–82
  (`\label{eq:xst_eq}`–`\label{eq:n_2_t}`), and lines 89–95 (`\label{eq:omega_t}`).

## Formalization notes

* In `\label{eq:omega_t}` (`frenet.tex`, line 93 of `arXiv:2305.08613v2`), equating `∂_t` of
  `\eqref{eq:frenet_N1}` with `∂_q` of `\eqref{eq:time_N1}` omits the arclength-time commutator
  `[∂_t, ∂_q] = -(L_t / L) ∂_q`; the final term carries a factor of `2`:
  `ω_t = (u_s κ₂ + v_s κ₁ + λ_{3,s}) / L + 2 ω (u κ₁ - v κ₂)` (`deriv_omega_t_eq`; see
  `Papers.«arxiv-2305.08613».errata_omega_t_counterexample` in
  `Papers.«arxiv-2305.08613».InteractionFrame`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2305_08613

section MixedPartialsHelpers

private lemma hasDerivAt_fst_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (s, t)) :
    HasDerivAt (fun q ↦ F q t) (fderiv ℝ (Function.uncurry F) (s, t) (1, 0)) s :=
  (hF.hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_snd_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (s, t)) :
    HasDerivAt (fun τ ↦ F s τ) (fderiv ℝ (Function.uncurry F) (s, t) (0, 1)) t :=
  (hF.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_deriv_snd_fst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : ContDiffAt ℝ 2 (Function.uncurry F) (s, t)) :
    HasDerivAt (fun q ↦ deriv (fun τ ↦ F q τ) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (s, t) (1, 0) (0, 1)) s := by
  have hev := (continuousAt_id.prodMk continuousAt_const).eventually (hF.eventually (by norm_num))
  have hg' := (hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ G ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s
    (hg'.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t)))).congr_of_eventuallyEq
    (hev.mono fun _ hq ↦ (hasDerivAt_snd_slice (hq.differentiableAt two_ne_zero)).deriv)

private lemma hasDerivAt_deriv_fst_snd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : ContDiffAt ℝ 2 (Function.uncurry F) (s, t)) :
    HasDerivAt (fun τ ↦ deriv (fun q ↦ F q τ) s)
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (s, t) (0, 1) (1, 0)) t := by
  have hev := (continuousAt_const.prodMk continuousAt_id).eventually (hF.eventually (by norm_num))
  have hg' := (hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
    (hg'.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t)))).congr_of_eventuallyEq
    (hev.mono fun _ hτ ↦ (hasDerivAt_fst_slice (hτ.differentiableAt two_ne_zero)).deriv)

private lemma deriv_swap_of_contDiffAt_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → ℝ → G} {s t : ℝ} (hF : ContDiffAt ℝ 2 (Function.uncurry F) (s, t)) :
    deriv (fun q ↦ deriv (fun τ ↦ F q τ) t) s =
      deriv (fun τ ↦ deriv (fun q ↦ F q τ) s) t := by
  rw [(hasDerivAt_deriv_snd_fst hF).deriv, (hasDerivAt_deriv_fst_snd hF).deriv]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma hasDerivAt_norm_euclid {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hf : HasDerivAt f f' s) (h0 : f s ≠ 0) :
    HasDerivAt (fun q ↦ ‖f q‖) (inner ℝ (f s) f' / ‖f s‖) s := by
  have hsq := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  have heq : (fun q ↦ Real.sqrt (‖f q‖ ^ 2)) = fun q ↦ ‖f q‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hsq
  exact hsq

private lemma inner_deriv_unit_self {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hunit : ∀ᶠ r in nhds s, ‖f r‖ = 1) :
    inner ℝ (deriv f s) (f s) = 0 := by
  have hev : (fun r ↦ inner ℝ (f r) (f r)) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun r hr ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hr, one_pow]
  have h1 := (hf.hasDerivAt.inner ℝ hf.hasDerivAt).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
  have hcomm := real_inner_comm (f s) (deriv f s)
  linarith

private lemma inner_deriv_ortho {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s)
    (horth : ∀ᶠ r in nhds s, inner ℝ (f r) (g r) = 0) :
    inner ℝ (deriv f s) (g s) = -inner ℝ (f s) (deriv g s) := by
  have h1 := (hf.hasDerivAt.inner ℝ hg.hasDerivAt).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq horth)
  linarith

end MixedPartialsHelpers

section TemporalFrenetAndCompatibility

/-- Temporal evolution equations of the moving generalized Frenet frame at `(s, t)`:
`T_t = -λ₁ N₂ + λ₂ N₁`, `N_{1,t} = -λ₂ T + λ₃ N₂`, and `N_{2,t} = λ₁ T - λ₃ N₁`
(`\label{eq:time_T}`–`\label{eq:time_N2}`). -/
def SatisfiesTemporalGeneralizedFrenet (T N₁ N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (lam₁ lam₂ lam₃ : ℝ → ℝ → ℝ) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ T s τ) t = -lam₁ s t • N₂ s t + lam₂ s t • N₁ s t ∧
    deriv (fun τ ↦ N₁ s τ) t = -lam₂ s t • T s t + lam₃ s t • N₂ s t ∧
    deriv (fun τ ↦ N₂ s τ) t = lam₁ s t • T s t - lam₃ s t • N₁ s t

@[simp]
lemma satisfiesTemporalGeneralizedFrenet_iff (T N₁ N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (lam₁ lam₂ lam₃ : ℝ → ℝ → ℝ) (s t : ℝ) :
    SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ s t ↔
      deriv (fun τ ↦ T s τ) t = -lam₁ s t • N₂ s t + lam₂ s t • N₁ s t ∧
        deriv (fun τ ↦ N₁ s τ) t = -lam₂ s t • T s t + lam₃ s t • N₂ s t ∧
        deriv (fun τ ↦ N₂ s τ) t = lam₁ s t • T s t - lam₃ s t • N₁ s t := by rfl

/-- First temporal rotation rate `λ₁(s, t) = -⟨T_t(s, t), N₂(s, t)⟩`. -/
noncomputable def temporalLambda₁ (T N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : ℝ :=
  -inner ℝ (deriv (fun τ ↦ T s τ) t) (N₂ s t)

@[simp]
lemma temporalLambda₁_apply (T N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    temporalLambda₁ T N₂ s t = -inner ℝ (deriv (fun τ ↦ T s τ) t) (N₂ s t) := by rfl

/-- Second temporal rotation rate `λ₂(s, t) = ⟨T_t(s, t), N₁(s, t)⟩`. -/
noncomputable def temporalLambda₂ (T N₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : ℝ :=
  inner ℝ (deriv (fun τ ↦ T s τ) t) (N₁ s t)

@[simp]
lemma temporalLambda₂_apply (T N₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    temporalLambda₂ T N₁ s t = inner ℝ (deriv (fun τ ↦ T s τ) t) (N₁ s t) := by rfl

/-- Third temporal rotation rate `λ₃(s, t) = ⟨N_{1,t}(s, t), N₂(s, t)⟩`. -/
noncomputable def temporalLambda₃ (N₁ N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : ℝ :=
  inner ℝ (deriv (fun τ ↦ N₁ s τ) t) (N₂ s t)

@[simp]
lemma temporalLambda₃_apply (N₁ N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    temporalLambda₃ N₁ N₂ s t = inner ℝ (deriv (fun τ ↦ N₁ s τ) t) (N₂ s t) := by rfl

variable {X T N₁ N₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
  {u v κ₁ κ₂ ω lam₁ lam₂ lam₃ : ℝ → ℝ → ℝ} {s t : ℝ}

private lemma differentiableAt_L_T_t
    (hX_st : DifferentiableAt ℝ (fun τ ↦ deriv (fun q ↦ X q τ) s) t)
    (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
      (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s) :
    DifferentiableAt ℝ (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t ∧
      DifferentiableAt ℝ (fun τ ↦ T s τ) t := by
  have hf := hframe.self_of_nhds
  have hL : DifferentiableAt ℝ (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t :=
    (hasDerivAt_norm_euclid hX_st.hasDerivAt hf.deriv_ne_zero).differentiableAt
  have hT_ev : (fun τ ↦ T s τ) =ᶠ[nhds t]
      fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖⁻¹ • deriv (fun q ↦ X q τ) s :=
    hframe.mono fun τ hτ ↦ by
      change T s τ = _; rw [hτ.T_eq_curveTangent, InnerProductGeometry.curveTangent_def]
  exact ⟨hL, (((hL.hasDerivAt.inv hf.norm_deriv_ne_zero).smul
    hX_st.hasDerivAt).congr_of_eventuallyEq hT_ev).differentiableAt⟩

/-- Any time-differentiable generalized Frenet frame automatically satisfies
`SatisfiesTemporalGeneralizedFrenet` with `(temporalLambda₁, temporalLambda₂, temporalLambda₃)`. -/
theorem satisfiesTemporalGeneralizedFrenet_canonical
    (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
      (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s)
    (hT : DifferentiableAt ℝ (fun τ ↦ T s τ) t) (hN₁ : DifferentiableAt ℝ (fun τ ↦ N₁ s τ) t) :
    SatisfiesTemporalGeneralizedFrenet T N₁ N₂
      (temporalLambda₁ T N₂) (temporalLambda₂ T N₁) (temporalLambda₃ N₁ N₂) s t := by
  have hf := hframe.self_of_nhds
  have hN₂ : DifferentiableAt ℝ (fun τ ↦ N₂ s τ) t :=
    ((hasDerivAt_vec3Cross hT.hasDerivAt hN₁.hasDerivAt).congr_of_eventuallyEq
      (hframe.mono fun _ hτ ↦ hτ.N₂_eq_vec3Cross)).differentiableAt
  have hdTT := inner_deriv_unit_self hT (hframe.mono fun _ hτ ↦ hτ.norm_T)
  have hdN₁N₁ := inner_deriv_unit_self hN₁ (hframe.mono fun _ hτ ↦ hτ.norm_N₁)
  have hdN₂N₂ := inner_deriv_unit_self hN₂ (hframe.mono fun _ hτ ↦ hτ.norm_N₂)
  have hdN₁T : inner ℝ (deriv (fun τ ↦ N₁ s τ) t) (T s t) =
      -inner ℝ (deriv (fun τ ↦ T s τ) t) (N₁ s t) := by
    rw [inner_deriv_ortho hN₁ hT (hframe.mono fun _ hτ ↦ hτ.inner_N₁_T), real_inner_comm]
  have hdN₂T : inner ℝ (deriv (fun τ ↦ N₂ s τ) t) (T s t) =
      -inner ℝ (deriv (fun τ ↦ T s τ) t) (N₂ s t) := by
    rw [inner_deriv_ortho hN₂ hT (hframe.mono fun _ hτ ↦ hτ.inner_N₂_T), real_inner_comm]
  have hdN₂N₁ : inner ℝ (deriv (fun τ ↦ N₂ s τ) t) (N₁ s t) =
      -inner ℝ (deriv (fun τ ↦ N₁ s τ) t) (N₂ s t) := by
    rw [inner_deriv_ortho hN₂ hN₁ (hframe.mono fun _ hτ ↦ hτ.inner_N₂_N₁), real_inner_comm]
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hf.basis_expansion (deriv (fun τ ↦ T s τ) t)]
    rw [hdTT, zero_smul, zero_add, temporalLambda₁_apply, temporalLambda₂_apply]
    ext i; simp [add_comm]
  · conv_lhs => rw [hf.basis_expansion (deriv (fun τ ↦ N₁ s τ) t)]
    rw [hdN₁N₁, zero_smul, add_zero, hdN₁T, temporalLambda₂_apply, temporalLambda₃_apply, neg_smul]
  · conv_lhs => rw [hf.basis_expansion (deriv (fun τ ↦ N₂ s τ) t)]
    rw [hdN₂N₂, zero_smul, add_zero, hdN₂T, hdN₂N₁, temporalLambda₁_apply, temporalLambda₃_apply]
    ext i; simp [sub_eq_add_neg]

/-- Spatial `s`-derivative of the normal velocity `X_t = u N₁ + v N₂`:
`∂_s (X_t) = L (-u κ₁ + v κ₂) T + (u_s - L ω v) N₁ + (v_s + L ω u) N₂` (`\label{eq:xst_eq}`). -/
theorem deriv_s_frame_velocity
    (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
    (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
    (hN₁ : DifferentiableAt ℝ (fun q ↦ N₁ q t) s) (hN₂ : DifferentiableAt ℝ (fun q ↦ N₂ q t) s)
    (hspatial : SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q t) (fun q ↦ T q t)
      (fun q ↦ N₁ q t) (fun q ↦ N₂ q t) (fun q ↦ κ₁ q t) (fun q ↦ κ₂ q t) (fun q ↦ ω q t) s) :
    deriv (fun q ↦ deriv (fun τ ↦ X q τ) t) s =
      (‖deriv (fun q ↦ X q t) s‖ * (-u s t * κ₁ s t + v s t * κ₂ s t)) • T s t +
        (deriv (fun q ↦ u q t) s - ‖deriv (fun q ↦ X q t) s‖ * ω s t * v s t) • N₁ s t +
        (deriv (fun q ↦ v q t) s + ‖deriv (fun q ↦ X q t) s‖ * ω s t * u s t) • N₂ s t := by
  obtain ⟨_, hspN₁, hspN₂⟩ := (satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hspatial
  have hd := (((hu.hasDerivAt.smul hN₁.hasDerivAt).add
    (hv.hasDerivAt.smul hN₂.hasDerivAt)).congr_of_eventuallyEq hXt).deriv
  rw [hd, hspN₁, hspN₂]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Temporal `t`-derivative of `X_s = L T`:
`∂_t (X_s) = L_t T + (λ₂ L) N₁ - (λ₁ L) N₂` (`\label{eq:xst_frenet}`). -/
theorem deriv_t_tangent_scaled
    (hX_st : DifferentiableAt ℝ (fun τ ↦ deriv (fun q ↦ X q τ) s) t)
    (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
      (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s)
    (htemp : SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ s t) :
    deriv (fun τ ↦ deriv (fun q ↦ X q τ) s) t =
      deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t • T s t +
        (lam₂ s t * ‖deriv (fun q ↦ X q t) s‖) • N₁ s t -
        (lam₁ s t * ‖deriv (fun q ↦ X q t) s‖) • N₂ s t := by
  obtain ⟨hL_diff, hT_diff⟩ := differentiableAt_L_T_t hX_st hframe
  have hd := ((hL_diff.hasDerivAt.smul hT_diff.hasDerivAt).congr_of_eventuallyEq
    (hframe.mono fun _ hτ ↦ hτ.deriv_eq_norm_smul_T)).deriv
  rw [hd, htemp.1]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

section XCompatibility

variable (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
  (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
    (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s)
  (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
  (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
  (hN₁ : DifferentiableAt ℝ (fun q ↦ N₁ q t) s) (hN₂ : DifferentiableAt ℝ (fun q ↦ N₂ q t) s)
  (hspatial : SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q t) (fun q ↦ T q t)
    (fun q ↦ N₁ q t) (fun q ↦ N₂ q t) (fun q ↦ κ₁ q t) (fun q ↦ κ₂ q t) (fun q ↦ ω q t) s)
  (htemp : SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ s t)

include hX hframe hXt hu hv hN₁ hN₂ hspatial htemp

private lemma deriv_X_compat_triple :
    deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t =
        ‖deriv (fun q ↦ X q t) s‖ * (-u s t * κ₁ s t + v s t * κ₂ s t) ∧
      lam₁ s t = -deriv (fun q ↦ v q t) s / ‖deriv (fun q ↦ X q t) s‖ - ω s t * u s t ∧
      lam₂ s t = deriv (fun q ↦ u q t) s / ‖deriv (fun q ↦ X q t) s‖ - ω s t * v s t := by
  have hf := hframe.self_of_nhds
  have hswap := deriv_swap_of_contDiffAt_two hX
  rw [deriv_s_frame_velocity hXt hu hv hN₁ hN₂ hspatial,
    deriv_t_tangent_scaled (hasDerivAt_deriv_fst_snd hX).differentiableAt hframe htemp] at hswap
  have hpT := congrArg (fun w ↦ inner ℝ w (T s t)) hswap
  have hpN₁ := congrArg (fun w ↦ inner ℝ w (N₁ s t)) hswap
  have hpN₂ := congrArg (fun w ↦ inner ℝ w (N₂ s t)) hswap
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hf.norm_T, hf.norm_N₁, hf.norm_N₂, hf.inner_T_N₁, hf.inner_N₁_T, hf.inner_T_N₂,
    hf.inner_N₂_T, hf.inner_N₁_N₂, hf.inner_N₂_N₁, one_pow, mul_one, mul_zero, add_zero,
    zero_add, sub_zero] at hpT hpN₁ hpN₂
  have hL := hf.norm_deriv_ne_zero
  exact ⟨hpT.symm, by field_simp [hL]; linarith, by field_simp [hL]; linarith⟩

/-- Evolution equation for the tangent modulus `L = ‖X_s‖`:
`L_t = L (-u κ₁ + v κ₂)` (`\label{eq:L_t}`). -/
theorem deriv_L_t_eq :
    deriv (fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖) t =
      ‖deriv (fun q ↦ X q t) s‖ * (-u s t * κ₁ s t + v s t * κ₂ s t) :=
  (deriv_X_compat_triple hX hframe hXt hu hv hN₁ hN₂ hspatial htemp).1

/-- Compatibility expression for the first temporal rotation coefficient:
`λ₁ = -v_s / L - ω u` (`\label{eq:lambda_1}`). -/
theorem lambda₁_eq :
    lam₁ s t = -deriv (fun q ↦ v q t) s / ‖deriv (fun q ↦ X q t) s‖ - ω s t * u s t :=
  (deriv_X_compat_triple hX hframe hXt hu hv hN₁ hN₂ hspatial htemp).2.1

/-- Compatibility expression for the second temporal rotation coefficient:
`λ₂ = u_s / L - ω v` (`\label{eq:lambda_2}`). -/
theorem lambda₂_eq :
    lam₂ s t = deriv (fun q ↦ u q t) s / ‖deriv (fun q ↦ X q t) s‖ - ω s t * v s t :=
  (deriv_X_compat_triple hX hframe hXt hu hv hN₁ hN₂ hspatial htemp).2.2

end XCompatibility

section TCompatibility

variable (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
  (hT : ContDiffAt ℝ 2 (Function.uncurry T) (s, t))
  (hN₁ : ContDiffAt ℝ 1 (Function.uncurry N₁) (s, t))
  (hN₂ : ContDiffAt ℝ 1 (Function.uncurry N₂) (s, t))
  (hu : ContDiffAt ℝ 2 (fun q ↦ u q t) s) (hv : ContDiffAt ℝ 2 (fun q ↦ v q t) s)
  (hω_s : DifferentiableAt ℝ (fun q ↦ ω q t) s)
  (hframe : ∀ᶠ p in nhds (s, t), IsGeneralizedFrenetFrame (fun q ↦ X q p.2) (fun q ↦ T q p.2)
    (fun q ↦ N₁ q p.2) (fun q ↦ N₂ q p.2) p.1)
  (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
  (hspatial : ∀ᶠ p in nhds (s, t), SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q p.2)
    (fun q ↦ T q p.2) (fun q ↦ N₁ q p.2) (fun q ↦ N₂ q p.2) (fun q ↦ κ₁ q p.2)
    (fun q ↦ κ₂ q p.2) (fun q ↦ ω q p.2) p.1)
  (htemp : ∀ᶠ q in nhds s, SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ q t)

include hX hT hN₁ hN₂ hu hv hω_s hframe hXt hspatial htemp

private lemma deriv_T_compat_pair :
    deriv (fun τ ↦ κ₁ s τ) t =
        (deriv (fun q ↦ deriv (fun r ↦ u r t) q / ‖deriv (fun r ↦ X r t) q‖) s -
          (deriv (fun q ↦ ω q t) s * v s t + 2 * ω s t * deriv (fun q ↦ v q t) s)) /
          ‖deriv (fun q ↦ X q t) s‖ -
          ω s t ^ 2 * u s t + κ₁ s t * (u s t * κ₁ s t - v s t * κ₂ s t) -
          lam₃ s t * κ₂ s t ∧
      deriv (fun τ ↦ κ₂ s τ) t =
        -deriv (fun q ↦ deriv (fun r ↦ v r t) q / ‖deriv (fun r ↦ X r t) q‖) s /
          ‖deriv (fun q ↦ X q t) s‖ -
          (deriv (fun q ↦ ω q t) s * u s t + 2 * ω s t * deriv (fun q ↦ u q t) s) /
          ‖deriv (fun q ↦ X q t) s‖ +
          ω s t ^ 2 * v s t + κ₂ s t * (u s t * κ₁ s t - v s t * κ₂ s t) +
          lam₃ s t * κ₁ s t := by
  have hf := hframe.self_of_nhds
  have hfs := hspatial.self_of_nhds
  obtain ⟨_, hfsN₁, hfsN₂⟩ := (satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hfs
  have hft := htemp.self_of_nhds
  have hcont_snd : ContinuousAt (fun τ : ℝ ↦ (s, τ)) t := continuousAt_const.prodMk continuousAt_id
  have hcont_fst : ContinuousAt (fun q : ℝ ↦ (q, t)) s := continuousAt_id.prodMk continuousAt_const
  have hframe_t := hcont_snd.eventually hframe
  have hspatial_t := hcont_snd.eventually hspatial
  have hN₁_s := (hasDerivAt_fst_slice (hN₁.differentiableAt one_ne_zero)).differentiableAt
  have hN₂_s := (hasDerivAt_fst_slice (hN₂.differentiableAt one_ne_zero)).differentiableAt
  have hN₁_t := (hasDerivAt_snd_slice (hN₁.differentiableAt one_ne_zero)).differentiableAt
  have hN₂_t := (hasDerivAt_snd_slice (hN₂.differentiableAt one_ne_zero)).differentiableAt
  have hL_diff_t := (differentiableAt_L_T_t (hasDerivAt_deriv_fst_snd hX).differentiableAt
    hframe_t).1
  have hTs_diff_t := (hasDerivAt_deriv_fst_snd hT).differentiableAt
  have hκ₁_ev : (fun τ ↦ κ₁ s τ) =ᶠ[nhds t]
      fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖⁻¹ * inner ℝ (deriv (fun q ↦ T q τ) s) (N₁ s τ) := by
    filter_upwards [hframe_t, hspatial_t] with τ hfr hsp
    have hproj := congrArg (fun w ↦ inner ℝ w (N₁ s τ))
      ((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hsp).1
    simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hfr.norm_N₁,
      hfr.inner_N₂_N₁, one_pow, mul_one, mul_zero, sub_zero] at hproj
    rw [hproj]; field_simp [hfr.norm_deriv_ne_zero]
  have hκ₂_ev : (fun τ ↦ κ₂ s τ) =ᶠ[nhds t]
      fun τ ↦ -‖deriv (fun q ↦ X q τ) s‖⁻¹ * inner ℝ (deriv (fun q ↦ T q τ) s) (N₂ s τ) := by
    filter_upwards [hframe_t, hspatial_t] with τ hfr hsp
    have hproj := congrArg (fun w ↦ inner ℝ w (N₂ s τ))
      ((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hsp).1
    simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hfr.norm_N₂,
      hfr.inner_N₁_N₂, one_pow, mul_one, mul_zero, zero_sub] at hproj
    rw [hproj]; field_simp [hfr.norm_deriv_ne_zero]
  have hκ₁_diff_t := (((hL_diff_t.hasDerivAt.inv hf.norm_deriv_ne_zero).mul
    (hTs_diff_t.hasDerivAt.inner ℝ hN₁_t.hasDerivAt)).congr_of_eventuallyEq hκ₁_ev).differentiableAt
  have hκ₂_diff_t := ((((hL_diff_t.hasDerivAt.inv hf.norm_deriv_ne_zero).neg).mul
    (hTs_diff_t.hasDerivAt.inner ℝ hN₂_t.hasDerivAt)).congr_of_eventuallyEq hκ₂_ev).differentiableAt
  have hTs_ev : (fun τ ↦ deriv (fun q ↦ T q τ) s) =ᶠ[nhds t]
      fun τ ↦ (‖deriv (fun q ↦ X q τ) s‖ * κ₁ s τ) • N₁ s τ -
        (‖deriv (fun q ↦ X q τ) s‖ * κ₂ s τ) • N₂ s τ :=
    hspatial_t.mono fun τ hsp ↦ by
      change deriv (fun q ↦ T q τ) s = _
      rw [((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hsp).1, smul_sub,
        smul_smul, smul_smul]
  have hd_t_Ts := ((((hL_diff_t.hasDerivAt.mul hκ₁_diff_t.hasDerivAt).smul hN₁_t.hasDerivAt).sub
    ((hL_diff_t.hasDerivAt.mul hκ₂_diff_t.hasDerivAt).smul hN₂_t.hasDerivAt)).congr_of_eventuallyEq
    hTs_ev).deriv
  have hX_s2 : ContDiffAt ℝ 2 (fun q ↦ X q t) s :=
    hX.comp s (contDiffAt_id.prodMk contDiffAt_const)
  have hL_diff_s := (hasDerivAt_norm_euclid
    ((hX_s2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    hf.deriv_ne_zero).differentiableAt
  have hu_div_diff := ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).div
    hL_diff_s hf.norm_deriv_ne_zero
  have hv_div_diff := ((hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).div
    hL_diff_s hf.norm_deriv_ne_zero
  have hlam_ev : ∀ᶠ q in nhds s,
      lam₁ q t = -deriv (fun r ↦ v r t) q / ‖deriv (fun r ↦ X r t) q‖ - ω q t * u q t ∧
        lam₂ q t = deriv (fun r ↦ u r t) q / ‖deriv (fun r ↦ X r t) q‖ - ω q t * v q t := by
    obtain ⟨U, hU_sub, hU_open, hsU⟩ := mem_nhds_iff.mp ((hX.eventually (by norm_num)).and
      ((hN₁.eventually (by norm_num)).and ((hN₂.eventually (by norm_num)).and
        (hframe.and hspatial))))
    obtain ⟨W, hW_sub, hW_open, hsW⟩ := mem_nhds_iff.mp
      (hXt.and ((hu.eventually (by norm_num)).and ((hv.eventually (by norm_num)).and htemp)))
    filter_upwards [hcont_fst.eventually (hU_open.mem_nhds hsU),
      hW_open.mem_nhds hsW] with q hqU hqW
    obtain ⟨hXq, hN₁q, hN₂q, _, hspq⟩ := hU_sub hqU
    obtain ⟨_, huq, hvq, htempq⟩ := hW_sub hqW
    have hfr_q := (continuousAt_const.prodMk continuousAt_id).eventually
      (Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun p hp ↦ (hU_sub hp).2.2.2.1)
    have hXt_q := Filter.eventually_of_mem (hW_open.mem_nhds hqW) fun r hr ↦ (hW_sub hr).1
    exact (deriv_X_compat_triple hXq hfr_q hXt_q (huq.differentiableAt two_ne_zero)
      (hvq.differentiableAt two_ne_zero)
      (hasDerivAt_fst_slice (hN₁q.differentiableAt one_ne_zero)).differentiableAt
      (hasDerivAt_fst_slice (hN₂q.differentiableAt one_ne_zero)).differentiableAt hspq htempq).2
  have hlam₁_has : HasDerivAt (fun q ↦ lam₁ q t)
      (-deriv (fun q ↦ deriv (fun r ↦ v r t) q / ‖deriv (fun r ↦ X r t) q‖) s -
        (deriv (fun q ↦ ω q t) s * u s t + ω s t * deriv (fun q ↦ u q t) s)) s :=
    (hv_div_diff.hasDerivAt.neg.sub (hω_s.hasDerivAt.mul
      (hu.differentiableAt two_ne_zero).hasDerivAt)).congr_of_eventuallyEq
      (hlam_ev.mono fun q h ↦ by dsimp; rw [h.1, neg_div])
  have hlam₂_has : HasDerivAt (fun q ↦ lam₂ q t)
      (deriv (fun q ↦ deriv (fun r ↦ u r t) q / ‖deriv (fun r ↦ X r t) q‖) s -
        (deriv (fun q ↦ ω q t) s * v s t + ω s t * deriv (fun q ↦ v q t) s)) s :=
    (hu_div_diff.hasDerivAt.sub (hω_s.hasDerivAt.mul
      (hv.differentiableAt two_ne_zero).hasDerivAt)).congr_of_eventuallyEq
      (hlam_ev.mono fun _ h ↦ h.2)
  have hd_s_Tt := (((hlam₁_has.neg.smul hN₂_s.hasDerivAt).add
    (hlam₂_has.smul hN₁_s.hasDerivAt)).congr_of_eventuallyEq (htemp.mono fun _ h ↦ h.1)).deriv
  have hLt := deriv_L_t_eq hX hframe_t hXt (hu.differentiableAt two_ne_zero)
    (hv.differentiableAt two_ne_zero) hN₁_s hN₂_s hfs hft
  have hswap := deriv_swap_of_contDiffAt_two hT
  rw [hd_s_Tt, hd_t_Ts, hfsN₁, hfsN₂, hft.2.1, hft.2.2] at hswap
  have hproj1 := congrArg (fun w ↦ inner ℝ w (N₁ s t)) hswap
  have hproj2 := congrArg (fun w ↦ inner ℝ w (N₂ s t)) hswap
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hf.norm_N₁, hf.norm_N₂, hf.inner_T_N₁, hf.inner_T_N₂, hf.inner_N₁_N₂, hf.inner_N₂_N₁,
    one_pow, mul_one, mul_zero, add_zero, zero_add, sub_zero, Pi.neg_apply,
    Pi.mul_apply] at hproj1 hproj2
  rw [hLt, hlam_ev.self_of_nhds.1] at hproj1
  rw [hLt, hlam_ev.self_of_nhds.2] at hproj2
  have hL := hf.norm_deriv_ne_zero
  exact ⟨by field_simp [hL] at hproj1 ⊢; linarith, by field_simp [hL] at hproj2 ⊢; linarith⟩

/-- Evolution equation for the first generalized curvature `κ₁` (`\label{eq:kappa_1_t}`). -/
theorem deriv_kappa₁_t_eq :
    deriv (fun τ ↦ κ₁ s τ) t =
      (deriv (fun q ↦ deriv (fun r ↦ u r t) q / ‖deriv (fun r ↦ X r t) q‖) s -
        (deriv (fun q ↦ ω q t) s * v s t + 2 * ω s t * deriv (fun q ↦ v q t) s)) /
        ‖deriv (fun q ↦ X q t) s‖ -
        ω s t ^ 2 * u s t + κ₁ s t * (u s t * κ₁ s t - v s t * κ₂ s t) -
        lam₃ s t * κ₂ s t :=
  (deriv_T_compat_pair hX hT hN₁ hN₂ hu hv hω_s hframe hXt hspatial htemp).1

/-- Evolution equation for the second generalized curvature `κ₂` (`\label{eq:kappa_2_t}`). -/
theorem deriv_kappa₂_t_eq :
    deriv (fun τ ↦ κ₂ s τ) t =
      -deriv (fun q ↦ deriv (fun r ↦ v r t) q / ‖deriv (fun r ↦ X r t) q‖) s /
        ‖deriv (fun q ↦ X q t) s‖ -
        (deriv (fun q ↦ ω q t) s * u s t + 2 * ω s t * deriv (fun q ↦ u q t) s) /
        ‖deriv (fun q ↦ X q t) s‖ +
        ω s t ^ 2 * v s t + κ₂ s t * (u s t * κ₁ s t - v s t * κ₂ s t) +
        lam₃ s t * κ₁ s t :=
  (deriv_T_compat_pair hX hT hN₁ hN₂ hu hv hω_s hframe hXt hspatial htemp).2

end TCompatibility

/-- Evolution equation `x_{1,t} = u n₁ + v n₂` for the first coordinate of `X`
(`\label{eq:x_t}`). -/
theorem deriv_x1_t_eq (hX_t : DifferentiableAt ℝ (fun τ ↦ X s τ) t)
    (hXt : deriv (fun τ ↦ X s τ) t = u s t • N₁ s t + v s t • N₂ s t) :
    deriv (fun τ ↦ X s τ 0) t = u s t * N₁ s t 0 + v s t * N₂ s t 0 := by
  rw [← deriv_vec3_apply hX_t 0, hXt]; simp

/-- Evolution equation `n_{1,t} = -(u_s / L - ω v) (x_{1,s} / L) + λ₃ n₂` for the first coordinate
of `N₁` (`\label{eq:n_1_t}`). -/
theorem deriv_n1_t_eq (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
      (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s)
    (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
    (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
    (hN₁_s : DifferentiableAt ℝ (fun q ↦ N₁ q t) s) (hN₂_s : DifferentiableAt ℝ (fun q ↦ N₂ q t) s)
    (hN₁_t : DifferentiableAt ℝ (fun τ ↦ N₁ s τ) t)
    (hspatial : SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q t) (fun q ↦ T q t)
      (fun q ↦ N₁ q t) (fun q ↦ N₂ q t) (fun q ↦ κ₁ q t) (fun q ↦ κ₂ q t) (fun q ↦ ω q t) s)
    (htemp : SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ s t) :
    deriv (fun τ ↦ N₁ s τ 0) t =
      -(deriv (fun q ↦ u q t) s / ‖deriv (fun q ↦ X q t) s‖ - ω s t * v s t) *
        (deriv (fun q ↦ X q t 0) s / ‖deriv (fun q ↦ X q t) s‖) + lam₃ s t * N₂ s t 0 := by
  have hX_s := (hasDerivAt_fst_slice (hX.differentiableAt two_ne_zero)).differentiableAt
  rw [← deriv_vec3_apply hN₁_t 0, htemp.2.1, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, lambda₂_eq hX hframe hXt hu hv hN₁_s hN₂_s hspatial htemp,
    hframe.self_of_nhds.apply_zero_T hX_s]

/-- Evolution equation `n_{2,t} = -(v_s / L + ω u) (x_{1,s} / L) - λ₃ n₁` for the first coordinate
of `N₂` (`\label{eq:n_2_t}`). -/
theorem deriv_n2_t_eq (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hframe : ∀ᶠ τ in nhds t, IsGeneralizedFrenetFrame (fun q ↦ X q τ) (fun q ↦ T q τ)
      (fun q ↦ N₁ q τ) (fun q ↦ N₂ q τ) s)
    (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
    (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
    (hN₁_s : DifferentiableAt ℝ (fun q ↦ N₁ q t) s) (hN₂_s : DifferentiableAt ℝ (fun q ↦ N₂ q t) s)
    (hN₂_t : DifferentiableAt ℝ (fun τ ↦ N₂ s τ) t)
    (hspatial : SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q t) (fun q ↦ T q t)
      (fun q ↦ N₁ q t) (fun q ↦ N₂ q t) (fun q ↦ κ₁ q t) (fun q ↦ κ₂ q t) (fun q ↦ ω q t) s)
    (htemp : SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ s t) :
    deriv (fun τ ↦ N₂ s τ 0) t =
      -(deriv (fun q ↦ v q t) s / ‖deriv (fun q ↦ X q t) s‖ + ω s t * u s t) *
        (deriv (fun q ↦ X q t 0) s / ‖deriv (fun q ↦ X q t) s‖) - lam₃ s t * N₁ s t 0 := by
  have hX_s := (hasDerivAt_fst_slice (hX.differentiableAt two_ne_zero)).differentiableAt
  rw [← deriv_vec3_apply hN₂_t 0, htemp.2.2, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, lambda₁_eq hX hframe hXt hu hv hN₁_s hN₂_s hspatial htemp,
    hframe.self_of_nhds.apply_zero_T hX_s]
  ring

/-- Repaired compatibility differential equation for `ω_t`, retaining the commutator contribution
`[∂_t, ∂_q] = -(L_t / L) ∂_q` that doubles the `ω (u κ₁ - v κ₂)` term (`\label{eq:omega_t}`). -/
theorem deriv_omega_t_eq (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hN₁ : ContDiffAt ℝ 2 (Function.uncurry N₁) (s, t))
    (hN₂ : ContDiffAt ℝ 1 (Function.uncurry N₂) (s, t))
    (hu : DifferentiableAt ℝ (fun q ↦ u q t) s) (hv : DifferentiableAt ℝ (fun q ↦ v q t) s)
    (hframe : ∀ᶠ p in nhds (s, t), IsGeneralizedFrenetFrame (fun q ↦ X q p.2) (fun q ↦ T q p.2)
      (fun q ↦ N₁ q p.2) (fun q ↦ N₂ q p.2) p.1)
    (hXt : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = u q t • N₁ q t + v q t • N₂ q t)
    (hspatial : ∀ᶠ p in nhds (s, t), SatisfiesSpatialGeneralizedFrenet (fun q ↦ X q p.2)
      (fun q ↦ T q p.2) (fun q ↦ N₁ q p.2) (fun q ↦ N₂ q p.2) (fun q ↦ κ₁ q p.2)
      (fun q ↦ κ₂ q p.2) (fun q ↦ ω q p.2) p.1)
    (htemp : ∀ᶠ q in nhds s, SatisfiesTemporalGeneralizedFrenet T N₁ N₂ lam₁ lam₂ lam₃ q t) :
    deriv (fun τ ↦ ω s τ) t =
      (deriv (fun q ↦ u q t) s * κ₂ s t + deriv (fun q ↦ v q t) s * κ₁ s t +
        deriv (fun q ↦ lam₃ q t) s) / ‖deriv (fun q ↦ X q t) s‖ +
        2 * ω s t * (u s t * κ₁ s t - v s t * κ₂ s t) := by
  have hf := hframe.self_of_nhds
  have hfs := hspatial.self_of_nhds
  obtain ⟨hfsT, _, hfsN₂⟩ := (satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hfs
  have hft := htemp.self_of_nhds
  have hcont_snd : ContinuousAt (fun τ : ℝ ↦ (s, τ)) t := continuousAt_const.prodMk continuousAt_id
  have hcont_fst : ContinuousAt (fun q : ℝ ↦ (q, t)) s := continuousAt_id.prodMk continuousAt_const
  have hframe_t := hcont_snd.eventually hframe
  have hspatial_t := hcont_snd.eventually hspatial
  have hframe_s := hcont_fst.eventually hframe
  have hN₁_s := (hasDerivAt_fst_slice (hN₁.differentiableAt two_ne_zero)).differentiableAt
  have hN₂_s := (hasDerivAt_fst_slice (hN₂.differentiableAt one_ne_zero)).differentiableAt
  have hN₂_t := (hasDerivAt_snd_slice (hN₂.differentiableAt one_ne_zero)).differentiableAt
  obtain ⟨hL_diff_t, hT_diff_t⟩ := differentiableAt_L_T_t
    (hasDerivAt_deriv_fst_snd hX).differentiableAt hframe_t
  have hX_s2 : ContDiffAt ℝ 2 (fun q ↦ X q t) s :=
    hX.comp s (contDiffAt_id.prodMk contDiffAt_const)
  have hT_diff_s := ((InnerProductGeometry.hasDerivAt_curveTangent_eq_curveNormalAccel hX_s2
    hf.deriv_ne_zero).congr_of_eventuallyEq
    (hframe_s.mono fun q hq ↦ hq.T_eq_curveTangent)).differentiableAt
  have hN₁s_diff_t := (hasDerivAt_deriv_fst_snd hN₁).differentiableAt
  have hN₁t_diff_s := (hasDerivAt_deriv_snd_fst hN₁).differentiableAt
  have hκ₁_ev : (fun τ ↦ κ₁ s τ) =ᶠ[nhds t]
      fun τ ↦ -‖deriv (fun q ↦ X q τ) s‖⁻¹ * inner ℝ (deriv (fun q ↦ N₁ q τ) s) (T s τ) := by
    filter_upwards [hframe_t, hspatial_t] with τ hfr hsp
    have hproj := congrArg (fun w ↦ inner ℝ w (T s τ))
      ((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hsp).2.1
    simp only [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hfr.norm_T,
      hfr.inner_N₂_T, one_pow, mul_one, mul_zero, add_zero] at hproj
    rw [hproj]; field_simp [hfr.norm_deriv_ne_zero]
  have hω_ev : (fun τ ↦ ω s τ) =ᶠ[nhds t]
      fun τ ↦ ‖deriv (fun q ↦ X q τ) s‖⁻¹ * inner ℝ (deriv (fun q ↦ N₁ q τ) s) (N₂ s τ) := by
    filter_upwards [hframe_t, hspatial_t] with τ hfr hsp
    have hproj := congrArg (fun w ↦ inner ℝ w (N₂ s τ))
      ((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hsp).2.1
    simp only [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hfr.norm_N₂,
      hfr.inner_T_N₂, one_pow, mul_one, mul_zero, zero_add] at hproj
    rw [hproj]; field_simp [hfr.norm_deriv_ne_zero]
  have hκ₁_diff_t := ((((hL_diff_t.hasDerivAt.inv hf.norm_deriv_ne_zero).neg).mul
    (hN₁s_diff_t.hasDerivAt.inner ℝ hT_diff_t.hasDerivAt)).congr_of_eventuallyEq
    hκ₁_ev).differentiableAt
  have hω_diff_t := (((hL_diff_t.hasDerivAt.inv hf.norm_deriv_ne_zero).mul
    (hN₁s_diff_t.hasDerivAt.inner ℝ hN₂_t.hasDerivAt)).congr_of_eventuallyEq
    hω_ev).differentiableAt
  have hN₁s_ev : (fun τ ↦ deriv (fun q ↦ N₁ q τ) s) =ᶠ[nhds t]
      fun τ ↦ -(‖deriv (fun q ↦ X q τ) s‖ * κ₁ s τ) • T s τ +
        (‖deriv (fun q ↦ X q τ) s‖ * ω s τ) • N₂ s τ :=
    hspatial_t.mono fun τ hsp ↦ by
      change deriv (fun q ↦ N₁ q τ) s = _
      rw [((satisfiesSpatialGeneralizedFrenet_iff _ _ _ _ _ _ _ _).mp hsp).2.1]; ext i; simp; ring
  have hd_t_N₁s := (((((hL_diff_t.hasDerivAt.mul hκ₁_diff_t.hasDerivAt).neg).smul
    hT_diff_t.hasDerivAt).add ((hL_diff_t.hasDerivAt.mul hω_diff_t.hasDerivAt).smul
    hN₂_t.hasDerivAt)).congr_of_eventuallyEq hN₁s_ev).deriv
  have hlam₂_ev_s : (fun q ↦ lam₂ q t) =ᶠ[nhds s]
      fun q ↦ -inner ℝ (deriv (fun τ ↦ N₁ q τ) t) (T q t) := by
    filter_upwards [hframe_s, htemp] with q hfr htp
    have hproj := congrArg (fun w ↦ inner ℝ w (T q t)) htp.2.1
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hfr.norm_T,
      hfr.inner_N₂_T, one_pow, mul_one, mul_zero, add_zero] at hproj
    linarith
  have hlam₃_ev_s : (fun q ↦ lam₃ q t) =ᶠ[nhds s]
      fun q ↦ inner ℝ (deriv (fun τ ↦ N₁ q τ) t) (N₂ q t) := by
    filter_upwards [hframe_s, htemp] with q hfr htp
    have hproj := congrArg (fun w ↦ inner ℝ w (N₂ q t)) htp.2.1
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hfr.norm_N₂,
      hfr.inner_T_N₂, one_pow, mul_one, mul_zero, zero_add] at hproj
    exact hproj.symm
  have hlam₂_diff_s := (((hN₁t_diff_s.hasDerivAt.inner ℝ hT_diff_s.hasDerivAt).neg)
    |>.congr_of_eventuallyEq hlam₂_ev_s).differentiableAt
  have hlam₃_diff_s := ((hN₁t_diff_s.hasDerivAt.inner ℝ hN₂_s.hasDerivAt)
    |>.congr_of_eventuallyEq hlam₃_ev_s).differentiableAt
  have hd_s_N₁t := (((hlam₂_diff_s.hasDerivAt.neg.smul hT_diff_s.hasDerivAt).add
    (hlam₃_diff_s.hasDerivAt.smul hN₂_s.hasDerivAt)).congr_of_eventuallyEq
    (htemp.mono fun _ h ↦ h.2.1)).deriv
  obtain ⟨hLt, hlam₁_val, hlam₂_val⟩ := deriv_X_compat_triple hX hframe_t hXt hu hv hN₁_s hN₂_s hfs
    hft
  have hswap := deriv_swap_of_contDiffAt_two hN₁
  rw [hd_s_N₁t, hd_t_N₁s, hfsT, hfsN₂, hft.1, hft.2.2] at hswap
  have hproj := congrArg (fun w ↦ inner ℝ w (N₂ s t)) hswap
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hf.norm_N₂, hf.inner_T_N₂, hf.inner_N₁_N₂, one_pow, mul_one, mul_zero, add_zero, zero_add,
    sub_zero, Pi.neg_apply, Pi.mul_apply] at hproj
  rw [hLt, hlam₁_val, hlam₂_val] at hproj
  have hL := hf.norm_deriv_ne_zero
  field_simp [hL] at hproj ⊢
  linarith

end TemporalFrenetAndCompatibility

end Papers.arxiv_2305_08613

end
