module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joar Axås, George Haller, "Model reduction
   for nonlinearizable dynamics via delay-embedded spectral submanifolds", arXiv:2301.04560
   (v1), https://arxiv.org/abs/2301.04560. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.SubmanifoldChart
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2301_04560.Defs
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.LiouvilleFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Dynamics.Flow.RestPoint
import TauCeti.Dynamics.Flow.Variational

/-!
# Flow Linearization, Matrix Exponential Conjugation, and Submanifold Charts (`arXiv:2301.04560v1`)

This module establishes the analytical foundations for delay-embedded tangent-space and
linearized-dynamics theorems in Joar Axås and George Haller, *Model reduction for nonlinearizable
dynamics via delay-embedded spectral submanifolds* (`arXiv:2301.04560v1`):

1. **Equilibrium variational formula (`fderiv ℝ (Φ t) 0 = NormedSpace.exp (t • A)`)**:
   - `fderiv_eq_exp_of_hasDerivWithinAt_variational` and `fderiv_eq_exp_of_hasDerivAt_variational`:
     solving the linear variational ODE `X'(s) = A ∘ X(s)` on a convex time domain `J ∋ 0` with
     `X(0) = id` yields `X(t) = exp(t • A)`.
   - `fderiv_flow_zero_eq_exp_of_contDiffOn`, `fderiv_flow_zero_eq_exp_of_contDiff`,
     `fderiv_flowOfLipschitz_zero_eq_exp`, and `exists_local_flow_eq_exp_of_contDiffOn`:
     differentiating a flow `Φ` at an equilibrium `0` where `Dv(0) = A` gives
     `DΦ_t(0) = exp(t • A)`.
2. **Matrix exponential complexification & modal diagonalization**:
   - `toLinearMap_exp_mulVecLin`, `toLinearMap_exp_mulVecLin_complex`, and
     `complexifyLin_exp_mulVecLin`: identifying `NormedSpace.exp (t • M.mulVecLin)` and its
     complexification with matrix exponentials.
   - `complexifyLin_exp_eigenvector`: action of `complexifyLin (exp (t • A))` on a complex
     eigenvector `e` with eigenvalue `λ` as scalar multiplication by `exp (t * λ)`.
   - `modalConjugation_matrix` and `mulVec_col_of_mul_eq_mul_diagonal`: modal coordinate
     conjugation `E⁻¹ A_ℂ E = Λ` and `E⁻¹ exp(t A_ℂ) E = diag(exp(t λ_i))`.
3. **Fréchet derivative of composed operator-vector product**:
   - `hasFDerivAt_clm_apply_of_zero`, `hasFDerivAt_comp_fderiv_of_continuousAt`, and
     `hasFDerivAt_comp_fderiv_of_zero`: if `f(0) = 0`, `Df(0) = B`, and `Ψ` is `C¹` at `0`, then
     `u ↦ DΨ(u)(f(u))` has Fréchet derivative `DΨ(0) ∘ B` at `0`.
4. **Local immersion-to-submanifold chart theorem**:
   - `exists_submanifoldChart_of_injective_fderiv`: a `C^k` map `f : (Fin d → ℝ) → (Fin p → ℝ)`
     (`1 ≤ k`) whose Fréchet derivative at `0` is injective restricts on an open neighborhood `U`
     of `0` to a `Dynamics.SubmanifoldChart k Set.univ (f '' U) d (f 0)` with geometric tangent
     space `LinearMap.range (fderiv ℝ f 0).toLinearMap`.

## Source correspondence

* `delaypaper.tex`:
  - Section 3.1, Eq. (11):
    `modalConjugation_matrix`, `mulVec_col_of_mul_eq_mul_diagonal`.
  - Appendix A.1, Eq. (32) (`DΦ^{jτ}(0) = e^{Λ j τ}`):
    `fderiv_eq_exp_of_hasDerivWithinAt_variational`, `fderiv_flow_zero_eq_exp_of_contDiff`,
    `fderiv_flowOfLipschitz_zero_eq_exp`, `exists_local_flow_eq_exp_of_contDiffOn`,
    `complexifyLin_exp_mulVecLin`, `complexifyLin_exp_eigenvector`.
  - Appendix A.2, Eqs. (36)–(37):
    `hasFDerivAt_comp_fderiv_of_zero`.
-/

public section

namespace Papers.arxiv_2301_04560

open Asymptotics Filter Matrix NormedSpace Set Topology
open scoped NNReal

/-! ### 1. Equilibrium Variational Formula -/

section VariationalEquilibrium

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Solving the operator variational ODE `X'(s) = A ∘ X(s)` on a convex time domain `J ∋ 0` with
`X(0) = id` gives `X(t) = NormedSpace.exp (t • A)` for every `t ∈ J`. -/
theorem fderiv_eq_exp_of_hasDerivWithinAt_variational {J : Set ℝ} (hJ : Convex ℝ J) (h0 : 0 ∈ J)
    {X : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} (hX0 : X 0 = ContinuousLinearMap.id ℝ E)
    (hX : ∀ s ∈ J, HasDerivWithinAt X (A.comp (X s)) J s) {t : ℝ} (ht : t ∈ J) :
    X t = NormedSpace.exp (t • A) := by
  let Y : ℝ → E →L[ℝ] E := fun s ↦ (NormedSpace.exp ((-s) • A)).comp (X s)
  have hY_deriv : ∀ s ∈ J, HasDerivWithinAt Y 0 J s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      have h1 := (hasDerivAt_exp_smul_const A (-s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
      simpa [Function.comp_def, mul_neg] using h1
    have hmul : HasDerivWithinAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) * X r)
        ((-(NormedSpace.exp ((-s) • A) * A)) * X s +
          NormedSpace.exp ((-s) • A) * (A.comp (X s))) J s :=
      hexp.hasDerivWithinAt.mul (hX s hs)
    have hzero : (-(NormedSpace.exp ((-s) • A) * A)) * X s +
        NormedSpace.exp ((-s) • A) * (A.comp (X s)) = 0 := by
      rw [← ContinuousLinearMap.mul_def, neg_mul, mul_assoc, neg_add_cancel]
    have hY_eq : Y = fun r : ℝ ↦ NormedSpace.exp ((-r) • A) * X r := by
      funext r
      exact (ContinuousLinearMap.mul_def _ _).symm
    rw [hY_eq]
    exact hmul.congr_deriv hzero
  have hY_const : Y t = Y 0 := by
    have hle := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hY_deriv
      (fun _ _ ↦ by simp) h0 ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have hY0 : Y 0 = ContinuousLinearMap.id ℝ E := by
    simp [Y, hX0, ContinuousLinearMap.one_def]
  have hYt : (NormedSpace.exp ((-t) • A)).comp (X t) = ContinuousLinearMap.id ℝ E :=
    hY_const.trans hY0
  calc
    X t = (ContinuousLinearMap.id ℝ E).comp (X t) := by simp
    _ = ((NormedSpace.exp (t • A)).comp (NormedSpace.exp ((-t) • A))).comp (X t) := by
          rw [← ContinuousLinearMap.exp_add_smul A t (-t), add_neg_cancel, zero_smul, exp_zero,
            ContinuousLinearMap.one_def]
    _ = (NormedSpace.exp (t • A)).comp ((NormedSpace.exp ((-t) • A)).comp (X t)) := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = NormedSpace.exp (t • A) := by
          rw [hYt, ContinuousLinearMap.comp_id]

/-- Global-time version of `fderiv_eq_exp_of_hasDerivWithinAt_variational`. -/
theorem fderiv_eq_exp_of_hasDerivAt_variational {Φ : ℝ → E → E} {A : E →L[ℝ] E}
    (hΦ0 : fderiv ℝ (Φ 0) 0 = ContinuousLinearMap.id ℝ E)
    (hΦ : ∀ s, HasDerivAt (fun r ↦ fderiv ℝ (Φ r) 0) (A.comp (fderiv ℝ (Φ s) 0)) s)
    (t : ℝ) :
    fderiv ℝ (Φ t) 0 = NormedSpace.exp (t • A) :=
  fderiv_eq_exp_of_hasDerivWithinAt_variational (X := fun r ↦ fderiv ℝ (Φ r) 0)
    convex_univ (mem_univ 0) hΦ0 (fun s _ ↦ (hΦ s).hasDerivWithinAt) (mem_univ t)

omit [CompleteSpace E] in
/-- If a curve `γ : ℝ → E` satisfies `γ 0 = 0` and solves `γ'(s) = v (γ s)` on `uIcc 0 t` where
`v 0 = 0` and `v` is differentiable at `0`, then `γ s = 0` for all `s ∈ uIcc 0 t`. -/
private theorem eq_zero_on_uIcc_of_hasDerivAt_zero {v : E → E} {A : E →L[ℝ] E}
    (hv0 : v 0 = 0) (hvA : HasFDerivAt v A 0) {γ : ℝ → E} {t : ℝ}
    (hγ0 : γ 0 = 0) (hγ : ∀ s ∈ uIcc 0 t, HasDerivAt γ (v (γ s)) s) :
    ∀ s ∈ uIcc 0 t, γ s = 0 := by
  have hv_lin : ∃ C > 0, ∀ᶠ x in 𝓝 (0 : E), ‖v x‖ ≤ C * ‖x‖ := by
    have hbig : v =O[𝓝 (0 : E)] fun x ↦ x := by
      have h1 := hvA.isBigO_sub
      simpa [hv0] using h1
    obtain ⟨C, hC⟩ := hbig.bound
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
    filter_upwards [hC] with x hx
    calc
      ‖v x‖ ≤ C * ‖x‖ := hx
      _ ≤ max C 1 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg x)
  obtain ⟨C, _, hC⟩ := hv_lin
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  have hγ_cont : ContinuousOn γ (uIcc 0 t) :=
    fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  let S : Set {s : ℝ // s ∈ uIcc 0 t} := {s | γ s.1 = 0}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro ⟨s₀, hs₀⟩ (hs₀_eq : γ s₀ = 0)
    have hcont_at : ContinuousWithinAt γ (uIcc 0 t) s₀ := hγ_cont s₀ hs₀
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨η, hη_pos, hη⟩ := hcont_at δ hδ_pos
    refine ⟨η, hη_pos, ?_⟩
    rintro ⟨s, hs⟩ (hdist : dist s s₀ < η)
    change γ s = 0
    have hbound : ∀ r ∈ uIcc s₀ s, ‖v (γ r)‖ ≤ C * ‖γ r‖ := by
      intro r hr
      have hr_u : r ∈ uIcc 0 t := (convex_uIcc 0 t).ordConnected.uIcc_subset hs₀ hs hr
      have hr_dist : dist r s₀ < η :=
        lt_of_le_of_lt (Real.dist_le_of_mem_uIcc hr Set.left_mem_uIcc) (dist_comm s₀ s ▸ hdist)
      have hγr_norm : ‖γ r‖ < δ := by
        have := hη hr_u hr_dist
        simpa [hs₀_eq, dist_zero_right] using this
      exact hδ (by simpa [dist_zero_right] using hγr_norm)
    rcases le_total s₀ s with hs₀s | hss₀
    · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f := γ) (f' := fun r ↦ v (γ r)) (K := C) (a := s₀) (b := s) ?_ ?_ hs₀_eq ?_ s
        ⟨hs₀s, le_rfl⟩
      · exact hγ_cont.mono ((convex_uIcc 0 t).ordConnected.out hs₀ hs)
      · intro r hr
        have hr_u : r ∈ uIcc 0 t := (convex_uIcc 0 t).ordConnected.out hs₀ hs ⟨hr.1, hr.2.le⟩
        exact (hγ r hr_u).hasDerivWithinAt
      · intro r hr
        exact hbound r (by rw [uIcc_of_le hs₀s]; exact ⟨hr.1, hr.2.le⟩)
    · have h_rev : ∀ u ∈ Icc 0 (s₀ - s), γ (s₀ - u) = 0 := by
        refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun u ↦ γ (s₀ - u)) (f' := fun u ↦ -v (γ (s₀ - u))) (K := C)
          (a := 0) (b := s₀ - s) ?_ ?_ (by simpa using hs₀_eq) ?_
        · refine hγ_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ ?_
          have hmem : s₀ - u ∈ uIcc s₀ s := by
            rw [uIcc_of_ge hss₀]
            exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
          exact (convex_uIcc 0 t).ordConnected.uIcc_subset hs₀ hs hmem
        · intro u hu
          have hmem : s₀ - u ∈ uIcc s₀ s := by
            rw [uIcc_of_ge hss₀]
            exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have hr_u : s₀ - u ∈ uIcc 0 t :=
            (convex_uIcc 0 t).ordConnected.uIcc_subset hs₀ hs hmem
          have hd : HasDerivAt (fun w : ℝ ↦ γ (s₀ - w)) (-v (γ (s₀ - u))) u := by
            have h1 := (hγ (s₀ - u) hr_u).hasFDerivAt.comp_hasDerivAt u
              ((hasDerivAt_const u s₀).sub (hasDerivAt_id u))
            simpa [Function.comp_def] using h1
          exact hd.hasDerivWithinAt
        · intro u hu
          have hmem : s₀ - u ∈ uIcc s₀ s := by
            rw [uIcc_of_ge hss₀]
            exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
          simpa [norm_neg] using hbound (s₀ - u) hmem
      have hres := h_rev (s₀ - s) ⟨sub_nonneg.mpr hss₀, le_rfl⟩
      simpa using hres
  have hS_closed : IsClosed S := isClosed_singleton.preimage hγ_cont.domRestrict
  have : ConnectedSpace {s : ℝ // s ∈ uIcc 0 t} :=
    Subtype.connectedSpace (isConnected_Icc min_le_max)
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left fun h_empty ↦ by
      have h0_mem : (⟨0, left_mem_uIcc⟩ : {s : ℝ // s ∈ uIcc 0 t}) ∈ S := hγ0
      rw [h_empty] at h0_mem
      exact h0_mem
  intro s hs
  have hmem : (⟨s, hs⟩ : {r : ℝ // r ∈ uIcc 0 t}) ∈ S := by
    rw [hS_univ]
    exact mem_univ _
  exact hmem

/-- For a jointly `C²` local flow `Φ` near `(uIcc 0 t) ×ˢ {0}` generated by `v` with `v 0 = 0` and
`HasFDerivAt v A 0`, the derivative at the equilibrium satisfies
`fderiv ℝ (Φ t) 0 = NormedSpace.exp (t • A)`. -/
theorem fderiv_flow_zero_eq_exp_of_contDiffOn {Φ : ℝ → E → E} {v : E → E} {A : E →L[ℝ] E} {t : ℝ}
    (hv0 : v 0 = 0) (hvA : HasFDerivAt v A 0)
    (hΦ0 : fderiv ℝ (Φ 0) 0 = ContinuousLinearMap.id ℝ E)
    (hΦ_fix : Φ 0 0 = 0)
    (hΦ_smooth : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ 2 (Function.uncurry Φ) (s, 0))
    (hode : ∀ s ∈ uIcc 0 t, ∀ᶠ y in 𝓝 0, HasDerivAt (fun r ↦ Φ r y) (v (Φ s y)) s) :
    fderiv ℝ (Φ t) 0 = NormedSpace.exp (t • A) := by
  have hfix_all : ∀ s ∈ uIcc 0 t, Φ s 0 = 0 :=
    eq_zero_on_uIcc_of_hasDerivAt_zero hv0 hvA hΦ_fix fun s hs ↦ (hode s hs).self_of_nhds
  refine fderiv_eq_exp_of_hasDerivWithinAt_variational (X := fun r ↦ fderiv ℝ (Φ r) 0)
    (convex_uIcc 0 t) left_mem_uIcc hΦ0 ?_ right_mem_uIcc
  intro s hs
  have hvar := ODE.hasDerivAt_fderiv_of_contDiffAt (v := fun _ ↦ v)
    (hΦ_smooth s hs) (hode s hs) (by rw [hfix_all s hs]; exact hvA.differentiableAt)
  rw [hfix_all s hs, hvA.fderiv] at hvar
  exact hvar.hasDerivWithinAt

/-- Global-time version of `fderiv_flow_zero_eq_exp_of_contDiffOn` for a jointly `C²` flow `Φ`. -/
theorem fderiv_flow_zero_eq_exp_of_contDiff {Φ : ℝ → E → E} {v : E → E} {A : E →L[ℝ] E}
    (hv0 : v 0 = 0) (hvA : HasFDerivAt v A 0)
    (hΦ0 : fderiv ℝ (Φ 0) 0 = ContinuousLinearMap.id ℝ E)
    (hΦ_fix : Φ 0 0 = 0)
    (hΦ_smooth : ContDiff ℝ 2 (Function.uncurry Φ))
    (hode : ∀ s, ∀ᶠ y in 𝓝 0, HasDerivAt (fun r ↦ Φ r y) (v (Φ s y)) s)
    (t : ℝ) :
    fderiv ℝ (Φ t) 0 = NormedSpace.exp (t • A) :=
  fderiv_flow_zero_eq_exp_of_contDiffOn hv0 hvA hΦ0 hΦ_fix
    (fun _ _ ↦ hΦ_smooth.contDiffAt) (fun s _ ↦ hode s)

/-- Equilibrium variational formula for the global flow `TauCeti.flowOfLipschitz v hv` of a
globally Lipschitz `C¹` vector field `v` with `v 0 = 0` and `HasFDerivAt v A 0`. -/
theorem fderiv_flowOfLipschitz_zero_eq_exp {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) {A : E →L[ℝ] E}
    (hv0 : v 0 = 0) (hvA : HasFDerivAt v A 0) (t : ℝ) :
    fderiv ℝ (TauCeti.flowOfLipschitz v hv t) 0 = NormedSpace.exp (t • A) := by
  have hfix : ∀ s : ℝ, TauCeti.flowOfLipschitz v hv s 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hv 0).mpr hv0
  have hΦ0 : fderiv ℝ (TauCeti.flowOfLipschitz v hv 0) 0 = ContinuousLinearMap.id ℝ E := by
    have h0 : TauCeti.flowOfLipschitz v hv 0 = id := funext fun x ↦ Flow.map_zero_apply _ x
    rw [h0, fderiv_id]
  refine fderiv_eq_exp_of_hasDerivAt_variational hΦ0 (fun s ↦ ?_) t
  have hvar := TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv hvs 0 s
  rwa [hfix s, hvA.fderiv] at hvar

/-- Any `C^r` (`1 ≤ r`) vector field `v` on an open neighborhood `U ∋ 0` in a finite-dimensional
real normed space with `v 0 = 0` and `HasFDerivAt v A 0` admits a global `C^r` flow `Φ : Flow ℝ E`
agreeing with `v` near `{0} × uIcc 0 T` and satisfying `fderiv ℝ (Φ t) 0 = exp (t • A)`. -/
theorem exists_local_flow_eq_exp_of_contDiffOn [FiniteDimensional ℝ E]
    {v : E → E} {U : Set E} {r : ℕ∞} (hr : 1 ≤ r) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hv : ContDiffOn ℝ r v U) {A : E →L[ℝ] E} (hv0 : v 0 = 0) (hvA : HasFDerivAt v A 0)
    (T : ℝ) :
    ∃ Φ : Flow ℝ E,
      (∀ t, Φ t 0 = 0) ∧
      ContDiff ℝ r (Function.uncurry Φ) ∧
      (∀ t, ContDiff ℝ r (Φ t)) ∧
      (∀ᶠ x in 𝓝 (0 : E), ∀ t ∈ uIcc 0 T,
        Φ t x ∈ U ∧ HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) ∧
      ∀ t : ℝ, fderiv ℝ (Φ t) 0 = NormedSpace.exp (t • A) := by
  obtain ⟨w, hw_cont, hw_supp, hwv⟩ :=
    hv.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds h0)
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hw1 : ContDiff ℝ 1 w := hw_cont.of_le hr1
  obtain ⟨K, hw_lip⟩ := hw1.lipschitzWith_of_hasCompactSupport hw_supp one_ne_zero
  let Φ : Flow ℝ E := TauCeti.flowOfLipschitz w hw_lip
  have hw0 : w 0 = 0 := hwv.eq_of_nhds.trans hv0
  have hwA : HasFDerivAt w A 0 := hvA.congr_of_eventuallyEq hwv
  have hfix : ∀ t : ℝ, Φ t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hw_lip 0).mpr hw0
  have hΦ_joint : ContDiff ℝ r (Function.uncurry Φ) := by
    refine contDiff_iff_forall_nat_le.mpr fun m hm ↦ ?_
    cases m with
    | zero => exact contDiff_zero.mpr (Φ.continuous continuous_fst continuous_snd)
    | succ m =>
      exact TauCeti.contDiff_flowOfLipschitz m w hw_lip
        (hw_cont.of_le (by exact_mod_cast hm))
  have hΦ_time : ∀ t : ℝ, ContDiff ℝ r (Φ t) := by
    intro t
    refine contDiff_iff_forall_nat_le.mpr fun m hm ↦ ?_
    cases m with
    | zero => exact contDiff_zero.mpr (Φ.continuous continuous_const continuous_id)
    | succ m =>
      exact TauCeti.contDiff_flowOfLipschitz_apply m w hw_lip
        (hw_cont.of_le (by exact_mod_cast hm)) t
  let O : Set E := U ∩ interior {x | w x = v x}
  have hO : IsOpen O := hU.inter isOpen_interior
  have h0O : (0 : E) ∈ O := ⟨h0, mem_interior_iff_mem_nhds.mpr hwv⟩
  have hcont : Continuous fun p : ℝ × E ↦ Φ p.1 p.2 :=
    Φ.continuous continuous_fst continuous_snd
  obtain ⟨T', V', -, hV', hIT', h0V', hsub⟩ := generalized_tube_lemma isCompact_uIcc
    (isCompact_singleton (x := (0 : E))) (hO.preimage hcont) fun p hp ↦ by
      rw [mem_preimage, mem_singleton_iff.mp hp.2, hfix]
      exact h0O
  refine ⟨Φ, hfix, hΦ_joint, hΦ_time, ?_, ?_⟩
  · filter_upwards [hV'.mem_nhds (h0V' rfl)] with x hx t ht
    have hmem : Φ t x ∈ O := hsub (mk_mem_prod (hIT' ht) hx)
    have hEq : w =ᶠ[𝓝 (Φ t x)] v :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hmem.2) interior_subset
    refine ⟨hmem.1, ?_⟩
    rw [← hEq.eq_of_nhds]
    exact TauCeti.hasDerivAt_flowOfLipschitz hw_lip x t
  · intro t
    exact fderiv_flowOfLipschitz_zero_eq_exp hw_lip hw1 hw0 hwA t

end VariationalEquilibrium

/-! ### 2. Matrix Exponential Complexification and Modal Diagonalization -/

section MatrixExponentialModal

open scoped Matrix.Norms.Operator

/-- Ring homomorphism converting continuous `𝕜`-linear endomorphisms of `Fin n → 𝕜` into
`n × n` matrices over `𝕜`. -/
private noncomputable def clmToMatrixRingHom (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) →+* Matrix (Fin n) (Fin n) 𝕜 where
  toFun L := LinearMap.toMatrix' L.toLinearMap
  map_one' := by
    have hid : ((1 : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) =
        LinearMap.id := LinearMap.ext fun _ ↦ rfl
    rw [hid, LinearMap.toMatrix'_id]
  map_mul' L₁ L₂ := by
    have hcomp : ((L₁ * L₂ : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) =
        L₁.toLinearMap.comp L₂.toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [hcomp, LinearMap.toMatrix'_comp]
  map_zero' := by simp
  map_add' L₁ L₂ := by simp

private theorem toLinearMap_exp_mulVecLin_aux (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (t : 𝕜)
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    (NormedSpace.exp (t • M.mulVecLin.toContinuousLinearMap)).toLinearMap =
      (NormedSpace.exp (t • M)).mulVecLin := by
  let +nondep : NormedAlgebra ℚ ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) := .restrictScalars ℚ 𝕜 _
  have hcont : Continuous (clmToMatrixRingHom 𝕜 n) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hev : ∀ L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜),
        clmToMatrixRingHom 𝕜 n L i j = L (Pi.single j 1) i := fun _ ↦ rfl
    simp_rw [hev]
    exact (continuous_apply i).comp
      ((ContinuousLinearMap.apply 𝕜 (Fin n → 𝕜) (Pi.single j 1)).continuous)
  have hexp := NormedSpace.map_exp (clmToMatrixRingHom 𝕜 n) hcont
    (t • M.mulVecLin.toContinuousLinearMap)
  have harg : clmToMatrixRingHom 𝕜 n (t • M.mulVecLin.toContinuousLinearMap) = t • M := by
    have hmul : M.mulVecLin = Matrix.toLin' M :=
      LinearMap.ext fun v ↦ (Matrix.toLin'_apply M v).symm
    change LinearMap.toMatrix' (t • M.mulVecLin) = t • M
    rw [hmul, map_smul, LinearMap.toMatrix'_toLin']
  rw [harg] at hexp
  have hlin := congrArg LinearMap.toMatrix'.symm hexp
  have hleft :
      LinearMap.toMatrix'.symm
        ((clmToMatrixRingHom 𝕜 n) (NormedSpace.exp (t • M.mulVecLin.toContinuousLinearMap))) =
      (NormedSpace.exp (t • M.mulVecLin.toContinuousLinearMap)).toLinearMap :=
    LinearMap.toMatrix'.symm_apply_apply _
  have hsymm : LinearMap.toMatrix'.symm (NormedSpace.exp (t • M)) =
      (NormedSpace.exp (t • M)).mulVecLin :=
    LinearMap.ext fun v ↦ Matrix.toLin'_apply (NormedSpace.exp (t • M)) v
  exact hleft.symm.trans (hlin.trans hsymm)

/-- The exponential of `t • M.mulVecLin` as a real continuous linear map agrees with left
multiplication by `NormedSpace.exp (t • M)`. -/
theorem toLinearMap_exp_mulVecLin {n : ℕ} (t : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp (t • M.mulVecLin.toContinuousLinearMap)).toLinearMap =
      (NormedSpace.exp (t • M)).mulVecLin :=
  toLinearMap_exp_mulVecLin_aux ℝ t M

/-- Complex counterpart of `toLinearMap_exp_mulVecLin`. -/
theorem toLinearMap_exp_mulVecLin_complex {n : ℕ} (t : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (NormedSpace.exp (t • M.mulVecLin.toContinuousLinearMap)).toLinearMap =
      (NormedSpace.exp (t • M)).mulVecLin :=
  toLinearMap_exp_mulVecLin_aux ℂ t M

/-- Complexifying `NormedSpace.exp (t • M.mulVecLin)` yields left multiplication by the complex
matrix exponential `NormedSpace.exp ((t : ℂ) • M.map (algebraMap ℝ ℂ))`. -/
theorem complexifyLin_exp_mulVecLin {n : ℕ} (t : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    complexifyLin (NormedSpace.exp (t • M.mulVecLin.toContinuousLinearMap)).toLinearMap =
      (NormedSpace.exp ((t : ℂ) • M.map (algebraMap ℝ ℂ))).mulVecLin := by
  rw [toLinearMap_exp_mulVecLin, complexifyLin_mulVecLin]
  have hcont : Continuous (RingHom.mapMatrix (algebraMap ℝ ℂ) :
      Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have hexp := NormedSpace.map_exp (RingHom.mapMatrix (algebraMap ℝ ℂ)) hcont (t • M)
  have hmap : RingHom.mapMatrix (algebraMap ℝ ℂ) (t • M) =
      (t : ℂ) • M.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hmap] at hexp
  exact congrArg Matrix.mulVecLin hexp

/-- Action of `complexifyLin (NormedSpace.exp (t • A))` on a complex eigenvector `e` of
`A.map (algebraMap ℝ ℂ)` with eigenvalue `lam`. -/
theorem complexifyLin_exp_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {e : Fin n → ℂ} {lam : ℂ} (he : (A.map (algebraMap ℝ ℂ)) *ᵥ e = lam • e) (t : ℝ) :
    complexifyLin (NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap)).toLinearMap e =
      Complex.exp ((t : ℂ) * lam) • e := by
  rw [complexifyLin_exp_mulVecLin, ← toLinearMap_exp_mulVecLin_complex]
  change NormedSpace.exp ((t : ℂ) • (A.map (algebraMap ℝ ℂ)).mulVecLin.toContinuousLinearMap) e =
    Complex.exp ((t : ℂ) * lam) • e
  have heig :
      ((t : ℂ) • (A.map (algebraMap ℝ ℂ)).mulVecLin.toContinuousLinearMap) e =
        ((t : ℂ) * lam) • e := by
    rw [smul_apply]
    change (t : ℂ) • ((A.map (algebraMap ℝ ℂ)) *ᵥ e) = ((t : ℂ) * lam) • e
    rw [he, smul_smul]
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, Complex.exp_eq_exp_ℂ]

/-- Modal coordinate conjugation: if `E` is invertible and
`Aℂ * E = E * Matrix.diagonal lamFull`, then `E⁻¹ * Aℂ * E = Matrix.diagonal lamFull` and
`E⁻¹ * NormedSpace.exp (t • Aℂ) * E = Matrix.diagonal (fun i ↦ Complex.exp (t * lamFull i))`. -/
theorem modalConjugation_matrix {n : ℕ} (Aℂ E : Matrix (Fin n) (Fin n) ℂ) (lamFull : Fin n → ℂ)
    (hE : IsUnit E) (hdiag : Aℂ * E = E * Matrix.diagonal lamFull) :
    E⁻¹ * Aℂ * E = Matrix.diagonal lamFull ∧
      ∀ t : ℂ, E⁻¹ * NormedSpace.exp (t • Aℂ) * E =
        Matrix.diagonal (fun i ↦ Complex.exp (t * lamFull i)) := by
  obtain ⟨u, rfl⟩ := hE
  have hconj : (u : Matrix (Fin n) (Fin n) ℂ)⁻¹ * Aℂ * u = Matrix.diagonal lamFull := by
    rw [← Matrix.coe_units_inv u, mul_assoc, hdiag, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨hconj, fun t ↦ ?_⟩
  have hconj_smul : (u : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (t • Aℂ) * u =
      Matrix.diagonal (fun i ↦ t * lamFull i) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj]
    ext i j
    simp [Matrix.diagonal]
  rw [← Matrix.coe_units_inv u, ← Matrix.exp_units_conj' u (t • Aℂ), Matrix.coe_units_inv u,
    hconj_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Each column `E.col k` of a matrix satisfying `Aℂ * E = E * Matrix.diagonal lam` is an
eigenvector of `Aℂ` with eigenvalue `lam k`. -/
theorem mulVec_col_of_mul_eq_mul_diagonal {n d : ℕ} (Aℂ : Matrix (Fin n) (Fin n) ℂ)
    (E : Matrix (Fin n) (Fin d) ℂ) (lam : Fin d → ℂ)
    (hdiag : Aℂ * E = E * Matrix.diagonal lam) (k : Fin d) :
    Aℂ *ᵥ E.col k = lam k • E.col k := by
  ext i
  have hij := congrFun (congrFun hdiag i) k
  simpa [Matrix.mulVec, Matrix.col_apply, Matrix.mul_apply, Matrix.diagonal, dotProduct,
    mul_comm] using hij

end MatrixExponentialModal

/-! ### 3. Fréchet Derivative of Composed Operator-Vector Product -/

section ProductZeroDerivative

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `L : G → E →L[ℝ] F` is continuous at `0`, `f : G → E` satisfies `f 0 = 0`, and
`HasFDerivAt f B 0`, then `u ↦ L u (f u)` has Fréchet derivative `(L 0).comp B` at `0`. -/
theorem hasFDerivAt_clm_apply_of_zero {L : G → E →L[ℝ] F} {f : G → E} {B : G →L[ℝ] E}
    (hL : ContinuousAt L 0) (hf0 : f 0 = 0) (hf : HasFDerivAt f B 0) :
    HasFDerivAt (fun u ↦ L u (f u)) ((L 0).comp B) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hf_big : ∃ C > 0, ∀ᶠ u in 𝓝 (0 : G), ‖f u‖ ≤ C * ‖u‖ := by
    have h1 := hf.isBigO_sub
    rw [hf0] at h1
    simp only [sub_zero] at h1
    obtain ⟨C, hC⟩ := h1.bound
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
    filter_upwards [hC] with u hu
    calc
      ‖f u‖ ≤ C * ‖u‖ := hu
      _ ≤ max C 1 * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg u)
  obtain ⟨C, hC_pos, hC⟩ := hf_big
  have h1 : (fun u ↦ (L u - L 0) (f u)) =o[𝓝 (0 : G)] fun u ↦ u := by
    rw [isLittleO_iff]
    intro c hc
    have hL_lim : Tendsto (fun u ↦ L u - L 0) (𝓝 (0 : G)) (𝓝 0) := by
      have hcomp : ContinuousAt (fun u ↦ L u - L 0) 0 := hL.sub continuousAt_const
      simpa using hcomp.tendsto
    have hL_small : ∀ᶠ u in 𝓝 (0 : G), ‖L u - L 0‖ < c / C := by
      have h := Metric.tendsto_nhds.mp hL_lim (c / C) (div_pos hc hC_pos)
      filter_upwards [h] with u hu
      simpa [dist_zero_right] using hu
    filter_upwards [hC, hL_small] with u hu_f hu_L
    calc
      ‖(L u - L 0) (f u)‖ ≤ ‖L u - L 0‖ * ‖f u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / C) * (C * ‖u‖) :=
        mul_le_mul hu_L.le hu_f (norm_nonneg _) (div_pos hc hC_pos).le
      _ = c * ‖u‖ := by rw [← mul_assoc, div_mul_cancel₀ c hC_pos.ne']
  have h2 : (fun u ↦ L 0 (f u - B u)) =o[𝓝 (0 : G)] fun u ↦ u := by
    have hf_o : (fun u ↦ f u - B u) =o[𝓝 (0 : G)] fun u ↦ u := by
      have h := hf.isLittleO
      simpa [hf0] using h
    exact (ContinuousLinearMap.isBigO_comp (L 0) (fun u ↦ f u - B u)
      (𝓝 (0 : G))).trans_isLittleO hf_o
  have hsum := h1.add h2
  refine hsum.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  simp only [zero_add, hf0, map_zero, sub_zero, ContinuousLinearMap.comp_apply,
    sub_apply, map_sub]
  abel

/-- Variant of `hasFDerivAt_clm_apply_of_zero` specialized to `L := fderiv ℝ Ψ` assuming
continuity of `fderiv ℝ Ψ` at `0`. -/
theorem hasFDerivAt_comp_fderiv_of_continuousAt {Ψ : E → F} {f : E → E} {B : E →L[ℝ] E}
    (hΨ : ContinuousAt (fderiv ℝ Ψ) 0) (hf0 : f 0 = 0) (hf : HasFDerivAt f B 0) :
    HasFDerivAt (fun u ↦ fderiv ℝ Ψ u (f u)) ((fderiv ℝ Ψ 0).comp B) 0 :=
  hasFDerivAt_clm_apply_of_zero hΨ hf0 hf

/-- If `f : E → E` satisfies `f 0 = 0` and `HasFDerivAt f B 0`, and `Ψ : E → F` is `C¹` at `0`,
then `u ↦ fderiv ℝ Ψ u (f u)` has Fréchet derivative `(fderiv ℝ Ψ 0).comp B` at `0`. -/
theorem hasFDerivAt_comp_fderiv_of_zero {Ψ : E → F} {f : E → E} {B : E →L[ℝ] E}
    (hΨ : ContDiffAt ℝ 1 Ψ 0) (hf0 : f 0 = 0) (hf : HasFDerivAt f B 0) :
    HasFDerivAt (fun u ↦ fderiv ℝ Ψ u (f u)) ((fderiv ℝ Ψ 0).comp B) 0 :=
  hasFDerivAt_comp_fderiv_of_continuousAt (hΨ.continuousAt_fderiv one_ne_zero) hf0 hf

end ProductZeroDerivative

/-! ### 4. Local Immersion-to-Submanifold Chart Theorem -/

section SubmanifoldChartImmersion

/-- Local immersion-to-submanifold chart theorem: if `f : (Fin d → ℝ) → (Fin p → ℝ)` is `C^k`
(`1 ≤ k`) on an open neighborhood `U₀` of `0` and `fderiv ℝ f 0` is injective, then `f` restricts
on an open neighborhood `U ⊆ U₀` of `0` to a `Dynamics.SubmanifoldChart k Set.univ (f '' U) d (f 0)`
whose geometric tangent space at `f 0` equals `LinearMap.range (fderiv ℝ f 0).toLinearMap`. -/
theorem exists_submanifoldChart_of_injective_fderiv {d p : ℕ}
    {f : (Fin d → ℝ) → (Fin p → ℝ)} {k : ℕ∞} (hk : 1 ≤ k)
    {U₀ : Set (Fin d → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    (hf : ContDiffOn ℝ k f U₀)
    (hinj : Function.Injective (fderiv ℝ f 0)) :
    ∃ (U : Set (Fin d → ℝ)) (W : Set (Fin p → ℝ))
      (c : Dynamics.SubmanifoldChart k Set.univ (f '' U) d (f 0)),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ U₀ ∧
      IsOpen W ∧ f 0 ∈ W ∧
      c.U = U ∧ c.W = W ∧ c.φ = f ∧
      Dynamics.geomTangentSubspace 1 (f '' U) (f 0) =
        LinearMap.range (fderiv ℝ f 0).toLinearMap := by
  have hk_top : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hk_ne_zero : (k : WithTop ℕ∞) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one hk_top)
  have hf_at0 : ContDiffAt ℝ k f 0 := (hf 0 h0).contDiffAt (hU₀.mem_nhds h0)
  have hf_fderiv0 : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (hf_at0.differentiableAt hk_ne_zero).hasFDerivAt
  obtain ⟨R, hR⟩ := ((fderiv ℝ f 0).toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let π : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ) := R.toContinuousLinearMap
  have hπL : π.comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
    ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun hR u
  let g : (Fin d → ℝ) → (Fin d → ℝ) := π ∘ f
  have hg_on : ContDiffOn ℝ k g U₀ := π.contDiff.comp_contDiffOn hf
  have hg_at0 : ContDiffAt ℝ k g 0 := (hg_on 0 h0).contDiffAt (hU₀.mem_nhds h0)
  have hg_fderiv0 : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
      (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) 0 := by
    have h1 := π.hasFDerivAt.comp 0 hf_fderiv0
    rwa [hπL] at h1
  let Φ : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    hg_at0.toOpenPartialHomeomorph g hg_fderiv0 hk_ne_zero
  have h0_src : 0 ∈ Φ.source := hg_at0.mem_toOpenPartialHomeomorph_source hg_fderiv0 hk_ne_zero
  have hg0_tgt : g 0 ∈ Φ.target :=
    hg_at0.image_mem_toOpenPartialHomeomorph_target hg_fderiv0 hk_ne_zero
  have hΦsymm_g0 : Φ.symm (g 0) = 0 := Φ.left_inv h0_src
  have hg_cont_fderiv : ContinuousAt (fderiv ℝ g) 0 :=
    (hg_at0.of_le hk_top).continuousAt_fderiv one_ne_zero
  have h_inv_nhds :
      {u : Fin d → ℝ | ∃ e : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), ↑e = fderiv ℝ g u} ∈ 𝓝 0 := by
    have hnhds := (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).nhds
    rw [← hg_fderiv0.fderiv] at hnhds
    exact hg_cont_fderiv.preimage_mem_nhds hnhds
  obtain ⟨U_inv, hU_inv_sub, hU_inv, h0_inv⟩ := mem_nhds_iff.mp h_inv_nhds
  let V_d : Set (Fin d → ℝ) := Φ.target ∩ Φ.symm ⁻¹' (U₀ ∩ U_inv)
  have hV_d : IsOpen V_d := Φ.isOpen_inter_preimage_symm (hU₀.inter hU_inv)
  have hg0_Vd : g 0 ∈ V_d := by
    refine ⟨hg0_tgt, ?_⟩
    rw [mem_preimage, hΦsymm_g0]
    exact ⟨h0, h0_inv⟩
  have hΦsymm_on : ContDiffOn ℝ k Φ.symm V_d := by
    intro z hz
    have hz_tgt : z ∈ Φ.target := hz.1
    have hz_pre : Φ.symm z ∈ U₀ ∩ U_inv := hz.2
    obtain ⟨e, he⟩ := hU_inv_sub hz_pre.2
    have hg_at_symm : ContDiffAt ℝ k g (Φ.symm z) :=
      (hg_on (Φ.symm z) hz_pre.1).contDiffAt (hU₀.mem_nhds hz_pre.1)
    have h_deriv : HasFDerivAt g (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Φ.symm z) := by
      rw [he]
      exact (hg_at_symm.differentiableAt hk_ne_zero).hasFDerivAt
    exact (Φ.contDiffAt_symm hz_tgt h_deriv hg_at_symm).contDiffWithinAt
  let W : Set (Fin p → ℝ) := π ⁻¹' V_d
  have hW : IsOpen W := hV_d.preimage π.continuous
  have hf0_W : f 0 ∈ W := hg0_Vd
  let U : Set (Fin d → ℝ) := (U₀ ∩ Φ.source) ∩ f ⁻¹' W
  have hU : IsOpen U :=
    (hf.mono inter_subset_left).continuousOn.isOpen_inter_preimage (hU₀.inter Φ.open_source) hW
  have h0_U : 0 ∈ U := ⟨⟨h0, h0_src⟩, hf0_W⟩
  have hU_sub : U ⊆ U₀ := inter_subset_left.trans inter_subset_left
  have hfU_sub_W : f '' U ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu.2
  let c : Dynamics.SubmanifoldChart k Set.univ (f '' U) d (f 0) :=
    { U := U
      W := W
      φ := f
      ψ := fun y ↦ Φ.symm (π y)
      isOpen_U := hU
      zero_mem_U := h0_U
      isOpen_W := hW
      center_mem_W := hf0_W
      W_subset := subset_univ W
      contDiffOn_φ := hf.mono hU_sub
      φ_zero := rfl
      contDiffOn_ψ := hΦsymm_on.comp π.contDiff.contDiffOn fun _ hy ↦ hy
      ψ_center := hΦsymm_g0
      image_φ := (inter_eq_left.mpr hfU_sub_W).symm
      left_inv := fun u hu ↦ Φ.left_inv hu.1.2
      right_inv := by
        rintro y ⟨⟨u, hu, rfl⟩, _⟩
        exact congrArg f (Φ.left_inv hu.1.2) }
  refine ⟨U, W, c, hU, h0_U, hU_sub, hW, hf0_W, rfl, rfl, rfl, ?_⟩
  exact c.geomTangentSubspace_eq_range_fderiv_φ hk

end SubmanifoldChartImmersion

end Papers.arxiv_2301_04560
