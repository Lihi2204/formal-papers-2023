module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v3), https://arxiv.org/abs/2301.04143v3, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.PhaseSpaceAction
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wu–Yang Prescription, Endpoint Contributions, and Patch Systems

This module formalizes the Wu–Yang local-potential prescription, endpoint contributions, and
partitioned patch actions from Section 2 of `arXiv:2301.04143v3`
(`arXivV3.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_04143.wuYangTwoPatchAction` and
  `Papers.arxiv_2301_04143.wuYangTwoPatchAction_switching_time_indep`: two-patch Wu–Yang
  action and independence of the intermediate switching time `t'`.
* `Papers.arxiv_2301_04143.actionWithEndpoints` and
  `Papers.arxiv_2301_04143.actionWithEndpoints_gauge_change`: worldline action with endpoint
  contributions compensating local gauge shifts.
* `Papers.arxiv_2301_04143.openWorldlineAction`,
  `Papers.arxiv_2301_04143.openWuYangTwoPatchAction`,
  `Papers.arxiv_2301_04143.WuYangPatchSystem`,
  `Papers.arxiv_2301_04143.wuYangPartitionAction`: open-patch Wu–Yang actions, patch systems
  with `θ_β - θ_α = d g_αβ` (correcting the missing `d` in `arXivV3.tex:109`), switching-time
  invariance, and intermediate patch equivalence modulo `2πℤ`.

## Source correspondence

* `eq:wuyangexample1overlap` (`arXivV3.tex:112-116`): `wuYangTwoPatchAction`,
  `wuYangTwoPatchAction_switching_time_indep`, `openWuYangTwoPatchAction`,
  `openWuYangTwoPatchAction_switching_time_indep`.
* `eq:nodefectaction` (`arXivV3.tex:125-129`): `actionWithEndpoints`,
  `actionWithEndpoints_gauge_change`, `wuYangTwoPatchAction_endpoint_gauge_add`,
  `wuYangTwoPatchAction_endpoint_gauge_sub`.
* Multi-patch cocycle structure (`arXivV3.tex:106-118`, Alvarez 1985):
  `WuYangPatchSystem`, `wuYangPartitionAction`, `wuYangPartitionAction_shift_time`,
  `wuYangPartitionAction_congr_patches`.

## Formalization Notes

None (note that `arXivV3.tex:109` omits `d` in `\theta_\beta-\theta_\alpha=g_{\alpha\beta}`,
formalized as `θ_β - θ_α = d g_αβ`).
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2301_04143

private lemma singleton_vec_eq_const {α : Type*} (v : α) :
    (fun _ : Fin 1 ↦ v) = ![v] :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl

/-! ### 1. Two-Patch Wu–Yang Action and Endpoint Contributions -/

section WuYangTwoPatch

/-- **Two-patch Wu–Yang action (`eq:wuyangexample1overlap`)**: worldline action split at an
intermediate time `t'` with transition function evaluation `g_αβ (γ t')`. -/
def wuYangTwoPatchAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ_α θ_β : TauCeti.SmoothForm I M ℝ 1) (g_αβ h : M → ℝ) (γ : ℝ → M)
    (T_I t' T_F : ℝ) : ℝ :=
  worldlineAction θ_α h γ T_I t' + worldlineAction θ_β h γ t' T_F + g_αβ (γ t')

/-- Defining equation for `wuYangTwoPatchAction`. -/
theorem wuYangTwoPatchAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ_α θ_β : TauCeti.SmoothForm I M ℝ 1) (g_αβ h : M → ℝ) (γ : ℝ → M)
    (T_I t' T_F : ℝ) :
    wuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t' T_F =
      worldlineAction θ_α h γ T_I t' + worldlineAction θ_β h γ t' T_F + g_αβ (γ t') :=
  (rfl)

/-- **Switching-time independence of the two-patch Wu–Yang action**: if `θ_β - θ_α = d g_αβ`
along the arc `γ '' [[t₁, t₂]]`, then moving the intermediate switching time from `t₁` to `t₂`
leaves `wuYangTwoPatchAction` unchanged. -/
theorem wuYangTwoPatchAction_switching_time_indep {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ_α θ_β : TauCeti.SmoothForm I M ℝ 1)
    {g_αβ h : M → ℝ} {γ : ℝ → M} {U_αβ : Set M} {T_I t₁ t₂ T_F : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h)
    (hU : IsOpen U_αβ) (hg : ContMDiffOn I 𝓘(ℝ) 1 g_αβ U_αβ)
    (hγU : γ '' uIcc t₁ t₂ ⊆ U_αβ)
    (h_gauge : ∀ x ∈ U_αβ,
      θ_β.1 x - θ_α.1 x = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_αβ) x) :
    wuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t₁ T_F =
      wuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t₂ T_F := by
  have hiβ := (θ_β.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ t₁ t₂
  have hiα := (θ_α.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ t₁ t₂
  have hpt : ∀ t ∈ uIcc t₁ t₂,
      θ_β.1 (γ t) (fun _ ↦ TauCeti.Manifold.curveVelocity I γ t) -
        θ_α.1 (γ t) (fun _ ↦ TauCeti.Manifold.curveVelocity I γ t) =
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_αβ) (γ t)
        ![TauCeti.Manifold.curveVelocity I γ t] := fun t ht ↦ by
    have hgt := congrArg (fun η ↦ η ![TauCeti.Manifold.curveVelocity I γ t])
      (h_gauge (γ t) (hγU (mem_image_of_mem γ ht)))
    rw [ContinuousAlternatingMap.sub_apply] at hgt
    rw [singleton_vec_eq_const]; exact hgt
  have hsub : TauCeti.pathIntegral θ_β.1 γ t₁ t₂ - TauCeti.pathIntegral θ_α.1 γ t₁ t₂ =
      ∫ t in t₁..t₂, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_αβ) (γ t)
        ![TauCeti.Manifold.curveVelocity I γ t] := by
    rw [← TauCeti.pathIntegral_sub hiβ hiα, TauCeti.pathIntegral_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    exact hpt t ht
  have hderiv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (g_αβ ∘ γ)
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_αβ) (γ t)
        ![TauCeti.Manifold.curveVelocity I γ t]) t := fun t ht ↦ by
    have hga := (hg.contMDiffAt (hU.mem_nhds (hγU (mem_image_of_mem γ ht)))).mdifferentiableAt
      one_ne_zero
    rw [TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact TauCeti.Manifold.hasDerivAt_comp_curve hga
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt one_ne_zero))
  have hint : IntervalIntegrable (fun t ↦
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_αβ) (γ t)
        ![TauCeti.Manifold.curveVelocity I γ t]) volume t₁ t₂ :=
    (hiβ.sub hiα).congr fun t ht ↦ hpt t (Set.uIoc_subset_uIcc ht)
  have hdiff : worldlineAction θ_β h γ t₁ t₂ - worldlineAction θ_α h γ t₁ t₂ =
      g_αβ (γ t₂) - g_αβ (γ t₁) := by
    rw [worldlineAction_eq_pathIntegral_sub θ_β hγ (hh.comp hγ.continuous).continuousOn,
      worldlineAction_eq_pathIntegral_sub θ_α hγ (hh.comp hγ.continuous).continuousOn,
      sub_sub_sub_cancel_right, hsub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [wuYangTwoPatchAction_def, wuYangTwoPatchAction_def,
    ← worldlineAction_add_adjacent θ_α hγ hh T_I t₁ t₂,
    ← worldlineAction_add_adjacent θ_β hγ hh t₁ t₂ T_F]
  linarith

/-- **Action with endpoint contributions (`eq:nodefectaction`)**:
`S_I (γ T_I) + S_F (γ T_F) + worldlineAction θ h γ T_I T_F`. -/
def actionWithEndpoints {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (S_I S_F : M → ℝ) (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ)
    (γ : ℝ → M) (T_I T_F : ℝ) : ℝ :=
  S_I (γ T_I) + S_F (γ T_F) + worldlineAction θ h γ T_I T_F

/-- Defining equation for `actionWithEndpoints`. -/
theorem actionWithEndpoints_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (S_I S_F : M → ℝ) (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ)
    (γ : ℝ → M) (T_I T_F : ℝ) :
    actionWithEndpoints S_I S_F θ h γ T_I T_F =
      S_I (γ T_I) + S_F (γ T_F) + worldlineAction θ h γ T_I T_F := (rfl)

/-- Shifting a symplectic potential by an exact `1`-form `d g` is compensated in
`actionWithEndpoints` by adjusting the endpoint contributions `S_I` and `S_F`. -/
theorem actionWithEndpoints_gauge_change {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (S_I S_F : M → ℝ)
    (θ θ' : TauCeti.SmoothForm I M ℝ 1) {g h : M → ℝ} {γ : ℝ → M} {T_I T_F : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h) (hg : ContMDiff I 𝓘(ℝ) 1 g)
    (hθ : ∀ x, θ'.1 x - θ.1 x = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g) x) :
    actionWithEndpoints (fun x ↦ S_I x + g x) (fun x ↦ S_F x - g x) θ' h γ T_I T_F =
      actionWithEndpoints S_I S_F θ h γ T_I T_F := by
  have hi' := (θ'.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ T_I T_F
  have hi := (θ.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ T_I T_F
  have heq : TauCeti.pathIntegral θ'.1 γ T_I T_F - TauCeti.pathIntegral θ.1 γ T_I T_F =
      TauCeti.pathIntegral (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g)) γ T_I T_F := by
    rw [← TauCeti.pathIntegral_sub hi' hi, TauCeti.pathIntegral_def, TauCeti.pathIntegral_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hgt := congrArg (fun η ↦ η (fun _ ↦ TauCeti.Manifold.curveVelocity I γ t)) (hθ (γ t))
    rw [ContinuousAlternatingMap.sub_apply] at hgt; exact hgt
  have hsub : worldlineAction θ' h γ T_I T_F - worldlineAction θ h γ T_I T_F =
      g (γ T_F) - g (γ T_I) := by
    rw [worldlineAction_eq_pathIntegral_sub θ' hγ (hh.comp hγ.continuous).continuousOn,
      worldlineAction_eq_pathIntegral_sub θ hγ (hh.comp hγ.continuous).continuousOn,
      sub_sub_sub_cancel_right, heq, TauCeti.pathIntegral_mextDeriv_ofFunction hg hγ T_I T_F]
  rw [actionWithEndpoints_def, actionWithEndpoints_def]; linarith

/-- Endpoint gauge transformation on the final patch of a two-patch Wu–Yang action when
`θ'_β = θ_β + d g_ββ'` and `g_αβ' = g_αβ + g_ββ'`. -/
theorem wuYangTwoPatchAction_endpoint_gauge_add {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ_α θ_β θ'_β : TauCeti.SmoothForm I M ℝ 1)
    {g_αβ g_ββ' h : M → ℝ} {γ : ℝ → M} {T_I t' T_F : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hh : Continuous h) (hg : ContMDiff I 𝓘(ℝ) 1 g_ββ')
    (hθ : ∀ x, θ'_β.1 x = θ_β.1 x + TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_ββ') x) :
    wuYangTwoPatchAction θ_α θ'_β (fun x ↦ g_αβ x + g_ββ' x) h γ T_I t' T_F -
        g_ββ' (γ T_F) =
      wuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t' T_F := by
  have hcomp := actionWithEndpoints_gauge_change (fun _ ↦ 0) (fun _ ↦ 0) θ_β θ'_β
    (g := g_ββ') (h := h) (γ := γ) (T_I := t') (T_F := T_F) hγ hh hg
    (fun x ↦ by rw [hθ x, add_sub_cancel_left])
  rw [actionWithEndpoints_def, actionWithEndpoints_def] at hcomp
  rw [wuYangTwoPatchAction_def, wuYangTwoPatchAction_def]; linarith

/-- Endpoint gauge transformation on the final patch of a two-patch Wu–Yang action when
`θ'_β = θ_β - d g_ββ'` and `g_αβ' = g_αβ - g_ββ'`. -/
theorem wuYangTwoPatchAction_endpoint_gauge_sub {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ_α θ_β θ'_β : TauCeti.SmoothForm I M ℝ 1)
    {g_αβ g_ββ' h : M → ℝ} {γ : ℝ → M} {T_I t' T_F : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hh : Continuous h) (hg : ContMDiff I 𝓘(ℝ) 1 g_ββ')
    (hθ : ∀ x, θ'_β.1 x = θ_β.1 x - TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I g_ββ') x) :
    wuYangTwoPatchAction θ_α θ'_β (fun x ↦ g_αβ x - g_ββ' x) h γ T_I t' T_F +
        g_ββ' (γ T_F) =
      wuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t' T_F := by
  have hcomp := wuYangTwoPatchAction_endpoint_gauge_add θ_α θ_β θ'_β (g_αβ := g_αβ)
    (g_ββ' := fun x ↦ -g_ββ' x) (h := h) (γ := γ) (T_I := T_I) (t' := t') (T_F := T_F)
    hγ hh hg.neg fun x ↦ by
      rw [hθ x, show (fun y ↦ -g_ββ' y) = (-1 : ℝ) • g_ββ' from funext fun y ↦ by simp,
        TauCeti.RoughForm.ofFunction_smul, TauCeti.mextDeriv_smul, Pi.smul_apply, neg_one_smul,
        sub_eq_add_neg]
  simpa [sub_eq_add_neg] using hcomp

end WuYangTwoPatch

/-! ### 2. Open-Patch Wu–Yang Action and Patch Systems -/

section WuYangOpenPatch

/-- Evaluate a smooth `1`-form `θ` on an open subset `U` along the velocity of `γ` at time `t`,
extended by `0` outside `U`, minus the Hamiltonian `h (γ t)`. -/
def openWorldlineIntegrand {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1) (h : M → ℝ)
    (γ : ℝ → M) (t : ℝ) : ℝ := by
  classical
  exact (if ht : γ t ∈ U then
    θ.1 ⟨γ t, ht⟩
      ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨γ t, ht⟩).symm
        (TauCeti.Manifold.curveVelocity I γ t)]
  else 0) - h (γ t)

/-- Evaluation of `openWorldlineIntegrand` when `γ t ∈ U`. -/
@[simp]
theorem openWorldlineIntegrand_apply_of_mem {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1)
    (h : M → ℝ) (γ : ℝ → M) {t : ℝ} (ht : γ t ∈ U) :
    openWorldlineIntegrand θ h γ t =
      θ.1 ⟨γ t, ht⟩
        ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨γ t, ht⟩).symm
          (TauCeti.Manifold.curveVelocity I γ t)] - h (γ t) := by
  classical
  rw [openWorldlineIntegrand, dite_eq_left ht]

/-- Action of a locally defined `1`-form `θ` on `U` along a curve `γ` over `a..b`. -/
def openWorldlineAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1) (h : M → ℝ)
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, openWorldlineIntegrand θ h γ t

/-- Defining equation for `openWorldlineAction`. -/
theorem openWorldlineAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1) (h : M → ℝ)
    (γ : ℝ → M) (a b : ℝ) :
    openWorldlineAction θ h γ a b = ∫ t in a..b, openWorldlineIntegrand θ h γ t := (rfl)

private lemma localLift_tangent_velocity {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {U : Opens M} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {t₀ : ℝ} (ht₀ : γ t₀ ∈ U) :
    let γU : ℝ → U := by
      classical
      exact fun t ↦ if ht : γ t ∈ U then ⟨γ t, ht⟩ else ⟨γ t₀, ht₀⟩
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γU t₀ ∧
      ((Subtype.val : U → M) ∘ γU =ᶠ[𝓝 t₀] γ) ∧
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨γ t₀, ht₀⟩).symm
        (TauCeti.Manifold.curveVelocity I γ t₀) = TauCeti.Manifold.curveVelocity I γU t₀ := by
  classical
  intro γU
  have hev : (Subtype.val : U → M) ∘ γU =ᶠ[𝓝 t₀] γ := by
    filter_upwards [U.isOpen.preimage hγ.continuous |>.mem_nhds ht₀] with t ht
    dsimp only [Function.comp_apply, γU]; split_ifs with h' <;> first | rfl | exact absurd ht h'
  have hcont : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γU t₀ := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff U γU t₀]
    exact (hγ t₀).congr_of_eventuallyEq hev
  have hvel : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨γ t₀, ht₀⟩).symm
      (TauCeti.Manifold.curveVelocity I γ t₀) = TauCeti.Manifold.curveVelocity I γU t₀ := by
    have h1 : (TauCeti.Manifold.curveVelocity I γ t₀ : E) =
        TauCeti.Manifold.curveVelocity I ((Subtype.val : U → M) ∘ γU) t₀ :=
      Filter.EventuallyEq.curveVelocity_eq hev.symm
    have h2 : (TauCeti.Manifold.curveVelocity I ((Subtype.val : U → M) ∘ γU) t₀ : E) =
        mfderiv I I (Subtype.val : U → M) (γU t₀) (TauCeti.Manifold.curveVelocity I γU t₀) := by
      simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using
        TauCeti.Manifold.curveVelocityWithin_map
          (contMDiff_subtype_val (n := ∞).mdifferentiableAt (by simp))
          uniqueDiffWithinAt_univ
          (hcont.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
    have h3 : ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨γ t₀, ht₀⟩).symm
        (TauCeti.Manifold.curveVelocity I γ t₀) : E) = TauCeti.Manifold.curveVelocity I γ t₀ :=
      TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply _ _
    have h4 : (mfderiv I I (Subtype.val : U → M) (γU t₀)
        (TauCeti.Manifold.curveVelocity I γU t₀) : E) =
        TauCeti.Manifold.curveVelocity I γU t₀ := by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply _ _
    exact h3.trans (h1.trans (h2.trans h4))
  exact ⟨hcont, hev, hvel⟩

private lemma openForm_apply_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1) {p q : U} (hpq : p = q)
    {v : TangentSpace I p} {w : TangentSpace I q}
    (hvw : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p v =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) q w) :
    θ.1 p ![v] = θ.1 q (fun _ ↦ w) := by
  cases hpq; rw [(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p).injective hvw,
    singleton_vec_eq_const]

/-- `openWorldlineIntegrand θ h γ` is continuous and interval integrable on `uIcc a b` when
`γ` is `C¹`, `γ '' uIcc a b ⊆ U`, and `h ∘ γ` is continuous on `uIcc a b`. -/
theorem intervalIntegrable_openWorldlineIntegrand {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1)
    {h : M → ℝ} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ}
    (hh : ContinuousOn (fun t ↦ h (γ t)) (uIcc a b)) (hsub : γ '' uIcc a b ⊆ U) :
    IntervalIntegrable (openWorldlineIntegrand θ h γ) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t₀ ht₀ ↦ ?_
  have ht₀U : γ t₀ ∈ U := hsub (mem_image_of_mem γ ht₀)
  classical
  let γU : ℝ → U := fun t ↦ if ht : γ t ∈ U then ⟨γ t, ht⟩ else ⟨γ t₀, ht₀U⟩
  obtain ⟨hcontU, -, -⟩ := localLift_tangent_velocity hγ ht₀U
  have hθ_cont : ContinuousAt (fun t ↦ θ.1 (γU t) fun _ ↦ TauCeti.Manifold.curveVelocity I γU t)
      t₀ :=
    TauCeti.continuousAt_apply_curveVelocity ((θ.isSmoothForm.of_le (by simp)).contMDiff _) hcontU
  have hev_form : (fun t ↦ openWorldlineIntegrand θ h γ t + h (γ t)) =ᶠ[𝓝 t₀]
      fun t ↦ θ.1 (γU t) fun _ ↦ TauCeti.Manifold.curveVelocity I γU t := by
    filter_upwards [U.isOpen.preimage hγ.continuous |>.mem_nhds ht₀U] with t ht
    rw [openWorldlineIntegrand_apply_of_mem θ h γ ht, sub_add_cancel]
    have ht_eq : ⟨γ t, ht⟩ = γU t := by
      dsimp only [γU]; split_ifs with h' <;> first | rfl | exact absurd ht h'
    have hev_t : γU =ᶠ[𝓝 t]
        fun s ↦ if hs : γ s ∈ U then ⟨γ s, hs⟩ else (⟨γ t, ht⟩ : U) := by
      filter_upwards [U.isOpen.preimage hγ.continuous |>.mem_nhds ht] with s hs
      dsimp only [γU]; split_ifs with h1 <;> first | rfl | exact absurd hs h1
    have hvel_t := (localLift_tangent_velocity hγ ht).2.2
    rw [← Filter.EventuallyEq.curveVelocity_eq hev_t] at hvel_t
    refine openForm_apply_eq θ ht_eq ?_
    rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact ((hθ_cont.congr hev_form.symm).continuousWithinAt.sub (hh t₀ ht₀)).congr
    (fun _ _ ↦ by simp) (by simp)

/-- Additivity of `openWorldlineAction` over adjacent intervals inside `U`. -/
theorem openWorldlineAction_add_adjacent {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U : Opens M} (θ : TauCeti.SmoothForm I U ℝ 1)
    {h : M → ℝ} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h) {a b c : ℝ}
    (hab : γ '' uIcc a b ⊆ U) (hbc : γ '' uIcc b c ⊆ U) :
    openWorldlineAction θ h γ a b + openWorldlineAction θ h γ b c =
      openWorldlineAction θ h γ a c := by
  rw [openWorldlineAction_def, openWorldlineAction_def, openWorldlineAction_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_openWorldlineIntegrand θ hγ (hh.comp hγ.continuous).continuousOn hab)
    (intervalIntegrable_openWorldlineIntegrand θ hγ (hh.comp hγ.continuous).continuousOn hbc)

private lemma openPullback_inclusion_apply_eq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U V : Opens M} (hUV : U ≤ V)
    (θ : TauCeti.SmoothForm I V ℝ 1) {p : U} {q : V} (hpq : Opens.inclusion hUV p = q)
    (v : TangentSpace I p) {w : TangentSpace I (q : M)}
    (hvw : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p v = w) :
    (TauCeti.SmoothForm.mpullback (Opens.inclusion hUV) (contMDiff_inclusion hUV) θ).1 p ![v] =
      θ.1 q ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) q).symm w] := by
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_apply]
  cases hpq
  rw [← hvw, TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- On an overlap `U_α ⊓ U_β`, if `θ_β - θ_α = d g_αβ`, then the difference of open-patch
worldline actions equals `g_αβ (γ b) - g_αβ (γ a)`. -/
theorem openWorldlineAction_sub_eq_of_gauge {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U_α U_β : Opens M}
    (θ_α : TauCeti.SmoothForm I U_α ℝ 1) (θ_β : TauCeti.SmoothForm I U_β ℝ 1)
    {g_αβ h : M → ℝ} {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hh : Continuous h)
    (hg : ContMDiff I 𝓘(ℝ) 1 (fun x : ↥(U_α ⊓ U_β) ↦ g_αβ x.1))
    (hsub : γ '' uIcc a b ⊆ (U_α ⊓ U_β : Opens M))
    (h_gauge : ∀ x : ↥(U_α ⊓ U_β),
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
        (contMDiff_inclusion inf_le_right) θ_β).1 x -
        (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion inf_le_left) θ_α).1 x =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : ↥(U_α ⊓ U_β) ↦ g_αβ y.1) x) :
    openWorldlineAction θ_β h γ a b - openWorldlineAction θ_α h γ a b =
      g_αβ (γ b) - g_αβ (γ a) := by
  have hiα := intervalIntegrable_openWorldlineIntegrand θ_α hγ
    (hh.comp hγ.continuous).continuousOn (hsub.trans inf_le_left)
  have hiβ := intervalIntegrable_openWorldlineIntegrand θ_β hγ
    (hh.comp hγ.continuous).continuousOn (hsub.trans inf_le_right)
  rw [openWorldlineAction_def, openWorldlineAction_def, ← intervalIntegral.integral_sub hiβ hiα]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g_αβ ∘ γ) (fun t ht ↦ ?_)
    (hiβ.sub hiα)
  have ht_ov : γ t ∈ (U_α ⊓ U_β : Opens M) := hsub (mem_image_of_mem γ ht)
  let x : ↥(U_α ⊓ U_β) := ⟨γ t, ht_ov⟩
  classical
  let γU : ℝ → ↥(U_α ⊓ U_β) :=
    fun s ↦ if hs : γ s ∈ (U_α ⊓ U_β : Opens M) then ⟨γ s, hs⟩ else x
  obtain ⟨hcontU, hev, hvel⟩ := localLift_tangent_velocity hγ ht_ov
  have hcomp_deriv : HasDerivAt ((fun y : ↥(U_α ⊓ U_β) ↦ g_αβ y.1) ∘ γU)
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : ↥(U_α ⊓ U_β) ↦ g_αβ y.1)
        (γU t) ![TauCeti.Manifold.curveVelocity I γU t]) t := by
    rw [TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact TauCeti.Manifold.hasDerivAt_comp_curve ((hg (γU t)).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hcontU.mdifferentiableAt one_ne_zero))
  have hvw : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (γU t)
      (TauCeti.Manifold.curveVelocity I γU t) = TauCeti.Manifold.curveVelocity I γ t := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, ← hvel,
      TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
  have hγU_at : γU t = x := dite_eq_left ht_ov
  refine (hcomp_deriv.congr_of_eventuallyEq
    (hev.symm.mono fun s hs ↦ congrArg g_αβ hs)).congr_deriv ?_
  rw [← h_gauge (γU t), ContinuousAlternatingMap.sub_apply,
    openPullback_inclusion_apply_eq inf_le_right θ_β (by rw [hγU_at]) _ hvw,
    openPullback_inclusion_apply_eq inf_le_left θ_α (by rw [hγU_at]) _ hvw,
    openWorldlineIntegrand_apply_of_mem θ_β h γ ht_ov.2,
    openWorldlineIntegrand_apply_of_mem θ_α h γ ht_ov.1]
  ring

/-- **Two-patch Wu–Yang action on open patches `U_α, U_β`**. -/
def openWuYangTwoPatchAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U_α U_β : Opens M} (θ_α : TauCeti.SmoothForm I U_α ℝ 1)
    (θ_β : TauCeti.SmoothForm I U_β ℝ 1) (g_αβ h : M → ℝ) (γ : ℝ → M)
    (T_I t' T_F : ℝ) : ℝ :=
  openWorldlineAction θ_α h γ T_I t' + openWorldlineAction θ_β h γ t' T_F + g_αβ (γ t')

/-- Defining equation for `openWuYangTwoPatchAction`. -/
theorem openWuYangTwoPatchAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U_α U_β : Opens M} (θ_α : TauCeti.SmoothForm I U_α ℝ 1)
    (θ_β : TauCeti.SmoothForm I U_β ℝ 1) (g_αβ h : M → ℝ) (γ : ℝ → M)
    (T_I t' T_F : ℝ) :
    openWuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t' T_F =
      openWorldlineAction θ_α h γ T_I t' + openWorldlineAction θ_β h γ t' T_F + g_αβ (γ t') :=
  (rfl)

/-- **Switching-time independence on open patches**: shifting the switching time from `t₁` to `t₂`
inside `U_α ⊓ U_β` leaves `openWuYangTwoPatchAction` strictly invariant. -/
theorem openWuYangTwoPatchAction_switching_time_indep {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U_α U_β : Opens M}
    (θ_α : TauCeti.SmoothForm I U_α ℝ 1) (θ_β : TauCeti.SmoothForm I U_β ℝ 1)
    {g_αβ h : M → ℝ} {γ : ℝ → M} {T_I t₁ t₂ T_F : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hh : Continuous h) (hg : ContMDiff I 𝓘(ℝ) 1 (fun x : ↥(U_α ⊓ U_β) ↦ g_αβ x.1))
    (hα₁ : γ '' uIcc T_I t₁ ⊆ U_α) (hα₂ : γ '' uIcc t₁ t₂ ⊆ U_α)
    (hβ₁ : γ '' uIcc t₂ T_F ⊆ U_β) (hβ₂ : γ '' uIcc t₁ t₂ ⊆ U_β)
    (h_gauge : ∀ x : ↥(U_α ⊓ U_β),
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
        (contMDiff_inclusion inf_le_right) θ_β).1 x -
        (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion inf_le_left) θ_α).1 x =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : ↥(U_α ⊓ U_β) ↦ g_αβ y.1) x) :
    openWuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t₁ T_F =
      openWuYangTwoPatchAction θ_α θ_β g_αβ h γ T_I t₂ T_F := by
  have hov : γ '' uIcc t₁ t₂ ⊆ (U_α ⊓ U_β : Opens M) :=
    fun _ ⟨t, ht, hx⟩ ↦ hx ▸ ⟨hα₂ (mem_image_of_mem γ ht), hβ₂ (mem_image_of_mem γ ht)⟩
  have hdiff := openWorldlineAction_sub_eq_of_gauge θ_α θ_β hγ hh hg hov h_gauge
  rw [openWuYangTwoPatchAction_def, openWuYangTwoPatchAction_def,
    ← openWorldlineAction_add_adjacent θ_α hγ hh hα₁ hα₂,
    ← openWorldlineAction_add_adjacent θ_β hγ hh hβ₂ hβ₁]
  linarith

/-- **Wu–Yang Patch System (`alvarez1985topological`, `arXiv:2301.04143` Sec. 2)**:
an open cover `U` of `(M, σ)` equipped with local symplectic potentials `θ α`
(`d(θ α) = σ|_{U α}`), smooth overlap gauge transformations `g α β` (`θ_β - θ_α = d(g α β)`
on `U α ⊓ U β`), and `2πℤ`-valued Čech coboundary conditions on triple overlaps. -/
structure WuYangPatchSystem {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) (ι : Type*) where
  /-- Indexed open cover of `M`. -/
  U : ι → Opens M
  /-- Every point of `M` belongs to at least one patch. -/
  covers : ∀ x : M, ∃ α : ι, x ∈ U α
  /-- Local symplectic potential `1`-form on each patch `U α`. -/
  θ : ∀ α : ι, TauCeti.SmoothForm I (U α) ℝ 1
  /-- Each local potential satisfies `d(θ α) = σ|_{U α}`. -/
  d_θ_eq : ∀ α : ι,
    TauCeti.mextDerivₗ I 1 (θ α) =
      TauCeti.SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val σ
  /-- Smooth transition functions on overlaps. -/
  g : ι → ι → M → ℝ
  /-- Smoothness of `g α β` on the overlap `U α ⊓ U β`. -/
  g_smooth : ∀ α β : ι, ContMDiff I 𝓘(ℝ) ∞ (fun x : ↥(U α ⊓ U β) ↦ g α β x.1)
  /-- Compatibility `θ_β - θ_α = d(g α β)` on each double overlap `U α ⊓ U β`. -/
  gauge_eq : ∀ α β : ι, ∀ x : ↥(U α ⊓ U β),
    (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
      (contMDiff_inclusion inf_le_right) (θ β)).1 x -
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
        (contMDiff_inclusion inf_le_left) (θ α)).1 x =
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : ↥(U α ⊓ U β) ↦ g α β y.1) x
  /-- Triple-overlap `2πℤ` cocycle condition. -/
  cocycle : ∀ α β γ : ι, ∀ x ∈ (U α ⊓ U β ⊓ U γ : Opens M),
    ∃ k : ℤ, g α β x + g β γ x - g α γ x = (k : ℝ) * (2 * Real.pi)

/-- On any single patch `U α`, the self-transition function `g α α` takes values in `2πℤ`. -/
theorem WuYangPatchSystem.g_self_mod_two_pi {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) (α : ι) {x : M} (hx : x ∈ sys.U α) :
    ∃ k : ℤ, sys.g α α x = (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := sys.cocycle α α α x ⟨⟨hx, hx⟩, hx⟩; exact ⟨k, by linarith⟩

/-- **Partitioned Wu–Yang action** along a chain of patches `α : Fin (n + 1) → ι` and
partition times `t : Fin (n + 2) → ℝ`. -/
def wuYangPartitionAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) (h : M → ℝ) (γ : ℝ → M) {n : ℕ}
    (α : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ) : ℝ :=
  (∑ i : Fin (n + 1), openWorldlineAction (sys.θ (α i)) h γ (t i.castSucc) (t i.succ)) +
    ∑ j : Fin n, sys.g (α j.castSucc) (α j.succ) (γ (t j.succ.castSucc))

/-- Defining equation for `wuYangPartitionAction`. -/
theorem wuYangPartitionAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) (h : M → ℝ) (γ : ℝ → M) {n : ℕ}
    (α : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ) :
    wuYangPartitionAction sys h γ α t =
      (∑ i : Fin (n + 1), openWorldlineAction (sys.θ (α i)) h γ (t i.castSucc) (t i.succ)) +
        ∑ j : Fin n, sys.g (α j.castSucc) (α j.succ) (γ (t j.succ.castSucc)) := (rfl)

/-- Single-patch specialization (`n = 0`) of `wuYangPartitionAction`. -/
theorem wuYangPartitionAction_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) (h : M → ℝ) (γ : ℝ → M)
    (α : Fin 1 → ι) (t : Fin 2 → ℝ) :
    wuYangPartitionAction sys h γ α t = openWorldlineAction (sys.θ (α 0)) h γ (t 0) (t 1) := by
  rw [wuYangPartitionAction_def]; simp

/-- Two-patch specialization (`n = 1`) of `wuYangPartitionAction`. -/
theorem wuYangPartitionAction_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) (h : M → ℝ) (γ : ℝ → M)
    (α : Fin 2 → ι) (t : Fin 3 → ℝ) :
    wuYangPartitionAction sys h γ α t =
      openWuYangTwoPatchAction (sys.θ (α 0)) (sys.θ (α 1)) (sys.g (α 0) (α 1)) h γ
        (t 0) (t 1) (t 2) := by
  rw [wuYangPartitionAction_def, openWuYangTwoPatchAction_def, Fin.sum_univ_two, Fin.sum_univ_one]
  simp

/-- **Strict invariance of `wuYangPartitionAction` under shifting an interior switching time**:
updating `t j.succ.castSucc` to `s'` leaves the action strictly unchanged in `ℝ`. -/
theorem wuYangPartitionAction_shift_time {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) {h : M → ℝ} {γ : ℝ → M} {n : ℕ}
    (α : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ) (j : Fin n) (s' : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h)
    (hcov₁ : γ '' uIcc (t j.castSucc.castSucc) (t j.succ.castSucc) ⊆ sys.U (α j.castSucc))
    (hcov₂ : γ '' uIcc (t j.succ.castSucc) s' ⊆ sys.U (α j.castSucc))
    (hcov₃ : γ '' uIcc s' (t j.succ.succ) ⊆ sys.U (α j.succ))
    (hcov₄ : γ '' uIcc (t j.succ.castSucc) s' ⊆ sys.U (α j.succ)) :
    wuYangPartitionAction sys h γ α (Function.update t j.succ.castSucc s') =
      wuYangPartitionAction sys h γ α t := by
  let t' := Function.update t j.succ.castSucc s'
  have htwo := openWuYangTwoPatchAction_switching_time_indep
    (sys.θ (α j.castSucc)) (sys.θ (α j.succ)) (g_αβ := sys.g (α j.castSucc) (α j.succ))
    (h := h) (γ := γ) (T_I := t j.castSucc.castSucc) (t₁ := t j.succ.castSucc) (t₂ := s')
    (T_F := t j.succ.succ) hγ hh ((sys.g_smooth _ _).of_le (by simp))
    hcov₁ hcov₂ hcov₃ hcov₄ (sys.gauge_eq _ _)
  let A : (Fin (n + 2) → ℝ) → Fin (n + 1) → ℝ :=
    fun u i ↦ openWorldlineAction (sys.θ (α i)) h γ (u i.castSucc) (u i.succ)
  let G : (Fin (n + 2) → ℝ) → Fin n → ℝ :=
    fun u k ↦ sys.g (α k.castSucc) (α k.succ) (γ (u k.succ.castSucc))
  have hsum1 : ∑ i, A t' i - ∑ i, A t i =
      (A t' j.castSucc + A t' j.succ) - (A t j.castSucc + A t j.succ) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ A t' i - A t i)
      (Finset.mem_univ j.castSucc)
    have h2 := Finset.add_sum_erase (Finset.univ.erase j.castSucc) (fun i ↦ A t' i - A t i)
      (Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne.symm, Finset.mem_univ _⟩)
    have hz : ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ, (A t' i - A t i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        have hc1 : i.castSucc ≠ j.succ.castSucc :=
          fun e ↦ hi.1 (Fin.ext (by simpa using congrArg Fin.val e))
        have hc2 : i.succ ≠ j.succ.castSucc := fun e ↦ hi.2.1
          (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val e))
        dsimp only [A, t']; rw [Function.update_of_ne hc1, Function.update_of_ne hc2, sub_self]
    rw [← Finset.sum_sub_distrib, ← h1, ← h2, hz]; ring
  have hsum2 : ∑ k, G t' k - ∑ k, G t k = G t' j - G t j := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_eq_zero (fun k hk ↦ ?_), add_zero]
    have hne : k.succ.castSucc ≠ j.succ.castSucc := fun e ↦ (Finset.mem_erase.mp hk).1
      (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using congrArg Fin.val e))
    dsimp only [G, t']; rw [Function.update_of_ne hne, sub_self]
  have hA1 : A t' j.castSucc =
      openWorldlineAction (sys.θ (α j.castSucc)) h γ (t j.castSucc.castSucc) s' := by
    dsimp only [A, t']; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp)),
      Fin.succ_castSucc, Function.update_self]
  have hA2 : A t' j.succ = openWorldlineAction (sys.θ (α j.succ)) h γ s' (t j.succ.succ) := by
    dsimp only [A, t']
    rw [Function.update_self, Function.update_of_ne (Fin.ne_of_val_ne (by simp))]
  have hA3 : A t j.castSucc = openWorldlineAction (sys.θ (α j.castSucc)) h γ
      (t j.castSucc.castSucc) (t j.succ.castSucc) := by dsimp only [A]; rw [Fin.succ_castSucc]
  have hG1 : G t' j = sys.g (α j.castSucc) (α j.succ) (γ s') := by simp [G, t']
  rw [wuYangPartitionAction_def, wuYangPartitionAction_def]
  change ∑ i, A t' i + ∑ k, G t' k = ∑ i, A t i + ∑ k, G t k
  rw [openWuYangTwoPatchAction_def, openWuYangTwoPatchAction_def] at htwo
  linarith [hsum1, hsum2, hA1, hA2, hA3, hG1, htwo]

/-- **Changing intermediate patches on a fixed time grid** leaves `wuYangPartitionAction`
invariant modulo `2 * Real.pi * ℤ`, provided the endpoint patches match (`α 0 = α' 0` and
`α (Fin.last n) = α' (Fin.last n)`). -/
theorem wuYangPartitionAction_congr_patches {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) {h : M → ℝ} {γ : ℝ → M} {n : ℕ}
    (α α' : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h)
    (h0 : α 0 = α' 0) (hlast : α (Fin.last n) = α' (Fin.last n))
    (hcov : ∀ i : Fin (n + 1), γ '' uIcc (t i.castSucc) (t i.succ) ⊆ sys.U (α i))
    (hcov' : ∀ i : Fin (n + 1), γ '' uIcc (t i.castSucc) (t i.succ) ⊆ sys.U (α' i)) :
    ∃ k : ℤ, wuYangPartitionAction sys h γ α' t - wuYangPartitionAction sys h γ α t =
      (k : ℝ) * (2 * Real.pi) := by
  have hstep : ∀ i : Fin (n + 1),
      openWorldlineAction (sys.θ (α' i)) h γ (t i.castSucc) (t i.succ) -
        openWorldlineAction (sys.θ (α i)) h γ (t i.castSucc) (t i.succ) =
      sys.g (α i) (α' i) (γ (t i.succ)) - sys.g (α i) (α' i) (γ (t i.castSucc)) := fun i ↦
    openWorldlineAction_sub_eq_of_gauge (sys.θ (α i)) (sys.θ (α' i)) hγ hh
      ((sys.g_smooth (α i) (α' i)).of_le (by simp))
      (fun x ⟨s, hs, hx⟩ ↦ hx ▸ ⟨hcov i (mem_image_of_mem γ hs), hcov' i (mem_image_of_mem γ hs)⟩)
      (sys.gauge_eq (α i) (α' i))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, sys.g (α 0) (α' 0) (γ (t 0)) = (k₀ : ℝ) * (2 * Real.pi) :=
    h0 ▸ sys.g_self_mod_two_pi (α' 0) (hcov' 0 (mem_image_of_mem γ left_mem_uIcc))
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ,
      sys.g (α (Fin.last n)) (α' (Fin.last n)) (γ (t (Fin.last (n + 1)))) =
        (k₁ : ℝ) * (2 * Real.pi) :=
    hlast ▸ sys.g_self_mod_two_pi (α' (Fin.last n))
      ((Fin.succ_last n) ▸ hcov' (Fin.last n) (mem_image_of_mem γ right_mem_uIcc))
  let D : Fin n → ℝ := fun j ↦
    sys.g (α j.castSucc) (α' j.castSucc) (γ (t j.succ.castSucc)) +
      sys.g (α' j.castSucc) (α' j.succ) (γ (t j.succ.castSucc)) -
      sys.g (α j.castSucc) (α j.succ) (γ (t j.succ.castSucc)) -
      sys.g (α j.succ) (α' j.succ) (γ (t j.succ.castSucc))
  have h_mid : ∀ j : Fin n, ∃ k : ℤ, D j = (k : ℝ) * (2 * Real.pi) := fun j ↦ by
    have hx1 := (Fin.succ_castSucc j) ▸ hcov j.castSucc (mem_image_of_mem γ right_mem_uIcc)
    have hx2 := (Fin.succ_castSucc j) ▸ hcov' j.castSucc (mem_image_of_mem γ right_mem_uIcc)
    obtain ⟨ka, hka⟩ := sys.cocycle (α j.castSucc) (α' j.castSucc) (α' j.succ) _
      ⟨⟨hx1, hx2⟩, hcov' j.succ (mem_image_of_mem γ left_mem_uIcc)⟩
    obtain ⟨kb, hkb⟩ := sys.cocycle (α j.castSucc) (α j.succ) (α' j.succ) _
      ⟨⟨hx1, hcov j.succ (mem_image_of_mem γ left_mem_uIcc)⟩,
        hcov' j.succ (mem_image_of_mem γ left_mem_uIcc)⟩
    refine ⟨ka - kb, ?_⟩; dsimp only [D]; push_cast; linarith
  choose km hkm using h_mid
  refine ⟨k₁ - k₀ + ∑ j : Fin n, km j, ?_⟩
  rw [wuYangPartitionAction_def, wuYangPartitionAction_def]
  have hsub1 :
      ∑ i : Fin (n + 1), openWorldlineAction (sys.θ (α' i)) h γ (t i.castSucc) (t i.succ) -
        ∑ i : Fin (n + 1), openWorldlineAction (sys.θ (α i)) h γ (t i.castSucc) (t i.succ) =
      (sys.g (α (Fin.last n)) (α' (Fin.last n)) (γ (t (Fin.last (n + 1)))) -
        sys.g (α 0) (α' 0) (γ (t 0))) +
      ∑ j : Fin n, (sys.g (α j.castSucc) (α' j.castSucc) (γ (t j.succ.castSucc)) -
        sys.g (α j.succ) (α' j.succ) (γ (t j.succ.castSucc))) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hstep, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp_rw [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]; ring
  have hsub2 := (Finset.sum_sub_distrib (s := Finset.univ)
    (fun j : Fin n ↦ sys.g (α' j.castSucc) (α' j.succ) (γ (t j.succ.castSucc)))
    (fun j : Fin n ↦ sys.g (α j.castSucc) (α j.succ) (γ (t j.succ.castSucc)))).symm
  have hD : ∑ j : Fin n, D j =
      ∑ j : Fin n, (sys.g (α j.castSucc) (α' j.castSucc) (γ (t j.succ.castSucc)) -
        sys.g (α j.succ) (α' j.succ) (γ (t j.succ.castSucc))) +
      ∑ j : Fin n, (sys.g (α' j.castSucc) (α' j.succ) (γ (t j.succ.castSucc)) -
        sys.g (α j.castSucc) (α j.succ) (γ (t j.succ.castSucc))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [D]; ring
  have hsum_km : ∑ j : Fin n, D j = (∑ j : Fin n, (km j : ℝ)) * (2 * Real.pi) := by
    simp_rw [hkm, ← Finset.sum_mul]
  push_cast; linarith [hsub1, hsub2, hD, hk₀, hk₁, hsum_km]

end WuYangOpenPatch

end Papers.arxiv_2301_04143
