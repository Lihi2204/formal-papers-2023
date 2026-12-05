module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v1), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JacobiManifold.Poissonization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_04177.ReconstructionConnection

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reconstruction Process for Scaling Symmetries

Formalization of Section 7.2.2 of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v1`), building on Sections 7.1 and 7.2.1 in
`Papers.«arxiv-2307.04177».ReconstructionConnection`.

## Main contents

- **Solving the reconstruction problem** (Section 7.2.2): `scalingHorizontalLiftUnits`,
  `flatScalingConnectionUnits_scalingHorizontalLiftUnits`,
  `isMIntegralCurveOn_poissonReconstruct_integral`,
  `isMIntegralCurveOn_scalingReconstruct_integral` (`\label{exp}`),
  `isMIntegralCurveOn_hamiltonianScalingFunction` (`\label{r2}`/`\label{G1}`),
  `symplecticPoissonBracket_scaling_eq_neg_reeb`, `scalingReconstruct_apply_reeb_integral`
  (`\label{exp2}`), `isMIntegralCurveOn_scalingReconstruct_reeb_integral`,
  `trivializedJacobiBracket`, `trivializedJacobiBracket_proj`,
  `isJacobiBracket_trivializedJacobiBracket`, `poissonScalingReconstruct_apply_reeb_integral`.

## Formalization notes

- **Section 7.2.2 (L2195, L2200, `\label{exp}`, L2226)**: Line 2187 gives
  `{F, H}_S = X_H^sig(F) = f F` (`f = {F, H}_S / F`, L2191), whereas L2200 and `\label{exp}`
  invert the bracket to `{H, F}_S`, and L2226 writes `{H, F}_S = -F (ℛ(h_H) ∘ p_S)` whereas
  `ℛ(h_H) ∘ p_S = X_F^sig(H / F) = {H, F}_S / F = -{F, H}_S / F` gives
  `{F, H}_S = -F (ℛ(h_H) ∘ p_S)`. The two sign flips cancel in `\label{exp2}`, so `\label{exp2}`
  holds verbatim while `\label{exp}` holds with `{F, H}_S`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold MeasureTheory Set TauCeti
  VectorField
open scoped ContDiff Interval Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 3. Solving the reconstruction problem (Section 7.2.2) -/

section ScalingReconstruction

section HorizontalLiftAndReconstruction

variable {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]

section HorizontalLiftUnits

variable (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
  {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_S unitsRealCharacter F)

/-- **Horizontal lift `φ(t) = (F, p_S)⁻¹(F x₀, γ t)`** for an `ℝˣ`-scaling bundle
(Section 7.2.2, L2160). -/
def scalingHorizontalLiftUnits (x₀ : S) (γ : ℝ → C) (t : ℝ) : S :=
  (scalingTrivializationUnits q_S hF).symm (Units.mk0 (F x₀) (hF.apply_ne_zero x₀), γ t)

theorem scalingHorizontalLiftUnits_zero (x₀ : S) {γ : ℝ → C} (hγ0 : γ 0 = q_S.proj x₀) :
    scalingHorizontalLiftUnits q_S hF x₀ γ 0 = x₀ := by
  rw [scalingHorizontalLiftUnits, hγ0, ← scalingTrivializationUnits_apply]
  exact (scalingTrivializationUnits q_S hF).left_inv x₀

@[simp] theorem proj_scalingHorizontalLiftUnits (x₀ : S) (γ : ℝ → C) (t : ℝ) :
    q_S.proj (scalingHorizontalLiftUnits q_S hF x₀ γ t) = γ t := by
  rw [scalingHorizontalLiftUnits, scalingTrivializationUnits_symm_apply, q_S.proj_smul,
    proj_scalingGlobalSectionUnits]

@[simp] theorem apply_scalingHorizontalLiftUnits (x₀ : S) (γ : ℝ → C) (t : ℝ) :
    F (scalingHorizontalLiftUnits q_S hF x₀ γ t) = F x₀ := by
  rw [scalingHorizontalLiftUnits, scalingTrivializationUnits_symm_apply, hF.apply_smul,
    unitsRealCharacter_eval, Units.val_mk0, apply_scalingGlobalSectionUnits, mul_one]

theorem contMDiffOn_scalingHorizontalLiftUnits (x₀ : S) {γ : ℝ → C} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) IM 1 (scalingHorizontalLiftUnits q_S hF x₀ γ) s :=
  ((scalingTrivializationUnits q_S hF).symm.contMDiff.of_le (by simp)).comp_contMDiffOn
    (contMDiffOn_const.prodMk hγ)

/-- Horizontality of `φ(t)` with respect to `flatScalingConnectionUnits`
(Section 7.2.2, L2168). -/
theorem flatScalingConnectionUnits_scalingHorizontalLiftUnits (x₀ : S) {γ : ℝ → C} {s : Set ℝ}
    (hs : IsOpen s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 γ s) {t : ℝ} (ht : t ∈ s) :
    (flatScalingConnectionUnits q_S hF).connForm (scalingHorizontalLiftUnits q_S hF x₀ γ t)
      (mfderiv 𝓘(ℝ, ℝ) IM (scalingHorizontalLiftUnits q_S hF x₀ γ) t (1 : ℝ)) = 0 := by
  have hφ_at := ((contMDiffOn_scalingHorizontalLiftUnits q_S hF x₀ hγ t ht).contMDiffAt
    (hs.mem_nhds ht)).mdifferentiableAt one_ne_zero
  let one_t : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  have hc := mvfderiv_comp_apply t (F.contMDiff.mdifferentiableAt (by simp)) hφ_at one_t
  rw [show (F : S → ℝ) ∘ scalingHorizontalLiftUnits q_S hF x₀ γ = fun _ : ℝ ↦ F x₀ from
    funext fun u ↦ apply_scalingHorizontalLiftUnits q_S hF x₀ γ u, mvfderiv_const,
    zero_apply] at hc
  change ((flatScalingConnectionUnits q_S hF).connForm (scalingHorizontalLiftUnits q_S hF x₀ γ t)
    (mfderiv 𝓘(ℝ, ℝ) IM (scalingHorizontalLiftUnits q_S hF x₀ γ) t one_t) : ℝ) = (0 : ℝ)
  rw [flatScalingConnectionUnits_connForm_apply, ← hc, mul_zero]

end HorizontalLiftUnits

section ReconstructCurves

variable [IsManifold IM ∞ S] [IsManifold IC ∞ C]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC]
  [T2Space S] [BoundarylessManifold IM S] [T2Space C] [BoundarylessManifold IC C]
  [ContMDiffConstSMul IM ∞ ℝˣ S]

/-- **Repaired trajectory reconstruction formula `\label{exp}` for Poisson scaling systems**
(Section 7.2.2, eq. `\label{exp}` and L2264–2270). -/
theorem isMIntegralCurveOn_poissonReconstruct_integral
    (q_P : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {B_P : C^∞⟮IM, S; ℝ⟯ →ₗ[ℝ] C^∞⟮IM, S; ℝ⟯ →ₗ[ℝ] C^∞⟮IM, S; ℝ⟯} {H : C^∞⟮IM, S; ℝ⟯}
    (hPois : IsPoissonScalingAction q_P unitsRealCharacter B_P H)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_P unitsRealCharacter F)
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (h0 : (0 : ℝ) ∈ s) (x₀ : S)
    {γ : ℝ → C} (hγ0 : γ 0 = q_P.proj x₀)
    (hγ : IsMIntegralCurveOn γ
      (hPois.isKirillovBracket_paperKirillovBracket.symbolVectorField hPois.reducedSection) s)
    (hγ_diff : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 γ s) :
    let φ := scalingHorizontalLiftUnits q_P hF x₀ γ
    let Γ : ℝ → S := fun t ↦
      Units.mk0 (Real.exp ((1 / F x₀) * ∫ u in (0 : ℝ)..t, B_P F H (φ u)))
        (Real.exp_ne_zero _) • φ t
    Γ 0 = x₀ ∧ IsMIntegralCurveOn Γ
        (poissonHamiltonianRight hPois.isHomogeneousBracket.isPoissonBracket H) s := by
  intro φ Γ
  let X := poissonHamiltonianRight hPois.isHomogeneousBracket.isPoissonBracket H
  let α : ℝ → ℝ := fun t ↦ (1 / F x₀) * ∫ u in (0 : ℝ)..t, B_P F H (φ u)
  let g : ℝ → ℝˣ := fun t ↦ Units.mk0 (Real.exp (α t)) (Real.exp_ne_zero _)
  let e := (Units.isOpenEmbedding_val (R := ℝ)).toOpenPartialHomeomorph Units.val
  have hφ_diff := contMDiffOn_scalingHorizontalLiftUnits q_P hF x₀ hγ_diff
  have hint_cont : ContinuousOn (fun u ↦ B_P F H (φ u)) s :=
    (B_P F H).contMDiff.continuous.comp_continuousOn hφ_diff.continuousOn
  have hα_deriv : ∀ t ∈ s, HasDerivAt α ((1 / F x₀) * B_P F H (φ t)) t := fun t ht ↦ by
    simpa [α] using (intervalIntegral.integral_hasDerivAt_right
      (hint_cont.mono (hs_ord.uIcc_subset h0 ht)).intervalIntegrable
      (hint_cont.stronglyMeasurableAtFilter hs t ht)
      ((hint_cont t ht).continuousAt (hs.mem_nhds ht))).const_mul (1 / F x₀)
  have hg_val_deriv : ∀ t ∈ s, HasDerivAt (fun u ↦ (g u : ℝ))
      (Real.exp (α t) * ((1 / F x₀) * B_P F H (φ t))) t := fun t ht ↦
    (Real.hasDerivAt_exp (α t)).comp t (hα_deriv t ht)
  have hg_diff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g s := fun t ht ↦ by
    have h1 : ContDiffAt ℝ 1 (fun u : ℝ ↦ (g u : ℝ)) t := by
      rw [contDiffAt_one_iff]
      refine ⟨fun u ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Real.exp (α u) * ((1 / F x₀) * B_P F H (φ u))), s, hs.mem_nhds ht, ?_,
        fun u hu ↦ (hg_val_deriv u hu).hasFDerivAt⟩
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
        ((Real.continuous_exp.comp_continuousOn (fun u hu ↦
          (hα_deriv u hu).continuousAt.continuousWithinAt)).mul (continuousOn_const.mul hint_cont))
    have he_symm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (e.symm ∘ fun u : ℝ ↦ (g u : ℝ)) t :=
      ((contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, ℝ)) (n := (1 : ℕ∞ω))
        (Units.isOpenEmbedding_val (R := ℝ))).contMDiffAt
        ((Units.isOpenEmbedding_val (R := ℝ)).isOpen_range.mem_nhds ⟨g t, rfl⟩)).comp t
        (contMDiffAt_iff_contDiffAt.mpr h1)
    rw [show (e.symm ∘ fun u : ℝ ↦ (g u : ℝ)) = g from funext fun u ↦ e.left_inv (mem_univ (g u))]
      at he_symm
    exact he_symm.contMDiffWithinAt
  have hg0 : g 0 = 1 := by ext; simp [g, α]
  have hX_inv : ∀ (r : ℝˣ) (x : S), mfderiv IM IM (fun y : S ↦ r • y) x (X x) = X (r • x) := by
    intro r x; apply tangentToPointDerivation_injective (r • x); ext (K : C^∞⟮IM, S; ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      ← mvfderiv_comp_apply x (K.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_const_smul (I := IM) (n := ∞) r).mdifferentiableAt (by simp)) (X x),
      show ⇑K ∘ (fun y : S ↦ r • y) = ⇑(K.comp (smulMap r)) from funext fun y ↦ by simp,
      mvfderiv_poissonHamiltonianRight, mvfderiv_poissonHamiltonianRight]
    have hH_comp : H.comp (smulMap r) = unitsRealCharacter.eval r • H := ContMDiffMap.ext fun y ↦ by
      have hm := hPois.hamiltonian_mem; rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
      simp [smulMap_apply, hm]
    have hbr := congrArg (fun f : C^∞⟮IM, S; ℝ⟯ ↦ f x)
      (hPois.isHomogeneousBracket.bracket_comp_smulMap r K H)
    rw [hH_comp, map_smul] at hbr
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
      smulMap_apply] at hbr
    exact mul_left_cancel₀ (unitsRealCharacter.eval_ne_zero r) hbr
  have hg_ode : ∀ t ∈ s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝˣ ↦ g t * h) 1
        ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t))) := by
    intro t ht
    have hval_at : ∀ u : ℝˣ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) u := fun _ ↦
      (Units.contMDiff_val (𝕜 := ℝ) (R := ℝ) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have he_inj : ∀ (u : ℝˣ) {v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ) u},
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) u v₁ =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) u v₂ → v₁ = v₂ := by
      intro u v₁ v₂ hv
      have hleft_inv : ∀ v : TangentSpace 𝓘(ℝ, ℝ) u,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e.symm (u : ℝ)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) u v) = v := fun v ↦ by
        have hc := mfderiv_comp_apply u
          (((contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, ℝ)) (n := ∞)
            (Units.isOpenEmbedding_val (R := ℝ))).contMDiffAt
            ((Units.isOpenEmbedding_val (R := ℝ)).isOpen_range.mem_nhds ⟨u, rfl⟩)).mdifferentiableAt
            (by simp)) (hval_at u) v
        rw [show e.symm ∘ (Units.val : ℝˣ → ℝ) = id from funext fun w ↦ e.left_inv (mem_univ w),
          mfderiv_id, ContinuousLinearMap.id_apply] at hc; exact hc.symm
      rw [← hleft_inv v₁, ← hleft_inv v₂, hv]
    apply he_inj (g t)
    have hg_at := ((hg_diff t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt one_ne_zero
    let one_t : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    have hvg : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val ∘ g) t one_t : ℝ) =
        Real.exp (α t) * ((1 / F x₀) * B_P F H (φ t)) := by
      rw [show (Units.val ∘ g : ℝ → ℝ) = fun u ↦ (g u : ℝ) from rfl,
        (hg_val_deriv t ht).hasFDerivAt.hasMFDerivAt.mfderiv]
      change (toSpanSingleton ℝ (Real.exp (α t) * ((1 / F x₀) * B_P F H (φ t))) 1 : ℝ) = _
      rw [toSpanSingleton_apply, one_smul]
    have hcomp_l := mfderiv_comp_apply t (hval_at (g t)) hg_at one_t
    have hcomp_r := mfderiv_comp_apply_of_eq (1 : ℝˣ) (hval_at (g t)) mdifferentiableAt_mul_left
      (mul_one (g t)) ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t)))
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝˣ ↦ (g t : ℝ) * (h : ℝ)) 1
        ((g t : ℝ) • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1) :=
      (hval_at 1).hasMFDerivAt.const_smul (g t : ℝ)
    rw [show ((Units.val : ℝˣ → ℝ) ∘ fun h : ℝˣ ↦ g t * h) =
        fun h : ℝˣ ↦ (g t : ℝ) * (h : ℝ) from funext fun h ↦ Units.val_mul (g t) h,
      hlin.mfderiv] at hcomp_r
    have hval1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1
        ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t))) : ℝ) =
        ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t)) : ℝ) := by
      have h := mvfderiv_unitsRealCharacter_one
        ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t)))
      rw [show unitsRealCharacter.eval = (Units.val : ℝˣ → ℝ) from
        funext fun u ↦ unitsRealCharacter_eval u] at h; exact h
    have hlhs : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) (g t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t one_t) : ℝ) =
        Real.exp (α t) * ((1 / F x₀) * B_P F H (φ t)) :=
      (congrArg (fun w ↦ (w : ℝ)) hcomp_l.symm).trans hvg
    let c_val : ℝ := ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t)) : ℝ)
    have hrhs : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) (g t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : ℝˣ ↦ g t * h) 1
          ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t)))) : ℝ) =
        (g t : ℝ) * c_val := by
      have h1 : (((g t : ℝ) • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1)
          ((flatScalingConnectionUnits q_P hF).connForm (φ t) (X (φ t))) : ℝ) =
          (g t : ℝ) * c_val := by
        rw [smul_apply]; change (g t : ℝ) * _ = _; rw [hval1]
      exact (congrArg (fun w ↦ (w : ℝ)) hcomp_r.symm).trans h1
    have hmid : Real.exp (α t) * ((1 / F x₀) * B_P F H (φ t)) = (g t : ℝ) * c_val := by
      dsimp only [c_val, g]
      rw [flatScalingConnectionUnits_connForm_apply, apply_scalingHorizontalLiftUnits,
        mvfderiv_poissonHamiltonianRight, Units.val_mk0]; ring
    exact hlhs.trans (hmid.trans hrhs.symm)
  exact isMIntegralCurveOn_reconstruct q_P (flatScalingConnectionUnits q_P hF) hX_inv
    hPois.mfderiv_proj_systemHamiltonian hs x₀ hγ hφ_diff
    (scalingHorizontalLiftUnits_zero q_P hF x₀ hγ0)
    (fun t _ ↦ proj_scalingHorizontalLiftUnits q_P hF x₀ γ t)
    (fun t ht ↦ flatScalingConnectionUnits_scalingHorizontalLiftUnits q_P hF x₀ hs hγ_diff ht)
    hg_diff hg0 hg_ode

/-- **Repaired symplectic trajectory reconstruction formula `\label{exp}`** (Section 7.2.2). -/
theorem isMIntegralCurveOn_scalingReconstruct_integral
    (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S unitsRealCharacter sig H)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_S unitsRealCharacter F)
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (h0 : (0 : ℝ) ∈ s) (x₀ : S)
    {γ : ℝ → C} (hγ0 : γ 0 = q_S.proj x₀)
    (hγ : IsMIntegralCurveOn γ
      (hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection) s)
    (hγ_diff : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 γ s) :
    let φ := scalingHorizontalLiftUnits q_S hF x₀ γ
    let B_S := SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate
    let Γ : ℝ → S := fun t ↦
      Units.mk0 (Real.exp ((1 / F x₀) * ∫ u in (0 : ℝ)..t, B_S F H (φ u)))
        (Real.exp_ne_zero _) • φ t
    Γ 0 = x₀ ∧ IsMIntegralCurveOn Γ (sig.hamiltonianVectorField H) s := by
  intro φ B_S Γ
  have hrec := isMIntegralCurveOn_poissonReconstruct_integral q_S hSymp.isPoissonScalingAction
    hF hs hs_ord h0 x₀ hγ0 hγ hγ_diff
  rw [show poissonHamiltonianRight
      hSymp.isPoissonScalingAction.isHomogeneousBracket.isPoissonBracket H =
      sig.hamiltonianVectorField H from funext fun x ↦
    poissonHamiltonianRight_symplecticPoissonBracket sig hSymp.isSymplectic.isClosed
      hSymp.isSymplectic.isNondegenerate H x] at hrec
  exact hrec

/-- **Remark `\label{r2}` / eq. `\label{G1}`** (Section 7.2.2, L2211–2219): when `H` itself is a
scaling function (`F = H`), `φ(t) = (H, p_S)⁻¹(H x₀, γ t)` is an integral curve of `X_H^sig`. -/
theorem isMIntegralCurveOn_hamiltonianScalingFunction
    (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S unitsRealCharacter sig H)
    (hH : IsScalingFunction q_S unitsRealCharacter H)
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (h0 : (0 : ℝ) ∈ s) (x₀ : S)
    {γ : ℝ → C} (hγ0 : γ 0 = q_S.proj x₀)
    (hγ : IsMIntegralCurveOn γ
      (hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection) s)
    (hγ_diff : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 γ s) :
    let φ := scalingHorizontalLiftUnits q_S hH x₀ γ
    φ 0 = x₀ ∧ IsMIntegralCurveOn φ (sig.hamiltonianVectorField H) s := by
  intro φ
  obtain ⟨-, hcurve⟩ := isMIntegralCurveOn_scalingReconstruct_integral q_S hSymp hH hs hs_ord h0 x₀
    hγ0 hγ hγ_diff
  have hBB : SmoothTwoForm.symplecticPoissonBracket sig
      hSymp.isSymplectic.isNondegenerate H H = 0 :=
    (SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig hSymp.isSymplectic.isClosed
      hSymp.isSymplectic.isNondegenerate).apply_self H
  have hcurve_eq :
      (fun t : ℝ ↦ Units.mk0 (Real.exp ((1 / H x₀) * ∫ u in (0 : ℝ)..t,
        SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate H H (φ u)))
        (Real.exp_ne_zero _) • φ t) = φ := funext fun t ↦ by
    have hunit : Units.mk0 (Real.exp ((1 / H x₀) * ∫ u in (0 : ℝ)..t,
        SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate H H (φ u)))
        (Real.exp_ne_zero _) = 1 := by ext; simp [hBB]
    rw [hunit, one_smul]
  rw [hcurve_eq] at hcurve
  exact ⟨scalingHorizontalLiftUnits_zero q_S hH x₀ hγ0, hcurve⟩

end ReconstructCurves

section SymplecticReebReconstruct

variable [IsManifold IM ∞ S] [IsManifold IC ∞ C] [IM.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC] [T2Space S] [ContMDiffConstSMul IM ∞ ℝˣ S]
  (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
  {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
  (hSymp : IsSymplecticScalingAction q_S unitsRealCharacter sig H)
  {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_S unitsRealCharacter F)

omit [IsManifold IC ∞ C] [IM.Boundaryless] [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC]
  [T2Space S] [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]
  [ContMDiffConstSMul IM ∞ ℝˣ S] in
private lemma sig_swap_rec (sig : SmoothTwoForm IM S) (z : S) (u v : TangentSpace IM z) :
    sig.1 z ![u, v] = -sig.1 z ![v, u] := by
  have h := (sig.1 z).map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  rw [show (![v, u] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2)) = ![u, v] by
    ext i; fin_cases i <;> rfl] at h; exact h

omit [IsManifold IC ∞ C] [IM.Boundaryless] [FiniteDimensional ℝ EC] [T2Space S]
  [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] [ContMDiffConstSMul IM ∞ ℝˣ S] in
private lemma mvfderiv_hamiltonian_self_zero_rec (sig : SmoothTwoForm IM S)
    (hsig : sig.IsSymplectic) (G : C^∞⟮IM, S; ℝ⟯) (z : S) :
    mvfderiv IM G z (sig.hamiltonianVectorField G z) = 0 := by
  rw [← hsig.isNondegenerate.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_apply]
  exact (sig.1 z).map_eq_zero_of_eq ![sig.hamiltonianVectorField G z,
    sig.hamiltonianVectorField G z] (i := 0) (j := 1) rfl (by decide)

/-- **Reeb derivative identity `{F, H}_S = -F * (ℛ_η(h_H) ∘ p_S)`** (Section 7.2.2, L2226,
with repaired bracket order `{F, H}_S`). -/
theorem symplecticPoissonBracket_scaling_eq_neg_reeb (x : S) :
    SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate F H x =
      -F x * mvfderiv IC (H.comp (scalingGlobalSectionUnits q_S hF)) (q_S.proj x)
        ((inducedContactFormUnits q_S hF sig).reebVectorField (q_S.proj x)) := by
  have hsig := hSymp.isSymplectic; have hnd := hsig.isNondegenerate
  have hH_hom := (SmoothPrincipalQuotient.mem_homogeneousFunctions _ _).mp hSymp.hamiltonian_mem
  let σ := scalingGlobalSectionUnits q_S hF
  have hXF := mfderiv_proj_scalingFunction_eq_reebVectorField q_S sig hSymp.mpullback_symplectic
    hF hsig
  let z : S := σ (q_S.proj x); have hzy := proj_scalingGlobalSectionUnits q_S hF (q_S.proj x)
  have hFz := apply_scalingGlobalSectionUnits q_S hF (q_S.proj x)
  have hH_eq : (H : S → ℝ) = (F : S → ℝ) * ((H.comp σ : C → ℝ) ∘ q_S.proj) := funext fun w ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, ContMDiffMap.comp_apply, σ,
      scalingGlobalSectionUnits_proj, hH_hom, unitsRealCharacter_eval, Units.val_inv_eq_inv_val,
      Units.val_mk0]; field_simp [hF.apply_ne_zero w]
  have hz_br : SmoothTwoForm.symplecticPoissonBracket sig hnd F H z =
      -mvfderiv IC (H.comp σ) (q_S.proj z)
        ((inducedContactFormUnits q_S hF sig).reebVectorField (q_S.proj z)) := by
    rw [SmoothTwoForm.symplecticPoissonBracket_apply, hnd.poissonBracket_eq_mvfderiv,
      ← hnd.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_apply,
      sig_swap_rec sig, ← SmoothBundleForm.eval₂_apply, hnd.eval₂_hamiltonianVectorField]
    have hmul := DFunLike.congr_fun (mvfderiv_mul (I := IM) (f := (F : S → ℝ))
      (g := (H.comp σ : C → ℝ) ∘ q_S.proj) (x := z) (F.contMDiff.mdifferentiableAt (by simp))
      (((H.comp σ).contMDiff.comp q_S.contMDiff_proj).mdifferentiableAt (by simp)))
      (sig.hamiltonianVectorField F z)
    rw [← hH_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      mvfderiv_hamiltonian_self_zero_rec sig hsig F z, mul_zero, add_zero, hFz, one_mul] at hmul
    rw [hmul, mvfderiv_comp_apply z ((H.comp σ).contMDiff.mdifferentiableAt (by simp))
      (q_S.contMDiff_proj.mdifferentiableAt (by simp)) (sig.hamiltonianVectorField F z), hXF z]
  let s_x : ℝˣ := (Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹
  have hs_val : unitsRealCharacter.eval s_x = (F x)⁻¹ := by simp [s_x]
  have hs_eq : σ (q_S.proj x) = s_x • x := scalingGlobalSectionUnits_proj q_S hF x
  have hHom := hSymp.isPoissonScalingAction.isHomogeneousBracket
  have hbr := congrArg (fun f : C^∞⟮IM, S; ℝ⟯ ↦ f x) (hHom.bracket_comp_smulMap s_x F H)
  rw [show F.comp (smulMap s_x) = unitsRealCharacter.eval s_x • F from
      ContMDiffMap.ext fun y ↦ by simp [smulMap_apply, hF.apply_smul],
    show H.comp (smulMap s_x) = unitsRealCharacter.eval s_x • H from
      ContMDiffMap.ext fun y ↦ by simp [smulMap_apply, hH_hom],
    map_smul, map_smul, LinearMap.smul_apply] at hbr
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
    smulMap_apply, ← hs_eq, hs_val] at hbr
  have hbr' := mul_left_cancel₀ (inv_ne_zero (hF.apply_ne_zero x)) hbr
  change (F x)⁻¹ * SmoothTwoForm.symplecticPoissonBracket sig hnd F H x =
    SmoothTwoForm.symplecticPoissonBracket sig hnd F H z at hbr'
  rw [hz_br, hzy] at hbr'
  calc SmoothTwoForm.symplecticPoissonBracket sig hnd F H x
      = F x * ((F x)⁻¹ * SmoothTwoForm.symplecticPoissonBracket sig hnd F H x) := by
          field_simp [hF.apply_ne_zero x]
    _ = -F x * mvfderiv IC (H.comp σ) (q_S.proj x)
          ((inducedContactFormUnits q_S hF sig).reebVectorField (q_S.proj x)) := by
          rw [hbr']; ring

/-- **Explicit Reeb exponential reconstruction formula `\label{exp2}`** (Section 7.2.2,
eq. `\label{exp2}`):
`(F(Γ t), p_S(Γ t)) = (s₀ exp(-∫_0^t ℛ_η(h_H)(γ u) du), γ t)`. -/
theorem scalingReconstruct_apply_reeb_integral (x₀ : S) (γ : ℝ → C) (t : ℝ) :
    let φ := scalingHorizontalLiftUnits q_S hF x₀ γ
    let B_S := SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate
    let Γ : ℝ → S := fun r ↦
      Units.mk0 (Real.exp ((1 / F x₀) * ∫ u in (0 : ℝ)..r, B_S F H (φ u)))
        (Real.exp_ne_zero _) • φ r
    (F (Γ t), q_S.proj (Γ t)) =
      (F x₀ * Real.exp (-∫ u in (0 : ℝ)..t,
        mvfderiv IC (H.comp (scalingGlobalSectionUnits q_S hF)) (γ u)
          ((inducedContactFormUnits q_S hF sig).reebVectorField (γ u))),
        γ t) := by
  intro φ B_S Γ
  refine Prod.ext ?_ (by dsimp only [Γ]; rw [q_S.proj_smul, proj_scalingHorizontalLiftUnits])
  dsimp only [Γ]
  rw [hF.apply_smul, unitsRealCharacter_eval, Units.val_mk0, apply_scalingHorizontalLiftUnits,
    mul_comm]; congr 2
  have hint : (fun u ↦ B_S F H (φ u)) = fun u ↦ -F x₀ *
      mvfderiv IC (H.comp (scalingGlobalSectionUnits q_S hF)) (γ u)
        ((inducedContactFormUnits q_S hF sig).reebVectorField (γ u)) :=
    funext fun u ↦ by
      have hb := symplecticPoissonBracket_scaling_eq_neg_reeb q_S hSymp hF (φ u)
      rw [apply_scalingHorizontalLiftUnits, proj_scalingHorizontalLiftUnits] at hb; exact hb
  rw [hint, intervalIntegral.integral_const_mul]; field_simp [hF.apply_ne_zero x₀]

include hSymp in
/-- **Symplectic integral-curve reconstruction in the `(F, p_S)` trivialization**
(Section 7.2.2, eq. `\label{exp2}`): if `γ` is an integral curve of the reduced contact
Hamiltonian vector field `X_{h_H}^η` (`η = inducedContactFormUnits q_S hF sig`,
`h_H = H ∘ σ`), then
`Γ(t) = (F, p_S)⁻¹(F x₀ * exp(-∫_0^t ℛ_η(h_H)(γ u) du), γ t)`
satisfies `Γ 0 = x₀` and is an integral curve of `X_H^sig` on `s`. -/
theorem isMIntegralCurveOn_scalingReconstruct_reeb_integral
    [T2Space C] [BoundarylessManifold IC C]
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (h0 : (0 : ℝ) ∈ s) (x₀ : S)
    {γ : ℝ → C} (hγ0 : γ 0 = q_S.proj x₀)
    (hγ : IsMIntegralCurveOn γ
      ((inducedContactFormUnits q_S hF sig).contactHamiltonianVectorField
        (H.comp (scalingGlobalSectionUnits q_S hF))) s)
    (hγ_diff : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 γ s) :
    let η := inducedContactFormUnits q_S hF sig
    let h_H := H.comp (scalingGlobalSectionUnits q_S hF)
    let Γ : ℝ → S := fun t ↦
      (scalingTrivializationUnits q_S hF).symm
        (Units.mk0
          (F x₀ * Real.exp (-∫ u in (0 : ℝ)..t, mvfderiv IC h_H (γ u) (η.reebVectorField (γ u))))
          (mul_ne_zero (hF.apply_ne_zero x₀) (Real.exp_ne_zero _)),
        γ t)
    Γ 0 = x₀ ∧ IsMIntegralCurveOn Γ (sig.hamiltonianVectorField H) s := by
  intro η h_H Γ
  have hvf_eq : η.contactHamiltonianVectorField h_H =
      hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection := funext fun y ↦ by
    obtain ⟨x, rfl⟩ := q_S.surjective_proj y
    rw [← mfderiv_proj_hamiltonianVectorField_eq_contactHamiltonian q_S sig
        hSymp.mpullback_symplectic hF hSymp.isSymplectic hSymp.hamiltonian_mem x,
      hSymp.mfderiv_proj_hamiltonianVectorField x]
  rw [hvf_eq] at hγ
  have hrec := isMIntegralCurveOn_scalingReconstruct_integral q_S hSymp hF hs hs_ord h0 x₀ hγ0
    hγ hγ_diff
  let φ := scalingHorizontalLiftUnits q_S hF x₀ γ
  let B_S := SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate
  let Γ₁ : ℝ → S := fun r ↦
    Units.mk0 (Real.exp ((1 / F x₀) * ∫ u in (0 : ℝ)..r, B_S F H (φ u)))
      (Real.exp_ne_zero _) • φ r
  have hΓ_eq : Γ₁ = Γ := funext fun t ↦ by
    have hpair := scalingReconstruct_apply_reeb_integral q_S hSymp hF x₀ γ t
    dsimp only at hpair
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    have htriv : scalingTrivializationUnits q_S hF (Γ₁ t) =
        (Units.mk0
          (F x₀ * Real.exp (-∫ u in (0 : ℝ)..t, mvfderiv IC h_H (γ u) (η.reebVectorField (γ u))))
          (mul_ne_zero (hF.apply_ne_zero x₀) (Real.exp_ne_zero _)),
        γ t) := by
      rw [scalingTrivializationUnits_apply]
      exact Prod.ext (Units.ext (by simpa only [Units.val_mk0] using h1)) h2
    exact ((scalingTrivializationUnits q_S hF).left_inv (Γ₁ t)).symm.trans
      (congrArg (scalingTrivializationUnits q_S hF).symm htriv)
  dsimp only at hrec
  exact hΓ_eq ▸ hrec

end SymplecticReebReconstruct

end HorizontalLiftAndReconstruction

section PoissonReconstruction

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K] [MulAction S_grp P]

/-- **Trivialized Jacobi bracket `{h₁, h₂}_K`** on `C^∞(K, ℝ)` induced by a `χ`-homogeneous
Poisson bracket `B_P`, a scaling function `F`, and a global section `σ : K → P`
(Section 7.2.2, L2259–2262). -/
def trivializedJacobiBracket
    (q_P : SmoothPrincipalQuotient IS S_grp IP P IK K)
    (F : C^∞⟮IP, P; ℝ⟯) (hF_ne : ∀ x : P, F x ≠ 0) (σ : C^∞⟮IK, K; IP, P⟯)
    (B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯) :
    C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ :=
  let finv : C^∞⟮IP, P; ℝ⟯ := ⟨fun x ↦ -(F x)⁻¹, (F.contMDiff.inv₀ hF_ne).neg⟩
  { toFun := fun h₁ ↦
      { toFun := fun h₂ ↦ (finv * B_P (F * h₁.comp q_P.projMap) (F * h₂.comp q_P.projMap)).comp σ
        map_add' := fun h₂ h₃ ↦ ContMDiffMap.ext fun k ↦ by
          change finv (σ k) * B_P _ (F * (h₂ + h₃).comp q_P.projMap) (σ k) = _
          rw [show F * (h₂ + h₃).comp q_P.projMap = F * h₂.comp q_P.projMap +
            F * h₃.comp q_P.projMap from ContMDiffMap.ext fun x ↦ by simp [mul_add], map_add]
          simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.comp_apply,
            Pi.add_apply, Pi.mul_apply]; ring
        map_smul' := fun r h₂ ↦ ContMDiffMap.ext fun k ↦ by
          change finv (σ k) * B_P _ (F * (r • h₂).comp q_P.projMap) (σ k) = _
          rw [show F * (r • h₂).comp q_P.projMap = r • (F * h₂.comp q_P.projMap) from
            ContMDiffMap.ext fun x ↦ by simp, map_smul]
          simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, ContMDiffMap.comp_apply,
            Pi.smul_apply, Pi.mul_apply, RingHom.id_apply, smul_eq_mul]; ring }
    map_add' := fun h₁ h₂ ↦ LinearMap.ext fun h₃ ↦ ContMDiffMap.ext fun k ↦ by
      change finv (σ k) * B_P (F * (h₁ + h₂).comp q_P.projMap) _ (σ k) = _
      rw [show F * (h₁ + h₂).comp q_P.projMap = F * h₁.comp q_P.projMap +
        F * h₂.comp q_P.projMap from ContMDiffMap.ext fun x ↦ by simp [mul_add], map_add]
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_add,
        ContMDiffMap.coe_mul, ContMDiffMap.comp_apply, Pi.add_apply, Pi.mul_apply]; ring
    map_smul' := fun r h₁ ↦ LinearMap.ext fun h₃ ↦ ContMDiffMap.ext fun k ↦ by
      change finv (σ k) * B_P (F * (r • h₁).comp q_P.projMap) _ (σ k) = _
      rw [show F * (r • h₁).comp q_P.projMap = r • (F * h₁.comp q_P.projMap) from
        ContMDiffMap.ext fun x ↦ by simp, map_smul]
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_mul, ContMDiffMap.comp_apply, Pi.smul_apply, Pi.mul_apply,
        RingHom.id_apply, smul_eq_mul]; ring }

theorem trivializedJacobiBracket_apply
    (q_P : SmoothPrincipalQuotient IS S_grp IP P IK K)
    (F : C^∞⟮IP, P; ℝ⟯) (hF_ne : ∀ x : P, F x ≠ 0) (σ : C^∞⟮IK, K; IP, P⟯)
    (B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯)
    (h₁ h₂ : C^∞⟮IK, K; ℝ⟯) (k : K) :
    trivializedJacobiBracket q_P F hF_ne σ B_P h₁ h₂ k =
      -(F (σ k))⁻¹ * B_P (F * h₁.comp q_P.projMap) (F * h₂.comp q_P.projMap) (σ k) := by
  change -(F (σ k))⁻¹ * B_P (F * h₁.comp q_P.projMap) (F * h₂.comp q_P.projMap) (σ k) = _; rfl

/-- Pullback identity `{h₁, h₂}_K ∘ p_P = -(1 / F) {F (h₁ ∘ p_P), F (h₂ ∘ p_P)}_P`
(Section 7.2.2, L2261). -/
theorem trivializedJacobiBracket_proj [ContMDiffConstSMul IP ∞ S_grp P]
    (q_P : SmoothPrincipalQuotient IS S_grp IP P IK K) (χ : SmoothRealCharacter IS S_grp)
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : IsHomogeneousPoissonBracket χ B_P)
    {F : C^∞⟮IP, P; ℝ⟯} (hF : IsScalingFunction q_P χ F) (σ : C^∞⟮IK, K; IP, P⟯)
    (hσ_comp : ∀ x : P, ∃ s_x : S_grp, χ.eval s_x = (F x)⁻¹ ∧ σ (q_P.proj x) = s_x • x)
    (h₁ h₂ : C^∞⟮IK, K; ℝ⟯) (x : P) :
    trivializedJacobiBracket q_P F hF.apply_ne_zero σ B_P h₁ h₂ (q_P.proj x) =
      -(F x)⁻¹ * B_P (F * h₁.comp q_P.projMap) (F * h₂.comp q_P.projMap) x := by
  rw [trivializedJacobiBracket_apply]; obtain ⟨s_x, hs_val, hs_eq⟩ := hσ_comp x
  have hmem : ∀ h : C^∞⟮IK, K; ℝ⟯, F * h.comp q_P.projMap ∈
      SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ := fun h ↦ by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s y
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply, hF.apply_smul, q_P.proj_smul]; ring
  have hbr_mem := hB.bracket_mem_homogeneousFunctions (hmem h₁) (hmem h₂)
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hbr_mem
  rw [hs_eq, hF.apply_smul, hbr_mem, hs_val]; field_simp [hF.apply_ne_zero x]

/-- **Jacobi structure of `trivializedJacobiBracket`** (Section 7.2.2, L2259):
`{·, ·}_K` is a Jacobi bracket on `C^∞(K, ℝ)`. -/
theorem isJacobiBracket_trivializedJacobiBracket [ContMDiffConstSMul IP ∞ S_grp P]
    (q_P : SmoothPrincipalQuotient IS S_grp IP P IK K) (χ : SmoothRealCharacter IS S_grp)
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : IsHomogeneousPoissonBracket χ B_P)
    {F : C^∞⟮IP, P; ℝ⟯} (hF : IsScalingFunction q_P χ F)
    (σ : C^∞⟮IK, K; IP, P⟯) (hσ_proj : ∀ k : K, q_P.proj (σ k) = k)
    (hσ_comp : ∀ x : P, ∃ s_x : S_grp, χ.eval s_x = (F x)⁻¹ ∧ σ (q_P.proj x) = s_x • x) :
    (trivializedJacobiBracket q_P F hF.apply_ne_zero σ B_P).IsJacobiBracket := by
  let J := trivializedJacobiBracket q_P F hF.apply_ne_zero σ B_P
  have hproj := trivializedJacobiBracket_proj q_P χ hB hF σ hσ_comp
  have hat_k : ∀ (f g : C^∞⟮IK, K; ℝ⟯) (k : K),
      J f g k = -(F (σ k))⁻¹ * B_P (F * f.comp q_P.projMap) (F * g.comp q_P.projMap) (σ k) :=
    fun f g k ↦ trivializedJacobiBracket_apply q_P F hF.apply_ne_zero σ B_P f g k
  have hlift : ∀ f g : C^∞⟮IK, K; ℝ⟯,
      F * (J f g).comp q_P.projMap = -B_P (F * f.comp q_P.projMap) (F * g.comp q_P.projMap) := by
    intro f g; apply ContMDiffMap.ext; intro x
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
    dsimp only [J]; rw [hproj f g x]; field_simp [hF.apply_ne_zero x]
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨fun f ↦ ContMDiffMap.ext fun k ↦ by rw [hat_k, hB.isPoissonBracket.apply_self]; simp,
    fun f g h ↦ ContMDiffMap.ext fun k ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun k ↦ ?_⟩
  · change J f (J g h) k + J g (J h f) k + J h (J f g) k = 0
    rw [hat_k, hat_k, hat_k, hlift, hlift, hlift, map_neg, map_neg, map_neg]
    have hjac := congrArg (fun a : C^∞⟮IP, P; ℝ⟯ ↦ a (σ k))
      (hB.isPoissonBracket.jacobi (F * f.comp q_P.projMap) (F * g.comp q_P.projMap)
        (F * h.comp q_P.projMap))
    change B_P _ _ (σ k) + B_P _ _ (σ k) + B_P _ _ (σ k) = 0 at hjac
    change -(F (σ k))⁻¹ * -B_P _ _ (σ k) + -(F (σ k))⁻¹ * -B_P _ _ (σ k) +
      -(F (σ k))⁻¹ * -B_P _ _ (σ k) = 0
    linear_combination (F (σ k))⁻¹ * hjac
  · have hmul : F * (g * h).comp q_P.projMap = (F * g.comp q_P.projMap) * h.comp q_P.projMap :=
      ContMDiffMap.ext fun x ↦ by simp [mul_assoc]
    have h1' : J f 1 k = -(F (σ k))⁻¹ * B_P (F * f.comp q_P.projMap) F (σ k) := by
      rw [hat_k, show F * (1 : C^∞⟮IK, K; ℝ⟯).comp q_P.projMap = F from
        ContMDiffMap.ext fun x ↦ by simp]
    change J f (g * h) k = g k * J f h k + h k * J f g k - g k * h k * J f 1 k
    rw [hat_k, hat_k, hat_k, h1', hmul, hB.isPoissonBracket.leibniz_right,
      hB.isPoissonBracket.leibniz_right (F * f.comp q_P.projMap) F (h.comp q_P.projMap)]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply, hσ_proj k]; ring

/-- **Poisson scaling trajectory reconstruction formula** (Section 7.2.2, L2264–2275):
for a Poisson scaling system `(P, B_P, H)` with scaling function `F`, `Γ` satisfies `Γ 0 = x₀`,
is an integral curve of `X_H^{B_P}`, and in the trivialization `(F, p_P)` obeys
`(F (Γ t), p_P (Γ t)) = (F x₀ * exp (-∫_0^t E(h_H)(γ u) du), γ t)` where `E = hJ.reebVectorField`
satisfies `E(f) = {1, f}_K`. -/
theorem poissonScalingReconstruct_apply_reeb_integral
    [IsManifold IP ∞ P] [IsManifold IK ∞ K]
    [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EK]
    [T2Space P] [BoundarylessManifold IP P] [T2Space K] [BoundarylessManifold IK K]
    [MulAction ℝˣ P] [ContMDiffSMul 𝓘(ℝ, ℝ) IP ∞ ℝˣ P] [ContMDiffConstSMul IP ∞ ℝˣ P]
    (q_P : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK K)
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯} {H : C^∞⟮IP, P; ℝ⟯}
    (hPois : IsPoissonScalingAction q_P unitsRealCharacter B_P H)
    {F : C^∞⟮IP, P; ℝ⟯} (hF : IsScalingFunction q_P unitsRealCharacter F)
    {s : Set ℝ} (hs : IsOpen s) (hs_ord : s.OrdConnected) (h0 : (0 : ℝ) ∈ s) (x₀ : P)
    {γ : ℝ → K} (hγ0 : γ 0 = q_P.proj x₀)
    (hγ : IsMIntegralCurveOn γ
      (hPois.isKirillovBracket_paperKirillovBracket.symbolVectorField hPois.reducedSection) s)
    (hγ_diff : ContMDiffOn 𝓘(ℝ, ℝ) IK 1 γ s) :
    let σ := scalingGlobalSectionUnits q_P hF
    let hJ := isJacobiBracket_trivializedJacobiBracket q_P unitsRealCharacter
      hPois.isHomogeneousBracket hF σ (proj_scalingGlobalSectionUnits q_P hF)
      (fun x ↦ ⟨(Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹, by simp,
        scalingGlobalSectionUnits_proj q_P hF x⟩)
    let φ := scalingHorizontalLiftUnits q_P hF x₀ γ
    let Γ : ℝ → P := fun t ↦
      Units.mk0 (Real.exp ((1 / F x₀) * ∫ u in (0 : ℝ)..t, B_P F H (φ u)))
        (Real.exp_ne_zero _) • φ t
    Γ 0 = x₀ ∧
      IsMIntegralCurveOn Γ
        (poissonHamiltonianRight hPois.isHomogeneousBracket.isPoissonBracket H) s ∧
      ∀ t ∈ s, (F (Γ t), q_P.proj (Γ t)) =
        (F x₀ * Real.exp (-∫ u in (0 : ℝ)..t,
          mvfderiv IK (H.comp σ) (γ u) (hJ.reebVectorField (γ u))), γ t) := by
  intro σ hJ φ Γ
  obtain ⟨hΓ0, hΓ_curve⟩ := isMIntegralCurveOn_poissonReconstruct_integral q_P hPois hF hs
    hs_ord h0 x₀ hγ0 hγ hγ_diff
  refine ⟨hΓ0, hΓ_curve, fun t _ ↦ ?_⟩
  have hH_eq : F * (H.comp σ).comp q_P.projMap = H := ContMDiffMap.ext fun x ↦ by
    have hm := hPois.hamiltonian_mem; rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply, σ, scalingGlobalSectionUnits_proj, hm,
      unitsRealCharacter_eval, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [hF.apply_ne_zero x]
  have hE : ∀ x : P, B_P F H x =
      -F x * mvfderiv IK (H.comp σ) (q_P.proj x) (hJ.reebVectorField (q_P.proj x)) := fun x ↦ by
    have hp := trivializedJacobiBracket_proj q_P unitsRealCharacter hPois.isHomogeneousBracket
      hF σ (fun w ↦ ⟨(Units.mk0 (F w) (hF.apply_ne_zero w))⁻¹, by simp,
        scalingGlobalSectionUnits_proj q_P hF w⟩) 1 (H.comp σ) x
    rw [hH_eq, show F * (1 : C^∞⟮IK, K; ℝ⟯).comp q_P.projMap = F from
      ContMDiffMap.ext fun w ↦ by simp] at hp
    rw [hJ.mvfderiv_reebVectorField, hp]; field_simp [hF.apply_ne_zero x]
  refine Prod.ext ?_ (by dsimp only [Γ]; rw [q_P.proj_smul, proj_scalingHorizontalLiftUnits])
  dsimp only [Γ]
  rw [hF.apply_smul, unitsRealCharacter_eval, Units.val_mk0, apply_scalingHorizontalLiftUnits,
    mul_comm]; congr 2
  have hint : (fun u ↦ B_P F H (φ u)) =
      fun u ↦ -F x₀ * mvfderiv IK (H.comp σ) (γ u) (hJ.reebVectorField (γ u)) :=
    funext fun u ↦ by
      have hb := hE (φ u)
      rw [apply_scalingHorizontalLiftUnits, proj_scalingHorizontalLiftUnits] at hb; exact hb
  rw [hint, intervalIntegral.integral_const_mul]; field_simp [hF.apply_ne_zero x₀]

end PoissonReconstruction

end ScalingReconstruction

end Papers.arxiv_2307_04177
