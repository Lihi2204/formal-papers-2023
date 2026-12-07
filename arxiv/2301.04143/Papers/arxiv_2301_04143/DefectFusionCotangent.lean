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

public import Papers.arxiv_2301_04143.DefectFusion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Defect Fusion Witnesses on `T^* ℝ`

Joint non-vacuity witnesses on `CotangentBundle 𝓘(ℝ) ℝ` for the defect-fusion theorems of
Section 4 (`arXivV3.tex:222-258`) in `arXiv:2301.04143v3`
(`arXivV3.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_04143.transverse_generatingProd_zeroMomentum`: strict transversality of
  `L_{q₁ q₂}` and `L_0` on `T^* ℝ`.
* `Papers.arxiv_2301_04143.nonvacuity_twiceFolded_cotangent`: joint witness for
  `twoDefectAction_eq_fusionTrickAction`, `γ₂` cancellation, and
  `tendsto_twoDefectAction_coincidence_foldedAction` on `T^* ℝ`.
* `Papers.arxiv_2301_04143.isLagrangianCorrespondence_prodMul` and
  `Papers.arxiv_2301_04143.nonvacuity_fused_topologicalDefect_cotangent`: joint witness for
  `exists_adapted_potential_fused_topologicalDefect` on `T^* ℝ`.

## Formalization Notes

None.
-/

public noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2301_04143

open TauCeti

local notation "IR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)
local notation "TR" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ

private lemma contMDiff_prod_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F :=
  contMDiff_iff.2 ⟨hF.continuous, fun _ _ ↦ hF.contDiffOn⟩

private lemma contMDiff_cotangentEvalOne : ContMDiff IR 𝓘(ℝ) ∞ (fun z : TR ↦ z.2 (1 : ℝ)) := by
  intro z₀; rw [contMDiffAt_iff]
  let L : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have heq : (fun z : TR ↦ z.2 (1 : ℝ)) = fun z ↦ L (extChartAt IR z₀ z) := funext fun z ↦ by
    rw [CotangentBundle.extChartAt_apply]; simp [L, TangentBundle.symmL_model_space]; rfl
  have hfun : (fun w : ℝ × (ℝ →L[ℝ] ℝ) ↦ ((extChartAt IR z₀).symm w).2 (1 : ℝ)) = L :=
    funext fun w ↦ by
      rw [CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp)]; simp [L]; rfl
  refine ⟨heq ▸ L.continuous.continuousAt.comp (continuousAt_extChartAt (I := IR) z₀), ?_⟩
  change ContDiffWithinAt ℝ ∞ ((fun z : TR ↦ z.2 (1 : ℝ)) ∘ (extChartAt IR z₀).symm) _ _
  simp only [Function.comp_def, hfun]; exact L.contDiff.contDiffWithinAt

private lemma contMDiff_realCotangentLift {x p : ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (hp : ContDiff ℝ ∞ p) : ContMDiff 𝓘(ℝ) IR ∞ (realCotangentLift x p) := by
  intro t₀
  rw [contMDiffAt_iff]
  have hcont : Continuous (realCotangentLift x p) :=
    continuous_iff_continuousAt.2 fun t ↦
      (mdifferentiableAt_realCotangentLift (hx.differentiable (by simp) t)
        (hp.differentiable (by simp) t)).continuousAt
  refine ⟨hcont.continuousAt, ?_⟩
  let z₀ := realCotangentLift x p t₀
  have heq : (extChartAt IR z₀ ∘ realCotangentLift x p ∘ (extChartAt 𝓘(ℝ) t₀).symm) =
      fun t : ℝ ↦ (x t, p t • ContinuousLinearMap.id ℝ ℝ) := by
    funext t
    change extChartAt IR z₀ (realCotangentLift x p ((extChartAt 𝓘(ℝ) t₀).symm t)) = _
    have hsymm : (extChartAt 𝓘(ℝ) t₀).symm t = t := by simp
    rw [hsymm, CotangentBundle.extChartAt_apply]
    refine Prod.ext (by simp [realCotangentLift_proj]) (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, realCotangentLift_def]
    dsimp only [Bundle.TotalSpace.mk']
    rw [smul_apply, ContinuousLinearMap.id_apply]
    change p t • ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) z₀.proj).symmL ℝ (x t) v : ℝ) =
      p t • v
    rw [TangentBundle.symmL_model_space]
    change p t • (1 : ℝ →L[ℝ] ℝ) v = p t • v
    rw [one_apply_eq_self, smul_eq_mul]
  rw [heq]
  exact ((hx.prodMk (hp.smul contDiff_const)).contDiffAt).contDiffWithinAt

private lemma realCotangentLift_snd_one (x p : ℝ → ℝ) (t : ℝ) :
    (realCotangentLift x p t).2 (1 : ℝ) = p t := by
  have h := realCotangentLift_snd_apply x p t (1 : ℝ)
  change (realCotangentLift x p t).2 (1 : ℝ) = p t * 1 at h
  rw [mul_one] at h
  exact h

private lemma contDiff_invOneAddSq : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun t ↦ by positivity

private lemma abs_invOneAddSq_le_one (t : ℝ) : |(1 + t ^ 2)⁻¹| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])

private lemma abs_mul_invOneAddSq_le_one (t : ℝ) : |t * (1 + t ^ 2)⁻¹| ≤ 1 := by
  have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  rw [abs_mul, abs_of_pos (show 0 < (1 + t ^ 2)⁻¹ by positivity)]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))

private lemma invOneAddSq_sq_le (t : ℝ) : ((1 + t ^ 2)⁻¹) ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
  have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := by
    simpa [abs_of_pos (show 0 < 1 + t ^ 2 by positivity)] using abs_invOneAddSq_le_one t
  calc ((1 + t ^ 2)⁻¹) ^ 2 = (1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ := sq _
    _ ≤ 1 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + t ^ 2)⁻¹ := one_mul _

private lemma mul_invOneAddSq_sq_le (t : ℝ) : (t * (1 + t ^ 2)⁻¹) ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  calc (t * (1 + t ^ 2)⁻¹) ^ 2 = (t ^ 2 / (1 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by ring
    _ ≤ 1 * (1 + t ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right ((div_le_one hpos).2 (by linarith)) (by positivity)
    _ = (1 + t ^ 2)⁻¹ := one_mul _

private lemma hasDerivAt_invOneAddSq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (-(2 * t) / (1 + t ^ 2) ^ 2) t := by
  have hpos : (1 + t ^ 2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)
  exact ((hasDerivAt_inv hpos).comp t h1).congr_deriv (by field_simp [hpos])

private lemma abs_deriv_invOneAddSq_le (t : ℝ) :
    |deriv (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t| ≤ (1 + t ^ 2)⁻¹ := by
  rw [(hasDerivAt_invOneAddSq t).deriv, abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity),
    abs_of_pos (show 0 < (1 + t ^ 2) ^ 2 by positivity)]
  have hle : (2 : ℝ) * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc (2 * |t|) * (1 + t ^ 2) ≤ (1 + t ^ 2) * (1 + t ^ 2) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (1 + t ^ 2) ^ 2 := by ring

private lemma abs_deriv_mul_invOneAddSq_le (t : ℝ) :
    |deriv (fun s : ℝ ↦ s * (1 + s ^ 2)⁻¹) t| ≤ (1 + t ^ 2)⁻¹ := by
  have hpos : (1 + t ^ 2) ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ s * (1 + s ^ 2)⁻¹)
      (1 * (1 + t ^ 2)⁻¹ + t * (-(2 * t) / (1 + t ^ 2) ^ 2)) t :=
    (hasDerivAt_id t).mul (hasDerivAt_invOneAddSq t)
  have hsimp : 1 * (1 + t ^ 2)⁻¹ + t * (-(2 * t) / (1 + t ^ 2) ^ 2) =
      (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := by field_simp [hpos]; ring
  rw [hd.deriv, hsimp, abs_div, abs_of_pos (show 0 < (1 + t ^ 2) ^ 2 by positivity)]
  have hle : |1 - t ^ 2| ≤ 1 + t ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc |1 - t ^ 2| * (1 + t ^ 2) ≤ (1 + t ^ 2) * (1 + t ^ 2) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (1 + t ^ 2) ^ 2 := by ring

private lemma continuous_worldlineIntegrand_real (θ : SmoothForm IR TR ℝ 1) {h : TR → ℝ}
    {γ : ℝ → TR} (hγ : ContMDiff 𝓘(ℝ, ℝ) IR 1 γ) (hh : Continuous h) :
    Continuous (worldlineIntegrand θ h γ) := by
  have hθ : Continuous fun t ↦ θ.1 (γ t) ![Manifold.curveVelocity IR γ t] := by
    have h0 := (θ.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity hγ
    refine h0.congr fun t ↦ ?_
    congr 1; ext i; rw [Fin.fin_one_eq_zero i]; rfl
  rw [worldlineIntegrand_def]
  exact hθ.sub (hh.comp hγ.continuous)

private lemma integrable_realCotangentLift_worldline {x p : ℝ → ℝ} {h : TR → ℝ}
    (hx : ContDiff ℝ ∞ x) (hp : ContDiff ℝ ∞ p) (hh : Continuous h)
    (C : ℝ) (hbd : ∀ t, |p t * deriv x t - h (realCotangentLift x p t)| ≤ C * (1 + t ^ 2)⁻¹) :
    Integrable (worldlineIntegrand (CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ) h
      (realCotangentLift x p)) := by
  have hcont := continuous_worldlineIntegrand_real (CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ)
    ((contMDiff_realCotangentLift hx hp).of_le (by simp)) hh
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [worldlineIntegrand_apply, liouvilleForm_realCotangentLift (hx.differentiable (by simp) t)
    (hp.differentiable (by simp) t), Real.norm_eq_abs]
  exact hbd t

private lemma cotangentReal_eq_of_snd_one {a b : TR} (hp : a.proj = b.proj)
    (h : a.2 (1 : ℝ) = b.2 (1 : ℝ)) : a = b :=
  CotangentBundle.ext hp fun v ↦ by
    let φL : ℝ →L[ℝ] ℝ := a.2; let ψL : ℝ →L[ℝ] ℝ := b.2; let r : ℝ := v
    exact ((congrArg φL (mul_one r).symm).trans (map_smul φL r 1)).trans
      ((congrArg (r • ·) h).trans (((congrArg ψL (mul_one r).symm).trans (map_smul ψL r 1)).symm))

/-- Transversality of `L_{q₁ q₂}` and `L_0` on `T^* ℝ`. -/
theorem transverse_generatingProd_zeroMomentum :
    let f := CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2)
    let g := zeroMomentumLocusParam
    ∀ p : (ℝ × ℝ) × (ℝ × ℝ), (f p.1).2 = (g p.2).1 →
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast IR (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun y ↦ (g y).1) p.2)).range = ⊤ := by
  intro f g p _
  let ψinv : TR → ℝ × ℝ := fun z ↦ (-z.2 (1 : ℝ), z.proj)
  have hψ_cd : ContMDiff IR (𝓘(ℝ).prod 𝓘(ℝ)) ∞ ψinv :=
    contMDiff_cotangentEvalOne.neg.prodMk (contMDiff_proj _)
  have hf2_cd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) IR ∞ (fun x : ℝ × ℝ ↦ (f x).2) :=
    (CotangentBundle.contMDiff_generatingCorrespondence (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
      (contMDiff_prod_of_contDiff (contDiff_fst.mul contDiff_snd))).snd
  have hri : (fun x : ℝ × ℝ ↦ (f x).2) ∘ ψinv = id := by
    funext z; dsimp only [Function.comp_apply, id_eq, ψinv, f]
    rw [CotangentBundle.generatingCorrespondence_apply]
    refine cotangentReal_eq_of_snd_one (CotangentBundle.proj_generatingTarget _) ?_
    have h1 := generatingCorrespondence_real_snd_snd_one (fun q : ℝ × ℝ ↦ q.1 * q.2)
      (-z.2 (1 : ℝ)) z.proj
    rw [CotangentBundle.generatingCorrespondence_apply] at h1
    have hder : deriv (fun v_1 ↦ -z.2 (1 : ℝ) * v_1) z.proj = -z.2 (1 : ℝ) := by simp
    rw [hder, neg_neg] at h1
    exact h1
  let x₀ : ℝ × ℝ := ψinv (f p.1).2
  have hfp : x₀ = p.1 := by
    dsimp only [x₀, ψinv, f]
    have hsnd := generatingCorrespondence_real_snd_snd_one (fun q : ℝ × ℝ ↦ q.1 * q.2) p.1.1 p.1.2
    have hder : deriv (fun v ↦ p.1.1 * v) p.1.2 = p.1.1 := by simp
    rw [hder] at hsnd
    ext <;> simp [CotangentBundle.generatingCorrespondence_apply,
      CotangentBundle.proj_generatingTarget, hsnd]
  have hcomp := mfderiv_comp (f p.1).2 (hf2_cd x₀ |>.mdifferentiableAt (by simp))
    (hψ_cd (f p.1).2 |>.mdifferentiableAt (by simp))
  rw [hri, mfderiv_id] at hcomp
  have hr₀ : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun x ↦ (f x).2) x₀).range = ⊤ := by
    rw [eq_top_iff]; intro w _
    refine ⟨mfderiv IR (𝓘(ℝ).prod 𝓘(ℝ)) ψinv (f p.1).2 w, ?_⟩
    exact (ContinuousLinearMap.comp_apply _ _ w).symm.trans
      (congrArg (fun T : TangentSpace IR (f p.1).2 →L[ℝ] TangentSpace IR (f p.1).2 ↦ T w)
        hcomp.symm)
  have hr : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun x ↦ (f x).2) p.1).range = ⊤ := by
    rwa [hfp] at hr₀
  rw [hr, top_sup_eq]

private lemma integrableOn_folded_real (θ₁ : SmoothForm IR TR ℝ 1) (θ₂ : SmoothForm IR TR ℝ 1)
    {h₁ h₂ : TR → ℝ} {γ₁ γ₂ : ℝ → TR} (t : ℝ)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 1 γ₂)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic t))
    (hi₂ : IntegrableOn (worldlineIntegrand θ₂ h₂ γ₂) (Ici t)) :
    IntegrableOn (worldlineIntegrand (twistedPotential θ₁ θ₂) (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ t)) (Ici 0) := by
  have hpre₁ : (fun τ : ℝ ↦ t - τ) ⁻¹' Iic t = Ici 0 := by ext τ; simp
  have hpre₂ : (fun τ : ℝ ↦ t + τ) ⁻¹' Ici t = Ici 0 := by ext τ; simp
  have hint₁ := hpre₁ ▸ ((volume.measurePreserving_sub_left t).integrableOn_comp_preimage
    (Homeomorph.subLeft t).measurableEmbedding).mpr hi₁
  have hint₂ := hpre₂ ▸ ((measurePreserving_add_left volume t).integrableOn_comp_preimage
    (Homeomorph.addLeft t).measurableEmbedding).mpr hi₂
  refine (hint₁.add hint₂).congr_fun (fun τ _ ↦ ?_) measurableSet_Ici
  exact (worldlineIntegrand_twistedPotential_foldedCurve θ₁ θ₂ h₁ h₂
    ((hγ₁ _).mdifferentiableAt one_ne_zero) ((hγ₂ _).mdifferentiableAt one_ne_zero)).symm

/-- Joint non-vacuity of `twoDefectAction_eq_fusionTrickAction`, `γ₂` cancellation, and
`tendsto_twoDefectAction_coincidence` on `T^* ℝ` with nontrivial decaying curves and nonzero
distinct Hamiltonians. -/
theorem nonvacuity_twiceFolded_cotangent :
    let θR := CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ
    let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
    let ψ : ℝ → ℝ := fun t ↦ t * (1 + t ^ 2)⁻¹
    let γ₁ : ℝ → TR := realCotangentLift ψ φ
    let γ₂ : ℝ → TR := realCotangentLift φ ψ
    let γ₃ : ℝ → TR := realCotangentLift φ ψ
    let h₁ : TR → ℝ := fun z ↦ z.proj ^ 2 + (z.2 (1 : ℝ)) ^ 2
    let h₂ : TR → ℝ := fun z ↦ z.proj ^ 2 + 2 * (z.2 (1 : ℝ)) ^ 2
    let h₃ : TR → ℝ := fun z ↦ z.proj ^ 4 + 3 * (z.2 (1 : ℝ)) ^ 2
    twoDefectAction θR θR θR h₁ h₂ h₃ γ₁ γ₂ γ₃ (-1) 1 =
        fusionTrickAction θR θR θR h₁ h₂ h₃ γ₁ γ₂ γ₃ (-1) 1 ∧
      ((∫ τ in Ici 0,
          (worldlineIntegrand (twistedPotential θR θR) (foldedHamiltonian h₁ h₂)
            (foldedCurve γ₁ γ₂ 0) τ +
           worldlineIntegrand (twistedPotential θR θR) (foldedHamiltonian h₂ h₃)
            (foldedCurve γ₂ γ₃ 0) τ)) -
        ∫ t, worldlineIntegrand θR h₂ γ₂ t =
        foldedAction (twistedPotential θR θR) (foldedHamiltonian h₁ h₃)
          (foldedCurve γ₁ γ₃ 0) (fun _ ↦ 0) (γ₁ 0, γ₃ 0)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ twoDefectAction θR θR θR h₁ h₂ h₃ γ₁ γ₂ γ₃ p.1 p.2)
        (𝓝 (0, 0)) (𝓝 (foldedAction (twistedPotential θR θR) (foldedHamiltonian h₁ h₃)
          (foldedCurve γ₁ γ₃ 0) (fun _ ↦ 0) (γ₁ 0, γ₃ 0))) := by
  intro θR φ ψ γ₁ γ₂ γ₃ h₁ h₂ h₃
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_invOneAddSq
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_id.mul contDiff_invOneAddSq
  have hγ₁ : ContMDiff 𝓘(ℝ) IR ∞ γ₁ := contMDiff_realCotangentLift hψ_cd hφ_cd
  have hγ₂ : ContMDiff 𝓘(ℝ) IR ∞ γ₂ := contMDiff_realCotangentLift hφ_cd hψ_cd
  have hγ₃ : ContMDiff 𝓘(ℝ) IR ∞ γ₃ := contMDiff_realCotangentLift hφ_cd hψ_cd
  have hq : ContMDiff IR (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : TR ↦ (z.proj, z.2 (1 : ℝ))) :=
    (contMDiff_proj (n := ∞) _).prodMk contMDiff_cotangentEvalOne
  have hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁ :=
    ((contMDiff_prod_of_contDiff ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).comp hq).of_le
      (by simp)
  have hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂ :=
    ((contMDiff_prod_of_contDiff ((contDiff_fst.pow 2).add
      (contDiff_const.mul (contDiff_snd.pow 2)))).comp hq).of_le (by simp)
  have hh₃ : ContMDiff IR 𝓘(ℝ) 1 h₃ :=
    ((contMDiff_prod_of_contDiff ((contDiff_fst.pow 4).add
      (contDiff_const.mul (contDiff_snd.pow 2)))).comp hq).of_le (by simp)
  have hi₁ : Integrable (worldlineIntegrand θR h₁ γ₁) := by
    refine integrable_realCotangentLift_worldline hψ_cd hφ_cd hh₁.continuous 3 fun t ↦ ?_
    have hval : h₁ (realCotangentLift ψ φ t) = ψ t ^ 2 + φ t ^ 2 := by
      change (realCotangentLift ψ φ t).proj ^ 2 + ((realCotangentLift ψ φ t).2 (1 : ℝ)) ^ 2 = _
      simp [realCotangentLift_snd_one]
    rw [hval]
    have hψ2 : ψ t ^ 2 ≤ (1 + t ^ 2)⁻¹ := mul_invOneAddSq_sq_le t
    have hφ2 : φ t ^ 2 ≤ (1 + t ^ 2)⁻¹ := invOneAddSq_sq_le t
    calc |φ t * deriv ψ t - (ψ t ^ 2 + φ t ^ 2)|
        ≤ |φ t * deriv ψ t| + (ψ t ^ 2 + φ t ^ 2) := by
          calc _ ≤ |φ t * deriv ψ t| + |ψ t ^ 2 + φ t ^ 2| := abs_sub _ _
            _ = _ := by congr 1; exact abs_of_nonneg (by positivity)
      _ ≤ 1 * (1 + t ^ 2)⁻¹ + ((1 + t ^ 2)⁻¹ + (1 + t ^ 2)⁻¹) := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul (abs_invOneAddSq_le_one t) (abs_deriv_mul_invOneAddSq_le t)
            (abs_nonneg _) zero_le_one
      _ = 3 * (1 + t ^ 2)⁻¹ := by ring
  have hi₂ : Integrable (worldlineIntegrand θR h₂ γ₂) := by
    refine integrable_realCotangentLift_worldline hφ_cd hψ_cd hh₂.continuous 4 fun t ↦ ?_
    have hval : h₂ (realCotangentLift φ ψ t) = φ t ^ 2 + 2 * ψ t ^ 2 := by
      change (realCotangentLift φ ψ t).proj ^ 2 + 2 * ((realCotangentLift φ ψ t).2 (1 : ℝ)) ^ 2 = _
      simp [realCotangentLift_snd_one]
    rw [hval]
    have hψ2 : ψ t ^ 2 ≤ (1 + t ^ 2)⁻¹ := mul_invOneAddSq_sq_le t
    have hφ2 : φ t ^ 2 ≤ (1 + t ^ 2)⁻¹ := invOneAddSq_sq_le t
    calc |ψ t * deriv φ t - (φ t ^ 2 + 2 * ψ t ^ 2)|
        ≤ |ψ t * deriv φ t| + (φ t ^ 2 + 2 * ψ t ^ 2) := by
          calc _ ≤ |ψ t * deriv φ t| + |φ t ^ 2 + 2 * ψ t ^ 2| := abs_sub _ _
            _ = _ := by congr 1; exact abs_of_nonneg (by positivity)
      _ ≤ 1 * (1 + t ^ 2)⁻¹ + ((1 + t ^ 2)⁻¹ + 2 * (1 + t ^ 2)⁻¹) := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul (abs_mul_invOneAddSq_le_one t) (abs_deriv_invOneAddSq_le t)
            (abs_nonneg _) zero_le_one
      _ = 4 * (1 + t ^ 2)⁻¹ := by ring
  have hi₃ : Integrable (worldlineIntegrand θR h₃ γ₃) := by
    refine integrable_realCotangentLift_worldline hφ_cd hψ_cd hh₃.continuous 5 fun t ↦ ?_
    have hval : h₃ (realCotangentLift φ ψ t) = φ t ^ 4 + 3 * ψ t ^ 2 := by
      change (realCotangentLift φ ψ t).proj ^ 4 + 3 * ((realCotangentLift φ ψ t).2 (1 : ℝ)) ^ 2 = _
      simp [realCotangentLift_snd_one]
    rw [hval]
    have hψ2 : ψ t ^ 2 ≤ (1 + t ^ 2)⁻¹ := mul_invOneAddSq_sq_le t
    have hφ1 : φ t ≤ 1 := by
      simpa [φ, abs_of_pos (show 0 < 1 + t ^ 2 by positivity)] using abs_invOneAddSq_le_one t
    have hφ4 : φ t ^ 4 ≤ (1 + t ^ 2)⁻¹ := by
      calc φ t ^ 4 = φ t ^ 3 * φ t := by ring
        _ ≤ 1 * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 3) (by positivity) hφ1) (by positivity)
        _ = (1 + t ^ 2)⁻¹ := by ring
    calc |ψ t * deriv φ t - (φ t ^ 4 + 3 * ψ t ^ 2)|
        ≤ |ψ t * deriv φ t| + (φ t ^ 4 + 3 * ψ t ^ 2) := by
          calc _ ≤ |ψ t * deriv φ t| + |φ t ^ 4 + 3 * ψ t ^ 2| := abs_sub _ _
            _ = _ := by congr 1; exact abs_of_nonneg (by positivity)
      _ ≤ 1 * (1 + t ^ 2)⁻¹ + ((1 + t ^ 2)⁻¹ + 3 * (1 + t ^ 2)⁻¹) := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul (abs_mul_invOneAddSq_le_one t) (abs_deriv_invOneAddSq_le t)
            (abs_nonneg _) zero_le_one
      _ = 5 * (1 + t ^ 2)⁻¹ := by ring
  have hcancel : (∫ τ in Ici 0,
        (worldlineIntegrand (twistedPotential θR θR) (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ 0) τ +
         worldlineIntegrand (twistedPotential θR θR) (foldedHamiltonian h₂ h₃)
          (foldedCurve γ₂ γ₃ 0) τ)) -
      ∫ t, worldlineIntegrand θR h₂ γ₂ t =
      foldedAction (twistedPotential θR θR) (foldedHamiltonian h₁ h₃)
        (foldedCurve γ₁ γ₃ 0) (fun _ ↦ 0) (γ₁ 0, γ₃ 0) := by
    have hint₁₂ := integrableOn_folded_real θR θR 0
      (hγ₁.of_le (by simp)) (hγ₂.of_le (by simp)) hi₁.integrableOn hi₂.integrableOn
    have hint₂₃ := integrableOn_folded_real θR θR 0
      (hγ₂.of_le (by simp)) (hγ₃.of_le (by simp)) hi₂.integrableOn hi₃.integrableOn
    rw [integral_add hint₁₂ hint₂₃]
    have h12 := improperDefectAction_eq_foldedAction θR θR (fun _ ↦ 0) 0 (hγ₁.of_le (by simp))
      (hγ₂.of_le (by simp)) hi₁.integrableOn hi₂.integrableOn (h₁ := h₁) (h₂ := h₂)
    have h23 := improperDefectAction_eq_foldedAction θR θR (fun _ ↦ 0) 0 (hγ₂.of_le (by simp))
      (hγ₃.of_le (by simp)) hi₂.integrableOn hi₃.integrableOn (h₁ := h₂) (h₂ := h₃)
    have h13 := improperDefectAction_eq_foldedAction θR θR (fun _ ↦ 0) 0 (hγ₁.of_le (by simp))
      (hγ₃.of_le (by simp)) hi₁.integrableOn hi₃.integrableOn (h₁ := h₁) (h₂ := h₃)
    rw [foldedAction_def, zero_add] at h12 h23
    rw [improperDefectAction_def, zero_add] at h13
    rw [← h12, ← h23, ← h13]
    have htf := twoDefectAction_eq_fusionTrickAction θR θR θR h₁ h₂ h₃ γ₁ γ₃ (t₁₂ := 0) (t₂₃ := 0)
      (eqOn_refl γ₂ _) hi₂
    rw [twoDefectAction_def, fusionTrickAction_def, worldlineAction_def,
      intervalIntegral.integral_same, add_zero] at htf
    exact htf.symm
  exact ⟨twoDefectAction_eq_fusionTrickAction θR θR θR h₁ h₂ h₃ γ₁ γ₃ (eqOn_refl γ₂ _) hi₂,
    hcancel, tendsto_twoDefectAction_coincidence_foldedAction θR θR θR h₁ h₂ h₃ γ₂ 0
      (hγ₁.of_le (by simp)) (hγ₃.of_le (by simp)) hi₁ hi₂ hi₃⟩

/-- `L_{q₁ q₂}` defined by `q₁ * q₂` is a Lagrangian correspondence on `T^* ℝ × T^* ℝ`. -/
theorem isLagrangianCorrespondence_prodMul :
    IsLagrangianCorrespondence
      (CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
      (CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
      (𝓘(ℝ).prod 𝓘(ℝ))
      (CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2)) :=
  (isLagrangianCorrespondence_iff_twistedProd _ _ _ _).2
    (CotangentBundle.isLagrangianEmbedding_generatingCorrespondence
      (contMDiff_prod_of_contDiff (contDiff_fst.mul contDiff_snd)))

/-- `L_0 = {p = p₂ = 0}` is a Lagrangian correspondence on `T^* ℝ × T^* ℝ`. -/
theorem isLagrangianCorrespondence_zeroMomentum_real :
    IsLagrangianCorrespondence
      (CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
      (CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
      (𝓘(ℝ).prod 𝓘(ℝ)) zeroMomentumLocusParam :=
  (isLagrangianCorrespondence_def _ _ _ _).mpr isLagrangianEmbedding_neg_zeroMomentumLocusParam

private lemma isEmbedding_relComp_prodMul_zeroMomentum :
    let f := CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2)
    let g := zeroMomentumLocusParam
    Topology.IsEmbedding
      (fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) // (f p.1).2 = (g p.2).1 } ↦
        ((f p.1.1).1, (g p.1.2).2)) := by
  intro f g
  let ι₁₃ : { p : (ℝ × ℝ) × (ℝ × ℝ) // (f p.1).2 = (g p.2).1 } → TR × TR :=
    fun p ↦ ((f p.1.1).1, (g p.1.2).2)
  let r : TR × TR → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun z ↦ (((0 : ℝ), z.1.2 (1 : ℝ)), (z.1.2 (1 : ℝ), z.2.proj))
  have hproj_cont : Continuous (TotalSpace.proj : TR → ℝ) :=
    FiberBundle.continuous_proj (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ)
  have hr_cont : Continuous r :=
    ((continuous_const (y := (0 : ℝ))).prodMk
      (contMDiff_cotangentEvalOne.continuous.comp continuous_fst)).prodMk
      ((contMDiff_cotangentEvalOne.continuous.comp continuous_fst).prodMk
        (hproj_cont.comp continuous_snd))
  have hg_cont : Continuous g := by
    change Continuous zeroMomentumLocusParam
    rw [zeroMomentumLocusParam_def]
    exact (isSmoothEmbedding_realZeroSection.isEmbedding.continuous.comp continuous_fst).prodMk
      (isSmoothEmbedding_realZeroSection.isEmbedding.continuous.comp continuous_snd)
  have hf_cont : Continuous f :=
    (CotangentBundle.contMDiff_generatingCorrespondence (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
      (contMDiff_prod_of_contDiff (contDiff_fst.mul contDiff_snd))).continuous
  have hι_cont : Continuous ι₁₃ :=
    ((continuous_fst.comp hf_cont).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp hg_cont).comp (continuous_snd.comp continuous_subtype_val))
  have hri : r ∘ ι₁₃ = Subtype.val := by
    funext ⟨⟨⟨x₁, x₂⟩, ⟨x₂', x₃⟩⟩, hp⟩
    have hp1 : x₂ = x₂' := by
      have hproj := congrArg TotalSpace.proj hp
      simpa [f, g, CotangentBundle.generatingCorrespondence_apply,
        CotangentBundle.proj_generatingTarget] using hproj
    have hp2 : x₁ = 0 := by
      have hsnd := congrArg (fun z : TR ↦ z.2 (1 : ℝ)) hp
      have hder : deriv (fun v ↦ x₁ * v) x₂ = x₁ := by simp
      have hfg : (f (x₁, x₂)).2.2 (1 : ℝ) = -x₁ := by
        dsimp only [f]
        have h1 := generatingCorrespondence_real_snd_snd_one (fun q : ℝ × ℝ ↦ q.1 * q.2) x₁ x₂
        rw [hder] at h1; exact h1
      have hg0 : (g (x₂', x₃)).1.2 (1 : ℝ) = 0 := by
        dsimp only [g]; rw [zeroMomentumLocusParam_apply]; exact realZeroSection_snd_apply _ _
      have hsnd' : (f (x₁, x₂)).2.2 (1 : ℝ) = (g (x₂', x₃)).1.2 (1 : ℝ) := hsnd
      rw [hfg, hg0] at hsnd'
      linarith
    have hfst1 : (f (x₁, x₂)).1.2 (1 : ℝ) = x₂ := by
      have hfg := generatingCorrespondence_real_fst_snd_one (fun q : ℝ × ℝ ↦ q.1 * q.2) x₁ x₂
      have hder : deriv (fun u ↦ u * x₂) x₁ = x₂ := by simp
      rwa [hder] at hfg
    have hsnd2 : (g (x₂', x₃)).2.proj = x₃ := by simp [g]
    dsimp only [Function.comp_apply, r, ι₁₃]
    rw [hfst1, hsnd2, hp1, hp2]
  have hind : Topology.IsInducing (r ∘ ι₁₃) := hri ▸ (Topology.IsEmbedding.subtypeVal).isInducing
  refine ⟨Topology.IsInducing.of_comp hι_cont hr_cont hind,
    fun p q h ↦ Subtype.ext (by
      have h1 := congrArg r h
      change (r ∘ ι₁₃) p = (r ∘ ι₁₃) q at h1
      rwa [hri] at h1)⟩

/-- Nondegeneracy of the canonical symplectic form on `T^* ℝ`. -/
lemma isNondegenerate_symplecticForm_real :
    (CotangentBundle.symplecticForm 𝓘(ℝ) ℝ).IsNondegenerate :=
  (CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate

/-- Smoothness of the second projection of `L_{q₁ q₂}` on `T^* ℝ × T^* ℝ`. -/
lemma contMDiff_prodMul_snd :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) IR ∞
      (fun x : ℝ × ℝ ↦
        (CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
          (fun q : ℝ × ℝ ↦ q.1 * q.2) x).2) :=
  ((isLagrangianCorrespondence_iff_twistedProd isNondegenerate_symplecticForm_real
    isNondegenerate_symplecticForm_real (𝓘(ℝ).prod 𝓘(ℝ)) _).1
      isLagrangianCorrespondence_prodMul).isImmersion.contMDiff.snd

/-- Smoothness of the first projection of `L_0` on `T^* ℝ × T^* ℝ`. -/
lemma contMDiff_zeroMomentum_fst :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) IR ∞ (fun y : ℝ × ℝ ↦ (zeroMomentumLocusParam y).1) :=
  ((isLagrangianCorrespondence_iff_twistedProd isNondegenerate_symplecticForm_real
    isNondegenerate_symplecticForm_real (𝓘(ℝ).prod 𝓘(ℝ)) _).1
      isLagrangianCorrespondence_zeroMomentum_real).isImmersion.contMDiff.fst

private lemma isLagrangianCorrespondence_prodMul_zeroMomentum :
    let f := CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2)
    let g := zeroMomentumLocusParam
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      contMDiff_prodMul_snd contMDiff_zeroMomentum_fst transverse_generatingProd_zeroMomentum
    IsLagrangianCorrespondence isNondegenerate_symplecticForm_real
      isNondegenerate_symplecticForm_real
      𝓘(ℝ, Fin (finrank ℝ (ℝ × ℝ) + finrank ℝ (ℝ × ℝ) -
        finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ))) → ℝ)
      (fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) // (f p.1).2 = (g p.2).1 } ↦
        ((f p.1.1).1, (g p.1.2).2)) := by
  intro f g inst
  exact isLagrangianCorrespondence_relComp_transverseFiberProduct
    isNondegenerate_symplecticForm_real isNondegenerate_symplecticForm_real
    isNondegenerate_symplecticForm_real isLagrangianCorrespondence_prodMul
    isLagrangianCorrespondence_zeroMomentum_real
    transverse_generatingProd_zeroMomentum isEmbedding_relComp_prodMul_zeroMomentum

private lemma isSymplectic_symplecticForm_real :
    (CotangentBundle.symplecticForm 𝓘(ℝ) ℝ).IsSymplectic :=
  CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)

private lemma fused_adapted_potential_cotangent
    {γ₁ γ₃ : ℝ → TR} {h₁ h₃ : TR → ℝ}
    (hγ₁ : ContMDiff 𝓘(ℝ) IR ∞ γ₁) (hγ₃ : ContMDiff 𝓘(ℝ) IR ∞ γ₃)
    (hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁) (hh₃ : ContMDiff IR 𝓘(ℝ) 1 h₃)
    (hh₁0 : h₁ (γ₁ 0) = 1) (hh₃0 : h₃ (γ₃ 0) = 1)
    {x₀ : { p : (ℝ × ℝ) × (ℝ × ℝ) //
      (CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
        (fun q : ℝ × ℝ ↦ q.1 * q.2) p.1).2 = (zeroMomentumLocusParam p.2).1 }}
    (hx₀_eq :
      ((CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
          (fun q : ℝ × ℝ ↦ q.1 * q.2) x₀.1.1).1,
        (zeroMomentumLocusParam x₀.1.2).2) = (γ₁ 0, γ₃ 0)) :
    ∃ (U₁₃ : Opens (TR × TR)) (hx₀ : (γ₁ 0, γ₃ 0) ∈ U₁₃)
      (Θ₁₃ : SmoothForm (ModelWithCorners.prod IR IR) U₁₃ ℝ 1),
      mextDerivₗ (ModelWithCorners.prod IR IR) 1 Θ₁₃ = SmoothForm.mpullback
        (Subtype.val : U₁₃ → TR × TR) contMDiff_subtype_val
        (-((CotangentBundle.symplecticForm 𝓘(ℝ) ℝ).twistedProd
          (CotangentBundle.symplecticForm 𝓘(ℝ) ℝ))) ∧
      Θ₁₃.1 ⟨(γ₁ 0, γ₃ 0), hx₀⟩ = 0 ∧
      HasDerivAt (fun s ↦ openWorldlineAction Θ₁₃ (foldedHamiltonian h₁ h₃)
        (foldedCurve γ₁ γ₃ s) 0 0) 0 0 := by
  let _inst := TauCeti.transverseFiberProductChartedSpace (by simp)
    contMDiff_prodMul_snd contMDiff_zeroMomentum_fst transverse_generatingProd_zeroMomentum
  have := TauCeti.isManifold_transverseFiberProduct (by simp)
    contMDiff_prodMul_snd contMDiff_zeroMomentum_fst transverse_generatingProd_zeroMomentum
  have hL₁₃ := isLagrangianCorrespondence_prodMul_zeroMomentum
  have hL₁₃_emb :=
    (isLagrangianCorrespondence_iff_twistedProd isNondegenerate_symplecticForm_real
      isNondegenerate_symplecticForm_real _ _).1 hL₁₃
  have hex :=
    exists_adapted_potential_hasDerivAt_defectAction_zero
      (ω₁ := CotangentBundle.symplecticForm 𝓘(ℝ) ℝ)
      (ω₂ := CotangentBundle.symplecticForm 𝓘(ℝ) ℝ)
      isSymplectic_symplecticForm_real isSymplectic_symplecticForm_real
      hL₁₃_emb.isImmersion.contMDiff hL₁₃_emb.isLagrangianMap hx₀_eq
      (hL₁₃_emb.isImmersion.mfderiv_injective (by simp) x₀) (hh₁0.trans hh₃0.symm)
      (hγ₁.of_le (by simp)) (hγ₃.of_le (by simp)) hh₁ hh₃
  rcases hex with ⟨U₁₃, hx₀, Θ₁₃, hdΘ, hvan, hrest⟩
  have hbdy0 : openOneFormSPairing Θ₁₃ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₃ z.1 z.2) 0 0 -
      (h₃ (γ₃ (0 + 0)) - h₁ (γ₁ (0 - 0))) = 0 := by
    have hsp : openOneFormSPairing Θ₁₃ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₃ z.1 z.2) 0 0 = 0 := by
      have hmem : foldedCurve γ₁ γ₃ 0 0 ∈ U₁₃ := by
        rw [foldedCurve_apply, sub_zero, add_zero]
        exact hx₀
      rw [openOneFormSPairing_apply_of_mem Θ₁₃ _ hmem,
        show (⟨foldedCurve γ₁ γ₃ 0 0, hmem⟩ : U₁₃) = ⟨(γ₁ 0, γ₃ 0), hx₀⟩ from
          Subtype.ext (by simp only [foldedCurve_apply, sub_zero, add_zero]), hvan]
      rfl
    rw [hsp, add_zero, sub_zero, hh₁0, hh₃0, sub_self, sub_zero]
  exact ⟨U₁₃, hx₀, Θ₁₃, hdΘ, hvan, hrest.2.1 le_rfl (fun τ hτ ↦ by
    rw [Icc_self] at hτ; subst hτ
    rw [foldedCurve_apply, sub_zero, add_zero]
    exact hx₀) hbdy0⟩

/-- **Joint fusion non-vacuity witness on `T^* ℝ`**: instantiates
`exists_adapted_potential_fused_topologicalDefect` on `M₁ = M₂ = M₃ = CotangentBundle 𝓘(ℝ) ℝ`
with `L₁₂ = generatingCorrespondence (q.1 * q.2)`, `L₂₃ = zeroMomentumLocusParam`, non-constant
curves, and nonzero distinct matching Hamiltonians. -/
theorem nonvacuity_fused_topologicalDefect_cotangent :
    let ωR := CotangentBundle.symplecticForm 𝓘(ℝ) ℝ
    let f := CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2)
    let g := zeroMomentumLocusParam
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      contMDiff_prodMul_snd contMDiff_zeroMomentum_fst transverse_generatingProd_zeroMomentum
    let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
    let ψ : ℝ → ℝ := fun t ↦ t * (1 + t ^ 2)⁻¹
    let γ₁ : ℝ → TR := realCotangentLift ψ φ
    let γ₂ : ℝ → TR := realCotangentLift φ ψ
    let γ₃ : ℝ → TR := realCotangentLift φ ψ
    let h₁ : TR → ℝ := fun z ↦ z.proj ^ 2 + (z.2 (1 : ℝ)) ^ 2
    let h₂ : TR → ℝ := fun z ↦ z.proj ^ 2 + 2 * (z.2 (1 : ℝ)) ^ 2
    let h₃ : TR → ℝ := fun z ↦ z.proj ^ 4 + 3 * (z.2 (1 : ℝ)) ^ 2
    let ι₁₃ : { p : (ℝ × ℝ) × (ℝ × ℝ) // (f p.1).2 = (g p.2).1 } → TR × TR :=
      fun p ↦ ((f p.1.1).1, (g p.1.2).2)
    IsLagrangianCorrespondence isNondegenerate_symplecticForm_real
        isNondegenerate_symplecticForm_real
        𝓘(ℝ, Fin (finrank ℝ (ℝ × ℝ) + finrank ℝ (ℝ × ℝ) -
          finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ))) → ℝ) ι₁₃ ∧
      (γ₁ 0, γ₃ 0) ∈ geometricCompositionSet (Set.range f) (Set.range g) ∧
      (∃ (U₁₃ : Opens (TR × TR)) (hx₀ : (γ₁ 0, γ₃ 0) ∈ U₁₃)
        (Θ₁₃ : SmoothForm (ModelWithCorners.prod IR IR) U₁₃ ℝ 1),
        mextDerivₗ (ModelWithCorners.prod IR IR) 1 Θ₁₃ = SmoothForm.mpullback
          (Subtype.val : U₁₃ → TR × TR) contMDiff_subtype_val (-(ωR.twistedProd ωR)) ∧
        Θ₁₃.1 ⟨(γ₁ 0, γ₃ 0), hx₀⟩ = 0 ∧
        HasDerivAt (fun s ↦ openWorldlineAction Θ₁₃ (foldedHamiltonian h₁ h₃)
          (foldedCurve γ₁ γ₃ s) 0 0) 0 0) ∧
      γ₁ 0 ≠ γ₁ 1 ∧ γ₂ 0 ≠ γ₂ 1 ∧ γ₃ 0 ≠ γ₃ 1 ∧
      h₁ (γ₁ 0) = 1 ∧ h₁ (γ₁ 0) ≠ 0 ∧ h₂ (γ₂ 0) ≠ 0 ∧ h₃ (γ₃ 0) ≠ 0 := by
  intro ωR f g inst φ ψ γ₁ γ₂ γ₃ h₁ h₂ h₃ ι₁₃
  have hL₁₃ : IsLagrangianCorrespondence isNondegenerate_symplecticForm_real
      isNondegenerate_symplecticForm_real
      𝓘(ℝ, Fin (finrank ℝ (ℝ × ℝ) + finrank ℝ (ℝ × ℝ) -
        finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ))) → ℝ) ι₁₃ :=
    isLagrangianCorrespondence_prodMul_zeroMomentum
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_invOneAddSq
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_id.mul contDiff_invOneAddSq
  have hγ₁ : ContMDiff 𝓘(ℝ) IR ∞ γ₁ := contMDiff_realCotangentLift hψ_cd hφ_cd
  have hγ₂ : ContMDiff 𝓘(ℝ) IR ∞ γ₂ := contMDiff_realCotangentLift hφ_cd hψ_cd
  have hγ₃ : ContMDiff 𝓘(ℝ) IR ∞ γ₃ := contMDiff_realCotangentLift hφ_cd hψ_cd
  have hq : ContMDiff IR (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : TR ↦ (z.proj, z.2 (1 : ℝ))) :=
    (contMDiff_proj (n := ∞) _).prodMk contMDiff_cotangentEvalOne
  have hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁ :=
    ((contMDiff_prod_of_contDiff ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).comp hq).of_le
      (by simp)
  have hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂ :=
    ((contMDiff_prod_of_contDiff ((contDiff_fst.pow 2).add
      (contDiff_const.mul (contDiff_snd.pow 2)))).comp hq).of_le (by simp)
  have hh₃ : ContMDiff IR 𝓘(ℝ) 1 h₃ :=
    ((contMDiff_prod_of_contDiff ((contDiff_fst.pow 4).add
      (contDiff_const.mul (contDiff_snd.pow 2)))).comp hq).of_le (by simp)
  have hf_eq : (γ₁ 0, γ₂ 0) = f (0, 1) := by
    refine Prod.ext
      (cotangentReal_eq_of_snd_one (by simp [γ₁, ψ, f,
        CotangentBundle.generatingCorrespondence_apply, CotangentBundle.proj_generatingSource]) ?_)
      (cotangentReal_eq_of_snd_one (by simp [γ₂, φ, f,
        CotangentBundle.generatingCorrespondence_apply, CotangentBundle.proj_generatingTarget]) ?_)
    · have hfg := generatingCorrespondence_real_fst_snd_one (fun q : ℝ × ℝ ↦ q.1 * q.2) 0 1
      have hder : deriv (fun u : ℝ ↦ u * 1) 0 = 1 := by simp
      rw [hder] at hfg
      have h0 : (γ₁ 0).2 (1 : ℝ) = 1 := (realCotangentLift_snd_one ψ φ 0).trans (by simp [φ])
      exact h0.trans hfg.symm
    · have hfg := generatingCorrespondence_real_snd_snd_one (fun q : ℝ × ℝ ↦ q.1 * q.2) 0 1
      have hder : deriv (fun v : ℝ ↦ 0 * v) 1 = 0 := by simp
      rw [hder, neg_zero] at hfg
      have h0 : (γ₂ 0).2 (1 : ℝ) = 0 := (realCotangentLift_snd_one φ ψ 0).trans (by simp [ψ])
      exact h0.trans hfg.symm
  have hg_eq : (γ₂ 0, γ₃ 0) = g (1, 1) := by
    refine Prod.ext
      (cotangentReal_eq_of_snd_one (by simp [γ₂, φ, g]) ?_)
      (cotangentReal_eq_of_snd_one (by simp [γ₃, φ, g]) ?_)
    · exact (show (γ₂ 0).2 (1 : ℝ) = 0 from
          (realCotangentLift_snd_one φ ψ 0).trans (by simp [ψ])).trans
        (by dsimp only [g]; rw [zeroMomentumLocusParam_apply]
            exact (realZeroSection_snd_apply 1 (1 : ℝ)).symm)
    · exact (show (γ₃ 0).2 (1 : ℝ) = 0 from
          (realCotangentLift_snd_one φ ψ 0).trans (by simp [ψ])).trans
        (by dsimp only [g]; rw [zeroMomentumLocusParam_apply]
            exact (realZeroSection_snd_apply 1 (1 : ℝ)).symm)
  have hh₁0 : h₁ (γ₁ 0) = 1 := by
    change (γ₁ 0).proj ^ 2 + ((γ₁ 0).2 (1 : ℝ)) ^ 2 = 1
    rw [show (γ₁ 0).2 (1 : ℝ) = 1 from (realCotangentLift_snd_one ψ φ 0).trans (by simp [φ])]
    simp [γ₁, ψ]
  have hh₂0 : h₂ (γ₂ 0) = 1 := by
    change (γ₂ 0).proj ^ 2 + 2 * ((γ₂ 0).2 (1 : ℝ)) ^ 2 = 1
    rw [show (γ₂ 0).2 (1 : ℝ) = 0 from (realCotangentLift_snd_one φ ψ 0).trans (by simp [ψ])]
    simp [γ₂, φ]
  have hh₃0 : h₃ (γ₃ 0) = 1 := by
    change (γ₃ 0).proj ^ 4 + 3 * ((γ₃ 0).2 (1 : ℝ)) ^ 2 = 1
    rw [show (γ₃ 0).2 (1 : ℝ) = 0 from (realCotangentLift_snd_one φ ψ 0).trans (by simp [ψ])]
    simp [γ₃, φ]
  let x₀ : { p : (ℝ × ℝ) × (ℝ × ℝ) // (f p.1).2 = (g p.2).1 } :=
    ⟨((0, 1), (1, 1)), (congrArg Prod.snd hf_eq).symm.trans (congrArg Prod.fst hg_eq)⟩
  have hx₀_eq : ι₁₃ x₀ = (γ₁ 0, γ₃ 0) :=
    Prod.ext (congrArg Prod.fst hf_eq).symm (congrArg Prod.snd hg_eq).symm
  have hgeom : (γ₁ 0, γ₃ 0) ∈ geometricCompositionSet (Set.range f) (Set.range g) :=
    fused_point_mem_geometricCompositionSet (Set.range f) (Set.range g)
      ⟨(0, 1), hf_eq.symm⟩ ⟨(1, 1), hg_eq.symm⟩
  refine ⟨hL₁₃, hgeom, fused_adapted_potential_cotangent hγ₁ hγ₃ hh₁ hh₃ hh₁0 hh₃0 hx₀_eq,
    ?_, ?_, ?_, hh₁0, ?_, ?_, ?_⟩
  · intro heq; have hp := congrArg TotalSpace.proj heq; norm_num [γ₁, ψ] at hp
  · intro heq; have hp := congrArg TotalSpace.proj heq; norm_num [γ₂, φ] at hp
  · intro heq; have hp := congrArg TotalSpace.proj heq; norm_num [γ₃, φ] at hp
  · rw [hh₁0]; norm_num
  · rw [hh₂0]; norm_num
  · rw [hh₃0]; norm_num

end Papers.arxiv_2301_04143
