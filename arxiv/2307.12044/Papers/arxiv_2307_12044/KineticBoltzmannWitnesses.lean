module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2307_12044.KineticBoltzmannLeader
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Active-Regime 2D Povzner–Boltzmann Non-Vacuity Witnesses (`arXiv:2307.12044`)

Concrete 2D non-vacuity witnesses on `params2D` at `α = 1 / 100` for follower (`lam = 0`) and
leader (`lam = 1`) weak-strong Povzner–Boltzmann Jacobian equivalence on `uniformDiskDensity`
(`η = 100`), together with a joint active-regime witness for `IsPovznerBoltzmannSolution`,
`IsPovznerBoltzmannWeakSolution`, `hasDerivAt_totalMass_eq_zero_of_povznerBoltzmann`, and
`totalMass_eq_init_of_povznerBoltzmann`.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

local notation:max "Vel " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Phase " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
local notation "BallS(" x ", " r ")" => SProd.sprod (Metric.closedBall x r) Set.univ
local notation "GainKer(" pV ", " J ", " f ", " l ", " lS ", " p ", " q ")" =>
  (J l (Prod.fst p) (Prod.fst q) (Prod.snd p, Prod.snd q))⁻¹ *
    f l (Prod.fst p, Prod.fst (pV l (Prod.fst p) (Prod.fst q) (Prod.snd p, Prod.snd q))) *
    f lS (Prod.fst q, Prod.snd (pV l (Prod.fst p) (Prod.fst q) (Prod.snd p, Prod.snd q)))
local notation "GainInd(" d ", " r ", " pV ", " J ", " f ", " ψ ", " l ", " lS ")" =>
  fun pq : Phase d × Phase d ↦ Set.indicator BallS(Prod.fst (Prod.fst pq),
    r (Prod.fst (Prod.fst pq)))
    (fun q ↦ GainKer(pV, J, f, l, lS, Prod.fst pq, q) * ψ (Prod.fst pq)) (Prod.snd pq)
local notation "LossInd(" d ", " r ", " f ", " ψ ", " l ", " lS ")" =>
  fun pq : Phase d × Phase d ↦ Set.indicator BallS(Prod.fst (Prod.fst pq),
    r (Prod.fst (Prod.fst pq)))
    (fun q ↦ f l (Prod.fst pq) * f lS q * ψ (Prod.fst pq)) (Prod.snd pq)
local notation "WeakGainInd(" d ", " P ", " α ", " r ", " f ", " ψ ", " l ", " lS ")" =>
  fun pq : Phase d × Phase d ↦ Set.indicator BallS(Prod.fst (Prod.fst pq),
    r (Prod.fst (Prod.fst pq)))
    (fun q ↦ ψ (Prod.fst (Prod.fst pq), binaryPostVel P α l (Prod.fst (Prod.fst pq)) (Prod.fst q)
      (Prod.snd (Prod.fst pq)) (Prod.snd q)) * f l (Prod.fst pq) * f lS q) (Prod.snd pq)

/-! ### Concrete active-regime 2D non-vacuity witnesses -/

section ActiveRegimeWitnesses

private lemma measurePreserving_prod_reorder_wit {d : ℕ} :
    MeasurePreserving (fun pq : Phase d × Phase d ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2)))
      volume volume := by
  let μ := (volume : Measure (Vel d))
  rw [Measure.volume_eq_prod (Phase d) (Phase d), Measure.volume_eq_prod (Vel d) (Vel d)]
  exact ((measurePreserving_prodAssoc μ μ (μ.prod μ)).symm.comp ((MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc μ μ μ).comp (((Measure.measurePreserving_swap (μ := μ)
      (ν := μ)).prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc μ μ μ).symm)))).comp
    (measurePreserving_prodAssoc μ μ (μ.prod μ))

private lemma ballS_indicator_eq {d : ℕ} (r0 : ℝ) (F : Phase d → Phase d → ℝ) :
    (fun pq : Phase d × Phase d ↦ BallS(pq.1.1, r0).indicator (F pq.1) pq.2) =
      {pq : Phase d × Phase d | dist pq.2.1 pq.1.1 ≤ r0}.indicator (fun pq ↦ F pq.1 pq.2) :=
  funext fun pq ↦ by by_cases h : dist pq.2.1 pq.1.1 ≤ r0 <;> simp [Set.mem_prod, h]

private lemma measurableSet_ballS_rel {d : ℕ} (r0 : ℝ) :
    MeasurableSet {pq : Phase d × Phase d | dist pq.2.1 pq.1.1 ≤ r0} :=
  (isClosed_le (continuous_snd.fst.dist continuous_fst.fst) continuous_const).measurableSet

private lemma integrable_ballS_mul_bounded {d : ℕ} (r0 : ℝ) {f₁ f₂ : Phase d → ℝ}
    {g : Phase d × Phase d → ℝ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hgm : Measurable g) (hgb : ∀ pq, ‖g pq‖ ≤ 1) :
    Integrable fun pq : Phase d × Phase d ↦ BallS(pq.1.1, r0).indicator
      (fun q ↦ g (pq.1, q) * f₁ pq.1 * f₂ q) pq.2 := by
  have hS := measurableSet_ballS_rel (d := d) r0
  rw [ballS_indicator_eq r0 (fun p q ↦ g (p, q) * f₁ p * f₂ q)]
  refine ((hf₁.mul_prod hf₂).indicator hS).norm.mono' (((hgm.aestronglyMeasurable.mul
    (hf₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
    (hf₂.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)).indicator hS) (Eventually.of_forall fun pq ↦ ?_)
  by_cases h : pq ∈ {pq : Phase d × Phase d | dist pq.2.1 pq.1.1 ≤ r0}
  · simp only [Set.indicator_of_mem h, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hgb pq)
      (mul_nonneg (norm_nonneg (f₁ pq.1)) (norm_nonneg (f₂ pq.2)))).trans_eq (one_mul _)
  · simp [Set.indicator_of_notMem h]

private lemma integrable_loss_ballS {d : ℕ} (r0 : ℝ) {f : Fin 2 → Phase d → ℝ}
    {ψ : Phase d → ℝ} (lam lS : Fin 2) (hfI : Integrable (f lam)) (hfSI : Integrable (f lS))
    (hψm : Measurable ψ) (hψb : ∀ p, ‖ψ p‖ ≤ 1) :
    Integrable (LossInd(d, fun _ ↦ r0, f, ψ, lam, lS)) :=
  (integrable_ballS_mul_bounded r0 hfI hfSI (g := fun pq : Phase d × Phase d ↦ ψ pq.1)
    (hψm.comp measurable_fst) fun pq ↦ hψb pq.1).congr <| Eventually.of_forall fun pq ↦ by
      dsimp only; congr 1; funext q; ring

private lemma measurable_repAttForce {d nSrc : ℕ} (P : SwarmParams d nSrc) :
    Measurable (fun pq : Phase d × Phase d ↦
      repulsionForce P.cRep pq.1.1 pq.2.1 + attractionForce P.cAtt pq.1.1 pq.2.1) := by
  have hs : Measurable (fun pq : Phase d × Phase d ↦ pq.2.1 - pq.1.1) :=
    measurable_snd.fst.sub measurable_fst.fst
  simp_rw [repulsionForce_def, attractionForce_def]
  exact ((measurable_const.div ((continuous_pow 2).measurable.comp
    (continuous_norm.measurable.comp hs))).smul hs).add (hs.const_smul P.cAtt)

private lemma measurable_binaryPreVelZero {d nSrc : ℕ} (P : SwarmParams d nSrc) (α : ℝ) :
    Measurable (fun pq : Phase d × Phase d ↦ binaryPreVelZero P α pq.1.1 pq.2.1 (pq.1.2,
      pq.2.2)) := by
  simp_rw [binaryPreVelZero_def]
  exact (((measurable_fst.snd.sub (measurable_snd.snd.const_smul (α * P.cAli))).sub
    ((measurable_repAttForce P).const_smul α)).const_smul (1 - α * P.cAli)⁻¹).prodMk
    measurable_snd.snd

private lemma measurable_binaryPostVel {d nSrc : ℕ} (P : SwarmParams d nSrc) (α : ℝ)
    (lam : Fin 2) : Measurable (fun pq : Phase d × Phase d ↦
      binaryPostVel P α lam pq.1.1 pq.2.1 pq.1.2 pq.2.2) := by
  fin_cases lam
  · change Measurable (fun pq : Phase d × Phase d ↦
      binaryPostVel P α 0 pq.1.1 pq.2.1 pq.1.2 pq.2.2)
    simp_rw [binaryPostVel_zero_eq_affine]
    have hlin : Continuous (fun pq : Phase d × Phase d ↦
        (1 - α * P.cAli) • pq.1.2 + (α * P.cAli) • pq.2.2) := by fun_prop
    exact hlin.measurable.add ((measurable_repAttForce P).const_smul α)
  · change Measurable (fun pq : Phase d × Phase d ↦
      binaryPostVel P α 1 pq.1.1 pq.2.1 pq.1.2 pq.2.2)
    simp_rw [binaryPostVel_one_eq_shift_add_radial]
    have hrad : Continuous (fun v : Vel d ↦ leaderRadialMap P.cV P.s α v) := by
      simp_rw [leaderRadialMap_def]; fun_prop
    exact ((measurable_leaderShift P α).comp (measurable_fst.fst.prodMk measurable_snd.fst)).add
      (hrad.measurable.comp measurable_fst.snd)

private lemma integrable_gain_of_changeOfVars {d nSrc : ℕ} (P : SwarmParams d nSrc) (α r0 : ℝ)
    (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d)
    (J : Fin 2 → Vel d → Vel d → Phase d → ℝ) (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ)
    (lam lS : Fin 2) (U : Vel d → Vel d → Set (Phase d)) (hU : ∀ x y, MeasurableSet (U x y))
    (hInj : ∀ x y, Set.InjOn (binaryVelMap P α lam x y) (U x y))
    (hPre : ∀ x y, ∀ vv ∈ U x y, preVel lam x y (binaryVelMap P α lam x y vv) = vv)
    (hJ : ∀ x y, ∀ vv ∈ U x y, J lam x y (binaryVelMap P α lam x y vv) =
      |(fderiv ℝ (binaryVelMap P α lam x y) vv).det|)
    (hJnz : ∀ x y, ∀ vv ∈ U x y, |(fderiv ℝ (binaryVelMap P α lam x y) vv).det| ≠ 0)
    (hSuppPost : ∀ x y, y ∈ Metric.closedBall x r0 →
      ∀ ww ∉ binaryVelMap P α lam x y '' U x y, (J lam x y ww)⁻¹ *
        f lam (x, (preVel lam x y ww).1) * f lS (y, (preVel lam x y ww).2) = 0)
    (hψm : Measurable ψ) (hψb : ∀ p, ‖ψ p‖ ≤ 1) (hfm : Measurable (f lam))
    (hfSm : Measurable (f lS)) (hfI : Integrable (f lam)) (hfSI : Integrable (f lS))
    (hPm : Measurable (fun pq : Phase d × Phase d ↦ preVel lam pq.1.1 pq.2.1 (pq.1.2, pq.2.2)))
    (hJm : Measurable (fun pq : Phase d × Phase d ↦ J lam pq.1.1 pq.2.1 (pq.1.2, pq.2.2))) :
    Integrable (GainInd(d, fun _ ↦ r0, preVel, J, f, ψ, lam, lS)) := by
  let G := GainInd(d, fun _ ↦ r0, preVel, J, f, ψ, lam, lS)
  let L : Phase d × Phase d → ℝ := fun pq ↦
    BallS(pq.1.1, r0).indicator (fun q ↦ f lam pq.1 * f lS q) pq.2
  have hMeas : Measurable G := by
    change Measurable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, r0).indicator (fun q ↦ GainKer(preVel, J, f, lam, lS, pq.1, q) * ψ pq.1) pq.2)
    rw [ballS_indicator_eq r0 (fun p q ↦ GainKer(preVel, J, f, lam, lS, p, q) * ψ p)]
    exact ((((hJm.inv.mul (hfm.comp (measurable_fst.fst.prodMk hPm.fst))).mul
      (hfSm.comp (measurable_snd.fst.prodMk hPm.snd))).mul
      (hψm.comp measurable_fst)).indicator (measurableSet_ballS_rel r0))
  have hLoss : Integrable L := by
    simpa [L] using integrable_ballS_mul_bounded r0 hfI hfSI (g := fun _ ↦ 1) measurable_const
      fun _ ↦ by simp
  have hm := measurePreserving_prod_reorder_wit (d := d)
  let e : Phase d × Phase d ≃ᵐ Phase d × Phase d :=
    ⟨⟨fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2)), fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩, hm.measurable, hm.measurable⟩
  refine ⟨hMeas.aestronglyMeasurable, lt_of_le_of_lt ?_ hLoss.hasFiniteIntegral⟩
  have hGcomp : AEMeasurable (fun a : Phase d × Phase d ↦ ‖G ((a.1.1, a.2.1), a.1.2, a.2.2)‖ₑ)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod (Phase d) (Phase d)]
    exact (hMeas.comp hm.measurable).aestronglyMeasurable.eNorm
  have hLcomp : AEMeasurable (fun a : Phase d × Phase d ↦ ‖L ((a.1.1, a.2.1), a.1.2, a.2.2)‖ₑ)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod (Phase d) (Phase d)]
    exact (hLoss.aestronglyMeasurable.comp_measurePreserving hm).eNorm
  rw [← hm.lintegral_comp_emb e.measurableEmbedding (fun pq ↦ ‖G pq‖ₑ),
    ← hm.lintegral_comp_emb e.measurableEmbedding (fun pq ↦ ‖L pq‖ₑ),
    Measure.volume_eq_prod (Phase d) (Phase d), lintegral_prod _ hGcomp, lintegral_prod _ hLcomp]
  refine lintegral_mono fun xx ↦ ?_
  let T := binaryVelMap P α lam xx.1 xx.2; let S := U xx.1 xx.2
  let g₁ : Phase d → ENNReal := fun ww ↦ ‖G ((xx.1, ww.1), (xx.2, ww.2))‖ₑ
  let l₁ : Phase d → ENNReal := fun vv ↦ ‖L ((xx.1, vv.1), (xx.2, vv.2))‖ₑ
  have hDf : ∀ vv ∈ S, HasFDerivWithinAt T (fderiv ℝ T vv) S vv := fun vv _ ↦
    (differentiable_binaryVelMap P α lam xx.1 xx.2 vv).hasFDerivAt.hasFDerivWithinAt
  by_cases hx : xx.2 ∈ Metric.closedBall xx.1 r0
  · have hImgMeas : MeasurableSet (T '' S) := by
      have hEmb := measurableEmbedding_of_fderivWithin (hU xx.1 xx.2) hDf (hInj xx.1 xx.2)
      simpa [Set.range_domRestrict] using hEmb.measurableSet_range
    have h1 : ∫⁻ ww, g₁ ww = ∫⁻ ww in T '' S, g₁ ww := by
      rw [← lintegral_indicator hImgMeas]; refine lintegral_congr fun ww ↦ ?_
      by_cases hww : ww ∈ T '' S
      · rw [Set.indicator_of_mem hww]
      · rw [Set.indicator_of_notMem hww]; dsimp only [g₁, G]
        rw [Set.indicator_of_mem (⟨hx, trivial⟩ : (xx.2, ww.2) ∈ BallS(xx.1, r0))]
        dsimp only; rw [hSuppPost xx.1 xx.2 hx ww hww, zero_mul, eNorm_zero]
    rw [h1, Measure.volume_eq_prod (Vel d) (Vel d), lintegral_image_eq_lintegral_abs_det_fderiv_mul
      ((volume : Measure (Vel d)).prod volume) (hU xx.1 xx.2) hDf (hInj xx.1 xx.2) g₁,
      ← Measure.volume_eq_prod]
    refine (setLIntegral_mono_ae' (hU xx.1 xx.2) (Eventually.of_forall fun vv hvv ↦ ?_)).trans
      (setLIntegral_le_lintegral S l₁)
    dsimp only [g₁, l₁, G, L, T]
    rw [Set.indicator_of_mem (⟨hx, trivial⟩ : (xx.2, (T vv).2) ∈ BallS(xx.1, r0)),
      Set.indicator_of_mem (⟨hx, trivial⟩ : (xx.2, vv.2) ∈ BallS(xx.1, r0)), binaryVelMap_fst,
      binaryVelMap_snd, ← binaryVelMap_def P α lam xx.1 xx.2 vv, hPre xx.1 xx.2 vv hvv,
      hJ xx.1 xx.2 vv hvv, ← Real.eNorm_eq_ofReal (abs_nonneg _), ← eNorm_mul, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hJnz xx.1 xx.2 vv hvv), one_mul, eNorm_mul]
    have hψe : ‖ψ (xx.1, binaryPostVel P α lam xx.1 xx.2 vv.1 vv.2)‖ₑ ≤ 1 := by
      simpa [Real.eNorm_eq_ofReal_abs] using
        ENNReal.ofReal_le_ofReal (hψb (xx.1, binaryPostVel P α lam xx.1 xx.2 vv.1 vv.2))
    exact (mul_le_mul' le_rfl hψe).trans_eq (mul_one _)
  · have h0 : ∀ y : Phase d, ‖G ((xx.1, y.1), xx.2, y.2)‖ₑ = 0 := fun y ↦ by
      simp [G, Set.mem_prod, hx]
    simp [h0]

private lemma integrable_gain_zero_ballS {d nSrc : ℕ} {P : SwarmParams d nSrc} {α : ℝ}
    (hα : 1 - α * P.cAli ≠ 0) (r0 : ℝ) {f : Fin 2 → Phase d → ℝ} {ψ : Phase d → ℝ} (lS : Fin 2)
    (hψm : Measurable ψ) (hψb : ∀ p, ‖ψ p‖ ≤ 1) (hf0m : Measurable (f 0))
    (hfSm : Measurable (f lS)) (hf0I : Integrable (f 0)) (hfSI : Integrable (f lS)) :
    Integrable (GainInd(d, fun _ ↦ r0, fun _ ↦ binaryPreVelZero P α,
      fun _ _ _ _ ↦ |1 - α * P.cAli| ^ d, f, ψ, 0, lS)) :=
  integrable_gain_of_changeOfVars P α r0 (fun _ ↦ binaryPreVelZero P α)
    (fun _ _ _ _ ↦ |1 - α * P.cAli| ^ d) f ψ 0 lS (fun _ _ ↦ Set.univ)
    (fun _ _ ↦ MeasurableSet.univ) (fun x y ↦ (binaryVelMap_zero_bijective hα x y).injective.injOn)
    (fun x y vv _ ↦ binaryPreVelZero_binaryVelMap hα x y vv)
    (fun x y vv _ ↦ (abs_det_fderiv_binaryVelMap_zero P α x y vv).symm)
    (fun _ _ _ _ ↦ by
      rw [abs_det_fderiv_binaryVelMap_zero]; exact pow_ne_zero d (abs_ne_zero.mpr hα))
    (fun x y _ _ h ↦ (h (by
      rw [Set.image_univ, (binaryVelMap_zero_bijective hα x y).surjective.range_eq]; trivial)).elim)
    hψm hψb hf0m hfSm hf0I hfSI (measurable_binaryPreVelZero P α) measurable_const

private lemma integrable_gain_one_ballS {d nSrc : ℕ} (hd : 1 ≤ d) {P : SwarmParams d nSrc}
    {α R : ℝ} (hbc : 0 ≤ α * P.cV) (hR0 : 0 ≤ R) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
    (r0 : ℝ) {f : Fin 2 → Phase d → ℝ} {ψ : Phase d → ℝ} (lS : Fin 2)
    (hSupp : ∀ x v, R < ‖v‖ → f 1 (x, v) = 0) (hψm : Measurable ψ) (hψb : ∀ p, ‖ψ p‖ ≤ 1)
    (hf1m : Measurable (f 1)) (hfSm : Measurable (f lS)) (hf1I : Integrable (f 1))
    (hfSI : Integrable (f lS)) :
    Integrable (GainInd(d, fun _ ↦ r0, fun _ ↦ binaryPreVelOneOn hd P α R,
      fun _ ↦ binaryJacOneOn hd P α R, f, ψ, 1, lS)) :=
  integrable_gain_of_changeOfVars P α r0 (fun _ ↦ binaryPreVelOneOn hd P α R)
    (fun _ ↦ binaryJacOneOn hd P α R) f ψ 1 lS
    (fun _ _ ↦ Metric.closedBall (0 : Vel d) R ×ˢ Set.univ)
    (fun _ _ ↦ measurableSet_closedBall.prod MeasurableSet.univ)
    (fun x y ↦ binaryVelMap_one_injOn_closedBall P hbc hR0 hR x y)
    (fun x y _ hvv ↦ binaryPreVelOneOn_binaryVelMap hd P hbc hR0 hR x y hvv)
    (fun x y _ hvv ↦ binaryJacOneOn_binaryVelMap hd P hbc hR0 hR x y hvv)
    (fun x y _ hvv ↦ abs_ne_zero.mpr
      (det_fderiv_binaryVelMap_one_pos_of_mem_closedBall hd P hbc hR x y hvv).ne')
    (fun x y _ _ hww ↦ by
      rw [hSupp x _ (norm_binaryPreVelOneOn_fst_gt_of_notMem hd P hbc hR0 hR x y hww),
        mul_zero, zero_mul]) hψm hψb hf1m hfSm hf1I hfSI
    (measurable_binaryPreVelOneOn hd P hbc hR0 hR) (measurable_binaryJacOneOn hd P hbc hR0 hR)

private lemma uniformDiskDensity_witness_aux (r0 : ℝ) (lam lS : Fin 2) :
    let ψ : Phase 2 → ℝ :=
      (Metric.closedBall (0 : Vel 2) 1 ×ˢ Metric.closedBall (0 : Vel 2) 1).indicator 1
    Measurable (uniformDiskDensity lam) ∧ Integrable (uniformDiskDensity lam) ∧ Measurable ψ ∧
      (∀ p, ‖ψ p‖ ≤ 1) ∧ Integrable (LossInd(2, fun _ ↦ r0, uniformDiskDensity, ψ, lam, lS)) ∧
      Integrable (WeakGainInd(2, params2D, 1 / 100, fun _ ↦ r0, uniformDiskDensity, ψ, lam,
        lS)) := by
  intro ψ
  have hB : MeasurableSet (Metric.closedBall (0 : Vel 2) 1 ×ˢ Metric.closedBall (0 : Vel 2) 1) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hm l : Measurable (uniformDiskDensity l) := by
    rw [uniformDiskDensity_def]; exact measurable_const.indicator hB
  have hI l : Integrable (uniformDiskDensity l) := by
    rw [uniformDiskDensity_def]
    exact (integrableOn_const (hs := ((isCompact_closedBall (0 : Vel 2) 1).prod
      (isCompact_closedBall (0 : Vel 2) 1)).measure_lt_top.ne)
      (hC := eNorm_ne_top)).integrable_indicator hB
  have hψm : Measurable ψ := measurable_const.indicator hB
  have hψb p : ‖ψ p‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans_eq (by simp)
  have hLoss := integrable_loss_ballS r0 lam lS (hI lam) (hI lS) hψm hψb
  have hWeakGain :
      Integrable (WeakGainInd(2, params2D, 1 / 100, fun _ ↦ r0, uniformDiskDensity, ψ, lam, lS)) :=
    integrable_ballS_mul_bounded r0 (hI lam) (hI lS)
      (hψm.comp (measurable_fst.fst.prodMk (measurable_binaryPostVel params2D (1 / 100) lam)))
      fun _ ↦ hψb _
  exact ⟨hm lam, hI lam, hψm, hψb, hLoss, hWeakGain⟩

/-- Concrete 2D non-vacuity witness for `integral_povznerBoltzmannOp_mul_eq_weakOp_zero` on
`params2D` at `α = 0.01`, `uniformDiskDensity`, and `kineticTopologicalRadius`. -/
theorem integral_povznerBoltzmannOp_mul_eq_weakOp_zero_params2D_witness :
    let B₁ : Set (Vel 2) := Metric.closedBall 0 1
    let ψ : Phase 2 → ℝ := (B₁ ×ˢ B₁).indicator (fun _ ↦ 1)
    let r0 := kineticTopologicalRadius uniformDiskDensity 0 (1 / 4)
    ∫ p, povznerBoltzmannOp 100 (fun _ ↦ r0) (fun _ ↦ binaryPreVelZero params2D (1 / 100))
        (fun _ _ _ _ ↦ |1 - (1 / 100 : ℝ) * params2D.cAli| ^ 2) uniformDiskDensity 0 p * ψ p =
      povznerBoltzmannWeakOp params2D (1 / 100) 100 (fun _ ↦ r0) uniformDiskDensity ψ 0 := by
  intro B₁ ψ r0
  have hα : 1 - (1 / 100 : ℝ) * params2D.cAli ≠ 0 := by simp [params2D_def]; norm_num
  refine integral_povznerBoltzmannOp_mul_eq_weakOp_zero hα 100 (fun _ ↦ r0)
    uniformDiskDensity ψ ?_ ?_ ?_ <;> intro lS
  · obtain ⟨hm0, hI0, hψm, hψb, _, _⟩ := uniformDiskDensity_witness_aux r0 0 lS
    obtain ⟨hmS, hIS, _, _, _, _⟩ := uniformDiskDensity_witness_aux r0 lS 0
    exact integrable_gain_zero_ballS hα r0 lS hψm hψb hm0 hmS hI0 hIS
  · exact (uniformDiskDensity_witness_aux r0 0 lS).2.2.2.2.1
  · exact (uniformDiskDensity_witness_aux r0 0 lS).2.2.2.2.2

/-- Concrete 2D leader non-vacuity witness for `integral_povznerBoltzmannOp_mul_eq_weakOp_one` on
`params2D` at `α = 0.01`, `R = 1`, `uniformDiskDensity`, and `kineticTopologicalRadius`. -/
theorem integral_povznerBoltzmannOp_mul_eq_weakOp_one_params2D_witness :
    let B₁ : Set (Vel 2) := Metric.closedBall 0 1
    let ψ : Phase 2 → ℝ := (B₁ ×ˢ B₁).indicator (fun _ ↦ 1)
    let r0 := kineticTopologicalRadius uniformDiskDensity 0 (1 / 4)
    ∫ p, povznerBoltzmannOp 100 (fun _ ↦ r0)
        (fun _ ↦ binaryPreVelOneOn (by decide) params2D (1 / 100) 1)
        (fun _ ↦ binaryJacOneOn (by decide) params2D (1 / 100) 1) uniformDiskDensity 1 p * ψ p =
      povznerBoltzmannWeakOp params2D (1 / 100) 100 (fun _ ↦ r0) uniformDiskDensity ψ 1 := by
  intro B₁ ψ r0
  have hd : 1 ≤ (2 : ℕ) := by decide
  have hbc : 0 ≤ (1 / 100 : ℝ) * params2D.cV := by simp [params2D_def]
  have hR : 3 * (1 / 100 : ℝ) * params2D.cV * (1 : ℝ) ^ 2 <
      1 + (1 / 100 : ℝ) * params2D.cV * params2D.s := by simp [params2D_def]; norm_num
  have hSupp1 : ∀ x v, 1 < ‖v‖ → uniformDiskDensity 1 (x, v) = 0 := fun x v hv ↦ by
    rw [uniformDiskDensity_apply]; exact Set.indicator_of_notMem (fun h ↦
      not_le_of_gt hv (by simpa [Metric.mem_closedBall, dist_zero_right] using h.2)) _
  refine integral_povznerBoltzmannOp_mul_eq_weakOp_one hd hbc zero_le_one hR 100 (fun _ ↦ r0)
    uniformDiskDensity ψ hSupp1 ?_ ?_ ?_ <;> intro lS
  · obtain ⟨hm1, hI1, hψm, hψb, _, _⟩ := uniformDiskDensity_witness_aux r0 1 lS
    obtain ⟨hmS, hIS, _, _, _, _⟩ := uniformDiskDensity_witness_aux r0 lS 0
    exact integrable_gain_one_ballS hd hbc zero_le_one hR r0 lS hSupp1 hψm hψb hm1 hmS hI1 hIS
  · exact (uniformDiskDensity_witness_aux r0 1 lS).2.2.2.2.1
  · exact (uniformDiskDensity_witness_aux r0 1 lS).2.2.2.2.2

private lemma two_lt_norm_sub_smul {x v : Vel 2} {s C : ℝ}
    (hs : |s| ≤ C) (hv : ‖v‖ ≤ 2) (hx : 2 + 2 * C < ‖x‖) : 2 < ‖x - s • v‖ := by
  have := norm_sub_norm_le x (s • v); rw [norm_smul, Real.norm_eq_abs] at this
  nlinarith [abs_nonneg s, norm_nonneg v]

private noncomputable def witBump : ContDiffBump (0 : Vel 2) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def witF : ℝ → Fin 2 → Phase 2 → ℝ :=
  fun t _ p ↦ witBump (p.1 - t • p.2) * witBump p.2

private noncomputable def witPreVel : Fin 2 → Vel 2 → Vel 2 → Phase 2 → Phase 2 :=
  fun lam ↦ if lam = 0 then binaryPreVelZero params2D (1 / 100)
    else binaryPreVelOneOn (by decide) params2D (1 / 100) 2

private noncomputable def witJac : Fin 2 → Vel 2 → Vel 2 → Phase 2 → ℝ :=
  fun lam ↦ if lam = 0 then fun _ _ _ ↦ |1 - (1 / 100 : ℝ) * params2D.cAli| ^ 2
    else binaryJacOneOn (by decide) params2D (1 / 100) 2

private noncomputable def witPsi : Phase 2 → ℝ := fun p ↦ witBump p.1 * witBump p.2

private lemma wit_params :
    (1 - (1 / 100 : ℝ) * params2D.cAli ≠ 0) ∧ (0 ≤ (1 / 100 : ℝ) * params2D.cV) ∧
      (3 * (1 / 100 : ℝ) * params2D.cV * (2 : ℝ) ^ 2 <
        1 + (1 / 100 : ℝ) * params2D.cV * params2D.s) :=
  ⟨by simp [params2D_def]; norm_num, by simp [params2D_def], by simp [params2D_def]; norm_num⟩

private lemma witBump_eq_zero_of_lt {v : Vel 2} (hv : 2 < ‖v‖) : witBump v = 0 :=
  witBump.zero_of_le_dist (by simpa [witBump, dist_zero_right] using hv.le)

private lemma witBump_norm_le (v : Vel 2) : ‖witBump v‖ ≤ 1 := by
  rw [Real.norm_of_nonneg witBump.nonneg]; exact witBump.le_one

private lemma wit_out_ball {s C : ℝ} {p : Phase 2} (hs : |s| ≤ C)
    (hp : p ∉ Metric.closedBall (0 : Vel 2) (2 + 2 * C) ×ˢ Metric.closedBall (0 : Vel 2) 2) :
    2 < ‖p.2‖ ∨ 2 < ‖p.1 - s • p.2‖ := by
  simp only [Set.mem_prod, not_and_or, Metric.mem_closedBall, dist_zero_right, not_le] at hp
  rcases hp with hx | hv
  · by_cases hv2 : 2 < ‖p.2‖
    · exact Or.inl hv2
    · exact Or.inr (two_lt_norm_sub_smul hs (not_lt.mp hv2) hx)
  · exact Or.inl hv

private lemma witF_contDiff (t : ℝ) (lam : Fin 2) : ContDiff ℝ 1 (witF t lam) := by
  have hbC1 : ContDiff ℝ 1 witBump := witBump.contDiff
  have h1 : ContDiff ℝ 1 (fun p : Phase 2 ↦ p.1 - t • p.2) :=
    contDiff_fst.sub (contDiff_snd.const_smul t)
  exact (hbC1.comp h1).mul (hbC1.comp contDiff_snd)

private lemma witF_hasCompactSupport (t : ℝ) (lam : Fin 2) : HasCompactSupport (witF t lam) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Vel 2) (2 + 2 * |t|)).prod (isCompact_closedBall (0 : Vel 2) 2))
    fun p hp ↦ by
      by_contra hn
      exact Function.mem_support.mp hp <| (wit_out_ball le_rfl hn).elim
        (fun hv ↦ by simp [witF, witBump_eq_zero_of_lt hv])
        (fun hx ↦ by simp [witF, witBump_eq_zero_of_lt hx])

private lemma witF_integrable (t : ℝ) (lam : Fin 2) : Integrable (witF t lam) :=
  (witF_contDiff t lam).continuous.integrable_of_hasCompactSupport (witF_hasCompactSupport t lam)

private lemma witF_trans_zero (t : ℝ) (lam : Fin 2) (p : Phase 2) :
    transitionOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (witF t) lam p = 0 := by
  fin_cases lam <;> simp [witF]

private lemma witF_fderiv (t : ℝ) (lam : Fin 2) (x v : Vel 2) :
    fderiv ℝ (fun y ↦ witF t lam (y, v)) x v = fderiv ℝ witBump (x - t • v) v * witBump v := by
  have hbC1 : ContDiff ℝ 1 witBump := witBump.contDiff
  have hd : HasFDerivAt (fun y : Vel 2 ↦ witF t lam (y, v))
      (witBump v • fderiv ℝ witBump (x - t • v)) x := by
    have h1 := ((hbC1.differentiable one_ne_zero (x - t • v)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (t • v))).mul_const (witBump v)
    simpa [witF, Function.comp_def] using h1
  rw [hd.fderiv]; simp [smul_eq_mul, mul_comm]

private lemma witF_isSol :
    IsPovznerBoltzmannSolution 0 (fun _ _ ↦ 1 / 2) witPreVel witJac (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      witF := by
  rw [isPovznerBoltzmannSolution_def]
  intro lam t x v
  rw [witF_fderiv, witF_trans_zero, povznerBoltzmannOp_zero_rate, add_zero, add_zero]
  have hbC1 : ContDiff ℝ 1 witBump := witBump.contDiff
  have hlin : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    have h := (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const v)
    simpa [Pi.sub_def] using h
  have hcomp := (hbC1.differentiable one_ne_zero (x - t • v)).hasFDerivAt.comp_hasDerivAt t hlin
  change HasDerivAt (fun s : ℝ ↦ (witBump ∘ fun s ↦ x - s • v) s * witBump v)
    (-(fderiv ℝ witBump (x - t • v) v * witBump v)) t
  exact (hcomp.mul_const (witBump v)).congr_deriv (by simp)

private lemma wit_gainGen (φ : Phase 2 → ℝ) (hφm : Measurable φ) (hφb : ∀ p, ‖φ p‖ ≤ 1)
    (t : ℝ) (lam lS : Fin 2) :
    Integrable (GainInd(2, fun _ ↦ (1 / 2 : ℝ), witPreVel, witJac, witF t, φ, lam, lS)) := by
  obtain ⟨hα, hbc, hR⟩ := wit_params
  have hR0 : (0 : ℝ) ≤ 2 := by norm_num
  have hd : 1 ≤ (2 : ℕ) := by decide
  fin_cases lam
  · refine (integrable_gain_zero_ballS hα (1 / 2) lS hφm hφb
      (witF_contDiff t 0).continuous.measurable (witF_contDiff t lS).continuous.measurable
      (witF_integrable t 0) (witF_integrable t lS)).congr (Eventually.of_forall fun pq ↦ ?_)
    simp only [witPreVel, witJac]; rfl
  · refine (integrable_gain_one_ballS hd hbc hR0 hR (1 / 2) lS
      (fun x v hv ↦ by simp [witF, witBump_eq_zero_of_lt hv]) hφm hφb
      (witF_contDiff t 1).continuous.measurable (witF_contDiff t lS).continuous.measurable
      (witF_integrable t 1) (witF_integrable t lS)).congr (Eventually.of_forall fun pq ↦ ?_)
    simp only [witPreVel, witJac]; rfl

private lemma wit_deriv_bound (t : ℝ) (lam : Fin 2) :
    ∃ (s₀ : Set ℝ) (bound : Phase 2 → ℝ), s₀ ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ s₀, ∀ p, ‖-(fderiv ℝ (fun y ↦ witF s lam (y, p.2)) p.1 p.2) +
        transitionOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (witF s) lam p +
        povznerBoltzmannOp 0 (fun _ ↦ 1 / 2) witPreVel witJac (witF s) lam p‖ ≤ bound p := by
  have hbC1 : ContDiff ℝ 1 witBump := witBump.contDiff
  obtain ⟨C₁, hC₁⟩ := (witBump.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hbC1.continuous_fderiv one_ne_zero)
  let K : Set (Phase 2) :=
    Metric.closedBall (0 : Vel 2) (2 + 2 * (|t| + 1)) ×ˢ Metric.closedBall (0 : Vel 2) 2
  refine ⟨Set.Ioo (t - 1) (t + 1), K.indicator (fun _ ↦ 2 * C₁),
    Ioo_mem_nhds (by linarith) (by linarith),
    (integrableOn_const (hs := ((isCompact_closedBall (0 : Vel 2) _).prod
      (isCompact_closedBall (0 : Vel 2) 2)).measure_lt_top.ne)
      (hC := eNorm_ne_top)).integrable_indicator
      (measurableSet_closedBall.prod measurableSet_closedBall), fun s hs p ↦ ?_⟩
  rw [witF_fderiv, witF_trans_zero, povznerBoltzmannOp_zero_rate, add_zero, add_zero, norm_neg,
    norm_mul]
  by_cases hp : p ∈ K
  · rw [Set.indicator_of_mem hp]
    have hnp2 : ‖p.2‖ ≤ 2 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hp.2
    refine (mul_le_mul ((fderiv ℝ witBump _).le_opNorm p.2) (witBump_norm_le p.2) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [mul_one, mul_comm 2 C₁]
    exact mul_le_mul (hC₁ _) hnp2 (norm_nonneg _) ((norm_nonneg _).trans (hC₁ 0))
  · rw [Set.indicator_of_notMem hp]
    have hsabs : |s| ≤ |t| + 1 := abs_le.mpr ⟨by linarith [hs.1, neg_abs_le t],
      by linarith [hs.2, le_abs_self t]⟩
    rcases wit_out_ball hsabs hp with hv | hx
    · simp [witBump_eq_zero_of_lt hv]
    · rw [fderiv_of_notMem_tsupport ℝ (by
        rw [witBump.tsupport_eq]; simpa [witBump, Metric.mem_closedBall, dist_zero_right] using hx)]
      simp

private lemma wit_init_mass_pos : 0 < labelMass (witF 0) 0 + labelMass (witF 0) 1 := by
  have hpos0 : 0 < labelMass (witF 0) 0 := by
    rw [labelMass_def]
    have hnn : ∀ p : Phase 2, 0 ≤ witF 0 0 p := fun _ ↦ mul_nonneg witBump.nonneg witBump.nonneg
    rw [integral_pos_iff_support_of_nonneg hnn (witF_integrable 0 0)]
    refine lt_of_lt_of_le (((Metric.isOpen_ball (x := (0 : Vel 2)) (ε := 1)).prod
      (Metric.isOpen_ball (x := (0 : Vel 2)) (ε := 1))).measure_pos volume ⟨(0, 0), by simp⟩)
      (measure_mono fun p hp ↦ ?_)
    simp only [Function.mem_support, witF, zero_smul, sub_zero]
    rw [witBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1),
      witBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.2), mul_one]
    exact one_ne_zero
  linarith [labelMass_nonneg (f := witF 0) (lam := 1)
    fun _ ↦ mul_nonneg witBump.nonneg witBump.nonneg]

/-- Joint active-regime 2D non-vacuity witness on `params2D` at `α = 1 / 100` for
`IsPovznerBoltzmannSolution`, `IsPovznerBoltzmannWeakSolution`,
`hasDerivAt_totalMass_eq_zero_of_povznerBoltzmann`, and `totalMass_eq_init_of_povznerBoltzmann`
using a smooth compactly-supported spatially-inhomogeneous time-evolving density. -/
theorem povznerBoltzmann_params2D_witness :
    let b : ContDiffBump (0 : Vel 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let f : ℝ → Fin 2 → Phase 2 → ℝ := fun t _ p ↦ b (p.1 - t • p.2) * b p.2
    let rStar : ℝ → Vel 2 → ℝ := fun _ _ ↦ 1 / 2
    let preVel : Fin 2 → Vel 2 → Vel 2 → Phase 2 → Phase 2 := fun lam ↦
      if lam = 0 then binaryPreVelZero params2D (1 / 100)
      else binaryPreVelOneOn (by decide) params2D (1 / 100) 2
    let J : Fin 2 → Vel 2 → Vel 2 → Phase 2 → ℝ := fun lam ↦
      if lam = 0 then fun _ _ _ ↦ |1 - (1 / 100 : ℝ) * params2D.cAli| ^ 2
      else binaryJacOneOn (by decide) params2D (1 / 100) 2
    let ψ : Phase 2 → ℝ := fun p ↦ b p.1 * b p.2
    IsPovznerBoltzmannSolution 0 rStar preVel J (fun _ _ ↦ 1) (fun _ _ ↦ 1) f ∧
      IsPovznerBoltzmannWeakSolution params2D (1 / 100) 0 rStar (fun _ _ ↦ 1) (fun _ _ ↦ 1) f ψ ∧
      (∀ t, HasDerivAt (fun s ↦ labelMass (f s) 0 + labelMass (f s) 1) 0 t) ∧
      (∀ t, labelMass (f t) 0 + labelMass (f t) 1 = labelMass (f 0) 0 + labelMass (f 0) 1) ∧
      0 < labelMass (f 0) 0 + labelMass (f 0) 1 := by
  change IsPovznerBoltzmannSolution 0 (fun _ _ ↦ 1 / 2) witPreVel witJac (fun _ _ ↦ 1)
      (fun _ _ ↦ 1) witF ∧
    IsPovznerBoltzmannWeakSolution params2D (1 / 100) 0 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1)
      (fun _ _ ↦ 1) witF witPsi ∧
    (∀ t, HasDerivAt (fun s ↦ labelMass (witF s) 0 + labelMass (witF s) 1) 0 t) ∧
    (∀ t, labelMass (witF t) 0 + labelMass (witF t) 1 =
      labelMass (witF 0) 0 + labelMass (witF 0) 1) ∧
    0 < labelMass (witF 0) 0 + labelMass (witF 0) 1
  obtain ⟨hα, hbc, hR⟩ := wit_params
  have hd : 1 ≤ (2 : ℕ) := by decide
  have hR0 : (0 : ℝ) ≤ 2 := by norm_num
  let U : ℝ → Fin 2 → Vel 2 → Vel 2 → Set (Phase 2) :=
    fun _ _ _ _ ↦ Metric.closedBall (0 : Vel 2) 2 ×ˢ Set.univ
  have hU t lam x y : MeasurableSet (U t lam x y) :=
    measurableSet_closedBall.prod MeasurableSet.univ
  have hInj t lam x y : Set.InjOn (binaryVelMap params2D (1 / 100) lam x y) (U t lam x y) := by
    fin_cases lam
    · exact (binaryVelMap_zero_bijective hα x y).injective.injOn
    · exact binaryVelMap_one_injOn_closedBall params2D hbc hR0 hR x y
  have hPre t lam x y vv (hvv : vv ∈ U t lam x y) :
      witPreVel lam x y (binaryVelMap params2D (1 / 100) lam x y vv) = vv := by
    fin_cases lam
    · simpa [witPreVel] using binaryPreVelZero_binaryVelMap hα x y vv
    · simpa [witPreVel] using binaryPreVelOneOn_binaryVelMap hd params2D hbc hR0 hR x y hvv
  have hJ t lam x y vv (hvv : vv ∈ U t lam x y) :
      witJac lam x y (binaryVelMap params2D (1 / 100) lam x y vv) =
        |(fderiv ℝ (binaryVelMap params2D (1 / 100) lam x y) vv).det| := by
    fin_cases lam
    · simpa [witJac] using (abs_det_fderiv_binaryVelMap_zero params2D (1 / 100) x y vv).symm
    · simpa [witJac] using binaryJacOneOn_binaryVelMap hd params2D hbc hR0 hR x y hvv
  have hJnz t lam x y vv (hvv : vv ∈ U t lam x y) :
      |(fderiv ℝ (binaryVelMap params2D (1 / 100) lam x y) vv).det| ≠ 0 := by
    fin_cases lam
    · change |(fderiv ℝ (binaryVelMap params2D (1 / 100) 0 x y) vv).det| ≠ 0
      rw [abs_det_fderiv_binaryVelMap_zero]; exact pow_ne_zero 2 (abs_ne_zero.mpr hα)
    · change |(fderiv ℝ (binaryVelMap params2D (1 / 100) 1 x y) vv).det| ≠ 0
      exact abs_ne_zero.mpr
        (det_fderiv_binaryVelMap_one_pos_of_mem_closedBall hd params2D hbc hR x y hvv).ne'
  have hSuppPre t lam lS x y (_ : y ∈ Metric.closedBall x (1 / 2)) vv (hvv : vv ∉ U t lam x y) :
      witF t lam (x, vv.1) * witF t lS (y, vv.2) = 0 := by
    simp [witF, witBump_eq_zero_of_lt (by simpa [U, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, not_le] using hvv)]
  have hSuppPost t lam lS x y (_ : y ∈ Metric.closedBall x (1 / 2)) ww
      (hww : ww ∉ binaryVelMap params2D (1 / 100) lam x y '' U t lam x y) :
      (witJac lam x y ww)⁻¹ * witF t lam (x, (witPreVel lam x y ww).1) *
          witF t lS (y, (witPreVel lam x y ww).2) = 0 := by
    fin_cases lam
    · change (witJac 0 x y ww)⁻¹ * witF t 0 (x, (witPreVel 0 x y ww).1) *
          witF t lS (y, (witPreVel 0 x y ww).2) = 0
      have hgt : 2 < ‖(binaryPreVelZero params2D (1 / 100) x y ww).1‖ := by
        by_contra hle; exact hww ⟨binaryPreVelZero params2D (1 / 100) x y ww,
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle, trivial⟩,
          binaryVelMap_binaryPreVelZero hα x y ww⟩
      simp only [witPreVel, witF, ↓reduceIte, witBump_eq_zero_of_lt hgt, mul_zero, zero_mul]
    · change (witJac 1 x y ww)⁻¹ * witF t 1 (x, (witPreVel 1 x y ww).1) *
          witF t lS (y, (witPreVel 1 x y ww).2) = 0
      have hgt := norm_binaryPreVelOneOn_fst_gt_of_notMem hd params2D hbc hR0 hR x y hww
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [witPreVel, witF, h10, ↓reduceIte, witBump_eq_zero_of_lt hgt, mul_zero, zero_mul]
  have hψm : Measurable witPsi := (witBump.continuous.measurable.comp measurable_fst).mul
    (witBump.continuous.measurable.comp measurable_snd)
  have hψb p : ‖witPsi p‖ ≤ 1 := by
    rw [witPsi, norm_mul]
    exact (mul_le_mul (witBump_norm_le p.1) (witBump_norm_le p.2) (norm_nonneg _)
      zero_le_one).trans_eq (mul_one _)
  have hLoss1 t lam lS : Integrable (fun pq : Phase 2 × Phase 2 ↦
      BallS(pq.1.1, 1 / 2).indicator (fun q ↦ witF t lam pq.1 * witF t lS q) pq.2) := by
    simpa only [mul_one] using integrable_loss_ballS (ψ := fun _ ↦ 1) (1 / 2) lam lS
      (witF_integrable t lam) (witF_integrable t lS) measurable_const fun _ ↦ by simp
  have hGain1 t lam lS : Integrable (fun pq : Phase 2 × Phase 2 ↦
      BallS(pq.1.1, 1 / 2).indicator
        (fun q ↦ GainKer(witPreVel, witJac, witF t, lam, lS, pq.1, q)) pq.2) := by
    simpa only [mul_one] using wit_gainGen (fun _ ↦ 1) measurable_const (fun _ ↦ by simp) t lam lS
  have hTransInt (t : ℝ) (lam : Fin 2) :
      Integrable (transitionOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (witF t) lam) := by
    rw [show transitionOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (witF t) lam = 0 from
      funext (witF_trans_zero t lam)]
    exact integrable_zero _ _ _
  have hMeas (t : ℝ) (lam : Fin 2) :
      ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (witF s lam) volume :=
    Eventually.of_forall fun s ↦ (witF_contDiff s lam).continuous.aestronglyMeasurable
  refine ⟨witF_isSol, isPovznerBoltzmannWeakSolution_of_isPovznerBoltzmannSolution params2D
    (1 / 100) 0 (fun _ _ ↦ 1 / 2) witPreVel witJac (fun _ _ ↦ 1) (fun _ _ ↦ 1) witF witF_isSol
    witPsi U hU hInj hPre hJ hJnz hSuppPre hSuppPost (fun _ _ ↦ by simp [witF_trans_zero])
    (fun _ _ ↦ by simp) (fun lam t lS ↦ wit_gainGen witPsi hψm hψb t lam lS)
    (fun lam t lS ↦ integrable_loss_ballS (1 / 2) lam lS (witF_integrable t lam)
      (witF_integrable t lS) hψm hψb)
    (fun lam t lS ↦ integrable_ballS_mul_bounded (1 / 2) (witF_integrable t lam)
      (witF_integrable t lS)
      (hψm.comp (measurable_fst.fst.prodMk (measurable_binaryPostVel params2D (1 / 100) lam)))
      fun _ ↦ hψb _),
    fun t ↦ hasDerivAt_totalMass_eq_zero_of_povznerBoltzmann params2D (1 / 100) 0
      (fun _ _ ↦ 1 / 2) witPreVel witJac (fun _ _ ↦ 1) (fun _ _ ↦ 1) witF witF_isSol t (U t)
      (hU t) (hInj t) (hPre t) (hJ t) (hJnz t) (hSuppPre t) (hSuppPost t) (witF_contDiff t)
      (witF_hasCompactSupport t) (hMeas t) (hTransInt t) (hGain1 t) (hLoss1 t) (wit_deriv_bound t),
    fun t ↦ totalMass_eq_init_of_povznerBoltzmann params2D (1 / 100) 0 (fun _ _ ↦ 1 / 2)
      witPreVel witJac (fun _ _ ↦ 1) (fun _ _ ↦ 1) witF witF_isSol U hU hInj hPre hJ hJnz
      hSuppPre hSuppPost witF_contDiff witF_hasCompactSupport hMeas hTransInt hGain1 hLoss1
      wit_deriv_bound t, wit_init_mass_pos⟩
end ActiveRegimeWitnesses
end Papers.arxiv_2307_12044
