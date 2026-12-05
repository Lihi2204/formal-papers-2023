module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wen Chen, Qingqing Wu,
   Zhendong Li, Xusheng Zhu, Jinhong Yuan, "Intelligent Omni Surfaces assisted Integrated Multi
   Target Sensing and Multi User MIMO Communications", arXiv:2307.06605 (v1),
   https://arxiv.org/abs/2307.06605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_06605/README.md.
-/

public import Papers.arxiv_2307_06605.ProtocolWitnesses

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Non-Vacuity Witnesses for IOS-Assisted ISAC Feasibility

Constructive inhabitation of `SignalEnsemble` and unconditional non-degenerate intended-domain
feasibility witnesses for Problems (P0), (P2), (P2.1), (P2.2), (P2.3), (P3), and (P3.1) on
`sampleIsacNetwork` for Zhang et al. (`arXiv:2307.06605v1`), re-exporting
`Papers.arxiv_2307_06605.ProtocolWitnesses` under standard Lean axioms.

## Main declarations

* **Random ensemble inhabitation**: `exists_signalEnsemble_of_isacNetwork`.
* **ES/P0/P2/P3 witnesses**: `zeroTxBeamformer`, `sample_problemP0Feasible`,
  `sample_problemP2Feasible`, `sample_problemP21Feasible`,
  `sample_exists_txBeamformer_of_problemP21Feasible`, `sample_problemP3Feasible`,
  `sample_zero_txBeamformer_not_p0`, `sample_problemP22Feasible`, `sample_problemP23Feasible`,
  `sample_problemP31WmmseFeasible`, `sample_problemP31SdpFeasible`.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib
open scoped ComplexOrder Matrix

/-! ### 1. Concrete `SignalEnsemble` Inhabitation -/

private lemma integrable_coord_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (i : ι) :
    Integrable (fun z : ι → ℂ ↦ z i) (properComplexGaussianMeasure 0 C) :=
  (memLp_apply_properComplexGaussianMeasure 0 C i 1 (by simp)).integrable le_rfl

private lemma integral_coord_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ)
    (i : ι) : ∫ z : ι → ℂ, z i ∂(properComplexGaussianMeasure 0 C) = 0 := by
  let proj : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  change ∫ z : ι → ℂ, proj z ∂(properComplexGaussianMeasure 0 C) = 0
  rw [proj.integral_comp_comm (integrable_pi_iff.mpr fun j ↦ integrable_coord_gaussian C j),
    integral_id_properComplexGaussianMeasure (0 : ι → ℂ) C]; rfl

private lemma cross_cov_of_mp {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {μ : Measure Ω} {C₁ : Matrix ι₁ ι₁ ℂ}
    {C₂ : Matrix ι₂ ι₂ ℂ} {X : Ω → ι₁ → ℂ} {Y : Ω → ι₂ → ℂ} (hmp : MeasurePreserving
      (fun ω ↦ (X ω, Y ω)) μ ((properComplexGaussianMeasure 0 C₁).prod
        (properComplexGaussianMeasure 0 C₂))) (a : ι₁) (b : ι₂) :
    Integrable (fun ω ↦ X ω a * star (Y ω b)) μ ∧ ∫ ω, X ω a * star (Y ω b) ∂μ = 0 := by
  let μp := (properComplexGaussianMeasure 0 C₁).prod (properComplexGaussianMeasure 0 C₂)
  have hprod : Integrable (fun p : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ p.1 a * star (p.2 b)) μp :=
    (integrable_coord_gaussian C₁ a).mul_prod
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_coord_gaussian C₂ b))
  have hmeas : AEStronglyMeasurable (fun p : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ p.1 a * star (p.2 b))
      (Measure.map (fun ω ↦ (X ω, Y ω)) μ) := by rw [hmp.map_eq]; exact hprod.aestronglyMeasurable
  refine ⟨hmp.integrable_comp_of_integrable hprod, ?_⟩
  change ∫ ω, (fun p : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ p.1 a * star (p.2 b)) (X ω, Y ω) ∂μ = 0
  rw [← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq, integral_prod_mul (f := fun
    z : ι₁ → ℂ ↦ z a) (g := fun z : ι₂ → ℂ ↦ star (z b)), integral_coord_gaussian C₁ a, zero_mul]

/-- Every `IsacNetwork` admits a genuine probability space and `SignalEnsemble` realizing
independent `CN(0, I_{D_k})` data streams, orthonormal radar waveforms, and `CN(0, σ_k^2 I)`
user noises. -/
theorem exists_signalEnsemble_of_isacNetwork (net : IsacNetwork) :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (hp : @IsProbabilityMeasure Ω ms.toMeasurableSpace volume),
      Nonempty (@SignalEnsemble net Ω ms hp) := by
  let νD (k : Fin net.numUsers) := properComplexGaussianMeasure (0 : Fin (net.streams k) → ℂ) 1
  let νS (_ : Fin net.numTx) := properComplexGaussianMeasure (0 : Unit → ℂ) 1
  let νN (k : Fin net.numUsers) :=
    properComplexGaussianMeasure (0 : Fin (net.rxUsers k) → ℂ) ((net.userNoiseVar k : ℝ) • 1)
  let _ {ι} [Fintype ι] [DecidableEq ι] (μ : ι → ℂ) (C : Matrix ι ι ℂ) :=
    isProbabilityMeasure_properComplexGaussianMeasure μ C
  let μD := Measure.pi νD; let μS := Measure.pi νS; let μN := Measure.pi νN
  let μΩ := μD.prod (μS.prod μN); let ms : MeasureSpace _ := ⟨μΩ⟩
  let hp : IsProbabilityMeasure (volume : Measure _) := by
    change IsProbabilityMeasure (μD.prod (μS.prod μN)); infer_instance
  have hfst : MeasurePreserving Prod.fst μΩ μD := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd μΩ (μS.prod μN) := measurePreserving_snd
  have hsens := measurePreserving_fst.comp hsnd
  have hSP {t t'} (hne : t ≠ t') :=
    cross_cov_of_mp ((TauCeti.measurePreserving_eval_pair νS hne).comp hsens) () ()
  have hSS (t) : Integrable (fun ω ↦ ω.2.1 t () * star (ω.2.1 t ())) μΩ ∧
      ∫ ω, ω.2.1 t () * star (ω.2.1 t ()) ∂μΩ = 1 := by
    have hmp : MeasurePreserving (fun ω ↦ ω.2.1 t) μΩ (νS t) :=
      (measurePreserving_eval νS t).comp hsens
    have hint : Integrable (fun z : Unit → ℂ ↦ z () * star (z ())) (νS t) := by
      simpa only [Pi.zero_apply, sub_zero] using
        integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Unit → ℂ) 1 () ()
    have hmeas : AEStronglyMeasurable (fun z : Unit → ℂ ↦ z () * star (z ())) (Measure.map
        (fun ω ↦ ω.2.1 t) μΩ) := by rw [hmp.map_eq]; exact hint.aestronglyMeasurable
    refine ⟨hmp.integrable_comp_of_integrable hint, ?_⟩
    change ∫ ω, (fun z : Unit → ℂ ↦ z () * star (z ())) (ω.2.1 t) ∂μΩ = 1
    rw [← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq]
    simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : Unit → ℂ) .one () ()
  have hDC {k k'} (h : k ≠ k') (d d') :=
    cross_cov_of_mp ((TauCeti.measurePreserving_eval_pair νD h).comp hfst) d d'
  have hDS (k d t) := cross_cov_of_mp (((measurePreserving_eval νD k).prod (measurePreserving_eval
    νS t)).comp ((MeasurePreserving.id μD).prod (measurePreserving_fst (μ := μS) (ν := μN)))) d ()
  have hDN (k' d k m) := cross_cov_of_mp (((measurePreserving_eval νD k').prod
    (measurePreserving_eval νN k)).comp ((MeasurePreserving.id μD).prod
      (measurePreserving_snd (μ := μS) (ν := μN)))) d m
  have hSN (t k m) := cross_cov_of_mp (((measurePreserving_eval νS t).prod
    (measurePreserving_eval νN k)).comp hsnd) () m
  refine ⟨_, ms, hp, ⟨{
    dataVec := fun k ω ↦ ω.1 k, sensingSig := fun t ω ↦ ω.2.1 t (),
    commNoise := fun k ω ↦ ω.2.2 k,
    dataVec_law := fun k ↦ ((measurePreserving_eval νD k).comp hfst).hasLaw,
    commNoise_law := fun k ↦
      ((measurePreserving_eval νN k).comp (measurePreserving_snd.comp hsnd)).hasLaw,
    sensingSig_integrable := fun t t' ↦ by
      by_cases h : t = t' <;> [subst h; exact (hSP h).1]; exact (hSS t).1,
    sensingSig_cov := fun t t' ↦ by
      by_cases h : t = t' <;> [subst h; (simp only [h, ↓reduceIte]; exact (hSP h).2)]
      simp only [↓reduceIte]; exact (hSS t).2,
    dataVec_cross_integrable := fun h d d' ↦ (hDC h d d').1,
    dataVec_cross_cov := fun h d d' ↦ (hDC h d d').2,
    dataVec_sensingSig_integrable := fun k d t ↦ (hDS k d t).1,
    dataVec_sensingSig_cov := fun k d t ↦ (hDS k d t).2,
    dataVec_commNoise_integrable := fun k' d k m ↦ (hDN k' d k m).1,
    dataVec_commNoise_cov := fun k' d k m ↦ (hDN k' d k m).2,
    sensingSig_commNoise_integrable := fun t k m ↦ (hSN t k m).1,
    sensingSig_commNoise_cov := fun t k m ↦ (hSN t k m).2 }⟩⟩

/-! ### 2. Non-Degenerate ES, P0, P2, and P3 Feasibility Witnesses -/

private def signMat {m n : ℕ} (s : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else s

private def e0 {n : ℕ} : Fin n → ℂ := fun r ↦ if (r : ℕ) = 0 then 1 else 0

private lemma const_vec_two_eq_e0 {m n : ℕ} (hn : n = 2) (g : Fin m → Fin n → ℂ)
    (hg : g = fun _ ↦ hn ▸ ![(1 : ℂ), 0]) : g = fun _ ↦ e0 := by
  subst hn hg; funext _; ext r; fin_cases r <;> simp [e0]

private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℂ) :
    ∑ x : Fin n, f x = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hn; simp [Fin.sum_univ_two]

private lemma sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℂ) :
    ∑ x : Fin n, f x = f ⟨0, by omega⟩ := by subst hn; simp

private lemma fin_two_val {n : ℕ} (hn : n = 2) (i : Fin n) :
    (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by subst hn; omega

private lemma mat_cast_eq {m n : ℕ} (hm : m = 2) (hn : n = 2) (A : Matrix (Fin m) (Fin n) ℂ)
    (f : ℕ → ℕ → ℂ) (h : ∀ a b : Fin 2, A ⟨a, by omega⟩ ⟨b, by omega⟩ = f a b)
    (a : Fin m) (b : Fin n) : A a b = f a b := by subst hm hn; exact h a b

private lemma vecMulVec_two (u v : Fin 2 → ℂ) : Matrix.vecMulVec u v =
    Matrix.of ![![u 0 * v 0, u 0 * v 1], ![u 1 * v 0, u 1 * v 1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

private lemma steeringVec_zero_two : steeringVec 0 2 = ![1, 1] := by
  ext m; fin_cases m <;> simp [steeringVec_apply]

private lemma steeringVec_half_two : steeringVec (1 / 2) 2 = ![1, -1] := by
  ext m; fin_cases m
  · simp [steeringVec_apply]
  · change steeringVec (1 / 2) 2 1 = -1
    rw [steeringVec_apply, Fin.val_one, Nat.cast_one, mul_one]; push_cast
    rw [show Complex.I * (2 * (Real.pi : ℂ) * (1 / 2)) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]

private lemma upaSteerVec_two_one (phi : ℝ) (v : Fin 2 → ℂ) (hv : steeringVec phi 2 = v) :
    upaSteerVec phi 0 2 1 = v := by
  ext idx; fin_cases idx <;> [change upaSteerVec phi 0 2 1 (finProdFinEquiv (0, 0)) = v 0;
    change upaSteerVec phi 0 2 1 (finProdFinEquiv (1, 0)) = v 1] <;>
    (rw [upaSteerVec_finProdFinEquiv, hv]; simp [steeringVec_apply])

private lemma ricianChannel_zero_nlos {m n : ℕ} {beta c : ℝ} (hbeta : 0 ≤ beta) (hc : 0 ≤ c)
    (hval : beta * (1 / 1 : ℝ) ^ (-(2 : ℝ)) * (1 / (1 + 1)) = c ^ 2)
    (M : Matrix (Fin m) (Fin n) ℂ) : ricianChannel beta 1 1 2 1 M 0 = (c : ℂ) • M := by
  rw [ricianChannel_def, smul_zero, add_zero, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by positivity), hval, Real.sqrt_sq hc]

private lemma rician_std_hUR_entry (k a b : Fin 2) :
    (if (k : ℕ) = 0 then ricianChannel 8 1 1 2 1 (Matrix.vecMulVec (steeringVec 0 2)
      (star (upaSteerVec 0 0 2 1))) 0 else ricianChannel 8 1 1 2 1 (Matrix.vecMulVec
      (steeringVec (1 / 2) 2) (star (upaSteerVec (1 / 2) 0 2 1))) 0) a b =
      (2 : ℂ) * signMat (if (k : ℕ) = 0 then 1 else -1) a b := by
  fin_cases k <;> simp only [↓reduceIte, one_ne_zero] <;>
    rw [ricianChannel_zero_nlos (c := 2) (by norm_num) (by norm_num) (by norm_num)] <;>
    [rw [upaSteerVec_two_one 0 _ steeringVec_zero_two, steeringVec_zero_two];
     rw [upaSteerVec_two_one (1 / 2) _ steeringVec_half_two, steeringVec_half_two]] <;>
    (rw [vecMulVec_two]; fin_cases a <;> fin_cases b <;> simp [signMat])

/-- Zero transmit beamformer on `sampleIsacNetwork`. -/
def zeroTxBeamformer : TxBeamformer sampleIsacNetwork := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
theorem zeroTxBeamformer_def :
    zeroTxBeamformer = { comm := fun _ ↦ 0, sensing := fun _ ↦ 0 } := by rfl

private lemma sampleIosES_feasible : ESFeasible sampleIosES := by
  rw [ESFeasible_iff]; intro n; fin_cases n <;> simp only [sampleIosES_def, Pi.zero_apply] <;>
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      le_rfl, Real.two_pi_pos, le_rfl, Real.two_pi_pos⟩

private lemma iosMatrix_of_es {N : ℕ} (hN : N = 2) (ios : IosAllocation N)
    (h : ios = hN ▸ sampleIosES) (s : AreaSide) : iosMatrix ios s =
    ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  subst hN h; cases s <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sampleIosES_def, thetaR_apply, thetaT_apply]

private lemma sampleIsacNetwork_hRB_entry (a : Fin sampleIsacNetwork.numIos)
    (b : Fin sampleIsacNetwork.numTx) : sampleIsacNetwork.hRB a b = signMat 0 a b := by
  refine mat_cast_eq rfl rfl sampleIsacNetwork.hRB (fun x y ↦ if x = y then 1 else 0)
    (fun x y ↦ ?_) a b
  change ricianChannel (1 / 2) 1 1 2 1 (Matrix.vecMulVec (upaSteerVec 0 0 2 1) (star
    (steeringVec 0 2))) (Matrix.vecMulVec (upaSteerVec (1 / 2) 0 2 1) (star (steeringVec (1 / 2)
    2))) x y = _
  rw [ricianChannel_def, show Real.sqrt ((1 / 2 : ℝ) * (1 / 1) ^ (-(2 : ℝ))) = Real.sqrt (1 / 2)
    by norm_num, show Real.sqrt ((1 : ℝ) / (1 + 1)) = Real.sqrt (1 / 2) by norm_num, smul_add,
    smul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
    upaSteerVec_two_one 0 _ steeringVec_zero_two, upaSteerVec_two_one (1 / 2) _
    steeringVec_half_two, steeringVec_zero_two, steeringVec_half_two, vecMulVec_two, vecMulVec_two]
  fin_cases x <;> fin_cases y <;> simp <;> norm_num

private lemma sample_sqrt_two_sq :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt_two_mul_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp; rw [sq, sample_sqrt_two_sq]

private lemma commChannel_sample (hIos : sampleIsacNetwork.numIos = 2)
    (ios : IosAllocation sampleIsacNetwork.numIos) (hios : ios = hIos ▸ sampleIosES)
    (k : Fin sampleIsacNetwork.numUsers) : commChannel sampleIsacNetwork ios k =
      ((Real.sqrt 2 : ℝ) : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  let net := sampleIsacNetwork; rw [commChannel_def, iosMatrix_of_es hIos ios hios,
    Matrix.mul_smul, Matrix.mul_one]; ext a b; rw [Matrix.mul_apply, sum_fin_two hIos,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, sampleIsacNetwork_hRB_entry,
    sampleIsacNetwork_hRB_entry, signMat, signMat]
  have hUR := mat_cast_eq (rfl : net.rxUsers k = 2) hIos (net.hUR k)
    (fun x y ↦ (2 : ℂ) * if x = y then 1 else if (k : ℕ) = 0 then 1 else -1)
    (fun x y ↦ rician_std_hUR_entry ⟨k, k.isLt⟩ x y)
  rw [hUR, hUR]; rcases fin_two_val rfl a with ha | ha <;>
    rcases fin_two_val rfl b with hb | hb <;> rcases fin_two_val rfl k with hk | hk <;>
    simp [ha, hb, hk, inv_sqrt_two_mul_two]

private lemma sampleTx_comm_entry (k : Fin sampleIsacNetwork.numUsers)
    (a : Fin sampleIsacNetwork.numTx) (s : Fin (sampleIsacNetwork.streams k)) :
    sampleTxBeamformer.comm k a s =
      if (k : ℕ) = 0 then (1 / 2 : ℂ) else if (a : ℕ) = 0 then 1 / 2 else -(1 / 2) := by
  rw [sampleTxBeamformer_def]
  fin_cases k <;> fin_cases a <;> simp only [↓reduceIte, one_ne_zero, steeringVec_zero_two,
    steeringVec_half_two]
  · change (1 / 2 : ℂ) * ((![1, 1] : Fin 2 → ℂ) ⟨0, by decide⟩) = 1 / 2
    rw [show (![1, 1] : Fin 2 → ℂ) ⟨0, by decide⟩ = 1 from rfl]; norm_num
  · change (1 / 2 : ℂ) * ((![1, 1] : Fin 2 → ℂ) ⟨1, by decide⟩) = 1 / 2
    rw [show (![1, 1] : Fin 2 → ℂ) ⟨1, by decide⟩ = 1 from rfl]; norm_num
  · change (1 / 2 : ℂ) * ((![1, -1] : Fin 2 → ℂ) ⟨0, by decide⟩) = 1 / 2
    rw [show (![1, -1] : Fin 2 → ℂ) ⟨0, by decide⟩ = 1 from rfl]; norm_num
  · change (1 / 2 : ℂ) * ((![1, -1] : Fin 2 → ℂ) ⟨1, by decide⟩) = -(1 / 2)
    rw [show (![1, -1] : Fin 2 → ℂ) ⟨1, by decide⟩ = -1 from rfl]; norm_num

private lemma sampleTx_sensing_entry (t a : Fin sampleIsacNetwork.numTx) :
    sampleTxBeamformer.sensing t a = if (a : ℕ) = (t : ℕ) then (1 / 2 : ℂ) else 0 := by
  rw [sampleTxBeamformer_def]
  fin_cases t <;> fin_cases a <;> simp <;> rfl

private lemma sampleTx_commCov (k : Fin sampleIsacNetwork.numUsers) :
    sampleTxBeamformer.toSdr.commCov k =
      (1 / 4 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  rw [TxBeamformer.toSdr_commCov]; ext a b; rw [Matrix.mul_apply, sum_fin_one
    (rfl : sampleIsacNetwork.streams k = 1), Matrix.conjTranspose_apply, sampleTx_comm_entry,
    sampleTx_comm_entry, Matrix.smul_apply, smul_eq_mul, signMat]
  rcases fin_two_val rfl k with hk | hk <;> rcases fin_two_val rfl a with ha | ha <;>
    rcases fin_two_val rfl b with hb | hb <;> simp [hk, ha, hb] <;> norm_num

private lemma sampleTx_sensingCov (t : Fin sampleIsacNetwork.numTx) :
    sampleTxBeamformer.toSdr.sensingCov t = Matrix.of fun (a b : Fin sampleIsacNetwork.numTx) ↦
      if (a : ℕ) = (t : ℕ) ∧ (b : ℕ) = (t : ℕ) then (1 / 4 : ℂ) else 0 := by
  rw [TxBeamformer.toSdr_sensingCov]; ext a b
  rw [Matrix.vecMulVec_apply, Pi.star_apply, sampleTx_sensing_entry, sampleTx_sensing_entry]
  by_cases ha : (a : ℕ) = (t : ℕ) <;> by_cases hb : (b : ℕ) = (t : ℕ) <;> simp [ha, hb]
  norm_num

private lemma sampleTxBeamformer_totalCov_eq : sampleTxBeamformer.toSdr.totalCov =
    (3 / 4 : ℂ) • (1 : Matrix (Fin sampleIsacNetwork.numTx) (Fin sampleIsacNetwork.numTx) ℂ) := by
  rw [SdrTxBeamformer.totalCov_def]; ext a b; rw [Matrix.add_apply, Matrix.sum_apply,
    Matrix.sum_apply, sum_fin_two (rfl : sampleIsacNetwork.numUsers = 2),
    sum_fin_two (rfl : sampleIsacNetwork.numTx = 2), sampleTx_commCov, sampleTx_commCov,
    sampleTx_sensingCov, sampleTx_sensingCov]
  rcases fin_two_val (rfl : sampleIsacNetwork.numTx = 2) a with ha | ha <;>
    rcases fin_two_val (rfl : sampleIsacNetwork.numTx = 2) b with hb | hb <;>
    simp [ha, hb, signMat, Matrix.one_apply, Fin.ext_iff] <;> norm_num

private lemma signMat_mul_signMat {m k n : ℕ} (hm : m = 2) (hk : k = 2) (hn : n = 2)
    (s t : ℂ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) : (signMat (m := m) (n := k) s) *
    (signMat (m := k) (n := n) t) = if s = t then (2 : ℂ) • signMat s else 0 := by
  subst hm hk hn; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [signMat] <;> norm_num

private lemma signMat_conjTranspose {m n : ℕ} {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (signMat (m := m) (n := n) s)ᴴ = signMat s := by
  ext a b; rcases hs with rfl | rfl <;> simp [signMat, eq_comm]; split_ifs <;> simp

private lemma signMat_triple {m n : ℕ} (hm : m = 2) (hn : n = 2) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    signMat (m := m) (n := n) s * signMat (m := n) (n := n) s * signMat (m := n) (n := m) s =
      (4 : ℂ) • signMat s := by
  rw [signMat_mul_signMat hm hn hn s s hs hs, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    Matrix.smul_mul, signMat_mul_signMat hm hn hm s s hs hs,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_smul]; norm_num

private lemma signMat_quad_diag {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : ℝ) (b : ℂ) (s : ℂ)
    (hs : s = 1 ∨ s = -1) : (((a : ℂ) • signMat (m := m) (n := n) s) * (b • (1 : Matrix (Fin n)
      (Fin n) ℂ)) * ((a : ℂ) • signMat (m := m) (n := n) s)ᴴ) =
      ((2 : ℂ) * (a : ℂ) * (a : ℂ) * b) • signMat s := by
  subst hm hn; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
    signMat_conjTranspose hs, signMat_mul_signMat rfl rfl rfl s s hs hs,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_smul, smul_smul, smul_smul]; congr 1; ring

private lemma sample_covs_eq (hIos : sampleIsacNetwork.numIos = 2)
    (ios : IosAllocation sampleIsacNetwork.numIos) (hios : ios = hIos ▸ sampleIosES)
    (k : Fin sampleIsacNetwork.numUsers) :
    interferenceNoiseCov sampleIsacNetwork ios sampleTxBeamformer.toSdr k =
        1 + (1 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) ∧
      totalRxCov sampleIsacNetwork ios sampleTxBeamformer.toSdr k =
        1 + (3 : ℂ) • signMat (if (k : ℕ) = 0 then 1 else -1) := by
  let net := sampleIsacNetwork; let W := sampleTxBeamformer.toSdr
  let s : ℂ := if (k : ℕ) = 0 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : (k : ℕ) = 0 <;> simp [s, h]
  have hH := commChannel_sample hIos ios hios k
  have htot : commChannel net ios k * W.totalCov * (commChannel net ios k)ᴴ =
      (3 : ℂ) • signMat s := by
    rw [hH, sampleTxBeamformer_totalCov_eq, signMat_quad_diag (rfl : net.rxUsers k = 2) (rfl :
      net.numTx = 2) (Real.sqrt 2) (3 / 4) s hs, mul_assoc (2 : ℂ), sample_sqrt_two_sq]; norm_num
  have hcomm : commChannel net ios k * W.totalCov * (commChannel net ios k)ᴴ -
      commChannel net ios k * W.commCov k * (commChannel net ios k)ᴴ = signMat s := by
    rw [htot, hH, sampleTx_commCov k, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
      signMat_conjTranspose hs, Matrix.smul_mul, show (if (k : ℕ) = 0 then (1 : ℂ) else -1) = s
      from rfl, signMat_triple (rfl : net.rxUsers k = 2) (rfl : net.numTx = 2) hs, smul_smul,
      smul_smul, smul_smul, mul_assoc (1 / 4 : ℂ) ((Real.sqrt 2 : ℝ) : ℂ), sample_sqrt_two_sq,
      show (1 / 4 : ℂ) * 2 * 4 = 2 by norm_num, ← sub_smul]; norm_num
  have hnv : net.userNoiseVar k = 1 := rfl
  refine ⟨?_, by rw [totalRxCov_eq_add_totalCov, htot, hnv, one_smul]⟩
  rw [eq_sub_of_add_eq (totalRxCov_def net ios W k).symm, totalRxCov_eq_add_totalCov, hnv,
    one_smul, add_sub_assoc, hcomm, one_smul]

private lemma det_one_add_signMat {n : ℕ} (hn : n = 2) (c s : ℂ) (hs : s = 1 ∨ s = -1) :
    (1 + c • signMat (m := n) (n := n) s).det = (1 + c) ^ 2 - c ^ 2 := by
  subst hn; rw [Matrix.det_fin_two]; rcases hs with rfl | rfl <;> simp [signMat] <;> ring

private lemma sample_rate_ge_threshold (k : Fin sampleIsacNetwork.numUsers) :
    sampleIsacNetwork.rateThreshold ≤
      achievableRate sampleIsacNetwork sampleIosES sampleTxBeamformer k := by
  let net := sampleIsacNetwork; let ios : IosAllocation net.numIos := sampleIosES
  change net.rateThreshold ≤ achievableRate net ios sampleTxBeamformer k
  have hlog : Real.log 2 / 2 ≤ Real.log 7 - Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num), div_le_iff₀ (by norm_num), mul_comm, show
      (2 : ℝ) * Real.log (7 / 3) = Real.log ((7 / 3 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨hJ, hS⟩ := sample_covs_eq rfl ios rfl k
  have hs : (if (k : ℕ) = 0 then (1 : ℂ) else -1) = 1 ∨
      (if (k : ℕ) = 0 then (1 : ℂ) else -1) = -1 := by by_cases h : (k : ℕ) = 0 <;> simp [h]
  rw [achievableRate_eq_logDet_sub, hS, hJ, det_one_add_signMat (rfl : net.rxUsers k = 2) 3 _ hs,
    det_one_add_signMat (rfl : net.rxUsers k = 2) 1 _ hs]
  change Real.log 2 / 2 ≤ Real.log (Complex.re ((1 + 3) ^ 2 - 3 ^ 2)) -
    Real.log (Complex.re ((1 + 1) ^ 2 - 1 ^ 2)); norm_num; exact hlog

/-- Joint feasibility of `(sampleIsacNetwork, sampleIosES, sampleTxBeamformer)` for (P0). -/
theorem sample_problemP0Feasible : ProblemP0Feasible sampleIsacNetwork sampleIosES
    sampleTxBeamformer := by
  refine (ProblemP0Feasible_iff sampleIsacNetwork (sampleIosES : IosAllocation
    sampleIsacNetwork.numIos) sampleTxBeamformer).mpr ⟨sampleIosES_feasible, ?_,
    sample_rate_ge_threshold⟩
  rw [txPowerMat_def, sampleTxBeamformer_totalCov_eq, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]; change Complex.re ((3 / 4 : ℂ) * (2 : ℕ)) ≤ 4; norm_num

/-- Feasibility of `(sampleIsacNetwork, sampleIosES, sampleTxBeamformer)` for Problem (P2). -/
theorem sample_problemP2Feasible :
    ProblemP2Feasible sampleIsacNetwork sampleIosES sampleTxBeamformer :=
  (ProblemP2Feasible_iff _ _ _).mpr ((ProblemP0Feasible_iff sampleIsacNetwork (sampleIosES :
    IosAllocation sampleIsacNetwork.numIos) sampleTxBeamformer).mp sample_problemP0Feasible).2

/-- Feasibility of `(sampleIsacNetwork, sampleIosES, sampleTxBeamformer.toSdr)` for (P2.1). -/
theorem sample_problemP21Feasible :
    ProblemP21Feasible sampleIsacNetwork sampleIosES sampleTxBeamformer.toSdr :=
  (ProblemP2Feasible_iff_toSdr sampleIsacNetwork (sampleIosES : IosAllocation
    sampleIsacNetwork.numIos) sampleTxBeamformer).mp sample_problemP2Feasible

/-- Non-degenerate rank-one recovery witness instantiating
`exists_txBeamformer_of_problemP21Feasible` on
`(sampleIsacNetwork, sampleIosES, sampleTxBeamformer.toSdr)`. -/
theorem sample_exists_txBeamformer_of_problemP21Feasible :
    let g : Fin sampleIsacNetwork.numTargets → (Fin sampleIsacNetwork.numRx → ℂ) :=
      fun _ ↦ ![(1 : ℂ), 0]
    ∃ W0 : TxBeamformer sampleIsacNetwork,
      ProblemP2Feasible sampleIsacNetwork sampleIosES W0 ∧
      W0.toSdr = sampleTxBeamformer.toSdr ∧
      minTargetSINR sampleIsacNetwork sampleIosES W0 g =
        minTargetSINRSdr sampleIsacNetwork sampleIosES sampleTxBeamformer.toSdr g :=
  exists_txBeamformer_of_problemP21Feasible sampleIsacNetwork sampleIosES
    sampleTxBeamformer.toSdr (fun _ ↦ ![(1 : ℂ), 0]) sample_problemP21Feasible

/-- Feasibility of `(sampleIsacNetwork, sampleTxBeamformer, sampleIosES)` for Problem (P3). -/
theorem sample_problemP3Feasible :
    ProblemP3Feasible sampleIsacNetwork sampleTxBeamformer sampleIosES :=
  let h := (ProblemP0Feasible_iff sampleIsacNetwork (sampleIosES : IosAllocation
    sampleIsacNetwork.numIos) sampleTxBeamformer).mp sample_problemP0Feasible
  (ProblemP3Feasible_iff _ _ _).mpr ⟨h.1, h.2.2⟩

/-- Negative check: `zeroTxBeamformer` fails the positive rate threshold of Problem (P0). -/
theorem sample_zero_txBeamformer_not_p0 :
    ¬ ProblemP0Feasible sampleIsacNetwork sampleIosES zeroTxBeamformer := by
  intro h; let net := sampleIsacNetwork; let ios : IosAllocation net.numIos := sampleIosES
  change ProblemP0Feasible net ios zeroTxBeamformer at h
  have hr := ((ProblemP0Feasible_iff net ios zeroTxBeamformer).mp h).2.2 ⟨0, net.numUsers_pos⟩
  have hrate0 : achievableRate net ios zeroTxBeamformer ⟨0, net.numUsers_pos⟩ = 0 := by
    rw [achievableRate_def, zeroTxBeamformer_def]; simp [InformationTheory.mimoInstCapacityNats_def]
  rw [hrate0] at hr; change Real.log 2 / 2 ≤ 0 at hr
  linarith [div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num : (0 : ℝ) < 2)]

/-! ### 3. Sub-Problem 2 & 3 Feasibility Witnesses (P2.2, P2.3, P3.1) -/

private lemma targetResp0_fin2 (x y : Fin 2) : targetRespMatrix 0 0 0 2 2 1 x y = 1 := by
  rw [targetRespMatrix_apply, steeringVec_zero_two, upaSteerVec_two_one 0 _ steeringVec_zero_two]
  fin_cases x <;> fin_cases y <;> simp

private lemma targetResp1_fin2 (x y : Fin 2) :
    targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1 x y = signMat (-1) x y := by
  rw [targetRespMatrix_apply, steeringVec_half_two,
    upaSteerVec_two_one (1 / 2) _ steeringVec_half_two]
  fin_cases x <;> fin_cases y <;> simp [signMat]

private lemma quad_signMat {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : ℝ) (b : ℂ) {s : ℂ}
    (hs : s = 1 ∨ s = -1) :
    Complex.re (star (e0 (n := m)) ⬝ᵥ ((((a : ℂ) • signMat (m := m) (n := n) s) * (b • (1 :
      Matrix (Fin n) (Fin n) ℂ)) * ((a : ℂ) • signMat (m := m) (n := n) s)ᴴ) *ᵥ e0)) =
      Complex.re ((2 : ℂ) * (a : ℂ) * (a : ℂ) * b) := by
  subst hm hn; rw [signMat_quad_diag rfl rfl a b s hs, Matrix.smul_mulVec, dotProduct_smul,
    show star (e0 (n := 2)) ⬝ᵥ (signMat (m := 2) (n := 2) s *ᵥ (e0 (n := 2))) = 1 by
      rcases hs with rfl | rfl <;> simp [e0, signMat, dotProduct, Matrix.mulVec],
    smul_eq_mul, mul_one]

private lemma sameSectorTargets_empty_of_one {net : IsacNetwork} (hR : net.targetsRefl = 1)
    (hT : net.targetsTrans = 1) (i : Fin net.numTargets) : net.sameSectorTargets i = ∅ := by
  ext o; simp only [IsacNetwork.mem_sameSectorTargets, IsacNetwork.targetSide_def,
    Finset.notMem_empty, iff_false, not_and]; intro _ hside
  have ho : (o : ℕ) < net.targetsRefl + net.targetsTrans := o.isLt
  have hi : (i : ℕ) < net.targetsRefl + net.targetsTrans := i.isLt
  rw [hR] at hside; by_cases h1 : (o : ℕ) < 1 <;> by_cases h2 : (i : ℕ) < 1 <;>
    simp_all [Fin.ext_iff]; omega

private lemma sample_sinr_e0 (hIos : sampleIsacNetwork.numIos = 2)
    (ios : IosAllocation sampleIsacNetwork.numIos) (hios : ios = hIos ▸ sampleIosES)
    (i : Fin sampleIsacNetwork.numTargets) :
    targetSINRSdr sampleIsacNetwork ios sampleTxBeamformer.toSdr (fun _ ↦ e0) i = 3 / 4 := by
  let net := sampleIsacNetwork
  let s : ℂ := if (i : ℕ) = 0 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : (i : ℕ) = 0 <;> simp [s, h]
  have hR : ∀ (a' : Fin net.numRx) (b' : Fin net.numIos),
      net.targetResp i a' b' = signMat s a' b' :=
    mat_cast_eq rfl hIos (net.targetResp i) (fun x y ↦ if x = y then 1 else s) (fun x y ↦ by
      rcases fin_two_val (rfl : net.numTargets = 2) i with hi | hi
      · change (if (i : ℕ) = 0 then targetRespMatrix 0 0 0 2 2 1 else _) x y = _
        simp only [s, hi, ↓reduceIte]; rw [targetResp0_fin2 x y]; simp
      · change (if (i : ℕ) = 0 then _ else targetRespMatrix (1 / 2) (1 / 2) 0 2 2 1) x y = _
        simp only [s, hi, one_ne_zero, ↓reduceIte]; rw [targetResp1_fin2 x y]; simp [signMat])
  have hS : sensingChannel net ios i = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • signMat s := by
    rw [sensingChannel_def, iosMatrix_of_es hIos ios hios, Matrix.mul_smul, Matrix.mul_one]
    ext a b; rw [Matrix.mul_apply, sum_fin_two hIos, Matrix.smul_apply, smul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, hR, hR, sampleIsacNetwork_hRB_entry,
      sampleIsacNetwork_hRB_entry]
    rcases fin_two_val (rfl : net.numRx = 2) a with ha | ha <;>
      rcases fin_two_val (rfl : net.numTx = 2) b with hb | hb <;> simp [s, signMat, ha, hb]
  have hquad : Complex.re (star (e0 (n := net.numRx)) ⬝ᵥ ((sensingChannel net ios i *
      sampleTxBeamformer.toSdr.totalCov * (sensingChannel net ios i)ᴴ) *ᵥ e0)) = 3 / 4 := by
    rw [hS, sampleTxBeamformer_totalCov_eq, quad_signMat (rfl : net.numRx = 2)
      (rfl : net.numTx = 2) _ _ hs, mul_assoc (2 : ℂ), ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [targetSINRSdr_eq_sum, sameSectorTargets_empty_of_one rfl rfl i, Finset.sum_empty, zero_add,
    hquad]
  change (1 : ℝ) ^ 2 * (3 / 4) / ((1 : ℝ) * ∑ r : Fin 2, ‖(e0 : Fin 2 → ℂ) r‖ ^ 2) = 3 / 4
  simp [e0, Fin.sum_univ_two]

private lemma sample_sinr_all (i : Fin sampleIsacNetwork.numTargets) :
    targetSINRSdr sampleIsacNetwork sampleIosES sampleTxBeamformer.toSdr
      (fun _ ↦ ![(1 : ℂ), 0]) i = 3 / 4 := by
  let net := sampleIsacNetwork
  let ios : IosAllocation net.numIos := sampleIosES
  let g : Fin net.numTargets → (Fin net.numRx → ℂ) := fun _ ↦ ![(1 : ℂ), 0]
  have hg : g = fun _ ↦ e0 := const_vec_two_eq_e0 (rfl : net.numRx = 2) g rfl
  change targetSINRSdr net ios sampleTxBeamformer.toSdr g i = 3 / 4
  clear_value g; rw [hg]; exact sample_sinr_e0 rfl ios rfl i

private lemma sample_minTargetSINRSdr_eq :
    minTargetSINRSdr sampleIsacNetwork sampleIosES sampleTxBeamformer.toSdr
      (fun _ ↦ ![(1 : ℂ), 0]) = 3 / 4 := by
  let net := sampleIsacNetwork; let ios : IosAllocation net.numIos := sampleIosES
  change minTargetSINRSdr net ios sampleTxBeamformer.toSdr (fun _ ↦ ![(1 : ℂ), 0]) = 3 / 4
  refine le_antisymm
    ((minTargetSINRSdr_le net ios _ _ ⟨0, net.numTargets_pos⟩).trans_eq (sample_sinr_all _))
    ((le_minTargetSINRSdr_iff net ios _ _).mpr fun i ↦ (sample_sinr_all i).ge)

private lemma sample_g_ne_zero (_i : Fin sampleIsacNetwork.numTargets) :
    (![(1 : ℂ), 0] : Fin sampleIsacNetwork.numRx → ℂ) ≠ 0 := fun h ↦
  (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h ⟨0, sampleIsacNetwork.numRx_pos⟩)

/-- Feasibility witness for the Dinkelbach SDR Problem (P2.2) on `sampleIsacNetwork`. -/
theorem sample_problemP22Feasible :
    ProblemP22Feasible sampleIsacNetwork sampleIosES sampleTxBeamformer.toSdr
      (fun _ ↦ ![(1 : ℂ), 0]) (3 / 4) (3 / 4) := by
  let net := sampleIsacNetwork; let ios : IosAllocation net.numIos := sampleIosES
  change ProblemP22Feasible net ios sampleTxBeamformer.toSdr
    (fun _ ↦ ![(1 : ℂ), 0]) (3 / 4) (3 / 4)
  rw [ProblemP22Feasible_iff net ios sampleTxBeamformer.toSdr sample_g_ne_zero]
  refine ⟨sample_problemP21Feasible, ?_⟩
  rw [p22MinMargin_self_eq net ios sampleTxBeamformer.toSdr sample_g_ne_zero
    sample_minTargetSINRSdr_eq.symm]

/-- Feasibility witness for the rank-penalty Problem (P2.3) on `sampleIsacNetwork` with
slack `e = 0`. -/
theorem sample_problemP23Feasible :
    ProblemP23Feasible sampleIsacNetwork sampleIosES sampleTxBeamformer.toSdr
      sampleTxBeamformer.toSdr (fun _ ↦ ![(1 : ℂ), 0]) (3 / 4) (3 / 4) 0 0 := by
  let net := sampleIsacNetwork; let ios : IosAllocation net.numIos := sampleIosES
  change ProblemP23Feasible net ios sampleTxBeamformer.toSdr sampleTxBeamformer.toSdr
    (fun _ ↦ ![(1 : ℂ), 0]) (3 / 4) (3 / 4) 0 0
  rw [← sample_minTargetSINRSdr_eq]
  exact problemP23Feasible_self_of_p21 net ios sampleTxBeamformer.toSdr sample_g_ne_zero
    sample_problemP21Feasible

/-- Feasibility witness for the WMMSE Problem (P3.1) on `(sampleIsacNetwork, sampleIosES)` at
the optimal MMSE weights and equalizers. -/
theorem sample_problemP31WmmseFeasible :
    ProblemP31WmmseFeasible sampleIsacNetwork sampleTxBeamformer
      (fun k ↦ (mseMatrix sampleIsacNetwork sampleIosES sampleTxBeamformer k
        (optMmseEqualizer sampleIsacNetwork sampleIosES sampleTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleIsacNetwork sampleIosES sampleTxBeamformer k)
      sampleIosES := by
  let net := sampleIsacNetwork; let ios : IosAllocation net.numIos := sampleIosES
  have hP3 := (ProblemP3Feasible_iff net sampleTxBeamformer ios).mp sample_problemP3Feasible
  change ProblemP31WmmseFeasible net sampleTxBeamformer _ _ ios
  rw [ProblemP31WmmseFeasible_def]
  refine ⟨hP3.1, fun k ↦ ?_⟩
  rw [← wmmseRateObj_eq_trace_homogLift_one]
  exact (prop3_rate_ge_iff_wmmse_at_opt net ios sampleTxBeamformer k).mp (hP3.2 k)

/-- Feasibility witness for the relaxed SDP Problem (P3.1) on `sampleIsacNetwork` via rank-1
lifting of `sampleIosES`. -/
theorem sample_problemP31SdpFeasible :
    ProblemP31SdpFeasible sampleIsacNetwork sampleTxBeamformer
      (fun k ↦ (mseMatrix sampleIsacNetwork sampleIosES sampleTxBeamformer k
        (optMmseEqualizer sampleIsacNetwork sampleIosES sampleTxBeamformer k))⁻¹)
      (fun k ↦ optMmseEqualizer sampleIsacNetwork sampleIosES sampleTxBeamformer k)
      (fun s ↦ homogLift (iosTheta sampleIosES s) 1) :=
  problemP31WmmseFeasible_to_sdp sampleIsacNetwork sampleTxBeamformer
    sample_problemP31WmmseFeasible

end

end Papers.arxiv_2307_06605
