module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.OuterConvergence
public import Papers.arxiv_2310_13251.SwitchingVariant
public import Papers.arxiv_2310_13251.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Non-Degenerate Composite Multi-Epoch Witnesses (`Algorithm 2` and `Algorithm 4`)

Non-degenerate, genuinely stochastic (`b = 10 < n = 11`), multi-epoch (`s = 2`, `m = 3`)
nonsmooth composite (`φ(w) = |w| ≠ 0`) trajectory witnesses on `Measure.pi` instantiating
`Algorithm 2` (`theorem2_alg2_of_grad_le_gradMapping`) and `Algorithm 4` (`theorem3_alg4`,
`theorem3_alg4_sharp`, `theorem4_repaired_of_grad_le_gradMapping`).
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace
namespace Papers.arxiv_2310_13251

/-! ### `11`-component composite objective (`φ w = |w| ≠ 0`) and proximal helpers -/

section CompositeSetup

/-- Component curvature weights on `Fin 11`: `a₀ = 6 / 5`, `aᵢ = 3 / 2` for `i ≠ 0`. -/
def compElevenCoeff (i : Fin 11) : ℝ := if i = 0 then 6 / 5 else 3 / 2
/-- Average curvature weight `(6 / 5 + 10 * (3 / 2)) / 11 = 81 / 55`. -/
def compElevenAvg : ℝ := 81 / 55
/-- Batch average curvature after deleting `i`: `3 / 2` if `i = 0`, else `147 / 100`. -/
def compElevenBatchAvg (i : Fin 11) : ℝ :=
  (10 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, compElevenCoeff j
/-- Heterogeneous `11`-component quadratic objective `fᵢ(w) = (aᵢ / 2) * w²` on `ℝ`. -/
def compElevenObj (i : Fin 11) (w : ℝ) : ℝ := (compElevenCoeff i / 2) * w ^ 2
/-- Component gradients `gᵢ(w) = aᵢ * w` of `compElevenObj`. -/
def compElevenGrad (i : Fin 11) (w : ℝ) : ℝ := compElevenCoeff i * w
/-- Nonsmooth regularizer `φ(w) = |w|` on `ℝ`. -/
def compElevenPhi (w : ℝ) : EReal := ((|w| : ℝ) : EReal)
/-- Constant proximal step size `η₂ = 2 / 5`. -/
def compEta2 : ℝ≥0 := ⟨2 / 5, by norm_num⟩
/-- Total composite objective `f + φ` for the `11`-component witness. -/
abbrev compTotalObj (w : ℝ) : ℝ :=
  TauCeti.compositeObj (TauCeti.finiteSumObj compElevenObj) compElevenPhi w
/-- Proximal gradient mapping `G_η(w)` for the `11`-component composite witness. -/
abbrev compGradMap (η : ℝ≥0) (w : ℝ) : ℝ :=
  TauCeti.gradMapping (TauCeti.finiteSumGrad compElevenGrad) compElevenPhi η w

theorem compElevenGrad_finiteSumGrad (w : ℝ) :
    TauCeti.finiteSumGrad compElevenGrad w = compElevenAvg * w := by
  simp only [TauCeti.finiteSumGrad_def, compElevenGrad, compElevenAvg, compElevenCoeff,
    smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]; norm_num; ring

theorem compElevenObj_finiteSumObj (w : ℝ) :
    TauCeti.finiteSumObj compElevenObj w = (compElevenAvg / 2) * w ^ 2 := by
  simp only [TauCeti.finiteSumObj_def, compElevenObj, compElevenAvg, compElevenCoeff,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]; norm_num; ring

private lemma compElevenBatchAvg_props (i : Fin 11) :
    (compElevenBatchAvg 0 = 3 / 2 ∧ compElevenBatchAvg 1 = 147 / 100) ∧
    ((147 / 100 : ℝ) ≤ compElevenBatchAvg i ∧ compElevenBatchAvg i ≤ 3 / 2) ∧
      compElevenBatchAvg i = compElevenBatchAvg (if i = 0 then 0 else 1) := by
  fin_cases i <;> simp only [compElevenBatchAvg, compElevenCoeff, Finset.sum_erase_eq_sub,
    Finset.mem_univ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero] <;> norm_num

/-- `compElevenObj` has `(3 / 2)`-average Lipschitz gradients (`Assumption 1`). -/
theorem hasAvgSmoothGrad_compEleven : HasAvgSmoothGrad (3 / 2) compElevenObj compElevenGrad := by
  refine hasAvgSmoothGrad_iff.2 ⟨by norm_num, fun i w ↦ ?_, fun x y ↦ ?_⟩
  · rw [show compElevenGrad i w = 2 * (compElevenCoeff i / 2) * w by
      simp only [compElevenGrad]; ring]
    exact hasFDerivAt_const_mul_sq_witness (compElevenCoeff i / 2) w
  · have hsum : ∑ i : Fin 11, ‖compElevenGrad i x - compElevenGrad i y‖ ^ 2 =
        (∑ i : Fin 11, (compElevenCoeff i) ^ 2) * ‖x - y‖ ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [compElevenGrad, Real.norm_eq_abs, sq_abs]; ring
    have hcoeff : (11 : ℝ)⁻¹ * ∑ i : Fin 11, (compElevenCoeff i) ^ 2 ≤ (3 / 2) ^ 2 := by
      simp only [compElevenCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
      norm_num
    rw [hsum, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- `compElevenPhi ≠ 0` (genuinely nonsmooth composite regularizer). -/
theorem compElevenPhi_ne_zero : compElevenPhi ≠ 0 :=
  fun h ↦ absurd (congrFun h 1) (by simp [compElevenPhi])

/-- `compElevenObj 0 ≠ compElevenObj 1` (genuine multi-component heterogeneity). -/
theorem compElevenObj_zero_ne_one : compElevenObj 0 ≠ compElevenObj 1 :=
  fun h ↦ absurd (congrFun h 1) (by simp [compElevenObj, compElevenCoeff]; norm_num)

/-- `wStar = 0` minimizes `compositeObj (finiteSumObj compElevenObj) compElevenPhi`. -/
theorem compEleven_isMinOn_zero :
    compElevenPhi 0 ≠ ⊤ ∧ IsMinOn compTotalObj {x | compElevenPhi x ≠ ⊤} 0 := by
  refine ⟨by simp [compElevenPhi], fun x _ ↦ ?_⟩
  simp only [compTotalObj, TauCeti.compositeObj_def, compElevenObj_finiteSumObj, compElevenPhi,
    compElevenAvg, EReal.toReal_coe]; norm_num; positivity

private lemma compElevenPhi_proper : TauCeti.IsProper compElevenPhi := TauCeti.isProper_coe _
private lemma compElevenPhi_lsc : LowerSemicontinuous compElevenPhi :=
  (EReal.continuous_coe_iff.2 continuous_abs).lowerSemicontinuous

private lemma proximalMap_abs_of_gt {η : ℝ≥0} (hη : 0 < η) {x : ℝ} (hx : (η : ℝ) < x) :
    TauCeti.proximalMap compElevenPhi η x = x - η := by
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent compElevenPhi_proper
    convex_epigraph_abs_witness compElevenPhi_lsc hη,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro y
  have hpen : ∀ z : ℝ, compElevenPhi z + (edist x z ^ 2 / (2 * η) : ℝ≥0∞) =
      ((|z| + (z - x) ^ 2 / (2 * (η : ℝ)) : ℝ) : EReal) := fun z ↦ by
    dsimp only [compElevenPhi]; rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη, dist_eq_norm,
      norm_sub_rev, Real.norm_eq_abs, sq_abs, ← EReal.coe_add]
  rw [hpen, hpen, EReal.coe_le_coe_iff, abs_of_pos (sub_pos.2 hx)]
  have hid : (|y| + (y - x) ^ 2 / (2 * (η : ℝ))) - (x - η + (x - η - x) ^ 2 / (2 * (η : ℝ))) =
      (|y| - y) + (y - (x - η)) ^ 2 / (2 * (η : ℝ)) := by
    field_simp [(NNReal.coe_pos.2 hη).ne']; ring
  linarith [sub_nonneg.2 (le_abs_self y),
    show 0 ≤ (y - (x - η)) ^ 2 / (2 * (η : ℝ)) by positivity]

private lemma compEleven_gradMapping_of_ge_one {x : ℝ} (hx : 1 ≤ x) :
    compGradMap compEta2 x = compElevenAvg * x + 1 := by
  have hη : (0 : ℝ≥0) < compEta2 := by change (0 : ℝ) < 2 / 5; norm_num
  have hcoe : (compEta2 : ℝ) = 2 / 5 := rfl
  rw [compGradMap, TauCeti.gradMapping_of_pos _ _ hη, TauCeti.proxGradStep_def,
    compElevenGrad_finiteSumGrad, proximalMap_abs_of_gt hη
      (by rw [hcoe, smul_eq_mul, compElevenAvg]; linarith), hcoe, smul_eq_mul, smul_eq_mul]; ring

private lemma compEleven_grad_sq_lt_gradMapping_sq {x : ℝ} (hx : 1 ≤ x) :
    ‖TauCeti.finiteSumGrad compElevenGrad x‖ ^ 2 < ‖compGradMap compEta2 x‖ ^ 2 := by
  rw [compElevenGrad_finiteSumGrad, compEleven_gradMapping_of_ge_one hx,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have : 0 ≤ compElevenAvg * x := by rw [compElevenAvg]; positivity
  nlinarith

end CompositeSetup

/-! ### Product-space filtration, mini-batches, and two-coordinate expectation -/

section ProductAndTwoCoord

private abbrev CompSample := (Fin 2 × Fin 3) → Fin 11

/-- Uniform product probability measure on `(Fin 2 × Fin 3) → Fin 11`. -/
def compProdMeasure : Measure ((Fin 2 × Fin 3) → Fin 11) :=
  Measure.pi fun _ ↦ ProbabilityTheory.uniformFinMeasure 11 (by omega)

instance instIsProbabilityMeasure_compProdMeasure :
    IsProbabilityMeasure compProdMeasure := by unfold compProdMeasure; infer_instance

private lemma compProd_iIndepFun : ProbabilityTheory.iIndepFun
    (fun (p : Fin 2 × Fin 3) (ω : CompSample) ↦ ω p) compProdMeasure := by
  simpa [compProdMeasure] using ProbabilityTheory.iIndepFun_pi
    (μ := fun (_ : Fin 2 × Fin 3) ↦ ProbabilityTheory.uniformFinMeasure 11 (by omega))
    (X := fun _ (x : Fin 11) ↦ x) (fun _ ↦ aemeasurable_id)

private lemma compProd_coord_eq_measure (p : Fin 2 × Fin 3) (i : Fin 11) :
    compProdMeasure {ω : CompSample | ω p = i} = (11 : ℝ≥0∞)⁻¹ := by
  rw [show {ω : CompSample | ω p = i} = (fun ω : CompSample ↦ ω p) ⁻¹' {i} from rfl,
    compProdMeasure]
  exact ((MeasureTheory.measurePreserving_eval _ p).measure_preimage
    (MeasurableSet.singleton i).nullMeasurableSet).trans
    (ProbabilityTheory.uniformFinMeasure_apply_singleton 11 (by omega) i)

private def compCoordUsed (e k : ℕ) : Set (Fin 2 × Fin 3) :=
  {p | (p.1 : ℕ) < e ∨ ((p.1 : ℕ) = e ∧ (p.2 : ℕ) < k - 1)}

private def compFiltration (e : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace CompSample) where
  seq k := ⨆ p ∈ compCoordUsed e k, MeasurableSpace.comap (fun ω : CompSample ↦ ω p) inferInstance
  mono' _ _ h := biSup_mono fun _ hp ↦ hp.elim Or.inl fun ⟨heq, hlt⟩ ↦
    Or.inr ⟨heq, lt_of_lt_of_le hlt (Nat.sub_le_sub_right h 1)⟩
  le' _ := iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le

private lemma stronglyMeasurable_of_comp_depends_on {e k : ℕ} {f : CompSample → ℝ}
    (hf : ∀ ω ω', (∀ p ∈ compCoordUsed e k, ω p = ω' p) → f ω = f ω') :
    StronglyMeasurable[compFiltration e k] f := by
  classical
  let restr : CompSample → (compCoordUsed e k → Fin 11) := fun ω p ↦ ω p.1
  have hpi : Measurable[compFiltration e k] restr := (@measurable_pi_iff _ _ _
    (compFiltration e k)).2 fun p ↦ measurable_iff_comap_le.2 (le_biSup (fun q : Fin 2 × Fin 3 ↦
    MeasurableSpace.comap (fun ω : CompSample ↦ ω q) inferInstance) p.2)
  let g : (compCoordUsed e k → Fin 11) → ℝ := fun y ↦
    if h : ∃ ω : CompSample, restr ω = y then f h.choose else 0
  rw [show f = g ∘ restr from funext fun ω ↦ by
    have hex : ∃ ω', restr ω' = restr ω := ⟨ω, rfl⟩
    simp only [Function.comp_apply, g, hex, ↓reduceDIte]
    exact hf ω hex.choose fun p hp ↦ (congrFun hex.choose_spec ⟨p, hp⟩).symm]
  exact (measurable_of_finite g).stronglyMeasurable.comp_measurable hpi

/-- Coordinate selection map `(e, k) ↦ ω (e, k)` for `e < 2`, `k < 3`. -/
def compBSeq (e : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) (k : ℕ) : Fin 11 :=
  if he : e < 2 then if hk : k < 3 then ω (⟨e, he⟩, ⟨k, hk⟩) else 0 else 0

private def compBatch (e k : ℕ) (ω : CompSample) : Finset (Fin 11) :=
  Finset.univ.erase (compBSeq e ω (k - 1))

private lemma isUniformMiniBatchGiven_compBatch (e : ℕ) (he : e < 2) (j : ℕ) (hj : j < 3) :
    IsUniformMiniBatchGiven compProdMeasure (compFiltration e (j + 1)) 10
      (compBatch e (j + 1)) := by
  set p₀ : Fin 2 × Fin 3 := (⟨e, he⟩, ⟨j, hj⟩)
  rw [show compBatch e (j + 1) = fun ω ↦ Finset.univ.erase (ω p₀) from
    funext fun ω ↦ by simp [compBatch, compBSeq, he, hj, p₀]]
  have hind := ProbabilityTheory.indep_iSup_of_disjoint (μ := compProdMeasure)
    (m := fun p : Fin 2 × Fin 3 ↦ MeasurableSpace.comap (fun ω : CompSample ↦ ω p) inferInstance)
    (fun p ↦ (measurable_pi_apply p).comap_le) compProd_iIndepFun (S := {p₀})
    (T := compCoordUsed e (j + 1))
    (Set.disjoint_singleton_left.2 fun h ↦ by rcases h with h | ⟨_, h⟩ <;> simp [p₀] at h)
  refine isUniformMiniBatchGiven_of_indep ((compFiltration e).le _) (measurable_of_finite _)
    (fun ω ↦ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]⟩)
    (ProbabilityTheory.indep_of_indep_of_le_left hind (by
      rw [_root_.iSup_singleton, show (fun ω : CompSample ↦ Finset.univ.erase (ω p₀)) =
          (fun x : Fin 11 ↦ Finset.univ.erase x) ∘ (fun ω : CompSample ↦ ω p₀) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 (measurable_of_finite _))))
    fun S hS ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.1 hS).2] : #(Finset.univ \ S) = 1)
  rw [Measure.real_def, show {ω : CompSample | Finset.univ.erase (ω p₀) = S} =
      {ω : CompSample | ω p₀ = i₀} from Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq]; constructor
    · exact fun h ↦ Finset.mem_singleton.1 (hi₀ ▸ Finset.mem_sdiff.2
        ⟨Finset.mem_univ _, h ▸ Finset.notMem_erase _ _⟩)
    · rintro rfl; ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hx ↦ by_contra fun hxS ↦ hx (Finset.mem_singleton.1 (hi₀ ▸ Finset.mem_sdiff.2
        ⟨Finset.mem_univ _, hxS⟩)), fun hxS hxeq ↦ by
        subst hxeq; exact (Finset.mem_sdiff.1 (hi₀ ▸ Finset.mem_singleton_self _)).2 hxS⟩,
    compProd_coord_eq_measure]; norm_num

private lemma compProd_memLp (f : CompSample → ℝ) : MemLp f 2 compProdMeasure := MemLp.of_discrete
private lemma compProd_integrable (f : CompSample → ℝ) :
    Integrable f compProdMeasure := Integrable.of_finite

private lemma sarahGradUpdate_compEleven_compBatch (e j : ℕ)
    (wPrev wCurr vPrev : ℝ) (ω : CompSample) :
    sarahGradUpdate compElevenGrad (compBatch e (j + 1) ω) wPrev wCurr vPrev =
      vPrev + compElevenBatchAvg (compBSeq e ω j) * (wCurr - wPrev) := by
  rw [sarahGradUpdate_eq_sub_add, ProbabilityTheory.miniBatchAvg_def, compBatch,
    show #(Finset.univ.erase (compBSeq e ω (j + 1 - 1))) = 10 from by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin],
    smul_eq_mul, compElevenBatchAvg, Nat.add_sub_cancel,
    show ∑ i ∈ Finset.univ.erase (compBSeq e ω j), (compElevenGrad i wCurr -
      compElevenGrad i wPrev) =
      (∑ i ∈ Finset.univ.erase (compBSeq e ω j), compElevenCoeff i) * (wCurr - wPrev) from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [compElevenGrad]; ring]
  norm_num [add_comm, mul_assoc]

private lemma integral_coord_eq_zero (p : Fin 2 × Fin 3) :
    ∫ ω : CompSample, (if ω p = 0 then (1 : ℝ) else 0) ∂compProdMeasure = 1 / 11 := by
  rw [show (fun ω : CompSample ↦ if ω p = 0 then (1 : ℝ) else 0) =
      Set.indicator {ω | ω p = 0} (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by simp [Set.indicator],
    MeasureTheory.integral_indicator_const (1 : ℝ) (MeasurableSet.of_discrete),
    smul_eq_mul, mul_one, Measure.real_def, compProd_coord_eq_measure]; norm_num

private lemma integral_two_coords_compEleven (F : Fin 11 → Fin 11 → ℝ)
    (hF : ∀ i j : Fin 11, F i j = F (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)) :
    ∫ ω : CompSample, F (ω (0, 0)) (ω (0, 1)) ∂compProdMeasure =
      (100 * F 1 1 + 10 * F 0 1 + 10 * F 1 0 + F 0 0) / 121 := by
  let ind0 : Fin 11 → ℝ := fun x ↦ if x = 0 then 1 else 0
  let e₀ : CompSample → ℝ := ind0 ∘ fun ω ↦ ω (0, 0)
  let e₁ : CompSample → ℝ := ind0 ∘ fun ω ↦ ω (0, 1)
  have hpt : (fun ω ↦ F (ω (0, 0)) (ω (0, 1))) = fun ω ↦ F 1 1 + (F 0 1 - F 1 1) * e₀ ω +
      (F 1 0 - F 1 1) * e₁ ω + (F 0 0 - F 0 1 - F 1 0 + F 1 1) * (e₀ ω * e₁ ω) := by
    ext ω; rw [hF (ω (0, 0)) (ω (0, 1))]
    rcases eq_or_ne (ω (0, 0)) 0 with h0 | h0 <;> rcases eq_or_ne (ω (0, 1)) 0 with h1 | h1 <;>
      simp only [e₀, e₁, ind0, Function.comp_apply, h0, h1, ↓reduceIte] <;> ring
  have hmul : ∫ ω, e₀ ω * e₁ ω ∂compProdMeasure = (1 / 11 : ℝ) * (1 / 11) := by
    rw [((compProd_iIndepFun.indepFun (by decide : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 1))).comp
        (measurable_of_finite ind0) (measurable_of_finite ind0)).integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable]
    simp only [ind0, Function.comp_apply, integral_coord_eq_zero]
  rw [hpt, integral_add (compProd_integrable _) (compProd_integrable _),
    integral_add (compProd_integrable _) (compProd_integrable _),
    integral_add (compProd_integrable _) (compProd_integrable _),
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul, hmul]
  simp only [e₀, e₁, ind0, Function.comp_apply, integral_coord_eq_zero,
    Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring

end ProductAndTwoCoord

/-! ### Shared interval-propagation core for `Algorithm 2` and `Algorithm 4` (`φ w = |w|`) -/

section CompositeIntervalCore

/-- Five-tuple trajectory state `(w, v, d, v₀, d₀)` for the `11`-component composite witness. -/
def compTrajState (sw : Bool) (c₀ wInit : ℝ) (bSeq : ℕ → Fin 11) : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => let v₀ := compElevenAvg * wInit; let d₀ := -c₀ * v₀; (wInit, v₀, d₀, v₀, d₀)
  | k + 1 =>
    let s := compTrajState sw c₀ wInit bSeq k
    let wNext := s.1 + (2 / 5 : ℝ) * s.2.2.1 - 2 / 5
    let vNext := s.2.1 + compElevenBatchAvg (bSeq k) * (wNext - s.1)
    let dNext := if sw then
        if k = 1 then -vNext + ((1 / 4 : ℝ) * betaFR s.2.2.2.1 vNext) * s.2.2.2.2 else -vNext
      else -vNext + ((1 / 4 : ℝ) * betaFR s.2.1 vNext) * s.2.2.1
    (wNext, vNext, dNext, s.2.2.2.1, s.2.2.2.2)

/-- Epoch-initial iterate `w e 0 ω` (`w 0 0 = 100000`, `w (e + 1) 0 = w e 3`). -/
def compTrajInit (sw : Bool) (c₁ : ℝ) : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ
  | 0, _ => 100000
  | e + 1, ω =>
    (compTrajState sw (if e = 0 then 1 else c₁) (compTrajInit sw c₁ e ω) (compBSeq e ω) 3).1

/-- Iterate sequence `w e k ω` for the `11`-component composite trajectory family. -/
def compTrajW (sw : Bool) (c₁ : ℝ) (e k : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  (compTrajState sw (if e = 0 then 1 else c₁) (compTrajInit sw c₁ e ω) (compBSeq e ω) k).1

/-- SARAH estimator sequence `v e k ω` for the `11`-component composite trajectory family. -/
def compTrajV (sw : Bool) (c₁ : ℝ) (e k : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  (compTrajState sw (if e = 0 then 1 else c₁) (compTrajInit sw c₁ e ω) (compBSeq e ω) k).2.1

/-- Search direction sequence `d e k ω` for the `11`-component composite trajectory family. -/
def compTrajD (sw : Bool) (c₁ : ℝ) (e k : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  (compTrajState sw (if e = 0 then 1 else c₁) (compTrajInit sw c₁ e ω) (compBSeq e ω) k).2.2.1

/-- Proximal intermediate sequence `y e k ω` for the `11`-component composite trajectory family. -/
def compTrajY (sw : Bool) (c₁ : ℝ) (e k : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  compTrajW sw c₁ e k ω + (2 / 5 : ℝ) * compTrajD sw c₁ e k ω - 2 / 5

/-- Outer iterate sequence `w̃ e ω` (`w̃ 0 = 100000`, `w̃ (e + 1) = w e 3`). -/
def compTrajWTilde (sw : Bool) (c₁ : ℝ) (e : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  compTrajInit sw c₁ e ω

private lemma compTrajState_congr_batchAvg (sw : Bool) (c₀ wInit : ℝ) (b₁ b₂ : ℕ → Fin 11)
    (k : ℕ) (hb : ∀ j, compElevenBatchAvg (b₁ j) = compElevenBatchAvg (b₂ j)) :
    compTrajState sw c₀ wInit b₁ k = compTrajState sw c₀ wInit b₂ k := by
  induction k with | zero => rfl | succ k ih => simp only [compTrajState, ih, hb k]

private lemma compStep_conj_bounds {vNext vAnc dAnc uAnc : ℝ} (hvNext_pos : 0 < vNext)
    (hvNext_le : vNext ≤ (103 / 250 : ℝ) * vAnc) (hvAnc_pos : 0 < vAnc)
    (hu_lo : -23 / 20 ≤ uAnc) (hu_hi : uAnc ≤ -1) (hd : dAnc = uAnc * vAnc) :
    0 < (1 / 4 : ℝ) * betaFR vAnc vNext ∧ ‖vNext‖ ^ 2 ≤ (1 / 5 : ℝ) * ‖vAnc‖ ^ 2 ∧
      |⟪vNext, dAnc⟫_ℝ| ≤ -(1 / 2 : ℝ) * ⟪vAnc, dAnc⟫_ℝ ∧
      (∃ uNext : ℝ, -23 / 20 ≤ uNext ∧ uNext ≤ -1 ∧
        -vNext + ((1 / 4 : ℝ) * betaFR vAnc vNext) * dAnc = uNext * vNext) := by
  set ρ : ℝ := vNext / vAnc; have hρ_pos : 0 < ρ := div_pos hvNext_pos hvAnc_pos
  have hρ_hi : ρ ≤ 103 / 250 := (div_le_iff₀ hvAnc_pos).2 hvNext_le
  have hv_eq : vNext = ρ * vAnc := (div_mul_cancel₀ _ hvAnc_pos.ne').symm
  rw [show (1 / 4 : ℝ) * betaFR vAnc vNext = (1 / 4 : ℝ) * ρ ^ 2 by
    rw [hv_eq, betaFR_def, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    field_simp [pow_ne_zero 2 hvAnc_pos.ne'], hv_eq, hd]
  refine ⟨by positivity, ?_, ?_, -1 + (1 / 4 : ℝ) * ρ * uAnc, by nlinarith, by nlinarith, by ring⟩
  · simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg vAnc]
  have hneg : 0 ≤ -uAnc := by linarith
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show (uAnc * vAnc) * (ρ * vAnc) = -(ρ * (-uAnc) * vAnc ^ 2) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (mul_nonneg hρ_pos.le hneg) (sq_nonneg vAnc)),
    show -(1 / 2 : ℝ) * ((uAnc * vAnc) * vAnc) = (1 / 2 : ℝ) * (-uAnc) * vAnc ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hneg) (sq_nonneg vAnc)

private lemma compTrajState_step (isSwitching : Bool) {c₀ wInit : ℝ}
    (hwInit : 2627 ≤ wInit) (bSeq : ℕ → Fin 11) {k : ℕ} (hk : k < 3)
    (hv_pow : (38 / 125 : ℝ) ^ k * (compTrajState isSwitching c₀ wInit bSeq 0).2.1 ≤
      (compTrajState isSwitching c₀ wInit bSeq k).2.1)
    {u : ℝ} (hu_lo : -23 / 20 ≤ u) (hu_hi : u ≤ -1)
    (hdk : (compTrajState isSwitching c₀ wInit bSeq k).2.2.1 =
      u * (compTrajState isSwitching c₀ wInit bSeq k).2.1) :
    let s := compTrajState isSwitching c₀ wInit bSeq
    (s (k + 1)).1 < (s k).1 ∧ (38 / 125 : ℝ) * (s k).2.1 ≤ (s (k + 1)).2.1 ∧
      (s (k + 1)).2.1 ≤ (103 / 250 : ℝ) * (s k).2.1 ∧
      0 < (1 / 4 : ℝ) * betaFR (s k).2.1 (s (k + 1)).2.1 ∧
      ‖(s (k + 1)).2.1‖ ^ 2 ≤ (1 / 5 : ℝ) * ‖(s k).2.1‖ ^ 2 ∧
      |⟪(s (k + 1)).2.1, (s k).2.2.1⟫_ℝ| ≤ -(1 / 2 : ℝ) * ⟪(s k).2.1, (s k).2.2.1⟫_ℝ := by
  intro s
  have hvk_ge : 100 ≤ (s k).2.1 := by
    have hv0_ge : (81 / 55 : ℝ) * 2627 ≤ (s 0).2.1 := by
      change (81 / 55 : ℝ) * 2627 ≤ compElevenAvg * wInit; rw [compElevenAvg]; linarith
    linarith [mul_le_mul (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 38 / 125)
      (by norm_num) (by omega : k ≤ 2)) hv0_ge (by positivity) (by positivity)]
  have hv_pos : 0 < (s k).2.1 := by linarith
  have hb := (compElevenBatchAvg_props (bSeq k)).2.1; set b := compElevenBatchAvg (bSeq k)
  have hbu_lo : -(69 / 40 : ℝ) ≤ b * u := by nlinarith [hb.2]
  have hbu_hi : b * u ≤ -(147 / 100 : ℝ) := by nlinarith [hb.1]
  have hv_eq : (s (k + 1)).2.1 = (1 + (2 / 5 : ℝ) * (b * u)) * (s k).2.1 - (2 / 5 : ℝ) * b := by
    change (s k).2.1 + b * (((s k).1 + (2 / 5 : ℝ) * (s k).2.2.1 - 2 / 5) - (s k).1) =
      _; rw [hdk]; ring
  have hv_lo : (38 / 125 : ℝ) * (s k).2.1 ≤ (s (k + 1)).2.1 := by rw [hv_eq]; nlinarith [hb.2]
  have hv_hi : (s (k + 1)).2.1 ≤ (103 / 250 : ℝ) * (s k).2.1 := by rw [hv_eq]; nlinarith [hb.1]
  obtain ⟨hbeta, hv2, hwolfe, _⟩ := compStep_conj_bounds (by linarith) hv_hi hv_pos hu_lo hu_hi hdk
  exact ⟨by change (s k).1 + (2 / 5 : ℝ) * (s k).2.2.1 - 2 / 5 < (s k).1; rw [hdk]; nlinarith,
    hv_lo, hv_hi, hbeta, hv2, hwolfe⟩

private lemma compTrajState_bounds (isSwitching : Bool) {c₀ wInit : ℝ}
    (hc0_lo : 1 ≤ c₀) (hc0_hi : c₀ ≤ 11 / 10) (hwInit : 2627 ≤ wInit) (bSeq : ℕ → Fin 11) :
    let s := compTrajState isSwitching c₀ wInit bSeq
    (∀ k ≤ 3, (38 / 125 : ℝ) ^ k * (s 0).2.1 ≤ (s k).2.1 ∧ (s k).2.1 ≤ (s 0).2.1 ∧
      ∃ u, -23 / 20 ≤ u ∧ u ≤ -1 ∧ (s k).2.2.1 = u * (s k).2.1) ∧
    (∀ k < 3, (s (k + 1)).1 < (s k).1 ∧ (s (k + 1)).2.1 ≤ (103 / 250 : ℝ) * (s k).2.1 ∧
      0 < (1 / 4 : ℝ) * betaFR (s k).2.1 (s (k + 1)).2.1 ∧
      ‖(s (k + 1)).2.1‖ ^ 2 ≤ (1 / 5 : ℝ) * ‖(s k).2.1‖ ^ 2 ∧
      |⟪(s (k + 1)).2.1, (s k).2.2.1⟫_ℝ| ≤ -(1 / 2 : ℝ) * ⟪(s k).2.1, (s k).2.2.1⟫_ℝ) ∧
    (∀ k ≤ 3, 2 / 5 < (s k).1 + (2 / 5 : ℝ) * (s k).2.2.1) ∧
    (2941807 / 111979167 : ℝ) * wInit ≤ (s 3).1 ∧ (s 3).1 ≤ (113 / 275 : ℝ) * wInit := by
  intro s; have hw_pos : 0 < wInit := by linarith
  have hv0_eq : (s 0).2.1 = (81 / 55 : ℝ) * wInit := rfl
  have hv0_pos : 0 < (s 0).2.1 := by rw [hv0_eq]; positivity
  have hinv : ∀ k ≤ 3, (38 / 125 : ℝ) ^ k * (s 0).2.1 ≤ (s k).2.1 ∧ (s k).2.1 ≤ (s 0).2.1 ∧
      ∃ u, -23 / 20 ≤ u ∧ u ≤ -1 ∧ (s k).2.2.1 = u * (s k).2.1 := fun k hk ↦ by
    induction k with
    | zero => exact ⟨by simp, le_rfl, -c₀, by linarith, by linarith, rfl⟩
    | succ k ih =>
      obtain ⟨hv_pow, hv_le0, u, hu_lo, hu_hi, hdk⟩ := ih (by omega)
      obtain ⟨_, hv_lo, hv_hi, _⟩ :=
        compTrajState_step isSwitching hwInit bSeq (by omega) hv_pow hu_lo hu_hi hdk
      have hv_pos : 0 < (s k).2.1 := lt_of_lt_of_le (by positivity) hv_pow
      have hvNext_pos : 0 < (s (k + 1)).2.1 := by linarith
      have hvNext_pow : (38 / 125 : ℝ) ^ (k + 1) * (s 0).2.1 ≤ (s (k + 1)).2.1 := by
        rw [pow_succ', mul_right_comm]
        linarith [mul_le_mul_of_nonneg_right hv_pow (by norm_num : (0 : ℝ) ≤ 38 / 125)]
      refine ⟨hvNext_pow, by linarith, ?_⟩
      by_cases hsw : isSwitching = true
      · by_cases hk1 : k = 1
        · obtain ⟨_, _, _, uN, huN_lo, huN_hi, hdN⟩ := compStep_conj_bounds hvNext_pos
            (by linarith) hv0_pos (by linarith) (by linarith) (rfl : (s 0).2.2.1 = -c₀ * (s 0).2.1)
          exact ⟨uN, huN_lo, huN_hi, by simpa [s, compTrajState, hsw, hk1] using hdN⟩
        · exact ⟨-1, by norm_num, by norm_num, by simp [s, compTrajState, hsw, hk1]⟩
      · obtain ⟨_, _, _, uN, huN_lo, huN_hi, hdN⟩ :=
          compStep_conj_bounds hvNext_pos hv_hi hv_pos hu_lo hu_hi hdk
        exact ⟨uN, huN_lo, huN_hi, by simpa [s, compTrajState, hsw] using hdN⟩
  have hstep : ∀ k < 3, (s (k + 1)).1 < (s k).1 ∧ (s (k + 1)).2.1 ≤ (103 / 250 : ℝ) * (s k).2.1 ∧
      0 < (1 / 4 : ℝ) * betaFR (s k).2.1 (s (k + 1)).2.1 ∧
      ‖(s (k + 1)).2.1‖ ^ 2 ≤ (1 / 5 : ℝ) * ‖(s k).2.1‖ ^ 2 ∧
      |⟪(s (k + 1)).2.1, (s k).2.2.1⟫_ℝ| ≤ -(1 / 2 : ℝ) * ⟪(s k).2.1, (s k).2.2.1⟫_ℝ :=
    fun k hk ↦ let ⟨hv_pow, _, _, hu_lo, hu_hi, hdk⟩ := hinv k (by omega)
      let h := compTrajState_step isSwitching hwInit bSeq hk hv_pow hu_lo hu_hi hdk; ⟨h.1, h.2.2⟩
  have hdiff : ∀ j < 3, (100 / 147 : ℝ) * ((s (j + 1)).2.1 - (s j).2.1) ≤
      (s (j + 1)).1 - (s j).1 := fun j hj ↦ by
    have hv_eq : (s (j + 1)).2.1 - (s j).2.1 =
        compElevenBatchAvg (bSeq j) * ((s (j + 1)).1 - (s j).1) := by dsimp [s, compTrajState]; ring
    have hmul := mul_le_mul_of_nonpos_right (compElevenBatchAvg_props (bSeq j)).2.1.1
      (sub_neg.2 (hstep j hj).1).le
    rw [← hv_eq] at hmul; linarith
  have hw3_tele : wInit + (100 / 147 : ℝ) * ((s 3).2.1 - (s 0).2.1) ≤ (s 3).1 := by
    change (s 0).1 + _ ≤ _; linarith [hdiff 0 (by omega), hdiff 1 (by omega), hdiff 2 (by omega)]
  obtain ⟨hv3_pow, _, u3, hu3_lo, _, hd3⟩ := hinv 3 le_rfl
  have hw3_lo : (2941807 / 111979167 : ℝ) * wInit ≤ (s 3).1 := by rw [hv0_eq] at hw3_tele; linarith
  have hd3_ge : -(23 / 20 : ℝ) * (s 3).2.1 ≤ (s 3).2.2.1 := hd3 ▸ mul_le_mul_of_nonneg_right
    (by linarith : -(23 / 20 : ℝ) ≤ u3) (lt_of_lt_of_le (by positivity) hv3_pow).le
  have harg3 : (1808239151 / 256218750000 : ℝ) * wInit ≤
      (s 3).1 + (2 / 5 : ℝ) * (s 3).2.2.1 := by rw [hv0_eq] at hw3_tele; linarith
  have harg_all : ∀ k ≤ 3, 2 / 5 < (s k).1 + (2 / 5 : ℝ) * (s k).2.2.1 := fun k hk ↦ by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk3
    · linarith
    · have hsucc : (s (k + 1)).1 + 2 / 5 = (s k).1 + (2 / 5 : ℝ) * (s k).2.2.1 := by
        dsimp [s, compTrajState]; ring
      have h01 := (hstep 0 (by omega)).1; have h12 := (hstep 1 (by omega)).1
      have h23 := (hstep 2 (by omega)).1; interval_cases k <;> linarith
  have hw1_le : (s 1).1 ≤ (113 / 275 : ℝ) * wInit := by
    have : 0 ≤ (81 / 55 : ℝ) * wInit := by positivity
    nlinarith [show (s 1).1 =
      wInit + (2 / 5 : ℝ) * (-c₀ * ((81 / 55 : ℝ) * wInit)) - 2 / 5 from rfl]
  exact ⟨hinv, hstep, harg_all, hw3_lo, by
    have h12 := (hstep 1 (by omega)).1; have h23 := (hstep 2 (by omega)).1; linarith⟩

private lemma compTrajState_depends_on (isSwitching : Bool) (c₀ wInit : ℝ)
    (b₁ b₂ : ℕ → Fin 11) (k : ℕ) :
    ((∀ i < k - 1, b₁ i = b₂ i) →
      (compTrajState isSwitching c₀ wInit b₁ k).1 =
        (compTrajState isSwitching c₀ wInit b₂ k).1) ∧
    ((∀ i < k, b₁ i = b₂ i) →
      (compTrajState isSwitching c₀ wInit b₁ k).2 =
        (compTrajState isSwitching c₀ wInit b₂ k).2) := by
  induction k with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [compTrajState, ih.1 fun i hi ↦ h i (by omega),
        congrArg (fun x ↦ x.2.1) (ih.2 fun i hi ↦ h i (by omega))]
    · have hsnd := ih.2 fun i hi ↦ h i (by omega)
      simp only [compTrajState, ih.1 fun i hi ↦ h i (by omega), congrArg Prod.fst hsnd,
        congrArg (fun x ↦ x.2.1) hsnd, congrArg (fun x ↦ x.2.2.1) hsnd,
        congrArg (fun x ↦ x.2.2.2) hsnd, h k (Nat.lt_succ_self k)]

private lemma compTrajInit_depends_on (isSwitching : Bool) (c₁ : ℝ) :
    ∀ e < 2, ∀ ω ω' : CompSample, (∀ p ∈ compCoordUsed e 0, ω p = ω' p) →
      compTrajInit isSwitching c₁ e ω = compTrajInit isSwitching c₁ e ω' := fun e he ω ω' hω ↦ by
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rfl
  · exact (compTrajState_depends_on isSwitching 1 100000 (compBSeq 0 ω) (compBSeq 0 ω') 3).1
      fun k _ ↦ by
        by_cases hk : k < 3
        · simp only [compBSeq, zero_lt_two, hk, ↓reduceDIte]; exact hω _ (Or.inl (by simp))
        · simp [compBSeq, hk]

private lemma compTraj_common_props (isSwitching : Bool) {c₁ : ℝ} (hc1_lo : 1 ≤ c₁)
    (hc1_hi : c₁ ≤ 11 / 10) :
    let w := compTrajW isSwitching c₁; let v := compTrajV isSwitching c₁
    let d := compTrajD isSwitching c₁; let y := compTrajY isSwitching c₁
    let wTilde := compTrajWTilde isSwitching c₁
    (∀ e < 2, ∀ ω, 2627 ≤ w e 0 ω) ∧
    (∀ e < 2, ∀ k ∈ Finset.range 4, ∀ ω,
      y e k ω = scgProxStep compElevenPhi compEta2 (w e k ω) (d e k ω)) ∧
    (∀ e < 2, ∀ k ∈ Finset.range 4, ∀ ω,
      w e (k + 1) ω = scgMomentumStep 1 (w e k ω) (y e k ω)) ∧
    (∀ e < 2, ∀ ω, v e 0 ω = TauCeti.finiteSumGrad compElevenGrad (w e 0 ω)) ∧
    (∀ e < 2, ∀ j < 3, ∀ ω, v e (j + 1) ω = sarahGradUpdate compElevenGrad
      (compBatch e (j + 1) ω) (w e j ω) (w e (j + 1) ω) (v e j ω)) ∧
    (∀ e < 2, ∀ j ≤ 3, StronglyMeasurable[compFiltration e j] (w e j)) ∧
    (∀ e < 2, ∀ j < 3, StronglyMeasurable[compFiltration e (j + 1)] (v e j)) ∧
    (∀ e < 2, ∫ ω, ‖compGradMap compEta2 (wTilde (e + 1) ω)‖ ^ 2 ∂compProdMeasure ≤
      ((3 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 4,
        ∫ ω, ‖compGradMap compEta2 (w e k ω)‖ ^ 2 ∂compProdMeasure) ∧
    (∀ ω, ‖TauCeti.finiteSumGrad compElevenGrad (wTilde 1 ω)‖ ^ 2 <
      ‖compGradMap compEta2 (wTilde 1 ω)‖ ^ 2) ∧
    v 0 1 (fun _ ↦ 0) ≠ v 0 1 (fun _ ↦ 1) := by
  intro w v d y wTilde
  have hc0 : ∀ e, 1 ≤ (if e = 0 then (1 : ℝ) else c₁) ∧
      (if e = 0 then (1 : ℝ) else c₁) ≤ 11 / 10 := fun e ↦ by
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hw0_ge : ∀ e < 2, ∀ ω, 2627 ≤ w e 0 ω := fun e he ω ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · change (2627 : ℝ) ≤ 100000; norm_num
    · have h1 := (compTrajState_bounds isSwitching (hc0 0).1 (hc0 0).2
        (by norm_num : (2627 : ℝ) ≤ 100000) (compBSeq 0 ω)).2.2.2.1
      simp only [↓reduceIte] at h1
      change (2627 : ℝ) ≤ (compTrajState isSwitching 1 100000 (compBSeq 0 ω) 3).1; linarith
  have hwInit_ge : ∀ e < 2, ∀ ω, 2627 ≤ compTrajInit isSwitching c₁ e ω := hw0_ge
  have hstate : ∀ e < 2, ∀ ω, _ := fun e he ω ↦
    compTrajState_bounds isSwitching (hc0 e).1 (hc0 e).2 (hwInit_ge e he ω) (compBSeq e ω)
  have hw_ge1 : ∀ e < 2, ∀ k ≤ 3, ∀ ω, 1 ≤ w e k ω := fun e he k hk ω ↦ by
    dsimp only [w, compTrajW] at *; obtain ⟨_, hst, _, hw3_lo, _⟩ := hstate e he ω
    have hw3_ge : 1 ≤ (compTrajState isSwitching (if e = 0 then 1 else c₁)
        (compTrajInit isSwitching c₁ e ω) (compBSeq e ω) 3).1 := by linarith [hwInit_ge e he ω]
    have h01 := (hst 0 (by omega)).1; have h12 := (hst 1 (by omega)).1
    have h23 := (hst 2 (by omega)).1; interval_cases k <;> linarith
  have hη_pos : (0 : ℝ≥0) < compEta2 := by change (0 : ℝ) < 2 / 5; norm_num
  have hinit_m : ∀ e < 2, ∀ m (ω ω' : CompSample), (∀ p ∈ compCoordUsed e m, ω p = ω' p) →
      compTrajInit isSwitching c₁ e ω = compTrajInit isSwitching c₁ e ω' :=
    fun e he m ω ω' hω ↦ compTrajInit_depends_on isSwitching c₁ e he ω ω'
      fun p hp ↦ hω p (Or.elim hp Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega⟩)
  refine ⟨hw0_ge, fun e he k hk ω ↦ ?_,
    fun _ _ _ _ _ ↦ by simp [w, y, compTrajW, compTrajY, compTrajD, compTrajState],
    fun _ _ ω ↦ by simp [v, w, compTrajV, compTrajW, compTrajState, compElevenGrad_finiteSumGrad],
    fun e he j hj ω ↦ by
      rw [sarahGradUpdate_compEleven_compBatch]; simp [v, w, compTrajV, compTrajW, compTrajState],
    fun e he j _ ↦ stronglyMeasurable_of_comp_depends_on fun ω ω' hω ↦ by
      dsimp only [w, compTrajW]; rw [hinit_m e he j ω ω' hω]
      exact (compTrajState_depends_on _ _ _ _ _ j).1 fun k hk ↦ by
        simp only [compBSeq, he, (by omega : k < 3), ↓reduceDIte]
        exact hω _ (Or.inr ⟨rfl, by simpa using hk⟩),
    fun e he j _ ↦ stronglyMeasurable_of_comp_depends_on fun ω ω' hω ↦ by
      dsimp only [v, compTrajV]; rw [hinit_m e he (j + 1) ω ω' hω]
      exact congrArg Prod.fst ((compTrajState_depends_on _ _ _ _ _ j).2 fun k hk ↦ by
        simp only [compBSeq, he, (by omega : k < 3), ↓reduceDIte]
        exact hω _ (Or.inr ⟨rfl, by simpa using hk⟩)),
    fun e he ↦ ?_, fun ω ↦ compEleven_grad_sq_lt_gradMapping_sq (le_trans (by norm_num)
      (hw0_ge 1 (by omega) ω)), ?_⟩
  · rw [Finset.mem_range] at hk; dsimp only [w, y, d, compTrajW, compTrajD]
    rw [scgProxStep_def, show (compEta2 : ℝ) = 2 / 5 from rfl, smul_eq_mul,
      proximalMap_abs_of_gt hη_pos ((hstate e he ω).2.2.1 k (by omega))]; rfl
  · have h0_le := Finset.single_le_sum (f := fun k ↦ ∫ ω, ‖compGradMap compEta2 (w e k ω)‖ ^ 2
      ∂compProdMeasure) (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.mem_range.2 (Nat.zero_lt_succ 3))
    refine (integral_mono (compProd_integrable _) ((compProd_integrable _).const_mul _)
      fun ω ↦ ?_).trans (by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h0_le (by norm_num))
    rw [show wTilde (e + 1) ω = w e 3 ω from rfl,
      compEleven_gradMapping_of_ge_one (hw_ge1 e he 0 (by omega) ω),
      compEleven_gradMapping_of_ge_one (hw_ge1 e he 3 (by omega) ω),
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hw3_hi : w e 3 ω ≤ (113 / 275 : ℝ) * w e 0 ω := (hstate e he ω).2.2.2.2
    have h0 := hw0_ge e he ω
    rw [compElevenAvg]; nlinarith [hw_ge1 e he 3 (by omega) ω]
  · simp only [v, compTrajV, compTrajState, compTrajInit, compBSeq, ↓reduceDIte,
      show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 3 by omega, compElevenAvg,
      (compElevenBatchAvg_props 0).1.1, (compElevenBatchAvg_props 0).1.2]; norm_num

end CompositeIntervalCore

/-! ### `Algorithm 2` & `Algorithm 4` composite witnesses (`Theorem 2`, `Theorem 3`, `Theorem 4`) -/

section Alg2AndAlg4Witnesses

/-- Fletcher–Reeves conjugate parameter sequence `β e k ω` for the `Algorithm 2` witness. -/
def compAlg2Beta (e k : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  (1 / 4 : ℝ) * betaFR (compTrajV false 1 e (k - 1) ω) (compTrajV false 1 e k ω)

/-- Fletcher–Reeves switching conjugate parameter sequence `β e k ω` (`t = 2`) for `Algorithm 4`. -/
def compAlg4Beta (e k : ℕ) (ω : (Fin 2 × Fin 3) → Fin 11) : ℝ :=
  (1 / 4 : ℝ) * betaFR (compTrajV true (11 / 10) e (k - 2) ω) (compTrajV true (11 / 10) e k ω)

/-- Outer-loop convergence inequality from `theorem2_alg2_of_grad_le_gradMapping`. -/
abbrev compThm2Bound (wTilde : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ) : Prop :=
  let δMax := (Finset.range 2).sup' (Finset.nonempty_range_iff.2 (by omega)) fun k ↦
    ((1 - (1 / 5 : ℝ)) ^ 2 * (1 + 1 / 5)) / (1 * 3 * (1 + 2 * (compEta2 : ℝ) ^ 2) * (1 / 5) ^ 2) *
      ∫ ω, (compTotalObj (wTilde k ω) - compTotalObj 0) ∂compProdMeasure
  let ΔBar := scgXi 3 3 (1 / 5) (2 / 5) (compEta2 : ℝ) * δMax /
    (1 - scgXi 3 3 (1 / 5) (2 / 5) (compEta2 : ℝ))
  ∫ ω, ‖compGradMap compEta2 (wTilde 2 ω)‖ ^ 2 ∂compProdMeasure - ΔBar ≤
    (scgXi 3 3 (1 / 5) (2 / 5) (compEta2 : ℝ)) ^ 2 *
      (∫ ω, ‖TauCeti.finiteSumGrad compElevenGrad (wTilde 0 ω)‖ ^ 2 ∂compProdMeasure - ΔBar)

/-- Sharpened inner-loop switching convergence inequality from `theorem3_alg4_sharp`. -/
abbrev compThm3SharpBound (w : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ)
    (η : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ≥0) : Prop :=
  ((3 + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range 4,
      ∫ ω, ‖compGradMap (η k ω) (w k ω)‖ ^ 2 ∂compProdMeasure ≤
    1 / (((3 : ℝ) + 1) * 1 * (2 / 5 : ℝ) ^ 2) *
      ∫ ω, (compTotalObj (w 0 ω) - compTotalObj 0) ∂compProdMeasure +
    scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (2 / 5) *
      ∫ ω, ‖TauCeti.finiteSumGrad compElevenGrad (w 0 ω)‖ ^ 2 ∂compProdMeasure +
    (scgCSt ((3 - 1) / 2) 3 (1 / 5) 21 965 / 2) * scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (2 / 5)

/-- Literal `SCG.tex` line 800 inner-loop switching convergence inequality from `theorem3_alg4`. -/
abbrev compThm3LiteralBound (w : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ)
    (η : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ≥0) : Prop :=
  ((3 + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range 4,
      ∫ ω, ‖compGradMap (η k ω) (w k ω)‖ ^ 2 ∂compProdMeasure ≤
    (scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (2 / 5) * (1 - (1 / 5 : ℝ)) ^ 2) /
        (1 * (1 + 2 * (2 / 5 : ℝ) ^ 2) * (1 / 5 : ℝ) ^ 2 * (1 - (1 / 5 : ℝ) ^ ((3 - 1) / 2)) ^ 2) *
      ∫ ω, (compTotalObj (w 0 ω) - compTotalObj 0) ∂compProdMeasure +
    scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (2 / 5) *
      ∫ ω, ‖TauCeti.finiteSumGrad compElevenGrad (w 0 ω)‖ ^ 2 ∂compProdMeasure +
    scgCSt ((3 - 1) / 2) 3 (1 / 5) 21 965 * scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (2 / 5)

/-- Outer-loop switching convergence inequality from `theorem4_repaired_of_grad_le_gradMapping`. -/
abbrev compThm4Bound (wTilde : ℕ → ((Fin 2 × Fin 3) → Fin 11) → ℝ) : Prop :=
  let δStMax := (Finset.range 2).sup' (Finset.nonempty_range_iff.2 (by omega)) fun k ↦
    ((1 - (1 / 5 : ℝ)) ^ 2 * (1 + 1 / 5)) / (1 * 3 * (1 + 2 * (compEta2 : ℝ) ^ 2) *
        (1 / 5) ^ 2 * (1 - (1 / 5 : ℝ) ^ ((3 - 1) / 2))) *
      ∫ ω, (compTotalObj (wTilde k ω) - compTotalObj 0) ∂compProdMeasure
  let ΔSt := scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (compEta2 : ℝ) *
      (δStMax + scgCSt ((3 - 1) / 2) 3 (1 / 5) 21 965) /
    (1 - scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (compEta2 : ℝ))
  ∫ ω, ‖compGradMap compEta2 (wTilde 2 ω)‖ ^ 2 ∂compProdMeasure - ΔSt ≤
    (scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (compEta2 : ℝ)) ^ 2 *
      (∫ ω, ‖TauCeti.finiteSumGrad compElevenGrad (wTilde 0 ω)‖ ^ 2 ∂compProdMeasure - ΔSt)

private lemma abs_quarter_betaFR_le (u v : ℝ) : |(1 / 4 : ℝ) * betaFR u v| ≤ betaFR u v := by
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (betaFR_nonneg u v))]
  exact mul_le_of_le_one_left (betaFR_nonneg u v) (by norm_num)

private lemma mem_Icc_one_three_eq_succ {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    ∃ m < 3, k = m + 1 :=
  ⟨k - 1, by have := (Finset.mem_Icc.1 hk).2; omega, by have := (Finset.mem_Icc.1 hk).1; omega⟩

private lemma alg2_witness_bounds :
    (∀ e < 2, ∀ k ∈ Finset.Icc 1 3, ∀ ω, 0 < compAlg2Beta e k ω) ∧
    compThm2Bound (compTrajWTilde false 1) := by
  obtain ⟨hw0_ge, hy, hw, hv0, hv_step, hw_meas, hv_meas, hwTilde_succ, hpt_lt, _⟩ :=
    compTraj_common_props false le_rfl (by norm_num)
  have hxi : scgXi 3 3 (1 / 5) (2 / 5) (compEta2 : ℝ) < 1 := by
    rw [show (compEta2 : ℝ) = 2 / 5 from rfl, scgXi_def]; norm_num
  have hstate : ∀ e < 2, ∀ ω, _ := fun e he ω ↦ compTrajState_bounds false
    (c₀ := if e = 0 then 1 else 1) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    (hw0_ge e he ω) (compBSeq e ω)
  let mp := compProd_memLp; let itg := compProd_integrable
  refine ⟨fun e he k hk ω ↦ ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := mem_Icc_one_three_eq_succ hk; exact ((hstate e he ω).2.1 m hm).2.2.1
  · exact theorem2_alg2_of_grad_le_gradMapping (μ := compProdMeasure) (η₁ := 2 / 5) (c₂ := 1 / 2)
      (α := 3) (βHat := 1 / 5) (η₂ := compEta2) (wStar := 0) (d := compTrajD false 1)
      (η := fun _ _ _ ↦ compEta2) (β := compAlg2Beta) (by omega) (by omega) (by omega) (by omega)
      hasAvgSmoothGrad_compEleven ⟨zero_lt_one, le_rfl⟩ (by norm_num)
      (by rw [thm1ParamCond_iff, show (compEta2 : ℝ) = 2 / 5 from rfl]; norm_num) (by norm_num)
      (by norm_num) (by rw [phiAux_def]; norm_num) (by norm_num) (by norm_num) (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) hw (fun e _ k hk ω ↦ by
        obtain ⟨m, _, rfl⟩ := mem_Icc_one_three_eq_succ hk
        simp [compTrajD, compTrajV, compAlg2Beta, compTrajState]) hv0 hv_step
      isUniformMiniBatchGiven_compBatch (fun _ _ _ _ ω ↦ abs_quarter_betaFR_le _ _)
      (fun e he k hk ω ↦ by
        obtain ⟨m, hm, rfl⟩ := mem_Icc_one_three_eq_succ hk
        exact ((hstate e he ω).2.1 m hm).2.2.2.1)
      (fun e he k hk ω ↦ ((hstate e he ω).2.1 k hk).2.2.2.2) hw_meas hv_meas (fun _ _ ↦ mp _)
      (fun _ _ _ _ ↦ mp _) (fun _ _ _ _ ↦ itg _) compElevenPhi_proper compElevenPhi_lsc
      convex_epigraph_abs_witness compEleven_isMinOn_zero hxi hwTilde_succ
      (fun _ _ _ ↦ by simp [compElevenPhi]) hy (fun e he ω ↦ by
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
          simp [compTrajD, compTrajW, compTrajState, compElevenGrad_finiteSumGrad])
      (fun _ _ ↦ itg _) (fun _ _ ↦ itg _) (fun _ _ _ _ ↦ itg _) (fun k hk1 _ ↦ by
        have hk' : k = 1 := by omega
        subst hk'; exact integral_mono (itg _) (itg _) fun ω ↦ (hpt_lt ω).le)

private def alg4Epoch0End (i j : Fin 11) : ℝ :=
  (compTrajState true 1 100000 (fun k ↦ if k = 0 then i else j) 3).1

private lemma alg4_epoch1_noise_bounds :
    let w := compTrajW true (11 / 10); let v := compTrajV true (11 / 10)
    let d := compTrajD true (11 / 10); let wTilde := compTrajWTilde true (11 / 10)
    let h : ℕ → CompSample → ℝ := fun e ω ↦
      if e = 0 then TauCeti.finiteSumGrad compElevenGrad (w 0 0 ω)
      else (11 / 10 : ℝ) • TauCeti.finiteSumGrad compElevenGrad (wTilde 1 ω)
    (∀ e < 2, ∫ ω, ‖TauCeti.finiteSumGrad compElevenGrad (w e 0 ω) - h e ω‖ ^ 2
        ∂compProdMeasure ≤ (965 : ℝ) ^ 2) ∧
    (∀ e < 2, ∫ ω, |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2| ∂compProdMeasure ≤ 21 * (965 : ℝ) ^ 2) := by
  dsimp only; let wt := compTrajWTilde true (11 / 10)
  have hF_eq : ∀ i j : Fin 11, (alg4Epoch0End i j) ^ 2 =
      (alg4Epoch0End (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)) ^ 2 := fun i j ↦
    congrArg (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.1 ^ 2) (compTrajState_congr_batchAvg true 1 100000
      _ _ 3 fun k ↦ by by_cases hk : k = 0 <;> simp [hk, (compElevenBatchAvg_props _).2.2])
  have hw03_eq : ∀ ω, wt 1 ω = alg4Epoch0End (ω (0, 0)) (ω (0, 1)) := fun ω ↦
    (compTrajState_depends_on true 1 100000 (compBSeq 0 ω)
      (fun k ↦ if k = 0 then ω (0, 0) else ω (0, 1)) 3).1 fun k hk ↦ by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [compBSeq]
  have hσ1 : ∫ ω, (81 / 550 : ℝ) ^ 2 * (wt 1 ω) ^ 2 ∂compProdMeasure ≤ (965 : ℝ) ^ 2 := by
    have hint_sq : ∫ ω, (wt 1 ω) ^ 2 ∂compProdMeasure ≤ (550 / 81 * 965 : ℝ) ^ 2 := by
      simp_rw [hw03_eq, integral_two_coords_compEleven (fun i j ↦ (alg4Epoch0End i j) ^ 2) hF_eq]
      simp only [alg4Epoch0End, compTrajState, compElevenAvg, (compElevenBatchAvg_props 0).1.1,
        (compElevenBatchAvg_props 0).1.2, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
        betaFR_def, Real.norm_eq_abs, sq_abs]; norm_num
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hint_sq (by positivity)).trans_eq (by norm_num)
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simp
    · refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))) hσ1
      change ‖TauCeti.finiteSumGrad compElevenGrad (wt 1 ω) -
        (11 / 10 : ℝ) • TauCeti.finiteSumGrad compElevenGrad (wt 1 ω)‖ ^ 2 = _
      simp only [smul_eq_mul, compElevenGrad_finiteSumGrad, compElevenAvg,
        Real.norm_eq_abs, sq_abs]; ring
  · rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · rw [show (fun ω ↦ |‖compTrajD true (11 / 10) 0 0 ω‖ ^ 2 -
          ‖compTrajV true (11 / 10) 0 0 ω‖ ^ 2|) = fun _ ↦ (0 : ℝ) from
        funext fun ω ↦ by simp [compTrajD, compTrajV, compTrajState], integral_zero]; positivity
    · have heq : ∀ ω, |‖compTrajD true (11 / 10) 1 0 ω‖ ^ 2 -
          ‖compTrajV true (11 / 10) 1 0 ω‖ ^ 2| =
          21 * ((81 / 550 : ℝ) ^ 2 * (wt 1 ω) ^ 2) := fun ω ↦ by
        have hsub : ‖compTrajD true (11 / 10) 1 0 ω‖ ^ 2 - ‖compTrajV true (11 / 10) 1 0 ω‖ ^ 2 =
            21 * ((81 / 550 : ℝ) ^ 2 * (wt 1 ω) ^ 2) := by
          simp only [wt, compTrajD, compTrajV, compTrajWTilde, compTrajState, compElevenAvg,
            one_ne_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs]; ring
        rw [hsub, abs_of_nonneg (by positivity)]
      rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_const_mul]
      exact mul_le_mul_of_nonneg_left hσ1 (by norm_num)

private lemma alg4_conj_step_props {e : ℕ}
    (hw0 : ∀ ω, 2627 ≤ compTrajW true (11 / 10) e 0 ω) {k : ℕ}
    (hk : k ∈ switchingConjSteps 3 2) (ω : CompSample) :
    0 < compAlg4Beta e k ω ∧
      ‖compTrajV true (11 / 10) e k ω‖ ^ 2 ≤
        (1 / 5 : ℝ) * ‖compTrajV true (11 / 10) e (k - 2) ω‖ ^ 2 ∧
      |⟪compTrajV true (11 / 10) e k ω, compTrajD true (11 / 10) e (k - 2) ω⟫_ℝ| ≤
        -(1 / 2 : ℝ) *
          ⟪compTrajV true (11 / 10) e (k - 2) ω, compTrajD true (11 / 10) e (k - 2) ω⟫_ℝ := by
  rw [mem_switchingConjSteps] at hk; obtain rfl : k = 2 := by omega
  let c₀ : ℝ := if e = 0 then 1 else 11 / 10
  let s := compTrajState true c₀ (compTrajW true (11 / 10) e 0 ω) (compBSeq e ω)
  have hst := compTrajState_bounds true (c₀ := c₀) (by dsimp [c₀]; split_ifs <;> norm_num)
    (by dsimp [c₀]; split_ifs <;> norm_num) (hw0 ω) (compBSeq e ω)
  have hv0_pos : 0 < (s 0).2.1 := by
    change 0 < compElevenAvg * compTrajW true (11 / 10) e 0 ω; rw [compElevenAvg]; linarith [hw0 ω]
  obtain ⟨hbeta, hv2, hwolfe, _⟩ := compStep_conj_bounds
    (lt_of_lt_of_le (by positivity) (hst.1 2 (by omega)).1)
    (by linarith [(hst.2.1 1 (by omega)).2.1, (hst.1 1 (by omega)).2.1]) hv0_pos
    (by dsimp [c₀]; split_ifs <;> norm_num) (by dsimp [c₀]; split_ifs <;> norm_num)
    (rfl : (s 0).2.2.1 = -c₀ * (s 0).2.1)
  exact ⟨hbeta, hv2, hwolfe⟩

private lemma alg4_witness_bounds :
    (∀ ω, compTrajD true (11 / 10) 1 0 ω ≠ -compTrajV true (11 / 10) 1 0 ω) ∧
    (∀ e < 2, ∀ k ∈ switchingConjSteps 3 2, ∀ ω, 0 < compAlg4Beta e k ω) ∧
    compThm3SharpBound (compTrajW true (11 / 10) 1) (fun _ _ ↦ compEta2) ∧
    compThm3LiteralBound (compTrajW true (11 / 10) 1) (fun _ _ ↦ compEta2) ∧
    compThm4Bound (compTrajWTilde true (11 / 10)) := by
  obtain ⟨hw0_ge, hy, hw, hv0, hv_step, hw_meas, hv_meas, hwTilde_succ, hpt_lt, _⟩ :=
    compTraj_common_props true (by norm_num) le_rfl
  obtain ⟨hσ, hdev⟩ := alg4_epoch1_noise_bounds
  let w := compTrajW true (11 / 10); let v := compTrajV true (11 / 10)
  let d := compTrajD true (11 / 10); let wt := compTrajWTilde true (11 / 10)
  let h : ℕ → CompSample → ℝ := fun e ω ↦
    if e = 0 then TauCeti.finiteSumGrad compElevenGrad (w 0 0 ω)
    else (11 / 10 : ℝ) • TauCeti.finiteSumGrad compElevenGrad (wt 1 ω)
  have hThm3 : Thm3ParamCond 11 10 3 ((3 - 1) / 2) (3 / 2) 1 (2 / 5) := by
    rw [thm3ParamCond_iff]; norm_num
  have hxi : scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (compEta2 : ℝ) < 1 := by
    rw [show (compEta2 : ℝ) = 2 / 5 from rfl, scgXiSt_def]; norm_num
  have hwStar : ∀ x, compElevenPhi x ≠ ⊤ → compTotalObj 0 ≤ compTotalObj x :=
    fun _ hx ↦ compEleven_isMinOn_zero.2 hx
  have hd_conj : ∀ e < 2, ∀ k ∈ switchingConjSteps 3 2, ∀ ω,
      d e k ω = -v e k ω + compAlg4Beta e k ω • d e (k - 2) ω := fun e _ k hk ω ↦ by
    rw [mem_switchingConjSteps] at hk; obtain rfl : k = 2 := by omega
    simp [d, v, compAlg4Beta, compTrajD, compTrajV, compTrajState]
  have hd_nonconj : ∀ e < 2, ∀ k ∈ Finset.Icc 1 3 \ switchingConjSteps 3 2, ∀ ω,
      d e k ω = -v e k ω := fun e _ k hk ω ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Icc, mem_switchingConjSteps] at hk
    rcases (by omega : k = 1 ∨
      k = 3) with rfl | rfl <;> simp [d, v, compTrajD, compTrajV, compTrajState]
  have hβ_fr : ∀ e < 2, ∀ k ∈ switchingConjSteps 3 2, ∀ ω,
      |compAlg4Beta e k ω| ≤ betaFR (v e (k - 2) ω) (v e k ω) :=
    fun _ _ _ _ ω ↦ abs_quarter_betaFR_le _ _
  have hd0 : ∀ e < 2, ∀ ω, d e 0 ω = -h e ω := fun e he ω ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp [h, d, w, wt, compTrajD, compTrajW,
      compTrajWTilde, compTrajState, compElevenGrad_finiteSumGrad]
  have hinit : ∀ e < 2, ∀ ω, -⟪v e 0 ω, d e 0 ω⟫_ℝ ≤ (1 / (1 - (1 / 2 : ℝ))) * ‖v e 0 ω‖ ^ 2 :=
    fun e he ω ↦ by
      rw [hd0 e he ω]; rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · have hv00 : v 0 0 ω = TauCeti.finiteSumGrad compElevenGrad (w 0 0 ω) := hv0 0 he ω
        simp only [h, ↓reduceIte, ← hv00, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖v 0 0 ω‖]
      · have hv10 : v 1 0 ω = TauCeti.finiteSumGrad compElevenGrad (wt 1 ω) := hv0 1 he ω
        simp only [h, one_ne_zero, ↓reduceIte, ← hv10, smul_eq_mul, RCLike.inner_apply,
          conj_trivial,
          Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 1 0 ω)]
  have hd_ne : ∀ ω, d 1 0 ω ≠ -v 1 0 ω := fun ω heq ↦ by
    have h1 : (81 / 55 : ℝ) * 2627 ≤ v 1 0 ω := by
      change (81 / 55 : ℝ) * 2627 ≤ compElevenAvg * w 1 0 ω
      rw [compElevenAvg]; linarith [hw0_ge 1 (by omega) ω]
    simp only [d, v, compTrajD, compTrajV, compTrajState, one_ne_zero, ↓reduceIte] at h1 heq
    linarith
  let mp := compProd_memLp; let itg := compProd_integrable
  have hthm3_sharp : compThm3SharpBound (w 1) (fun _ _ ↦ compEta2) :=
    theorem3_alg4_sharp (μ := compProdMeasure) (ℱ := compFiltration 1) (t := 2) (η₁ := 2 / 5)
      (c₂ := 1 / 2) (α := 3) (βHat := 1 / 5) (η₂ := 2 / 5) (τ := 21) (σ := 965) (wStar := 0)
      (d := d 1) (η := fun _ _ ↦ compEta2) (β := compAlg4Beta 1) (h := h 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hasAvgSmoothGrad_compEleven
      compElevenPhi_proper compElevenPhi_lsc convex_epigraph_abs_witness hwStar
      compEleven_isMinOn_zero.1 zero_lt_one le_rfl (by norm_num) (fun _ _ _ ↦ le_rfl)
      (by norm_num) (by norm_num) (by rw [phiAux_def]; norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by simp [compElevenPhi]) (hy 1 (by omega)) (hw 1 (by omega)) (hv0 1 (by omega))
      (hv_step 1 (by omega)) (hd_conj 1 (by omega)) (hd_nonconj 1 (by omega)) (hβ_fr 1 (by omega))
      (fun k hk ω ↦ (alg4_conj_step_props (hw0_ge 1 (by omega)) hk ω).2.1)
      (fun k hk ω ↦ (alg4_conj_step_props (hw0_ge 1 (by omega)) hk ω).2.2)
      (fun j hj ↦ isUniformMiniBatchGiven_compBatch 1 (by omega) j hj) (hw_meas 1 (by omega))
      (hv_meas 1 (by omega)) (mp _) (fun _ _ ↦ mp _) (itg _) (itg _) (fun _ _ ↦ itg _)
      (fun _ _ _ ↦ le_rfl) hThm3 (hd0 1 (by omega)) (hinit 1 (by omega)) (hσ 1 (by omega))
      (hdev 1 (by omega)) (mp _) (fun _ _ ↦ itg _)
  have hthm3_lit : compThm3LiteralBound (w 1) (fun _ _ ↦ compEta2) := by
    have hgap_nn : 0 ≤ ∫ ω, (compTotalObj (w 1 0 ω) - compTotalObj 0) ∂compProdMeasure :=
      integral_nonneg fun ω ↦ sub_nonneg.2 (hwStar (w 1 0 ω) (by simp [compElevenPhi]))
    have hcoeff_le : 1 / (((3 : ℝ) + 1) * 1 * (2 / 5 : ℝ) ^ 2) ≤ (scgXiSt 3 ((3 - 1) / 2) 3
        (1 / 5) (2 / 5) (2 / 5) * (1 - (1 / 5 : ℝ)) ^ 2) / (1 * (1 + 2 * (2 / 5 : ℝ) ^ 2) *
        (1 / 5 : ℝ) ^ 2 * (1 - (1 / 5 : ℝ) ^ ((3 - 1) / 2)) ^ 2) := by rw [scgXiSt_def]; norm_num
    have hnoise_le : (scgCSt ((3 - 1) / 2) 3 (1 / 5) 21 965 / 2) * scgXiSt 3 ((3 - 1) / 2) 3
        (1 / 5) (2 / 5) (2 / 5) ≤ scgCSt ((3 - 1) / 2) 3 (1 / 5) 21 965 *
        scgXiSt 3 ((3 - 1) / 2) 3 (1 / 5) (2 / 5) (2 / 5) := by
          rw [scgCSt_def, scgXiSt_def]; norm_num
    linarith [hthm3_sharp, mul_le_mul_of_nonneg_right hcoeff_le hgap_nn]
  have hthm4 : compThm4Bound wt :=
    theorem4_repaired_of_grad_le_gradMapping (μ := compProdMeasure) (t := 2) (η₁ := 2 / 5)
      (c₂ := 1 / 2) (α := 3) (βHat := 1 / 5) (τ := 21) (σ := 965) (η₂ := compEta2) (wStar := 0)
      (d := d) (η := fun _ _ _ ↦ compEta2) (β := compAlg4Beta) (h := h)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hasAvgSmoothGrad_compEleven
      zero_lt_one le_rfl (by norm_num) hThm3 (by norm_num) (by norm_num)
      (by rw [phiAux_def]; norm_num) (by norm_num) (by norm_num) hxi (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) hw hv0 hv_step hd0 hd_conj hd_nonconj
      hβ_fr (fun e he k hk ω ↦ (alg4_conj_step_props (hw0_ge e he) hk ω).2.1)
      (fun e he k hk ω ↦ (alg4_conj_step_props (hw0_ge e he) hk ω).2.2) hinit hσ hdev
      isUniformMiniBatchGiven_compBatch hw_meas hv_meas (fun _ _ ↦ mp _) (fun _ _ _ _ ↦ mp _)
      (fun _ _ ↦ mp _) (fun _ _ _ _ ↦ itg _) compElevenPhi_proper compElevenPhi_lsc
      convex_epigraph_abs_witness hwStar compEleven_isMinOn_zero.1 hwTilde_succ
      (fun k hk1 _ ↦ by
        have hk' : k = 1 := by omega
        subst hk'; exact integral_mono (itg _) (itg _) fun ω ↦ (hpt_lt ω).le)
      (fun _ _ _ ↦ by simp [compElevenPhi]) hy (fun _ _ ↦ itg _) (fun _ _ ↦ itg _)
      (fun _ _ _ _ ↦ itg _)
  exact ⟨hd_ne, fun e he k hk ω ↦ (alg4_conj_step_props (hw0_ge e he) hk ω).1,
    hthm3_sharp, hthm3_lit, hthm4⟩

/-- Non-degenerate, genuinely stochastic (`b = 10 < n = 11`), multi-epoch (`s = 2`, `m = 3`)
nonzero nonsmooth composite (`φ(w) = |w| ≠ 0`, `w₀ = 100000 ≠ 0 = wStar`) joint witness for
`Algorithm 2` (`theorem2_alg2_of_grad_le_gradMapping`) and `Algorithm 4` (`theorem3_alg4_sharp`,
literal `theorem3_alg4`, and `theorem4_repaired_of_grad_le_gradMapping`) with strict
intermediate-epoch comparison `‖∇f(w̃₁ ω)‖² < ‖G_{2/5}(w̃₁ ω)‖²` across all paths. -/
theorem composite_alg2_and_alg4_joint_witness :
    let v2 := compTrajV false 1; let wTilde2 := compTrajWTilde false 1
    let w4 := compTrajW true (11 / 10); let v4 := compTrajV true (11 / 10)
    let d4 := compTrajD true (11 / 10); let wTilde4 := compTrajWTilde true (11 / 10)
    HasAvgSmoothGrad (3 / 2) compElevenObj compElevenGrad ∧ compElevenPhi ≠ 0 ∧
    compElevenObj 0 ≠ compElevenObj 1 ∧
    (compElevenPhi 0 ≠ ⊤ ∧ IsMinOn compTotalObj {x | compElevenPhi x ≠ ⊤} 0) ∧
    (∀ ω, wTilde2 0 ω ≠ 0) ∧
    (∀ e < 2, ∀ k ∈ Finset.Icc 1 3, ∀ ω, 0 < compAlg2Beta e k ω) ∧
    v2 0 1 (fun _ ↦ 0) ≠ v2 0 1 (fun _ ↦ 1) ∧
    (∀ ω, ‖TauCeti.finiteSumGrad compElevenGrad (wTilde2 1 ω)‖ ^ 2 <
      ‖compGradMap compEta2 (wTilde2 1 ω)‖ ^ 2) ∧
    compThm2Bound wTilde2 ∧ (0 : ℝ) < 965 ∧ (∀ ω, wTilde4 0 ω ≠ 0) ∧
    (∀ ω, d4 1 0 ω ≠ -v4 1 0 ω) ∧
    (∀ e < 2, ∀ k ∈ switchingConjSteps 3 2, ∀ ω, 0 < compAlg4Beta e k ω) ∧
    v4 0 1 (fun _ ↦ 0) ≠ v4 0 1 (fun _ ↦ 1) ∧
    (∀ ω, ‖TauCeti.finiteSumGrad compElevenGrad (wTilde4 1 ω)‖ ^ 2 <
      ‖compGradMap compEta2 (wTilde4 1 ω)‖ ^ 2) ∧
    compThm3SharpBound (w4 1) (fun _ _ ↦ compEta2) ∧
    compThm3LiteralBound (w4 1) (fun _ _ ↦ compEta2) ∧ compThm4Bound wTilde4 := by
  dsimp only
  have h2 := compTraj_common_props false le_rfl (by norm_num)
  have h4 := compTraj_common_props true (by norm_num) le_rfl
  obtain ⟨h2_β, h2_thm2⟩ := alg2_witness_bounds
  obtain ⟨h4_d_ne, h4_β, h4_thm3s, h4_thm3l, h4_thm4⟩ := alg4_witness_bounds
  exact ⟨hasAvgSmoothGrad_compEleven, compElevenPhi_ne_zero, compElevenObj_zero_ne_one,
    compEleven_isMinOn_zero, fun _ ↦ by simp [compTrajWTilde, compTrajInit], h2_β,
    h2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.1, h2_thm2, by norm_num,
    fun _ ↦ by simp [compTrajWTilde, compTrajInit], h4_d_ne, h4_β,
    h4.2.2.2.2.2.2.2.2.2, h4.2.2.2.2.2.2.2.2.1, h4_thm3s, h4_thm3l, h4_thm4⟩

end Alg2AndAlg4Witnesses

end Papers.arxiv_2310_13251
