module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10758.Auxiliary
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Robust.Contamination
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adversarial Contamination Minimax Lower Bounds in Mahalanobis Distance

Formalizes Section 6.2 (`content/lower_bound.tex:106-201`), `thm:lb_rob_breakdown_afeq`
(`content/intro.tex:48-58`), and `thm:lb_rob_quant_afeq` (`content/intro.tex:60-70`) for
*Statistical Barriers to Affine-equivariant Estimation* (`arXiv:2310.10758v1`), including the
counterexample (`paper_rob_quant_huber_counterexample`) and repaired weights for Erratum 4.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped RealInnerProductSpace MatrixOrder ENNReal

namespace Papers.arxiv_2310_10758

section RademacherCube

private noncomputable def radVec (d : ℕ) (σ : ℝ) (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ if s j then σ else -σ
private noncomputable def finAtomDist {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → ℝ)
    (pt : ι → EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ a : ι, ENNReal.ofReal (w a) • Measure.dirac (pt a)
private lemma isProbabilityMeasure_finAtomDist {ι : Type*} [Fintype ι] {d : ℕ} {w : ι → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (pt : ι → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (finAtomDist w pt) :=
  ⟨by rw [finAtomDist, sum_apply]; simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hw1, ENNReal.ofReal_one]⟩
private lemma memLp_id_two_finAtomDist {ι : Type*} [Fintype ι] {d : ℕ} {w : ι → ℝ}
    (pt : ι → EuclideanSpace ℝ (Fin d)) : MemLp id 2 (finAtomDist w pt) := by
  have hfin : IsFiniteMeasure (finAtomDist w pt) := ⟨by rw [finAtomDist, sum_apply]; simp⟩
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ¬‖id x‖ ≤ ∑ a : ι, ‖pt a‖} :=
    (measurableSet_le measurable_norm measurable_const).compl
  refine MemLp.of_bound aestronglyMeasurable_id (∑ a : ι, ‖pt a‖) (ae_iff.mpr ?_)
  rw [finAtomDist, sum_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
  simp [Finset.single_le_sum (fun b _ ↦ norm_nonneg (pt b)) (Finset.mem_univ a)]
private lemma integral_finAtomDist {ι : Type*} [Fintype ι] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a)
    (pt : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ z, f z ∂finAtomDist w pt = ∑ a : ι, w a • f (pt a) := by
  rw [finAtomDist, integral_finsetSum_measure
    (fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw a), integral_dirac]
private lemma memLp_coord {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : MemLp id 2 ν) (j : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) 2 ν := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hν.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
private def flipOn {d : ℕ} (p : Fin d → Bool) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun s j := xor (p j) (s j); invFun s j := xor (p j) (s j)
  left_inv s := funext fun j ↦ by cases hp : p j <;> cases hs : s j <;> simp [hp, hs]
  right_inv s := funext fun j ↦ by cases hp : p j <;> cases hs : s j <;> simp [hp, hs]
private lemma sum_eq_zero_of_flip {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {d : ℕ} (p : Fin d → Bool) (f : (Fin d → Bool) → E)
    (hf : ∀ s, f (flipOn p s) = -f s) : ∑ s, f s = 0 := by
  have hneg : ∑ s, f s = -∑ s, f s := (Fintype.sum_equiv (flipOn p) _ _ fun _ ↦ rfl).symm.trans
    ((Finset.sum_congr rfl fun s _ ↦ hf s).trans (Finset.sum_neg_distrib _))
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg :
    (2 : ℝ) • ∑ s, f s = 0)).resolve_left (by norm_num)

/-- Uniform distribution on `{±σ}^d ⊆ ℝ^d` (`Unif({±1}^d)` scaled by `σ`). -/
noncomputable def rademacherCubeDist (d : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal ((2 : ℝ) ^ d)⁻¹ •
    ∑ s : Fin d → Bool, Measure.dirac (WithLp.toLp 2 fun j ↦ if s j then σ else -σ)
/-- Definitional unfolding lemma for `rademacherCubeDist`. -/
theorem rademacherCubeDist_def (d : ℕ) (σ : ℝ) :
    rademacherCubeDist d σ = ENNReal.ofReal ((2 : ℝ) ^ d)⁻¹ •
      ∑ s : Fin d → Bool, Measure.dirac (WithLp.toLp 2 fun j ↦ if s j then σ else -σ) := by rfl
private lemma rademacherCubeDist_eq_finAtomDist (d : ℕ) (σ : ℝ) :
    rademacherCubeDist d σ = finAtomDist (fun _ : Fin d → Bool ↦ ((2 : ℝ) ^ d)⁻¹) (radVec d σ) :=
  by rw [rademacherCubeDist_def, finAtomDist, Finset.smul_sum]; rfl
/-- `rademacherCubeDist d σ` is a probability measure for all `d : ℕ` and `σ : ℝ`. -/
theorem isProbabilityMeasure_rademacherCubeDist (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rademacherCubeDist d σ) := by
  rw [rademacherCubeDist_eq_finAtomDist]
  refine isProbabilityMeasure_finAtomDist (fun _ ↦ by positivity) ?_ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)
/-- `rademacherCubeDist d σ` has finite second moment (`MemLp id 2`). -/
theorem memLp_id_two_rademacherCubeDist (d : ℕ) (σ : ℝ) :
    MemLp id 2 (rademacherCubeDist d σ) :=
  rademacherCubeDist_eq_finAtomDist d σ ▸ memLp_id_two_finAtomDist _
/-- Expectation of an arbitrary vector-valued function under `rademacherCubeDist d σ`. -/
theorem integral_rademacherCubeDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ z, f z ∂rademacherCubeDist d σ =
      ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool, f (WithLp.toLp 2 fun j ↦ if s j then σ else -σ) := by
  rw [rademacherCubeDist_eq_finAtomDist, integral_finAtomDist (fun _ ↦ by positivity),
    Finset.smul_sum]; rfl
/-- `rademacherCubeDist d σ` is centered (`∫ z, z = 0`). -/
theorem integral_id_rademacherCubeDist (d : ℕ) (σ : ℝ) :
    ∫ z, z ∂rademacherCubeDist d σ = 0 := by
  rw [integral_rademacherCubeDist]
  have hsum := sum_eq_zero_of_flip (fun _ : Fin d ↦ true) (radVec d σ) fun s ↦ by
    ext j; by_cases h : s j = true <;> simp [radVec, flipOn, h]
  change ((2 : ℝ) ^ d)⁻¹ • ∑ s, radVec d σ s = 0; rw [hsum, smul_zero]
/-- Covariance matrix of `rademacherCubeDist d σ` equals `σ^2 • 1`. -/
theorem covMatrix_rademacherCubeDist (d : ℕ) (σ : ℝ) :
    TauCeti.covMatrix (rademacherCubeDist d σ) = σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ
  have hc := memLp_coord (memLp_id_two_rademacherCubeDist d σ)
  have h0 (j : Fin d) : ∫ z : EuclideanSpace ℝ (Fin d), z j ∂rademacherCubeDist d σ = 0 := by
    rw [← eval_integral_piLp (q := 2) (fun k ↦ (hc k).integrable one_le_two) j,
      integral_id_rademacherCubeDist, PiLp.zero_apply]
  ext r s; rw [TauCeti.covMatrix_apply, covariance_eq_sub (hc r) (hc s), h0 r, h0 s, mul_zero,
    sub_zero]; change ∫ z, z r * z s ∂rademacherCubeDist d σ = _
  rw [integral_rademacherCubeDist, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; have hsq (c : Fin d → Bool) : radVec d σ c r * radVec d σ c r = σ ^ 2 := by
      by_cases h : c r = true <;> simp [radVec, h, sq]
    change ((2 : ℝ) ^ d)⁻¹ * ∑ c, radVec d σ c r * radVec d σ c r = _
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ite_true, mul_one,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0), one_mul]
  · simp only [hrs, ite_false, mul_zero]
    have hsum := sum_eq_zero_of_flip (fun j : Fin d ↦ decide (j = r))
      (fun c ↦ radVec d σ c r * radVec d σ c s) fun c ↦ by
        by_cases h1 : c r = true <;> by_cases h2 : c s = true <;>
          simp [radVec, flipOn, Ne.symm hrs, h1, h2, neg_mul]
    change ((2 : ℝ) ^ d)⁻¹ * ∑ c, radVec d σ c r * radVec d σ c s = 0; rw [hsum, mul_zero]
/-- Convolution of `μ` with `rademacherCubeDist d σ` (`X + σ Z`, `X ~ μ`, `Z ~ Unif({±1}^d)`). -/
noncomputable def addRademacherCube (d : ℕ) (σ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ.prod (rademacherCubeDist d σ)).map (fun p ↦ p.1 + p.2)
/-- Definitional unfolding lemma for `addRademacherCube`. -/
theorem addRademacherCube_def (d : ℕ) (σ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    addRademacherCube d σ μ = (μ.prod (rademacherCubeDist d σ)).map (fun p ↦ p.1 + p.2) := by rfl
/-- `addRademacherCube d σ` distributes over nonnegative linear combinations of finite measures. -/
theorem addRademacherCube_smul_add_smul {d : ℕ} (σ a b : ℝ)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    addRademacherCube d σ (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) =
      ENNReal.ofReal a • addRademacherCube d σ μ₁ +
        ENNReal.ofReal b • addRademacherCube d σ μ₂ := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ
  have h1 : IsFiniteMeasure (ENNReal.ofReal a • μ₁) := ⟨ENNReal.mul_lt_top (by simp) (by simp)⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal b • μ₂) := ⟨ENNReal.mul_lt_top (by simp) (by simp)⟩
  have ha : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) :=
    continuous_add.measurable
  rw [addRademacherCube_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ ha, Measure.map_smul _ ha.aemeasurable, Measure.map_smul _ ha.aemeasurable]
  rfl
/-- `addRademacherCube d σ μ` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_addRademacherCube {d : ℕ} (σ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (addRademacherCube d σ μ) := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ; rw [addRademacherCube_def]
  exact (Measure.isProbabilityMeasure_map_iff continuous_add.measurable.aemeasurable).mpr
    inferInstance
/-- `addRademacherCube d σ μ` preserves `MemLp id 2` for probability measures `μ`. -/
theorem memLp_id_two_addRademacherCube {d : ℕ} (σ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    MemLp id 2 (addRademacherCube d σ μ) := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ
  rw [addRademacherCube_def, memLp_map_measure_iff aestronglyMeasurable_id
    continuous_add.measurable.aemeasurable]
  exact (hμ.comp_measurePreserving measurePreserving_fst).add
    ((memLp_id_two_rademacherCubeDist d σ).comp_measurePreserving measurePreserving_snd)
/-- `addRademacherCube d σ μ` preserves the mean of any probability measure with `MemLp id 2`. -/
theorem integral_id_addRademacherCube {d : ℕ} (σ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ z, z ∂addRademacherCube d σ μ = ∫ z, z ∂μ := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ; let μp := μ.prod (rademacherCubeDist d σ)
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1) μp :=
    (hμ.comp_measurePreserving measurePreserving_fst).integrable one_le_two
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2) μp :=
    ((memLp_id_two_rademacherCubeDist d σ).comp_measurePreserving
      measurePreserving_snd).integrable one_le_two
  have hfst := (integral_map (μ := μp) measurable_fst.aemeasurable aestronglyMeasurable_id).symm
  rw [(measurePreserving_fst (μ := μ) (ν := rademacherCubeDist d σ)).map_eq] at hfst
  have hsnd := (integral_map (μ := μp) measurable_snd.aemeasurable aestronglyMeasurable_id).symm
  rw [(measurePreserving_snd (μ := μ) (ν := rademacherCubeDist d σ)).map_eq] at hsnd
  change ∫ z, id z ∂addRademacherCube d σ μ = ∫ z, id z ∂μ
  rw [addRademacherCube_def, integral_map continuous_add.measurable.aemeasurable
    aestronglyMeasurable_id]; change ∫ p, p.1 + p.2 ∂μp = _
  rw [integral_add h1 h2, show ∫ p, p.1 ∂μp = ∫ z, id z ∂μ from hfst,
    show ∫ p, p.2 ∂μp = ∫ z, id z ∂rademacherCubeDist d σ from hsnd,
    show ∫ z, id z ∂rademacherCubeDist d σ = 0 from integral_id_rademacherCubeDist d σ, add_zero]
/-- `addRademacherCube d σ μ` adds `σ^2 • 1` to `TauCeti.covMatrix μ`. -/
theorem covMatrix_addRademacherCube {d : ℕ} (σ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix (addRademacherCube d σ μ) =
      TauCeti.covMatrix μ + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ
  have hν := memLp_id_two_rademacherCubeDist d σ; let μp := μ.prod (rademacherCubeDist d σ)
  let X (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ := z k
  ext r s; rw [TauCeti.covMatrix_apply, addRademacherCube_def, covariance_map
    (PiLp.continuous_apply 2 _ r).aestronglyMeasurable
    (PiLp.continuous_apply 2 _ s).aestronglyMeasurable continuous_add.measurable.aemeasurable]
  change cov[X r ∘ Prod.fst + X r ∘ Prod.snd, X s ∘ Prod.fst + X s ∘ Prod.snd; μp] = _
  have hcm {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
      {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hf : MeasurePreserving f μp ν) (hfm : Measurable f) :
      cov[X r ∘ f, X s ∘ f; μp] = TauCeti.covMatrix ν r s := by
    have h := covariance_map (μ := μp) (X := X r) (Y := X s)
      (PiLp.continuous_apply 2 _ r).aestronglyMeasurable
      (PiLp.continuous_apply 2 _ s).aestronglyMeasurable hfm.aemeasurable
    rw [hf.map_eq, ← TauCeti.covMatrix_apply] at h; exact h.symm
  have hpf := measurePreserving_fst (μ := μ) (ν := rademacherCubeDist d σ)
  have hps := measurePreserving_snd (μ := μ) (ν := rademacherCubeDist d σ)
  have hL1 := (memLp_coord hμ r).comp_measurePreserving hpf
  have hL2 := (memLp_coord hν r).comp_measurePreserving hps
  have hR1 := (memLp_coord hμ s).comp_measurePreserving hpf
  have hR2 := (memLp_coord hν s).comp_measurePreserving hps
  rw [covariance_add_left hL1 hL2 (hR1.add hR2), covariance_add_right hL1 hR1 hR2,
    covariance_add_right hL2 hR1 hR2, show cov[X r ∘ Prod.fst, X s ∘ Prod.snd; μp] = 0 from
      covariance_fst_snd_prod (memLp_coord hμ r) (memLp_coord hν s),
    show cov[X r ∘ Prod.snd, X s ∘ Prod.fst; μp] = 0 from by
      rw [covariance_comm]; exact covariance_fst_snd_prod (memLp_coord hμ s) (memLp_coord hν r),
    hcm hpf measurable_fst, (hcm hps measurable_snd).trans (by rw [covMatrix_rademacherCubeDist]),
    add_zero, zero_add, Matrix.add_apply]
/-- Adding nonzero Rademacher cube noise makes the covariance matrix strictly positive definite. -/
theorem posDef_covMatrix_addRademacherCube {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    (TauCeti.covMatrix (addRademacherCube d σ μ)).PosDef := by
  rw [covMatrix_addRademacherCube σ hμ]
  refine Matrix.PosDef.posSemidef_add (TauCeti.posSemidef_covMatrix μ hμ) ?_
  rw [show σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ : Fin d ↦ σ ^ 2) by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]]
  exact Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_ne_zero hσ
/-- Directional variance identity under `addRademacherCube d σ μ`. -/
theorem inner_covMatrix_addRademacherCube {d : ℕ} (σ : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (TauCeti.covMatrix (addRademacherCube d σ μ)).toEuclideanLin v⟫ =
      Var[fun z ↦ ⟪v, z⟫; μ] + σ ^ 2 * ‖v‖ ^ 2 := by
  rw [covMatrix_addRademacherCube σ hμ]
  have hlin : (TauCeti.covMatrix μ + σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v =
      (TauCeti.covMatrix μ).toEuclideanLin v + σ ^ 2 • v := by
    ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    ← TauCeti.covarianceBilin_eq_covMatrix μ hμ v v, ProbabilityTheory.covarianceBilin_self hμ v]

end RademacherCube

section FiniteAtomHelpers

private noncomputable def basisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)
private noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)
private lemma basisVec_ne_zero {d : ℕ} (i : Fin d) : basisVec d i ≠ 0 :=
  fun h ↦ by simpa [basisVec] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h
private lemma onesVec_ne_zero {d : ℕ} (hd : 0 < d) : onesVec d ≠ 0 :=
  fun h ↦ by simpa [onesVec] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
private lemma inner_basisVec_basisVec {d : ℕ} (i j : Fin d) :
    ⟪basisVec d i, basisVec d j⟫ = if j = i then 1 else 0 := by
  rw [basisVec, basisVec, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single, eq_comm]
private lemma inner_basisVec_left {d : ℕ} (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪basisVec d i, z⟫ = z i := by simp [basisVec, EuclideanSpace.inner_single_left]
private lemma inner_onesVec_left {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ⟪onesVec d, z⟫ = ∑ j : Fin d, z j := by simp [onesVec, PiLp.inner_apply]
private lemma norm_sq_basisVec {d : ℕ} (i : Fin d) : ‖basisVec d i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_basisVec_basisVec]; simp
private lemma norm_sq_onesVec (d : ℕ) : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_onesVec_left]; simp [onesVec]
private lemma finAtomDist_addRademacherCube_props {ι : Type*} [Fintype ι] {d : ℕ} {σ : ℝ}
    (hσ : σ ≠ 0) {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (pt : ι → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (addRademacherCube d σ (finAtomDist w pt)) ∧
      MemLp id 2 (addRademacherCube d σ (finAtomDist w pt)) ∧
      (TauCeti.covMatrix (addRademacherCube d σ (finAtomDist w pt))).PosDef :=
  have hp := isProbabilityMeasure_finAtomDist hw hw1 pt
  have hm := memLp_id_two_finAtomDist (w := w) pt
  ⟨@isProbabilityMeasure_addRademacherCube d σ _ hp, @memLp_id_two_addRademacherCube d σ _ hp hm,
    @posDef_covMatrix_addRademacherCube d σ hσ _ hp hm⟩
private lemma mahalanobis_finAtom_proj_lt {ι : Type*} [Fintype ι] {d : ℕ} {σ r : ℝ}
    (hσ : σ ≠ 0) {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (pt : ι → EuclideanSpace ℝ (Fin d)) {v μ_val : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (hnot : ¬ r ≤ ProbabilityTheory.mahalanobisDist
      (TauCeti.covMatrix (addRademacherCube d σ (finAtomDist w pt)))
      (∫ z, z ∂addRademacherCube d σ (finAtomDist w pt)) μ_val) :
    |⟪v, μ_val⟫ - ∑ a, w a * ⟪v, pt a⟫| < r * Real.sqrt
      ((∑ a, w a * ⟪v, pt a⟫ ^ 2) - (∑ a, w a * ⟪v, pt a⟫) ^ 2 + σ ^ 2 * ‖v‖ ^ 2) := by
  let μ' := addRademacherCube d σ (finAtomDist w pt)
  have hp := isProbabilityMeasure_finAtomDist hw hw1 pt
  have hm : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫) 2 (finAtomDist w pt) := by
    simpa only [id_eq, innerSL_apply_apply] using
      (memLp_id_two_finAtomDist pt).continuousLinearMap_comp (𝕜 := ℝ) (innerSL ℝ v)
  have hmean : ⟪v, ∫ z, z ∂μ'⟫ = ∑ a, w a * ⟪v, pt a⟫ := by
    rw [integral_id_addRademacherCube σ (memLp_id_two_finAtomDist pt),
      show ∫ z, z ∂finAtomDist w pt = ∫ z, id z ∂finAtomDist w pt from rfl,
      integral_finAtomDist hw pt id, inner_sum]; simp only [id_eq, inner_smul_right]
  have hcov : ⟪v, (TauCeti.covMatrix μ').toEuclideanLin v⟫ =
      (∑ a, w a * ⟪v, pt a⟫ ^ 2) - (∑ a, w a * ⟪v, pt a⟫) ^ 2 + σ ^ 2 * ‖v‖ ^ 2 := by
    rw [inner_covMatrix_addRademacherCube σ (memLp_id_two_finAtomDist pt),
      variance_eq_sub hm, Pi.pow_def]; simp_rw [integral_finAtomDist hw pt, smul_eq_mul]
  have hlow : |⟪v, μ_val⟫ - ⟪v, ∫ z, z ∂μ'⟫| / Real.sqrt ⟪v, (TauCeti.covMatrix μ').toEuclideanLin
      v⟫ ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix μ') (∫ z, z ∂μ') μ_val := by
    simpa [mahalanobisDist_def, real_inner_comm, inner_sub_right] using
      div_sqrt_inner_le_mahalanobisDist (finAtomDist_addRademacherCube_props hσ hw hw1 pt).2.2
        (μ_val - ∫ z, z ∂μ') hv
  have hproj : |⟪v, μ_val⟫ - ∑ a, w a * ⟪v, pt a⟫| /
      Real.sqrt ((∑ a, w a * ⟪v, pt a⟫ ^ 2) - (∑ a, w a * ⟪v, pt a⟫) ^ 2 + σ ^ 2 * ‖v‖ ^ 2) <
      r := by rw [← hcov, ← hmean]; exact lt_of_not_ge fun hge ↦ hnot (hge.trans hlow)
  have hvar : 0 < Var[fun z ↦ ⟪v, z⟫; finAtomDist w pt] + σ ^ 2 * ‖v‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg _ _)
      (mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)))
  rw [← inner_covMatrix_addRademacherCube σ (memLp_id_two_finAtomDist pt) v, hcov] at hvar
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr hvar)).mp hproj
private lemma addRademacherCube_finAtomDist_self_contam {ι : Type*} [Fintype ι] {d : ℕ} (σ : ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (pt : ι → EuclideanSpace ℝ (Fin d)) :
    addRademacherCube d σ (finAtomDist w pt) ∈ ProbabilityTheory.contaminationNeighborhood α
      (addRademacherCube d σ (finAtomDist w pt)) :=
  @self_mem_contaminationNeighborhood (EuclideanSpace ℝ (Fin d)) _ α hα _
    (@isProbabilityMeasure_addRademacherCube d σ _ (isProbabilityMeasure_finAtomDist hw hw1 pt))
private lemma addRademacherCube_finAtomDist_contamination {k d : ℕ} (σ : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {w₀ w₁ : Fin k → ℝ} (hw₀ : ∀ a, 0 ≤ w₀ a)
    (hw₀1 : ∑ a, w₀ a = 1) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₁1 : ∑ a, w₁ a = 1)
    (pt : Fin k → EuclideanSpace ℝ (Fin d)) (j : Fin k) (hj : w₀ j = (1 - α) * w₁ j + α)
    (hrest : ∀ a, a ≠ j → w₀ a = (1 - α) * w₁ a) :
    addRademacherCube d σ (finAtomDist w₀ pt) ∈ ProbabilityTheory.contaminationNeighborhood α
      (addRademacherCube d σ (finAtomDist w₁ pt)) := by
  have hp0 := isProbabilityMeasure_finAtomDist hw₀ hw₀1 pt
  have hp1 := isProbabilityMeasure_finAtomDist hw₁ hw₁1 pt
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hbase : finAtomDist w₀ pt =
      ENNReal.ofReal (1 - α) • finAtomDist w₁ pt + ENNReal.ofReal α • Measure.dirac (pt j) := by
    ext S _; rw [finAtomDist, finAtomDist, add_apply, smul_apply, smul_apply, sum_apply, sum_apply]
    have hdir : ENNReal.ofReal α * Measure.dirac (pt j) S =
        ∑ a : Fin k, if a = j then ENNReal.ofReal α * Measure.dirac (pt a) S else 0 := by
      rw [Finset.sum_ite_eq']; simp
    rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, hdir, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; simp only [smul_apply, smul_eq_mul]
    by_cases ha : a = j
    · subst ha; simp only [ite_true]; rw [← mul_assoc, ← ENNReal.ofReal_mul h1α, ← add_mul,
        ← ENNReal.ofReal_add (mul_nonneg h1α (hw₁ a)) hα0, ← hj]
    · simp only [ha, ite_false, add_zero]; rw [← mul_assoc, ← ENNReal.ofReal_mul h1α, ← hrest a ha]
  rw [ProbabilityTheory.mem_contaminationNeighborhood_iff]
  refine ⟨isProbabilityMeasure_addRademacherCube _ _,
    addRademacherCube d σ (Measure.dirac (pt j)), isProbabilityMeasure_addRademacherCube _ _, ?_⟩
  rw [hbase, addRademacherCube_smul_add_smul]
private lemma addRademacherCube_finAtomDist_apply {k d : ℕ} (σ : ℝ) {w : Fin k → ℝ}
    (pt : Fin k → EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    addRademacherCube d σ (finAtomDist w pt) S =
      ∑ a : Fin k, ENNReal.ofReal (w a) * rademacherCubeDist d σ ((fun z ↦ pt a + z) ⁻¹' S) := by
  have hp := isProbabilityMeasure_rademacherCubeDist d σ
  have hsum_prod : (finAtomDist w pt).prod (rademacherCubeDist d σ) =
      ∑ a : Fin k, (ENNReal.ofReal (w a) • Measure.dirac (pt a)).prod (rademacherCubeDist d σ) := by
    rw [finAtomDist]; induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : IsFiniteMeasure (∑ b ∈ s, ENNReal.ofReal (w b) • Measure.dirac (pt b)) :=
        ⟨by rw [sum_apply]; simp⟩
      have h2 : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac (pt a)) := ⟨by simp⟩
      rw [Finset.sum_insert ha, Measure.add_prod, Finset.sum_insert ha, ih]
  rw [addRademacherCube_def, Measure.map_apply continuous_add.measurable hS, hsum_prod, sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.prod_smul_left, smul_apply, smul_eq_mul, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (continuous_add.measurable hS)]; rfl
private lemma rademacherCubeDist_preimage_eq {d : ℕ} (σ : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (b : Bool)
    (hb : ∀ s : Fin d → Bool, (if b then radVec d σ s ∈ S else radVec d σ s ∉ S)) :
    rademacherCubeDist d σ S = if b then 1 else 0 := by
  rw [rademacherCubeDist_def, smul_apply, smul_eq_mul, sum_apply]
  cases b
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ ↦ ?_)
    change (Measure.dirac (radVec d σ s)) S = 0
    rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem (by simpa using hb s)]
  · have h1 (s : Fin d → Bool) : Measure.dirac (radVec d σ s) S = 1 := by
      rw [Measure.dirac_apply' _ hS, Set.indicator_of_mem (by simpa using hb s) 1, Pi.one_apply]
    simp only [radVec] at h1
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, ite_true]
    rw [show ((2 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ d) by norm_cast,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
private lemma finiteAtomFamily_lowerBound {κ ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (D : κ → Measure (EuclideanSpace ℝ (Fin d))) (idx₀ : κ) (cover : ι → κ) {α r : ℝ}
    (hcard : (Fintype.card ι : ℝ) * (1 / ((d : ℝ) + 1)) ≤ 1)
    (hprops : ∀ k, IsProbabilityMeasure (D k) ∧ MemLp id 2 (D k) ∧
      (TauCeti.covMatrix (D k)).PosDef ∧
      D idx₀ ∈ ProbabilityTheory.contaminationNeighborhood α (D k))
    (hcov : ∀ μ_val : EuclideanSpace ℝ (Fin d), ∃ j : ι, r ≤ ProbabilityTheory.mahalanobisDist
      (TauCeti.covMatrix (D (cover j))) (∫ z, z ∂D (cover j)) μ_val) :
    ∃ (𝒟 : Set (Measure (EuclideanSpace ℝ (Fin d))))
      (D₀ : Measure (EuclideanSpace ℝ (Fin d))), D₀ ∈ 𝒟 ∧
      (∀ M ∈ 𝒟, IsProbabilityMeasure M ∧ MemLp id 2 M ∧ (TauCeti.covMatrix M).PosDef ∧
        D₀ ∈ ProbabilityTheory.contaminationNeighborhood α M) ∧
      ∀ (n : ℕ) (μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
        ∃ M ∈ 𝒟, 1 / ((d : ℝ) + 1) ≤ (Measure.pi fun _ : Fin n ↦ D₀).real
          {X | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix M)
            (∫ z, z ∂M) (μ_hat X)} := by
  have hprob0 : IsProbabilityMeasure (D idx₀) := (hprops idx₀).1
  refine ⟨Set.range D, D idx₀, ⟨idx₀, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hprops k, fun n μ_hat ↦ ?_⟩
  let P := Measure.pi fun _ : Fin n ↦ D idx₀
  let F (j : ι) : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {X | r ≤
    ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (D (cover j)))
      (∫ z, z ∂D (cover j)) (μ_hat X)}
  by_contra hnot; push Not at hnot
  have hlt : ∑ j : ι, P.real (F j) < 1 :=
    (Finset.sum_lt_sum (fun j _ ↦ (hnot (D (cover j)) ⟨cover j, rfl⟩).le)
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hnot _ ⟨cover _, rfl⟩⟩).trans_le
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hcard)
  have hU : (⋃ j : ι, F j) = Set.univ := by ext X; simp [F, hcov (μ_hat X)]
  have h1 : (P Set.univ).toReal ≤ (∑ j : ι, P (F j)).toReal :=
    ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P (F j))
      (by rw [← hU]; exact (measure_iUnion_le F).trans_eq (tsum_fintype _))
  rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P (F j))] at h1
  simp only [measureReal_def] at hlt; linarith [show (P Set.univ).toReal = 1 by simp]
private lemma one_sub_d_mul_eta_pos {d : ℕ} (hd : 0 < d) {η : ℝ}
    (hη1 : η < 1 / ((d : ℝ) + 1)) : 0 < 1 - (d : ℝ) * η := by
  have h1 : (d : ℝ) * η < (d : ℝ) / ((d : ℝ) + 1) := by
    simpa only [mul_one_div] using mul_lt_mul_of_pos_left hη1 (Nat.cast_pos.mpr hd)
  have h2 : (d : ℝ) / ((d : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith
private lemma eta_lt_one {d : ℕ} (hd : 0 < d) {η : ℝ} (hη1 : η < 1 / ((d : ℝ) + 1)) : η < 1 :=
  hη1.trans (by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)])

end FiniteAtomHelpers

section BreakdownLowerBound

private noncomputable def bdAtom (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.snoc (basisVec d) 0
private noncomputable def bdWeight (d : ℕ) (idx : Option (Fin (d + 1))) : Fin (d + 1) → ℝ :=
  match idx with | none => fun _ ↦ 1 / ((d : ℝ) + 1) | some k => fun a ↦ if a = k then 0 else 1 / d
private lemma bdWeight_nonneg {d : ℕ} (idx : Option (Fin (d + 1))) (a : Fin (d + 1)) :
    0 ≤ bdWeight d idx a := by
  rcases idx with _ | k <;> dsimp [bdWeight] <;> [positivity; (split_ifs <;> positivity)]
private lemma sum_bdWeight_eq_one {d : ℕ} (hd : 0 < d) (idx : Option (Fin (d + 1))) :
    ∑ a : Fin (d + 1), bdWeight d idx a = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rcases idx with _ | k
  · simp [bdWeight, Finset.sum_const, nsmul_eq_mul]; field_simp
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Finset.sum_congr rfl
      (g := fun _ ↦ 1 / (d : ℝ)) (fun a ha ↦ by simp [bdWeight, (Finset.mem_erase.mp ha).1]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]; simp [bdWeight, hd0]

/-- Unconvolved discrete base distributions `D̃_0, ..., D̃_{d+1}` supported on
`{0, e_1, ..., e_d}` (`content/lower_bound.tex:110-117`). -/
noncomputable def breakdownBaseDist (d : ℕ) (idx : Option (Fin (d + 1))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  match idx with
  | none => ENNReal.ofReal (1 / ((d : ℝ) + 1)) • Measure.dirac 0 + ∑ j : Fin d,
      ENNReal.ofReal (1 / ((d : ℝ) + 1)) • Measure.dirac (EuclideanSpace.single j (1 : ℝ))
  | some k => Fin.lastCases (∑ j : Fin d, ENNReal.ofReal (1 / (d : ℝ)) •
      Measure.dirac (EuclideanSpace.single j (1 : ℝ))) (fun i ↦ ENNReal.ofReal (1 / (d : ℝ)) •
        Measure.dirac 0 + ∑ j : Fin d, ENNReal.ofReal (if j = i then 0 else 1 / (d : ℝ)) •
          Measure.dirac (EuclideanSpace.single j (1 : ℝ))) k
/-- Definitional unfolding lemma for `breakdownBaseDist`. -/
theorem breakdownBaseDist_def (d : ℕ) (idx : Option (Fin (d + 1))) :
    breakdownBaseDist d idx = match idx with
      | none => ENNReal.ofReal (1 / ((d : ℝ) + 1)) • Measure.dirac 0 + ∑ j : Fin d,
          ENNReal.ofReal (1 / ((d : ℝ) + 1)) • Measure.dirac (EuclideanSpace.single j (1 : ℝ))
      | some k => Fin.lastCases (∑ j : Fin d, ENNReal.ofReal (1 / (d : ℝ)) •
          Measure.dirac (EuclideanSpace.single j (1 : ℝ))) (fun i ↦ ENNReal.ofReal (1 / (d : ℝ)) •
            Measure.dirac 0 + ∑ j : Fin d, ENNReal.ofReal (if j = i then 0 else 1 / (d : ℝ)) •
              Measure.dirac (EuclideanSpace.single j (1 : ℝ))) k := by rfl
private lemma breakdownBaseDist_eq_finAtomDist (d : ℕ) (idx : Option (Fin (d + 1))) :
    breakdownBaseDist d idx = finAtomDist (bdWeight d idx) (bdAtom d) := by
  rcases idx with _ | k
  · rw [breakdownBaseDist_def, finAtomDist, Fin.sum_univ_castSucc]
    simp [bdWeight, bdAtom, basisVec, add_comm]
  · cases k using Fin.lastCases with
    | last => rw [breakdownBaseDist_def]; dsimp only; rw [Fin.lastCases_last, finAtomDist,
        Fin.sum_univ_castSucc]; simp [bdWeight, bdAtom, basisVec, Fin.castSucc_ne_last]
    | cast i =>
      rw [breakdownBaseDist_def]; dsimp only; rw [Fin.lastCases_castSucc, finAtomDist,
        Fin.sum_univ_castSucc]
      simp only [bdWeight, bdAtom, Fin.snoc_last, Fin.snoc_castSucc, basisVec, Fin.castSucc_inj,
        add_comm]; congr 2; simp [(Fin.castSucc_ne_last i).symm]
/-- Hard family `D_0, ..., D_{d+1}` for `thm:lb_rob_breakdown_afeq` (`lower_bound.tex:110-127`). -/
noncomputable def breakdownDist (d : ℕ) (r : ℝ) (idx : Option (Fin (d + 1))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  addRademacherCube d (1 / (2 * (d : ℝ) * r)) (breakdownBaseDist d idx)
/-- Definitional unfolding lemma for `breakdownDist`. -/
theorem breakdownDist_def (d : ℕ) (r : ℝ) (idx : Option (Fin (d + 1))) :
    breakdownDist d r idx =
      addRademacherCube d (1 / (2 * (d : ℝ) * r)) (breakdownBaseDist d idx) := by rfl
private lemma breakdownDist_props {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : r ≠ 0)
    (idx : Option (Fin (d + 1))) :
    IsProbabilityMeasure (breakdownDist d r idx) ∧ MemLp id 2 (breakdownDist d r idx) ∧
      (TauCeti.covMatrix (breakdownDist d r idx)).PosDef := by
  have h := finAtomDist_addRademacherCube_props (d := d) (by positivity : 1 / (2 * (d : ℝ) * r) ≠ 0)
    (bdWeight_nonneg idx) (sum_bdWeight_eq_one hd idx) (bdAtom d)
  rwa [← breakdownBaseDist_eq_finAtomDist, ← breakdownDist_def] at h
private lemma breakdownDist_contamination {d : ℕ} (hd : 0 < d) (r : ℝ)
    (idx : Option (Fin (d + 1))) :
    breakdownDist d r none ∈
      ProbabilityTheory.contaminationNeighborhood (1 / ((d : ℝ) + 1)) (breakdownDist d r idx) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hα0 : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
  have hα1 : 1 / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [breakdownDist_def, breakdownDist_def, breakdownBaseDist_eq_finAtomDist,
    breakdownBaseDist_eq_finAtomDist]
  rcases idx with _ | k
  · exact addRademacherCube_finAtomDist_self_contam _ ⟨hα0, hα1⟩ (bdWeight_nonneg none)
      (sum_bdWeight_eq_one hd none) (bdAtom d)
  · exact addRademacherCube_finAtomDist_contamination _ hα0 hα1 (bdWeight_nonneg none)
      (sum_bdWeight_eq_one hd none) (bdWeight_nonneg (some k)) (sum_bdWeight_eq_one hd (some k))
      (bdAtom d) k (by simp [bdWeight]) fun a ha ↦ by simp [bdWeight, ha]; field_simp; ring
private lemma breakdownDist_cover {d : ℕ} (hd : 3 < d) {r : ℝ} (hr : 0 < r)
    (μ_val : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin (d + 1), r ≤ ProbabilityTheory.mahalanobisDist
      (TauCeti.covMatrix (breakdownDist d r (some k)))
      (∫ z, z ∂breakdownDist d r (some k)) μ_val := by
  have hd0 : 0 < d := (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  let σ : ℝ := 1 / (2 * (d : ℝ) * r); have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  by_contra hnot
  have hnot_fin (k : Fin (d + 1)) : ¬ r ≤ ProbabilityTheory.mahalanobisDist
      (TauCeti.covMatrix (addRademacherCube d σ (finAtomDist (bdWeight d (some k)) (bdAtom d))))
      (∫ z, z ∂addRademacherCube d σ (finAtomDist (bdWeight d (some k)) (bdAtom d))) μ_val := by
    rw [← breakdownBaseDist_eq_finAtomDist]; exact fun h ↦ hnot ⟨k, by rwa [breakdownDist_def]⟩
  have hcoord (i : Fin d) : |μ_val i| < 1 / (2 * (d : ℝ)) := by
    have h0 (a : Fin (d + 1)) :
        bdWeight d (some i.castSucc) a * ⟪basisVec d i, bdAtom d a⟫ = 0 := by
      cases a using Fin.lastCases with
      | last => simp [bdAtom]
      | cast j => by_cases hij : j = i <;> simp [bdWeight, bdAtom, inner_basisVec_basisVec, hij]
    have h0sq (a : Fin (d + 1)) :
        bdWeight d (some i.castSucc) a * ⟪basisVec d i, bdAtom d a⟫ ^ 2 = 0 := by
      rcases mul_eq_zero.mp (h0 a) with h | h <;> simp [h]
    have hlt := mahalanobis_finAtom_proj_lt hσ_pos.ne' (bdWeight_nonneg _)
      (sum_bdWeight_eq_one hd0 _) (bdAtom d) (basisVec_ne_zero i) (hnot_fin i.castSucc)
    simp_rw [h0, h0sq, Finset.sum_const_zero] at hlt
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add,
      norm_sq_basisVec, mul_one, Real.sqrt_sq hσ_pos.le, inner_basisVec_left] at hlt
    rwa [show r * σ = 1 / (2 * (d : ℝ)) by dsimp [σ]; field_simp] at hlt
  have hsum_le : ∑ i : Fin d, μ_val i ≤ 1 / 2 := (Finset.sum_le_sum fun i _ ↦ le_abs_self _).trans
    ((Finset.sum_le_sum fun i _ ↦ (hcoord i).le).trans_eq (by simp [nsmul_eq_mul]; field_simp))
  have hs (p : ℝ → ℝ) (hp : p 1 = 1) :
      ∑ a : Fin (d + 1), bdWeight d (some (Fin.last d)) a * p (⟪onesVec d, bdAtom d a⟫) = 1 := by
    rw [← sum_bdWeight_eq_one hd0 (some (Fin.last d))]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    cases a using Fin.lastCases with
    | last => simp [bdWeight]
    | cast j => rw [show ⟪onesVec d, bdAtom d j.castSucc⟫ = 1 by
        rw [bdAtom, Fin.snoc_castSucc, inner_onesVec_left]; simp [basisVec], hp, mul_one]
  have hlt_abs := mahalanobis_finAtom_proj_lt hσ_pos.ne' (bdWeight_nonneg _)
    (sum_bdWeight_eq_one hd0 _) (bdAtom d) (onesVec_ne_zero hd0) (hnot_fin (Fin.last d))
  rw [hs (· ^ 2) (one_pow 2), hs (fun t ↦ t) rfl, norm_sq_onesVec, one_pow, sub_self, zero_add,
    mul_comm (σ ^ 2) (d : ℝ), Real.sqrt_mul hd_pos.le, Real.sqrt_sq hσ_pos.le,
    inner_onesVec_left] at hlt_abs
  have hgap : (1 / 2 : ℝ) ≤ |∑ i : Fin d, μ_val i - 1| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith⟩
  have hsr_le : r * (Real.sqrt (d : ℝ) * σ) ≤ 1 / 4 := by
    rw [show r * (Real.sqrt (d : ℝ) * σ) = Real.sqrt (d : ℝ) / (2 * (d : ℝ)) by
      dsimp [σ]; field_simp [hd_pos.ne', hr.ne'], div_le_iff₀ (by positivity)]; linarith
  linarith
/-- **Adversarial breakdown minimax lower bound `thm:lb_rob_breakdown_afeq`**
(`content/intro.tex:48-58`, `content/lower_bound.tex:110-150`). -/
theorem lb_rob_breakdown_afeq {d : ℕ} (hd : 3 < d) {r : ℝ} (hr : 0 < r) :
    ∃ (𝒟 : Set (Measure (EuclideanSpace ℝ (Fin d))))
      (D₀ : Measure (EuclideanSpace ℝ (Fin d))), D₀ ∈ 𝒟 ∧
      (∀ D ∈ 𝒟, IsProbabilityMeasure D ∧ MemLp id 2 D ∧ (TauCeti.covMatrix D).PosDef ∧
        D₀ ∈ ProbabilityTheory.contaminationNeighborhood (1 / ((d : ℝ) + 1)) D) ∧
      ∀ (n : ℕ) (μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
        ∃ D ∈ 𝒟, 1 / ((d : ℝ) + 1) ≤ (Measure.pi fun _ : Fin n ↦ D₀).real
          {X | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D) (∫ z, z ∂D)
            (μ_hat X)} := by
  have hd0 : 0 < d := (by omega)
  have hcard : (Fintype.card (Fin (d + 1)) : ℝ) * (1 / ((d : ℝ) + 1)) ≤ 1 := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [mul_one_div_cancel (by positivity)]
  refine finiteAtomFamily_lowerBound (breakdownDist d r) none some hcard (fun idx ↦ ?_)
    (breakdownDist_cover hd hr)
  have hp := breakdownDist_props hd0 hr.ne' idx
  exact ⟨hp.1, hp.2.1, hp.2.2, breakdownDist_contamination hd0 r idx⟩

end BreakdownLowerBound

section PaperRobQuantCounterexample

/-- Base discrete family `D̃_0, ..., D̃_d` from `content/lower_bound.tex:154-166`. -/
noncomputable def paperRobQuantBaseDist (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  match idx with
  | none => ENNReal.ofReal (1 - (d : ℝ) * η) • Measure.dirac ((1 / (d : ℝ)) • WithLp.toLp 2
      fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d, ENNReal.ofReal η •
        Measure.dirac (EuclideanSpace.single j (1 : ℝ))
  | some i => ENNReal.ofReal (1 - (d : ℝ) * η) • Measure.dirac ((1 / (d : ℝ)) • WithLp.toLp 2
      fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d, ENNReal.ofReal (if j = i then 0 else
        (d : ℝ) / ((d : ℝ) - 1) * η) • Measure.dirac (EuclideanSpace.single j (1 : ℝ))
/-- Definitional unfolding lemma for `paperRobQuantBaseDist`. -/
theorem paperRobQuantBaseDist_def (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    paperRobQuantBaseDist d η idx = match idx with
      | none => ENNReal.ofReal (1 - (d : ℝ) * η) • Measure.dirac ((1 / (d : ℝ)) • WithLp.toLp 2
          fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d, ENNReal.ofReal η •
            Measure.dirac (EuclideanSpace.single j (1 : ℝ))
      | some i => ENNReal.ofReal (1 - (d : ℝ) * η) • Measure.dirac ((1 / (d : ℝ)) • WithLp.toLp 2
          fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d, ENNReal.ofReal (if j = i then 0 else
            (d : ℝ) / ((d : ℝ) - 1) * η) • Measure.dirac (EuclideanSpace.single j (1 : ℝ)) := by rfl
/-- Paper's literal quantitative lower-bound family `D_0, ..., D_d` (`lower_bound.tex:154-177`). -/
noncomputable def paperRobQuantDist (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η))
  addRademacherCube d (η / (4 * r)) (paperRobQuantBaseDist d η idx)
/-- Definitional unfolding lemma for `paperRobQuantDist`. -/
theorem paperRobQuantDist_def (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    paperRobQuantDist d η idx =
      let r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η))
      addRademacherCube d (η / (4 * r)) (paperRobQuantBaseDist d η idx) := by rfl
private noncomputable def quantAtom (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.snoc (basisVec d) ((1 / (d : ℝ)) • onesVec d)
private noncomputable def paperQuantWeight (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    Fin (d + 1) → ℝ :=
  match idx with
  | none => Fin.snoc (fun _ : Fin d ↦ η) (1 - (d : ℝ) * η)
  | some i => Fin.snoc (fun j : Fin d ↦ if j = i then 0 else (d : ℝ) / ((d : ℝ) - 1) * η)
      (1 - (d : ℝ) * η)
private lemma paperRobQuantBaseDist_eq_finAtomDist (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    paperRobQuantBaseDist d η idx = finAtomDist (paperQuantWeight d η idx) (quantAtom d) := by
  rcases idx with _ | i <;> · rw [paperRobQuantBaseDist_def, finAtomDist, Fin.sum_univ_castSucc]
                              simp [paperQuantWeight, quantAtom, basisVec, onesVec, add_comm]
/-- **Counterexample to Huber contamination for `lower_bound.tex:154-160`** (Erratum 4). -/
theorem paper_rob_quant_huber_counterexample {d : ℕ} (hd : 3 < d) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / ((d : ℝ) + 1)) (i : Fin d) :
    paperRobQuantDist d η none ∉
      ProbabilityTheory.contaminationNeighborhood η (paperRobQuantDist d η (some i)) := by
  have hd0 : 0 < d := (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h1dη : 0 < 1 - (d : ℝ) * η := one_sub_d_mul_eta_pos hd0 hη1
  let r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η)); let σ : ℝ := η / (4 * r)
  have hσ_pos : 0 < σ := by dsimp [σ, r]; positivity
  have hσ_lt : σ < 1 / 4 := by
    have hsq : r ^ 2 = (1 / 4 : ℝ) * ((d : ℝ) * η / (1 - (d : ℝ) * η)) := by
      dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hσ_sq : σ ^ 2 = η * (1 - (d : ℝ) * η) / (4 * (d : ℝ)) := by
      dsimp [σ]; rw [div_pow, mul_pow, hsq]; field_simp [hη0.ne', hd_pos.ne', h1dη.ne']
    have hη5 : η < 1 / 5 := hη1.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hσ2 : σ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [hσ_sq]; calc η * (1 - (d : ℝ) * η) / (4 * (d : ℝ))
          < (1 / 5 : ℝ) / (4 * (d : ℝ)) := div_lt_div_of_pos_right (by nlinarith) (by positivity)
        _ ≤ (1 / 5 : ℝ) / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    nlinarith
  let j : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hd0⟩
  have hji : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [j] at hv
    by_cases hi1 : i.val + 1 < d <;>
      [rw [Nat.mod_eq_of_lt hi1] at hv; rw [show i.val + 1 = d by omega, Nat.mod_self] at hv] <;>
      omega
  let H : Set (EuclideanSpace ℝ (Fin d)) := {x | (1 / 2 : ℝ) < x j}
  have hH : MeasurableSet H :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ j).measurable
  have hrad (s : Fin d → Bool) : |radVec d σ s j| < 1 / 4 := by
    by_cases hs : s j = true <;> simp [radVec, hs, abs_of_pos hσ_pos] <;> linarith
  have hhit (a : Fin (d + 1)) : rademacherCubeDist d σ ((fun z ↦ quantAtom d a + z) ⁻¹' H) =
      if a = j.castSucc then 1 else 0 := by
    have hpre : MeasurableSet ((fun z ↦ quantAtom d a + z) ⁻¹' H) :=
      hH.preimage (continuous_const.add continuous_id).measurable
    cases a using Fin.lastCases with
    | last =>
      simp only [(Fin.castSucc_ne_last j).symm, ite_false]
      refine rademacherCubeDist_preimage_eq σ hpre false fun s ↦ ?_
      have hrb := abs_lt.mp (hrad s)
      have h1d : 1 / (d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd4
      change ¬(1 / 2 : ℝ) < (quantAtom d (Fin.last d) + radVec d σ s) j
      simp only [quantAtom, Fin.snoc_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec,
        mul_one]; linarith
    | cast k =>
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]
        refine rademacherCubeDist_preimage_eq σ hpre true fun s ↦ ?_
        have hrb := abs_lt.mp (hrad s)
        change (1 / 2 : ℝ) < (quantAtom d j.castSucc + radVec d σ s) j
        simp only [quantAtom, Fin.snoc_castSucc, basisVec, PiLp.add_apply, EuclideanSpace.single,
          PiLp.single_apply, ite_true]; linarith
      · simp only [Fin.castSucc_inj, hkj, ite_false]
        refine rademacherCubeDist_preimage_eq σ hpre false fun s ↦ ?_
        have hrb := abs_lt.mp (hrad s)
        change ¬(1 / 2 : ℝ) < (quantAtom d k.castSucc + radVec d σ s) j
        simp only [quantAtom, Fin.snoc_castSucc, basisVec, PiLp.add_apply, EuclideanSpace.single,
          PiLp.single_apply, Ne.symm hkj, ite_false, zero_add]; linarith
  have heval (idx : Option (Fin d)) :
      paperRobQuantDist d η idx H = ENNReal.ofReal (paperQuantWeight d η idx j.castSucc) := by
    rw [paperRobQuantDist_def, paperRobQuantBaseDist_eq_finAtomDist]
    change addRademacherCube d σ (finAtomDist (paperQuantWeight d η idx) (quantAtom d)) H = _
    rw [addRademacherCube_finAtomDist_apply σ (quantAtom d) hH]
    simp only [hhit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  intro hmem; rcases ProbabilityTheory.mem_contaminationNeighborhood_iff.mp hmem with ⟨_, Q, _, hEq⟩
  have hH0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ H) hEq
  simp only [add_apply, smul_apply, smul_eq_mul, heval none, heval (some i), paperQuantWeight,
    Fin.snoc_castSucc, hji, ite_false] at hH0
  have hle_enn : ENNReal.ofReal (1 - η) * ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1) * η) ≤
      ENNReal.ofReal η := le_self_add.trans_eq hH0.symm
  have h1η : 0 < 1 - η := sub_pos.mpr (eta_lt_one hd0 hη1)
  rw [← ENNReal.ofReal_mul h1η.le, ENNReal.ofReal_le_ofReal_iff hη0.le] at hle_enn
  have h1 : (1 - η) * ((d : ℝ) / ((d : ℝ) - 1)) ≤ 1 := by nlinarith
  rw [mul_div_assoc', div_le_one (by linarith)] at h1; linarith

end PaperRobQuantCounterexample

section QuantLowerBound

/-- Repaired discrete base distributions `D̃_0, ..., D̃_d` for `thm:lb_rob_quant_afeq`. -/
noncomputable def quantRobBaseDist (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  match idx with
  | none => ENNReal.ofReal (1 - (d : ℝ) * η) • Measure.dirac ((1 / (d : ℝ)) • WithLp.toLp 2
      fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d, ENNReal.ofReal η •
        Measure.dirac (EuclideanSpace.single j (1 : ℝ))
  | some i => ENNReal.ofReal ((1 - (d : ℝ) * η) / (1 - η)) • Measure.dirac ((1 / (d : ℝ)) •
      WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d,
        ENNReal.ofReal (if j = i then 0 else η / (1 - η)) •
          Measure.dirac (EuclideanSpace.single j (1 : ℝ))
/-- Definitional unfolding lemma for `quantRobBaseDist`. -/
theorem quantRobBaseDist_def (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    quantRobBaseDist d η idx = match idx with
      | none => ENNReal.ofReal (1 - (d : ℝ) * η) • Measure.dirac ((1 / (d : ℝ)) • WithLp.toLp 2
          fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d, ENNReal.ofReal η •
            Measure.dirac (EuclideanSpace.single j (1 : ℝ))
      | some i => ENNReal.ofReal ((1 - (d : ℝ) * η) / (1 - η)) • Measure.dirac ((1 / (d : ℝ)) •
          WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) + ∑ j : Fin d,
            ENNReal.ofReal (if j = i then 0 else η / (1 - η)) •
              Measure.dirac (EuclideanSpace.single j (1 : ℝ)) := by rfl
/-- Repaired hard family `D_0, ..., D_d` for `thm:lb_rob_quant_afeq` (`σ = η / (16 r)`). -/
noncomputable def quantRobDist (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η))
  addRademacherCube d (η / (16 * r)) (quantRobBaseDist d η idx)
/-- Definitional unfolding lemma for `quantRobDist`. -/
theorem quantRobDist_def (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    quantRobDist d η idx =
      let r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η))
      addRademacherCube d (η / (16 * r)) (quantRobBaseDist d η idx) := by rfl
private noncomputable def quantWeight (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    Fin (d + 1) → ℝ :=
  match idx with
  | none => Fin.snoc (fun _ : Fin d ↦ η) (1 - (d : ℝ) * η)
  | some i => Fin.snoc (fun j : Fin d ↦ if j = i then 0 else η / (1 - η))
      ((1 - (d : ℝ) * η) / (1 - η))
private lemma quantRobBaseDist_eq_finAtomDist (d : ℕ) (η : ℝ) (idx : Option (Fin d)) :
    quantRobBaseDist d η idx = finAtomDist (quantWeight d η idx) (quantAtom d) := by
  rcases idx with _ | i <;> · rw [quantRobBaseDist_def, finAtomDist, Fin.sum_univ_castSucc]
                              simp [quantWeight, quantAtom, basisVec, onesVec, add_comm]
private lemma quantWeight_nonneg {d : ℕ} (hd : 0 < d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < 1 / ((d : ℝ) + 1)) (idx : Option (Fin d)) (a : Fin (d + 1)) :
    0 ≤ quantWeight d η idx a := by
  have h1dη : 0 ≤ 1 - (d : ℝ) * η := (one_sub_d_mul_eta_pos hd hη1).le
  have h1η : 0 < 1 - η := sub_pos.mpr (eta_lt_one hd hη1)
  cases a using Fin.lastCases with
  | last => rcases idx with _ | i <;> [simpa [quantWeight] using h1dη;
      (simp only [quantWeight, Fin.snoc_last]; exact div_nonneg h1dη h1η.le)]
  | cast j => rcases idx with _ | i <;> [simpa [quantWeight] using hη0;
      (simp only [quantWeight, Fin.snoc_castSucc]; split_ifs <;> positivity)]
private lemma sum_quantWeight_eq_one {d : ℕ} (hd : 0 < d) {η : ℝ}
    (hη1 : η < 1 / ((d : ℝ) + 1)) (idx : Option (Fin d)) :
    ∑ a : Fin (d + 1), quantWeight d η idx a = 1 := by
  have h1η : 1 - η ≠ 0 := (sub_pos.mpr (eta_lt_one hd hη1)).ne'
  rw [Fin.sum_univ_castSucc]; rcases idx with _ | i
  · simp [quantWeight, Finset.sum_const, nsmul_eq_mul]
  · simp only [quantWeight, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_congr rfl
      (g := fun _ ↦ η / (1 - η)) (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
    simp only [ite_true, zero_add]; field_simp; ring
private lemma quantRobDist_props {d : ℕ} (hd : 0 < d) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / ((d : ℝ) + 1)) (idx : Option (Fin d)) :
    IsProbabilityMeasure (quantRobDist d η idx) ∧ MemLp id 2 (quantRobDist d η idx) ∧
      (TauCeti.covMatrix (quantRobDist d η idx)).PosDef := by
  have h1dη := one_sub_d_mul_eta_pos hd hη1
  have hσ_ne : η / (16 * ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η)))) ≠ 0 := by
    positivity
  have h := finAtomDist_addRademacherCube_props (d := d) hσ_ne
    (quantWeight_nonneg hd hη0.le hη1 idx) (sum_quantWeight_eq_one hd hη1 idx) (quantAtom d)
  rwa [← quantRobBaseDist_eq_finAtomDist, ← quantRobDist_def] at h
private lemma quantRobDist_contamination {d : ℕ} (hd : 0 < d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < 1 / ((d : ℝ) + 1)) (idx : Option (Fin d)) :
    quantRobDist d η none ∈
      ProbabilityTheory.contaminationNeighborhood η (quantRobDist d η idx) := by
  have hη_lt1 : η < 1 := eta_lt_one hd hη1; have h1η : 0 < 1 - η := sub_pos.mpr hη_lt1
  rw [quantRobDist_def, quantRobDist_def, quantRobBaseDist_eq_finAtomDist,
    quantRobBaseDist_eq_finAtomDist]
  rcases idx with _ | i
  · exact addRademacherCube_finAtomDist_self_contam _ ⟨hη0, hη_lt1.le⟩
      (quantWeight_nonneg hd hη0 hη1 none) (sum_quantWeight_eq_one hd hη1 none) (quantAtom d)
  · refine addRademacherCube_finAtomDist_contamination _ hη0 hη_lt1.le
      (quantWeight_nonneg hd hη0 hη1 none) (sum_quantWeight_eq_one hd hη1 none)
      (quantWeight_nonneg hd hη0 hη1 (some i)) (sum_quantWeight_eq_one hd hη1 (some i))
      (quantAtom d) i.castSucc (by simp [quantWeight]) fun a ha ↦ ?_
    cases a using Fin.lastCases with
    | last => simp [quantWeight]; field_simp [h1η.ne']
    | cast j =>
      have hji : j ≠ i := fun h ↦ ha (congrArg Fin.castSucc h)
      simp [quantWeight, hji]; field_simp [h1η.ne']
private lemma quantRobDist_cover {d : ℕ} (hd : 3 < d) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / ((d : ℝ) + 1)) (μ_val : EuclideanSpace ℝ (Fin d)) :
    ∃ idx : Option (Fin d),
      (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η)) ≤
        ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (quantRobDist d η idx))
          (∫ z, z ∂quantRobDist d η idx) μ_val := by
  have hd0 : 0 < d := (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h1η : 0 < 1 - η := sub_pos.mpr (eta_lt_one hd0 hη1)
  have h1dη : 0 < 1 - (d : ℝ) * η := one_sub_d_mul_eta_pos hd0 hη1
  let r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η)); let σ : ℝ := η / (16 * r)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  by_contra hnot
  have hnot_fin (idx : Option (Fin d)) : ¬ r ≤ ProbabilityTheory.mahalanobisDist
      (TauCeti.covMatrix (addRademacherCube d σ (finAtomDist (quantWeight d η idx) (quantAtom d))))
      (∫ z, z ∂addRademacherCube d σ (finAtomDist (quantWeight d η idx) (quantAtom d))) μ_val := by
    rw [← quantRobBaseDist_eq_finAtomDist]; exact fun h ↦ hnot ⟨idx, by rwa [quantRobDist_def]⟩
  have h1_atom (a : Fin (d + 1)) : ⟪onesVec d, quantAtom d a⟫ = 1 := by
    cases a using Fin.lastCases with
    | last => rw [quantAtom, Fin.snoc_last, inner_smul_right, inner_onesVec_left]
              simp [onesVec]; field_simp
    | cast j => rw [quantAtom, Fin.snoc_castSucc, inner_onesVec_left]; simp [basisVec]
  have hlt0 := mahalanobis_finAtom_proj_lt hσ_pos.ne' (quantWeight_nonneg hd0 hη0.le hη1 none)
    (sum_quantWeight_eq_one hd0 hη1 none) (quantAtom d) (onesVec_ne_zero hd0) (hnot_fin none)
  simp_rw [h1_atom, one_pow, mul_one, sum_quantWeight_eq_one hd0 hη1 none] at hlt0
  rw [norm_sq_onesVec, one_pow, sub_self, zero_add, mul_comm (σ ^ 2) (d : ℝ),
    Real.sqrt_mul hd_pos.le, Real.sqrt_sq hσ_pos.le, inner_onesVec_left] at hlt0
  have hsum_ge : 1 - r * (Real.sqrt (d : ℝ) * σ) ≤ ∑ j : Fin d, μ_val j := by
    linarith [neg_le_abs (∑ j : Fin d, μ_val j - 1)]
  have hex_i : ∃ i : Fin d, (1 - r * (Real.sqrt (d : ℝ) * σ)) / (d : ℝ) ≤ μ_val i := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum (fun j _ ↦ (hall j).le) ⟨⟨0, hd0⟩, Finset.mem_univ _, hall _⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [mul_comm, div_mul_cancel₀ _ hd_pos.ne'] at hlt; linarith
  obtain ⟨i, hi_ge⟩ := hex_i
  have hzero (j : Fin d) :
      quantWeight d η (some i) j.castSucc * ⟪basisVec d i, quantAtom d j.castSucc⟫ = 0 := by
    by_cases hij : j = i <;> simp [quantWeight, quantAtom, inner_basisVec_basisVec, hij]
  have hlast : ⟪basisVec d i, quantAtom d (Fin.last d)⟫ = 1 / (d : ℝ) := by
    rw [quantAtom, Fin.snoc_last, inner_smul_right, real_inner_comm, inner_onesVec_left]
    simp [basisVec]
  have hsum1 : ∑ a, quantWeight d η (some i) a * ⟪basisVec d i, quantAtom d a⟫ =
      (1 - (d : ℝ) * η) / ((d : ℝ) * (1 - η)) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ ↦ hzero j), zero_add, hlast]
    simp [quantWeight]; field_simp [hd_pos.ne', h1η.ne']
  have hsum2 : ∑ a, quantWeight d η (some i) a * ⟪basisVec d i, quantAtom d a⟫ ^ 2 =
      (1 - (d : ℝ) * η) / ((d : ℝ) ^ 2 * (1 - η)) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ ↦ by
      rw [sq, ← mul_assoc, hzero j, zero_mul]), zero_add, hlast]
    simp [quantWeight]; field_simp [hd_pos.ne', h1η.ne']
  let V : ℝ := ((d : ℝ) - 1) * η * (1 - (d : ℝ) * η) / ((d : ℝ) ^ 2 * (1 - η) ^ 2)
  have hV_id : (1 - (d : ℝ) * η) / ((d : ℝ) ^ 2 * (1 - η)) -
      ((1 - (d : ℝ) * η) / ((d : ℝ) * (1 - η))) ^ 2 = V := by
    dsimp [V]; field_simp [hd_pos.ne', h1η.ne']; ring
  have hlt_i := mahalanobis_finAtom_proj_lt hσ_pos.ne' (quantWeight_nonneg hd0 hη0.le hη1 (some i))
    (sum_quantWeight_eq_one hd0 hη1 _) (quantAtom d) (basisVec_ne_zero i) (hnot_fin (some i))
  rw [hsum1, hsum2, norm_sq_basisVec, mul_one, inner_basisVec_left, hV_id] at hlt_i
  let K : ℝ := η / (1 - η); have hK_pos : 0 < K := div_pos hη0 h1η
  have hsr : r * σ = η / 16 := by dsimp [σ]; field_simp [hr_pos.ne']
  have hηK : η ≤ K := (le_div_iff₀ h1η).mpr (mul_le_of_le_one_right hη0.le (by linarith))
  have hrV : r ^ 2 * V = ((d : ℝ) - 1) / (4 * (d : ℝ)) * K ^ 2 := by
    have hr2 : r ^ 2 = (1 / 4 : ℝ) * ((d : ℝ) * η / (1 - (d : ℝ) * η)) := by
      dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    dsimp [V, K]; rw [hr2]; field_simp [hd_pos.ne', h1η.ne', h1dη.ne']
  have hupper : r * Real.sqrt (V + σ ^ 2) < (23 / 32 : ℝ) * K := by
    have hVle : r ^ 2 * V ≤ (1 / 4 : ℝ) * K ^ 2 := by
      rw [hrV]; exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by linarith)) (sq_nonneg K)
    have hσle : (r * σ) ^ 2 ≤ (1 / 256 : ℝ) * K ^ 2 := by
      rw [hsr, div_pow, show (1 / 256 : ℝ) * K ^ 2 = K ^ 2 / 16 ^ 2 by ring]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hη0.le hηK 2) (by norm_num)
    have hsq_eq : r ^ 2 * (V + σ ^ 2) = r ^ 2 * V + (r * σ) ^ 2 := by ring
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK_pos
    rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_lt' (by positivity)]
    nlinarith only [hVle, hσle, hsq_eq, hK2]
  have hlower : (23 / 32 : ℝ) * K ≤ μ_val i - (1 - (d : ℝ) * η) / ((d : ℝ) * (1 - η)) := by
    have hdd : Real.sqrt (d : ℝ) / (d : ℝ) ≤ 1 / 2 := by
      have hsq : Real.sqrt (d : ℝ) * 2 ≤ (d : ℝ) := by
        nlinarith only [Real.sqrt_nonneg (d : ℝ), Real.sq_sqrt hd_pos.le, hd4]
      rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
    have hsr2 : r * (Real.sqrt (d : ℝ) * σ) / (d : ℝ) ≤ K / 32 := by
      rw [show r * (Real.sqrt (d : ℝ) * σ) / (d : ℝ) = (r * σ) * (Real.sqrt (d : ℝ) / (d : ℝ)) by
        ring, hsr]
      have hm := mul_le_mul (show η / 16 ≤ K / 16 by linarith) hdd (by positivity)
        (div_nonneg hK_pos.le (by norm_num))
      linarith
    have hdiff : (1 : ℝ) / (d : ℝ) - (1 - (d : ℝ) * η) / ((d : ℝ) * (1 - η)) =
        ((d : ℝ) - 1) / (d : ℝ) * K := by dsimp [K]; field_simp [hd_pos.ne', h1η.ne']; ring
    have hK34 : (3 / 4 : ℝ) * K ≤ ((d : ℝ) - 1) / (d : ℝ) * K :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hd_pos).mpr (by linarith)) hK_pos.le
    rw [sub_div] at hi_ge; linarith
  linarith [le_abs_self (μ_val i - (1 - (d : ℝ) * η) / ((d : ℝ) * (1 - η)))]
private lemma pi_univ_real_eq_one {n d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : (Measure.pi fun _ : Fin n ↦ μ).real Set.univ = 1 := probReal_univ
/-- **Repaired quantitative adversarial contamination lower bound `thm:lb_rob_quant_afeq`**
(`content/intro.tex:60-70`, `content/lower_bound.tex:153-201`, Erratum 4). -/
theorem lb_rob_quant_afeq {d : ℕ} (hd : 3 < d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < 1 / ((d : ℝ) + 1)) :
    ∃ (𝒟 : Set (Measure (EuclideanSpace ℝ (Fin d))))
      (D₀ : Measure (EuclideanSpace ℝ (Fin d))), D₀ ∈ 𝒟 ∧
      (∀ D ∈ 𝒟, IsProbabilityMeasure D ∧ MemLp id 2 D ∧ (TauCeti.covMatrix D).PosDef ∧
        D₀ ∈ ProbabilityTheory.contaminationNeighborhood η D) ∧
      ∀ (n : ℕ) (μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
        ∃ D ∈ 𝒟, 1 / ((d : ℝ) + 1) ≤ (Measure.pi fun _ : Fin n ↦ D₀).real
          {X | (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * η / (1 - (d : ℝ) * η)) ≤
            ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D) (∫ z, z ∂D) (μ_hat X)} := by
  have hd0 : 0 < d := (by omega)
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · let D₀ := addRademacherCube d 1 (Measure.dirac 0)
    have hmem0 : MemLp id 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by simp
    have hpD₀ : IsProbabilityMeasure D₀ := isProbabilityMeasure_addRademacherCube 1 _
    refine ⟨{D₀}, D₀, Set.mem_singleton D₀, ?_, fun n μ_hat ↦ ⟨D₀, rfl, ?_⟩⟩
    · rintro _ rfl
      exact ⟨hpD₀, memLp_id_two_addRademacherCube 1 hmem0,
        posDef_covMatrix_addRademacherCube one_ne_zero hmem0,
        @self_mem_contaminationNeighborhood _ _ 0 ⟨le_rfl, zero_le_one⟩ D₀ hpD₀⟩
    · have huniv : {X : Fin n → EuclideanSpace ℝ (Fin d) | (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) * 0 /
          (1 - (d : ℝ) * 0)) ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₀)
          (∫ z, z ∂D₀) (μ_hat X)} = Set.univ := by ext X; simp [mahalanobisDist_nonneg]
      rw [huniv, @pi_univ_real_eq_one n d D₀ hpD₀, div_le_one (by positivity)]; linarith
  · have hcard : (Fintype.card (Option (Fin d)) : ℝ) * (1 / ((d : ℝ) + 1)) ≤ 1 := by
      simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      rw [mul_one_div_cancel (by positivity)]
    refine finiteAtomFamily_lowerBound (quantRobDist d η) none id hcard (fun idx ↦ ?_)
      (quantRobDist_cover hd hη_pos hη1)
    have hp := quantRobDist_props hd0 hη_pos hη1 idx
    exact ⟨hp.1, hp.2.1, hp.2.2, quantRobDist_contamination hd0 hη0 hη1 idx⟩

end QuantLowerBound

end Papers.arxiv_2310_10758
