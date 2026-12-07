module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Section 4.1: Bounded Kurtosis Integration Is Not Weakly Solvable

Formalization of Section 4.1 of David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable
problems on cones* (`arXiv:2311.15767`): deterministic integration on `C([0, 1], ℝ)` equipped with
the `L⁴([0, 1])` norm over `𝒞_t = { f | ‖f‖₄ ≤ t ‖f‖₂ }` (`t > 1`) with standard information
`Λ^std` admits no `ε`-approximating variable-cardinality algorithm (`ε > 0`) and is not weakly
solvable. We also connect `kurtosisCone` to `inflationCone` and show non-uniform solvability on the
`L⁴([0, 1])` unit ball.

## Main declarations

* `standardInfoIcc`, `integralFunctionalIcc`, `l4NormIcc`, `l2NormIcc`, `kurtosisCone`,
  `isCone_kurtosisCone` (all in `Papers.arxiv_2311_15767`).
* `L4ContinuousIcc`, `toLp4`, `toLp2`, `standardInfoL4`, `integralFunctionalL4`,
  `mem_kurtosisCone_iff_mem_inflationCone`.
* `exists_boundedKurtosis_avoiding`, `exists_kurtosisCone_witness_error`,
  `boundedKurtosis_not_isEpsApprox`, `boundedKurtosis_not_weaklySolvable`,
  `boundedKurtosis_inflationCone_not_weaklySolvable`,
  `not_isUniformlySolvable_integral_unitBall`, `not_isUniformlySolvable_toLp2_unitBall`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex`, Section 4.1 (`L1163-1196`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15767

open MeasureTheory
open scoped ENNReal

/-! ### 1. Integration, `L⁴`/`L²` Norms, Standard Information, and the Kurtosis Cone -/

section Definitions

/-- Standard information `Λ^std` on `C(Set.Icc (0 : ℝ) 1, ℝ)`: point evaluations on `[0, 1]`. -/
def standardInfoIcc : Set (C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ) :=
  { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x }

theorem standardInfoIcc_def :
    standardInfoIcc = { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x } := by rw [standardInfoIcc]

@[simp] theorem mem_standardInfoIcc_iff (L : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ) :
    L ∈ standardInfoIcc ↔ ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x := by
  rw [standardInfoIcc_def]; rfl

theorem isLinearMap_of_mem_standardInfoIcc {L : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ}
    (hL : L ∈ standardInfoIcc) : IsLinearMap ℝ L := by
  rcases hL with ⟨x, rfl⟩; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Integration solution operator `S(f) = ∫_0^1 f(x) dx` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
def integralFunctionalIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x

private lemma iccExtend_zero (x : ℝ) :
    Set.IccExtend zero_le_one (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) x = 0 := rfl

theorem integralFunctionalIcc_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    integralFunctionalIcc f = ∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x := by
  rw [integralFunctionalIcc]

@[simp] theorem integralFunctionalIcc_zero : integralFunctionalIcc 0 = 0 := by
  rw [integralFunctionalIcc_def]; simp_rw [iccExtend_zero]; simp

theorem isLinearMap_integralFunctionalIcc : IsLinearMap ℝ integralFunctionalIcc := by
  refine ⟨fun f g ↦ ?_, fun c f ↦ ?_⟩
  · have hi : ∀ h : C(Set.Icc (0 : ℝ) 1, ℝ),
        IntervalIntegrable (Set.IccExtend zero_le_one h) volume 0 1 := fun h ↦
      (continuous_IccExtend_iff.mpr h.continuous).intervalIntegrable 0 1
    have hadd : (fun x ↦ Set.IccExtend zero_le_one (f + g) x) =
        fun x ↦ Set.IccExtend zero_le_one f x + Set.IccExtend zero_le_one g x := rfl
    simp only [integralFunctionalIcc_def, hadd]
    exact intervalIntegral.integral_add (hi f) (hi g)
  · have hsmul : (fun x ↦ Set.IccExtend zero_le_one (c • f) x) =
        fun x ↦ c * Set.IccExtend zero_le_one f x := rfl
    simp only [integralFunctionalIcc_def, hsmul]
    exact intervalIntegral.integral_const_mul c (Set.IccExtend zero_le_one f)

/-- The `L⁴([0, 1])` norm `(∫_0^1 f(x)^4 dx)^{1/4}` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
def l4NormIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ 4) ^ ((1 : ℝ) / 4)

theorem l4NormIcc_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    l4NormIcc f = (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ 4) ^ ((1 : ℝ) / 4) := by
  rw [l4NormIcc]

@[simp] theorem l4NormIcc_zero : l4NormIcc 0 = 0 := by
  rw [l4NormIcc_def]; simp_rw [iccExtend_zero]; norm_num

/-- The `L²([0, 1])` norm `(∫_0^1 f(x)^2 dx)^{1/2}` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
def l2NormIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ 2) ^ ((1 : ℝ) / 2)

theorem l2NormIcc_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    l2NormIcc f = (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [l2NormIcc]

@[simp] theorem l2NormIcc_zero : l2NormIcc 0 = 0 := by
  rw [l2NormIcc_def]; simp_rw [iccExtend_zero]; norm_num

/-- The bounded-kurtosis cone `𝒞_t = { f ∈ C([0, 1], ℝ) | ‖f‖₄ ≤ t ‖f‖₂ }`. -/
def kurtosisCone (t : ℝ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  { f | l4NormIcc f ≤ t * l2NormIcc f }

theorem kurtosisCone_def (t : ℝ) :
    kurtosisCone t = { f | l4NormIcc f ≤ t * l2NormIcc f } := by rw [kurtosisCone]

@[simp] theorem mem_kurtosisCone_iff (t : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    f ∈ kurtosisCone t ↔ l4NormIcc f ≤ t * l2NormIcc f := by rw [kurtosisCone_def]; rfl

theorem zero_mem_kurtosisCone (t : ℝ) :
    (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ kurtosisCone t := by simp

private lemma lp_smul_rpow (k : ℕ) (hk : k ≠ 0) (hk_nn : ∀ y : ℝ, 0 ≤ y ^ k) {r : ℝ}
    (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one (r • f) x ^ k) ^ ((1 : ℝ) / k) =
      r * (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ k) ^ ((1 : ℝ) / k) := by
  have hfn : (fun x : ℝ ↦ Set.IccExtend zero_le_one (r • f) x ^ k) =
      fun x : ℝ ↦ r ^ k * Set.IccExtend zero_le_one f x ^ k := by
    ext x; change (r * Set.IccExtend zero_le_one f x) ^ k = _; rw [mul_pow]
  have hint : 0 ≤ ∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ k :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ hk_nn _
  rw [hfn, intervalIntegral.integral_const_mul,
    Real.mul_rpow (pow_nonneg hr k) hint, one_div, Real.pow_rpow_inv_natCast hr hk]

theorem isCone_kurtosisCone (t : ℝ) : IsCone ℝ (kurtosisCone t) := by
  intro f hf r hr
  rw [mem_kurtosisCone_iff] at hf ⊢
  have h4 : l4NormIcc (r • f) = r * l4NormIcc f := by
    simpa [l4NormIcc_def] using lp_smul_rpow 4 (by norm_num) (fun _ ↦ by positivity) hr.le f
  have h2 : l2NormIcc (r • f) = r * l2NormIcc f := by
    simpa [l2NormIcc_def] using lp_smul_rpow 2 (by norm_num) (fun _ ↦ by positivity) hr.le f
  rw [RCLike.ofReal_real_eq_id, id, h4, h2]
  exact (mul_le_mul_of_nonneg_left hf hr.le).trans_eq (by ring)

end Definitions

/-! ### 2. `L⁴([0, 1])` Normed Domain and Connection to `inflationCone` -/

section NormedDomain

/-- Space `C([0, 1], ℝ)` equipped with the `L⁴([0, 1])` norm, matching `ℱ` in Section 4.1. -/
@[ext] structure L4ContinuousIcc where
  /-- The underlying continuous function on `[0, 1]`. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) 1, ℝ)

theorem toContinuousMap_injective : Function.Injective L4ContinuousIcc.toContinuousMap :=
  fun _ _ h ↦ L4ContinuousIcc.ext h

instance instZeroL4ContinuousIcc : Zero L4ContinuousIcc := ⟨⟨0⟩⟩
instance instAddL4ContinuousIcc : Add L4ContinuousIcc := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
instance instNegL4ContinuousIcc : Neg L4ContinuousIcc := ⟨fun f ↦ ⟨-f.1⟩⟩
instance instSubL4ContinuousIcc : Sub L4ContinuousIcc := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
instance instSMulNatL4ContinuousIcc : SMul ℕ L4ContinuousIcc := ⟨fun n f ↦ ⟨n • f.1⟩⟩
instance instSMulIntL4ContinuousIcc : SMul ℤ L4ContinuousIcc := ⟨fun z f ↦ ⟨z • f.1⟩⟩
instance instSMulRealL4ContinuousIcc : SMul ℝ L4ContinuousIcc := ⟨fun c f ↦ ⟨c • f.1⟩⟩

instance instAddCommGroupL4ContinuousIcc : AddCommGroup L4ContinuousIcc :=
  toContinuousMap_injective.addCommGroup L4ContinuousIcc.toContinuousMap rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealL4ContinuousIcc : Module ℝ L4ContinuousIcc :=
  toContinuousMap_injective.module ℝ
    { toFun := L4ContinuousIcc.toContinuousMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp] theorem toContinuousMap_zero : (0 : L4ContinuousIcc).toContinuousMap = 0 := by rfl
@[simp] theorem toContinuousMap_add (f g : L4ContinuousIcc) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by rfl
@[simp] theorem toContinuousMap_smul (c : ℝ) (f : L4ContinuousIcc) :
    (c • f).toContinuousMap = c • f.toContinuousMap := by rfl

/-- Every continuous function on `[0, 1]` extends to an `L^p((0, 1])` function for all `p`. -/
theorem memLp_iccExtend (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (p : ℝ≥0∞) :
    MemLp (Set.IccExtend zero_le_one f) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact MemLp.of_bound
    (continuous_IccExtend_iff.mpr f.continuous).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f _)

private lemma iccExtend_injective_ae {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : Set.IccExtend zero_le_one f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      Set.IccExtend zero_le_one g) : f = g := by
  have hfc : Continuous (Set.IccExtend zero_le_one f) := continuous_IccExtend_iff.mpr f.continuous
  have hgc : Continuous (Set.IccExtend zero_le_one g) := continuous_IccExtend_iff.mpr g.continuous
  have heq :=
    (Measure.eqOn_Ioc_of_ae_eq volume h hfc.continuousOn hgc.continuousOn).closure hfc hgc
  rw [closure_Ioc (zero_ne_one' ℝ)] at heq
  ext x; simpa [Set.IccExtend_of_mem zero_le_one _ x.2] using heq x.2

/-- Canonical linear embedding `L4ContinuousIcc →ₗ[ℝ] L⁴((0, 1])`. -/
def toLp4 : L4ContinuousIcc →ₗ[ℝ] Lp ℝ 4 (volume.restrict (Set.Ioc (0 : ℝ) 1)) where
  toFun f := (memLp_iccExtend f.toContinuousMap 4).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toLp4_apply (f : L4ContinuousIcc) :
    toLp4 f = (memLp_iccExtend f.toContinuousMap 4).toLp _ := by rw [toLp4]; rfl

private lemma toLp_injective (p : ℝ≥0∞) :
    Function.Injective fun f : L4ContinuousIcc ↦ (memLp_iccExtend f.toContinuousMap p).toLp _ :=
  fun f g hfg ↦ L4ContinuousIcc.ext (iccExtend_injective_ae ((MemLp.toLp_eq_toLp_iff
    (memLp_iccExtend f.toContinuousMap p) (memLp_iccExtend g.toContinuousMap p)).mp hfg))

theorem toLp4_injective : Function.Injective toLp4 := fun f g hfg ↦
  toLp_injective 4 (by simpa only [toLp4_apply] using hfg)

/-- Canonical linear embedding `T : L4ContinuousIcc →ₗ[ℝ] L²((0, 1])`. -/
def toLp2 : L4ContinuousIcc →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) where
  toFun f := (memLp_iccExtend f.toContinuousMap 2).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toLp2_apply (f : L4ContinuousIcc) :
    toLp2 f = (memLp_iccExtend f.toContinuousMap 2).toLp _ := by rw [toLp2]; rfl

theorem toLp2_injective : Function.Injective toLp2 := fun f g hfg ↦
  toLp_injective 2 (by simpa only [toLp2_apply] using hfg)

private lemma norm_toLp_even {f : C(Set.Icc (0 : ℝ) 1, ℝ)} (p : ℕ) (hp : p ≠ 0)
    (hpow : ∀ x : ℝ, |Set.IccExtend zero_le_one f x| ^ p =
      Set.IccExtend zero_le_one f x ^ p) :
    ‖(memLp_iccExtend f (p : ℝ≥0∞)).toLp _‖ =
      (∫ x in (0 : ℝ)..1, Set.IccExtend zero_le_one f x ^ p) ^ ((1 : ℝ) / p) := by
  rw [Lp.norm_toLp, toReal_eLpNorm]
  have hae : AEStronglyMeasurable (Set.IccExtend zero_le_one f) volume :=
    (continuous_IccExtend_iff.mpr f.continuous).aestronglyMeasurable
  rw [show (p : ℝ≥0∞) = ((p : NNReal) : ℝ≥0∞) by simp, lpNorm_nnreal_eq_integral_norm_rpow
    (Nat.cast_ne_zero.mpr hp) (hae.mono_measure Measure.restrict_le_self)]
  simp_rw [Real.norm_eq_abs, NNReal.coe_natCast, Real.rpow_natCast, hpow,
    ← intervalIntegral.integral_of_le zero_le_one, one_div]

theorem norm_toLp4 (f : L4ContinuousIcc) : ‖toLp4 f‖ = l4NormIcc f.toContinuousMap := by
  rw [toLp4_apply]
  refine (norm_toLp_even 4 (by norm_num) fun x ↦ ?_).trans (by rw [l4NormIcc_def]; norm_num)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

theorem norm_toLp2 (f : L4ContinuousIcc) : ‖toLp2 f‖ = l2NormIcc f.toContinuousMap := by
  rw [toLp2_apply]
  exact (norm_toLp_even 2 (by norm_num) fun x ↦ sq_abs _).trans (by rw [l2NormIcc_def]; norm_num)

noncomputable instance instNormedAddCommGroupL4ContinuousIcc :
    NormedAddCommGroup L4ContinuousIcc :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  NormedAddCommGroup.induced L4ContinuousIcc
    (Lp ℝ 4 (volume.restrict (Set.Ioc (0 : ℝ) 1))) toLp4 toLp4_injective

noncomputable instance instNormedSpaceL4ContinuousIcc : NormedSpace ℝ L4ContinuousIcc where
  norm_smul_le c f := by
    let _ : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    change ‖toLp4 (c • f)‖ ≤ ‖c‖ * ‖toLp4 f‖; rw [map_smul, norm_smul]

@[simp] theorem norm_L4ContinuousIcc (f : L4ContinuousIcc) :
    ‖f‖ = l4NormIcc f.toContinuousMap := norm_toLp4 f

/-- Standard information `Λ^std` on `L4ContinuousIcc`. -/
def standardInfoL4 : Set (L4ContinuousIcc → ℝ) :=
  { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f.toContinuousMap x }

theorem standardInfoL4_def :
    standardInfoL4 = { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f.toContinuousMap x } := by
  rw [standardInfoL4]

@[simp] theorem mem_standardInfoL4_iff (L : L4ContinuousIcc → ℝ) :
    L ∈ standardInfoL4 ↔ ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f.toContinuousMap x := by
  rw [standardInfoL4_def]; rfl

/-- Integration operator `S : L4ContinuousIcc → ℝ`. -/
def integralFunctionalL4 (f : L4ContinuousIcc) : ℝ := integralFunctionalIcc f.toContinuousMap

theorem integralFunctionalL4_def (f : L4ContinuousIcc) :
    integralFunctionalL4 f = integralFunctionalIcc f.toContinuousMap := by rw [integralFunctionalL4]

@[simp] theorem integralFunctionalL4_zero : integralFunctionalL4 0 = 0 := by
  rw [integralFunctionalL4_def, toContinuousMap_zero, integralFunctionalIcc_zero]

theorem mem_kurtosisCone_iff_mem_inflationCone (t : ℝ) (f : L4ContinuousIcc) :
    f.toContinuousMap ∈ kurtosisCone t ↔ f ∈ inflationCone toLp2 t := by
  rw [mem_kurtosisCone_iff, mem_inflationCone_iff, norm_L4ContinuousIcc, norm_toLp2]

end NormedDomain

/-! ### 3. Avoiding Bump Construction and Negative Solvability Theorems -/

section NegativeResults

private noncomputable def bumpFactor (X : Finset ℝ) (η x : ℝ) : ℝ :=
  ∏ p ∈ X, min 1 (|x - p| / η)

private lemma continuous_bumpFactor (X : Finset ℝ) (η : ℝ) : Continuous (bumpFactor X η) := by
  unfold bumpFactor; fun_prop

private lemma bumpFactor_nonneg (X : Finset ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 ≤ bumpFactor X η x :=
  Finset.prod_nonneg fun _ _ ↦ le_min zero_le_one (div_nonneg (abs_nonneg _) hη.le)

private lemma bumpFactor_le_one (X : Finset ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    bumpFactor X η x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ le_min zero_le_one (div_nonneg (abs_nonneg _) hη.le))
    (fun _ _ ↦ min_le_left _ _)

private lemma one_sub_sum_indicators_le_pow (X : Finset ℝ) {η : ℝ} (hη : 0 < η) (k : ℕ) (x : ℝ) :
    1 - ∑ p ∈ X, (Set.Ioo (p - η) (p + η)).indicator (fun _ ↦ (1 : ℝ)) x ≤
      bumpFactor X η x ^ k := by
  by_cases hx : ∃ p ∈ X, x ∈ Set.Ioo (p - η) (p + η)
  · rcases hx with ⟨p, hpX, hpx⟩
    have hle : 1 ≤ ∑ q ∈ X, (Set.Ioo (q - η) (q + η)).indicator (fun _ ↦ (1 : ℝ)) x := by
      simpa [Set.indicator_of_mem hpx] using Finset.single_le_sum (f := fun q ↦
        (Set.Ioo (q - η) (q + η)).indicator (fun _ ↦ (1 : ℝ)) x)
        (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hpX
    linarith [pow_nonneg (bumpFactor_nonneg X hη x) k]
  · push Not at hx
    have hsum : ∑ p ∈ X, (Set.Ioo (p - η) (p + η)).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
      Finset.sum_eq_zero fun p hpX ↦ Set.indicator_of_notMem (hx p hpX) _
    have hprod : bumpFactor X η x = 1 := Finset.prod_eq_one fun p hpX ↦ min_eq_left
      ((one_le_div hη).mpr <| not_lt.mp fun hlt ↦
        hx p hpX (by constructor <;> linarith [abs_lt.mp hlt]))
    rw [hsum, sub_zero, hprod, one_pow]

private lemma bumpFactor_pow_integral_ge (X : Finset ℝ) {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) :
    1 - δ ≤ ∫ x in (0 : ℝ)..1, bumpFactor X (δ / (2 * ((X.card : ℝ) + 1))) x ^ k := by
  set η : ℝ := δ / (2 * ((X.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  let ind : ℝ → ℝ → ℝ := fun p x ↦ (Set.Ioo (p - η) (p + η)).indicator (fun _ ↦ (1 : ℝ)) x
  have hind_int : ∀ p : ℝ, Integrable (ind p) volume := fun p ↦
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo
  have hind_le : ∀ p : ℝ, ∫ x in (0 : ℝ)..1, ind p x ≤ 2 * η := fun p ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hs : MeasurableSet (Set.Ioo (p - η) (p + η)) := measurableSet_Ioo
    have hi := integral_indicator_const (1 : ℝ) hs (μ := volume)
    simp only [smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ p + η - (p - η))] at hi
    calc ∫ x in Set.Ioc 0 1, ind p x
        ≤ ∫ x, ind p x := setIntegral_le_integral (hind_int p)
            (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      _ = 2 * η := by simpa [ind] using hi.trans (by ring)
  have hsum_int : IntervalIntegrable (fun x ↦ ∑ p ∈ X, ind p x) volume 0 1 := by
    simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum X fun p _ ↦ (hind_int p).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.intervalIntegrable (μ := volume) 0 1).sub hsum_int)
    (((continuous_bumpFactor X η).pow k).intervalIntegrable 0 1)
    (fun x _ ↦ one_sub_sum_indicators_le_pow X hη k x)
  simp only [Pi.pow_apply] at hmono
  have hsum_eq : ∫ x in (0 : ℝ)..1, (1 - ∑ p ∈ X, ind p x) =
      1 - ∑ p ∈ X, ∫ x in (0 : ℝ)..1, ind p x := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) hsum_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_finsetSum fun p _ ↦ (hind_int p).intervalIntegrable]
  have hsum_le : ∑ p ∈ X, ∫ x in (0 : ℝ)..1, ind p x ≤ δ :=
    (Finset.sum_le_sum fun p _ ↦ hind_le p).trans <| by
      simp only [Finset.sum_const, nsmul_eq_mul, η]
      have hden : (X.card : ℝ) + 1 ≠ 0 := by positivity
      rw [show (X.card : ℝ) * (2 * (δ / (2 * ((X.card : ℝ) + 1)))) =
        ((X.card : ℝ) / ((X.card : ℝ) + 1)) * δ from by field_simp]
      exact mul_le_of_le_one_left hδ0.le ((div_le_one (by positivity)).mpr (by linarith))
  linarith

/-- Given any finite set of nodes `X : Finset ℝ`, amplitude `c ≥ 0`, and `0 < δ < 1`, there is a
continuous function `f ∈ C([0, 1], ℝ)` with `0 ≤ f ≤ c`, `f = 0` on `X ∩ [0, 1]`,
`∫_0^1 f ≥ c (1 - δ)`, `‖f‖₄ ≤ c`, and `‖f‖₂ ≥ c (1 - δ)^{1/2}`. -/
theorem exists_boundedKurtosis_avoiding (X : Finset ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ x : Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ c) ∧
      (∀ x ∈ X, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ = 0) ∧
      c * (1 - δ) ≤ integralFunctionalIcc f ∧ l4NormIcc f ≤ c ∧
      c * (1 - δ) ^ ((1 : ℝ) / 2) ≤ l2NormIcc f := by
  let η : ℝ := δ / (2 * ((X.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ c * bumpFactor X η x.1,
    continuous_const.mul ((continuous_bumpFactor X η).comp continuous_subtype_val)⟩
  have hIcc : Set.EqOn (Set.IccExtend zero_le_one f) (fun x ↦ c * bumpFactor X η x)
      (Set.uIcc 0 1) := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx; rw [Set.IccExtend_of_mem zero_le_one f hx]; rfl
  refine ⟨f, fun x ↦ ⟨mul_nonneg hc (bumpFactor_nonneg X hη x.1),
      mul_le_of_le_one_right hc (bumpFactor_le_one X hη x.1)⟩,
    fun x hxX _ ↦ by
      change c * bumpFactor X η x = 0; rw [bumpFactor, Finset.prod_eq_zero hxX (by simp), mul_zero],
    ?_, ?_, ?_⟩
  · rw [integralFunctionalIcc_def, intervalIntegral.integral_congr hIcc,
      intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using bumpFactor_pow_integral_ge X hδ0 1) hc
  · rw [l4NormIcc_def, intervalIntegral.integral_congr (fun x hx ↦
          (congrArg (· ^ 4) (hIcc hx)).trans (mul_pow _ _ _)),
        intervalIntegral.integral_const_mul]
    have hub : ∫ x in (0 : ℝ)..1, bumpFactor X η x ^ 4 ≤ 1 := by
      simpa using intervalIntegral.integral_mono_on zero_le_one
        (((continuous_bumpFactor X η).pow 4).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable (μ := volume) 0 1) fun x _ ↦
          pow_le_one₀ (bumpFactor_nonneg X hη x) (bumpFactor_le_one X hη x)
    have hrpow : (c ^ 4 * ∫ x in (0 : ℝ)..1, bumpFactor X η x ^ 4) ^ ((1 : ℝ) / 4) ≤
        (c ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow
      (mul_nonneg (pow_nonneg hc 4)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity))
      (by simpa using mul_le_mul_of_nonneg_left hub (pow_nonneg hc 4)) (by norm_num)
    exact hrpow.trans_eq (by rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast hc (by norm_num)])
  · rw [l2NormIcc_def, intervalIntegral.integral_congr (fun x hx ↦
          (congrArg (· ^ 2) (hIcc hx)).trans (mul_pow _ _ _)),
        intervalIntegral.integral_const_mul]
    have hrpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc 2) (by linarith))
      (mul_le_mul_of_nonneg_left (bumpFactor_pow_integral_ge X hδ0 2) (pow_nonneg hc 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans (le_of_eq ?_) hrpow
    rw [Real.mul_rpow (pow_nonneg hc 2) (by linarith),
      show ((1 : ℝ) / 2) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hc (by norm_num)]

/-- Quantitative lower bound for Section 4.1 (`L1186-1195`): for `t > 1`, `ε > 0`, and any
variable-cardinality algorithm `A`, taking `δ := min (1/4) ((1 - t⁻¹^2)/2)` produces
`f ∈ kurtosisCone t` with `A.eval f = A.eval 0` and error at least `2 * ε * (1 - δ) > ε`. -/
theorem exists_kurtosisCone_witness_error (t : ℝ) (ht : 1 < t) (ε : ℝ) (hε : 0 < ε)
    (A : VarAlg ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ℝ standardInfoIcc (kurtosisCone t)) :
    let δ : ℝ := min (1 / 4) ((1 - t⁻¹ ^ 2) / 2)
    ∃ f ∈ kurtosisCone t, A.eval f = A.eval 0 ∧
      2 * ε * (1 - δ) ≤
        max ‖integralFunctionalIcc f - A.eval f‖ ‖integralFunctionalIcc 0 - A.eval 0‖ ∧
      ε < 2 * ε * (1 - δ) := by
  classical
  intro δ
  have ht_pos : 0 < t := by linarith
  have ht_inv_sq_lt : t⁻¹ ^ 2 < 1 := by
    have := inv_lt_one_of_one_lt₀ ht; nlinarith [inv_pos.mpr ht_pos]
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδt : δ ≤ (1 - t⁻¹ ^ 2) / 2 := min_le_right _ _
  have hx : ∀ k : Fin (A.info.cost 0), ∃ x : Set.Icc (0 : ℝ) 1,
      A.info.nextMeas (evalStream A.info.nextMeas 0 k.1) = fun f ↦ f x := fun k ↦
    (mem_standardInfoIcc_iff _).mp
      (A.info.mem_pool _ (A.info.stop_evalStream_lt_cost (zero_mem_kurtosisCone t) k.2))
  choose nodes hnodes using hx
  let X : Finset ℝ := Finset.univ.image fun k : Fin (A.info.cost 0) ↦ (nodes k).1
  obtain ⟨f, _, hfX, hSf, hf4, hf2⟩ :=
    exists_boundedKurtosis_avoiding X (c := 4 * ε) (δ := δ) (by linarith) hδ0 (by linarith)
  have hsqrt_ge : t⁻¹ ≤ (1 - δ) ^ ((1 : ℝ) / 2) :=
    le_trans (le_of_eq (by rw [show ((1 : ℝ) / 2) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (inv_pos.mpr ht_pos).le (by norm_num)]))
      (Real.rpow_le_rpow (sq_nonneg t⁻¹) (by linarith : t⁻¹ ^ 2 ≤ 1 - δ) (by norm_num))
  have hf_cone : f ∈ kurtosisCone t := by
    rw [mem_kurtosisCone_iff]
    calc l4NormIcc f ≤ 4 * ε := hf4
      _ = t * ((4 * ε) * t⁻¹) := by have ht_ne : t ≠ 0 := ht_pos.ne'; field_simp
      _ ≤ t * ((4 * ε) * (1 - δ) ^ ((1 : ℝ) / 2)) := by gcongr
      _ ≤ t * l2NormIcc f := mul_le_mul_of_nonneg_left hf2 ht_pos.le
  have hA_eq : A.eval f = A.eval 0 := by
    have hinfo := A.info.eval_eq_of_forall_eq hf_cone (zero_mem_kurtosisCone t) fun k hk ↦ by
      rw [hnodes ⟨k, hk⟩]
      exact hfX _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (nodes ⟨k, hk⟩).2
    rw [VarAlg.eval_def, VarAlg.eval_def, hinfo.2]
  have hmax_ge : 2 * ε * (1 - δ) ≤
      max ‖integralFunctionalIcc f - A.eval f‖ ‖integralFunctionalIcc 0 - A.eval 0‖ := by
    have htri := abs_sub (integralFunctionalIcc f - A.eval f) (integralFunctionalIcc 0 - A.eval 0)
    rw [show (integralFunctionalIcc f - A.eval f) - (integralFunctionalIcc 0 - A.eval 0) =
      integralFunctionalIcc f from by rw [hA_eq, integralFunctionalIcc_zero]; ring,
      integralFunctionalIcc_zero, zero_sub, abs_neg] at htri
    simp only [Real.norm_eq_abs, integralFunctionalIcc_zero, zero_sub, norm_neg]
    linarith [le_abs_self (integralFunctionalIcc f),
      le_max_left |integralFunctionalIcc f - A.eval f| |A.eval 0|,
      le_max_right |integralFunctionalIcc f - A.eval f| |A.eval 0|]
  exact ⟨f, hf_cone, hA_eq, hmax_ge, by nlinarith⟩

/-- For every `t > 1` and `ε > 0`, no variable-cardinality algorithm using `Λ^std` is
`ε`-approximating for integration on `kurtosisCone t`. -/
theorem boundedKurtosis_not_isEpsApprox (t : ℝ) (ht : 1 < t) (ε : ℝ) (hε : 0 < ε)
    (A : VarAlg ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ℝ standardInfoIcc (kurtosisCone t)) :
    ¬ IsEpsApprox A integralFunctionalIcc ε := by
  intro hA
  obtain ⟨f, hf, _, hmax, _⟩ := exists_kurtosisCone_witness_error t ht ε hε A
  linarith [max_le (hA f hf) (hA 0 (zero_mem_kurtosisCone t))]

/-- **Section 4.1 main negative result**: for `t > 1`, the bounded-kurtosis integration problem
`(∫₀¹, 𝒞_t, Λ^std)` is not weakly solvable. -/
theorem boundedKurtosis_not_weaklySolvable (t : ℝ) (ht : 1 < t) :
    ¬ IsWeaklySolvable (𝕂 := ℝ) integralFunctionalIcc (kurtosisCone t) standardInfoIcc := by
  intro hws; obtain ⟨A, hA⟩ := hws 1 zero_lt_one
  exact boundedKurtosis_not_isEpsApprox t ht 1 zero_lt_one A hA

/-- Equivalent formulation on `L4ContinuousIcc` with `inflationCone toLp2 t`. -/
theorem boundedKurtosis_inflationCone_not_weaklySolvable (t : ℝ) (ht : 1 < t) :
    ¬ IsWeaklySolvable (𝕂 := ℝ) integralFunctionalL4 (inflationCone toLp2 t) standardInfoL4 := by
  intro hws; refine boundedKurtosis_not_weaklySolvable t ht fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := hws ε hε
  have hstream : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ n,
      evalStream (fun y f ↦ A.info.nextMeas y ⟨f⟩) g n = evalStream A.info.nextMeas ⟨g⟩ n := by
    intro g n; induction n with | zero => rfl | succ n ih => simp [evalStream_succ, ih]
  let N : VarInfoMapping ℝ C(Set.Icc (0 : ℝ) 1, ℝ) standardInfoIcc (kurtosisCone t) := {
    nextMeas := fun y f ↦ A.info.nextMeas y ⟨f⟩
    stop := A.info.stop
    mem_pool := fun y hy ↦ by
      rcases (mem_standardInfoL4_iff _).mp (A.info.mem_pool y hy) with ⟨x, hx⟩
      exact ⟨x, funext fun f ↦ congrFun hx ⟨f⟩⟩
    terminates := fun f hf ↦ by
      obtain ⟨n, hn⟩ := A.info.terminates ⟨f⟩ ((mem_kurtosisCone_iff_mem_inflationCone t ⟨f⟩).mp hf)
      exact ⟨n, by rw [hstream f n]; exact hn⟩ }
  refine ⟨⟨N, A.recovery⟩, fun f hf ↦ ?_⟩
  have hf' : (⟨f⟩ : L4ContinuousIcc) ∈ inflationCone toLp2 t :=
    (mem_kurtosisCone_iff_mem_inflationCone t ⟨f⟩).mp hf
  have hcost : N.cost f = A.info.cost ⟨f⟩ := (N.cost_eq_iff hf).mpr
    ⟨by simpa only [N, hstream f] using A.info.stop_evalStream_cost hf',
     fun k hk ↦ by simpa only [N, hstream f] using A.info.stop_evalStream_lt_cost hf' hk⟩
  have heval : (⟨N, A.recovery⟩ :
      VarAlg ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ℝ standardInfoIcc (kurtosisCone t)).eval f = A.eval ⟨f⟩ := by
    simp only [VarAlg.eval_def, VarInfoMapping.eval_def, hcost]
    exact congrArg A.recovery (hstream f _)
  simpa [heval, integralFunctionalL4_def] using hA ⟨f⟩ hf'

private lemma exists_unitBall_avoiding_alg {𝒢 : Type*} {n : ℕ}
    (A : Alg n ℝ L4ContinuousIcc 𝒢 standardInfoL4) :
    ∃ f : L4ContinuousIcc, f ∈ Metric.closedBall (0 : L4ContinuousIcc) 1 ∧
      A.eval f = A.eval 0 ∧ (3 / 4 : ℝ) ≤ integralFunctionalL4 f ∧
      ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ≤ ‖toLp2 f‖ := by
  classical
  have hx : ∀ j : Fin n, ∃ x : Set.Icc (0 : ℝ) 1,
      A.info.selector j (fun i : Fin j.1 ↦ A.info.eval 0 ⟨i.1, i.2.trans j.2⟩) =
        fun f ↦ f.toContinuousMap x := fun j ↦ (mem_standardInfoL4_iff _).mp (A.info.mem_pool j _)
  choose nodes hnodes using hx
  let X : Finset ℝ := Finset.univ.image fun j : Fin n ↦ (nodes j).1
  obtain ⟨f₀, _, hfX, hSf, hf4, hf2⟩ :=
    exists_boundedKurtosis_avoiding X (c := 1) (δ := 1 / 4) zero_le_one (by norm_num) (by norm_num)
  let f : L4ContinuousIcc := ⟨f₀⟩
  have hinfo_val : ∀ k (hk : k < n), A.info.eval f ⟨k, hk⟩ = A.info.eval 0 ⟨k, hk⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk; rw [A.info.eval_apply f ⟨k, hk⟩, A.info.eval_apply 0 ⟨k, hk⟩]
        rw [show (fun i : Fin k ↦ A.info.eval f ⟨i.1, i.2.trans hk⟩) =
            fun i : Fin k ↦ A.info.eval 0 ⟨i.1, i.2.trans hk⟩ from
          funext fun i ↦ ih i.1 i.2 (i.2.trans hk), hnodes ⟨k, hk⟩]
        exact hfX _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨k, hk⟩)) (nodes ⟨k, hk⟩).2
  have heval : A.info.eval f = A.info.eval 0 := funext fun j ↦ hinfo_val j.1 j.2
  refine ⟨f, ?_, by simp [Alg.eval_apply, heval], ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_L4ContinuousIcc]; exact hf4
  · rw [integralFunctionalL4_def]; linarith
  · rw [norm_toLp2]; linarith

private lemma norm_sub_le_of_worstCaseErr {ℱ 𝒢 : Type*} [NormedAddCommGroup 𝒢]
    {A S : ℱ → 𝒢} {F : Set ℱ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : worstCaseErr A S F ≤ ENNReal.ofReal ε) {f : ℱ} (hf : f ∈ F) :
    ‖S f - A f‖ ≤ ε := by
  have hle := (le_iSup₂_of_le f hf le_rfl).trans hA
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hle

/-- As remarked in Section 4.1 (`L1182`), the integration problem on the `L⁴([0, 1])` unit ball
with standard information is not uniformly solvable (so Theorem 2 does not apply). -/
theorem not_isUniformlySolvable_integral_unitBall :
    ¬ IsUniformlySolvable (𝕂 := ℝ) integralFunctionalL4
      (Metric.closedBall (0 : L4ContinuousIcc) 1) standardInfoL4 := by
  intro h; obtain ⟨n, A, hA⟩ := h (1 / 4) (by norm_num)
  obtain ⟨f, hf_ball, hA_eq, hSf, _⟩ := exists_unitBall_avoiding_alg A
  have err_f := norm_sub_le_of_worstCaseErr (by norm_num) hA hf_ball
  have err_0 := norm_sub_le_of_worstCaseErr (by norm_num) hA
    (Metric.mem_closedBall_self (x := (0 : L4ContinuousIcc)) zero_le_one)
  rw [hA_eq, Real.norm_eq_abs] at err_f
  rw [integralFunctionalL4_zero, zero_sub, norm_neg, Real.norm_eq_abs] at err_0
  have hadd := abs_add_le (integralFunctionalL4 f - A.eval 0) (A.eval 0)
  rw [sub_add_cancel] at hadd; linarith [le_abs_self (integralFunctionalL4 f)]

/-- As remarked in Section 4.1 (`L1182`), the `L²`-embedding `T : L4ContinuousIcc → L²([0, 1])`
on the `L⁴([0, 1])` unit ball with standard information is not uniformly solvable. -/
theorem not_isUniformlySolvable_toLp2_unitBall :
    ¬ IsUniformlySolvable (𝕂 := ℝ) toLp2
      (Metric.closedBall (0 : L4ContinuousIcc) 1) standardInfoL4 := by
  intro h; obtain ⟨n, A, hA⟩ := h (1 / 4) (by norm_num)
  obtain ⟨f, hf_ball, hA_eq, _, hTf⟩ := exists_unitBall_avoiding_alg A
  have err_f := norm_sub_le_of_worstCaseErr (by norm_num) hA hf_ball
  have err_0 := norm_sub_le_of_worstCaseErr (by norm_num) hA
    (Metric.mem_closedBall_self (x := (0 : L4ContinuousIcc)) zero_le_one)
  rw [hA_eq] at err_f; rw [map_zero, zero_sub, norm_neg] at err_0
  have htri : ‖toLp2 f‖ ≤ ‖toLp2 f - A.eval 0‖ + ‖A.eval 0‖ := by
    simpa using norm_add_le (toLp2 f - A.eval 0) (A.eval 0)
  have hsq : ((3 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 3 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) ((1 : ℝ) / 2)]

end NegativeResults

end Papers.arxiv_2311_15767
