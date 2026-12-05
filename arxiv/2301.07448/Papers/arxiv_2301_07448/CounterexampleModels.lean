module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07448.Defs
public import PaperLib.Analysis.HarmonicAnalysis.GroupZakTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Concrete Harmonic-Analysis Counterexample Models for MG Frames

This module constructs shared concrete models on `XDual = PontryaginDual Γℤ` (with normalized
Haar probability measure `μDual = TauCeti.haarProb XDual`) and
`HCoset = L²(ℤ \ ℝ, rightCosetMeasure)`, proves the general `IsParsevalDetermining` and
separability results for countable discrete abelian groups, establishes `L¹`/`L²` blow-up and
integrability properties of `dFun α = ‖(α γ₁ : ℂ) - 1‖ / 2`, and builds the generator families
`A_e₀` and `B_rot w` used in the counterexamples of S. Sarkar and N. K. Shukla,
*A characterization of MG Dual frames using infimum cosine angle* (`arXiv:2301.07448v1`).

## Main declarations

* `Papers.«arxiv-2301.07448».isParsevalDetermining_dualEvalLp`,
  `Papers.«arxiv-2301.07448».separableSpace_lp_haarProb`.
* `Papers.«arxiv-2301.07448».Γℤ`, `Papers.«arxiv-2301.07448».μℝ`,
  `Papers.«arxiv-2301.07448».XDual`, `Papers.«arxiv-2301.07448».μDual`,
  `Papers.«arxiv-2301.07448».HCoset`, `Papers.«arxiv-2301.07448».e₀`,
  `Papers.«arxiv-2301.07448».e₁`.
* `Papers.«arxiv-2301.07448».dFun`, `Papers.«arxiv-2301.07448».ae_dFun_pos`,
  `Papers.«arxiv-2301.07448».lintegral_inv_dFun_eq_top`,
  `Papers.«arxiv-2301.07448».lintegral_inv_dFun_sq_eq_top`,
  `Papers.«arxiv-2301.07448».measure_dFun_lt_pos`,
  `Papers.«arxiv-2301.07448».measure_sqrt_dFun_lt_pos`,
  `Papers.«arxiv-2301.07448».measure_dFun_lt_inv_two_pow_le`,
  `Papers.«arxiv-2301.07448».measure_dFun_eq_zero`,
  `Papers.«arxiv-2301.07448».measure_dFun_le_inv_two_pow`,
  `Papers.«arxiv-2301.07448».lintegral_inv_sqrt_dFun_lt_top`,
  `Papers.«arxiv-2301.07448».memLp_inv_sqrt_sqrt_dFun`.
* `Papers.«arxiv-2301.07448».rotVec`, `Papers.«arxiv-2301.07448».A_e₀`,
  `Papers.«arxiv-2301.07448».B_rot`,
  `Papers.«arxiv-2301.07448».isContinuousFrame_mgSpace_of_ae_norm_eq_one`,
  `Papers.«arxiv-2301.07448».isRieszBasis_mgSpace_of_ae_norm_eq_one`,
  `Papers.«arxiv-2301.07448».infCosineAngle_rangeFunction_A_e₀_B_rot_ae`,
  `Papers.«arxiv-2301.07448».infCosineAngle_mgSpace_A_e₀_B_rot_eq_zero`,
  `Papers.«arxiv-2301.07448».not_exists_local_reproducing_dFun`,
  `Papers.«arxiv-2301.07448».not_exists_local_biorthogonal_dFun`,
  `Papers.«arxiv-2301.07448».exists_local_frames_reproducing_sqrt_dFun`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2301.07448v1`), Section 1 & Section 4.
Verified under standard Lean axioms. Formalization notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

section GeneralDual

/-- For any countable discrete commutative group `Γ`, `dualEvalLp` on `PontryaginDual Γ` is
Parseval determining with respect to counting measure on `Γ`. -/
theorem isParsevalDetermining_dualEvalLp {Γ : Type*} [Group Γ] [IsMulCommutative Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Countable Γ]
    [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)] :
    IsParsevalDetermining (TauCeti.haarProb (PontryaginDual Γ)) (Measure.count : Measure Γ)
      (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ) := by
  rw [isParsevalDetermining_iff]; intro f hf
  exact ⟨(PontryaginDual.measurable_integral_mul_star_dualEvalLp f).aestronglyMeasurable,
    PontryaginDual.lintegral_count_enorm_integral_mul_star_dualEvalLp_sq hf⟩

/-- For countable discrete `Γ` and separable `E`, `Lp E 2 (haarProb Γ̂)` is separable. -/
theorem separableSpace_lp_haarProb {Γ E : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [Countable Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (Lp E 2 (TauCeti.haarProb (PontryaginDual Γ))) := by
  have _ : SecondCountableTopology Γ :=
    TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun x : Γ ↦ ({x} : Set Γ))
      (fun _ ↦ isOpen_discrete _) (by ext x; simp)
  have _ : PolishSpace (PontryaginDual Γ) := inferInstance
  have _ : SecondCountableTopology (PontryaginDual Γ) := inferInstance
  have _ : MeasurableSpace.CountablyGenerated (PontryaginDual Γ) := inferInstance
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

end GeneralDual

section ConcreteModel

/-- The integer lattice subgroup `ℤ ≤ Multiplicative ℝ`. -/
abbrev Γℤ : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))

/-- Lebesgue Haar measure on `Multiplicative ℝ`. -/
abbrev μℝ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))

scoped instance instDiscreteTopologyΓℤ : DiscreteTopology Γℤ := by
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  refine ⟨Multiplicative.toAdd ⁻¹' Ioo (-1 : ℝ) 1,
    isOpen_Ioo.preimage Homeomorph.ofAdd.symm.continuous, ?_⟩
  ext ⟨g, hg⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  simp only [mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one,
    ← ofAdd_zsmul, zsmul_eq_mul, mul_one, toAdd_ofAdd, ofAdd_eq_one, Int.cast_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hk ↦ by simp [hk]⟩
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < 1 := by exact_mod_cast h2
  omega

scoped instance instCountableΓℤ : Countable Γℤ := Function.Surjective.countable
  (f := fun k : ℤ ↦ (⟨Multiplicative.ofAdd (k : ℝ), k, by simp [← ofAdd_zsmul]⟩ : Γℤ))
  fun ⟨_, k, rfl⟩ ↦ ⟨k, by simp [← ofAdd_zsmul]⟩

scoped instance instDiscreteMeasurableSpaceΓℤ : DiscreteMeasurableSpace Γℤ := by
  have _ : BorelSpace Γℤ := Subtype.borelSpace _; infer_instance

scoped instance instSMulInvariantMeasureΓℤ : SMulInvariantMeasure Γℤ (Multiplicative ℝ) μℝ :=
  ⟨fun γ s _ ↦ measure_preimage_mul μℝ (γ : Multiplicative ℝ) s⟩

/-- The Pontryagin dual `Γℤ̂ ≅ ℝ / ℤ` of the integer lattice. -/
abbrev XDual : Type := PontryaginDual Γℤ

/-- Canonical Borel measurable space on `XDual`. -/
scoped instance instMeasurableSpaceXDual : MeasurableSpace XDual := borel XDual
scoped instance instBorelSpaceXDual : BorelSpace XDual := ⟨rfl⟩

/-- Normalized Haar probability measure on `XDual`. -/
abbrev μDual : Measure XDual := TauCeti.haarProb XDual

/-- The Hilbert space `L²(ℤ \ ℝ, rightCosetMeasure)` of coset fibers. -/
abbrev HCoset : Type := Lp ℂ 2 (rightCosetMeasure Γℤ μℝ)

theorem separableSpace_lp_μDual : TopologicalSpace.SeparableSpace (Lp ℂ 2 μDual) :=
  separableSpace_lp_haarProb

theorem separableSpace_HCoset : TopologicalSpace.SeparableSpace HCoset := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩; infer_instance

theorem isParsevalDetermining_XDual : IsParsevalDetermining μDual (Measure.count : Measure Γℤ)
    (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) := isParsevalDetermining_dualEvalLp

/-- The fundamental generator `1 ∈ Γℤ`. -/
def γ₁ : Γℤ := ⟨Multiplicative.ofAdd (1 : ℝ), Subgroup.mem_zpowers _⟩

private lemma isFundamentalDomain_unitInterval :
    IsFundamentalDomain Γℤ (Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1) μℝ := by
  refine IsFundamentalDomain.mk' (measurableSet_Ico.preimage
    Homeomorph.ofAdd.symm.continuous.measurable).nullMeasurableSet fun x ↦ ?_
  refine ⟨⟨Multiplicative.ofAdd (-(⌊Multiplicative.toAdd x⌋ : ℝ)),
    -⌊Multiplicative.toAdd x⌋, by simp [← ofAdd_zsmul]⟩,
    ⟨by simpa [Subgroup.smul_def, ← ofAdd_zsmul] using Int.floor_le (Multiplicative.toAdd x),
      by simp [Subgroup.smul_def]⟩, ?_⟩
  rintro ⟨_, ⟨k, rfl⟩⟩ hk; ext
  simp only [← ofAdd_zsmul, zsmul_eq_mul, mul_one] at hk ⊢
  change (k : ℝ) + Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1 at hk
  have heq : ⌊Multiplicative.toAdd x⌋ = -k := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast (by linarith [hk.1] : (-k : ℝ) ≤ Multiplicative.toAdd x),
     by exact_mod_cast (by linarith [hk.2] : Multiplicative.toAdd x < (-k : ℝ) + 1)⟩
  simp [show k = -⌊Multiplicative.toAdd x⌋ by omega]

private def cosetIco (a b : ℝ) : Set (RightCosetQuotient Γℤ) :=
  rightCosetMk Γℤ '' (Multiplicative.toAdd ⁻¹' Ico a b)

private lemma measurableSet_cosetIco (a b : ℝ) : MeasurableSet (cosetIco a b) := by
  rw [cosetIco, measurableSet_quotient]
  have hpre : Quotient.mk (MulAction.orbitRel Γℤ (Multiplicative ℝ)) ⁻¹'
      (rightCosetMk Γℤ '' (Multiplicative.toAdd ⁻¹' Ico a b)) =
      ⋃ γ : Γℤ, ((γ : Multiplicative ℝ) * ·) ⁻¹' (Multiplicative.toAdd ⁻¹' Ico a b) := by
    ext x; simp only [mem_preimage, mem_image, mem_iUnion]
    have hmk : ∀ y : Multiplicative ℝ,
        Quotient.mk (MulAction.orbitRel Γℤ (Multiplicative ℝ)) y = rightCosetMk Γℤ y :=
      fun y ↦ (rightCosetMk_def Γℤ y).symm
    simp_rw [hmk, rightCosetMk_eq_iff]
    exact ⟨fun ⟨y, hy, γ, h⟩ ↦ ⟨γ, h ▸ hy⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨(γ : Multiplicative ℝ) * x, hγ, γ, rfl⟩⟩
  rw [hpre]; exact MeasurableSet.iUnion fun _ ↦
    (measurableSet_Ico.preimage Homeomorph.ofAdd.symm.continuous.measurable).preimage
      (continuous_const_mul _).measurable

private lemma disjoint_cosetIco_halves : Disjoint (cosetIco 0 (1 / 2)) (cosetIco (1 / 2) 1) := by
  rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (rightCosetMk_eq_iff Γℤ).mp hyx
  change Multiplicative.toAdd x ∈ Ico (0 : ℝ) (1 / 2) at hx
  change Multiplicative.toAdd y ∈ Ico (1 / 2 : ℝ) 1 at hy
  have hadd : (k : ℝ) + Multiplicative.toAdd x = Multiplicative.toAdd y := by
    simpa [← ofAdd_zsmul] using congrArg Multiplicative.toAdd hk
  have hk0 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hx.2, hy.1] : (-1 : ℝ) < k)
  have hk1 : k < 1 := by exact_mod_cast (by linarith [hx.1, hy.2] : (k : ℝ) < 1)
  have hkzero : k = 0 := by omega
  subst hkzero; simp only [Int.cast_zero, zero_add] at hadd; linarith [hx.2, hy.1]

private lemma rightCosetMeasure_cosetIco (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    rightCosetMeasure Γℤ μℝ (cosetIco a b) = ENNReal.ofReal (b - a) := by
  have hU_meas := measurableSet_cosetIco a b
  rw [rightCosetMeasure_apply Γℤ μℝ hU_meas,
    (isFundamentalDomain_borelFundamentalDomain Γℤ μℝ).measure_set_eq
      isFundamentalDomain_unitInterval (hU_meas.preimage (measurable_rightCosetMk Γℤ)) fun γ ↦ by
        ext x; simp [Subgroup.smul_def, rightCosetMk_mul_left]]
  have hinter : rightCosetMk Γℤ ⁻¹' cosetIco a b ∩ (Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1) =
      Multiplicative.toAdd ⁻¹' Ico a b := by
    ext x; simp only [cosetIco, mem_inter_iff, mem_preimage, mem_image, rightCosetMk_eq_iff]
    refine ⟨?_, fun hx ↦ ⟨⟨x, hx, 1, by simp⟩, ⟨ha.trans hx.1, hx.2.trans_le hb⟩⟩⟩
    rintro ⟨⟨y, hy, ⟨_, k, rfl⟩, hky⟩, hxI⟩
    change Multiplicative.toAdd y ∈ Ico a b at hy
    change Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1 at hxI
    have hadd : (k : ℝ) + Multiplicative.toAdd x = Multiplicative.toAdd y := by
      simpa [← ofAdd_zsmul] using congrArg Multiplicative.toAdd hky
    have hk0 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hxI.2, hy.1] : (-1 : ℝ) < k)
    have hk1 : k < 1 := by exact_mod_cast (by linarith [hxI.1, hy.2] : (k : ℝ) < 1)
    have hkzero : k = 0 := by omega
    subst hkzero; simp only [Int.cast_zero, zero_add] at hadd
    change Multiplicative.toAdd x ∈ Ico a b; rwa [hadd]
  rw [hinter]; exact Real.volume_Ico

private lemma rightCosetMeasure_cosetIco_half {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hba : b - a = 2⁻¹) : rightCosetMeasure Γℤ μℝ (cosetIco a b) = 2⁻¹ := by
  rw [rightCosetMeasure_cosetIco a b ha hb, hba]; simp

/-- First orthonormal basis vector `e₀ = √2 · 1_{[0, 1/2)}` in `HCoset`. -/
def e₀ : HCoset := indicatorConstLp (μ := rightCosetMeasure Γℤ μℝ) 2
  (measurableSet_cosetIco 0 (1 / 2))
  (by rw [rightCosetMeasure_cosetIco_half le_rfl (by norm_num) (by norm_num)]; simp)
  ((Real.sqrt 2 : ℝ) : ℂ)

/-- Second orthonormal basis vector `e₁ = √2 · 1_{[1/2, 1)}` in `HCoset`. -/
def e₁ : HCoset := indicatorConstLp (μ := rightCosetMeasure Γℤ μℝ) 2
  (measurableSet_cosetIco (1 / 2) 1)
  (by rw [rightCosetMeasure_cosetIco_half (by norm_num) le_rfl (by norm_num)]; simp)
  ((Real.sqrt 2 : ℝ) : ℂ)

private lemma norm_unitCosetVec {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hba : b - a = 2⁻¹) :
    ‖indicatorConstLp (μ := rightCosetMeasure Γℤ μℝ) 2 (measurableSet_cosetIco a b)
      (by rw [rightCosetMeasure_cosetIco_half ha hb hba]; simp)
      ((Real.sqrt 2 : ℝ) : ℂ)‖ = 1 := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp only [Measure.real, rightCosetMeasure_cosetIco_half ha hb hba, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by norm_num), mul_inv_cancel₀ (by norm_num), Real.sqrt_one]

theorem norm_e₀ : ‖e₀‖ = 1 := norm_unitCosetVec le_rfl (by norm_num) (by norm_num)
theorem norm_e₁ : ‖e₁‖ = 1 := norm_unitCosetVec (by norm_num) le_rfl (by norm_num)

theorem inner_e₀_e₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hae : (fun q ↦ ⟪(e₀ : RightCosetQuotient Γℤ → ℂ) q,
      (e₁ : RightCosetQuotient Γℤ → ℂ) q⟫_ℂ) =ᵐ[rightCosetMeasure Γℤ μℝ] fun _ ↦ 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := rightCosetMeasure Γℤ μℝ)
        (hs := measurableSet_cosetIco 0 (1 / 2))
        (hμs := by rw [rightCosetMeasure_cosetIco_half le_rfl (by norm_num) (by norm_num)]; simp)
        (c := ((Real.sqrt 2 : ℝ) : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := rightCosetMeasure Γℤ μℝ)
        (hs := measurableSet_cosetIco (1 / 2) 1)
        (hμs := by rw [rightCosetMeasure_cosetIco_half (by norm_num) le_rfl (by norm_num)]; simp)
        (c := ((Real.sqrt 2 : ℝ) : ℂ))] with q h0 h1
    dsimp only [e₀, e₁]
    rw [h0, h1]
    by_cases hq : q ∈ cosetIco 0 (1 / 2)
    · have hq' : q ∉ cosetIco (1 / 2) 1 := Set.disjoint_left.mp disjoint_cosetIco_halves hq
      rw [Set.indicator_of_notMem hq', inner_zero_right]
    · rw [Set.indicator_of_notMem hq, inner_zero_left]
  rw [integral_congr_ae hae, integral_zero]

private lemma inner_e₁_e₀ : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_e₀_e₁, map_zero]

end ConcreteModel

section WeightFunction

/-- Explicit weight `d(α) = ‖(α γ₁ : ℂ) - 1‖ / 2 = |sin(arg(α γ₁) / 2)|` on `XDual`. -/
def dFun (α : XDual) : ℝ := ‖((α γ₁ : Circle) : ℂ) - 1‖ / 2
theorem dFun_def : dFun = fun α : XDual ↦ ‖((α γ₁ : Circle) : ℂ) - 1‖ / 2 := by rfl
@[simp, grind =] theorem dFun_apply (α : XDual) : dFun α = ‖((α γ₁ : Circle) : ℂ) - 1‖ / 2 := by rfl

private lemma continuous_eval_gamma₁ : Continuous fun α : XDual ↦ ((α γ₁ : Circle) : ℂ) :=
  continuous_subtype_val.comp (continuous_eval_const (F := Γℤ →ₜ* Circle) γ₁)

theorem continuous_dFun : Continuous dFun :=
  (continuous_eval_gamma₁.sub continuous_const).norm.div_const 2
theorem measurable_dFun : Measurable dFun := continuous_dFun.measurable
theorem dFun_nonneg (α : XDual) : 0 ≤ dFun α := by rw [dFun_apply]; positivity

theorem dFun_le_one (α : XDual) : dFun α ≤ 1 := by
  rw [dFun_apply]
  have hle : ‖((α γ₁ : Circle) : ℂ) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  linarith

private lemma ext_gamma₁ {α β : XDual} (h : α γ₁ = β γ₁) : α = β := by
  ext ⟨g, hg⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hpow : (⟨Multiplicative.ofAdd (1 : ℝ) ^ k, k, rfl⟩ : Γℤ) = γ₁ ^ k := by ext; rfl
  rw [hpow, map_zpow, map_zpow, h]

private def rotChar (θ : ℝ) : XDual where
  toFun γ := Circle.exp (Multiplicative.toAdd (γ : Multiplicative ℝ) * θ)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp only [Subgroup.coe_mul, toAdd_mul, add_mul, Circle.exp_add]
  continuous_toFun := continuous_of_discreteTopology

private lemma rotChar_gamma₁ (θ : ℝ) : rotChar θ γ₁ = Circle.exp θ := by
  change Circle.exp (Multiplicative.toAdd (γ₁ : Multiplicative ℝ) * θ) = Circle.exp θ; simp [γ₁]

private lemma norm_circle_exp_sub_one (θ : ℝ) :
    ‖((Circle.exp θ : Circle) : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖((Circle.exp θ : Circle) : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Circle.coe_exp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
    rw [mul_pow, sq_abs]; linarith [Real.cos_sq_add_sin_sq θ, hcos]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma circle_exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z :=
  Subtype.ext (by rw [Circle.coe_exp]; simpa using Complex.norm_mul_exp_arg_mul_I (z : ℂ))

private lemma dFun_eq_abs_sin_arg (α : XDual) :
    dFun α = |Real.sin (Complex.arg ((α γ₁ : Circle) : ℂ) / 2)| := by
  rw [dFun_apply, ← circle_exp_arg (α γ₁), norm_circle_exp_sub_one, circle_exp_arg]; ring

theorem dFun_eq_zero_iff (α : XDual) : dFun α = 0 ↔ α = 1 := by
  refine ⟨fun h ↦ ext_gamma₁ ?_, ?_⟩
  · rw [dFun_apply, div_eq_zero_iff] at h
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (h.resolve_right (by norm_num))))
  · rintro rfl; simp [dFun_apply]

private lemma circle_exp_eq_one_iff (x : ℝ) :
    Circle.exp x = 1 ↔ ∃ k : ℤ, x = k * (2 * Real.pi) := Circle.exp_eq_one

theorem measure_singleton_μDual (α₀ : XDual) : μDual {α₀} = 0 := by
  have h1 : μDual {1} = 0 := by
    have hle : ∀ n : ℕ, 0 < n → μDual {1} ≤ (n : ℝ≥0∞)⁻¹ := fun n hn ↦ by
      let g : Fin n → XDual := fun j ↦ rotChar ((j : ℝ) * (2 * Real.pi / n))
      have hinj : Function.Injective g := by
        intro i j hij; wlog hle_ij : i ≤ j generalizing i j
        · exact (this hij.symm (le_of_not_ge hle_ij)).symm
        have hdiff : ((g j * (g i)⁻¹) γ₁) = 1 := by rw [hij, mul_inv_cancel]; rfl
        rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, rotChar_gamma₁, rotChar_gamma₁,
          ← div_eq_mul_inv, ← Circle.exp_sub] at hdiff
        obtain ⟨k, hk⟩ := (circle_exp_eq_one_iff _).mp hdiff
        have hreal : ((j : ℝ) - (i : ℝ)) = (k : ℝ) * (n : ℝ) :=
          (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mp <|
            mul_right_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)
        have hkn : (j : ℤ) - (i : ℤ) = k * (n : ℤ) := by exact_mod_cast hreal
        have hk0 : k = 0 := by nlinarith [i.isLt, j.isLt]
        subst hk0; exact Fin.ext (by omega)
      have hsum : (n : ℝ≥0∞) * μDual {1} ≤ 1 := by
        calc (n : ℝ≥0∞) * μDual {1}
            = ∑ j : Fin n, μDual ((fun α : XDual ↦ (g j)⁻¹ * α) ⁻¹' ({1} : Set XDual)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                measure_preimage_mul μDual]
          _ = μDual (⋃ j : Fin n, ({g j} : Set XDual)) := by
              have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
                  (fun j ↦ ({g j} : Set XDual)) :=
                fun i _ j _ hne ↦ Set.disjoint_singleton.mpr (fun h ↦ hne (hinj h))
              rw [show (⋃ j : Fin n, ({g j} : Set XDual)) =
                  ⋃ j ∈ (Finset.univ : Finset (Fin n)), ({g j} : Set XDual) by simp,
                measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
              refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ext α; simp
          _ ≤ μDual univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      calc μDual {1} = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * μDual {1}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
              (ENNReal.natCast_ne_top n), one_mul]
        _ ≤ (n : ℝ≥0∞)⁻¹ * 1 := by gcongr
        _ = (n : ℝ≥0∞)⁻¹ := mul_one _
    by_contra hne
    have hlt : μDual {1} < ⊤ := (measure_mono (subset_univ _)).trans_lt (by simp)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne hlt.ne)
    have hcontra := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity))
      (hle (n + 1) (by omega))
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at hcontra
    rw [one_div] at hn
    linarith [hn, hcontra]
  have hpre : ({α₀} : Set XDual) = (fun α : XDual ↦ α₀⁻¹ * α) ⁻¹' ({1} : Set XDual) := by
    ext α; simp [eq_comm]
  rw [hpre, measure_preimage_mul μDual α₀⁻¹ {1}, h1]

theorem ae_dFun_pos : ∀ᵐ α ∂μDual, 0 < dFun α := by
  rw [ae_iff]
  have heq : {α : XDual | ¬ 0 < dFun α} = {1} := by
    ext α; simp only [Set.mem_ofPred_eq, not_lt, mem_singleton_iff, ← dFun_eq_zero_iff]
    exact ⟨fun h ↦ le_antisymm h (dFun_nonneg α), fun h ↦ h.le⟩
  rw [heq]; exact measure_singleton_μDual 1

private def dyadicShell (k : ℕ) : Set XDual :=
  {α | 0 ≤ ((α γ₁ : Circle) : ℂ).im ∧
    Real.cos (Real.pi / 2 ^ k) ≤ ((α γ₁ : Circle) : ℂ).re ∧
    ((α γ₁ : Circle) : ℂ).re < Real.cos (Real.pi / 2 ^ (k + 1))}

private lemma measurableSet_dyadicShell (k : ℕ) : MeasurableSet (dyadicShell k) :=
  (measurableSet_Ici.preimage (Complex.continuous_im.comp continuous_eval_gamma₁).measurable).inter
    ((measurableSet_Ici.preimage
      (Complex.continuous_re.comp continuous_eval_gamma₁).measurable).inter
      (measurableSet_Iio.preimage (Complex.continuous_re.comp continuous_eval_gamma₁).measurable))

private lemma pairwiseDisjoint_dyadicShell :
    Pairwise (fun m n ↦ Disjoint (dyadicShell m) (dyadicShell n)) := by
  intro m n hne; wlog hmn : m < n generalizing m n
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hmn) hne.symm)).symm
  rw [Set.disjoint_left]; intro α hm hn
  have hmn1 : m + 1 ≤ n := hmn
  have hle : Real.pi / 2 ^ n ≤ Real.pi / 2 ^ (m + 1) := by gcongr; exact one_le_two
  have hcos : Real.cos (Real.pi / 2 ^ (m + 1)) ≤ Real.cos (Real.pi / 2 ^ n) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two)⟩
      ⟨by positivity, div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two)⟩ hle
  linarith [hm.2.2, hn.2.1, hcos]

private lemma exists_circle_exp_Ioc (z : Circle) :
    ∃ θ ∈ Ioc 0 (2 * Real.pi), Circle.exp θ = z := by
  let t := Complex.arg (z : ℂ)
  rcases lt_or_ge 0 t with ht | ht
  · exact ⟨t, ⟨ht, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩, circle_exp_arg z⟩
  · refine ⟨t + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg (z : ℂ)], by linarith⟩, ?_⟩
    rw [Circle.exp_add, circle_exp_arg z, (circle_exp_eq_one_iff _).mpr ⟨1, by ring⟩, mul_one]

private lemma measure_dyadicShell_ge (k : ℕ) :
    (2 ^ (k + 2) : ℝ≥0∞)⁻¹ ≤ μDual (dyadicShell k) := by
  let ℓ : ℝ := Real.pi / 2 ^ (k + 1)
  have hℓ : 0 < ℓ := by positivity
  let shift (m : Fin (2 ^ (k + 2))) : XDual := rotChar (-(((m : ℝ) - 1) * ℓ))
  have hcov : (univ : Set XDual) ⊆ ⋃ m : Fin (2 ^ (k + 2)), (shift m * ·) ⁻¹' dyadicShell k := by
    intro α _
    obtain ⟨θ, ⟨hθ0, hθ2pi⟩, hθexp⟩ := exists_circle_exp_Ioc (α γ₁)
    have hq_pos : 0 < θ / ℓ := div_pos hθ0 hℓ
    have hq_le : θ / ℓ ≤ (2 ^ (k + 2) : ℕ) := by
      rw [div_le_iff₀ hℓ]; push_cast
      have : (2 : ℝ) ^ (k + 2) * ℓ = 2 * Real.pi := by dsimp [ℓ]; rw [pow_succ']; field_simp
      linarith [this]
    have hceil_pos : 0 < Nat.ceil (θ / ℓ) := Nat.ceil_pos.mpr hq_pos
    have hceil_le : Nat.ceil (θ / ℓ) ≤ 2 ^ (k + 2) := Nat.ceil_le.mpr hq_le
    let m : Fin (2 ^ (k + 2)) := ⟨Nat.ceil (θ / ℓ) - 1, by omega⟩
    have hm1 : (m : ℕ) + 1 = Nat.ceil (θ / ℓ) := by dsimp [m]; omega
    have hm_lt : (m : ℝ) < θ / ℓ := by
      have := Nat.ceil_lt_add_one hq_pos.le; rw [← hm1] at this; push_cast at this; linarith
    have hle_m1 : θ / ℓ ≤ (m : ℝ) + 1 := by
      have := Nat.le_ceil (θ / ℓ); rw [← hm1] at this; exact_mod_cast this
    let θ' : ℝ := θ - ((m : ℝ) - 1) * ℓ
    have hθ'1 : Real.pi / 2 ^ (k + 1) < θ' := by
      have h1 : (m : ℝ) * ℓ < θ := (lt_div_iff₀ hℓ).mp hm_lt; dsimp [θ', ℓ] at h1 ⊢; linarith
    have hθ'2 : θ' ≤ Real.pi / 2 ^ k := by
      have h2 : θ ≤ ((m : ℝ) + 1) * ℓ := (div_le_iff₀ hℓ).mp hle_m1
      have hpow : 2 * ℓ = Real.pi / 2 ^ k := by dsimp [ℓ]; rw [pow_succ']; field_simp
      dsimp [θ'] at h2 ⊢; linarith
    have hθ'pi : θ' ≤ Real.pi := hθ'2.trans (div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two))
    have hθ'nn : 0 ≤ θ' := (by positivity : (0 : ℝ) < Real.pi / 2 ^ (k + 1)).le.trans hθ'1.le
    refine mem_iUnion.mpr ⟨m, ?_⟩
    change shift m * α ∈ dyadicShell k
    have heval : (shift m * α) γ₁ = Circle.exp θ' := by
      rw [PontryaginDual.mul_apply, rotChar_gamma₁, ← hθexp, ← Circle.exp_add]; congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [heval, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hθ'nn hθ'pi
    · rw [heval, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hθ'nn, hθ'pi⟩ ⟨by positivity, div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two)⟩ hθ'2
    · rw [heval, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.strictAntiOn_cos
        ⟨by positivity, div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two)⟩ ⟨hθ'nn, hθ'pi⟩ hθ'1
  have hsum : 1 ≤ (2 ^ (k + 2) : ℝ≥0∞) * μDual (dyadicShell k) := by
    calc 1 = μDual univ := measure_univ.symm
      _ ≤ μDual (⋃ m : Fin (2 ^ (k + 2)), (shift m * ·) ⁻¹' dyadicShell k) := measure_mono hcov
      _ ≤ ∑ m : Fin (2 ^ (k + 2)), μDual ((shift m * ·) ⁻¹' dyadicShell k) := by
          rw [show (⋃ m : Fin (2 ^ (k + 2)), (shift m * ·) ⁻¹' dyadicShell k) =
              ⋃ m ∈ (Finset.univ : Finset (Fin (2 ^ (k + 2)))),
                (shift m * ·) ⁻¹' dyadicShell k by simp]
          exact measure_biUnion_finset_le _ _
      _ = (2 ^ (k + 2) : ℝ≥0∞) * μDual (dyadicShell k) := by
        simp [measure_preimage_mul μDual, Finset.sum_const, nsmul_eq_mul]
  calc (2 ^ (k + 2) : ℝ≥0∞)⁻¹ = (2 ^ (k + 2) : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (2 ^ (k + 2) : ℝ≥0∞)⁻¹ * ((2 ^ (k + 2) : ℝ≥0∞) * μDual (dyadicShell k)) := by gcongr
    _ = μDual (dyadicShell k) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

private lemma dFun_le_on_dyadicShell {k : ℕ} {α : XDual} (hα : α ∈ dyadicShell k) :
    dFun α ≤ Real.pi / 2 ^ (k + 1) := by
  let θ := Complex.arg ((α γ₁ : Circle) : ℂ)
  have hcos_eq : Real.cos θ = ((α γ₁ : Circle) : ℂ).re := by
    simpa [norm_one] using Complex.cos_arg (Circle.coe_ne_zero _)
  have hθ_le : θ ≤ Real.pi / 2 ^ k := by
    by_contra hlt
    have hcos_lt : Real.cos θ < Real.cos (Real.pi / 2 ^ k) :=
      Real.strictAntiOn_cos ⟨by positivity, div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two)⟩
        ⟨Complex.arg_nonneg_iff.mpr hα.1, Complex.arg_le_pi _⟩ (lt_of_not_ge hlt)
    linarith [hα.2.1, hcos_eq, hcos_lt]
  rw [dFun_eq_abs_sin_arg]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_of_nonneg (div_nonneg (Complex.arg_nonneg_iff.mpr hα.1) (by norm_num))]
  have : θ / 2 ≤ (Real.pi / 2 ^ k) / 2 := by linarith
  rwa [div_div, ← pow_succ] at this

theorem lintegral_inv_dFun_eq_top :
    (∫⁻ α : XDual, (ENNReal.ofReal (dFun α))⁻¹ ∂μDual) = ⊤ := by
  have hterm : ∀ k : ℕ, ENNReal.ofReal (1 / (2 * Real.pi)) ≤
      ∫⁻ α in dyadicShell k, (ENNReal.ofReal (dFun α))⁻¹ ∂μDual := fun k ↦ by
    have hconst : ENNReal.ofReal (2 ^ (k + 1) / Real.pi) * μDual (dyadicShell k) ≤
        ∫⁻ α in dyadicShell k, (ENNReal.ofReal (dFun α))⁻¹ ∂μDual := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_dyadicShell k) fun α hα ↦ ?_
      rw [← inv_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (dFun_le_on_dyadicShell hα))
    have hmul : ENNReal.ofReal (1 / (2 * Real.pi)) =
        ENNReal.ofReal (2 ^ (k + 1) / Real.pi) * (2 ^ (k + 2) : ℝ≥0∞)⁻¹ := by
      rw [show (2 ^ (k + 2) : ℝ≥0∞) = ENNReal.ofReal (2 ^ (k + 2)) by simp,
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [show (2 : ℝ) ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [pow_succ']]; field_simp
    exact hmul ▸ hconst.trans' (by have := measure_dyadicShell_ge k; gcongr)
  refine top_unique ?_
  calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal (1 / (2 * Real.pi)) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)).symm
    _ ≤ ∑' k : ℕ, ∫⁻ α in dyadicShell k, (ENNReal.ofReal (dFun α))⁻¹ ∂μDual := tsum_le_tsum hterm
    _ = ∫⁻ α in ⋃ k : ℕ, dyadicShell k, (ENNReal.ofReal (dFun α))⁻¹ ∂μDual :=
      (lintegral_iUnion measurableSet_dyadicShell pairwiseDisjoint_dyadicShell _).symm
    _ ≤ ∫⁻ α : XDual, (ENNReal.ofReal (dFun α))⁻¹ ∂μDual := setLIntegral_le_lintegral _ _

theorem lintegral_inv_dFun_sq_eq_top :
    (∫⁻ α : XDual, (ENNReal.ofReal (dFun α ^ 2))⁻¹ ∂μDual) = ⊤ :=
  top_unique (lintegral_inv_dFun_eq_top.symm.trans_le (lintegral_mono fun α ↦
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
      (by nlinarith [dFun_nonneg α, dFun_le_one α]))))

theorem measure_dFun_lt_pos {ε : ℝ} (hε : 0 < ε) : 0 < μDual {α | dFun α < ε} := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε Real.pi_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hk_pi : Real.pi / 2 ^ (k + 1) < ε := by
    have hk' : (1 / 2 : ℝ) ^ (k + 1) < ε / Real.pi :=
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k)).trans hk
    rw [one_div, inv_pow] at hk'; rwa [div_eq_mul_inv, mul_comm, ← lt_div_iff₀ Real.pi_pos]
  exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by simp)))
    ((measure_dyadicShell_ge k).trans (measure_mono fun _ hα ↦
      (dFun_le_on_dyadicShell hα).trans_lt hk_pi))

theorem measure_sqrt_dFun_lt_pos {ε : ℝ} (hε : 0 < ε) : 0 < μDual {α | Real.sqrt (dFun α) < ε} :=
  (measure_dFun_lt_pos (sq_pos_of_pos hε)).trans_le
    (measure_mono fun _ hα ↦ (Real.sqrt_lt' hε).mpr hα)

theorem measure_dFun_lt_inv_two_pow_le (k : ℕ) :
    μDual {α : XDual | dFun α < (2 : ℝ)⁻¹ ^ (k + 1)} ≤ (2 ^ (k + 1) : ℝ≥0∞)⁻¹ := by
  let S : Set XDual := {α : XDual | dFun α < (2 : ℝ)⁻¹ ^ (k + 1)}
  let δ : ℝ := Real.pi / 2 ^ (k + 1)
  have hδ : 0 < δ := by positivity
  have harg_lt : ∀ α ∈ S, |Complex.arg ((α γ₁ : Circle) : ℂ)| < δ := fun α hα ↦ by
    dsimp [S] at hα
    have hjord : (2 / Real.pi) * (|Complex.arg ((α γ₁ : Circle) : ℂ)| / 2) ≤ dFun α := by
      rw [dFun_eq_abs_sin_arg]
      have hhalf : |Complex.arg ((α γ₁ : Circle) : ℂ) / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
      simpa [abs_div] using Real.mul_abs_le_abs_sin hhalf
    have h2 : (2 / Real.pi) * (|Complex.arg ((α γ₁ : Circle) : ℂ)| / 2) =
        |Complex.arg ((α γ₁ : Circle) : ℂ)| / Real.pi := by ring
    have h1 : |Complex.arg ((α γ₁ : Circle) : ℂ)| / Real.pi < (2 : ℝ)⁻¹ ^ (k + 1) := by
      linarith [hjord, hα, h2]
    rw [div_lt_iff₀ Real.pi_pos] at h1
    simpa [δ, inv_pow, div_eq_mul_inv, mul_comm] using h1
  let g (m : Fin (2 ^ (k + 1))) : XDual := rotChar (2 * (m : ℝ) * δ)
  have hdisj : Pairwise fun m₁ m₂ : Fin (2 ^ (k + 1)) ↦
      Disjoint (((g m₁)⁻¹ * ·) ⁻¹' S) (((g m₂)⁻¹ * ·) ⁻¹' S) := by
    intro m₁ m₂ hne; rw [Set.disjoint_left]; intro α hm₁ hm₂
    set β₁ : XDual := (g m₁)⁻¹ * α; set β₂ : XDual := (g m₂)⁻¹ * α
    have hmul : g m₁ * β₁ = g m₂ * β₂ := by simp only [β₁, β₂, mul_inv_cancel_left]
    have heq : Circle.exp (2 * (m₁ : ℝ) * δ) * β₁ γ₁ =
        Circle.exp (2 * (m₂ : ℝ) * δ) * β₂ γ₁ := by
      have h1 := congrArg (fun χ : XDual ↦ χ γ₁) hmul
      simpa only [PontryaginDual.mul_apply, g, rotChar_gamma₁] using h1
    rw [← circle_exp_arg (β₁ γ₁), ← circle_exp_arg (β₂ γ₁),
      ← Circle.exp_add, ← Circle.exp_add] at heq
    have hsub : Circle.exp ((2 * (m₁ : ℝ) * δ + Complex.arg ((β₁ γ₁ : Circle) : ℂ)) -
        (2 * (m₂ : ℝ) * δ + Complex.arg ((β₂ γ₁ : Circle) : ℂ))) = 1 := by
      rw [Circle.exp_sub, heq]; simp
    obtain ⟨z, hz⟩ := (circle_exp_eq_one_iff _).mp hsub
    have h2δ : 2 * δ * (2 ^ (k + 1) : ℝ) = 2 * Real.pi := by dsimp [δ]; field_simp
    have hdiv : ((m₁ : ℝ) - (m₂ : ℝ) - (z : ℝ) * 2 ^ (k + 1)) =
        -(Complex.arg ((β₁ γ₁ : Circle) : ℂ) - Complex.arg ((β₂ γ₁ : Circle) : ℂ)) / (2 * δ) := by
      rw [eq_div_iff (by positivity)]; linear_combination hz - (z : ℝ) * h2δ
    have habs : |((m₁ : ℤ) - (m₂ : ℤ) - z * 2 ^ (k + 1) : ℤ)| < (1 : ℝ) := by
      have hcast : (((m₁ : ℤ) - (m₂ : ℤ) - z * 2 ^ (k + 1) : ℤ) : ℝ) =
          ((m₁ : ℝ) - (m₂ : ℝ) - (z : ℝ) * 2 ^ (k + 1)) := by push_cast; ring
      rw [Int.cast_abs, hcast, hdiv, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * δ), div_lt_one (by positivity : 0 < 2 * δ)]
      exact (abs_sub _ _).trans_lt (by linarith [harg_lt β₁ hm₁, harg_lt β₂ hm₂])
    have hint0 : (m₁ : ℤ) - (m₂ : ℤ) - z * 2 ^ (k + 1) = 0 :=
      Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
    have hm_eq : (m₁ : ℤ) - (m₂ : ℤ) = z * 2 ^ (k + 1) := sub_eq_zero.mp hint0
    have hz0 : z = 0 := by
      by_contra hzn
      have hm1 : (m₁ : ℤ) < 2 ^ (k + 1) := by exact_mod_cast m₁.isLt
      have hm2 : (m₂ : ℤ) < 2 ^ (k + 1) := by exact_mod_cast m₂.isLt
      have hbd : |(m₁ : ℤ) - (m₂ : ℤ)| < (2 ^ (k + 1) : ℤ) :=
        abs_sub_lt_iff.mpr
          ⟨by linarith [Int.natCast_nonneg m₂], by linarith [Int.natCast_nonneg m₁]⟩
      have hge : (2 ^ (k + 1) : ℤ) ≤ |z * 2 ^ (k + 1)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (k + 1))]
        have hz1 : 1 ≤ |z| := Int.one_le_abs hzn
        nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (k + 1)]
      rw [hm_eq] at hbd; exact not_lt_of_ge hge hbd
    subst hz0
    simp only [zero_mul, sub_eq_zero] at hm_eq
    exact hne (Fin.ext (by exact_mod_cast hm_eq))
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_dFun continuous_const).measurableSet
  have hsum : (2 ^ (k + 1) : ℝ≥0∞) * μDual S ≤ 1 := by
    calc (2 ^ (k + 1) : ℝ≥0∞) * μDual S
        = ∑ m : Fin (2 ^ (k + 1)), μDual (((g m)⁻¹ * ·) ⁻¹' S) := by
          simp [measure_preimage_mul μDual, Finset.sum_const, nsmul_eq_mul]
      _ = μDual (⋃ m : Fin (2 ^ (k + 1)), ((g m)⁻¹ * ·) ⁻¹' S) := by
          have hdisj' : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ (k + 1))))
              (fun m ↦ ((g m)⁻¹ * ·) ⁻¹' S) := fun _ _ _ _ hne ↦ hdisj hne
          rw [show (⋃ m : Fin (2 ^ (k + 1)), ((g m)⁻¹ * ·) ⁻¹' S) =
              ⋃ m ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))), ((g m)⁻¹ * ·) ⁻¹' S by simp,
            measure_biUnion_finset hdisj'
              (fun _ _ ↦ hS_meas.preimage (continuous_const_mul _).measurable)]
      _ ≤ μDual univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  calc μDual S = (2 ^ (k + 1) : ℝ≥0∞)⁻¹ * ((2 ^ (k + 1) : ℝ≥0∞) * μDual S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
    _ ≤ (2 ^ (k + 1) : ℝ≥0∞)⁻¹ * 1 := by gcongr
    _ = (2 ^ (k + 1) : ℝ≥0∞)⁻¹ := mul_one _

theorem measure_dFun_eq_zero (c : ℝ) : μDual {α : XDual | dFun α = c} = 0 := by
  have hsub : {α : XDual | dFun α = c} ⊆
      ({rotChar (2 * Real.arcsin c)} : Set XDual) ∪ {rotChar (-(2 * Real.arcsin c))} := by
    intro α hα
    let θ := Complex.arg ((α γ₁ : Circle) : ℂ)
    have hθ1 : -(Real.pi / 2) ≤ θ / 2 := by
      linarith [Complex.neg_pi_lt_arg ((α γ₁ : Circle) : ℂ)]
    have hθ2 : θ / 2 ≤ Real.pi / 2 := by linarith [Complex.arg_le_pi ((α γ₁ : Circle) : ℂ)]
    have habs : |Real.sin (θ / 2)| = c := by rw [← dFun_eq_abs_sin_arg, hα]
    have heq_α : ∀ t : ℝ, θ = t → α = rotChar t := fun t ht ↦
      ext_gamma₁ (by rw [rotChar_gamma₁, ← ht, circle_exp_arg])
    rcases abs_eq (habs ▸ abs_nonneg _ : 0 ≤ c) |>.mp habs with hpos | hneg
    · have h1 := Real.arcsin_sin hθ1 hθ2; rw [hpos] at h1
      exact Or.inl (heq_α _ (by linarith))
    · have hsin : Real.sin (-(θ / 2)) = c := by rw [Real.sin_neg, hneg, neg_neg]
      have h1 := Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ -(θ / 2))
        (by linarith : -(θ / 2) ≤ Real.pi / 2)
      rw [hsin] at h1; exact Or.inr (heq_α _ (by linarith))
  exact measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq (by
    simp [measure_singleton_μDual])))

theorem measure_dFun_le_inv_two_pow (k : ℕ) :
    μDual {α : XDual | dFun α ≤ (2 : ℝ)⁻¹ ^ (k + 1)} ≤ (2 ^ (k + 1) : ℝ≥0∞)⁻¹ := by
  have hsub : {α : XDual | dFun α ≤ (2 : ℝ)⁻¹ ^ (k + 1)} ⊆
      {α : XDual | dFun α < (2 : ℝ)⁻¹ ^ (k + 1)} ∪ {α : XDual | dFun α = (2 : ℝ)⁻¹ ^ (k + 1)} :=
    fun _ h ↦ lt_or_eq_of_le (Set.mem_ofPred_eq.mp h)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_dFun_eq_zero, add_zero]; exact measure_dFun_lt_inv_two_pow_le k

theorem lintegral_inv_sqrt_dFun_lt_top :
    (∫⁻ α : XDual, (ENNReal.ofReal (Real.sqrt (dFun α)))⁻¹ ∂μDual) < ⊤ := by
  let f : XDual → ℝ≥0∞ := fun α ↦ (ENNReal.ofReal (Real.sqrt (dFun α)))⁻¹
  let F₀ : Set XDual := {α | (2 : ℝ)⁻¹ ≤ dFun α}
  let F (k : ℕ) : Set XDual := {α | (2 : ℝ)⁻¹ ^ (k + 2) ≤ dFun α ∧ dFun α < (2 : ℝ)⁻¹ ^ (k + 1)}
  have hF₀_meas : MeasurableSet F₀ := (isClosed_le continuous_const continuous_dFun).measurableSet
  have hF_meas : ∀ k : ℕ, MeasurableSet (F k) := fun k ↦
    (isClosed_le continuous_const continuous_dFun).measurableSet.inter
      (isOpen_lt continuous_dFun continuous_const).measurableSet
  have hae_cover : ∀ᵐ α ∂μDual, α ∈ F₀ ∪ ⋃ k : ℕ, F k := by
    filter_upwards [ae_dFun_pos] with α hα
    by_cases hhalf : (2 : ℝ)⁻¹ ≤ dFun α
    · exact Or.inl hhalf
    · refine Or.inr ?_
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hα (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) ≤ dFun α :=
        ⟨N, (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)).trans hN.le⟩
      let m := Nat.find hex
      have hm : (2 : ℝ)⁻¹ ^ (m + 1) ≤ dFun α := Nat.find_spec hex
      have hm0 : m ≠ 0 := fun hz ↦ hhalf (by simpa [hz] using hm)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [hk] at hm
      exact mem_iUnion.mpr ⟨k, hm, lt_of_not_ge (Nat.find_min hex (by omega))⟩
  have hsplit : ∫⁻ α, f α ∂μDual ≤
      ∫⁻ α in F₀, f α ∂μDual + ∑' k : ℕ, ∫⁻ α in F k, f α ∂μDual := by
    have hae_eq : f =ᵐ[μDual] (F₀ ∪ ⋃ k : ℕ, F k).indicator f :=
      Eventually.mono hae_cover fun _ h ↦ (Set.indicator_of_mem h _).symm
    rw [lintegral_congr_ae hae_eq,
      lintegral_indicator (hF₀_meas.union (MeasurableSet.iUnion hF_meas))]
    exact (lintegral_union_le f F₀ (⋃ k, F k)).trans (by gcongr; exact lintegral_iUnion_le F f)
  have hF₀_bnd : ∫⁻ α in F₀, f α ∂μDual ≤ ENNReal.ofReal (Real.sqrt 2) := by
    have hsq2 : (ENNReal.ofReal (Real.sqrt 2⁻¹))⁻¹ = ENNReal.ofReal (Real.sqrt 2) := by
      rw [Real.sqrt_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
    calc ∫⁻ α in F₀, f α ∂μDual
        ≤ ∫⁻ _α in F₀, ENNReal.ofReal (Real.sqrt 2) ∂μDual := by
          refine setLIntegral_mono' hF₀_meas fun α hα ↦ ?_
          rw [← hsq2]
          exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hα))
      _ = ENNReal.ofReal (Real.sqrt 2) * μDual F₀ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * μDual univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ F₀)) bot_le
      _ = ENNReal.ofReal (Real.sqrt 2) := by rw [measure_univ, mul_one]
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hFk_bnd : ∀ k : ℕ, ∫⁻ α in F k, f α ∂μDual ≤ ENNReal.ofReal (r ^ k) := fun k ↦ by
    have hconst : ∀ α ∈ F k, f α ≤ ENNReal.ofReal (Real.sqrt 2 ^ (k + 2)) := fun α hα ↦ by
      have hpow_sq : ((Real.sqrt 2 ^ (k + 2))⁻¹) ^ 2 = (2 : ℝ)⁻¹ ^ (k + 2) := by
        rw [inv_pow, ← pow_mul, mul_comm (k + 2) 2, pow_mul, Real.sq_sqrt (by norm_num), inv_pow]
      have hsq_ge : (Real.sqrt 2 ^ (k + 2))⁻¹ ≤ Real.sqrt (dFun α) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt 2 ^ (k + 2))⁻¹), hpow_sq]
        exact Real.sqrt_le_sqrt hα.1
      have hof : (ENNReal.ofReal ((Real.sqrt 2 ^ (k + 2))⁻¹))⁻¹ =
          ENNReal.ofReal (Real.sqrt 2 ^ (k + 2)) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
      rw [← hof]; exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hsq_ge)
    have hμFk : μDual (F k) ≤ (2 ^ (k + 1) : ℝ≥0∞)⁻¹ :=
      (measure_mono fun _ (h : _ ∈ F k) ↦ h.2).trans (measure_dFun_lt_inv_two_pow_le k)
    calc ∫⁻ α in F k, f α ∂μDual
        ≤ ∫⁻ _α in F k, ENNReal.ofReal (Real.sqrt 2 ^ (k + 2)) ∂μDual :=
          setLIntegral_mono' (hF_meas k) hconst
      _ = ENNReal.ofReal (Real.sqrt 2 ^ (k + 2)) * μDual (F k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.sqrt 2 ^ (k + 2)) * (2 ^ (k + 1) : ℝ≥0∞)⁻¹ := by gcongr
      _ = ENNReal.ofReal (r ^ k) := by
        rw [show (2 ^ (k + 1) : ℝ≥0∞) = ENNReal.ofReal (2 ^ (k + 1)) by simp,
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h2eq : (2 : ℝ) ^ (k + 1) = Real.sqrt 2 ^ (k + 2) * Real.sqrt 2 ^ k := by
          rw [← pow_add, show k + 2 + k = 2 * (k + 1) by ring, pow_mul,
            Real.sq_sqrt (by norm_num)]
        have hne : Real.sqrt 2 ^ (k + 2) ≠ 0 := by positivity
        rw [h2eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, inv_pow]
  have hsum_geom : (∑' k : ℕ, ∫⁻ α in F k, f α ∂μDual) < ⊤ := by
    calc (∑' k : ℕ, ∫⁻ α in F k, f α ∂μDual)
        ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ k) := tsum_le_tsum hFk_bnd
      _ = ENNReal.ofReal (∑' k : ℕ, r ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hr0 _)
          (summable_geometric_of_lt_one hr0 hr1)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨hF₀_bnd.trans_lt ENNReal.ofReal_lt_top, hsum_geom⟩)

theorem memLp_inv_sqrt_sqrt_dFun :
    MemLp (fun α : XDual ↦ (Real.sqrt (dFun α)) ^ (-(1 / 2 : ℝ))) 2 μDual := by
  let g : XDual → ℝ := fun α ↦ (Real.sqrt (dFun α)) ^ (-(1 / 2 : ℝ))
  have hg_meas : AEStronglyMeasurable g μDual :=
    (measurable_dFun.sqrt.pow_const _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hg_meas]
  refine ⟨hg_meas.norm.pow 2, ?_⟩
  have hfin : (∫⁻ α : XDual, ‖‖g α‖ ^ 2‖ₑ ∂μDual) =
      ∫⁻ α : XDual, (ENNReal.ofReal (Real.sqrt (dFun α)))⁻¹ ∂μDual := by
    refine lintegral_congr_ae ?_; filter_upwards [ae_dFun_pos] with α hα
    have hsqrt_pos : 0 < Real.sqrt (dFun α) := Real.sqrt_pos.mpr hα
    have hsq : ‖g α‖ ^ 2 = (Real.sqrt (dFun α))⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hsqrt_pos.le _),
        ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hsqrt_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hsq, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hsqrt_pos]
  change (∫⁻ α : XDual, ‖‖g α‖ ^ 2‖ₑ ∂μDual) < ⊤; rw [hfin]; exact lintegral_inv_sqrt_dFun_lt_top

end WeightFunction

section GeneratorsAndCounterexamples

/-- Unit rotated vector `w(α) e₀ + √(1 - w(α)^2) e₁` in `HCoset`. -/
def rotVec (w : XDual → ℝ) (α : XDual) : HCoset :=
  ((w α : ℝ) : ℂ) • e₀ + ((Real.sqrt (1 - w α ^ 2) : ℝ) : ℂ) • e₁
theorem rotVec_def (w : XDual → ℝ) :
    rotVec w = fun α ↦ ((w α : ℝ) : ℂ) • e₀ + ((Real.sqrt (1 - w α ^ 2) : ℝ) : ℂ) • e₁ := by rfl
@[simp, grind =] theorem rotVec_apply (w : XDual → ℝ) (α : XDual) :
    rotVec w α = ((w α : ℝ) : ℂ) • e₀ + ((Real.sqrt (1 - w α ^ 2) : ℝ) : ℂ) • e₁ := by rfl

theorem norm_rotVec {w : XDual → ℝ} {α : XDual} (hw0 : 0 ≤ w α) (hw1 : w α ≤ 1) :
    ‖rotVec w α‖ = 1 := by
  have horth : ⟪((w α : ℝ) : ℂ) • e₀, ((Real.sqrt (1 - w α ^ 2) : ℝ) : ℂ) • e₁⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_e₀_e₁, mul_zero, mul_zero]
  have hsq : ‖rotVec w α‖ ^ 2 = 1 := by
    rw [rotVec_apply, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      ← sq, ← sq, norm_smul, norm_smul, norm_e₀, norm_e₁, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt (by nlinarith)]
    ring
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (rotVec w α)])

theorem inner_rotVec_e₀ (w : XDual → ℝ) (α : XDual) : ⟪rotVec w α, e₀⟫_ℂ = ((w α : ℝ) : ℂ) := by
  rw [rotVec_apply, inner_add_left, inner_smul_left, inner_smul_left, inner_e₁_e₀,
    inner_self_eq_norm_sq_to_K, norm_e₀]; simp

theorem inner_e₀_rotVec (w : XDual → ℝ) (α : XDual) : ⟪e₀, rotVec w α⟫_ℂ = ((w α : ℝ) : ℂ) := by
  rw [← inner_conj_symm, inner_rotVec_e₀, Complex.conj_ofReal]

/-- Constant-`e₀` generator family `A_e₀ : Fin 1 → Lp HCoset 2 μDual`. -/
def A_e₀ : Fin 1 → Lp HCoset 2 μDual := fun _ ↦ Lp.const 2 μDual e₀
theorem coeFn_A_e₀ : (A_e₀ 0 : XDual → HCoset) =ᵐ[μDual] fun _ ↦ e₀ := Lp.coeFn_const 2 μDual e₀

theorem rangeFunction_A_e₀_ae :
    ∀ᵐ α ∂μDual, rangeFunction A_e₀ α = Submodule.span ℂ {e₀} := by
  filter_upwards [coeFn_A_e₀] with α hα; rw [rangeFunction_def]; congr 1; ext v
  simp only [Set.mem_range, Fin.exists_fin_one, Fin.isValue, Set.mem_singleton_iff]
  exact ⟨fun hv ↦ hv ▸ hα, fun hv ↦ hα.trans hv.symm⟩

private lemma memLp_rotVec {w : XDual → ℝ} (hw_meas : AEStronglyMeasurable w μDual)
    (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) : MemLp (rotVec w) 2 μDual := by
  have h1 := (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).smul_const e₀
  have h2 := (Complex.continuous_ofReal.comp_aestronglyMeasurable
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := (1 : ℝ))).sub (hw_meas.pow 2)))).smul_const e₁
  refine MemLp.of_bound (h1.add h2) 1 (Eventually.of_forall fun α ↦ ?_)
  rw [norm_rotVec (hw_bnd α).1 (hw_bnd α).2]

/-- Rotated generator family `B_rot w : Fin 1 → Lp HCoset 2 μDual`. -/
def B_rot (w : XDual → ℝ) (hw_meas : AEStronglyMeasurable w μDual)
    (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) : Fin 1 → Lp HCoset 2 μDual :=
  fun _ ↦ (memLp_rotVec hw_meas hw_bnd).toLp (rotVec w)

theorem coeFn_B_rot (w : XDual → ℝ) (hw_meas : AEStronglyMeasurable w μDual)
    (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) :
    (B_rot w hw_meas hw_bnd 0 : XDual → HCoset) =ᵐ[μDual] rotVec w :=
  (memLp_rotVec hw_meas hw_bnd).coeFn_toLp

theorem rangeFunction_B_rot_ae (w : XDual → ℝ) (hw_meas : AEStronglyMeasurable w μDual)
    (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) :
    ∀ᵐ α ∂μDual, rangeFunction (B_rot w hw_meas hw_bnd) α = Submodule.span ℂ {rotVec w α} := by
  filter_upwards [coeFn_B_rot w hw_meas hw_bnd] with α hα; rw [rangeFunction_def]; congr 1; ext v
  simp only [Set.mem_range, Fin.exists_fin_one, Fin.isValue, Set.mem_singleton_iff]
  exact ⟨fun hv ↦ hv ▸ hα, fun hv ↦ hα.trans hv.symm⟩

theorem orthonormal_mgSystem_of_ae_norm_eq_one (A : Fin 1 → Lp HCoset 2 μDual)
    (hnorm : ∀ᵐ α ∂μDual, ‖(A 0 : XDual → HCoset) α‖ = 1) :
    Orthonormal ℂ (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) := by
  classical rw [orthonormal_iff_ite]; rintro ⟨γ₁, i₁⟩ ⟨γ₂, i₂⟩
  have hi1 : i₁ = 0 := Fin.eq_zero i₁; have hi2 : i₂ = 0 := Fin.eq_zero i₂
  subst hi1 hi2; rw [L2.inner_def]
  have hae : (fun α : XDual ↦
      ⟪(mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A (γ₁, 0) : XDual → HCoset) α,
       (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A (γ₂, 0) : XDual → HCoset) α⟫_ℂ) =ᵐ[
      μDual] fun α : XDual ↦
      ⟪(ContinuousMap.toLp 2 μDual ℂ (PontryaginDual.dualEvalChar γ₁) : XDual → ℂ) α,
       (ContinuousMap.toLp 2 μDual ℂ (PontryaginDual.dualEvalChar γ₂) : XDual → ℂ) α⟫_ℂ := by
    filter_upwards [mgSystem_ae (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A (γ₁, 0),
      mgSystem_ae (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A (γ₂, 0),
      PontryaginDual.coeFn_dualEvalLp (μ := μDual) γ₁,
      PontryaginDual.coeFn_dualEvalLp (μ := μDual) γ₂,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μDual (PontryaginDual.dualEvalChar γ₁),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μDual (PontryaginDual.dualEvalChar γ₂),
      hnorm] with α hm₁ hm₂ hd₁ hd₂ ht₁ ht₂ hA
    rw [hm₁, hm₂, hd₁, hd₂, ht₁, ht₂, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hA]
    simp [RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, ← L2.inner_def, orthonormal_iff_ite.mp
    (PontryaginDual.orthonormal_dualEvalChar_toLp (Γ := Γℤ)) γ₁ γ₂]
  simp

/-- Hilbert basis of `mgSpace dualEvalLp A` whenever `‖A 0 α‖ = 1` a.e. -/
def hilbertBasis_mgSpace_of_ae_norm_eq_one (A : Fin 1 → Lp HCoset 2 μDual)
    (hnorm : ∀ᵐ α ∂μDual, ‖(A 0 : XDual → HCoset) α‖ = 1) :
    HilbertBasis (Γℤ × Fin 1) ℂ (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) := by
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  let v : Γℤ × Fin 1 → mgSpace g A := fun p ↦ ⟨mgSystem g A p, mgSystem_mem_mgSpace g A p⟩
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    exact orthonormal_iff_ite.mp (orthonormal_mgSystem_of_ae_norm_eq_one A hnorm) i j
  refine HilbertBasis.mkOfOrthogonalEqBot horth ?_
  rw [eq_bot_iff]; rintro ⟨z, hz⟩ horthz
  rw [Submodule.mem_bot, Subtype.ext_iff]; change z = 0
  have hspan : ∀ w ∈ Submodule.span ℂ (Set.range (mgSystem g A)), ⟪w, z⟫_ℂ = 0 := by
    intro w hw; induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨p, rfl⟩ := hx
      exact (Submodule.mem_orthogonal _ _).1 horthz _ (Submodule.subset_span ⟨p, rfl⟩)
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hclosed : IsClosed {w : Lp HCoset 2 μDual | ⟪w, z⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  rw [mgSpace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz
  exact inner_self_eq_zero.mp (hclosed.closure_subset_iff.mpr hspan hz)

theorem isRieszBasis_mgSpace_of_ae_norm_eq_one (A : Fin 1 → Lp HCoset 2 μDual)
    (hnorm : ∀ᵐ α ∂μDual, ‖(A 0 : XDual → HCoset) α‖ = 1) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A p,
          mgSystem_mem_mgSpace _ A p⟩ : mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A))
      1 1 := by
  have hb := (hilbertBasis_mgSpace_of_ae_norm_eq_one A hnorm).isRieszBasis
  simpa [hilbertBasis_mgSpace_of_ae_norm_eq_one, HilbertBasis.coe_mkOfOrthogonalEqBot] using hb

theorem isContinuousFrame_mgSpace_of_ae_norm_eq_one (A : Fin 1 → Lp HCoset 2 μDual)
    (hnorm : ∀ᵐ α ∂μDual, ‖(A 0 : XDual → HCoset) α‖ = 1) :
    IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A)
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) 1 1 := by
  rw [isContinuousFrame_mgSpace_iff_ae isParsevalDetermining_XDual A 1 1]
  refine ⟨zero_lt_one, le_rfl, ?_⟩; filter_upwards [hnorm] with α hα u hu
  rw [rangeFunction_def] at hu
  have hu' : u ∈ Submodule.span ℂ ({(A 0 : XDual → HCoset) α}) := by
    convert hu using 2; ext v; simp [Fin.exists_fin_one, eq_comm]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu'
  have hsum : ∑ i : Fin 1, ‖⟪(A i : XDual → HCoset) α, c • (A 0 : XDual → HCoset) α⟫_ℂ‖ ^ 2 =
      ‖c • (A 0 : XDual → HCoset) α‖ ^ 2 := by
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hα, norm_smul, mul_pow]
  rw [hsum, one_mul]; exact ⟨le_rfl, le_rfl⟩

theorem isContinuousFrame_mgSpace_A_e₀ :
    IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀)
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀) 1 1 :=
  isContinuousFrame_mgSpace_of_ae_norm_eq_one A_e₀
    (Eventually.mono coeFn_A_e₀ fun _ h ↦ by rw [h, norm_e₀])

theorem isRieszBasis_mgSpace_A_e₀ :
    InnerProductSpace.IsRieszBasis ℂ (fun p : Γℤ × Fin 1 ↦
      (⟨mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀ p,
        mgSystem_mem_mgSpace _ A_e₀ p⟩ :
        mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀)) 1 1 :=
  isRieszBasis_mgSpace_of_ae_norm_eq_one A_e₀
    (Eventually.mono coeFn_A_e₀ fun _ h ↦ by rw [h, norm_e₀])

theorem isContinuousFrame_mgSpace_B_rot (w : XDual → ℝ) (hw_meas : AEStronglyMeasurable w μDual)
    (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) :
    IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (B_rot w hw_meas hw_bnd))
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (B_rot w hw_meas hw_bnd)) 1 1 :=
  isContinuousFrame_mgSpace_of_ae_norm_eq_one (B_rot w hw_meas hw_bnd)
    (Eventually.mono (coeFn_B_rot w hw_meas hw_bnd) fun α h ↦ by
      rw [h]; exact norm_rotVec (hw_bnd α).1 (hw_bnd α).2)

theorem isRieszBasis_mgSpace_B_rot (w : XDual → ℝ) (hw_meas : AEStronglyMeasurable w μDual)
    (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) :
    InnerProductSpace.IsRieszBasis ℂ (fun p : Γℤ × Fin 1 ↦
      (⟨mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (B_rot w hw_meas hw_bnd) p,
        mgSystem_mem_mgSpace _ (B_rot w hw_meas hw_bnd) p⟩ :
        mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (B_rot w hw_meas hw_bnd))) 1 1 :=
  isRieszBasis_mgSpace_of_ae_norm_eq_one (B_rot w hw_meas hw_bnd)
    (Eventually.mono (coeFn_B_rot w hw_meas hw_bnd) fun α h ↦ by
      rw [h]; exact norm_rotVec (hw_bnd α).1 (hw_bnd α).2)

private lemma infCosineAngle_congr {V₁ V₂ W₁ W₂ : Submodule ℂ HCoset}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection] (hV : V₁ = V₂) (hW : W₁ = W₂) :
    V₁.infCosineAngle W₁ = V₂.infCosineAngle W₂ := by subst hV hW; rfl

theorem infCosineAngle_span_unit_eq_norm_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (Submodule.span ℂ {u}).infCosineAngle (Submodule.span ℂ {v}) = ‖⟪v, u⟫_ℂ‖ := by
  have hne : Submodule.span ℂ {u} ≠ ⊥ := fun hbot ↦ by
    have hu0 : u = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self u)
    simp [hu0] at hu
  have hproj : ∀ x : H, (Submodule.span ℂ {v}).starProjection x = ⟪v, x⟫_ℂ • v := fun x ↦ by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) ?_
    rw [Submodule.mem_orthogonal]; rintro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  refine le_antisymm ?_ ?_
  · have hle := (Submodule.span ℂ {u}).infCosineAngle_mul_norm_le (Submodule.span ℂ {v})
      (Submodule.mem_span_singleton_self u)
    rwa [hproj u, norm_smul, hu, hv, mul_one, mul_one] at hle
  · rw [Submodule.le_infCosineAngle_iff _ _ hne]; rintro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [hproj (c • u), inner_smul_right, norm_smul, norm_smul, hv, mul_one, norm_mul, hu,
      mul_one, mul_comm]

theorem infCosineAngle_rangeFunction_A_e₀_B_rot_ae (w : XDual → ℝ)
    (hw_meas : AEStronglyMeasurable w μDual) (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) : ∀ᵐ α ∂μDual,
      (rangeFunction A_e₀ α).infCosineAngle (rangeFunction (B_rot w hw_meas hw_bnd) α) = w α := by
  filter_upwards [rangeFunction_A_e₀_ae, rangeFunction_B_rot_ae w hw_meas hw_bnd] with α hA hB
  rw [infCosineAngle_congr hA hB, infCosineAngle_span_unit_eq_norm_inner norm_e₀
    (norm_rotVec (hw_bnd α).1 (hw_bnd α).2), inner_rotVec_e₀, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw_bnd α).1]

theorem infCosineAngle_rangeFunction_B_rot_A_e₀_ae (w : XDual → ℝ)
    (hw_meas : AEStronglyMeasurable w μDual) (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1) : ∀ᵐ α ∂μDual,
      (rangeFunction (B_rot w hw_meas hw_bnd) α).infCosineAngle (rangeFunction A_e₀ α) = w α := by
  filter_upwards [rangeFunction_A_e₀_ae, rangeFunction_B_rot_ae w hw_meas hw_bnd] with α hA hB
  rw [infCosineAngle_congr hB hA, infCosineAngle_span_unit_eq_norm_inner
    (norm_rotVec (hw_bnd α).1 (hw_bnd α).2) norm_e₀, inner_e₀_rotVec, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hw_bnd α).1]

private lemma infCosineAngle_mgSpace_eq_zero_of_ae (A B : Fin 1 → Lp HCoset 2 μDual)
    (w : XDual → ℝ) (hess : ∀ ε > 0, 0 < μDual {α | w α < ε})
    (hsupp : ∀ᵐ α ∂μDual, α ∈ mgSupport A)
    (hae_inf : ∀ᵐ α ∂μDual, (rangeFunction A α).infCosineAngle (rangeFunction B α) = w α) :
    (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A).infCosineAngle
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B) = 0 := by
  set V := mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A
  set W := mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (Submodule.infCosineAngle_nonneg V W)
  have hae := (le_infCosineAngle_mgSpace_iff_ae isParsevalDetermining_XDual A B hpos.le
    (Submodule.infCosineAngle_le_one V W)).1 le_rfl
  have hge : ∀ᵐ α ∂μDual, V.infCosineAngle W ≤ w α := by
    filter_upwards [hae, hsupp, hae_inf] with α h1 h2 h3; simpa [h3] using h1 h2
  exact (hess _ hpos).ne' (measure_eq_zero_iff_ae_notMem.mpr
    (Eventually.mono hge fun _ h ↦ not_lt.mpr h))

theorem infCosineAngle_mgSpace_A_e₀_B_rot_eq_zero (w : XDual → ℝ)
    (hw_meas : AEStronglyMeasurable w μDual) (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1)
    (hess : ∀ ε > 0, 0 < μDual {α | w α < ε}) :
    (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀).infCosineAngle
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (B_rot w hw_meas hw_bnd)) = 0 :=
  infCosineAngle_mgSpace_eq_zero_of_ae A_e₀ (B_rot w hw_meas hw_bnd) w hess
    (Eventually.mono rangeFunction_A_e₀_ae fun _ h2 ↦ by
      rw [mem_mgSupport_iff, h2]; intro hbot
      have he0 : e₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self e₀)
      simpa [he0] using norm_e₀)
    (infCosineAngle_rangeFunction_A_e₀_B_rot_ae w hw_meas hw_bnd)

theorem infCosineAngle_mgSpace_B_rot_A_e₀_eq_zero (w : XDual → ℝ)
    (hw_meas : AEStronglyMeasurable w μDual) (hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1)
    (hess : ∀ ε > 0, 0 < μDual {α | w α < ε}) :
    (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (B_rot w hw_meas hw_bnd)).infCosineAngle
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀) = 0 :=
  infCosineAngle_mgSpace_eq_zero_of_ae (B_rot w hw_meas hw_bnd) A_e₀ w hess
    (Eventually.mono (rangeFunction_B_rot_ae w hw_meas hw_bnd) fun α h2 ↦ by
      rw [mem_mgSupport_iff, h2]; intro hbot
      have h0 : rotVec w α = 0 :=
        (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self (rotVec w α))
      have h1' := norm_rotVec (hw_bnd α).1 (hw_bnd α).2; rw [h0, norm_zero] at h1'
      exact zero_ne_one h1')
    (infCosineAngle_rangeFunction_B_rot_A_e₀_ae w hw_meas hw_bnd)

/-- No `L²` local reproducing pair `f', g'` exists for `A_e₀` and `B_rot dFun`. -/
theorem not_exists_local_reproducing_dFun {ι : Type*} [Fintype ι]
    (f' g' : ι → Lp HCoset 2 μDual) (hgmem : ∀ i : ι, ∀ᵐ α ∂μDual, (g' i : XDual → HCoset) α ∈
      rangeFunction (B_rot dFun measurable_dFun.aestronglyMeasurable
        fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩) α)
    (hrep : ∀ᵐ α ∂μDual, ∀ u ∈ rangeFunction A_e₀ α,
      u = ∑ i : ι, ⟪(g' i : XDual → HCoset) α, u⟫_ℂ • (f' i : XDual → HCoset) α) : False := by
  have hB := rangeFunction_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
    fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  have hae_bd : ∀ᵐ α ∂μDual, (ENNReal.ofReal (dFun α))⁻¹ ≤
      ENNReal.ofReal (∑ i : ι, ‖(f' i : XDual → HCoset) α‖ * ‖(g' i : XDual → HCoset) α‖) := by
    filter_upwards [ae_dFun_pos, rangeFunction_A_e₀_ae, hB, ae_all_iff.mpr hgmem, hrep]
      with α hαpos hA hBα hgi hrepα
    have heq := congrArg (fun v ↦ ⟪e₀, v⟫_ℂ)
      (hrepα e₀ (hA ▸ Submodule.mem_span_singleton_self e₀))
    rw [inner_self_eq_norm_sq_to_K, norm_e₀] at heq
    have heq' : (1 : ℂ) = ∑ i : ι, ⟪(g' i : XDual → HCoset) α, e₀⟫_ℂ *
        ⟪e₀, (f' i : XDual → HCoset) α⟫_ℂ := by simpa [inner_sum, inner_smul_right] using heq
    have hnorm_ge : (1 : ℝ) ≤ dFun α * ∑ i : ι,
        ‖(f' i : XDual → HCoset) α‖ * ‖(g' i : XDual → HCoset) α‖ := by
      have h1 : (1 : ℝ) = ‖∑ i : ι, ⟪(g' i : XDual → HCoset) α, e₀⟫_ℂ *
          ⟪e₀, (f' i : XDual → HCoset) α⟫_ℂ‖ := by rw [← heq']; simp
      rw [h1, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hBα ▸ hgi i)
      have hgin : ‖⟪(g' i : XDual → HCoset) α, e₀⟫_ℂ‖ = dFun α * ‖(g' i : XDual → HCoset) α‖ := by
        rw [← hc, inner_smul_left, inner_rotVec_e₀, norm_mul, RCLike.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dFun_nonneg α),
          norm_smul, norm_rotVec (dFun_nonneg α) (dFun_le_one α), mul_one, mul_comm]
      have hfin : ‖⟪e₀, (f' i : XDual → HCoset) α⟫_ℂ‖ ≤ ‖(f' i : XDual → HCoset) α‖ := by
        simpa [norm_e₀] using norm_inner_le_norm e₀ ((f' i : XDual → HCoset) α)
      rw [norm_mul, hgin]
      calc (dFun α * ‖(g' i : XDual → HCoset) α‖) * ‖⟪e₀, (f' i : XDual → HCoset) α⟫_ℂ‖
          ≤ (dFun α * ‖(g' i : XDual → HCoset) α‖) * ‖(f' i : XDual → HCoset) α‖ :=
            mul_le_mul_of_nonneg_left hfin (by positivity)
        _ = dFun α * (‖(f' i : XDual → HCoset) α‖ * ‖(g' i : XDual → HCoset) α‖) := by ring
    rw [← ENNReal.ofReal_inv_of_pos hαpos]
    exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀' hαpos).mpr hnorm_ge)
  have hsum_int : Integrable (fun α : XDual ↦ ∑ i : ι,
      ‖(f' i : XDual → HCoset) α‖ * ‖(g' i : XDual → HCoset) α‖) μDual :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((Lp.memLp (f' i)).norm).integrable_mul ((Lp.memLp (g' i)).norm)
  have hlt : (∫⁻ α : XDual, ENNReal.ofReal (∑ i : ι,
      ‖(f' i : XDual → HCoset) α‖ * ‖(g' i : XDual → HCoset) α‖) ∂μDual) < ⊤ := by
    simpa [HasFiniteIntegral, Real.eNorm_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      hsum_int.hasFiniteIntegral
  exact hlt.ne (top_unique (lintegral_inv_dFun_eq_top.symm.trans_le (lintegral_mono_ae hae_bd)))

/-- No `L²` local biorthogonal function `f'` exists for `A_e₀` and `B_rot dFun`. -/
theorem not_exists_local_biorthogonal_dFun (f' : Fin 1 → Lp HCoset 2 μDual)
    (hfmem : ∀ᵐ α ∂μDual, (f' 0 : XDual → HCoset) α ∈ rangeFunction
      (B_rot dFun measurable_dFun.aestronglyMeasurable fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩) α)
    (hbio : ∀ᵐ α ∂μDual, ⟪(A_e₀ 0 : XDual → HCoset) α, (f' 0 : XDual → HCoset) α⟫_ℂ = 1) :
    False := by
  have hB := rangeFunction_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
    fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  have hae_sq : ∀ᵐ α ∂μDual,
      (ENNReal.ofReal (dFun α ^ 2))⁻¹ = ‖(f' 0 : XDual → HCoset) α‖ₑ ^ 2 := by
    filter_upwards [ae_dFun_pos, coeFn_A_e₀, hB, hfmem, hbio] with α hα hA hBα hfm hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hBα ▸ hfm)
    have hfn : ‖(f' 0 : XDual → HCoset) α‖ = ‖c‖ := by
      rw [← hc, norm_smul, norm_rotVec (dFun_nonneg α) (dFun_le_one α), mul_one]
    have hb' : 1 = dFun α * ‖(f' 0 : XDual → HCoset) α‖ := by
      have h1 : (1 : ℝ) = ‖⟪e₀, c • rotVec dFun α⟫_ℂ‖ := by rw [← hA, hc, hb, norm_one]
      rw [inner_smul_right, inner_e₀_rotVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hα.le, ← hfn, mul_comm] at h1; exact h1
    have hsq : (dFun α ^ 2)⁻¹ = ‖(f' 0 : XDual → HCoset) α‖ ^ 2 := by
      have hmul : ‖(f' 0 : XDual → HCoset) α‖ ^ 2 * dFun α ^ 2 = 1 := by
        calc ‖(f' 0 : XDual → HCoset) α‖ ^ 2 * dFun α ^ 2
            = (dFun α * ‖(f' 0 : XDual → HCoset) α‖) ^ 2 := by ring
          _ = 1 := by rw [← hb', one_pow]
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hα), hsq, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  have hlt : (∫⁻ α : XDual, ‖(f' 0 : XDual → HCoset) α‖ₑ ^ 2 ∂μDual) < ⊤ := by
    simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      ((Lp.memLp (f' 0)).integrable_norm_pow two_ne_zero).hasFiniteIntegral
  rw [← lintegral_congr_ae hae_sq, lintegral_inv_dFun_sq_eq_top] at hlt; exact lt_irrefl ⊤ hlt

private lemma isHilbertFrame_singleton_scaled {V : Submodule ℂ HCoset} {u : HCoset} (hu : ‖u‖ = 1)
    (hV : V = Submodule.span ℂ {u}) {s : ℝ} (hs : 0 < s) (f : Fin 1 → V)
    (hf0 : (f 0 : HCoset) = ((s : ℝ) : ℂ) • u) :
    InnerProductSpace.IsHilbertFrame ℂ f (s ^ 2) (s ^ 2) := by
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨sq_pos_of_pos hs, le_rfl, fun ⟨x, hx⟩ ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hV ▸ hx)
  have heq : (∑' i : Fin 1, ‖⟪f i, ⟨c • u, hx⟩⟫_ℂ‖ ^ 2) = s ^ 2 * ‖(⟨c • u, hx⟩ : V)‖ ^ 2 := by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    change ‖⟪(f 0 : HCoset), c • u⟫_ℂ‖ ^ 2 = s ^ 2 * ‖c • u‖ ^ 2
    rw [hf0, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu,
      Complex.conj_ofReal, norm_smul, hu, mul_one]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow, mul_comm]
  exact ⟨heq.symm.le, heq.le⟩

/-- Explicit `L²` local frame witness `(f', g')` reproducing `J_A(α)` and `J_B(α)` a.e. for
`w = Real.sqrt ∘ dFun` while `infCosineAngle (S_D A) (S_D B) = 0`. -/
theorem exists_local_frames_reproducing_sqrt_dFun :
    let w : XDual → ℝ := fun α ↦ Real.sqrt (dFun α)
    have hw_meas : AEStronglyMeasurable w μDual := measurable_dFun.sqrt.aestronglyMeasurable
    have hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1 := fun α ↦
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (dFun_le_one α)).trans_eq Real.sqrt_one⟩
    ∃ f' g' : Fin 1 → Lp HCoset 2 μDual,
      (∀ᵐ α ∂μDual, ∃ A₀ B₀ : ℝ,
        (∀ hmem : ∀ i, (f' i : XDual → HCoset) α ∈ rangeFunction A_e₀ α,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(f' i : XDual → HCoset) α, hmem i⟩ : rangeFunction A_e₀ α)) A₀ B₀) ∧
        (∀ hmem : ∀ i, (g' i : XDual → HCoset) α ∈ rangeFunction (B_rot w hw_meas hw_bnd) α,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(g' i : XDual → HCoset) α, hmem i⟩ :
              rangeFunction (B_rot w hw_meas hw_bnd) α)) A₀ B₀)) ∧
      (∀ᵐ α ∂μDual, ∀ i : Fin 1, (f' i : XDual → HCoset) α ∈ rangeFunction A_e₀ α ∧
        (g' i : XDual → HCoset) α ∈ rangeFunction (B_rot w hw_meas hw_bnd) α) ∧
      (∀ᵐ α ∂μDual,
        (∀ u ∈ rangeFunction A_e₀ α,
          u = ∑ i : Fin 1, ⟪(g' i : XDual → HCoset) α, u⟫_ℂ • (f' i : XDual → HCoset) α) ∧
        (∀ v ∈ rangeFunction (B_rot w hw_meas hw_bnd) α,
          v = ∑ i : Fin 1, ⟪(f' i : XDual → HCoset) α, v⟫_ℂ • (g' i : XDual → HCoset) α)) := by
  intro w hw_meas hw_bnd
  let s : XDual → ℝ := fun α ↦ (w α) ^ (-(1 / 2 : ℝ))
  have hs_mem : MemLp s 2 μDual := memLp_inv_sqrt_sqrt_dFun
  let fFun : XDual → HCoset := fun α ↦ ((s α : ℝ) : ℂ) • e₀
  let gFun : XDual → HCoset := fun α ↦ ((s α : ℝ) : ℂ) • rotVec w α
  have hf_mem : MemLp fFun 2 μDual := MemLp.of_le_mul (c := 1) hs_mem
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hs_mem.aestronglyMeasurable).smul_const e₀)
    (Eventually.of_forall fun α ↦ by
      change ‖((s α : ℝ) : ℂ) • e₀‖ ≤ 1 * ‖s α‖
      rw [one_mul, norm_smul, Complex.norm_real, norm_e₀, mul_one])
  have hg_mem : MemLp gFun 2 μDual := MemLp.of_le_mul (c := 1) hs_mem
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hs_mem.aestronglyMeasurable).smul
      (memLp_rotVec hw_meas hw_bnd).aestronglyMeasurable)
    (Eventually.of_forall fun α ↦ by
      change ‖((s α : ℝ) : ℂ) • rotVec w α‖ ≤ 1 * ‖s α‖
      rw [one_mul, norm_smul, Complex.norm_real, norm_rotVec (hw_bnd α).1 (hw_bnd α).2, mul_one])
  let f' : Fin 1 → Lp HCoset 2 μDual := fun _ ↦ hf_mem.toLp fFun
  let g' : Fin 1 → Lp HCoset 2 μDual := fun _ ↦ hg_mem.toLp gFun
  refine ⟨f', g', ?_, ?_, ?_⟩
  · filter_upwards [ae_dFun_pos, rangeFunction_A_e₀_ae, rangeFunction_B_rot_ae w hw_meas hw_bnd,
      hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with α hα hA hB hfα hgα
    have hs_pos : 0 < s α := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) _
    exact ⟨s α ^ 2, s α ^ 2,
      fun _ ↦ isHilbertFrame_singleton_scaled norm_e₀ hA hs_pos _ hfα,
      fun _ ↦ isHilbertFrame_singleton_scaled
        (norm_rotVec (hw_bnd α).1 (hw_bnd α).2) hB hs_pos _ hgα⟩
  · filter_upwards [rangeFunction_A_e₀_ae, rangeFunction_B_rot_ae w hw_meas hw_bnd,
      hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with α hA hB hfα hgα i
    rw [Fin.eq_zero i]
    exact ⟨hfα ▸ hA ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀),
      hgα ▸ hB ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (rotVec w α))⟩
  · filter_upwards [ae_dFun_pos, rangeFunction_A_e₀_ae, rangeFunction_B_rot_ae w hw_meas hw_bnd,
      hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with α hα hA hB hfα hgα
    have hw_pos : 0 < w α := Real.sqrt_pos.mpr hα
    have hss : s α * s α * w α = 1 := by
      have : s α * s α = (w α)⁻¹ := by
        dsimp [s]; rw [← Real.rpow_add hw_pos]; norm_num [Real.rpow_neg_one]
      rw [this, inv_mul_cancel₀ hw_pos.ne']
    have hsc : ∀ c : ℂ, c = ((s α * s α * w α : ℝ) : ℂ) * c := fun c ↦ by rw [hss]; simp
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hA ▸ hu)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [hfα, hgα]
      simp only [fFun, gFun, inner_smul_left, inner_smul_right, inner_rotVec_e₀,
        Complex.conj_ofReal, smul_smul]
      congr 1; conv_lhs => rw [hsc c]
      push_cast; ring
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hB ▸ hv)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [hfα, hgα]
      simp only [fFun, gFun, inner_smul_left, inner_smul_right, inner_e₀_rotVec,
        Complex.conj_ofReal, smul_smul]
      congr 1; conv_lhs => rw [hsc c]
      push_cast; ring

end GeneratorsAndCounterexamples

end Papers.arxiv_2301_07448
