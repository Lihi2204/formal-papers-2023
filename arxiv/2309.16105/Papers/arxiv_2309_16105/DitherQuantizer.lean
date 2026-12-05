module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dithered Lattice Quantization, Zamir Crypto Lemma, and Entropy Bounds

1D subtractive dithered lattice quantization, Zamir's Crypto Lemma for single and multi-node
schemes, and discrete Shannon entropy bounds (`arXiv:2309.16105v1`, Secs. 7.1, 7.3, App. C).

## Source correspondence

* `precision.tex`, Section 7.1 (lines 40–52) and Section 7.3.
* `appendix1.tex`, Appendix C (lines 108–123).

## Formalization notes

* `precision.tex:44` writes $Q_i^{(A)}(x) = Q_\Lambda(x) + D_i^{(A)}$, omitting the subtractive
  dither term $-D_i^{(A)}$ inside $Q_\Lambda$; `subtractiveQuantize` formalizes the standard
  subtractive dithered quantizer $Q_\Lambda(x - d) + d$ required by Zamir's Crypto Lemma.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2309_16105

/-! ### 1. 1D Lattice Quantizer and Bridging -/

/-- Integer lattice bucket index `⌈x / Δ - 1 / 2⌉` for step size `Δ`. -/
noncomputable def latticeBucket (Δ x : ℝ) : ℤ := ⌈x / Δ - 1 / 2⌉

lemma latticeBucket_def (Δ x : ℝ) : latticeBucket Δ x = ⌈x / Δ - 1 / 2⌉ := by rfl

/-- Uniform 1D lattice rounding `Δ * ⌈x / Δ - 1 / 2⌉` onto `Δ ℤ`. -/
noncomputable def latticeRound (Δ x : ℝ) : ℝ := Δ * (latticeBucket Δ x : ℝ)

lemma latticeRound_def (Δ x : ℝ) : latticeRound Δ x = Δ * (⌈x / Δ - 1 / 2⌉ : ℝ) := by rfl

lemma latticeRound_eq_mul_bucket (Δ x : ℝ) :
    latticeRound Δ x = Δ * (latticeBucket Δ x : ℝ) := by rfl

/-- Subtractive dithered 1D lattice quantizer `Q_Λ(x - d) + d`. -/
noncomputable def subtractiveQuantize (Δ x d : ℝ) : ℝ := latticeRound Δ (x - d) + d

lemma subtractiveQuantize_def (Δ x d : ℝ) :
    subtractiveQuantize Δ x d = latticeRound Δ (x - d) + d := by rfl

/-- Subtractive quantization error `x - Q(x) = (x - d) - Q_Λ(x - d)`. -/
noncomputable def quantError (Δ x d : ℝ) : ℝ := x - subtractiveQuantize Δ x d

lemma quantError_def (Δ x d : ℝ) : quantError Δ x d = x - subtractiveQuantize Δ x d := by rfl

lemma quantError_eq_sub_latticeRound (Δ x d : ℝ) :
    quantError Δ x d = (x - d) - latticeRound Δ (x - d) := by
  rw [quantError_def, subtractiveQuantize_def]; ring

lemma subtractiveQuantize_eq_sub_quantError (Δ x d : ℝ) :
    subtractiveQuantize Δ x d = x - quantError Δ x d := by rw [quantError_def]; ring

lemma measurable_latticeBucket (Δ : ℝ) : Measurable (latticeBucket Δ) := by
  rw [show latticeBucket Δ = fun x ↦ ⌈x / Δ - 1 / 2⌉ from funext (latticeBucket_def Δ)]
  exact Int.measurable_ceil.comp ((measurable_id.div_const Δ).sub_const (1 / 2))

lemma measurable_latticeRound (Δ : ℝ) : Measurable (latticeRound Δ) := by
  rw [show latticeRound Δ = fun x ↦ Δ * (latticeBucket Δ x : ℝ) from
    funext (latticeRound_eq_mul_bucket Δ)]
  exact measurable_const.mul (measurable_from_top.comp (measurable_latticeBucket Δ))

lemma measurable_subtractiveQuantize (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ subtractiveQuantize Δ p.1 p.2) := by
  simp_rw [subtractiveQuantize_def]
  exact ((measurable_latticeRound Δ).comp (measurable_fst.sub measurable_snd)).add measurable_snd

lemma measurable_quantError (Δ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ quantError Δ p.1 p.2) := by
  simp_rw [quantError_def]; exact measurable_fst.sub (measurable_subtractiveQuantize Δ)

lemma latticeBucket_eq_iff {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    latticeBucket Δ x = k ↔ x ∈ Set.Ioc (((k : ℝ) - 1 / 2) * Δ) (((k : ℝ) + 1 / 2) * Δ) := by
  rw [latticeBucket_def, Int.ceil_eq_iff, Set.mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(lt_div_iff₀ hΔ).mp (by linarith), (div_le_iff₀ hΔ).mp (by linarith)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [(lt_div_iff₀ hΔ).mpr h1],
      by linarith [(div_le_iff₀ hΔ).mpr h2]⟩⟩

lemma latticeBucket_sub_eq_iff {Δ : ℝ} (hΔ : 0 < Δ) (d x : ℝ) (k : ℤ) :
    latticeBucket Δ (x - d) = k ↔
      x ∈ Set.Ioc (d + ((k : ℝ) - 1 / 2) * Δ) (d + ((k : ℝ) + 1 / 2) * Δ) := by
  rw [latticeBucket_eq_iff hΔ, Set.mem_Ioc, Set.mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

lemma latticeBucket_eq_zero_of_mem_Ioc {Δ : ℝ} (hΔ : 0 < Δ) {x : ℝ}
    (hx : x ∈ Set.Ioc (-Δ / 2) (Δ / 2)) : latticeBucket Δ x = 0 := by
  rw [latticeBucket_eq_iff hΔ, Set.mem_Ioc]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma latticeBucket_add_int_mul {Δ : ℝ} (hΔ : Δ ≠ 0) (x : ℝ) (k : ℤ) :
    latticeBucket Δ (x + (k : ℝ) * Δ) = latticeBucket Δ x + k := by
  rw [latticeBucket_def, latticeBucket_def,
    show (x + (k : ℝ) * Δ) / Δ - 1 / 2 = (x / Δ - 1 / 2) + (k : ℝ) by field_simp [hΔ]; ring,
    Int.ceil_add_intCast]

lemma latticeRound_add_int_mul {Δ : ℝ} (hΔ : Δ ≠ 0) (x : ℝ) (k : ℤ) :
    latticeRound Δ (x + (k : ℝ) * Δ) = latticeRound Δ x + (k : ℝ) * Δ := by
  rw [latticeRound_eq_mul_bucket, latticeRound_eq_mul_bucket,
    latticeBucket_add_int_mul hΔ x k, Int.cast_add]; ring

lemma sub_latticeRound_mem_Ioc {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    x - latticeRound Δ x ∈ Set.Ioc (-Δ / 2) (Δ / 2) := by
  obtain ⟨h1, h2⟩ := (latticeBucket_eq_iff hΔ x (latticeBucket Δ x)).mp rfl
  rw [latticeRound_eq_mul_bucket]; exact ⟨by linarith, by linarith⟩

lemma quantError_mem_Ioc {Δ : ℝ} (hΔ : 0 < Δ) (x d : ℝ) :
    quantError Δ x d ∈ Set.Ioc (-Δ / 2) (Δ / 2) := by
  rw [quantError_eq_sub_latticeRound]; exact sub_latticeRound_mem_Ioc hΔ (x - d)

/-- 1D nearest-lattice quantizer lifted to `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def latticeQuantizer1D (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ latticeRound Δ (x 0))

lemma latticeQuantizer1D_def (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    latticeQuantizer1D Δ x = WithLp.toLp 2 (fun _ : Fin 1 ↦ latticeRound Δ (x 0)) := by rfl

@[simp] lemma latticeQuantizer1D_apply (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    latticeQuantizer1D Δ x i = latticeRound Δ (x 0) := by rfl

theorem isLatticeQuantizer_latticeQuantizer1D {Δ : ℝ} (hΔ : 0 < Δ) :
    PaperLib.InformationTheory.IsLatticeQuantizer
      (Δ • ZLattice.stdEuclideanLattice 1) (latticeQuantizer1D Δ) := by
  rw [PaperLib.InformationTheory.isLatticeQuantizer_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [show latticeQuantizer1D Δ = fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ latticeRound Δ (x 0))
      from funext (latticeQuantizer1D_def Δ)]
    exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (Measurable.of_eval fun _ ↦
      (measurable_latticeRound Δ).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable)
  · intro x
    let z : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (latticeBucket Δ (x 0) : ℝ))
    rw [show latticeQuantizer1D Δ x = Δ • z from by
      ext i; simp [latticeQuantizer1D_apply, latticeRound_eq_mul_bucket, z]]
    exact Submodule.smul_mem_pointwise_smul z Δ _
      (ZLattice.mem_stdEuclideanLattice_iff.2 fun _ ↦ ⟨latticeBucket Δ (x 0), rfl⟩)
  · intro x y hy
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨k, hk⟩ := (ZLattice.mem_stdEuclideanLattice_iff.1 hz) 0
    ext i; rw [Fin.eq_zero i]
    simp only [latticeQuantizer1D_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hk, mul_comm Δ (k : ℝ), latticeRound_add_int_mul hΔ.ne' (x 0) k]

theorem isMinDistQuantizer_latticeQuantizer1D {Δ : ℝ} (hΔ : 0 < Δ) :
    PaperLib.InformationTheory.IsMinDistQuantizer
      (Δ • ZLattice.stdEuclideanLattice 1) (latticeQuantizer1D Δ) := by
  rw [PaperLib.InformationTheory.isMinDistQuantizer_iff]
  refine ⟨isLatticeQuantizer_latticeQuantizer1D hΔ, fun x y hy ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨k, hk⟩ := (ZLattice.mem_stdEuclideanLattice_iff.1 hz) 0
  have herr := sub_latticeRound_mem_Ioc hΔ (x 0)
  rw [show ‖x - latticeQuantizer1D Δ x‖ = |x 0 - latticeRound Δ (x 0)| by
      rw [EuclideanSpace.norm_eq]; simp [Finset.univ_unique, Real.sqrt_sq_eq_abs],
    show ‖x - Δ • z‖ = |x 0 - (k : ℝ) * Δ| by
      rw [EuclideanSpace.norm_eq]; simp [Finset.univ_unique, hk, mul_comm Δ, Real.sqrt_sq_eq_abs]]
  have hhalf : |x 0 - latticeRound Δ (x 0)| ≤ Δ / 2 := abs_le.2 ⟨by linarith [herr.1], herr.2⟩
  by_cases hkm : k = latticeBucket Δ (x 0)
  · subst hkm; rw [latticeRound_eq_mul_bucket, mul_comm Δ]
  · have hsep : (1 : ℝ) ≤ |((latticeBucket Δ (x 0) - k : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hkm))
    have hid : (x 0 - (k : ℝ) * Δ) - (x 0 - latticeRound Δ (x 0)) =
        Δ * ((latticeBucket Δ (x 0) - k : ℤ) : ℝ) := by
      rw [latticeRound_eq_mul_bucket, Int.cast_sub]; ring
    have htri := abs_sub (x 0 - (k : ℝ) * Δ) (x 0 - latticeRound Δ (x 0))
    rw [hid, abs_mul, abs_of_pos hΔ] at htri
    linarith [le_mul_of_one_le_right hΔ.le hsep]

theorem quantizerSecondMoment_latticeQuantizer1D {Δ : ℝ} (hΔ : 0 < Δ) :
    PaperLib.InformationTheory.quantizerSecondMoment (latticeQuantizer1D Δ) = Δ ^ 2 / 12 := by
  have : NeZero Δ := ⟨hΔ.ne'⟩
  rw [(isMinDistQuantizer_latticeQuantizer1D hΔ).quantizerSecondMoment_eq_voronoiSecondMoment,
    PaperLib.InformationTheory.voronoiSecondMoment_smul _ hΔ,
    PaperLib.InformationTheory.voronoiSecondMoment_stdEuclideanLattice_one]; ring

/-! ### 2. Zamir Crypto Lemma (1D and Multi-Node) -/

/-- Fixed-`x` quantization error `d ↦ quantError Δ x d` preserves `uniformMeasure (-Δ/2) (Δ/2)`. -/
theorem measurePreserving_quantError {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    MeasurePreserving (quantError Δ x)
      (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))
      (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) := by
  have hmeas : Measurable (quantError Δ x) :=
    (measurable_quantError Δ).comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, TauCeti.Probability.uniformMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply]; congr 1
  set I : Set ℝ := Set.Ioc (-Δ / 2) (Δ / 2); set S' : Set ℝ := S ∩ I
  have hS' : MeasurableSet S' := hS.inter measurableSet_Ioc
  let A : ℤ → Set ℝ := fun k ↦ {d ∈ I | x - d - (k : ℝ) * Δ ∈ S'}
  let B : ℤ → Set ℝ := fun k ↦ {y ∈ S' | x - y - (k : ℝ) * Δ ∈ I}
  have hbo : ∀ z : ℝ, ∀ k : ℤ, z - (k : ℝ) * Δ ∈ I → latticeBucket Δ z = k := fun z k hzk ↦ by
    calc latticeBucket Δ z
        = latticeBucket Δ ((z - (k : ℝ) * Δ) + (k : ℝ) * Δ) := by ring_nf
      _ = latticeBucket Δ (z - (k : ℝ) * Δ) + k := latticeBucket_add_int_mul hΔ.ne' _ k
      _ = k := by rw [latticeBucket_eq_zero_of_mem_Ioc hΔ hzk, zero_add]
  have hA_eq : (quantError Δ x ⁻¹' S) ∩ I = ⋃ k : ℤ, A k := by
    ext d; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hdS, hdI⟩
      have heq : quantError Δ x d = x - d - (latticeBucket Δ (x - d) : ℝ) * Δ := by
        rw [quantError_eq_sub_latticeRound, latticeRound_eq_mul_bucket]; ring
      exact ⟨latticeBucket Δ (x - d), hdI, heq ▸ ⟨hdS, quantError_mem_Ioc hΔ x d⟩⟩
    · rintro ⟨k, hdI, hxdS⟩
      have heq : quantError Δ x d = x - d - (k : ℝ) * Δ := by
        rw [quantError_eq_sub_latticeRound, latticeRound_eq_mul_bucket, hbo (x - d) k hxdS.2]; ring
      exact ⟨heq ▸ hxdS.1, hdI⟩
  have hB_eq : S' = ⋃ k : ℤ, B k := by
    ext y; simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq]
    refine ⟨fun hy ↦ ⟨latticeBucket Δ (x - y), hy, ?_⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
    have herr := sub_latticeRound_mem_Ioc hΔ (x - y)
    rwa [latticeRound_eq_mul_bucket, mul_comm Δ] at herr
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun d h1 h2 ↦
      hne ((hbo (x - d) _ h1.2.2).symm.trans (hbo (x - d) _ h2.2.2))
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun y h1 h2 ↦
      hne ((hbo (x - y) _ h1.2).symm.trans (hbo (x - y) _ h2.2))
  have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun _ ↦
    measurableSet_Ioc.inter (hS'.preimage ((measurable_const.sub measurable_id).sub_const _))
  have hB_meas : ∀ k : ℤ, MeasurableSet (B k) := fun _ ↦
    hS'.inter (measurableSet_Ioc.preimage ((measurable_const.sub measurable_id).sub_const _))
  rw [hA_eq, measure_iUnion hA_disj hA_meas]
  conv_rhs => rw [hB_eq, measure_iUnion hB_disj hB_meas]
  refine tsum_congr fun k ↦ ?_
  have hpre : A k = (fun t : ℝ ↦ x - (k : ℝ) * Δ - t) ⁻¹' B k := by
    ext d; simp only [Set.mem_preimage, A, B, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by convert h2 using 1; ring, by convert h1 using 1; ring⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by convert h2 using 1; ring, by convert h1 using 1; ring⟩⟩
  rw [hpre]
  exact (Measure.measurePreserving_sub_left (volume : Measure ℝ)
    (x - (k : ℝ) * Δ)).measure_preimage (hB_meas k).nullMeasurableSet

private lemma map_prod_fiber_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [IsProbabilityMeasure ν] {g : α → β → β}
    (hg : Measurable (fun p : α × β ↦ g p.1 p.2)) (hmp : ∀ a : α, MeasurePreserving (g a) ν ν) :
    (μ.prod ν).map (fun p : α × β ↦ (p.1, g p.1 p.2)) = μ.prod ν := by
  let G : α × β → α × β := fun p ↦ (p.1, g p.1 p.2)
  have hG : Measurable G := measurable_fst.prodMk hg
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply hG (hA.prod hB), Measure.prod_apply (hG (hA.prod hB))]
  have hslice : ∀ a : α, ν (Prod.mk a ⁻¹' (G ⁻¹' (A ×ˢ B))) = A.indicator (fun _ ↦ ν B) a := by
    intro a; by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, show Prod.mk a ⁻¹' (G ⁻¹' (A ×ˢ B)) = g a ⁻¹' B by
        ext b; simp [G, ha], (hmp a).measure_preimage hB.nullMeasurableSet]
    · rw [Set.indicator_of_notMem ha,
        show Prod.mk a ⁻¹' (G ⁻¹' (A ×ˢ B)) = ∅ by ext b; simp [G, ha], measure_empty]
  simp_rw [hslice]; rw [lintegral_indicator hA, setLIntegral_const, mul_comm]

private lemma memLp_id_uniformMeasure_Ioc {Δ : ℝ} (hΔ : 0 < Δ) :
    MemLp id 2 (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine MemLp.of_bound aestronglyMeasurable_id (Δ / 2) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [id_eq, Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩

/-- Joint law of `(W, quantError Δ (g ∘ W) D)` on any probability space with `IndepFun W D`. -/
theorem map_prod_quantError_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {W : Ω → α} {g : α → ℝ} {D : Ω → ℝ} (hW : AEMeasurable W P) (hg : Measurable g)
    (hWD : IndepFun W D P)
    (hD : HasLaw D (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) P) :
    P.map (fun ω ↦ (W ω, quantError Δ (g (W ω)) (D ω))) =
      (P.map W).prod (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) := by
  set μU := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have : IsProbabilityMeasure μU :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance
  have hprod : P.map (fun ω ↦ (W ω, D ω)) = (P.map W).prod μU := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW hD.aemeasurable).mp hWD, hD.map_eq]
  have hG : Measurable (fun p : α × ℝ ↦ quantError Δ (g p.1) p.2) :=
    (measurable_quantError Δ).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  rw [show P.map (fun ω ↦ (W ω, quantError Δ (g (W ω)) (D ω))) =
      ((P.map W).prod μU).map (fun p : α × ℝ ↦ (p.1, quantError Δ (g p.1) p.2)) by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hG).aemeasurable
      (hW.prodMk hD.aemeasurable)]; rfl]
  exact map_prod_fiber_eq hG fun w ↦ measurePreserving_quantError hΔ (g w)

/-- **Zamir's Crypto Lemma (1D)**: for independent `X` and `D ~ Uniform(-Δ/2, Δ/2]`, the
quantization error `Y = quantError Δ X D` is uniform on `(-Δ/2, Δ/2]`, independent of `X`,
and has mean `0`, second moment `Δ^2 / 12`, and `MemLp Y 2 P`. -/
theorem cryptoLemma_indep_and_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {X D : Ω → ℝ} (hX : AEMeasurable X P) (hXD : IndepFun X D P)
    (hD : HasLaw D (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) P) :
    HasLaw (fun ω ↦ quantError Δ (X ω) (D ω))
        (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) P ∧
      IndepFun X (fun ω ↦ quantError Δ (X ω) (D ω)) P ∧
      (∫ ω, quantError Δ (X ω) (D ω) ∂P = 0) ∧
      (∫ ω, quantError Δ (X ω) (D ω) ^ 2 ∂P = Δ ^ 2 / 12) ∧
      MemLp (fun ω ↦ quantError Δ (X ω) (D ω)) 2 P := by
  set μU := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have : IsProbabilityMeasure μU :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  set Y : Ω → ℝ := fun ω ↦ quantError Δ (X ω) (D ω)
  have hY_meas : AEMeasurable Y P :=
    (measurable_quantError Δ).comp_aemeasurable (hX.prodMk hD.aemeasurable)
  have hjoint := map_prod_quantError_eq hΔ hX measurable_id hXD hD; dsimp only [id_eq] at hjoint
  have hlawY : HasLaw Y μU P := ⟨hY_meas, by
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
    rw [show P.map Y = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hX.prodMk hY_meas)]; rfl, hjoint, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hmean : ∫ ω, Y ω ∂P = 0 := by
    rw [hlawY.integral_eq, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
  have hmemLp : MemLp Y 2 P := (memLp_map_measure_iff aestronglyMeasurable_id hY_meas).mp
    (hlawY.map_eq ▸ memLp_id_uniformMeasure_Ioc hΔ)
  have hsq : ∫ ω, Y ω ^ 2 ∂P = Δ ^ 2 / 12 := by
    have hv := TauCeti.Probability.variance_id_uniformMeasure (a := -Δ / 2) (b := Δ / 2)
      (by linarith)
    rw [← hlawY.variance_eq, variance_eq_sub hmemLp, hmean] at hv
    simp only [Pi.pow_apply, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hv
    linarith [show (Δ / 2 - -Δ / 2) ^ 2 / 12 = Δ ^ 2 / 12 by ring]
  exact ⟨hlawY, (indepFun_iff_map_prod_eq_prod_map_map hX hY_meas).mpr
    (hjoint.trans (congrArg _ hlawY.map_eq.symm)), hmean, hsq, hmemLp⟩

/-- Combining two independent families `V` and `Y` into a single `iIndepFun` on `κ ⊕ ι`. -/
theorem iIndepFun_sumElim_of_indepFun {Ω κ ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Finite κ] [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : κ → Ω → β} {Y : ι → Ω → β}
    (hV_meas : ∀ k : κ, AEMeasurable (V k) P) (hY_meas : ∀ i : ι, AEMeasurable (Y i) P)
    (hV : iIndepFun V P) (hY : iIndepFun Y P)
    (hVY : IndepFun (fun ω k ↦ V k ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (Sum.elim V Y) P := by
  classical
  let : Fintype κ := Fintype.ofFinite κ; let : Fintype ι := Fintype.ofFinite ι
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let A : κ → Set β := fun k ↦ if Sum.inl k ∈ S then sets (Sum.inl k) else Set.univ
  let B : ι → Set β := fun i ↦ if Sum.inr i ∈ S then sets (Sum.inr i) else Set.univ
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    dsimp only [A]; split_ifs with hk; · exact hsets _ hk
    · exact MeasurableSet.univ
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    dsimp only [B]; split_ifs with hi; · exact hsets _ hi
    · exact MeasurableSet.univ
  have hV_vec : AEMeasurable (fun ω k ↦ V k ω) P := aemeasurable_pi_iff.mpr hV_meas
  have hY_vec : AEMeasurable (fun ω i ↦ Y i ω) P := aemeasurable_pi_iff.mpr hY_meas
  have hjoint : P.map (fun ω ↦ (fun k ↦ V k ω, fun i ↦ Y i ω)) =
      (Measure.pi fun k ↦ P.map (V k)).prod (Measure.pi fun i ↦ P.map (Y i)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV_vec hY_vec).mp hVY,
      (iIndepFun_iff_map_fun_eq_pi_map hV_meas).mp hV,
      (iIndepFun_iff_map_fun_eq_pi_map hY_meas).mp hY]
  have hpre : (⋂ u ∈ S, Sum.elim V Y u ⁻¹' sets u) =
      (fun ω ↦ (fun k ↦ V k ω, fun i ↦ Y i ω)) ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      true_implies]
    refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun i ↦ ?_⟩, fun ⟨hAω, hBω⟩ u hu ↦ ?_⟩
    · by_cases hk : Sum.inl k ∈ S
      · simpa [A, hk] using h (Sum.inl k) hk
      · simp only [A, hk, ↓reduceIte, Set.mem_univ]
    · by_cases hi : Sum.inr i ∈ S
      · simpa [B, hi] using h (Sum.inr i) hi
      · simp only [B, hi, ↓reduceIte, Set.mem_univ]
    · rcases u with k | i
      · simpa [A, hu] using hAω k
      · simpa [B, hu] using hBω i
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hV_vec.prodMk hY_vec)
    ((MeasurableSet.univ_pi hA_meas).prod (MeasurableSet.univ_pi hB_meas)),
    hjoint, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprodV : ∏ k : κ, (P.map (V k)) (A k) = ∏ k : κ,
      if Sum.inl k ∈ S then P (Sum.elim V Y (Sum.inl k) ⁻¹' sets (Sum.inl k)) else 1 :=
    Finset.prod_congr rfl fun k _ ↦ by
      by_cases hk : Sum.inl k ∈ S
      · simp only [A, hk, ↓reduceIte, Sum.elim_inl]
        exact Measure.map_apply_of_aemeasurable (hV_meas k) (hsets _ hk)
      · have : IsProbabilityMeasure (P.map (V k)) :=
          (Measure.isProbabilityMeasure_map_iff (hV_meas k)).mpr inferInstance
        simp [A, hk]
  have hprodY : ∏ i : ι, (P.map (Y i)) (B i) = ∏ i : ι,
      if Sum.inr i ∈ S then P (Sum.elim V Y (Sum.inr i) ⁻¹' sets (Sum.inr i)) else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by
      by_cases hi : Sum.inr i ∈ S
      · simp only [B, hi, ↓reduceIte, Sum.elim_inr]
        exact Measure.map_apply_of_aemeasurable (hY_meas i) (hsets _ hi)
      · have : IsProbabilityMeasure (P.map (Y i)) :=
          (Measure.isProbabilityMeasure_map_iff (hY_meas i)).mpr inferInstance
        simp [B, hi]
  rw [hprodV, hprodY, ← Fintype.prod_sum_type (fun u : κ ⊕ ι ↦
    if u ∈ S then P (Sum.elim V Y u ⁻¹' sets u) else 1), Fintype.prod_ite_mem]

/-- **Multi-node Zamir Crypto Lemma**: for independent uniform dithers `D i` independent of
`(W, X)`, the errors `Y i = quantError Δ (X i) (D i)` are i.i.d. uniform and independent of
`(W, X)`. -/
theorem cryptoLemma_indep_family {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {W : Ω → α} {X D : ι → Ω → ℝ} (hW : AEMeasurable W P) (hX : ∀ i : ι, AEMeasurable (X i) P)
    (hD : ∀ i : ι, HasLaw (D i) (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) P)
    (hD_indep : iIndepFun D P)
    (hWXD : IndepFun (fun ω ↦ (W ω, fun i ↦ X i ω)) (fun ω i ↦ D i ω) P) :
    let Y : ι → Ω → ℝ := fun i ω ↦ quantError Δ (X i ω) (D i ω)
    P.map (fun ω ↦ ((W ω, fun i ↦ X i ω), fun i ↦ Y i ω)) =
        (P.map (fun ω ↦ (W ω, fun i ↦ X i ω))).prod
          (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) ∧
      IndepFun (fun ω ↦ (W ω, fun i ↦ X i ω)) (fun ω i ↦ Y i ω) P ∧
      iIndepFun Y P ∧
      (∀ i : ι, HasLaw (Y i) (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) P) := by
  intro Y
  set μU := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have : IsProbabilityMeasure μU :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hWX_meas : AEMeasurable (fun ω ↦ (W ω, fun i ↦ X i ω)) P :=
    hW.prodMk (aemeasurable_pi_iff.mpr hX)
  have : IsProbabilityMeasure (P.map (fun ω ↦ (W ω, fun i ↦ X i ω))) :=
    (Measure.isProbabilityMeasure_map_iff hWX_meas).mpr inferInstance
  have hD_vec : HasLaw (fun ω i ↦ D i ω) (Measure.pi fun _ : ι ↦ μU) P :=
    (iIndepFun_iff_hasLaw_pi_pi hD).mp hD_indep
  have hprod : P.map (fun ω ↦ ((W ω, fun i ↦ X i ω), fun i ↦ D i ω)) =
      (P.map (fun ω ↦ (W ω, fun i ↦ X i ω))).prod (Measure.pi fun _ : ι ↦ μU) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hWX_meas hD_vec.aemeasurable).mp hWXD,
      hD_vec.map_eq]
  let g : (α × (ι → ℝ)) → (ι → ℝ) → (ι → ℝ) := fun p d i ↦ quantError Δ (p.2 i) (d i)
  have hg : Measurable (fun q : (α × (ι → ℝ)) × (ι → ℝ) ↦ g q.1 q.2) := by
    dsimp only [g]
    exact measurable_pi_iff.mpr fun i ↦ (measurable_quantError Δ).comp
      (show Measurable fun q : (α × (ι → ℝ)) × (ι → ℝ) ↦ (q.1.2 i, q.2 i) from
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  have hmp : ∀ p : α × (ι → ℝ),
      MeasurePreserving (g p) (Measure.pi fun _ : ι ↦ μU) (Measure.pi fun _ : ι ↦ μU) := by
    refine fun p ↦ ⟨measurable_pi_iff.mpr fun i ↦ (measurable_quantError Δ).comp
      (show Measurable fun d : ι → ℝ ↦ (p.2 i, d i) from
        measurable_const.prodMk (measurable_pi_apply i)), ?_⟩
    rw [Measure.pi_map_pi fun i ↦ (measurePreserving_quantError hΔ (p.2 i)).aemeasurable]
    congr 1; funext i; exact (measurePreserving_quantError hΔ (p.2 i)).map_eq
  have hjoint : P.map (fun ω ↦ ((W ω, fun i ↦ X i ω), fun i ↦ Y i ω)) =
      (P.map (fun ω ↦ (W ω, fun i ↦ X i ω))).prod (Measure.pi fun _ : ι ↦ μU) := by
    rw [show P.map (fun ω ↦ ((W ω, fun i ↦ X i ω), fun i ↦ Y i ω)) =
        ((P.map (fun ω ↦ (W ω, fun i ↦ X i ω))).prod (Measure.pi fun _ : ι ↦ μU)).map
          (fun q : (α × (ι → ℝ)) × (ι → ℝ) ↦ (q.1, g q.1 q.2)) by
      rw [← hprod, AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hg).aemeasurable
        (hWX_meas.prodMk hD_vec.aemeasurable)]; rfl]
    exact map_prod_fiber_eq hg hmp
  have hY_vec_meas : AEMeasurable (fun ω i ↦ Y i ω) P := aemeasurable_pi_iff.mpr fun i ↦
    (measurable_quantError Δ).comp_aemeasurable ((hX i).prodMk (hD i).aemeasurable)
  have hlawY_vec : HasLaw (fun ω i ↦ Y i ω) (Measure.pi fun _ : ι ↦ μU) P := ⟨hY_vec_meas, by
    rw [show P.map (fun ω i ↦ Y i ω) =
        (P.map (fun ω ↦ ((W ω, fun i ↦ X i ω), fun i ↦ Y i ω))).map Prod.snd by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hWX_meas.prodMk hY_vec_meas)]; rfl,
      hjoint, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hlawY_each : ∀ i : ι, HasLaw (Y i) μU P := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ μU) i).hasLaw.comp hlawY_vec
  exact ⟨hjoint, (indepFun_iff_map_prod_eq_prod_map_map hWX_meas hY_vec_meas).mpr
    (hjoint.trans (congrArg _ hlawY_vec.map_eq.symm)),
    (iIndepFun_iff_hasLaw_pi_pi hlawY_each).mpr hlawY_vec, hlawY_each⟩

/-- Product-measure specialization of `cryptoLemma_indep_family` on `Ω₀ × (ι → ℝ)`. -/
theorem cryptoLemma_prod_family {Ω₀ α ι : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    [Fintype ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {Δ : ℝ} (hΔ : 0 < Δ)
    {W : Ω₀ → α} {X : ι → Ω₀ → ℝ} (hW : AEMeasurable W P₀) (hX : ∀ i : ι, AEMeasurable (X i) P₀) :
    let P := P₀.prod (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))
    let Y : ι → Ω₀ × (ι → ℝ) → ℝ := fun i ω ↦ quantError Δ (X i ω.1) (ω.2 i)
    IndepFun (fun ω ↦ (W ω.1, fun i ↦ X i ω.1)) (fun ω i ↦ Y i ω) P ∧
      iIndepFun Y P ∧
      (∀ i : ι, HasLaw (Y i) (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) P) := by
  intro P Y
  set μU := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have : IsProbabilityMeasure μU :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hsnd : HasLaw (Prod.snd : Ω₀ × (ι → ℝ) → ι → ℝ) (Measure.pi fun _ : ι ↦ μU) P :=
    ⟨measurable_snd.aemeasurable, by
      dsimp only [P, μU]; rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hD : ∀ i : ι, HasLaw (fun ω : Ω₀ × (ι → ℝ) ↦ ω.2 i) μU P := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ μU) i).hasLaw.comp hsnd
  have hqmp : QuasiMeasurePreserving (Prod.fst : Ω₀ × (ι → ℝ) → Ω₀) P P₀ :=
    (MeasureTheory.measurePreserving_fst (μ := P₀)
      (ν := Measure.pi fun _ : ι ↦ μU)).quasiMeasurePreserving
  have hW' : AEMeasurable (fun ω : Ω₀ × (ι → ℝ) ↦ W ω.1) P := hW.comp_quasiMeasurePreserving hqmp
  have hX' : ∀ i : ι, AEMeasurable (fun ω : Ω₀ × (ι → ℝ) ↦ X i ω.1) P := fun i ↦
    (hX i).comp_quasiMeasurePreserving hqmp
  let f₀ : Ω₀ → α × (ι → ℝ) := fun ω₀ ↦ (W ω₀, fun i ↦ X i ω₀)
  have hf₀ : AEMeasurable f₀ P₀ := hW.prodMk (aemeasurable_pi_iff.mpr hX)
  have hfst : P.map Prod.fst = P₀ := by
    dsimp only [P, μU]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hWXD : IndepFun (fun ω : Ω₀ × (ι → ℝ) ↦ f₀ ω.1)
      (fun ω : Ω₀ × (ι → ℝ) ↦ fun i ↦ ω.2 i) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hW'.prodMk (aemeasurable_pi_iff.mpr hX'))
        hsnd.aemeasurable, hsnd.map_eq,
      show P.map (fun ω ↦ f₀ ω.1) = P₀.map f₀ by
        rw [← hfst, AEMeasurable.map_map_of_aemeasurable (hfst ▸ hf₀) measurable_fst.aemeasurable]
        rfl]
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply_of_aemeasurable
        ((hW'.prodMk (aemeasurable_pi_iff.mpr hX')).prodMk hsnd.aemeasurable) (hA.prod hB),
      show (fun ω : Ω₀ × (ι → ℝ) ↦ (f₀ ω.1, ω.2)) ⁻¹' (A ×ˢ B) = (f₀ ⁻¹' A) ×ˢ B by ext ω; simp,
      Measure.prod_prod, Measure.map_apply_of_aemeasurable hf₀ hA]
  obtain ⟨_, h1, h2, h3⟩ := cryptoLemma_indep_family hΔ hW' hX' hD
    ((iIndepFun_iff_hasLaw_pi_pi hD).mpr hsnd) hWXD
  exact ⟨h1, h2, h3⟩

/-! ### 3. Discrete Shannon Entropy Lower Bound -/

/-- A probability measure `μ` on `ℝ` has differential entropy density `f` with finite
differential entropy `h = -∫ x, f x * log (f x)`. -/
def HasDiffEntropyDensity (μ : Measure ℝ) (f : ℝ → ℝ) (h : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x : ℝ, f x = 1 ∧
    Integrable (fun x : ℝ ↦ f x * Real.log (f x)) volume ∧ h = -∫ x : ℝ, f x * Real.log (f x)

lemma hasDiffEntropyDensity_def (μ : Measure ℝ) (f : ℝ → ℝ) (h : ℝ) :
    HasDiffEntropyDensity μ f h =
      (IsProbabilityMeasure μ ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x : ℝ, f x = 1 ∧
        Integrable (fun x : ℝ ↦ f x * Real.log (f x)) volume ∧
        h = -∫ x : ℝ, f x * Real.log (f x)) := by rfl

lemma hasDiffEntropyDensity_iff (μ : Measure ℝ) (f : ℝ → ℝ) (h : ℝ) :
    HasDiffEntropyDensity μ f h ↔
      IsProbabilityMeasure μ ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x : ℝ, f x = 1 ∧
        Integrable (fun x : ℝ ↦ f x * Real.log (f x)) volume ∧
        h = -∫ x : ℝ, f x * Real.log (f x) := by rfl

theorem HasDiffEntropyDensity.diffEntropy_eq {μ : Measure ℝ} {f : ℝ → ℝ} {h : ℝ}
    (hμ : HasDiffEntropyDensity μ f h) : InformationTheory.diffEntropy μ = (h : EReal) := by
  obtain ⟨_, hwd, hf0, hf_int, _, hfl_int, hh⟩ := hμ
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) := by
    rw [hwd]; exact Measure.rnDeriv_withDensity₀ volume hf_int.aemeasurable.ennreal_ofReal
  have hlog_ae : (fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
      =ᵐ[volume] fun x ↦ f x * Real.log (f x) := by
    filter_upwards [hrn] with x hx; rw [hx, ENNReal.toReal_ofReal (hf0 x)]
  rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_of_integrable
      (by rw [hwd]; exact withDensity_absolutelyContinuous _ _) (hfl_int.congr hlog_ae.symm),
    integral_congr_ae hlog_ae, ← hh]

/-- Standard Gaussian `N(0, 1)` satisfies `HasDiffEntropyDensity` with `2⁻¹ * log (2 * π * e)`. -/
theorem hasDiffEntropyDensity_gaussianReal_zero_one :
    HasDiffEntropyDensity (gaussianReal 0 1) (gaussianPDFReal 0 1)
      (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) := by
  have hwd : gaussianReal 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; simp_rw [gaussianPDF_def]
  have hf0 : ∀ x : ℝ, 0 ≤ gaussianPDFReal 0 1 x := fun x ↦ gaussianPDFReal_nonneg 0 1 x
  have hlog_eq : ∀ x : ℝ,
      Real.log (gaussianPDFReal 0 1 x) = -(2⁻¹ * Real.log (2 * Real.pi) + x ^ 2 / 2) := fun x ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]; ring
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hfl_int : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x))
      volume := by
    rw [show (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x)) =
        fun x ↦ gaussianPDFReal 0 1 x • -(2⁻¹ * Real.log (2 * Real.pi) + x ^ 2 / 2) by
      ext x; rw [smul_eq_mul, hlog_eq]]
    exact (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp ((integrable_const _).add (hsq_int.div_const 2)).neg
  have hh : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) =
      -∫ x : ℝ, gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x) := by
    rw [show ∫ x : ℝ, gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x) =
        ∫ x : ℝ, Real.log (gaussianPDFReal 0 1 x) ∂(gaussianReal 0 1) by
      rw [hwd, integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDFReal 0 1).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul])]
    simp_rw [hlog_eq]
    rw [integral_neg, neg_neg, integral_add (integrable_const _) (hsq_int.div_const 2),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_div,
      TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]; ring
  exact ⟨inferInstance, hwd, hf0, integrable_gaussianPDFReal 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, hfl_int, hh⟩

private lemma aemeasurable_of_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {g : ℝ → ℝ≥0∞}
    (hwd : P.map X = volume.withDensity g) : AEMeasurable X P := by
  by_contra hnot
  have h1 : (P.map X) {Classical.ofNonempty} = 1 := by
    rw [Measure.map_def, dite_eq_right hnot, ite_eq_right (IsProbabilityMeasure.ne_zero P),
      Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  have h0 : (P.map X) {Classical.ofNonempty} = 0 := by
    rw [hwd, withDensity_apply _ (measurableSet_singleton _),
      setLIntegral_measure_zero _ _ (by simp)]
  exact one_ne_zero (h1.symm.trans h0)

/-- Unconditional extended lower bound `ENNReal.ofReal (h - log Δ) ≤ H(⌈(X - d)/Δ - 1/2⌉)`. -/
theorem ofReal_sub_log_le_shannonEntropy_latticeBucket {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {h : ℝ}
    (hX : HasDiffEntropyDensity (P.map X) f h) {Δ : ℝ} (hΔ : 0 < Δ) (d : ℝ) :
    ENNReal.ofReal (h - Real.log Δ) ≤
      InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (X ω - d)) P := by
  obtain ⟨_, hwd, hf0, hf_int, hf_one, hfl_int, hh⟩ := hX
  have hX_meas : AEMeasurable X P := aemeasurable_of_eq_withDensity hwd
  let I : ℤ → Set ℝ := fun k ↦
    Set.Ioc (d + ((k : ℝ) - 1 / 2) * Δ) (d + ((k : ℝ) + 1 / 2) * Δ)
  have hI_meas : ∀ k : ℤ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
  have hI_disj : Pairwise (Function.onFun Disjoint I) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦
      hne (((latticeBucket_sub_eq_iff hΔ d x _).mpr h1).symm.trans
        ((latticeBucket_sub_eq_iff hΔ d x _).mpr h2))
  have hI_union : (⋃ k : ℤ, I k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨latticeBucket Δ (x - d), (latticeBucket_sub_eq_iff hΔ d x _).mp rfl⟩
  let p : ℤ → ℝ := fun k ↦ (P.map (fun ω ↦ latticeBucket Δ (X ω - d))).real {k}
  have hp_eq : ∀ k : ℤ, p k = ∫ x in I k, f x := fun k ↦ by
    have hmap_k : (P.map (fun ω ↦ latticeBucket Δ (X ω - d))) {k} = (P.map X) (I k) := by
      have hB : Measurable (fun x : ℝ ↦ latticeBucket Δ (x - d)) :=
        (measurable_latticeBucket Δ).comp (measurable_id.sub_const d)
      rw [show (fun ω ↦ latticeBucket Δ (X ω - d)) = (fun x ↦ latticeBucket Δ (x - d)) ∘ X from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hB.aemeasurable hX_meas,
        Measure.map_apply hB (measurableSet_singleton k)]
      congr 1; ext ω; exact latticeBucket_sub_eq_iff hΔ d ω k
    dsimp only [p]
    rw [Measure.real, hmap_k, hwd, withDensity_apply _ (hI_meas k),
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall fun x ↦ hf0 x),
      ENNReal.toReal_ofReal (setIntegral_nonneg (hI_meas k) fun x _ ↦ hf0 x)]
  have hp_nonneg : ∀ k : ℤ, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hp_hasSum : HasSum p 1 := by
    have hs := hasSum_integral_iUnion hI_meas hI_disj (by rw [hI_union]; exact hf_int.integrableOn)
    rw [hI_union, setIntegral_univ, hf_one] at hs; exact hs.congr_fun fun k ↦ hp_eq k
  have hfl_hasSum : HasSum (fun k : ℤ ↦ -∫ x in I k, f x * Real.log (f x)) h := by
    have hs := hasSum_integral_iUnion hI_meas hI_disj (by rw [hI_union]; exact hfl_int.integrableOn)
    rw [hI_union, setIntegral_univ] at hs; rw [hh]; exact hs.neg
  have hcell : ∀ k : ℤ,
      (-∫ x in I k, f x * Real.log (f x)) - p k * Real.log Δ ≤ Real.negMulLog (p k) := fun k ↦ by
    rcases eq_or_lt_of_le (hp_nonneg k) with hpk0 | hpk_pos
    · have hf_ae0 : f =ᵐ[volume.restrict (I k)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ hf0 x)
          hf_int.restrict).mp (by rw [← hp_eq k, ← hpk0])
      have hfl_ae0 : (fun x ↦ f x * Real.log (f x)) =ᵐ[volume.restrict (I k)] 0 := by
        filter_upwards [hf_ae0] with x hx; simp [hx]
      simp [integral_congr_ae hfl_ae0, ← hpk0, Real.negMulLog_zero]
    · let m : Measure ℝ := volume.restrict (I k)
      have hm_univ : m Set.univ = ENNReal.ofReal Δ := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; congr 1; ring
      have : IsFiniteMeasure m := ⟨by rw [hm_univ]; exact ENNReal.ofReal_lt_top⟩
      have : NeZero m := ⟨fun h0 ↦ by
        have h := congrArg (fun ξ : Measure ℝ ↦ ξ Set.univ) h0
        rw [hm_univ, FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at h; linarith⟩
      let μk : Measure ℝ := m.withDensity (fun x ↦ ENNReal.ofReal ((p k)⁻¹ * f x))
      have : IsProbabilityMeasure μk := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (hf_int.restrict.const_mul _)
            (Filter.Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hpk_pos.le) (hf0 x)),
          integral_const_mul, show ∫ x in I k, f x = p k from (hp_eq k).symm,
          inv_mul_cancel₀ hpk_pos.ne', ENNReal.ofReal_one]⟩
      have hrn : μk.rnDeriv m =ᵐ[m] fun x ↦ ENNReal.ofReal ((p k)⁻¹ * f x) :=
        Measure.rnDeriv_withDensity₀ m (hf_int.restrict.aemeasurable.const_mul _).ennreal_ofReal
      have hlog_ae : (fun x ↦ (μk.rnDeriv m x).toReal * Real.log (μk.rnDeriv m x).toReal) =ᵐ[m]
          fun x ↦ (p k)⁻¹ * (f x * Real.log (f x) - f x * Real.log (p k)) := by
        filter_upwards [hrn] with x hx
        rw [hx, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hpk_pos.le) (hf0 x))]
        rcases eq_or_lt_of_le (hf0 x) with hfx0 | hfx_pos
        · simp [← hfx0]
        · rw [Real.log_mul (inv_ne_zero hpk_pos.ne') hfx_pos.ne', Real.log_inv]; ring
      have hrel := InformationTheory.relDiffEntropy_le_log_measureReal_univ m μk
      rw [InformationTheory.relDiffEntropy_of_integrable (withDensity_absolutelyContinuous _ _)
          ((((hfl_int.restrict).sub (hf_int.restrict.mul_const _)).const_mul _).congr
            hlog_ae.symm),
        show m.real Set.univ = Δ by rw [Measure.real, hm_univ, ENNReal.toReal_ofReal hΔ.le],
        EReal.coe_le_coe_iff, integral_congr_ae hlog_ae, integral_const_mul,
        integral_sub hfl_int.restrict (hf_int.restrict.mul_const _), integral_mul_const,
        show ∫ x in I k, f x = p k from (hp_eq k).symm] at hrel
      have hmul := mul_le_mul_of_nonneg_left hrel hpk_pos.le
      rw [show p k * -((p k)⁻¹ * ((∫ x in I k, f x * Real.log (f x)) - p k * Real.log (p k))) =
          -(∫ x in I k, f x * Real.log (f x)) + p k * Real.log (p k) by
        field_simp [hpk_pos.ne']; ring] at hmul
      rw [Real.negMulLog_def]; linarith
  have ha_hasSum : HasSum (fun k : ℤ ↦ (-∫ x in I k, f x * Real.log (f x)) - p k * Real.log Δ)
      (h - Real.log Δ) := by simpa [one_mul] using hfl_hasSum.sub (hp_hasSum.mul_right (Real.log Δ))
  rw [InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropy_def]
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha_hasSum)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hp_le1 : ∀ k : ℤ, p k ≤ 1 := fun k ↦ by
    have hle := measureReal_mono (μ := P.map (fun ω ↦ latticeBucket Δ (X ω - d)))
      (Set.subset_univ {k})
    rwa [probReal_univ] at hle
  calc ENNReal.ofReal (∑ k ∈ s, _)
      ≤ ENNReal.ofReal (∑ k ∈ s, Real.negMulLog (p k)) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ ↦ hcell k)
    _ = ∑ k ∈ s, ENNReal.ofReal (Real.negMulLog (p k)) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.negMulLog_nonneg (hp_nonneg k) (hp_le1 k)
    _ ≤ ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (p k)) := sum_le_tsum s

/-- Real-valued entropy lower bound when `shannonEntropyRV` is finite (`≠ ⊤`). -/
theorem shannonEntropy_latticeBucket_ge_of_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {h : ℝ}
    (hX : HasDiffEntropyDensity (P.map X) f h) {Δ : ℝ} (hΔ : 0 < Δ) (d : ℝ)
    (hfin : InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (X ω - d)) P ≠ ⊤) :
    h - Real.log Δ ≤
      (InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (X ω - d)) P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_sub_log_le_shannonEntropy_latticeBucket hX hΔ d)

private lemma step_lower_bound_of_entropy_le {h Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (hle : ENNReal.ofReal (h - Real.log Δ) ≤ ENNReal.ofReal (M * Real.log 2)) :
    Real.exp h * (2 : ℝ) ^ (-M) ≤ Δ ∧ Real.exp (2 * h) / 12 * (2 : ℝ) ^ (-2 * M) ≤ Δ ^ 2 / 12 := by
  have hsub : h - Real.log Δ ≤ M * Real.log 2 := by
    by_contra hlt; push Not at hlt
    linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (Real.log_nonneg (by norm_num)))).mp hle]
  have hexp := Real.exp_le_exp.mpr (show h - M * Real.log 2 ≤ Real.log Δ by linarith)
  rw [Real.exp_log hΔ, Real.exp_sub, mul_comm M, Real.exp_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hexp
  have hsq : (Real.exp h * (2 : ℝ) ^ (-M)) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (by positivity) hexp 2
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-M)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show -M * ↑(2 : ℕ) = -2 * M by push_cast; ring,
    show ↑(2 : ℕ) * h = 2 * h by push_cast; ring] at hsq
  exact ⟨hexp, by linarith⟩

/-- Quantizer step and variance lower bound from `M`-bit quantization (`H ≤ M * log 2`). -/
theorem quantizer_step_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {h : ℝ}
    (hX : HasDiffEntropyDensity (P.map X) f h) {Δ : ℝ} (hΔ : 0 < Δ) (d : ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hH : InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (X ω - d)) P ≤
      ENNReal.ofReal (M * Real.log 2)) :
    Real.exp h * (2 : ℝ) ^ (-M) ≤ Δ ∧ Real.exp (2 * h) / 12 * (2 : ℝ) ^ (-2 * M) ≤ Δ ^ 2 / 12 :=
  step_lower_bound_of_entropy_le hΔ hM
    ((ofReal_sub_log_le_shannonEntropy_latticeBucket hX hΔ d).trans hH)

/-- Adding an independent random variable `W` cannot reduce discrete quantized entropy below
the differential-entropy lower bound `hA - log Δ`. -/
theorem diffEntropy_add_indep_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A W : Ω → ℝ} {f : ℝ → ℝ} {hA : ℝ}
    (hA_meas : AEMeasurable A P) (hW_meas : AEMeasurable W P) (hAW : IndepFun A W P)
    (hAd : HasDiffEntropyDensity (P.map A) f hA) {Δ : ℝ} (hΔ : 0 < Δ) (d : ℝ) :
    ENNReal.ofReal (hA - Real.log Δ) ≤
      InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (A ω + W ω - d)) P := by
  set μA := P.map A; set μW := P.map W
  have : IsProbabilityMeasure μA := (Measure.isProbabilityMeasure_map_iff hA_meas).2 inferInstance
  have : IsProbabilityMeasure μW := (Measure.isProbabilityMeasure_map_iff hW_meas).2 inferInstance
  have hprod : P.map (fun ω ↦ (A ω, W ω)) = μA.prod μW :=
    (indepFun_iff_map_prod_eq_prod_map_map hA_meas hW_meas).mp hAW
  let S : ℤ → Set (ℝ × ℝ) := fun k ↦ {q : ℝ × ℝ | latticeBucket Δ (q.1 + q.2 - d) = k}
  have hcomp_meas : Measurable (fun q : ℝ × ℝ ↦ latticeBucket Δ (q.1 + q.2 - d)) :=
    (measurable_latticeBucket Δ).comp ((measurable_fst.add measurable_snd).sub_const d)
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k ↦ hcomp_meas (measurableSet_singleton k)
  let pw : ℤ → ℝ → ℝ := fun k w ↦ μA.real ((fun a ↦ (a, w)) ⁻¹' S k)
  let pk : ℤ → ℝ := fun k ↦ (P.map (fun ω ↦ latticeBucket Δ (A ω + W ω - d))).real {k}
  have hpw_b : ∀ k : ℤ, ∀ w : ℝ, 0 ≤ pw k w ∧ pw k w ≤ 1 := fun k w ↦
    ⟨measureReal_nonneg, by
      have hle := measureReal_mono (μ := μA) (Set.subset_univ ((fun a ↦ (a, w)) ⁻¹' S k))
      rwa [probReal_univ] at hle⟩
  have hpw_meas : ∀ k : ℤ, Measurable (pw k) := fun k ↦
    (measurable_measure_prodMk_right (μ := μA) (hS_meas k)).ennreal_toReal
  have hpw_int : ∀ k : ℤ, Integrable (pw k) μW := fun k ↦
    Integrable.of_mem_Icc 0 1 (hpw_meas k).aemeasurable (Filter.Eventually.of_forall (hpw_b k))
  have hpk_eq : ∀ k : ℤ, pk k = ∫ w : ℝ, pw k w ∂μW := fun k ↦ by
    have hmap_k : (P.map (fun ω ↦ latticeBucket Δ (A ω + W ω - d))) {k} = (μA.prod μW) (S k) := by
      rw [show (fun ω ↦ latticeBucket Δ (A ω + W ω - d)) =
          (fun q : ℝ × ℝ ↦ latticeBucket Δ (q.1 + q.2 - d)) ∘ (fun ω ↦ (A ω, W ω)) by rfl,
        ← AEMeasurable.map_map_of_aemeasurable hcomp_meas.aemeasurable (hA_meas.prodMk hW_meas),
        hprod, Measure.map_apply hcomp_meas (measurableSet_singleton k)]; rfl
    dsimp only [pk]
    rw [Measure.real, hmap_k, Measure.prod_apply_symm (hS_meas k),
      show (fun w ↦ μA ((fun a ↦ (a, w)) ⁻¹' S k)) = fun w ↦ ENNReal.ofReal (pw k w) from by
        ext w; exact (ENNReal.ofReal_toReal (measure_ne_top μA _)).symm,
      ← ofReal_integral_eq_lintegral_ofReal (hpw_int k)
        (Filter.Eventually.of_forall fun w ↦ (hpw_b k w).1),
      ENNReal.toReal_ofReal (integral_nonneg fun w ↦ (hpw_b k w).1)]
  have hneg_int : ∀ k : ℤ, Integrable (fun w ↦ Real.negMulLog (pw k w)) μW := fun k ↦
    Integrable.of_mem_Icc 0 1 (Real.continuous_negMulLog.measurable.comp (hpw_meas k)).aemeasurable
      (Filter.Eventually.of_forall fun w ↦
        ⟨Real.negMulLog_nonneg (hpw_b k w).1 (hpw_b k w).2,
          (Real.negMulLog_le_one_sub_self (hpw_b k w).1).trans (by linarith [(hpw_b k w).1])⟩)
  have hjensen : ∀ k : ℤ,
      ∫⁻ w : ℝ, ENNReal.ofReal (Real.negMulLog (pw k w)) ∂μW ≤
        ENNReal.ofReal (Real.negMulLog (pk k)) := fun k ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hneg_int k) (Filter.Eventually.of_forall fun w ↦
      Real.negMulLog_nonneg (hpw_b k w).1 (hpw_b k w).2)]
    refine ENNReal.ofReal_le_ofReal ?_; rw [hpk_eq k]
    exact Real.concaveOn_negMulLog.le_map_integral
      Real.continuous_negMulLog.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun w ↦ (hpw_b k w).1) (hpw_int k) (hneg_int k)
  have hpt : ∀ w : ℝ,
      ENNReal.ofReal (hA - Real.log Δ) ≤ ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (pw k w)) :=
    fun w ↦ by
      have hlow := ofReal_sub_log_le_shannonEntropy_latticeBucket hAd hΔ (d - w)
      rw [InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropy_def] at hlow
      refine hlow.trans_eq (tsum_congr fun k ↦ ?_); congr 2
      have hm1 : Measurable (fun a : ℝ ↦ latticeBucket Δ (a - (d - w))) :=
        (measurable_latticeBucket Δ).comp (measurable_id.sub_const (d - w))
      have hset : (P.map (fun ω ↦ latticeBucket Δ (A ω - (d - w)))) {k} =
          μA ((fun a ↦ (a, w)) ⁻¹' S k) := by
        rw [show (fun ω ↦ latticeBucket Δ (A ω - (d - w))) =
            (fun a ↦ latticeBucket Δ (a - (d - w))) ∘ A by rfl,
          ← AEMeasurable.map_map_of_aemeasurable hm1.aemeasurable hA_meas,
          Measure.map_apply hm1 (measurableSet_singleton k)]
        congr 1; ext a; simp [S, sub_eq_add_neg, add_assoc]
      dsimp only [pw]; rw [Measure.real, hset, Measure.real]
  rw [← show ∫⁻ _w : ℝ, ENNReal.ofReal (hA - Real.log Δ) ∂μW = ENNReal.ofReal (hA - Real.log Δ) by
    rw [lintegral_const, measure_univ, mul_one],
    InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropy_def]
  calc ∫⁻ _w : ℝ, ENNReal.ofReal (hA - Real.log Δ) ∂μW
      ≤ ∫⁻ w : ℝ, (∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (pw k w))) ∂μW := lintegral_mono hpt
    _ = ∑' k : ℤ, ∫⁻ w : ℝ, ENNReal.ofReal (Real.negMulLog (pw k w)) ∂μW :=
        lintegral_tsum fun k ↦ (ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_negMulLog.measurable.comp (hpw_meas k))).aemeasurable
    _ ≤ ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (pk k)) := tsum_le_tsum hjensen

/-- Quantizer step and variance lower bound for `A + W` with independent `W`. -/
theorem quantizer_step_lower_bound_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A W : Ω → ℝ} {f : ℝ → ℝ} {hA : ℝ}
    (hA_meas : AEMeasurable A P) (hW_meas : AEMeasurable W P) (hAW : IndepFun A W P)
    (hAd : HasDiffEntropyDensity (P.map A) f hA) {Δ : ℝ} (hΔ : 0 < Δ) (d : ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hH : InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (A ω + W ω - d)) P ≤
      ENNReal.ofReal (M * Real.log 2)) :
    Real.exp hA * (2 : ℝ) ^ (-M) ≤ Δ ∧
      Real.exp (2 * hA) / 12 * (2 : ℝ) ^ (-2 * M) ≤ Δ ^ 2 / 12 :=
  step_lower_bound_of_entropy_le hΔ hM
    ((diffEntropy_add_indep_ge hA_meas hW_meas hAW hAd hΔ d).trans hH)

/-! ### 4. Discrete Shannon Entropy Upper Bound -/

private lemma sum_lorentz_weights_le (N : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Δ / (1 + ((k : ℝ) * Δ) ^ 2) ≤ Δ + Real.pi := by
  let q : ℤ → ℝ := fun k ↦ Δ / (1 + ((k : ℝ) * Δ) ^ 2)
  have hsplit : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), q k =
      q 0 + 2 * ∑ m ∈ Finset.range N, q ((m + 1 : ℕ) : ℤ) := by
    induction N with
    | zero => simp [q]
    | succ n ih =>
      have h1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ))
            (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show q (-((n + 1 : ℕ) : ℤ)) = q ((n + 1 : ℕ) : ℤ) by simp only [q]; push_cast; ring,
        ih, Finset.sum_range_succ]; ring
  have hint_pos : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume a b :=
    fun a b ↦ (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity).intervalIntegrable a b
  have hstep : ∀ m : ℕ, q ((m + 1 : ℕ) : ℤ) ≤
      ∫ x in ((m : ℝ) * Δ)..(((m + 1 : ℕ) : ℝ) * Δ), (1 + x ^ 2)⁻¹ := fun m ↦ by
    rw [show q ((m + 1 : ℕ) : ℤ) = ∫ _x in ((m : ℝ) * Δ)..(((m + 1 : ℕ) : ℝ) * Δ),
        (1 + (((m + 1 : ℕ) : ℝ) * Δ) ^ 2)⁻¹ by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((m + 1 : ℕ) : ℝ) * Δ - (m : ℝ) * Δ = Δ by push_cast; ring]; simp [q, div_eq_mul_inv]]
    refine intervalIntegral.integral_mono_on (by push_cast; linarith [hΔ.le])
      intervalIntegrable_const (hint_pos _ _) fun x hx ↦ inv_anti₀ (by positivity) ?_
    have hx0 : 0 ≤ x := le_trans (mul_nonneg (Nat.cast_nonneg m) hΔ.le) hx.1
    nlinarith [hx.2]
  have hsum_int : ∑ m ∈ Finset.range N, q ((m + 1 : ℕ) : ℤ) ≤
      ∫ x in (0 : ℝ)..((N : ℝ) * Δ), (1 + x ^ 2)⁻¹ :=
    (Finset.sum_le_sum fun m _ ↦ hstep m).trans_eq <| by
      simpa using intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) * Δ) (f := fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (n := N)
        fun k _ ↦ hint_pos _ _
  have harctan : ∫ x in (0 : ℝ)..((N : ℝ) * Δ), (1 + x ^ 2)⁻¹ ≤ Real.pi / 2 := by
    rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]; exact (Real.arctan_lt_pi_div_two _).le
  rw [hsplit, show q 0 = Δ by simp [q]]; linarith

/-- Discrete Shannon entropy upper bound under a uniform second-moment bound `∫ X^2 ≤ V`. -/
theorem shannonEntropy_latticeBucket_le_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Δ V : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hX2 : MemLp X 2 P) (hEX2 : ∫ ω, X ω ^ 2 ∂P ≤ V)
    {d : ℝ} (hd : d ∈ Set.Icc (-Δ / 2) (Δ / 2)) :
    InformationTheory.shannonEntropyRV (fun ω ↦ latticeBucket Δ (X ω - d)) P ≤
      ENNReal.ofReal (Real.log (1 / Δ) + (2 * V + 3 + Real.pi)) := by
  let B : Ω → ℤ := fun ω ↦ latticeBucket Δ (X ω - d)
  have hB_meas : AEMeasurable B P :=
    ((measurable_latticeBucket Δ).comp (measurable_id.sub_const d)).comp_aemeasurable
      hX2.aestronglyMeasurable.aemeasurable
  let B₀ : Ω → ℤ := hB_meas.mk B; have hB₀_meas : Measurable B₀ := hB_meas.measurable_mk
  let p : ℤ → ℝ := fun k ↦ (P.map B).real {k}
  let q : ℤ → ℝ := fun k ↦ Δ / (1 + ((k : ℝ) * Δ) ^ 2)
  have hp0 : ∀ k : ℤ, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hq0 : ∀ k : ℤ, 0 < q k := fun k ↦ div_pos hΔ0 (by positivity)
  have hp1 : ∀ k : ℤ, p k ≤ 1 := fun k ↦ by
    have hle := measureReal_mono (μ := P.map B) (Set.subset_univ {k}); rwa [probReal_univ] at hle
  have hp_sum_le : ∀ s : Finset ℤ, ∑ k ∈ s, p k ≤ 1 := fun s ↦ by
    rw [show ∑ k ∈ s, p k = (P.map B).real (⋃ k ∈ s, ({k} : Set ℤ)) by
      simp_rw [p, Measure.real, ← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top (P.map B) {k})]
      rw [measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _)]]
    have hle := measureReal_mono (μ := P.map B) (Set.subset_univ (⋃ k ∈ s, ({k} : Set ℤ)))
    rwa [probReal_univ] at hle
  have hneg_le : ∀ k : ℤ, Real.negMulLog (p k) ≤ -p k * Real.log (q k) + q k - p k := fun k ↦ by
    rcases eq_or_lt_of_le (hp0 k) with hk0 | hk_pos
    · rw [← hk0]; simp [Real.negMulLog_zero, (hq0 k).le]
    · have hmul := mul_le_mul_of_nonneg_left
        (Real.negMulLog_le_one_sub_self (div_nonneg hk_pos.le (hq0 k).le)) (hq0 k).le
      have hdiv : q k * Real.negMulLog (p k / q k) =
          Real.negMulLog (p k) + p k * Real.log (q k) := by
        simp only [Real.negMulLog_def]; rw [Real.log_div hk_pos.ne' (hq0 k).ne']
        field_simp [(hq0 k).ne']; ring
      have hrhs : q k * (1 - p k / q k) = q k - p k := by field_simp [(hq0 k).ne']
      linarith
  have hlog_q : ∀ k : ℤ, -Real.log (q k) ≤ Real.log (1 / Δ) + ((k : ℝ) * Δ) ^ 2 := fun k ↦ by
    have hlog_sq := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((k : ℝ) * Δ) ^ 2)
    have hq_eq : Real.log (q k) = -Real.log (1 / Δ) - Real.log (1 + ((k : ℝ) * Δ) ^ 2) := by
      have hq' : q k = (1 / Δ)⁻¹ * (1 + ((k : ℝ) * Δ) ^ 2)⁻¹ := by
        dsimp only [q]; field_simp [hΔ0.ne']
      rw [hq', Real.log_mul (inv_ne_zero (one_div_ne_zero hΔ0.ne')) (inv_ne_zero (by positivity)),
        Real.log_inv, Real.log_inv]; ring
    linarith
  have hk_bound : ∀ k : ℤ, ∀ ω : Ω, B ω = k → ((k : ℝ) * Δ) ^ 2 ≤ 2 * X ω ^ 2 + 2 * Δ ^ 2 :=
    fun k ω hBω ↦ by
      have herr := quantError_mem_Ioc hΔ0 (X ω) d
      rw [quantError_eq_sub_latticeRound, latticeRound_eq_mul_bucket,
        show latticeBucket Δ (X ω - d) = k from hBω, mul_comm Δ] at herr
      have habs_k : |(k : ℝ) * Δ| ≤ |X ω| + Δ := by
        calc |(k : ℝ) * Δ| = |X ω - d - (X ω - d - (k : ℝ) * Δ)| := by ring_nf
          _ ≤ |X ω - d| + |X ω - d - (k : ℝ) * Δ| := abs_sub _ _
          _ ≤ (|X ω| + |d|) + Δ / 2 :=
              add_le_add (abs_sub _ _) (abs_le.2 ⟨by linarith [herr.1], by linarith [herr.2]⟩)
          _ ≤ |X ω| + Δ := by linarith [(abs_le.2 ⟨by linarith [hd.1], hd.2⟩ : |d| ≤ Δ / 2)]
      have hsq1 : ((k : ℝ) * Δ) ^ 2 ≤ (|X ω| + Δ) ^ 2 := by
        rw [← sq_abs ((k : ℝ) * Δ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_k 2
      nlinarith [sq_nonneg (|X ω| - Δ), sq_abs (X ω)]
  have hX2_int : Integrable (fun ω ↦ 2 * X ω ^ 2 + 2 * Δ ^ 2) P :=
    (hX2.integrable_sq.const_mul 2).add (integrable_const _)
  have hmoment : ∀ s : Finset ℤ, ∑ k ∈ s, p k * ((k : ℝ) * Δ) ^ 2 ≤ 2 * V + 2 * Δ ^ 2 := fun s ↦ by
    have hdisj : (s : Set ℤ).Pairwise (Function.onFun Disjoint fun k ↦ B₀ ⁻¹' {k}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hcell : ∀ k : ℤ, p k * ((k : ℝ) * Δ) ^ 2 ≤
        ∫ ω in B₀ ⁻¹' {k}, (2 * X ω ^ 2 + 2 * Δ ^ 2) ∂P := fun k ↦ by
      rw [show p k * ((k : ℝ) * Δ) ^ 2 = ∫ _ω in B₀ ⁻¹' {k}, ((k : ℝ) * Δ) ^ 2 ∂P by
        dsimp only [p]
        rw [setIntegral_const, smul_eq_mul, Measure.map_congr hB_meas.ae_eq_mk, Measure.real,
          Measure.map_apply hB₀_meas (measurableSet_singleton k), Measure.real]]
      refine integral_mono_ae (integrableOn_const (by simp)) hX2_int.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hB_meas.ae_eq_mk,
        ae_restrict_mem (hB₀_meas (measurableSet_singleton k))] with ω hω1 hω2
      exact hk_bound k ω (hω1.trans hω2)
    calc ∑ k ∈ s, p k * ((k : ℝ) * Δ) ^ 2
        ≤ ∑ k ∈ s, ∫ ω in B₀ ⁻¹' {k}, (2 * X ω ^ 2 + 2 * Δ ^ 2) ∂P :=
          Finset.sum_le_sum fun k _ ↦ hcell k
      _ = ∫ ω in ⋃ k ∈ s, B₀ ⁻¹' {k}, (2 * X ω ^ 2 + 2 * Δ ^ 2) ∂P :=
          (integral_biUnion_finset s (fun k _ ↦ hB₀_meas (measurableSet_singleton k))
            hdisj (fun _ _ ↦ hX2_int.integrableOn)).symm
      _ ≤ ∫ ω, (2 * X ω ^ 2 + 2 * Δ ^ 2) ∂P := by
          rw [← setIntegral_univ (μ := P) (f := fun ω ↦ 2 * X ω ^ 2 + 2 * Δ ^ 2)]
          exact setIntegral_mono_set hX2_int.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
            (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
      _ = 2 * (∫ ω, X ω ^ 2 ∂P) + 2 * Δ ^ 2 := by
          rw [integral_add (hX2.integrable_sq.const_mul 2) (integrable_const _),
            integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ 2 * V + 2 * Δ ^ 2 := by linarith
  have hlogΔ_nonneg : 0 ≤ Real.log (1 / Δ) := Real.log_nonneg ((one_le_div hΔ0).mpr hΔ1)
  rw [InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropy_def,
    tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.negMulLog_nonneg (hp0 k) (hp1 k)]
  refine ENNReal.ofReal_le_ofReal ?_
  let N : ℕ := s.sup Int.natAbs
  have hq_sum := (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
    have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]; omega) fun k _ _ ↦ (hq0 k).le).trans (sum_lorentz_weights_le N hΔ0)
  have hstep1 : ∑ k ∈ s, Real.negMulLog (p k) ≤
      ∑ k ∈ s, (p k * (Real.log (1 / Δ) + ((k : ℝ) * Δ) ^ 2) + q k) :=
    Finset.sum_le_sum fun k _ ↦ by
      have := hneg_le k; have := mul_le_mul_of_nonneg_left (hlog_q k) (hp0 k); linarith [hp0 k]
  have hstep2 : ∑ k ∈ s, (p k * (Real.log (1 / Δ) + ((k : ℝ) * Δ) ^ 2) + q k) =
      Real.log (1 / Δ) * (∑ k ∈ s, p k) + ∑ k ∈ s, p k * ((k : ℝ) * Δ) ^ 2 + ∑ k ∈ s, q k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ (Real.log (1 / Δ))]
  have h1 : Real.log (1 / Δ) * (∑ k ∈ s, p k) ≤ Real.log (1 / Δ) := by nlinarith [hp_sum_le s]
  nlinarith [hstep1, hstep2, h1, hmoment s, hq_sum]

/-- Uniform step-size choice `Δ = C · 2 ^ (-M)` guaranteeing `H(latticeBucket Δ (X - d)) ≤ M`
whenever `E[X²] ≤ V`, `M ≥ C₀`, and `d ∈ [-Δ / 2, Δ / 2]`. -/
theorem exists_step_shannonEntropy_le {V : ℝ} (hV : 0 ≤ V) :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ {M : ℝ}, C₀ ≤ M →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {X : Ω → ℝ}, MemLp X 2 P → ∫ ω, X ω ^ 2 ∂P ≤ V →
          ∀ {d : ℝ}, d ∈ Set.Icc (-(C * (2 : ℝ) ^ (-M)) / 2) ((C * (2 : ℝ) ^ (-M)) / 2) →
            InformationTheory.shannonEntropyRV
              (fun ω ↦ latticeBucket (C * (2 : ℝ) ^ (-M)) (X ω - d)) P ≤
              ENNReal.ofReal (M * Real.log 2) := by
  let K : ℝ := 2 * V + 3 + Real.pi
  have hK_pos : 0 < K := by positivity [Real.pi_pos]
  let C : ℝ := Real.exp K; let C₀ : ℝ := K / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, C₀, Real.exp_pos K, div_pos hK_pos hlog2, ?_⟩
  intro M hM Ω _ P _ X hX2 hEX2 d hd
  set Δ : ℝ := C * (2 : ℝ) ^ (-M)
  have hΔ0 : 0 < Δ := mul_pos (Real.exp_pos K) (Real.rpow_pos_of_pos (by norm_num) (-M))
  have hC_le : C ≤ (2 : ℝ) ^ M := by
    rw [show (2 : ℝ) ^ M = Real.exp (M * Real.log 2) by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp hM)
  have hΔ1 : Δ ≤ 1 := by
    rw [show Δ = C / (2 : ℝ) ^ M by
      rw [show Δ = C * (2 : ℝ) ^ (-M) from rfl, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv]]
    exact (div_le_one (Real.rpow_pos_of_pos (by norm_num) M)).mpr hC_le
  have hlog_eq : Real.log (1 / Δ) + K = M * Real.log 2 := by
    have hΔ_exp : Δ = Real.exp K * Real.exp (-(M * Real.log 2)) := by
      rw [show Δ = C * (2 : ℝ) ^ (-M) from rfl, Real.rpow_def_of_pos (by norm_num)]; congr 2; ring
    rw [one_div, Real.log_inv, hΔ_exp, Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]; ring
  rw [← hlog_eq]
  exact shannonEntropy_latticeBucket_le_of_secondMoment hΔ0 hΔ1 hX2 hEX2 hd

end Papers.arxiv_2309_16105
