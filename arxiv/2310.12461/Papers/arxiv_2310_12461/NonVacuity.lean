module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngkyu Lee, Jongho Park, Chang-Ock Lee,
   "Balanced Group Convolution: An Improved Group Convolution Based on Approximability
   Estimates", arXiv:2310.12461 (v1), https://arxiv.org/abs/2310.12461v1, DOI:
   https://doi.org/10.1007/s10044-025-01542-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12461.Defs
public import Papers.arxiv_2310_12461.YoungInequality
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Concrete Rademacher Joint Non-Vacuity Model

Constructs a concrete, non-degenerate finite Rademacher product probability space on which all
standing distributional assumptions (`DataAssumptions` and `InputAssumptions`) and strict
positivity conditions (`0 < 𝔼[‖W‖_{par}²]` and `0 < 𝔼[‖x‖²]`) of the expectation Young bounds in
Lee, Park, and Lee (`arXiv:2310.12461v1`) hold simultaneously.

## Main declarations

- `RademacherSample`: finite binary sample space `(Fin m × Fin n) ⊕ Fin n → Bool`.
- `rademacherMeasure`: uniform probability measure on `RademacherSample m n`.
- `rademacherWeights`: i.i.d. symmetric `±1` Rademacher convolution weights in coordinate `0`.
- `rademacherInput`: i.i.d. symmetric `±1` Rademacher input channels in coordinate `0`.
- `rademacher_dataAssumptions`: verification of `DataAssumptions`.
- `rademacher_inputAssumptions`: verification of `InputAssumptions`.
- `rademacher_paramNormSq_integral` and `rademacher_input_norm_sq_integral`: exact second-moment
  evaluations `𝔼[‖W‖_{par}²] = m * n` and `𝔼[‖x‖²] = n`.
- `circulant1D_joint_nonvacuous`: concrete intended-domain joint non-vacuity witness for
  `D = 4`, `K = 3`, `N = 2`, `m_N = 2`, `n_N = 2` (`m = 4`, `n = 4`) with
  `ConvKernelSpec.circulant1D 4 3`.

## Source correspondence

- `elsarticle-template-harv.tex`.
-/

namespace Papers.arxiv_2310_12461

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

@[expose] public section

/-- Finite binary sample space `(Fin m × Fin n) ⊕ Fin n → Bool` indexing independent symmetric
Rademacher signs for the `m × n` filter blocks `W_{ij}` and `n` input channels `x_j`. -/
abbrev RademacherSample (m n : ℕ) : Type :=
  (Fin m × Fin n) ⊕ Fin n → Bool

end

public section

private noncomputable def rademacherPMF (m n : ℕ) : PMF (RademacherSample m n) :=
  PMF.ofFintype
    (fun _ : RademacherSample m n ↦ (Fintype.card (RademacherSample m n) : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

/-- Uniform probability measure on the finite binary Rademacher sample space
`RademacherSample m n`. -/
noncomputable def rademacherMeasure (m n : ℕ) : Measure (RademacherSample m n) :=
  (rademacherPMF m n).toMeasure

instance instIsProbabilityMeasureRademacherMeasure (m n : ℕ) :
    IsProbabilityMeasure (rademacherMeasure m n) :=
  PMF.toMeasure.isProbabilityMeasure _

private noncomputable def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Rademacher standard convolution weights `W(ω)` placing `+1` or `-1` in coordinate `0` of
`EuclideanSpace ℝ (Fin K)` according to `ω (Sum.inl (i, j))`, and `0` elsewhere. -/
noncomputable def rademacherWeights (m n K : ℕ) [NeZero K] (ω : RademacherSample m n) :
    StdConvWeights m n K :=
  fun i j ↦ EuclideanSpace.single 0 (rademacherSign (ω (Sum.inl (i, j))))

/-- Rademacher multi-channel input `x(ω)` placing `+1` or `-1` in coordinate `0` of
`ChannelVec D` according to `ω (Sum.inr j)`, and `0` elsewhere. -/
noncomputable def rademacherInput (m n D : ℕ) [NeZero D] (ω : RademacherSample m n) :
    MultiChannelVec n D :=
  WithLp.toLp 2 fun j : Fin n ↦ EuclideanSpace.single 0 (rademacherSign (ω (Sum.inr j)))

private noncomputable def boolUniformPMF : PMF Bool :=
  PMF.ofFintype
    (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

private noncomputable def boolUniformMeasure : Measure Bool :=
  boolUniformPMF.toMeasure

private instance instIsProbabilityMeasureBoolUniform :
    IsProbabilityMeasure boolUniformMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma boolUniformMeasure_singleton (b : Bool) :
    boolUniformMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  have hfin : ({b} : Set Bool) = ↑({b} : Finset Bool) := by simp
  rw [boolUniformMeasure, hfin, PMF.toMeasure_apply_finset]
  simp [boolUniformPMF]

private lemma card_rademacherSample (m n : ℕ) :
    Fintype.card (RademacherSample m n) = 2 ^ Fintype.card ((Fin m × Fin n) ⊕ Fin n) := by
  rw [Fintype.card_fun, Fintype.card_bool]

private lemma rademacherMeasure_eq_pi (m n : ℕ) :
    rademacherMeasure m n =
      Measure.pi (fun _ : (Fin m × Fin n) ⊕ Fin n ↦ boolUniformMeasure) := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  have hpi_single : ({ω} : Set (RademacherSample m n)) =
      Set.univ.pi (fun idx ↦ {ω idx}) := by
    ext ω'
    simp [funext_iff]
  conv_rhs => rw [hpi_single, Measure.pi_pi]
  simp only [boolUniformMeasure_singleton, Finset.prod_const, Finset.card_univ]
  have hlhs : rademacherMeasure m n {ω} = (Fintype.card (RademacherSample m n) : ℝ≥0∞)⁻¹ := by
    have hfin : ({ω} : Set (RademacherSample m n)) = ↑({ω} : Finset (RademacherSample m n)) := by
      simp
    rw [rademacherMeasure, hfin, PMF.toMeasure_apply_finset]
    simp [rademacherPMF]
  rw [hlhs, card_rademacherSample, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

private lemma rademacher_coord_iIndepFun (m n : ℕ) :
    iIndepFun (fun (idx : (Fin m × Fin n) ⊕ Fin n) (ω : RademacherSample m n) ↦ ω idx)
      (rademacherMeasure m n) := by
  rw [rademacherMeasure_eq_pi]
  exact iIndepFun_pi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)

private lemma rademacher_coord_map (m n : ℕ) (idx : (Fin m × Fin n) ⊕ Fin n) :
    (rademacherMeasure m n).map (fun ω : RademacherSample m n ↦ ω idx) =
      boolUniformMeasure := by
  rw [rademacherMeasure_eq_pi]
  exact (measurePreserving_eval (fun _ : (Fin m × Fin n) ⊕ Fin n ↦ boolUniformMeasure)
    idx).map_eq

private lemma rademacher_identDistrib_comp {m n : ℕ} {α : Type*} [MeasurableSpace α]
    (g : Bool → α) (idx₁ idx₂ : (Fin m × Fin n) ⊕ Fin n) :
    IdentDistrib (fun ω : RademacherSample m n ↦ g (ω idx₁))
      (fun ω : RademacherSample m n ↦ g (ω idx₂))
      (rademacherMeasure m n) (rademacherMeasure m n) := by
  have hbase : IdentDistrib (fun ω : RademacherSample m n ↦ ω idx₁)
      (fun ω : RademacherSample m n ↦ ω idx₂)
      (rademacherMeasure m n) (rademacherMeasure m n) :=
    { aemeasurable_fst := (measurable_pi_apply idx₁).aemeasurable
      aemeasurable_snd := (measurable_pi_apply idx₂).aemeasurable
      map_eq := by rw [rademacher_coord_map, rademacher_coord_map] }
  exact hbase.comp (measurable_of_finite g)

private lemma rademacherSign_sq (b : Bool) :
    rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma norm_single_rademacherSign {K : ℕ} [NeZero K] (b : Bool) :
    ‖(EuclideanSpace.single (0 : Fin K) (rademacherSign b) : EuclideanSpace ℝ (Fin K))‖ = 1 := by
  simp only [PiLp.norm_single, Real.norm_eq_abs]
  cases b <;> norm_num [rademacherSign]

private lemma rademacher_coord_integral_single {m n K : ℕ} [NeZero K]
    (idx : (Fin m × Fin n) ⊕ Fin n) :
    ∫ ω : RademacherSample m n,
      (EuclideanSpace.single (0 : Fin K) (rademacherSign (ω idx)))
        ∂(rademacherMeasure m n) = 0 := by
  let f : Bool → EuclideanSpace ℝ (Fin K) :=
    fun b ↦ EuclideanSpace.single 0 (rademacherSign b)
  have hint_f : Integrable f boolUniformMeasure :=
    Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ le_of_eq (norm_single_rademacherSign b))
  have hmap : ∫ ω : RademacherSample m n, f (ω idx) ∂(rademacherMeasure m n) =
      ∫ b : Bool, f b ∂((rademacherMeasure m n).map (fun ω ↦ ω idx)) :=
    (integral_map (measurable_pi_apply idx).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable).symm
  change ∫ ω, f (ω idx) ∂(rademacherMeasure m n) = 0
  rw [hmap, rademacher_coord_map, integral_fintype hint_f, Fintype.sum_bool]
  have htrue : boolUniformMeasure.real {true} = (2 : ℝ)⁻¹ := by
    simp [Measure.real, boolUniformMeasure_singleton]
  have hfalse : boolUniformMeasure.real {false} = (2 : ℝ)⁻¹ := by
    simp [Measure.real, boolUniformMeasure_singleton]
  rw [htrue, hfalse, ← smul_add]
  have hsum : f true + f false = 0 := by
    ext k
    simp [f, rademacherSign, EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> ring
  rw [hsum, smul_zero]

/-- The Rademacher filter weights `rademacherWeights m n K` and input `rademacherInput m n D`
satisfy all standing distributional assumptions `DataAssumptions` under
`rademacherMeasure m n`. -/
theorem rademacher_dataAssumptions (m n K D : ℕ) [NeZero K] [NeZero D] :
    DataAssumptions (rademacherMeasure m n)
      (rademacherWeights m n K) (rademacherInput m n D) where
  measurable_W := measurable_of_finite _
  measurable_x := measurable_of_finite _
  memLp_W i j :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ le_of_eq (norm_single_rademacherSign _))
  memLp_x j :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ le_of_eq (norm_single_rademacherSign _))
  identDistrib_W i₁ j₁ i₂ j₂ :=
    rademacher_identDistrib_comp
      (fun b : Bool ↦ (EuclideanSpace.single (0 : Fin K) (rademacherSign b)))
      (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂))
  indep_x := by
    have hpi : iIndepFun
        (fun (idx : (Fin m × Fin n) ⊕ Fin n) (ω : RademacherSample m n) ↦
          (EuclideanSpace.single (0 : Fin D) (rademacherSign (ω idx)) : ChannelVec D))
        (rademacherMeasure m n) := by
      rw [rademacherMeasure_eq_pi]
      exact iIndepFun_pi
        (X := fun _ (b : Bool) ↦
          (EuclideanSpace.single (0 : Fin D) (rademacherSign b) : ChannelVec D))
        (fun _ ↦ (measurable_of_finite _).aemeasurable)
    exact hpi.precomp Sum.inr_injective
  identDistrib_x j₁ j₂ :=
    rademacher_identDistrib_comp
      (fun b : Bool ↦ (EuclideanSpace.single (0 : Fin D) (rademacherSign b) : ChannelVec D))
      (Sum.inr j₁) (Sum.inr j₂)
  indep_W_x := by
    let S : Finset ((Fin m × Fin n) ⊕ Fin n) := Finset.univ.image Sum.inl
    let T : Finset ((Fin m × Fin n) ⊕ Fin n) := Finset.univ.image Sum.inr
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro idx hS hT
      rcases Finset.mem_image.mp hS with ⟨ij, _, rfl⟩
      rcases Finset.mem_image.mp hT with ⟨j, _, h⟩
      cases h
    have hind_ST : IndepFun (fun (ω : RademacherSample m n) (s : S) ↦ ω s.1)
        (fun (ω : RademacherSample m n) (t : T) ↦ ω t.1) (rademacherMeasure m n) :=
      (rademacher_coord_iIndepFun m n).indepFun_finset S T hST
        (fun idx ↦ measurable_pi_apply idx)
    let φ : (S → Bool) → StdConvWeights m n K :=
      fun u i j ↦ EuclideanSpace.single 0
        (rademacherSign (u ⟨Sum.inl (i, j), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    let ψ : (T → Bool) → MultiChannelVec n D :=
      fun v ↦ WithLp.toLp 2 fun j : Fin n ↦ EuclideanSpace.single 0
        (rademacherSign (v ⟨Sum.inr j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    exact hind_ST.comp (measurable_of_finite φ) (measurable_of_finite ψ)

/-- The Rademacher filter weights `rademacherWeights m n K` satisfy all zero-mean i.i.d. filter
assumptions `InputAssumptions` under `rademacherMeasure m n`. -/
theorem rademacher_inputAssumptions (m n K : ℕ) [NeZero K] :
    InputAssumptions (rademacherMeasure m n) (rademacherWeights m n K) where
  indep_W := by
    have hpi : iIndepFun
        (fun (idx : (Fin m × Fin n) ⊕ Fin n) (ω : RademacherSample m n) ↦
          (EuclideanSpace.single (0 : Fin K) (rademacherSign (ω idx)) :
            EuclideanSpace ℝ (Fin K)))
        (rademacherMeasure m n) := by
      rw [rademacherMeasure_eq_pi]
      exact iIndepFun_pi
        (X := fun _ (b : Bool) ↦
          (EuclideanSpace.single (0 : Fin K) (rademacherSign b) :
            EuclideanSpace ℝ (Fin K)))
        (fun _ ↦ (measurable_of_finite _).aemeasurable)
    exact hpi.precomp Sum.inl_injective
  identDistrib_W i₁ j₁ i₂ j₂ :=
    rademacher_identDistrib_comp
      (fun b : Bool ↦ (EuclideanSpace.single (0 : Fin K) (rademacherSign b)))
      (Sum.inl (i₁, j₁)) (Sum.inl (i₂, j₂))
  zero_mean_W i j :=
    rademacher_coord_integral_single (Sum.inl (i, j))

/-- Exact second-moment identity `𝔼[‖W‖_{par}²] = m * n` for `rademacherWeights m n K`. -/
theorem rademacher_paramNormSq_integral (m n K : ℕ) [NeZero K] :
    ∫ ω, paramNormSq (rademacherWeights m n K ω) ∂(rademacherMeasure m n) = (m * n : ℝ) := by
  have hpoint : ∀ ω : RademacherSample m n,
      paramNormSq (rademacherWeights m n K ω) = (m * n : ℝ) := by
    intro ω
    rw [paramNormSq_def]
    simp [rademacherWeights, rademacherSign_sq]
  simp_rw [hpoint]
  simp

/-- Exact second-moment identity `𝔼[‖x‖²] = n` for `rademacherInput m n D`. -/
theorem rademacher_input_norm_sq_integral (m n D : ℕ) [NeZero D] :
    ∫ ω, ‖rademacherInput m n D ω‖ ^ 2 ∂(rademacherMeasure m n) = (n : ℝ) := by
  have hpoint : ∀ ω : RademacherSample m n,
      ‖rademacherInput m n D ω‖ ^ 2 = (n : ℝ) := by
    intro ω
    rw [PiLp.norm_sq_eq_of_L2]
    simp [rademacherInput, rademacherSign_sq]
  simp_rw [hpoint]
  simp

/-- Concrete intended-domain joint non-vacuity witness for `D = 4`, `K = 3`, `N = 2`, `m_N = 2`,
`n_N = 2` (`m = 4`, `n = 4`) using `ConvKernelSpec.circulant1D 4 3`: `DataAssumptions`,
`InputAssumptions`, `0 < 𝔼[‖W‖_{par}²]`, and `0 < 𝔼[‖x‖²]` hold simultaneously alongside the
improved expectation Young bound. -/
theorem circulant1D_joint_nonvacuous :
    let P := rademacherMeasure (2 * 2) (2 * 2)
    let W := rademacherWeights (2 * 2) (2 * 2) 3
    let x := rademacherInput (2 * 2) (2 * 2) 4
    let spec : ConvKernelSpec 4 3 := ConvKernelSpec.circulant1D 4 3
    DataAssumptions P W x ∧
      InputAssumptions P W ∧
      0 < ∫ ω, paramNormSq (W ω) ∂P ∧
      0 < ∫ ω, ‖x ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖stdConvApply spec (W ω) (x ω)‖ ^ 2 ∂P ≤
        ((3 : ℝ) / ((2 * 2 : ℕ) : ℝ)) *
          (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  dsimp only
  have hdata := rademacher_dataAssumptions (2 * 2) (2 * 2) 3 4
  have hinp := rademacher_inputAssumptions (2 * 2) (2 * 2) 3
  refine ⟨hdata, hinp, ?_, ?_, ?_⟩
  · rw [rademacher_paramNormSq_integral]
    norm_num
  · rw [rademacher_input_norm_sq_integral]
    norm_num
  · exact young_conv_improved_expectation_le (rademacherMeasure (2 * 2) (2 * 2))
      (ConvKernelSpec.circulant1D 4 3) hdata.measurable_W hdata.measurable_x
      hdata.memLp_W hdata.memLp_x hinp hdata.identDistrib_x hdata.indep_W_x

end

end Papers.arxiv_2310_12461
