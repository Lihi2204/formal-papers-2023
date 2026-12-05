module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Pareto
   Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
   Intelligent Surfaces", arXiv:2305.19773 (v2), https://arxiv.org/abs/2305.19773. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Chi.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.Affine
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Rayleigh Fading Channel Expectations for Beyond Diagonal RIS

This module formalizes the i.i.d. Rayleigh fading probability model and the exact closed-form
expectation of the achievable received signal power over a partitioned beyond-diagonal
reconfigurable intelligent surface (BD-RIS) from Section IV of `arXiv:2305.19773v2`.

Modeling the transmitter-to-RIS and RIS-to-receiver fading vectors `h_T` and `h_R` as independent
proper complex Gaussian vectors `CN(0, I)` via `TauCeti.Probability.properComplexGaussianMeasure`:
- The Euclidean norm `blockNorm s z = √(∑ v ∈ s, ‖z v‖ ^ 2)` on any vertex subset `s : Finset V`
  has the scaled chi law `chiMeasure (2 * s.card) √(1 / 2)` (with `2 * s.card` real degrees of
  freedom and coordinate variance `1 / 2`).
- Consequently, `E[blockNorm s] = Γ(s.card + 1 / 2) / Γ(s.card)` for nonempty `s` and
  `E[blockNorm s ^ 2] = s.card`.
- For any pairwise disjoint family of blocks `S : ι → Finset V`, the restricted coordinate
  vectors and their norms `blockNorm (S g)` are mutually independent under
  `properComplexGaussianMeasure 0 1` because distinct blocks have vanishing cross-covariances in
  the realified coordinates.
- Combining independence across blocks and between `(h_R, h_T)` yields the exact expected received
  signal power formula under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.19773».rayleighChannelMeasure`: product measure of two independent
  `properComplexGaussianMeasure 0 1` channels on `(V → ℂ) × (V → ℂ)`.
* `Papers.«arxiv-2305.19773».blockNorm`: Euclidean norm of a complex vector restricted to a finite
  subset of indices `s : Finset V`.
* `Papers.«arxiv-2305.19773».map_blockNorm_properComplexGaussianMeasure`: distributional identity
  identifying the pushforward of `blockNorm s` with `chiMeasure (2 * s.card) (Real.sqrt (1 / 2))`.
* `Papers.«arxiv-2305.19773».integral_blockNorm` and
  `Papers.«arxiv-2305.19773».integral_blockNorm_sq`: first and second moments of `blockNorm s`.
* `Papers.«arxiv-2305.19773».iIndepFun_restrict_properComplexGaussianMeasure`,
  `Papers.«arxiv-2305.19773».iIndepFun_blockNorm`, and
  `Papers.«arxiv-2305.19773».indepFun_blockNorm`: mutual and pairwise independence across disjoint
  blocks.
* `Papers.«arxiv-2305.19773».integral_sum_mul_blockNorm_sq` and
  `Papers.«arxiv-2305.19773».integral_const_mul_sum_mul_blockNorm_sq`: exact expectation of the
  achievable BD-RIS received power under i.i.d. Rayleigh fading.

## Source correspondence

* Section IV, Equations `(7)`–`(8)` (`\eqref{eq:EPR1}`), of `arXiv:2305.19773v2`: expectation
  expansion of the achievable received power for an arbitrary partition of RIS elements into
  connected components (`G` groups of sizes `N_g`).
* Section V, Equations `(23)`–`(24)` (`\eqref{eq:EPR-fully}`, `\eqref{eq:EPR-single}`), of
  `arXiv:2305.19773v2`: specialization to single-connected and tree/fully-connected architectures
  (`integral_sum_norm_mul_sq` and `integral_blockNorm_univ_mul_sq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix ComplexOrder Function

namespace Papers.arxiv_2305_19773

section ChannelMeasure

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Joint probability measure of two independent i.i.d. `CN(0, I)` Rayleigh fading channels
`(h_R, h_T)` on `(V → ℂ) × (V → ℂ)`. -/
def rayleighChannelMeasure : Measure ((V → ℂ) × (V → ℂ)) :=
  (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix V V ℂ)).prod
    (TauCeti.Probability.properComplexGaussianMeasure 0 1)

/-- Definitional unfolding lemma for `rayleighChannelMeasure`. -/
theorem rayleighChannelMeasure_def :
    rayleighChannelMeasure V =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix V V ℂ)).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
  rfl

/-- `rayleighChannelMeasure V` is a probability measure. -/
instance isProbabilityMeasure_rayleighChannelMeasure :
    IsProbabilityMeasure (rayleighChannelMeasure V) := by
  rw [rayleighChannelMeasure_def]
  infer_instance

/-- The first channel coordinate has marginal law `CN(0, I)`. -/
theorem measurePreserving_fst_rayleighChannelMeasure :
    MeasurePreserving Prod.fst (rayleighChannelMeasure V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix V V ℂ)) := by
  rw [rayleighChannelMeasure_def]
  exact measurePreserving_fst

/-- The second channel coordinate has marginal law `CN(0, I)`. -/
theorem measurePreserving_snd_rayleighChannelMeasure :
    MeasurePreserving Prod.snd (rayleighChannelMeasure V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix V V ℂ)) := by
  rw [rayleighChannelMeasure_def]
  exact measurePreserving_snd

/-- The first channel coordinate has law `properComplexGaussianMeasure 0 1`. -/
theorem hasLaw_fst_rayleighChannelMeasure :
    HasLaw Prod.fst (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix V V ℂ))
      (rayleighChannelMeasure V) :=
  (measurePreserving_fst_rayleighChannelMeasure V).hasLaw

/-- The second channel coordinate has law `properComplexGaussianMeasure 0 1`. -/
theorem hasLaw_snd_rayleighChannelMeasure :
    HasLaw Prod.snd (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix V V ℂ))
      (rayleighChannelMeasure V) :=
  (measurePreserving_snd_rayleighChannelMeasure V).hasLaw

/-- The two channel vectors `(h_R, h_T)` are independent under `rayleighChannelMeasure V`. -/
theorem indepFun_fst_snd_rayleighChannelMeasure :
    IndepFun (Prod.fst : (V → ℂ) × (V → ℂ) → V → ℂ) Prod.snd (rayleighChannelMeasure V) := by
  rw [rayleighChannelMeasure_def]
  exact indepFun_prod measurable_id measurable_id

end ChannelMeasure

section BlockNorm

variable {V : Type*}

/-- Euclidean norm of a complex channel vector `z : V → ℂ` restricted to a finite subset of
indices `s : Finset V`. -/
def blockNorm (s : Finset V) (z : V → ℂ) : ℝ :=
  Real.sqrt (∑ v ∈ s, ‖z v‖ ^ 2)

/-- Definitional unfolding lemma for `blockNorm`. -/
theorem blockNorm_def (s : Finset V) (z : V → ℂ) :
    blockNorm s z = Real.sqrt (∑ v ∈ s, ‖z v‖ ^ 2) :=
  rfl

/-- `blockNorm s z` is always nonnegative. -/
theorem blockNorm_nonneg (s : Finset V) (z : V → ℂ) : 0 ≤ blockNorm s z :=
  Real.sqrt_nonneg _

/-- Squaring `blockNorm s z` yields the sum of squared coordinate moduli over `s`. -/
@[simp]
theorem blockNorm_sq (s : Finset V) (z : V → ℂ) :
    blockNorm s z ^ 2 = ∑ v ∈ s, ‖z v‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `blockNorm s` is Borel measurable on `V → ℂ`. -/
@[fun_prop]
theorem measurable_blockNorm (s : Finset V) : Measurable (blockNorm s) := by
  have hdef : blockNorm s = fun z ↦ Real.sqrt (∑ v ∈ s, ‖z v‖ ^ 2) := rfl
  rw [hdef]
  exact Measurable.sqrt (Finset.measurable_sum _ fun v _ ↦ by fun_prop)

/-- `blockNorm` on the empty index set is zero. -/
@[simp]
theorem blockNorm_empty (z : V → ℂ) : blockNorm (∅ : Finset V) z = 0 := by
  simp [blockNorm_def]

/-- `blockNorm` on a singleton `{v}` equals `‖z v‖`. -/
@[simp]
theorem blockNorm_singleton (v : V) (z : V → ℂ) : blockNorm {v} z = ‖z v‖ := by
  rw [blockNorm_def, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]

/-- `blockNorm` on the full finite vertex set `Finset.univ`. -/
theorem blockNorm_univ [Fintype V] (z : V → ℂ) :
    blockNorm Finset.univ z = Real.sqrt (∑ v : V, ‖z v‖ ^ 2) :=
  rfl

/-- `blockNorm Finset.univ z` agrees with the `EuclideanSpace ℂ V` norm of `z`. -/
theorem blockNorm_univ_eq_norm_toLp [Fintype V] (z : V → ℂ) :
    blockNorm Finset.univ z = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ V)‖ := by
  simp [blockNorm_def, EuclideanSpace.norm_eq]

/-- `blockNorm Finset.univ z` agrees with the real Euclidean norm of
`TauCeti.complexToRealEuclidean V z`. -/
theorem blockNorm_univ_eq_norm_complexToRealEuclidean [Fintype V] (z : V → ℂ) :
    blockNorm Finset.univ z = ‖TauCeti.complexToRealEuclidean V z‖ := by
  have hsq : ∑ v : V, ‖z v‖ ^ 2 = ‖TauCeti.complexToRealEuclidean V z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [blockNorm_def, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Restricting `z` to `s` turns `blockNorm s z` into `blockNorm Finset.univ` on `s → ℂ`. -/
theorem blockNorm_comp_val (s : Finset V) (z : V → ℂ) :
    blockNorm s z = blockNorm Finset.univ (z ∘ ((↑) : s → V)) := by
  rw [blockNorm_def, blockNorm_def]
  simp only [Function.comp_apply]
  rw [Finset.sum_coe_sort s (fun v ↦ ‖z v‖ ^ 2)]

end BlockNorm

section ChiLaw

/-- For any finite index type `κ`, the Euclidean norm of a standard proper complex Gaussian vector
`CN(0, I)` follows the chi law with `2 * card κ` degrees of freedom and scale `√(1 / 2)`. -/
theorem map_sqrt_sum_sq_properComplexGaussianMeasure {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : κ → ℂ) 1).map
        (fun z ↦ Real.sqrt (∑ k : κ, ‖z k‖ ^ 2)) =
      TauCeti.Probability.chiMeasure (2 * Fintype.card κ) (Real.sqrt (1 / 2)) := by
  have hnorm : (fun z : κ → ℂ ↦ Real.sqrt (∑ k : κ, ‖z k‖ ^ 2)) =
      norm ∘ TauCeti.complexToRealEuclidean κ := by
    funext z
    exact blockNorm_univ_eq_norm_complexToRealEuclidean z
  have hcov : TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix κ κ ℂ) =
      (Real.sqrt (1 / 2)) ^ 2 • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) := by
    rw [Real.sq_sqrt (by norm_num),
      TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one, one_div]
  have hgauss :
      multivariateGaussian (0 : EuclideanSpace ℝ (κ ⊕ κ))
          (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix κ κ ℂ)) =
        (stdGaussian (EuclideanSpace ℝ (κ ⊕ κ))).map (fun x ↦ Real.sqrt (1 / 2) • x) := by
    rw [hcov]
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (κ ⊕ κ)) Matrix.PosSemidef.one 0 (Real.sqrt (1 / 2))
    simpa only [multivariateGaussian_zero_one, zero_add, smul_zero] using haff.symm
  have hcard : (Module.finrank ℝ (EuclideanSpace ℝ (κ ⊕ κ)) : ℝ) = 2 * Fintype.card κ := by
    rw [finrank_euclideanSpace, Fintype.card_sum]
    push_cast
    ring
  rw [hnorm, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero,
    hgauss, Measure.map_map (by fun_prop) (by fun_prop)]
  have hscale : (norm ∘ fun x : EuclideanSpace ℝ (κ ⊕ κ) ↦ Real.sqrt (1 / 2) • x) =
      fun x ↦ Real.sqrt (1 / 2) * ‖x‖ := by
    funext x
    simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hscale, TauCeti.Probability.stdGaussian_map_const_mul_norm _ (by positivity), hcard]

/-- Pushing `properComplexGaussianMeasure 0 1` forward by `blockNorm s` gives the chi law
`chiMeasure (2 * s.card) (Real.sqrt (1 / 2))`. -/
theorem map_blockNorm_properComplexGaussianMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1).map (blockNorm s) =
      TauCeti.Probability.chiMeasure (2 * s.card) (Real.sqrt (1 / 2)) := by
  have hcomp : blockNorm s =
      (fun w : s → ℂ ↦ Real.sqrt (∑ k : s, ‖w k‖ ^ 2)) ∘ (fun z : V → ℂ ↦ z ∘ ((↑) : s → V)) := by
    funext z
    exact blockNorm_comp_val s z
  have hsub : (1 : Matrix V V ℂ).submatrix ((↑) : s → V) ((↑) : s → V) = (1 : Matrix s s ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Subtype.coe_inj]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 Matrix.PosSemidef.one
      ((↑) : s → V)]
  have hzero : (0 : V → ℂ) ∘ ((↑) : s → V) = 0 := rfl
  rw [hzero, hsub, map_sqrt_sum_sq_properComplexGaussianMeasure, Fintype.card_coe]

/-- `blockNorm s` has law `chiMeasure (2 * s.card) (Real.sqrt (1 / 2))` under
`properComplexGaussianMeasure 0 1`. -/
theorem hasLaw_blockNorm_properComplexGaussianMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) :
    HasLaw (blockNorm s) (TauCeti.Probability.chiMeasure (2 * s.card) (Real.sqrt (1 / 2)))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) :=
  ⟨(measurable_blockNorm s).aemeasurable, map_blockNorm_properComplexGaussianMeasure s⟩

end ChiLaw

section Moments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `blockNorm s` is integrable under `properComplexGaussianMeasure 0 1`. -/
theorem integrable_blockNorm (s : Finset V) :
    Integrable (blockNorm s)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  have h : Integrable (fun x : ℝ ↦ x ^ 1)
      (TauCeti.Probability.chiMeasure (2 * s.card) (Real.sqrt (1 / 2))) :=
    TauCeti.Probability.integrable_pow_chiMeasure _ _ 1
  simp only [pow_one] at h
  rw [← map_blockNorm_properComplexGaussianMeasure s] at h
  exact (integrable_map_measure aestronglyMeasurable_id
    (measurable_blockNorm s).aemeasurable).mp h

/-- `blockNorm s · ^ 2` is integrable under `properComplexGaussianMeasure 0 1`. -/
theorem integrable_blockNorm_sq (s : Finset V) :
    Integrable (fun z ↦ blockNorm s z ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  have h : Integrable (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.chiMeasure (2 * s.card) (Real.sqrt (1 / 2))) :=
    TauCeti.Probability.integrable_pow_chiMeasure _ _ 2
  rw [← map_blockNorm_properComplexGaussianMeasure s] at h
  exact (integrable_map_measure (by fun_prop) (measurable_blockNorm s).aemeasurable).mp h

/-- `blockNorm s` belongs to `L²` under `properComplexGaussianMeasure 0 1`. -/
theorem memLp_blockNorm_two (s : Finset V) :
    MemLp (blockNorm s) 2
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) :=
  (memLp_two_iff_integrable_sq (measurable_blockNorm s).aestronglyMeasurable).2
    (integrable_blockNorm_sq s)

/-- Expected Euclidean norm of a complex Gaussian block `s`:
`E[blockNorm s] = Γ(s.card + 1 / 2) / Γ(s.card)` for nonempty `s`. -/
theorem integral_blockNorm (s : Finset V) (hs : s.Nonempty) :
    ∫ z, blockNorm s z ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) =
      Real.Gamma ((s.card : ℝ) + 1 / 2) / Real.Gamma s.card := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hmap : ∫ z, blockNorm s z
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) =
      ∫ x, x ∂TauCeti.Probability.chiMeasure (2 * s.card) (Real.sqrt (1 / 2)) := by
    rw [← map_blockNorm_properComplexGaussianMeasure s]
    exact (integral_map (measurable_blockNorm s).aemeasurable aestronglyMeasurable_id).symm
  rw [hmap]
  have hpow := TauCeti.Probability.integral_pow_chiMeasure (k := 2 * (s.card : ℝ))
    (s := Real.sqrt (1 / 2)) (by positivity) (by positivity) 1
  simp only [pow_one, Nat.cast_one, ← Real.sqrt_eq_rpow] at hpow
  rw [hpow]
  have hsqrt : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hnum : (2 * (s.card : ℝ) + 1) / 2 = (s.card : ℝ) + 1 / 2 := by ring
  have hden : 2 * (s.card : ℝ) / 2 = (s.card : ℝ) := by ring
  rw [hsqrt, one_mul, hnum, hden]

/-- Expected Euclidean norm of a nonempty complex Gaussian block is strictly positive. -/
theorem integral_blockNorm_pos (s : Finset V) (hs : s.Nonempty) :
    0 < ∫ z, blockNorm s z ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  rw [integral_blockNorm s hs]
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hcard)

/-- Expected squared Euclidean norm of a complex Gaussian block `s`:
`E[blockNorm s ^ 2] = s.card`. -/
theorem integral_blockNorm_sq (s : Finset V) :
    ∫ z, blockNorm s z ^ 2 ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) =
      (s.card : ℝ) := by
  have hmap : ∫ z, blockNorm s z ^ 2
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) =
      ∫ x, x ^ 2 ∂TauCeti.Probability.chiMeasure (2 * s.card) (Real.sqrt (1 / 2)) := by
    rw [← map_blockNorm_properComplexGaussianMeasure s]
    exact (integral_map (measurable_blockNorm s).aemeasurable
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).symm
  rw [hmap, TauCeti.Probability.integral_sq_chiMeasure (by positivity) (by positivity),
    Real.sq_sqrt (by norm_num)]
  ring

end Moments

section Independence

private def blockRealCoord {V ι : Type*} (S : ι → Finset V) (g : ι) (k : S g ⊕ S g)
    (z : V → ℂ) : ℝ :=
  Sum.elim (fun v : S g ↦ (z v.1).re) (fun v : S g ↦ (z v.1).im) k

private lemma blockRealCoord_eq {V ι : Type*} [Fintype V] (S : ι → Finset V) (g : ι)
    (k : S g ⊕ S g) (z : V → ℂ) :
    blockRealCoord S g k z =
      TauCeti.complexToRealEuclidean V z (Sum.map Subtype.val Subtype.val k) := by
  cases k with
  | inl v => simp [blockRealCoord]
  | inr v => simp [blockRealCoord]

private lemma hasGaussianLaw_blockRealCoord {V ι : Type*} [Fintype V] [DecidableEq V] [Finite ι]
    (S : ι → Finset V) :
    HasGaussianLaw (fun z (g : ι) (k : S g ⊕ S g) ↦ blockRealCoord S g k z)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  let _ := Fintype.ofFinite ι
  let L : (V → ℂ) →L[ℝ] ((g : ι) → S g ⊕ S g → ℝ) :=
    { toFun := fun z g k ↦ blockRealCoord S g k z
      map_add' := fun z w ↦ by
        ext g k
        cases k <;> simp [blockRealCoord]
      map_smul' := fun r z ↦ by
        ext g k
        cases k <;> simp [blockRealCoord]
      cont := by
        apply continuous_pi
        intro g
        apply continuous_pi
        intro k
        cases k <;> simp only [blockRealCoord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop }
  have hid : HasGaussianLaw (id : (V → ℂ) → V → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) :=
    IsGaussian.hasGaussianLaw_id
  exact hid.map_of_measurable L L.continuous.measurable

/-- Real and imaginary coordinate blocks of pairwise disjoint index sets `S g` are mutually
independent under `properComplexGaussianMeasure 0 1`. -/
private theorem iIndepFun_blockRealCoord {V ι : Type*} [Fintype V] [DecidableEq V] [Finite ι]
    {S : ι → Finset V} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun (g : ι) (z : V → ℂ) (k : S g ⊕ S g) ↦ blockRealCoord S g k z)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  refine HasGaussianLaw.iIndepFun_of_covariance_eval (hasGaussianLaw_blockRealCoord S) ?_
  intro g₁ g₂ hne k l
  let e : (g : ι) → S g ⊕ S g → V ⊕ V := fun _ ↦ Sum.map Subtype.val Subtype.val
  have hfun₁ : blockRealCoord S g₁ k =
      (fun x : EuclideanSpace ℝ (V ⊕ V) ↦ x (e g₁ k)) ∘ TauCeti.complexToRealEuclidean V := by
    funext z
    exact blockRealCoord_eq S g₁ k z
  have hfun₂ : blockRealCoord S g₂ l =
      (fun x : EuclideanSpace ℝ (V ⊕ V) ↦ x (e g₂ l)) ∘ TauCeti.complexToRealEuclidean V := by
    funext z
    exact blockRealCoord_eq S g₂ l z
  have hmap :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1).map
          (TauCeti.complexToRealEuclidean V) =
        multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix V V ℂ)) := by
    rw [TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have hpsd : (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix V V ℂ)).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2 Matrix.PosSemidef.one
  rw [hfun₁, hfun₂, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop), hmap,
    covariance_eval_multivariateGaussian hpsd]
  have hdisj : Disjoint (S g₁) (S g₂) := hS hne
  have hval_ne : ∀ (v₁ : S g₁) (v₂ : S g₂), v₁.1 ≠ v₂.1 := by
    intro v₁ v₂ hv
    exact Finset.disjoint_left.mp hdisj v₁.2 (hv ▸ v₂.2)
  have he_ne : e g₁ k ≠ e g₂ l := by
    cases k with
    | inl v₁ =>
      cases l with
      | inl v₂ => simp [e, hval_ne v₁ v₂]
      | inr v₂ => simp [e]
    | inr v₁ =>
      cases l with
      | inl v₂ => simp [e]
      | inr v₂ => simp [e, hval_ne v₁ v₂]
  rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one]
  simp [Matrix.smul_apply, he_ne]

/-- Coordinate restrictions `(fun z ↦ z ∘ ((↑) : S g → V))` to pairwise disjoint blocks `S g` are
mutually independent under `properComplexGaussianMeasure 0 1`. -/
theorem iIndepFun_restrict_properComplexGaussianMeasure {V ι : Type*} [Fintype V] [DecidableEq V]
    [Finite ι] {S : ι → Finset V} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun (g : ι) (z : V → ℂ) ↦ z ∘ ((↑) : S g → V))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  have hind := (iIndepFun_blockRealCoord hS).comp
    (fun g ↦ ⇑(TauCeti.complexToRealPi (S g)).symm)
    (fun g ↦ (TauCeti.complexToRealPi (S g)).symm.continuous.measurable)
  refine (iIndepFun_congr ?_).mp hind
  intro g
  refine .of_forall fun z ↦ ?_
  ext v
  simp [blockRealCoord, Complex.re_add_im]

/-- Euclidean norms `blockNorm (S g)` of pairwise disjoint blocks `S g` are mutually independent
under `properComplexGaussianMeasure 0 1`. -/
theorem iIndepFun_blockNorm {V ι : Type*} [Fintype V] [DecidableEq V] [Finite ι]
    {S : ι → Finset V} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun (g : ι) (z : V → ℂ) ↦ blockNorm (S g) z)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  have hind := (iIndepFun_restrict_properComplexGaussianMeasure hS).comp
    (fun g (w : S g → ℂ) ↦ Real.sqrt (∑ v : S g, ‖w v‖ ^ 2))
    (fun g ↦ by fun_prop)
  refine (iIndepFun_congr ?_).mp hind
  intro g
  refine .of_forall fun z ↦ ?_
  exact (blockNorm_comp_val (S g) z).symm

/-- For distinct blocks `g₁ ≠ g₂` in a pairwise disjoint family `S`, `blockNorm (S g₁)` and
`blockNorm (S g₂)` are independent under `properComplexGaussianMeasure 0 1`. -/
theorem indepFun_blockNorm {V ι : Type*} [Fintype V] [DecidableEq V]
    {S : ι → Finset V} (hS : Pairwise (Disjoint on S)) {g₁ g₂ : ι} (hne : g₁ ≠ g₂) :
    IndepFun (blockNorm (S g₁)) (blockNorm (S g₂))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
  let S' : Bool → Finset V := fun b ↦ if b then S g₁ else S g₂
  have hS' : Pairwise (Disjoint on S') := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact (hS hne).symm
    · exact hS hne
    · exact (hab rfl).elim
  simpa [S'] using (iIndepFun_blockNorm hS').indepFun (by decide : true ≠ false)

end Independence

section Expectation

/-- Product of two block norms is integrable under `properComplexGaussianMeasure 0 1`. -/
theorem integrable_blockNorm_mul_blockNorm {V : Type*} [Fintype V] [DecidableEq V]
    (s t : Finset V) :
    Integrable (fun z ↦ blockNorm s z * blockNorm t z)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) :=
  (memLp_blockNorm_two s).integrable_mul (memLp_blockNorm_two t)

/-- Expectation of the product of two disjoint block norms factors as the product of Gamma ratios
when both blocks are nonempty. -/
theorem integral_blockNorm_mul_blockNorm {V : Type*} [Fintype V] [DecidableEq V]
    {s t : Finset V} (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t) :
    ∫ z, blockNorm s z * blockNorm t z
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) =
      (Real.Gamma ((s.card : ℝ) + 1 / 2) / Real.Gamma s.card) *
        (Real.Gamma ((t.card : ℝ) + 1 / 2) / Real.Gamma t.card) := by
  let S : Bool → Finset V := fun b ↦ if b then s else t
  have hS : Pairwise (Disjoint on S) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact hst.symm
    · exact hst
    · exact (hab rfl).elim
  have hind : IndepFun (blockNorm s) (blockNorm t)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) := by
    simpa [S] using indepFun_blockNorm hS (by decide : true ≠ false)
  rw [hind.integral_fun_mul_eq_mul_integral
    (measurable_blockNorm s).aestronglyMeasurable
    (measurable_blockNorm t).aestronglyMeasurable,
    integral_blockNorm s hs, integral_blockNorm t ht]

/-- The squared sum of paired block norms `(∑ g, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2`
is integrable under `rayleighChannelMeasure V`. -/
theorem integrable_sum_mul_blockNorm_sq {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (S : ι → Finset V) :
    Integrable
      (fun h : (V → ℂ) × (V → ℂ) ↦ (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2)
      (rayleighChannelMeasure V) := by
  have hrewrite :
      (fun h : (V → ℂ) × (V → ℂ) ↦ (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2) =
        fun h ↦ ∑ g₁ : ι, ∑ g₂ : ι,
          (blockNorm (S g₁) h.1 * blockNorm (S g₂) h.1) *
            (blockNorm (S g₁) h.2 * blockNorm (S g₂) h.2) := by
    funext h
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
    ring
  rw [hrewrite, rayleighChannelMeasure_def]
  refine integrable_finsetSum _ fun g₁ _ ↦ integrable_finsetSum _ fun g₂ _ ↦ ?_
  exact (integrable_blockNorm_mul_blockNorm (S g₁) (S g₂)).mul_prod
    (integrable_blockNorm_mul_blockNorm (S g₁) (S g₂))

/-- Intermediate Rayleigh expectation formula separating diagonal and cross terms in terms of the
marginal expectations of `blockNorm (S g)` under `properComplexGaussianMeasure 0 1`. -/
theorem integral_sum_mul_blockNorm_sq_eq_sum_integral {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (hS : Pairwise (Disjoint on S)) :
    ∫ h : (V → ℂ) × (V → ℂ), (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2
      ∂(rayleighChannelMeasure V) =
      ∑ g : ι,
        (∫ z, blockNorm (S g) z ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) ^ 2 +
        ∑ g₁ : ι, ∑ g₂ ∈ Finset.univ.erase g₁,
          (∫ z, blockNorm (S g₁) z
            ∂TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) ^ 2 *
          (∫ z, blockNorm (S g₂) z
            ∂TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) 1) ^ 2 := by
  let μ₀ := TauCeti.Probability.properComplexGaussianMeasure (0 : V → ℂ) (1 : Matrix V V ℂ)
  have hterm : ∀ g₁ g₂ : ι,
      Integrable (fun h : (V → ℂ) × (V → ℂ) ↦
        (blockNorm (S g₁) h.1 * blockNorm (S g₂) h.1) *
          (blockNorm (S g₁) h.2 * blockNorm (S g₂) h.2)) (rayleighChannelMeasure V) := by
    intro g₁ g₂
    rw [rayleighChannelMeasure_def]
    exact (integrable_blockNorm_mul_blockNorm (S g₁) (S g₂)).mul_prod
      (integrable_blockNorm_mul_blockNorm (S g₁) (S g₂))
  have hrewrite :
      (fun h : (V → ℂ) × (V → ℂ) ↦ (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2) =
        fun h ↦ ∑ g₁ : ι, ∑ g₂ : ι,
          (blockNorm (S g₁) h.1 * blockNorm (S g₂) h.1) *
            (blockNorm (S g₁) h.2 * blockNorm (S g₂) h.2) := by
    funext h
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
    ring
  rw [hrewrite, integral_finsetSum _ fun g₁ _ ↦ integrable_finsetSum _ fun g₂ _ ↦ hterm g₁ g₂]
  have hinner : ∀ g₁ : ι,
      ∫ h : (V → ℂ) × (V → ℂ), ∑ g₂ : ι,
        (blockNorm (S g₁) h.1 * blockNorm (S g₂) h.1) *
          (blockNorm (S g₁) h.2 * blockNorm (S g₂) h.2) ∂(rayleighChannelMeasure V) =
        (∫ z, blockNorm (S g₁) z ^ 2 ∂μ₀) ^ 2 +
          ∑ g₂ ∈ Finset.univ.erase g₁,
            (∫ z, blockNorm (S g₁) z ∂μ₀) ^ 2 * (∫ z, blockNorm (S g₂) z ∂μ₀) ^ 2 := by
    intro g₁
    rw [integral_finsetSum _ fun g₂ _ ↦ hterm g₁ g₂]
    have hprod : ∀ g₂ : ι,
        ∫ h : (V → ℂ) × (V → ℂ),
          (blockNorm (S g₁) h.1 * blockNorm (S g₂) h.1) *
            (blockNorm (S g₁) h.2 * blockNorm (S g₂) h.2) ∂(rayleighChannelMeasure V) =
          (∫ z, blockNorm (S g₁) z * blockNorm (S g₂) z ∂μ₀) ^ 2 := by
      intro g₂
      have hmul := integral_prod_mul (μ := μ₀) (ν := μ₀)
        (fun z ↦ blockNorm (S g₁) z * blockNorm (S g₂) z)
        (fun z ↦ blockNorm (S g₁) z * blockNorm (S g₂) z)
      simpa [μ₀, rayleighChannelMeasure_def, sq] using hmul
    simp_rw [hprod]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₁)]
    congr 1
    · simp only [← sq]
    · refine Finset.sum_congr rfl fun g₂ hg₂ ↦ ?_
      have hne : g₁ ≠ g₂ := (Finset.ne_of_mem_erase hg₂).symm
      have hind := indepFun_blockNorm hS hne
      rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_blockNorm (S g₁)).aestronglyMeasurable
        (measurable_blockNorm (S g₂)).aestronglyMeasurable, mul_pow]
  simpa [μ₀, Finset.sum_add_distrib] using
    Finset.sum_congr rfl fun g₁ _ ↦ hinner g₁

/-- Exact Rayleigh fading expectation formula for the received signal power over a pairwise
disjoint family of nonempty vertex blocks `S : ι → Finset V` (with unit transmit power). -/
theorem integral_sum_mul_blockNorm_sq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {S : ι → Finset V}
    (hSne : ∀ g, (S g).Nonempty) (hS : Pairwise (Disjoint on S)) :
    ∫ h : (V → ℂ) × (V → ℂ), (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2
      ∂(rayleighChannelMeasure V) =
      ∑ g : ι, ((S g).card : ℝ) ^ 2 +
        ∑ g₁ : ι, ∑ g₂ ∈ Finset.univ.erase g₁,
          (Real.Gamma (((S g₁).card : ℝ) + 1 / 2) / Real.Gamma (S g₁).card) ^ 2 *
          (Real.Gamma (((S g₂).card : ℝ) + 1 / 2) / Real.Gamma (S g₂).card) ^ 2 := by
  rw [integral_sum_mul_blockNorm_sq_eq_sum_integral hS]
  congr 1
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [integral_blockNorm_sq (S g)]
  · refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    rw [integral_blockNorm (S g₁) (hSne g₁), integral_blockNorm (S g₂) (hSne g₂)]

/-- Scaled squared sum of paired block norms is integrable under `rayleighChannelMeasure V`. -/
theorem integrable_const_mul_sum_mul_blockNorm_sq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (PT : ℝ) (S : ι → Finset V) :
    Integrable
      (fun h : (V → ℂ) × (V → ℂ) ↦
        PT * (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2)
      (rayleighChannelMeasure V) :=
  (integrable_sum_mul_blockNorm_sq S).const_mul PT

/-- Exact Rayleigh fading expectation formula scaled by transmit power `PT`. -/
theorem integral_const_mul_sum_mul_blockNorm_sq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (PT : ℝ) {S : ι → Finset V}
    (hSne : ∀ g, (S g).Nonempty) (hS : Pairwise (Disjoint on S)) :
    ∫ h : (V → ℂ) × (V → ℂ),
      PT * (∑ g : ι, blockNorm (S g) h.1 * blockNorm (S g) h.2) ^ 2
      ∂(rayleighChannelMeasure V) =
      PT * (∑ g : ι, ((S g).card : ℝ) ^ 2 +
        ∑ g₁ : ι, ∑ g₂ ∈ Finset.univ.erase g₁,
          (Real.Gamma (((S g₁).card : ℝ) + 1 / 2) / Real.Gamma (S g₁).card) ^ 2 *
          (Real.Gamma (((S g₂).card : ℝ) + 1 / 2) / Real.Gamma (S g₂).card) ^ 2) := by
  rw [integral_const_mul, integral_sum_mul_blockNorm_sq hSne hS]

/-- Single-group (`G = 1`, tree-connected or fully-connected RIS) special case:
`E[‖h_R‖ ^ 2 * ‖h_T‖ ^ 2] = (card V) ^ 2`. -/
theorem integral_blockNorm_univ_mul_sq {V : Type*} [Fintype V] [DecidableEq V] :
    ∫ h : (V → ℂ) × (V → ℂ), (blockNorm Finset.univ h.1 * blockNorm Finset.univ h.2) ^ 2
      ∂(rayleighChannelMeasure V) = (Fintype.card V : ℝ) ^ 2 := by
  by_cases hV : Nonempty V
  · let S : Unit → Finset V := fun _ ↦ Finset.univ
    have hSne : ∀ g, (S g).Nonempty := fun _ ↦ Finset.univ_nonempty
    have hS : Pairwise (Disjoint on S) := fun a b hab ↦ (hab (Subsingleton.elim a b)).elim
    simpa [S] using integral_sum_mul_blockNorm_sq hSne hS
  · have := not_nonempty_iff.mp hV
    simp [blockNorm_def]

/-- Single-connected (`G = card V`) special case:
`E[(∑ v, ‖h_R v‖ * ‖h_T v‖) ^ 2] = card V + card V * (card V - 1) * Γ(3 / 2) ^ 4`. -/
theorem integral_sum_norm_mul_sq {V : Type*} [Fintype V] [DecidableEq V] :
    ∫ h : (V → ℂ) × (V → ℂ), (∑ v : V, ‖h.1 v‖ * ‖h.2 v‖) ^ 2
      ∂(rayleighChannelMeasure V) =
      (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * Real.Gamma (3 / 2) ^ 4 := by
  let S : V → Finset V := fun v ↦ {v}
  have hSne : ∀ v, (S v).Nonempty := fun v ↦ Finset.singleton_nonempty v
  have hS : Pairwise (Disjoint on S) := fun u v huv ↦ Finset.disjoint_singleton.mpr huv
  have hrewrite :
      (fun h : (V → ℂ) × (V → ℂ) ↦ (∑ v : V, ‖h.1 v‖ * ‖h.2 v‖) ^ 2) =
        fun h ↦ (∑ v : V, blockNorm (S v) h.1 * blockNorm (S v) h.2) ^ 2 := by
    funext h
    simp [S]
  rw [hrewrite, integral_sum_mul_blockNorm_sq hSne hS]
  have hcard : ∀ v : V, (S v).card = 1 := fun v ↦ Finset.card_singleton v
  have hhalf : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have hcross : ∀ v₁ : V,
      ∑ v₂ ∈ Finset.univ.erase v₁,
        (Real.Gamma (((S v₁).card : ℝ) + 1 / 2) / Real.Gamma (S v₁).card) ^ 2 *
        (Real.Gamma (((S v₂).card : ℝ) + 1 / 2) / Real.Gamma (S v₂).card) ^ 2 =
      ((Fintype.card V : ℝ) - 1) * Real.Gamma (3 / 2) ^ 4 := by
    intro v₁
    simp only [hcard, Nat.cast_one, hhalf, Real.Gamma_one, div_one, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ, nsmul_eq_mul]
    rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v₁⟩), Nat.cast_one]
    ring
  simp_rw [hcross, hcard, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  ring

end Expectation

end Papers.arxiv_2305_19773

end
