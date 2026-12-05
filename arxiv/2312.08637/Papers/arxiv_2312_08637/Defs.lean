module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Foundations for the Convolution Semigroup $\Theta$ on $\mathbb{R} \times \mathbb{Z}(2)$

Basic definitions, character pairing, characteristic functions of finite and signed measures,
embedded Gaussian and $\mathbb{Z}(2)$ distributions, arithmetic predicates (factors, degenerate,
indecomposable, decomposable, and shift-infinitely-divisible distributions), and the parameter
conditions defining the convolution semigroup $\Theta$ on $\mathbb{R} \times \mathbb{Z}(2)$ from
Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions on the group
$\mathbb{R} \times \mathbb{Z}(2)$* (`arXiv:2312.08637`).

## Main declarations

* `Papers.arxiv_2312_08637.charVal`: the character pairing
  `((t, k), (s, l)) = exp (i t s) (-1)^{k l}` on `ℝ × ZMod 2`.
* `Papers.arxiv_2312_08637.charFunRZ2`, `Papers.arxiv_2312_08637.charFunSignedRZ2`:
  characteristic functions of measures and signed measures on `ℝ × ZMod 2`.
* `Papers.arxiv_2312_08637.ext_of_charFunRZ2`: uniqueness of finite measures on `ℝ × ZMod 2`
  determined by their characteristic functions.
* `Papers.arxiv_2312_08637.gaussianEmbedded`, `Papers.arxiv_2312_08637.haarZ2`,
  `Papers.arxiv_2312_08637.IsGaussianConvZ2`: embedded Gaussian distributions on `ℝ`, the Haar
  distribution on `ZMod 2`, and the convolution class `Γ(ℝ) * M¹(ℤ(2))`.
* `Papers.arxiv_2312_08637.IsFactor`, `Papers.arxiv_2312_08637.IsDegenerate`,
  `Papers.arxiv_2312_08637.IsIndecomposable`, `Papers.arxiv_2312_08637.IsDecomposable`,
  `Papers.arxiv_2312_08637.IsShiftInfinitelyDivisible`: arithmetic notions in `M¹(ℝ × ℤ(2))`.
* `Papers.arxiv_2312_08637.thetaCharFun`, `Papers.arxiv_2312_08637.Cond15_3`,
  `Papers.arxiv_2312_08637.Cond15_4`, `Papers.arxiv_2312_08637.Cond11_12_7`,
  `Papers.arxiv_2312_08637.Cond14_12_2`, `Papers.arxiv_2312_08637.InTheta`,
  `Papers.arxiv_2312_08637.IsInfinitelyDivisibleInTheta`: the semigroup `Θ` and its subclasses.

## Source correspondence

* `main.tex` (Sections 1 and 2, lines 113–300):
  * Pairing `((t, k), (s, l)) = e^{its}(-1)^{kl}` (line 148): `charVal`.
  * Characteristic function `\hat\mu(s, l)` (lines 118–122): `charFunRZ2`, `charFunSignedRZ2`.
  * Factor, degenerate `E_x`, indecomposable, decomposable, infinitely divisible (lines 126–142):
    `IsFactor`, `IsDegenerate`, `IsIndecomposable`, `IsDecomposable`,
    `IsShiftInfinitelyDivisible`.
  * Haar distribution `m_{\mathbb{Z}(2)}` and Eq. `\eqref{7.1}` (lines 160–166): `haarZ2`,
    `charFunRZ2_haarZ2`.
  * Class `\Gamma(\mathbb{R}) * \mathrm{M}^1(\mathbb{Z}(2))` (lines 172–186):
    `gaussianEmbedded`, `IsGaussianConvZ2`, `isGaussianConvZ2_iff`.
  * Eq. `\eqref{y6}`, Eq. `\eqref{15.3}`, Eq. `\eqref{15.4}`, Eq. `\eqref{11_12_7}`,
    Eq. `\eqref{14_12_2}`, and Definition `\ref{de1}` (lines 194–299): `thetaCharFun`,
    `Cond15_3`, `Cond15_4`, `Cond11_12_7`, `Cond14_12_2`, `InTheta`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the `κ = 0` parameter edge case
in Lemma `\ref{lem6}` (`SignedMeasureLemma.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Complex ENNReal NNReal

namespace Papers.arxiv_2312_08637

scoped instance instMeasurableAdd₂RZ2 : MeasurableAdd₂ (ℝ × ZMod 2) where
  measurable_add :=
    Measurable.prodMk
      ((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd))
      ((measurable_of_countable fun q : ZMod 2 × ZMod 2 ↦ q.1 + q.2).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

/-- Exhaustive case split into literal `0` and `1` on `ZMod 2`. -/
theorem zmod2_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Character pairing and characteristic functions on `ℝ × ZMod 2` -/

/-- Sign factor `(-1)^{k l}` for `k, l ∈ ZMod 2`. -/
def z2Sign (k l : ZMod 2) : ℂ :=
  if k = 0 ∨ l = 0 then 1 else -1

@[simp]
theorem z2Sign_zero_left (l : ZMod 2) : z2Sign 0 l = 1 := by
  simp [z2Sign]

@[simp]
theorem z2Sign_zero_right (k : ZMod 2) : z2Sign k 0 = 1 := by
  simp [z2Sign]

theorem z2Sign_one_one : z2Sign 1 1 = -1 := by
  simp [z2Sign]

@[simp]
theorem z2Sign_one_right (k : ZMod 2) : z2Sign k 1 = if k = 0 then 1 else -1 := by
  simp [z2Sign]

@[simp]
theorem norm_z2Sign (k l : ZMod 2) : ‖z2Sign k l‖ = 1 := by
  rcases zmod2_cases k with rfl | rfl <;> rcases zmod2_cases l with rfl | rfl <;> norm_num

theorem z2Sign_add_left (k₁ k₂ l : ZMod 2) :
    z2Sign (k₁ + k₂) l = z2Sign k₁ l * z2Sign k₂ l := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases k₁ with rfl | rfl <;>
    rcases zmod2_cases k₂ with rfl | rfl <;>
    rcases zmod2_cases l with rfl | rfl <;>
    simp [z2Sign, h11]

theorem z2Sign_neg_right (k l : ZMod 2) : z2Sign k (-l) = z2Sign k l := by
  rcases zmod2_cases k with rfl | rfl <;>
    rcases zmod2_cases l with rfl | rfl <;>
    norm_num [z2Sign]

/-- The character pairing `((t, k), (s, l)) = exp (i t s) (-1)^{k l}` on `ℝ × ZMod 2`. -/
noncomputable def charVal (x y : ℝ × ZMod 2) : ℂ :=
  Complex.exp (Complex.I * (x.1 : ℂ) * (y.1 : ℂ)) * z2Sign x.2 y.2

/-- Definitional unfolding of `charVal`. -/
theorem charVal_def (x y : ℝ × ZMod 2) :
    charVal x y =
      Complex.exp (Complex.I * (x.1 : ℂ) * (y.1 : ℂ)) * z2Sign x.2 y.2 :=
  rfl

/-- Evaluation of `charVal` at `l = 0`. -/
@[simp]
theorem charVal_zero_right (x : ℝ × ZMod 2) (s : ℝ) :
    charVal x (s, 0) = Complex.exp (Complex.I * (x.1 : ℂ) * (s : ℂ)) := by
  simp [charVal]

/-- Evaluation of `charVal` at `l = 1`. -/
@[simp]
theorem charVal_one_right (x : ℝ × ZMod 2) (s : ℝ) :
    charVal x (s, 1) =
      Complex.exp (Complex.I * (x.1 : ℂ) * (s : ℂ)) * (if x.2 = 0 then 1 else -1) := by
  simp [charVal]

/-- Evaluation of `charVal` at `(0, 0)`. -/
theorem charVal_zero_zero (x : ℝ × ZMod 2) : charVal x (0, 0) = 1 := by
  simp [charVal]

/-- Evaluation of `charVal` at `x = (0, 0)`. -/
@[simp]
theorem charVal_zero_left (y : ℝ × ZMod 2) : charVal (0, 0) y = 1 := by
  simp [charVal]

/-- Evaluation of `charVal` at `x = 0`. -/
@[simp]
theorem charVal_zero (y : ℝ × ZMod 2) : charVal 0 y = 1 := by
  simp [charVal]

/-- The norm of `charVal x y` is always `1`. -/
@[simp]
theorem norm_charVal (x y : ℝ × ZMod 2) : ‖charVal x y‖ = 1 := by
  rw [charVal, norm_mul, norm_z2Sign, Complex.norm_exp]
  have hre : (Complex.I * (x.1 : ℂ) * (y.1 : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  simp [hre]

/-- `charVal` is multiplicative in the first argument with respect to addition in `ℝ × ZMod 2`. -/
theorem charVal_add_left (x₁ x₂ y : ℝ × ZMod 2) :
    charVal (x₁ + x₂) y = charVal x₁ y * charVal x₂ y := by
  rcases x₁ with ⟨t₁, k₁⟩
  rcases x₂ with ⟨t₂, k₂⟩
  rcases y with ⟨s, l⟩
  simp only [charVal, Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
  have hexp :
      Complex.exp (Complex.I * ((t₁ : ℂ) + (t₂ : ℂ)) * (s : ℂ)) =
        Complex.exp (Complex.I * (t₁ : ℂ) * (s : ℂ)) *
          Complex.exp (Complex.I * (t₂ : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp, z2Sign_add_left]
  ring

/-- `charVal` under negation in the second argument equals the complex conjugate. -/
theorem charVal_neg_right (x y : ℝ × ZMod 2) :
    charVal x (-y) = starRingEnd ℂ (charVal x y) := by
  rcases x with ⟨t, k⟩
  rcases y with ⟨s, l⟩
  simp only [charVal, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, map_mul, ← Complex.exp_conj]
  have hconj :
      (starRingEnd ℂ) Complex.I * (starRingEnd ℂ) (t : ℂ) * (starRingEnd ℂ) (s : ℂ) =
        Complex.I * (t : ℂ) * -(s : ℂ) := by
    simp only [Complex.conj_I, Complex.conj_ofReal]
    ring
  have hsign : starRingEnd ℂ (z2Sign k l) = z2Sign k l := by
    rcases zmod2_cases k with rfl | rfl <;> rcases zmod2_cases l with rfl | rfl <;> simp [z2Sign]
  rw [hconj, z2Sign_neg_right, hsign]

theorem measurable_charVal_left (y : ℝ × ZMod 2) :
    Measurable (fun x : ℝ × ZMod 2 ↦ charVal x y) := by
  unfold charVal
  refine Measurable.mul ?_
    ((measurable_of_countable fun k : ZMod 2 ↦ z2Sign k y.2).comp measurable_snd)
  fun_prop

theorem aestronglyMeasurable_charVal_left (μ : Measure (ℝ × ZMod 2)) (y : ℝ × ZMod 2) :
    AEStronglyMeasurable (fun x : ℝ × ZMod 2 ↦ charVal x y) μ :=
  (measurable_charVal_left y).aestronglyMeasurable

theorem integrable_charVal_left (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ]
    (y : ℝ × ZMod 2) :
    Integrable (fun x : ℝ × ZMod 2 ↦ charVal x y) μ :=
  Integrable.of_bound (aestronglyMeasurable_charVal_left μ y) 1
    (ae_of_all _ fun x ↦ (norm_charVal x y).le)

/-- Characteristic function of a measure `μ` on `ℝ × ZMod 2`. -/
noncomputable def charFunRZ2 (μ : Measure (ℝ × ZMod 2)) (s : ℝ) (l : ZMod 2) : ℂ :=
  ∫ x, charVal x (s, l) ∂μ

/-- Definitional unfolding of `charFunRZ2`. -/
theorem charFunRZ2_def (μ : Measure (ℝ × ZMod 2)) (s : ℝ) (l : ZMod 2) :
    charFunRZ2 μ s l = ∫ x, charVal x (s, l) ∂μ :=
  rfl

/-- Characteristic function of a signed measure `μ` on `ℝ × ZMod 2` via Jordan decomposition. -/
noncomputable def charFunSignedRZ2 (μ : SignedMeasure (ℝ × ZMod 2)) (s : ℝ) (l : ZMod 2) : ℂ :=
  charFunRZ2 μ.toJordanDecomposition.posPart s l -
    charFunRZ2 μ.toJordanDecomposition.negPart s l

/-- Definitional unfolding of `charFunSignedRZ2`. -/
theorem charFunSignedRZ2_def (μ : SignedMeasure (ℝ × ZMod 2)) (s : ℝ) (l : ZMod 2) :
    charFunSignedRZ2 μ s l =
      charFunRZ2 μ.toJordanDecomposition.posPart s l -
        charFunRZ2 μ.toJordanDecomposition.negPart s l :=
  rfl

/-- `charFunRZ2` is additive in the measure for finite measures. -/
theorem charFunRZ2_add (μ ν : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (μ + ν) s l = charFunRZ2 μ s l + charFunRZ2 ν s l := by
  simp only [charFunRZ2]
  exact integral_add_measure (integrable_charVal_left μ (s, l)) (integrable_charVal_left ν (s, l))

/-- `charFunRZ2` scales with `ENNReal.ofReal c` for nonnegative `c`. -/
theorem charFunRZ2_smul_ofReal (μ : Measure (ℝ × ZMod 2)) {c : ℝ} (hc : 0 ≤ c)
    (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (ENNReal.ofReal c • μ) s l = (c : ℂ) * charFunRZ2 μ s l := by
  simp only [charFunRZ2, integral_smul_measure, ENNReal.toReal_ofReal hc, Complex.real_smul]

/-- For a finite measure `μ`, `charFunSignedRZ2 μ.toSignedMeasure` agrees with `charFunRZ2 μ`. -/
theorem charFunSignedRZ2_toSignedMeasure (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ]
    (s : ℝ) (l : ZMod 2) :
    charFunSignedRZ2 μ.toSignedMeasure s l = charFunRZ2 μ s l := by
  set j := μ.toSignedMeasure.toJordanDecomposition
  have hj : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = μ.toSignedMeasure :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition μ.toSignedMeasure
  have hmeas : j.posPart = μ + j.negPart := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add]
    exact sub_eq_iff_eq_add.mp hj
  have hsum : charFunRZ2 j.posPart s l = charFunRZ2 μ s l + charFunRZ2 j.negPart s l := by
    rw [hmeas, charFunRZ2_add]
  simp only [charFunSignedRZ2, j] at hsum ⊢
  linear_combination hsum

/-- Evaluation of `charFunRZ2` at `(0, 0)` equals `μ.real Set.univ`. -/
@[simp]
theorem charFunRZ2_zero (μ : Measure (ℝ × ZMod 2)) :
    charFunRZ2 μ 0 0 = (μ.real Set.univ : ℂ) := by
  simp [charFunRZ2, measureReal_def]

/-- Evaluation of `charFunRZ2` at `(0, 0)` equals `1` for a probability measure. -/
theorem charFunRZ2_zero_prob (μ : Measure (ℝ × ZMod 2)) [IsProbabilityMeasure μ] :
    charFunRZ2 μ 0 0 = 1 := by
  simp

/-- The norm of `charFunRZ2 μ s l` is bounded by `1` for a probability measure. -/
theorem norm_charFunRZ2_le_one (μ : Measure (ℝ × ZMod 2)) [IsProbabilityMeasure μ]
    (s : ℝ) (l : ZMod 2) :
    ‖charFunRZ2 μ s l‖ ≤ 1 := by
  calc ‖charFunRZ2 μ s l‖
      ≤ ∫ x, ‖charVal x (s, l)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂μ := by simp_rw [norm_charVal]
    _ = 1 := by simp

/-- Hermitian conjugate symmetry `charFunRZ2 μ (-s) (-l) = conj (charFunRZ2 μ s l)`. -/
theorem charFunRZ2_neg (μ : Measure (ℝ × ZMod 2)) (s : ℝ) (l : ZMod 2) :
    charFunRZ2 μ (-s) (-l) = starRingEnd ℂ (charFunRZ2 μ s l) := by
  simp only [charFunRZ2, ← integral_conj]
  congr with x
  exact charVal_neg_right x (s, l)

/-- Characteristic function of a Dirac measure `Measure.dirac x` on `ℝ × ZMod 2`. -/
@[simp]
theorem charFunRZ2_dirac (x : ℝ × ZMod 2) (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (Measure.dirac x) s l = charVal x (s, l) := by
  simp [charFunRZ2]

/-- Characteristic function of the convolution of two finite measures on `ℝ × ZMod 2` is the
pointwise product of their characteristic functions. -/
theorem charFunRZ2_conv (μ ν : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (μ ∗ ν) s l = charFunRZ2 μ s l * charFunRZ2 ν s l := by
  rw [charFunRZ2, integral_conv (integrable_charVal_left (μ ∗ ν) (s, l))]
  simp_rw [charVal_add_left, integral_const_mul, integral_mul_const]
  rfl

/-- Characteristic function of the `n`-th convolution power on `ℝ × ZMod 2`. -/
theorem charFunRZ2_convolutionPower (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ]
    (n : ℕ) (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (μ.convolutionPower n) s l = (charFunRZ2 μ s l) ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, charFunRZ2_dirac, charVal_zero, pow_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, charFunRZ2_conv, ih, pow_succ]

/-- Slice measure on `ℝ` at `k : ZMod 2` obtained by restricting `μ` to `ℝ ×ˢ {k}` and
projecting to the first coordinate. -/
noncomputable def sliceMeasure (μ : Measure (ℝ × ZMod 2)) (k : ZMod 2) : Measure ℝ :=
  (μ.restrict (Set.univ ×ˢ ({k} : Set (ZMod 2)))).map Prod.fst

/-- Definitional unfolding of `sliceMeasure`. -/
theorem sliceMeasure_def (μ : Measure (ℝ × ZMod 2)) (k : ZMod 2) :
    sliceMeasure μ k = (μ.restrict (Set.univ ×ˢ ({k} : Set (ZMod 2)))).map Prod.fst :=
  rfl

instance isFiniteMeasure_sliceMeasure (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ]
    (k : ZMod 2) : IsFiniteMeasure (sliceMeasure μ k) := by
  unfold sliceMeasure
  infer_instance

/-- Formula expressing `charFunRZ2 μ s l` in terms of `charFun` of the two `ℝ`-slices. -/
theorem charFunRZ2_eq_slice (μ : Measure (ℝ × ZMod 2)) [IsFiniteMeasure μ]
    (s : ℝ) (l : ZMod 2) :
    charFunRZ2 μ s l =
      charFun (sliceMeasure μ 0) s +
        (if l = 0 then (1 : ℂ) else -1) * charFun (sliceMeasure μ 1) s := by
  have huniv : (Set.univ : Set (ℝ × ZMod 2)) =
      ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2))) ∪
        ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2))) := by
    ext ⟨t, k⟩
    rcases zmod2_cases k with rfl | rfl <;> simp
  have hdisj : Disjoint ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))
      ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2))) := by
    rw [Set.disjoint_left]
    rintro ⟨t, k⟩ ⟨_, hk0⟩ ⟨_, hk1⟩
    simp only [Set.mem_singleton_iff] at hk0 hk1
    rw [hk0] at hk1
    exact zero_ne_one hk1
  have hm0 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2))) :=
    MeasurableSet.univ.prod MeasurableSet.of_discrete
  have hm1 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2))) :=
    MeasurableSet.univ.prod MeasurableSet.of_discrete
  have hint := integrable_charVal_left μ (s, l)
  have hsplit : charFunRZ2 μ s l =
      (∫ x in (Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)), charVal x (s, l) ∂μ) +
        (∫ x in (Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)), charVal x (s, l) ∂μ) := by
    rw [charFunRZ2, ← setIntegral_univ, huniv, setIntegral_union hdisj hm1 hint.integrableOn
      hint.integrableOn]
  have h0 :
      (∫ x in (Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)), charVal x (s, l) ∂μ) =
        charFun (sliceMeasure μ 0) s := by
    rw [sliceMeasure, charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop)]
    refine setIntegral_congr_fun hm0 fun x hx ↦ ?_
    rcases x with ⟨t, k⟩
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
    subst hx
    simp only [charVal, z2Sign_zero_left, mul_one]
    congr 1
    ring
  have h1 :
      (∫ x in (Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)), charVal x (s, l) ∂μ) =
        (if l = 0 then (1 : ℂ) else -1) * charFun (sliceMeasure μ 1) s := by
    rw [sliceMeasure, charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop),
      ← integral_const_mul]
    refine setIntegral_congr_fun hm1 fun x hx ↦ ?_
    rcases x with ⟨t, k⟩
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
    subst hx
    simp only [charVal, z2Sign]
    rcases zmod2_cases l with rfl | rfl
    · simp only [↓reduceIte, or_true, mul_one, one_mul]
      exact congrArg Complex.exp (by ring)
    · simp only [one_ne_zero, or_false, ↓reduceIte, mul_neg_one, neg_one_mul]
      exact congrArg (fun z : ℂ ↦ -Complex.exp z) (by ring)
  rw [hsplit, h0, h1]

/-- **Uniqueness theorem for finite measures on `ℝ × ZMod 2`**: if two finite measures have the
same characteristic function `charFunRZ2`, they are equal. -/
theorem ext_of_charFunRZ2 {μ ν : Measure (ℝ × ZMod 2)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = charFunRZ2 ν s l) :
    μ = ν := by
  have hslice0 : sliceMeasure μ 0 = sliceMeasure ν 0 := by
    refine Measure.ext_of_charFun (funext fun s ↦ ?_)
    have h0 := h s 0
    have h1 := h s 1
    rw [charFunRZ2_eq_slice, charFunRZ2_eq_slice] at h0 h1
    simp only [↓reduceIte, one_mul, one_ne_zero, neg_one_mul] at h0 h1
    linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1
  have hslice1 : sliceMeasure μ 1 = sliceMeasure ν 1 := by
    refine Measure.ext_of_charFun (funext fun s ↦ ?_)
    have h0 := h s 0
    have h1 := h s 1
    rw [charFunRZ2_eq_slice, charFunRZ2_eq_slice] at h0 h1
    simp only [↓reduceIte, one_mul, one_ne_zero, neg_one_mul] at h0 h1
    linear_combination (1 / 2 : ℂ) * h0 - (1 / 2 : ℂ) * h1
  refine Measure.ext fun S hS ↦ ?_
  have huniv : S = (S ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2)))) ∪
      (S ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
    ext ⟨t, k⟩
    rcases zmod2_cases k with rfl | rfl <;> simp
  have hdisj : Disjoint (S ∩ ((Set.univ : Set ℝ) ×ˢ ({0} : Set (ZMod 2))))
      (S ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) := by
    rw [Set.disjoint_left]
    rintro ⟨t, k⟩ ⟨_, _, hk0⟩ ⟨_, _, hk1⟩
    simp only [Set.mem_singleton_iff] at hk0 hk1
    rw [hk0] at hk1
    exact zero_ne_one hk1
  have hm1 : MeasurableSet (S ∩ ((Set.univ : Set ℝ) ×ˢ ({1} : Set (ZMod 2)))) :=
    hS.inter (MeasurableSet.univ.prod MeasurableSet.of_discrete)
  have hpre (ρ : Measure (ℝ × ZMod 2)) (k : ZMod 2) :
      ρ (S ∩ ((Set.univ : Set ℝ) ×ˢ ({k} : Set (ZMod 2)))) =
        sliceMeasure ρ k {t : ℝ | (t, k) ∈ S} := by
    have hslice_set : MeasurableSet {t : ℝ | (t, k) ∈ S} :=
      (measurable_id.prodMk measurable_const) hS
    rw [sliceMeasure, Measure.map_apply measurable_fst hslice_set,
      Measure.restrict_apply (measurable_fst hslice_set)]
    congr 1
    ext ⟨t, m⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨htS, rfl⟩; exact ⟨htS, rfl⟩
    · rintro ⟨htS, rfl⟩; exact ⟨htS, rfl⟩
  rw [huniv, measure_union hdisj hm1, measure_union hdisj hm1, hpre μ 0, hpre ν 0,
    hpre μ 1, hpre ν 1, hslice0, hslice1]

/-! ### Embedded Gaussian distributions, Haar distribution on `ℤ(2)`, and `Γ(ℝ) * M¹(ℤ(2))` -/

/-- Nonnegative variance `2 * max σ 0 : ℝ≥0`. -/
noncomputable def twoMaxZeroNNReal (σ : ℝ) : ℝ≥0 :=
  ⟨2 * max σ 0, mul_nonneg zero_le_two (le_max_right σ 0)⟩

/-- Definitional unfolding of `twoMaxZeroNNReal`. -/
theorem twoMaxZeroNNReal_def (σ : ℝ) :
    twoMaxZeroNNReal σ = ⟨2 * max σ 0, mul_nonneg zero_le_two (le_max_right σ 0)⟩ :=
  rfl

@[simp]
theorem coe_twoMaxZeroNNReal (σ : ℝ) : (twoMaxZeroNNReal σ : ℝ) = 2 * max σ 0 :=
  rfl

/-- The Gaussian distribution on `ℝ` with characteristic function `exp (-σ s^2 + i β s)` for
`σ ≥ 0` (using variance `2 * σ`). -/
noncomputable def gaussianRealParam (β σ : ℝ) : Measure ℝ :=
  gaussianReal β (twoMaxZeroNNReal σ)

/-- Definitional unfolding of `gaussianRealParam`. -/
theorem gaussianRealParam_def (β σ : ℝ) :
    gaussianRealParam β σ = gaussianReal β (twoMaxZeroNNReal σ) :=
  rfl

instance isProbabilityMeasure_gaussianRealParam (β σ : ℝ) :
    IsProbabilityMeasure (gaussianRealParam β σ) := by
  unfold gaussianRealParam
  infer_instance

/-- Characteristic function of `gaussianRealParam β σ` for `0 ≤ σ`. -/
theorem charFun_gaussianRealParam (β : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) :
    charFun (gaussianRealParam β σ) s =
      Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) := by
  rw [gaussianRealParam, charFun_gaussianReal]
  have hcoe : ((twoMaxZeroNNReal σ : ℝ) : ℂ) = 2 * (σ : ℂ) := by
    simp only [twoMaxZeroNNReal, max_eq_left hσ]
    exact Complex.ofReal_mul 2 σ
  rw [hcoe]
  congr 1
  ring

/-- Embedding `t ↦ (t, 0)` of `ℝ` into `ℝ × ZMod 2`. -/
def embedR (t : ℝ) : ℝ × ZMod 2 := (t, 0)

/-- Definitional unfolding of `embedR`. -/
theorem embedR_def (t : ℝ) : embedR t = (t, 0) :=
  rfl

@[simp]
theorem embedR_fst (t : ℝ) : (embedR t).1 = t :=
  rfl

@[simp]
theorem embedR_snd (t : ℝ) : (embedR t).2 = 0 :=
  rfl

/-- Embedding `k ↦ (0, k)` of `ZMod 2` into `ℝ × ZMod 2`. -/
def embedZ2 (k : ZMod 2) : ℝ × ZMod 2 := (0, k)

/-- Definitional unfolding of `embedZ2`. -/
theorem embedZ2_def (k : ZMod 2) : embedZ2 k = (0, k) :=
  rfl

@[simp]
theorem embedZ2_fst (k : ZMod 2) : (embedZ2 k).1 = 0 :=
  rfl

@[simp]
theorem embedZ2_snd (k : ZMod 2) : (embedZ2 k).2 = k :=
  rfl

/-- Gaussian distribution on `ℝ` embedded into `ℝ × ZMod 2` via `t ↦ (t, 0)`. -/
noncomputable def gaussianEmbedded (β σ : ℝ) : Measure (ℝ × ZMod 2) :=
  (gaussianRealParam β σ).map embedR

/-- Definitional unfolding of `gaussianEmbedded`. -/
theorem gaussianEmbedded_def (β σ : ℝ) :
    gaussianEmbedded β σ = (gaussianRealParam β σ).map embedR :=
  rfl

instance isProbabilityMeasure_gaussianEmbedded (β σ : ℝ) :
    IsProbabilityMeasure (gaussianEmbedded β σ) := by
  unfold gaussianEmbedded
  exact (Measure.isProbabilityMeasure_map_iff (by unfold embedR; fun_prop)).mpr inferInstance

/-- Characteristic function of `gaussianEmbedded β σ` for `0 ≤ σ`. -/
theorem charFunRZ2_gaussianEmbedded (β : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (gaussianEmbedded β σ) s l =
      Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) := by
  rw [charFunRZ2, gaussianEmbedded,
    integral_map (by unfold embedR; fun_prop) (aestronglyMeasurable_charVal_left _ (s, l))]
  have heq : (fun t : ℝ ↦ charVal (embedR t) (s, l)) =
      fun t : ℝ ↦ Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I) := by
    ext t
    simp only [embedR, charVal, z2Sign_zero_left, mul_one]
    congr 1
    ring
  rw [heq, ← charFun_apply_real, charFun_gaussianRealParam β hσ s]

/-- The Haar probability distribution `m_{\mathbb{Z}(2)}` on `ℤ(2)` embedded into
`ℝ × ZMod 2`. -/
noncomputable def haarZ2 : Measure (ℝ × ZMod 2) :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (0, 0)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (0, 1))

/-- Definitional unfolding of `haarZ2`. -/
theorem haarZ2_def :
    haarZ2 = ((1 / 2 : ℝ≥0∞) • Measure.dirac (0, 0)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (0, 1)) :=
  rfl

instance isProbabilityMeasure_haarZ2 : IsProbabilityMeasure haarZ2 where
  measure_univ := by
    simp only [haarZ2, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Formula (7.1): characteristic function of `haarZ2` is `1` at `l = 0` and `0` at `l = 1`. -/
theorem charFunRZ2_haarZ2 (s : ℝ) (l : ZMod 2) :
    charFunRZ2 haarZ2 s l = if l = 0 then 1 else 0 := by
  have hfin0 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ZMod 2))) :=
    ⟨by simp⟩
  have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ZMod 2))) :=
    ⟨by simp⟩
  rw [haarZ2, charFunRZ2_add]
  simp only [charFunRZ2, integral_smul_measure, integral_dirac, charVal, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, one_mul, z2Sign, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
  rcases zmod2_cases l with rfl | rfl <;> norm_num

/-- The class `Γ(ℝ) * M¹(ℤ(2))` of convolutions of an embedded Gaussian distribution on `ℝ`
with a probability distribution on `ℤ(2)`. -/
def IsGaussianConvZ2 (μ : Measure (ℝ × ZMod 2)) : Prop :=
  ∃ (β σ : ℝ), 0 ≤ σ ∧ ∃ ω : Measure (ZMod 2),
    IsProbabilityMeasure ω ∧ μ = gaussianEmbedded β σ ∗ ω.map embedZ2

/-- Definitional unfolding of `IsGaussianConvZ2`. -/
theorem isGaussianConvZ2_def (μ : Measure (ℝ × ZMod 2)) :
    IsGaussianConvZ2 μ ↔
      ∃ (β σ : ℝ), 0 ≤ σ ∧ ∃ ω : Measure (ZMod 2),
        IsProbabilityMeasure ω ∧ μ = gaussianEmbedded β σ ∗ ω.map embedZ2 :=
  Iff.rfl

/-! ### Arithmetic definitions in `M¹(ℝ × ZMod 2)` -/

/-- `μ₁` is a factor of `μ` in `M¹(ℝ × ZMod 2)` if `μ₁, μ₂ ∈ M¹` and `μ = μ₁ ∗ μ₂`. -/
def IsFactor (μ₁ μ : Measure (ℝ × ZMod 2)) : Prop :=
  IsProbabilityMeasure μ₁ ∧
    ∃ μ₂ : Measure (ℝ × ZMod 2), IsProbabilityMeasure μ₂ ∧ μ = μ₁ ∗ μ₂

/-- Definitional unfolding of `IsFactor`. -/
theorem isFactor_def (μ₁ μ : Measure (ℝ × ZMod 2)) :
    IsFactor μ₁ μ ↔
      IsProbabilityMeasure μ₁ ∧
        ∃ μ₂ : Measure (ℝ × ZMod 2), IsProbabilityMeasure μ₂ ∧ μ = μ₁ ∗ μ₂ :=
  Iff.rfl

/-- A distribution `μ` is degenerate (`E_x`) if it is concentrated at a single point `x`. -/
def IsDegenerate (μ : Measure (ℝ × ZMod 2)) : Prop :=
  ∃ x : ℝ × ZMod 2, μ = Measure.dirac x

/-- Definitional unfolding of `IsDegenerate`. -/
theorem isDegenerate_def (μ : Measure (ℝ × ZMod 2)) :
    IsDegenerate μ ↔ ∃ x : ℝ × ZMod 2, μ = Measure.dirac x :=
  Iff.rfl

/-- A Dirac distribution is degenerate. -/
theorem dirac_isDegenerate (x : ℝ × ZMod 2) : IsDegenerate (Measure.dirac x) :=
  ⟨x, rfl⟩

/-- A nondegenerate distribution `μ ∈ M¹(ℝ × ZMod 2)` is indecomposable if its only factors are
degenerate distributions or shifts `μ ∗ E_x`. -/
def IsIndecomposable (μ : Measure (ℝ × ZMod 2)) : Prop :=
  IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
    ∀ μ₁ : Measure (ℝ × ZMod 2), IsFactor μ₁ μ →
      IsDegenerate μ₁ ∨ ∃ x : ℝ × ZMod 2, μ₁ = μ ∗ Measure.dirac x

/-- Definitional unfolding of `IsIndecomposable`. -/
theorem isIndecomposable_def (μ : Measure (ℝ × ZMod 2)) :
    IsIndecomposable μ ↔
      IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
        ∀ μ₁ : Measure (ℝ × ZMod 2), IsFactor μ₁ μ →
          IsDegenerate μ₁ ∨ ∃ x : ℝ × ZMod 2, μ₁ = μ ∗ Measure.dirac x :=
  Iff.rfl

/-- A distribution `μ ∈ M¹(ℝ × ZMod 2)` is decomposable if `μ = μ₁ ∗ μ₂` for two nondegenerate
distributions `μ₁, μ₂ ∈ M¹(ℝ × ZMod 2)`. -/
def IsDecomposable (μ : Measure (ℝ × ZMod 2)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ μ₁ μ₂ : Measure (ℝ × ZMod 2),
      IsProbabilityMeasure μ₁ ∧ ¬ IsDegenerate μ₁ ∧
      IsProbabilityMeasure μ₂ ∧ ¬ IsDegenerate μ₂ ∧
      μ = μ₁ ∗ μ₂

/-- Definitional unfolding of `IsDecomposable`. -/
theorem isDecomposable_def (μ : Measure (ℝ × ZMod 2)) :
    IsDecomposable μ ↔
      IsProbabilityMeasure μ ∧
        ∃ μ₁ μ₂ : Measure (ℝ × ZMod 2),
          IsProbabilityMeasure μ₁ ∧ ¬ IsDegenerate μ₁ ∧
          IsProbabilityMeasure μ₂ ∧ ¬ IsDegenerate μ₂ ∧
          μ = μ₁ ∗ μ₂ :=
  Iff.rfl

/-- A distribution `μ ∈ M¹(ℝ × ZMod 2)` is shift-infinitely-divisible if for every `n ≥ 1`
there exist `μₙ ∈ M¹(ℝ × ZMod 2)` and `xₙ ∈ ℝ × ZMod 2` such that `μ = μₙ^{*n} ∗ E_{xₙ}`. -/
def IsShiftInfinitelyDivisible (μ : Measure (ℝ × ZMod 2)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 0 < n →
      ∃ (μₙ : Measure (ℝ × ZMod 2)) (xₙ : ℝ × ZMod 2),
        IsProbabilityMeasure μₙ ∧ μ = μₙ.convolutionPower n ∗ Measure.dirac xₙ

/-- Definitional unfolding of `IsShiftInfinitelyDivisible`. -/
theorem isShiftInfinitelyDivisible_def (μ : Measure (ℝ × ZMod 2)) :
    IsShiftInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∀ n : ℕ, 0 < n →
          ∃ (μₙ : Measure (ℝ × ZMod 2)) (xₙ : ℝ × ZMod 2),
            IsProbabilityMeasure μₙ ∧ μ = μₙ.convolutionPower n ∗ Measure.dirac xₙ :=
  Iff.rfl

/-! ### Parameter conditions and the class `Θ` -/

/-- Characteristic-function template `f(s, l)` of Equation (y6). -/
noncomputable def thetaCharFun (σ σ' β β' κ : ℝ) (s : ℝ) (l : ZMod 2) : ℂ :=
  if l = 0 then
    Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ))
  else
    (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ))

/-- Definitional unfolding of `thetaCharFun`. -/
theorem thetaCharFun_def (σ σ' β β' κ s : ℝ) (l : ZMod 2) :
    thetaCharFun σ σ' β β' κ s l =
      if l = 0 then
        Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ))
      else
        (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) :=
  rfl

/-- Evaluation of `thetaCharFun` at `l = 0`. -/
@[simp]
theorem thetaCharFun_zero (σ σ' β β' κ s : ℝ) :
    thetaCharFun σ σ' β β' κ s 0 =
      Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)) := by
  simp [thetaCharFun]

/-- Evaluation of `thetaCharFun` at `l = 1`. -/
@[simp]
theorem thetaCharFun_one (σ σ' β β' κ s : ℝ) :
    thetaCharFun σ σ' β β' κ s 1 =
      (κ : ℂ) * Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β' : ℂ) * (s : ℂ)) := by
  simp [thetaCharFun]

/-- Pointwise multiplication law of `thetaCharFun` under convolution. -/
theorem thetaCharFun_mul (σ₁ σ₁' β₁ β₁' κ₁ σ₂ σ₂' β₂ β₂' κ₂ s : ℝ) (l : ZMod 2) :
    thetaCharFun σ₁ σ₁' β₁ β₁' κ₁ s l * thetaCharFun σ₂ σ₂' β₂ β₂' κ₂ s l =
      thetaCharFun (σ₁ + σ₂) (σ₁' + σ₂') (β₁ + β₂) (β₁' + β₂') (κ₁ * κ₂) s l := by
  rcases zmod2_cases l with rfl | rfl
  · simp only [thetaCharFun_zero, ← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  · simp only [thetaCharFun_one, Complex.ofReal_mul, Complex.ofReal_add]
    have hexp :
        Complex.exp (-(σ₁' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁' : ℂ) * (s : ℂ)) *
          Complex.exp (-(σ₂' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂' : ℂ) * (s : ℂ)) =
            Complex.exp (-((σ₁' : ℂ) + (σ₂' : ℂ)) * (s : ℂ) ^ 2 +
              Complex.I * ((β₁' : ℂ) + (β₂' : ℂ)) * (s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc (κ₁ : ℂ) * Complex.exp (-(σ₁' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁' : ℂ) * (s : ℂ)) *
            ((κ₂ : ℂ) * Complex.exp (-(σ₂' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂' : ℂ) * (s : ℂ)))
        = ((κ₁ : ℂ) * (κ₂ : ℂ)) *
            (Complex.exp (-(σ₁' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₁' : ℂ) * (s : ℂ)) *
              Complex.exp (-(σ₂' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β₂' : ℂ) * (s : ℂ))) := by ring
      _ = ((κ₁ : ℂ) * (κ₂ : ℂ)) *
            Complex.exp (-((σ₁' : ℂ) + (σ₂' : ℂ)) * (s : ℂ) ^ 2 +
              Complex.I * ((β₁' : ℂ) + (β₂' : ℂ)) * (s : ℂ)) := by rw [hexp]

/-- Condition (15.3): `0 < σ' < σ` and `0 < |κ| ≤ √(σ'/σ) exp(-(β - β')^2 / (4(σ - σ')))`. -/
def Cond15_3 (σ σ' β β' κ : ℝ) : Prop :=
  0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
    |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ'))))

/-- Definitional unfolding of `Cond15_3`. -/
theorem cond15_3_def (σ σ' β β' κ : ℝ) :
    Cond15_3 σ σ' β β' κ ↔
      0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
        |κ| ≤ Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) :=
  Iff.rfl

/-- Condition (15.4): `σ = σ'`, `β = β'`, and `|κ| ≤ 1`. -/
def Cond15_4 (σ σ' β β' κ : ℝ) : Prop :=
  σ = σ' ∧ β = β' ∧ |κ| ≤ 1

/-- Definitional unfolding of `Cond15_4`. -/
theorem cond15_4_def (σ σ' β β' κ : ℝ) :
    Cond15_4 σ σ' β β' κ ↔ σ = σ' ∧ β = β' ∧ |κ| ≤ 1 :=
  Iff.rfl

/-- Boundary condition (11_12_7) characterizing indecomposable elements of `Θ`. -/
def Cond11_12_7 (σ σ' β β' κ : ℝ) : Prop :=
  0 < σ' ∧ σ' < σ ∧
    |κ| = Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ'))))

/-- Definitional unfolding of `Cond11_12_7`. -/
theorem cond11_12_7_def (σ σ' β β' κ : ℝ) :
    Cond11_12_7 σ σ' β β' κ ↔
      0 < σ' ∧ σ' < σ ∧
        |κ| = Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) :=
  Iff.rfl

/-- Strict interior condition (14_12_2) characterizing decomposable elements of
`Θ \ (Γ(ℝ) * M¹(ℤ(2)))`. -/
def Cond14_12_2 (σ σ' β β' κ : ℝ) : Prop :=
  0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
    |κ| < Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ'))))

/-- Definitional unfolding of `Cond14_12_2`. -/
theorem cond14_12_2_def (σ σ' β β' κ : ℝ) :
    Cond14_12_2 σ σ' β β' κ ↔
      0 < σ' ∧ σ' < σ ∧ 0 < |κ| ∧
        |κ| < Real.sqrt (σ' / σ) * Real.exp (-((β - β') ^ 2 / (4 * (σ - σ')))) :=
  Iff.rfl

/-- Every tuple satisfying `Cond11_12_7` also satisfies `Cond15_3`. -/
theorem Cond11_12_7.cond15_3 {σ σ' β β' κ : ℝ} (h : Cond11_12_7 σ σ' β β' κ) :
    Cond15_3 σ σ' β β' κ := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.le⟩
  rw [h.2.2]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos h.1 (h.1.trans h.2.1))) (Real.exp_pos _)

/-- Every tuple satisfying `Cond14_12_2` also satisfies `Cond15_3`. -/
theorem Cond14_12_2.cond15_3 {σ σ' β β' κ : ℝ} (h : Cond14_12_2 σ σ' β β' κ) :
    Cond15_3 σ σ' β β' κ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩

/-- Definition 2.1 (`\ref{de1}`): a probability distribution `μ` on `ℝ × ZMod 2` belongs to the
class `Θ` if `charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l` for parameters satisfying
`σ ≥ 0`, `σ' ≥ 0`, and either `Cond15_3` or `Cond15_4`. -/
def InTheta (μ : Measure (ℝ × ZMod 2)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ (σ σ' β β' κ : ℝ), 0 ≤ σ ∧ 0 ≤ σ' ∧
      (Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ) ∧
      ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l

/-- Definitional unfolding of `InTheta`. -/
theorem inTheta_def (μ : Measure (ℝ × ZMod 2)) :
    InTheta μ ↔
      IsProbabilityMeasure μ ∧
        ∃ (σ σ' β β' κ : ℝ), 0 ≤ σ ∧ 0 ≤ σ' ∧
          (Cond15_3 σ σ' β β' κ ∨ Cond15_4 σ σ' β β' κ) ∧
          ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l :=
  Iff.rfl

/-- Infinite divisibility within the semigroup `Θ` (where the `n`-th convolution roots `μₙ` are
required to lie in `Θ`). -/
def IsInfinitelyDivisibleInTheta (μ : Measure (ℝ × ZMod 2)) : Prop :=
  InTheta μ ∧
    ∀ n : ℕ, 0 < n →
      ∃ (μₙ : Measure (ℝ × ZMod 2)) (xₙ : ℝ × ZMod 2),
        InTheta μₙ ∧ μ = μₙ.convolutionPower n ∗ Measure.dirac xₙ

/-- Definitional unfolding of `IsInfinitelyDivisibleInTheta`. -/
theorem isInfinitelyDivisibleInTheta_def (μ : Measure (ℝ × ZMod 2)) :
    IsInfinitelyDivisibleInTheta μ ↔
      InTheta μ ∧
        ∀ n : ℕ, 0 < n →
          ∃ (μₙ : Measure (ℝ × ZMod 2)) (xₙ : ℝ × ZMod 2),
            InTheta μₙ ∧ μ = μₙ.convolutionPower n ∗ Measure.dirac xₙ :=
  Iff.rfl

/-- Equation (14.12.1): characteristic function of a probability distribution on `ℤ(2)` embedded
into `ℝ × ZMod 2`. -/
theorem charFunRZ2_map_embedZ2 (ω : Measure (ZMod 2)) [IsProbabilityMeasure ω]
    (s : ℝ) (l : ZMod 2) :
    charFunRZ2 (ω.map embedZ2) s l =
      if l = 0 then 1 else (((ω {0}).toReal - (ω {1}).toReal : ℝ) : ℂ) := by
  rw [charFunRZ2, integral_map (by unfold embedZ2; fun_prop)
    (aestronglyMeasurable_charVal_left _ (s, l))]
  rw [integral_fintype (Integrable.of_finite)]
  have huniv_fin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv_fin, Finset.sum_pair (by decide)]
  simp only [embedZ2, charVal, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, measureReal_def, Complex.real_smul]
  rcases zmod2_cases l with rfl | rfl
  · simp only [z2Sign_zero_right, mul_one, ↓reduceIte, ← Complex.ofReal_add]
    have huniv : ({0} : Set (ZMod 2)) ∪ {1} = Set.univ := by
      ext k; rcases zmod2_cases k with rfl | rfl <;> simp
    have h1 : ω ({0} ∪ {1}) = 1 := by rw [huniv, measure_univ]
    rw [measure_union (by simp) MeasurableSet.of_discrete] at h1
    have hreal := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top ω _) (measure_ne_top ω _),
      ENNReal.toReal_one] at hreal
    rw [hreal, Complex.ofReal_one]
  · simp only [z2Sign_one_right, ↓reduceIte, one_ne_zero, mul_one, mul_neg_one,
      Complex.ofReal_sub]
    ring

/-- Characterization of `IsGaussianConvZ2` via `thetaCharFun` with equal parameters
`σ = σ'` and `β = β'`. -/
theorem isGaussianConvZ2_iff (μ : Measure (ℝ × ZMod 2)) :
    IsGaussianConvZ2 μ ↔
      IsProbabilityMeasure μ ∧
        ∃ (σ β κ : ℝ), 0 ≤ σ ∧ |κ| ≤ 1 ∧
          ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ β β κ s l := by
  constructor
  · rintro ⟨β, σ, hσ, ω, hω, rfl⟩
    refine ⟨inferInstance, σ, β, (ω {0}).toReal - (ω {1}).toReal, hσ, ?_, ?_⟩
    · have huniv : ({0} : Set (ZMod 2)) ∪ {1} = Set.univ := by
        ext k; rcases zmod2_cases k with rfl | rfl <;> simp
      have h1 : ω ({0} ∪ {1}) = 1 := by rw [huniv, measure_univ]
      rw [measure_union (by simp) MeasurableSet.of_discrete] at h1
      have hsum := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (measure_ne_top ω _) (measure_ne_top ω _),
        ENNReal.toReal_one] at hsum
      have h0nn : 0 ≤ (ω {0}).toReal := ENNReal.toReal_nonneg
      have h1nn : 0 ≤ (ω {1}).toReal := ENNReal.toReal_nonneg
      rw [abs_le]
      constructor <;> linarith
    · intro s l
      rw [charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ s l, charFunRZ2_map_embedZ2 ω s l]
      rcases zmod2_cases l with rfl | rfl
      · simp [thetaCharFun]
      · simp [thetaCharFun, mul_comm]
  · rintro ⟨hμ, σ, β, κ, hσ, hκ, hcf⟩
    rw [abs_le] at hκ
    set a : ℝ := (1 + κ) / 2
    set b : ℝ := (1 - κ) / 2
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    set ω : Measure (ZMod 2) :=
      (ENNReal.ofReal a • Measure.dirac 0) + (ENNReal.ofReal b • Measure.dirac 1)
    have hω_prob : IsProbabilityMeasure ω := by
      refine ⟨?_⟩
      simp only [ω, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_add ha hb]
      have hab : a + b = 1 := by dsimp [a, b]; ring
      rw [hab, ENNReal.ofReal_one]
    refine ⟨β, σ, hσ, ω, hω_prob, ext_of_charFunRZ2 fun s l ↦ ?_⟩
    rw [hcf s l, charFunRZ2_conv, charFunRZ2_gaussianEmbedded β hσ s l,
      charFunRZ2_map_embedZ2 ω s l]
    have hω0 : (ω {0}).toReal = a := by
      simp [ω, ENNReal.toReal_ofReal ha]
    have hω1 : (ω {1}).toReal = b := by
      simp [ω, ENNReal.toReal_ofReal hb]
    have hdiff : (ω {0}).toReal - (ω {1}).toReal = κ := by
      rw [hω0, hω1]; dsimp [a, b]; ring
    rw [hdiff]
    rcases zmod2_cases l with rfl | rfl
    · simp [thetaCharFun]
    · simp [thetaCharFun, mul_comm]

/-- Every distribution in `Γ(ℝ) * M¹(ℤ(2))` belongs to `Θ`. -/
theorem IsGaussianConvZ2.inTheta {μ : Measure (ℝ × ZMod 2)} (hμ : IsGaussianConvZ2 μ) :
    InTheta μ := by
  obtain ⟨hprob, σ, β, κ, hσ, hκ, hcf⟩ := (isGaussianConvZ2_iff μ).mp hμ
  exact ⟨hprob, σ, σ, β, β, κ, hσ, hσ, Or.inr ⟨rfl, rfl, hκ⟩, hcf⟩

end Papers.arxiv_2312_08637
