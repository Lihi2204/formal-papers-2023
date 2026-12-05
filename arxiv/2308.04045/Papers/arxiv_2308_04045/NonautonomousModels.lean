module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Froyland, Dimitrios Giannakis, Edoardo
   Luna, Joanna Slawinska, "Revealing trends and persistent cycles of non-autonomous systems
   with operator-theoretic techniques: Applications to past and present climate dynamics",
   arXiv:2308.04045 (v1), https://arxiv.org/abs/2308.04045. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.Floor

/-!
# Non-Autonomous Idealized Dynamical Models M, A, F, and F'

Formalization of the four idealized non-autonomous models of Froyland, Giannakis, Luna, and
Slawinska (`arXiv:2308.04045v1`) on cylinder, interval, and torus phase spaces:
1. **Circle cosine lifts** (`cosCircle`, `cosUnitCircle`): periodic lifts of `Real.cos` and
   `fun θ ↦ Real.cos (2 * Real.pi * θ)` to `AddCircle (2 * Real.pi)` and `AddCircle (1 : ℝ)`.
2. **Models M & A** (`modelMMap`, `modelMVectorField`, `modelMObs`, `modelAObs`): cylinder
   dynamics with time-dependent drift `d(t)`, iterate trajectories, and linear-drift `d(t) = t/10`.
3. **Model F** (`fDelta`, `fDeltaIcc`, `unitIccMeasure`, `switchingWeight`, `modelFMap`,
   `modelFObs`): Lebesgue measure preservation of `fDelta`/`fDeltaIcc`, exact switching probability
   `δ` between `[0, 1/2]` and `[1/2, 1]` for `0 ≤ δ ≤ 1/2`, properties of `switchingWeight`, and
   skew-product invariance of `unitIccMeasure.prod AddCircle.haarAddCircle` under `modelFMap`.
4. **Model F'** (`modelFPrimeMap`, `modelFPrimeObs`): autonomous coexisting-frequency extension on
   `[0, 1] × AddCircle 1 × AddCircle 1`, product measure preservation, and Koopman eigenfunctions.
5. **Intended-domain witness** (`intendedDomain_models_witness`): instantiation at `δ = 7.5e-4`,
   `c = 40`, `α₁ = 2π/40`, `α₂ = 2π/97.3537`, and `d(t) = t/10`, `α = 1/10`, `a = 1`, `τ = 100`.

## Main declarations

- `cosCircle`, `cosUnitCircle`, `modelMMap`, `modelMVectorField`, `modelMObs`, `modelAObs`,
  `iterate_modelMMap`, `iterate_modelMMap_linearDrift`.
- `fDelta`, `fDeltaIcc`, `unitIccMeasure`, `measurePreserving_fDelta`,
  `measurePreserving_fDeltaIcc`, `condProb_switch_left_to_right`, `condProb_switch_right_to_left`,
  `totalSwitchProb_fDelta`, `volume_Icc_left_inter_preimage_fDelta_Icc_left`,
  `volume_Icc_right_inter_preimage_fDelta_Icc_right`.
- `switchingWeight`, `modelFMap`, `modelFObs`, `measurePreserving_modelFMap`.
- `modelFPrimeMap`, `modelFPrimeObs`, `measurePreserving_modelFPrimeMap`,
  `isKoopmanEigenfunction_modelFPrimeMap_fst`, `isKoopmanEigenfunction_modelFPrimeMap_snd`,
  `isKoopmanEigenfunction_modelFPrimeMap_combo`.
- `intendedDomain_models_witness`.

## Source correspondence (`main.tex`)

- Model M & Model A (`\eqref{Tdefn}`, lines 105–139; Fig. 2): `modelMMap`, `modelMVectorField`,
  `modelMObs`, `modelAObs`, `iterate_modelMMap`, `iterate_modelMMap_linearDrift`.
- Model F (`\label{sec:modelswitch}`, `\eqref{Tdefn3}`, lines 141–167; Fig. 6): `fDelta`,
  `fDeltaIcc`, `unitIccMeasure`, `measurePreserving_fDelta`, `measurePreserving_fDeltaIcc`,
  `volume_Icc_left_inter_preimage_fDelta_Icc_right`,
  `volume_Icc_right_inter_preimage_fDelta_Icc_left`,
  `volume_Icc_left_inter_preimage_fDelta_Icc_left`,
  `volume_Icc_right_inter_preimage_fDelta_Icc_right`, `switchingWeight`, `modelFMap`, `modelFObs`,
  `measurePreserving_modelFMap`.
- Model F' (`\eqref{Tdefn3a}`, `\eqref{nonstationaryobs}`, lines 387, 478, 494–508):
  `modelFPrimeMap`, `modelFPrimeObs`, `measurePreserving_modelFPrimeMap`,
  `isKoopmanEigenfunction_modelFPrimeMap_fst`, `isKoopmanEigenfunction_modelFPrimeMap_snd`,
  `isKoopmanEigenfunction_modelFPrimeMap_combo`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2308_04045

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOnePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Circle cosine lifts -/

section CircleCosine

/-- Unit periodicity of `fun θ : ℝ ↦ Real.cos (2 * Real.pi * θ)`. -/
private lemma periodic_cos_two_pi_mul :
    Function.Periodic (fun θ : ℝ ↦ Real.cos (2 * Real.pi * θ)) 1 := fun θ ↦ by
  dsimp only; rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- Continuous periodic lift of `Real.cos` to `AddCircle (2 * Real.pi)`. -/
noncomputable def cosCircle : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift
lemma cosCircle_def : cosCircle = Real.cos_periodic.lift := by rfl
@[simp, grind =] lemma cosCircle_coe (θ : ℝ) :
    cosCircle (θ : AddCircle (2 * Real.pi)) = Real.cos θ := by rfl
/-- Continuity of `cosCircle` on `AddCircle (2 * Real.pi)`. -/
@[continuity, fun_prop] theorem continuous_cosCircle : Continuous cosCircle :=
  Real.continuous_cos.quotient_liftOn' _
/-- Borel measurability of `cosCircle` on `AddCircle (2 * Real.pi)`. -/
@[fun_prop] theorem measurable_cosCircle : Measurable cosCircle :=
  continuous_cosCircle.measurable

@[simp] lemma cosCircle_zero : cosCircle 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, cosCircle_coe, Real.cos_zero]

@[simp] lemma cosCircle_neg (θ : AddCircle (2 * Real.pi)) : cosCircle (-θ) = cosCircle θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H θ => rw [← AddCircle.coe_neg, cosCircle_coe, cosCircle_coe, Real.cos_neg]

lemma abs_cosCircle_le_one (θ : AddCircle (2 * Real.pi)) : |cosCircle θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H θ => rw [cosCircle_coe]; exact Real.abs_cos_le_one θ

lemma neg_one_le_cosCircle (θ : AddCircle (2 * Real.pi)) : -1 ≤ cosCircle θ :=
  (abs_le.mp (abs_cosCircle_le_one θ)).1

lemma cosCircle_le_one (θ : AddCircle (2 * Real.pi)) : cosCircle θ ≤ 1 :=
  (abs_le.mp (abs_cosCircle_le_one θ)).2

/-- Continuous periodic lift of `fun θ ↦ Real.cos (2 * Real.pi * θ)` to `AddCircle (1 : ℝ)`. -/
noncomputable def cosUnitCircle : AddCircle (1 : ℝ) → ℝ := periodic_cos_two_pi_mul.lift
lemma cosUnitCircle_def (h : Function.Periodic (fun θ : ℝ ↦ Real.cos (2 * Real.pi * θ)) 1) :
    cosUnitCircle = h.lift := by rfl
@[simp, grind =] lemma cosUnitCircle_coe (θ : ℝ) :
    cosUnitCircle (θ : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * θ) := by rfl
/-- Continuity of `cosUnitCircle` on `AddCircle (1 : ℝ)`. -/
@[continuity, fun_prop] theorem continuous_cosUnitCircle : Continuous cosUnitCircle :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).quotient_liftOn' _
/-- Borel measurability of `cosUnitCircle` on `AddCircle (1 : ℝ)`. -/
@[fun_prop] theorem measurable_cosUnitCircle : Measurable cosUnitCircle :=
  continuous_cosUnitCircle.measurable

@[simp] lemma cosUnitCircle_zero : cosUnitCircle 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, cosUnitCircle_coe, mul_zero, Real.cos_zero]

@[simp] lemma cosUnitCircle_neg (θ : AddCircle (1 : ℝ)) : cosUnitCircle (-θ) = cosUnitCircle θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H θ => rw [← AddCircle.coe_neg, cosUnitCircle_coe, cosUnitCircle_coe, mul_neg, Real.cos_neg]

lemma abs_cosUnitCircle_le_one (θ : AddCircle (1 : ℝ)) : |cosUnitCircle θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H θ => rw [cosUnitCircle_coe]; exact Real.abs_cos_le_one (2 * Real.pi * θ)

lemma neg_one_le_cosUnitCircle (θ : AddCircle (1 : ℝ)) : -1 ≤ cosUnitCircle θ :=
  (abs_le.mp (abs_cosUnitCircle_le_one θ)).1

lemma cosUnitCircle_le_one (θ : AddCircle (1 : ℝ)) : cosUnitCircle θ ≤ 1 :=
  (abs_le.mp (abs_cosUnitCircle_le_one θ)).2

/-- `cosUnitCircle θ` equals `(fourier 1 θ).re` on `AddCircle (1 : ℝ)`. -/
theorem cosUnitCircle_eq_fourier_one_re (θ : AddCircle (1 : ℝ)) :
    cosUnitCircle θ = (fourier 1 θ).re := by
  induction θ using QuotientAddGroup.induction_on with
  | H θ =>
    rw [cosUnitCircle_coe, fourier_coe_apply]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ↑(1 : ℤ) * ↑θ / ↑(1 : ℝ) =
        ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]

end CircleCosine

/-! ### 2. Model M and Model A: cylindrical dynamics with axial drift -/

section ModelsMAndA

/-- Discrete-time dynamics `T(t, x, θ) = (t + 1, x + d(t), θ + α)` on
`ℝ × ℝ × AddCircle (2 * Real.pi)` for Models M and A. -/
noncomputable def modelMMap (d : ℝ → ℝ) (α : ℝ) :
    ℝ × ℝ × AddCircle (2 * Real.pi) → ℝ × ℝ × AddCircle (2 * Real.pi) :=
  fun p ↦ (p.1 + 1, p.2.1 + d p.1, p.2.2 + (α : AddCircle (2 * Real.pi)))

lemma modelMMap_def (d : ℝ → ℝ) (α : ℝ) : modelMMap d α =
    fun p ↦ (p.1 + 1, p.2.1 + d p.1, p.2.2 + (α : AddCircle (2 * Real.pi))) := by rfl

@[simp, grind =] lemma modelMMap_apply (d : ℝ → ℝ) (α t x : ℝ) (θ : AddCircle (2 * Real.pi)) :
    modelMMap d α (t, x, θ) = (t + 1, x + d t, θ + (α : AddCircle (2 * Real.pi))) := by rfl

/-- Continuity of `modelMMap d α` when `d` is continuous. -/
@[continuity, fun_prop] theorem continuous_modelMMap {d : ℝ → ℝ} (hd : Continuous d) (α : ℝ) :
    Continuous (modelMMap d α) :=
  (continuous_fst.add continuous_const).prodMk <|
    ((continuous_fst.comp continuous_snd).add (hd.comp continuous_fst)).prodMk <|
      (continuous_snd.comp continuous_snd).add continuous_const

/-- Borel measurability of `modelMMap d α` when `d` is measurable. -/
@[fun_prop] theorem measurable_modelMMap {d : ℝ → ℝ} (hd : Measurable d) (α : ℝ) :
    Measurable (modelMMap d α) :=
  (measurable_fst.add_const 1).prodMk <|
    ((measurable_fst.comp measurable_snd).add (hd.comp measurable_fst)).prodMk <|
      (measurable_snd.comp measurable_snd).add_const _

/-- Forward invariance of nonnegative time `t ≥ 0` under `modelMMap`. -/
theorem modelMMap_fst_nonneg {d : ℝ → ℝ} {α t x : ℝ} {θ : AddCircle (2 * Real.pi)}
    (ht : 0 ≤ t) : 0 ≤ (modelMMap d α (t, x, θ)).1 := by rw [modelMMap_apply]; linarith

/-- Continuous-time vector field `F(t, x, θ) = (1, d(t), α)` associated with Models M and A. -/
def modelMVectorField (d : ℝ → ℝ) (α : ℝ) : ℝ × ℝ × AddCircle (2 * Real.pi) → ℝ × ℝ × ℝ :=
  fun p ↦ (1, d p.1, α)
lemma modelMVectorField_def (d : ℝ → ℝ) (α : ℝ) :
    modelMVectorField d α = fun p ↦ (1, d p.1, α) := by rfl
@[simp, grind =] lemma modelMVectorField_apply (d : ℝ → ℝ) (α t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) : modelMVectorField d α (t, x, θ) = (1, d t, α) := by rfl

/-- Observation function `h(x, θ) = x + cos θ` for Model M (drift in the mean). -/
noncomputable def modelMObs (p : ℝ × AddCircle (2 * Real.pi)) : ℝ := p.1 + cosCircle p.2
lemma modelMObs_def : modelMObs = fun p ↦ p.1 + cosCircle p.2 := by rfl
@[simp, grind =] lemma modelMObs_apply (x : ℝ) (θ : AddCircle (2 * Real.pi)) :
    modelMObs (x, θ) = x + cosCircle θ := by rfl
/-- Continuity of the Model M observation function `modelMObs`. -/
@[continuity, fun_prop] theorem continuous_modelMObs : Continuous modelMObs :=
  continuous_fst.add (continuous_cosCircle.comp continuous_snd)
/-- Borel measurability of the Model M observation function `modelMObs`. -/
@[fun_prop] theorem measurable_modelMObs : Measurable modelMObs := continuous_modelMObs.measurable

/-- Observation function `h(x, θ) = (a + x) * cos θ` for Model A (drift in amplitude). -/
noncomputable def modelAObs (a : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) : ℝ :=
  (a + p.1) * cosCircle p.2
lemma modelAObs_def (a : ℝ) : modelAObs a = fun p ↦ (a + p.1) * cosCircle p.2 := by rfl
@[simp, grind =] lemma modelAObs_apply (a x : ℝ) (θ : AddCircle (2 * Real.pi)) :
    modelAObs a (x, θ) = (a + x) * cosCircle θ := by rfl
/-- Continuity of the Model A observation function `modelAObs a`. -/
@[continuity, fun_prop] theorem continuous_modelAObs (a : ℝ) : Continuous (modelAObs a) :=
  (continuous_const.add continuous_fst).mul (continuous_cosCircle.comp continuous_snd)
/-- Borel measurability of the Model A observation function `modelAObs a`. -/
@[fun_prop] theorem measurable_modelAObs (a : ℝ) : Measurable (modelAObs a) :=
  (continuous_modelAObs a).measurable

/-- Exact closed-form `n`-step trajectory of `modelMMap`. -/
theorem iterate_modelMMap (d : ℝ → ℝ) (α : ℝ) (n : ℕ) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    (modelMMap d α)^[n] (t, x, θ) = (t + n, x + ∑ k ∈ Finset.range n, d (t + k),
      θ + ((n * α : ℝ) : AddCircle (2 * Real.pi))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, modelMMap_apply]
    refine Prod.ext (by push_cast; ring) (Prod.ext (by rw [Finset.sum_range_succ]; ring) ?_)
    dsimp only; rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring

/-- Exact `n`-step observation series along a trajectory of Model M. -/
theorem modelMObs_iterate (d : ℝ → ℝ) (α : ℝ) (n : ℕ) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    modelMObs ((modelMMap d α)^[n] (t, x, θ)).2 = x + ∑ k ∈ Finset.range n, d (t + k) +
      cosCircle (θ + ((n * α : ℝ) : AddCircle (2 * Real.pi))) := by
  rw [iterate_modelMMap, modelMObs_apply]

/-- Exact `n`-step observation series along a trajectory of Model A. -/
theorem modelAObs_iterate (a : ℝ) (d : ℝ → ℝ) (α : ℝ) (n : ℕ) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    modelAObs a ((modelMMap d α)^[n] (t, x, θ)).2 =
      (a + (x + ∑ k ∈ Finset.range n, d (t + k))) *
        cosCircle (θ + ((n * α : ℝ) : AddCircle (2 * Real.pi))) := by
  rw [iterate_modelMMap, modelAObs_apply]

private lemma sum_range_div_ten (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) / 10 = (n : ℝ) * ((n : ℝ) - 1) / 20 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_add_div_ten (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (t + k) / 10 = (n : ℝ) * t / 10 + (n : ℝ) * ((n : ℝ) - 1) / 20 := by
  simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_div_ten]; ring

/-- Exact `n`-step trajectory of Model M / A under linear drift `d(t) = t / 10`. -/
theorem iterate_modelMMap_linearDrift (α : ℝ) (n : ℕ) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    (modelMMap (fun s ↦ s / 10) α)^[n] (t, x, θ) =
      (t + n, x + n * t / 10 + n * (n - 1) / 20,
        θ + ((n * α : ℝ) : AddCircle (2 * Real.pi))) := by
  rw [iterate_modelMMap, sum_range_add_div_ten, add_assoc]

/-- Exact `n`-step Model M time series under linear drift `d(t) = t / 10` starting at `t = 0`. -/
theorem modelMObs_iterate_linearDrift (α : ℝ) (n : ℕ) (x θ₀ : ℝ) :
    modelMObs ((modelMMap (fun s ↦ s / 10) α)^[n] (0, x, (θ₀ : AddCircle (2 * Real.pi)))).2 =
      x + n * (n - 1) / 20 + Real.cos (θ₀ + n * α) := by
  rw [iterate_modelMMap_linearDrift, zero_add, mul_zero, zero_div, add_zero, modelMObs_apply,
    ← AddCircle.coe_add, cosCircle_coe]

/-- Exact `n`-step Model A time series under linear drift `d(t) = t / 10` starting at `t = 0`. -/
theorem modelAObs_iterate_linearDrift (a α : ℝ) (n : ℕ) (x θ₀ : ℝ) :
    modelAObs a ((modelMMap (fun s ↦ s / 10) α)^[n] (0, x, (θ₀ : AddCircle (2 * Real.pi)))).2 =
      (a + x + n * (n - 1) / 20) * Real.cos (θ₀ + n * α) := by
  rw [iterate_modelMMap_linearDrift, zero_add, mul_zero, zero_div, add_zero, modelAObs_apply,
    ← AddCircle.coe_add, cosCircle_coe, add_assoc]

end ModelsMAndA

/-! ### 3. Model F: regime-switching interval dynamics and measure preservation -/

section RegimeMap

/-- Piecewise expanding frequency-regime map `f_δ` on `[0, 1]`, extended by `0` outside `[0, 1]`. -/
noncomputable def fDelta (δ x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 / 4 then 2 * x
  else if 1 / 4 ≤ x ∧ x < 3 / 4 then Int.fract (δ + 2 * (x - 1 / 4))
  else if 3 / 4 ≤ x ∧ x ≤ 1 then 1 / 2 + 2 * (x - 3 / 4)
  else 0

lemma fDelta_def (δ x : ℝ) :
    fDelta δ x =
      if 0 ≤ x ∧ x < 1 / 4 then 2 * x
      else if 1 / 4 ≤ x ∧ x < 3 / 4 then Int.fract (δ + 2 * (x - 1 / 4))
      else if 3 / 4 ≤ x ∧ x ≤ 1 then 1 / 2 + 2 * (x - 3 / 4)
      else 0 := by rfl

lemma fDelta_of_mem_Ico_left {δ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 4) :
    fDelta δ x = 2 * x := by
  rw [fDelta_def, ite_eq_left_iff]; exact fun h ↦ (h ⟨hx0, hx1⟩).elim

lemma fDelta_of_mem_Ico_mid {δ x : ℝ} (hx0 : 1 / 4 ≤ x) (hx1 : x < 3 / 4) :
    fDelta δ x = Int.fract (δ + 2 * (x - 1 / 4)) := by
  rw [fDelta_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]), ite_eq_left_iff]
  exact fun h ↦ (h ⟨hx0, hx1⟩).elim

lemma fDelta_of_mem_Icc_right {δ x : ℝ} (hx0 : 3 / 4 ≤ x) (hx1 : x ≤ 1) :
    fDelta δ x = 1 / 2 + 2 * (x - 3 / 4) := by
  rw [fDelta_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
    ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]), ite_eq_left_iff]
  exact fun h ↦ (h ⟨hx0, hx1⟩).elim

lemma fDelta_of_notMem_Icc {δ x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    fDelta δ x = 0 := by
  rw [fDelta_def,
    ite_eq_right_iff.mpr (fun h ↦ (hx ⟨h.1, h.2.le.trans (by norm_num)⟩).elim),
    ite_eq_right_iff.mpr
      (fun h ↦ (hx ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans h.1, h.2.le.trans (by norm_num)⟩).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hx ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans h.1, h.2⟩).elim)]

/-- `fDelta δ` maps `[0, 1]` into `[0, 1]` for every `δ : ℝ`. -/
theorem fDelta_mapsTo_Icc (δ : ℝ) : Set.MapsTo (fDelta δ) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  rcases lt_or_ge x (1 / 4) with hx1 | hx1
  · rw [fDelta_of_mem_Ico_left hx.1 hx1]; exact ⟨by linarith [hx.1], by linarith⟩
  · rcases lt_or_ge x (3 / 4) with hx2 | hx2
    · rw [fDelta_of_mem_Ico_mid hx1 hx2]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [fDelta_of_mem_Icc_right hx2 hx.2]; exact ⟨by linarith, by linarith [hx.2]⟩

/-- Restriction of `fDelta δ` to `Set.Icc (0 : ℝ) 1`. -/
noncomputable def fDeltaIcc (δ : ℝ) : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  (fDelta_mapsTo_Icc δ).restrict (fDelta δ) (Set.Icc 0 1) (Set.Icc 0 1)

lemma fDeltaIcc_def (δ : ℝ) :
    fDeltaIcc δ = (fDelta_mapsTo_Icc δ).restrict (fDelta δ) (Set.Icc 0 1) (Set.Icc 0 1) := by rfl

@[simp, grind =]
lemma coe_fDeltaIcc (δ : ℝ) (x : Set.Icc (0 : ℝ) 1) : (fDeltaIcc δ x : ℝ) = fDelta δ x := by rfl

/-- Canonical Lebesgue probability measure on the unit interval `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIccMeasure : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume

lemma unitIccMeasure_def : unitIccMeasure = Measure.comap Subtype.val volume := by rfl

lemma unitIccMeasure_eq_volume : unitIccMeasure = (volume : Measure unitInterval) := by rfl

lemma unitIccMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIccMeasure s = volume (Subtype.val '' s) :=
  unitInterval.measurableEmbedding_coe.comap_apply volume s

/-- `unitIccMeasure` is a probability measure on `Set.Icc (0 : ℝ) 1`. -/
instance instIsProbabilityMeasureUnitIccMeasure : IsProbabilityMeasure unitIccMeasure :=
  ⟨by rw [unitIccMeasure_eq_volume, measure_univ]⟩

/-- `fDelta δ` is Borel measurable on `ℝ` for every `δ : ℝ`. -/
@[fun_prop]
theorem measurable_fDelta (δ : ℝ) : Measurable (fDelta δ) := by
  have heq : fDelta δ = fun x : ℝ ↦
      if 0 ≤ x ∧ x < 1 / 4 then 2 * x
      else if 1 / 4 ≤ x ∧ x < 3 / 4 then Int.fract (δ + 2 * (x - 1 / 4))
      else if 3 / 4 ≤ x ∧ x ≤ 1 then 1 / 2 + 2 * (x - 3 / 4)
      else 0 := funext fun x ↦ fDelta_def δ x
  rw [heq]
  have hm1 : Measurable (fun x : ℝ ↦ 2 * x) := measurable_const.mul measurable_id
  have hm2 : Measurable (fun x : ℝ ↦ Int.fract (δ + 2 * (x - 1 / 4))) :=
    Measurable.fract (measurable_const.add (measurable_const.mul (measurable_id.sub_const _)))
  have hm3 : Measurable (fun x : ℝ ↦ 1 / 2 + 2 * (x - 3 / 4)) :=
    measurable_const.add (measurable_const.mul (measurable_id.sub_const _))
  exact Measurable.ite measurableSet_Ico hm1
    (Measurable.ite measurableSet_Ico hm2 (Measurable.ite measurableSet_Icc hm3 measurable_const))

/-- Borel measurability of the restricted regime map `fDeltaIcc δ` on `[0, 1]`. -/
@[fun_prop]
theorem measurable_fDeltaIcc (δ : ℝ) : Measurable (fDeltaIcc δ) :=
  ((measurable_fDelta δ).comp measurable_subtype_coe).subtype_mk

private lemma volume_preimage_two_mul_add (c : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    volume ((fun x : ℝ ↦ 2 * x + c) ⁻¹' s) = ENNReal.ofReal (1 / 2) * volume s := by
  have heq : (fun x : ℝ ↦ 2 * x + c) ⁻¹' s = (2 * ·) ⁻¹' ((· + c) ⁻¹' s) := rfl
  rw [heq, Real.volume_preimage_mul_left two_ne_zero,
    (measurePreserving_add_right volume c).measure_preimage hs.nullMeasurableSet]
  norm_num

private lemma fract_shift_add_mul_left {δ y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1 - Int.fract δ) :
    Int.fract (δ + y) = Int.fract δ + y := by
  have hδ : δ = ↑⌊δ⌋ + Int.fract δ := (Int.floor_add_fract δ).symm
  conv_lhs => rw [hδ, add_assoc, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg δ], by linarith⟩

private lemma fract_shift_add_mul_right {δ y : ℝ} (hy0 : 1 - Int.fract δ ≤ y) (hy1 : y < 1) :
    Int.fract (δ + y) = Int.fract δ + y - 1 := by
  have hδ : δ = ↑⌊δ⌋ + Int.fract δ := (Int.floor_add_fract δ).symm
  conv_lhs => rw [hδ, add_assoc, Int.fract_intCast_add]
  have hsub : Int.fract δ + y = ((1 : ℤ) : ℝ) + (Int.fract δ + y - 1) := by push_cast; ring
  conv_lhs => rw [hsub, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith [hy0], by linarith [hy1, Int.fract_lt_one δ]⟩

private lemma volume_inter_Ico_split (s : Set ℝ) (hs : MeasurableSet s) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    volume (s ∩ Ico a b) + volume (s ∩ Ico b c) = volume (s ∩ Ico a c) := by
  have hdisj : Disjoint (s ∩ Ico a b) (s ∩ Ico b c) :=
    disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ not_le_of_gt hx1.2 hx2.1
  rw [← measure_union hdisj (hs.inter measurableSet_Ico), ← inter_union_distrib_left,
    Ico_union_Ico_eq_Ico hab hbc]

/-- **Lebesgue invariance of Model F's regime map**: `fDelta δ` preserves
`volume.restrict (Set.Icc 0 1)` for every `δ : ℝ`. -/
theorem measurePreserving_fDelta (δ : ℝ) :
    MeasurePreserving (fDelta δ)
      (volume.restrict (Set.Icc 0 1)) (volume.restrict (Set.Icc 0 1)) := by
  have hm := measurable_fDelta δ
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs]
  set r := Int.fract δ
  have hr0 : 0 ≤ r := Int.fract_nonneg δ
  have hr1 : r < 1 := Int.fract_lt_one δ
  let x₀ : ℝ := 1 / 4 + (1 - r) / 2
  have hpart : fDelta δ ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (fDelta δ ⁻¹' s ∩ Ico 0 (1 / 4)) ∪ (fDelta δ ⁻¹' s ∩ Ico (1 / 4) x₀) ∪
        (fDelta δ ⁻¹' s ∩ Ico x₀ (3 / 4)) ∪ (fDelta δ ⁻¹' s ∩ Icc (3 / 4) 1) := by
    rw [show Set.Icc (0 : ℝ) 1 = Ico 0 (1 / 4) ∪ (Ico (1 / 4) x₀ ∪ Ico x₀ (3 / 4)) ∪ Icc (3 / 4) 1
      by rw [Ico_union_Ico_eq_Ico (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith),
        Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
        Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
    ext x; simp only [mem_inter_iff, mem_union]; tauto
  have h1 : fDelta δ ⁻¹' s ∩ Ico 0 (1 / 4) = (fun x ↦ 2 * x + 0) ⁻¹' (s ∩ Ico 0 (1 / 2)) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico, add_zero]
    refine ⟨fun ⟨hfx, hx0, hx1⟩ ↦ ⟨by rwa [fDelta_of_mem_Ico_left hx0 hx1] at hfx,
      by linarith, by linarith⟩, fun ⟨h2x, h0, h1⟩ ↦ ?_⟩
    rw [fDelta_of_mem_Ico_left (by linarith) (by linarith)]; exact ⟨h2x, by linarith, by linarith⟩
  have h2 : fDelta δ ⁻¹' s ∩ Ico (1 / 4) x₀ =
      (fun x ↦ 2 * x + (r - 1 / 2)) ⁻¹' (s ∩ Ico r 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    refine ⟨fun ⟨hfx, hx0, hx1⟩ ↦ ?_, fun ⟨h2x, h0, h1⟩ ↦ ?_⟩
    · rw [fDelta_of_mem_Ico_mid hx0 (by dsimp [x₀] at hx1; linarith),
        fract_shift_add_mul_left (by linarith) (by dsimp [x₀] at hx1; linarith)] at hfx
      exact ⟨by convert hfx using 1; ring, by linarith, by dsimp [x₀] at hx1; linarith⟩
    · rw [fDelta_of_mem_Ico_mid (by linarith) (by linarith),
        fract_shift_add_mul_left (by linarith) (by linarith)]
      exact ⟨by convert h2x using 1; ring, by linarith, by dsimp [x₀]; linarith⟩
  have h3 : fDelta δ ⁻¹' s ∩ Ico x₀ (3 / 4) =
      (fun x ↦ 2 * x + (r - 3 / 2)) ⁻¹' (s ∩ Ico 0 r) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    refine ⟨fun ⟨hfx, hx0, hx1⟩ ↦ ?_, fun ⟨h2x, h0, h1⟩ ↦ ?_⟩
    · rw [fDelta_of_mem_Ico_mid (by dsimp [x₀] at hx0; linarith) hx1,
        fract_shift_add_mul_right (by dsimp [x₀] at hx0; linarith) (by linarith)] at hfx
      exact ⟨by convert hfx using 1; ring, by dsimp [x₀] at hx0; linarith, by linarith⟩
    · rw [fDelta_of_mem_Ico_mid (by linarith) (by linarith),
        fract_shift_add_mul_right (by linarith) (by linarith)]
      exact ⟨by convert h2x using 1; ring, by dsimp [x₀]; linarith, by linarith⟩
  have h4 : fDelta δ ⁻¹' s ∩ Icc (3 / 4) 1 =
      (fun x ↦ 2 * x + (-1)) ⁻¹' (s ∩ Icc (1 / 2) 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    refine ⟨fun ⟨hfx, hx0, hx1⟩ ↦ ?_, fun ⟨h2x, h0, h1⟩ ↦ ?_⟩
    · rw [fDelta_of_mem_Icc_right hx0 hx1] at hfx
      exact ⟨by convert hfx using 1; ring, by linarith, by linarith⟩
    · rw [fDelta_of_mem_Icc_right (by linarith) (by linarith)]
      exact ⟨by convert h2x using 1; ring, by linarith, by linarith⟩
  have hd12 : Disjoint (fDelta δ ⁻¹' s ∩ Ico 0 (1 / 4)) (fDelta δ ⁻¹' s ∩ Ico (1 / 4) x₀) :=
    disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ not_le_of_gt hx1.2 hx2.1
  have hd123 : Disjoint (fDelta δ ⁻¹' s ∩ Ico 0 (1 / 4) ∪ fDelta δ ⁻¹' s ∩ Ico (1 / 4) x₀)
      (fDelta δ ⁻¹' s ∩ Ico x₀ (3 / 4)) :=
    disjoint_left.mpr fun x hx ⟨_, hx3⟩ ↦ hx.elim
      (fun ⟨_, hx1⟩ ↦ not_le_of_gt hx1.2 (by dsimp [x₀] at hx3; linarith [hx3.1]))
      (fun ⟨_, hx2⟩ ↦ not_le_of_gt hx2.2 hx3.1)
  have hd1234 : Disjoint (fDelta δ ⁻¹' s ∩ Ico 0 (1 / 4) ∪ fDelta δ ⁻¹' s ∩ Ico (1 / 4) x₀ ∪
        fDelta δ ⁻¹' s ∩ Ico x₀ (3 / 4)) (fDelta δ ⁻¹' s ∩ Icc (3 / 4) 1) :=
    disjoint_left.mpr fun x hx ⟨_, hx4⟩ ↦ by
      rcases hx with (⟨_, hx1⟩ | ⟨_, hx2⟩) | ⟨_, hx3⟩
      · exact not_le_of_gt hx1.2 (by linarith [hx4.1])
      · exact not_le_of_gt hx2.2 (by dsimp [x₀]; linarith [hx4.1])
      · exact not_le_of_gt hx3.2 hx4.1
  rw [hpart, measure_union hd1234 ((hs.preimage hm).inter measurableSet_Icc),
    measure_union hd123 ((hs.preimage hm).inter measurableSet_Ico),
    measure_union hd12 ((hs.preimage hm).inter measurableSet_Ico), h1, h2, h3, h4,
    volume_preimage_two_mul_add _ _ (hs.inter measurableSet_Ico),
    volume_preimage_two_mul_add _ _ (hs.inter measurableSet_Ico),
    volume_preimage_two_mul_add _ _ (hs.inter measurableSet_Ico),
    volume_preimage_two_mul_add _ _ (hs.inter measurableSet_Icc)]
  have hIco_r : volume (s ∩ Icc (1 / 2 : ℝ) 1) = volume (s ∩ Ico (1 / 2) 1) :=
    measure_congr (by
      rw [ae_eq_set]
      exact ⟨measure_mono_null
          (fun x ⟨⟨hxs, hx1, hx2⟩, hxnot⟩ ↦
            (eq_or_lt_of_le hx2).resolve_right fun hlt ↦ hxnot ⟨hxs, hx1, hlt⟩)
          (measure_singleton (1 : ℝ)),
        measure_mono_null (fun x ⟨⟨hxs, hx1, hx2⟩, hxnot⟩ ↦ hxnot ⟨hxs, hx1, hx2.le⟩)
          measure_empty⟩)
  have hIco_f : volume (s ∩ Ico (0 : ℝ) 1) = volume (s ∩ Set.Icc 0 1) :=
    measure_congr (by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun x ⟨⟨hxs, hx1, hx2⟩, hxnot⟩ ↦ hxnot ⟨hxs, hx1, hx2.le⟩)
          measure_empty,
        measure_mono_null
          (fun x ⟨⟨hxs, hx1, hx2⟩, hxnot⟩ ↦
            (eq_or_lt_of_le hx2).resolve_right fun hlt ↦ hxnot ⟨hxs, hx1, hlt⟩)
          (measure_singleton (1 : ℝ))⟩)
  rw [show ENNReal.ofReal (1 / 2) * volume (s ∩ Ico 0 (1 / 2)) +
      ENNReal.ofReal (1 / 2) * volume (s ∩ Ico r 1) +
      ENNReal.ofReal (1 / 2) * volume (s ∩ Ico 0 r) +
      ENNReal.ofReal (1 / 2) * volume (s ∩ Icc (1 / 2) 1) =
    ENNReal.ofReal (1 / 2) * (volume (s ∩ Ico 0 r) + volume (s ∩ Ico r 1)) +
      ENNReal.ofReal (1 / 2) * (volume (s ∩ Ico 0 (1 / 2)) + volume (s ∩ Ico (1 / 2) 1)) by
    rw [hIco_r]; ring,
    volume_inter_Ico_split s hs hr0 hr1.le,
    volume_inter_Ico_split s hs (by norm_num) (by norm_num), hIco_f, ← add_mul,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `fDeltaIcc δ` preserves the canonical probability measure `unitIccMeasure` on `[0, 1]`
for every `δ : ℝ`. -/
theorem measurePreserving_fDeltaIcc (δ : ℝ) :
    MeasurePreserving (fDeltaIcc δ) unitIccMeasure unitIccMeasure := by
  refine ⟨measurable_fDeltaIcc δ, unitInterval.measurableEmbedding_coe.map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe (measurable_fDeltaIcc δ)]
  have hcomp : ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ∘ fDeltaIcc δ =
      fDelta δ ∘ ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) := rfl
  rw [hcomp, ← Measure.map_map (measurable_fDelta δ) measurable_subtype_coe,
    unitIccMeasure_eq_volume, unitInterval.measurePreserving_coe.map_eq,
    (measurePreserving_fDelta δ).map_eq]

private lemma ae_eq_set_of_subset_union_finite {s t f : Set ℝ} (hf : f.Finite)
    (hts : t ⊆ s) (hst : s ⊆ t ∪ f) : s =ᵐ[volume] t := by
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ (hst hx1).resolve_left hx2)
    (hf.measure_zero volume),
    measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ (hx2 (hts hx1)).elim) measure_empty⟩

private lemma ae_eq_Ico_left_switch {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) =ᵐ[volume]
      Set.Ico (1 / 2 - δ / 2) (1 / 2) := by
  refine ae_eq_set_of_subset_union_finite (Set.finite_singleton (1 / 2 : ℝ)) ?_ ?_
  · intro x ⟨hx0, hx1⟩; refine ⟨⟨by linarith, hx1.le⟩, ?_⟩
    rw [mem_preimage, fDelta_of_mem_Ico_mid (by linarith) (by linarith),
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; exact ⟨by linarith, by linarith⟩
  · intro x ⟨⟨hx0, hx1⟩, hfx⟩; rw [mem_preimage] at hfx
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · exact Or.inr rfl
    · rcases lt_or_ge x (1 / 4) with hlt1 | hge1
      · rw [fDelta_of_mem_Ico_left hx0 hlt1] at hfx; linarith [hfx.1]
      · rw [fDelta_of_mem_Ico_mid hge1 (by linarith),
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hfx
        exact Or.inl ⟨by linarith [hfx.1], hlt⟩

private lemma ae_eq_Ico_right_switch {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (Set.Icc (1 / 2 : ℝ) 1 ∩ fDelta δ ⁻¹' Set.Icc 0 (1 / 2)) =ᵐ[volume]
      Set.Ico (3 / 4 - δ / 2) (3 / 4) := by
  refine ae_eq_set_of_subset_union_finite (Set.toFinite ({1 / 2, 3 / 4} : Set ℝ)) ?_ ?_
  · intro x ⟨hx0, hx1⟩; refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [mem_preimage, fDelta_of_mem_Ico_mid (by linarith) hx1,
      show δ + 2 * (x - 1 / 4) = ((1 : ℤ) : ℝ) + (δ + 2 * (x - 1 / 4) - 1) by push_cast; ring,
      Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩
  · intro x ⟨⟨hx0, hx1⟩, hfx⟩; rw [mem_preimage] at hfx
    rcases eq_or_lt_of_le hx0 with rfl | hx_gt
    · exact Or.inr (Or.inl rfl)
    · rcases lt_or_ge x (3 / 4) with hlt | hge
      · rw [fDelta_of_mem_Ico_mid (by linarith) hlt] at hfx
        by_cases hlt1 : δ + 2 * (x - 1 / 4) < 1
        · rw [Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩] at hfx; linarith [hfx.2]
        · exact Or.inl ⟨by linarith, hlt⟩
      · rw [fDelta_of_mem_Icc_right hge hx1] at hfx
        exact Or.inr (Or.inr (le_antisymm (by linarith [hfx.2]) hge))

/-- Switching volume from `[0, 1/2]` to `[1/2, 1]` under `fDelta δ` equals `δ / 2`. -/
theorem volume_Icc_left_inter_preimage_fDelta_Icc_right {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) =
      ENNReal.ofReal (δ / 2) := by
  rw [measure_congr (ae_eq_Ico_left_switch hδ0 hδ1), Real.volume_Ico]; congr 1; ring

/-- Switching volume from `[1/2, 1]` to `[0, 1/2]` under `fDelta δ` equals `δ / 2`. -/
theorem volume_Icc_right_inter_preimage_fDelta_Icc_left {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (1 / 2 : ℝ) 1 ∩ fDelta δ ⁻¹' Set.Icc 0 (1 / 2)) =
      ENNReal.ofReal (δ / 2) := by
  rw [measure_congr (ae_eq_Ico_right_switch hδ0 hδ1), Real.volume_Ico]; congr 1; ring

/-- Conditional switching probability from `[0, 1/2]` to `[1/2, 1]` under `fDelta δ` is `δ`. -/
theorem condProb_switch_left_to_right {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) /
        volume (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal δ := by
  rw [volume_Icc_left_inter_preimage_fDelta_Icc_right hδ0 hδ1, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; congr 1; ring

/-- Conditional switching probability from `[1/2, 1]` to `[0, 1/2]` under `fDelta δ` is `δ`. -/
theorem condProb_switch_right_to_left {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (1 / 2 : ℝ) 1 ∩ fDelta δ ⁻¹' Set.Icc 0 (1 / 2)) /
        volume (Set.Icc (1 / 2 : ℝ) 1) = ENNReal.ofReal δ := by
  rw [volume_Icc_right_inter_preimage_fDelta_Icc_left hδ0 hδ1, Real.volume_Icc,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; congr 1; ring

/-- Total switching probability between `[0, 1/2]` and `[1/2, 1]` under `fDelta δ` equals `δ`. -/
theorem totalSwitchProb_fDelta {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) +
        volume (Set.Icc (1 / 2 : ℝ) 1 ∩ fDelta δ ⁻¹' Set.Icc 0 (1 / 2)) = ENNReal.ofReal δ := by
  rw [volume_Icc_left_inter_preimage_fDelta_Icc_right hδ0 hδ1,
    volume_Icc_right_inter_preimage_fDelta_Icc_left hδ0 hδ1,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Almost-invariance of `[0, 1/2]`: the portion remaining in `[0, 1/2]` has measure
`(1 - δ) / 2`. -/
theorem volume_Icc_left_inter_preimage_fDelta_Icc_left {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc 0 (1 / 2)) =
      ENNReal.ofReal ((1 - δ) / 2) := by
  have hae : (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc 0 (1 / 2)) =ᵐ[volume]
      Set.Ico 0 (1 / 2 - δ / 2) := by
    refine ae_eq_set_of_subset_union_finite (Set.toFinite ({1 / 2 - δ / 2, 1 / 2} : Set ℝ)) ?_ ?_
    · intro x ⟨hx0, hx1⟩; refine ⟨⟨hx0, by linarith⟩, ?_⟩
      rw [mem_preimage]
      rcases lt_or_ge x (1 / 4) with hlt | hge
      · rw [fDelta_of_mem_Ico_left hx0 hlt]; exact ⟨by linarith, by linarith⟩
      · rw [fDelta_of_mem_Ico_mid hge (by linarith),
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; exact ⟨by linarith, by linarith⟩
    · intro x ⟨⟨hx0, hx1⟩, hfx⟩; rw [mem_preimage] at hfx
      rcases eq_or_lt_of_le hx1 with rfl | hlt
      · exact Or.inr (Or.inr rfl)
      · rcases lt_or_ge x (1 / 4) with hlt1 | hge1
        · exact Or.inl ⟨hx0, by linarith⟩
        · rw [fDelta_of_mem_Ico_mid hge1 (by linarith),
            Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hfx
          rcases eq_or_lt_of_le (by linarith [hfx.2] : x ≤ 1 / 2 - δ / 2) with heq | hlt2
          · exact Or.inr (Or.inl heq)
          · exact Or.inl ⟨hx0, hlt2⟩
  rw [measure_congr hae, Real.volume_Ico, sub_zero]; congr 1; ring

/-- Almost-invariance of `[1/2, 1]`: the portion remaining in `[1/2, 1]` has measure
`(1 - δ) / 2`. -/
theorem volume_Icc_right_inter_preimage_fDelta_Icc_right {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    volume (Set.Icc (1 / 2 : ℝ) 1 ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) =
      ENNReal.ofReal ((1 - δ) / 2) := by
  have hae : (Set.Icc (1 / 2 : ℝ) 1 ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) =ᵐ[volume]
      Set.Ico (1 / 2) (3 / 4 - δ / 2) ∪ Set.Ico (3 / 4) 1 := by
    refine ae_eq_set_of_subset_union_finite (Set.toFinite ({3 / 4 - δ / 2, 1} : Set ℝ)) ?_ ?_
    · rintro x (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · refine ⟨⟨hx0, by linarith⟩, ?_⟩
        rw [mem_preimage, fDelta_of_mem_Ico_mid (by linarith) (by linarith),
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith, hx1.le⟩, ?_⟩
        rw [mem_preimage, fDelta_of_mem_Icc_right hx0 hx1.le]
        exact ⟨by linarith, by linarith⟩
    · intro x ⟨⟨hx0, hx1⟩, hfx⟩
      rw [mem_preimage] at hfx
      rcases lt_or_ge x (3 / 4) with hlt | hge
      · rw [fDelta_of_mem_Ico_mid (by linarith) hlt] at hfx
        rcases lt_or_ge x (3 / 4 - δ / 2) with hlt2 | hge2
        · exact Or.inl (Or.inl ⟨hx0, hlt2⟩)
        · rcases eq_or_lt_of_le hge2 with rfl | hgt2
          · exact Or.inr (Or.inl rfl)
          · rw [show δ + 2 * (x - 1 / 4) = ((1 : ℤ) : ℝ) + (δ + 2 * (x - 1 / 4) - 1) by
                push_cast; ring,
              Int.fract_intCast_add,
              Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hfx
            linarith [hfx.1]
      · rcases eq_or_lt_of_le hx1 with rfl | hlt1
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Or.inr ⟨hge, hlt1⟩)
  have hdisj : Disjoint (Set.Ico (1 / 2 : ℝ) (3 / 4 - δ / 2)) (Set.Ico (3 / 4) 1) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ not_le_of_gt (by linarith [hx1.2]) hx2.1
  rw [measure_congr hae, measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  congr 1; ring

end RegimeMap

/-! ### 4. Model F: smooth switching weight and cylinder skew-product -/

section ModelF

/-- Smooth hyperbolic-tangent switching weight `w(x) = (1 + tanh(c * (x - 1/2))) / 2`. -/
noncomputable def switchingWeight (c x : ℝ) : ℝ :=
  (1 + Real.tanh (c * (x - 1 / 2))) / 2

lemma switchingWeight_def (c x : ℝ) :
    switchingWeight c x = (1 + Real.tanh (c * (x - 1 / 2))) / 2 := by rfl

/-- Continuity of `switchingWeight c` for all `c : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_switchingWeight (c : ℝ) : Continuous (switchingWeight c) := by
  have htanh_eq : Real.tanh =
      fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  have htanh : Continuous Real.tanh := by
    rw [htanh_eq]
    exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
      fun x ↦ ne_of_gt (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))
  exact (continuous_const.add (htanh.comp (continuous_const.mul (continuous_id.sub
    continuous_const)))).div_const 2

/-- Borel measurability of `switchingWeight c` for all `c : ℝ`. -/
@[fun_prop]
theorem measurable_switchingWeight (c : ℝ) : Measurable (switchingWeight c) :=
  (continuous_switchingWeight c).measurable

/-- Strict positivity `0 < switchingWeight c x` for all `c, x : ℝ`. -/
theorem switchingWeight_pos (c x : ℝ) : 0 < switchingWeight c x := by
  rw [switchingWeight_def]; linarith [Real.neg_one_lt_tanh (c * (x - 1 / 2))]

/-- Strict upper bound `switchingWeight c x < 1` for all `c, x : ℝ`. -/
theorem switchingWeight_lt_one (c x : ℝ) : switchingWeight c x < 1 := by
  rw [switchingWeight_def]; linarith [Real.tanh_lt_one (c * (x - 1 / 2))]

lemma switchingWeight_mem_Icc (c x : ℝ) : switchingWeight c x ∈ Set.Icc 0 1 :=
  ⟨(switchingWeight_pos c x).le, (switchingWeight_lt_one c x).le⟩

lemma switchingWeight_half (c : ℝ) : switchingWeight c (1 / 2) = 1 / 2 := by
  simp [switchingWeight_def]

/-- Odd symmetry of `switchingWeight` around `x = 1 / 2`: `w(1 - x) = 1 - w(x)`. -/
theorem switchingWeight_one_sub (c x : ℝ) :
    switchingWeight c (1 - x) = 1 - switchingWeight c x := by
  rw [switchingWeight_def, switchingWeight_def,
    show c * (1 - x - 1 / 2) = -(c * (x - 1 / 2)) by ring, Real.tanh_neg]
  ring

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun y : ℝ ↦ (1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y)) := by
    ext y; rw [Real.tanh_eq]
    have hpos : 0 < Real.exp y := Real.exp_pos y
    have hexp : Real.exp (-2 * y) = Real.exp (-y) / Real.exp y := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hexp]; field_simp
  rw [heq]
  have hneg : Tendsto (fun y : ℝ ↦ Real.exp (-2 * y)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop two_pos))).congr fun y ↦ by
        dsimp; rw [neg_mul, mul_comm]
  have hdiv : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y))) atTop
      (𝓝 ((1 - 0) / ((1 : ℝ) + 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hneg).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hneg) (by norm_num)
  simpa using hdiv

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have heq : Real.tanh = fun y : ℝ ↦ -Real.tanh (-y) := by ext y; simp
  rw [heq]; simpa using (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg

/-- Sharp switching limit on `[0, 1/2)`: as `c → +∞`, `switchingWeight c x → 0` for
`x < 1 / 2`. -/
theorem tendsto_switchingWeight_atTop_zero_of_lt {x : ℝ} (hx : x < 1 / 2) :
    Tendsto (fun c ↦ switchingWeight c x) atTop (𝓝 0) := by
  have hmul : Tendsto (fun c : ℝ ↦ c * (x - 1 / 2)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const
      (neg_pos.mpr (sub_neg.mpr hx)))).congr fun c ↦ by dsimp; ring
  have htanh : Tendsto (fun c : ℝ ↦ Real.tanh (c * (x - 1 / 2))) atTop (𝓝 (-1)) :=
    tendsto_tanh_atBot.comp hmul
  simpa [switchingWeight_def] using
    (((tendsto_const_nhds (x := (1 : ℝ))).add htanh).div_const 2)

/-- Sharp switching limit on `(1/2, 1]`: as `c → +∞`, `switchingWeight c x → 1` for
`1 / 2 < x`. -/
theorem tendsto_switchingWeight_atTop_one_of_gt {x : ℝ} (hx : 1 / 2 < x) :
    Tendsto (fun c ↦ switchingWeight c x) atTop (𝓝 1) := by
  have htanh : Tendsto (fun c : ℝ ↦ Real.tanh (c * (x - 1 / 2))) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hx))
  simpa [switchingWeight_def] using
    (((tendsto_const_nhds (x := (1 : ℝ))).add htanh).div_const 2)

/-- Model F skew-product transformation
`T(x, θ) = (f_δ(x), θ + w(x) α₁ + (1 - w(x)) α₂)` on
`Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi)`. -/
noncomputable def modelFMap (δ c α₁ α₂ : ℝ) :
    Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi) →
      Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi) :=
  fun p ↦ (fDeltaIcc δ p.1,
    p.2 + ((switchingWeight c p.1 * α₁ + (1 - switchingWeight c p.1) * α₂ : ℝ) :
      AddCircle (2 * Real.pi)))

lemma modelFMap_def (δ c α₁ α₂ : ℝ) :
    modelFMap δ c α₁ α₂ = fun p ↦ (fDeltaIcc δ p.1,
      p.2 + ((switchingWeight c p.1 * α₁ + (1 - switchingWeight c p.1) * α₂ : ℝ) :
        AddCircle (2 * Real.pi))) := by rfl

@[simp, grind =]
lemma modelFMap_apply (δ c α₁ α₂ : ℝ) (x : Set.Icc (0 : ℝ) 1) (θ : AddCircle (2 * Real.pi)) :
    modelFMap δ c α₁ α₂ (x, θ) = (fDeltaIcc δ x,
      θ + ((switchingWeight c x * α₁ + (1 - switchingWeight c x) * α₂ : ℝ) :
        AddCircle (2 * Real.pi))) := by rfl

/-- Model F observation function `h(x, θ) = cos θ` on
`Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi)`. -/
noncomputable def modelFObs : Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi) → ℝ :=
  fun p ↦ cosCircle p.2

lemma modelFObs_def : modelFObs = fun p ↦ cosCircle p.2 := by rfl

@[simp, grind =]
lemma modelFObs_apply (x : Set.Icc (0 : ℝ) 1) (θ : AddCircle (2 * Real.pi)) :
    modelFObs (x, θ) = cosCircle θ := by rfl

/-- Continuity of the Model F observation function `modelFObs`. -/
@[continuity, fun_prop]
theorem continuous_modelFObs : Continuous modelFObs := continuous_cosCircle.comp continuous_snd

/-- Borel measurability of the Model F observation function `modelFObs`. -/
@[fun_prop]
theorem measurable_modelFObs : Measurable modelFObs := continuous_modelFObs.measurable

private lemma continuous_fiberShift (c α₁ α₂ : ℝ) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (2 * Real.pi) ↦
      p.2 + ((switchingWeight c p.1 * α₁ + (1 - switchingWeight c p.1) * α₂ : ℝ) :
        AddCircle (2 * Real.pi))) := by
  have hw : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ switchingWeight c x) :=
    (continuous_switchingWeight c).comp continuous_subtype_val
  have hang : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      ((switchingWeight c x * α₁ + (1 - switchingWeight c x) * α₂ : ℝ) :
        AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).comp
      ((hw.mul continuous_const).add ((continuous_const.sub hw).mul continuous_const))
  exact continuous_snd.add (hang.comp continuous_fst)

/-- Borel measurability of `modelFMap δ c α₁ α₂`. -/
@[fun_prop]
theorem measurable_modelFMap (δ c α₁ α₂ : ℝ) : Measurable (modelFMap δ c α₁ α₂) :=
  ((measurable_fDeltaIcc δ).comp measurable_fst).prodMk
    (continuous_fiberShift c α₁ α₂).measurable

/-- **Measure preservation for Model F**: `modelFMap δ c α₁ α₂` preserves the product probability
measure `unitIccMeasure.prod AddCircle.haarAddCircle` for all parameters `δ, c, α₁, α₂`. -/
theorem measurePreserving_modelFMap (δ c α₁ α₂ : ℝ) :
    MeasurePreserving (modelFMap δ c α₁ α₂)
      (unitIccMeasure.prod AddCircle.haarAddCircle)
      (unitIccMeasure.prod AddCircle.haarAddCircle) := by
  let g : Set.Icc (0 : ℝ) 1 → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    fun x θ ↦ θ + ((switchingWeight c x * α₁ + (1 - switchingWeight c x) * α₂ : ℝ) :
      AddCircle (2 * Real.pi))
  have hgm : Measurable (Function.uncurry g) := (continuous_fiberShift c α₁ α₂).measurable
  have hg : ∀ᵐ x ∂unitIccMeasure,
      Measure.map (g x) (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
        AddCircle.haarAddCircle := by
    refine Eventually.of_forall fun x ↦ ?_
    have hcomm : g x = (((switchingWeight c x * α₁ + (1 - switchingWeight c x) * α₂ : ℝ) :
        AddCircle (2 * Real.pi)) + ·) := by ext θ; exact add_comm θ _
    rw [hcomm]
    exact (measurePreserving_add_left AddCircle.haarAddCircle _).map_eq
  exact (measurePreserving_fDeltaIcc δ).skew_product hgm hg

end ModelF

/-! ### 5. Model F': coexisting frequencies and Koopman eigenfunctions -/

section ModelFPrime

/-- Model F' autonomous extension `T(x, θ₁, θ₂) = (f_δ(x), θ₁ + α₁, θ₂ + α₂)` on
`Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
noncomputable def modelFPrimeMap (δ α₁ α₂ : ℝ) :
    Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) →
      Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  fun p ↦ (fDeltaIcc δ p.1,
    (p.2.1 + (α₁ : AddCircle (1 : ℝ)), p.2.2 + (α₂ : AddCircle (1 : ℝ))))

lemma modelFPrimeMap_def (δ α₁ α₂ : ℝ) :
    modelFPrimeMap δ α₁ α₂ = fun p ↦ (fDeltaIcc δ p.1,
      (p.2.1 + (α₁ : AddCircle (1 : ℝ)), p.2.2 + (α₂ : AddCircle (1 : ℝ)))) := by rfl

@[simp, grind =]
lemma modelFPrimeMap_apply (δ α₁ α₂ : ℝ) (x : Set.Icc (0 : ℝ) 1) (θ₁ θ₂ : AddCircle (1 : ℝ)) :
    modelFPrimeMap δ α₁ α₂ (x, θ₁, θ₂) =
      (fDeltaIcc δ x, (θ₁ + (α₁ : AddCircle (1 : ℝ)), θ₂ + (α₂ : AddCircle (1 : ℝ)))) := by rfl

/-- Model F' observation `h(x, θ₁, θ₂) = w(x) cos(2π θ₁) + (1 - w(x)) cos(2π θ₂)`. -/
noncomputable def modelFPrimeObs (c : ℝ) :
    Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ :=
  fun p ↦ switchingWeight c p.1 * cosUnitCircle p.2.1 +
    (1 - switchingWeight c p.1) * cosUnitCircle p.2.2

lemma modelFPrimeObs_def (c : ℝ) :
    modelFPrimeObs c = fun p ↦ switchingWeight c p.1 * cosUnitCircle p.2.1 +
      (1 - switchingWeight c p.1) * cosUnitCircle p.2.2 := by rfl

@[simp, grind =]
lemma modelFPrimeObs_apply (c : ℝ) (x : Set.Icc (0 : ℝ) 1) (θ₁ θ₂ : AddCircle (1 : ℝ)) :
    modelFPrimeObs c (x, θ₁, θ₂) =
      switchingWeight c x * cosUnitCircle θ₁ + (1 - switchingWeight c x) * cosUnitCircle θ₂ := by
  rfl

/-- Continuity of the Model F' observation function `modelFPrimeObs c`. -/
@[continuity, fun_prop]
theorem continuous_modelFPrimeObs (c : ℝ) : Continuous (modelFPrimeObs c) := by
  have hw : Continuous (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      switchingWeight c p.1) :=
    (continuous_switchingWeight c).comp (continuous_subtype_val.comp continuous_fst)
  exact (hw.mul (continuous_cosUnitCircle.comp (continuous_fst.comp continuous_snd))).add
    ((continuous_const.sub hw).mul
      (continuous_cosUnitCircle.comp (continuous_snd.comp continuous_snd)))

/-- Borel measurability of the Model F' observation function `modelFPrimeObs c`. -/
@[fun_prop]
theorem measurable_modelFPrimeObs (c : ℝ) : Measurable (modelFPrimeObs c) :=
  (continuous_modelFPrimeObs c).measurable

/-- Spectral decomposition of `modelFPrimeObs` into the real parts of `fourier 1`. -/
theorem modelFPrimeObs_eq_weighted_re_fourier (c : ℝ) (x : Set.Icc (0 : ℝ) 1)
    (θ₁ θ₂ : AddCircle (1 : ℝ)) :
    modelFPrimeObs c (x, θ₁, θ₂) =
      switchingWeight c x * (fourier 1 θ₁).re +
        (1 - switchingWeight c x) * (fourier 1 θ₂).re := by
  rw [modelFPrimeObs_apply, cosUnitCircle_eq_fourier_one_re, cosUnitCircle_eq_fourier_one_re]

/-- Borel measurability of `modelFPrimeMap δ α₁ α₂`. -/
@[fun_prop]
theorem measurable_modelFPrimeMap (δ α₁ α₂ : ℝ) : Measurable (modelFPrimeMap δ α₁ α₂) :=
  ((measurable_fDeltaIcc δ).comp measurable_fst).prodMk
    (((measurable_fst.comp measurable_snd).add_const _).prodMk
      ((measurable_snd.comp measurable_snd).add_const _))

private lemma measurePreserving_add_right_haar (a : AddCircle (1 : ℝ)) :
    MeasurePreserving (· + a)
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) AddCircle.haarAddCircle := by
  simpa only [add_comm] using
    measurePreserving_add_left (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) a

/-- **Measure preservation for Model F'**: `modelFPrimeMap δ α₁ α₂` preserves the product
probability measure `unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)`. -/
theorem measurePreserving_modelFPrimeMap (δ α₁ α₂ : ℝ) :
    MeasurePreserving (modelFPrimeMap δ α₁ α₂)
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) := by
  have hprod : modelFPrimeMap δ α₁ α₂ =
      Prod.map (fDeltaIcc δ)
        (Prod.map (· + (α₁ : AddCircle (1 : ℝ))) (· + (α₂ : AddCircle (1 : ℝ)))) := by rfl
  rw [hprod]
  exact (measurePreserving_fDeltaIcc δ).prod
    ((measurePreserving_add_right_haar _).prod (measurePreserving_add_right_haar _))

private lemma isKoopmanEigenfunction_modelFPrimeMap_proj (δ α₁ α₂ : ℝ) (n : ℤ)
    (π : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (hπc : Continuous π) (α : ℝ)
    (hπ : ∀ θ₁ θ₂ : AddCircle (1 : ℝ),
      π (θ₁ + (α₁ : AddCircle (1 : ℝ)), θ₂ + (α₂ : AddCircle (1 : ℝ))) =
        π (θ₁, θ₂) + (α : AddCircle (1 : ℝ))) :
    IsKoopmanEigenfunction (modelFPrimeMap δ α₁ α₂)
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      (fourier n (α : AddCircle (1 : ℝ))) (fun p ↦ fourier n (π p.2)) := by
  let μ : Measure (Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      (fourier n (π p.2) : ℂ)) := (fourier n).continuous.comp (hπc.comp continuous_snd)
  rw [isKoopmanEigenfunction_iff]
  refine ⟨hcont.aestronglyMeasurable, fun h0 ↦ ?_, Eventually.of_forall fun p ↦ ?_⟩
  · have hfalse : ∀ᵐ _ ∂μ, False := h0.mono fun p hp ↦ by dsimp at hp; exact Circle.coe_ne_zero _ hp
    exact IsProbabilityMeasure.ne_zero μ
      (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse))
  · dsimp only [Function.comp_apply]
    rw [modelFPrimeMap_apply, hπ p.2.1 p.2.2]
    simp only [fourier_apply, add_comm (π p.2) _, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Every Fourier character on the first circle factor yields a measurable Koopman eigenfunction of
`modelFPrimeMap δ α₁ α₂` with eigenvalue `fourier n (α₁ : AddCircle (1 : ℝ))`. -/
theorem isKoopmanEigenfunction_modelFPrimeMap_fst (δ α₁ α₂ : ℝ) (n : ℤ) :
    IsKoopmanEigenfunction (modelFPrimeMap δ α₁ α₂)
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      (fourier n (α₁ : AddCircle (1 : ℝ))) (fun p ↦ fourier n p.2.1) :=
  isKoopmanEigenfunction_modelFPrimeMap_proj δ α₁ α₂ n Prod.fst continuous_fst α₁ fun _ _ ↦ rfl

/-- Every Fourier character on the second circle factor yields a measurable Koopman eigenfunction
of `modelFPrimeMap δ α₁ α₂` with eigenvalue `fourier n (α₂ : AddCircle (1 : ℝ))`. -/
theorem isKoopmanEigenfunction_modelFPrimeMap_snd (δ α₁ α₂ : ℝ) (n : ℤ) :
    IsKoopmanEigenfunction (modelFPrimeMap δ α₁ α₂)
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      (fourier n (α₂ : AddCircle (1 : ℝ))) (fun p ↦ fourier n p.2.2) :=
  isKoopmanEigenfunction_modelFPrimeMap_proj δ α₁ α₂ n Prod.snd continuous_snd α₂ fun _ _ ↦ rfl

/-- Product/combination Fourier eigenfunctions of `modelFPrimeMap δ α₁ α₂` at any pair of integer
harmonics `(n₁, n₂)` with product eigenvalue `fourier n₁ α₁ * fourier n₂ α₂`. -/
theorem isKoopmanEigenfunction_modelFPrimeMap_combo (δ α₁ α₂ : ℝ) (n₁ n₂ : ℤ) :
    IsKoopmanEigenfunction (modelFPrimeMap δ α₁ α₂)
      (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
      ((fourier n₁ (α₁ : AddCircle (1 : ℝ)) : ℂ) * (fourier n₂ (α₂ : AddCircle (1 : ℝ)) : ℂ))
      (fun p ↦ (fourier n₁ p.2.1 : ℂ) * (fourier n₂ p.2.2 : ℂ)) := by
  let μ : Measure (Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      (fourier n₁ p.2.1 : ℂ) * (fourier n₂ p.2.2 : ℂ)) :=
    ((fourier n₁).continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((fourier n₂).continuous.comp (continuous_snd.comp continuous_snd))
  rw [isKoopmanEigenfunction_iff]
  refine ⟨hcont.aestronglyMeasurable, fun h0 ↦ ?_, Eventually.of_forall fun p ↦ ?_⟩
  · have hfalse : ∀ᵐ _ ∂μ, False := h0.mono fun p hp ↦
      mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) hp
    exact IsProbabilityMeasure.ne_zero μ
      (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse))
  · dsimp only [Function.comp_apply]
    rw [modelFPrimeMap_apply]
    simp only [fourier_apply, add_comm p.2.1 _, add_comm p.2.2 _, smul_add,
      AddCircle.toCircle_add, Circle.coe_mul]
    ring

end ModelFPrime

/-! ### 6. Concrete non-degenerate intended-domain witness -/

section Witness

private lemma fourier_one_unitCircle_ne_of_Ico {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) (hxy : x ≠ y) :
    fourier 1 (x : AddCircle (1 : ℝ)) ≠ fourier 1 (y : AddCircle (1 : ℝ)) := by
  intro heq; apply hxy
  have hcoe : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) :=
    AddCircle.injective_toCircle one_ne_zero <| Subtype.ext <| by
      simpa only [fourier_one] using heq
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using hx) (by simpa using hy)).mp hcoe

/-- **Non-degenerate intended-domain witness for Models M, A, F, and F'**: instantiates the
regimes `δ = 7.5e-4`, `c = 40`, `α₁ = 2π / 40`, `α₂ = 2π / 97.3537` (and unit-period frequencies
`1 / 40`, `1 / 97.3537`), together with linear-drift Models M/A at `d(t) = t / 10`, `α = 1 / 10`,
`a = 1`, `τ = 100`. -/
theorem intendedDomain_models_witness :
    let δ : ℝ := 7.5e-4
    let c : ℝ := 40
    let α₁ : ℝ := 2 * Real.pi / 40
    let α₂ : ℝ := 2 * Real.pi / 97.3537
    let α₁' : ℝ := 1 / 40
    let α₂' : ℝ := 1 / 97.3537
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c ∧ α₁ ≠ α₂ ∧
      MeasurePreserving (fDeltaIcc δ) unitIccMeasure unitIccMeasure ∧
      volume (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) =
        ENNReal.ofReal (δ / 2) ∧
      volume (Set.Icc (0 : ℝ) (1 / 2) ∩ fDelta δ ⁻¹' Set.Icc (1 / 2) 1) /
        volume (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal δ ∧
      MeasurePreserving (modelFMap δ c α₁ α₂)
        (unitIccMeasure.prod AddCircle.haarAddCircle)
        (unitIccMeasure.prod AddCircle.haarAddCircle) ∧
      MeasurePreserving (modelFPrimeMap δ α₁' α₂')
        (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
        (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) ∧
      IsKoopmanEigenfunction (modelFPrimeMap δ α₁' α₂')
        (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
        (fourier 1 (α₁' : AddCircle (1 : ℝ))) (fun p ↦ fourier 1 p.2.1) ∧
      IsKoopmanEigenfunction (modelFPrimeMap δ α₁' α₂')
        (unitIccMeasure.prod (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
        (fourier 1 (α₂' : AddCircle (1 : ℝ))) (fun p ↦ fourier 1 p.2.2) ∧
      fourier 1 (α₁' : AddCircle (1 : ℝ)) ≠ fourier 1 (α₂' : AddCircle (1 : ℝ)) ∧
      fourier 1 (α₁' : AddCircle (1 : ℝ)) ≠ 1 ∧
      fourier 1 (α₂' : AddCircle (1 : ℝ)) ≠ 1 ∧
      modelMObs ((modelMMap (fun s ↦ s / 10) (1 / 10))^[100] (0, 0, 0)).2 =
        495 + Real.cos 10 ∧
      modelAObs 1 ((modelMMap (fun s ↦ s / 10) (1 / 10))^[100] (0, 0, 0)).2 =
        496 * Real.cos 10 := by
  intro δ c α₁ α₂ α₁' α₂'
  have hδ0 : (0 : ℝ) ≤ δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 / 2 := by norm_num [δ]
  have hα_ne : α₁ ≠ α₂ := by
    intro h
    have h40 : (1 / 40 : ℝ) = 1 / 97.3537 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by convert h using 1 <;> ring)
    norm_num at h40
  have heig12 : fourier 1 (α₁' : AddCircle (1 : ℝ)) ≠
      fourier 1 (α₂' : AddCircle (1 : ℝ)) :=
    fourier_one_unitCircle_ne_of_Ico (by norm_num [α₁']) (by norm_num [α₂'])
      (by norm_num [α₁', α₂'])
  have heig10 : fourier 1 (α₁' : AddCircle (1 : ℝ)) ≠ 1 := by
    rw [← fourier_eval_zero (T := (1 : ℝ)) 1, ← QuotientAddGroup.mk_zero]
    exact fourier_one_unitCircle_ne_of_Ico (by norm_num [α₁']) (by norm_num) (by norm_num [α₁'])
  have heig20 : fourier 1 (α₂' : AddCircle (1 : ℝ)) ≠ 1 := by
    rw [← fourier_eval_zero (T := (1 : ℝ)) 1, ← QuotientAddGroup.mk_zero]
    exact fourier_one_unitCircle_ne_of_Ico (by norm_num [α₂']) (by norm_num) (by norm_num [α₂'])
  refine ⟨by norm_num [δ], hδ1, by norm_num [c], hα_ne, measurePreserving_fDeltaIcc δ,
    volume_Icc_left_inter_preimage_fDelta_Icc_right hδ0 hδ1,
    condProb_switch_left_to_right hδ0 hδ1, measurePreserving_modelFMap δ c α₁ α₂,
    measurePreserving_modelFPrimeMap δ α₁' α₂',
    isKoopmanEigenfunction_modelFPrimeMap_fst δ α₁' α₂' 1,
    isKoopmanEigenfunction_modelFPrimeMap_snd δ α₁' α₂' 1, heig12, heig10, heig20, ?_, ?_⟩
  · have hm := modelMObs_iterate_linearDrift (1 / 10) 100 0 0
    rw [AddCircle.coe_zero] at hm; rw [hm]; congr 1 <;> norm_num
  · have ha := modelAObs_iterate_linearDrift 1 (1 / 10) 100 0 0
    rw [AddCircle.coe_zero] at ha; rw [ha]; congr 1 <;> norm_num

end Witness

end Papers.arxiv_2308_04045
