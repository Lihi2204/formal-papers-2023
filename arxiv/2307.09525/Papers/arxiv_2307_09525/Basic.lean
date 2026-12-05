module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Michael Wilson, "Growth and decay of
   H\"older moduli", arXiv:2307.09525, https://arxiv.org/abs/2307.09525. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Basic Definitions for Vaguelet Families and Weighted Hölder Moduli

This module defines the dyadic cube parametrization on `EuclideanSpace ℝ (Fin d)`, normalized
vaguelet families `g^(Q)`, and the four decay-and-regularity conditions `(I)`–`(IV)` studied by
James Michael Wilson in *Growth and decay of Hölder moduli* (`arXiv:2307.09525`).

## Main declarations

* `Papers.arxiv_2307_09525.DyadicCubeIdx`: dyadic cube indices `(k, m) ∈ ℤ × (Fin d → ℤ)`.
* `Papers.arxiv_2307_09525.dyadicCubeSet`, `Papers.arxiv_2307_09525.dyadicCenter`,
  `Papers.arxiv_2307_09525.dyadicSidelength`, `Papers.arxiv_2307_09525.dyadicMeasure`:
  dyadic cubes, centers, sidelengths, and Lebesgue measures on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2307_09525.vaguelet`: the $L^2$-normalized vaguelet family
  `g^(Q)(x) = |Q|^(-1/2) f^(Q)((x - x_Q) / ℓ(Q))`.
* `Papers.arxiv_2307_09525.HasConditionI`, `Papers.arxiv_2307_09525.HasConditionII`,
  `Papers.arxiv_2307_09525.HasConditionIII`, `Papers.arxiv_2307_09525.HasConditionIV`:
  the four weighted decay and Hölder regularity conditions `(I)`–`(IV)`.

## Source correspondence

* Vaguelet definition `g^(Q)` and dyadic cube parameters `x_Q`, `ℓ(Q)`, `|Q|`:
  `main.tex` (`\label{almostorthog}`, lines 86–94).
* Regularity/decay conditions `(I)`, `(II)`, `(III)`, `(IV)`:
  `main.tex` (lines 183–215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09525

open MeasureTheory Set
open scoped ENNReal

/-- Index type for dyadic cubes in `ℝ^d`: a pair `(k, m)` representing the cube of sidelength
`2^k` and integer grid offset `m : Fin d → ℤ`. -/
abbrev DyadicCubeIdx (d : ℕ) : Type := ℤ × (Fin d → ℤ)

/-- The dyadic cube `Q` as a subset of `EuclideanSpace ℝ (Fin d)`, obtained from
`TauCeti.dyadicCube Q.1 Q.2` via the coordinate map `WithLp.ofLp`. -/
@[expose] def dyadicCubeSet {d : ℕ} (Q : DyadicCubeIdx d) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' TauCeti.dyadicCube Q.1 Q.2

theorem dyadicCubeSet_def {d : ℕ} (Q : DyadicCubeIdx d) :
    dyadicCubeSet Q = WithLp.ofLp ⁻¹' TauCeti.dyadicCube Q.1 Q.2 := rfl

@[simp]
theorem mem_dyadicCubeSet {d : ℕ} {Q : DyadicCubeIdx d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicCubeSet Q ↔ WithLp.ofLp x ∈ TauCeti.dyadicCube Q.1 Q.2 := Iff.rfl

/-- Dyadic cubes in `EuclideanSpace ℝ (Fin d)` are measurable. -/
theorem measurableSet_dyadicCubeSet {d : ℕ} (Q : DyadicCubeIdx d) :
    MeasurableSet (dyadicCubeSet Q) :=
  (TauCeti.measurableSet_dyadicCube Q.1 Q.2).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

/-- The center `x_Q = ((m_i + 1/2) * 2^k)_i` of a dyadic cube `Q = (k, m)`. -/
@[expose] noncomputable def dyadicCenter {d : ℕ} (Q : DyadicCubeIdx d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1

theorem dyadicCenter_def {d : ℕ} (Q : DyadicCubeIdx d) :
    dyadicCenter Q = WithLp.toLp 2 fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1 := rfl

@[simp]
theorem ofLp_dyadicCenter {d : ℕ} (Q : DyadicCubeIdx d) (i : Fin d) :
    WithLp.ofLp (dyadicCenter Q) i = ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1 := rfl

/-- The center of a dyadic cube belongs to the cube. -/
theorem dyadicCenter_mem_dyadicCubeSet {d : ℕ} (Q : DyadicCubeIdx d) :
    dyadicCenter Q ∈ dyadicCubeSet Q :=
  TauCeti.centre_mem_dyadicCube Q.1 Q.2

/-- The sidelength `ℓ(Q) = 2^k` of a dyadic cube `Q = (k, m)`. -/
@[expose] noncomputable def dyadicSidelength {d : ℕ} (Q : DyadicCubeIdx d) : ℝ :=
  (2 : ℝ) ^ Q.1

theorem dyadicSidelength_def {d : ℕ} (Q : DyadicCubeIdx d) :
    dyadicSidelength Q = (2 : ℝ) ^ Q.1 := rfl

/-- The sidelength of every dyadic cube is strictly positive. -/
theorem dyadicSidelength_pos {d : ℕ} (Q : DyadicCubeIdx d) : 0 < dyadicSidelength Q :=
  zpow_pos two_pos Q.1

/-- The Lebesgue measure `|Q| = (2^k)^d` of a dyadic cube `Q = (k, m)` in `ℝ^d`. -/
@[expose] noncomputable def dyadicMeasure {d : ℕ} (Q : DyadicCubeIdx d) : ℝ :=
  (dyadicSidelength Q) ^ d

theorem dyadicMeasure_def {d : ℕ} (Q : DyadicCubeIdx d) :
    dyadicMeasure Q = (dyadicSidelength Q) ^ d := rfl

/-- The Lebesgue measure of every dyadic cube is strictly positive. -/
theorem dyadicMeasure_pos {d : ℕ} (Q : DyadicCubeIdx d) : 0 < dyadicMeasure Q :=
  pow_pos (dyadicSidelength_pos Q) d

/-- `dyadicMeasure Q` agrees with `volume (dyadicCubeSet Q)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_dyadicCubeSet {d : ℕ} (Q : DyadicCubeIdx d) :
    volume (dyadicCubeSet Q) = ENNReal.ofReal (dyadicMeasure Q) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  rw [dyadicCubeSet_def,
    hmp.measure_preimage (TauCeti.measurableSet_dyadicCube Q.1 Q.2).nullMeasurableSet,
    TauCeti.volume_dyadicCube]
  simp [dyadicMeasure_def, dyadicSidelength_def]

/-- The $L^2$-normalized vaguelet `g^(Q)(x) = |Q|^(-1/2) * f^(Q)((x - x_Q) / ℓ(Q))`. -/
@[expose] noncomputable def vaguelet {d : ℕ}
    (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ)
    (Q : DyadicCubeIdx d) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) : ℝ) *
    f Q ((dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q))

theorem vaguelet_def {d : ℕ}
    (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ)
    (Q : DyadicCubeIdx d) (x : EuclideanSpace ℝ (Fin d)) :
    vaguelet f Q x =
      ((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) : ℝ) *
        f Q ((dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q)) := rfl

/-- Condition `(I)` up to a multiplicative constant: `|f(x)| ≤ C (1 + |x|)^(-d - ε)` and
`|f(x) - f(x')| ≤ C |x - x'|^α (1 + max(|x|, |x'|))^M` for some `C, ε, α > 0` and `M ≥ 0`. -/
def HasConditionI (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧ ∃ M : ℝ, 0 ≤ M ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
    (∀ x x' : EuclideanSpace ℝ (Fin d),
      ‖f x - f x'‖ ≤ C * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M)

theorem hasConditionI_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    HasConditionI d f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧ ∃ M : ℝ, 0 ≤ M ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
        (∀ x x' : EuclideanSpace ℝ (Fin d),
          ‖f x - f x'‖ ≤ C * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M) := Iff.rfl

/-- Condition `(II)` up to a multiplicative constant: `|f(x)| ≤ C (1 + |x|)^(-d - ε)` and
uniform Hölder continuity `|f(x) - f(x')| ≤ C |x - x'|^α` for some `C, ε, α > 0`. -/
def HasConditionII (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
    (∀ x x' : EuclideanSpace ℝ (Fin d), ‖f x - f x'‖ ≤ C * ‖x - x'‖ ^ α)

theorem hasConditionII_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    HasConditionII d f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
        (∀ x x' : EuclideanSpace ℝ (Fin d), ‖f x - f x'‖ ≤ C * ‖x - x'‖ ^ α) := Iff.rfl

/-- Condition `(III)` up to a multiplicative constant: `|f(x)| ≤ C (1 + |x|)^(-d - ε)` and
`|f(x) - f(x')| ≤ C |x - x'|^α ((1 + |x|)^(-d - ε) + (1 + |x'|)^(-d - ε))`. -/
def HasConditionIII (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
    (∀ x x' : EuclideanSpace ℝ (Fin d),
      ‖f x - f x'‖ ≤
        C * ‖x - x'‖ ^ α * ((1 + ‖x‖) ^ (-(d : ℝ) - ε) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε)))

theorem hasConditionIII_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    HasConditionIII d f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
        (∀ x x' : EuclideanSpace ℝ (Fin d),
          ‖f x - f x'‖ ≤
            C * ‖x - x'‖ ^ α * ((1 + ‖x‖) ^ (-(d : ℝ) - ε) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε))) :=
  Iff.rfl

/-- Condition `(IV)` up to a multiplicative constant: `|f(x)| ≤ C (1 + |x|)^(-d - ε)` and
`|f(x) - f(x')| ≤ C |x - x'|^α ((1 + |x|)^(-d - ε - α) + (1 + |x'|)^(-d - ε - α))`. -/
def HasConditionIV (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
    (∀ x x' : EuclideanSpace ℝ (Fin d),
      ‖f x - f x'‖ ≤
        C * ‖x - x'‖ ^ α *
          ((1 + ‖x‖) ^ (-(d : ℝ) - ε - α) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε - α)))

theorem hasConditionIV_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    HasConditionIV d f ↔
      ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ, 0 < α ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) ∧
        (∀ x x' : EuclideanSpace ℝ (Fin d),
          ‖f x - f x'‖ ≤
            C * ‖x - x'‖ ^ α *
              ((1 + ‖x‖) ^ (-(d : ℝ) - ε - α) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε - α))) :=
  Iff.rfl

/-- The sup-norm of `WithLp.ofLp x` is bounded by the Euclidean norm of `x`. -/
theorem norm_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  simpa using PiLp.norm_apply_le x i

/-- The Euclidean norm of `x` is at most `√d` times the sup-norm of `WithLp.ofLp x`. -/
theorem norm_le_sqrt_mul_norm_ofLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * ‖WithLp.ofLp x‖ := by
  have h1 : ‖x‖ ^ 2 ≤ (d : ℝ) * ‖WithLp.ofLp x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖WithLp.ofLp x i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖WithLp.ofLp x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          gcongr
          exact norm_le_pi_norm (WithLp.ofLp x) i
      _ = (d : ℝ) * ‖WithLp.ofLp x‖ ^ 2 := by simp
  have h2 : ‖x‖ ^ 2 ≤ (Real.sqrt d * ‖WithLp.ofLp x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact h1
  have hnonneg : 0 ≤ Real.sqrt d * ‖WithLp.ofLp x‖ :=
    mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg _)
  nlinarith [norm_nonneg x]

/-- Integrability of `(1 + ‖x‖)^(-d - η)` on `EuclideanSpace ℝ (Fin d)` for every `η > 0`. -/
theorem integrable_rpow_neg_one_add_norm {d : ℕ} {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-(d : ℝ) - η)) volume := by
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + η := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hbase : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((d : ℝ) + η) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hr
  refine (hbase.const_mul ((2 : ℝ) ^ (((d : ℝ) + η) / 2))).mono' ?_ ?_
  · exact ((continuous_const.add continuous_norm).rpow_const
      (fun x ↦ Or.inl (by dsimp; linarith [norm_nonneg x]))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hsq : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    have hpow1 : (2 * (1 + ‖x‖) ^ 2) ^ (-((d : ℝ) + η) / 2) ≤
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((d : ℝ) + η) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hpow2 : (2 * (1 + ‖x‖) ^ 2) ^ (-((d : ℝ) + η) / 2) =
        (2 : ℝ) ^ (-((d : ℝ) + η) / 2) * (1 + ‖x‖) ^ (-(d : ℝ) - η) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity)]
      congr 2
      norm_num
      ring
    rw [hpow2] at hpow1
    have hmul : (2 : ℝ) ^ (((d : ℝ) + η) / 2) * (2 : ℝ) ^ (-((d : ℝ) + η) / 2) = 1 := by
      rw [← Real.rpow_add two_pos]
      convert Real.rpow_zero (2 : ℝ)
      ring
    calc (1 + ‖x‖) ^ (-(d : ℝ) - η)
        = (2 : ℝ) ^ (((d : ℝ) + η) / 2) *
            ((2 : ℝ) ^ (-((d : ℝ) + η) / 2) * (1 + ‖x‖) ^ (-(d : ℝ) - η)) := by
          rw [← mul_assoc, hmul, one_mul]
      _ ≤ (2 : ℝ) ^ (((d : ℝ) + η) / 2) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((d : ℝ) + η) / 2) := by
          gcongr

/-- Change of variables `y = (x - x_Q) / ℓ(Q)` in Bochner integrals on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_comp_inv_sidelength_sub_center {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : DyadicCubeIdx d) (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x : EuclideanSpace ℝ (Fin d), g ((dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q)) =
      dyadicMeasure Q • ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  rw [integral_sub_right_eq_self
    (fun z ↦ g ((dyadicSidelength Q)⁻¹ • z)) (dyadicCenter Q),
    Measure.integral_comp_inv_smul_of_nonneg volume g (dyadicSidelength_pos Q).le,
    finrank_euclideanSpace_fin, dyadicMeasure_def]

/-- Change of variables `x = x_Q + ℓ(Q) y` in Bochner integrals on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_comp_sidelength_add_center {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : DyadicCubeIdx d) (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y : EuclideanSpace ℝ (Fin d), g (dyadicCenter Q + dyadicSidelength Q • y) =
      (dyadicMeasure Q)⁻¹ • ∫ x : EuclideanSpace ℝ (Fin d), g x := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦
      g (dyadicCenter Q + dyadicSidelength Q • y)) =
      fun y ↦ g (dyadicSidelength Q • (y + (dyadicSidelength Q)⁻¹ • dyadicCenter Q)) := by
    ext y
    rw [smul_add, smul_inv_smul₀ (dyadicSidelength_pos Q).ne', add_comm]
  rw [h1, integral_add_right_eq_self
    (fun z ↦ g (dyadicSidelength Q • z)) ((dyadicSidelength Q)⁻¹ • dyadicCenter Q),
    Measure.integral_comp_smul_of_nonneg volume g (dyadicSidelength Q)
      (hR := (dyadicSidelength_pos Q).le),
    finrank_euclideanSpace_fin, dyadicMeasure_def]

/-- If `f Q` has zero integral, then `vaguelet f Q` also has zero integral. -/
theorem integral_vaguelet_eq_zero {d : ℕ}
    {f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ} (Q : DyadicCubeIdx d)
    (hint0 : ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x = 0 := by
  simp only [vaguelet_def]
  rw [integral_const_mul, integral_comp_inv_sidelength_sub_center, hint0, smul_zero, mul_zero]

end Papers.arxiv_2307_09525
