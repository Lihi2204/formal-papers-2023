module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.SingularSupport
public import TauCeti.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz

import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Cone-Supported Sobolev Spaces, Local Sobolev Spaces, and Fourier Products

This module sets up the functional-analytic spaces and Fourier-product framework of
Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low
regularity"* (`arXiv:2302.13772`, Sections 1–3 and 5):

* The Japanese bracket `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)` (`japaneseBracket`) and its elementary
  algebraic and Peetre-type inequalities.
* Polynomially bounded locally integrable functions (`IsPolyLocInt`) and their canonical embedding
  into tempered distributions (`temperedOfPolyLocInt`), covering `L^p`, weighted `L^2_s`, and
  locally integrable pseudofunctions.
* Cone-supported tempered distributions `𝒮'_Γ(E)` (`ConeTemperedDistribution`) and cone-supported
  Sobolev spaces `H^s_Γ(E)` (`ConeSobolevSpace`) for a closed convex cone `Γ : ProperCone ℝ E`,
  realized as closed `ℂ`-submodules of Mathlib's `BesselPotentialSpace E ℂ s 2` (`H^{s}(E)`), hence
  inheriting complete Hilbert/Banach space structure.
* Local Sobolev regularity `H^s_loc(E)` (`MemSobolevLoc`, `MemDistributionSobolevLoc`) for tempered
  and classical distributions.
* Critical Sobolev exponents `s_crit` (`criticalSobolevExponent`), `s_sob` (`sobolevThreshold1D`),
  and the 1D low-regularity well-posedness range (`LowRegularityAdmissible`).
* Salient (acute) cones (`IsAcuteCone`), compactness of `Γ ∩ (ξ - Γ)`, and the Fourier product
  (`fourierProduct`) on `H^s_Γ(E)` and `L^2(E)`.

## Main declarations

* `Papers.arxiv_2302_13772.japaneseBracket`: weight `⟨ξ⟩ = √(1 + ‖ξ‖ ^ 2)`.
* `Papers.arxiv_2302_13772.IsPolyLocInt`, `Papers.arxiv_2302_13772.temperedOfPolyLocInt`:
  polynomially weighted `L^1` functions embedded into `𝓢'(E, ℂ)`.
* `Papers.arxiv_2302_13772.ConeTemperedDistribution`:
  `𝒮'_Γ(E) = {u ∈ 𝓢'(E, ℂ) | dsupport (𝓕 u) ⊆ Γ}`.
* `Papers.arxiv_2302_13772.ConeSobolevSpace`:
  `H^s_Γ(E) = {f ∈ H^{s}(E) | dsupport (𝓕 f) ⊆ Γ}`.
* `Papers.arxiv_2302_13772.sobolevEmbed`, `Papers.arxiv_2302_13772.coneSobolevEmbed`:
  continuous norm-decreasing Sobolev embeddings `H^s ↪ H^{s'}` and `H^s_Γ ↪ H^{s'}_Γ`
  for `s' ≤ s`.
* `Papers.arxiv_2302_13772.MemSobolevLoc`, `Papers.arxiv_2302_13772.MemDistributionSobolevLoc`:
  local Sobolev spaces `H^s_loc(E)`.
* `Papers.arxiv_2302_13772.criticalSobolevExponent`,
  `Papers.arxiv_2302_13772.sobolevThreshold1D`,
  `Papers.arxiv_2302_13772.LowRegularityAdmissible`:
  critical exponents and 1D parameter range.
* `Papers.arxiv_2302_13772.IsAcuteCone`, `Papers.arxiv_2302_13772.isCompact_cone_inter_sub`,
  `Papers.arxiv_2302_13772.fourierProduct`: acute cones and Fourier product of distributions.

## Source correspondence

`main.tex`:
* Section 1 (`\label{sec:intronew}`, Eq. `\eqref{eq:sob}`): `criticalSobolevExponent`,
  `sobolevThreshold1D`.
* Section 2: `japaneseBracket`, `ConeSobolevSpace`, `MemSobolevLoc`,
  `MemDistributionSobolevLoc`.
* Section 3 (`\label{Sec:multiplication}`, Eq. `\eqref{eq:FourierProduct}`):
  `ConeTemperedDistribution`, `IsAcuteCone`,
  `isCompact_cone_inter_sub`, `fourierProduct`, `fourierProduct_eq_mul_of_memLp`.
* Section 5 (Eq. `\eqref{eq:rangesPS}`): `ConeSobolevSpace`, `LowRegularityAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ContDiff Distributions ENNReal
  FourierTransform NNReal RealInnerProductSpace SchwartzMap

/-! ### Japanese bracket and weight inequalities -/

section JapaneseBracket

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Japanese bracket `⟨ξ⟩ = √(1 + ‖ξ‖ ^ 2)`. -/
def japaneseBracket (x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

theorem japaneseBracket_def (x : E) :
    japaneseBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := rfl

@[simp, grind =]
theorem japaneseBracket_zero : japaneseBracket (0 : E) = 1 := by
  simp [japaneseBracket]

theorem japaneseBracket_pos (x : E) : 0 < japaneseBracket x := by
  rw [japaneseBracket_def]
  exact Real.sqrt_pos.mpr (by positivity)

theorem one_le_japaneseBracket (x : E) : 1 ≤ japaneseBracket x := by
  rw [japaneseBracket_def, Real.le_sqrt (by positivity) (by positivity)]
  linarith [sq_nonneg ‖x‖]

@[simp]
theorem japaneseBracket_sq (x : E) : japaneseBracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [japaneseBracket_def, Real.sq_sqrt (by positivity)]

theorem japaneseBracket_rpow_two_mul (x : E) (s : ℝ) :
    japaneseBracket x ^ (2 * s) = (1 + ‖x‖ ^ 2) ^ s := by
  have h1 : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  rw [japaneseBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul h1]
  ring_nf

theorem japaneseBracket_rpow_eq (x : E) (s : ℝ) :
    japaneseBracket x ^ s = (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  have h1 : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  rw [japaneseBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul h1]
  ring_nf

theorem norm_le_japaneseBracket (x : E) : ‖x‖ ≤ japaneseBracket x := by
  rw [japaneseBracket_def, Real.le_sqrt (norm_nonneg x) (by positivity)]
  linarith

theorem japaneseBracket_mono_of_norm_le {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    japaneseBracket x ≤ japaneseBracket y := by
  rw [japaneseBracket_def, japaneseBracket_def]
  exact Real.sqrt_le_sqrt (by gcongr)

theorem japaneseBracket_rpow_anti_of_norm_le {x y : E} {r : ℝ} (hr : r ≤ 0) (h : ‖x‖ ≤ ‖y‖) :
    japaneseBracket y ^ r ≤ japaneseBracket x ^ r :=
  Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos x) (japaneseBracket_mono_of_norm_le h) hr

theorem japaneseBracket_rpow_mono_of_norm_le {x y : E} {r : ℝ} (hr : 0 ≤ r) (h : ‖x‖ ≤ ‖y‖) :
    japaneseBracket x ^ r ≤ japaneseBracket y ^ r :=
  Real.rpow_le_rpow (japaneseBracket_pos x).le (japaneseBracket_mono_of_norm_le h) hr

theorem japaneseBracket_add_le_two_mul (x y : E) :
    japaneseBracket (x + y) ≤ Real.sqrt 2 * japaneseBracket x * japaneseBracket y := by
  have h1 : 1 + ‖x + y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    have htri : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h0 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  calc
    japaneseBracket (x + y) = Real.sqrt (1 + ‖x + y‖ ^ 2) := rfl
    _ ≤ Real.sqrt (2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * japaneseBracket x * japaneseBracket y := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      rfl

theorem continuous_japaneseBracket : Continuous (japaneseBracket : E → ℝ) := by
  unfold japaneseBracket
  fun_prop

end JapaneseBracket

/-! ### Polynomially weighted locally integrable functions as tempered distributions -/

section PolyLocInt

/-- A measurable function `f : E → ℂ` has polynomial `L¹`-growth (`IsPolyLocInt f`) if
`x ↦ ‖f x‖ * ⟨x⟩ ^ (-(N : ℝ))` is Lebesgue integrable on `E` for some `N : ℕ`. -/
def IsPolyLocInt {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (f : E → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧
    ∃ N : ℕ, Integrable (fun x : E ↦ ‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) volume

theorem isPolyLocInt_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (f : E → ℂ) :
    IsPolyLocInt f ↔
      AEStronglyMeasurable f volume ∧
        ∃ N : ℕ, Integrable (fun x : E ↦ ‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) volume :=
  Iff.rfl

theorem IsPolyLocInt.locallyIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {f : E → ℂ} (hf : IsPolyLocInt f) :
    LocallyIntegrable f volume := by
  obtain ⟨hmeas, N, hint⟩ := hf
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let B : ℝ := Real.sqrt (1 + (max R 0) ^ 2) ^ (N : ℝ)
  have hB : 0 ≤ B := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine (hint.norm.mul_const B).integrableOn.mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
  have hxR : ‖x‖ ≤ max R 0 := by
    have h1 := hR hxK
    rw [mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  have hbr : japaneseBracket x ≤ Real.sqrt (1 + (max R 0) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hpow : japaneseBracket x ^ (N : ℝ) ≤ B :=
    Real.rpow_le_rpow (japaneseBracket_pos x).le hbr (Nat.cast_nonneg N)
  have hpos1 : 0 < japaneseBracket x ^ (N : ℝ) := Real.rpow_pos_of_pos (japaneseBracket_pos x) _
  have hnonneg : 0 ≤ ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _)
  rw [Real.norm_of_nonneg hnonneg]
  calc
    ‖f x‖ = ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) * japaneseBracket x ^ (N : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero,
        mul_one]
    _ ≤ ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) * B := by gcongr

/-- Embedding a polynomially weighted `L¹` function `f : E → ℂ` into `𝓢'(E, ℂ)`. -/
def temperedOfPolyLocInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] (f : E → ℂ) (hf : IsPolyLocInt f) : 𝓢'(E, ℂ) :=
  by
    classical
    have hmeas := hf.1
    choose N hint using hf.2
    let s : Finset (ℕ × ℕ) := {(0, 0), (N, 0)}
    have hsemi_point' : ∀ (φ : 𝓢(E, ℂ)) (x : E),
        ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤
          2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := fun φ x ↦ by
      have hbr_le : japaneseBracket x ≤ 1 + ‖x‖ := by
        rw [japaneseBracket_def]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩
      have hpow : japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ N := by
        calc
          japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ (N : ℝ) :=
            Real.rpow_le_rpow (japaneseBracket_pos x).le hbr_le (Nat.cast_nonneg N)
          _ = (1 + ‖x‖) ^ N := Real.rpow_natCast _ _
      have h1plus : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
        by_cases hx1 : ‖x‖ ≤ 1
        · calc
            (1 + ‖x‖) ^ N ≤ (2 : ℝ) ^ N := by gcongr; linarith
            _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
              nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N, pow_nonneg (norm_nonneg x) N]
        · push Not at hx1
          calc
            (1 + ‖x‖) ^ N ≤ (2 * ‖x‖) ^ N := by gcongr; linarith
            _ = 2 ^ N * ‖x‖ ^ N := mul_pow 2 ‖x‖ N
            _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
              nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N]
      have h0 : ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
        have hle0 : ‖φ x‖ ≤ (schwartzSeminormFamily ℂ E ℂ (0, 0)) φ := by
          simpa using SchwartzMap.le_seminorm ℂ 0 0 φ x
        exact hle0.trans (Seminorm.le_def.mp
          (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [s] : (0, 0) ∈ s)) φ)
      have hN : ‖x‖ ^ N * ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ := by
        have hleN : ‖x‖ ^ N * ‖φ x‖ ≤ (schwartzSeminormFamily ℂ E ℂ (N, 0)) φ := by
          simpa using SchwartzMap.le_seminorm ℂ N 0 φ x
        exact hleN.trans (Seminorm.le_def.mp
          (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [s] : (N, 0) ∈ s)) φ)
      calc
        ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ ‖φ x‖ * (1 + ‖x‖) ^ N :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖φ x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) :=
          mul_le_mul_of_nonneg_left h1plus (norm_nonneg _)
        _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring
        _ ≤ 2 ^ N * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ +
              (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by gcongr
        _ = 2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by
          rw [pow_succ]; ring
    have hmul_int : ∀ φ : 𝓢(E, ℂ), Integrable (fun x : E ↦ φ x * f x) volume := fun φ ↦ by
      let C : ℝ := 2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)
      refine (hint.mul_const C).mono' (φ.continuous.aestronglyMeasurable.mul hmeas)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, mul_comm (‖f x‖ * _) C, ← mul_assoc]
      have hcancel : japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ)) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
      calc
        ‖φ x‖ * ‖f x‖ = ‖φ x‖ * 1 * ‖f x‖ := by ring
        _ = ‖φ x‖ * (japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ))) * ‖f x‖ := by
          rw [hcancel]
        _ = (‖φ x‖ * japaneseBracket x ^ (N : ℝ)) * (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) := by
          ring
        _ ≤ C * (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_right (hsemi_point' φ x)
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _))
        _ = C * ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) := by ring
    let L : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun φ ↦ ∫ x : E, φ x * f x
        map_add' := fun φ ψ ↦ by
          simp only [add_apply, add_mul]
          exact integral_add (hmul_int φ) (hmul_int ψ)
        map_smul' := fun c φ ↦ by
          simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
          exact integral_const_mul c _ }
    have hL_cont : Continuous L := by
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ)
        (norm_withSeminorms ℂ ℂ) L fun _ ↦ ?_
      refine ⟨s, ⟨2 ^ (N + 1) * ∫ x : E, ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)),
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _))⟩,
        fun φ ↦ ?_⟩
      change ‖∫ x : E, φ x * f x‖ ≤
        (2 ^ (N + 1) * ∫ x : E, ‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) *
          ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)
      calc
        ‖∫ x : E, φ x * f x‖ ≤ ∫ x : E, ‖φ x * f x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : E, (2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)) *
              (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) := by
          refine integral_mono (hmul_int φ).norm (hint.const_mul _) fun x ↦ ?_
          rw [norm_mul]
          have hcancel : japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ)) = 1 := by
            rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
          calc
            ‖φ x‖ * ‖f x‖ = (‖φ x‖ * japaneseBracket x ^ (N : ℝ)) *
                (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) := by
              calc
                ‖φ x‖ * ‖f x‖ = ‖φ x‖ * 1 * ‖f x‖ := by ring
                _ = ‖φ x‖ * (japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ))) *
                      ‖f x‖ := by rw [hcancel]
                _ = _ := by ring
            _ ≤ (2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ)) *
                  (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) :=
              mul_le_mul_of_nonneg_right (hsemi_point' φ x)
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _))
        _ = (2 ^ (N + 1) * ∫ x : E, ‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) *
              ((s.sup (schwartzSeminormFamily ℂ E ℂ)) φ) := by
          rw [integral_const_mul]
          ring
    exact ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
      { toLinearMap := L, cont := hL_cont }

theorem temperedOfPolyLocInt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] (f : E → ℂ) (hf : IsPolyLocInt f) (φ : 𝓢(E, ℂ)) :
    temperedOfPolyLocInt f hf φ = ∫ x : E, φ x * f x :=
  rfl

theorem integrable_japaneseBracket_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ}
    (hr : r < -(Module.finrank ℝ E : ℝ)) :
    Integrable (fun x : E ↦ japaneseBracket x ^ r) volume := by
  have hnr : (Module.finrank ℝ E : ℝ) < -r := by linarith
  have h1 : Integrable (fun x : E ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(-r) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (μ := volume) hnr
  convert h1 using 1
  ext x
  rw [neg_neg]
  exact japaneseBracket_rpow_eq x r

theorem isPolyLocInt_of_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f : E → ℂ}
    (hf : MemLp f p volume) : IsPolyLocInt f := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hfnorm : MemLp (fun x : E ↦ ‖f x‖) p volume := hf.norm
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · refine ⟨0, ?_⟩
    simpa using memLp_one_iff_integrable.mp hfnorm
  · obtain ⟨N, hN⟩ := exists_nat_gt (Module.finrank ℝ E : ℝ)
    refine ⟨N, ?_⟩
    let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hq_conj : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1
    have hq_ge_two : 2 ≤ q := by
      have hp_inv : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp2
      have hsub : 1 - p⁻¹ ≤ 1 - (2 : ℝ≥0∞)⁻¹ := tsub_le_tsub_left hp_inv 1
      have h2 : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by norm_num
      rw [← h2]
      exact ENNReal.inv_le_inv.mpr hsub
    have hq_ne_top : q ≠ ⊤ := by
      rw [ne_eq, ENNReal.inv_eq_top]
      exact (tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr hp_gt)).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hq_ne_top
    have hq_two : 2 ≤ q.toReal := by
      have := ENNReal.toReal_mono hq_ne_top hq_ge_two
      simpa using this
    have hbr_cont : Continuous (fun x : E ↦ japaneseBracket x ^ (-(N : ℝ))) :=
      continuous_japaneseBracket.rpow_const (fun x ↦ Or.inl (japaneseBracket_pos x).ne')
    have hbr_memLp : MemLp (fun x : E ↦ japaneseBracket x ^ (-(N : ℝ))) q volume := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by positivity) hq_ne_top
        hbr_cont.aestronglyMeasurable]
      have hint : Integrable (fun x : E ↦ japaneseBracket x ^ (-(N : ℝ) * q.toReal)) volume :=
        integrable_japaneseBracket_rpow (by nlinarith)
      have hfin := hint.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm,
        Real.nnNorm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _),
        Real.nnNorm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _),
        ← ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]
      refine ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ?_)
      dsimp
      rw [← Real.rpow_mul (japaneseBracket_pos x).le]
    convert hbr_memLp.integrable_mul hfnorm using 1
    ext x
    simp [mul_comm]

end PolyLocInt

/-! ### Cone-supported tempered distributions and cone-supported Sobolev spaces -/

section ConeSpaces

private theorem eq_toSchwartzComplex_re_add_I_smul_im {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : 𝓢(E, ℂ)} (hψ : HasCompactSupport (ψ : E → ℂ)) :
    ∃ φRe φIm : 𝓓((⊤ : Opens E), ℝ),
      tsupport (φRe : E → ℝ) ⊆ tsupport (ψ : E → ℂ) ∧
      tsupport (φIm : E → ℝ) ⊆ tsupport (ψ : E → ℂ) ∧
      ψ = TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φRe) +
        Complex.I •
          TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φIm) := by
  let φRe : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ (ψ x).re, Complex.reCLM.contDiff.comp (ψ.smooth ⊤),
      hψ.comp_left Complex.zero_re, fun _ _ ↦ trivial⟩
  let φIm : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ (ψ x).im, Complex.imCLM.contDiff.comp (ψ.smooth ⊤),
      hψ.comp_left Complex.zero_im, fun _ _ ↦ trivial⟩
  refine ⟨φRe, φIm, tsupport_comp_subset Complex.zero_re (ψ : E → ℂ),
    tsupport_comp_subset Complex.zero_im (ψ : E → ℂ), ?_⟩
  ext x
  simp only [add_apply, smul_apply, TestFunction.toSchwartzMapCLM_apply,
    TestFunction.postcompCLM_apply, smul_eq_mul]
  change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
  simpa [mul_comm] using (Complex.re_add_im (ψ x)).symm

theorem tempered_isVanishingOn_iff_toDistribution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : 𝓢'(E, F)) (U : Set E) :
    Distribution.IsVanishingOn u U ↔
      Distribution.IsVanishingOn (TemperedDistribution.toDistribution (⊤ : Opens E) u) U := by
  constructor
  · intro hu φ hφ
    rw [TemperedDistribution.toDistribution_apply]
    refine hu _ ?_
    have hfun : (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ) :
        E → ℂ) = Complex.ofReal ∘ (φ : E → ℝ) := by
      ext x
      simp [TestFunction.toSchwartzMapCLM_apply]
    rw [hfun]
    exact (tsupport_comp_subset Complex.ofReal_zero (φ : E → ℝ)).trans hφ
  · intro hu φ hφ
    let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have htend :
        Tendsto (fun N : ℕ ↦
          u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ))
          atTop (𝓝 (u φ)) :=
      u.continuous.continuousAt.tendsto.comp
        (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow χ φ)
    have hzero : ∀ N : ℕ,
        u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ) = 0 := by
      intro N
      set g : E → ℂ := fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)
      have hg : g.HasTemperateGrowth := by
        have hχ : (⇑χ).HasTemperateGrowth := χ.hasCompactSupport.hasTemperateGrowth χ.contDiff
        exact Complex.hasTemperateGrowth_ofReal.comp
          (hχ.comp (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
      set ψ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ g φ
      have hψ_coe : (ψ : E → ℂ) = fun x ↦ g x • φ x := funext fun x ↦
        SchwartzMap.smulLeftCLM_apply_apply hg φ x
      have hψ_comp : HasCompactSupport (ψ : E → ℂ) := by
        rw [hψ_coe]
        have hg_comp : HasCompactSupport g :=
          (χ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero N two_ne_zero))).comp_left
            Complex.ofReal_zero
        exact hg_comp.smul_right
      have hψ_supp : tsupport (ψ : E → ℂ) ⊆ U := by
        rw [hψ_coe]
        exact (tsupport_smul_subset_right g (φ : E → ℂ)).trans hφ
      obtain ⟨φRe, φIm, hRe, hIm, hsplit⟩ := eq_toSchwartzComplex_re_add_I_smul_im hψ_comp
      rw [hsplit, map_add, map_smul, ← TemperedDistribution.toDistribution_apply,
        ← TemperedDistribution.toDistribution_apply,
        hu φRe (hRe.trans hψ_supp), hu φIm (hIm.trans hψ_supp), smul_zero, add_zero]
    have htend0 :
        Tendsto (fun N : ℕ ↦
          u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ))
          atTop (𝓝 (0 : F)) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend0

theorem tempered_dsupport_eq_toDistribution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (u : 𝓢'(E, F)) :
    Distribution.dsupport u =
      Distribution.dsupport (TemperedDistribution.toDistribution (⊤ : Opens E) u) := by
  ext x
  simp only [Distribution.mem_dsupport_iff_not_isVanishingOn,
    tempered_isVanishingOn_iff_toDistribution]

theorem tempered_isVanishingOn_compl_dsupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (u : 𝓢'(E, F)) :
    Distribution.IsVanishingOn u (Distribution.dsupport u)ᶜ := by
  rw [tempered_isVanishingOn_iff_toDistribution, tempered_dsupport_eq_toDistribution]
  exact Distribution.isVanishingOn_compl_dsupport
    (TemperedDistribution.toDistribution (⊤ : Opens E) u)

theorem tempered_isVanishingOn_iff_disjoint_dsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : 𝓢'(E, F)) {U : Set E} (hU : IsOpen U) :
    Distribution.IsVanishingOn u U ↔ Disjoint U (Distribution.dsupport u) := by
  rw [tempered_isVanishingOn_iff_toDistribution, tempered_dsupport_eq_toDistribution]
  exact Distribution.isVanishingOn_iff_disjoint_dsupport
    (TemperedDistribution.toDistribution (⊤ : Opens E) u) hU

theorem tempered_isVanishingOn_of_dsupport_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : 𝓢'(E, F)} {K U : Set E} (hK : Distribution.dsupport u ⊆ K) (hU : U ⊆ Kᶜ) :
    Distribution.IsVanishingOn u U :=
  (tempered_isVanishingOn_compl_dsupport u).mono (hU.trans (compl_subset_compl.mpr hK))

theorem tempered_apply_eq_zero_of_disjoint_dsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : 𝓢'(E, F)} {φ : 𝓢(E, ℂ)}
    (h : Disjoint (tsupport (φ : E → ℂ)) (Distribution.dsupport u)) : u φ = 0 :=
  tempered_isVanishingOn_compl_dsupport u φ h.subset_compl_right

theorem tempered_apply_eq_apply_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : 𝓢'(E, F)} {φ ψ : 𝓢(E, ℂ)}
    (h : (φ : E → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport u)] ψ) : u φ = u ψ := by
  obtain ⟨U, hU, huU, hφψ⟩ := mem_nhdsSet_iff_exists.mp h
  rw [← sub_eq_zero, ← map_sub]
  refine tempered_apply_eq_zero_of_disjoint_dsupport (Disjoint.mono_left ?_ huU.disjoint_compl_left)
  refine closure_minimal (fun x hx hxU ↦ hx ?_) hU.isClosed_compl
  have hx' : φ x = ψ x := hφψ hxU
  simp [hx']

theorem tempered_dsupport_eq_empty_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (u : 𝓢'(E, F)) :
    Distribution.dsupport u = ∅ ↔ u = 0 := by
  rw [tempered_dsupport_eq_toDistribution, Distribution.dsupport_eq_empty_iff]
  constructor
  · intro h
    apply TemperedDistribution.toDistribution_injective
    ext φ
    rw [map_zero]
    exact congrFun h φ
  · intro hu
    subst hu
    simp

private theorem dsupport_tempered_add_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u v : 𝓢'(E, ℂ)) :
    Distribution.dsupport (u + v) ⊆ Distribution.dsupport u ∪ Distribution.dsupport v := by
  intro x hx
  by_contra hnot
  rw [mem_union, not_or] at hnot
  let U : Set E := (Distribution.dsupport u)ᶜ ∩ (Distribution.dsupport v)ᶜ
  have hU_open : IsOpen U :=
    (Distribution.isClosed_dsupport (f := u)).isOpen_compl.inter
      (Distribution.isClosed_dsupport (f := v)).isOpen_compl
  have hxU : x ∈ U := ⟨hnot.1, hnot.2⟩
  have hvan : Distribution.IsVanishingOn (u + v) U := fun φ hφ ↦ by
    have hu0 : u φ = 0 :=
      (tempered_isVanishingOn_compl_dsupport u) φ (hφ.trans inter_subset_left)
    have hv0 : v φ = 0 :=
      (tempered_isVanishingOn_compl_dsupport v) φ (hφ.trans inter_subset_right)
    simp [hu0, hv0]
  have hdisj := (tempered_isVanishingOn_iff_disjoint_dsupport (u + v) hU_open).mp hvan
  exact Set.disjoint_left.mp hdisj hxU hx

/-- The subspace `𝒮'_Γ(E) = {u ∈ 𝓢'(E, ℂ) | dsupport (𝓕 u) ⊆ Γ}` of tempered distributions whose
Fourier transform is supported in a closed convex cone `Γ : ProperCone ℝ E`. -/
def ConeTemperedDistribution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : ProperCone ℝ E) : Submodule ℂ (𝓢'(E, ℂ)) where
  carrier := {u : 𝓢'(E, ℂ) | Distribution.dsupport (FourierTransform.fourier u) ⊆ (Γ : Set E)}
  zero_mem' := by
    change Distribution.dsupport (FourierTransform.fourier (0 : 𝓢'(E, ℂ))) ⊆ (Γ : Set E)
    rw [FourierTransform.fourier_zero, (tempered_dsupport_eq_empty_iff 0).mpr rfl]
    exact empty_subset _
  add_mem' {u v} hu hv := by
    change Distribution.dsupport (FourierTransform.fourier (u + v)) ⊆ (Γ : Set E)
    rw [FourierTransform.fourier_add]
    exact (dsupport_tempered_add_subset _ _).trans (union_subset hu hv)
  smul_mem' c {u} hu := by
    change Distribution.dsupport (FourierTransform.fourier (c • u)) ⊆ (Γ : Set E)
    rw [FourierTransform.fourier_smul]
    intro x hx
    apply hu
    rw [Distribution.mem_dsupport_iff_forall_exists_ne] at hx ⊢
    intro s hxs hs
    obtain ⟨φ, hφs, hφne⟩ := hx s hxs hs
    refine ⟨φ, hφs, fun h0 ↦ hφne ?_⟩
    simp [h0]

@[simp, grind =]
theorem mem_coneTemperedDistribution_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Γ : ProperCone ℝ E} {u : 𝓢'(E, ℂ)} :
    u ∈ ConeTemperedDistribution Γ ↔
      Distribution.dsupport (FourierTransform.fourier u) ⊆ (Γ : Set E) := Iff.rfl

/-- `𝒮'_Γ(E)` is closed in the topology of `𝓢'(E, ℂ)`. -/
theorem isClosed_coneTemperedDistribution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Γ : ProperCone ℝ E) :
    IsClosed (ConeTemperedDistribution Γ : Set (𝓢'(E, ℂ))) := by
  have heq : (ConeTemperedDistribution Γ : Set (𝓢'(E, ℂ))) =
      ⋂ (φ : 𝓢(E, ℂ)) (_ : tsupport (φ : E → ℂ) ⊆ (Γ : Set E)ᶜ),
        {u : 𝓢'(E, ℂ) | (FourierTransform.fourier u) φ = 0} := by
    ext u
    simp only [SetLike.mem_coe, mem_coneTemperedDistribution_iff, mem_iInter]
    change Distribution.dsupport (FourierTransform.fourier u) ⊆ (Γ : Set E) ↔
      Distribution.IsVanishingOn (FourierTransform.fourier u) (Γ : Set E)ᶜ
    rw [tempered_isVanishingOn_iff_disjoint_dsupport _ Γ.isClosed.isOpen_compl,
      disjoint_compl_left_iff_subset]
  rw [heq]
  refine isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).continuous.comp
    (fourierCLM ℂ (𝓢'(E, ℂ))).continuous) continuous_const

/-- Fourier multipliers preserve `𝒮'_Γ(E)`. -/
theorem fourierMultiplierCLM_mem_coneTemperedDistribution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Γ : ProperCone ℝ E} {g : E → ℂ} (hg : g.HasTemperateGrowth) {u : 𝓢'(E, ℂ)}
    (hu : u ∈ ConeTemperedDistribution Γ) :
    TemperedDistribution.fourierMultiplierCLM ℂ g u ∈ ConeTemperedDistribution Γ := by
  rw [mem_coneTemperedDistribution_iff, TemperedDistribution.fourierMultiplierCLM_apply]
  have hinv : FourierTransform.fourier
      (FourierTransform.fourierInv
        (TemperedDistribution.smulLeftCLM ℂ g (FourierTransform.fourier u))) =
      TemperedDistribution.smulLeftCLM ℂ g (FourierTransform.fourier u) :=
    (fourierEquiv ℂ (𝓢'(E, ℂ))).apply_symm_apply _
  rw [hinv]
  exact (Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset hg).trans hu

/-- The cone-supported Sobolev space `H^s_Γ(E) = {f ∈ H^{s}(E) | dsupport (𝓕 f) ⊆ Γ}` as a
`ℂ`-submodule of `BesselPotentialSpace E ℂ s 2`. -/
def ConeSobolevSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : ProperCone ℝ E) (s : ℝ) : Submodule ℂ H^{s}(E) where
  carrier := {f : H^{s}(E) |
    Distribution.dsupport (FourierTransform.fourier (f : 𝓢'(E, ℂ))) ⊆ (Γ : Set E)}
  zero_mem' := by
    change (0 : 𝓢'(E, ℂ)) ∈ ConeTemperedDistribution Γ
    exact zero_mem _
  add_mem' {f g} hf hg := by
    change ((f + g : H^{s}(E)) : 𝓢'(E, ℂ)) ∈ ConeTemperedDistribution Γ
    rw [BesselPotentialSpace.toDistr_add]
    exact add_mem hf hg
  smul_mem' c {f} hf := by
    change ((c • f : H^{s}(E)) : 𝓢'(E, ℂ)) ∈ ConeTemperedDistribution Γ
    rw [BesselPotentialSpace.toDistr_smul]
    exact Submodule.smul_mem _ c hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[simp, grind =]
theorem mem_coneSobolevSpace_iff {Γ : ProperCone ℝ E} {s : ℝ} {f : H^{s}(E)} :
    f ∈ ConeSobolevSpace E Γ s ↔
      Distribution.dsupport (FourierTransform.fourier (f : 𝓢'(E, ℂ))) ⊆ (Γ : Set E) := Iff.rfl

/-- Coercion from `H^{s}(E)` to `𝓢'(E, ℂ)` is continuous. -/
theorem continuous_toDistr_besselPotentialSpace (s : ℝ) :
    Continuous (fun f : H^{s}(E) ↦ (f : 𝓢'(E, ℂ))) := by
  have heq : (fun f : H^{s}(E) ↦ (f : 𝓢'(E, ℂ))) =
      fun f ↦ TemperedDistribution.besselPotential E ℂ (-s)
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2
          (BesselPotentialSpace.toLpₗᵢ E ℂ s 2 f)) := by
    ext f : 1
    rw [MeasureTheory.Lp.toTemperedDistributionCLM_apply, BesselPotentialSpace.toLpₗᵢ_apply]
    exact f.besselPotential_neg_toLp_eq.symm
  rw [heq]
  exact (TemperedDistribution.besselPotential E ℂ (-s)).continuous.comp
    ((MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
      (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).continuous)

/-- `H^s_Γ(E)` is a closed `ℂ`-submodule of the Hilbert space `H^{s}(E)`. -/
theorem isClosed_coneSobolevSpace (Γ : ProperCone ℝ E) (s : ℝ) :
    IsClosed (ConeSobolevSpace E Γ s : Set H^{s}(E)) := by
  change IsClosed
    ((fun f : H^{s}(E) ↦ (f : 𝓢'(E, ℂ))) ⁻¹' (ConeTemperedDistribution Γ : Set (𝓢'(E, ℂ))))
  exact (isClosed_coneTemperedDistribution Γ).preimage (continuous_toDistr_besselPotentialSpace s)

instance instCompleteSpaceConeSobolevSpace (Γ : ProperCone ℝ E) (s : ℝ) :
    CompleteSpace (ConeSobolevSpace E Γ s) :=
  (isClosed_coneSobolevSpace Γ s).completeSpace_coe

/-- The frequency-weighted `L²` representative `𝓕 (besselPotential s f) = ⟨ξ⟩^s 𝓕 f` of
`f ∈ H^{s}(E)`. -/
def fourierWeightLp {s : ℝ} (f : H^{s}(E)) : Lp ℂ 2 (volume : Measure E) :=
  FourierTransform.fourier f.toLp

@[simp]
theorem norm_fourierWeightLp_eq {s : ℝ} (f : H^{s}(E)) :
    ‖fourierWeightLp f‖ = ‖f‖ :=
  f.norm_fourier_toLp_eq

theorem fourierWeightLp_toTemperedDistribution {s : ℝ} (f : H^{s}(E)) :
    (fourierWeightLp f : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun x : E ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)) (FourierTransform.fourier (f : 𝓢'(E, ℂ))) := by
  rw [fourierWeightLp, ← MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
    ← f.bessel_toDistr_eq_toLp,
    TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply]

theorem dsupport_fourierWeightLp_eq {s : ℝ} (f : H^{s}(E)) :
    Distribution.dsupport (fourierWeightLp f : 𝓢'(E, ℂ)) =
      Distribution.dsupport (FourierTransform.fourier (f : 𝓢'(E, ℂ))) := by
  have htemp1 : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have htemp2 : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [fourierWeightLp_toTemperedDistribution]
  refine Subset.antisymm
    (Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset htemp1) ?_
  have hinv : FourierTransform.fourier (f : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun x : E ↦ ((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ))
        (TemperedDistribution.smulLeftCLM ℂ
          (fun x : E ↦ ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ))
          (FourierTransform.fourier (f : 𝓢'(E, ℂ)))) := by
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htemp1 htemp2]
    have hmulC : ((fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))) = fun _ ↦ (1 : ℂ) := by
      ext x
      simp only [Pi.mul_apply]
      norm_cast
      rw [← Real.rpow_add (by positivity)]
      ring_nf
      simp
    rw [hmulC]
    simp
  conv_lhs => rw [hinv]
  exact Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset htemp2

/-- Continuous Sobolev embedding `H^{s}(E) →L[ℂ] H^{s'}(E)` for `s' ≤ s` with operator norm
at most `1`. -/
def sobolevEmbed {s' s : ℝ} (h : s' ≤ s) : H^{s}(E) →L[ℂ] H^{s'}(E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f.memSobolev_toDistr.mono h).toBesselPotentialSpace
      map_add' := fun f g ↦ by ext; simp
      map_smul' := fun c f ↦ by ext; simp }
    1
    (fun f ↦ by
      rw [one_mul]
      let u : H^{s'}(E) := (f.memSobolev_toDistr.mono h).toBesselPotentialSpace
      let g : E → ℂ := fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s' - s) / 2) : ℝ) : ℂ)
      have hg1 : g.HasTemperateGrowth := by dsimp [g]; fun_prop
      have hg2 : ∀ x : E, ‖g x‖ ≤ 1 := fun x ↦ by
        dsimp [g]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)
      have hg_top : MemLp g ⊤ volume :=
        memLp_top_of_bound hg1.1.continuous.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg2)
      have hFourier_eq : FourierTransform.fourier u.toLp =
          (hg_top.toLp g) • (FourierTransform.fourier f.toLp) := by
        apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
        change MeasureTheory.Lp.toTemperedDistribution (FourierTransform.fourier u.toLp) =
          MeasureTheory.Lp.toTemperedDistribution
            ((hg_top.toLp g) • (FourierTransform.fourier f.toLp))
        rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq hg1]
        change (fourierWeightLp u : 𝓢'(E, ℂ)) =
          TemperedDistribution.smulLeftCLM ℂ g (fourierWeightLp f : 𝓢'(E, ℂ))
        rw [fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution,
          TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) hg1]
        have hu_distr : (u : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ)) := by simp [u]
        rw [hu_distr]
        refine congrArg (fun h ↦ TemperedDistribution.smulLeftCLM ℂ h
          (FourierTransform.fourier (f : 𝓢'(E, ℂ)))) ?_
        ext x
        simp only [Pi.mul_apply, g]
        norm_cast
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      change ‖u‖ ≤ ‖f‖
      rw [← u.norm_fourier_toLp_eq, ← f.norm_fourier_toLp_eq, hFourier_eq]
      calc
        ‖(hg_top.toLp g) • (FourierTransform.fourier f.toLp)‖
            ≤ ‖hg_top.toLp g‖ * ‖FourierTransform.fourier f.toLp‖ :=
          MeasureTheory.Lp.norm_smul_le _ _
        _ ≤ 1 * ‖FourierTransform.fourier f.toLp‖ := by
          gcongr
          rw [Lp.norm_toLp]
          have hbound : eLpNorm g ⊤ volume ≤ 1 :=
            (eLpNorm_le_of_ae_bound hg_top.aestronglyMeasurable
              (Filter.Eventually.of_forall hg2)).trans (by simp)
          exact (ENNReal.toReal_mono ENNReal.one_ne_top hbound).trans_eq ENNReal.toReal_one
        _ = ‖FourierTransform.fourier f.toLp‖ := one_mul _)

theorem sobolevEmbed_toDistr {s' s : ℝ} (h : s' ≤ s) (f : H^{s}(E)) :
    ((sobolevEmbed h f : H^{s'}(E)) : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ)) := by
  simp [sobolevEmbed]

theorem norm_sobolevEmbed_le {s' s : ℝ} (h : s' ≤ s) (f : H^{s}(E)) :
    ‖sobolevEmbed h f‖ ≤ ‖f‖ := by
  calc
    ‖sobolevEmbed h f‖ ≤ ‖sobolevEmbed h‖ * ‖f‖ := (sobolevEmbed h).le_opNorm f
    _ ≤ 1 * ‖f‖ := by
      gcongr
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    _ = ‖f‖ := one_mul _

/-- Membership preservation for `sobolevEmbed` on `ConeSobolevSpace E Γ s`. -/
theorem sobolevEmbed_mem_coneSobolevSpace {Γ : ProperCone ℝ E} {s' s : ℝ} (h : s' ≤ s)
    (f : ConeSobolevSpace E Γ s) :
    sobolevEmbed h f.1 ∈ ConeSobolevSpace E Γ s' := by
  rw [mem_coneSobolevSpace_iff, sobolevEmbed_toDistr h]
  exact f.2

/-- Continuous Sobolev embedding `H^s_Γ(E) →L[ℂ] H^{s'}_Γ(E)` for `s' ≤ s`. -/
def coneSobolevEmbed {Γ : ProperCone ℝ E} {s' s : ℝ} (h : s' ≤ s) :
    ConeSobolevSpace E Γ s →L[ℂ] ConeSobolevSpace E Γ s' where
  toFun f := ⟨sobolevEmbed h f.1, sobolevEmbed_mem_coneSobolevSpace h f⟩
  map_add' f g := Subtype.ext (map_add (sobolevEmbed h) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (sobolevEmbed h) c f.1)
  cont := ((sobolevEmbed h).continuous.comp continuous_subtype_val).subtype_mk _

theorem norm_coneSobolevEmbed_le {Γ : ProperCone ℝ E} {s' s : ℝ} (h : s' ≤ s)
    (f : ConeSobolevSpace E Γ s) :
    ‖coneSobolevEmbed h f‖ ≤ ‖f‖ :=
  norm_sobolevEmbed_le h f.1

@[simp]
theorem coneSobolevEmbed_toDistr {Γ : ProperCone ℝ E} {s' s : ℝ} (h : s' ≤ s)
    (f : ConeSobolevSpace E Γ s) :
    (((coneSobolevEmbed h f : ConeSobolevSpace E Γ s') : H^{s'}(E)) : 𝓢'(E, ℂ)) =
      (f.1 : 𝓢'(E, ℂ)) :=
  TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _

end ConeSpaces

/-! ### Local Sobolev spaces and critical Sobolev exponents -/

section LocalSobolevAndCritical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution `u : 𝓢'(E, ℂ)` belongs to the local Sobolev space `H^s_loc(E)` if
`ψ u ∈ H^s(E)` for every smooth compactly supported test function `ψ ∈ 𝓓(E, ℝ)`. -/
def MemSobolevLoc (s : ℝ) (u : 𝓢'(E, ℂ)) : Prop :=
  ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
    (TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (ψ x : ℂ)) u).MemSobolev s 2

end LocalSobolevAndCritical

section CutoffHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical embedding `𝓓(E, ℝ) → 𝓢(E, ℂ)` via `TestFunction.toSchwartzMapCLM`. -/
abbrev toSchwartzComplex (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓢(E, ℂ) :=
  TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)

theorem toSchwartzComplex_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    toSchwartzComplex φ x = (φ x : ℂ) := by
  simp [toSchwartzComplex, TestFunction.toSchwartzMapCLM_apply]

/-- Multiply a complex Schwartz function by a real test-function cutoff to obtain a complex test
function. -/
abbrev smulCutoffTest (χ : 𝓓((⊤ : Opens E), ℝ)) (φ : 𝓢(E, ℂ)) : 𝓓((⊤ : Opens E), ℂ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (φ.smooth ⊤)
    (TestFunction.postcompCLM Complex.ofRealCLM χ)

theorem smulCutoffTest_apply (χ : 𝓓((⊤ : Opens E), ℝ)) (φ : 𝓢(E, ℂ)) (x : E) :
    smulCutoffTest χ φ x = (χ x : ℂ) * φ x := by
  simp [smulCutoffTest, TestFunction.bilinLeftCLM_apply, TestFunction.postcompCLM_apply, mul_comm]

/-- Canonical cutoff extension `𝓓'(E, ℂ) → 𝓢'(E, ℂ)` by a real test function `χ ∈ 𝓓(E, ℝ)`,
via TauCeti's `Distribution.cutoffTempered`. -/
abbrev realCutoffTempered (χ : 𝓓((⊤ : Opens E), ℝ)) (T : 𝓓'((⊤ : Opens E), ℂ)) : 𝓢'(E, ℂ) :=
  T.cutoffTempered (TestFunction.postcompCLM Complex.ofRealCLM χ)

theorem realCutoffTempered_apply (χ : 𝓓((⊤ : Opens E), ℝ)) (T : 𝓓'((⊤ : Opens E), ℂ))
    (φ : 𝓢(E, ℂ)) :
    realCutoffTempered χ T φ = T.complexPairing (smulCutoffTest χ φ) :=
  Distribution.cutoffTempered_def T (TestFunction.postcompCLM Complex.ofRealCLM χ) φ

theorem realCutoffTempered_toDistribution
    (χ : 𝓓((⊤ : Opens E), ℝ)) (u : 𝓢'(E, ℂ)) :
    realCutoffTempered χ (TemperedDistribution.toDistribution (⊤ : Opens E) u) =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (χ x : ℂ)) u := by
  have h := Distribution.cutoffTempered_toDistribution (Ω := (⊤ : Opens E)) u
    (TestFunction.postcompCLM Complex.ofRealCLM χ)
  rw [realCutoffTempered, h]
  rfl

theorem toDistribution_realCutoffTempered (χ : 𝓓((⊤ : Opens E), ℝ)) (T : 𝓓'((⊤ : Opens E), ℂ)) :
    TemperedDistribution.toDistribution (⊤ : Opens E) (realCutoffTempered χ T) =
      Distribution.smulLeftCLM χ.contDiff T := by
  ext φ
  rw [TemperedDistribution.toDistribution_apply, Distribution.smulLeftCLM_apply,
    realCutoffTempered, Distribution.cutoffTempered_apply
      (χ := TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.smulLeftCLM χ.contDiff φ))]
  · exact Distribution.complexPairing_postcompCLM_ofRealCLM T _
  · intro x
    simp [TestFunction.postcompCLM_apply, TestFunction.smulLeftCLM_apply,
      TestFunction.toSchwartzMapCLM_apply]

end CutoffHelpers

section LocalSobolevAndCritical2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A classical distribution `T : 𝓓'(E, ℂ)` belongs to `H^s_loc(E)` if every cutoff `ψ T`
(extended canonically to `𝓢'(E, ℂ)` via `Distribution.cutoffTempered`) lies in `H^s(E)`. -/
def MemDistributionSobolevLoc (s : ℝ) (T : 𝓓'((⊤ : Opens E), ℂ)) : Prop :=
  ∀ ψ : 𝓓((⊤ : Opens E), ℝ), (realCutoffTempered ψ T).MemSobolev s 2

theorem memSobolevLoc_iff_memDistributionSobolevLoc (s : ℝ) (u : 𝓢'(E, ℂ)) :
    MemSobolevLoc s u ↔
      MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens E) u) := by
  unfold MemSobolevLoc MemDistributionSobolevLoc
  refine forall_congr' fun ψ ↦ ?_
  rw [realCutoffTempered_toDistribution]

theorem MemSobolevLoc.mono {s' s : ℝ} (h : s' ≤ s) {u : 𝓢'(E, ℂ)} (hu : MemSobolevLoc s u) :
    MemSobolevLoc s' u := fun ψ ↦
  (hu ψ).mono h

theorem MemSobolevLoc.add {s : ℝ} {u v : 𝓢'(E, ℂ)}
    (hu : MemSobolevLoc s u) (hv : MemSobolevLoc s v) : MemSobolevLoc s (u + v) := fun ψ ↦ by
  rw [map_add]
  exact (hu ψ).add (hv ψ)

theorem MemSobolevLoc.smul {s : ℝ} (c : ℂ) {u : 𝓢'(E, ℂ)}
    (hu : MemSobolevLoc s u) : MemSobolevLoc s (c • u) := fun ψ ↦ by
  rw [map_smul]
  exact (hu ψ).smul c

/-- Critical Sobolev exponent `s_crit = max(n/2 - 2/(p-1), (n+1)/4 - 1/(p-1), 0)` for local
well-posedness of `∂_t^2 u - Δ u = ± u^p` in `H^s(ℝ^n)` (Section 1). -/
def criticalSobolevExponent (n p : ℕ) : ℝ :=
  max ((n : ℝ) / 2 - 2 / ((p : ℝ) - 1))
    (max (((n : ℝ) + 1) / 4 - 1 / ((p : ℝ) - 1)) 0)

theorem criticalSobolevExponent_def (n p : ℕ) :
    criticalSobolevExponent n p =
      max ((n : ℝ) / 2 - 2 / ((p : ℝ) - 1))
        (max (((n : ℝ) + 1) / 4 - 1 / ((p : ℝ) - 1)) 0) :=
  rfl

/-- 1D Sobolev embedding threshold `s_sob = max(1/2 - 1/p, 0)` (Eq. `\eqref{eq:sob}`). -/
def sobolevThreshold1D (p : ℕ) : ℝ :=
  max (1 / 2 - 1 / (p : ℝ)) 0

theorem sobolevThreshold1D_def (p : ℕ) :
    sobolevThreshold1D p = max (1 / 2 - 1 / (p : ℝ)) 0 :=
  rfl

/-- Admissible pairs `(p, s)` for 1D low-regularity well-posedness in `H^s_Γ(ℝ)`
(Eq. `\eqref{eq:rangesPS}`): `p = 2` with `s > -1/2`, or `p ≥ 3` with `s > 1/2 - 1/(2p - 4)`. -/
def LowRegularityAdmissible (p : ℕ) (s : ℝ) : Prop :=
  (p = 2 ∧ -(1 / 2 : ℝ) < s) ∨ (3 ≤ p ∧ 1 / 2 - 1 / (2 * (p : ℝ) - 4) < s)

@[simp, grind =]
theorem lowRegularityAdmissible_iff {p : ℕ} {s : ℝ} :
    LowRegularityAdmissible p s ↔
      (p = 2 ∧ -(1 / 2 : ℝ) < s) ∨ (3 ≤ p ∧ 1 / 2 - 1 / (2 * (p : ℝ) - 4) < s) := Iff.rfl

theorem LowRegularityAdmissible.two_le {p : ℕ} {s : ℝ} (h : LowRegularityAdmissible p s) :
    2 ≤ p := by
  rcases h with ⟨rfl, _⟩ | ⟨hp, _⟩ <;> omega

theorem LowRegularityAdmissible.neg_half_lt {p : ℕ} {s : ℝ} (h : LowRegularityAdmissible p s) :
    -(1 / 2 : ℝ) < s := by
  rcases h with ⟨_, hs⟩ | ⟨hp, hs⟩
  · exact hs
  · have hp3 : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp
    have hden : (0 : ℝ) < 2 * (p : ℝ) - 4 := by linarith
    have hle : 1 / (2 * (p : ℝ) - 4) ≤ 1 / 2 := by
      rw [one_div_le_one_div hden (by positivity)]
      linarith
    linarith

/-- For `p = 2` and `p = 3`, `LowRegularityAdmissible p s` holds strictly below `s_sob(p)`
(`Section 6`, remark after Theorem `\ref{thm:1DNLW}`, lines 587–589). -/
theorem exists_lowRegularityAdmissible_lt_sobolevThreshold1D {p : ℕ} (hp : p = 2 ∨ p = 3) :
    ∃ s : ℝ, LowRegularityAdmissible p s ∧ s < sobolevThreshold1D p := by
  rcases hp with rfl | rfl
  · refine ⟨-(1 / 4 : ℝ), Or.inl ⟨rfl, by norm_num⟩, ?_⟩
    norm_num [sobolevThreshold1D]
  · refine ⟨1 / 12, Or.inr ⟨le_rfl, by norm_num⟩, ?_⟩
    norm_num [sobolevThreshold1D]

/-- In space dimension `n = 1` for `p ≥ 2`, `s_crit(1, p) ≤ s_sob(p)` (`Section 1`, lines
213–217). -/
theorem criticalSobolevExponent_one_le_sobolevThreshold1D {p : ℕ} (hp : 2 ≤ p) :
    criticalSobolevExponent 1 p ≤ sobolevThreshold1D p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := one_div_le_one_div_of_le hp1_pos (by linarith)
  have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by norm_num) hp1_pos.le
  rw [criticalSobolevExponent_def, sobolevThreshold1D_def]
  push_cast
  refine max_le (le_trans (by linarith) (le_max_left _ _))
    (max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _))

end LocalSobolevAndCritical2

/-! ### Acute (salient) cones and Fourier product -/

section AcuteConeAndFourierProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex cone `Γ : ProperCone ℝ E` is *acute* (salient / pointed) if `Γ ∩ (-Γ) = {0}`. -/
def IsAcuteCone (Γ : ProperCone ℝ E) : Prop :=
  ∀ x ∈ Γ, -x ∈ Γ → x = 0

/-- The positive half-line `[0, ∞)` as a `ProperCone ℝ ℝ`. -/
def nonnegHalfLineCone : ProperCone ℝ ℝ :=
  ProperCone.positive ℝ ℝ

@[simp, grind =]
theorem mem_nonnegHalfLineCone_iff {x : ℝ} : x ∈ nonnegHalfLineCone ↔ 0 ≤ x := Iff.rfl

theorem isAcuteCone_nonnegHalfLineCone : IsAcuteCone nonnegHalfLineCone := fun x hx hnx ↦ by
  rw [mem_nonnegHalfLineCone_iff] at hx hnx
  linarith

/-- The negative half-line `(-∞, 0]` as a `ProperCone ℝ ℝ`. -/
def nonposHalfLineCone : ProperCone ℝ ℝ :=
  (ProperCone.positive ℝ ℝ).comap (-ContinuousLinearMap.id ℝ ℝ)

@[simp, grind =]
theorem mem_nonposHalfLineCone_iff {x : ℝ} : x ∈ nonposHalfLineCone ↔ x ≤ 0 := by
  change 0 ≤ -x ↔ x ≤ 0
  constructor <;> intro h <;> linarith

theorem isAcuteCone_nonposHalfLineCone : IsAcuteCone nonposHalfLineCone := fun x hx hnx ↦ by
  rw [mem_nonposHalfLineCone_iff] at hx hnx
  linarith

/-- The zero cone `{0}` as a `ProperCone ℝ ℝ`. -/
def zeroHalfLineCone : ProperCone ℝ ℝ := ⊥

theorem isAcuteCone_zeroHalfLineCone : IsAcuteCone zeroHalfLineCone := fun _ hx _ ↦ hx

/-- For an acute closed convex cone `Γ` in a finite-dimensional inner product space `E` and any
`ξ : E`, the convolution slice `Γ ∩ (ξ - Γ)` is compact. -/
theorem isCompact_cone_inter_sub {Γ : ProperCone ℝ E} (hΓ : IsAcuteCone Γ) (ξ : E) :
    IsCompact ((Γ : Set E) ∩ ((fun y ↦ ξ - y) ⁻¹' (Γ : Set E))) := by
  have hclosed : IsClosed ((Γ : Set E) ∩ ((fun y ↦ ξ - y) ⁻¹' (Γ : Set E))) :=
    Γ.isClosed.inter (Γ.isClosed.preimage (continuous_const.sub continuous_id))
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨hclosed, ?_⟩
  by_contra hunb
  rw [isBounded_iff_forall_norm_le] at hunb
  push Not at hunb
  have hseq : ∀ k : ℕ, ∃ y ∈ (Γ : Set E) ∩ ((fun y ↦ ξ - y) ⁻¹' (Γ : Set E)),
      (k : ℝ) + 1 ≤ ‖y‖ := fun k ↦ by
    obtain ⟨y, hy, hyk⟩ := hunb ((k : ℝ) + 1)
    exact ⟨y, hy, hyk.le⟩
  choose y hy hy_norm using hseq
  let u : ℕ → E := fun k ↦ ‖y k‖⁻¹ • y k
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    have hpos : 0 < ‖y k‖ := lt_of_lt_of_le (by positivity) (hy_norm k)
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hw_sph, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hw_cone : w ∈ (Γ : Set E) := by
    refine Γ.isClosed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ ?_)
    have hpos : 0 ≤ ‖y (φ k)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    exact Γ.smul_mem (hy (φ k)).1 hpos
  have hnw_cone : -w ∈ (Γ : Set E) := by
    have hlim2 : Tendsto (fun k ↦ ‖y (φ k)‖⁻¹ • (ξ - y (φ k))) atTop (𝓝 (-w)) := by
      have hnorm_lim : Tendsto (fun k ↦ ‖y (φ k)‖⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge b
        refine ⟨N, fun k hk ↦ ?_⟩
        have hk' : (N : ℝ) ≤ φ k := Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
        linarith [hy_norm (φ k)]
      have hξ_lim : Tendsto (fun k ↦ ‖y (φ k)‖⁻¹ • ξ) atTop (𝓝 0) := by
        simpa using hnorm_lim.smul_const ξ
      have heq : (fun k ↦ ‖y (φ k)‖⁻¹ • (ξ - y (φ k))) =
          fun k ↦ ‖y (φ k)‖⁻¹ • ξ - u (φ k) := by
        ext k
        simp [u, smul_sub]
      rw [heq]
      simpa using hξ_lim.sub hφ_lim
    refine Γ.isClosed.mem_of_tendsto hlim2 (Filter.Eventually.of_forall fun k ↦ ?_)
    have hpos : 0 ≤ ‖y (φ k)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    exact Γ.smul_mem (hy (φ k)).2 hpos
  have hw0 : w = 0 := hΓ w hw_cone hnw_cone
  rw [mem_sphere_zero_iff_norm, hw0, norm_zero] at hw_sph
  norm_num at hw_sph

section FourierProd

variable [MeasurableSpace E] [BorelSpace E]

/-- Two tempered distributions `u, v : 𝓢'(E, ℂ)` admit a Fourier product `w : 𝓢'(E, ℂ)` in the
sense of Eq. `\eqref{eq:FourierProduct}` when their frequency representatives `fu, fv : E → ℂ`
have a.e.-defined convolution `fu ⋆ fv` of polynomial `L¹`-growth representing `𝓕 w`. -/
def HasFourierProduct (u v w : 𝓢'(E, ℂ)) : Prop :=
  ∃ (fu fv fw : E → ℂ) (hfu : IsPolyLocInt fu) (hfv : IsPolyLocInt fv) (hfw : IsPolyLocInt fw),
    FourierTransform.fourier u = temperedOfPolyLocInt fu hfu ∧
    FourierTransform.fourier v = temperedOfPolyLocInt fv hfv ∧
    (∀ᵐ ξ : E ∂volume, Integrable (fun η ↦ fu (ξ - η) * fv η) volume ∧
      fw ξ = ∫ η : E, fu (ξ - η) * fv η) ∧
    FourierTransform.fourier w = temperedOfPolyLocInt fw hfw

/-- The Fourier product `u · v = 𝓕⁻¹(𝓕 u * 𝓕 v)` (Eq. `\eqref{eq:FourierProduct}`) when the
frequency convolution exists in `𝓢'(E, ℂ)`. -/
def fourierProduct (u v : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  by
    classical
    exact if h : ∃ w : 𝓢'(E, ℂ), HasFourierProduct u v w then h.choose else 0

theorem fourierProduct_eq_of_hasFourierProduct {u v w : 𝓢'(E, ℂ)}
    (h : HasFourierProduct u v w) :
    fourierProduct u v = w := by
  classical
  have hex : ∃ w', HasFourierProduct u v w' := ⟨w, h⟩
  change (if h : ∃ w, HasFourierProduct u v w then h.choose else 0) = w
  split_ifs
  obtain ⟨fu, fv, fw₁, hfu₁, hfv₁, hfw₁, h𝓕u₁, h𝓕v₁, hconv₁, h𝓕₁⟩ := hex.choose_spec
  obtain ⟨gu, gv, gw₂, hgu₂, hgv₂, hgw₂, h𝓕u₂, h𝓕v₂, hconv₂, h𝓕₂⟩ := h
  apply (fourierEquiv ℂ (𝓢'(E, ℂ))).injective
  change FourierTransform.fourier hex.choose = FourierTransform.fourier w
  rw [h𝓕₁, h𝓕₂]
  ext φ
  rw [temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply]
  have hae_u : fu =ᵐ[volume] gu := by
    refine ae_eq_of_integral_contDiff_smul_eq hfu₁.locallyIntegrable hgu₂.locallyIntegrable
      fun ψ hψ hψc ↦ ?_
    let ψs : 𝓢(E, ℂ) :=
      (hψc.comp_left rfl).toSchwartzMap (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
    have hpair := congrFun (congrArg DFunLike.coe (h𝓕u₁.symm.trans h𝓕u₂)) ψs
    rw [temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply] at hpair
    exact hpair
  have hae_v : fv =ᵐ[volume] gv := by
    refine ae_eq_of_integral_contDiff_smul_eq hfv₁.locallyIntegrable hgv₂.locallyIntegrable
      fun ψ hψ hψc ↦ ?_
    let ψs : 𝓢(E, ℂ) :=
      (hψc.comp_left rfl).toSchwartzMap (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
    have hpair := congrFun (congrArg DFunLike.coe (h𝓕v₁.symm.trans h𝓕v₂)) ψs
    rw [temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply] at hpair
    exact hpair
  refine integral_congr_ae ?_
  filter_upwards [hconv₁, hconv₂] with ξ h1 h2
  congr 1
  rw [h1.2, h2.2]
  refine integral_congr_ae ?_
  have hae_shift : (fun η ↦ fu (ξ - η)) =ᵐ[volume] (fun η ↦ gu (ξ - η)) :=
    (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae_eq_comp hae_u
  filter_upwards [hae_shift, hae_v] with η hη1 hη2
  rw [hη1, hη2]

/-- **Remark `\ref{rem:FourierProduct}`(b)** (`arXiv:2302.13772`, Section 3):
For `u, v ∈ L^2(E)`, the `𝓢'`-convolution `𝓕 u * 𝓕 v` exists and coincides with the ordinary
`L^2` convolution, and by the exchange formula the Fourier product `u · v` coincides with the
ordinary pointwise product `u * v ∈ L^1(E) ⊂ 𝓢'(E)`. -/
theorem hasFourierProduct_mul_of_memLp {u v : E → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    HasFourierProduct
      (temperedOfPolyLocInt u (isPolyLocInt_of_memLp one_le_two le_rfl hu))
      (temperedOfPolyLocInt v (isPolyLocInt_of_memLp one_le_two le_rfl hv))
      (temperedOfPolyLocInt (fun x ↦ u x * v x)
        (isPolyLocInt_of_memLp le_rfl one_le_two
          (memLp_one_iff_integrable.mpr (hu.integrable_mul hv)))) := by
  let U : Lp ℂ 2 (volume : Measure E) := hu.toLp u
  let V : Lp ℂ 2 (volume : Measure E) := hv.toLp v
  let fu : E → ℂ := (𝓕 U : Lp ℂ 2 (volume : Measure E))
  let fv : E → ℂ := (𝓕 V : Lp ℂ 2 (volume : Measure E))
  have hpu := isPolyLocInt_of_memLp one_le_two le_rfl hu
  have hpv := isPolyLocInt_of_memLp one_le_two le_rfl hv
  have hpuv := isPolyLocInt_of_memLp le_rfl one_le_two
    (memLp_one_iff_integrable.mpr (hu.integrable_mul hv))
  have hfu : IsPolyLocInt fu := isPolyLocInt_of_memLp one_le_two le_rfl (Lp.memLp (𝓕 U))
  have hfv : IsPolyLocInt fv := isPolyLocInt_of_memLp one_le_two le_rfl (Lp.memLp (𝓕 V))
  have hU_distr : (U : 𝓢'(E, ℂ)) = temperedOfPolyLocInt u hpu := by
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, temperedOfPolyLocInt_apply]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  have hV_distr : (V : 𝓢'(E, ℂ)) = temperedOfPolyLocInt v hpv := by
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, temperedOfPolyLocInt_apply]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  have h𝓕u : FourierTransform.fourier (temperedOfPolyLocInt u hpu) =
      temperedOfPolyLocInt fu hfu := by
    rw [← hU_distr, MeasureTheory.Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, temperedOfPolyLocInt_apply]
    rfl
  have h𝓕v : FourierTransform.fourier (temperedOfPolyLocInt v hpv) =
      temperedOfPolyLocInt fv hfv := by
    rw [← hV_distr, MeasureTheory.Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, temperedOfPolyLocInt_apply]
    rfl
  have hconv_int : ∀ ξ : E, Integrable (fun η : E ↦ fu (ξ - η) * fv η) volume := fun ξ ↦
    ((Lp.memLp (𝓕 U)).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume ξ)).integrable_mul (Lp.memLp (𝓕 V))
  let fw : E → ℂ := fun ξ ↦ ∫ η : E, fu (ξ - η) * fv η
  have hfw_meas : AEStronglyMeasurable fw volume := by
    let hmeasU := (Lp.memLp (𝓕 U)).aestronglyMeasurable
    let hmeasV := (Lp.memLp (𝓕 V)).aestronglyMeasurable
    let fu_m : E → ℂ := hmeasU.mk fu
    let fv_m : E → ℂ := hmeasV.mk fv
    have hjoint_m : StronglyMeasurable (fun q : E × E ↦ fu_m (q.1 - q.2) * fv_m q.2) :=
      (hmeasU.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.sub measurable_snd)).mul
        (hmeasV.stronglyMeasurable_mk.comp_measurable measurable_snd)
    have hfw_eq : fw =ᵐ[volume] fun ξ : E ↦ ∫ η : E, fu_m (ξ - η) * fv_m η := by
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      refine integral_congr_ae ?_
      have hae1 : (fun η : E ↦ fu (ξ - η)) =ᵐ[volume] fun η : E ↦ fu_m (ξ - η) :=
        (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae_eq_comp
          hmeasU.ae_eq_mk
      filter_upwards [hae1, hmeasV.ae_eq_mk] with η hη1 hη2
      dsimp [fv]
      rw [hη1, hη2]
    exact hjoint_m.integral_prod_right'.aestronglyMeasurable.congr hfw_eq.symm
  have hfw_bound : ∀ ξ : E, ‖fw ξ‖ ≤ ‖𝓕 U‖ * ‖𝓕 V‖ := fun ξ ↦ by
    have h1 : MemLp (fun η : E ↦ ‖fu (ξ - η)‖) 2 volume :=
      ((Lp.memLp (𝓕 U)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume ξ)).norm
    have h2 : MemLp (fun η : E ↦ ‖fv η‖) 2 volume := (Lp.memLp (𝓕 V)).norm
    have hcs : ∫ η : E, ‖fu (ξ - η)‖ * ‖fv η‖ ≤ ‖h1.toLp _‖ * ‖h2.toLp _‖ := by
      have hinner : inner ℝ (h1.toLp _) (h2.toLp _) = ∫ η : E, ‖fu (ξ - η)‖ * ‖fv η‖ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with η hη1 hη2
        rw [hη1, hη2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← hinner]
      exact real_inner_le_norm (h1.toLp _) (h2.toLp _)
    have hn1 : ‖h1.toLp _‖ = ‖𝓕 U‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
      · congr 1
        exact eLpNorm_comp_measurePreserving (p := 2) (Lp.memLp (𝓕 U)).aestronglyMeasurable
          (Measure.measurePreserving_sub_left volume ξ)
      · exact ((Lp.memLp (𝓕 U)).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume ξ)).aestronglyMeasurable
    have hn2 : ‖h2.toLp _‖ = ‖𝓕 V‖ := by
      dsimp [fv]
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
      exact (Lp.memLp (𝓕 V)).aestronglyMeasurable
    calc
      ‖fw ξ‖ ≤ ∫ η : E, ‖fu (ξ - η) * fv η‖ := norm_integral_le_integral_norm _
      _ = ∫ η : E, ‖fu (ξ - η)‖ * ‖fv η‖ := by simp only [norm_mul]
      _ ≤ ‖𝓕 U‖ * ‖𝓕 V‖ := by rw [← hn1, ← hn2]; exact hcs
  have hfw : IsPolyLocInt fw := by
    refine ⟨hfw_meas, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (Module.finrank ℝ E : ℝ)
    refine ⟨N, ?_⟩
    have hint_br : Integrable (fun ξ : E ↦ (‖𝓕 U‖ * ‖𝓕 V‖) * japaneseBracket ξ ^ (-(N : ℝ)))
        volume :=
      (integrable_japaneseBracket_rpow (by linarith)).const_mul (‖𝓕 U‖ * ‖𝓕 V‖)
    refine hint_br.mono'
      (hfw_meas.norm.mul
        ((Continuous.rpow_const (by unfold japaneseBracket; fun_prop)
          (fun x ↦ Or.inl (japaneseBracket_pos x).ne')).aestronglyMeasurable))
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))]
    exact mul_le_mul_of_nonneg_right (hfw_bound ξ)
      (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  unfold HasFourierProduct
  refine ⟨fu, fv, fw, hfu, hfv, hfw, h𝓕u, h𝓕v,
    Filter.Eventually.of_forall fun ξ ↦ ⟨hconv_int ξ, rfl⟩, ?_⟩
  ext φ
  rw [TemperedDistribution.fourier_apply, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply]
  have hprod_int : Integrable (fun x : E ↦ u x * v x) volume := hu.integrable_mul hv
  let e_neg : E → E → ℂ := fun y x ↦
    Complex.exp (2 * Real.pi * Complex.I * ((-inner ℝ y x : ℝ) : ℂ))
  have he_neg_norm : ∀ y x : E, ‖e_neg y x‖ = 1 := fun y x ↦ by
    dsimp [e_neg]
    have harg : 2 * Real.pi * Complex.I * ((-inner ℝ y x : ℝ) : ℂ) =
        ((2 * Real.pi * (-inner ℝ y x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have he_neg_cont : Continuous (fun q : E × E ↦ e_neg q.2 q.1) := by
    dsimp [e_neg]; fun_prop
  have hfub_int : Integrable
      (Function.uncurry fun x y : E ↦ φ y * (e_neg y x * (u x * v x)))
      (volume.prod volume) := by
    have hdom : Integrable (fun q : E × E ↦ ‖u q.1 * v q.1‖ * ‖φ q.2‖) (volume.prod volume) :=
      hprod_int.norm.mul_prod φ.integrable.norm
    refine hdom.mono'
      ((φ.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        (he_neg_cont.aestronglyMeasurable.mul
          (hprod_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)))
      (.of_forall fun q ↦ ?_)
    change ‖φ q.2 * (e_neg q.2 q.1 * (u q.1 * v q.1))‖ ≤ ‖u q.1 * v q.1‖ * ‖φ q.2‖
    rw [norm_mul, norm_mul, he_neg_norm, one_mul, mul_comm]
  have hLHS :
      (∫ x : E, (𝓕 φ) x * (u x * v x)) =
        ∫ y : E, φ y * (∫ x : E, e_neg y x * (u x * v x)) := by
    have h1 : (∫ x : E, (𝓕 φ) x * (u x * v x)) =
        ∫ x : E, ∫ y : E, φ y * (e_neg y x * (u x * v x)) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (FourierTransform.fourier (φ : E → ℂ)) x * (u x * v x) = _
      rw [Real.fourier_eq, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply]
      dsimp [e_neg]
      have hexp :
          Complex.exp ((2 * Real.pi * (-inner ℝ y x) : ℝ) * Complex.I) =
            Complex.exp (2 * Real.pi * Complex.I * ((-inner ℝ y x : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp]
      ring
    rw [h1, integral_integral_swap hfub_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [integral_const_mul]
  rw [hLHS]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  let e_pos : E → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ y x : ℝ) : ℂ))
  have he_pos_norm : ∀ x : E, ‖e_pos x‖ = 1 := fun x ↦ by
    dsimp [e_pos]
    have harg : 2 * Real.pi * Complex.I * ((inner ℝ y x : ℝ) : ℂ) =
        ((2 * Real.pi * inner ℝ y x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have he_pos_star : ∀ x : E, starRingEnd ℂ (e_pos x) = e_neg y x := fun x ↦ by
    dsimp [e_pos, e_neg]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofNat, mul_comm]
  let gy : E → ℂ := fun x ↦ e_pos x * starRingEnd ℂ (u x)
  have hgy : MemLp gy 2 volume := by
    have hgy_meas : AEStronglyMeasurable gy volume :=
      ((by dsimp [e_pos]; fun_prop : Continuous e_pos).aestronglyMeasurable).mul
        hu.aestronglyMeasurable.star
    exact hu.norm.mono' hgy_meas (Filter.Eventually.of_forall fun x ↦ by
      simp [gy, he_pos_norm])
  let Uy : Lp ℂ 2 (volume : Measure E) := hgy.toLp gy
  have hinner_eq : inner ℂ Uy V = ∫ x : E, e_neg y x * (u x * v x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgy.coeFn_toLp, hv.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp only [gy, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, he_pos_star]
    ring
  dsimp only
  rw [← hinner_eq, ← MeasureTheory.Lp.inner_fourier_eq Uy V, L2.inner_def]
  have hae_fourier_Uy :
      (fun η : E ↦ starRingEnd ℂ ((𝓕 Uy : Lp ℂ 2 (volume : Measure E)) η)) =ᵐ[volume]
      fun η : E ↦ fu (y - η) := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (𝓕 Uy)).star.locallyIntegrable (by norm_num))
      (((Lp.memLp (𝓕 U)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume y)).locallyIntegrable (by norm_num))
      fun ψ hψ hψc ↦ ?_
    let ψs_conj : 𝓢(E, ℂ) :=
      (hψc.comp_left rfl).toSchwartzMap
        (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ))
    let ψs_shift : 𝓢(E, ℂ) :=
      ((hψc.comp_homeomorph (Homeomorph.subLeft y)).comp_left rfl).toSchwartzMap
        ((Complex.ofRealCLM.contDiff).comp (hψ.comp (contDiff_const.sub contDiff_id)))
    have hL1 : (∫ η : E, ψ η • starRingEnd ℂ ((𝓕 Uy : Lp ℂ 2 (volume : Measure E)) η)) =
        starRingEnd ℂ (∫ η : E, ψs_conj η * (𝓕 Uy : Lp ℂ 2 (volume : Measure E)) η) := by
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      simp [ψs_conj]
    have hL2 : (∫ η : E, ψs_conj η * (𝓕 Uy : Lp ℂ 2 (volume : Measure E)) η) =
        ∫ x : E, (𝓕 ψs_conj) x * gy x := by
      have hpair := congrFun (congrArg DFunLike.coe
        (MeasureTheory.Lp.fourier_toTemperedDistribution_eq Uy).symm) ψs_conj
      rw [MeasureTheory.Lp.toTemperedDistribution_apply, TemperedDistribution.fourier_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply] at hpair
      have hpair' : (∫ η : E, ψs_conj η * (𝓕 Uy : Lp ℂ 2 (volume : Measure E)) η) =
          ∫ x : E, (𝓕 ψs_conj) x * (Uy : E → ℂ) x := by
        simpa [smul_eq_mul] using hpair
      rw [hpair']
      refine integral_congr_ae ?_
      filter_upwards [hgy.coeFn_toLp] with x hx
      rw [hx]
    have hF_shift : ∀ x : E,
        starRingEnd ℂ ((𝓕 ψs_conj) x) * e_neg y x = (𝓕 ψs_shift) x := by
      intro x
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
        ← integral_conj, ← integral_mul_const]
      have hsub : (∫ v : E, starRingEnd ℂ (Real.fourierChar (-inner ℝ v x) • ψs_conj v) *
          e_neg y x) =
          ∫ v : E, Real.fourierChar (-inner ℝ (y - v) x) • ψs_shift (y - v) := by
        refine integral_congr_ae (.of_forall fun v ↦ ?_)
        simp only [ψs_conj, ψs_shift, HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
          Homeomorph.subLeft_apply, Complex.ofRealCLM_apply, Circle.smul_def, smul_eq_mul,
          map_mul, Complex.conj_ofReal, sub_sub_cancel, Real.fourierChar_apply]
        dsimp [e_neg]
        rw [← Complex.exp_conj, mul_assoc, mul_comm (ψ v : ℂ), ← mul_assoc, ← Complex.exp_add]
        congr 2
        have hinner : inner ℝ (y - v) x = inner ℝ y x - inner ℝ v x := inner_sub_left y v x
        simp only [hinner, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [hsub]
      exact (Measure.measurePreserving_sub_left volume y).integral_comp
        (Homeomorph.subLeft y).measurableEmbedding
        (fun z : E ↦ Real.fourierChar (-inner ℝ z x) • ψs_shift z)
    have hL3 : starRingEnd ℂ (∫ x : E, (𝓕 ψs_conj) x * gy x) =
        ∫ x : E, (𝓕 ψs_shift) x * u x := by
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [gy, map_mul, starRingEnd_self_apply, he_pos_star]
      rw [← mul_assoc, hF_shift x]
    have hR : (∫ x : E, (𝓕 ψs_shift) x * u x) = ∫ η : E, ψ η • fu (y - η) := by
      have hpair := congrFun (congrArg DFunLike.coe
        (MeasureTheory.Lp.fourier_toTemperedDistribution_eq U)) ψs_shift
      rw [MeasureTheory.Lp.toTemperedDistribution_apply, TemperedDistribution.fourier_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply] at hpair
      have hpair' : (∫ x : E, (𝓕 ψs_shift) x * (U : E → ℂ) x) =
          ∫ ζ : E, ψs_shift ζ * fu ζ := by
        simpa [smul_eq_mul] using hpair
      have hu_eq : (∫ x : E, (𝓕 ψs_shift) x * u x) =
          ∫ x : E, (𝓕 ψs_shift) x * (U : E → ℂ) x := by
        refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp] with x hx
        rw [hx]
      rw [hu_eq, hpair']
      have hshift_int := (Measure.measurePreserving_sub_left volume y).integral_comp
        (Homeomorph.subLeft y).measurableEmbedding (fun η : E ↦ ψ η • fu (y - η))
      refine (integral_congr_ae (.of_forall fun ζ ↦ ?_)).trans hshift_int
      simp [ψs_shift]
    rw [hL1, hL2, hL3, hR]
  congr 1
  dsimp [fw, fv]
  refine integral_congr_ae ?_
  filter_upwards [hae_fourier_Uy] with η hη
  simp only [hη, mul_comm]

/-- **Remark `\ref{rem:FourierProduct}`(b)** (`arXiv:2302.13772`, Section 3):
On `L^2(E)`, the Fourier product `u · v` coincides with the ordinary pointwise product `u * v`. -/
theorem fourierProduct_eq_mul_of_memLp {u v : E → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    fourierProduct
      (temperedOfPolyLocInt u (isPolyLocInt_of_memLp one_le_two le_rfl hu))
      (temperedOfPolyLocInt v (isPolyLocInt_of_memLp one_le_two le_rfl hv)) =
      temperedOfPolyLocInt (fun x ↦ u x * v x)
        (isPolyLocInt_of_memLp le_rfl one_le_two
          (memLp_one_iff_integrable.mpr (hu.integrable_mul hv))) :=
  fourierProduct_eq_of_hasFourierProduct (hasFourierProduct_mul_of_memLp hu hv)

end FourierProd

end AcuteConeAndFourierProduct

end Papers.arxiv_2302_13772
