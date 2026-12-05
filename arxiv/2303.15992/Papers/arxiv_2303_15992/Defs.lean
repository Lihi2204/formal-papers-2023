module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import PaperLib.Dynamics.Circle.DenjoyKoksma
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Function Classes, Invariants, and Denjoy–Koksma Inequality with Singularity

This module defines the paper's core classes of observables, jump invariants, upper-density target
sets, and the Denjoy–Koksma inequality with an isolated singularity:

- **Piecewise smooth functions with rational discontinuities** (`IsPiecewiseSmoothRatDisc`,
  Definition 1.1, `\label{def_fct1}`): `1`-periodic functions smooth on `[0, 1) \ {x_1, ..., x_ν}`
  at rationals `0 ≤ x_1 < ... < x_ν < 1` (`ν ≥ 1`), with derivative extending to a function of
  bounded variation on `[0, 1)`, and at least one nonzero jump `A_i = lim_{δ → 0+} [f(x_i - δ) -
  f(x_i + δ)]`.
- **Smooth functions with rational logarithmic singularity** (`IsSmoothLogSingularity`,
  Definition 1.2, `\label{def_fct2}`): `1`-periodic zero-mean observables
  `f(x) = c_1 log ‖x - x_1‖ + c_2 log {x - x_1} + t(x)` away from `x_1 + ℤ` (and `t(x)` on
  `x_1 + ℤ`) with `x_1 ∈ ℚ` and `t` of bounded variation on `[0, 1)`, together with
  `IsSymmetricLogSingularity` (`c_2 = 0 ∧ c_1 ≠ 0`) and `IsAsymmetricLogSingularity` (`c_2 ≠ 0`).
- **Upper-density and Denjoy–Koksma target sets** (`birkhoffPosGeSet`, `birkhoffNegLeSet`,
  `cfScaleIndex`, `cfPartQuotPrefixSum`, `orbitMinDistToPoint`, `modOneBall`).
- **Denjoy–Koksma inequality with singularity** (Proposition 1.3, `\label{denj_koks_log}`):
  cutoff Denjoy–Koksma bound on `S_N(f, α, q)` via `Var_{[0, 1]}(f̃)` and `∫_{A_N} f`, its
  concrete specialization for all Definition 1.2 observables (whose cutoff variation is controlled
  by `sup_{[0,1) \ A_N} |f|`), and a counterexample demonstrating why the shifted-argument typo
  `{q + n α - x_1} ∉ A_N` in line 297 cannot prevent hitting the singularity at `x_1 = 1 / 2`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{def_fct1}` (Definition 1.1, lines 102–110): `IsPiecewiseSmoothRatDisc`,
    `HasRatBreakDecomp`, `breakJump`, `cumBreakJump`, `totalBreakJump`, `meanJumpMoment`.
  - `\label{def_fct2}` (Definition 1.2, lines 118–130): `IsSmoothLogSingularity`,
    `IsSymmetricLogSingularity`, `IsAsymmetricLogSingularity`.
  - Lines 156–157, 165–167, 250, 260, 327–334: `Dynamics.upperNaturalDensity`,
    `birkhoffPosGeSet`, `birkhoffNegLeSet`, `cfScaleIndex`, `cfPartQuotPrefixSum`,
    `orbitMinDistToPoint`, `modOneBall`.
  - `\label{denj_koks_log}` (Proposition 1.3, lines 294–319): `denjoyKoksma_singularity_cutoff`,
    `denjoyKoksma_singularity_bv_controlled`, `denjoyKoksma_singularity_log_observable`,
    `denjoyKoksma_singularity_log_observable_max`,
    `not_denjoyKoksma_singularity_of_shifted_avoidance`.

## Formalization notes

- In Proposition 1.3 (`\label{denj_koks_log}`, line 297), the orbit-avoidance condition is printed
  as `{q + nα - x₁} ∉ A_N` alongside `x₁ ∈ A_N ⊆ [0, 1)`; when `x₁ ≠ 0`, `{q + nα - x₁}` shifts
  the singularity from `x₁` to `0`, so `{q + nα - x₁} ∉ A_N` fails to keep `{q + nα}` out of
  `A_N` (`not_denjoyKoksma_singularity_of_shifted_avoidance`). The proof (line 1014) uses the
  intended condition `{q + nα} ∉ A_N`, and relies on `Var_{[0, 1]}(f̃)` being bounded by a constant
  multiple of `sup_{[0, 1) \ A_N} |f|` (established for every Definition 1.2 observable in
  `denjoyKoksma_singularity_log_observable`).
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open PaperLib PaperLib.Dynamics
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

section FunctionClasses

/-- One-sided jump `A(f, x₀) = lim_{δ → 0+} [f(x₀ - δ) - f(x₀ + δ)]`. -/
noncomputable def jumpAt (f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun δ ↦ f (x₀ - δ) - f (x₀ + δ))

/-- Unfolding identity for `jumpAt`. -/
lemma jumpAt_def (f : ℝ → ℝ) (x₀ : ℝ) :
    jumpAt f x₀ = limUnder (𝓝[>] (0 : ℝ)) (fun δ ↦ f (x₀ - δ) - f (x₀ + δ)) := rfl

/-- If `f` has left limit `L` and right limit `R` at `x₀`, then `jumpAt f x₀ = L - R`. -/
lemma jumpAt_eq_of_tendsto {f : ℝ → ℝ} {x₀ L R : ℝ}
    (hL : Tendsto f (𝓝[<] x₀) (𝓝 L)) (hR : Tendsto f (𝓝[>] x₀) (𝓝 R)) :
    jumpAt f x₀ = L - R := by
  have hsub_map : Tendsto (fun δ : ℝ ↦ x₀ - δ) (𝓝[>] (0 : ℝ)) (𝓝[<] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuousAt_id : ContinuousAt (fun x : ℝ ↦ x) 0).tendsto.mono_left nhdsWithin_le_nhds
      simpa [sub_zero] using (tendsto_const_nhds (x := x₀)).sub hid
    · exact eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by simp [Set.mem_Iio, hδ]
  have hadd_map : Tendsto (fun δ : ℝ ↦ x₀ + δ) (𝓝[>] (0 : ℝ)) (𝓝[>] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuousAt_id : ContinuousAt (fun x : ℝ ↦ x) 0).tendsto.mono_left nhdsWithin_le_nhds
      simpa [add_zero] using (tendsto_const_nhds (x := x₀)).add hid
    · exact eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by simp [Set.mem_Ioi, hδ]
  exact ((hL.comp hsub_map).sub (hR.comp hadd_map)).limUnder_eq

/-- Explicit rational-breakpoint smoothness predicate for a fixed partition
`0 ≤ x₀ < ... < x_{ν-1} < 1` and BV derivative extension `h`. -/
def HasRatBreakDecomp (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (h : ℝ → ℝ) : Prop :=
  Function.Periodic f 1 ∧ 1 ≤ ν ∧ StrictMono x ∧
  (∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i, t ≠ (x i : ℝ)) → DifferentiableAt ℝ f t) ∧
  BoundedVariationOn h (Set.Ico (0 : ℝ) 1) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i, t ≠ (x i : ℝ)) → deriv f t = h t) ∧
  ∃ i : Fin ν, ∃ L R : ℝ, Tendsto f (𝓝[<] (x i : ℝ)) (𝓝 L) ∧
    Tendsto f (𝓝[>] (x i : ℝ)) (𝓝 R) ∧ L - R ≠ 0

/-- `f : ℝ → ℝ` is a piecewise smooth function with rational discontinuities iff there exist
`ν ≥ 1`, rational breakpoints `0 ≤ x₁ < ... < x_ν < 1`, and a bounded-variation extension `h` on
`[0, 1)` satisfying `HasRatBreakDecomp f x h`. -/
def IsPiecewiseSmoothRatDisc (f : ℝ → ℝ) : Prop :=
  ∃ (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ), HasRatBreakDecomp f x h

/-- Jump `A_i = lim_{δ → 0+} [f(x_i - δ) - f(x_i + δ)]` at the `i`-th break point of `f`. -/
noncomputable def breakJump (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) : ℝ :=
  jumpAt f (x i : ℝ)

/-- Partial jump sum `c_i = ∑_{j ≤ i} A_j` for `i : Fin ν`. -/
noncomputable def cumBreakJump (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), breakJump f x j

/-- Total jump `∑_{i=1}^ν A_i`. -/
noncomputable def totalBreakJump (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) : ℝ :=
  ∑ i : Fin ν, breakJump f x i

/-- Mean jump moment `∑_{i=1}^ν c_i (x_i - x_{i-1})` with `x_0 := 0`. -/
noncomputable def meanJumpMoment (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) : ℝ :=
  ∑ i : Fin ν, cumBreakJump f x i *
    ((x i : ℝ) - if _h : i.1 = 0 then (0 : ℝ) else (x ⟨i.1 - 1, by omega⟩ : ℝ))

/-- Symmetric logarithmic kernel `x ↦ Real.log (Real.distInt x)` (taking `0` on `ℤ`). -/
noncomputable def symLogKernel (x : ℝ) : ℝ := Real.log (Real.distInt x)

/-- Asymmetric logarithmic kernel `x ↦ Real.log (Int.fract x)` (taking `0` on `ℤ`). -/
noncomputable def asymLogKernel (x : ℝ) : ℝ := Real.log (Int.fract x)

lemma symLogKernel_periodic : Function.Periodic symLogKernel 1 := fun x ↦ by
  dsimp only [symLogKernel]; rw [Real.distInt_add_one]

lemma asymLogKernel_periodic : Function.Periodic asymLogKernel 1 := fun x ↦ by
  dsimp only [asymLogKernel]; rw [Int.fract_add_one]

/-- `f : ℝ → ℝ` is a smooth `1`-periodic mean-zero function with a rational logarithmic singularity
at `x₁ ∈ ℚ` with coefficients `c₁, c₂ ∈ ℝ` and a `1`-periodic bounded-variation remainder
`t : ℝ → ℝ` on `[0, 1)`. -/
def IsSmoothLogSingularity (f : ℝ → ℝ) (c₁ c₂ : ℝ) (x₁ : ℚ) : Prop :=
  Function.Periodic f 1 ∧ IntegrableOn f (Set.Ico (0 : ℝ) 1) ∧
  (∫ x in Set.Ico (0 : ℝ) 1, f x = 0) ∧
  ∃ t : ℝ → ℝ, Function.Periodic t 1 ∧ BoundedVariationOn t (Set.Ico (0 : ℝ) 1) ∧
    (∀ x : ℝ, Int.fract (x - (x₁ : ℝ)) ≠ 0 →
      f x = c₁ * Real.log (Real.distInt (x - (x₁ : ℝ))) +
        c₂ * Real.log (Int.fract (x - (x₁ : ℝ))) + t x) ∧
    (∀ x : ℝ, Int.fract (x - (x₁ : ℝ)) = 0 → f x = t x)

/-- A smooth rational logarithmic singularity `IsSmoothLogSingularity f c₁ c₂ x₁` is **symmetric**
iff `c₂ = 0 ∧ c₁ ≠ 0`. -/
def IsSymmetricLogSingularity (f : ℝ → ℝ) (c₁ c₂ : ℝ) (x₁ : ℚ) : Prop :=
  IsSmoothLogSingularity f c₁ c₂ x₁ ∧ c₂ = 0 ∧ c₁ ≠ 0

/-- A smooth rational logarithmic singularity `IsSmoothLogSingularity f c₁ c₂ x₁` is **asymmetric**
iff `c₂ ≠ 0`. -/
def IsAsymmetricLogSingularity (f : ℝ → ℝ) (c₁ c₂ : ℝ) (x₁ : ℚ) : Prop :=
  IsSmoothLogSingularity f c₁ c₂ x₁ ∧ c₂ ≠ 0

end FunctionClasses

section DensityAndScaleHelpers

/-- Upper-density target set `{N ∈ ℕ | 1 ≤ N ∧ S_N(f, α, q) ≥ Φ N}`. -/
def birkhoffPosGeSet (f : ℝ → ℝ) (α q : ℝ) (Φ : ℕ → ℝ) : Set ℕ :=
  {N : ℕ | 1 ≤ N ∧ Φ N ≤ periodicBirkhoffSum f α q N}

/-- Lower-tail target set `{N ∈ ℕ | 1 ≤ N ∧ S_N(f, α, q) ≤ -Φ N}`. -/
def birkhoffNegLeSet (f : ℝ → ℝ) (α q : ℝ) (Φ : ℕ → ℝ) : Set ℕ :=
  {N : ℕ | 1 ≤ N ∧ periodicBirkhoffSum f α q N ≤ -Φ N}

/-- Scale index `K(N)` for irrational `α` and `N ≥ 1`, characterized by
`convDen α (K - 1) ≤ N < convDen α K`. -/
noncomputable def cfScaleIndex (α : ℝ) (N : ℕ) : ℕ :=
  sInf {K : ℕ | 1 ≤ K ∧ N < convDen α K}

/-- Partial-quotient prefix sum `∑_{i=1}^K a_i(α)`. -/
noncomputable def cfPartQuotPrefixSum (α : ℝ) (K : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i

/-- Orbit minimum distance `g(N) = min_{1 ≤ n ≤ N} ‖nα + q - x₁‖` (`0` when `N = 0`). -/
noncomputable def orbitMinDistToPoint (α q x₁ : ℝ) (N : ℕ) : ℝ :=
  if h : (Finset.Icc 1 N).Nonempty then
    (Finset.Icc 1 N).inf' h (fun n ↦ Real.distInt ((n : ℝ) * α + q - x₁))
  else 0

/-- Open circle arc `(x₁ - r, x₁ + r)` modulo `1` intersected with `[0, 1)`. -/
def modOneBall (x₁ r : ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (x - x₁) < r}

lemma measurableSet_modOneBall (x₁ r : ℝ) : MeasurableSet (modOneBall x₁ r) := by
  have hcont : Continuous fun x : ℝ ↦ Real.distInt (x - x₁) :=
    Real.continuous_distInt.comp (continuous_id.sub continuous_const)
  exact measurableSet_Ico.inter (measurableSet_lt hcont.measurable measurable_const)

lemma modOneBall_subset_Ico (x₁ r : ℝ) : modOneBall x₁ r ⊆ Set.Ico (0 : ℝ) 1 :=
  Set.sep_subset _ _

lemma cfScaleIndex_spec {α : ℝ} (hα : Irrational α) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ cfScaleIndex α N ∧ convDen α (cfScaleIndex α N - 1) ≤ N ∧
      N < convDen α (cfScaleIndex α N) := by
  have hL : ∀ k : ℕ, ((k : ℕ∞) ≤ cfLength α) := fun k ↦ by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hne : {K : ℕ | 1 ≤ K ∧ N < convDen α K}.Nonempty := by
    refine ⟨N + 1, by omega, ?_⟩
    exact lt_of_lt_of_le (by omega : N < N + 1) (le_convDen_of_le_cfLength (hL (N + 1)))
  have hmem := Nat.sInf_mem hne
  change 1 ≤ cfScaleIndex α N ∧ N < convDen α (cfScaleIndex α N) at hmem
  have hle : convDen α (cfScaleIndex α N - 1) ≤ N := by
    rcases Nat.eq_or_lt_of_le hmem.1 with heq | hlt
    · rw [← heq, Nat.sub_self, convDen_zero]; exact hN
    · by_contra hnot
      push Not at hnot
      have hmem' : cfScaleIndex α N - 1 ∈ {K : ℕ | 1 ≤ K ∧ N < convDen α K} := ⟨by omega, hnot⟩
      have hmin : cfScaleIndex α N ≤ cfScaleIndex α N - 1 := Nat.sInf_le hmem'
      omega
  exact ⟨hmem.1, hle, hmem.2⟩

lemma cfScaleIndex_eq_of_mem {α : ℝ} (hα : Irrational α) {K N : ℕ} (hK : 1 ≤ K)
    (hlo : convDen α (K - 1) ≤ N) (hhi : N < convDen α K) :
    cfScaleIndex α N = K := by
  have hN1 : 1 ≤ N := (one_le_convDen hα (K - 1)).trans hlo
  obtain ⟨_, hlo', hhi'⟩ := cfScaleIndex_spec hα hN1
  have hL : ∀ k : ℕ, ((k : ℕ∞) ≤ cfLength α) := fun k ↦ by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : cfScaleIndex α N ≤ K - 1 := by omega
    have hq : convDen α (cfScaleIndex α N) ≤ convDen α (K - 1) :=
      convDen_mono_of_le_cfLength hstep (hL (K - 1))
    omega
  · have hstep : K ≤ cfScaleIndex α N - 1 := by omega
    have hq : convDen α K ≤ convDen α (cfScaleIndex α N - 1) :=
      convDen_mono_of_le_cfLength hstep (hL (cfScaleIndex α N - 1))
    omega

lemma orbitMinDistToPoint_pos {α : ℝ} (hα : Irrational α) (q x₁ : ℚ) {N : ℕ} (hN : 1 ≤ N) :
    0 < orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  rw [orbitMinDistToPoint, dite_eq_left_of_eq_true (eq_true hne), Finset.lt_inf'_iff]
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
  obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine hα ⟨((m : ℚ) - q + x₁) / (n : ℚ), ?_⟩
  push_cast
  field_simp [hnR]
  linarith

lemma orbitMinDistToPoint_le_distInt {α q x₁ : ℝ} {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    orbitMinDistToPoint α q x₁ N ≤ Real.distInt ((n : ℝ) * α + q - x₁) := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1.trans hnN⟩⟩
  rw [orbitMinDistToPoint, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)

lemma orbitMinDistToPoint_le_half {α q x₁ : ℝ} (N : ℕ) :
    orbitMinDistToPoint α q x₁ N ≤ 1 / 2 := by
  by_cases hne : (Finset.Icc 1 N).Nonempty
  · rw [orbitMinDistToPoint, dite_eq_left_of_eq_true (eq_true hne)]
    exact (Finset.inf'_le _ hne.choose_spec).trans (Real.distInt_le_half _)
  · rw [orbitMinDistToPoint, dite_eq_right_of_eq_false (eq_false hne)]
    norm_num

lemma notMem_modOneBall_of_distInt_ge {x x₁ r : ℝ} (h : r ≤ Real.distInt (x - x₁)) :
    Int.fract x ∉ modOneBall x₁ r := by
  rintro ⟨_, hlt⟩
  have heq : Int.fract x - x₁ = (x - x₁) + ((-⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [heq, Real.distInt_add_intCast] at hlt
  linarith

lemma abs_periodicBirkhoffSum_indicator_Ico_eq_kron {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (α : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n : ℕ ↦ Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) -
        (N : ℝ) * (b - a)| =
      |periodicBirkhoffSum (fun x ↦ (Set.Ico a b).indicator 1 (Int.fract x) - (b - a)) α 0 N| := by
  have hint : ∫ x in Set.Ico (0 : ℝ) 1,
      ((Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) = 0 := by
    have heq : Set.EqOn (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a))
        (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) x - (b - a)) (Set.Ico (0 : ℝ) 1) :=
      fun x hx ↦ by dsimp only; rw [Int.fract_eq_self.mpr hx]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq]
    have hi1 : IntegrableOn (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) x) (Set.Ico (0 : ℝ) 1) :=
      (integrableOn_indicator_iff (measurableSet_Ico (a := a) (b := b)).nullMeasurableSet).mpr
        ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono_set
          Set.inter_subset_right)
    have hi2 : IntegrableOn (fun _ : ℝ ↦ (b - a)) (Set.Ico (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    rw [integral_sub hi1 hi2, MeasureTheory.setIntegral_indicator measurableSet_Ico,
      show (fun x ↦ (1 : ℝ → ℝ) x) = fun _ ↦ (1 : ℝ) from rfl,
      MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
      Set.Ico_inter_Ico, max_eq_right ha0, min_eq_right hb1, Real.volume_real_Ico_of_le hab,
      Real.volume_real_Ico_of_le zero_le_one]
    simp
  rw [periodicBirkhoffSum_def, hint, mul_zero, sub_zero]
  simp only [add_zero, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  rw [Finset.card_filter]
  push_cast
  have hsum : ∑ x ∈ Finset.Icc 1 N, (if Int.fract ((x : ℝ) * α) ∈ Set.Ico a b then (1 : ℝ) else 0) =
      ∑ x ∈ Finset.Icc 1 N, (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract (α * (x : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm α (n : ℝ)]
    by_cases hn : Int.fract ((n : ℝ) * α) ∈ Set.Ico a b
    · simp [hn]
    · simp [hn]
  rw [hsum]
  ring_nf

end DensityAndScaleHelpers

section DenjoyKoksmaWithSingularity

private lemma distInt_on_first_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.distInt u = u := by
  have h := Real.distInt_eq_abs_sub_int_of_le_half (y := u) (m := 0)
    (by simp only [Int.cast_zero, sub_zero, abs_of_nonneg hu0]; exact hu1)
  simpa [abs_of_nonneg hu0] using h

private lemma distInt_on_second_half {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    Real.distInt u = 1 - u := by
  have h := Real.distInt_eq_abs_sub_int_of_le_half (y := u) (m := 1)
    (by rw [Int.cast_one, abs_le]; constructor <;> linarith)
  simpa [abs_of_nonpos (by linarith : u - 1 ≤ 0)] using h

/-- The cutoff indicator `x ↦ if Int.fract x ∈ modOneBall x₁ r then 0 else 1` has total variation
at most `2` on `[0, 1]`. -/
lemma eVariationOn_modOneBall_indicator_le (x₁ r : ℝ) :
    eVariationOn (fun x : ℝ ↦ (modOneBall x₁ r)ᶜ.indicator (1 : ℝ → ℝ) (Int.fract x))
        (Set.Icc 0 1) ≤ 2 := by
  classical
  let g : ℝ → ℝ := fun x ↦ if Real.distInt (x - x₁) < r then (0 : ℝ) else 1
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp only [g]; rw [show x + 1 - x₁ = (x - x₁) + ((1 : ℤ) : ℝ) by push_cast; ring,
      Real.distInt_add_intCast]
  have hcongr : Set.EqOn (fun x : ℝ ↦ (modOneBall x₁ r)ᶜ.indicator (1 : ℝ → ℝ) (Int.fract x)) g
      (Set.Icc 0 1) := fun x _ ↦ by
    dsimp only [g]
    have heq : Int.fract x ∈ modOneBall x₁ r ↔ Real.distInt (x - x₁) < r := by
      have hdist : Real.distInt (Int.fract x - x₁) = Real.distInt (x - x₁) := by
        rw [show Int.fract x - x₁ = (x - x₁) + ((-⌊x⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
          Real.distInt_add_intCast]
      exact ⟨fun ⟨_, h⟩ ↦ hdist ▸ h,
        fun h ↦ ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, hdist.symm ▸ h⟩⟩
    by_cases hmem : Int.fract x ∈ modOneBall x₁ r
    · have hlt : Real.distInt (x - x₁) < r := heq.mp hmem
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), ite_eq_left hlt]
    · have hnot : ¬ Real.distInt (x - x₁) < r := fun hlt ↦ hmem (heq.mpr hlt)
      rw [Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_right hnot]
  rw [eVariationOn.congr hcongr, ← eVariationOn_Icc_add_one_eq_of_periodic hg_per x₁]
  have hsplit := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := x₁) (b := x₁ + 1 / 2)
    (c := x₁ + 1) (by linarith) (by linarith) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  have hleft_mono : MonotoneOn g (Set.Icc x₁ (x₁ + 1 / 2)) := fun x hx y hy hxy ↦ by
    dsimp only [g]
    have hx0 : 0 ≤ x - x₁ := by linarith [hx.1]
    have hx1 : x - x₁ ≤ 1 / 2 := by linarith [hx.2]
    have hy0 : 0 ≤ y - x₁ := by linarith [hy.1]
    have hy1 : y - x₁ ≤ 1 / 2 := by linarith [hy.2]
    rw [distInt_on_first_half hx0 hx1, distInt_on_first_half hy0 hy1]
    split_ifs with hxlt hylt
    · exact le_rfl
    · exact zero_le_one
    · linarith
    · exact le_rfl
  have hright_anti : MonotoneOn (fun x ↦ 1 - g x) (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) :=
    fun x hx y hy hxy ↦ by
      dsimp only [g]
      have hx0 : 1 / 2 ≤ x - x₁ := by linarith [hx.1]
      have hx1 : x - x₁ ≤ 1 := by linarith [hx.2]
      have hy0 : 1 / 2 ≤ y - x₁ := by linarith [hy.1]
      have hy1 : y - x₁ ≤ 1 := by linarith [hy.2]
      rw [distInt_on_second_half hx0 hx1, distInt_on_second_half hy0 hy1]
      split_ifs with hxlt hylt
      · norm_num
      · exact False.elim (hylt (by linarith))
      · norm_num
      · norm_num
  have hv1 : eVariationOn g (Set.Icc x₁ (x₁ + 1 / 2)) ≤ 1 := by
    have heq := hleft_mono.eVariationOn_eq
      (⟨le_rfl, by linarith⟩ : x₁ ∈ Set.Icc x₁ (x₁ + 1 / 2))
      (⟨by linarith, le_rfl⟩ : x₁ + 1 / 2 ∈ Set.Icc x₁ (x₁ + 1 / 2))
    rw [Set.inter_self] at heq
    rw [heq, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]; split_ifs <;> norm_num
  have hv2 : eVariationOn g (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) ≤ 1 := by
    have heq := hright_anti.eVariationOn_eq
      (⟨le_rfl, by linarith⟩ : x₁ + 1 / 2 ∈ Set.Icc (x₁ + 1 / 2) (x₁ + 1))
      (⟨by linarith, le_rfl⟩ : x₁ + 1 ∈ Set.Icc (x₁ + 1 / 2) (x₁ + 1))
    rw [Set.inter_self] at heq
    have heq_ed : eVariationOn g (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) =
        eVariationOn (fun x ↦ 1 - g x) (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) := by
      refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show (1 - g (p.2.1 (i + 1))) - (1 - g (p.2.1 i)) = -(g (p.2.1 (i + 1)) - g (p.2.1 i))
          by ring, abs_neg]
    rw [heq_ed, heq, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]; split_ifs <;> norm_num
  exact (add_le_add hv1 hv2).trans (by norm_num)

private lemma eVariationOn_clampedSymLog_le (x₁ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    eVariationOn (fun x : ℝ ↦ Real.log (max (Real.distInt (x - x₁)) r)) (Set.Icc 0 1) ≤
      ENNReal.ofReal (2 * (-Real.log r)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (max (Real.distInt (x - x₁)) r)
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp only [g]; rw [show x + 1 - x₁ = (x - x₁) + ((1 : ℤ) : ℝ) by push_cast; ring,
      Real.distInt_add_intCast]
  rw [← eVariationOn_Icc_add_one_eq_of_periodic hg_per x₁]
  have hsplit := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := x₁) (b := x₁ + 1 / 2)
    (c := x₁ + 1) (by linarith) (by linarith) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  have hleft_mono : MonotoneOn g (Set.Icc x₁ (x₁ + 1 / 2)) := fun x hx y hy hxy ↦ by
    dsimp only [g]
    rw [distInt_on_first_half (by linarith [hx.1]) (by linarith [hx.2]),
      distInt_on_first_half (by linarith [hy.1]) (by linarith [hy.2])]
    exact Real.log_le_log (lt_of_lt_of_le hr0 (le_max_right _ _))
      (max_le_max_right r (by linarith))
  have hright_anti : MonotoneOn (fun x ↦ -g x) (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) :=
    fun x hx y hy hxy ↦ by
      dsimp only [g]
      rw [distInt_on_second_half (by linarith [hx.1]) (by linarith [hx.2]),
        distInt_on_second_half (by linarith [hy.1]) (by linarith [hy.2]), neg_le_neg_iff]
      exact Real.log_le_log (lt_of_lt_of_le hr0 (le_max_right _ _))
        (max_le_max_right r (by linarith))
  have hv1 : eVariationOn g (Set.Icc x₁ (x₁ + 1 / 2)) ≤ ENNReal.ofReal (-Real.log r) := by
    have heq := hleft_mono.eVariationOn_eq
      (⟨le_rfl, by linarith⟩ : x₁ ∈ Set.Icc x₁ (x₁ + 1 / 2))
      (⟨by linarith, le_rfl⟩ : x₁ + 1 / 2 ∈ Set.Icc x₁ (x₁ + 1 / 2))
    rw [Set.inter_self] at heq
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]
    rw [show x₁ + 1 / 2 - x₁ = (1 / 2 : ℝ) by ring, show x₁ - x₁ = (0 : ℝ) by ring,
      distInt_on_first_half (by norm_num) (by norm_num),
      distInt_on_first_half le_rfl (by norm_num),
      max_eq_left hr1, max_eq_right hr0.le]
    have hlog12 : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hv2 : eVariationOn g (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) ≤ ENNReal.ofReal (-Real.log r) := by
    have heq := hright_anti.eVariationOn_eq
      (⟨le_rfl, by linarith⟩ : x₁ + 1 / 2 ∈ Set.Icc (x₁ + 1 / 2) (x₁ + 1))
      (⟨by linarith, le_rfl⟩ : x₁ + 1 ∈ Set.Icc (x₁ + 1 / 2) (x₁ + 1))
    rw [Set.inter_self] at heq
    have heq_ed : eVariationOn g (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) =
        eVariationOn (fun x ↦ -g x) (Set.Icc (x₁ + 1 / 2) (x₁ + 1)) := by
      refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show (-g (p.2.1 (i + 1))) - (-g (p.2.1 i)) = -(g (p.2.1 (i + 1)) - g (p.2.1 i)) by ring,
        abs_neg]
    rw [heq_ed, heq]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]
    rw [show x₁ + 1 - x₁ = (1 : ℝ) by ring, show x₁ + 1 / 2 - x₁ = (1 / 2 : ℝ) by ring,
      distInt_on_second_half (by norm_num) le_rfl,
      distInt_on_second_half le_rfl (by norm_num),
      sub_self, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring, max_eq_right hr0.le, max_eq_left hr1]
    have hlog12 : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hlogr : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith))
  refine (add_le_add hv1 hv2).trans ?_
  rw [← ENNReal.ofReal_add hlogr hlogr]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma eVariationOn_clampedAsymLog_le (x₁ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    eVariationOn (fun x : ℝ ↦ Real.log (max (Int.fract (x - x₁)) r)) (Set.Icc 0 1) ≤
      ENNReal.ofReal (2 * (-Real.log r)) := by
  let g₀ : ℝ → ℝ := fun y ↦ Real.log (max (Int.fract y) r)
  have hg₀_per : Function.Periodic g₀ 1 := fun y ↦ by dsimp only [g₀]; rw [Int.fract_add_one]
  let g : ℝ → ℝ := fun x ↦ g₀ (x - x₁)
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp only [g]; rw [show x + 1 - x₁ = (x - x₁) + 1 by ring, hg₀_per]
  have hIco_01 : eVariationOn g₀ (Set.Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (-Real.log r) := by
    have hg_mono : MonotoneOn g₀ (Set.Ico (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
      dsimp only [g₀]
      rw [Int.fract_eq_self.mpr hx, Int.fract_eq_self.mpr hy]
      exact Real.log_le_log (lt_of_lt_of_le hr0 (le_max_right _ _)) (max_le_max_right r hxy)
    refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
    have hterm : ∀ i ∈ Finset.range n,
        edist (g₀ (u (i + 1))) (g₀ (u i)) = ENNReal.ofReal (g₀ (u (i + 1)) - g₀ (u i)) :=
      fun i _ ↦ by
        have hle_i := hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_i)]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))),
      Finset.sum_range_sub (fun i ↦ g₀ (u i))]
    have hhi : g₀ (u n) ≤ 0 := by
      dsimp only [g₀]
      rw [Int.fract_eq_self.mpr (hu_mem n)]
      exact Real.log_nonpos (lt_of_lt_of_le hr0 (le_max_right _ _)).le
        (max_le (hu_mem n).2.le (by linarith))
    have hlo : Real.log r ≤ g₀ (u 0) := Real.log_le_log hr0 (le_max_right _ _)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h01 : eVariationOn g₀ (Set.Icc (0 : ℝ) 1) ≤ 2 * eVariationOn g₀ (Set.Ico (0 : ℝ) 1) :=
    eVariationOn_Icc_le_two_mul_Ico_of_periodic hg₀_per
  have heq_shift : eVariationOn g (Set.Icc (0 : ℝ) 1) = eVariationOn g₀ (Set.Icc (0 : ℝ) 1) := by
    rw [← eVariationOn_Icc_add_one_eq_of_periodic hg_per x₁]
    let φ : ℝ → ℝ := fun y ↦ y + x₁
    have hmono : MonotoneOn φ (Set.Icc 0 1) := fun _ _ _ _ h ↦ by dsimp only [φ]; linarith
    have himg : φ '' Set.Icc 0 1 = Set.Icc x₁ (x₁ + 1) := by
      ext x; simp only [φ, Set.mem_image, Set.mem_Icc]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hx ↦ ⟨x - x₁, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn g φ hmono]
    refine eVariationOn.congr fun y _ ↦ ?_
    dsimp only [g, φ]; simp [add_sub_cancel_right]
  rw [heq_shift]
  have hlogr : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith))
  refine h01.trans ((mul_le_mul_right hIco_01 2).trans ?_)
  rw [two_mul, ← ENNReal.ofReal_add hlogr hlogr]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma abs_le_add_eVariationOn_of_bv_Icc {t : ℝ → ℝ}
    (ht_bv : BoundedVariationOn t (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |t x| ≤ |t 0| + (eVariationOn t (Set.Icc 0 1)).toReal := by
  have hed : edist (t x) (t 0) ≤ eVariationOn t (Set.Icc 0 1) :=
    eVariationOn.edist_le t hx ⟨le_rfl, zero_le_one⟩
  have hdist : |t x - t 0| ≤ (eVariationOn t (Set.Icc 0 1)).toReal := by
    rw [← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
    exact ENNReal.toReal_mono ht_bv hed
  calc |t x| = |(t x - t 0) + t 0| := by ring_nf
    _ ≤ |t x - t 0| + |t 0| := abs_add_le _ _
    _ ≤ (eVariationOn t (Set.Icc 0 1)).toReal + |t 0| := by linarith
    _ = |t 0| + (eVariationOn t (Set.Icc 0 1)).toReal := add_comm _ _

private lemma periodicBirkhoffSum_eq_cutoff_sub_integral {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1))
    {α q : ℝ} {N : ℕ} {A_N : Set ℝ} (hA_meas : MeasurableSet A_N)
    (hA_sub : A_N ⊆ Set.Ico (0 : ℝ) 1)
    (havoid : ∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + q) ∉ A_N) :
    periodicBirkhoffSum f α q N =
      periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N -
        (N : ℝ) * ∫ x in A_N, f x := by
  let ftilde : ℝ → ℝ := fun x ↦ A_Nᶜ.indicator f (Int.fract x)
  have hf_fract : ∀ y : ℝ, f (Int.fract y) = f y := fun y ↦ by
    have hsm : y = Int.fract y + (⌊y⌋ : ℤ) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    conv_rhs => rw [hsm, hf_per.zsmul ⌊y⌋]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) * α + q) =
      ∑ n ∈ Finset.Icc 1 N, ftilde ((n : ℝ) * α + q) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp only [ftilde]
    rw [Set.indicator_of_mem (havoid n hn), hf_fract]
  have hint_split : ∫ x in Set.Ico (0 : ℝ) 1, f x =
      (∫ x in Set.Ico (0 : ℝ) 1, ftilde x) + ∫ x in A_N, f x := by
    have heq_ft : Set.EqOn ftilde (A_Nᶜ.indicator f) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only [ftilde]; rw [Int.fract_eq_self.mpr hx]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq_ft,
      MeasureTheory.setIntegral_indicator hA_meas.compl, Set.inter_comm]
    have hadd := MeasureTheory.setIntegral_sdiff hA_meas hf_int hA_sub
    have hdiff_eq : Set.Ico (0 : ℝ) 1 \ A_N = A_Nᶜ ∩ Set.Ico (0 : ℝ) 1 := by
      ext x; simp [and_comm]
    rw [hdiff_eq] at hadd
    linarith
  rw [periodicBirkhoffSum_def, periodicBirkhoffSum_def, hsum_eq, hint_split]
  ring

/-- **Cutoff Denjoy–Koksma inequality**: for any `1`-periodic integrable `f : ℝ → ℝ`, irrational
`α : ℝ`, measurable cutoff set `A_N ⊆ [0, 1)` avoided by `{nα + q}` for `1 ≤ n ≤ N`, and
`N < q_K(α)`, if the zeroed observable `f̃(x) := A_Nᶜ.indicator f (Int.fract x)` has bounded
variation on `[0, 1]`, then `|S_N(f, α, q)| ≤ Var_{[0, 1]}(f̃) * ∑ ℓ < K, b_ℓ(N) + N * |∫_{A_N} f|`.
-/
theorem denjoyKoksma_singularity_cutoff {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1)) {α q : ℝ} (hα : Irrational α)
    {K N : ℕ} (hN : N < convDen α K) {A_N : Set ℝ} (hA_meas : MeasurableSet A_N)
    (hA_sub : A_N ⊆ Set.Ico (0 : ℝ) 1)
    (havoid : ∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + q) ∉ A_N)
    (hf_bv : BoundedVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)) :
    |periodicBirkhoffSum f α q N| ≤
      (eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)).toReal *
        (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) +
      (N : ℝ) * |∫ x in A_N, f x| := by
  let ftilde : ℝ → ℝ := fun x ↦ A_Nᶜ.indicator f (Int.fract x)
  have hft_per : Function.Periodic ftilde 1 := fun x ↦ by
    dsimp only [ftilde]; rw [Int.fract_add_one]
  have hdiff := periodicBirkhoffSum_eq_cutoff_sub_integral hf_per hf_int hA_meas hA_sub havoid
  have hdk : |periodicBirkhoffSum ftilde α q N| ≤
      (eVariationOn ftilde (Set.Icc 0 1)).toReal *
        (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) :=
    abs_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit hft_per hf_bv hα hN q
  have htri : |periodicBirkhoffSum f α q N| ≤
      |periodicBirkhoffSum ftilde α q N| + (N : ℝ) * |∫ x in A_N, f x| := by
    rw [hdiff]
    calc |periodicBirkhoffSum ftilde α q N - (N : ℝ) * ∫ x in A_N, f x|
        ≤ |periodicBirkhoffSum ftilde α q N| + |-((N : ℝ) * ∫ x in A_N, f x)| := by
          rw [sub_eq_add_neg]; exact abs_add_le _ _
      _ = |periodicBirkhoffSum ftilde α q N| + (N : ℝ) * |∫ x in A_N, f x| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  exact htri.trans (by linarith)

/-- **Maximum cutoff Denjoy–Koksma inequality**: for any `1 ≤ K` and `1 ≤ N ≤ q_K(α)` whose
orbit avoids `A_{q_K} ⊆ [0, 1)`, if `f̃(x) := A_{q_K}ᶜ.indicator f (Int.fract x)` has bounded
variation on `[0, 1]`, then
`|S_N(f, α, q)| ≤ Var_{[0, 1]}(f̃) * ∑_{i=1}^K a_i(α) + q_K(α) * |∫_{A_{q_K}} f|`. -/
theorem denjoyKoksma_singularity_cutoff_max {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1)) {α q : ℝ} (hα : Irrational α)
    {K : ℕ} (hK : 1 ≤ K) {A_N : Set ℝ} (hA_meas : MeasurableSet A_N)
    (hA_sub : A_N ⊆ Set.Ico (0 : ℝ) 1)
    (havoid : ∀ n ∈ Finset.Icc 1 (convDen α K), Int.fract ((n : ℝ) * α + q) ∉ A_N)
    (hf_bv : BoundedVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)) :
    ∀ N ∈ Finset.Icc 1 (convDen α K),
      |periodicBirkhoffSum f α q N| ≤
        (eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)).toReal *
          (∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ)) +
        (convDen α K : ℝ) * |∫ x in A_N, f x| := by
  intro N hN
  obtain ⟨h1N, hNK⟩ := Finset.mem_Icc.mp hN
  have havoidN : ∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + q) ∉ A_N :=
    fun n hn ↦ havoid n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans hNK⟩)
  rcases lt_or_eq_of_le hNK with hlt | rfl
  · have hboundN := denjoyKoksma_singularity_cutoff hf_per hf_int hα hlt hA_meas hA_sub havoidN
      hf_bv
    have hK_len : (K : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hadm := isOstrowskiAdmissible_ostrowskiDigit hK_len hlt
    have hsum_le : (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) ≤
        ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) := by
      have hle_pt : ∀ ℓ ∈ Finset.range K,
          (ostrowskiDigit α N ℓ : ℝ) ≤ (cfPartQuotNat α (ℓ + 1) : ℝ) := fun ℓ hℓ ↦
        Nat.cast_le.mpr (hadm.2.1 ℓ (Finset.mem_range.mp hℓ))
      refine (Finset.sum_le_sum hle_pt).trans_eq ?_
      exact Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
        (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hℓ; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
          by have := Finset.mem_Icc.mp hi; omega⟩)
        (fun _ _ ↦ rfl)
    have hvar_nn : 0 ≤ (eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x))
        (Set.Icc 0 1)).toReal := ENNReal.toReal_nonneg
    have hN_le : (N : ℝ) ≤ (convDen α K : ℝ) := Nat.cast_le.mpr hlt.le
    exact hboundN.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_le hvar_nn)
      (mul_le_mul_of_nonneg_right hN_le (abs_nonneg _)))
  · let ftilde : ℝ → ℝ := fun x ↦ A_Nᶜ.indicator f (Int.fract x)
    have hft_per : Function.Periodic ftilde 1 := fun x ↦ by
      dsimp only [ftilde]; rw [Int.fract_add_one]
    have hdiff := periodicBirkhoffSum_eq_cutoff_sub_integral hf_per hf_int hA_meas hA_sub havoid
    have hdk := abs_periodicBirkhoffSum_convDen_le hft_per hf_bv hα K q
    have h1_mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    have ha1_ge : (1 : ℝ) ≤ (cfPartQuotNat α 1 : ℝ) :=
      by exact_mod_cast one_le_cfPartQuotNat_succ hα 0
    have hsum_ge1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
      ha1_ge.trans (Finset.single_le_sum (f := fun i ↦ (cfPartQuotNat α i : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) h1_mem)
    have hvar_mul : (eVariationOn ftilde (Set.Icc 0 1)).toReal ≤
        (eVariationOn ftilde (Set.Icc 0 1)).toReal *
          ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
      le_mul_of_one_le_right ENNReal.toReal_nonneg hsum_ge1
    have htri : |periodicBirkhoffSum f α q (convDen α K)| ≤
        |periodicBirkhoffSum ftilde α q (convDen α K)| +
          (convDen α K : ℝ) * |∫ x in A_N, f x| := by
      rw [hdiff]
      calc |periodicBirkhoffSum ftilde α q (convDen α K) -
              (convDen α K : ℝ) * ∫ x in A_N, f x|
          ≤ |periodicBirkhoffSum ftilde α q (convDen α K)| +
              |-((convDen α K : ℝ) * ∫ x in A_N, f x)| := by
            rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = |periodicBirkhoffSum ftilde α q (convDen α K)| +
              (convDen α K : ℝ) * |∫ x in A_N, f x| := by
            rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact htri.trans (by linarith)

/-- **Supremum-variation cutoff Denjoy–Koksma bound**: if
`Var_{[0, 1]}(f̃) ≤ C_f * sup_{x ∈ [0, 1) \ A_N} |f(x)| + C_f`, then `|S_N(f, α, q)|` is bounded
by `(C_f * sup_{[0, 1) \ A_N} |f| + C_f) * ∑ b_ℓ + N * |∫_{A_N} f|`. -/
theorem denjoyKoksma_singularity_bv_controlled {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1)) {α q : ℝ} (hα : Irrational α)
    {K N : ℕ} (hN : N < convDen α K) {A_N : Set ℝ} (hA_meas : MeasurableSet A_N)
    (hA_sub : A_N ⊆ Set.Ico (0 : ℝ) 1)
    (havoid : ∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + q) ∉ A_N)
    {C_f : ℝ}
    (hf_bv : BoundedVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1))
    (hvar_le : (eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)).toReal ≤
      C_f * sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ A_N)) + C_f) :
    |periodicBirkhoffSum f α q N| ≤
      (C_f * sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ A_N)) + C_f) *
        (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) +
      (N : ℝ) * |∫ x in A_N, f x| := by
  have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hdk := denjoyKoksma_singularity_cutoff hf_per hf_int hα hN hA_meas hA_sub havoid hf_bv
  have hmul := mul_le_mul_of_nonneg_right hvar_le hsum_nn
  linarith

private lemma eVariationOn_add_le_of_Icc {f g : ℝ → ℝ} :
    eVariationOn (fun x ↦ f x + g x) (Set.Icc 0 1) ≤
      eVariationOn f (Set.Icc 0 1) + eVariationOn g (Set.Icc 0 1) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        have htri : |f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i))| ≤
            |f (u (i + 1)) - f (u i)| + |g (u (i + 1)) - g (u i)| := by
          rw [show f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i)) =
            (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) by ring]
          exact abs_add_le _ _
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal htri
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f (Set.Icc 0 1) + eVariationOn g (Set.Icc 0 1) :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma eVariationOn_const_mul_le_of_Icc (c : ℝ) (f : ℝ → ℝ) :
    eVariationOn (fun x ↦ c * f x) (Set.Icc 0 1) ≤
      ENNReal.ofReal |c| * eVariationOn f (Set.Icc 0 1) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (c * f (u (i + 1))) (c * f (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal |c| * edist (f (u (i + 1))) (f (u i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          ENNReal.ofReal_mul (abs_nonneg c)]
    _ = ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal |c| * eVariationOn f (Set.Icc 0 1) :=
        mul_le_mul_right (eVariationOn.sum_le hu hus) _

private lemma exists_mem_Icc_convDen_distInt_lt {α : ℝ} (hα : Irrational α) (m : ℕ)
    (y : ℝ) :
    ∃ n ∈ Finset.Icc 1 (convDen α m),
      Real.distInt ((n : ℝ) * α - y) < 2 / (convDen α m : ℝ) := by
  let q : ℕ := convDen α m
  have hq1 : 1 ≤ q := one_le_convDen hα m
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  let p : ℤ := convNum α m
  let u : ℤ := (-1) ^ m * (-(convDenPred α m : ℤ))
  let v : ℤ := (-1) ^ m * convNumPred α m
  have hbez : u * p + v * (q : ℤ) = 1 := by
    have hdet := convNumPred_mul_convDen_sub hα m
    calc u * p + v * (q : ℤ)
        = (-1) ^ m * (convNumPred α m * (q : ℤ) - (convDenPred α m : ℤ) * p) := by
          dsimp only [u, v, p, q]; ring
      _ = (-1) ^ m * (-1) ^ m := by rw [hdet]
      _ = ((-1 : ℤ) * (-1)) ^ m := by rw [← mul_pow]
      _ = 1 := by norm_num
  let a : ℤ := ⌊y * (q : ℝ) + 1 / 2⌋
  have ha_abs : |y * (q : ℝ) - (a : ℝ)| ≤ 1 / 2 := by
    have h1 : (a : ℝ) ≤ y * (q : ℝ) + 1 / 2 := Int.floor_le _
    have h2 : y * (q : ℝ) + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let r_z : ℤ := (a * u) % (q : ℤ)
  have hqz_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
  have hrz_nn : 0 ≤ r_z := Int.emod_nonneg _ hqz_pos.ne'
  have hrz_lt : r_z < (q : ℤ) := Int.emod_lt_of_pos _ hqz_pos
  let n : ℕ := if r_z = 0 then q else r_z.toNat
  have hn_mem : n ∈ Finset.Icc 1 q := by
    rw [Finset.mem_Icc]
    by_cases h0 : r_z = 0
    · simp only [n, h0, ↓reduceIte]; exact ⟨hq1, le_rfl⟩
    · simp only [n, h0, ↓reduceIte]
      have hr1 : 1 ≤ r_z := by omega
      exact ⟨by omega, by omega⟩
  let k : ℤ := if r_z = 0 then 1 - a * u / (q : ℤ) else -(a * u / (q : ℤ))
  have hn_mod : (n : ℤ) = a * u + k * (q : ℤ) := by
    have hdiv : (q : ℤ) * (a * u / (q : ℤ)) + r_z = a * u := Int.mul_ediv_add_emod _ _
    by_cases h0 : r_z = 0
    · simp only [n, k, h0, ↓reduceIte] at hdiv ⊢; linarith
    · simp only [n, k, h0, ↓reduceIte]
      rw [Int.toNat_of_nonneg hrz_nn]
      linarith
  let M : ℤ := k * p - a * v
  have hnp_eq : (n : ℝ) * (p : ℝ) = (a : ℝ) + (M : ℝ) * (q : ℝ) := by
    have hz : (n : ℤ) * p = a + M * (q : ℤ) := by
      calc (n : ℤ) * p = (a * u + k * (q : ℤ)) * p := by rw [hn_mod]
        _ = a * (u * p) + k * (q : ℤ) * p := by ring
        _ = a * (1 - v * (q : ℤ)) + k * (q : ℤ) * p := by
            rw [show u * p = 1 - v * (q : ℤ) by linarith]
        _ = a + (k * p - a * v) * (q : ℤ) := by ring
    exact_mod_cast hz
  have hsplit : (n : ℝ) * α - y - (M : ℝ) =
      ((n : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) + ((a : ℝ) - y * (q : ℝ)) / (q : ℝ) := by
    field_simp [hqR.ne']
    linarith [hnp_eq]
  have hn_le_q : (n : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn_mem).2
  have hn_div_le : (n : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR).mpr hn_le_q
  have hcf_lt : cfApproxDist α m < 1 / (q : ℝ) := by
    have h1 := cfApproxDist_lt_one_div_convDen hα m
    have h2 : (q : ℝ) ≤ (convDen α (m + 1) : ℝ) := by
      exact_mod_cast convDen_le_succ hα m
    exact h1.trans_le (one_div_le_one_div_of_le hqR h2)
  have hterm1 : |((n : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ))| < 1 / (q : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity), ← cfApproxDist_def α m]
    exact (mul_le_mul_of_nonneg_right hn_div_le (cfApproxDist_nonneg α m)).trans_lt
      (by simpa only [one_mul] using hcf_lt)
  have hterm2 : |((a : ℝ) - y * (q : ℝ)) / (q : ℝ)| ≤ (1 / 2) / (q : ℝ) := by
    rw [abs_div, abs_of_pos hqR, abs_sub_comm]
    exact div_le_div_of_nonneg_right ha_abs hqR.le
  have hdist : Real.distInt ((n : ℝ) * α - y) < 2 / (q : ℝ) := by
    refine (Real.distInt_le_abs_sub_int _ M).trans_lt ?_
    rw [hsplit]
    calc |((n : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) + ((a : ℝ) - y * (q : ℝ)) / (q : ℝ)|
        ≤ |((n : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ))| +
            |((a : ℝ) - y * (q : ℝ)) / (q : ℝ)| := abs_add_le _ _
      _ < 1 / (q : ℝ) + (1 / 2) / (q : ℝ) := by linarith
      _ < 2 / (q : ℝ) := by
          have : (0 : ℝ) < (1 / 2 : ℝ) / (q : ℝ) := div_pos (by norm_num) hqR
          linarith [show 1 / (q : ℝ) + (1 / 2) / (q : ℝ) = (3 / 2) / (q : ℝ) by ring,
            show (2 : ℝ) / (q : ℝ) = (3 / 2) / (q : ℝ) + (1 / 2) / (q : ℝ) by ring]
  exact ⟨n, hn_mem, hdist⟩

private lemma exists_log_observable_cutoff_data {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ C_f r₀ : ℝ, 0 < C_f ∧ 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
        0 ≤ sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) ∧
        (r ≤ r₀ →
          BoundedVariationOn
            (fun x ↦ (modOneBall (x₁ : ℝ) r)ᶜ.indicator f (Int.fract x)) (Set.Icc 0 1) ∧
          (eVariationOn
            (fun x ↦ (modOneBall (x₁ : ℝ) r)ᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)).toReal ≤
            C_f * sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r))) ∧
        (r₀ < r → 4 / r₀ ≤ C_f ∧ ∀ {α q : ℝ}, Irrational α → ∀ {M : ℕ},
          |periodicBirkhoffSum
            (fun x ↦ (modOneBall (x₁ : ℝ) r)ᶜ.indicator f (Int.fract x)) α q M| ≤
            2 * (M : ℝ) *
              sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r))) := by
  classical
  rcases hf with ⟨hf_per, hf_int, _, t, ht_per, ht_bv, hnot_mem, _⟩
  have ht_bv_cc : BoundedVariationOn t (Set.Icc 0 1) :=
    (boundedVariationOn_Icc_iff_Ico_of_periodic ht_per).mpr ht_bv
  let M_t : ℝ := |t 0| + (eVariationOn t (Set.Icc 0 1)).toReal
  have hM_t_nn : 0 ≤ M_t := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have ht_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |t x| ≤ M_t := fun x hx ↦
    abs_le_add_eVariationOn_of_bv_Icc ht_bv_cc hx
  let V_t : ℝ := (eVariationOn t (Set.Icc 0 1)).toReal
  let c0 : ℝ := max |c₁| (|c₂| / 2)
  have hc0_pos : 0 < c0 := by
    rcases hc with h1 | h2
    · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
    · exact lt_of_lt_of_le (half_pos (abs_pos.mpr h2)) (le_max_right _ _)
  let A_coeff : ℝ := 4 * (|c₁| + |c₂|)
  let B_const : ℝ := 2 * M_t + V_t
  let L₀ : ℝ := M_t + |c₂| * Real.log 2 + 1 / 2
  have hL₀_ge : (1 / 2 : ℝ) ≤ L₀ := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ M_t + |c₂| * Real.log 2 := add_nonneg hM_t_nn (mul_nonneg (abs_nonneg _) hlog2_nn)
    dsimp only [L₀]; linarith
  let r₀ : ℝ := min (1 / 4 : ℝ) (Real.exp (-(2 * L₀ / c0)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hr₀_le14 : r₀ ≤ 1 / 4 := min_le_left _ _
  let C_f : ℝ := max 1 (max (2 * A_coeff / c0 + B_const) (4 / r₀))
  refine ⟨C_f, r₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hr₀_pos, hr₀_le14,
    fun {r} hr0 hr14 ↦ ?_⟩
  have hr12 : r ≤ 1 / 2 := hr14.trans (by norm_num)
  let A_N : Set ℝ := modOneBall (x₁ : ℝ) r
  have hA_meas : MeasurableSet A_N := measurableSet_modOneBall _ _
  let g_sym : ℝ → ℝ := fun x ↦ Real.log (max (Real.distInt (x - (x₁ : ℝ))) r)
  let g_asym : ℝ → ℝ := fun x ↦ Real.log (max (Int.fract (x - (x₁ : ℝ))) r)
  let f_clamp : ℝ → ℝ := fun x ↦ c₁ * g_sym x + c₂ * g_asym x + t x
  let χ : ℝ → ℝ := fun x ↦ A_Nᶜ.indicator (1 : ℝ → ℝ) (Int.fract x)
  have hf_fract : ∀ y : ℝ, f (Int.fract y) = f y := fun y ↦ by
    have hsm : y = Int.fract y + (⌊y⌋ : ℤ) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    conv_rhs => rw [hsm, hf_per.zsmul ⌊y⌋]
  have hft_eq : (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) = χ * f_clamp := by
    ext x
    dsimp only [Pi.mul_apply, χ, f_clamp, g_sym, g_asym, A_N]
    by_cases hmem : Int.fract x ∈ modOneBall (x₁ : ℝ) r
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), zero_mul]
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, one_mul, hf_fract]
      have hdist_ge : r ≤ Real.distInt (x - (x₁ : ℝ)) := by
        by_contra hlt
        push Not at hlt
        refine hmem ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩
        rw [show Int.fract x - (x₁ : ℝ) = (x - (x₁ : ℝ)) + ((-⌊x⌋ : ℤ) : ℝ)
          by rw [Int.fract]; push_cast; ring, Real.distInt_add_intCast]
        exact hlt
      have hfr_ge : r ≤ Int.fract (x - (x₁ : ℝ)) := by
        have h := Real.distInt_le_abs_sub_int (x - (x₁ : ℝ)) ⌊x - (x₁ : ℝ)⌋
        rw [show x - (x₁ : ℝ) - (⌊x - (x₁ : ℝ)⌋ : ℝ) = Int.fract (x - (x₁ : ℝ)) from rfl,
          abs_of_nonneg (Int.fract_nonneg _)] at h
        exact hdist_ge.trans h
      have hfr_ne : Int.fract (x - (x₁ : ℝ)) ≠ 0 := (lt_of_lt_of_le hr0 hfr_ge).ne'
      rw [hnot_mem x hfr_ne, max_eq_left hdist_ge, max_eq_left hfr_ge]
  have hlogr_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith))
  have hg_sym_bound : ∀ x, |g_sym x| ≤ -Real.log r := fun x ↦ by
    dsimp only [g_sym]
    have hlo : r ≤ max (Real.distInt (x - (x₁ : ℝ))) r := le_max_right _ _
    have hhi : max (Real.distInt (x - (x₁ : ℝ))) r ≤ 1 :=
      max_le ((Real.distInt_le_half _).trans (by norm_num)) (by linarith)
    rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hr0 hlo).le hhi), neg_le_neg_iff]
    exact Real.log_le_log hr0 hlo
  have hg_asym_bound : ∀ x, |g_asym x| ≤ -Real.log r := fun x ↦ by
    dsimp only [g_asym]
    have hlo : r ≤ max (Int.fract (x - (x₁ : ℝ))) r := le_max_right _ _
    have hhi : max (Int.fract (x - (x₁ : ℝ))) r ≤ 1 :=
      max_le (Int.fract_lt_one _).le (by linarith)
    rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hr0 hlo).le hhi), neg_le_neg_iff]
    exact Real.log_le_log hr0 hlo
  have hfc_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f_clamp x| ≤ (|c₁| + |c₂|) * (-Real.log r) + M_t := fun x hx ↦ by
    dsimp only [f_clamp]
    calc |c₁ * g_sym x + c₂ * g_asym x + t x|
        ≤ |c₁ * g_sym x + c₂ * g_asym x| + |t x| := abs_add_le _ _
      _ ≤ (|c₁ * g_sym x| + |c₂ * g_asym x|) + |t x| := by
          linarith [abs_add_le (c₁ * g_sym x) (c₂ * g_asym x)]
      _ = |c₁| * |g_sym x| + |c₂| * |g_asym x| + |t x| := by rw [abs_mul, abs_mul]
      _ ≤ |c₁| * (-Real.log r) + |c₂| * (-Real.log r) + M_t := by
          gcongr <;> [exact hg_sym_bound x; exact hg_asym_bound x; exact ht_bound x hx]
      _ = (|c₁| + |c₂|) * (-Real.log r) + M_t := by ring
  let S : Set ℝ := (fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ A_N)
  have hS_bdd : BddAbove S := by
    refine ⟨(|c₁| + |c₂|) * (-Real.log r) + M_t, ?_⟩
    rintro _ ⟨x, ⟨hx_Ico, hx_nA⟩, rfl⟩
    have hdist_ge : r ≤ Real.distInt (x - (x₁ : ℝ)) := by
      by_contra hlt
      push Not at hlt
      exact hx_nA ⟨hx_Ico, hlt⟩
    have hfr_ge : r ≤ Int.fract (x - (x₁ : ℝ)) := by
      have h := Real.distInt_le_abs_sub_int (x - (x₁ : ℝ)) ⌊x - (x₁ : ℝ)⌋
      rw [show x - (x₁ : ℝ) - (⌊x - (x₁ : ℝ)⌋ : ℝ) = Int.fract (x - (x₁ : ℝ)) from rfl,
        abs_of_nonneg (Int.fract_nonneg _)] at h
      exact hdist_ge.trans h
    have hfr_ne : Int.fract (x - (x₁ : ℝ)) ≠ 0 := (lt_of_lt_of_le hr0 hfr_ge).ne'
    have hfx : f x = f_clamp x := by
      dsimp only [f_clamp, g_sym, g_asym]
      rw [hnot_mem x hfr_ne, max_eq_left hdist_ge, max_eq_left hfr_ge]
    change |f x| ≤ _
    rw [hfx]
    exact hfc_bound x (Set.Ico_subset_Icc_self hx_Ico)
  have hpt_pos : Int.fract ((x₁ : ℝ) + r) ∈ Set.Ico (0 : ℝ) 1 \ A_N := by
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    refine notMem_modOneBall_of_distInt_ge ?_
    rw [show (x₁ : ℝ) + r - (x₁ : ℝ) = r by ring, distInt_on_first_half hr0.le hr12]
  have hmem_pos : |f (Int.fract ((x₁ : ℝ) + r))| ∈ S := ⟨_, hpt_pos, rfl⟩
  have hS_nn : 0 ≤ sSup S := (abs_nonneg _).trans (le_csSup hS_bdd hmem_pos)
  refine ⟨hS_nn, fun hle_r₀ ↦ ?_, fun _hlt_r₀ ↦ ?_⟩
  · have hfc_var : eVariationOn f_clamp (Set.Icc 0 1) ≤
        ENNReal.ofReal (2 * (|c₁| + |c₂|) * (-Real.log r) + V_t) := by
      have h12 : eVariationOn (fun x ↦ c₁ * g_sym x + c₂ * g_asym x) (Set.Icc 0 1) ≤
          ENNReal.ofReal |c₁| * ENNReal.ofReal (2 * (-Real.log r)) +
            ENNReal.ofReal |c₂| * ENNReal.ofReal (2 * (-Real.log r)) := by
        refine eVariationOn_add_le_of_Icc.trans (add_le_add ?_ ?_)
        · exact (eVariationOn_const_mul_le_of_Icc c₁ g_sym).trans
            (mul_le_mul_right (eVariationOn_clampedSymLog_le (x₁ : ℝ) hr0 hr12) _)
        · exact (eVariationOn_const_mul_le_of_Icc c₂ g_asym).trans
            (mul_le_mul_right (eVariationOn_clampedAsymLog_le (x₁ : ℝ) hr0 hr12) _)
      have hvt_eq : ENNReal.ofReal V_t = eVariationOn t (Set.Icc 0 1) :=
        ENNReal.ofReal_toReal ht_bv_cc
      have hsum : eVariationOn f_clamp (Set.Icc 0 1) ≤
          eVariationOn (fun x ↦ c₁ * g_sym x + c₂ * g_asym x) (Set.Icc 0 1) +
            eVariationOn t (Set.Icc 0 1) := eVariationOn_add_le_of_Icc
      refine hsum.trans ((add_le_add h12 le_rfl).trans ?_)
      rw [← hvt_eq, ← ENNReal.ofReal_mul (abs_nonneg c₁), ← ENNReal.ofReal_mul (abs_nonneg c₂),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    have hχ_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖χ x‖ ≤ (1 : ℝ) := fun x _ ↦ by
      dsimp only [χ]; rw [Real.norm_eq_abs]
      by_cases hmem : Int.fract x ∈ A_N
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), abs_zero]; exact zero_le_one
      · rw [Set.indicator_of_mem hmem, Pi.one_apply, abs_one]
    have hprod_var := eVariationOn_mul_le_of_norm_le zero_le_one
      (add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hlogr_nn) hM_t_nn)
      hχ_bound (fun x hx ↦ by simpa [Real.norm_eq_abs] using hfc_bound x hx)
    rw [← hft_eq] at hprod_var
    have hχ_var := eVariationOn_modOneBall_indicator_le (x₁ : ℝ) r
    have hft_var_le : eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1) ≤
        ENNReal.ofReal (A_coeff * (-Real.log r) + B_const) := by
      refine hprod_var.trans ?_
      have hmul1 : ENNReal.ofReal (1 : ℝ) * eVariationOn f_clamp (Set.Icc 0 1) ≤
          ENNReal.ofReal (2 * (|c₁| + |c₂|) * (-Real.log r) + V_t) := by
        simpa using hfc_var
      have hmul2 : ENNReal.ofReal ((|c₁| + |c₂|) * (-Real.log r) + M_t) *
            eVariationOn χ (Set.Icc 0 1) ≤
          ENNReal.ofReal (2 * ((|c₁| + |c₂|) * (-Real.log r) + M_t)) := by
        refine (mul_le_mul_right hχ_var _).trans ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), mul_comm ((|c₁| + |c₂|) * (-Real.log r) + M_t) 2]
      refine (add_le_add hmul1 hmul2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [A_coeff, B_const]; ring_nf; rfl)
    have hft_bv : BoundedVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1) :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hft_var_le
    have hft_toReal : (eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x))
        (Set.Icc 0 1)).toReal ≤ A_coeff * (-Real.log r) + B_const := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hft_var_le
      rwa [ENNReal.toReal_ofReal (by dsimp only [A_coeff, B_const]; positivity)] at h
    have hpt_neg : Int.fract ((x₁ : ℝ) - r) ∈ Set.Ico (0 : ℝ) 1 \ A_N := by
      refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      refine notMem_modOneBall_of_distInt_ge ?_
      rw [show (x₁ : ℝ) - r - (x₁ : ℝ) = -r by ring, Real.distInt_neg,
        distInt_on_first_half hr0.le hr12]
    have hmem_neg : |f (Int.fract ((x₁ : ℝ) - r))| ∈ S := ⟨_, hpt_neg, rfl⟩
    have hval_pos : |(c₁ + c₂) * Real.log r| - M_t ≤ sSup S := by
      have harg : (Int.fract ((x₁ : ℝ) + r)) - (x₁ : ℝ) = r + ((-⌊(x₁ : ℝ) + r⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      have hdist : Real.distInt (Int.fract ((x₁ : ℝ) + r) - (x₁ : ℝ)) = r := by
        rw [harg, Real.distInt_add_intCast, distInt_on_first_half hr0.le hr12]
      have hfr : Int.fract (Int.fract ((x₁ : ℝ) + r) - (x₁ : ℝ)) = r := by
        rw [harg, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hr0.le, by linarith⟩]
      have hfr_ne : Int.fract (Int.fract ((x₁ : ℝ) + r) - (x₁ : ℝ)) ≠ 0 := by
        rw [hfr]; exact hr0.ne'
      have hfx := hnot_mem (Int.fract ((x₁ : ℝ) + r)) hfr_ne
      rw [hdist, hfr] at hfx
      have ht_le := ht_bound (Int.fract ((x₁ : ℝ) + r))
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hle1 : |(c₁ + c₂) * Real.log r| - M_t ≤ |f (Int.fract ((x₁ : ℝ) + r))| := by
        have h1 : |(c₁ + c₂) * Real.log r| ≤
            |f (Int.fract ((x₁ : ℝ) + r))| + |t (Int.fract ((x₁ : ℝ) + r))| := by
          rw [show (c₁ + c₂) * Real.log r =
            f (Int.fract ((x₁ : ℝ) + r)) - t (Int.fract ((x₁ : ℝ) + r)) by linarith]
          exact abs_sub _ _
        linarith
      exact hle1.trans (le_csSup hS_bdd hmem_pos)
    have hval_neg : |c₁ * Real.log r| - (M_t + |c₂| * Real.log 2) ≤ sSup S := by
      have harg : (Int.fract ((x₁ : ℝ) - r)) - (x₁ : ℝ) = -r + ((-⌊(x₁ : ℝ) - r⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      have hdist : Real.distInt (Int.fract ((x₁ : ℝ) - r) - (x₁ : ℝ)) = r := by
        rw [harg, Real.distInt_add_intCast, Real.distInt_neg, distInt_on_first_half hr0.le hr12]
      have hfr : Int.fract (Int.fract ((x₁ : ℝ) - r) - (x₁ : ℝ)) = 1 - r := by
        rw [harg, Int.fract_add_intCast, show -r = ((-1 : ℤ) : ℝ) + (1 - r) by push_cast; ring,
          Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have hfr_ne : Int.fract (Int.fract ((x₁ : ℝ) - r) - (x₁ : ℝ)) ≠ 0 := by rw [hfr]; linarith
      have hfx := hnot_mem (Int.fract ((x₁ : ℝ) - r)) hfr_ne
      rw [hdist, hfr] at hfx
      have hlog_1mr : |Real.log (1 - r)| ≤ Real.log 2 := by
        have h1 : 1 / 2 ≤ 1 - r := by linarith
        have h2 : 1 - r ≤ 1 := by linarith
        rw [abs_of_nonpos (Real.log_nonpos (by linarith) h2)]
        have := Real.log_le_log (by norm_num) h1
        rw [one_div, Real.log_inv] at this
        linarith
      have ht_le := ht_bound (Int.fract ((x₁ : ℝ) - r))
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hle1 : |c₁ * Real.log r| - (M_t + |c₂| * Real.log 2) ≤
          |f (Int.fract ((x₁ : ℝ) - r))| := by
        have h1 : |c₁ * Real.log r| ≤ |f (Int.fract ((x₁ : ℝ) - r))| +
            |c₂ * Real.log (1 - r) + t (Int.fract ((x₁ : ℝ) - r))| := by
          rw [show c₁ * Real.log r =
            f (Int.fract ((x₁ : ℝ) - r)) -
              (c₂ * Real.log (1 - r) + t (Int.fract ((x₁ : ℝ) - r))) by linarith]
          exact abs_sub _ _
        have h2 : |c₂ * Real.log (1 - r) + t (Int.fract ((x₁ : ℝ) - r))| ≤
            |c₂| * Real.log 2 + M_t := by
          calc |c₂ * Real.log (1 - r) + t (Int.fract ((x₁ : ℝ) - r))|
              ≤ |c₂ * Real.log (1 - r)| + |t (Int.fract ((x₁ : ℝ) - r))| := abs_add_le _ _
            _ = |c₂| * |Real.log (1 - r)| + |t (Int.fract ((x₁ : ℝ) - r))| := by rw [abs_mul]
            _ ≤ |c₂| * Real.log 2 + M_t := by gcongr
        linarith
      exact hle1.trans (le_csSup hS_bdd hmem_neg)
    have hc0_le : c0 * (-Real.log r) ≤ max |c₁ + c₂| |c₁| * (-Real.log r) := by
      refine mul_le_mul_of_nonneg_right ?_ hlogr_nn
      have htri : |c₂| ≤ |c₁ + c₂| + |c₁| := by
        have h := abs_sub (c₁ + c₂) c₁
        rwa [add_sub_cancel_left] at h
      have h2 : |c₂| / 2 ≤ max |c₁ + c₂| |c₁| := by
        linarith [le_max_left |c₁ + c₂| |c₁|, le_max_right |c₁ + c₂| |c₁|]
      exact max_le (le_max_right _ _) h2
    have hsup_ge : c0 * (-Real.log r) ≤ sSup S + (M_t + |c₂| * Real.log 2) := by
      have h1 : |c₁ + c₂| * (-Real.log r) ≤ sSup S + (M_t + |c₂| * Real.log 2) := by
        have heq : |(c₁ + c₂) * Real.log r| = |c₁ + c₂| * (-Real.log r) := by
          rw [abs_mul, abs_of_nonpos (Real.log_nonpos hr0.le (by linarith))]
        have : 0 ≤ |c₂| * Real.log 2 := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
        linarith
      have h2 : |c₁| * (-Real.log r) ≤ sSup S + (M_t + |c₂| * Real.log 2) := by
        have heq : |c₁ * Real.log r| = |c₁| * (-Real.log r) := by
          rw [abs_mul, abs_of_nonpos (Real.log_nonpos hr0.le (by linarith))]
        linarith
      have hmax : max |c₁ + c₂| |c₁| * (-Real.log r) =
          max (|c₁ + c₂| * (-Real.log r)) (|c₁| * (-Real.log r)) := by
        rcases le_total |c₁ + c₂| |c₁| with hle | hle
        · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_right hle hlogr_nn)]
        · rw [max_eq_left hle, max_eq_left (mul_le_mul_of_nonneg_right hle hlogr_nn)]
      exact hc0_le.trans (hmax ▸ max_le h1 h2)
    have hlogr_r₀ : 2 * L₀ ≤ c0 * (-Real.log r) := by
      have hle_exp : r ≤ Real.exp (-(2 * L₀ / c0)) := hle_r₀.trans (min_le_right _ _)
      have hlog_le : Real.log r ≤ -(2 * L₀ / c0) := by
        simpa only [Real.log_exp] using Real.log_le_log hr0 hle_exp
      have hdiv_le : 2 * L₀ / c0 ≤ -Real.log r := by linarith
      exact (div_le_iff₀ hc0_pos).mp hdiv_le |>.trans_eq (mul_comm _ _)
    have hsup_ge1 : (1 : ℝ) ≤ sSup S := by
      have hL_eq : M_t + |c₂| * Real.log 2 = L₀ - 1 / 2 := by dsimp only [L₀]; ring
      linarith
    have hlogr_bound : -Real.log r ≤ (2 / c0) * sSup S := by
      have hhalf_le : (1 / 2 : ℝ) * (c0 * (-Real.log r)) ≤ sSup S := by
        have hL_eq : M_t + |c₂| * Real.log 2 = L₀ - 1 / 2 := by dsimp only [L₀]; ring
        linarith
      rw [show (2 / c0) * sSup S = sSup S / (c0 / 2) by field_simp [hc0_pos.ne']]
      exact (le_div_iff₀ (half_pos hc0_pos)).mpr (by linarith)
    refine ⟨hft_bv, ?_⟩
    calc (eVariationOn (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) (Set.Icc 0 1)).toReal
        ≤ A_coeff * (-Real.log r) + B_const := hft_toReal
      _ ≤ A_coeff * ((2 / c0) * sSup S) + B_const * sSup S := by
          have hB_nn : 0 ≤ B_const := add_nonneg (by positivity) ENNReal.toReal_nonneg
          refine add_le_add (mul_le_mul_of_nonneg_left hlogr_bound (by positivity))
            (le_mul_of_one_le_right hB_nn hsup_ge1)
      _ = (2 * A_coeff / c0 + B_const) * sSup S := by ring
      _ ≤ C_f * sSup S :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hS_nn
  · refine ⟨(le_max_right _ _).trans (le_max_right _ _), fun {α q} _hα {M} ↦ ?_⟩
    let ftilde : ℝ → ℝ := fun x ↦ A_Nᶜ.indicator f (Int.fract x)
    have hft_abs : ∀ x : ℝ, |ftilde x| ≤ sSup S := fun x ↦ by
      dsimp only [ftilde]
      by_cases hmem : Int.fract x ∈ A_N
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), abs_zero]
        exact hS_nn
      · rw [Set.indicator_of_mem hmem]
        exact le_csSup hS_bdd ⟨Int.fract x, ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, hmem⟩, rfl⟩
    have hsum_bd : |∑ n ∈ Finset.Icc 1 M, ftilde ((n : ℝ) * α + q)| ≤ (M : ℝ) * sSup S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun n _ ↦ hft_abs _).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have heq_Ico : Set.EqOn ftilde (A_Nᶜ.indicator f) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only [ftilde]; rw [Int.fract_eq_self.mpr hx]
    have hft_int : IntegrableOn ftilde (Set.Ico (0 : ℝ) 1) :=
      (hf_int.indicator hA_meas.compl).congr_fun heq_Ico.symm measurableSet_Ico
    have hint_bd : |∫ x in Set.Ico (0 : ℝ) 1, ftilde x| ≤ sSup S := by
      have hnorm : |∫ x in Set.Ico (0 : ℝ) 1, ftilde x| ≤
          ∫ x in Set.Ico (0 : ℝ) 1, |ftilde x| := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
            ftilde
      have hmono := MeasureTheory.setIntegral_mono_on hft_int.abs
        (integrableOn_const (C := sSup S) (hs := measure_Ico_lt_top.ne)) measurableSet_Ico
        fun x _ ↦ hft_abs x
      simp only [MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le zero_le_one, sub_zero, one_mul] at hmono
      exact hnorm.trans hmono
    have hmul_int : (M : ℝ) * |∫ x in Set.Ico (0 : ℝ) 1, ftilde x| ≤ (M : ℝ) * sSup S :=
      mul_le_mul_of_nonneg_left hint_bd (Nat.cast_nonneg M)
    rw [periodicBirkhoffSum_def]
    calc |(∑ n ∈ Finset.Icc 1 M, ftilde ((n : ℝ) * α + q)) -
            (M : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, ftilde x|
        ≤ |∑ n ∈ Finset.Icc 1 M, ftilde ((n : ℝ) * α + q)| +
            |-((M : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, ftilde x)| := by
          rw [sub_eq_add_neg]; exact abs_add_le _ _
      _ = |∑ n ∈ Finset.Icc 1 M, ftilde ((n : ℝ) * α + q)| +
            (M : ℝ) * |∫ x in Set.Ico (0 : ℝ) 1, ftilde x| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
      _ ≤ 2 * (M : ℝ) * sSup S := by linarith

private lemma convDen_lt_two_div_of_avoid {α q x₁ r r₀ : ℝ} (hα : Irrational α)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < r) {m : ℕ}
    (havoid : ∀ n ∈ Finset.Icc 1 (convDen α m),
      Int.fract ((n : ℝ) * α + q) ∉ modOneBall x₁ r) :
    (convDen α m : ℝ) < 2 / r₀ := by
  obtain ⟨n, hn_mem, hdist_lt⟩ := exists_mem_Icc_convDen_distInt_lt hα m (x₁ - q)
  have hnot := havoid n hn_mem
  have hdist_ge : r ≤ Real.distInt ((n : ℝ) * α - (x₁ - q)) := by
    by_contra hlt
    push Not at hlt
    refine hnot ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [show Int.fract ((n : ℝ) * α + q) - x₁ =
        ((n : ℝ) * α - (x₁ - q)) + ((-⌊(n : ℝ) * α + q⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring, Real.distInt_add_intCast]
    exact hlt
  have hlt_2div : r₀ < 2 / (convDen α m : ℝ) := hr₀_lt.trans (hdist_ge.trans_lt hdist_lt)
  have hqm_pos : (0 : ℝ) < (convDen α m : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα m)
  refine (lt_div_iff₀ hr₀_pos).mpr ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hqm_pos).mp hlt_2div

/-- **Denjoy–Koksma inequality for smooth rational logarithmic singularities**: for any `f`
satisfying `IsSmoothLogSingularity f c₁ c₂ x₁` with `(c₁, c₂) ≠ (0, 0)`, there exists a constant
`C_f > 0` (independent of `α, q, N, r`) such that for every irrational `α`, `q : ℝ`,
`0 < r ≤ 1 / 4`, and `N < q_K(α)` whose orbit `{n α + q}` (`1 ≤ n ≤ N`) avoids
`A_N = modOneBall (x₁ : ℝ) r`,
`|S_N(f, α, q)| ≤ C_f * sup_{x ∈ [0, 1) \ A_N} |f x| * ∑ ℓ < K, b_ℓ(N) + N * |∫_{A_N} f|`. -/
theorem denjoyKoksma_singularity_log_observable {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ C_f > (0 : ℝ), ∀ {α q : ℝ}, Irrational α → ∀ {K N : ℕ}, N < convDen α K →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      (∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + q) ∉ modOneBall (x₁ : ℝ) r) →
      |periodicBirkhoffSum f α q N| ≤
        C_f * sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) *
          (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) +
        (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) r, f x| := by
  obtain ⟨C_f, r₀, hCf_pos, hr₀_pos, _, hdata⟩ := exists_log_observable_cutoff_data hf hc
  have hf_per := hf.1
  have hf_int := hf.2.1
  refine ⟨C_f, hCf_pos, fun {α q} hα {K N} hN {r} hr0 hr14 havoid ↦ ?_⟩
  let A_N : Set ℝ := modOneBall (x₁ : ℝ) r
  have hA_meas : MeasurableSet A_N := measurableSet_modOneBall _ _
  have hA_sub : A_N ⊆ Set.Ico (0 : ℝ) 1 := modOneBall_subset_Ico _ _
  let S : Set ℝ := (fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ A_N)
  have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases le_or_gt r r₀ with hr_le | hr_gt
  · obtain ⟨hft_bv, hvar_le⟩ := (hdata hr0 hr14).2.1 hr_le
    have hdk := denjoyKoksma_singularity_cutoff hf_per hf_int hα hN hA_meas hA_sub havoid hft_bv
    have hmul := mul_le_mul_of_nonneg_right hvar_le hsum_nn
    linarith
  · obtain ⟨hC_ge, hft_sum⟩ := (hdata hr0 hr14).2.2 hr_gt
    have hft_bd := hft_sum hα (M := N) (q := q)
    have hdiff := periodicBirkhoffSum_eq_cutoff_sub_integral hf_per hf_int hA_meas hA_sub havoid
    have htri : |periodicBirkhoffSum f α q N| ≤
        |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N| +
          (N : ℝ) * |∫ x in A_N, f x| := by
      rw [hdiff]
      calc |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N -
              (N : ℝ) * ∫ x in A_N, f x|
          ≤ |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N| +
              |-((N : ℝ) * ∫ x in A_N, f x)| := by
            rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N| +
              (N : ℝ) * |∫ x in A_N, f x| := by
            rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    have hK_len : (K : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hN_sum := sum_ostrowskiDigit_mul_convDen_eq hK_len hN
    have hterm_le : ∀ ℓ ∈ Finset.range K,
        (ostrowskiDigit α N ℓ : ℝ) * (convDen α ℓ : ℝ) ≤
          (2 / r₀) * (ostrowskiDigit α N ℓ : ℝ) := fun ℓ hℓ ↦ by
      by_cases hb0 : ostrowskiDigit α N ℓ = 0
      · simp [hb0]
      · have hq_le_N : convDen α ℓ ≤ N := by
          have h1 : convDen α ℓ ≤ ostrowskiDigit α N ℓ * convDen α ℓ :=
            Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hb0)
          exact h1.trans ((Finset.single_le_sum (f := fun j ↦ ostrowskiDigit α N j * convDen α j)
            (fun _ _ ↦ Nat.zero_le _) hℓ).trans_eq hN_sum)
        have havoid_ℓ : ∀ n ∈ Finset.Icc 1 (convDen α ℓ),
            Int.fract ((n : ℝ) * α + q) ∉ A_N := fun n hn ↦
          havoid n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
            (Finset.mem_Icc.mp hn).2.trans hq_le_N⟩)
        have hq_lt := convDen_lt_two_div_of_avoid hα hr₀_pos hr_gt havoid_ℓ
        exact (mul_le_mul_of_nonneg_left hq_lt.le (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
    have hN_le_sum : (N : ℝ) ≤ (2 / r₀) * ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) := by
      have hN_cast : (N : ℝ) = ∑ ℓ ∈ Finset.range K,
          (ostrowskiDigit α N ℓ : ℝ) * (convDen α ℓ : ℝ) := by
        exact_mod_cast hN_sum.symm
      rw [hN_cast, Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hS_nn : 0 ≤ sSup S := (hdata hr0 hr14).1
    have h2N : 2 * (N : ℝ) * sSup S ≤
        C_f * sSup S * ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) := by
      calc 2 * (N : ℝ) * sSup S
          ≤ 2 * ((2 / r₀) * ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) * sSup S := by
            gcongr
        _ = (4 / r₀) * sSup S * ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) := by ring
        _ ≤ C_f * sSup S * ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) := by
            gcongr
    exact htri.trans (add_le_add (hft_bd.trans h2N) le_rfl)

/-- Convergent-level maximum Denjoy–Koksma bound along a single cutoff ball `A_{q_K}`: for
`1 ≤ K` and all `1 ≤ N ≤ q_K`, replacing `∑ b_ℓ` by `∑_{i=1}^K a_i(α)` and `N` by `q_K`. -/
theorem denjoyKoksma_singularity_log_observable_max {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ C_f > (0 : ℝ), ∀ {α q : ℝ}, Irrational α → ∀ {K : ℕ}, 1 ≤ K → ∀ {r : ℝ},
      0 < r → r ≤ 1 / 4 →
      (∀ n ∈ Finset.Icc 1 (convDen α K), Int.fract ((n : ℝ) * α + q) ∉ modOneBall (x₁ : ℝ) r) →
      ∀ N ∈ Finset.Icc 1 (convDen α K),
        |periodicBirkhoffSum f α q N| ≤
          C_f * sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) *
            (∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ)) +
          (convDen α K : ℝ) * |∫ x in modOneBall (x₁ : ℝ) r, f x| := by
  obtain ⟨C_f, r₀, hCf_pos, hr₀_pos, _, hdata⟩ := exists_log_observable_cutoff_data hf hc
  have hf_per := hf.1
  have hf_int := hf.2.1
  refine ⟨C_f, hCf_pos, fun {α q} hα {K} hK {r} hr0 hr14 havoid N hN ↦ ?_⟩
  obtain ⟨h1N, hNK⟩ := Finset.mem_Icc.mp hN
  let A_N : Set ℝ := modOneBall (x₁ : ℝ) r
  have hA_meas : MeasurableSet A_N := measurableSet_modOneBall _ _
  have hA_sub : A_N ⊆ Set.Ico (0 : ℝ) 1 := modOneBall_subset_Ico _ _
  let S : Set ℝ := (fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ A_N)
  have hS_nn : 0 ≤ sSup S := (hdata hr0 hr14).1
  have h1_mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have ha1_ge : (1 : ℝ) ≤ (cfPartQuotNat α 1 : ℝ) := by
    exact_mod_cast one_le_cfPartQuotNat_succ hα 0
  have hsum_ge1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
    ha1_ge.trans (Finset.single_le_sum (f := fun i ↦ (cfPartQuotNat α i : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) h1_mem)
  have havoidN : ∀ n ∈ Finset.Icc 1 N, Int.fract ((n : ℝ) * α + q) ∉ A_N :=
    fun n hn ↦ havoid n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans hNK⟩)
  rcases le_or_gt r r₀ with hr_le | hr_gt
  · obtain ⟨hft_bv, hvar_le⟩ := (hdata hr0 hr14).2.1 hr_le
    have hdk_max := denjoyKoksma_singularity_cutoff_max hf_per hf_int hα hK hA_meas hA_sub
      havoid hft_bv N hN
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hvar_le hsum_nn
    linarith
  · obtain ⟨hC_ge, hft_sum⟩ := (hdata hr0 hr14).2.2 hr_gt
    have hft_bd := hft_sum hα (M := N) (q := q)
    have hdiff := periodicBirkhoffSum_eq_cutoff_sub_integral hf_per hf_int hA_meas hA_sub havoidN
    have htri : |periodicBirkhoffSum f α q N| ≤
        |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N| +
          (N : ℝ) * |∫ x in A_N, f x| := by
      rw [hdiff]
      calc |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N -
              (N : ℝ) * ∫ x in A_N, f x|
          ≤ |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N| +
              |-((N : ℝ) * ∫ x in A_N, f x)| := by
            rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = |periodicBirkhoffSum (fun x ↦ A_Nᶜ.indicator f (Int.fract x)) α q N| +
              (N : ℝ) * |∫ x in A_N, f x| := by
            rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    have hqK_lt := convDen_lt_two_div_of_avoid hα hr₀_pos hr_gt havoid
    have hN_le_qK : (N : ℝ) ≤ (convDen α K : ℝ) := Nat.cast_le.mpr hNK
    have h2N : 2 * (N : ℝ) * sSup S ≤
        C_f * sSup S * ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) := by
      calc 2 * (N : ℝ) * sSup S
          ≤ 2 * (convDen α K : ℝ) * sSup S := by gcongr
        _ ≤ 2 * (2 / r₀) * sSup S := by gcongr
        _ = (4 / r₀) * sSup S := by ring
        _ ≤ C_f * sSup S := by gcongr
        _ ≤ C_f * sSup S * ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hCf_pos.le hS_nn) hsum_ge1
    have hmul_N : (N : ℝ) * |∫ x in A_N, f x| ≤ (convDen α K : ℝ) * |∫ x in A_N, f x| :=
      mul_le_mul_of_nonneg_right hN_le_qK (abs_nonneg _)
    exact htri.trans (add_le_add (hft_bd.trans h2N) hmul_N)

/-- **Counterexample to shifted orbit-avoidance in cutoff Denjoy–Koksma bounds**: if the avoidance
condition at `x₁ = 1 / 2` is `{q + nα - x₁} ∉ A_N` while `x₁ ∈ A_N = (1 / 4, 3 / 4)`, then taking
`q = 0`, `N = 1`, `A_1 = (1 / 4, 3 / 4)`, and an integrable `1`-periodic observable with
singularity `|x - 1 / 2|^{-1/2}` makes `{nα - x₁} ∉ A_1` hold for all irrational `α` close to
`1 / 2`, while `|S_1(f, α, 0)|` grows without bound even though
`sup_{[0,1)\A_1} |f| * b_0 + 1 * |∫_{A_1} f|` stays bounded by a constant. -/
theorem not_denjoyKoksma_singularity_of_shifted_avoidance :
    let x₁ : ℝ := 1 / 2
    let A : Set ℝ := Set.Ioo (1 / 4) (3 / 4)
    let f : ℝ → ℝ := fun x ↦ if Int.fract x = 1 / 2 then 0 else 1 / Real.sqrt |Int.fract x - 1 / 2|
    Function.Periodic f 1 ∧ IntegrableOn f (Set.Ico (0 : ℝ) 1) ∧
    x₁ ∈ A ∧ A ⊆ Set.Ico (0 : ℝ) 1 ∧
    ∀ C > (0 : ℝ), ∃ α : ℝ, Irrational α ∧
      Int.fract (1 * α + 0 - x₁) ∉ A ∧
      C < |periodicBirkhoffSum f α 0 1| := by
  intro x₁ A f
  have hf_per : Function.Periodic f 1 := fun x ↦ by dsimp only [f]; rw [Int.fract_add_one]
  have hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1) := by
    have hsub1 :
        IntegrableOn (fun x : ℝ ↦ (1 / 2 - x) ^ (-1 / 2 : ℝ)) (Set.Ico (0 : ℝ) (1 / 2)) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
        (r := (-1 / 2 : ℝ)) (by norm_num)
      have hc := (h.comp_sub_left (1 / 2 : ℝ)).symm
      exact (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mp
        (by simpa [sub_zero, sub_self] using hc)
    have hsub2 :
        IntegrableOn (fun x : ℝ ↦ (x - 1 / 2) ^ (-1 / 2 : ℝ)) (Set.Ico (1 / 2 : ℝ) 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
        (r := (-1 / 2 : ℝ)) (by norm_num)
      have hc := h.comp_sub_right (1 / 2 : ℝ)
      have h12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      have hc' : IntervalIntegrable (fun x : ℝ ↦ (x - 1 / 2) ^ (-1 / 2 : ℝ)) volume (1 / 2) 1 := by
        convert hc using 2 <;> norm_num
      exact (intervalIntegrable_iff_integrableOn_Ico_of_le h12).mp hc'
    have heq1 : Set.EqOn f (fun x : ℝ ↦ (1 / 2 - x) ^ (-1 / 2 : ℝ)) (Set.Ico (0 : ℝ) (1 / 2)) := by
      intro x hx
      dsimp only [f]
      rw [Int.fract_eq_self.mpr ⟨hx.1, hx.2.trans (by norm_num)⟩, ite_eq_right (ne_of_lt hx.2)]
      rw [abs_of_nonpos (by linarith [hx.2]), neg_sub, Real.sqrt_eq_rpow, one_div,
        ← Real.rpow_neg (by linarith [hx.2])]
      norm_num
    have heq2 : Set.EqOn f (fun x : ℝ ↦ (x - 1 / 2) ^ (-1 / 2 : ℝ)) (Set.Ioo (1 / 2 : ℝ) 1) := by
      intro x hx
      dsimp only [f]
      rw [Int.fract_eq_self.mpr ⟨by linarith [hx.1], hx.2⟩, ite_eq_right (ne_of_gt hx.1)]
      rw [abs_of_nonneg (by linarith [hx.1]), Real.sqrt_eq_rpow, one_div,
        ← Real.rpow_neg (by linarith [hx.1])]
      norm_num
    have h1 : IntegrableOn f (Set.Ico (0 : ℝ) (1 / 2)) :=
      hsub1.congr_fun heq1.symm measurableSet_Ico
    have h2 : IntegrableOn f (Set.Ico (1 / 2 : ℝ) 1) :=
      ((hsub2.mono_set Set.Ioo_subset_Ico_self).congr_fun heq2.symm measurableSet_Ioo).congr_set_ae
        Ioo_ae_eq_Ico.symm
    have hunion : Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
      Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)
    exact hunion ▸ h1.union h2
  refine ⟨hf_per, hf_int, ⟨by norm_num, by norm_num⟩,
    fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩, fun C hC ↦ ?_⟩
  let M : ℝ := |∫ x in Set.Ico (0 : ℝ) 1, f x|
  let K : ℝ := C + M + 1
  have hK_pos : 0 < K := by positivity
  let ε : ℝ := min (1 / 8) (1 / (4 * K ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / (4 * K ^ 2) := min_le_right _ _
  have hε_8 : ε ≤ 1 / 8 := min_le_left _ _
  obtain ⟨α, hα_irr, hα_lo, hα_hi⟩ := exists_irrational_btwn (by linarith : (1 / 2 : ℝ) < 1 / 2 + ε)
  refine ⟨α, hα_irr, ?_, ?_⟩
  · have hfr : Int.fract (1 * α + 0 - x₁) = α - 1 / 2 := by
      dsimp only [x₁]
      rw [one_mul, add_zero]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]; intro ⟨h1, _⟩; linarith
  · rw [periodicBirkhoffSum_one, add_zero]
    have hfr : Int.fract α = α := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hf_val : f α = 1 / Real.sqrt (α - 1 / 2) := by
      dsimp only [f]; rw [hfr, ite_eq_right (by linarith), abs_of_pos (by linarith)]
    have hsq_lt : Real.sqrt (α - 1 / 2) < 1 / (2 * K) := by
      have hlt : α - 1 / 2 < 1 / (4 * K ^ 2) := (by linarith : α - 1 / 2 < ε).trans_le hε_le
      have h := Real.sqrt_lt_sqrt (by linarith) hlt
      have hsq : 1 / (4 * K ^ 2) = (1 / (2 * K)) ^ 2 := by field_simp [hK_pos.ne']; ring
      rwa [hsq, Real.sqrt_sq (by positivity)] at h
    have hf_gt : 2 * K < f α := by
      rw [hf_val, lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have h2K : 2 * K * Real.sqrt (α - 1 / 2) < 2 * K * (1 / (2 * K)) :=
        mul_lt_mul_of_pos_left hsq_lt (by positivity)
      rw [show 2 * K * (1 / (2 * K)) = 1 by field_simp [hK_pos.ne']] at h2K
      exact h2K
    have htri : f α - M ≤ |f α - ∫ x in Set.Ico (0 : ℝ) 1, f x| := by
      have h1 : f α ≤ |f α - ∫ x in Set.Ico (0 : ℝ) 1, f x| + |∫ x in Set.Ico (0 : ℝ) 1, f x| := by
        have := abs_add_le (f α - ∫ x in Set.Ico (0 : ℝ) 1, f x) (∫ x in Set.Ico (0 : ℝ) 1, f x)
        rw [sub_add_cancel] at this
        exact (le_abs_self (f α)).trans this
      dsimp only [M]; linarith
    have : C < 2 * K - M := by dsimp only [K]; linarith
    linarith

end DenjoyKoksmaWithSingularity

end Papers.arxiv_2303_15992
