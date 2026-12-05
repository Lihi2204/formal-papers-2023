module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankar A. Deka, Sriram S. K. S. Narayanan, Umesh Vaidya,
"Path-Integral Formula for Computing Koopman Eigenfunctions",
arXiv:2307.06805, https://arxiv.org/abs/2307.06805.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_06805.Examples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Statement Discrepancies in arXiv:2307.06805

This module provides self-contained, compiling counterexamples on genuine `C²` hyperbolic dynamical
systems for each of the statement discrepancies documented in `README.md#formalization-notes`:

1. **Theorem 1 (Equation `(10)`)**:
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem1_integrand` proves on the
   `C²` Hurwitz system `x' = -(x - x³)` on `(-1, 1)` (`λ = -1`) at `x = 1 / 2` and `t = 1` that
   replacing `e^{-λ τ}` inside the `dτ` integral by the printed `e^{-λ t}` strictly violates
   equality.
2. **Theorem 2**:
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem2_c1_not_c2` proves on the 2D
   `C²` Hurwitz hyperbolic system `x₁' = -2 x₁, x₂' = -3 x₂` on `ℝ²` (`λ_max = -2`, eigenvalue
   `λ = -3` with `-Re(-3) + 2 Re(-2) = -1 < 0`, left eigenvector `w(x) = x₂`) that the `C¹`
   (non-`C²`) principal Koopman eigenfunction `φ(x) = x₂ + |x₁| √|x₁|` satisfies every standing
   and local hypothesis of Theorem 2 (including `ContDiffOn ℝ 1 h univ`, `IsPrincipalPDE`,
   `IsPurelyNonlinear`, and `x₀ = (1, 0) ∈ 𝒟`), yet `e^{3t} h(s_t(x₀)) = 1 ↛ 0`.
3. **Corollary 1 (Equations `(16)`–`(17)`)**:
   - `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_corollary1_spectral_gap` proves on
     the 2D `C²` anti-stable system `x₁' = x₁, x₂' = 3 x₂ + x₁²` on `ℝ²` (`A = diag(1, 3)`,
     `λ_min = 1`, `λ_max = 3`, eigenvalue `λ = 3`, `w(x) = x₂`, `h(x) = x₁²`, `x₀ = (1, 0) ∈ 𝒟̄`)
     that the literal spectral inequality `Re(λ) - 2 Re(λ_max) = -3 < 0` (Eq. `(16)`) holds
     alongside all standing/local hypotheses, yet `e^{3t} h(s_{-t}(x₀)) = e^t ↛ 0` and the
     backward path integrand `e^t` is not Bochner-integrable on `[0, ∞)`.
   - `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_corollary1_formula` proves on the
     `C²` anti-stable system `x' = x - x³` on `(-1, 1)` (`λ = 1`) at `x = 1 / 2 ∈ 𝒟̄` that the
     literal integrand `e^t w(f(s_{-t}(x)))` using `f` instead of `f_n` fails Bochner
     integrability on `[0, ∞)`, and that adding rather than subtracting
     `∫_0^∞ e^t w(f_n(s_{-t}(x))) dt` strictly disagrees with `φ(1 / 2) = 1 / √3`.
4. **Theorem 4 (Equation `(19)`)**:
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem4_vectorField` proves on the
   2D `C²` hyperbolic saddle system `x₁' = -x₁, x₂' = 2 x₂ + x₁²` on `ℝ²` (`λ₁ = -1, λ₂ = 2`) at
   `x₀ = (2, 1)` that every hypothesis of Theorem 4 holds (`‖h(s_t(x₀))‖ = e^{-2t} ≤ 1`), the
   repaired formula using `f_n` converges to `φ(2, 1) = 2`, and the literal integrand
   `e^{-2t} w(f(s_t(x₀)))` using `f` instead of `f_n` fails integrability on `[0, ∞)`.

## Main declarations

- `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem1_integrand`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem2_c1_not_c2`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_corollary1_spectral_gap`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_corollary1_formula`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem4_vectorField`

## Source correspondence

Corresponds to the formalization notes in `README.md#formalization-notes` for Theorem 1,
Theorem 2, Corollary 1, Theorem 4, and Analytical Example 2 of Deka, Narayanan, and Vaidya
(arXiv:2307.06805v1, 2023-07-13).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2307_06805.KoopmanPathIntegral

/-! ### Shared Analytic & Spectral Helpers -/

/-- Helper showing that a function bounded below in norm by a positive constant `c > 0` on `[T, ∞)`
cannot be Bochner-integrable on `[0, ∞)` with respect to Lebesgue measure. -/
private lemma not_integrableOn_Ici_of_eventually_norm_ge {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (hge : ∀ t ≥ T, c ≤ ‖g t‖) :
    ¬ IntegrableOn g (Ici 0) volume := by
  intro hint
  have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖g t‖) (Ici T) volume :=
    (hint.mono_set (Ici_subset_Ici.mpr hT)).norm
  let M : ℝ := ∫ t in Ici T, ‖g t‖
  have hle_M : ∀ N : ℝ, 0 ≤ N → N * c ≤ M := by
    intro N hN
    have hTN : T ≤ T + N := by linarith
    have hint_uIcc : IntegrableOn (fun t : ℝ ↦ ‖g t‖) (uIcc T (T + N)) volume := by
      rw [uIcc_of_le hTN]
      exact hint_norm.mono_set fun u hu ↦ hu.1
    have hc_int : ∫ _ in T..(T + N), c = N * c := by
      simp [intervalIntegral.integral_const]
    have hmono : N * c ≤ ∫ t in T..(T + N), ‖g t‖ := by
      rw [← hc_int]
      exact intervalIntegral.integral_mono_on hTN intervalIntegrable_const
        hint_uIcc.intervalIntegrable fun t ht ↦ hge t ht.1
    have hset : ∫ t in T..(T + N), ‖g t‖ = ∫ t in Ioc T (T + N), ‖g t‖ :=
      intervalIntegral.integral_of_le hTN
    have hle_Ici : ∫ t in Ioc T (T + N), ‖g t‖ ≤ M :=
      setIntegral_mono_set hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun u (hu : u ∈ Ioc T (T + N)) ↦ hu.1.le)
    linarith
  let N₀ : ℝ := max 0 ((M + 1) / c)
  have hbound := hle_M N₀ (le_max_left _ _)
  have hgt : M + 1 ≤ N₀ * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  linarith

/-- Characteristic-polynomial roots of a `2 × 2` real diagonal operator `diag(a, b)` are
precisely `a` and `b`. -/
private lemma aeval_charpoly_diag2_eq_zero_iff (a b : ℝ) (z : ℂ) :
    aeval z
      (((Matrix.mulVecLin (Matrix.of ![![a, 0], ![0, b]])).toContinuousLinearMap :
          (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).charpoly = 0 ↔
      z = (a : ℂ) ∨ z = (b : ℂ) := by
  have hmat : Matrix.of ![![a, 0], ![0, b]] = Matrix.diagonal ![a, b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  change aeval z (Matrix.mulVecLin (Matrix.of ![![a, 0], ![0, b]])).charpoly = 0 ↔ _
  rw [hmat, Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_two, sub_eq_zero]

/-- Signed square root `t ↦ if 0 ≤ t then √|t| else -√|t|`, giving `(2 / 3)` times the derivative
of `t ↦ |t| * √|t|`. -/
private noncomputable def signedSqrtAbs (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.sqrt |t| else -Real.sqrt |t|

/-- Derivative of the scalar function `t ↦ |t| * √|t|` at every `t : ℝ`. -/
private lemma hasDerivAt_abs_mul_sqrt_abs (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| * Real.sqrt |u|) ((3 / 2 : ℝ) * signedSqrtAbs t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun u : ℝ ↦ |u| * Real.sqrt |u|) =ᶠ[𝓝 t]
        (fun u : ℝ ↦ (-u) * Real.sqrt (-u)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with u (hu : u < 0)
      simp [abs_of_neg hu]
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
    have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (-u)) (-1 / (2 * Real.sqrt (-t))) t :=
      hneg.sqrt (by linarith)
    have hprod := hneg.mul hsqrt
    refine (hprod.congr_of_eventuallyEq hEq).congr_deriv ?_
    have hne : Real.sqrt (-t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (by linarith)
    have hnotle : ¬ (0 : ℝ) ≤ t := not_le.mpr ht
    simp only [signedSqrtAbs, hnotle, ↓reduceIte, abs_of_neg ht]
    field_simp [hne]
    nlinarith [hsq]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [signedSqrtAbs, le_refl, ↓reduceIte, zero_add, abs_zero, Real.sqrt_zero, mul_zero,
      sub_zero, smul_zero]
    refine Asymptotics.IsLittleO.of_norm_left ?_
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sq_pos_of_pos hc)] with u hu
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    have hsq_le : Real.sqrt |u| ≤ c := by
      calc Real.sqrt |u| ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hu.le
        _ = c := Real.sqrt_sq hc.le
    rw [norm_norm, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      Real.norm_eq_abs, mul_comm |u|]
    exact mul_le_mul_of_nonneg_right hsq_le (abs_nonneg u)
  · have hEq : (fun u : ℝ ↦ |u| * Real.sqrt |u|) =ᶠ[𝓝 t]
        (fun u : ℝ ↦ u * Real.sqrt u) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
      simp [abs_of_pos hu]
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
      (hasDerivAt_id t).sqrt ht.ne'
    have hprod := (hasDerivAt_id t).mul hsqrt
    refine (hprod.congr_of_eventuallyEq hEq).congr_deriv ?_
    have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    simp only [signedSqrtAbs, ht.le, ↓reduceIte, abs_of_pos ht, id_eq]
    field_simp [hne]
    nlinarith [hsq]

/-- Continuity of `signedSqrtAbs` on `ℝ`. -/
private lemma continuous_signedSqrtAbs : Continuous signedSqrtAbs := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : signedSqrtAbs =ᶠ[𝓝 t] (fun u : ℝ ↦ -Real.sqrt (-u)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with u (hu : u < 0)
      have hnotle : ¬ (0 : ℝ) ≤ u := not_le.mpr hu
      simp only [signedSqrtAbs, hnotle, ↓reduceIte, abs_of_neg hu]
    exact ContinuousAt.congr
      (Real.continuous_sqrt.continuousAt.comp continuous_neg.continuousAt).neg hEq.symm
  · rw [ContinuousAt]
    simp only [signedSqrtAbs, le_refl, ↓reduceIte, abs_zero, Real.sqrt_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun u : ℝ ↦ Real.sqrt |u|) (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) ?_
    · rw [Real.norm_eq_abs, signedSqrtAbs]
      split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    · simpa [Function.comp_def] using
        (Real.continuous_sqrt.comp continuous_abs).continuousAt (x := (0 : ℝ)).tendsto
  · have hEq : signedSqrtAbs =ᶠ[𝓝 t] Real.sqrt := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
      simp only [signedSqrtAbs, hu.le, ↓reduceIte, abs_of_pos hu]
    exact ContinuousAt.congr Real.continuous_sqrt.continuousAt hEq.symm

/-! ### 1. Disproof of the Frozen-Exponent Characteristics Integrand -/

/-- Lower bound `1 / (2 e) ≤ cubicFlow (-1) τ (1 / 2)` for all `τ ∈ [0, 1]`. -/
private lemma cubicFlow_neg_one_half_lower {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    1 / (2 * Real.exp 1) ≤ cubicFlow (-1) τ (1 / 2) := by
  rw [cubicFlow_apply]
  have hden_le : (1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) ^ 2) * Real.exp (-2 * (-1 : ℝ) * τ) ≤
      Real.exp 1 ^ 2 := by
    have hexp_le : Real.exp (-2 * (-1 : ℝ) * τ) ≤ Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith [hτ.2])
    have h1 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by
      nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    calc (1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) ^ 2) * Real.exp (-2 * (-1 : ℝ) * τ)
        = (1 / 4 : ℝ) * 1 + (3 / 4 : ℝ) * Real.exp (-2 * (-1 : ℝ) * τ) := by ring
      _ ≤ (1 / 4 : ℝ) * (Real.exp 1 ^ 2) + (3 / 4 : ℝ) * (Real.exp 1 ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      _ = Real.exp 1 ^ 2 := by ring
  have hsqrt_le : Real.sqrt
      ((1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) ^ 2) * Real.exp (-2 * (-1 : ℝ) * τ)) ≤
        Real.exp 1 :=
    (Real.sqrt_le_sqrt hden_le).trans_eq (Real.sqrt_sq (Real.exp_nonneg 1))
  have hpos_den : 0 < Real.sqrt
      ((1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) ^ 2) * Real.exp (-2 * (-1 : ℝ) * τ)) :=
    Real.sqrt_pos.mpr (cubicDenom_pos τ (by norm_num))
  calc 1 / (2 * Real.exp 1) = (1 / 2 : ℝ) / Real.exp 1 := by ring
    _ ≤ (1 / 2 : ℝ) / Real.sqrt
          ((1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) ^ 2) * Real.exp (-2 * (-1 : ℝ) * τ)) :=
        div_le_div_of_nonneg_left (by norm_num) hpos_den hsqrt_le

/-- Strict positivity of `∫ τ in 0..1, (e^1 - e^τ) * (cubicFlow (-1) τ (1 / 2))³`. -/
private lemma integral_exp_diff_cubicFlow_pos :
    0 < ∫ τ in (0 : ℝ)..1, (Real.exp 1 - Real.exp τ) * (cubicFlow (-1) τ (1 / 2)) ^ 3 := by
  have horb_cont : ContinuousOn (fun τ : ℝ ↦ cubicFlow (-1) τ (1 / 2)) (Icc 0 1) :=
    ((isFlowOf_cubicFlow (-1)).isForwardFlowOf.continuousOn_orbit
      (by norm_num)).mono Icc_subset_Ici_self
  let g_diff : ℝ → ℝ := fun τ ↦ (Real.exp 1 - Real.exp τ) * (cubicFlow (-1) τ (1 / 2)) ^ 3
  have hg_int : IntervalIntegrable g_diff volume 0 1 :=
    ((continuousOn_const.sub Real.continuous_exp.continuousOn).mul
      (horb_cont.pow 3)).intervalIntegrable_of_Icc zero_le_one
  let c₀ : ℝ := (Real.exp 1 - Real.exp (1 / 2)) * (1 / (2 * Real.exp 1)) ^ 3
  have hc₀_pos : 0 < c₀ := by
    have hexp_lt : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    positivity
  have hg_nonneg : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ g_diff τ := fun τ hτ ↦
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hτ.2))
      (pow_nonneg (le_trans (by positivity) (cubicFlow_neg_one_half_lower hτ)) 3)
  have hg_half : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), c₀ ≤ g_diff τ := fun τ hτ ↦ by
    have h1 : Real.exp 1 - Real.exp (1 / 2) ≤ Real.exp 1 - Real.exp τ :=
      sub_le_sub_left (Real.exp_le_exp.mpr hτ.2) _
    have h2 : (1 / (2 * Real.exp 1)) ^ 3 ≤ (cubicFlow (-1) τ (1 / 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (cubicFlow_neg_one_half_lower ⟨hτ.1, by linarith [hτ.2]⟩) 3
    exact mul_le_mul h1 h2 (by positivity)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hτ.2])))
  have hmem_half : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 :=
    mem_uIcc_of_le (by norm_num) (by norm_num)
  have hsub_0_half : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc left_mem_uIcc hmem_half
  have hsub_half_1 : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc hmem_half right_mem_uIcc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set hsub_0_half) (hg_int.mono_set hsub_half_1)
  have hint_half1 : (1 / 2 : ℝ) * c₀ ≤ ∫ τ in (0 : ℝ)..(1 / 2), g_diff τ := by
    have hc_int : ∫ _ in (0 : ℝ)..(1 / 2), c₀ = (1 / 2 : ℝ) * c₀ := by
      simp [intervalIntegral.integral_const]
    rw [← hc_int]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hg_int.mono_set hsub_0_half) hg_half
  have hint_half2 : 0 ≤ ∫ τ in (1 / 2 : ℝ)..1, g_diff τ :=
    intervalIntegral.integral_nonneg (by norm_num) fun τ hτ ↦
      hg_nonneg τ ⟨by linarith [hτ.1], hτ.2⟩
  change 0 < ∫ τ in (0 : ℝ)..1, g_diff τ
  rw [← hsplit]
  linarith [hc₀_pos]

/-- On the `C²` Hurwitz hyperbolic system `x' = -(x - x³)` on `(-1, 1)` (`λ = -1`), at `x = 1 / 2`
and `t = 1`, replacing `e^{-λ τ}` inside the `dτ` integral by the frozen factor `e^{-λ t}`
strictly breaks the finite-horizon method-of-characteristics identity. -/
theorem counterexample_theorem1_integrand :
    let f := cubicVecField (-1)
    let A : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
    let s := cubicFlow (-1)
    let w : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
    let h := cubicNonlinearPart
    let x : ℝ := 1 / 2
    let t : ℝ := 1
    h x ≠ Complex.exp (-(-1 : ℂ) * (t : ℂ)) * h (s t x) +
      ∫ τ in (0 : ℝ)..t,
        Complex.exp (-(-1 : ℂ) * (t : ℂ)) * w (nonlinearPart f A (s τ x)) := by
  intro f A s w h x t heq
  have hf_c2 : ContDiffOn ℝ 2 f (Ioo (-1 : ℝ) 1) := by
    change ContDiffOn ℝ 2 (fun y : ℝ ↦ (-1 : ℝ) * (y - y ^ 3)) (Ioo (-1 : ℝ) 1)
    exact contDiffOn_const.mul (contDiffOn_id.sub (contDiffOn_id.pow 3))
  have hfA : HasFDerivAt f A 0 := by
    have hd : HasDerivAt f (-1) 0 := by
      have hf_eq : f = fun y : ℝ ↦ (-1 : ℝ) * (y - y ^ 3) := rfl
      rw [hf_eq]
      have h1 : HasDerivAt (fun y : ℝ ↦ y - y ^ 3) 1 0 := by
        simpa [Pi.sub_def] using
          HasDerivAt.sub (hasDerivAt_id (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).pow 3)
      simpa using h1.const_mul (-1 : ℝ)
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp [A])
  obtain ⟨_, hh_c2, hh_nl⟩ := contDiffOn_and_purelyNonlinear_cubic
  have hφ : IsKoopmanGenEigenfunction f (Ioo (-1 : ℝ) 1) (-1 : ℂ) (fun y ↦ w y + h y) := by
    have hsum : (fun y : ℝ ↦ w y + h y) = cubicEigenfun := by
      ext y; simp [w, h, cubicNonlinearPart_def]
    rw [hsum]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      isKoopmanGenEigenfunction_cubicEigenfun (-1)
  have hpde : IsPrincipalPDE f (Ioo (-1 : ℝ) 1) A (-1 : ℂ) w h :=
    ((isKoopmanGenEigenfunction_add_iff isOpen_Ioo (by norm_num)
      (by simp [f, cubicVecField_apply]) hfA (hh_c2.of_le (by norm_num)) hh_nl.2).mp hφ).2
  have htrue := eq_characteristics_formula isOpen_Ioo hf_c2.continuousOn
    (isFlowOf_cubicFlow (-1)).isForwardFlowOf (hh_c2.of_le (by norm_num)) hpde
    (show x ∈ Ioo (-1 : ℝ) 1 by norm_num [x]) (show (0 : ℝ) ≤ t by norm_num [t])
  have hint_eq : ∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s (-1 : ℂ) w x τ =
      ∫ τ in (0 : ℝ)..t,
        Complex.exp (-(-1 : ℂ) * (t : ℂ)) * w (nonlinearPart f A (s τ x)) := by
    linear_combination htrue.symm.trans heq
  have hre_eq := congrArg Complex.re hint_eq
  have hnl_val : ∀ τ : ℝ, nonlinearPart f A (s τ x) = (s τ x) ^ 3 := fun τ ↦ by
    simp only [f, A, cubicVecField_apply, nonlinearPart_apply, neg_apply,
      ContinuousLinearMap.id_apply]; ring
  have horb_cont : ContinuousOn (fun τ : ℝ ↦ s τ x) (Icc 0 1) :=
    ((isFlowOf_cubicFlow (-1)).isForwardFlowOf.continuousOn_orbit
      (by norm_num [x])).mono Icc_subset_Ici_self
  have hL : (∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s (-1 : ℂ) w x τ).re =
      ∫ τ in (0 : ℝ)..1, Real.exp τ * (s τ x) ^ 3 := by
    have hc : (fun τ : ℝ ↦ forwardPathIntegrand f A s (-1 : ℂ) w x τ) =
        fun τ : ℝ ↦ ((Real.exp τ * (s τ x) ^ 3 : ℝ) : ℂ) := by
      ext τ; rw [forwardPathIntegrand_apply, hnl_val]; simp [w, ← Complex.ofReal_exp]
    change (∫ τ in (0 : ℝ)..1, forwardPathIntegrand f A s (-1 : ℂ) w x τ).re = _
    rw [hc]
    exact (Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.ofRealCLM.continuous.comp_continuousOn
        (Real.continuous_exp.continuousOn.mul (horb_cont.pow 3))).intervalIntegrable_of_Icc
        zero_le_one)).symm
  have hR : (∫ τ in (0 : ℝ)..t,
      Complex.exp (-(-1 : ℂ) * (t : ℂ)) * w (nonlinearPart f A (s τ x))).re =
      ∫ τ in (0 : ℝ)..1, Real.exp 1 * (s τ x) ^ 3 := by
    have hc : (fun τ : ℝ ↦ Complex.exp (-(-1 : ℂ) * (t : ℂ)) * w (nonlinearPart f A (s τ x))) =
        fun τ : ℝ ↦ ((Real.exp 1 * (s τ x) ^ 3 : ℝ) : ℂ) := by
      ext τ
      have hexp1 : Complex.exp (-(-1 : ℂ) * (t : ℂ)) = ((Real.exp 1 : ℝ) : ℂ) := by
        dsimp [t]; rw [Complex.ofReal_exp]; congr 1; norm_num
      rw [hnl_val, hexp1]; simp [w]
    change (∫ τ in (0 : ℝ)..1,
      Complex.exp (-(-1 : ℂ) * (t : ℂ)) * w (nonlinearPart f A (s τ x))).re = _
    rw [hc]
    exact (Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.ofRealCLM.continuous.comp_continuousOn
        (continuousOn_const.mul (horb_cont.pow 3))).intervalIntegrable_of_Icc
        zero_le_one)).symm
  rw [hL, hR] at hre_eq
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ Real.exp τ * (s τ x) ^ 3) volume 0 1 :=
    (Real.continuous_exp.continuousOn.mul (horb_cont.pow 3)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ Real.exp 1 * (s τ x) ^ 3) volume 0 1 :=
    (continuousOn_const.mul (horb_cont.pow 3)).intervalIntegrable_of_Icc zero_le_one
  have hsub0 : ∫ τ in (0 : ℝ)..1, (Real.exp 1 - Real.exp τ) * (s τ x) ^ 3 = 0 := by
    have hfun : (fun τ : ℝ ↦ (Real.exp 1 - Real.exp τ) * (s τ x) ^ 3) =
        fun τ : ℝ ↦ Real.exp 1 * (s τ x) ^ 3 - Real.exp τ * (s τ x) ^ 3 := by ext τ; ring
    rw [hfun, intervalIntegral.integral_sub hint2 hint1]
    linarith
  linarith [integral_exp_diff_cubicFlow_pos]

/-! ### 2. Sharpness of `C²` Smoothness of `h_λ` in the Boundary-Decay Theorem -/

/-- Exact flow verification for the 2D linear Hurwitz system `x₁' = -2 x₁, x₂' = -3 x₂`. -/
private lemma isFlowOf_hurwitzDiag2D :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-2 * x 0, -3 * x 1]
    let s : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![Real.exp (-2 * t) * x 0, Real.exp (-3 * t) * x 1]
    IsFlowOf f univ s := by
  intro f s
  refine ⟨fun x _ ↦ ?_, fun _ _ _ ↦ mem_univ _, fun x _ t ↦ ?_, fun x _ t τ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [s]
  · refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasDerivAt (fun τ ↦ Real.exp (-2 * τ) * x 0) (-2 * (Real.exp (-2 * t) * x 0)) t
      have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2)
      exact (h1.exp.mul_const (x 0)).congr_deriv (by ring)
    · change HasDerivAt (fun τ ↦ Real.exp (-3 * τ) * x 1) (-3 * (Real.exp (-3 * t) * x 1)) t
      have h1 : HasDerivAt (fun τ : ℝ ↦ -3 * τ) (-3) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-3)
      exact (h1.exp.mul_const (x 1)).congr_deriv (by ring)
  · ext i; fin_cases i
    · change Real.exp (-2 * (t + τ)) * x 0 = Real.exp (-2 * t) * (Real.exp (-2 * τ) * x 0)
      rw [mul_add, Real.exp_add]; ring
    · change Real.exp (-3 * (t + τ)) * x 1 = Real.exp (-3 * t) * (Real.exp (-3 * τ) * x 1)
      rw [mul_add, Real.exp_add]; ring

/-- On the 2D `C²` Hurwitz hyperbolic system `x₁' = -2 x₁, x₂' = -3 x₂` on `ℝ²`
(`λ_max = -2`, eigenvalue `λ = -3` with `-Re(-3) + 2 Re(-2) = -1 < 0`, left eigenvector
`w(x) = x₂`), the `C¹` (non-`C²`) principal Koopman eigenfunction `φ(x) = x₂ + |x₁| √|x₁|`
satisfies `IsHyperbolicSystem`, `IsHurwitzStable`, `IsMaxRealPartEigenvalue`,
`aeval (-3) charpoly = 0`, `ContDiffOn ℝ 1 h univ`, `IsPrincipalPDE`, `IsPurelyNonlinear`,
`IsKoopmanGenEigenfunction`, and `x₀ = (1, 0) ∈ domainOfAttraction s univ`, yet
`e^{3t} h(s_t(x₀)) = 1` does not converge to `0` as `t → ∞`. -/
theorem counterexample_theorem2_c1_not_c2 :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-2 * x 0, -3 * x 1]
    let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (Matrix.mulVecLin (Matrix.of ![![(-2 : ℝ), 0], ![0, -3]])).toContinuousLinearMap
    let s : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![Real.exp (-2 * t) * x 0, Real.exp (-3 * t) * x 1]
    let w : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2))
    let h : (Fin 2 → ℝ) → ℂ := fun x ↦ ((|x 0| * Real.sqrt |x 0| : ℝ) : ℂ)
    let x₀ : Fin 2 → ℝ := ![1, 0]
    IsHyperbolicSystem f univ A ∧
    A.IsHurwitzStable ∧
    IsMaxRealPartEigenvalue A (-2 : ℂ) ∧
    aeval (-3 : ℂ) (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).charpoly = 0 ∧
    -(-3 : ℂ).re + 2 * (-2 : ℂ).re < 0 ∧
    IsFlowOf f univ s ∧
    IsLeftEigenvector A (-3 : ℂ) w ∧
    ContDiffOn ℝ 1 h univ ∧
    IsPurelyNonlinear h ∧
    IsPrincipalPDE f univ A (-3 : ℂ) w h ∧
    IsKoopmanGenEigenfunction f univ (-3 : ℂ) (fun x ↦ w x + h x) ∧
    IsKoopmanEigenfunction s univ (-3 : ℂ) (fun x ↦ w x + h x) ∧
    x₀ ∈ domainOfAttraction s univ ∧
    ¬ Tendsto (fun t : ℝ ↦ Complex.exp (-(-3 : ℂ) * (t : ℂ)) * h (s t x₀)) atTop (𝓝 0) := by
  intro f A s w h x₀
  have hf_eq_A : f = A := by
    ext x i; fin_cases i <;> simp [f, A, dotProduct, Fin.sum_univ_two]
  have hA_hurwitz : A.IsHurwitzStable := by
    rw [ContinuousLinearMap.isHurwitzStable_iff]
    intro z hz
    rcases (aeval_charpoly_diag2_eq_zero_iff (-2) (-3) z).mp hz with rfl | rfl <;> norm_num
  have hhyp : IsHyperbolicSystem f univ A := by
    refine ⟨mem_univ _, isOpen_univ, ?_, ?_, ?_, hA_hurwitz.isSpectrallyHyperbolic⟩
    · rw [hf_eq_A]; exact A.contDiff.contDiffOn
    · rw [hf_eq_A]; exact map_zero A
    · rw [hf_eq_A]; exact A.hasFDerivAt
  have hmax : IsMaxRealPartEigenvalue A (-2 : ℂ) := by
    refine ⟨(aeval_charpoly_diag2_eq_zero_iff (-2) (-3) (-2 : ℂ)).mpr (Or.inl (by norm_num)),
      fun z hz ↦ ?_⟩
    rcases (aeval_charpoly_diag2_eq_zero_iff (-2) (-3) z).mp hz with rfl | rfl <;> norm_num
  have hlam_eig : aeval (-3 : ℂ) (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).charpoly = 0 :=
    (aeval_charpoly_diag2_eq_zero_iff (-2) (-3) (-3 : ℂ)).mpr (Or.inr (by norm_num))
  have hs_flow : IsFlowOf f univ s := isFlowOf_hurwitzDiag2D
  have hw_eig : IsLeftEigenvector A (-3 : ℂ) w := fun x ↦ by
    simp [w, A, dotProduct, Fin.sum_univ_two]
  let π0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 2)
  have hh_fd : ∀ x : Fin 2 → ℝ, HasFDerivAt h
      (Complex.ofRealCLM.comp (((3 / 2 : ℝ) * signedSqrtAbs (x 0)) • π0)) x :=
    fun x ↦ by
      have hcomp := (hasDerivAt_abs_mul_sqrt_abs (x 0)).hasFDerivAt.comp x (π0.hasFDerivAt (x := x))
      have hreal : HasFDerivAt (fun y : Fin 2 → ℝ ↦ |y 0| * Real.sqrt |y 0|)
          (((3 / 2 : ℝ) * signedSqrtAbs (x 0)) • π0) x := by
        refine hcomp.congr_fderiv ?_
        ext v; simp [π0, mul_comm]
      exact Complex.ofRealCLM.hasFDerivAt.comp x hreal
  have hh_cd1 : ContDiffOn ℝ 1 h univ := by
    have hcd : ContDiff ℝ 1 h := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hh_fd x).differentiableAt, ?_⟩
      have hfderiv_eq : fderiv ℝ h = fun x : Fin 2 → ℝ ↦
          Complex.ofRealCLM.comp (((3 / 2 : ℝ) * signedSqrtAbs (x 0)) • π0) :=
        funext fun x ↦ (hh_fd x).fderiv
      rw [hfderiv_eq]
      have hcont_smul : Continuous (fun x : Fin 2 → ℝ ↦
          ((3 / 2 : ℝ) * signedSqrtAbs (x 0)) • π0) :=
        (continuous_const.mul (continuous_signedSqrtAbs.comp (continuous_apply 0))).smul
          continuous_const
      exact (ContinuousLinearMap.compL ℝ (Fin 2 → ℝ) ℝ ℂ Complex.ofRealCLM).continuous.comp
        hcont_smul
    exact hcd.contDiffOn
  have hh_nl : IsPurelyNonlinear h := by
    refine ⟨by simp [h], (hh_fd 0).congr_fderiv (by ext v; simp [π0, signedSqrtAbs])⟩
  have hφ_eig : IsKoopmanEigenfunction s univ (-3 : ℂ) (fun x ↦ w x + h x) := by
    intro x _ t _
    dsimp only
    have hexp3 : Complex.exp ((-3 : ℂ) * (t : ℂ)) = ((Real.exp (-3 * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp3]
    have hw_s : w (s t x) = ((Real.exp (-3 * t) * x 1 : ℝ) : ℂ) := by simp [w, s]
    have hw_x : w x = ((x 1 : ℝ) : ℂ) := by simp [w]
    rw [hw_s, hw_x]
    simp only [h, s, Matrix.cons_val_zero]
    have habs : |Real.exp (-2 * t) * x 0| = Real.exp (-2 * t) * |x 0| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq : Real.sqrt (Real.exp (-2 * t) * |x 0|) = Real.exp (-t) * Real.sqrt |x 0| := by
      rw [Real.sqrt_mul (Real.exp_nonneg _), ← Real.sqrt_sq (Real.exp_nonneg (-t))]
      congr 2; rw [← Real.exp_nat_mul]; ring_nf
    have hexp_mul : Real.exp (-2 * t) * Real.exp (-t) = Real.exp (-3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [habs, hsq]
    calc ((Real.exp (-3 * t) * x 1 : ℝ) : ℂ) +
          ((Real.exp (-2 * t) * |x 0| * (Real.exp (-t) * Real.sqrt |x 0|) : ℝ) : ℂ)
        = ((Real.exp (-3 * t) * x 1 +
            (Real.exp (-2 * t) * Real.exp (-t)) * (|x 0| * Real.sqrt |x 0|) : ℝ) : ℂ) := by
          push_cast; ring
      _ = ((Real.exp (-3 * t) : ℝ) : ℂ) *
            (((x 1 : ℝ) : ℂ) + ((|x 0| * Real.sqrt |x 0| : ℝ) : ℂ)) := by
          rw [hexp_mul]; push_cast; ring
  have hφ_gen : IsKoopmanGenEigenfunction f univ (-3 : ℂ) (fun x ↦ w x + h x) :=
    (isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction isOpen_univ hs_flow.isForwardFlowOf
      (w.contDiff.contDiffOn.add hh_cd1)).mp hφ_eig
  have hpde : IsPrincipalPDE f univ A (-3 : ℂ) w h :=
    ((isKoopmanGenEigenfunction_add_iff isOpen_univ (mem_univ _) hhyp.2.2.2.1 hhyp.2.2.2.2.1
      hh_cd1 hh_nl.2).mp hφ_gen).2
  have hx₀_doa : x₀ ∈ domainOfAttraction s univ := by
    refine ⟨mem_univ _, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp only [s, x₀, Matrix.cons_val_zero, Pi.zero_apply, mul_one]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    · simp [s, x₀]
  refine ⟨hhyp, hA_hurwitz, hmax, hlam_eig, by norm_num, hs_flow, hw_eig, hh_cd1, hh_nl, hpde,
    hφ_gen, hφ_eig, hx₀_doa, ?_⟩
  have hconst1 :
      (fun t : ℝ ↦ Complex.exp (-(-3 : ℂ) * (t : ℂ)) * h (s t x₀)) = fun _ ↦ (1 : ℂ) := by
    ext t
    have hexp3 : Complex.exp (-(-3 : ℂ) * (t : ℂ)) = ((Real.exp (3 * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp3]
    simp only [h, s, x₀, Matrix.cons_val_zero, mul_one]
    rw [abs_of_pos (Real.exp_pos _)]
    have hsq : Real.sqrt (Real.exp (-2 * t)) = Real.exp (-t) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-t))]; congr 1
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hsq, ← Complex.ofReal_mul]
    have h1 : Real.exp (3 * t) * (Real.exp (-2 * t) * Real.exp (-t)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hz : 3 * t + (-2 * t + -t) = 0 := by ring
      rw [hz, Real.exp_zero]
    rw [h1, Complex.ofReal_one]
  rw [hconst1]
  intro ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-! ### 3. Disproof of the Anti-Stable Spectral-Gap Condition (`λ_max` vs `λ_min`) and Formula -/

/-- Exact flow verification for the 2D `C²` anti-stable system
`x₁' = x₁, x₂' = 3 x₂ + x₁²`. -/
private lemma isFlowOf_antiStable2D :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, 3 * x 1 + x 0 ^ 2]
    let s : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![x 0 * Real.exp t,
        x 1 * Real.exp (3 * t) + x 0 ^ 2 * (Real.exp (3 * t) - Real.exp (2 * t))]
    IsFlowOf f univ s := by
  intro f s
  refine ⟨fun x _ ↦ ?_, fun _ _ _ ↦ mem_univ _, fun x _ t ↦ ?_, fun x _ t τ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [s]
  · refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [s, f] using (Real.hasDerivAt_exp t).const_mul (x 0)
    · change HasDerivAt
          (fun τ ↦ x 1 * Real.exp (3 * τ) + x 0 ^ 2 * (Real.exp (3 * τ) - Real.exp (2 * τ)))
          (3 * (x 1 * Real.exp (3 * t) + x 0 ^ 2 * (Real.exp (3 * t) - Real.exp (2 * t))) +
            (x 0 * Real.exp t) ^ 2) t
      have he3 : HasDerivAt (fun τ : ℝ ↦ Real.exp (3 * τ)) (3 * Real.exp (3 * t)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ 3 * τ) 3 t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 3
        simpa only [mul_comm] using h1.exp
      have he2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
        simpa only [mul_comm] using h1.exp
      have hcomb := HasDerivAt.add (he3.const_mul (x 1))
        ((HasDerivAt.sub he3 he2).const_mul (x 0 ^ 2))
      refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hexp_sq : (x 0 * Real.exp t) ^ 2 = x 0 ^ 2 * Real.exp (2 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [hexp_sq]; ring
  · ext i; fin_cases i
    · change x 0 * Real.exp (t + τ) = (x 0 * Real.exp τ) * Real.exp t
      rw [Real.exp_add]; ring
    · change x 1 * Real.exp (3 * (t + τ)) +
          x 0 ^ 2 * (Real.exp (3 * (t + τ)) - Real.exp (2 * (t + τ))) =
        (x 1 * Real.exp (3 * τ) + x 0 ^ 2 * (Real.exp (3 * τ) - Real.exp (2 * τ))) *
          Real.exp (3 * t) +
        (x 0 * Real.exp τ) ^ 2 * (Real.exp (3 * t) - Real.exp (2 * t))
      have he3 : Real.exp (3 * (t + τ)) = Real.exp (3 * t) * Real.exp (3 * τ) := by
        rw [mul_add, Real.exp_add]
      have he2 : Real.exp (2 * (t + τ)) = Real.exp (2 * t) * Real.exp (2 * τ) := by
        rw [mul_add, Real.exp_add]
      have hsq : (x 0 * Real.exp τ) ^ 2 = x 0 ^ 2 * Real.exp (2 * τ) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [he3, he2, hsq]; ring

/-- On the 2D `C²` anti-stable hyperbolic system `x₁' = x₁, x₂' = 3 x₂ + x₁²` on `ℝ²`
(`A = diag(1, 3)`, `λ_min = 1`, `λ_max = 3`, eigenvalue `λ = 3`, `w(x) = x₂`, `h(x) = x₁²`,
principal Koopman eigenfunction `φ(x) = x₂ + x₁²`), at `x₀ = (1, 0) ∈ 𝒟̄`:
1. the inequality `Re(λ) - 2 Re(λ_max) = -3 < 0` using `λ_max` holds alongside all standing
   hypotheses (`IsHyperbolicSystem`, `IsAntiStable`, `IsFlowOf`, `IsLeftEigenvector`,
   `ContDiffOn ℝ 2 h univ`, `IsPurelyNonlinear h`, `IsKoopmanGenEigenfunction`, `x₀ ∈ 𝒟̄`); yet
2. `e^{3t} h(s_{-t}(x₀)) = e^t` does not converge to `0` as `t → ∞`, and
   `backwardPathIntegrand f A s 3 w x₀` (which equals `e^t`) is not Bochner-integrable on `[0, ∞)`.
Thus the minimal-real-part eigenvalue `λ_min` cannot be replaced by `λ_max` in dimension `≥ 2`. -/
theorem counterexample_corollary1_spectral_gap :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, 3 * x 1 + x 0 ^ 2]
    let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (Matrix.mulVecLin (Matrix.of ![![(1 : ℝ), 0], ![0, 3]])).toContinuousLinearMap
    let s : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![x 0 * Real.exp t,
        x 1 * Real.exp (3 * t) + x 0 ^ 2 * (Real.exp (3 * t) - Real.exp (2 * t))]
    let w : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2))
    let h : (Fin 2 → ℝ) → ℂ := fun x ↦ ((x 0 ^ 2 : ℝ) : ℂ)
    let x₀ : Fin 2 → ℝ := ![1, 0]
    IsHyperbolicSystem f univ A ∧
    IsAntiStable A ∧
    IsMaxRealPartEigenvalue A (3 : ℂ) ∧
    IsMinRealPartEigenvalue A (1 : ℂ) ∧
    (3 : ℂ).re - 2 * (3 : ℂ).re < 0 ∧
    IsFlowOf f univ s ∧
    IsLeftEigenvector A (3 : ℂ) w ∧
    ContDiffOn ℝ 2 h univ ∧
    IsPurelyNonlinear h ∧
    IsKoopmanGenEigenfunction f univ (3 : ℂ) (fun x ↦ w x + h x) ∧
    x₀ ∈ backwardDomainOfAttraction s univ ∧
    ¬ Tendsto (fun t : ℝ ↦ Complex.exp ((3 : ℂ) * (t : ℂ)) * h (s (-t) x₀)) atTop (𝓝 0) ∧
    ¬ IntegrableOn (backwardPathIntegrand f A s (3 : ℂ) w x₀) (Ici 0) volume := by
  intro f A s w h x₀
  let π0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 2)
  let π1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)
  have hA_anti : IsAntiStable A := fun z hz ↦ by
    rcases (aeval_charpoly_diag2_eq_zero_iff 1 3 z).mp hz with rfl | rfl <;> norm_num
  have hmax : IsMaxRealPartEigenvalue A (3 : ℂ) := by
    refine ⟨(aeval_charpoly_diag2_eq_zero_iff 1 3 (3 : ℂ)).mpr (Or.inr (by norm_num)),
      fun z hz ↦ ?_⟩
    rcases (aeval_charpoly_diag2_eq_zero_iff 1 3 z).mp hz with rfl | rfl <;> norm_num
  have hmin : IsMinRealPartEigenvalue A (1 : ℂ) := by
    refine ⟨(aeval_charpoly_diag2_eq_zero_iff 1 3 (1 : ℂ)).mpr (Or.inl (by norm_num)),
      fun z hz ↦ ?_⟩
    rcases (aeval_charpoly_diag2_eq_zero_iff 1 3 z).mp hz with rfl | rfl <;> norm_num
  have hf_cd2 : ContDiffOn ℝ 2 f univ := by
    have hcd : ContDiff ℝ 2 f := contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact π0.contDiff
      · exact (π1.contDiff.const_smul (3 : ℝ)).add (π0.contDiff.pow 2)
    exact hcd.contDiffOn
  have hsq_fd : ∀ x : Fin 2 → ℝ, HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) ((2 * x 0) • π0) x :=
    fun x ↦ by
      have hp0 := π0.hasFDerivAt (x := x)
      refine ((hp0.mul hp0).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [π0, sq])).congr_fderiv ?_
      ext v; simp [π0]; ring
  have hfA : HasFDerivAt f A 0 := by
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) π0 0 := π0.hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 3 * y 1 + y 0 ^ 2) ((3 : ℝ) • π1) 0 := by
      have h3 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 3 * y 1) ((3 : ℝ) • π1) 0 :=
        π1.hasFDerivAt.const_mul 3
      refine (h3.add (hsq_fd 0)).congr_fderiv ?_
      ext v; simp
    have hpi : HasFDerivAt f (ContinuousLinearMap.pi ![π0, (3 : ℝ) • π1]) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · simpa [f] using h0
      · simpa [f] using h1
    refine hpi.congr_fderiv ?_
    ext v i; fin_cases i <;> simp [A, π0, π1, dotProduct, Fin.sum_univ_two]
  have hhyp : IsHyperbolicSystem f univ A :=
    ⟨mem_univ _, isOpen_univ, hf_cd2, by ext i; fin_cases i <;> simp [f], hfA,
      fun z hz ↦ (hA_anti z hz).ne'⟩
  have hw_eig : IsLeftEigenvector A (3 : ℂ) w := fun x ↦ by
    simp [w, A, dotProduct, Fin.sum_univ_two]
  have hh_cd2 : ContDiffOn ℝ 2 h univ :=
    (Complex.ofRealCLM.contDiff.comp (π0.contDiff.pow 2)).contDiffOn
  have hh_fd : ∀ x : Fin 2 → ℝ, HasFDerivAt h (Complex.ofRealCLM.comp ((2 * x 0) • π0)) x :=
    fun x ↦ Complex.ofRealCLM.hasFDerivAt.comp x (hsq_fd x)
  have hh_nl : IsPurelyNonlinear h :=
    ⟨by simp [h], (hh_fd 0).congr_fderiv (by ext v; simp [π0])⟩
  have hφ_gen : IsKoopmanGenEigenfunction f univ (3 : ℂ) (fun x ↦ w x + h x) := by
    refine ⟨w.contDiff.contDiffOn.add (hh_cd2.of_le (by norm_num)), fun x _ ↦ ?_⟩
    rw [koopmanGenerator_apply]
    dsimp only
    have hfd : fderiv ℝ (fun y ↦ w y + h y) x = w + Complex.ofRealCLM.comp ((2 * x 0) • π0) :=
      (w.hasFDerivAt.add (hh_fd x)).fderiv
    rw [hfd, add_apply]
    have hw_f : w (f x) = ((3 * x 1 + x 0 ^ 2 : ℝ) : ℂ) := by simp [w, f]
    have hw_x : w x = ((x 1 : ℝ) : ℂ) := by simp [w]
    rw [hw_f, hw_x]
    simp only [h, f, π0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_apply, Complex.ofRealCLM_apply, Matrix.cons_val_zero, smul_eq_mul]
    push_cast; ring
  have hx₀_bdoa : x₀ ∈ backwardDomainOfAttraction s univ := by
    rw [mem_backwardDomainOfAttraction_iff]
    refine ⟨mem_univ _, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp only [s, x₀, Matrix.cons_val_zero, Pi.zero_apply, one_mul]
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    · change Tendsto
          (fun t : ℝ ↦ (0 : ℝ) * Real.exp (3 * -t) +
            (1 : ℝ) ^ 2 * (Real.exp (3 * -t) - Real.exp (2 * -t)))
          atTop (𝓝 0)
      have h3 : Tendsto (fun t : ℝ ↦ Real.exp (3 * -t)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-3 : ℝ) < 0))).congr fun t ↦ by
            change Real.exp ((-3 : ℝ) * t) = Real.exp (3 * -t)
            congr 1; ring
      have h2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * -t)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).congr fun t ↦ by
            change Real.exp ((-2 : ℝ) * t) = Real.exp (2 * -t)
            congr 1; ring
      simpa only [zero_mul, zero_add, one_pow, one_mul, sub_zero] using h3.sub h2
  have hexp_val : ∀ t : ℝ,
      Complex.exp ((3 : ℂ) * (t : ℂ)) * h (s (-t) x₀) = ((Real.exp t : ℝ) : ℂ) := fun t ↦ by
    have hexp3 : Complex.exp ((3 : ℂ) * (t : ℂ)) = ((Real.exp (3 * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp3]
    simp only [h, s, x₀, Matrix.cons_val_zero, one_mul, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hnot_lim :
      ¬ Tendsto (fun t : ℝ ↦ Complex.exp ((3 : ℂ) * (t : ℂ)) * h (s (-t) x₀)) atTop (𝓝 0) := by
    intro hlim
    have hnorm : Tendsto (fun t : ℝ ↦ ‖((Real.exp t : ℝ) : ℂ)‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hlim).congr fun t ↦ congrArg norm (hexp_val t)
    have hlt := (hnorm.eventually (Iio_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))
    obtain ⟨t, ht1, ht0⟩ := hlt.exists
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg t)] at ht1
    linarith [Real.one_le_exp ht0]
  have hnot_int : ¬ IntegrableOn (backwardPathIntegrand f A s (3 : ℂ) w x₀) (Ici 0) volume := by
    have hge1 : ∀ t ≥ (0 : ℝ), (1 : ℝ) ≤ ‖backwardPathIntegrand f A s (3 : ℂ) w x₀ t‖ := by
      intro t ht
      have hnl : w (nonlinearPart f A (s (-t) x₀)) = h (s (-t) x₀) := by
        simp [w, f, A, h, nonlinearPart_apply, dotProduct, Fin.sum_univ_two]
      rw [backwardPathIntegrand_apply, hnl, hexp_val t, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg t)]
      exact Real.one_le_exp ht
    exact not_integrableOn_Ici_of_eventually_norm_ge zero_lt_one le_rfl hge1
  exact ⟨hhyp, hA_anti, hmax, hmin, by norm_num, isFlowOf_antiStable2D, hw_eig, hh_cd2, hh_nl,
    hφ_gen, hx₀_bdoa, hnot_lim, hnot_int⟩

/-- Helper limit for `counterexample_corollary1_formula`: along `cubicFlow 1 (-t) (1 / 2)`, the
norm `‖e^t f(s_{-t}(1 / 2))‖` converges to `(1 / 2) / √(3 / 4) > 0` as `t → ∞`. -/
private lemma tendsto_norm_exp_cubicVecField_backward :
    Tendsto
      (fun t : ℝ ↦
        ‖Complex.exp ((1 : ℂ) * (t : ℂ)) *
          Complex.ofRealCLM (cubicVecField 1 (cubicFlow 1 (-t) (1 / 2)))‖)
      atTop (𝓝 ((1 / 2 : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) := by
  let x : ℝ := 1 / 2
  have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := by norm_num [x]
  have hx_bdoa : x ∈ backwardDomainOfAttraction (cubicFlow 1) (Ioo (-1 : ℝ) 1) :=
    (cubicEigenfun_eq_backwardPathIntegral hx_mem).1
  have hval : ∀ᶠ t : ℝ in atTop,
      ‖Complex.exp ((1 : ℂ) * (t : ℂ)) *
        Complex.ofRealCLM (cubicVecField 1 (cubicFlow 1 (-t) x))‖ =
        (x / Real.sqrt (x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2))) *
          (1 - (cubicFlow 1 (-t) x) ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    have hs_mem : cubicFlow 1 (-t) x ∈ Ioo (-1 : ℝ) 1 :=
      (isFlowOf_cubicFlow 1).mapsTo hx_mem (-t)
    have hs_pos : 0 < cubicFlow 1 (-t) x := by
      rw [cubicFlow_apply]
      exact div_pos (by norm_num [x]) (Real.sqrt_pos.mpr (cubicDenom_pos (-t) hx_mem))
    have h1s : 0 < 1 - (cubicFlow 1 (-t) x) ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
    have hf_pos : 0 < cubicVecField 1 (cubicFlow 1 (-t) x) := by
      rw [cubicVecField_apply, one_mul]
      have hfac : cubicFlow 1 (-t) x - (cubicFlow 1 (-t) x) ^ 3 =
          cubicFlow 1 (-t) x * (1 - (cubicFlow 1 (-t) x) ^ 2) := by ring
      rw [hfac]; exact mul_pos hs_pos h1s
    rw [norm_mul, Complex.norm_exp, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_of_nonneg hf_pos.le]
    have hre : ((1 : ℂ) * (t : ℂ)).re = t := by simp
    rw [hre, cubicVecField_apply, one_mul]
    have hfactor : cubicFlow 1 (-t) x - (cubicFlow 1 (-t) x) ^ 3 =
        cubicFlow 1 (-t) x * (1 - (cubicFlow 1 (-t) x) ^ 2) := by ring
    rw [hfactor, ← mul_assoc]
    congr 1
    rw [cubicFlow_apply]
    have hden1 : 0 < x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2) := by
      have : 0 < 1 - x ^ 2 := by norm_num [x]
      positivity
    have hden_eq : x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * 1 * (-t)) =
        Real.exp (2 * t) * (x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2)) := by
      have h1 : -2 * (1 : ℝ) * (-t) = 2 * t := by ring
      have h2 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
        rw [← Real.exp_add]
        have hz : 2 * t + -2 * t = 0 := by ring
        rw [hz, Real.exp_zero]
      rw [h1]
      calc x ^ 2 + (1 - x ^ 2) * Real.exp (2 * t)
          = x ^ 2 * (Real.exp (2 * t) * Real.exp (-2 * t)) +
              (1 - x ^ 2) * Real.exp (2 * t) := by rw [h2, mul_one]
        _ = Real.exp (2 * t) * (x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2)) := by ring
    rw [hden_eq, Real.sqrt_mul (Real.exp_nonneg _)]
    have hsq_exp : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
      rw [← Real.sqrt_sq (Real.exp_nonneg t)]; congr 1
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hsq_exp]
    field_simp [(Real.exp_pos t).ne', (Real.sqrt_pos.mpr hden1).ne']
  refine Tendsto.congr' (hval.mono fun _ ht ↦ ht.symm) ?_
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hden_lim : Tendsto
      (fun t : ℝ ↦ Real.sqrt (x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2)))
      atTop (𝓝 (Real.sqrt (1 - x ^ 2))) := by
    have h0_lim : Tendsto (fun t : ℝ ↦ x ^ 2 * Real.exp (-2 * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul (x ^ 2)
    have h1 : Tendsto (fun t : ℝ ↦ x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2))
        atTop (𝓝 (0 + (1 - x ^ 2))) := h0_lim.add tendsto_const_nhds
    rw [zero_add] at h1
    exact Real.continuous_sqrt.continuousAt.tendsto.comp h1
  have h1_lim : Tendsto
      (fun t : ℝ ↦ x / Real.sqrt (x ^ 2 * Real.exp (-2 * t) + (1 - x ^ 2)))
      atTop (𝓝 (x / Real.sqrt (1 - x ^ 2))) :=
    tendsto_const_nhds.div hden_lim (Real.sqrt_pos.mpr (by norm_num [x])).ne'
  have h2_lim : Tendsto (fun t : ℝ ↦ 1 - (cubicFlow 1 (-t) x) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hx_bdoa.2.pow 2)
  simpa only [mul_one] using h1_lim.mul h2_lim

/-- On the `C²` anti-stable hyperbolic system `x' = x - x³` on `(-1, 1)` (`λ = 1`, `w(x) = x`),
at `x = 1 / 2 ∈ 𝒟̄`:
1. the integrand `e^t w(f(s_{-t}(x)))` using the full vector field `f` instead of `f_n` fails
   Bochner integrability on `[0, ∞)`; and
2. adding rather than subtracting `∫_0^∞ e^t w(f_n(s_{-t}(x))) dt` strictly disagrees with the
   true principal eigenfunction `φ(1 / 2) = 1 / √3`. -/
theorem counterexample_corollary1_formula :
    let f := cubicVecField 1
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let s := cubicFlow 1
    let w : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
    let x : ℝ := 1 / 2
    x ∈ backwardDomainOfAttraction s (Ioo (-1 : ℝ) 1) ∧
    ¬ IntegrableOn (fun t : ℝ ↦ Complex.exp ((1 : ℂ) * (t : ℂ)) * w (f (s (-t) x)))
        (Ici 0) volume ∧
    cubicEigenfun x ≠ w x + ∫ t in Ici (0 : ℝ), backwardPathIntegrand f A s 1 w x t := by
  intro f A s w x
  obtain ⟨hx_bdoa, hback⟩ := cubicEigenfun_eq_backwardPathIntegral (x := x) (by norm_num [x])
  refine ⟨hx_bdoa, ?_, ?_⟩
  · let c : ℝ := (x / Real.sqrt (1 - x ^ 2)) / 2
    have hpos_lim : 0 < x / Real.sqrt (1 - x ^ 2) := by
      dsimp [x]; exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hev_ge : ∀ᶠ t : ℝ in atTop,
        c ≤ ‖Complex.exp ((1 : ℂ) * (t : ℂ)) * w (f (s (-t) x))‖ :=
      (tendsto_norm_exp_cubicVecField_backward.eventually
        (Ioi_mem_nhds (half_lt_self hpos_lim))).mono fun _ ht ↦ ht.le
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_ge
    exact not_integrableOn_Ici_of_eventually_norm_ge (half_pos hpos_lim) (le_max_left 0 T₀)
      fun t ht ↦ hT₀ t ((le_max_right 0 T₀).trans ht)
  · intro hplus
    rw [backwardPathIntegral_def] at hback
    have hφ_eq_w : cubicEigenfun x = w x := by
      linear_combination (1 / 2 : ℂ) * hback + (1 / 2 : ℂ) * hplus
    have hre := congrArg Complex.re hφ_eq_w
    simp only [cubicEigenfun_def, w, x, Complex.ofReal_re, Complex.ofRealCLM_apply] at hre
    have hsq34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos34 : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hgt : (1 / 2 : ℝ) < (1 / 2 : ℝ) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hpos34]; nlinarith
    linarith

/-! ### 4. Disproof of the Full Vector Field Integrand at a Saddle Equilibrium -/

/-- Exact flow verification for the 2D `C²` hyperbolic saddle system
`x₁' = -x₁, x₂' = 2 x₂ + x₁²`. -/
private lemma isFlowOf_saddle2D :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-x 0, 2 * x 1 + x 0 ^ 2]
    let s : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![x 0 * Real.exp (-t),
        x 1 * Real.exp (2 * t) + (x 0 ^ 2 / 4) * (Real.exp (2 * t) - Real.exp (-2 * t))]
    IsFlowOf f univ s := by
  intro f s
  refine ⟨fun x _ ↦ ?_, fun _ _ _ ↦ mem_univ _, fun x _ t ↦ ?_, fun x _ t τ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [s]
  · refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simp only [s, f, Matrix.cons_val_zero]
      have h1 : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
      simpa [mul_comm, neg_mul] using (h1.exp).const_mul (x 0)
    · change HasDerivAt
          (fun τ ↦ x 1 * Real.exp (2 * τ) +
            (x 0 ^ 2 / 4) * (Real.exp (2 * τ) - Real.exp (-2 * τ)))
          (2 * (x 1 * Real.exp (2 * t) +
            (x 0 ^ 2 / 4) * (Real.exp (2 * t) - Real.exp (-2 * t))) +
            (x 0 * Real.exp (-t)) ^ 2) t
      have he2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
        simpa only [mul_comm] using h1.exp
      have hen2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * t)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2)
        simpa only [mul_comm] using h1.exp
      have hcomb := HasDerivAt.add (he2.const_mul (x 1))
        ((HasDerivAt.sub he2 hen2).const_mul (x 0 ^ 2 / 4))
      refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hexp_sq : (x 0 * Real.exp (-t)) ^ 2 = x 0 ^ 2 * Real.exp (-2 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [hexp_sq]; ring
  · ext i; fin_cases i
    · change x 0 * Real.exp (-(t + τ)) = (x 0 * Real.exp (-τ)) * Real.exp (-t)
      rw [neg_add, Real.exp_add]; ring
    · change x 1 * Real.exp (2 * (t + τ)) +
          (x 0 ^ 2 / 4) * (Real.exp (2 * (t + τ)) - Real.exp (-2 * (t + τ))) =
        (x 1 * Real.exp (2 * τ) + (x 0 ^ 2 / 4) * (Real.exp (2 * τ) - Real.exp (-2 * τ))) *
          Real.exp (2 * t) +
        ((x 0 * Real.exp (-τ)) ^ 2 / 4) * (Real.exp (2 * t) - Real.exp (-2 * t))
      have he1 : Real.exp (2 * (t + τ)) = Real.exp (2 * t) * Real.exp (2 * τ) := by
        rw [mul_add, Real.exp_add]
      have he2 : Real.exp (-2 * (t + τ)) = Real.exp (-2 * t) * Real.exp (-2 * τ) := by
        rw [mul_add, Real.exp_add]
      have he3 : (x 0 * Real.exp (-τ)) ^ 2 = x 0 ^ 2 * Real.exp (-2 * τ) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [he1, he2, he3]; ring

/-- On the 2D `C²` hyperbolic saddle system `x₁' = -x₁, x₂' = 2 x₂ + x₁²` on `ℝ²`
(`λ₁ = -1, λ₂ = 2`, unstable principal eigenfunction `φ(x) = x₂ + x₁² / 4` with `w(x) = x₂`,
`h(x) = x₁² / 4`), at `x₀ = (2, 1)` we have `‖h(s_t(x₀))‖ = e^{-2t} ≤ 1` for all `t ≥ 0`, the
path-integral formula using `f_n` converges to `φ(2, 1) = 2`, and the integrand
`e^{-2t} w(f(s_t(x₀)))` using the full vector field `f` instead of `f_n` is **not** integrable on
`[0, ∞)`. -/
theorem counterexample_theorem4_vectorField :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-x 0, 2 * x 1 + x 0 ^ 2]
    let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (Matrix.mulVecLin (Matrix.of ![![(-1 : ℝ), 0], ![0, 2]])).toContinuousLinearMap
    let s : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦
      ![x 0 * Real.exp (-t),
        x 1 * Real.exp (2 * t) + (x 0 ^ 2 / 4) * (Real.exp (2 * t) - Real.exp (-2 * t))]
    let w : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2))
    let h : (Fin 2 → ℝ) → ℂ := fun x ↦ ((x 0 ^ 2 / 4 : ℝ) : ℂ)
    let x₀ : Fin 2 → ℝ := ![2, 1]
    IsFlowOf f univ s ∧
    IsLeftEigenvector A (2 : ℂ) w ∧
    IsPurelyNonlinear h ∧
    IsKoopmanGenEigenfunction f univ (2 : ℂ) (fun x ↦ w x + h x) ∧
    (∀ t ≥ (0 : ℝ), ‖h (s t x₀)‖ ≤ 1) ∧
    w x₀ + h x₀ = forwardPathIntegral f A s (2 : ℂ) w x₀ ∧
    ¬ IntegrableOn (fun t : ℝ ↦ Complex.exp (-(2 : ℂ) * (t : ℂ)) * w (f (s t x₀)))
        (Ici 0) volume := by
  intro f A s w h x₀
  let π0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 2)
  have hs_flow : IsFlowOf f univ s := isFlowOf_saddle2D
  have hw_eig : IsLeftEigenvector A (2 : ℂ) w := fun x ↦ by
    simp [w, A, dotProduct, Fin.sum_univ_two]
  have hh_fd : ∀ x : Fin 2 → ℝ, HasFDerivAt h
      (Complex.ofRealCLM.comp ((x 0 / 2) • π0)) x := fun x ↦ by
    have hp0 := π0.hasFDerivAt (x := x)
    have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 / 4 : ℝ) * (y 0 * y 0))
        ((1 / 4 : ℝ) • (x 0 • π0 + x 0 • π0)) x := (hp0.mul hp0).const_smul (1 / 4 : ℝ)
    have hsq' : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 / 4) ((x 0 / 2) • π0) x := by
      refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_fderiv
        (by ext v; simp [π0]; ring)
    exact Complex.ofRealCLM.hasFDerivAt.comp x hsq'
  have hh_nl : IsPurelyNonlinear h :=
    ⟨by simp [h], (hh_fd 0).congr_fderiv (by ext v; simp [π0])⟩
  have hh_cd1 : ContDiffOn ℝ 1 h univ :=
    (Complex.ofRealCLM.contDiff.comp ((π0.contDiff.pow 2).div_const 4)).contDiffOn
  have hφ_gen : IsKoopmanGenEigenfunction f univ (2 : ℂ) (fun x ↦ w x + h x) := by
    refine ⟨w.contDiff.contDiffOn.add hh_cd1, fun x _ ↦ ?_⟩
    rw [koopmanGenerator_apply]
    dsimp only
    have hfd : fderiv ℝ (fun y ↦ w y + h y) x = w + Complex.ofRealCLM.comp ((x 0 / 2) • π0) :=
      (w.hasFDerivAt.add (hh_fd x)).fderiv
    rw [hfd, add_apply]
    have hw_f : w (f x) = ((2 * x 1 + x 0 ^ 2 : ℝ) : ℂ) := by simp [w, f]
    have hw_x : w x = ((x 1 : ℝ) : ℂ) := by simp [w]
    rw [hw_f, hw_x]
    simp only [h, f, π0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_apply, Complex.ofRealCLM_apply, Matrix.cons_val_zero, smul_eq_mul]
    push_cast; ring
  have hbdd : ∀ t ≥ (0 : ℝ), ‖h (s t x₀)‖ ≤ 1 := fun t ht ↦ by
    simp only [h, s, x₀, Matrix.cons_val_zero, Complex.norm_real]
    have hval : (2 * Real.exp (-t)) ^ 2 / 4 = Real.exp (-2 * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hval, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hf_cont : ContinuousOn f univ := by
    have hc : Continuous f := continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_apply 0).neg
      · exact (continuous_const.mul (continuous_apply 1)).add ((continuous_apply 0).pow 2)
    exact hc.continuousOn
  have hint_fn : IntegrableOn (forwardPathIntegrand f A s (2 : ℂ) w x₀) (Ici 0) volume := by
    have heq : forwardPathIntegrand f A s (2 : ℂ) w x₀ =
        fun t : ℝ ↦ ((4 * Real.exp (-4 * t) : ℝ) : ℂ) := by
      ext t
      have hnl : w (nonlinearPart f A (s t x₀)) = (((s t x₀ 0) ^ 2 : ℝ) : ℂ) := by
        simp [w, f, A, nonlinearPart_apply, dotProduct, Fin.sum_univ_two]
      have hexp : Complex.exp (-(2 : ℂ) * (t : ℂ)) = ((Real.exp (-2 * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [forwardPathIntegrand_apply, hnl, hexp, ← Complex.ofReal_mul]
      congr 1
      simp only [s, x₀, Matrix.cons_val_zero]
      have hsq : (2 * Real.exp (-t)) ^ 2 = 4 * Real.exp (-2 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have hexp2 : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq]; linarith
    rw [heq]
    have hreal_int : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-4 * t)) (Ici 0) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi (by simp)]
      exact ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 4)).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi).const_mul 4
    exact Complex.ofRealCLM.integrable_comp hreal_int
  have hthm4 := eq_forwardPathIntegral_of_saddle isOpen_univ hf_cont (by norm_num) hw_eig
    hs_flow.isForwardFlowOf hh_cd1 hφ_gen (Subset.refl univ) (mem_univ x₀)
    ⟨1, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbdd t ht⟩ hint_fn
  refine ⟨hs_flow, hw_eig, hh_nl, hφ_gen, hbdd, hthm4, ?_⟩
  have hge4 : ∀ t ≥ (0 : ℝ),
      (4 : ℝ) ≤ ‖Complex.exp (-(2 : ℂ) * (t : ℂ)) * w (f (s t x₀))‖ := fun t _ ↦ by
    have hval : Complex.exp (-(2 : ℂ) * (t : ℂ)) * w (f (s t x₀)) =
        ((4 + 2 * Real.exp (-4 * t) : ℝ) : ℂ) := by
      have hexp : Complex.exp (-(2 : ℂ) * (t : ℂ)) = ((Real.exp (-2 * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hwf : w (f (s t x₀)) =
          ((2 * (1 * Real.exp (2 * t) + (2 ^ 2 / 4 : ℝ) * (Real.exp (2 * t) - Real.exp (-2 * t))) +
              (2 * Real.exp (-t)) ^ 2 : ℝ) : ℂ) := by
        simp [w, f, s, x₀]
      rw [hexp, hwf, ← Complex.ofReal_mul]
      congr 1
      have hsq : (2 * Real.exp (-t)) ^ 2 = 4 * Real.exp (-2 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
        rw [← Real.exp_add]
        have hz : -2 * t + 2 * t = 0 := by ring
        rw [hz, Real.exp_zero]
      have hexp4 : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-2 * t) *
            (2 * (1 * Real.exp (2 * t) +
              (2 ^ 2 / 4 : ℝ) * (Real.exp (2 * t) - Real.exp (-2 * t))) +
              (2 * Real.exp (-t)) ^ 2)
          = Real.exp (-2 * t) * (4 * Real.exp (2 * t) + 2 * Real.exp (-2 * t)) := by
            rw [hsq]; ring
        _ = 4 * (Real.exp (-2 * t) * Real.exp (2 * t)) +
              2 * (Real.exp (-2 * t) * Real.exp (-2 * t)) := by ring
        _ = 4 + 2 * Real.exp (-4 * t) := by rw [hcancel, hexp4]; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_nonneg (-4 * t)]
  exact not_integrableOn_Ici_of_eventually_norm_ge (by norm_num) le_rfl hge4

end Papers.arxiv_2307_06805.KoopmanPathIntegral
