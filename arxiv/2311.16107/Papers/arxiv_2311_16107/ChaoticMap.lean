module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_16107.Theory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Properties of the Trigonometric Chaotic Map and Literal Algorithm 01

Rigorous real-analytic study of the piecewise trigonometric map `trigChaoticMap`
(`paper.md`, lines 36–44) and the literal pseudocode
`Algorithm 01` (lines 56–73):

## Main results

* `trigChaoticMap_gt_half_of_pos_lt_half`, `trigChaoticMap_mem_Ioo_of_pos_lt_half`:
  every positive iterate `0 < x < 1 / 2` escapes into `(52 / 100, 202 / 100) ⊆ (1 / 2, ∞)` in
  a single step, so no two consecutive positive iterates stay on the first branch.
* `hasDerivAt_trigChaoticMap_of_lt`, `deriv_trigChaoticMap_gt_one_of_lt`,
  `log_abs_deriv_trigChaoticMap_pos_of_lt`:
  for all parameters `0 < A ≤ π` (covering the paper's `0 < A < 2`), the first branch is
  strictly expanding with derivative `1 + A * sin(2 A x) > 1` and strictly positive local
  Lyapunov stretching `log |T_A'(x)| > 0`.
* `hasDerivAt_trigChaoticMap_of_gt`, `abs_deriv_trigChaoticMap_gt_one_of_gt`,
  `log_abs_deriv_trigChaoticMap_pos_of_gt`:
  on `(1 / 2, π / 2)`, the second branch has derivative `-1 / cos(x) ^ 2` with
  `|T_A'(x)| > 1` and strictly positive local Lyapunov stretching `log |T_A'(x)| > 0`.
* `trigChaoticMap_not_continuousAt_half_zero`:
  jump discontinuity at `x = 1 / 2` for `A = 0`.
* `trigChaoticMap_unbounded_below_near_pi_div_two`:
  unboundedness on `(1 / 2, π / 2)` as `x → (π / 2)⁻`, showing the map does not preserve
  any bounded interval containing `(0, π / 2)`.
* `algorithm01Output_const`, `algorithm01Output_not_bijective`,
  `algorithm01_coordNonlinearity_zero`, `algorithm01_sacEntry_zero`,
  `algorithm01_differentialUniformity_eq_256`:
  as literally printed in lines 56–73 (without updating `Xn`/`Xa` or reading `W`/`Y`),
  Algorithm 01 outputs a constant table with zero nonlinearity, zero SAC, and maximal
  differential uniformity `256`.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Finset Filter Topology

/-! ### 1. Escape and Range Bounds on the First Branch -/

/-- Lower bound `52 / 100 + x ≤ trigChaoticMap A x` for all `x < 1 / 2`. -/
theorem trigChaoticMap_ge_of_lt (A : ℝ) {x : ℝ} (hx : x < 1 / 2) :
    (52 : ℝ) / 100 + x ≤ trigChaoticMap A x := by
  rw [trigChaoticMap_of_lt hx]
  have hsq : 0 ≤ Real.sin (A * x) ^ 2 := sq_nonneg _
  linarith

/-- Every `x ∈ (0, 1 / 2)` maps strictly above `1 / 2` in a single step, so the first branch
cannot repeat consecutively on positive orbits. -/
theorem trigChaoticMap_gt_half_of_pos_lt_half (A : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (1 : ℝ) / 2 < trigChaoticMap A x := by
  have h := trigChaoticMap_ge_of_lt A hx1
  linarith

/-- Sharp range enclosure `trigChaoticMap A x ∈ (52 / 100, 202 / 100)` for `0 < x < 1 / 2`. -/
theorem trigChaoticMap_mem_Ioo_of_pos_lt_half (A : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (52 : ℝ) / 100 < trigChaoticMap A x ∧ trigChaoticMap A x < (202 : ℝ) / 100 := by
  rw [trigChaoticMap_of_lt hx1]
  have hsq0 : 0 ≤ Real.sin (A * x) ^ 2 := sq_nonneg _
  have hsq1 : Real.sin (A * x) ^ 2 ≤ 1 := Real.sin_sq_le_one (A * x)
  constructor <;> linarith

/-! ### 2. Derivatives and Strict Local Lyapunov Expansion on Both Branches -/

/-- Exact derivative of `trigChaoticMap A` on the first branch `x < 1 / 2`. -/
theorem hasDerivAt_trigChaoticMap_of_lt (A : ℝ) {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt (trigChaoticMap A) (1 + A * Real.sin (2 * A * x)) x := by
  have hloc : trigChaoticMap A =ᶠ[𝓝 x]
      fun t ↦ (52 : ℝ) / 100 + t + Real.sin (A * t) ^ 2 := by
    filter_upwards [eventually_lt_nhds hx] with t ht
    exact trigChaoticMap_of_lt ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have h1 : HasDerivAt (fun t : ℝ ↦ (52 : ℝ) / 100 + t) 1 x :=
    (hasDerivAt_id x).const_add ((52 : ℝ) / 100)
  have hAx : HasDerivAt (fun t : ℝ ↦ A * t) A x := by
    simpa using (hasDerivAt_id x).const_mul A
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (A * t)) (Real.cos (A * x) * A) x :=
    (Real.hasDerivAt_sin (A * x)).comp x hAx
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sin (A * t) ^ 2)
      (Real.cos (A * x) * A * Real.sin (A * x) + Real.sin (A * x) * (Real.cos (A * x) * A)) x := by
    simpa [sq] using hsin.fun_mul hsin
  have hsum : HasDerivAt (fun t : ℝ ↦ (52 : ℝ) / 100 + t + Real.sin (A * t) ^ 2)
      (1 + (Real.cos (A * x) * A * Real.sin (A * x) +
        Real.sin (A * x) * (Real.cos (A * x) * A))) x :=
    h1.add hsq
  convert hsum using 1
  have h2sin : Real.sin (2 * A * x) = 2 * Real.sin (A * x) * Real.cos (A * x) := by
    rw [mul_assoc, Real.sin_two_mul]
  rw [h2sin]
  ring

/-- For `0 < A ≤ π` (covering the paper's range `0 < A < 2`) and `0 < x < 1 / 2`, the derivative
of `trigChaoticMap A` on the first branch strictly exceeds `1`. -/
theorem deriv_trigChaoticMap_gt_one_of_lt {A x : ℝ} (hA0 : 0 < A) (hApi : A ≤ Real.pi)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    1 < 1 + A * Real.sin (2 * A * x) := by
  have hpos : 0 < 2 * A * x := by positivity
  have hlt : 2 * A * x < Real.pi := by nlinarith
  have hsin : 0 < Real.sin (2 * A * x) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hmul : 0 < A * Real.sin (2 * A * x) := mul_pos hA0 hsin
  linarith

/-- Strictly positive local Lyapunov stretching `log |T_A'(x)| > 0` on the first branch. -/
theorem log_abs_deriv_trigChaoticMap_pos_of_lt {A x : ℝ} (hA0 : 0 < A) (hApi : A ≤ Real.pi)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    0 < Real.log |1 + A * Real.sin (2 * A * x)| := by
  have hgt := deriv_trigChaoticMap_gt_one_of_lt hA0 hApi hx0 hx1
  rw [abs_of_pos (by linarith)]
  exact Real.log_pos hgt

/-- Exact derivative of `trigChaoticMap A` on the second branch `1 / 2 < x` away from poles
`cos x = 0`. -/
theorem hasDerivAt_trigChaoticMap_of_gt (A : ℝ) {x : ℝ} (hx : 1 / 2 < x)
    (hcos : Real.cos x ≠ 0) :
    HasDerivAt (trigChaoticMap A) (-(1 / Real.cos x ^ 2)) x := by
  have hloc : trigChaoticMap A =ᶠ[𝓝 x]
      fun t ↦ (3 : ℝ) / 2 + A / 2 - Real.tan t := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact trigChaoticMap_of_ge ht.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have hc : HasDerivAt (fun _ : ℝ ↦ (3 : ℝ) / 2 + A / 2) 0 x := hasDerivAt_const x _
  have htan : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hcos
  have hsub : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) / 2 + A / 2 - Real.tan t)
      (0 - 1 / Real.cos x ^ 2) x := hc.sub htan
  simpa using hsub

/-- On `(1 / 2, π / 2)`, the magnitude of the derivative of the second branch strictly exceeds
`1`. -/
theorem abs_deriv_trigChaoticMap_gt_one_of_gt {x : ℝ} (hx1 : 1 / 2 < x)
    (hx2 : x < Real.pi / 2) :
    1 < |-(1 / Real.cos x ^ 2)| := by
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
  have hcos_lt : Real.cos x < 1 := by
    have hlt : Real.cos x < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    simpa using hlt
  have hsq_pos : 0 < Real.cos x ^ 2 := sq_pos_of_pos hcos_pos
  have hsq_lt : Real.cos x ^ 2 < 1 := by nlinarith
  rw [abs_neg, abs_of_pos (div_pos one_pos hsq_pos), one_lt_div hsq_pos]
  exact hsq_lt

/-- Strictly positive local Lyapunov stretching `log |T_A'(x)| > 0` on `(1 / 2, π / 2)`. -/
theorem log_abs_deriv_trigChaoticMap_pos_of_gt {x : ℝ} (hx1 : 1 / 2 < x)
    (hx2 : x < Real.pi / 2) :
    0 < Real.log |-(1 / Real.cos x ^ 2)| :=
  Real.log_pos (abs_deriv_trigChaoticMap_gt_one_of_gt hx1 hx2)

/-! ### 3. Discontinuity at `x = 1 / 2` and Tangent Singularity near `π / 2` -/

/-- At parameter `A = 0`, `trigChaoticMap 0` has a jump discontinuity at `x = 1 / 2`: the left
limit equals `102 / 100` whereas `trigChaoticMap 0 (1 / 2) = 3 / 2 - tan (1 / 2) < 102 / 100`. -/
theorem trigChaoticMap_not_continuousAt_half_zero :
    ¬ ContinuousAt (trigChaoticMap 0) (1 / 2) := by
  have hval : trigChaoticMap 0 (1 / 2) < (102 : ℝ) / 100 := by
    rw [trigChaoticMap_of_ge le_rfl]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_gt : (1 : ℝ) / 2 - ((1 / 2 : ℝ) ^ 3) / 6 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
    have hcos_le : Real.cos (1 / 2 : ℝ) ≤ 9 / 10 := by
      have hsin2 : (Real.sin (1 / 2 : ℝ)) ^ 2 + (Real.cos (1 / 2 : ℝ)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (1 / 2)
      nlinarith
    have htan_gt : (48 : ℝ) / 100 < Real.tan (1 / 2 : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos]
      nlinarith
    linarith
  have hlim : Tendsto (trigChaoticMap 0) (𝓝[<] ((1 : ℝ) / 2)) (𝓝 ((102 : ℝ) / 100)) := by
    have hlin : Tendsto (fun t : ℝ ↦ (52 : ℝ) / 100 + t) (𝓝[<] ((1 : ℝ) / 2))
        (𝓝 ((102 : ℝ) / 100)) := by
      have hc : Continuous (fun t : ℝ ↦ (52 : ℝ) / 100 + t) := by fun_prop
      have h1 : (52 : ℝ) / 100 + (1 : ℝ) / 2 = (102 : ℝ) / 100 := by norm_num
      rw [← h1]
      exact (hc.tendsto ((1 : ℝ) / 2)).mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [trigChaoticMap_of_lt ht]
    simp
  intro hcont
  have hlim' : Tendsto (trigChaoticMap 0) (𝓝[<] ((1 : ℝ) / 2))
      (𝓝 (trigChaoticMap 0 (1 / 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : trigChaoticMap 0 (1 / 2) = (102 : ℝ) / 100 := tendsto_nhds_unique hlim' hlim
  linarith

/-- Near the tangent pole `x = π / 2`, `trigChaoticMap A` is unbounded below on `(1 / 2, π / 2)`
for every parameter `A : ℝ`. -/
theorem trigChaoticMap_unbounded_below_near_pi_div_two (A M : ℝ) :
    ∃ x ∈ Set.Ioo ((1 : ℝ) / 2) (Real.pi / 2), trigChaoticMap A x < M := by
  let B : ℝ := max 1 ((3 : ℝ) / 2 + A / 2 - M + 1)
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ε : ℝ := min ((1 : ℝ) / 4) (1 / (2 * B))
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεle1 : ε ≤ 1 / 4 := min_le_left _ _
  have hεle2 : ε ≤ 1 / (2 * B) := min_le_right _ _
  let x : ℝ := Real.pi / 2 - ε
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx1 : (1 : ℝ) / 2 < x := by dsimp [x]; linarith
  have hx2 : x < Real.pi / 2 := by dsimp [x]; linarith
  refine ⟨x, ⟨hx1, hx2⟩, ?_⟩
  rw [trigChaoticMap_of_ge hx1.le, Real.tan_eq_sin_div_cos]
  have hcos_eq : Real.cos x = Real.sin ε := by
    dsimp [x]
    exact Real.cos_pi_div_two_sub ε
  have hsin_eq : Real.sin x = Real.cos ε := by
    dsimp [x]
    exact Real.sin_pi_div_two_sub ε
  have hsinε_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hεpos (by linarith)
  have hsinε_le : Real.sin ε ≤ ε := Real.sin_le hεpos.le
  have hcosε_ge : (1 : ℝ) / 2 ≤ Real.cos ε := by
    have hsq : Real.sin ε ^ 2 + Real.cos ε ^ 2 = 1 := Real.sin_sq_add_cos_sq ε
    have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    nlinarith
  have hdiv : B ≤ Real.sin x / Real.cos x := by
    rw [hsin_eq, hcos_eq, le_div_iff₀ hsinε_pos]
    have hBε : B * ε ≤ 1 / 2 := by
      have h1 : B * ε ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hεle2 hBpos.le
      have h2 : B * (1 / (2 * B)) = 1 / 2 := by field_simp
      linarith
    nlinarith
  have hBgt : (3 : ℝ) / 2 + A / 2 - M < B := by
    have := le_max_right (1 : ℝ) ((3 : ℝ) / 2 + A / 2 - M + 1)
    linarith
  linarith

/-! ### 4. Formal Analysis of Literal Algorithm 01 (Lines 56–73) -/

/-- Literal Algorithm 01 writes the exact same byte to all 256 table entries because `Xa` and `B`
are never updated inside the `WHILE` loop. -/
theorem algorithm01Output_const (xa B : ℝ) (i j : Fin 256) :
    algorithm01Output xa B i = algorithm01Output xa B j := by
  rw [algorithm01Output_apply, algorithm01Output_apply]

/-- Literal Algorithm 01 never produces a bijective `8 × 8` S-box for any inputs `xa, B : ℝ`. -/
theorem algorithm01Output_not_bijective (xa B : ℝ) :
    ¬ Function.Bijective (algorithm01Output xa B) := by
  intro hbij
  have hinj := hbij.1 (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩)
    (algorithm01Output_const xa B _ _)
  simp at hinj

/-- The `SBox 8 8` induced by literal Algorithm 01 is never bijective. -/
theorem algorithm01_sbox_not_bijective (xa B : ℝ) :
    ¬ Function.Bijective (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)) := by
  rw [sboxOfFin_bijective_iff]
  exact algorithm01Output_not_bijective xa B

/-- Every coordinate function of literal Algorithm 01 has nonlinearity `0`. -/
theorem algorithm01_coordNonlinearity_zero (xa B : ℝ) (j : Fin 8) :
    coordNonlinearity (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)) j = 0 := by
  let S : SBox 8 8 := sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)
  have hconst : ∀ x : BitString 8, sboxCoord S j x =
      ((BitString.equivFin 8).symm (algorithm01Byte xa B)) j := by
    intro x
    simp [S, sboxCoord_apply, sboxOfFin_apply, algorithm01Output_apply]
  have hw0 : (walshSum (sboxCoord S j) 0).natAbs = 256 := by
    rw [walshSum_eq_sum]
    have hterm : ∀ x : BitString 8,
        (if sboxCoord S j x ^^ ((0 : BitString 8) ⬝ᵥ x) then (-1 : ℤ) else 1) =
          if ((BitString.equivFin 8).symm (algorithm01Byte xa B)) j then (-1 : ℤ) else 1 := by
      intro x
      rw [hconst x, zero_dotProduct, Bool.zero_eq_false, Bool.xor_false]
    simp_rw [hterm, sum_const, card_univ, BitString.card, nsmul_eq_mul]
    cases ((BitString.equivFin 8).symm (algorithm01Byte xa B)) j <;> decide
  have hmax : maxWalshAbs (sboxCoord S j) = 256 := by
    apply le_antisymm
    · simpa using maxWalshAbs_le_two_pow (sboxCoord S j)
    · rw [← hw0]
      exact natAbs_walshSum_le_maxWalshAbs (sboxCoord S j) 0
  rw [coordNonlinearity_eq, boolNonlinearity_eq_sub, hmax]
  decide

/-- Every SAC entry of literal Algorithm 01 is `0` (complete absence of avalanche effect). -/
theorem algorithm01_sacEntry_zero (xa B : ℝ) (i j : Fin 8) :
    sacEntry (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)) i j = 0 := by
  rw [sacEntry_eq_sacCount_div, sacCount_eq]
  have hempty : (univ.filter fun x : BitString 8 ↦
      sboxCoord (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)) j
        (Function.update x i (!x i)) ≠
        sboxCoord (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)) j x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    simp [sboxCoord_apply, sboxOfFin_apply, algorithm01Output_apply]
  rw [hempty, card_empty, Nat.cast_zero, zero_div]

/-- Literal Algorithm 01 has maximal differential uniformity `256` (`DAP = 1`). -/
theorem algorithm01_differentialUniformity_eq_256 (xa B : ℝ) :
    differentialUniformity (by decide : 1 ≤ 8)
      (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B)) = 256 := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro dx _ dy
    rw [ddtEntry_eq]
    simpa [BitString.card] using Finset.card_filter_le (univ : Finset (BitString 8))
      fun x ↦ sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B) x +
        sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B) (x + dx) = dy
  · have hdx : (Pi.single (0 : Fin 8) true : BitString 8) ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp at h0
    have h256 : ddtEntry (sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B))
        (Pi.single 0 true) 0 = 256 := by
      rw [ddtEntry_eq]
      have hall : (univ.filter fun x : BitString 8 ↦
          sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B) x +
            sboxOfFin (m := 8) (n := 8) (algorithm01Output xa B) (x + Pi.single 0 true) = 0) =
          univ := by
        ext x
        simp [sboxOfFin_apply, algorithm01Output_apply, BitString.add_self]
      rw [hall, card_univ, BitString.card]
      rfl
    rw [← h256]
    exact ddtEntry_le_differentialUniformity (by decide) _ hdx 0

end Papers.arxiv_2311_16107
