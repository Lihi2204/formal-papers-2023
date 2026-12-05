module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Defs

/-!
# Witness Formula Discrepancies in `arXiv:2305.16210`

Formal verification of the four minor sign/factor discrepancies in the explicit non-emptiness and
sharpness witness formulas of `2022-RadiusEstimates-Meghna.tex`,
paired with the corresponding corrected witnesses (`Complex.mccartyExtremal` in `Defs.lean` and
`k1SharpRight` / `k2SharpRight` in `Theorem1.lean` / `Theorem2Sharpness.lean`).

## Main declarations

- `Papers.arxiv_2305_16210.paperWitnessK1`,
  `Papers.arxiv_2305_16210.taylorCoeffZero_paperWitnessK1_two`,
  `Papers.arxiv_2305_16210.not_inClassK1_paperWitnessK1_one`: `\label{function-k3}` (`L132`)
  has `a₂ = 2 * I * b` instead of `2 * b`.
- `Papers.arxiv_2305_16210.paperWitnessK2`,
  `Papers.arxiv_2305_16210.taylorCoeffZero_paperWitnessK2_two`,
  `Papers.arxiv_2305_16210.not_inClassK2_paperWitnessK2_neg_one`: `\label{f1}` (`L154`) has
  `f₂ = 4 * I * b` instead of `4 * b`.
- `Papers.arxiv_2305_16210.paperWitnessK1L`,
  `Papers.arxiv_2305_16210.deriv_paperWitnessK1L_zero`,
  `Papers.arxiv_2305_16210.not_isNormalizedAnalytic_paperWitnessK1L`: `\label{K3-SL-sharp}`
  (`L382`) has `f'(0) = -1 ≠ 1`.
- `Papers.arxiv_2305_16210.paperWitnessK2L`,
  `Papers.arxiv_2305_16210.taylorCoeffZero_paperWitnessK2L_two`,
  `Papers.arxiv_2305_16210.not_inClassK2_paperWitnessK2L_neg_one`: `\label{K1-SL-sharp}`
  (`L709`) has `f₂ = -4 * b` instead of `4 * b`.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- `\label{function-k3}` (`L132`), `\label{f1}` (`L154`), `\label{K3-SL-sharp}` (`L382`), and
  `\label{K1-SL-sharp}` (`L709`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

private lemma hasDerivAt_mul_id_of_continuousAt {Q : ℂ → ℂ} (hQ : ContinuousAt Q 0) :
    HasDerivAt (fun z : ℂ ↦ z * Q z) (Q 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : slope (fun z : ℂ ↦ z * Q z) 0 =ᶠ[𝓝[≠] (0 : ℂ)] Q := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [slope_def_field, sub_zero, zero_mul]
    exact mul_div_cancel_left₀ (Q z) (Set.mem_compl_singleton_iff.mp hz)
  exact (hQ.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

private lemma taylorCoeffZero_id_mul_div_two {num den num' den' : ℂ → ℂ}
    (hnum : ∀ z, HasDerivAt num (num' z) z) (hden : ∀ z, HasDerivAt den (den' z) z)
    (hnum'_cont : ContinuousAt num' 0) (hden'_cont : ContinuousAt den' 0)
    (hden0 : den 0 ≠ 0) :
    taylorCoeffZero (fun z ↦ z * num z / den z) 2 =
      (num' 0 * den 0 - num 0 * den' 0) / den 0 ^ 2 := by
  have hden_cont : ContinuousAt den 0 := (hden 0).continuousAt
  have hnum_cont : ContinuousAt num 0 := (hnum 0).continuousAt
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), den z ≠ 0 := hden_cont.eventually_ne hden0
  let Q : ℂ → ℂ := fun z ↦ (num' z * den z - num z * den' z) / den z ^ 2
  have hQ_cont : ContinuousAt Q 0 :=
    ((hnum'_cont.mul hden_cont).sub (hnum_cont.mul hden'_cont)).div (hden_cont.pow 2)
      (pow_ne_zero 2 hden0)
  have hderiv_ev :
      deriv (fun w ↦ w * num w / den w) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ num w / den w + w * Q w := by
    filter_upwards [hne] with z hz
    have hq : HasDerivAt (fun w ↦ w * num w / den w)
        (((1 * num z + z * num' z) * den z - z * num z * den' z) / den z ^ 2) z :=
      ((hasDerivAt_id' z).fun_mul (hnum z)).fun_div (hden z) hz
    rw [hq.deriv]
    dsimp only [Q]
    field_simp [hz]
    ring
  have h0_sum :
      HasDerivAt (fun w ↦ num w / den w + w * Q w) (2 * Q 0) 0 := by
    have h1 : HasDerivAt (fun w ↦ num w / den w) (Q 0) 0 := (hnum 0).fun_div (hden 0) hden0
    have h2 : HasDerivAt (fun w ↦ w * Q w) (Q 0) 0 := hasDerivAt_mul_id_of_continuousAt hQ_cont
    simpa [two_mul] using h1.fun_add h2
  have h2_eq : iteratedDeriv 2 (fun z ↦ z * num z / den z) 0 = 2 * Q 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, h0_sum.deriv]
  rw [taylorCoeffZero_def, h2_eq]
  norm_num [Nat.factorial]
  dsimp only [Q]

/-- The printed non-emptiness witness (`\label{function-k3}`, `L132`) for `InClassK1 b`:
`f_b(z) = z (1 + z^2) / ((1 - z^2)(1 - 2 b i z - z^2))`. -/
noncomputable def paperWitnessK1 (b z : ℂ) : ℂ :=
  z * (1 + z ^ 2) / ((1 - z ^ 2) * (1 - 2 * b * I * z - z ^ 2))

@[simp, grind =]
theorem paperWitnessK1_apply (b z : ℂ) :
    paperWitnessK1 b z = z * (1 + z ^ 2) / ((1 - z ^ 2) * (1 - 2 * b * I * z - z ^ 2)) := by
  rw [paperWitnessK1]

/-- Equation `\label{function-k3}` (`L132`) has second Taylor coefficient `2 * I * b`, not
`2 * b`. -/
theorem taylorCoeffZero_paperWitnessK1_two (b : ℂ) :
    taylorCoeffZero (paperWitnessK1 b) 2 = 2 * I * b := by
  let num : ℂ → ℂ := fun z ↦ 1 + z ^ 2
  let den : ℂ → ℂ := fun z ↦ (1 - z ^ 2) * (1 - 2 * b * I * z - z ^ 2)
  let num' : ℂ → ℂ := fun z ↦ 2 * z
  let den' : ℂ → ℂ := fun z ↦
    -(2 * z) * (1 - 2 * b * I * z - z ^ 2) + (1 - z ^ 2) * (-(2 * b * I) - 2 * z)
  have hnum : ∀ z, HasDerivAt num (num' z) z := fun z ↦ by
    simpa [num, num'] using (hasDerivAt_pow 2 z).const_add 1
  have hden : ∀ z, HasDerivAt den (den' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub 1
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - 2 * b * I * w - w ^ 2) (-(2 * b * I) - 2 * z) z := by
      simpa [mul_one] using
        (((hasDerivAt_id' z).const_mul (2 * b * I)).const_sub 1).fun_sub (hasDerivAt_pow 2 z)
    exact h1.fun_mul h2
  have h := taylorCoeffZero_id_mul_div_two hnum hden (by fun_prop) (by fun_prop)
    (by simp [den])
  rw [show paperWitnessK1 b = fun z ↦ z * num z / den z from funext fun z ↦ by
    simp only [paperWitnessK1_apply, num, den]]
  rw [h]
  simp [num, den, num', den']
  ring

/-- Because its second Taylor coefficient is `2 * I ≠ 2`, `paperWitnessK1 1 ∉ InClassK1 1`. -/
theorem not_inClassK1_paperWitnessK1_one : ¬ InClassK1 1 (paperWitnessK1 1) := by
  intro hf
  have h1 := hf.taylorCoeffZero_two
  have h2 := taylorCoeffZero_paperWitnessK1_two 1
  rw [h1] at h2
  have him := congrArg im h2
  norm_num at him

/-- The printed non-emptiness witness (`\label{f1}`, `L154`) for `InClassK2 b c`:
`f_{b,c}(z) = z (1 + z^2)^2 / ((1 - z^2)(1 - 2 c i z - z^2)(1 - (4b - 2c) i z - z^2))`. -/
noncomputable def paperWitnessK2 (b c z : ℂ) : ℂ :=
  z * (1 + z ^ 2) ^ 2 /
    ((1 - z ^ 2) * (1 - 2 * c * I * z - z ^ 2) * (1 - (4 * b - 2 * c) * I * z - z ^ 2))

@[simp, grind =]
theorem paperWitnessK2_apply (b c z : ℂ) :
    paperWitnessK2 b c z = z * (1 + z ^ 2) ^ 2 /
      ((1 - z ^ 2) * (1 - 2 * c * I * z - z ^ 2) * (1 - (4 * b - 2 * c) * I * z - z ^ 2)) := by
  rw [paperWitnessK2]

/-- Equation `\label{f1}` (`L154`) has second Taylor coefficient `4 * I * b`, not `4 * b`. -/
theorem taylorCoeffZero_paperWitnessK2_two (b c : ℂ) :
    taylorCoeffZero (paperWitnessK2 b c) 2 = 4 * I * b := by
  let num : ℂ → ℂ := fun z ↦ (1 + z ^ 2) ^ 2
  let a1 : ℂ → ℂ := fun z ↦ 1 - z ^ 2
  let a2 : ℂ → ℂ := fun z ↦ 1 - 2 * c * I * z - z ^ 2
  let a3 : ℂ → ℂ := fun z ↦ 1 - (4 * b - 2 * c) * I * z - z ^ 2
  let den : ℂ → ℂ := fun z ↦ a1 z * a2 z * a3 z
  let num' : ℂ → ℂ := fun z ↦ 2 * (1 + z ^ 2) * (2 * z)
  let a1' : ℂ → ℂ := fun z ↦ -(2 * z)
  let a2' : ℂ → ℂ := fun z ↦ -(2 * c * I) - 2 * z
  let a3' : ℂ → ℂ := fun z ↦ -((4 * b - 2 * c) * I) - 2 * z
  let den' : ℂ → ℂ := fun z ↦
    (a1' z * a2 z + a1 z * a2' z) * a3 z + a1 z * a2 z * a3' z
  have hnum : ∀ z, HasDerivAt num (num' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add 1
    simpa [num, num'] using (h1.fun_pow 2)
  have hden : ∀ z, HasDerivAt den (den' z) z := fun z ↦ by
    have h1 : HasDerivAt a1 (a1' z) z := by simpa [a1, a1'] using (hasDerivAt_pow 2 z).const_sub 1
    have h2 : HasDerivAt a2 (a2' z) z := by
      simpa [a2, a2', mul_one] using
        (((hasDerivAt_id' z).const_mul (2 * c * I)).const_sub 1).fun_sub (hasDerivAt_pow 2 z)
    have h3 : HasDerivAt a3 (a3' z) z := by
      simpa [a3, a3', mul_one] using
        (((hasDerivAt_id' z).const_mul ((4 * b - 2 * c) * I)).const_sub 1).fun_sub
          (hasDerivAt_pow 2 z)
    exact (h1.fun_mul h2).fun_mul h3
  have h := taylorCoeffZero_id_mul_div_two hnum hden (by fun_prop) (by fun_prop)
    (by simp [den, a1, a2, a3])
  rw [show paperWitnessK2 b c = fun z ↦ z * num z / den z from funext fun z ↦ by
    simp only [paperWitnessK2_apply, num, den, a1, a2, a3]]
  rw [h]
  simp [num, den, num', den', a1, a2, a3, a1', a2', a3']
  ring

/-- Because its second Taylor coefficient is `-4 * I ≠ -4`,
`paperWitnessK2 (-1) (-1) ∉ InClassK2 (-1) (-1)`. -/
theorem not_inClassK2_paperWitnessK2_neg_one :
    ¬ InClassK2 (-1) (-1) (paperWitnessK2 (-1) (-1)) := by
  intro hf
  have h1 := hf.taylorCoeffZero_two
  have h2 := taylorCoeffZero_paperWitnessK2_two (-1) (-1)
  rw [h1] at h2
  have him := congrArg im h2
  norm_num at him

/-- The printed right-boundary witness (`\label{K3-SL-sharp}`, `L382`) for Theorem 1:
`-z * (1 - 2 * b * z + z^2) / (-1 + z^2)^2`. -/
noncomputable def paperWitnessK1L (b z : ℂ) : ℂ :=
  -z * (1 - 2 * b * z + z ^ 2) / (-1 + z ^ 2) ^ 2

@[simp, grind =]
theorem paperWitnessK1L_apply (b z : ℂ) :
    paperWitnessK1L b z = -z * (1 - 2 * b * z + z ^ 2) / (-1 + z ^ 2) ^ 2 := by
  rw [paperWitnessK1L]

/-- Equation `\label{K3-SL-sharp}` (`L382`) has derivative `-1` at `0`, failing normalization. -/
theorem deriv_paperWitnessK1L_zero (b : ℂ) : deriv (paperWitnessK1L b) 0 = -1 := by
  have hnum : HasDerivAt (fun z : ℂ ↦ -z * (1 - 2 * b * z + z ^ 2)) (-1) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -z) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).neg
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 - 2 * b * z + z ^ 2) (-(2 * b)) 0 := by
      simpa using
        ((((hasDerivAt_id' (0 : ℂ)).const_mul (2 * b)).const_sub 1).fun_add
          (hasDerivAt_pow 2 0))
    simpa using h1.fun_mul h2
  have hden : HasDerivAt (fun z : ℂ ↦ (-1 + z ^ 2) ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -1 + z ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_add (-1)
    simpa using h1.fun_pow 2
  have heq : paperWitnessK1L b = fun z ↦ -z * (1 - 2 * b * z + z ^ 2) / (-1 + z ^ 2) ^ 2 :=
    funext (paperWitnessK1L_apply b)
  rw [heq]
  rw [(hnum.fun_div hden (by norm_num)).deriv]
  norm_num

/-- Because `deriv (paperWitnessK1L b) 0 = -1 ≠ 1`, `paperWitnessK1L b` is not normalized
analytic and hence not in `InClassK1 b`. -/
theorem not_isNormalizedAnalytic_paperWitnessK1L (b : ℂ) :
    ¬ IsNormalizedAnalytic (paperWitnessK1L b) := fun h ↦ by
  have hd := h.deriv_zero
  rw [deriv_paperWitnessK1L_zero] at hd
  norm_num at hd

/-- The printed right-boundary witness (`\label{K1-SL-sharp}`, `L709`) for Theorem 2:
`z (1 - 2 c z + z^2)(1 - (4b - 2c) z + z^2) / (1 - z^2)^3`. -/
noncomputable def paperWitnessK2L (b c z : ℂ) : ℂ :=
  z * (1 - 2 * c * z + z ^ 2) * (1 - (4 * b - 2 * c) * z + z ^ 2) / (1 - z ^ 2) ^ 3

@[simp, grind =]
theorem paperWitnessK2L_apply (b c z : ℂ) :
    paperWitnessK2L b c z =
      z * (1 - 2 * c * z + z ^ 2) * (1 - (4 * b - 2 * c) * z + z ^ 2) / (1 - z ^ 2) ^ 3 := by
  rw [paperWitnessK2L]

/-- Equation `\label{K1-SL-sharp}` (`L709`) has second Taylor coefficient `-4 * b`, not `4 * b`. -/
theorem taylorCoeffZero_paperWitnessK2L_two (b c : ℂ) :
    taylorCoeffZero (paperWitnessK2L b c) 2 = -4 * b := by
  let p1 : ℂ → ℂ := fun z ↦ 1 - 2 * c * z + z ^ 2
  let p2 : ℂ → ℂ := fun z ↦ 1 - (4 * b - 2 * c) * z + z ^ 2
  let num : ℂ → ℂ := fun z ↦ p1 z * p2 z
  let den : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ 3
  let p1' : ℂ → ℂ := fun z ↦ -(2 * c) + 2 * z
  let p2' : ℂ → ℂ := fun z ↦ -(4 * b - 2 * c) + 2 * z
  let num' : ℂ → ℂ := fun z ↦ p1' z * p2 z + p1 z * p2' z
  let den' : ℂ → ℂ := fun z ↦ 3 * (1 - z ^ 2) ^ 2 * -(2 * z)
  have hnum : ∀ z, HasDerivAt num (num' z) z := fun z ↦ by
    have h1 : HasDerivAt p1 (p1' z) z := by
      simpa [p1, p1', mul_one] using
        (((hasDerivAt_id' z).const_mul (2 * c)).const_sub 1).fun_add (hasDerivAt_pow 2 z)
    have h2 : HasDerivAt p2 (p2' z) z := by
      simpa [p2, p2', mul_one] using
        (((hasDerivAt_id' z).const_mul (4 * b - 2 * c)).const_sub 1).fun_add (hasDerivAt_pow 2 z)
    exact h1.fun_mul h2
  have hden : ∀ z, HasDerivAt den (den' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub 1
    simpa [den, den'] using (h1.fun_pow 3)
  have h := taylorCoeffZero_id_mul_div_two hnum hden (by fun_prop) (by fun_prop)
    (by simp [den])
  rw [show paperWitnessK2L b c = fun z ↦ z * num z / den z from funext fun z ↦ by
    simp only [paperWitnessK2L_apply, num, den, p1, p2]; ring]
  rw [h]
  simp [num, den, num', den', p1, p2, p1', p2']
  ring

/-- Because its second Taylor coefficient is `4 ≠ -4`,
`paperWitnessK2L (-1) (-1) ∉ InClassK2 (-1) (-1)`. -/
theorem not_inClassK2_paperWitnessK2L_neg_one :
    ¬ InClassK2 (-1) (-1) (paperWitnessK2L (-1) (-1)) := by
  intro hf
  have h1 := hf.taylorCoeffZero_two
  have h2 := taylorCoeffZero_paperWitnessK2L_two (-1) (-1)
  rw [h1] at h2
  have hre := congrArg re h2
  norm_num at hre

end Papers.arxiv_2305_16210
