module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09926.FluxAsymptotics
public import Papers.arxiv_2309_09926.SmoothnessWeights

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Numerical Flux Truncation Expansions and Smoothness Indicator Bounds

Local conservative derivative bridge, Taylor expansions of `secondCentralDiff`, seventh- and
fifth-order truncation expansions for `gHat7` and `gHat5` on `tripleAvg Δx h` and direct physical
fluxes, and the unconditional $\mathcal{O}(\Delta x^5)$ smoothness indicator bound on
`tripleAvg Δx h` (`arXiv:2309.09926`, verified under standard Lean axioms).

## Main declarations

- Local bridge & central differences:
  `eventually_iteratedDeriv_three_tripleAvg_eq_secondCentralDiff`,
  `secondCentralDiff_shift_isBigO_sq`, `secondCentralDiff_half_taylor8`,
  `secondCentralDiff_neg_half_taylor8`.
- `tripleAvg` expansions: `gHat7_tripleAvg_taylor8`, `gHat7_tripleAvg_err_plus`,
  `gHat7_tripleAvg_err_minus`, `gHat7_diff_div_cubed_isBigO`, `gHat5_tripleAvg_err_plus`,
  `gHat5_tripleAvg_err_minus`, `gHat5_diff_div_cubed_isBigO`, `gHat5_tripleAvg_diff_err_taylor7`.
- Direct flux & smoothness bounds: `gHat7_direct_diff_div_cubed_isBigO`,
  `gHat5_direct_err_plus`, `gHat5_direct_err_minus`,
  `zetaIndicator_tripleAvg_shift_isBigO_pow_five`.

## Source correspondence

`Dispersive_LR.tex` (Section 2, lines 315–469; Section 3, lines
544–601): `\label{eqn:15}`–`\label{eqn:(19)}`, and substencil convergence.
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Set
open scoped Asymptotics Topology

/-! ### 1. Local Conservative Derivative Bridge and `secondCentralDiff` Taylor Expansions -/

section CentralDiffBridge

private lemma tripleAvg_congr_Icc (Δx : ℝ) {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h : ∀ t ∈ Icc (x - 3 / 2 * |Δx|) (x + 3 / 2 * |Δx|), f₁ t = f₂ t) :
    tripleAvg Δx f₁ x = tripleAvg Δx f₂ x := by
  have hmem : ∀ a c : ℝ, c ∈ Set.uIcc (a - Δx / 2) (a + Δx / 2) → |c - a| ≤ |Δx| / 2 :=
    fun a c hc ↦ by
      rw [Set.mem_uIcc] at hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;>
        · rw [abs_le]; constructor <;> linarith [le_abs_self Δx, neg_abs_le Δx]
  rw [tripleAvg_def, tripleAvg_def]; dsimp only; congr 1
  refine intervalIntegral.integral_congr fun η hη ↦ intervalIntegral.integral_congr fun ζ hζ ↦
    intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have htot : |θ - x| ≤ 3 / 2 * |Δx| := by
    linarith [abs_sub_le θ η x, abs_sub_le θ ζ η, hmem x η hη, hmem η ζ hζ, hmem ζ θ hθ]
  rw [abs_le] at htot; exact h θ ⟨by linarith [htot.1], by linarith [htot.2]⟩

/-- Local conservative third-derivative bridge: if `h` is continuous on `Set.Ioo α β` around `x₀`,
then `iteratedDeriv 3 (tripleAvg Δx h) x₀` equals the conservative `secondCentralDiff` divided
difference for all sufficiently small nonzero steps `Δx`. -/
theorem eventually_iteratedDeriv_three_tripleAvg_eq_secondCentralDiff
    {α β x₀ : ℝ} {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContinuousOn h (Set.Ioo α β)) :
    ∀ᶠ Δx in 𝓝[≠] 0, iteratedDeriv 3 (tripleAvg Δx h) x₀ =
      (secondCentralDiff Δx h (x₀ + Δx / 2) - secondCentralDiff Δx h (x₀ - Δx / 2)) / Δx ^ 3 := by
  let r : ℝ := min (x₀ - α) (β - x₀) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
  have hr1 : r ≤ (x₀ - α) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hr2 : r ≤ (β - x₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hsub : Icc (x₀ - r) (x₀ + r) ⊆ Ioo α β := fun _ ht ↦
    ⟨by linarith [ht.1, hx₀.1], by linarith [ht.2, hx₀.2]⟩
  let clamp : ℝ → ℝ := fun t ↦ max (x₀ - r) (min (x₀ + r) t)
  have hclamp : ∀ t ∈ Icc (x₀ - r) (x₀ + r), clamp t = t := fun _ ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let hExt : ℝ → ℝ := fun t ↦ h (clamp t)
  have hhExt : Continuous hExt :=
    (hh.mono hsub).comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hr three_pos))] with Δx hne hball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
  have hcongr : tripleAvg Δx h =ᶠ[𝓝 x₀] tripleAvg Δx hExt :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : x₀ - r / 2 < x₀)
      (by linarith : x₀ < x₀ + r / 2)) fun _ hy ↦ tripleAvg_congr_Icc Δx fun t ht ↦
        (congrArg h (hclamp t ⟨by linarith [hy.1, ht.1, hball],
          by linarith [hy.2, ht.2, hball]⟩)).symm
  have h_eq : ∀ c : ℝ, |c| ≤ 3 / 2 → hExt (x₀ + c * Δx) = h (x₀ + c * Δx) := fun c hc ↦ by
    have hz := abs_le.mp ((abs_mul c Δx).trans_le (mul_le_mul_of_nonneg_right hc (abs_nonneg Δx)))
    exact congrArg h (hclamp _ ⟨by linarith [hz.1, hball], by linarith [hz.2, hball]⟩)
  rw [(hcongr.iteratedDeriv_eq 3).trans
    (iteratedDeriv_three_tripleAvg_eq_secondCentralDiff hhExt hne x₀)]
  congr 1; simp only [secondCentralDiff_apply]
  rw [show x₀ + Δx / 2 + Δx = x₀ + (3 / 2) * Δx by ring,
    show x₀ + Δx / 2 - Δx = x₀ + (-(1 / 2)) * Δx by ring,
    show x₀ - Δx / 2 + Δx = x₀ + (1 / 2) * Δx by ring,
    show x₀ - Δx / 2 - Δx = x₀ + (-(3 / 2)) * Δx by ring,
    show x₀ + Δx / 2 = x₀ + (1 / 2) * Δx by ring, show x₀ - Δx / 2 = x₀ + (-(1 / 2)) * Δx by ring,
    h_eq (3 / 2) (by norm_num), h_eq (1 / 2) (by norm_num),
    h_eq (-(1 / 2)) (by norm_num), h_eq (-(3 / 2)) (by norm_num)]

/-- Second-order bound `secondCentralDiff Δx h (x₀ + c * Δx) = O(Δx^2)` for `C^2` functions. -/
theorem secondCentralDiff_shift_isBigO_sq {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 2 h (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ secondCentralDiff Δx h (x₀ + c * Δx)) =O[𝓝 0] fun Δx ↦ Δx ^ 2 := by
  refine (linearComb_taylor_isBigO ![c + 1, c, c - 1] ![1, -2, 1] hx₀ hh).congr_left fun Δx ↦ ?_
  simp only [Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    secondCentralDiff_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show x₀ + c * Δx + Δx = x₀ + (c + 1) * Δx by ring,
    show x₀ + c * Δx - Δx = x₀ + (c - 1) * Δx by ring]; norm_num [Nat.factorial]; ring

private noncomputable def scdHalfCoeff (s : ℝ) : ℕ → ℝ
  | 2 => 1 | 3 => s / 2 | 4 => 5 / 24 | 5 => s / 16 | 6 => 91 / 5760 | 7 => s * 13 / 3840
  | _ => 0
private lemma secondCentralDiff_pm_half_taylor {s : ℝ} (hs : s = 1 ∨ s = -1) (N : ℕ) (hN : N ≤ 8)
    {α β x₀ : ℝ} {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ N h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ secondCentralDiff Δx h (x₀ + s * (Δx / 2)) -
      ∑ k ∈ Finset.range N, (scdHalfCoeff s k * iteratedDeriv k h x₀) * Δx ^ k) =O[𝓝 0]
      fun Δx ↦ Δx ^ N := by
  have hm : ∀ k < N, (k.factorial : ℝ)⁻¹ *
      ∑ j : Fin 3, ![1, -2, 1] j * ![s / 2 + 1, s / 2, s / 2 - 1] j ^ k = scdHalfCoeff s k := by
    intro k hk; have hk8 : k < 8 := lt_of_lt_of_le hk hN; rw [Fin.sum_univ_three]
    rcases hs with rfl | rfl <;> interval_cases k <;> norm_num [scdHalfCoeff, Nat.factorial]
  refine (linearComb_taylor_coeffs_isBigO ![s / 2 + 1, s / 2, s / 2 - 1] ![1, -2, 1] hx₀ hh
    (scdHalfCoeff s) hm).congr_left fun Δx ↦ ?_
  simp only [Fin.sum_univ_three, secondCentralDiff_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [show x₀ + s * (Δx / 2) + Δx = x₀ + (s / 2 + 1) * Δx by ring,
    show x₀ + s * (Δx / 2) - Δx = x₀ + (s / 2 - 1) * Δx by ring,
    show x₀ + s * (Δx / 2) = x₀ + (s / 2) * Δx by ring]; ring

/-- Eighth-order Taylor expansion of `secondCentralDiff Δx h (x₀ + Δx / 2)` for `C^8` functions. -/
theorem secondCentralDiff_half_taylor8 {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ secondCentralDiff Δx h (x₀ + Δx / 2) -
      (iteratedDeriv 2 h x₀ * Δx ^ 2 + (1 / 2 : ℝ) * iteratedDeriv 3 h x₀ * Δx ^ 3 +
        (5 / 24 : ℝ) * iteratedDeriv 4 h x₀ * Δx ^ 4 +
        (1 / 16 : ℝ) * iteratedDeriv 5 h x₀ * Δx ^ 5 +
        (91 / 5760 : ℝ) * iteratedDeriv 6 h x₀ * Δx ^ 6 +
        (13 / 3840 : ℝ) * iteratedDeriv 7 h x₀ * Δx ^ 7)) =O[𝓝 0] fun Δx ↦ Δx ^ 8 :=
  (secondCentralDiff_pm_half_taylor (.inl rfl) 8 le_rfl hx₀ hh).congr_left fun _ ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, scdHalfCoeff, one_mul]; ring

/-- Eighth-order Taylor expansion of `secondCentralDiff Δx h (x₀ - Δx / 2)` for `C^8` functions. -/
theorem secondCentralDiff_neg_half_taylor8 {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ secondCentralDiff Δx h (x₀ - Δx / 2) -
      (iteratedDeriv 2 h x₀ * Δx ^ 2 - (1 / 2 : ℝ) * iteratedDeriv 3 h x₀ * Δx ^ 3 +
        (5 / 24 : ℝ) * iteratedDeriv 4 h x₀ * Δx ^ 4 -
        (1 / 16 : ℝ) * iteratedDeriv 5 h x₀ * Δx ^ 5 +
        (91 / 5760 : ℝ) * iteratedDeriv 6 h x₀ * Δx ^ 6 -
        (13 / 3840 : ℝ) * iteratedDeriv 7 h x₀ * Δx ^ 7)) =O[𝓝 0] fun Δx ↦ Δx ^ 8 :=
  (secondCentralDiff_pm_half_taylor (.inr rfl) 8 le_rfl hx₀ hh).congr_left fun Δx ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, scdHalfCoeff]
    rw [show x₀ + -1 * (Δx / 2) = x₀ - Δx / 2 by ring]; ring

end CentralDiffBridge

/-! ### 2. Generic Product-Sum and Polynomial Moment Reductions -/

section GenericAsymptotics

private lemma isBigO_const_mul_pow_ge {k K : ℕ} (hk : K ≤ k) (c : ℝ) :
    (fun Δx : ℝ ↦ c * Δx ^ k) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ K :=
  ((isBigO_pow_le_of_nhds_zero hk).mono nhdsWithin_le_nhds).const_mul_left c
private lemma isBigO_div_pow {N k m : ℕ} (hN : N = k + m) {f : ℝ → ℝ}
    (h : f =O[𝓝[≠] 0] fun Δx ↦ Δx ^ N) :
    (fun Δx ↦ f Δx / Δx ^ m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ k := by
  subst hN; obtain ⟨C, hC⟩ := h.bound; refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero m hne)), mul_assoc, ← norm_mul,
    ← pow_add]; exact hΔx
private lemma isBigO_trans_sub {l : Filter ℝ} {f g h k : ℝ → ℝ}
    (h1 : (fun x ↦ f x - g x) =O[l] k) (h2 : (fun x ↦ g x - h x) =O[l] k) :
    (fun x ↦ f x - h x) =O[l] k :=
  (h1.add h2).congr_left fun x ↦ sub_add_sub_cancel (f x) (g x) (h x)
private lemma sum_mul_sub_approx_isBigO {n K Kc : ℕ} (hKle : Kc ≤ K)
    {c cApprox f : ℝ → Fin n → ℝ} (p : ℝ → Fin n → ℝ)
    (hc : ∀ j, (fun Δx ↦ c Δx j - cApprox Δx j) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ Kc)
    (hcApprox : ∀ j, Continuous fun Δx ↦ cApprox Δx j)
    (hf : ∀ j, (fun Δx ↦ f Δx j - p Δx j) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ K)
    (hp : ∀ j, (fun Δx ↦ p Δx j) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ (K - Kc)) :
    (fun Δx ↦ ∑ j : Fin n, c Δx j * f Δx j - ∑ j : Fin n, cApprox Δx j * p Δx j)
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ K := by
  refine (isBigO_fun_sum (s := Finset.univ) fun j _ ↦ ?_).congr_left fun _ ↦
    by rw [Finset.sum_sub_distrib]
  have hc1 : (fun Δx ↦ cApprox Δx j) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_const_of_tendsto (((hcApprox j).tendsto 0).mono_left nhdsWithin_le_nhds)
      one_ne_zero
  have hf_ord := (((hf j).trans ((isBigO_pow_le_of_nhds_zero (Nat.sub_le K Kc)).mono
    nhdsWithin_le_nhds)).add (hp j)).congr_left fun _ ↦ by ring
  have ht1 := ((hc j).mul hf_ord).congr_right fun Δx ↦ by rw [← pow_add, Nat.add_sub_of_le hKle]
  have ht2 := (hc1.mul (hf j)).congr_right fun _ ↦ one_mul _
  exact (ht1.add ht2).congr_left fun _ ↦ by ring
private lemma swap_sum_split_sub_isBigO {n N S : ℕ} (lam : ℝ) (c : Fin n → ℝ)
    (mom : Fin n → ℕ → ℝ) (D q : ℕ → ℝ) (hq : ∀ k < N - S, ∑ j : Fin n, c j * mom j k = q k) :
    (fun Δx : ℝ ↦ ∑ j : Fin n, (c j * lam ^ S * Δx ^ S) *
        ∑ k ∈ Finset.range N, (mom j k * D k) * Δx ^ k -
      ∑ k ∈ Finset.range (N - S), q k * lam ^ S * D k * Δx ^ (k + S)) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ N := by
  refine (isBigO_fun_sum (s := Finset.Ico (N - S) N) fun k hk ↦ isBigO_const_mul_pow_ge
    (by have := (Finset.mem_Ico.mp hk).1; omega : N ≤ k + S)
    ((∑ j : Fin n, c j * mom j k) * lam ^ S * D k)).congr_left fun Δx ↦ ?_
  rw [eq_sub_iff_add_eq, add_comm]; symm; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le N S)]
  congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
  · rw [← hq k (Finset.mem_range.mp hk)]
    simp_rw [Finset.sum_mul, pow_add]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp_rw [Finset.sum_mul, pow_add]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private noncomputable def c7Term4 : Fin 7 → ℝ :=
  ![-229 / 226800, 1493 / 75600, -587 / 15120, 65 / 9072, 11 / 378, -323 / 18900, 103 / 113400]
private lemma gHat7_approx_poly_isBigO {lam : ℝ} (hlam : lam ≠ 0) (D q0 q4 : ℕ → ℝ)
    (mom : Fin 7 → ℕ → ℝ) (f : ℝ → Fin 7 → ℝ)
    (hf : ∀ j, (fun Δx ↦ f Δx j - ∑ k ∈ Finset.range 8, (mom j k * D k) * Δx ^ k) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 8)
    (hq0 : ∀ k < 8, ∑ j : Fin 7, fluxCoeffs7Limit j * mom j k = q0 k)
    (hq4 : ∀ k < 4, ∑ j : Fin 7, c7Term4 j * mom j k = q4 k) :
    (fun Δx : ℝ ↦ (∑ j : Fin 7, fluxCoeffs7 lam Δx j * f Δx j) -
      (∑ k ∈ Finset.range 8, q0 k * D k * Δx ^ k +
        ∑ k ∈ Finset.range 4, q4 k * lam ^ 4 * D k * Δx ^ (k + 4))) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 8 := by
  refine isBigO_trans_sub (sum_mul_sub_approx_isBigO le_rfl
    (fun Δx j ↦ ∑ k ∈ Finset.range 8, (mom j k * D k) * Δx ^ k)
    (fun j ↦ fluxCoeffs7_taylor8_step hlam j)
    (fun j ↦ by fin_cases j <;> simp only [fluxCoeffs7Approx_apply] <;> fun_prop)
    hf (fun _ ↦ isBigO_fun_sum fun _ _ ↦ isBigO_const_mul_pow_ge (Nat.zero_le _) _)) ?_
  refine ((swap_sum_split_sub_isBigO (N := 8) (S := 0) lam fluxCoeffs7Limit mom D q0 hq0).add
    (swap_sum_split_sub_isBigO (N := 8) (S := 4) lam c7Term4 mom D q4 hq4)).congr_left
    fun Δx ↦ ?_
  have hc : ∀ j : Fin 7, fluxCoeffs7Approx (lam * Δx) j =
      fluxCoeffs7Limit j + c7Term4 j * lam ^ 4 * Δx ^ 4 := fun j ↦ by
    fin_cases j <;> simp [fluxCoeffs7Approx_apply, fluxCoeffs7Limit_apply, c7Term4] <;> ring
  simp_rw [hc, add_mul, Finset.sum_add_distrib]
  simp only [pow_zero, mul_one, add_zero, Nat.sub_zero]; ring
private noncomputable def c5Term2 : Fin 3 → Fin 5 → ℝ
  | 0 => ![7 / 120, -13 / 120, -1 / 40, 17 / 120, -1 / 15]
  | 1 => ![-1 / 15, 17 / 120, -1 / 40, -13 / 120, 7 / 120]
  | 2 => ![7 / 120, -13 / 120, -1 / 40, 17 / 120, -1 / 15]
private noncomputable def c5Term4 : Fin 3 → Fin 5 → ℝ
  | 0 => ![-263 / 30240, 97 / 6048, 41 / 10080, -649 / 30240, 19 / 1890]
  | 1 => ![19 / 1890, -649 / 30240, 41 / 10080, 97 / 6048, -263 / 30240]
  | 2 => ![-103 / 6048, 1241 / 30240, -211 / 10080, -397 / 30240, 19 / 1890]
private lemma gHat5_approx_poly_isBigO {N : ℕ} (hN6 : 6 ≤ N) (hN7 : N ≤ 7) (m : Fin 3) {lam : ℝ}
    (hlam : lam ≠ 0) (D q0 q2 q4 : ℕ → ℝ) (mom : Fin 5 → ℕ → ℝ) (f : ℝ → Fin 5 → ℝ)
    (hf : ∀ j, (fun Δx ↦ f Δx j - ∑ k ∈ Finset.range N, (mom j k * D k) * Δx ^ k) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ N)
    (hp0 : N = 6 ∨ ∀ j, mom j 0 = 0)
    (hq0 : ∀ k < N, ∑ j : Fin 5, fluxCoeffs5Limit m j * mom j k = q0 k)
    (hq2 : ∀ k < N - 2, ∑ j : Fin 5, c5Term2 m j * mom j k = q2 k)
    (hq4 : ∀ k < N - 4, ∑ j : Fin 5, c5Term4 m j * mom j k = q4 k) :
    (fun Δx : ℝ ↦ (∑ j : Fin 5, fluxCoeffs5 m lam Δx j * f Δx j) -
      (∑ k ∈ Finset.range N, q0 k * D k * Δx ^ k +
        ∑ k ∈ Finset.range (N - 2), q2 k * lam ^ 2 * D k * Δx ^ (k + 2) +
        ∑ k ∈ Finset.range (N - 4), q4 k * lam ^ 4 * D k * Δx ^ (k + 4))) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ N := by
  have hp : ∀ j, (fun Δx ↦ ∑ k ∈ Finset.range N, (mom j k * D k) * Δx ^ k) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ (N - 6) := fun j ↦ isBigO_fun_sum fun k _ ↦ by
    rcases hp0 with rfl | hm0; · exact isBigO_const_mul_pow_ge (Nat.zero_le k) _
    rcases eq_or_ne k 0 with rfl | hk
    · exact (Asymptotics.isBigO_zero _ _).congr_left fun _ ↦ by simp [hm0 j]
    · exact isBigO_const_mul_pow_ge (by omega : N - 6 ≤ k) _
  refine isBigO_trans_sub (sum_mul_sub_approx_isBigO (by omega : 6 ≤ N)
    (fun Δx j ↦ ∑ k ∈ Finset.range N, (mom j k * D k) * Δx ^ k)
    (fun j ↦ (fluxCoeffs5_taylor6_step m hlam j).trans
      ((isBigO_pow_le_of_nhds_zero (le_rfl : 6 ≤ 6)).mono nhdsWithin_le_nhds))
    (fun j ↦ by fin_cases m <;> fin_cases j <;> simp only [fluxCoeffs5Approx_apply] <;> fun_prop)
    hf hp) ?_
  refine (((swap_sum_split_sub_isBigO (N := N) (S := 0) lam (fluxCoeffs5Limit m) mom D q0 hq0).add
    (swap_sum_split_sub_isBigO (N := N) (S := 2) lam (c5Term2 m) mom D q2 hq2)).add
    (swap_sum_split_sub_isBigO (N := N) (S := 4) lam (c5Term4 m) mom D q4 hq4)).congr_left
    fun Δx ↦ ?_
  have hc : ∀ j : Fin 5, fluxCoeffs5Approx m (lam * Δx) j = fluxCoeffs5Limit m j +
      c5Term2 m j * lam ^ 2 * Δx ^ 2 + c5Term4 m j * lam ^ 4 * Δx ^ 4 := fun j ↦ by
    fin_cases m <;> fin_cases j <;>
      simp [fluxCoeffs5Approx_apply, fluxCoeffs5Limit_apply, c5Term2, c5Term4] <;> ring
  simp_rw [hc, add_mul, Finset.sum_add_distrib]
  simp only [pow_zero, mul_one, add_zero, Nat.sub_zero]; ring

end GenericAsymptotics

/-! ### 3. Seven-Point Smooth Truncation Expansions -/

section SevenPointTruncation

private noncomputable def q7TriplePlus : ℕ → ℝ
  | 2 => 1 | 3 => 1 / 2 | 4 => 5 / 24 | 5 => 1 / 16 | 6 => 91 / 5760 | 7 => 25 / 768 | _ => 0
private noncomputable def q7TripleMinus : ℕ → ℝ
  | 2 => 1 | 3 => -1 / 2 | 4 => 5 / 24 | 5 => -1 / 16 | 6 => 91 / 5760 | 7 => 33 / 1280 | _ => 0
private lemma fluxCoeffs7Limit_mom (off : ℝ) (hoff : off = 2 ∨ off = 3) {k : ℕ} (hk : k < 8) :
    ∑ j : Fin 7, fluxCoeffs7Limit j * tripleAvgMoment k ((j : ℝ) - off) =
      if off = 2 then q7TriplePlus k else q7TripleMinus k := by
  rw [Fin.sum_univ_seven]; rcases hoff with rfl | rfl <;> interval_cases k <;>
    norm_num [fluxCoeffs7Limit_apply, tripleAvgMoment_apply, q7TriplePlus, q7TripleMinus,
      Nat.factorial]
private lemma c7Term4_mom (off : ℝ) (hoff : off = 2 ∨ off = 3) {k : ℕ} (hk : k < 4) :
    ∑ j : Fin 7, c7Term4 j * tripleAvgMoment k ((j : ℝ) - off) =
      if k = 3 then -(7 / 240 : ℝ) else 0 := by
  rw [Fin.sum_univ_seven]; rcases hoff with rfl | rfl <;> interval_cases k <;>
    norm_num [c7Term4, tripleAvgMoment_apply, Nat.factorial]
private lemma gHat7_tripleAvg_taylor8_pm (off : ℝ) (hoff : off = 2 ∨ off = 3) {lam : ℝ}
    (hlam : lam ≠ 0) {α β x₀ : ℝ} {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat7 lam Δx (tripleAvg Δx h) (x₀ - (off - 2) * Δx) -
      (∑ k ∈ Finset.range 8, (if off = 2 then q7TriplePlus k else q7TripleMinus k) *
          iteratedDeriv k h x₀ * Δx ^ k -
        (7 / 240 : ℝ) * lam ^ 4 * iteratedDeriv 3 h x₀ * Δx ^ 7)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 := by
  refine (gHat7_approx_poly_isBigO hlam (fun k ↦ iteratedDeriv k h x₀)
    (fun k ↦ if off = 2 then q7TriplePlus k else q7TripleMinus k)
    (fun k ↦ if k = 3 then -(7 / 240 : ℝ) else 0) (fun j k ↦ tripleAvgMoment k ((j : ℝ) - off))
    (fun Δx j ↦ tripleAvg Δx h (x₀ - (off - 2) * Δx + ((j : ℝ) - 2) * Δx))
    (fun j ↦ (tripleAvg_shift_taylor_isBigO (N := 8) (by omega) hx₀ hh ((j : ℝ) - off)).congr_left
      fun Δx ↦ by rw [show x₀ + ((j : ℝ) - off) * Δx =
        x₀ - (off - 2) * Δx + ((j : ℝ) - 2) * Δx by ring])
    (fun _ hk ↦ fluxCoeffs7Limit_mom off hoff hk)
    (fun _ hk ↦ c7Term4_mom off hoff hk)).congr_left fun Δx ↦ ?_
  have h4 : ∑ k ∈ Finset.range 4,
      (if k = 3 then -(7 / 240 : ℝ) else 0) * lam ^ 4 * iteratedDeriv k h x₀ * Δx ^ (k + 4) =
      -(7 / 240 : ℝ) * lam ^ 4 * iteratedDeriv 3 h x₀ * Δx ^ 7 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num
  simp only [gHat7_apply, h4]; ring

/-- Eighth-order Taylor expansion of `gHat7 lam Δx (tripleAvg Δx h) x₀` for `C^8` functions. -/
theorem gHat7_tripleAvg_taylor8 {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat7 lam Δx (tripleAvg Δx h) x₀ -
      (iteratedDeriv 2 h x₀ * Δx ^ 2 + (1 / 2 : ℝ) * iteratedDeriv 3 h x₀ * Δx ^ 3 +
        (5 / 24 : ℝ) * iteratedDeriv 4 h x₀ * Δx ^ 4 +
        (1 / 16 : ℝ) * iteratedDeriv 5 h x₀ * Δx ^ 5 +
        (91 / 5760 : ℝ) * iteratedDeriv 6 h x₀ * Δx ^ 6 +
        (-(7 / 240 : ℝ) * lam ^ 4 * iteratedDeriv 3 h x₀ +
          (25 / 768 : ℝ) * iteratedDeriv 7 h x₀) * Δx ^ 7)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
  (gHat7_tripleAvg_taylor8_pm 2 (.inl rfl) hlam hx₀ hh).congr_left fun _ ↦ by
    simp only [sub_self, zero_mul, sub_zero, ↓reduceIte, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, q7TriplePlus]; ring

/-- Seventh-order truncation error of `gHat7` at interface `x₀ + Δx / 2` (`eqn:17`). -/
theorem gHat7_tripleAvg_err_plus {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat7 lam Δx (tripleAvg Δx h) x₀ - secondCentralDiff Δx h (x₀ + Δx / 2) -
      aCoeff7 lam h x₀ * Δx ^ 7) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
  ((gHat7_tripleAvg_taylor8 hlam hx₀ hh).sub
    ((secondCentralDiff_half_taylor8 hx₀ hh).mono nhdsWithin_le_nhds)).congr_left fun _ ↦ by
    rw [aCoeff7_apply]; ring

/-- Seventh-order truncation error of `gHat7` at interface `x₀ - Δx / 2` (`eqn:18`). -/
theorem gHat7_tripleAvg_err_minus {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat7 lam Δx (tripleAvg Δx h) (x₀ - Δx) -
      secondCentralDiff Δx h (x₀ - Δx / 2) - aCoeff7 lam h x₀ * Δx ^ 7) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 8 :=
  ((gHat7_tripleAvg_taylor8_pm 3 (.inr rfl) hlam hx₀ hh).sub
    ((secondCentralDiff_neg_half_taylor8 hx₀ hh).mono nhdsWithin_le_nhds)).congr_left fun _ ↦ by
    simp only [show (3 : ℝ) - 2 = 1 by norm_num, one_mul, show ¬((3 : ℝ) = 2) by norm_num,
      ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, q7TripleMinus,
      aCoeff7_apply]; ring

/-- Fifth-order accuracy of the conservative flux difference for `tripleAvg Δx h` (`eqn:(19)`). -/
theorem gHat7_diff_div_cubed_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 8 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (gHat7 lam Δx (tripleAvg Δx h) x₀ -
        gHat7 lam Δx (tripleAvg Δx h) (x₀ - Δx)) / Δx ^ 3 -
      iteratedDeriv 3 (tripleAvg Δx h) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  have hdiff : (fun Δx : ℝ ↦ (gHat7 lam Δx (tripleAvg Δx h) x₀ -
      gHat7 lam Δx (tripleAvg Δx h) (x₀ - Δx)) - (secondCentralDiff Δx h (x₀ + Δx / 2) -
      secondCentralDiff Δx h (x₀ - Δx / 2))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
    ((gHat7_tripleAvg_err_plus hlam hx₀ hh).sub
      (gHat7_tripleAvg_err_minus hlam hx₀ hh)).congr_left fun _ ↦ by ring
  refine (isBigO_div_pow (N := 8) (k := 5) (m := 3) rfl hdiff).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_iteratedDeriv_three_tripleAvg_eq_secondCentralDiff hx₀
    hh.continuousOn] with Δx hΔx; rw [hΔx]; ring

end SevenPointTruncation

/-! ### 4. Five-Point Substencil Smooth Truncation Expansions -/

section FivePointTruncation

private noncomputable def q5TriplePlus (m : Fin 3) : ℕ → ℝ
  | 2 => 1 | 3 => 1 / 2 | 4 => 5 / 24 | 5 => if m = 1 then -1 / 16 else 3 / 16
  | 6 => (match m with | 0 => 23 / 1152 | 1 => -121 / 1152 | 2 => 311 / 1152)
  | _ => 0
private noncomputable def q5TripleMinus (m : Fin 3) : ℕ → ℝ
  | 2 => 1 | 3 => -1 / 2 | 4 => 5 / 24 | 5 => if m = 1 then -3 / 16 else 1 / 16
  | 6 => (match m with | 0 => -121 / 1152 | 1 => 23 / 1152 | 2 => 167 / 1152)
  | _ => 0
private lemma fluxCoeffs5Limit_mom (m : Fin 3) (off : ℝ) (hoff : off = 2 ∨ off = 3) {k : ℕ}
    (hk : k < 7) :
    ∑ j : Fin 5, fluxCoeffs5Limit m j * tripleAvgMoment k ((m : ℝ) + (j : ℝ) - off) =
      if off = 2 then q5TriplePlus m k else q5TripleMinus m k := by
  rw [Fin.sum_univ_five]; rcases hoff with rfl | rfl <;> fin_cases m <;> interval_cases k <;>
    norm_num [fluxCoeffs5Limit_apply, tripleAvgMoment_apply, q5TriplePlus, q5TripleMinus,
      Nat.factorial]
private lemma c5Term2_mom (off : ℝ) (hoff : off = 2 ∨ off = 3) (m : Fin 3) {k : ℕ}
    (hk : k < 5) :
    ∑ j : Fin 5, c5Term2 m j * tripleAvgMoment k ((m : ℝ) + (j : ℝ) - off) =
      match k with
      | 3 => if m = 1 then 1 / 8 else -1 / 8
      | 4 => if off = 2 then (match m with | 0 => -1 / 240 | 1 => 29 / 240 | 2 => -61 / 240)
             else (match m with | 0 => 29 / 240 | 1 => -1 / 240 | 2 => -31 / 240)
      | _ => 0 := by
  rw [Fin.sum_univ_five]; rcases hoff with rfl | rfl <;> fin_cases m <;> interval_cases k <;>
    norm_num [c5Term2, tripleAvgMoment_apply, Nat.factorial]
private lemma c5Term4_mom (m : Fin 3) (off : ℝ) (hoff : off = 2 ∨ off = 3) {k : ℕ} (hk : k < 3) :
    ∑ j : Fin 5, c5Term4 m j * tripleAvgMoment k ((m : ℝ) + (j : ℝ) - off) = 0 := by
  rw [Fin.sum_univ_five]; rcases hoff with rfl | rfl <;> fin_cases m <;> interval_cases k <;>
    norm_num [c5Term4, tripleAvgMoment_apply, Nat.factorial]
private lemma gHat5_tripleAvg_err_pm (m : Fin 3) (off sgn : ℝ) (hoff : off = 2 ∨ off = 3)
    (hsgn : sgn = if off = 2 then 1 else -1) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 6 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat5 m lam Δx (tripleAvg Δx h) (x₀ - (off - 2) * Δx) -
      secondCentralDiff Δx h (x₀ + sgn * (Δx / 2)) - bCoeff5 m lam h x₀ * Δx ^ 5) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 6 := by
  have hO := gHat5_approx_poly_isBigO (N := 6) le_rfl (by omega) m hlam
    (fun k ↦ iteratedDeriv k h x₀) (fun k ↦ if off = 2 then q5TriplePlus m k else q5TripleMinus m k)
    (fun k ↦ if k = 3 then (if m = 1 then (1 / 8 : ℝ) else -1 / 8) else 0) (fun _ ↦ 0)
    (fun j k ↦ tripleAvgMoment k ((m : ℝ) + (j : ℝ) - off))
    (fun Δx j ↦ tripleAvg Δx h (x₀ - (off - 2) * Δx + ((m : ℝ) + (j : ℝ) - 2) * Δx))
    (fun j ↦ (tripleAvg_shift_taylor_isBigO (N := 6) (by omega) hx₀ hh
      ((m : ℝ) + (j : ℝ) - off)).congr_left fun Δx ↦ by
      rw [show x₀ + ((m : ℝ) + (j : ℝ) - off) * Δx =
        x₀ - (off - 2) * Δx + ((m : ℝ) + (j : ℝ) - 2) * Δx by ring])
    (.inl rfl) (fun _ hk ↦ fluxCoeffs5Limit_mom m off hoff (by omega))
    (fun k hk ↦ by
      rw [c5Term2_mom off hoff m (by omega)]; fin_cases m <;> interval_cases k <;> norm_num)
    (fun _ hk ↦ c5Term4_mom m off hoff (by omega))
  have hscd := secondCentralDiff_pm_half_taylor (s := sgn)
    (by rcases hoff with rfl | rfl <;> simp [hsgn]) 6 (by decide) hx₀ hh
  refine (hO.sub (hscd.mono nhdsWithin_le_nhds)).congr_left fun Δx ↦ ?_
  rw [show 6 - 2 = 4 from rfl, show 6 - 4 = 2 from rfl]
  simp only [gHat5_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bCoeff5_apply,
    scdHalfCoeff]
  rcases hoff with rfl | rfl <;> by_cases hm : m = 1 <;>
    simp only [hm, hsgn, q5TriplePlus, q5TripleMinus, ↓reduceIte] <;> norm_num <;> ring

/-- Fifth-order substencil truncation expansion of `gHat5` at `x₀ + Δx / 2` (`eqn:23`). -/
theorem gHat5_tripleAvg_err_plus (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 6 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat5 m lam Δx (tripleAvg Δx h) x₀ - secondCentralDiff Δx h (x₀ + Δx / 2) -
      bCoeff5 m lam h x₀ * Δx ^ 5) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 :=
  (gHat5_tripleAvg_err_pm m 2 1 (.inl rfl) (by norm_num) hlam hx₀ hh).congr_left fun Δx ↦ by
    rw [show x₀ - (2 - 2) * Δx = x₀ by ring, show x₀ + 1 * (Δx / 2) = x₀ + Δx / 2 by ring]

/-- Fifth-order substencil truncation expansion of `gHat5` at `x₀ - Δx / 2` (`eqn:23`). -/
theorem gHat5_tripleAvg_err_minus (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 6 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat5 m lam Δx (tripleAvg Δx h) (x₀ - Δx) -
      secondCentralDiff Δx h (x₀ - Δx / 2) - bCoeff5 m lam h x₀ * Δx ^ 5) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 6 :=
  (gHat5_tripleAvg_err_pm m 3 (-1) (.inr rfl) (by norm_num) hlam hx₀ hh).congr_left fun Δx ↦ by
    rw [show x₀ - (3 - 2) * Δx = x₀ - Δx by ring, show x₀ + -1 * (Δx / 2) = x₀ - Δx / 2 by ring]

/-- Third-order accuracy of the substencil conservative flux difference for `tripleAvg Δx h`. -/
theorem gHat5_diff_div_cubed_isBigO (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 6 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (gHat5 m lam Δx (tripleAvg Δx h) x₀ -
        gHat5 m lam Δx (tripleAvg Δx h) (x₀ - Δx)) / Δx ^ 3 -
      iteratedDeriv 3 (tripleAvg Δx h) x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := by
  have hdiff : (fun Δx : ℝ ↦ (gHat5 m lam Δx (tripleAvg Δx h) x₀ -
      gHat5 m lam Δx (tripleAvg Δx h) (x₀ - Δx)) - (secondCentralDiff Δx h (x₀ + Δx / 2) -
      secondCentralDiff Δx h (x₀ - Δx / 2))) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 :=
    ((gHat5_tripleAvg_err_plus m hlam hx₀ hh).sub
      (gHat5_tripleAvg_err_minus m hlam hx₀ hh)).congr_left fun _ ↦ by ring
  refine (isBigO_div_pow (N := 6) (k := 3) (m := 3) rfl hdiff).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_iteratedDeriv_three_tripleAvg_eq_secondCentralDiff hx₀
    hh.continuousOn] with Δx hΔx; rw [hΔx]; ring

/-- Seventh-order expansion of the substencil flux-error difference for `C^7` functions. -/
theorem gHat5_tripleAvg_diff_err_taylor7 (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 7 h (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ ((gHat5 m lam Δx (tripleAvg Δx h) x₀ -
        secondCentralDiff Δx h (x₀ + Δx / 2)) -
      (gHat5 m lam Δx (tripleAvg Δx h) (x₀ - Δx) -
        secondCentralDiff Δx h (x₀ - Δx / 2))) -
      (if m = 1 then -(1 / 8 : ℝ) else 1 / 8) *
        (iteratedDeriv 6 h x₀ - lam ^ 2 * iteratedDeriv 4 h x₀) * Δx ^ 6) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 7 := by
  let mom := fun (j : Fin 5) (k : ℕ) ↦
    tripleAvgMoment k ((m : ℝ) + (j : ℝ) - 2) - tripleAvgMoment k ((m : ℝ) + (j : ℝ) - 3)
  let q0 : ℕ → ℝ := fun k ↦ q5TriplePlus m k - q5TripleMinus m k
  let q2 : ℕ → ℝ := fun k ↦ if k = 4 then (if m = 1 then (1 / 8 : ℝ) else -1 / 8) else 0
  refine ((gHat5_approx_poly_isBigO (N := 7) (by omega) le_rfl m hlam
    (fun k ↦ iteratedDeriv k h x₀) q0 q2 (fun _ ↦ 0) mom
    (fun Δx j ↦ tripleAvg Δx h (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) -
      tripleAvg Δx h (x₀ + ((m : ℝ) + (j : ℝ) - 3) * Δx))
    (fun j ↦ ((tripleAvg_shift_taylor_isBigO (N := 7) (by omega) hx₀ hh
        ((m : ℝ) + (j : ℝ) - 2)).sub (tripleAvg_shift_taylor_isBigO (N := 7) (by omega) hx₀ hh
          ((m : ℝ) + (j : ℝ) - 3))).congr_left fun Δx ↦ by
      dsimp only [mom]; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; ring)
    (.inr fun j ↦ by simp only [mom, tripleAvgMoment_apply, Nat.factorial]; ring)
    (fun _ hk ↦ by
      simp only [mom, mul_sub, Finset.sum_sub_distrib, fluxCoeffs5Limit_mom m 2 (.inl rfl) hk,
        fluxCoeffs5Limit_mom m 3 (.inr rfl) hk, ↓reduceIte, show ¬((3 : ℝ) = 2) by norm_num]; rfl)
    (fun k hk ↦ by
      simp only [mom, mul_sub, Finset.sum_sub_distrib, c5Term2_mom 2 (.inl rfl) m hk,
        c5Term2_mom 3 (.inr rfl) m hk]
      fin_cases m <;> interval_cases k <;> norm_num [q2])
    (fun _ hk ↦ by simp only [mom, mul_sub, Finset.sum_sub_distrib,
      c5Term4_mom m 2 (.inl rfl) hk, c5Term4_mom m 3 (.inr rfl) hk, sub_self])).sub
    (((secondCentralDiff_pm_half_taylor (.inl rfl) 7 (by decide) hx₀ hh).sub
      (secondCentralDiff_pm_half_taylor (.inr rfl) 7 (by decide) hx₀ hh)).mono
      nhdsWithin_le_nhds)).congr_left fun Δx ↦ ?_
  rw [show 7 - 2 = 5 from rfl, show 7 - 4 = 3 from rfl,
    show x₀ + 1 * (Δx / 2) = x₀ + Δx / 2 by ring, show x₀ + -1 * (Δx / 2) = x₀ - Δx / 2 by ring]
  simp only [gHat5_apply, mul_sub, Finset.sum_sub_distrib,
    show ∀ j : Fin 5, x₀ + ((m : ℝ) + (j : ℝ) - 3) * Δx =
      x₀ - Δx + ((m : ℝ) + (j : ℝ) - 2) * Δx by intro; ring,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, q0, q2, scdHalfCoeff]
  fin_cases m <;> norm_num [q5TriplePlus, q5TripleMinus] <;> ring

end FivePointTruncation

/-! ### 5. Direct Physical-Flux Expansions and `tripleAvg` Smoothness Indicator Bound -/

section DirectFluxAndSmoothness

private lemma sum_mul_div_fact {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) :
    ∑ j : Fin n, a j * (b j / (k.factorial : ℝ)) =
      (k.factorial : ℝ)⁻¹ * ∑ j : Fin n, a j * b j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma fluxCoeffs7Limit_direct_diff_mom {k : ℕ} (hk : k < 8) :
    ∑ j : Fin 7, fluxCoeffs7Limit j *
      ((((j : ℝ) - 2) ^ k - ((j : ℝ) - 3) ^ k) / (k.factorial : ℝ)) =
      if k = 3 then 1 else 0 := by
  rw [sum_mul_div_fact, Fin.sum_univ_seven]
  interval_cases k <;> norm_num [fluxCoeffs7Limit_apply, Nat.factorial]
private lemma c7Term4_direct_diff_mom {k : ℕ} (hk : k < 4) :
    ∑ j : Fin 7, c7Term4 j * ((((j : ℝ) - 2) ^ k - ((j : ℝ) - 3) ^ k) / (k.factorial : ℝ)) = 0 := by
  rw [sum_mul_div_fact, Fin.sum_univ_seven]; interval_cases k <;> norm_num [c7Term4, Nat.factorial]

/-- Direct physical-flux fifth-order convergence of the 7-point difference for `g ∈ C^8`. -/
theorem gHat7_direct_diff_div_cubed_isBigO {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {g : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hg : ContDiffOn ℝ 8 g (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (gHat7 lam Δx g x₀ - gHat7 lam Δx g (x₀ - Δx)) / Δx ^ 3 -
      iteratedDeriv 3 g x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 := by
  let mom := fun (j : Fin 7) (k : ℕ) ↦ (((j : ℝ) - 2) ^ k - ((j : ℝ) - 3) ^ k) / (k.factorial : ℝ)
  have hnum : (fun Δx : ℝ ↦ (gHat7 lam Δx g x₀ - gHat7 lam Δx g (x₀ - Δx)) -
      iteratedDeriv 3 g x₀ * Δx ^ 3) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 := by
    refine (gHat7_approx_poly_isBigO hlam (fun k ↦ iteratedDeriv k g x₀)
      (fun k ↦ if k = 3 then 1 else 0) (fun _ ↦ 0) mom
      (fun Δx j ↦ g (x₀ + ((j : ℝ) - 2) * Δx) - g (x₀ + ((j : ℝ) - 3) * Δx))
      (fun j ↦ (((taylor_trunc_isBigO_of_contDiffOn_Ioo hx₀ hg ((j : ℝ) - 2)).sub
          (taylor_trunc_isBigO_of_contDiffOn_Ioo hx₀ hg ((j : ℝ) - 3))).mono
          nhdsWithin_le_nhds).congr_left fun Δx ↦ by
        dsimp only [mom]; simp_rw [mul_pow]; rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ hk ↦ fluxCoeffs7Limit_direct_diff_mom hk)
      (fun _ hk ↦ c7Term4_direct_diff_mom hk)).congr_left fun Δx ↦ ?_
    simp only [gHat7_apply, mul_sub, Finset.sum_sub_distrib,
      show ∀ j : Fin 7, x₀ + ((j : ℝ) - 3) * Δx = x₀ - Δx + ((j : ℝ) - 2) * Δx by intro; ring,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num
  refine (isBigO_div_pow (N := 8) (k := 5) (m := 3) rfl hnum).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Δx hne
  rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 3 hne)]

private noncomputable def q5Direct (sgn : ℝ) (m : Fin 3) : ℕ → ℝ
  | 2 => 1 | 3 => sgn / 2 | 4 => 1 / 12 | 5 => if m = 1 then -1 / 8 else 1 / 8 | _ => 0
private lemma fluxCoeffs5Limit_direct_mom (m : Fin 3) (off : ℝ) (hoff : off = 2 ∨ off = 3)
    {k : ℕ} (hk : k < 6) :
    ∑ j : Fin 5, fluxCoeffs5Limit m j * (((m : ℝ) + (j : ℝ) - off) ^ k / (k.factorial : ℝ)) =
      q5Direct (if off = 2 then 1 else -1) m k := by
  rw [sum_mul_div_fact, Fin.sum_univ_five]; rcases hoff with rfl | rfl <;> fin_cases m <;>
    interval_cases k <;> norm_num [fluxCoeffs5Limit_apply, q5Direct, Nat.factorial]
private lemma c5Term2_direct (m : Fin 3) (off : ℝ) (hoff : off = 2 ∨ off = 3) {k : ℕ} (hk : k < 4) :
    ∑ j : Fin 5, c5Term2 m j * (((m : ℝ) + (j : ℝ) - off) ^ k / (k.factorial : ℝ)) =
      if k = 3 then (if m = 1 then 1 / 8 else -1 / 8) else 0 := by
  rw [sum_mul_div_fact, Fin.sum_univ_five]; rcases hoff with rfl | rfl <;> fin_cases m <;>
    interval_cases k <;> norm_num [c5Term2, Nat.factorial]
private lemma c5Term4_direct (m : Fin 3) (off : ℝ) (hoff : off = 2 ∨ off = 3) {k : ℕ} (hk : k < 2) :
    ∑ j : Fin 5, c5Term4 m j * (((m : ℝ) + (j : ℝ) - off) ^ k / (k.factorial : ℝ)) = 0 := by
  rw [sum_mul_div_fact, Fin.sum_univ_five]; rcases hoff with rfl | rfl <;> fin_cases m <;>
    interval_cases k <;> norm_num [c5Term4, Nat.factorial]
private lemma gHat5_direct_err_pm (m : Fin 3) (off sgn : ℝ) (hoff : off = 2 ∨ off = 3)
    (hsgn : sgn = if off = 2 then 1 else -1) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ} {g : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hg : ContDiffOn ℝ 6 g (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat5 m lam Δx g (x₀ - (off - 2) * Δx) -
      (iteratedDeriv 2 g x₀ * Δx ^ 2 + (sgn / 2) * iteratedDeriv 3 g x₀ * Δx ^ 3 +
        (1 / 12 : ℝ) * iteratedDeriv 4 g x₀ * Δx ^ 4) -
      bCoeff5 m lam g x₀ * Δx ^ 5) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 := by
  refine (gHat5_approx_poly_isBigO (N := 6) le_rfl (by omega) m hlam
    (fun k ↦ iteratedDeriv k g x₀) (q5Direct (if off = 2 then 1 else -1) m)
    (fun k ↦ if k = 3 then (if m = 1 then 1 / 8 else -1 / 8) else 0) (fun _ ↦ 0)
    (fun j k ↦ ((m : ℝ) + (j : ℝ) - off) ^ k / (k.factorial : ℝ))
    (fun Δx j ↦ g (x₀ + ((m : ℝ) + (j : ℝ) - off) * Δx))
    (fun j ↦ ((taylor_trunc_isBigO_of_contDiffOn_Ioo hx₀ hg ((m : ℝ) + (j : ℝ) - off)).mono
        nhdsWithin_le_nhds).congr_left fun Δx ↦ by
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring)
    (.inl rfl) (fun _ hk ↦ fluxCoeffs5Limit_direct_mom m off hoff hk)
    (fun _ hk ↦ c5Term2_direct m off hoff hk) (fun _ hk ↦ c5Term4_direct m off hoff hk)).congr_left
    fun Δx ↦ ?_
  rw [show 6 - 2 = 4 from rfl, show 6 - 4 = 2 from rfl]
  simp only [gHat5_apply, show ∀ j : Fin 5, x₀ + ((m : ℝ) + (j : ℝ) - off) * Δx =
      x₀ - (off - 2) * Δx + ((m : ℝ) + (j : ℝ) - 2) * Δx by intro; ring,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bCoeff5_apply]
  rcases hoff with rfl | rfl <;> by_cases hm : m = 1 <;>
    simp only [hm, hsgn, q5Direct, ↓reduceIte] <;> norm_num <;> ring

/-- Direct physical-flux fifth-order expansion of `gHat5` at `x₀` for `g ∈ C^6`. -/
theorem gHat5_direct_err_plus (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {g : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hg : ContDiffOn ℝ 6 g (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat5 m lam Δx g x₀ -
      (iteratedDeriv 2 g x₀ * Δx ^ 2 + (1 / 2 : ℝ) * iteratedDeriv 3 g x₀ * Δx ^ 3 +
        (1 / 12 : ℝ) * iteratedDeriv 4 g x₀ * Δx ^ 4) -
      bCoeff5 m lam g x₀ * Δx ^ 5) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 :=
  (gHat5_direct_err_pm m 2 1 (.inl rfl) (by norm_num) hlam hx₀ hg).congr_left fun Δx ↦ by
    rw [show x₀ - (2 - 2) * Δx = x₀ by ring]

/-- Direct physical-flux fifth-order expansion of `gHat5` at `x₀ - Δx` for `g ∈ C^6`. -/
theorem gHat5_direct_err_minus (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) {α β x₀ : ℝ}
    {g : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hg : ContDiffOn ℝ 6 g (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ gHat5 m lam Δx g (x₀ - Δx) -
      (iteratedDeriv 2 g x₀ * Δx ^ 2 - (1 / 2 : ℝ) * iteratedDeriv 3 g x₀ * Δx ^ 3 +
        (1 / 12 : ℝ) * iteratedDeriv 4 g x₀ * Δx ^ 4) -
      bCoeff5 m lam g x₀ * Δx ^ 5) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 :=
  (gHat5_direct_err_pm m 3 (-1) (.inr rfl) (by norm_num) hlam hx₀ hg).congr_left fun Δx ↦ by
    rw [show x₀ - (3 - 2) * Δx = x₀ - Δx by ring]; ring

private lemma divDiff_tripleAvg_shift_isBigO {α β x₀ : ℝ} {h : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hh : ContDiffOn ℝ 5 h (Set.Ioo α β)) (c : ℝ) (w : Fin 5 → ℝ) (m : Fin 3)
    (q : ℕ → ℝ) (hq : ∀ k < 5, ∑ j : Fin 5, w j * tripleAvgMoment k (c + subStencilShift m j) = q k)
    (L : ℝ → ℝ) (hL : ∀ Δx, ∑ k ∈ Finset.range 5, q k * (iteratedDeriv k h x₀ * Δx ^ k) = L Δx) :
    (fun Δx : ℝ ↦ (∑ j : Fin 5, w j *
        tripleAvg Δx h (x₀ + c * Δx + subStencilShift m j * Δx)) - L Δx) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  refine (isBigO_fun_sum (s := Finset.univ) fun j _ ↦
    ((tripleAvg_shift_taylor_isBigO (N := 5) (by omega) hx₀ hh
      (c + subStencilShift m j)).const_mul_left (w j)).congr_left fun Δx ↦ by
      rw [show x₀ + (c + subStencilShift m j) * Δx =
        x₀ + c * Δx + subStencilShift m j * Δx by ring]).congr_left fun Δx ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
  rw [Finset.sum_comm, ← hL Δx]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← hq k (Finset.mem_range.mp hk), Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unconditional fifth-order smoothness indicator bound `zetaIndicator (tripleAvg Δx h) = O(Δx^5)`
around `x₀ + c * Δx` for any `h ∈ C^5(α, β)`. -/
theorem zetaIndicator_tripleAvg_shift_isBigO_pow_five {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ 5 h (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ zetaIndicator (tripleAvg Δx h) (x₀ + c * Δx) Δx) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  let L3 := fun Δx : ℝ ↦ iteratedDeriv 3 h x₀ * Δx ^ 3 + c * iteratedDeriv 4 h x₀ * Δx ^ 4
  let L4 := fun Δx : ℝ ↦ iteratedDeriv 4 h x₀ * Δx ^ 4
  have hk3 : ∀ m : Fin 3, ∀ k < 5, ∑ j : Fin 5, dmCoeffs3 m j *
      tripleAvgMoment k (c + subStencilShift m j) = if k = 3 then 1 else if k = 4 then c else 0 :=
    fun m k hk ↦ by
      rw [Fin.sum_univ_five]; fin_cases m <;> interval_cases k <;>
        · simp only [dmCoeffs3_def, subStencilShift_apply, tripleAvgMoment_apply, Nat.factorial]
          norm_num; ring
  have hk4 : ∀ m : Fin 3, ∀ k < 5, ∑ j : Fin 5, dmCoeffs4 m j *
      tripleAvgMoment k (c + subStencilShift m j) = if k = 4 then 1 else 0 := fun m k hk ↦ by
    rw [Fin.sum_univ_five]; fin_cases m <;> interval_cases k <;>
      · simp only [dmCoeffs4_eq, subStencilShift_apply, tripleAvgMoment_apply, Nat.factorial]
        norm_num; ring
  have hd3 : ∀ m : Fin 3, (fun Δx : ℝ ↦
      divDiff3 m (tripleAvg Δx h) (x₀ + c * Δx) Δx - L3 Δx) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
    fun m ↦ (divDiff_tripleAvg_shift_isBigO hx₀ hh c (dmCoeffs3 m) m _ (hk3 m) L3 fun Δx ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; dsimp [L3]; ring).congr_left fun _ ↦ by rw [divDiff3_def]
  have hd4 : ∀ m : Fin 3, (fun Δx : ℝ ↦
      divDiff4 m (tripleAvg Δx h) (x₀ + c * Δx) Δx - L4 Δx) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
    fun m ↦ (divDiff_tripleAvg_shift_isBigO hx₀ hh c (dmCoeffs4 m) m _ (hk4 m) L4 fun Δx ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num; rfl).congr_left fun _ ↦ by rw [divDiff4_def]
  have hbeta : ∀ m : Fin 3, (fun Δx : ℝ ↦
      betaIndicator m (tripleAvg Δx h) (x₀ + c * Δx) Δx - (|L3 Δx| + |L4 Δx|)) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := fun m ↦ by
    obtain ⟨C3, hC3⟩ := (hd3 m).bound; obtain ⟨C4, hC4⟩ := (hd4 m).bound
    refine Asymptotics.IsBigO.of_bound (C3 + C4) ?_
    filter_upwards [hC3, hC4] with Δx h3 h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3 h4 ⊢; rw [betaIndicator_def]
    let d3 := divDiff3 m (tripleAvg Δx h) (x₀ + c * Δx) Δx
    let d4 := divDiff4 m (tripleAvg Δx h) (x₀ + c * Δx) Δx
    have h12 := add_le_add (abs_abs_sub_abs_le d3 (L3 Δx)) (abs_abs_sub_abs_le d4 (L4 Δx))
    exact ((congrArg abs (by ring) : |(|d3| + |d4|) - (|L3 Δx| + |L4 Δx|)| =
      |(|d3| - |L3 Δx|) + (|d4| - |L4 Δx|)|).trans_le ((abs_add_le _ _).trans h12)).trans
      (by linarith)
  obtain ⟨C, hC⟩ := ((hbeta 0).sub (hbeta 2)).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with Δx hΔx
  rw [zetaIndicator_def, Real.norm_eq_abs, abs_abs]; simpa [Real.norm_eq_abs] using hΔx

end DirectFluxAndSmoothness

end Papers.arxiv_2309_09926
