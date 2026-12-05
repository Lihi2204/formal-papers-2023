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

public import Papers.arxiv_2309_09926.FluxSystems
public import Papers.arxiv_2309_09926.VandermondeDivDiff

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Flux Coefficient Asymptotics, Polynomial Limits, and Erratum 2

Asymptotic Taylor expansions of the $7 \times 7$ and $5 \times 5$ exponential flux weights,
shifted triple-sliding-average Taylor expansions, polynomial WENO-Z limits, numerical fluxes, and
Erratum 2 sign corrections (`arXiv:2309.09926`, verified under standard Lean axioms).

## Main declarations

- Carriers & triple-average Taylor: `tripleAvgMoment`, `tripleAvg_pow_div_factorial`,
  `tripleAvg_shift_taylor_isBigO`, `fluxCoeffs7Limit`, `fluxCoeffs7Approx`,
  `printedFluxCoeffs7Approx`, `fluxCoeffs5Limit`, `fluxCoeffs5Approx`, `gHat7`, `gHat5`,
  `gHat7Poly`, `gHat5Poly`, `aCoeff7`, `bCoeff5` (in `Papers.arxiv_2309_09926`).
- Asymptotics & Erratum 2: `fluxCoeffs7_taylor8`, `fluxCoeffs7_taylor8_step`,
  `fluxCoeffs7_tendsto`, `fluxCoeffs7_tendsto_step`, `gHat7_tendsto_gHat7Poly`,
  `fluxCoeffs7_erratum2`, `fluxCoeffs5_taylor6`, `fluxCoeffs5_taylor6_step`,
  `fluxCoeffs5_tendsto`, `fluxCoeffs5_tendsto_step`, `gHat5_tendsto_gHat5Poly`.

## Source correspondence & errata

`Dispersive_LR.tex`: `\label{eqn:G_half}`, `C_0..C_6` (lines
280–302), `\label{eqn:17}`–`\label{eqn:23}` (lines 337–461), and Remark 4.1 (lines 640–654).
**Erratum 2 (`lines 288–300`)**: `C_3` prints `-65/9072 * z^4` instead of `+65/9072 * z^4` and
`C_6` prints `-7/120` instead of `+7/120` (`fluxCoeffs7_erratum2`, cf. `sum_fluxCoeffs7`).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Matrix Set
open scoped Asymptotics Matrix Topology

/-! ### 1. Matrix Perturbation Bound, Uniform Taylor Remainders, and Shifted Triple Averages -/

private lemma eventually_ne_and_abs_mul_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 ∧ |c * x| ≤ ε := by
  have hc : Continuous (fun x : ℝ ↦ |c * x|) := by fun_prop
  have ht : Tendsto (fun x : ℝ ↦ |c * x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.mono fun _ h ↦ h).and (ht.eventually (Iic_mem_nhds hε))
private lemma matrix_solve_isBigO {n K : ℕ} {l : Filter ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A₀.det ≠ 0) {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b c cApprox : ℝ → Fin n → ℝ}
    (hsol : ∀ᶠ z in l, A z *ᵥ c z = b z) (hAtend : ∀ i j, Tendsto (fun z ↦ A z i j) l (𝓝 (A₀ i j)))
    (hres : ∀ i, (fun z ↦ b z i - (A z *ᵥ cApprox z) i) =O[l] fun z ↦ z ^ K) :
    ∀ j, (fun z ↦ c z j - cApprox z j) =O[l] fun z ↦ z ^ K := by
  have hinv : A₀⁻¹ * A₀ = 1 := Matrix.nonsing_inv_mul A₀ (isUnit_iff_ne_zero.mpr hdet)
  let δ := fun z j ↦ c z j - cApprox z j; let r := fun z i ↦ b z i - (A z *ᵥ cApprox z) i
  let Cinv : ℝ := ∑ j : Fin n, ∑ i : Fin n, |A₀⁻¹ j i|
  have hmv : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      ∑ j, |(M *ᵥ v) j| ≤ ∑ k, (∑ j, |M j k|) * |v k| := fun M v ↦
    (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs (fun k ↦ M j k * v k)
      Finset.univ).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans_eq
      (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)
  have hColSmall : ∀ᶠ z in l, ∀ k : Fin n, ∑ j : Fin n, |(A₀⁻¹ * (A₀ - A z)) j k| ≤ 1 / 2 := by
    refine eventually_all.mpr fun k ↦ ?_
    have ht : Tendsto (fun z ↦ ∑ j : Fin n, |(A₀⁻¹ * (A₀ - A z)) j k|) l
        (𝓝 (∑ j : Fin n, |∑ i : Fin n, A₀⁻¹ j i * (A₀ i k - A₀ i k)|)) := by
      simp_rw [Matrix.mul_apply, Matrix.sub_apply]
      exact tendsto_finsetSum Finset.univ fun j _ ↦ Tendsto.abs (tendsto_finsetSum
        Finset.univ fun i _ ↦ tendsto_const_nhds.mul (tendsto_const_nhds.sub (hAtend i k)))
    simp only [sub_self, mul_zero, Finset.sum_const_zero, abs_zero] at ht
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨Cr, hCr⟩ := (isBigO_fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hres i).abs_left).bound
  have hM : (fun z ↦ ∑ j : Fin n, |δ z j|) =O[l] fun z ↦ z ^ K := by
    refine Asymptotics.IsBigO.of_bound (2 * Cinv * max Cr 0) ?_
    filter_upwards [hsol, hColSmall, hCr] with z hAz hcol hzR
    have heq : δ z = A₀⁻¹ *ᵥ r z + (A₀⁻¹ * (A₀ - A z)) *ᵥ δ z := by
      have h1 : A₀ *ᵥ δ z = r z + (A₀ - A z) *ᵥ δ z := by
        ext i; have hAi := congrFun hAz i
        simp only [r, δ, Matrix.mulVec, dotProduct, Matrix.sub_mulVec, Pi.sub_apply,
          Pi.add_apply] at hAi ⊢; simp_rw [mul_sub, Finset.sum_sub_distrib, hAi]; ring
      simpa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_add] using
        congrArg (A₀⁻¹ *ᵥ ·) h1
    have hb1 : ∑ j, |(A₀⁻¹ *ᵥ r z) j| ≤ Cinv * ∑ i, |r z i| :=
      (hmv A₀⁻¹ (r z)).trans ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum (f := fun l ↦ |A₀⁻¹ j l|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)).trans_eq
        (Finset.mul_sum _ _ _).symm)
    have hb2 : ∑ j, |((A₀⁻¹ * (A₀ - A z)) *ᵥ δ z) j| ≤ (1 / 2) * ∑ k, |δ z k| :=
      (hmv _ (δ z)).trans ((Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hcol k) (abs_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm)
    have htri : ∑ j, |δ z j| ≤ ∑ j, |(A₀⁻¹ *ᵥ r z) j| + ∑ j, |((A₀⁻¹ * (A₀ - A z)) *ᵥ δ z) j| :=
      (Finset.sum_le_sum fun j _ ↦ by
        rw [congrFun heq j, Pi.add_apply]; exact abs_add_le _ _).trans_eq Finset.sum_add_distrib
    have hCinv0 : 0 ≤ Cinv := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hzR ⊢
    have hzR' := hzR.trans (mul_le_mul_of_nonneg_right (le_max_left Cr 0) (norm_nonneg _))
    exact (by linarith : ∑ j, |δ z j| ≤ 2 * Cinv * ∑ i, |r z i|).trans
      ((mul_le_mul_of_nonneg_left hzR' (by positivity)).trans_eq (by ring))
  intro j; obtain ⟨C, hC⟩ := hM.bound; refine Asymptotics.IsBigO.of_bound C (hC.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs] at hz ⊢; rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hz
  exact (Finset.single_le_sum (f := fun k ↦ |δ z k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans hz
private lemma local_taylor_bound_Ioo {N : ℕ} {α β x₀ : ℝ} {f : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hf : ContDiffOn ℝ N f (Set.Ioo α β)) :
    ∃ δ > (0 : ℝ), Set.Icc (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo α β ∧ ∃ C ≥ (0 : ℝ), ∀ y, |y| ≤ δ →
      |f (x₀ + y) - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀ * y ^ k| ≤
        C * |y| ^ N := by
  obtain ⟨C, hC⟩ := (taylor_trunc_isBigO_of_contDiffOn_Ioo hx₀ hf 1).bound
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.mp hC
  let δ := min (ε / 2) (min (x₀ - α) (β - x₀) / 2)
  have h1 : δ ≤ (x₀ - α) / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : δ ≤ (β - x₀) / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  refine ⟨δ, lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))),
    fun t ht ↦ ⟨by linarith [ht.1, hx₀.1], by linarith [ht.2, hx₀.2]⟩,
    max C 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hyε : dist y 0 < ε := by
    rw [dist_zero_right, Real.norm_eq_abs]; linarith [hy, (min_le_left _ _ : δ ≤ ε / 2)]
  simpa only [one_mul, Real.norm_eq_abs, abs_pow] using
    (hεC hyε).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
private lemma tripleAvg_congr_Icc (Δx : ℝ) {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h : ∀ t ∈ Set.Icc (x - 3 / 2 * |Δx|) (x + 3 / 2 * |Δx|), f₁ t = f₂ t) :
    tripleAvg Δx f₁ x = tripleAvg Δx f₂ x := by
  have hmem : ∀ a c : ℝ, c ∈ Set.uIcc (a - Δx / 2) (a + Δx / 2) → |c - a| ≤ |Δx| / 2 := by
    intro a c hc; rw [Set.mem_uIcc] at hc; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [abs_le]; constructor <;> linarith [le_abs_self Δx, neg_abs_le Δx]
  rw [tripleAvg_def, tripleAvg_def]; dsimp only; congr 1
  refine intervalIntegral.integral_congr fun η hη ↦ intervalIntegral.integral_congr fun ζ hζ ↦
    intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have htot : |θ - x| ≤ 3 / 2 * |Δx| :=
    (congrArg abs (by ring : θ - x = (θ - ζ) + (ζ - η) + (η - x))).trans_le
      (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (by linarith [hmem x η hη, hmem η ζ hζ, hmem ζ θ hθ]))
  rw [abs_le] at htot; exact h θ ⟨by linarith [htot.1], by linarith [htot.2]⟩

/-- Normalized polynomial triple-sliding-average moment. -/
noncomputable def tripleAvgMoment (k : ℕ) (s : ℝ) : ℝ :=
  ((s + 3/2) ^ (k + 3) - 3 * (s + 1/2) ^ (k + 3) +
    3 * (s - 1/2) ^ (k + 3) - (s - 3/2) ^ (k + 3)) / ((k + 3).factorial : ℝ)
theorem tripleAvgMoment_def (k : ℕ) : tripleAvgMoment k = fun s ↦ ((s + 3/2) ^ (k + 3) -
    3 * (s + 1/2) ^ (k + 3) + 3 * (s - 1/2) ^ (k + 3) - (s - 3/2) ^ (k + 3)) /
    ((k + 3).factorial : ℝ) := by rfl
@[simp, grind =] theorem tripleAvgMoment_apply (k : ℕ) (s : ℝ) : tripleAvgMoment k s =
    ((s + 3/2) ^ (k + 3) - 3 * (s + 1/2) ^ (k + 3) + 3 * (s - 1/2) ^ (k + 3) -
      (s - 3/2) ^ (k + 3)) / ((k + 3).factorial : ℝ) := by rfl
/-- Exact triple sliding average of `(t ^ k) / k!` at a scaled stencil shift `s * Δx`. -/
theorem tripleAvg_pow_div_factorial {Δx : ℝ} (hΔx : Δx ≠ 0) (k : ℕ) (s : ℝ) :
    tripleAvg Δx (fun t ↦ (t ^ k) / (k.factorial : ℝ)) (s * Δx) =
      tripleAvgMoment k s * Δx ^ k := by
  have hfac : ((k + 3).factorial : ℝ) =
      (k.factorial : ℝ) * ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) := by
    simp only [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [show (fun t : ℝ ↦ (t ^ k) / (k.factorial : ℝ)) = fun t ↦ (k.factorial : ℝ)⁻¹ * t ^ k by
      ext t; ring, tripleAvg_smul, tripleAvg_pow hΔx k (s * Δx), tripleAvgMoment_apply,
    show s * Δx + 3/2 * Δx = (s + 3/2) * Δx by ring, show s * Δx + Δx / 2 = (s + 1/2) * Δx by ring,
    show s * Δx - Δx / 2 = (s - 1/2) * Δx by ring, show s * Δx - 3/2 * Δx = (s - 3/2) * Δx by ring]
  simp_rw [mul_pow, pow_add]; rw [hfac]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    (by positivity : (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) ≠ 0), pow_ne_zero 3 hΔx]
private lemma tripleAvg_one_pow_div_factorial (k : ℕ) (s : ℝ) :
    tripleAvg 1 (fun t ↦ t ^ k / (k.factorial : ℝ)) s = tripleAvgMoment k s := by
  simpa using tripleAvg_pow_div_factorial one_ne_zero k s
/-- Arbitrary-order Taylor expansion of `tripleAvg Δx h (x₀ + s * Δx)` around `x₀ ∈ Ioo α β`. -/
theorem tripleAvg_shift_taylor_isBigO {N : ℕ} (hN : 1 ≤ N) {α β x₀ : ℝ} {h : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hh : ContDiffOn ℝ N h (Set.Ioo α β)) (s : ℝ) :
    (fun Δx : ℝ ↦ tripleAvg Δx h (x₀ + s * Δx) -
      ∑ k ∈ Finset.range N, (tripleAvgMoment k s * iteratedDeriv k h x₀) * Δx ^ k)
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ N := by
  obtain ⟨δ, hδ, hsub, C, hC0, hC⟩ := local_taylor_bound_Ioo hx₀ hh
  let clamp : ℝ → ℝ := fun t ↦ max (x₀ - δ) (min (x₀ + δ) t)
  have hclamp : ∀ t ∈ Set.Icc (x₀ - δ) (x₀ + δ), clamp t = t := fun t ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let hExt : ℝ → ℝ := fun t ↦ h (clamp t); have hhExt : Continuous hExt :=
    ((hh.of_le (Nat.cast_le.mpr hN)).continuousOn.mono hsub).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let P : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range N, iteratedDeriv k h x₀ * ((t - x₀) ^ k / (k.factorial : ℝ))
  let K : ℝ := |s| + 3 / 2; refine Asymptotics.IsBigO.of_bound (C * K ^ N) ?_
  filter_upwards [eventually_ne_and_abs_mul_le K hδ] with Δx ⟨hΔx, hKΔx⟩
  rw [abs_mul, abs_of_nonneg (by dsimp [K]; positivity)] at hKΔx
  have hIcc : ∀ t ∈ Set.Icc (x₀ + s * Δx - 3 / 2 * |Δx|) (x₀ + s * Δx + 3 / 2 * |Δx|),
      |t - x₀| ≤ K * |Δx| := fun t ht ↦ by
    rw [abs_le]; constructor <;>
      · dsimp [K]; linarith [ht.1, ht.2, neg_abs_le (s * Δx), le_abs_self (s * Δx), abs_mul s Δx]
  have hcongr : tripleAvg Δx h (x₀ + s * Δx) = tripleAvg Δx hExt (x₀ + s * Δx) :=
    tripleAvg_congr_Icc Δx fun t ht ↦ by
      have hle := abs_le.mp ((hIcc t ht).trans hKΔx)
      exact (congrArg h (hclamp t ⟨by linarith [hle.1], by linarith [hle.2]⟩)).symm
  have hPval : tripleAvg Δx P (x₀ + s * Δx) =
      ∑ k ∈ Finset.range N, (tripleAvgMoment k s * iteratedDeriv k h x₀) * Δx ^ k := by
    rw [tripleAvg_scale hΔx P x₀ s, show (fun u ↦ P (x₀ + u * Δx)) = fun u ↦
        ∑ k ∈ Finset.range N, (iteratedDeriv k h x₀ * Δx ^ k) * (u ^ k / (k.factorial : ℝ)) by
      ext u; simp only [P, add_sub_cancel_left, mul_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      tripleAvg_sum (Finset.range N) _ (fun _ _ ↦ by fun_prop)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [tripleAvg_smul, tripleAvg_one_pow_div_factorial]; ring
  rw [hcongr, ← hPval, ← tripleAvg_sub hhExt (by dsimp [P]; fun_prop), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, show C * K ^ N * |Δx| ^ N = C * (K * |Δx|) ^ N by rw [mul_pow]; ring]
  refine abs_tripleAvg_le_of_le hΔx fun t ht ↦ ?_
  have hy := hIcc t ht; have hyδ := hy.trans hKΔx; have hle := abs_le.mp hyδ
  rw [show hExt t = h (x₀ + (t - x₀)) from
      congrArg h ((hclamp t ⟨by linarith [hle.1], by linarith [hle.2]⟩).trans (by ring)),
    show P t = ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * iteratedDeriv k h x₀ * (t - x₀) ^ k by
      dsimp [P]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (hC (t - x₀) hyδ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hy N) hC0)

/-! ### 2. Polynomial Limits, Taylor Approximations, and Numerical Flux Definitions -/

/-- Polynomial WENO-Z limit coefficients on the 7-point stencil $S_7$. -/
noncomputable def fluxCoeffs7Limit : Fin 7 → ℝ := ![-1/15, 21/40, 1/8, -23/12, 7/4, -19/40, 7/120]
theorem fluxCoeffs7Limit_def :
    fluxCoeffs7Limit = ![-1/15, 21/40, 1/8, -23/12, 7/4, -19/40, 7/120] := by rfl
@[simp, grind =] theorem fluxCoeffs7Limit_apply (j : Fin 7) : fluxCoeffs7Limit j = match j with
    | 0 => -1/15 | 1 => 21/40 | 2 => 1/8 | 3 => -23/12 | 4 => 7/4 | 5 => -19/40
    | 6 => 7/120 := by fin_cases j <;> rfl
/-- Repaired fourth-order Taylor approximation of `fluxCoeffs7 z 1`. -/
noncomputable def fluxCoeffs7Approx (z : ℝ) : Fin 7 → ℝ :=
  ![-1/15 - 229/226800 * z^4, 21/40 + 1493/75600 * z^4, 1/8 - 587/15120 * z^4,
    -23/12 + 65/9072 * z^4, 7/4 + 11/378 * z^4, -19/40 - 323/18900 * z^4, 7/120 + 103/113400 * z^4]
theorem fluxCoeffs7Approx_def (z : ℝ) : fluxCoeffs7Approx z =
    ![-1/15 - 229/226800*z^4, 21/40 + 1493/75600*z^4, 1/8 - 587/15120*z^4, -23/12 + 65/9072*z^4,
      7/4 + 11/378*z^4, -19/40 - 323/18900*z^4, 7/120 + 103/113400*z^4] := by rfl
@[simp, grind =] theorem fluxCoeffs7Approx_apply (z : ℝ) (j : Fin 7) :
    fluxCoeffs7Approx z j = match j with
      | 0 => -1/15 - 229/226800 * z^4 | 1 => 21/40 + 1493/75600 * z^4 | 2 => 1/8 - 587/15120 * z^4
      | 3 => -23/12 + 65/9072 * z^4 | 4 => 7/4 + 11/378 * z^4 | 5 => -19/40 - 323/18900 * z^4
      | 6 => 7/120 + 103/113400 * z^4 := by fin_cases j <;> rfl
/-- Printed degree-4 7-point weights with negated `z ^ 4` and constant terms at `3` and `6`. -/
noncomputable def printedFluxCoeffs7Approx (z : ℝ) : Fin 7 → ℝ :=
  ![-1/15 - 229/226800 * z^4, 21/40 + 1493/75600 * z^4, 1/8 - 587/15120 * z^4,
    -23/12 - 65/9072 * z^4, 7/4 + 11/378 * z^4, -19/40 - 323/18900 * z^4, -7/120 + 103/113400 * z^4]
theorem printedFluxCoeffs7Approx_def (z : ℝ) : printedFluxCoeffs7Approx z =
    ![-1/15 - 229/226800*z^4, 21/40 + 1493/75600*z^4, 1/8 - 587/15120*z^4, -23/12 - 65/9072*z^4,
      7/4 + 11/378*z^4, -19/40 - 323/18900*z^4, -7/120 + 103/113400*z^4] := by rfl
@[simp, grind =] theorem printedFluxCoeffs7Approx_apply (z : ℝ) (j : Fin 7) :
    printedFluxCoeffs7Approx z j = match j with
      | 0 => -1/15 - 229/226800 * z^4 | 1 => 21/40 + 1493/75600 * z^4 | 2 => 1/8 - 587/15120 * z^4
      | 3 => -23/12 - 65/9072 * z^4 | 4 => 7/4 + 11/378 * z^4 | 5 => -19/40 - 323/18900 * z^4
      | 6 => -7/120 + 103/113400 * z^4 := by fin_cases j <;> rfl
/-- Polynomial WENO-Z limit coefficients on the 5-point substencils $S_0, S_1, S_2$. -/
noncomputable def fluxCoeffs5Limit (m : Fin 3) : Fin 5 → ℝ := match m with
  | 0 => ![-1/4, 3/2, -2, 1/2, 1/4] | 1 => ![1/4, 1/2, -2, 3/2, -1/4]
  | 2 => ![7/4, -9/2, 4, -3/2, 1/4]
theorem fluxCoeffs5Limit_def (m : Fin 3) : fluxCoeffs5Limit m = match m with
    | 0 => ![-1/4, 3/2, -2, 1/2, 1/4] | 1 => ![1/4, 1/2, -2, 3/2, -1/4]
    | 2 => ![7/4, -9/2, 4, -3/2, 1/4] := by rfl
@[simp, grind =] theorem fluxCoeffs5Limit_apply (m : Fin 3) (j : Fin 5) :
    fluxCoeffs5Limit m j = match m, j with
      | 0, 0 => -1/4 | 0, 1 => 3/2 | 0, 2 => -2 | 0, 3 => 1/2 | 0, 4 => 1/4
      | 1, 0 => 1/4 | 1, 1 => 1/2 | 1, 2 => -2 | 1, 3 => 3/2 | 1, 4 => -1/4
      | 2, 0 => 7/4 | 2, 1 => -9/2 | 2, 2 => 4 | 2, 3 => -3/2 | 2, 4 => 1/4 := by
  fin_cases m <;> fin_cases j <;> rfl
/-- Fourth-order Taylor approximation of `fluxCoeffs5 m z 1` on each 5-point substencil $S_m$. -/
noncomputable def fluxCoeffs5Approx (m : Fin 3) (z : ℝ) : Fin 5 → ℝ := match m with
  | 0 => ![-1/4 + 7/120*z^2 - 263/30240*z^4, 3/2 - 13/120*z^2 + 97/6048*z^4,
      -2 - 1/40*z^2 + 41/10080*z^4, 1/2 + 17/120*z^2 - 649/30240*z^4, 1/4 - 1/15*z^2 + 19/1890*z^4]
  | 1 => ![1/4 - 1/15*z^2 + 19/1890*z^4, 1/2 + 17/120*z^2 - 649/30240*z^4,
      -2 - 1/40*z^2 + 41/10080*z^4, 3/2 - 13/120*z^2 + 97/6048*z^4,
      -1/4 + 7/120*z^2 - 263/30240*z^4]
  | 2 => ![7/4 + 7/120*z^2 - 103/6048*z^4, -9/2 - 13/120*z^2 + 1241/30240*z^4,
      4 - 1/40*z^2 - 211/10080*z^4, -3/2 + 17/120*z^2 - 397/30240*z^4, 1/4 - 1/15*z^2 + 19/1890*z^4]
theorem fluxCoeffs5Approx_def (m : Fin 3) (z : ℝ) : fluxCoeffs5Approx m z = match m with
    | 0 => ![-1/4 + 7/120*z^2 - 263/30240*z^4, 3/2 - 13/120*z^2 + 97/6048*z^4, -2 - 1/40*z^2 +
        41/10080*z^4, 1/2 + 17/120*z^2 - 649/30240*z^4, 1/4 - 1/15*z^2 + 19/1890*z^4]
    | 1 => ![1/4 - 1/15*z^2 + 19/1890*z^4, 1/2 + 17/120*z^2 - 649/30240*z^4, -2 - 1/40*z^2 +
        41/10080*z^4, 3/2 - 13/120*z^2 + 97/6048*z^4, -1/4 + 7/120*z^2 - 263/30240*z^4]
    | 2 => ![7/4 + 7/120*z^2 - 103/6048*z^4, -9/2 - 13/120*z^2 + 1241/30240*z^4, 4 - 1/40*z^2 -
        211/10080*z^4, -3/2 + 17/120*z^2 - 397/30240*z^4, 1/4 - 1/15*z^2 + 19/1890*z^4] := by rfl
@[simp, grind =] theorem fluxCoeffs5Approx_apply (m : Fin 3) (z : ℝ) (j : Fin 5) :
    fluxCoeffs5Approx m z j = match m, j with
      | 0, 0 => -1/4 + 7/120 * z^2 - 263/30240 * z^4 | 0, 1 => 3/2 - 13/120 * z^2 + 97/6048 * z^4
      | 0, 2 => -2 - 1/40 * z^2 + 41/10080 * z^4 | 0, 3 => 1/2 + 17/120 * z^2 - 649/30240 * z^4
      | 0, 4 => 1/4 - 1/15 * z^2 + 19/1890 * z^4 | 1, 0 => 1/4 - 1/15 * z^2 + 19/1890 * z^4
      | 1, 1 => 1/2 + 17/120 * z^2 - 649/30240 * z^4 | 1, 2 => -2 - 1/40 * z^2 + 41/10080 * z^4
      | 1, 3 => 3/2 - 13/120 * z^2 + 97/6048 * z^4 | 1, 4 => -1/4 + 7/120 * z^2 - 263/30240 * z^4
      | 2, 0 => 7/4 + 7/120 * z^2 - 103/6048 * z^4 | 2, 1 => -9/2 - 13/120 * z^2 + 1241/30240 * z^4
      | 2, 2 => 4 - 1/40 * z^2 - 211/10080 * z^4 | 2, 3 => -3/2 + 17/120 * z^2 - 397/30240 * z^4
      | 2, 4 => 1/4 - 1/15 * z^2 + 19/1890 * z^4 := by fin_cases m <;> fin_cases j <;> rfl
/-- Seven-point exponential numerical flux $\hat{G}_{i + 1/2}$ on $S_7$ around `x₀`. -/
noncomputable def gHat7 (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ j : Fin 7, fluxCoeffs7 lam Δx j * g (x₀ + ((j : ℝ) - 2) * Δx)
theorem gHat7_def (lam Δx : ℝ) (g : ℝ → ℝ) : gHat7 lam Δx g = fun x₀ ↦
    ∑ j : Fin 7, fluxCoeffs7 lam Δx j * g (x₀ + ((j : ℝ) - 2) * Δx) := by rfl
@[simp, grind =] theorem gHat7_apply (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : gHat7 lam Δx g x₀ =
    ∑ j : Fin 7, fluxCoeffs7 lam Δx j * g (x₀ + ((j : ℝ) - 2) * Δx) := by rfl
/-- Five-point exponential substencil numerical flux $\hat{G}^{(m)}_{i + 1/2}$ on $S_m$. -/
noncomputable def gHat5 (m : Fin 3) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * g (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx)
theorem gHat5_def (m : Fin 3) (lam Δx : ℝ) (g : ℝ → ℝ) : gHat5 m lam Δx g =
    fun x₀ ↦ ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * g (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) := by rfl
@[simp, grind =] theorem gHat5_apply (m : Fin 3) (lam Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : gHat5 m lam
    Δx g x₀ = ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * g (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) := by rfl
/-- Algebraic polynomial WENO-Z 7-point numerical flux on $S_7$ in the $\lambda \to 0$ limit. -/
noncomputable def gHat7Poly (Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ j : Fin 7, fluxCoeffs7Limit j * g (x₀ + ((j : ℝ) - 2) * Δx)
theorem gHat7Poly_def (Δx : ℝ) (g : ℝ → ℝ) : gHat7Poly Δx g = fun x₀ ↦
    ∑ j : Fin 7, fluxCoeffs7Limit j * g (x₀ + ((j : ℝ) - 2) * Δx) := by rfl
@[simp, grind =] theorem gHat7Poly_apply (Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : gHat7Poly Δx g x₀ =
    ∑ j : Fin 7, fluxCoeffs7Limit j * g (x₀ + ((j : ℝ) - 2) * Δx) := by rfl
/-- Algebraic polynomial WENO-Z 5-point substencil numerical flux on $S_m$ as $\lambda \to 0$. -/
noncomputable def gHat5Poly (m : Fin 3) (Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑ j : Fin 5, fluxCoeffs5Limit m j * g (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx)
theorem gHat5Poly_def (m : Fin 3) (Δx : ℝ) (g : ℝ → ℝ) : gHat5Poly m Δx g =
    fun x₀ ↦ ∑ j : Fin 5, fluxCoeffs5Limit m j * g (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) := by rfl
@[simp, grind =] theorem gHat5Poly_apply (m : Fin 3) (Δx : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) : gHat5Poly m Δx
    g x₀ = ∑ j : Fin 5, fluxCoeffs5Limit m j * g (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) := by rfl
/-- Leading seventh-order smooth truncation error coefficient $\mathcal{A}^{\pm}$ of $\hat{G}$. -/
noncomputable def aCoeff7 (lam : ℝ) (h : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  -(7 / 240 : ℝ) * lam ^ 4 * iteratedDeriv 3 h x₀ + (7 / 240 : ℝ) * iteratedDeriv 7 h x₀
theorem aCoeff7_def (lam : ℝ) (h : ℝ → ℝ) : aCoeff7 lam h = fun x₀ ↦
    -(7 / 240 : ℝ) * lam ^ 4 * iteratedDeriv 3 h x₀ + (7 / 240 : ℝ) * iteratedDeriv 7 h x₀ := by rfl
@[simp, grind =] theorem aCoeff7_apply (lam : ℝ) (h : ℝ → ℝ) (x₀ : ℝ) : aCoeff7 lam h x₀ =
    -(7 / 240 : ℝ) * lam ^ 4 * iteratedDeriv 3 h x₀ + (7 / 240 : ℝ) * iteratedDeriv 7 h x₀ := by rfl
/-- Leading fifth-order smooth truncation error coefficient $\mathcal{B}_m$ of $\hat{G}^{(m)}$. -/
noncomputable def bCoeff5 (m : Fin 3) (lam : ℝ) (h : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  if m = 1 then (1 / 8 : ℝ) * lam ^ 2 * iteratedDeriv 3 h x₀ - (1 / 8 : ℝ) * iteratedDeriv 5 h x₀
  else -(1 / 8 : ℝ) * lam ^ 2 * iteratedDeriv 3 h x₀ + (1 / 8 : ℝ) * iteratedDeriv 5 h x₀
theorem bCoeff5_def (m : Fin 3) (lam : ℝ) (h : ℝ → ℝ) : bCoeff5 m lam h = fun x₀ ↦ if m = 1 then
    (1/8 : ℝ) * lam ^ 2 * iteratedDeriv 3 h x₀ - (1/8 : ℝ) * iteratedDeriv 5 h x₀
    else -(1/8 : ℝ) * lam ^ 2 * iteratedDeriv 3 h x₀ + (1/8 : ℝ) * iteratedDeriv 5 h x₀ := by rfl
@[simp, grind =] theorem bCoeff5_apply (m : Fin 3) (lam : ℝ) (h : ℝ → ℝ) (x₀ : ℝ) :
    bCoeff5 m lam h x₀ = if m = 1 then (1/8 : ℝ) * lam^2 * iteratedDeriv 3 h x₀ -
      (1/8 : ℝ) * iteratedDeriv 5 h x₀ else -(1/8 : ℝ) * lam^2 * iteratedDeriv 3 h x₀ +
      (1/8 : ℝ) * iteratedDeriv 5 h x₀ := by rfl

/-! ### 3. Coefficient Taylor Theorems, Polynomial Limits, and Erratum 2 -/

private noncomputable def scdMoment (n : ℕ) : ℝ :=
  ((3 / 2 : ℝ) ^ n - 2 * (1 / 2 : ℝ) ^ n + (-1 / 2 : ℝ) ^ n) / (n.factorial : ℝ)
private lemma scd_pow_div_factorial (n : ℕ) :
    secondCentralDiff 1 (fun t ↦ t ^ n / (n.factorial : ℝ)) (1 / 2) = scdMoment n := by
  rw [secondCentralDiff_apply, scdMoment]; ring
private lemma det_momentMatrix_ne_zero {n : ℕ} {s : Fin n → ℝ} (hs : Function.Injective s) :
    (Matrix.of fun k j : Fin n ↦ tripleAvgMoment k (s j)).det ≠ 0 := by
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k r ↦ if (r : ℕ) ≤ (k : ℕ) then tripleAvgMoment ((k : ℕ) - (r : ℕ)) 0 else 0
  have hfac : (Matrix.of fun k j : Fin n ↦ tripleAvgMoment k (s j)) =
      L * factorialVandermonde s := by
    ext k j; rw [Matrix.of_apply, Matrix.mul_apply]
    have h1 : tripleAvgMoment k (s j) =
        tripleAvg 1 (fun u ↦ (s j + u) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) 0 := by
      have hp := (tripleAvg_pow_div_factorial one_ne_zero (k : ℕ) (s j)).symm
      have hsc := tripleAvg_scale one_ne_zero
        (fun t ↦ t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) (s j) 0
      simp only [one_pow, mul_one, add_zero] at hp hsc; exact hp.trans hsc
    have hbinom : (fun u : ℝ ↦ (s j + u) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) = fun u ↦
        ∑ r ∈ Finset.range ((k : ℕ) + 1), (s j ^ r / (r.factorial : ℝ)) *
          (u ^ ((k : ℕ) - r) / (((k : ℕ) - r).factorial : ℝ)) := by
      ext u; rw [add_pow, Finset.sum_div]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hch : (((k : ℕ).choose r : ℝ) * (r.factorial : ℝ) *
          (((k : ℕ) - r).factorial : ℝ)) = ((k : ℕ).factorial : ℝ) :=
        mod_cast Nat.choose_mul_factorial_mul_factorial
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ((k : ℕ) - r)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k : ℕ))]; rw [← hch]; ring
    rw [h1, hbinom, tripleAvg_sum _ _ (fun _ _ ↦ by fun_prop)]; simp_rw [tripleAvg_smul,
      show ∀ m, tripleAvg 1 (fun u ↦ u ^ m / (m.factorial : ℝ)) 0 = tripleAvgMoment m 0 from
        fun m ↦ by simpa using tripleAvg_pow_div_factorial one_ne_zero m 0]
    simp only [L, Matrix.of_apply, factorialVandermonde_apply, Fin.sum_univ_eq_sum_range
      (fun r ↦ (if r ≤ (k : ℕ) then tripleAvgMoment ((k : ℕ) - r) 0 else 0) *
        (s j ^ r / (r.factorial : ℝ))) n]
    exact (Finset.sum_congr rfl fun r hr ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h,
        mul_comm]).trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.isLt))
      fun r _ hr ↦ by simp [ite_eq_right_iff.mpr fun hle ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle)) hr])
  have hut : Lᵀ.IsUpperTriangular := fun i j hij ↦ by
    simp only [L, Matrix.transpose_apply, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le_of_gt hij)
  have hdetL : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hut]
    exact Finset.prod_eq_one fun i _ ↦ by
      simp only [L, Matrix.transpose_apply, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self,
        tripleAvgMoment_apply, Nat.factorial]; norm_num
  rw [hfac, Matrix.det_mul, hdetL, one_mul]; exact det_factorialVandermonde_ne_zero hs
private def wGE3 {n : ℕ} (k : Fin n) : ℝ := if (k : ℕ) < 3 then 0 else 1
private noncomputable def ψPoly {n : ℕ} (w₂ w₄ : Fin n → ℝ) (z : ℝ) (k : Fin n) (t : ℝ) : ℝ :=
  t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) +
    (w₂ k * z ^ 2) * (t ^ ((k : ℕ) + 2) / (((k : ℕ) + 2).factorial : ℝ)) +
    (w₄ k * z ^ 4) * (t ^ ((k : ℕ) + 4) / (((k : ℕ) + 4).factorial : ℝ))
private noncomputable def ψ7 (z : ℝ) : Fin 7 → ℝ → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun t ↦ t | 2 => fun t ↦ t ^ 2 / 2
  | 3 => fun t ↦ (Real.sinh (z * t) - Real.sin (z * t)) / (2 * z ^ 3)
  | 4 => fun t ↦ (Real.cosh (z * t) + Real.cos (z * t) - 2) / (2 * z ^ 4)
  | 5 => fun t ↦ (Real.sinh (z * t) + Real.sin (z * t) - 2 * z * t) / (2 * z ^ 5)
  | 6 => fun t ↦ (Real.cosh (z * t) - Real.cos (z * t) - z ^ 2 * t ^ 2) / (2 * z ^ 6)
private noncomputable def ψ5 (z : ℝ) : Fin 5 → ℝ → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun t ↦ t | 2 => fun t ↦ t ^ 2 / 2
  | 3 => fun t ↦ (Real.sinh (z * t) - z * t) / z ^ 3
  | 4 => fun t ↦ (Real.cosh (z * t) - 1 - z ^ 2 * t ^ 2 / 2) / z ^ 4
private lemma quot_taylor_bound (p q : ℕ) (a b : ℝ) (P : ℝ → ℝ) {f g : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (p + q : ℕ) f) (hg : ContDiff ℝ (p + q : ℕ) g)
    (hR : ∀ z t, z ≠ 0 → R z t = (a * f (z * t) + b * g (z * t) - P (z * t)) / z ^ p)
    (hP : ∀ u, a * (∑ m ∈ Finset.range (p + q), (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0 * u ^ m) +
      b * (∑ m ∈ Finset.range (p + q), (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0 * u ^ m) = P u) :
    ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ z, z ≠ 0 → |z| ≤ δ → ∀ t, |t| ≤ 6 → |R z t| ≤ M * |z| ^ q := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨δf, hδf, _, Cf, hCf0, hCf⟩ := local_taylor_bound_Ioo h0 hf.contDiffOn
  obtain ⟨δg, hδg, _, Cg, hCg0, hCg⟩ := local_taylor_bound_Ioo h0 hg.contDiffOn
  let C := |a| * Cf + |b| * Cg
  refine ⟨min δf δg / 6, div_pos (lt_min hδf hδg) (by norm_num), C * 6 ^ (p + q), by positivity,
    fun z hz hzδ t ht ↦ ?_⟩; let u := z * t; have hu : |u| ≤ min δf δg := by
    rw [show u = z * t from rfl, abs_mul]; nlinarith [abs_nonneg z, abs_nonneg t, hzδ]
  have hfu := hCf u (hu.trans (min_le_left _ _)); have hgu := hCg u (hu.trans (min_le_right _ _))
  simp only [zero_add] at hfu hgu
  let Pf := ∑ m ∈ Finset.range (p + q), (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0 * u ^ m
  let Pg := ∑ m ∈ Finset.range (p + q), (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0 * u ^ m
  have hcomb : |a * f u + b * g u - P u| ≤ C * |u| ^ (p + q) := by
    rw [← hP u, show a * f u + b * g u - (a * Pf + b * Pg) =
      a * (f u - Pf) + b * (g u - Pg) by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]; exact (add_le_add (mul_le_mul_of_nonneg_left hfu (abs_nonneg a))
        (mul_le_mul_of_nonneg_left hgu (abs_nonneg b))).trans_eq (by dsimp [C]; ring))
  rw [hR z t hz, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hz) p)]
  exact hcomb.trans ((by dsimp [u]; rw [abs_mul, mul_pow, pow_add]; ring :
    C * |u| ^ (p + q) = C * |t| ^ (p + q) * |z| ^ q * |z| ^ p).trans_le (by gcongr))
private lemma tendsto_mul_nhdsWithin_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ c * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hcont : Continuous (fun x : ℝ ↦ c * x) := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hx ↦ mul_ne_zero hc hx)
private lemma scale_tendsto {f g : ℝ → ℝ} {L c : ℝ} (hc : c ≠ 0)
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 L)) (heq : ∀ᶠ x in 𝓝[≠] 0, f (c * x) = g x) :
    Tendsto g (𝓝[≠] 0) (𝓝 L) :=
  (hf.comp (tendsto_mul_nhdsWithin_zero hc)).congr' (heq.mono fun _ h ↦ by simp [h])
private lemma tendsto_of_sub_isBigO_pow {K : ℕ} (hK : K ≠ 0) {f g : ℝ → ℝ} {L : ℝ}
    (hO : (fun x ↦ f x - g x) =O[𝓝[≠] 0] fun x ↦ x ^ K) (hg : Continuous g) (hg0 : g 0 = L) :
    Tendsto f (𝓝[≠] 0) (𝓝 L) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ K) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow hK] using ((continuous_pow K).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa [hg0] using (hO.trans_tendsto h0).add ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
private lemma moment_system_taylor_isBigO {n K : ℕ} (hK : K ≠ 0) {s w₂ w₄ : Fin n → ℝ}
    (hs : Function.Injective s) (hs4 : ∀ i, |s i| ≤ 4) (ψ : ℝ → Fin n → ℝ → ℝ)
    {c cApprox : ℝ → Fin n → ℝ} (hcont : ∀ k z, Continuous (ψ z k))
    (hcontC : ∀ i, Continuous fun z ↦ cApprox z i)
    (hsol : ∀ᶠ z in 𝓝[≠] 0, (Matrix.of fun k i ↦ tripleAvg 1 (ψ z k) (s i)) *ᵥ c z =
      fun k ↦ secondCentralDiff 1 (ψ z k) (1 / 2))
    (hbd : ∀ k, ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ z, z ≠ 0 → |z| ≤ δ → ∀ t, |t| ≤ 6 →
      |ψ z k t - ψPoly w₂ w₄ z k t| ≤ M * |z| ^ K)
    (hpoly : ∀ k : Fin n, (fun z ↦ (scdMoment k + z ^ 2 * (w₂ k * scdMoment ((k : ℕ) + 2)) +
      z ^ 4 * (w₄ k * scdMoment ((k : ℕ) + 4))) - ∑ i, (tripleAvgMoment k (s i) +
      z ^ 2 * (w₂ k * tripleAvgMoment ((k : ℕ) + 2) (s i)) +
      z ^ 4 * (w₄ k * tripleAvgMoment ((k : ℕ) + 4) (s i))) * cApprox z i) =O[𝓝[≠] 0]
      fun z ↦ z ^ K) : ∀ j, (fun z ↦ c z j - cApprox z j) =O[𝓝[≠] 0] fun z ↦ z ^ K := by
  let A₂ : Fin n → Fin n → ℝ := fun k i ↦ w₂ k * tripleAvgMoment ((k : ℕ) + 2) (s i)
  let A₄ : Fin n → Fin n → ℝ := fun k i ↦ w₄ k * tripleAvgMoment ((k : ℕ) + 4) (s i)
  have hA_O : ∀ k i, (fun z ↦ tripleAvg 1 (ψ z k) (s i) -
      (tripleAvgMoment k (s i) + z ^ 2 * A₂ k i + z ^ 4 * A₄ k i)) =O[𝓝[≠] 0]
      fun z ↦ z ^ K := fun k i ↦ by
    obtain ⟨δ, hδ, M, _, hM⟩ := hbd k; refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [eventually_ne_and_abs_mul_le 1 hδ] with z ⟨hz, hzδ⟩
    have hP : tripleAvg 1 (ψPoly w₂ w₄ z k) (s i) =
        tripleAvgMoment k (s i) + z ^ 2 * A₂ k i + z ^ 4 * A₄ k i := by
      unfold ψPoly; rw [tripleAvg_add (by fun_prop) (by fun_prop),
        tripleAvg_add (by fun_prop) (by fun_prop), tripleAvg_smul, tripleAvg_smul,
        tripleAvg_one_pow_div_factorial, tripleAvg_one_pow_div_factorial,
        tripleAvg_one_pow_div_factorial]; dsimp [A₂, A₄]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← hP,
      ← tripleAvg_sub (hcont k z) (by unfold ψPoly; fun_prop)]
    refine abs_tripleAvg_le_of_le one_ne_zero fun t ht ↦ hM z hz (by simpa using hzδ) t ?_
    rw [abs_one, mul_one] at ht; have hsi := abs_le.mp (hs4 i); rw [abs_le]
    exact ⟨by linarith [ht.1, hsi.1], by linarith [ht.2, hsi.2]⟩
  have hb_O : ∀ k, (fun z ↦ secondCentralDiff 1 (ψ z k) (1 / 2) -
      (scdMoment k + z ^ 2 * (w₂ k * scdMoment ((k : ℕ) + 2)) +
        z ^ 4 * (w₄ k * scdMoment ((k : ℕ) + 4)))) =O[𝓝[≠] 0] fun z ↦ z ^ K := fun k ↦ by
    obtain ⟨δ, hδ, M, _, hM⟩ := hbd k; refine Asymptotics.IsBigO.of_bound (4 * M) ?_
    filter_upwards [eventually_ne_and_abs_mul_le 1 hδ] with z ⟨hz, hzδ⟩
    have hzδ' : |z| ≤ δ := by simpa using hzδ
    have hP : secondCentralDiff 1 (ψPoly w₂ w₄ z k) (1 / 2) = scdMoment k +
        z ^ 2 * (w₂ k * scdMoment ((k : ℕ) + 2)) + z ^ 4 * (w₄ k * scdMoment ((k : ℕ) + 4)) := by
      unfold ψPoly; rw [secondCentralDiff_add, secondCentralDiff_add, secondCentralDiff_smul,
        secondCentralDiff_smul, scd_pow_div_factorial, scd_pow_div_factorial,
        scd_pow_div_factorial]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← hP, ← secondCentralDiff_sub,
      secondCentralDiff_apply]
    have htri : ∀ a b c : ℝ, |a - 2 * b + c| ≤ |a| + 2 * |b| + |c| := fun a b c ↦ by
      linarith [abs_add_le (a - 2 * b) c, abs_sub a (2 * b),
        show |2 * b| = 2 * |b| by simp [abs_mul]]
    linarith [htri (ψ z k (1 / 2 + 1) - ψPoly w₂ w₄ z k (1 / 2 + 1))
      (ψ z k (1 / 2) - ψPoly w₂ w₄ z k (1 / 2)) (ψ z k (1 / 2 - 1) - ψPoly w₂ w₄ z k (1 / 2 - 1)),
      hM z hz hzδ' (1 / 2 + 1) (by norm_num), hM z hz hzδ' (1 / 2) (by norm_num),
      hM z hz hzδ' (1 / 2 - 1) (by norm_num)]
  have hAtend : ∀ k i, Tendsto (fun z ↦ tripleAvg 1 (ψ z k) (s i)) (𝓝[≠] 0)
      (𝓝 (tripleAvgMoment k (s i))) := fun k i ↦
    tendsto_of_sub_isBigO_pow hK (hA_O k i) (by fun_prop) (by ring)
  refine matrix_solve_isBigO (det_momentMatrix_ne_zero hs) hsol hAtend fun k ↦ ?_
  have hsumO : (fun z ↦ ∑ i, (tripleAvg 1 (ψ z k) (s i) -
      (tripleAvgMoment k (s i) + z ^ 2 * A₂ k i + z ^ 4 * A₄ k i)) * cApprox z i)
      =O[𝓝[≠] 0] fun z ↦ z ^ K := isBigO_fun_sum fun i _ ↦ by
    simpa using (hA_O k i).mul (Asymptotics.isBigO_const_of_tendsto
      (((hcontC i).tendsto 0).mono_left nhdsWithin_le_nhds) one_ne_zero)
  refine (((hb_O k).add (hpoly k)).sub hsumO).congr_left fun z ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A₂, A₄]
  simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
private lemma poly8_isBigO (c₈ : ℝ) {Q : ℝ → ℝ} (hQ : ∀ z, Q z = c₈ * z ^ 8) :
    Q =O[𝓝[≠] 0] fun z ↦ z ^ 8 :=
  ((Asymptotics.isBigO_refl (fun z : ℝ ↦ z ^ 8) (𝓝[≠] 0)).const_mul_left c₈).congr_left
    fun z ↦ (hQ z).symm
private lemma poly6_isBigO (c₆ c₈ : ℝ) {Q : ℝ → ℝ} (hQ : ∀ z, Q z = c₆ * z ^ 6 + c₈ * z ^ 8) :
    Q =O[𝓝[≠] 0] fun z ↦ z ^ 6 :=
  ((((isBigO_pow_le_of_nhds_zero (le_rfl : 6 ≤ 6)).mono nhdsWithin_le_nhds).const_mul_left c₆).add
    (((isBigO_pow_le_of_nhds_zero (by omega : 6 ≤ 8)).mono nhdsWithin_le_nhds).const_mul_left
      c₈)).congr_left fun z ↦ (hQ z).symm
private lemma mem_span_basis {n : ℕ} {V : Submodule ℝ (ℝ → ℝ)} {b : Fin n → ℝ → ℝ}
    (hb : ∀ j, b j ∈ V) (c : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : f = fun t ↦ ∑ j : Fin n, c j * b j t := by
      ext t; simp [Fin.sum_univ_seven, Fin.sum_univ_five, ψ7, ψ5, Real.sinh_eq, Real.cosh_eq,
        neg_mul]; ring) : f ∈ V := by
  rw [hf, show (fun t ↦ ∑ j : Fin n, c j * b j t) = ∑ j : Fin n, c j • b j by
    ext t; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  exact Submodule.sum_mem V fun j _ ↦ V.smul_mem (c j) (hb j)
private lemma ψ7_mem_gamma7 (z : ℝ) : ∀ k : Fin 7, ψ7 z k ∈ gamma7 z
  | 0 => one_mem_gamma7 z
  | 1 => (show ψ7 z 1 = expBasis7 z 1 from by ext t; simp [ψ7]) ▸ expBasis7_mem_gamma7 z 1
  | 2 => mem_span_basis (expBasis7_mem_gamma7 z) ![0, 0, 1/2, 0, 0, 0, 0]
  | 3 => mem_span_basis (expBasis7_mem_gamma7 z) ![0, 0, 0, (4*z^3)⁻¹, -(4*z^3)⁻¹, 0, -(2*z^3)⁻¹]
  | 4 => mem_span_basis (expBasis7_mem_gamma7 z)
      ![-(z^4)⁻¹, 0, 0, (4*z^4)⁻¹, (4*z^4)⁻¹, (2*z^4)⁻¹, 0]
  | 5 => mem_span_basis (expBasis7_mem_gamma7 z)
      ![0, -(2*z / (2*z^5)), 0, (4*z^5)⁻¹, -(4*z^5)⁻¹, 0, (2*z^5)⁻¹]
  | 6 => mem_span_basis (expBasis7_mem_gamma7 z)
      ![0, 0, -(z^2 / (2*z^6)), (4*z^6)⁻¹, (4*z^6)⁻¹, -(2*z^6)⁻¹, 0]
/-- Eighth-order asymptotic accuracy of `fluxCoeffs7Approx z` for `fluxCoeffs7 z 1` as `z → 0`. -/
theorem fluxCoeffs7_taylor8 (j : Fin 7) :
    (fun z ↦ fluxCoeffs7 z 1 j - fluxCoeffs7Approx z j) =O[𝓝[≠] 0] fun z ↦ z ^ 8 := by
  refine moment_system_taylor_isBigO (K := 8) (by omega)
    (s := fun i : Fin 7 ↦ (i : ℝ) - 2) (w₂ := 0) (w₄ := wGE3)
    (fun i l h ↦ Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
    (fun i ↦ by fin_cases i <;> norm_num) ψ7
    (fun k z ↦ by fin_cases k <;> dsimp [ψ7] <;> fun_prop)
    (fun i ↦ by fin_cases i <;> simp only [fluxCoeffs7Approx_apply] <;> fun_prop) ?_ ?_ ?_ j
  · filter_upwards [eventually_ne_and_abs_mul_le 1
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))] with z ⟨hz, hspan⟩
    ext k; rw [Matrix.mulVec, dotProduct]; simpa [mul_comm] using
      exact_fluxCoeffs7_gamma7 hz one_ne_zero (by simpa using hspan) (ψ7_mem_gamma7 z k) 0
  · intro k; match k with
    | 0 | 1 | 2 => exact ⟨1, zero_lt_one, 0, le_rfl,
        fun _ _ _ _ _ ↦ by simp [ψ7, ψPoly, wGE3, Nat.factorial]⟩
    | 3 => exact quot_taylor_bound 3 8 (1/2) (-1/2) (fun u ↦ u^3/6 + u^7/5040)
             Real.contDiff_sinh Real.contDiff_sin (fun z t hz ↦ by
               dsimp [ψ7, ψPoly, wGE3]; norm_num [Nat.factorial]; field_simp [hz]; ring)
             (fun u ↦ by simp [Finset.sum_range_succ, Nat.factorial]; norm_num; ring)
    | 4 => exact quot_taylor_bound 4 8 (1/2) (1/2) (fun u ↦ 1 + u^4/24 + u^8/40320)
             Real.contDiff_cosh Real.contDiff_cos (fun z t hz ↦ by
               dsimp [ψ7, ψPoly, wGE3]; norm_num [Nat.factorial]; field_simp [hz]; ring)
             (fun u ↦ by simp [Finset.sum_range_succ, Nat.factorial]; norm_num; ring)
    | 5 => exact quot_taylor_bound 5 8 (1/2) (1/2) (fun u ↦ u + u^5/120 + u^9/362880)
             Real.contDiff_sinh Real.contDiff_sin (fun z t hz ↦ by
               dsimp [ψ7, ψPoly, wGE3]; norm_num [Nat.factorial]; field_simp [hz]; ring)
             (fun u ↦ by simp [Finset.sum_range_succ, Nat.factorial]; norm_num; ring)
    | 6 => exact quot_taylor_bound 6 8 (1/2) (-1/2) (fun u ↦ u^2/2 + u^6/720 + u^10/3628800)
             Real.contDiff_cosh Real.contDiff_cos (fun z t hz ↦ by
               dsimp [ψ7, ψPoly, wGE3]; norm_num [Nat.factorial]; field_simp [hz]; ring)
             (fun u ↦ by simp [Finset.sum_range_succ, Nat.factorial]; norm_num; ring)
  · intro k; refine poly8_isBigO (![0, 0, 0, 181873/29030400, 48701/19353600,
      12779/15482880, 4585313/20901888000] k) fun z ↦ ?_
    fin_cases k <;> (norm_num [Fin.sum_univ_seven, Pi.zero_apply, wGE3, scdMoment,
      tripleAvgMoment_apply, fluxCoeffs7Approx_apply, Nat.factorial]; ring)
private lemma scale_taylor_isBigO {K : ℕ} {f g f_step : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (hO : (fun z ↦ f z - g z) =O[𝓝[≠] 0] fun z ↦ z ^ K)
    (heq : ∀ᶠ Δx in 𝓝[≠] 0, f (lam * Δx) = f_step Δx) :
    (fun Δx ↦ f_step Δx - g (lam * Δx)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ K := by
  have hpow : (fun Δx : ℝ ↦ (lam * Δx) ^ K) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ K := by
    rw [show (fun Δx : ℝ ↦ (lam * Δx) ^ K) = fun Δx ↦ lam ^ K * Δx ^ K by ext; rw [mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  exact ((hO.comp_tendsto (tendsto_mul_nhdsWithin_zero hlam)).trans hpow).congr'
    (heq.mono fun _ h ↦ by simp [Function.comp_apply, h]) EventuallyEq.rfl
/-- Step-size form of `fluxCoeffs7_taylor8` for fixed `lam ≠ 0`. -/
theorem fluxCoeffs7_taylor8_step {lam : ℝ} (hlam : lam ≠ 0) (j : Fin 7) :
    (fun Δx ↦ fluxCoeffs7 lam Δx j - fluxCoeffs7Approx (lam * Δx) j) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 8 :=
  scale_taylor_isBigO hlam (fluxCoeffs7_taylor8 j)
    ((eventually_ne_and_abs_mul_le lam (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))).mono
      fun _ ⟨hΔx, hspan⟩ ↦ congrFun (fluxCoeffs7_scale hlam hΔx hspan).symm j)
/-- Convergence of `fluxCoeffs7 z 1` to `fluxCoeffs7Limit` as `z → 0`. -/
theorem fluxCoeffs7_tendsto (j : Fin 7) :
    Tendsto (fun z ↦ fluxCoeffs7 z 1 j) (𝓝[≠] 0) (𝓝 (fluxCoeffs7Limit j)) :=
  tendsto_of_sub_isBigO_pow (by omega) (fluxCoeffs7_taylor8 j)
    (by fin_cases j <;> simp only [fluxCoeffs7Approx_apply] <;> fun_prop)
    (by fin_cases j <;> norm_num)
/-- Step-size limit `fluxCoeffs7 lam Δx j → fluxCoeffs7Limit j` as `Δx → 0` for `lam ≠ 0`. -/
theorem fluxCoeffs7_tendsto_step {lam : ℝ} (hlam : lam ≠ 0) (j : Fin 7) :
    Tendsto (fun Δx ↦ fluxCoeffs7 lam Δx j) (𝓝[≠] 0) (𝓝 (fluxCoeffs7Limit j)) :=
  scale_tendsto hlam (fluxCoeffs7_tendsto j)
    ((eventually_ne_and_abs_mul_le lam (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))).mono
      fun _ ⟨hΔx, hspan⟩ ↦ congrFun (fluxCoeffs7_scale hlam hΔx hspan).symm j)
/-- Reduction of `gHat7 lam Δx g x₀` to `gHat7Poly Δx g x₀` as `lam → 0` for `Δx ≠ 0`. -/
theorem gHat7_tendsto_gHat7Poly {Δx : ℝ} (hΔx : Δx ≠ 0) (g : ℝ → ℝ) (x₀ : ℝ) :
    Tendsto (fun lam ↦ gHat7 lam Δx g x₀) (𝓝[≠] 0) (𝓝 (gHat7Poly Δx g x₀)) := by
  simp only [gHat7_apply, gHat7Poly_apply]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ Tendsto.mul (scale_tendsto hΔx
    (fluxCoeffs7_tendsto j) ((eventually_ne_and_abs_mul_le Δx (div_pos Real.pi_pos
      (by norm_num : (0 : ℝ) < 6))).mono fun lam ⟨hlam, h⟩ ↦ by
        simpa [mul_comm] using congrFun (fluxCoeffs7_scale hlam hΔx
          (by simpa [mul_comm] using h)).symm j)) tendsto_const_nhds
/-- Non-conservation at `z = 0` and `O(z^8)` failure at `6`, `3` for `printedFluxCoeffs7Approx`. -/
theorem fluxCoeffs7_erratum2 :
    ∑ j : Fin 7, printedFluxCoeffs7Approx 0 j = -7 / 60 ∧
      ¬ ((fun z ↦ fluxCoeffs7 z 1 6 - printedFluxCoeffs7Approx z 6) =O[𝓝[≠] 0] fun z ↦ z ^ 8) ∧
      ¬ ((fun z ↦ fluxCoeffs7 z 1 3 - printedFluxCoeffs7Approx z 3) =O[𝓝[≠] 0] fun z ↦ z ^ 8) := by
  refine ⟨by rw [Fin.sum_univ_seven]; norm_num, fun hO6 ↦ ?_, fun hO3 ↦ ?_⟩
  · have ht := tendsto_of_sub_isBigO_pow (by omega) hO6 (L := -7 / 120)
      (by simp only [printedFluxCoeffs7Approx_apply]; fun_prop) (by norm_num)
    have heq := tendsto_nhds_unique ht (fluxCoeffs7_tendsto 6); norm_num at heq
  · obtain ⟨C, hC⟩ := ((hO3.sub (fluxCoeffs7_taylor8 3)).congr_left
      fun z ↦ show _ = (65 / 4536 : ℝ) * z ^ 4 by simp; ring).bound
    have hle : ∀ᶠ z : ℝ in 𝓝[≠] 0, (65 / 4536 : ℝ) ≤ C * z ^ 4 := by
      filter_upwards [eventually_mem_nhdsWithin, hC] with z hz hzC
      have hz4 : 0 < z ^ 4 := Even.pow_pos (by decide) hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65/4536),
        abs_of_pos hz4, show |z^8| = z^4 * z^4 from
          by rw [abs_of_nonneg (Even.pow_nonneg (by decide) z)]; ring] at hzC; nlinarith
    have hc : Continuous (fun z : ℝ ↦ C * z ^ 4) := by fun_prop
    linarith [ge_of_tendsto (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) hle]
private lemma ψ5_mem_gamma5 (z : ℝ) : ∀ k : Fin 5, ψ5 z k ∈ gamma5 z
  | 0 => one_mem_gamma5 z
  | 1 => (show ψ5 z 1 = expBasis5 z 1 from by ext t; simp [ψ5]) ▸ expBasis5_mem_gamma5 z 1
  | 2 => mem_span_basis (expBasis5_mem_gamma5 z) ![0, 0, 1/2, 0, 0]
  | 3 => mem_span_basis (expBasis5_mem_gamma5 z) ![0, -(z / z^3), 0, (2*z^3)⁻¹, -(2*z^3)⁻¹]
  | 4 => mem_span_basis (expBasis5_mem_gamma5 z)
      ![-(z^4)⁻¹, 0, -(z^2/(2*z^4)), (2*z^4)⁻¹, (2*z^4)⁻¹]
/-- Sixth-order asymptotic accuracy of `fluxCoeffs5Approx m z` for `fluxCoeffs5 m z 1` (`z → 0`). -/
theorem fluxCoeffs5_taylor6 (m : Fin 3) (j : Fin 5) :
    (fun z ↦ fluxCoeffs5 m z 1 j - fluxCoeffs5Approx m z j) =O[𝓝[≠] 0] fun z ↦ z ^ 6 := by
  refine moment_system_taylor_isBigO (K := 6) (by omega)
    (s := fun i : Fin 5 ↦ (m : ℝ) + (i : ℝ) - 2) (w₂ := wGE3) (w₄ := wGE3)
    (fun i l h ↦ Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
    (fun i ↦ by fin_cases m <;> fin_cases i <;> norm_num) ψ5
    (fun k z ↦ by fin_cases k <;> dsimp [ψ5] <;> fun_prop)
    (fun i ↦ by fin_cases m <;> fin_cases i <;> simp only [fluxCoeffs5Approx_apply] <;> fun_prop)
    ?_ ?_ ?_ j
  · filter_upwards [eventually_mem_nhdsWithin] with z hz; ext k; rw [Matrix.mulVec, dotProduct]
    simpa [mul_comm] using exact_fluxCoeffs5_gamma5 m hz one_ne_zero (ψ5_mem_gamma5 z k) 0
  · intro k; match k with
    | 0 | 1 | 2 => exact ⟨1, zero_lt_one, 0, le_rfl,
        fun _ _ _ _ _ ↦ by simp [ψ5, ψPoly, wGE3, Nat.factorial]⟩
    | 3 => exact quot_taylor_bound 3 6 1 0 (fun u ↦ u + u^3/6 + u^5/120 + u^7/5040)
             Real.contDiff_sinh Real.contDiff_sinh (fun z t hz ↦ by
               dsimp [ψ5, ψPoly, wGE3]; norm_num [Nat.factorial]; field_simp [hz]; ring)
             (fun u ↦ by simp [Finset.sum_range_succ, Nat.factorial]; norm_num; ring)
    | 4 => exact quot_taylor_bound 4 6 1 0 (fun u ↦ 1 + u^2/2 + u^4/24 + u^6/720 + u^8/40320)
             Real.contDiff_cosh Real.contDiff_cosh (fun z t hz ↦ by
               dsimp [ψ5, ψPoly, wGE3]; norm_num [Nat.factorial]; field_simp [hz]; ring)
             (fun u ↦ by simp [Finset.sum_range_succ, Nat.factorial]; norm_num; ring)
  · intro k; refine poly6_isBigO (match m, k with
        | 0, 3 => 13/15360 | 0, 4 => -127/4147200 | 1, 3 => -3655/193536
        | 1, 4 => -178939/29030400 | 2, 3 => 131219/967680 | 2, 4 => 1989611/29030400 | _, _ => 0)
      (match m, k with
        | 0, 3 => -121/102400 | 0, 4 => -451/16588800 | 1, 3 => 300047/58060800
        | 1, 4 => 273521/116121600 | 2, 3 => -1938539/58060800 | 2, 4 => -456977/23224320
        | _, _ => 0) fun z ↦ ?_
    fin_cases m <;> fin_cases k <;> (norm_num [Fin.sum_univ_five, wGE3, scdMoment,
      tripleAvgMoment_apply, fluxCoeffs5Approx_apply, Nat.factorial]; ring)
/-- Step-size form of `fluxCoeffs5_taylor6` for fixed `lam ≠ 0`. -/
theorem fluxCoeffs5_taylor6_step (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) (j : Fin 5) : (fun Δx ↦
    fluxCoeffs5 m lam Δx j - fluxCoeffs5Approx m (lam * Δx) j) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 :=
  scale_taylor_isBigO hlam (fluxCoeffs5_taylor6 m j)
    (eventually_mem_nhdsWithin.mono fun _ hΔx ↦ congrFun (fluxCoeffs5_scale m hlam hΔx).symm j)
/-- Convergence of `fluxCoeffs5 m z 1` to `fluxCoeffs5Limit m` as `z → 0`. -/
theorem fluxCoeffs5_tendsto (m : Fin 3) (j : Fin 5) :
    Tendsto (fun z ↦ fluxCoeffs5 m z 1 j) (𝓝[≠] 0) (𝓝 (fluxCoeffs5Limit m j)) :=
  tendsto_of_sub_isBigO_pow (by omega) (fluxCoeffs5_taylor6 m j)
    (by fin_cases m <;> fin_cases j <;> simp only [fluxCoeffs5Approx_apply] <;> fun_prop)
    (by fin_cases m <;> fin_cases j <;> norm_num)
/-- Step-size limit `fluxCoeffs5 m lam Δx j → fluxCoeffs5Limit m j` as `Δx → 0` for `lam ≠ 0`. -/
theorem fluxCoeffs5_tendsto_step (m : Fin 3) {lam : ℝ} (hlam : lam ≠ 0) (j : Fin 5) :
    Tendsto (fun Δx ↦ fluxCoeffs5 m lam Δx j) (𝓝[≠] 0) (𝓝 (fluxCoeffs5Limit m j)) :=
  scale_tendsto hlam (fluxCoeffs5_tendsto m j)
    (eventually_mem_nhdsWithin.mono fun _ hΔx ↦ congrFun (fluxCoeffs5_scale m hlam hΔx).symm j)
/-- Reduction of `gHat5 m lam Δx g x₀` to `gHat5Poly m Δx g x₀` as `lam → 0` for `Δx ≠ 0`. -/
theorem gHat5_tendsto_gHat5Poly (m : Fin 3) {Δx : ℝ} (hΔx : Δx ≠ 0) (g : ℝ → ℝ) (x₀ : ℝ) :
    Tendsto (fun lam ↦ gHat5 m lam Δx g x₀) (𝓝[≠] 0) (𝓝 (gHat5Poly m Δx g x₀)) := by
  simp only [gHat5_apply, gHat5Poly_apply]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ Tendsto.mul (scale_tendsto hΔx
    (fluxCoeffs5_tendsto m j) (eventually_mem_nhdsWithin.mono fun lam hlam ↦ by
      simpa [mul_comm] using congrFun (fluxCoeffs5_scale m hlam hΔx).symm j)) tendsto_const_nhds

end Papers.arxiv_2309_09926
