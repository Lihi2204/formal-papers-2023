module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CriticalAsymptoticsKernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivative Bounds & Asymptotics of `auxF` and `auxA` (`arXiv:2305.18155v2`)

Values at $t = 0$, global $(1 + t)$-decay bounds for derivatives, and 1st-order large-$t$
asymptotics for `auxF`, `auxA`, and `deriv (auxA d α)` used in the complex half-plane Laplace
and Fourier inversion proof of $T = T_c(d)$ asymptotics:

- `auxF_zero`, `auxA_zero`
- `exists_auxF_asymptotic_and_deriv`
- `exists_auxA_asymptotic_and_deriv2`
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

private lemma rpow_sub_asymptotic {φ : ℝ → ℝ} {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hbd : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ t : ℝ, 0 ≤ t → c₀ * (1 + t) ^ (-c) ≤ φ t ∧ φ t ≤ C₀ * (1 + t) ^ (-c))
    (hasymp : ∃ C₁ > 0, ∀ t : ℝ, 1 ≤ t → |φ t - L * t ^ (-c)| ≤ C₁ * t ^ (-c - 1)) (p : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |φ t ^ p - L ^ p * t ^ (-p * c)| ≤ C * t ^ (-p * c - 1) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hφ_bd⟩ := hbd
  obtain ⟨C₁, hC₁, hφ_as⟩ := hasymp
  let m : ℝ := min (c₀ * 2 ^ (-c)) L
  let M : ℝ := max C₀ L
  have hm0 : 0 < m := lt_min (by positivity) hL
  let K : ℝ := |p| * max (m ^ (p - 1)) (M ^ (p - 1))
  refine ⟨K * C₁ + 1, by positivity, fun t ht1 => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hu_lo : m ≤ t ^ c * φ t := by
    refine (min_le_left _ _).trans ?_
    have h1t : (2 * t) ^ (-c) ≤ (1 + t) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hc)
    calc c₀ * 2 ^ (-c) = t ^ c * (c₀ * (2 ^ (-c) * t ^ (-c))) := by
          rw [mul_comm (2 ^ (-c)) (t ^ (-c)),
            show t ^ c * (c₀ * (t ^ (-c) * 2 ^ (-c))) =
              c₀ * ((t ^ c * t ^ (-c)) * 2 ^ (-c)) by ring,
            ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = t ^ c * (c₀ * (2 * t) ^ (-c)) := by
          rw [Real.mul_rpow (by norm_num) ht0.le]
      _ ≤ t ^ c * (c₀ * (1 + t) ^ (-c)) := by gcongr
      _ ≤ t ^ c * φ t := mul_le_mul_of_nonneg_left (hφ_bd t ht0.le).1 (Real.rpow_nonneg ht0.le _)
  have hu_hi : t ^ c * φ t ≤ M := by
    refine le_trans ?_ (le_max_left _ _)
    have h1t : (1 + t) ^ (-c) ≤ t ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (neg_nonpos.mpr hc)
    calc t ^ c * φ t ≤ t ^ c * (C₀ * (1 + t) ^ (-c)) :=
          mul_le_mul_of_nonneg_left (hφ_bd t ht0.le).2 (Real.rpow_nonneg ht0.le _)
      _ ≤ t ^ c * (C₀ * t ^ (-c)) := by gcongr
      _ = C₀ := by rw [← mul_assoc, mul_comm (t ^ c) C₀, mul_assoc, ← Real.rpow_add ht0,
          add_neg_cancel, Real.rpow_zero, mul_one]
  have hu_mem : t ^ c * φ t ∈ Set.Icc m M := ⟨hu_lo, hu_hi⟩
  have hL_mem : L ∈ Set.Icc m M := ⟨min_le_right _ _, le_max_right _ _⟩
  have hmvt : ‖(t ^ c * φ t) ^ p - L ^ p‖ ≤ K * ‖t ^ c * φ t - L‖ :=
    (convex_Icc m M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => x ^ p) (f' := fun x : ℝ => p * x ^ (p - 1))
      (fun x (hx : x ∈ Set.Icc m M) => ((Real.hasDerivAt_rpow_const (p := p) (Or.inl
        (lt_of_lt_of_le hm0 hx.1).ne')).hasDerivWithinAt))
      (fun x (hx : x ∈ Set.Icc m M) => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm0 hx.1) _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
        by_cases hp1 : 0 ≤ p - 1
        · exact (Real.rpow_le_rpow (lt_of_lt_of_le hm0 hx.1).le hx.2 hp1).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hm0 hx.1 (by linarith)).trans (le_max_left _ _))
      hL_mem hu_mem
  have hu_diff : |t ^ c * φ t - L| ≤ C₁ * t⁻¹ := by
    have h1 : t ^ c * φ t - L = t ^ c * (φ t - L * t ^ (-c)) := by
      rw [mul_sub, ← mul_assoc, mul_comm (t ^ c) L, mul_assoc, ← Real.rpow_add ht0,
        add_neg_cancel, Real.rpow_zero, mul_one]
    rw [h1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 c)]
    calc t ^ c * |φ t - L * t ^ (-c)| ≤ t ^ c * (C₁ * t ^ (-c - 1)) := by
          gcongr; exact hφ_as t ht1
      _ = C₁ * (t ^ c * t ^ (-c - 1)) := by ring
      _ = C₁ * t⁻¹ := by
          rw [← Real.rpow_add ht0, show c + (-c - 1) = -1 by ring, Real.rpow_neg_one]
  have hpow_eq : φ t ^ p = t ^ (-p * c) * (t ^ c * φ t) ^ p := by
    have hφ0 : 0 < φ t := lt_of_lt_of_le (by positivity) (hφ_bd t ht0.le).1
    rw [Real.mul_rpow (Real.rpow_nonneg ht0.le _) hφ0.le, ← Real.rpow_mul ht0.le,
      ← mul_assoc, ← Real.rpow_add ht0, show -p * c + c * p = 0 by ring, Real.rpow_zero, one_mul]
  rw [hpow_eq, mul_comm (L ^ p), ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  simp only [Real.norm_eq_abs] at hmvt
  calc t ^ (-p * c) * |(t ^ c * φ t) ^ p - L ^ p|
      ≤ t ^ (-p * c) * (K * (C₁ * t⁻¹)) :=
        mul_le_mul_of_nonneg_left (hmvt.trans (mul_le_mul_of_nonneg_left hu_diff (by positivity)))
          (Real.rpow_nonneg ht0.le _)
    _ = K * C₁ * t ^ (-p * c - 1) := by
        rw [← Real.rpow_neg_one t, show t ^ (-p * c) * (K * (C₁ * t ^ (-1 : ℝ))) =
          K * C₁ * (t ^ (-p * c) * t ^ (-1 : ℝ)) by ring, ← Real.rpow_add ht0,
          show -p * c + -1 = -p * c - 1 by ring]
    _ ≤ (K * C₁ + 1) * t ^ (-p * c - 1) := by gcongr; linarith

private lemma mul_asymptotic {f₁ f₂ : ℝ → ℝ} {L₁ L₂ a₁ a₂ : ℝ}
    (h₁ : ∃ C₁ > 0, ∀ t : ℝ, 1 ≤ t → |f₁ t - L₁ * t ^ a₁| ≤ C₁ * t ^ (a₁ - 1))
    (h₂ : ∃ C₂ > 0, ∀ t : ℝ, 1 ≤ t → |f₂ t - L₂ * t ^ a₂| ≤ C₂ * t ^ (a₂ - 1)) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |f₁ t * f₂ t - (L₁ * L₂) * t ^ (a₁ + a₂)| ≤ C * t ^ (a₁ + a₂ - 1) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := h₁
  obtain ⟨C₂, hC₂, hf₂⟩ := h₂
  refine ⟨C₁ * (|L₂| + C₂) + |L₁| * C₂, by positivity, fun t ht1 => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hbd2 : |f₂ t| ≤ (|L₂| + C₂) * t ^ a₂ := by
    have hpow : C₂ * t ^ (a₂ - 1) ≤ C₂ * t ^ a₂ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) hC₂.le
    calc |f₂ t| = |(f₂ t - L₂ * t ^ a₂) + L₂ * t ^ a₂| := by ring_nf
      _ ≤ |f₂ t - L₂ * t ^ a₂| + |L₂ * t ^ a₂| := abs_add_le _ _
      _ ≤ C₂ * t ^ (a₂ - 1) + |L₂| * t ^ a₂ := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 a₂)]; gcongr; exact hf₂ t ht1
      _ ≤ C₂ * t ^ a₂ + |L₂| * t ^ a₂ := add_le_add hpow le_rfl
      _ = (|L₂| + C₂) * t ^ a₂ := by ring
  have hsplit : f₁ t * f₂ t - L₁ * L₂ * t ^ (a₁ + a₂) =
      (f₁ t - L₁ * t ^ a₁) * f₂ t + (L₁ * t ^ a₁) * (f₂ t - L₂ * t ^ a₂) := by
    rw [Real.rpow_add ht0]; ring
  rw [hsplit]
  calc |(f₁ t - L₁ * t ^ a₁) * f₂ t + (L₁ * t ^ a₁) * (f₂ t - L₂ * t ^ a₂)|
      ≤ |(f₁ t - L₁ * t ^ a₁) * f₂ t| + |(L₁ * t ^ a₁) * (f₂ t - L₂ * t ^ a₂)| := abs_add_le _ _
    _ = |f₁ t - L₁ * t ^ a₁| * |f₂ t| + |L₁| * t ^ a₁ * |f₂ t - L₂ * t ^ a₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 a₁)]
    _ ≤ (C₁ * t ^ (a₁ - 1)) * ((|L₂| + C₂) * t ^ a₂) +
        |L₁| * t ^ a₁ * (C₂ * t ^ (a₂ - 1)) := by
        gcongr
        · exact hf₁ t ht1
        · exact hf₂ t ht1
    _ = (C₁ * (|L₂| + C₂) + |L₁| * C₂) * t ^ (a₁ + a₂ - 1) := by
        have hp1 : t ^ (a₁ - 1) * t ^ a₂ = t ^ (a₁ + a₂ - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        have hp2 : t ^ a₁ * t ^ (a₂ - 1) = t ^ (a₁ + a₂ - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc (C₁ * t ^ (a₁ - 1)) * ((|L₂| + C₂) * t ^ a₂) +
              |L₁| * t ^ a₁ * (C₂ * t ^ (a₂ - 1))
            = C₁ * (|L₂| + C₂) * (t ^ (a₁ - 1) * t ^ a₂) +
              |L₁| * C₂ * (t ^ a₁ * t ^ (a₂ - 1)) := by ring
          _ = _ := by rw [hp1, hp2]; ring

private lemma b_rpow_upper_bound {p : ℝ} :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → betaLaplaceKernel (1 / 2) t ^ p ≤ C * (1 + t) ^ (-p / 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hbd⟩ := betaLaplaceKernel_bounds (c := 1 / 2) (by norm_num)
  by_cases hp : 0 ≤ p
  · refine ⟨C₁ ^ p, by positivity, fun t ht => ?_⟩
    have hbd2 := (hbd t ht).2
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at hbd2
    calc betaLaplaceKernel (1 / 2) t ^ p
        ≤ (C₁ * (1 + t) ^ (-1 / 2 : ℝ)) ^ p :=
          Real.rpow_le_rpow (betaLaplaceKernel_pos (by norm_num) t).le hbd2 hp
      _ = C₁ ^ p * (1 + t) ^ (-p / 2) := by
          rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (by linarith) _),
            ← Real.rpow_mul (by linarith)]; congr 2; ring
  · push Not at hp
    refine ⟨c₁ ^ p, by positivity, fun t ht => ?_⟩
    have hbd1 := (hbd t ht).1
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at hbd1
    calc betaLaplaceKernel (1 / 2) t ^ p
        ≤ (c₁ * (1 + t) ^ (-1 / 2 : ℝ)) ^ p :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbd1 hp.le
      _ = c₁ ^ p * (1 + t) ^ (-p / 2) := by
          rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg (by linarith) _),
            ← Real.rpow_mul (by linarith)]; congr 2; ring

/-- Value `auxF d 0 = 1`. -/
theorem auxF_zero (d : ℝ) : auxF d 0 = 1 := by
  rw [auxF_eq_betaLaplaceKernel, betaLaplaceKernel_zero (by norm_num), Real.one_rpow]

/-- Value `auxA d α 0 = 1` for `-1 < α`. -/
theorem auxA_zero (d : ℝ) {α : ℝ} (hα : -1 < α) : auxA d α 0 = 1 := by
  rw [auxA_eq_betaLaplaceKernel d hα, betaLaplaceKernel_zero (by norm_num),
    betaLaplaceKernel_zero (by linarith), Real.one_rpow, mul_one]

/-- Smoothness, derivative decay, and first-order large-`t` asymptotic of `auxF d`. -/
theorem exists_auxF_asymptotic_and_deriv {d : ℝ} (hd : 1 ≤ d) :
    ∃ f' : ℝ → ℝ, Continuous f' ∧ (∀ t : ℝ, HasDerivAt (auxF d) (f' t) t) ∧
      (∃ C > 0, ∀ t : ℝ, 0 ≤ t → |f' t| ≤ C * (1 + t) ^ (-d / 2 - 1)) ∧
      (∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |auxF d t - (8 * Real.pi) ^ (-d / 2) * t ^ (-d / 2)| ≤ C * t ^ (-d / 2 - 1)) := by
  let b := betaLaplaceKernel (1 / 2)
  let b₁ := betaLaplaceKernel (3 / 2)
  let f' : ℝ → ℝ := fun t => -4 * d * b t ^ (d - 1) * b₁ t
  have hb_cont : Continuous b := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_betaLaplaceKernel (by norm_num : (0 : ℝ) < 1 / 2) t).continuousAt
  have hb₁_cont : Continuous b₁ := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_betaLaplaceKernel (by norm_num : (0 : ℝ) < 3 / 2) t).continuousAt
  have hf'_cont : Continuous f' :=
    ((continuous_const.mul (hb_cont.rpow_const fun t =>
      Or.inl (betaLaplaceKernel_pos (by norm_num) t).ne')).mul hb₁_cont)
  have hderiv : ∀ t : ℝ, HasDerivAt (auxF d) (f' t) t := fun t => by
    rw [show auxF d = fun s => b s ^ d from funext (auxF_eq_betaLaplaceKernel d)]
    have hb_d := (hasDerivAt_betaLaplaceKernel (c := 1 / 2) (by norm_num) t).rpow_const
      (p := d) (Or.inl (betaLaplaceKernel_pos (by norm_num) t).ne')
    refine hb_d.congr_deriv ?_
    dsimp only [f', b₁]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show -(8 * (1 / 2 : ℝ) / (1 / 2 + 1 / 2)) = -4 by norm_num]; ring
  obtain ⟨Cd1, hCd1, hbd1⟩ := b_rpow_upper_bound (p := d - 1)
  obtain ⟨_, C3, _, hC3, hbd3⟩ := betaLaplaceKernel_bounds (c := 3 / 2) (by norm_num)
  have hf'_bd : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |f' t| ≤ C * (1 + t) ^ (-d / 2 - 1) := by
    refine ⟨4 * d * Cd1 * C3, by positivity, fun t ht => ?_⟩
    dsimp only [f']
    rw [show -4 * d * b t ^ (d - 1) * b₁ t = -(4 * d * b t ^ (d - 1) * b₁ t) by ring, abs_neg,
      abs_of_pos (mul_pos (mul_pos (by positivity : 0 < 4 * d)
        (Real.rpow_pos_of_pos (betaLaplaceKernel_pos (by norm_num) t) _))
        (betaLaplaceKernel_pos (by norm_num) t))]
    have hb1_le : b₁ t ≤ C3 * (1 + t) ^ (-3 / 2 : ℝ) := by
      simpa only [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num] using (hbd3 t ht).2
    calc 4 * d * b t ^ (d - 1) * b₁ t
        ≤ 4 * d * (Cd1 * (1 + t) ^ (-(d - 1) / 2)) * (C3 * (1 + t) ^ (-3 / 2 : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hbd1 t ht) (by positivity)) hb1_le
            (betaLaplaceKernel_pos (by norm_num) t).le (by positivity)
      _ = 4 * d * Cd1 * C3 * ((1 + t) ^ (-(d - 1) / 2) * (1 + t) ^ (-3 / 2 : ℝ)) := by ring
      _ = 4 * d * Cd1 * C3 * (1 + t) ^ (-d / 2 - 1) := by
          rw [← Real.rpow_add (by linarith)]; congr 2; ring
  have hasymp : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |auxF d t - (8 * Real.pi) ^ (-d / 2) * t ^ (-d / 2)| ≤ C * t ^ (-d / 2 - 1) := by
    obtain ⟨C, hC, h⟩ := rpow_sub_asymptotic (c := 1 / 2) (L := betaAsympConst (1 / 2))
      (by norm_num) (betaAsympConst_pos (by norm_num)) (betaLaplaceKernel_bounds (by norm_num))
      (betaLaplaceKernel_asymptotic (by norm_num)) d
    refine ⟨C, hC, fun t ht1 => ?_⟩
    have hpowL : betaAsympConst (1 / 2) ^ d = (8 * Real.pi) ^ (-d / 2) := by
      rw [betaAsympConst_one_half, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have ht_eq : -d * (1 / 2 : ℝ) = -d / 2 := by ring
    have h' := h t ht1
    rw [← auxF_eq_betaLaplaceKernel, hpowL, ht_eq] at h'
    exact h'
  exact ⟨f', hf'_cont, hderiv, hf'_bd, hasymp⟩

/-- Second-order smoothness, derivative bounds, and first-order asymptotics of `auxA d α` and
its first derivative. -/
theorem exists_auxA_asymptotic_and_deriv2 {d α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) :
    ∃ A' A'' : ℝ → ℝ, Continuous A' ∧ Continuous A'' ∧
      (∀ t : ℝ, HasDerivAt (auxA d α) (A' t) t) ∧ (∀ t : ℝ, HasDerivAt A' (A'' t) t) ∧
      (∃ C > 0, ∀ t : ℝ, 0 ≤ t → |A' t| ≤ C * (1 + t) ^ (-(d + α) / 2 - 1)) ∧
      (∃ C > 0, ∀ t : ℝ, 0 ≤ t → |A'' t| ≤ C * (1 + t) ^ (-(d + α) / 2 - 2)) ∧
      (∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |auxA d α t - ((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) *
          Real.Gamma ((2 + α) / 2)) * t ^ (-(d + α) / 2)| ≤ C * t ^ (-(d + α) / 2 - 1)) ∧
      (∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |A' t + ((d + α) / 2) * ((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) *
          Real.Gamma ((2 + α) / 2)) * t ^ (-(d + α) / 2 - 1)| ≤
          C * t ^ (-(d + α) / 2 - 2)) := by
  let c₂ : ℝ := (1 + α) / 2
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; linarith
  let b := betaLaplaceKernel (1 / 2)
  let b₁ := betaLaplaceKernel (3 / 2)
  let b₂ := betaLaplaceKernel (5 / 2)
  let k := betaLaplaceKernel c₂
  let k₁ := betaLaplaceKernel (c₂ + 1)
  let k₂ := betaLaplaceKernel (c₂ + 2)
  let m₁ : ℝ := -(8 * c₂ / (c₂ + 1 / 2))
  let m₂ : ℝ := -(8 * (c₂ + 1) / (c₂ + 3 / 2))
  have hm1_pos : 0 < |m₁| := abs_pos.mpr (by dsimp only [m₁]; exact neg_ne_zero.mpr (by positivity))
  have hm2_pos : 0 < |m₂| := abs_pos.mpr (by dsimp only [m₂]; exact neg_ne_zero.mpr (by positivity))
  let A' : ℝ → ℝ := fun t =>
    (d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * k t + b t ^ (d - 1) * (m₁ * k₁ t)
  let A'' : ℝ → ℝ := fun t =>
    (d - 1) * (d - 2) * b t ^ (d - 3) * (-4 * b₁ t) ^ 2 * k t +
      (d - 1) * b t ^ (d - 2) * (24 * b₂ t) * k t +
      2 * (d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * (m₁ * k₁ t) +
      b t ^ (d - 1) * (m₁ * m₂ * k₂ t)
  have hcont_j {c : ℝ} (hc : 0 < c) : Continuous (betaLaplaceKernel c) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_betaLaplaceKernel hc t).continuousAt
  have hb_cont := hcont_j (by norm_num : (0 : ℝ) < 1 / 2)
  have hb1_cont := hcont_j (by norm_num : (0 : ℝ) < 3 / 2)
  have hb2_cont := hcont_j (by norm_num : (0 : ℝ) < 5 / 2)
  have hk_cont := hcont_j hc₂
  have hk1_cont := hcont_j (by linarith : 0 < c₂ + 1)
  have hk2_cont := hcont_j (by linarith : 0 < c₂ + 2)
  have hpow_cont (p : ℝ) : Continuous (fun t => b t ^ p) :=
    hb_cont.rpow_const fun t => Or.inl (betaLaplaceKernel_pos (by norm_num) t).ne'
  have hA'_cont : Continuous A' :=
    ((((continuous_const.mul (hpow_cont (d - 2))).mul (continuous_const.mul hb1_cont)).mul
      hk_cont).add ((hpow_cont (d - 1)).mul (continuous_const.mul hk1_cont)))
  have hA''_cont : Continuous A'' :=
    (((((continuous_const.mul (hpow_cont (d - 3))).mul
      ((continuous_const.mul hb1_cont).pow 2)).mul hk_cont).add
      (((continuous_const.mul (hpow_cont (d - 2))).mul (continuous_const.mul hb2_cont)).mul
        hk_cont)).add
      (((continuous_const.mul (hpow_cont (d - 2))).mul (continuous_const.mul hb1_cont)).mul
        (continuous_const.mul hk1_cont))).add
      ((hpow_cont (d - 1)).mul (continuous_const.mul hk2_cont))
  have hb_deriv (t : ℝ) : HasDerivAt b (-4 * b₁ t) t := by
    have h := hasDerivAt_betaLaplaceKernel (c := 1 / 2) (by norm_num) t
    refine h.congr_deriv ?_
    dsimp only [b₁]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]; ring
  have hb1_deriv (t : ℝ) : HasDerivAt b₁ (-6 * b₂ t) t := by
    have h := hasDerivAt_betaLaplaceKernel (c := 3 / 2) (by norm_num) t
    refine h.congr_deriv ?_
    dsimp only [b₂]
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]; ring
  have hk_deriv (t : ℝ) : HasDerivAt k (m₁ * k₁ t) t :=
    hasDerivAt_betaLaplaceKernel hc₂ t
  have hk1_deriv (t : ℝ) : HasDerivAt k₁ (m₂ * k₂ t) t := by
    have h := hasDerivAt_betaLaplaceKernel (c := c₂ + 1) (by linarith) t
    refine h.congr_deriv ?_
    dsimp only [k₂, m₂]
    rw [show c₂ + 1 + 1 = c₂ + 2 by ring, show c₂ + 1 + 1 / 2 = c₂ + 3 / 2 by ring]
  have hpow_deriv (p t : ℝ) :
      HasDerivAt (fun s => b s ^ p) (p * b t ^ (p - 1) * (-4 * b₁ t)) t :=
    (((hb_deriv t).rpow_const (p := p)
      (Or.inl (betaLaplaceKernel_pos (by norm_num) t).ne')).congr_deriv (by ring))
  have hderiv1 : ∀ t : ℝ, HasDerivAt (auxA d α) (A' t) t := fun t => by
    rw [show auxA d α = fun s => b s ^ (d - 1) * k s from
      funext (auxA_eq_betaLaplaceKernel d hα1)]
    exact ((hpow_deriv (d - 1) t).mul (hk_deriv t)).congr_deriv (by dsimp only [A']; ring)
  have hderiv2 : ∀ t : ℝ, HasDerivAt A' (A'' t) t := fun t => by
    have h1 := (((((hpow_deriv (d - 2) t).const_mul (d - 1)).mul
      ((hb1_deriv t).const_mul (-4))).mul (hk_deriv t))).add
      ((hpow_deriv (d - 1) t).mul ((hk1_deriv t).const_mul m₁))
    refine h1.congr_deriv ?_
    dsimp only [A'']
    simp only [Pi.mul_apply]
    rw [show d - 2 - 1 = d - 3 by ring, show d - 1 - 1 = d - 2 by ring]
    ring
  obtain ⟨Cd1, hCd1, hbd1⟩ := b_rpow_upper_bound (p := d - 1)
  obtain ⟨Cd2, hCd2, hbd2⟩ := b_rpow_upper_bound (p := d - 2)
  obtain ⟨Cd3, hCd3, hbd3⟩ := b_rpow_upper_bound (p := d - 3)
  obtain ⟨_, Cb1, _, hCb1, hbb1⟩ := betaLaplaceKernel_bounds (c := 3 / 2) (by norm_num)
  obtain ⟨_, Cb2, _, hCb2, hbb2⟩ := betaLaplaceKernel_bounds (c := 5 / 2) (by norm_num)
  obtain ⟨_, Ck, _, hCk, hbk⟩ := betaLaplaceKernel_bounds hc₂
  obtain ⟨_, Ck1, _, hCk1, hbk1⟩ := betaLaplaceKernel_bounds (by linarith : 0 < c₂ + 1)
  obtain ⟨_, Ck2, _, hCk2, hbk2⟩ := betaLaplaceKernel_bounds (by linarith : 0 < c₂ + 2)
  have hpos_j {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 ≤ betaLaplaceKernel c t :=
    (betaLaplaceKernel_pos hc t).le
  have hA'_bd : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |A' t| ≤ C * (1 + t) ^ (-(d + α) / 2 - 1) := by
    let C := |d - 1| * Cd2 * (4 * Cb1) * Ck + Cd1 * (|m₁| * Ck1)
    refine ⟨C, by positivity, fun t ht => ?_⟩
    have h1t : 0 < 1 + t := by linarith
    have hp1 : (1 + t) ^ (-(d - 2) / 2) * (1 + t) ^ (-3 / 2 : ℝ) * (1 + t) ^ (-c₂) =
        (1 + t) ^ (-(d + α) / 2 - 1) := by
      rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]; congr 1; dsimp only [c₂]; ring
    have hp2 : (1 + t) ^ (-(d - 1) / 2) * (1 + t) ^ (-(c₂ + 1)) =
        (1 + t) ^ (-(d + α) / 2 - 1) := by
      rw [← Real.rpow_add h1t]; congr 1; dsimp only [c₂]; ring
    have ha1 : |(d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * k t| =
        |d - 1| * b t ^ (d - 2) * (4 * b₁ t) * k t := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (Real.rpow_nonneg (hpos_j (by norm_num) t) _),
        abs_of_nonneg (hpos_j (by norm_num) t), abs_of_nonneg (hpos_j hc₂ t)]
    have ha2 : |b t ^ (d - 1) * (m₁ * k₁ t)| = b t ^ (d - 1) * (|m₁| * k₁ t) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hpos_j (by norm_num) t) _),
        abs_of_nonneg (hpos_j (by linarith : 0 < c₂ + 1) t)]
    dsimp only [A']
    refine (abs_add_le _ _).trans ?_
    rw [ha1, ha2]
    have hb1_le : b₁ t ≤ Cb1 * (1 + t) ^ (-3 / 2 : ℝ) := by
      simpa only [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num] using (hbb1 t ht).2
    have h4b1_le : 4 * b₁ t ≤ 4 * (Cb1 * (1 + t) ^ (-3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb1_le (by norm_num)
    calc |d - 1| * b t ^ (d - 2) * (4 * b₁ t) * k t + b t ^ (d - 1) * (|m₁| * k₁ t)
        ≤ |d - 1| * (Cd2 * (1 + t) ^ (-(d - 2) / 2)) * (4 * (Cb1 * (1 + t) ^ (-3 / 2 : ℝ))) *
            (Ck * (1 + t) ^ (-c₂)) +
          (Cd1 * (1 + t) ^ (-(d - 1) / 2)) * (|m₁| * (Ck1 * (1 + t) ^ (-(c₂ + 1)))) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hbd2 t ht) (abs_nonneg _))
              h4b1_le (mul_nonneg (by norm_num) (hpos_j (by norm_num) t)) (by positivity))
              (hbk t ht).2 (hpos_j hc₂ t) (by positivity)
          · refine mul_le_mul (hbd1 t ht)
              (mul_le_mul_of_nonneg_left (hbk1 t ht).2 (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (hpos_j (by linarith) t)) (by positivity)
      _ = |d - 1| * Cd2 * (4 * Cb1) * Ck *
            ((1 + t) ^ (-(d - 2) / 2) * (1 + t) ^ (-3 / 2 : ℝ) * (1 + t) ^ (-c₂)) +
          Cd1 * (|m₁| * Ck1) * ((1 + t) ^ (-(d - 1) / 2) * (1 + t) ^ (-(c₂ + 1))) := by ring
      _ = C * (1 + t) ^ (-(d + α) / 2 - 1) := by rw [hp1, hp2]; dsimp only [C]; ring
  have hA''_bd : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |A'' t| ≤ C * (1 + t) ^ (-(d + α) / 2 - 2) := by
    let C := |d - 1| * |d - 2| * Cd3 * (16 * Cb1 ^ 2) * Ck +
      |d - 1| * Cd2 * (24 * Cb2) * Ck +
      2 * |d - 1| * Cd2 * (4 * Cb1) * (|m₁| * Ck1) +
      Cd1 * (|m₁| * |m₂| * Ck2)
    refine ⟨C, by positivity, fun t ht => ?_⟩
    have h1t : 0 < 1 + t := by linarith
    have hp1 : (1 + t) ^ (-(d - 3) / 2) * (1 + t) ^ (-3 : ℝ) * (1 + t) ^ (-c₂) =
        (1 + t) ^ (-(d + α) / 2 - 2) := by
      rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]; congr 1; dsimp only [c₂]; ring
    have hp2 : (1 + t) ^ (-(d - 2) / 2) * (1 + t) ^ (-5 / 2 : ℝ) * (1 + t) ^ (-c₂) =
        (1 + t) ^ (-(d + α) / 2 - 2) := by
      rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]; congr 1; dsimp only [c₂]; ring
    have hp3 : (1 + t) ^ (-(d - 2) / 2) * (1 + t) ^ (-3 / 2 : ℝ) * (1 + t) ^ (-(c₂ + 1)) =
        (1 + t) ^ (-(d + α) / 2 - 2) := by
      rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]; congr 1; dsimp only [c₂]; ring
    have hp4 : (1 + t) ^ (-(d - 1) / 2) * (1 + t) ^ (-(c₂ + 2)) =
        (1 + t) ^ (-(d + α) / 2 - 2) := by
      rw [← Real.rpow_add h1t]; congr 1; dsimp only [c₂]; ring
    have hb1_le : b₁ t ≤ Cb1 * (1 + t) ^ (-3 / 2 : ℝ) := by
      simpa only [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num] using (hbb1 t ht).2
    have hb2_le : b₂ t ≤ Cb2 * (1 + t) ^ (-5 / 2 : ℝ) := by
      simpa only [show (-5 / 2 : ℝ) = -(5 / 2) by norm_num] using (hbb2 t ht).2
    have hb1_sq : (-4 * b₁ t) ^ 2 ≤ 16 * Cb1 ^ 2 * (1 + t) ^ (-3 : ℝ) := by
      calc (-4 * b₁ t) ^ 2 = 16 * b₁ t ^ 2 := by ring
        _ ≤ 16 * (Cb1 * (1 + t) ^ (-3 / 2 : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos_j (by norm_num) t) hb1_le 2)
              (by norm_num)
        _ = 16 * Cb1 ^ 2 * ((1 + t) ^ (-3 / 2 : ℝ)) ^ 2 := by ring
        _ = 16 * Cb1 ^ 2 * (1 + t) ^ (-3 : ℝ) := by
            rw [← Real.rpow_natCast ((1 + t) ^ (-3 / 2 : ℝ)) 2,
              ← Real.rpow_mul h1t.le]; norm_num
    have ha1 : |(d - 1) * (d - 2) * b t ^ (d - 3) * (-4 * b₁ t) ^ 2 * k t| =
        |d - 1| * |d - 2| * b t ^ (d - 3) * (-4 * b₁ t) ^ 2 * k t := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hpos_j (by norm_num) t) _),
        abs_of_nonneg (sq_nonneg (-4 * b₁ t)), abs_of_nonneg (hpos_j hc₂ t)]
    have ha2 : |(d - 1) * b t ^ (d - 2) * (24 * b₂ t) * k t| =
        |d - 1| * b t ^ (d - 2) * (24 * b₂ t) * k t := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_nonneg (Real.rpow_nonneg (hpos_j (by norm_num) t) _),
        abs_of_nonneg (hpos_j (by norm_num) t), abs_of_nonneg (hpos_j hc₂ t)]
    have ha3 : |2 * (d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * (m₁ * k₁ t)| =
        2 * |d - 1| * b t ^ (d - 2) * (4 * b₁ t) * (|m₁| * k₁ t) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (Real.rpow_nonneg (hpos_j (by norm_num) t) _),
        abs_of_nonneg (hpos_j (by norm_num) t),
        abs_of_nonneg (hpos_j (by linarith : 0 < c₂ + 1) t)]
    have ha4 : |b t ^ (d - 1) * (m₁ * m₂ * k₂ t)| =
        b t ^ (d - 1) * (|m₁| * |m₂| * k₂ t) := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hpos_j (by norm_num) t) _),
        abs_of_nonneg (hpos_j (by linarith : 0 < c₂ + 2) t)]
    let t1 := (d - 1) * (d - 2) * b t ^ (d - 3) * (-4 * b₁ t) ^ 2 * k t
    let t2 := (d - 1) * b t ^ (d - 2) * (24 * b₂ t) * k t
    let t3 := 2 * (d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * (m₁ * k₁ t)
    let t4 := b t ^ (d - 1) * (m₁ * m₂ * k₂ t)
    have htri : |A'' t| ≤ |t1| + |t2| + |t3| + |t4| := by
      dsimp only [A'']
      calc |t1 + t2 + t3 + t4|
          ≤ |t1 + t2 + t3| + |t4| := abs_add_le (t1 + t2 + t3) t4
        _ ≤ (|t1 + t2| + |t3|) + |t4| := add_le_add (abs_add_le (t1 + t2) t3) le_rfl
        _ ≤ ((|t1| + |t2|) + |t3|) + |t4| :=
            add_le_add (add_le_add (abs_add_le t1 t2) le_rfl) le_rfl
    refine htri.trans ?_
    dsimp only [t1, t2, t3, t4]
    rw [ha1, ha2, ha3, ha4]
    calc |d - 1| * |d - 2| * b t ^ (d - 3) * (-4 * b₁ t) ^ 2 * k t +
          |d - 1| * b t ^ (d - 2) * (24 * b₂ t) * k t +
          2 * |d - 1| * b t ^ (d - 2) * (4 * b₁ t) * (|m₁| * k₁ t) +
          b t ^ (d - 1) * (|m₁| * |m₂| * k₂ t)
        ≤ |d - 1| * |d - 2| * (Cd3 * (1 + t) ^ (-(d - 3) / 2)) *
            (16 * Cb1 ^ 2 * (1 + t) ^ (-3 : ℝ)) * (Ck * (1 + t) ^ (-c₂)) +
          |d - 1| * (Cd2 * (1 + t) ^ (-(d - 2) / 2)) *
            (24 * (Cb2 * (1 + t) ^ (-5 / 2 : ℝ))) * (Ck * (1 + t) ^ (-c₂)) +
          2 * |d - 1| * (Cd2 * (1 + t) ^ (-(d - 2) / 2)) *
            (4 * (Cb1 * (1 + t) ^ (-3 / 2 : ℝ))) * (|m₁| * (Ck1 * (1 + t) ^ (-(c₂ + 1)))) +
          (Cd1 * (1 + t) ^ (-(d - 1) / 2)) * (|m₁| * |m₂| * (Ck2 * (1 + t) ^ (-(c₂ + 2)))) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hbd3 t ht) (by positivity))
              hb1_sq (sq_nonneg _) (by positivity)) (hbk t ht).2 (hpos_j hc₂ t) (by positivity)
          · refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hbd2 t ht) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb2_le (by norm_num))
              (mul_nonneg (by norm_num) (hpos_j (by norm_num) t)) (by positivity))
              (hbk t ht).2 (hpos_j hc₂ t) (by positivity)
          · refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hbd2 t ht) (by positivity))
              (mul_le_mul_of_nonneg_left hb1_le (by norm_num))
              (mul_nonneg (by norm_num) (hpos_j (by norm_num) t)) (by positivity))
              (mul_le_mul_of_nonneg_left (hbk1 t ht).2 (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (hpos_j (by linarith) t)) (by positivity)
          · refine mul_le_mul (hbd1 t ht)
              (mul_le_mul_of_nonneg_left (hbk2 t ht).2 (by positivity))
              (mul_nonneg (by positivity) (hpos_j (by linarith) t)) (by positivity)
      _ = |d - 1| * |d - 2| * Cd3 * (16 * Cb1 ^ 2) * Ck *
            ((1 + t) ^ (-(d - 3) / 2) * (1 + t) ^ (-3 : ℝ) * (1 + t) ^ (-c₂)) +
          |d - 1| * Cd2 * (24 * Cb2) * Ck *
            ((1 + t) ^ (-(d - 2) / 2) * (1 + t) ^ (-5 / 2 : ℝ) * (1 + t) ^ (-c₂)) +
          2 * |d - 1| * Cd2 * (4 * Cb1) * (|m₁| * Ck1) *
            ((1 + t) ^ (-(d - 2) / 2) * (1 + t) ^ (-3 / 2 : ℝ) * (1 + t) ^ (-(c₂ + 1))) +
          Cd1 * (|m₁| * |m₂| * Ck2) *
            ((1 + t) ^ (-(d - 1) / 2) * (1 + t) ^ (-(c₂ + 2))) := by ring
      _ = C * (1 + t) ^ (-(d + α) / 2 - 2) := by
          rw [hp1, hp2, hp3, hp4]; dsimp only [C]; ring
  let L_b := betaAsympConst (1 / 2)
  let L_k := betaAsympConst c₂
  let L_A := (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2)
  have hL_eq : L_b ^ (d - 1) * L_k = L_A := by
    dsimp only [L_b, L_k, L_A]
    rw [betaAsympConst_one_half, ← Real.rpow_mul (by positivity),
      show (-1 / 2 : ℝ) * (d - 1) = -(d - 1) / 2 by ring, betaAsympConst_def,
      show c₂ + 1 / 2 = (2 + α) / 2 by dsimp only [c₂]; ring,
      Real.mul_rpow (by norm_num) Real.pi_pos.le,
      Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.sqrt_eq_rpow]
    calc ((8 : ℝ) ^ (-(d - 1) / 2) * Real.pi ^ (-(d - 1) / 2)) *
          (Real.Gamma ((2 + α) / 2) / (Real.pi ^ (1 / 2 : ℝ) * 8 ^ c₂))
        = (8 ^ (-(d - 1) / 2) * (8 ^ c₂)⁻¹) *
            (Real.pi ^ (-(d - 1) / 2) * (Real.pi ^ (1 / 2 : ℝ))⁻¹) *
            Real.Gamma ((2 + α) / 2) := by ring
      _ = 8 ^ (-(d + α) / 2) * (Real.pi ^ (-(d + α) / 2) * Real.pi ^ (α / 2)) *
            Real.Gamma ((2 + α) / 2) := by
          rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos,
            ← Real.rpow_add Real.pi_pos,
            show -(d - 1) / 2 + -c₂ = -(d + α) / 2 by dsimp only [c₂]; ring,
            show -(d - 1) / 2 + -(1 / 2 : ℝ) = -(d + α) / 2 + α / 2 by ring]
      _ = _ := by ring
  have hbd1_as := rpow_sub_asymptotic (c := 1 / 2) (L := L_b) (by norm_num)
    (betaAsympConst_pos (by norm_num)) (betaLaplaceKernel_bounds (by norm_num))
    (betaLaplaceKernel_asymptotic (by norm_num)) (d - 1)
  have hbd2_as := rpow_sub_asymptotic (c := 1 / 2) (L := L_b) (by norm_num)
    (betaAsympConst_pos (by norm_num)) (betaLaplaceKernel_bounds (by norm_num))
    (betaLaplaceKernel_asymptotic (by norm_num)) (d - 2)
  have hk_as := betaLaplaceKernel_asymptotic hc₂
  have hA_as : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |auxA d α t - L_A * t ^ (-(d + α) / 2)| ≤ C * t ^ (-(d + α) / 2 - 1) := by
    obtain ⟨C, hC, h⟩ := mul_asymptotic hbd1_as hk_as
    refine ⟨C, hC, fun t ht1 => ?_⟩
    have h' := h t ht1
    have hexp : -(d - 1) * (1 / 2 : ℝ) + -c₂ = -(d + α) / 2 := by dsimp only [c₂]; ring
    rw [← auxA_eq_betaLaplaceKernel d hα1, hL_eq, hexp] at h'
    exact h'
  have hA'_as : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |A' t + ((d + α) / 2) * L_A * t ^ (-(d + α) / 2 - 1)| ≤ C * t ^ (-(d + α) / 2 - 2) := by
    have hb1_as : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |-4 * b₁ t - (-(1 / 2 : ℝ) * L_b) * t ^ (-3 / 2 : ℝ)| ≤ C * t ^ (-3 / 2 - 1 : ℝ) := by
      obtain ⟨C, hC, h⟩ := betaLaplaceKernel_asymptotic (c := 3 / 2) (by norm_num)
      refine ⟨4 * C, by positivity, fun t ht1 => ?_⟩
      have hL32 : -4 * betaAsympConst (3 / 2) = -(1 / 2 : ℝ) * L_b := by
        dsimp only [L_b]; rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          betaAsympConst_add_one (by norm_num)]; ring
      rw [← hL32, show -4 * b₁ t - -4 * betaAsympConst (3 / 2) * t ^ (-3 / 2 : ℝ) =
        -4 * (b₁ t - betaAsympConst (3 / 2) * t ^ (-3 / 2 : ℝ)) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |b₁ t - betaAsympConst (3 / 2) * t ^ (-3 / 2 : ℝ)|
          ≤ 4 * (C * t ^ (-(3 / 2 : ℝ) - 1)) := by
            rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
            exact mul_le_mul_of_nonneg_left (h t ht1) (by norm_num)
        _ = 4 * C * t ^ (-3 / 2 - 1 : ℝ) := by
            rw [show -(3 / 2 : ℝ) - 1 = (-3 / 2 - 1 : ℝ) by norm_num]; ring
    have hk1_as : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |m₁ * k₁ t - (-c₂ * L_k) * t ^ (-(c₂ + 1))| ≤ C * t ^ (-(c₂ + 1) - 1) := by
      obtain ⟨C, hC, h⟩ := betaLaplaceKernel_asymptotic (by linarith : 0 < c₂ + 1)
      refine ⟨|m₁| * C + 1, by positivity, fun t ht1 => ?_⟩
      have hLk1 : m₁ * betaAsympConst (c₂ + 1) = -c₂ * L_k := by
        dsimp only [L_k, m₁]; rw [betaAsympConst_add_one hc₂]
        have hnz : c₂ + 1 / 2 ≠ 0 := by linarith
        field_simp [hnz]
      rw [← hLk1, show m₁ * k₁ t - m₁ * betaAsympConst (c₂ + 1) * t ^ (-(c₂ + 1)) =
        m₁ * (k₁ t - betaAsympConst (c₂ + 1) * t ^ (-(c₂ + 1))) by ring, abs_mul]
      have hle1 : |m₁| * (C * t ^ (-(c₂ + 1) - 1)) ≤ (|m₁| * C + 1) * t ^ (-(c₂ + 1) - 1) := by
        have htp : 0 ≤ t ^ (-(c₂ + 1) - 1) := Real.rpow_nonneg (by linarith) _
        nlinarith
      exact (mul_le_mul_of_nonneg_left (h t ht1) (abs_nonneg _)).trans hle1
    have ht1_as : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |(d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * k t -
          ((d - 1) * (-(1 / 2 : ℝ)) * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)| ≤
          C * t ^ (-(d + α) / 2 - 2) := by
      obtain ⟨C, hC, h⟩ := mul_asymptotic (mul_asymptotic hbd2_as hb1_as) hk_as
      refine ⟨|d - 1| * C + 1, by positivity, fun t ht1 => ?_⟩
      have hexp : -(d - 2) * (1 / 2 : ℝ) + (-3 / 2 : ℝ) + -c₂ = -(d + α) / 2 - 1 := by
        dsimp only [c₂]; ring
      have hLbd : L_b ^ (d - 2) * (-(1 / 2 : ℝ) * L_b) * L_k =
          -(1 / 2 : ℝ) * L_b ^ (d - 1) * L_k := by
        have hLb : L_b ^ (d - 2) * L_b = L_b ^ (d - 1) := by
          rw [← Real.rpow_add_one (betaAsympConst_pos (by norm_num)).ne',
            show d - 2 + 1 = d - 1 by ring]
        linear_combination -(1 / 2 : ℝ) * L_k * hLb
      have hsub := h t ht1
      rw [hexp, hLbd, show -(d + α) / 2 - 1 - 1 = -(d + α) / 2 - 2 by ring] at hsub
      have hmul : |d - 1| * |b t ^ (d - 2) * (-4 * b₁ t) * k t -
          (-(1 / 2 : ℝ) * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)| ≤
          |d - 1| * (C * t ^ (-(d + α) / 2 - 2)) :=
        mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      have hpad : |d - 1| * (C * t ^ (-(d + α) / 2 - 2)) ≤
          (|d - 1| * C + 1) * t ^ (-(d + α) / 2 - 2) := by
        have htp : 0 ≤ t ^ (-(d + α) / 2 - 2) := Real.rpow_nonneg (by linarith) _
        nlinarith
      calc |(d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * k t -
            ((d - 1) * (-(1 / 2 : ℝ)) * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)|
          = |d - 1| * |b t ^ (d - 2) * (-4 * b₁ t) * k t -
            (-(1 / 2 : ℝ) * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ |d - 1| * (C * t ^ (-(d + α) / 2 - 2)) := hmul
        _ ≤ (|d - 1| * C + 1) * t ^ (-(d + α) / 2 - 2) := hpad
    have ht2_as : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |b t ^ (d - 1) * (m₁ * k₁ t) - (-c₂ * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)| ≤
          C * t ^ (-(d + α) / 2 - 2) := by
      obtain ⟨C, hC, h⟩ := mul_asymptotic hbd1_as hk1_as
      refine ⟨C, hC, fun t ht1 => ?_⟩
      have h' := h t ht1
      rw [show -(d - 1) * (1 / 2 : ℝ) + -(c₂ + 1) = -(d + α) / 2 - 1 by dsimp only [c₂]; ring,
        show -(d + α) / 2 - 1 - 1 = -(d + α) / 2 - 2 by ring,
        show L_b ^ (d - 1) * (-c₂ * L_k) = -c₂ * L_b ^ (d - 1) * L_k by ring] at h'
      exact h'
    obtain ⟨C1, hC1, ht1⟩ := ht1_as
    obtain ⟨C2, hC2, ht2⟩ := ht2_as
    refine ⟨C1 + C2, by positivity, fun t ht1_t => ?_⟩
    have hcoeff : -(((d + α) / 2) * L_A) =
        ((d - 1) * (-(1 / 2 : ℝ)) * L_b ^ (d - 1) * L_k) + (-c₂ * L_b ^ (d - 1) * L_k) := by
      rw [← hL_eq]; dsimp only [c₂]; ring
    have heq : A' t + (d + α) / 2 * L_A * t ^ (-(d + α) / 2 - 1) =
        ((d - 1) * b t ^ (d - 2) * (-4 * b₁ t) * k t -
          ((d - 1) * (-(1 / 2 : ℝ)) * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)) +
        (b t ^ (d - 1) * (m₁ * k₁ t) - (-c₂ * L_b ^ (d - 1) * L_k) * t ^ (-(d + α) / 2 - 1)) := by
      dsimp only [A']; linear_combination -(t ^ (-(d + α) / 2 - 1)) * hcoeff
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add (ht1 t ht1_t) (ht2 t ht1_t)).trans_eq (by ring))
  exact ⟨A', A'', hA'_cont, hA''_cont, hderiv1, hderiv2, hA'_bd, hA''_bd, hA_as, hA'_as⟩

end Papers.arxiv_2305_18155

end
