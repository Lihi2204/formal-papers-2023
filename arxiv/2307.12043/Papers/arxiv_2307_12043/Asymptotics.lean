module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "Euler and the
   Duplication Formula for the Gamma-Function", arXiv:2307.12043 (v1),
   https://arxiv.org/abs/2307.12043v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2307_12043.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Euler--Maclaurin Asymptotics and Constant Relations

Proofs of the asymptotic expansions of $\Gamma_E(x)$, $\Delta(x)$, and $\Theta(x)$ as
$x \to \infty$ (Section 1 and Section 2.2 of `arXiv:2307.12043v1`), followed by Euler's
derivation of the algebraic relations $A = B C / \sqrt{e}$ and $B = C k \sqrt{e}$
(Section 2.3).

## Main declarations

- `Papers.arxiv_2307_12043.gammaEuler_natCast_isEquivalent`, `gammaEuler_isEquivalent`:
  asymptotic expansion $\Gamma_E(x) \sim A e^{-x} (a - b + bx)^{a/b + x - 1/2}$ along
  $n \in \mathbb{N}$ and $x \in \mathbb{R}$.
- `Papers.arxiv_2307_12043.deltaEuler_natCast_isEquivalent`, `deltaEuler_isEquivalent`:
  asymptotic expansion $\Delta(x) \sim B e^{-x} (a - 2b + 2bx)^{a/(2b) + x - 1/2}$.
- `Papers.arxiv_2307_12043.thetaEuler_natCast_isEquivalent`, `thetaEuler_isEquivalent`:
  asymptotic expansion $\Theta(x) \sim C e^{-x} (a - b + 2bx)^{a/(2b) + x}$.
- `Papers.arxiv_2307_12043.constA_eq_constB_mul_constC_div_sqrt_exp`:
  Euler's first relation $A = \frac{B \cdot C}{\sqrt{e}}$.
- `Papers.arxiv_2307_12043.constB_eq_constC_mul_constK_mul_sqrt_exp`:
  Euler's second relation $B = C \cdot k \cdot \sqrt{e}$ with $k = \Delta(1/2)$.

## Source correspondence

- `gammaEuler_natCast_isEquivalent`, `gammaEuler_isEquivalent`: Section 1, unnumbered
  asymptotic display preceding `eq: Constant A`.
- `deltaEuler_natCast_isEquivalent`, `deltaEuler_isEquivalent`,
  `thetaEuler_natCast_isEquivalent`, `thetaEuler_isEquivalent`: Section 2.2, `eq: Delta`.
- `constA_eq_constB_mul_constC_div_sqrt_exp`: Section 2.3, `eq: Relation among the Constants A`.
- `constB_eq_constC_mul_constK_mul_sqrt_exp`: Section 2.3, `eq: Relation among the Constants B`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12043

open Asymptotics Filter Topology

/-! ### Elementary limit helpers -/

private lemma tendsto_one_add_div_rpow_add_const (c d : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 + c / x) ^ (x + d)) atTop (𝓝 (Real.exp c)) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + c / x) ^ x) atTop (𝓝 (Real.exp c)) :=
    Real.tendsto_one_add_div_rpow_exp c
  have hbase : Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
  have h2 : Tendsto (fun x : ℝ ↦ (1 + c / x) ^ d) atTop (𝓝 ((1 : ℝ) ^ d)) :=
    hbase.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  have hprod : Tendsto (fun x : ℝ ↦ (1 + c / x) ^ x * (1 + c / x) ^ d) atTop
      (𝓝 (Real.exp c * 1)) := h1.mul h2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (|c| + 1)] with x hx
  have hx0 : 0 < x := by linarith [abs_nonneg c]
  have hpos : 0 < 1 + c / x := by
    rw [div_eq_mul_inv]
    have habs : |c * x⁻¹| < 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hx0)]
      have h1' : |c| < x := by linarith
      calc
        |c| * x⁻¹ < x * x⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hx0.ne'
    linarith [(abs_lt.mp habs).1]
  rw [← Real.rpow_add hpos]

private lemma tendsto_affine_rpow_div {b : ℝ} (hb : 0 < b) (p q : ℝ) :
    Tendsto (fun x : ℝ ↦
      (p + b * x) ^ (x + q) / (b ^ (x + q) * x ^ (x + q) * Real.exp (p / b)))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 + (p / b) / x) ^ (x + q) / Real.exp (p / b))
      atTop (𝓝 1) := by
    simpa [div_self (Real.exp_ne_zero (p / b))] using
      (tendsto_one_add_div_rpow_add_const (p / b) q).div_const (Real.exp (p / b))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (|p| / b + 1))] with x hx
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxp : |p| / b < x := by
    have := lt_of_le_of_lt (le_max_right _ _) hx
    linarith
  have hp_pos : 0 < p + b * x := by
    have hbx : |p| < b * x := by
      have := (div_lt_iff₀ hb).mp hxp
      linarith
    linarith [(abs_le.mp (le_refl |p|)).1]
  have h1_pos : 0 < 1 + (p / b) / x := by
    have heq : 1 + (p / b) / x = (p + b * x) / (b * x) := by
      field_simp [hb.ne', hx0.ne']
      ring
    rw [heq]
    exact div_pos hp_pos (mul_pos hb hx0)
  have hsplit : p + b * x = (b * x) * (1 + (p / b) / x) := by
    field_simp [hb.ne', hx0.ne']
    ring
  rw [hsplit, Real.mul_rpow (mul_nonneg hb.le hx0.le) h1_pos.le,
    Real.mul_rpow hb.le hx0.le]
  have hne1 : b ^ (x + q) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hne2 : x ^ (x + q) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hexp : Real.exp (p / b) ≠ 0 := Real.exp_ne_zero _
  field_simp [hne1, hne2, hexp]

/-! ### Stirling asymptotics for $\Gamma(x + s)$ -/

private lemma gamma_natCast_add_isEquivalent (s : ℝ) :
    (fun n : ℕ ↦ Real.Gamma (n + s)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.pi) * Real.exp (-n) * (n : ℝ) ^ ((n : ℝ) + s - 1 / 2) := by
  have h1 : (fun n : ℕ ↦ Real.Gamma (n + s)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * (Nat.factorial n : ℝ) := by
    simpa [add_assoc, add_sub_cancel] using Real.isEquivalent_Gamma_natCast_add_one_add (s - 1)
  have h2 : (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * (Nat.factorial n : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * (Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n) :=
    IsEquivalent.refl.mul Stirling.factorial_isEquivalent_stirling
  refine (h1.trans h2).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt : Real.sqrt (2 * (n : ℝ) * Real.pi) =
      Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hmul : 2 * (n : ℝ) * Real.pi = (2 * Real.pi) * (n : ℝ) := by ring
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (n : ℝ)]
  have hpow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ (n : ℝ) * Real.exp (-n) := by
    rw [div_pow, ← Real.rpow_natCast (n : ℝ) n, ← Real.exp_nat_mul, mul_one, Real.exp_neg,
      div_eq_mul_inv]
  rw [hsqrt, hpow]
  have hexp_sum :
      (n : ℝ) ^ (s - 1) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (n : ℝ) =
        (n : ℝ) ^ ((n : ℝ) + s - 1 / 2) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  calc
    (n : ℝ) ^ (s - 1) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 2) *
        ((n : ℝ) ^ (n : ℝ) * Real.exp (-n)))
        = Real.sqrt (2 * Real.pi) * Real.exp (-n) *
            ((n : ℝ) ^ (s - 1) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (n : ℝ)) := by ring
    _ = Real.sqrt (2 * Real.pi) * Real.exp (-n) * (n : ℝ) ^ ((n : ℝ) + s - 1 / 2) := by
      rw [hexp_sum]

private lemma gamma_shift_rpow_ratio_bounds {y θ : ℝ} (hy : 2 ≤ y)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (y - 1) / y ≤ Real.Gamma (y + θ) / (Real.Gamma y * y ^ θ) ∧
      Real.Gamma (y + θ) / (Real.Gamma y * y ^ θ) ≤ 1 := by
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y - 1 := by linarith
  have hgam_pos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy_pos
  have hgam1_pos : 0 < Real.Gamma (y - 1) := Real.Gamma_pos_of_pos hy1_pos
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [add_zero, Real.rpow_zero, mul_one, div_self hgam_pos.ne']
    refine ⟨?_, le_rfl⟩
    rw [div_le_one hy_pos]
    linarith
  · have hgam_θ_pos : 0 < Real.Gamma (y + θ) := Real.Gamma_pos_of_pos (by linarith)
    rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
    · rw [Real.Gamma_add_one hy_pos.ne', Real.rpow_one]
      have hratio : y * Real.Gamma y / (Real.Gamma y * y) = 1 := by
        field_simp [hgam_pos.ne', hy_pos.ne']
      rw [hratio]
      refine ⟨?_, le_rfl⟩
      rw [div_le_one hy_pos]
      linarith
    · have ha_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
      have hconv1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        hy_pos (by linarith : 0 < y + 1) ha_pos hθ_pos (sub_add_cancel 1 θ)
      have hcomb1 : (1 - θ) * y + θ * (y + 1) = y + θ := by ring
      rw [hcomb1, Real.Gamma_add_one hy_pos.ne', Real.mul_rpow hy_pos.le hgam_pos.le] at hconv1
      have hgam_split : Real.Gamma y = Real.Gamma y ^ (1 - θ) * Real.Gamma y ^ θ := by
        rw [← Real.rpow_add hgam_pos, sub_add_cancel, Real.rpow_one]
      have hupper : Real.Gamma (y + θ) ≤ Real.Gamma y * y ^ θ := by
        calc
          Real.Gamma (y + θ)
              ≤ Real.Gamma y ^ (1 - θ) * (y ^ θ * Real.Gamma y ^ θ) := hconv1
          _ = (Real.Gamma y ^ (1 - θ) * Real.Gamma y ^ θ) * y ^ θ := by ring
          _ = Real.Gamma y * y ^ θ := by rw [← hgam_split]
      have h1θ_pos : 0 < 1 + θ := by linarith
      have hw1_pos : 0 < θ / (1 + θ) := div_pos hθ_pos h1θ_pos
      have hw2_pos : 0 < 1 / (1 + θ) := div_pos zero_lt_one h1θ_pos
      have hw_sum : θ / (1 + θ) + 1 / (1 + θ) = 1 := by
        field_simp [h1θ_pos.ne']
        ring
      have hconv2 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        hy1_pos (by linarith : 0 < y + θ) hw1_pos hw2_pos hw_sum
      have hcomb2 : θ / (1 + θ) * (y - 1) + 1 / (1 + θ) * (y + θ) = y := by
        field_simp [h1θ_pos.ne']
        ring
      rw [hcomb2] at hconv2
      have hgam_y1 : Real.Gamma y = (y - 1) * Real.Gamma (y - 1) := by
        have := Real.Gamma_add_one hy1_pos.ne'
        simpa [sub_add_cancel] using this
      have hpow2 := Real.rpow_le_rpow hgam_pos.le hconv2 h1θ_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hgam1_pos.le _) (Real.rpow_nonneg hgam_θ_pos.le _),
        ← Real.rpow_mul hgam1_pos.le, ← Real.rpow_mul hgam_θ_pos.le] at hpow2
      have he1 : θ / (1 + θ) * (1 + θ) = θ := div_mul_cancel₀ _ h1θ_pos.ne'
      have he2 : 1 / (1 + θ) * (1 + θ) = 1 := div_mul_cancel₀ _ h1θ_pos.ne'
      rw [he1, he2, Real.rpow_one] at hpow2
      have hgam_y_pow : Real.Gamma y ^ (1 + θ) =
          (y - 1) ^ θ * Real.Gamma (y - 1) ^ θ * Real.Gamma y := by
        rw [Real.rpow_add hgam_pos, Real.rpow_one, mul_comm (Real.Gamma y)]
        nth_rw 1 [hgam_y1]
        rw [Real.mul_rpow hy1_pos.le hgam1_pos.le]
      rw [hgam_y_pow] at hpow2
      have hlower : Real.Gamma y * (y - 1) ^ θ ≤ Real.Gamma (y + θ) := by
        have hpos_fac : 0 < Real.Gamma (y - 1) ^ θ := Real.rpow_pos_of_pos hgam1_pos _
        have hcancel : (y - 1) ^ θ * Real.Gamma y ≤ Real.Gamma (y + θ) := by
          have : Real.Gamma (y - 1) ^ θ * ((y - 1) ^ θ * Real.Gamma y) ≤
              Real.Gamma (y - 1) ^ θ * Real.Gamma (y + θ) := by
            linarith
          exact le_of_mul_le_mul_left this hpos_fac
        linarith
      constructor
      · have hrpow_ge : (y - 1) / y ≤ (y - 1) ^ θ / y ^ θ := by
          rw [← Real.div_rpow hy1_pos.le hy_pos.le]
          have hbase_le : (y - 1) / y ≤ 1 := by
            rw [div_le_one hy_pos]
            linarith
          simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hy1_pos hy_pos) hbase_le hθ1
        calc
          (y - 1) / y ≤ (y - 1) ^ θ / y ^ θ := hrpow_ge
          _ = (Real.Gamma y * (y - 1) ^ θ) / (Real.Gamma y * y ^ θ) := by
            field_simp [hgam_pos.ne', (Real.rpow_pos_of_pos hy_pos θ).ne']
          _ ≤ Real.Gamma (y + θ) / (Real.Gamma y * y ^ θ) := by
            gcongr
      · rw [div_le_one (mul_pos hgam_pos (Real.rpow_pos_of_pos hy_pos _))]
        exact hupper

private lemma model_shift_ratio_bounds {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 4 ≤ m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let g : ℝ → ℝ := fun y ↦
      Real.sqrt (2 * Real.pi) * Real.exp (-y) * y ^ (y + s - 1 / 2)
    Real.exp (-1 / (m : ℝ)) * (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2) ≤
        g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ) ∧
      g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ) ≤ (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) := by
  intro g
  have hm_ge : (4 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have h1θ_pos : (0 : ℝ) < 1 + θ / (m : ℝ) := by positivity
  have h1_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hratio : g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ) =
      Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ ((m : ℝ) + θ + s - 1 / 2) := by
    dsimp only [g]
    rw [neg_add, Real.exp_add]
    have hsplit : (m : ℝ) + θ = (m : ℝ) * (1 + θ / (m : ℝ)) := by
      field_simp [hm_pos.ne']
    have hmpow : (m : ℝ) ^ ((m : ℝ) * (1 + θ / (m : ℝ)) + s - 1 / 2) =
        (m : ℝ) ^ ((m : ℝ) + s - 1 / 2) * (m : ℝ) ^ θ := by
      rw [← hsplit, ← Real.rpow_add hm_pos]
      congr 1
      ring
    rw [hsplit, Real.mul_rpow hm_pos.le h1θ_pos.le, hmpow]
    have hne1 : Real.exp (-(m : ℝ)) ≠ 0 := Real.exp_ne_zero _
    have hne2 : (m : ℝ) ^ ((m : ℝ) + s - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    have hne3 : (m : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp [hsqrt_pos.ne', hne1, hne2, hne3]
  rw [hratio]
  have hpow_split : (1 + θ / (m : ℝ)) ^ ((m : ℝ) + θ + s - 1 / 2) =
      (1 + θ / (m : ℝ)) ^ (m : ℝ) * (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2) := by
    rw [← Real.rpow_add h1θ_pos]
    congr 1
    ring
  rw [hpow_split, ← mul_assoc]
  have hmain_upper : Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ (m : ℝ) ≤ 1 := by
    have h1le : 1 + θ / (m : ℝ) ≤ Real.exp (θ / (m : ℝ)) := by
      linarith [Real.add_one_le_exp (θ / (m : ℝ))]
    have hpow_le : (1 + θ / (m : ℝ)) ^ (m : ℝ) ≤ Real.exp θ := by
      calc
        (1 + θ / (m : ℝ)) ^ (m : ℝ) ≤ (Real.exp (θ / (m : ℝ))) ^ (m : ℝ) :=
          Real.rpow_le_rpow h1θ_pos.le h1le hm_pos.le
        _ = Real.exp ((θ / (m : ℝ)) * (m : ℝ)) := by rw [← Real.exp_mul]
        _ = Real.exp θ := by rw [div_mul_cancel₀ _ hm_pos.ne']
    calc
      Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ (m : ℝ) ≤ Real.exp (-θ) * Real.exp θ := by gcongr
      _ = Real.exp (-θ + θ) := by rw [← Real.exp_add]
      _ = 1 := by simp
  have hmain_lower : Real.exp (-1 / (m : ℝ)) ≤ Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ (m : ℝ) := by
    have hdirect : Real.exp (θ / (m : ℝ) - (θ / (m : ℝ)) ^ 2) ≤ 1 + θ / (m : ℝ) := by
      set y := θ / (m : ℝ)
      have hy0 : 0 ≤ y := div_nonneg hθ0 hm_pos.le
      have hy1 : y ≤ 1 / 4 := by
        have hy_le : y ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hθ1 hm_pos.le
        have hm_le : 1 / (m : ℝ) ≤ 1 / 4 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hm_ge
        exact hy_le.trans hm_le
      have hpoly : 1 ≤ (1 + y) * (1 - y + y ^ 2) := by nlinarith
      have hexp_le : 1 - y + y ^ 2 ≤ Real.exp (-y + y ^ 2) := by
        linarith [Real.add_one_le_exp (-y + y ^ 2)]
      have hprod2 : 1 ≤ (1 + y) * Real.exp (-y + y ^ 2) := by
        calc
          1 ≤ (1 + y) * (1 - y + y ^ 2) := hpoly
          _ ≤ (1 + y) * Real.exp (-y + y ^ 2) := by gcongr
      calc
        Real.exp (y - y ^ 2) = (Real.exp (-y + y ^ 2))⁻¹ := by
          rw [← Real.exp_neg]
          congr 1
          ring
        _ ≤ 1 + y := by
          rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          linarith [mul_comm (1 + y) (Real.exp (-y + y ^ 2))]
    have hpow_ge : Real.exp (θ - θ ^ 2 / (m : ℝ)) ≤ (1 + θ / (m : ℝ)) ^ (m : ℝ) := by
      calc
        Real.exp (θ - θ ^ 2 / (m : ℝ))
            = Real.exp ((θ / (m : ℝ) - (θ / (m : ℝ)) ^ 2) * (m : ℝ)) := by
          congr 1
          field_simp [hm_pos.ne']
        _ = (Real.exp (θ / (m : ℝ) - (θ / (m : ℝ)) ^ 2)) ^ (m : ℝ) := by rw [Real.exp_mul]
        _ ≤ (1 + θ / (m : ℝ)) ^ (m : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hdirect hm_pos.le
    calc
      Real.exp (-1 / (m : ℝ)) ≤ Real.exp (-(θ ^ 2 / (m : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hθsq : θ ^ 2 ≤ 1 := by nlinarith
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hθsq hm_pos.le)
      _ = Real.exp (-θ) * Real.exp (θ - θ ^ 2 / (m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ (m : ℝ) := by gcongr
  have hbase_le : 1 + θ / (m : ℝ) ≤ 1 + 1 / (m : ℝ) := by gcongr
  have h1le_θ : 1 ≤ 1 + θ / (m : ℝ) := by linarith [show 0 ≤ θ / m by positivity]
  have h1le_1 : 1 ≤ 1 + 1 / (m : ℝ) := by linarith [show (0 : ℝ) < 1 / m by positivity]
  have htail_upper : (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2) ≤ (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) := by
    have hexp_le : θ + s - 1 / 2 ≤ s + 1 / 2 := by linarith
    by_cases hexp_nonneg : 0 ≤ θ + s - 1 / 2
    · calc
        (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2)
            ≤ (1 + 1 / (m : ℝ)) ^ (θ + s - 1 / 2) :=
          Real.rpow_le_rpow h1θ_pos.le hbase_le hexp_nonneg
        _ ≤ (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1le_1 hexp_le
    · push Not at hexp_nonneg
      calc
        (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1le_θ hexp_nonneg.le
        _ ≤ (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) :=
          Real.one_le_rpow h1le_1 (by linarith)
  have htail_lower : (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2) := by
    have hexp_ge : -(1 : ℝ) / 2 ≤ θ + s - 1 / 2 := by linarith
    by_cases hexp_nonneg : 0 ≤ θ + s - 1 / 2
    · calc
        (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1le_1 (by norm_num)
        _ ≤ (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2) :=
          Real.one_le_rpow h1le_θ hexp_nonneg
    · push Not at hexp_nonneg
      calc
        (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2)
            ≤ (1 + 1 / (m : ℝ)) ^ (θ + s - 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1le_1 hexp_ge
        _ ≤ (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2) :=
          Real.rpow_le_rpow_of_nonpos h1θ_pos hbase_le hexp_nonneg.le
  constructor
  · have hm_main_pos : 0 < Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ (m : ℝ) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1θ_pos _)
    exact mul_le_mul hmain_lower htail_lower (Real.rpow_pos_of_pos h1_pos _).le hm_main_pos.le
  · calc
      Real.exp (-θ) * (1 + θ / (m : ℝ)) ^ (m : ℝ) * (1 + θ / (m : ℝ)) ^ (θ + s - 1 / 2)
          ≤ 1 * (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) :=
        mul_le_mul hmain_upper htail_upper (Real.rpow_pos_of_pos h1θ_pos _).le zero_le_one
      _ = (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) := one_mul _

private lemma gamma_add_isEquivalent {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ ↦ Real.Gamma (x + s)) ~[atTop]
      fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (-x) * x ^ (x + s - 1 / 2) := by
  let g : ℝ → ℝ := fun y ↦ Real.sqrt (2 * Real.pi) * Real.exp (-y) * y ^ (y + s - 1 / 2)
  have hg_ne : ∀ᶠ x in atTop, g x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [g]
    exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _))
      (Real.rpow_pos_of_pos hx _).ne'
  rw [isEquivalent_iff_tendsto_one hg_ne]
  have hnat_lim : Tendsto (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + s) / g m) atTop (𝓝 1) := by
    have hgm_ne : ∀ᶠ (m : ℕ) in atTop, g m ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      dsimp only [g]
      exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _))
        (Real.rpow_pos_of_pos hm_pos _).ne'
    exact (isEquivalent_iff_tendsto_one hgm_ne).mp (gamma_natCast_add_isEquivalent s)
  have hfloor_tendsto : Tendsto (fun x : ℝ ↦ Nat.floor x) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun x hx ↦ Nat.le_floor hx⟩
  have hm_real : Tendsto (fun x : ℝ ↦ (Nat.floor x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfloor_tendsto
  have hnat_comp : Tendsto (fun x : ℝ ↦
      Real.Gamma ((Nat.floor x : ℝ) + s) / g (Nat.floor x)) atTop (𝓝 1) :=
    hnat_lim.comp hfloor_tendsto
  have hone_div_tendsto : Tendsto (fun y : ℝ ↦ 1 + 1 / y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id (a := (1 : ℝ)))
  have hlower_lim : Tendsto (fun x : ℝ ↦
      let m := Nat.floor x
      ((((m : ℝ) + s - 1) / ((m : ℝ) + s)) / (1 + 1 / (m : ℝ)) ^ (s + 1 / 2)) *
        (Real.Gamma ((m : ℝ) + s) / g m)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ (y + s - 1) / (y + s)) atTop (𝓝 1) := by
      have hy_s : Tendsto (fun y : ℝ ↦ y + s) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hsub : Tendsto (fun z : ℝ ↦ 1 - 1 / z) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id (a := (1 : ℝ)))
      refine (hsub.comp hy_s).congr' ?_
      filter_upwards [hy_s.eventually_gt_atTop 0] with y hy
      dsimp only [Function.comp_apply]
      field_simp [hy.ne']
    have h2 : Tendsto (fun y : ℝ ↦ (1 + 1 / y) ^ (s + 1 / 2)) atTop (𝓝 1) := by
      have hp : Tendsto (fun y : ℝ ↦ (1 + 1 / y) ^ (s + 1 / 2)) atTop
          (𝓝 ((1 : ℝ) ^ (s + 1 / 2))) :=
        hone_div_tendsto.rpow_const (Or.inl one_ne_zero)
      simpa using hp
    have hprod := ((h1.comp hm_real).div (h2.comp hm_real) one_ne_zero).mul hnat_comp
    simpa [div_one, mul_one] using hprod
  have hupper_lim : Tendsto (fun x : ℝ ↦
      let m := Nat.floor x
      ((1 + s / (m : ℝ)) *
        (1 / (Real.exp (-1 / (m : ℝ)) * (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2)))) *
        (Real.Gamma ((m : ℝ) + s) / g m)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun y : ℝ ↦ 1 + s / y) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id (a := s))
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (-1 / y)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun y : ℝ ↦ (-1 : ℝ) / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-1 / y)) atTop (𝓝 (Real.exp 0)) :=
        Real.continuous_exp.continuousAt.tendsto.comp hdiv
      simpa using hexp
    have h2 : Tendsto (fun y : ℝ ↦ (1 + 1 / y) ^ (-(1 : ℝ) / 2)) atTop (𝓝 1) := by
      have hp : Tendsto (fun y : ℝ ↦ (1 + 1 / y) ^ (-(1 : ℝ) / 2)) atTop
          (𝓝 ((1 : ℝ) ^ (-(1 : ℝ) / 2))) :=
        hone_div_tendsto.rpow_const (Or.inl one_ne_zero)
      simpa using hp
    have hden : Tendsto (fun y : ℝ ↦
        Real.exp (-1 / y) * (1 + 1 / y) ^ (-(1 : ℝ) / 2)) atTop (𝓝 1) := by
      simpa using h1.mul h2
    have hprod := ((h0.comp hm_real).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div (hden.comp hm_real) one_ne_zero)).mul hnat_comp
    simpa [div_one, mul_one] using hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [hfloor_tendsto.eventually_ge_atTop 4, eventually_gt_atTop 0] with x hm4 hx0
    dsimp only [Pi.div_apply]
    set m := Nat.floor x
    set θ := x - (m : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hx0.le)
    have hθ1 : θ ≤ 1 := by
      have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    have hm_ge : (4 : ℝ) ≤ m := Nat.cast_le.mpr hm4
    have hm_pos : (0 : ℝ) < m := by linarith
    have hms_ge : 2 ≤ (m : ℝ) + s := by linarith
    have hgam_ms_pos : 0 < Real.Gamma ((m : ℝ) + s) := Real.Gamma_pos_of_pos (by linarith)
    have hgm_pos : 0 < g m := by
      dsimp only [g]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
        (Real.rpow_pos_of_pos hm_pos _)
    have hmθ_eq : (m : ℝ) + θ = x := by
      dsimp only [θ]
      ring
    have hmsθ_eq : (m : ℝ) + s + θ = x + s := by linarith
    have hg_bounds := model_shift_ratio_bounds hs hm4 hθ0 hθ1
    dsimp only at hg_bounds
    have hgam_bounds := gamma_shift_rpow_ratio_bounds hms_ge hθ0 hθ1
    have hg_ratio_pos : 0 < g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ) :=
      lt_of_lt_of_le (by positivity) hg_bounds.1
    have hstep1 : (((m : ℝ) + s - 1) / ((m : ℝ) + s)) / (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) ≤
        (Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * ((m : ℝ) + s) ^ θ)) /
          (g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ)) :=
      div_le_div₀ (by positivity) hgam_bounds.1 hg_ratio_pos hg_bounds.2
    have hrpow_comp : ((m : ℝ) + s) ^ θ ≥ (m : ℝ) ^ θ :=
      Real.rpow_le_rpow hm_pos.le (by linarith) hθ0
    have hgam_ratio_le :
        Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * ((m : ℝ) + s) ^ θ) ≤
          Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ) := by
      gcongr
    have hstep1' : (((m : ℝ) + s - 1) / ((m : ℝ) + s)) / (1 + 1 / (m : ℝ)) ^ (s + 1 / 2) ≤
        (Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ)) /
          (g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ)) :=
      hstep1.trans (div_le_div_of_nonneg_right hgam_ratio_le hg_ratio_pos.le)
    have hid :
        (Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ)) /
            (g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ)) *
          (Real.Gamma ((m : ℝ) + s) / g m) =
        Real.Gamma (x + s) / g x := by
      rw [hmθ_eq, hmsθ_eq]
      have hne1 : Real.Gamma ((m : ℝ) + s) ≠ 0 := hgam_ms_pos.ne'
      have hne2 : (m : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hne3 : g m ≠ 0 := hgm_pos.ne'
      have hne4 : g x ≠ 0 := by
        dsimp only [g]
        exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _))
          (Real.rpow_pos_of_pos hx0 _).ne'
      field_simp [hne1, hne2, hne3, hne4]
    have hbase_pos : 0 < Real.Gamma ((m : ℝ) + s) / g m := div_pos hgam_ms_pos hgm_pos
    have hmul := mul_le_mul_of_nonneg_right hstep1' hbase_pos.le
    rw [hid] at hmul
    exact hmul
  · filter_upwards [hfloor_tendsto.eventually_ge_atTop 4, eventually_gt_atTop 0] with x hm4 hx0
    dsimp only [Pi.div_apply]
    set m := Nat.floor x
    set θ := x - (m : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hx0.le)
    have hθ1 : θ ≤ 1 := by
      have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    have hm_ge : (4 : ℝ) ≤ m := Nat.cast_le.mpr hm4
    have hm_pos : (0 : ℝ) < m := by linarith
    have hms_ge : 2 ≤ (m : ℝ) + s := by linarith
    have hgam_ms_pos : 0 < Real.Gamma ((m : ℝ) + s) := Real.Gamma_pos_of_pos (by linarith)
    have hgm_pos : 0 < g m := by
      dsimp only [g]
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
        (Real.rpow_pos_of_pos hm_pos _)
    have hmθ_eq : (m : ℝ) + θ = x := by
      dsimp only [θ]
      ring
    have hmsθ_eq : (m : ℝ) + s + θ = x + s := by linarith
    have hg_bounds := model_shift_ratio_bounds hs hm4 hθ0 hθ1
    dsimp only at hg_bounds
    have hgam_bounds := gamma_shift_rpow_ratio_bounds hms_ge hθ0 hθ1
    have hgam_upper' :
        Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ) ≤
          1 + s / (m : ℝ) := by
      have h1 := hgam_bounds.2
      rw [div_le_one (mul_pos hgam_ms_pos (Real.rpow_pos_of_pos (by linarith) _))] at h1
      have hpow_le : ((m : ℝ) + s) ^ θ ≤ (m : ℝ) ^ θ * (1 + s / (m : ℝ)) := by
        have hsplit : (m : ℝ) + s = (m : ℝ) * (1 + s / (m : ℝ)) := by
          field_simp [hm_pos.ne']
        have h1s_ge : 1 ≤ 1 + s / (m : ℝ) := by linarith [show 0 ≤ s / m by positivity]
        rw [hsplit, Real.mul_rpow hm_pos.le (by linarith)]
        have hrpow_le1 : (1 + s / (m : ℝ)) ^ θ ≤ 1 + s / (m : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le h1s_ge hθ1
        gcongr
      have hprod_le : Real.Gamma ((m : ℝ) + s + θ) ≤
          (1 + s / (m : ℝ)) * (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ) := by
        calc
          Real.Gamma ((m : ℝ) + s + θ) ≤ Real.Gamma ((m : ℝ) + s) * ((m : ℝ) + s) ^ θ := h1
          _ ≤ Real.Gamma ((m : ℝ) + s) * ((m : ℝ) ^ θ * (1 + s / (m : ℝ))) := by gcongr
          _ = (1 + s / (m : ℝ)) * (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ) := by ring
      rwa [div_le_iff₀ (mul_pos hgam_ms_pos (Real.rpow_pos_of_pos hm_pos _))]
    have hlow_pos : 0 < Real.exp (-1 / (m : ℝ)) * (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2) := by
      positivity
    have hstep2 :
        (Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ)) /
          (g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ)) ≤
        (1 + s / (m : ℝ)) *
          (1 / (Real.exp (-1 / (m : ℝ)) * (1 + 1 / (m : ℝ)) ^ (-(1 : ℝ) / 2))) := by
      rw [mul_one_div]
      exact div_le_div₀ (by positivity) hgam_upper' hlow_pos hg_bounds.1
    have hid :
        (Real.Gamma ((m : ℝ) + s + θ) / (Real.Gamma ((m : ℝ) + s) * (m : ℝ) ^ θ)) /
            (g ((m : ℝ) + θ) / (g m * (m : ℝ) ^ θ)) *
          (Real.Gamma ((m : ℝ) + s) / g m) =
        Real.Gamma (x + s) / g x := by
      rw [hmθ_eq, hmsθ_eq]
      have hne1 : Real.Gamma ((m : ℝ) + s) ≠ 0 := hgam_ms_pos.ne'
      have hne2 : (m : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hne3 : g m ≠ 0 := hgm_pos.ne'
      have hne4 : g x ≠ 0 := by
        dsimp only [g]
        exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _))
          (Real.rpow_pos_of_pos hx0 _).ne'
      field_simp [hne1, hne2, hne3, hne4]
    have hbase_pos : 0 < Real.Gamma ((m : ℝ) + s) / g m := div_pos hgam_ms_pos hgm_pos
    have hmul := mul_le_mul_of_nonneg_right hstep2 hbase_pos.le
    rw [hid] at hmul
    exact hmul

/-! ### Asymptotic expansions of $\Gamma_E$, $\Delta$, and $\Theta$ -/

/-- Euler--Maclaurin asymptotic expansion
$\Gamma_E(x) \sim A e^{-x} (a - b + bx)^{a/b + x - 1/2}$ as $x \to \infty$ for $a, b > 0$. -/
theorem gammaEuler_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun x : ℝ ↦ gammaEuler a b x) ~[atTop]
      fun x : ℝ ↦ constA a b * Real.exp (-x) * (a - b + b * x) ^ (a / b + x - 1 / 2) := by
  have hab : 0 < a / b := div_pos ha hb
  have h1 : (fun x : ℝ ↦ gammaEuler a b x) ~[atTop]
      fun x : ℝ ↦ (b ^ x / Real.Gamma (a / b)) *
        (Real.sqrt (2 * Real.pi) * Real.exp (-x) * x ^ (x + a / b - 1 / 2)) := by
    have hpre : (fun x : ℝ ↦ b ^ x / Real.Gamma (a / b)) ~[atTop]
        fun x : ℝ ↦ b ^ x / Real.Gamma (a / b) := IsEquivalent.refl
    have hmul := hpre.mul (gamma_add_isEquivalent hab)
    refine hmul.congr_left ?_
    filter_upwards with x
    dsimp only [Pi.mul_apply]
    rw [gammaEuler_def]
  have haff := tendsto_affine_rpow_div hb (a - b) (a / b - 1 / 2)
  have haff_ne : ∀ᶠ x : ℝ in atTop,
      b ^ (x + (a / b - 1 / 2)) * x ^ (x + (a / b - 1 / 2)) *
        Real.exp ((a - b) / b) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_ne_zero
      (mul_ne_zero (Real.rpow_pos_of_pos hb _).ne' (Real.rpow_pos_of_pos hx _).ne')
      (Real.exp_ne_zero _)
  have h2 : (fun x : ℝ ↦
      b ^ (x + (a / b - 1 / 2)) * x ^ (x + (a / b - 1 / 2)) * Real.exp ((a - b) / b)) ~[atTop]
      fun x : ℝ ↦ (a - b + b * x) ^ (x + (a / b - 1 / 2)) :=
    ((isEquivalent_iff_tendsto_one haff_ne).mpr haff).symm
  have h3 := (IsEquivalent.refl (u := fun x : ℝ ↦ constA a b * Real.exp (-x))).mul h2
  have hleft :
      ((fun x : ℝ ↦ constA a b * Real.exp (-x)) *
        fun x : ℝ ↦ b ^ (x + (a / b - 1 / 2)) * x ^ (x + (a / b - 1 / 2)) *
          Real.exp ((a - b) / b)) =ᶠ[atTop]
      fun x : ℝ ↦ (b ^ x / Real.Gamma (a / b)) *
        (Real.sqrt (2 * Real.pi) * Real.exp (-x) * x ^ (x + a / b - 1 / 2)) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Pi.mul_apply]
    rw [constA_def]
    have hpb : (a - b) / b = a / b - 1 := by
      field_simp [hb.ne']
    rw [hpb]
    have hexp_cancel : Real.exp (1 - a / b) * Real.exp (a / b - 1) = 1 := by
      rw [← Real.exp_add]
      have : 1 - a / b + (a / b - 1) = 0 := by ring
      rw [this, Real.exp_zero]
    have hb_cancel : b ^ (1 / 2 - a / b) * b ^ (x + (a / b - 1 / 2)) = b ^ x := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    have hx_exp : x ^ (x + a / b - 1 / 2) = x ^ (x + (a / b - 1 / 2)) := by
      congr 1
      ring
    rw [hx_exp]
    calc
      Real.sqrt (2 * Real.pi) / Real.Gamma (a / b) * Real.exp (1 - a / b) *
          b ^ (1 / 2 - a / b) * Real.exp (-x) *
          (b ^ (x + (a / b - 1 / 2)) * x ^ (x + (a / b - 1 / 2)) * Real.exp (a / b - 1))
          = (Real.sqrt (2 * Real.pi) / Real.Gamma (a / b)) * Real.exp (-x) *
              x ^ (x + (a / b - 1 / 2)) *
              ((b ^ (1 / 2 - a / b) * b ^ (x + (a / b - 1 / 2))) *
                (Real.exp (1 - a / b) * Real.exp (a / b - 1))) := by ring
      _ = (Real.sqrt (2 * Real.pi) / Real.Gamma (a / b)) * Real.exp (-x) *
              x ^ (x + (a / b - 1 / 2)) * (b ^ x * 1) := by rw [hb_cancel, hexp_cancel]
      _ = b ^ x / Real.Gamma (a / b) *
              (Real.sqrt (2 * Real.pi) * Real.exp (-x) * x ^ (x + (a / b - 1 / 2))) := by ring
  have hright :
      ((fun x : ℝ ↦ constA a b * Real.exp (-x)) *
        fun x : ℝ ↦ (a - b + b * x) ^ (x + (a / b - 1 / 2))) =ᶠ[atTop]
      fun x : ℝ ↦ constA a b * Real.exp (-x) * (a - b + b * x) ^ (a / b + x - 1 / 2) := by
    filter_upwards with x
    dsimp only [Pi.mul_apply]
    have hexp : x + (a / b - 1 / 2) = a / b + x - 1 / 2 := by ring
    rw [hexp]
  exact h1.trans ((h3.congr_left hleft).congr_right hright)

/-- Discrete asymptotic expansion of $\Gamma_E(n)$ along $n \in \mathbb{N}$. -/
theorem gammaEuler_natCast_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun n : ℕ ↦ gammaEuler a b n) ~[atTop]
      fun n : ℕ ↦ constA a b * Real.exp (-n) * (a - b + b * n) ^ (a / b + n - 1 / 2) :=
  (gammaEuler_isEquivalent ha hb).comp_tendsto tendsto_natCast_atTop_atTop

/-- Euler--Maclaurin asymptotic expansion
$\Delta(x) \sim B e^{-x} (a - 2b + 2bx)^{a/(2b) + x - 1/2}$ as $x \to \infty$ for $a, b > 0$. -/
theorem deltaEuler_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun x : ℝ ↦ deltaEuler a b x) ~[atTop]
      fun x : ℝ ↦ constB a b * Real.exp (-x) *
        (a - 2 * b + 2 * b * x) ^ (a / (2 * b) + x - 1 / 2) := by
  simpa [deltaEuler_def, constB_def, mul_assoc] using
    gammaEuler_isEquivalent ha (mul_pos zero_lt_two hb)

/-- Discrete asymptotic expansion of $\Delta(n)$ along $n \in \mathbb{N}$. -/
theorem deltaEuler_natCast_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun n : ℕ ↦ deltaEuler a b n) ~[atTop]
      fun n : ℕ ↦ constB a b * Real.exp (-n) *
        (a - 2 * b + 2 * b * n) ^ (a / (2 * b) + n - 1 / 2) :=
  (deltaEuler_isEquivalent ha hb).comp_tendsto tendsto_natCast_atTop_atTop

/-- Euler--Maclaurin asymptotic expansion
$\Theta(x) \sim C e^{-x} (a - b + 2bx)^{a/(2b) + x}$ as $x \to \infty$ for $a, b > 0$. -/
theorem thetaEuler_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun x : ℝ ↦ thetaEuler a b x) ~[atTop]
      fun x : ℝ ↦ constC a b * Real.exp (-x) *
        (a - b + 2 * b * x) ^ (a / (2 * b) + x) := by
  have h := gammaEuler_isEquivalent (add_pos ha hb) (mul_pos zero_lt_two hb)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards with x
    rw [thetaEuler_def]
  · filter_upwards with x
    rw [constC_def]
    have hbase : a + b - 2 * b + 2 * b * x = a - b + 2 * b * x := by ring
    have hexp : (a + b) / (2 * b) + x - 1 / 2 = a / (2 * b) + x := by
      field_simp [hb.ne']
      ring
    rw [hbase, hexp]

/-- Discrete asymptotic expansion of $\Theta(n)$ along $n \in \mathbb{N}$. -/
theorem thetaEuler_natCast_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun n : ℕ ↦ thetaEuler a b n) ~[atTop]
      fun n : ℕ ↦ constC a b * Real.exp (-n) *
        (a - b + 2 * b * n) ^ (a / (2 * b) + n) :=
  (thetaEuler_isEquivalent ha hb).comp_tendsto tendsto_natCast_atTop_atTop

/-! ### Relations among Euler's constants $A, B, C, k$ -/

/-- Euler's first constant relation $A = \frac{B \cdot C}{\sqrt{e}}$, derived from
$\Gamma_E(2n) = \Delta(n) \Theta(n)$ and their asymptotic expansions as $n \to \infty$. -/
theorem constA_eq_constB_mul_constC_div_sqrt_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    constA a b = constB a b * constC a b / Real.sqrt (Real.exp 1) := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun n hn ↦ by omega⟩
  have hLHS : (fun n : ℕ ↦ gammaEuler a b (2 * n : ℕ)) ~[atTop]
      fun n : ℕ ↦ constA a b * Real.exp (-(2 * (n : ℝ))) *
        (a - b + 2 * b * n) ^ (a / b + 2 * n - 1 / 2) := by
    refine (((gammaEuler_natCast_isEquivalent ha hb).comp_tendsto h2n).congr_left ?_).congr_right ?_
    · filter_upwards with n
      simp
    · filter_upwards with n
      simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf
  have hRHS : (fun n : ℕ ↦ deltaEuler a b n * thetaEuler a b n) ~[atTop]
      fun n : ℕ ↦
        (constB a b * Real.exp (-n) * (a - 2 * b + 2 * b * n) ^ (a / (2 * b) + n - 1 / 2)) *
        (constC a b * Real.exp (-n) * (a - b + 2 * b * n) ^ (a / (2 * b) + n)) :=
    (deltaEuler_natCast_isEquivalent ha hb).mul (thetaEuler_natCast_isEquivalent ha hb)
  have heq_fn : (fun n : ℕ ↦ gammaEuler a b (2 * n : ℕ)) =
      fun n : ℕ ↦ deltaEuler a b n * thetaEuler a b n := by
    ext n
    rw [gammaEuler_natCast ha hb (2 * n), deltaEuler_natCast ha hb n,
      thetaEuler_natCast ha hb n, ← deltaEulerNat_mul_thetaEulerNat a b n]
  rw [heq_fn] at hLHS
  have hasymp := hLHS.symm.trans hRHS
  have hden_ne : ∀ᶠ (n : ℕ) in atTop,
      (constB a b * Real.exp (-n) * (a - 2 * b + 2 * b * n) ^ (a / (2 * b) + n - 1 / 2)) *
      (constC a b * Real.exp (-n) * (a - b + 2 * b * n) ^ (a / (2 * b) + n)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hp1 : 0 < a - 2 * b + 2 * b * n := by nlinarith
    have hp2 : 0 < a - b + 2 * b * n := by nlinarith
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (constB_pos ha hb).ne' (Real.exp_ne_zero _))
        (Real.rpow_pos_of_pos hp1 _).ne')
      (mul_ne_zero (mul_ne_zero (constC_pos ha hb).ne' (Real.exp_ne_zero _))
        (Real.rpow_pos_of_pos hp2 _).ne')
  have hquot := (isEquivalent_iff_tendsto_one hden_ne).mp hasymp
  have hlim_ratio : Tendsto (fun n : ℕ ↦
      (constA a b / (constB a b * constC a b)) *
        (((a - b + 2 * b * n) / (a - 2 * b + 2 * b * n)) ^ (a / (2 * b) + n - 1 / 2)))
      atTop (𝓝 1) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hp1 : 0 < a - 2 * b + 2 * b * n := by nlinarith
    have hp2 : 0 < a - b + 2 * b * n := by nlinarith
    dsimp only [Pi.div_apply]
    have hexp_split : Real.exp (-(2 * (n : ℝ))) = Real.exp (-n) * Real.exp (-n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpow_split :
        (a - b + 2 * b * n) ^ (a / b + 2 * n - 1 / 2) =
          (a - b + 2 * b * n) ^ (a / (2 * b) + n - 1 / 2) *
            (a - b + 2 * b * n) ^ (a / (2 * b) + n) := by
      rw [← Real.rpow_add hp2]
      congr 1
      field_simp [hb.ne']
      ring
    rw [hexp_split, hpow_split, Real.div_rpow hp2.le hp1.le]
    have hneB : constB a b ≠ 0 := (constB_pos ha hb).ne'
    have hneC : constC a b ≠ 0 := (constC_pos ha hb).ne'
    have hneE : Real.exp (-(n : ℝ)) ≠ 0 := Real.exp_ne_zero _
    have hneP1 : (a - 2 * b + 2 * b * n) ^ (a / (2 * b) + n - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hp1 _).ne'
    have hneP2 : (a - b + 2 * b * n) ^ (a / (2 * b) + n) ≠ 0 :=
      (Real.rpow_pos_of_pos hp2 _).ne'
    calc
      constA a b * (Real.exp (-↑n) * Real.exp (-↑n)) *
            ((a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n - 1 / 2) *
              (a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n)) /
          (constB a b * Real.exp (-↑n) * (a - 2 * b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n - 1 / 2) *
            (constC a b * Real.exp (-↑n) * (a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n)))
          = (constA a b / (constB a b * constC a b)) *
              ((a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n - 1 / 2) /
                (a - 2 * b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n - 1 / 2)) *
              (Real.exp (-↑n) / Real.exp (-↑n)) * (Real.exp (-↑n) / Real.exp (-↑n)) *
              ((a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n) /
                (a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n)) := by ring
      _ = constA a b / (constB a b * constC a b) *
            ((a - b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n - 1 / 2) /
              (a - 2 * b + 2 * b * ↑n) ^ (a / (2 * b) + ↑n - 1 / 2)) := by
          rw [div_self hneE, div_self hneP2]
          ring
  have h2b : 0 < 2 * b := mul_pos zero_lt_two hb
  have hlim_num := (tendsto_affine_rpow_div h2b (a - b) (a / (2 * b) - 1 / 2)).comp
    tendsto_natCast_atTop_atTop
  have hlim_den := (tendsto_affine_rpow_div h2b (a - 2 * b) (a / (2 * b) - 1 / 2)).comp
    tendsto_natCast_atTop_atTop
  have hlim_factor : Tendsto (fun n : ℕ ↦
      ((a - b + 2 * b * n) / (a - 2 * b + 2 * b * n)) ^ (a / (2 * b) + n - 1 / 2))
      atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
    have hdiv := (hlim_num.div hlim_den one_ne_zero).mul_const
      (Real.exp ((a - b) / (2 * b)) / Real.exp ((a - 2 * b) / (2 * b)))
    rw [div_one, one_mul] at hdiv
    have hexp_eq :
        Real.exp ((a - b) / (2 * b)) / Real.exp ((a - 2 * b) / (2 * b)) =
          Real.sqrt (Real.exp 1) := by
      rw [← Real.exp_sub, Real.sqrt_eq_rpow, ← Real.exp_one_rpow]
      congr 1
      field_simp [hb.ne']
      ring
    rw [← hexp_eq]
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hp1 : 0 < a - 2 * b + 2 * b * n := by nlinarith
    have hp2 : 0 < a - b + 2 * b * n := by nlinarith
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [Real.div_rpow hp2.le hp1.le]
    have hexp_comm : (n : ℝ) + (a / (2 * b) - 1 / 2) = a / (2 * b) + n - 1 / 2 := by ring
    rw [hexp_comm]
    have hne1 : (2 * b) ^ (a / (2 * b) + n - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos h2b _).ne'
    have hne2 : (n : ℝ) ^ (a / (2 * b) + n - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hne3 : Real.exp ((a - b) / (2 * b)) ≠ 0 := Real.exp_ne_zero _
    have hne4 : Real.exp ((a - 2 * b) / (2 * b)) ≠ 0 := Real.exp_ne_zero _
    field_simp [hne1, hne2, hne3, hne4]
  have hlim_prod : Tendsto (fun n : ℕ ↦
      (constA a b / (constB a b * constC a b)) *
        (((a - b + 2 * b * n) / (a - 2 * b + 2 * b * n)) ^ (a / (2 * b) + n - 1 / 2)))
      atTop (𝓝 (constA a b / (constB a b * constC a b) * Real.sqrt (Real.exp 1))) :=
    tendsto_const_nhds.mul hlim_factor
  have hconst_eq : constA a b / (constB a b * constC a b) * Real.sqrt (Real.exp 1) = 1 :=
    tendsto_nhds_unique hlim_prod hlim_ratio
  have hsqrt_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  have hB_ne : constB a b ≠ 0 := (constB_pos ha hb).ne'
  have hC_ne : constC a b ≠ 0 := (constC_pos ha hb).ne'
  calc
    constA a b = (constA a b / (constB a b * constC a b) * Real.sqrt (Real.exp 1)) *
        (constB a b * constC a b / Real.sqrt (Real.exp 1)) := by
      field_simp [hsqrt_ne, hB_ne, hC_ne]
    _ = 1 * (constB a b * constC a b / Real.sqrt (Real.exp 1)) := by rw [hconst_eq]
    _ = constB a b * constC a b / Real.sqrt (Real.exp 1) := one_mul _

/-- Euler's second constant relation $B = C \cdot k \cdot \sqrt{e}$ with $k = \Delta(1/2)$,
derived from $\Delta(x + 1/2) = k \Theta(x)$ and their asymptotic expansions as $x \to \infty$. -/
theorem constB_eq_constC_mul_constK_mul_sqrt_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    constB a b = constC a b * constK a b * Real.sqrt (Real.exp 1) := by
  have hshift : Tendsto (fun x : ℝ ↦ x + 1 / 2) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hLHS : (fun x : ℝ ↦ deltaEuler a b (x + 1 / 2)) ~[atTop]
      fun x : ℝ ↦ (constB a b / Real.sqrt (Real.exp 1)) * Real.exp (-x) *
        (a - b + 2 * b * x) ^ (a / (2 * b) + x) := by
    refine ((deltaEuler_isEquivalent ha hb).comp_tendsto hshift).congr_right ?_
    filter_upwards with x
    dsimp only [Function.comp_apply]
    have hbase : a - 2 * b + 2 * b * (x + 1 / 2) = a - b + 2 * b * x := by ring
    have hexp : a / (2 * b) + (x + 1 / 2) - 1 / 2 = a / (2 * b) + x := by ring
    have hexp_half : Real.exp (-(x + 1 / 2)) = Real.exp (-x) / Real.sqrt (Real.exp 1) := by
      have hneg : -(x + 1 / 2) = -x + -(1 / 2) := by ring
      rw [hneg, Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_one_rpow (-(1 / 2)),
        Real.rpow_neg (Real.exp_pos 1).le (1 / 2), ← div_eq_mul_inv]
    rw [hbase, hexp, hexp_half]
    ring
  have hRHS : (fun x : ℝ ↦ constK a b * thetaEuler a b x) ~[atTop]
      fun x : ℝ ↦ (constC a b * constK a b) * Real.exp (-x) *
        (a - b + 2 * b * x) ^ (a / (2 * b) + x) := by
    refine (IsEquivalent.refl.mul (thetaEuler_isEquivalent ha hb)).congr_right ?_
    filter_upwards with x
    dsimp only [Pi.mul_apply]
    ring
  have heq_fn : (fun x : ℝ ↦ deltaEuler a b (x + 1 / 2)) =
      fun x : ℝ ↦ constK a b * thetaEuler a b x := by
    ext x
    exact deltaEuler_add_half ha hb x
  rw [heq_fn] at hLHS
  have hasymp := hLHS.symm.trans hRHS
  have hden_ne : ∀ᶠ x : ℝ in atTop,
      (constC a b * constK a b) * Real.exp (-x) *
        (a - b + 2 * b * x) ^ (a / (2 * b) + x) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (|a - b| / (2 * b) + 1)] with x hx
    have h2b : 0 < 2 * b := mul_pos zero_lt_two hb
    have h1 : |a - b| / (2 * b) < x := by linarith
    have hbx : |a - b| < 2 * b * x := by
      have := (div_lt_iff₀ h2b).mp h1
      linarith
    have hp : 0 < a - b + 2 * b * x := by
      linarith [(abs_le.mp (le_refl |a - b|)).1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (constC_pos ha hb).ne' (constK_pos ha hb).ne')
        (Real.exp_ne_zero _))
      (Real.rpow_pos_of_pos hp _).ne'
  have hquot := (isEquivalent_iff_tendsto_one hden_ne).mp hasymp
  have hlim_const : Tendsto (fun _ : ℝ ↦
      (constB a b / Real.sqrt (Real.exp 1)) / (constC a b * constK a b)) atTop (𝓝 1) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (|a - b| / (2 * b) + 1)] with x hx
    have h2b : 0 < 2 * b := mul_pos zero_lt_two hb
    have h1 : |a - b| / (2 * b) < x := by linarith
    have hbx : |a - b| < 2 * b * x := by
      have := (div_lt_iff₀ h2b).mp h1
      linarith
    have hp : 0 < a - b + 2 * b * x := by
      linarith [(abs_le.mp (le_refl |a - b|)).1]
    dsimp only [Pi.div_apply]
    have hneC : constC a b ≠ 0 := (constC_pos ha hb).ne'
    have hneK : constK a b ≠ 0 := (constK_pos ha hb).ne'
    have hneE : Real.exp (-x) ≠ 0 := Real.exp_ne_zero _
    have hneP : (a - b + 2 * b * x) ^ (a / (2 * b) + x) ≠ 0 :=
      (Real.rpow_pos_of_pos hp _).ne'
    calc
      constB a b / Real.sqrt (Real.exp 1) * Real.exp (-x) *
            (a - b + 2 * b * x) ^ (a / (2 * b) + x) /
          (constC a b * constK a b * Real.exp (-x) *
            (a - b + 2 * b * x) ^ (a / (2 * b) + x))
          = (constB a b / Real.sqrt (Real.exp 1)) / (constC a b * constK a b) *
              (Real.exp (-x) / Real.exp (-x)) *
              ((a - b + 2 * b * x) ^ (a / (2 * b) + x) /
                (a - b + 2 * b * x) ^ (a / (2 * b) + x)) := by ring
      _ = (constB a b / Real.sqrt (Real.exp 1)) / (constC a b * constK a b) := by
          rw [div_self hneE, div_self hneP]
          ring
  have hconst_eq : (constB a b / Real.sqrt (Real.exp 1)) / (constC a b * constK a b) = 1 :=
    tendsto_nhds_unique
      (tendsto_const_nhds
        (x := (constB a b / Real.sqrt (Real.exp 1)) / (constC a b * constK a b))) hlim_const
  have hsqrt_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  have hC_ne : constC a b ≠ 0 := (constC_pos ha hb).ne'
  have hK_ne : constK a b ≠ 0 := (constK_pos ha hb).ne'
  calc
    constB a b = ((constB a b / Real.sqrt (Real.exp 1)) / (constC a b * constK a b)) *
        (constC a b * constK a b * Real.sqrt (Real.exp 1)) := by
      field_simp [hsqrt_ne, hC_ne, hK_ne]
    _ = 1 * (constC a b * constK a b * Real.sqrt (Real.exp 1)) := by rw [hconst_eq]
    _ = constC a b * constK a b * Real.sqrt (Real.exp 1) := one_mul _

end Papers.arxiv_2307_12043
