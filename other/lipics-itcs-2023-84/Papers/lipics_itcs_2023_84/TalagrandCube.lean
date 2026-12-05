module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_84.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Talagrand's Convex-Distance Inequality on the Boolean Cube

This module proves **Theorem 31** of "Fractional Certificates for Bounded Functions"
(`lipics-itcs-2023-84`): for any `X, Y ⊆ {0, 1}^n` and `λ ≥ 0` such that `d_2(x, conv(Y)) ≥ λ`
for all `x ∈ X`,
```
  |X| * |Y| / 2 ^ (2 * n) ≤ exp (-λ ^ 2 / 4).
```
We prove the underlying inductive exponential-moment bound
`∑ x : BitString n, exp (d_2(x, conv(Y))^2 / 4) ≤ 2 ^ (2 * n) / |Y|` for every nonempty
`Y ⊆ {0, 1}^n`.
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ## Elementary Calculus and Convexity Helpers -/

/-- For all `t ≥ 0`, `exp (t - t^2) + exp (-t) ≤ 2`. -/
private theorem exp_sub_sq_add_exp_neg_le_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t - t ^ 2) + Real.exp (-t) ≤ 2 := by
  let g : ℝ → ℝ := fun u => Real.exp (u - u ^ 2) + Real.exp (-u)
  have hderiv : ∀ u : ℝ,
      HasDerivAt g ((1 - 2 * u) * Real.exp (u - u ^ 2) - Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * u) u := by
      simpa using (hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).congr_deriv (by ring))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (x - x ^ 2))
        (Real.exp (u - u ^ 2) * (1 - 2 * u)) u := (Real.hasDerivAt_exp _).comp u h1
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp _).comp u (hasDerivAt_neg u)
    simpa [g, mul_comm, sub_eq_add_neg] using h2.fun_add h3
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).hasDerivWithinAt) ?_
    intro u _
    have hlin : 1 - 2 * u ≤ Real.exp (-2 * u) := by
      linarith [Real.add_one_le_exp (-2 * u)]
    have hmul : (1 - 2 * u) * Real.exp (u - u ^ 2) ≤
        Real.exp (-2 * u) * Real.exp (u - u ^ 2) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    have hcmp : Real.exp (-2 * u) * Real.exp (u - u ^ 2) ≤ Real.exp (-u) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg u]
    linarith
  have hle : g t ≤ g 0 := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hg0 : g 0 = 2 := by simp [g]; norm_num
  linarith

private theorem exp_quarter_lt_four_thirds : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
  have h1 : Real.exp 1 < (4 / 3 : ℝ) ^ 4 := by
    linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  by_contra h
  push Not at h
  have hpow_le : (4 / 3 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  linarith

private theorem exp_neg_half_lt_two_thirds : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ^ 2 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

/-- Core one-step optimization inequality for Talagrand's induction: for `r ∈ (0, 1)`, there exist
`λ₀, λ₁ ∈ [0, 1]` such that
`exp(λ₀^2/4) * r^{-(1-λ₀)} * (1-r)^{-λ₀} + exp(λ₁^2/4) * (1-r)^{-(1-λ₁)} * r^{-λ₁} ≤ 4`. -/
private theorem exists_talagrand_weights {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (lam₀ lam₁ : ℝ), lam₀ ∈ Set.Icc (0 : ℝ) 1 ∧ lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      Real.exp (lam₀ ^ 2 / 4) * r ^ (-(1 - lam₀)) * (1 - r) ^ (-lam₀) +
        Real.exp (lam₁ ^ 2 / 4) * (1 - r) ^ (-(1 - lam₁)) * r ^ (-lam₁) ≤ 4 := by
  suffices hhalf : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (lam ^ 2 / 4) * s ^ (-(1 - lam)) * (1 - s) ^ (-lam) + (1 - s)⁻¹ ≤ 4 by
    rcases le_or_gt r (1 / 2) with hr | hr
    · obtain ⟨lam₀, hlam₀, hbound⟩ := hhalf r hr0 hr
      refine ⟨lam₀, 0, hlam₀, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa [Real.rpow_neg_one] using hbound
    · have hs0 : 0 < 1 - r := by linarith
      have hs : 1 - r ≤ 1 / 2 := by linarith
      obtain ⟨lam₁, hlam₁, hbound⟩ := hhalf (1 - r) hs0 hs
      refine ⟨0, lam₁, ⟨le_rfl, zero_le_one⟩, hlam₁, ?_⟩
      simpa [Real.rpow_neg_one, sub_sub_cancel, add_comm] using hbound
  intro s hs0 hs
  have hs1 : 0 < 1 - s := by linarith
  set t : ℝ := Real.log ((1 - s) / s)
  have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hs0).mpr (by linarith))
  have hexp_t : Real.exp t = (1 - s) / s := Real.exp_log (div_pos hs1 hs0)
  have hs_inv : s⁻¹ = 1 + Real.exp t := by
    rw [hexp_t]
    field_simp [hs0.ne']
    ring
  have h1ms_inv : (1 - s)⁻¹ = 1 + Real.exp (-t) := by
    rw [Real.exp_neg, hexp_t, inv_div]
    field_simp [hs1.ne']
    ring
  rcases le_or_gt (2 * t) 1 with ht_le | ht_gt
  · refine ⟨2 * t, ⟨by linarith, ht_le⟩, ?_⟩
    have hrpow : s ^ (-(1 - 2 * t)) * (1 - s) ^ (-(2 * t)) =
        s⁻¹ * Real.exp (-2 * t ^ 2) := by
      have hratio : s / (1 - s) = Real.exp (-t) := by
        rw [Real.exp_neg, hexp_t, inv_div]
      have harg1 : -(1 - 2 * t) = (-1 : ℝ) + 2 * t := by ring
      rw [harg1, Real.rpow_add hs0, Real.rpow_neg_one, Real.rpow_neg hs1.le, mul_assoc,
        ← div_eq_mul_inv (s ^ (2 * t)) ((1 - s) ^ (2 * t)),
        ← Real.div_rpow hs0.le hs1.le, hratio, ← Real.exp_mul]
      congr 2
      ring
    rw [mul_assoc (Real.exp ((2 * t) ^ 2 / 4)), hrpow, ← mul_assoc,
      mul_comm (Real.exp ((2 * t) ^ 2 / 4)) s⁻¹, mul_assoc, ← Real.exp_add]
    have harg : (2 * t) ^ 2 / 4 + (-2 * t ^ 2) = -(t ^ 2) := by ring
    rw [harg, hs_inv, h1ms_inv]
    have hcalc : (1 + Real.exp t) * Real.exp (-(t ^ 2)) + (1 + Real.exp (-t)) =
        (Real.exp (t - t ^ 2) + Real.exp (-t)) + (Real.exp (-(t ^ 2)) + 1) := by
      rw [add_mul, one_mul, ← Real.exp_add, sub_eq_add_neg]
      ring
    rw [hcalc]
    have h1 := exp_sub_sq_add_exp_neg_le_two ht0
    have h2 : Real.exp (-(t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    linarith
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hprod : Real.exp ((1 : ℝ) ^ 2 / 4) * s ^ (-(1 - (1 : ℝ))) * (1 - s) ^ (-(1 : ℝ)) +
        (1 - s)⁻¹ = (Real.exp (1 / 4 : ℝ) + 1) * (1 - s)⁻¹ := by
      norm_num [Real.rpow_neg_one]
      ring
    rw [hprod, h1ms_inv]
    have hexp_neg_t : Real.exp (-t) < 2 / 3 := by
      have hle : Real.exp (-t) ≤ Real.exp (-(1 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact lt_of_le_of_lt hle exp_neg_half_lt_two_thirds
    have hlt1 : Real.exp (1 / 4 : ℝ) + 1 < 7 / 3 := by linarith [exp_quarter_lt_four_thirds]
    have hlt2 : 1 + Real.exp (-t) < 5 / 3 := by linarith
    nlinarith [Real.exp_pos (1 / 4 : ℝ), Real.exp_pos (-t)]

/-- Weighted AM-GM via `log u ≤ u - 1`: for `lam ∈ [0, 1]` and `0 < a, b`,
`a ^ (1 - lam) * b ^ lam ≤ (1 - lam) * a + lam * b`. -/
private theorem rpow_mul_rpow_le_linear {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    a ^ (1 - lam) * b ^ lam ≤ (1 - lam) * a + lam * b := by
  set c : ℝ := (1 - lam) * a + lam * b
  have hc : 0 < c := by
    rcases eq_or_lt_of_le hlam0 with rfl | hlp
    · simpa [c] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hlam1) ha.le) (mul_pos hlp hb)
  have hlog_a : Real.log (a / c) ≤ a / c - 1 := Real.log_le_sub_one_of_pos (div_pos ha hc)
  have hlog_b : Real.log (b / c) ≤ b / c - 1 := Real.log_le_sub_one_of_pos (div_pos hb hc)
  have hcomb : (1 - lam) * Real.log (a / c) + lam * Real.log (b / c) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_a (sub_nonneg.mpr hlam1)
    have h2 := mul_le_mul_of_nonneg_left hlog_b hlam0
    have hsum : (1 - lam) * (a / c - 1) + lam * (b / c - 1) = 0 := by
      have : ((1 - lam) * a + lam * b) / c = 1 := div_self hc.ne'
      linarith [show (1 - lam) * (a / c - 1) + lam * (b / c - 1) =
        ((1 - lam) * a + lam * b) / c - 1 by ring]
    linarith
  have hdiv_le : (a / c) ^ (1 - lam) * (b / c) ^ lam ≤ 1 := by
    calc
      (a / c) ^ (1 - lam) * (b / c) ^ lam
          = Real.exp ((1 - lam) * Real.log (a / c) + lam * Real.log (b / c)) := by
            rw [Real.exp_add, Real.rpow_def_of_pos (div_pos ha hc),
              Real.rpow_def_of_pos (div_pos hb hc)]
            simp [mul_comm]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hcomb
      _ = 1 := Real.exp_zero
  have hfac : a ^ (1 - lam) * b ^ lam = c * ((a / c) ^ (1 - lam) * (b / c) ^ lam) := by
    rw [Real.div_rpow ha.le hc.le, Real.div_rpow hb.le hc.le]
    have hcp : c ^ (1 - lam) * c ^ lam = c := by
      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
    have hc1 : c ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hc2 : c ^ lam ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    calc
      a ^ (1 - lam) * b ^ lam
          = (c ^ (1 - lam) * c ^ lam) * (a ^ (1 - lam) / c ^ (1 - lam) * (b ^ lam / c ^ lam)) := by
            field_simp [hc1, hc2]
      _ = c * (a ^ (1 - lam) / c ^ (1 - lam) * (b ^ lam / c ^ lam)) := by rw [hcp]
  calc
    a ^ (1 - lam) * b ^ lam = c * ((a / c) ^ (1 - lam) * (b / c) ^ lam) := hfac
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hdiv_le hc.le
    _ = (1 - lam) * a + lam * b := by simp [c]

/-- Lower-bound helper for subtype `iInf` over nonempty sets. -/
private theorem le_const_add_weighted_ciInf {α : Type*} {S₀ S₁ : Set α} (hS₀ : S₀.Nonempty)
    (hS₁ : S₁.Nonempty) {f₀ f₁ : α → ℝ} {a c d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : ∀ y₀ ∈ S₀, ∀ y₁ ∈ S₁, a ≤ c + d * f₀ y₀ + e * f₁ y₁) :
    a ≤ c + d * (⨅ y₀ : S₀, f₀ y₀.1) + e * (⨅ y₁ : S₁, f₁ y₁.1) := by
  have : Nonempty S₀ := hS₀.to_subtype
  have : Nonempty S₁ := hS₁.to_subtype
  have step1 : ∀ y₁ : S₁, a - c - e * f₁ y₁.1 ≤ d * ⨅ y₀ : S₀, f₀ y₀.1 := by
    intro y₁
    have hle : ∀ y₀ : S₀, a - c - e * f₁ y₁.1 ≤ d * f₀ y₀.1 := fun y₀ => by
      have := h y₀.1 y₀.2 y₁.1 y₁.2
      linarith
    rcases eq_or_lt_of_le hd with rfl | hdpos
    · simpa using hle ⟨hS₀.some, hS₀.some_mem⟩
    · refine (div_le_iff₀' hdpos).mp ?_
      refine le_ciInf fun y₀ => (div_le_iff₀' hdpos).mpr (hle y₀)
  have step2 : a - c - d * (⨅ y₀ : S₀, f₀ y₀.1) ≤ e * ⨅ y₁ : S₁, f₁ y₁.1 := by
    have hle : ∀ y₁ : S₁, a - c - d * (⨅ y₀ : S₀, f₀ y₀.1) ≤ e * f₁ y₁.1 := fun y₁ => by
      linarith [step1 y₁]
    rcases eq_or_lt_of_le he with rfl | hepos
    · simpa using hle ⟨hS₁.some, hS₁.some_mem⟩
    · refine (div_le_iff₀' hepos).mp ?_
      refine le_ciInf fun y₁ => (div_le_iff₀' hepos).mpr (hle y₁)
  linarith

/-! ## Euclidean Distance Recursion on `BitString (n + 1)` -/

theorem l2DistSqConv_nonneg {n : ℕ} (x : BitString n) (Y : Finset (BitString n))
    (hY : Y.Nonempty) : 0 ≤ l2DistSqConv x Y := by
  let S := convexHull ℝ (bitVec '' (Y : Set (BitString n)))
  have hS : S.Nonempty := ⟨bitVec hY.choose, subset_convexHull _ _ ⟨hY.choose, hY.choose_spec, rfl⟩⟩
  have : Nonempty S := hS.to_subtype
  exact le_ciInf fun y => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem l2DistSqConv_zero {Y : Finset (BitString 0)} (x : BitString 0) :
    l2DistSqConv x Y = 0 := by
  simp [l2DistSqConv_eq]

private theorem bitVec_finCons {n : ℕ} (b : Bool) (z : BitString n) :
    bitVec (Fin.cons b z) = Fin.cons (bitVal ℝ b) (bitVec z) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [bitVec_apply]
  · intro j
    simp [bitVec_apply]

private theorem cons_convexHull_subset {n : ℕ} (c : Bool) {Y : Finset (BitString (n + 1))}
    {Yc : Finset (BitString n)} (hYc : ∀ z ∈ Yc, Fin.cons c z ∈ Y) :
    Fin.cons (bitVal ℝ c) '' convexHull ℝ (bitVec '' (Yc : Set (BitString n))) ⊆
      convexHull ℝ (bitVec '' (Y : Set (BitString (n + 1)))) := by
  let L : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun u : Fin n → ℝ => Fin.cons (bitVal ℝ c) u
      linear :=
        { toFun := fun u : Fin n → ℝ => Fin.cons (0 : ℝ) u
          map_add' := fun u v => by
            funext i
            refine Fin.cases (by simp) (fun j => by simp) i
          map_smul' := fun r u => by
            funext i
            refine Fin.cases (by simp) (fun j => by simp) i }
      map_vadd' := fun u v => by
        funext i
        refine Fin.cases (by simp) (fun j => by simp) i }
  change L '' _ ⊆ _
  rw [AffineMap.image_convexHull]
  refine convexHull_min ?_ (convex_convexHull _ _)
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine subset_convexHull _ _ ⟨Fin.cons c z, hYc z hz, ?_⟩
  funext i
  refine Fin.cases (by simp [L, bitVec_apply]) (fun j => by simp [L, bitVec_apply]) i

private theorem l2DistSqConv_cons_le_single {n : ℕ} (b c : Bool) (x : BitString n)
    {Y : Finset (BitString (n + 1))} {Yc : Finset (BitString n)}
    (hYc : ∀ z ∈ Yc, Fin.cons c z ∈ Y) (hYc_ne : Yc.Nonempty) :
    l2DistSqConv (Fin.cons b x) Y ≤ (bitVal ℝ b - bitVal ℝ c) ^ 2 + l2DistSqConv x Yc := by
  let K := convexHull ℝ (bitVec '' (Y : Set (BitString (n + 1))))
  let Kc := convexHull ℝ (bitVec '' (Yc : Set (BitString n)))
  have hKc_ne : Kc.Nonempty :=
    ⟨bitVec hYc_ne.choose, subset_convexHull _ _ ⟨hYc_ne.choose, hYc_ne.choose_spec, rfl⟩⟩
  have himg : Fin.cons (bitVal ℝ c) '' Kc ⊆ K := cons_convexHull_subset c hYc
  have hpoint : ∀ y ∈ Kc, l2DistSqConv (Fin.cons b x) Y ≤
      (bitVal ℝ b - bitVal ℝ c) ^ 2 + ∑ i : Fin n, (bitVec x i - y i) ^ 2 := by
    intro y hy
    let w : Fin (n + 1) → ℝ := Fin.cons (bitVal ℝ c) y
    have hyK : w ∈ K := himg ⟨y, hy, rfl⟩
    have hbdd : BddBelow
        (Set.range fun v : K => ∑ i : Fin (n + 1), (bitVec (Fin.cons b x) i - v.1 i) ^ 2) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
    have hinf : l2DistSqConv (Fin.cons b x) Y ≤
        ∑ i : Fin (n + 1), (bitVec (Fin.cons b x) i - w i) ^ 2 :=
      ciInf_le hbdd ⟨w, hyK⟩
    refine hinf.trans_eq ?_
    rw [Fin.sum_univ_succ, bitVec_finCons]
    simp [w]
  have hlin := le_const_add_weighted_ciInf hKc_ne hKc_ne
    (f₀ := fun y => ∑ i : Fin n, (bitVec x i - y i) ^ 2)
    (f₁ := fun _ => (0 : ℝ))
    (a := l2DistSqConv (Fin.cons b x) Y) (c := (bitVal ℝ b - bitVal ℝ c) ^ 2)
    (hd := zero_le_one) (he := le_rfl)
    (fun y₀ hy₀ _ _ => by simpa using hpoint y₀ hy₀)
  change l2DistSqConv (Fin.cons b x) Y ≤
      (bitVal ℝ b - bitVal ℝ c) ^ 2 + 1 * (⨅ y₀ : Kc, ∑ i : Fin n, (bitVec x i - y₀.1 i) ^ 2) +
        0 * (⨅ _y₁ : Kc, (0 : ℝ)) at hlin
  simpa [l2DistSqConv_eq, Kc] using hlin

private theorem l2DistSqConv_cons_le_comb {n : ℕ} (b : Bool) (x : BitString n)
    {Y : Finset (BitString (n + 1))} {Y₀ Y₁ : Finset (BitString n)}
    (hY₀ : ∀ z ∈ Y₀, Fin.cons false z ∈ Y) (hY₁ : ∀ z ∈ Y₁, Fin.cons true z ∈ Y)
    (hY₀_ne : Y₀.Nonempty) (hY₁_ne : Y₁.Nonempty) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    l2DistSqConv (Fin.cons b x) Y ≤
      (if b then 1 - lam else lam) ^ 2 +
        (1 - lam) * l2DistSqConv x Y₀ + lam * l2DistSqConv x Y₁ := by
  let K := convexHull ℝ (bitVec '' (Y : Set (BitString (n + 1))))
  let K₀ := convexHull ℝ (bitVec '' (Y₀ : Set (BitString n)))
  let K₁ := convexHull ℝ (bitVec '' (Y₁ : Set (BitString n)))
  have hK₀_ne : K₀.Nonempty :=
    ⟨bitVec hY₀_ne.choose, subset_convexHull _ _ ⟨hY₀_ne.choose, hY₀_ne.choose_spec, rfl⟩⟩
  have hK₁_ne : K₁.Nonempty :=
    ⟨bitVec hY₁_ne.choose, subset_convexHull _ _ ⟨hY₁_ne.choose, hY₁_ne.choose_spec, rfl⟩⟩
  have hpoint : ∀ y₀ ∈ K₀, ∀ y₁ ∈ K₁,
      l2DistSqConv (Fin.cons b x) Y ≤
        (if b then 1 - lam else lam) ^ 2 +
          (1 - lam) * (∑ i : Fin n, (bitVec x i - y₀ i) ^ 2) +
          lam * (∑ i : Fin n, (bitVec x i - y₁ i) ^ 2) := by
    intro y₀ hy₀ y₁ hy₁
    have hy₀K : Fin.cons (bitVal ℝ false) y₀ ∈ K := cons_convexHull_subset false hY₀ ⟨y₀, hy₀, rfl⟩
    have hy₁K : Fin.cons (bitVal ℝ true) y₁ ∈ K := cons_convexHull_subset true hY₁ ⟨y₁, hy₁, rfl⟩
    let w : Fin (n + 1) → ℝ :=
      (1 - lam) • Fin.cons (bitVal ℝ false) y₀ + lam • Fin.cons (bitVal ℝ true) y₁
    have hwK : w ∈ K :=
      (convex_convexHull _ _) hy₀K hy₁K (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
    have hbdd : BddBelow
        (Set.range fun v : K => ∑ i : Fin (n + 1), (bitVec (Fin.cons b x) i - v.1 i) ^ 2) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
    have hinf : l2DistSqConv (Fin.cons b x) Y ≤
        ∑ i : Fin (n + 1), (bitVec (Fin.cons b x) i - w i) ^ 2 :=
      ciInf_le hbdd ⟨w, hwK⟩
    have hw0 : (bitVec (Fin.cons b x) 0 - w 0) ^ 2 = (if b then 1 - lam else lam) ^ 2 := by
      cases b <;> simp [w, bitVec_apply]
    have hwi : ∀ i : Fin n,
        (bitVec (Fin.cons b x) i.succ - w i.succ) ^ 2 ≤
          (1 - lam) * (bitVec x i - y₀ i) ^ 2 + lam * (bitVec x i - y₁ i) ^ 2 := by
      intro i
      have hdiff : bitVec (Fin.cons b x) i.succ - w i.succ =
          (1 - lam) * (bitVec x i - y₀ i) + lam * (bitVec x i - y₁ i) := by
        simp only [w, bitVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
        ring
      rw [hdiff]
      have hsq : 0 ≤ lam * (1 - lam) * ((bitVec x i - y₀ i) - (bitVec x i - y₁ i)) ^ 2 :=
        mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam1)) (sq_nonneg _)
      nlinarith
    calc
      l2DistSqConv (Fin.cons b x) Y ≤ ∑ i : Fin (n + 1), (bitVec (Fin.cons b x) i - w i) ^ 2 := hinf
      _ = (bitVec (Fin.cons b x) 0 - w 0) ^ 2 +
            ∑ i : Fin n, (bitVec (Fin.cons b x) i.succ - w i.succ) ^ 2 := by
          rw [Fin.sum_univ_succ]
      _ ≤ (if b then 1 - lam else lam) ^ 2 +
            ∑ i : Fin n, ((1 - lam) * (bitVec x i - y₀ i) ^ 2 + lam * (bitVec x i - y₁ i) ^ 2) := by
          rw [hw0]
          exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => hwi i)
      _ = (if b then 1 - lam else lam) ^ 2 +
            (1 - lam) * (∑ i : Fin n, (bitVec x i - y₀ i) ^ 2) +
            lam * (∑ i : Fin n, (bitVec x i - y₁ i) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  exact le_const_add_weighted_ciInf hK₀_ne hK₁_ne
    (f₀ := fun y₀ => ∑ i : Fin n, (bitVec x i - y₀ i) ^ 2)
    (f₁ := fun y₁ => ∑ i : Fin n, (bitVec x i - y₁ i) ^ 2)
    (a := l2DistSqConv (Fin.cons b x) Y)
    (c := (if b then 1 - lam else lam) ^ 2)
    (d := 1 - lam) (e := lam)
    (sub_nonneg.mpr hlam1) hlam0 hpoint

/-! ## Inductive Exponential Moment Bound and Theorem 31 -/

/-- **Talagrand exponential-moment bound**: for every nonempty `Y ⊆ {0, 1}^n`,
`∑ x : BitString n, exp (d_2(x, conv(Y))^2 / 4) ≤ 2 ^ (2 * n) / |Y|`. -/
theorem sum_exp_l2DistSqConv_le : ∀ (n : ℕ) (Y : Finset (BitString n)),
    Y.Nonempty →
      ∑ x : BitString n, Real.exp (l2DistSqConv x Y / 4) ≤ (2 : ℝ) ^ (2 * n) / (Y.card : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro Y hY
    have hYcard : Y.card = 1 := by
      have hle : Y.card ≤ 1 := by
        simpa using Finset.card_le_univ Y
      have hge : 1 ≤ Y.card := Finset.card_pos.mpr hY
      omega
    have hx : (∑ x : BitString 0, Real.exp (l2DistSqConv x Y / 4)) = 1 := by
      have huniq : (Finset.univ : Finset (BitString 0)) = {fun _ => false} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i => i.elim0
      rw [huniq, Finset.sum_singleton, l2DistSqConv_zero, zero_div, Real.exp_zero]
    rw [hx, hYcard]
    norm_num
  | succ n ih =>
    intro Y hY
    classical
    let Y₀ : Finset (BitString n) := Finset.univ.filter fun z => Fin.cons false z ∈ Y
    let Y₁ : Finset (BitString n) := Finset.univ.filter fun z => Fin.cons true z ∈ Y
    have hY₀_sub : ∀ z ∈ Y₀, Fin.cons false z ∈ Y := fun z hz => (Finset.mem_filter.mp hz).2
    have hY₁_sub : ∀ z ∈ Y₁, Fin.cons true z ∈ Y := fun z hz => (Finset.mem_filter.mp hz).2
    have hY_card : Y.card = Y₀.card + Y₁.card := by
      let e : BitString (n + 1) ≃ Bool × BitString n := (Fin.consEquiv (fun _ => Bool)).symm
      have he : Y.card = (Y.map e.toEmbedding).card := (Finset.card_map _).symm
      have hpart : (Y.map e.toEmbedding) =
          (Y₀.map ⟨fun z => (false, z), fun _ _ h => by simpa using h⟩) ∪
            (Y₁.map ⟨fun z => (true, z), fun _ _ h => by simpa using h⟩) := by
        ext ⟨b, z⟩
        simp only [Finset.mem_map, Finset.mem_union, e, Equiv.toEmbedding_apply]
        cases b
        · constructor
          · rintro ⟨w, hw, hwz⟩
            have hw' : w = Fin.cons false z :=
              ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm_apply_eq.mp hwz)
            refine Or.inl ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rwa [← hw']
          · rintro (⟨a, ha, ha'⟩ | ⟨a, _, ha'⟩)
            · have haz : z = a := (congrArg Prod.snd ha').symm
              subst haz
              refine ⟨Fin.cons false z, (Finset.mem_filter.mp ha).2, ?_⟩
              exact (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm_apply_apply (false, z)
            · exact absurd (congrArg Prod.fst ha') Bool.noConfusion
        · constructor
          · rintro ⟨w, hw, hwz⟩
            have hw' : w = Fin.cons true z :=
              ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm_apply_eq.mp hwz)
            refine Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rwa [← hw']
          · rintro (⟨a, _, ha'⟩ | ⟨a, ha, ha'⟩)
            · exact absurd (congrArg Prod.fst ha') Bool.noConfusion
            · have haz : z = a := (congrArg Prod.snd ha').symm
              subst haz
              refine ⟨Fin.cons true z, (Finset.mem_filter.mp ha).2, ?_⟩
              exact (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).symm_apply_apply (true, z)
      have hdisj : Disjoint
          (Y₀.map ⟨fun z => (false, z), fun _ _ h => by simpa using h⟩)
          (Y₁.map ⟨fun z => (true, z), fun _ _ h => by simpa using h⟩) := by
        rw [Finset.disjoint_left]
        rintro ⟨b, z⟩ h0 h1
        simp only [Finset.mem_map] at h0 h1
        rcases h0 with ⟨_, _, h0'⟩
        rcases h1 with ⟨_, _, h1'⟩
        have : false = true := congrArg Prod.fst (h0'.trans h1'.symm)
        contradiction
      rw [he, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hsplit_sum :
        (∑ x : BitString (n + 1), Real.exp (l2DistSqConv x Y / 4)) =
          (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)) +
            (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4)) := by
      have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
        (fun p : Bool × BitString n => Real.exp (l2DistSqConv (Fin.cons p.1 p.2) Y / 4))
        (fun x : BitString (n + 1) => Real.exp (l2DistSqConv x Y / 4))
        (fun _ => rfl)
      rw [← he, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
    rw [hsplit_sum]
    by_cases hY₀_ne : Y₀.Nonempty
    · by_cases hY₁_ne : Y₁.Nonempty
      · -- Both `Y₀` and `Y₁` nonempty
        have hY₀pos : (0 : ℝ) < (Y₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY₀_ne)
        have hY₁pos : (0 : ℝ) < (Y₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY₁_ne)
        set M₀ : ℝ := (2 : ℝ) ^ (2 * n) / (Y₀.card : ℝ)
        set M₁ : ℝ := (2 : ℝ) ^ (2 * n) / (Y₁.card : ℝ)
        have hM₀pos : 0 < M₀ := by positivity
        have hM₁pos : 0 < M₁ := by positivity
        have ih₀ : ∑ x : BitString n, Real.exp (l2DistSqConv x Y₀ / 4) ≤ M₀ := ih Y₀ hY₀_ne
        have ih₁ : ∑ x : BitString n, Real.exp (l2DistSqConv x Y₁ / 4) ≤ M₁ := ih Y₁ hY₁_ne
        let r : ℝ := (Y₀.card : ℝ) / (Y.card : ℝ)
        have hr0 : 0 < r := div_pos hY₀pos hYpos
        have hr1 : r < 1 := by
          have : (Y₀.card : ℝ) < (Y.card : ℝ) := by
            have h1 : (Y₀.card : ℝ) + (Y₁.card : ℝ) = (Y.card : ℝ) := by
              exact_mod_cast hY_card.symm
            linarith
          exact (div_lt_one hYpos).mpr this
        have h1mr : 1 - r = (Y₁.card : ℝ) / (Y.card : ℝ) := by
          have h1 : (Y₀.card : ℝ) + (Y₁.card : ℝ) = (Y.card : ℝ) := by
            exact_mod_cast hY_card.symm
          dsimp only [r]
          field_simp [hYpos.ne']
          linarith
        obtain ⟨lam₀, lam₁, ⟨hlam₀0, hlam₀1⟩, ⟨hlam₁0, hlam₁1⟩, htal⟩ :=
          exists_talagrand_weights hr0 hr1
        have hstep₀ :
            ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
              ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) *
                (Real.exp (lam₀ ^ 2 / 4) * r ^ (-(1 - lam₀)) * (1 - r) ^ (-lam₀)) := by
          have hterm : ∀ x : BitString n,
              Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
                Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                  ((1 - lam₀) * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀) +
                    lam₀ * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁)) := by
            intro x
            have hd := l2DistSqConv_cons_le_comb false x hY₀_sub hY₁_sub hY₀_ne hY₁_ne hlam₀0 hlam₀1
            simp only [Bool.false_eq_true, ↓reduceIte] at hd
            have hexp : Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
                Real.exp (lam₀ ^ 2 / 4) *
                  ((Real.exp (l2DistSqConv x Y₀ / 4)) ^ (1 - lam₀) *
                    (Real.exp (l2DistSqConv x Y₁ / 4)) ^ lam₀) := by
              calc
                Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)
                    ≤ Real.exp ((lam₀ ^ 2 + (1 - lam₀) * l2DistSqConv x Y₀ +
                        lam₀ * l2DistSqConv x Y₁) / 4) := Real.exp_le_exp.mpr (by linarith)
                _ = Real.exp (lam₀ ^ 2 / 4) *
                      (Real.exp ((1 - lam₀) * (l2DistSqConv x Y₀ / 4)) *
                        Real.exp (lam₀ * (l2DistSqConv x Y₁ / 4))) := by
                    rw [← Real.exp_add, ← Real.exp_add]
                    congr 1; ring
                _ = Real.exp (lam₀ ^ 2 / 4) *
                      ((Real.exp (l2DistSqConv x Y₀ / 4)) ^ (1 - lam₀) *
                        (Real.exp (l2DistSqConv x Y₁ / 4)) ^ lam₀) := by
                    rw [Real.rpow_def_of_pos (Real.exp_pos _),
                      Real.rpow_def_of_pos (Real.exp_pos _),
                      Real.log_exp, Real.log_exp, mul_comm (l2DistSqConv x Y₀ / 4),
                      mul_comm (l2DistSqConv x Y₁ / 4)]
            have ha := div_pos (Real.exp_pos (l2DistSqConv x Y₀ / 4)) hM₀pos
            have hb := div_pos (Real.exp_pos (l2DistSqConv x Y₁ / 4)) hM₁pos
            have ham := rpow_mul_rpow_le_linear ha hb hlam₀0 hlam₀1
            have hfac : (Real.exp (l2DistSqConv x Y₀ / 4)) ^ (1 - lam₀) *
                  (Real.exp (l2DistSqConv x Y₁ / 4)) ^ lam₀ =
                M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                  ((Real.exp (l2DistSqConv x Y₀ / 4) / M₀) ^ (1 - lam₀) *
                    (Real.exp (l2DistSqConv x Y₁ / 4) / M₁) ^ lam₀) := by
              rw [Real.div_rpow (Real.exp_pos _).le hM₀pos.le,
                Real.div_rpow (Real.exp_pos _).le hM₁pos.le]
              field_simp [(Real.rpow_pos_of_pos hM₀pos _).ne',
                (Real.rpow_pos_of_pos hM₁pos _).ne']
            calc
              Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)
                  ≤ Real.exp (lam₀ ^ 2 / 4) *
                      ((Real.exp (l2DistSqConv x Y₀ / 4)) ^ (1 - lam₀) *
                        (Real.exp (l2DistSqConv x Y₁ / 4)) ^ lam₀) := hexp
              _ = Real.exp (lam₀ ^ 2 / 4) * (M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                    ((Real.exp (l2DistSqConv x Y₀ / 4) / M₀) ^ (1 - lam₀) *
                      (Real.exp (l2DistSqConv x Y₁ / 4) / M₁) ^ lam₀)) := by rw [hfac]
              _ ≤ Real.exp (lam₀ ^ 2 / 4) * (M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                    ((1 - lam₀) * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀) +
                      lam₀ * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (lam₀ ^ 2 / 4)).le
                  exact mul_le_mul_of_nonneg_left ham
                    (mul_nonneg (Real.rpow_nonneg hM₀pos.le _) (Real.rpow_nonneg hM₁pos.le _))
              _ = Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                    ((1 - lam₀) * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀) +
                      lam₀ * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁)) := by ring
          have hsum_le :
              ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
                Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ := by
            calc
              ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)
                  ≤ ∑ x : BitString n,
                      Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                        ((1 - lam₀) * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀) +
                          lam₀ * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁)) :=
                    Finset.sum_le_sum fun x _ => hterm x
              _ = Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                    ((1 - lam₀) * ((∑ x : BitString n, Real.exp (l2DistSqConv x Y₀ / 4)) / M₀) +
                      lam₀ * ((∑ x : BitString n, Real.exp (l2DistSqConv x Y₁ / 4)) / M₁)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                    ← Finset.mul_sum]
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
              _ ≤ Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ *
                    ((1 - lam₀) * 1 + lam₀ * 1) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left ((div_le_one hM₀pos).mpr ih₀)
                      (sub_nonneg.mpr hlam₀1))
                    (mul_le_mul_of_nonneg_left ((div_le_one hM₁pos).mpr ih₁) hlam₀0)
              _ = Real.exp (lam₀ ^ 2 / 4) * M₀ ^ (1 - lam₀) * M₁ ^ lam₀ := by ring
          have hM_eq : M₀ ^ (1 - lam₀) * M₁ ^ lam₀ =
              ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * (r ^ (-(1 - lam₀)) * (1 - r) ^ (-lam₀)) := by
            have hM₀' : M₀ = ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * r⁻¹ := by
              dsimp only [M₀, r]; field_simp [hY₀pos.ne', hYpos.ne']
            have hM₁' : M₁ = ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * (1 - r)⁻¹ := by
              rw [h1mr]; dsimp only [M₁]; field_simp [hY₁pos.ne', hYpos.ne']
            have hposC : (0 : ℝ) < (2 : ℝ) ^ (2 * n) / (Y.card : ℝ) := by positivity
            rw [hM₀', hM₁', Real.mul_rpow hposC.le (inv_nonneg.mpr hr0.le),
              Real.mul_rpow hposC.le (inv_nonneg.mpr (sub_pos.mpr hr1).le),
              Real.inv_rpow hr0.le, Real.inv_rpow (sub_pos.mpr hr1).le,
              ← Real.rpow_neg hr0.le, ← Real.rpow_neg (sub_pos.mpr hr1).le]
            calc
              ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ (1 - lam₀) * r ^ (-(1 - lam₀)) *
                  (((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ lam₀ * (1 - r) ^ (-lam₀))
                  = (((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ (1 - lam₀) *
                      ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ lam₀) *
                      (r ^ (-(1 - lam₀)) * (1 - r) ^ (-lam₀)) := by ring
              _ = ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) *
                    (r ^ (-(1 - lam₀)) * (1 - r) ^ (-lam₀)) := by
                  rw [← Real.rpow_add hposC, sub_add_cancel, Real.rpow_one]
          refine hsum_le.trans_eq ?_
          rw [mul_assoc (Real.exp (lam₀ ^ 2 / 4)), hM_eq]
          ring
        have hstep₁ :
            ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
              ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) *
                (Real.exp (lam₁ ^ 2 / 4) * (1 - r) ^ (-(1 - lam₁)) * r ^ (-lam₁)) := by
          have hterm : ∀ x : BitString n,
              Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
                Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                  ((1 - lam₁) * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁) +
                    lam₁ * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀)) := by
            intro x
            have hd := l2DistSqConv_cons_le_comb true x hY₀_sub hY₁_sub hY₀_ne hY₁_ne
              (sub_nonneg.mpr hlam₁1) (by linarith)
            simp only [↓reduceIte, sub_sub_cancel] at hd
            have hexp : Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
                Real.exp (lam₁ ^ 2 / 4) *
                  ((Real.exp (l2DistSqConv x Y₁ / 4)) ^ (1 - lam₁) *
                    (Real.exp (l2DistSqConv x Y₀ / 4)) ^ lam₁) := by
              calc
                Real.exp (l2DistSqConv (Fin.cons true x) Y / 4)
                    ≤ Real.exp ((lam₁ ^ 2 + (1 - lam₁) * l2DistSqConv x Y₁ +
                        lam₁ * l2DistSqConv x Y₀) / 4) := Real.exp_le_exp.mpr (by linarith)
                _ = Real.exp (lam₁ ^ 2 / 4) *
                      (Real.exp ((1 - lam₁) * (l2DistSqConv x Y₁ / 4)) *
                        Real.exp (lam₁ * (l2DistSqConv x Y₀ / 4))) := by
                    rw [← Real.exp_add, ← Real.exp_add]
                    congr 1; ring
                _ = Real.exp (lam₁ ^ 2 / 4) *
                      ((Real.exp (l2DistSqConv x Y₁ / 4)) ^ (1 - lam₁) *
                        (Real.exp (l2DistSqConv x Y₀ / 4)) ^ lam₁) := by
                    rw [Real.rpow_def_of_pos (Real.exp_pos _),
                      Real.rpow_def_of_pos (Real.exp_pos _),
                      Real.log_exp, Real.log_exp, mul_comm (l2DistSqConv x Y₁ / 4),
                      mul_comm (l2DistSqConv x Y₀ / 4)]
            have ha := div_pos (Real.exp_pos (l2DistSqConv x Y₁ / 4)) hM₁pos
            have hb := div_pos (Real.exp_pos (l2DistSqConv x Y₀ / 4)) hM₀pos
            have ham := rpow_mul_rpow_le_linear ha hb hlam₁0 hlam₁1
            have hfac : (Real.exp (l2DistSqConv x Y₁ / 4)) ^ (1 - lam₁) *
                  (Real.exp (l2DistSqConv x Y₀ / 4)) ^ lam₁ =
                M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                  ((Real.exp (l2DistSqConv x Y₁ / 4) / M₁) ^ (1 - lam₁) *
                    (Real.exp (l2DistSqConv x Y₀ / 4) / M₀) ^ lam₁) := by
              rw [Real.div_rpow (Real.exp_pos _).le hM₁pos.le,
                Real.div_rpow (Real.exp_pos _).le hM₀pos.le]
              field_simp [(Real.rpow_pos_of_pos hM₁pos _).ne',
                (Real.rpow_pos_of_pos hM₀pos _).ne']
            calc
              Real.exp (l2DistSqConv (Fin.cons true x) Y / 4)
                  ≤ Real.exp (lam₁ ^ 2 / 4) *
                      ((Real.exp (l2DistSqConv x Y₁ / 4)) ^ (1 - lam₁) *
                        (Real.exp (l2DistSqConv x Y₀ / 4)) ^ lam₁) := hexp
              _ = Real.exp (lam₁ ^ 2 / 4) * (M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                    ((Real.exp (l2DistSqConv x Y₁ / 4) / M₁) ^ (1 - lam₁) *
                      (Real.exp (l2DistSqConv x Y₀ / 4) / M₀) ^ lam₁)) := by rw [hfac]
              _ ≤ Real.exp (lam₁ ^ 2 / 4) * (M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                    ((1 - lam₁) * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁) +
                      lam₁ * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (lam₁ ^ 2 / 4)).le
                  exact mul_le_mul_of_nonneg_left ham
                    (mul_nonneg (Real.rpow_nonneg hM₁pos.le _) (Real.rpow_nonneg hM₀pos.le _))
              _ = Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                    ((1 - lam₁) * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁) +
                      lam₁ * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀)) := by ring
          have hsum_le :
              ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
                Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ := by
            calc
              ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4)
                  ≤ ∑ x : BitString n,
                      Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                        ((1 - lam₁) * (Real.exp (l2DistSqConv x Y₁ / 4) / M₁) +
                          lam₁ * (Real.exp (l2DistSqConv x Y₀ / 4) / M₀)) :=
                    Finset.sum_le_sum fun x _ => hterm x
              _ = Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                    ((1 - lam₁) * ((∑ x : BitString n, Real.exp (l2DistSqConv x Y₁ / 4)) / M₁) +
                      lam₁ * ((∑ x : BitString n, Real.exp (l2DistSqConv x Y₀ / 4)) / M₀)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                    ← Finset.mul_sum]
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
              _ ≤ Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ *
                    ((1 - lam₁) * 1 + lam₁ * 1) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left ((div_le_one hM₁pos).mpr ih₁)
                      (sub_nonneg.mpr hlam₁1))
                    (mul_le_mul_of_nonneg_left ((div_le_one hM₀pos).mpr ih₀) hlam₁0)
              _ = Real.exp (lam₁ ^ 2 / 4) * M₁ ^ (1 - lam₁) * M₀ ^ lam₁ := by ring
          have hM_eq : M₁ ^ (1 - lam₁) * M₀ ^ lam₁ =
              ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * ((1 - r) ^ (-(1 - lam₁)) * r ^ (-lam₁)) := by
            have hM₀' : M₀ = ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * r⁻¹ := by
              dsimp only [M₀, r]; field_simp [hY₀pos.ne', hYpos.ne']
            have hM₁' : M₁ = ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * (1 - r)⁻¹ := by
              rw [h1mr]; dsimp only [M₁]; field_simp [hY₁pos.ne', hYpos.ne']
            have hposC : (0 : ℝ) < (2 : ℝ) ^ (2 * n) / (Y.card : ℝ) := by positivity
            rw [hM₁', hM₀', Real.mul_rpow hposC.le (inv_nonneg.mpr (sub_pos.mpr hr1).le),
              Real.mul_rpow hposC.le (inv_nonneg.mpr hr0.le),
              Real.inv_rpow (sub_pos.mpr hr1).le, Real.inv_rpow hr0.le,
              ← Real.rpow_neg (sub_pos.mpr hr1).le, ← Real.rpow_neg hr0.le]
            calc
              ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ (1 - lam₁) * (1 - r) ^ (-(1 - lam₁)) *
                  (((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ lam₁ * r ^ (-lam₁))
                  = (((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ (1 - lam₁) *
                      ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) ^ lam₁) *
                      ((1 - r) ^ (-(1 - lam₁)) * r ^ (-lam₁)) := by ring
              _ = ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) *
                    ((1 - r) ^ (-(1 - lam₁)) * r ^ (-lam₁)) := by
                  rw [← Real.rpow_add hposC, sub_add_cancel, Real.rpow_one]
          refine hsum_le.trans_eq ?_
          rw [mul_assoc (Real.exp (lam₁ ^ 2 / 4)), hM_eq]
          ring
        calc
          (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)) +
              (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4))
              ≤ ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) *
                  (Real.exp (lam₀ ^ 2 / 4) * r ^ (-(1 - lam₀)) * (1 - r) ^ (-lam₀) +
                    Real.exp (lam₁ ^ 2 / 4) * (1 - r) ^ (-(1 - lam₁)) * r ^ (-lam₁)) := by
                rw [mul_add]; exact add_le_add hstep₀ hstep₁
          _ ≤ ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) * 4 :=
              mul_le_mul_of_nonneg_left htal (by positivity)
          _ = (2 : ℝ) ^ (2 * (n + 1)) / (Y.card : ℝ) := by
              rw [mul_add, pow_add]; norm_num; ring
      · -- `Y₁` empty, `Y₀` nonempty
        have hY₁_0 : Y₁.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hY₁_ne)
        have hcard_eq : (Y₀.card : ℝ) = (Y.card : ℝ) := by
          exact_mod_cast (show Y₀.card = Y.card by omega)
        have ih₀ := ih Y₀ hY₀_ne
        rw [hcard_eq] at ih₀
        have h0 : ∀ x : BitString n,
            Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
              Real.exp (l2DistSqConv x Y₀ / 4) := fun x => by
          refine Real.exp_le_exp.mpr ?_
          have h := l2DistSqConv_cons_le_single false false x hY₀_sub hY₀_ne
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add] at h
          linarith
        have h1 : ∀ x : BitString n,
            Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
              Real.exp (1 / 4 : ℝ) * Real.exp (l2DistSqConv x Y₀ / 4) := fun x => by
          have h := l2DistSqConv_cons_le_single true false x hY₀_sub hY₀_ne
          have hdiff : (bitVal ℝ true - bitVal ℝ false) ^ 2 = (1 : ℝ) := by norm_num
          rw [hdiff] at h
          calc
            Real.exp (l2DistSqConv (Fin.cons true x) Y / 4)
                ≤ Real.exp ((1 + l2DistSqConv x Y₀) / 4) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (1 / 4 : ℝ) * Real.exp (l2DistSqConv x Y₀ / 4) := by
                rw [← Real.exp_add]; congr 1; ring
        have hsum0 : ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
            (2 : ℝ) ^ (2 * n) / (Y.card : ℝ) :=
          (Finset.sum_le_sum fun x _ => h0 x).trans ih₀
        have hsum1 : ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
            Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) := by
          calc
            ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4)
                ≤ ∑ x : BitString n, Real.exp (1 / 4 : ℝ) * Real.exp (l2DistSqConv x Y₀ / 4) :=
                  Finset.sum_le_sum fun x _ => h1 x
            _ = Real.exp (1 / 4 : ℝ) * ∑ x : BitString n, Real.exp (l2DistSqConv x Y₀ / 4) := by
                  rw [← Finset.mul_sum]
            _ ≤ Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left ih₀ (Real.exp_pos _).le
        have h4 : 1 + Real.exp (1 / 4 : ℝ) ≤ 4 := by linarith [exp_quarter_lt_four_thirds]
        calc
          (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)) +
              (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4))
              ≤ (1 + Real.exp (1 / 4 : ℝ)) * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) := by
                linarith
          _ ≤ 4 * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (2 : ℝ) ^ (2 * (n + 1)) / (Y.card : ℝ) := by
              rw [mul_add, pow_add]; norm_num; ring
    · -- `Y₀` empty, hence `Y₁` nonempty
      have hY₀_0 : Y₀.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hY₀_ne)
      have hY_pos : 0 < Y.card := Finset.card_pos.mpr hY
      have hY₁_ne : Y₁.Nonempty := Finset.card_pos.mp (by omega)
      have hcard_eq : (Y₁.card : ℝ) = (Y.card : ℝ) := by
        exact_mod_cast (show Y₁.card = Y.card by omega)
      have ih₁ := ih Y₁ hY₁_ne
      rw [hcard_eq] at ih₁
      have h0 : ∀ x : BitString n,
          Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
            Real.exp (1 / 4 : ℝ) * Real.exp (l2DistSqConv x Y₁ / 4) := fun x => by
        have h := l2DistSqConv_cons_le_single false true x hY₁_sub hY₁_ne
        have hdiff : (bitVal ℝ false - bitVal ℝ true) ^ 2 = (1 : ℝ) := by norm_num
        rw [hdiff] at h
        calc
          Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)
              ≤ Real.exp ((1 + l2DistSqConv x Y₁) / 4) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (1 / 4 : ℝ) * Real.exp (l2DistSqConv x Y₁ / 4) := by
              rw [← Real.exp_add]; congr 1; ring
      have h1 : ∀ x : BitString n,
          Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
            Real.exp (l2DistSqConv x Y₁ / 4) := fun x => by
        refine Real.exp_le_exp.mpr ?_
        have h := l2DistSqConv_cons_le_single true true x hY₁_sub hY₁_ne
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add] at h
        linarith
      have hsum0 : ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4) ≤
          Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) := by
        calc
          ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)
              ≤ ∑ x : BitString n, Real.exp (1 / 4 : ℝ) * Real.exp (l2DistSqConv x Y₁ / 4) :=
                Finset.sum_le_sum fun x _ => h0 x
          _ = Real.exp (1 / 4 : ℝ) * ∑ x : BitString n, Real.exp (l2DistSqConv x Y₁ / 4) := by
                rw [← Finset.mul_sum]
          _ ≤ Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) :=
                mul_le_mul_of_nonneg_left ih₁ (Real.exp_pos _).le
      have hsum1 : ∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4) ≤
          (2 : ℝ) ^ (2 * n) / (Y.card : ℝ) :=
        (Finset.sum_le_sum fun x _ => h1 x).trans ih₁
      have h4 : Real.exp (1 / 4 : ℝ) + 1 ≤ 4 := by linarith [exp_quarter_lt_four_thirds]
      calc
        (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons false x) Y / 4)) +
            (∑ x : BitString n, Real.exp (l2DistSqConv (Fin.cons true x) Y / 4))
            ≤ (Real.exp (1 / 4 : ℝ) + 1) * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) := by
              linarith
        _ ≤ 4 * ((2 : ℝ) ^ (2 * n) / (Y.card : ℝ)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (2 : ℝ) ^ (2 * (n + 1)) / (Y.card : ℝ) := by
            rw [mul_add, pow_add]; norm_num; ring

/-- **Theorem 31** (Talagrand's convex-distance inequality on `{0, 1}^n`):
if `X, Y ⊆ {0, 1}^n` and `d_2(x, conv(Y)) ≥ λ` for all `x ∈ X` (with `λ ≥ 0`), then
`|X| * |Y| / 2 ^ (2 * n) ≤ exp (-λ ^ 2 / 4)`. -/
theorem talagrand_cube {n : ℕ} (X Y : Finset (BitString n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hdist : ∀ x ∈ X, lam ≤ l2DistConv x Y) :
    (X.card : ℝ) * (Y.card : ℝ) / (2 : ℝ) ^ (2 * n) ≤ Real.exp (-lam ^ 2 / 4) := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · have hsum := sum_exp_l2DistSqConv_le n Y hY
      have hexp_le : (X.card : ℝ) * Real.exp (lam ^ 2 / 4) ≤
          ∑ x ∈ X, Real.exp (l2DistSqConv x Y / 4) := by
        calc
          (X.card : ℝ) * Real.exp (lam ^ 2 / 4) = ∑ _x ∈ X, Real.exp (lam ^ 2 / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ X, Real.exp (l2DistSqConv x Y / 4) := by
            refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
            have hdx := hdist x hx
            have hsq : lam ^ 2 ≤ l2DistSqConv x Y := by
              have h0 := l2DistSqConv_nonneg x Y hY
              have h2 := pow_le_pow_left₀ hlam hdx 2
              simpa [l2DistConv_eq, Real.sq_sqrt h0] using h2
            linarith
      have hsub : ∑ x ∈ X, Real.exp (l2DistSqConv x Y / 4) ≤
          ∑ x : BitString n, Real.exp (l2DistSqConv x Y / 4) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => (Real.exp_pos _).le
      have hcomb : (X.card : ℝ) * Real.exp (lam ^ 2 / 4) ≤ (2 : ℝ) ^ (2 * n) / (Y.card : ℝ) :=
        hexp_le.trans (hsub.trans hsum)
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
      have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
      have hmul : (X.card : ℝ) * (Y.card : ℝ) * Real.exp (lam ^ 2 / 4) ≤ (2 : ℝ) ^ (2 * n) := by
        have := (le_div_iff₀ hYpos).mp hcomb
        linarith
      have hexp_neg : Real.exp (-lam ^ 2 / 4) = (Real.exp (lam ^ 2 / 4))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [hexp_neg]
      refine (div_le_iff₀ hpowpos).mpr ?_
      have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.exp_pos (lam ^ 2 / 4)).le)
      have hne : Real.exp (lam ^ 2 / 4) ≠ 0 := (Real.exp_pos _).ne'
      calc
        (X.card : ℝ) * (Y.card : ℝ)
            = (Real.exp (lam ^ 2 / 4))⁻¹ *
                ((X.card : ℝ) * (Y.card : ℝ) * Real.exp (lam ^ 2 / 4)) := by
              field_simp [hne]
        _ ≤ (Real.exp (lam ^ 2 / 4))⁻¹ * (2 : ℝ) ^ (2 * n) := hmul2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hY]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
      exact (Real.exp_pos _).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
    exact (Real.exp_pos _).le

end Papers.lipics_itcs_2023_84
