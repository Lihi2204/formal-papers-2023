module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_19338.Functionals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type III Kernel Identities, Bernstein Tools, and Concavity Bounds

This module provides the exact algebraic expansions for type III two-point measures
`((1 - φ) / (1 - x)) δ_x + ((φ - x) / (1 - x)) δ_1`, the quadratic concavity identity in `q`,
reusable `Real.negMulLog` / `Real.log` / Bernstein polynomial bounds, and non-positivity of
`typeIIILead k m x` (`arXiv:2305.19338v2`, Sections 1 and 6).

## Main declarations

* `Papers.arxiv_2305_19338.typeIIILead`: leading `q * (1 - q)` kernel coefficient for type III
  two-point measures.
* `Papers.arxiv_2305_19338.F_km_twoPointProb_typeIII_quad`,
  `Papers.arxiv_2305_19338.F_km_twoPointProb_typeIII_concaveOn`,
  `Papers.arxiv_2305_19338.F_km_twoPointProb_typeIII_ge_convexComb`: quadratic expansion and
  concavity reduction in `q` when `typeIIILead k m x ≤ 0`.
* `Papers.arxiv_2305_19338.typeIIILead_eq`, `Papers.arxiv_2305_19338.typeIIIFScaled_eq`,
  `Papers.arxiv_2305_19338.typeIIIScaled_eq`: exact `Real.negMulLog` and `Real.log (k / m)`
  expansions for `typeIIILead` and `(1 - x) ^ 2 * F_{k,m}`.
* `Papers.arxiv_2305_19338.negMulLog_tangent_le`,
  `Papers.arxiv_2305_19338.negMulLog_ge_quad_cubic`,
  `Papers.arxiv_2305_19338.log_le_approx`, `Papers.arxiv_2305_19338.log_ge_approx`,
  `Papers.arxiv_2305_19338.bernstein_quad_pos`,
  `Papers.arxiv_2305_19338.bernstein_cubic_nonpos`,
  `Papers.arxiv_2305_19338.sum_range_nml_div_le`: analytic and polynomial reduction tools.
* `Papers.arxiv_2305_19338.typeIIILead_nonpos_of_sqrt`,
  `Papers.arxiv_2305_19338.typeIIILead_nonpos_4_2`,
  `Papers.arxiv_2305_19338.typeIIILead_nonpos_5_3`: non-positivity of `typeIIILead` on all
  required regimes.

## Source correspondence

* Section 6 (`arXiv:2305.19338v2`, lines 787–878): type III two-point expansion and concavity
  reduction on `0 ≤ x ≤ φ ≤ 1 / 2`.
* Section 1 (`arXiv:2305.19338v2`, equations `\eqref{km42}`, `\eqref{km53}`): `(4, 2)` at
  `φ = 0.469` and `(5, 3)` at `φ = 0.385`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

section Identities

/-- Leading `q * (1 - q)` kernel coefficient in the type III two-point decomposition of `F_{k,m}`
along `(1 - q) δ_x + q δ_1`. -/
@[expose] noncomputable def typeIIILead (k m : ℕ) (x : ℝ) : ℝ :=
  g_km k m (x / k) (x / k) - 2 * g_km k m (x / k) (1 / k) + g_km k m (1 / k) (1 / k)

lemma typeIIILead_apply (k m : ℕ) (x : ℝ) :
    typeIIILead k m x =
      g_km k m (x / k) (x / k) - 2 * g_km k m (x / k) (1 / k) + g_km k m (1 / k) (1 / k) := rfl

/-- Exact quadratic expansion of `F_{k,m}` at `(1 - q) δ_x + q δ_1` in terms of endpoints and
`typeIIILead`. -/
theorem F_km_twoPointProb_typeIII_quad (k m : ℕ) {x q : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (twoPointProb x 1 q hx ⟨zero_le_one, le_rfl⟩ hq) =
      (1 - q) * F_km k m (diracProb x hx) +
        q * F_km k m (diracProb 1 ⟨zero_le_one, le_rfl⟩) -
        q * (1 - q) * typeIIILead k m x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd1 : F_km k m (diracProb 1 h1) = g_km k m (1 / k) (1 / k) - h_km k m (1 / k) :=
    F_km_diracProb k m 1 h1
  rw [F_km_twoPointProb k m hx h1 hq, F_km_diracProb k m x hx, hd1, typeIIILead_apply]
  ring

/-- Concavity of `q ↦ F_{k,m}((1 - q) δ_x + q δ_1)` on `[0, 1]` whenever `typeIIILead k m x ≤ 0`.
-/
theorem F_km_twoPointProb_typeIII_concaveOn (k m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hlead : typeIIILead k m x ≤ 0) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun q ↦
      if hq : q ∈ Set.Icc (0 : ℝ) 1 then
        F_km k m (twoPointProb x 1 q hx ⟨zero_le_one, le_rfl⟩ hq)
      else 0) := by
  refine ⟨convex_Icc 0 1, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  have hq : a • q₁ + b • q₂ ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hq₁ hq₂ ha hb hab
  dsimp only
  rw [dite_eq_left hq₁, dite_eq_left hq₂, dite_eq_left hq]
  simp only [smul_eq_mul] at hq ⊢
  have hq' : a * q₁ + b * q₂ ∈ Set.Icc (0 : ℝ) 1 := hq
  rw [F_km_twoPointProb_typeIII_quad k m hx hq₁, F_km_twoPointProb_typeIII_quad k m hx hq₂,
    F_km_twoPointProb_typeIII_quad k m hx hq']
  have ha1 : a = 1 - b := by linarith
  have hnonneg : 0 ≤ -(a * b * (q₁ - q₂) ^ 2) * typeIIILead k m x :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hlead
  have hid :
      ((1 - (a * q₁ + b * q₂)) * F_km k m (diracProb x hx) +
          (a * q₁ + b * q₂) * F_km k m (diracProb 1 ⟨zero_le_one, le_rfl⟩) -
          (a * q₁ + b * q₂) * (1 - (a * q₁ + b * q₂)) * typeIIILead k m x) -
        (a * ((1 - q₁) * F_km k m (diracProb x hx) +
            q₁ * F_km k m (diracProb 1 ⟨zero_le_one, le_rfl⟩) -
            q₁ * (1 - q₁) * typeIIILead k m x) +
          b * ((1 - q₂) * F_km k m (diracProb x hx) +
            q₂ * F_km k m (diracProb 1 ⟨zero_le_one, le_rfl⟩) -
            q₂ * (1 - q₂) * typeIIILead k m x)) =
        -(a * b * (q₁ - q₂) ^ 2) * typeIIILead k m x := by
    rw [ha1]; ring
  linarith

/-- Secant-concavity lower bound for type III measures on `x ≤ φ ≤ φ₀ < 1` (`x < φ₀`) when
`typeIIILead k m x ≤ 0`. -/
theorem F_km_twoPointProb_typeIII_ge_convexComb (k m : ℕ) {x φ φ₀ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx1 : x < 1) (hxφ : x ≤ φ) (hφφ₀ : φ ≤ φ₀)
    (hxφ₀ : x < φ₀) (hlead : typeIIILead k m x ≤ 0)
    (hq : (φ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1)
    (hq₀ : (φ₀ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1) :
    ((φ₀ - φ) / (φ₀ - x)) * F_km k m (diracProb x hx) +
        ((φ - x) / (φ₀ - x)) *
          F_km k m (twoPointProb x 1 ((φ₀ - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq₀) ≤
      F_km k m (twoPointProb x 1 ((φ - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hφ₀x : 0 < φ₀ - x := sub_pos.mpr hxφ₀
  let t : ℝ := (φ - x) / (φ₀ - x)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxφ) hφ₀x.le
  have ht1 : t ≤ 1 := (div_le_one hφ₀x).mpr (sub_le_sub_right hφφ₀ x)
  have h1t : 1 - t = (φ₀ - φ) / (φ₀ - x) := by
    dsimp [t]; field_simp; ring
  have hq_eq : (1 - t) • (0 : ℝ) + t • ((φ₀ - x) / (1 - x)) = (φ - x) / (1 - x) := by
    change (1 - t) * 0 + t * ((φ₀ - x) / (1 - x)) = (φ - x) / (1 - x)
    dsimp [t]; field_simp; ring
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hconc := (F_km_twoPointProb_typeIII_concaveOn k m hx hlead).2
    h0 hq₀ (sub_nonneg.mpr ht1) ht0 (by ring)
  dsimp only at hconc
  rw [hq_eq, dite_eq_left h0, dite_eq_left hq₀, dite_eq_left hq,
    twoPointProb_zero x 1 hx h1 h0, smul_eq_mul, smul_eq_mul, h1t] at hconc
  exact hconc

/-- Positivity reduction for type III measures on `x ≤ φ ≤ φ₀ ≤ 1` (`x < φ₀`): positivity at
`φ = φ₀` and nonnegativity/positivity at `x` propagate to `φ`. -/
theorem F_km_twoPointProb_typeIII_pos_of_endpoints (k m : ℕ) {x φ φ₀ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx1 : x < 1) (hxφ : x ≤ φ) (hφφ₀ : φ ≤ φ₀)
    (hxφ₀ : x < φ₀) (hlead : typeIIILead k m x ≤ 0)
    (hq : (φ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1)
    (hq₀ : (φ₀ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1)
    (hright : 0 < F_km k m (twoPointProb x 1 ((φ₀ - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq₀))
    (hleft : (x = 0 ∧ 0 < φ) ∨ 0 < F_km k m (diracProb x hx)) :
    0 < F_km k m (twoPointProb x 1 ((φ - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq) := by
  have hcomb := F_km_twoPointProb_typeIII_ge_convexComb k m hx hx1 hxφ hφφ₀ hxφ₀ hlead hq hq₀
  have hφ₀x : 0 < φ₀ - x := sub_pos.mpr hxφ₀
  have ha0 : 0 ≤ (φ₀ - φ) / (φ₀ - x) := div_nonneg (sub_nonneg.mpr hφφ₀) hφ₀x.le
  have hb0 : 0 ≤ (φ - x) / (φ₀ - x) := div_nonneg (sub_nonneg.mpr hxφ) hφ₀x.le
  rcases hleft with ⟨rfl, hφ0⟩ | hdirac
  · have hb_pos : 0 < (φ - 0) / (φ₀ - 0) := div_pos (by linarith) hφ₀x
    have hdir0 : F_km k m (diracProb 0 hx) = 0 := by
      rw [F_km_diracProb, zero_div, g_km_zero_zero, h_km_zero, sub_self]
    rw [hdir0, mul_zero, zero_add] at hcomb
    exact lt_of_lt_of_le (mul_pos hb_pos hright) hcomb
  · have hsum_pos : 0 < ((φ₀ - φ) / (φ₀ - x)) * F_km k m (diracProb x hx) +
        ((φ - x) / (φ₀ - x)) *
          F_km k m (twoPointProb x 1 ((φ₀ - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq₀) := by
      rcases lt_or_eq_of_le hφφ₀ with hlt | heq
      · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos (sub_pos.mpr hlt) hφ₀x) hdirac)
          (mul_nonneg hb0 hright.le)
      · have hb_pos : 0 < (φ - x) / (φ₀ - x) := div_pos (by linarith) hφ₀x
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha0 hdirac.le) (mul_pos hb_pos hright)
    exact hsum_pos.trans_le hcomb

private lemma sum_range_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_sq_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ) ^ 2) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_cube_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ) ^ 3) = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_ico_to_range {k : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico 1 k, f j) = ∑ r ∈ Finset.range (k - 1), f (r + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.add_comm]

private lemma sum_typeIII_args {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    (u + v + (((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) * u * v) +
        ∑ r ∈ Finset.range (k - 1), (u + v - (2 - (r : ℝ) / k) * u * v) =
      (k : ℝ) * (u + v - u * v) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, u + v - (2 - (r : ℝ) / k) * u * v =
      (u + v - 2 * u * v) + (r : ℝ) * (u * v / k) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, sum_range_cast, Nat.cast_sub hk, Nat.cast_one]
  field_simp; ring

private lemma g_km_div_div_eq {k m : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    g_km k m (u / k) (v / k) =
      Real.negMulLog ((1 - u) * (1 - v)) +
        (1 / (k : ℝ)) * Real.negMulLog
          (u + v + (((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) * u * v) +
        (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1),
          Real.negMulLog (u + v - (2 - (r : ℝ) / k) * u * v) +
        (u + v - u * v) * Real.log k +
        (1 - u) * (1 - v) * Real.log m := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
  have hinv : Real.negMulLog (1 / (k : ℝ)) = (1 / (k : ℝ)) * Real.log k := by
    rw [one_div, Real.negMulLog_def]; dsimp only; rw [Real.log_inv]; ring
  have h1 : (1 - (k : ℝ) * (u / k)) * (1 - (k : ℝ) * (v / k)) = (1 - u) * (1 - v) := by field_simp
  have h2 : u / k + v / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (u / k) * (v / k) =
      (1 / (k : ℝ)) * (u + v + α * u * v) := by dsimp [α]; field_simp
  have h3 : ∀ r : ℕ, u / k + v / k - (2 * (k : ℝ) - ((r + 1 : ℕ) : ℝ) + 1) * (u / k) * (v / k) =
      (1 / (k : ℝ)) * (u + v - (2 - (r : ℝ) / k) * u * v) := by
    intro r; push_cast; field_simp; ring
  have ha : Real.negMulLog ((1 / (k : ℝ)) * (u + v + α * u * v)) =
      (u + v + α * u * v) * ((1 / (k : ℝ)) * Real.log k) +
        (1 / (k : ℝ)) * Real.negMulLog (u + v + α * u * v) := by rw [Real.negMulLog_mul, hinv]
  have hsum : ∀ r ∈ Finset.range (k - 1),
      Real.negMulLog
          (u / k + v / k - (2 * (k : ℝ) - ((r + 1 : ℕ) : ℝ) + 1) * (u / k) * (v / k)) =
        (1 / (k : ℝ)) * Real.negMulLog (u + v - (2 - (r : ℝ) / k) * u * v) +
          (u + v - (2 - (r : ℝ) / k) * u * v) * ((1 / (k : ℝ)) * Real.log k) := fun r _ ↦ by
    rw [h3 r, Real.negMulLog_mul, hinv]; ring
  rw [g_km_apply, h1, h2, ha, sum_ico_to_range, Finset.sum_congr rfl hsum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have hargs : (u + v + α * u * v) +
      ∑ r ∈ Finset.range (k - 1), (u + v - (2 - (r : ℝ) / k) * u * v) =
    (k : ℝ) * (u + v - u * v) := sum_typeIII_args hk u v
  have hcomb :
      (u + v + α * u * v) * ((1 / (k : ℝ)) * Real.log k) +
          (∑ r ∈ Finset.range (k - 1), (u + v - (2 - (r : ℝ) / k) * u * v)) *
            ((1 / (k : ℝ)) * Real.log k) =
        (u + v - u * v) * Real.log k := by
    rw [← add_mul, hargs]; field_simp
  dsimp [α] at hcomb ⊢; linarith

/-- Exact `Real.negMulLog` and `Real.log (k / m)` expansion of `typeIIILead k m x`. -/
theorem typeIIILead_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (x : ℝ) :
    let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    typeIIILead k m x =
      Real.negMulLog ((1 - x) ^ 2) - (1 - x) ^ 2 * Real.log ((k : ℝ) / m) +
        (1 / (k : ℝ)) * (Real.negMulLog (2 * x + α * x ^ 2) -
          2 * Real.negMulLog (1 + (1 + α) * x) + Real.negMulLog (2 + α)) +
        (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1),
          (Real.negMulLog (2 * x - (2 - (r : ℝ) / k) * x ^ 2) -
            2 * Real.negMulLog (1 - x + (r : ℝ) / k * x) + Real.negMulLog ((r : ℝ) / k)) := by
  intro α
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [typeIIILead_apply, g_km_div_div_eq hk x x, g_km_div_div_eq hk x 1, g_km_div_div_eq hk 1 1]
  dsimp only [α]
  set β : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
  simp_rw [show (1 - x) * (1 - x) = (1 - x) ^ 2 by ring,
    show (1 - x) * ((1 : ℝ) - 1) = 0 by ring, show ((1 : ℝ) - 1) * ((1 : ℝ) - 1) = 0 by ring,
    show x + x + β * x * x = 2 * x + β * x ^ 2 by ring,
    show x + 1 + β * x * 1 = 1 + (1 + β) * x by ring,
    show (1 : ℝ) + 1 + β * 1 * 1 = 2 + β by ring,
    show ∀ r : ℕ, x + x - (2 - (r : ℝ) / k) * x * x = 2 * x - (2 - (r : ℝ) / k) * x ^ 2 from
      fun _ ↦ by ring,
    show ∀ r : ℕ, x + 1 - (2 - (r : ℝ) / k) * x * 1 = 1 - x + (r : ℝ) / k * x from
      fun _ ↦ by ring,
    show ∀ r : ℕ, (1 : ℝ) + 1 - (2 - (r : ℝ) / k) * 1 * 1 = (r : ℝ) / k from fun _ ↦ by ring,
    Real.negMulLog_zero]
  rw [Real.log_div hk0 hm0]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Scaled exact expression for `(1 - x) ^ 2 * F_{k,m}` on the type III measure
`((1 - φ) / (1 - x)) δ_x + ((φ - x) / (1 - x)) δ_1`. -/
@[expose] noncomputable def typeIIIFScaled (k m : ℕ) (φ x : ℝ) : ℝ :=
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
  (1 - φ) * (1 - x) * (1 - 2 * φ) * (Real.negMulLog (1 - x) + Real.negMulLog x) +
    (1 - φ) ^ 2 * x * Real.negMulLog x +
    (1 - φ) ^ 2 * (x / k) * (Real.negMulLog (2 + α * x) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) +
    (2 * (φ - x) * (1 - φ) / k) * (Real.negMulLog (1 + (1 + α) * x) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - (1 - (r : ℝ) / k) * x)) +
    ((φ - x) ^ 2 / k) * (Real.negMulLog (2 + α) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
    φ * (1 - φ) * (1 - x) ^ 2 * Real.log ((k : ℝ) / m)

lemma typeIIIFScaled_apply (k m : ℕ) (φ x : ℝ) :
    let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    typeIIIFScaled k m φ x =
      (1 - φ) * (1 - x) * (1 - 2 * φ) * (Real.negMulLog (1 - x) + Real.negMulLog x) +
        (1 - φ) ^ 2 * x * Real.negMulLog x +
        (1 - φ) ^ 2 * (x / k) * (Real.negMulLog (2 + α * x) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) +
        (2 * (φ - x) * (1 - φ) / k) * (Real.negMulLog (1 + (1 + α) * x) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - (1 - (r : ℝ) / k) * x)) +
        ((φ - x) ^ 2 / k) * (Real.negMulLog (2 + α) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
        φ * (1 - φ) * (1 - x) ^ 2 * Real.log ((k : ℝ) / m) := rfl

private lemma g_km_div_self_scaled {k m : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    g_km k m (x / k) (x / k) =
      2 * (1 - x) * Real.negMulLog (1 - x) + (2 - x) * Real.negMulLog x +
        (x / k) * (Real.negMulLog (2 + α * x) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) +
        (2 * x - x ^ 2) * Real.log k + (1 - x) ^ 2 * Real.log m := by
  intro α
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [g_km_div_div_eq hk x x]
  dsimp only [α]
  set β : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
  have hsq : Real.negMulLog ((1 - x) * (1 - x)) = 2 * (1 - x) * Real.negMulLog (1 - x) := by
    rw [Real.negMulLog_mul]; ring
  have hsum_arg :
      (2 + β * x) + ∑ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x) =
        (k : ℝ) * (2 - x) := by
    simp_rw [show ∀ r : ℕ, 2 - (2 - (r : ℝ) / k) * x = (2 - 2 * x) + (r : ℝ) * (x / k) from
        fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, sum_range_cast, Nat.cast_sub hk, Nat.cast_one]
    dsimp [β]; field_simp; ring
  have hterm : ∀ r ∈ Finset.range (k - 1),
      Real.negMulLog (x + x - (2 - (r : ℝ) / k) * x * x) =
        (2 - (2 - (r : ℝ) / k) * x) * Real.negMulLog x +
          x * Real.negMulLog (2 - (2 - (r : ℝ) / k) * x) := fun r _ ↦ by
    rw [show x + x - (2 - (r : ℝ) / k) * x * x = x * (2 - (2 - (r : ℝ) / k) * x) by ring,
      Real.negMulLog_mul]
  rw [hsq, show x + x + β * x * x = x * (2 + β * x) by ring, Real.negMulLog_mul,
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hcoeff :
      (1 / (k : ℝ)) * ((2 + β * x) * Real.negMulLog x) +
          (1 / (k : ℝ)) *
            ((∑ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x)) * Real.negMulLog x) =
        (2 - x) * Real.negMulLog x := by
    rw [show (1 / (k : ℝ)) * ((2 + β * x) * Real.negMulLog x) +
          (1 / (k : ℝ)) *
            ((∑ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x)) * Real.negMulLog x) =
        ((2 + β * x) + ∑ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x)) / k *
          Real.negMulLog x by ring, hsum_arg]
    field_simp
  have hmul :
      (1 / (k : ℝ)) * ((2 + β * x) * Real.negMulLog x + x * Real.negMulLog (2 + β * x)) +
          (1 / (k : ℝ)) * ((∑ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x)) *
              Real.negMulLog x +
            x * ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) =
        (1 / (k : ℝ)) * ((2 + β * x) * Real.negMulLog x) +
          (1 / (k : ℝ)) * ((∑ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x)) *
            Real.negMulLog x) +
          (x / k) * (Real.negMulLog (2 + β * x) +
            ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) := by ring
  rw [show (1 - x) * (1 - x) = (1 - x) ^ 2 by ring, show x + x - x * x = 2 * x - x ^ 2 by ring]
  linarith [hcoeff, hmul]

/-- Exact scaled evaluation of `(1 - x) ^ 2 * F_{k,m}` at the type III two-point measure. -/
theorem typeIIIFScaled_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {x φ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : (φ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) ^ 2 *
        F_km k m (twoPointProb x 1 ((φ - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq) =
      typeIIIFScaled k m φ x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [F_km_twoPointProb k m hx ⟨zero_le_one, le_rfl⟩ hq, typeIIIFScaled_apply]
  by_cases hx1 : x = 1
  · subst hx1
    set α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, Real.negMulLog_zero,
      Real.negMulLog_one, add_zero, mul_zero, zero_add]
    have hc : (1 - φ) ^ 2 * (1 / (k : ℝ)) + 2 * (φ - 1) * (1 - φ) / k + (φ - 1) ^ 2 / k = 0 := by
      field_simp; ring
    simp_rw [show 2 + α * 1 = 2 + α by ring, show 1 + (1 + α) * 1 = 2 + α by ring,
      show ∀ r : ℕ, 2 - (2 - (r : ℝ) / k) * 1 = (r : ℝ) / k from fun _ ↦ by ring,
      show ∀ r : ℕ, 1 - (1 - (r : ℝ) / k) * 1 = (r : ℝ) / k from fun _ ↦ by ring]
    rw [show (1 - φ) ^ 2 * (1 / (k : ℝ)) * (Real.negMulLog (2 + α) +
        ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
        2 * (φ - 1) * (1 - φ) / k * (Real.negMulLog (2 + α) +
        ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
        (φ - 1) ^ 2 / k * (Real.negMulLog (2 + α) +
        ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) =
      ((1 - φ) ^ 2 * (1 / (k : ℝ)) + 2 * (φ - 1) * (1 - φ) / k + (φ - 1) ^ 2 / k) *
        (Real.negMulLog (2 + α) + ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) by
      ring, hc, zero_mul]
  · have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have hq1 : 1 - (φ - x) / (1 - x) = (1 - φ) / (1 - x) := by field_simp; ring
    have hpre :
        (1 - x) ^ 2 *
            ((1 - (φ - x) / (1 - x)) ^ 2 * g_km k m (x / k) (x / k) +
              2 * ((φ - x) / (1 - x)) * (1 - (φ - x) / (1 - x)) * g_km k m (x / k) (1 / k) +
              ((φ - x) / (1 - x)) ^ 2 * g_km k m (1 / k) (1 / k) -
              ((1 - (φ - x) / (1 - x)) * h_km k m (x / k) +
                ((φ - x) / (1 - x)) * h_km k m (1 / k))) =
          (1 - φ) ^ 2 * g_km k m (x / k) (x / k) +
            2 * (φ - x) * (1 - φ) * g_km k m (x / k) (1 / k) +
            (φ - x) ^ 2 * g_km k m (1 / k) (1 / k) -
            (1 - x) * (1 - φ) * h_km k m (x / k) -
            (1 - x) * (φ - x) * h_km k m (1 / k) := by
      rw [hq1]; field_simp [h1x]; ring
    rw [hpre, g_km_div_self_scaled hk x, g_km_div_div_eq hk x 1, g_km_div_div_eq hk 1 1,
      h_km_div k m hk x, h_km_div k m hk 1]
    set β : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    simp_rw [show x + 1 + β * x * 1 = 1 + (1 + β) * x by ring,
      show (1 : ℝ) + 1 + β * 1 * 1 = 2 + β by ring,
      show ∀ r : ℕ, x + 1 - (2 - (r : ℝ) / k) * x * 1 = 1 - (1 - (r : ℝ) / k) * x from
        fun _ ↦ by ring,
      show ∀ r : ℕ, (1 : ℝ) + 1 - (2 - (r : ℝ) / k) * 1 * 1 = (r : ℝ) / k from fun _ ↦ by ring]
    simp only [Real.negMulLog_zero, Real.negMulLog_one, sub_self, zero_mul, zero_add,
      add_zero, one_mul, mul_zero]
    rw [Real.log_div hk0 hm0]; ring

/-- Scaled evaluation `4 * (1 - x) ^ 2 * F_{k,m}` at `φ = 1 / 2`. -/
@[expose] noncomputable def typeIIIFHalf (k m : ℕ) (x : ℝ) : ℝ :=
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
  x * Real.negMulLog x +
    (x / k) * (Real.negMulLog (2 + α * x) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) +
    (2 * (1 - 2 * x) / k) * (Real.negMulLog (1 + (1 + α) * x) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - (1 - (r : ℝ) / k) * x)) +
    ((1 - 2 * x) ^ 2 / k) * (Real.negMulLog (2 + α) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
    (1 - x) ^ 2 * Real.log ((k : ℝ) / m)

lemma typeIIIFHalf_apply (k m : ℕ) (x : ℝ) :
    let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    typeIIIFHalf k m x =
      x * Real.negMulLog x +
        (x / k) * (Real.negMulLog (2 + α * x) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog (2 - (2 - (r : ℝ) / k) * x)) +
        (2 * (1 - 2 * x) / k) * (Real.negMulLog (1 + (1 + α) * x) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - (1 - (r : ℝ) / k) * x)) +
        ((1 - 2 * x) ^ 2 / k) * (Real.negMulLog (2 + α) +
          ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
        (1 - x) ^ 2 * Real.log ((k : ℝ) / m) := rfl

/-- Exact scaled identity `4 * (1 - x) ^ 2 * F_{k,m}` at `φ = 1 / 2`. -/
theorem typeIIIScaled_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : (1 / 2 - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1) :
    4 * (1 - x) ^ 2 *
        F_km k m (twoPointProb x 1 ((1 / 2 - x) / (1 - x)) hx ⟨zero_le_one, le_rfl⟩ hq) =
      typeIIIFHalf k m x := by
  have hsc := typeIIIFScaled_eq hk hm hx hq
  rw [mul_assoc, hsc, typeIIIFScaled_apply, typeIIIFHalf_apply]
  ring

end Identities

section AnalyticTools

/-- Tangent upper bound for the concave function `Real.negMulLog` at `t₀ > 0`. -/
theorem negMulLog_tangent_le {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    Real.negMulLog t ≤ t₀ + (-Real.log t₀ - 1) * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [ht₀.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ht₀ ht_pos)
    rw [Real.log_div ht₀.ne' ht_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hdiv : t * (t₀ / t - 1) = t₀ - t := by field_simp
    rw [hdiv] at hmul
    rw [Real.negMulLog_def]
    dsimp only
    linarith

private lemma log_le_sub_one_sub_half_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.log t ≤ (t - 1) - (1 - t) ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.log u - (u - 1) + (1 - u) ^ 2 / 2
  let f' : ℝ → ℝ := fun u ↦ (1 - u) ^ 2 / u
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ (continuousOn_id.sub continuousOn_const)) ?_
    · exact Real.continuousOn_log.mono fun u hu ↦ ne_of_gt hu
    · exact ((continuousOn_const.sub continuousOn_id).pow 2).div_const 2
  have hderiv : ∀ u ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt f (f' u) (interior (Set.Ioi (0 : ℝ))) u := by
    intro u hu
    rw [interior_Ioi] at hu
    have hlog := Real.hasDerivAt_log hu.ne'
    have hlin := (hasDerivAt_id u).sub_const (1 : ℝ)
    have hsq := (((hasDerivAt_id u).const_sub (1 : ℝ)).pow 2).div_const (2 : ℝ)
    refine ((hlog.sub hlin).add hsq).hasDerivWithinAt.congr_deriv ?_
    dsimp [f']; field_simp [hu.ne']; ring
  have hnonneg : ∀ u ∈ interior (Set.Ioi (0 : ℝ)), 0 ≤ f' u := by
    intro u hu; rw [interior_Ioi] at hu; exact div_nonneg (sq_nonneg _) hu.le
  have hmono : MonotoneOn f (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont hderiv hnonneg
  have hle := hmono ht0 (Set.mem_Ioi.mpr zero_lt_one) ht1
  dsimp [f] at hle
  simp only [Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at hle
  linarith

/-- Quadratic-plus-cubic lower bound `t * (1 - t) + t * (1 - t) ^ 2 / 2 ≤ Real.negMulLog t` on
`t ∈ [0, 1]`. -/
theorem negMulLog_ge_quad_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) + t * (1 - t) ^ 2 / 2 ≤ Real.negMulLog t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · have hlog := log_le_sub_one_sub_half_sq ht_pos ht1
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    rw [Real.negMulLog_def]
    dsimp only
    linarith

/-- Linear upper bound `Real.log u ≤ Real.log r + u / r - 1` for `u, r > 0`. -/
theorem log_le_approx {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log u ≤ Real.log r + u / r - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hr)
  rw [Real.log_div hu.ne' hr.ne'] at h
  linarith

/-- Hyperbolic lower bound `Real.log r + 1 - r / u ≤ Real.log u` for `u, r > 0`. -/
theorem log_ge_approx {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log r + 1 - r / u ≤ Real.log u := by
  linarith [log_le_approx hr hu]

private lemma bernstein_cubic_eq {a b x A B C D : ℝ} (hab : a < b) :
    let s : ℝ := (b - x) / (b - a)
    let t : ℝ := (x - a) / (b - a)
    A * x ^ 3 + B * x ^ 2 + C * x + D =
      s ^ 3 * (A * a ^ 3 + B * a ^ 2 + C * a + D) +
        3 * s ^ 2 * t * (A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D) +
        3 * s * t ^ 2 * (A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D) +
        t ^ 3 * (A * b ^ 3 + B * b ^ 2 + C * b + D) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only; field_simp; ring

/-- Non-positivity of a cubic on `[a, b]` from non-positivity of its 4 Bernstein coefficients. -/
theorem bernstein_cubic_nonpos {a b x A B C D : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hb0 : A * a ^ 3 + B * a ^ 2 + C * a + D ≤ 0)
    (hb1 : A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D ≤ 0)
    (hb2 : A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D ≤ 0)
    (hb3 : A * b ^ 3 + B * b ^ 2 + C * b + D ≤ 0) :
    A * x ^ 3 + B * x ^ 2 + C * x + D ≤ 0 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [le_antisymm hx.2 hx.1]; exact hb0
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    let s : ℝ := (b - x) / (b - a)
    let t : ℝ := (x - a) / (b - a)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) hba.le
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
    rw [bernstein_cubic_eq hab_lt]
    have h0 : s ^ 3 * (A * a ^ 3 + B * a ^ 2 + C * a + D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs 3) hb0
    have h1 : 3 * s ^ 2 * t *
        (A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hb1
    have h2 : 3 * s * t ^ 2 *
        (A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hb2
    have h3 : t ^ 3 * (A * b ^ 3 + B * b ^ 2 + C * b + D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht 3) hb3
    linarith

/-- Strict positivity of a cubic on `[a, b]` from strict positivity of its 4 Bernstein
coefficients. -/
theorem bernstein_cubic_pos {a b x A B C D : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hb0 : 0 < A * a ^ 3 + B * a ^ 2 + C * a + D)
    (hb1 : 0 < A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D)
    (hb2 : 0 < A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D)
    (hb3 : 0 < A * b ^ 3 + B * b ^ 2 + C * b + D) :
    0 < A * x ^ 3 + B * x ^ 2 + C * x + D := by
  let m : ℝ := min (A * a ^ 3 + B * a ^ 2 + C * a + D)
    (min (A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D)
      (min (A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D)
        (A * b ^ 3 + B * b ^ 2 + C * b + D)))
  have hm : 0 < m := lt_min hb0 (lt_min hb1 (lt_min hb2 hb3))
  have hm0 : m ≤ A * a ^ 3 + B * a ^ 2 + C * a + D := min_le_left _ _
  have hm1 : m ≤ A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m ≤ A * b ^ 3 + B * b ^ 2 + C * b + D :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle := bernstein_cubic_nonpos hab hx (A := -A) (B := -B) (C := -C) (D := -D + m)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- Non-positivity of a quadratic on `[a, b]` from non-positivity of its 3 Bernstein coefficients.
-/
theorem bernstein_quad_nonpos {a b x A B C : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hb0 : A * a ^ 2 + B * a + C ≤ 0) (hb1 : A * a * b + B * (a + b) / 2 + C ≤ 0)
    (hb2 : A * b ^ 2 + B * b + C ≤ 0) :
    A * x ^ 2 + B * x + C ≤ 0 := by
  have hle := bernstein_cubic_nonpos hab hx (A := 0) (B := A) (C := B) (D := C)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- Positivity of a quadratic on `[a, b]` from strict positivity of its 3 Bernstein coefficients.
-/
theorem bernstein_quad_pos {a b x A B C : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hb0 : 0 < A * a ^ 2 + B * a + C) (hb1 : 0 < A * a * b + B * (a + b) / 2 + C)
    (hb2 : 0 < A * b ^ 2 + B * b + C) :
    0 < A * x ^ 2 + B * x + C := by
  let m : ℝ := min (A * a ^ 2 + B * a + C)
    (min (A * a * b + B * (a + b) / 2 + C) (A * b ^ 2 + B * b + C))
  have hm : 0 < m := lt_min hb0 (lt_min hb1 hb2)
  have hm0 : m ≤ A * a ^ 2 + B * a + C := min_le_left _ _
  have hm1 : m ≤ A * a * b + B * (a + b) / 2 + C :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ A * b ^ 2 + B * b + C :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hle := bernstein_quad_nonpos hab hx (A := -A) (B := -B) (C := -C + m)
    (by linarith) (by linarith) (by linarith)
  linarith

private lemma hasDerivAt_negMulLog_antideriv (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x * Real.negMulLog x + (1 / 4 : ℝ) * x ^ 2)
      (Real.negMulLog t) t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasDerivAt_iff_tendsto]
    have hcont : ContinuousAt
        (fun x : ℝ ↦ |(1 / 2 : ℝ) * Real.negMulLog x + (1 / 4 : ℝ) * x|) 0 :=
      ((continuous_const.mul Real.continuous_negMulLog).add
        (continuous_const.mul continuous_id)).abs.continuousAt
    have hlim : Filter.Tendsto
        (fun x : ℝ ↦ |(1 / 2 : ℝ) * Real.negMulLog x + (1 / 4 : ℝ) * x|) (nhds 0) (nhds 0) := by
      simpa [Real.negMulLog_zero] using hcont.tendsto
    refine hlim.congr fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp [Real.negMulLog_zero]
    · simp only [sub_zero, Real.negMulLog_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, smul_zero, Real.norm_eq_abs]
      rw [show (1 / 2 : ℝ) * x * Real.negMulLog x + (1 / 4 : ℝ) * x ^ 2 =
          x * ((1 / 2 : ℝ) * Real.negMulLog x + (1 / 4 : ℝ) * x) by ring,
        abs_mul, inv_mul_cancel_left₀ (abs_ne_zero.mpr hx)]
  · have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (1 / 2 : ℝ)
    have hd3 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    refine ((hd1.mul (Real.hasDerivAt_negMulLog ht0)).add hd3).congr_deriv ?_
    rw [Real.negMulLog_def]; dsimp only; ring

private lemma integral_negMulLog_zero_one :
    ∫ t in (0 : ℝ)..1, Real.negMulLog t = 1 / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_negMulLog_antideriv t)
    (Real.continuous_negMulLog.intervalIntegrable 0 1)]
  simp [Real.negMulLog_one, Real.negMulLog_zero]

/-- Trapezoidal concavity upper bound for the grid average of `Real.negMulLog`:
`(1 / k) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog (r / k) ≤ 1 / 4` for `k ≥ 1`. -/
theorem sum_range_nml_div_le {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk0.ne'
  have hsub_le : ∀ r ∈ Finset.range k,
      (1 / (2 * (k : ℝ))) *
          (Real.negMulLog ((r : ℝ) / k) + Real.negMulLog (((r + 1 : ℕ) : ℝ) / k)) ≤
        ∫ t in ((r : ℝ) / k)..(((r + 1 : ℕ) : ℝ) / k), Real.negMulLog t := by
    intro r _
    let a : ℝ := (r : ℝ) / k
    let b : ℝ := ((r + 1 : ℕ) : ℝ) / k
    let y₀ : ℝ := Real.negMulLog a
    let y₁ : ℝ := Real.negMulLog b
    let L : ℝ → ℝ := fun t ↦ y₀ + (y₁ - y₀) * ((k : ℝ) * (t - a))
    let A : ℝ → ℝ := fun t ↦ y₀ * t + (1 / 2 : ℝ) * (k : ℝ) * (y₁ - y₀) * (t - a) ^ 2
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hk0.le
    have hL_le : ∀ t ∈ Set.Icc a b, L t ≤ Real.negMulLog t := by
      intro t ht
      let s : ℝ := (k : ℝ) * (b - t)
      let u : ℝ := (k : ℝ) * (t - a)
      have hsu : s + u = 1 := by dsimp [s, u, a, b]; push_cast; field_simp; ring
      have hpt : s • a + u • b = t := by
        change s * a + u * b = t; dsimp [s, u, a, b]; push_cast; field_simp; ring
      have hL_eq : L t = s • y₀ + u • y₁ := by
        change L t = s * y₀ + u * y₁; rw [show s = 1 - u by linarith]; dsimp [L, u]; ring
      rw [hL_eq, ← hpt]
      exact Real.concaveOn_negMulLog.2 (div_nonneg (Nat.cast_nonneg r) hk0.le)
        (div_nonneg (Nat.cast_nonneg (r + 1)) hk0.le)
        (mul_nonneg hk0.le (sub_nonneg.mpr ht.2)) (mul_nonneg hk0.le (sub_nonneg.mpr ht.1)) hsu
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt A (L t) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ y₀ * z) y₀ t := by
        simpa using (hasDerivAt_id' t).const_mul y₀
      have hd2 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (k : ℝ) * (y₁ - y₀) * (z - a) ^ 2)
          ((y₁ - y₀) * ((k : ℝ) * (t - a))) t :=
        (((hasDerivAt_pow 2 (t - a)).comp t
          ((hasDerivAt_id' t).sub_const a)).const_mul
            ((1 / 2 : ℝ) * (k : ℝ) * (y₁ - y₀))).congr_deriv (by ring)
      exact (hd1.add hd2).congr_deriv (by dsimp [L])
    have hL_int : IntervalIntegrable L MeasureTheory.volume a b :=
      (Continuous.intervalIntegrable (by dsimp [L]; fun_prop) a b)
    have hmono := intervalIntegral.integral_mono_on hab hL_int
      (Real.continuous_negMulLog.intervalIntegrable a b) hL_le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hL_int] at hmono
    have hba : b - a = 1 / (k : ℝ) := by dsimp [a, b]; push_cast; field_simp; ring
    have hdiff : A b - A a = (1 / (2 * (k : ℝ))) * (y₀ + y₁) := by
      dsimp [A]; rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
        show y₀ * b + (1 / 2 : ℝ) * k * (y₁ - y₀) * (b - a) ^ 2 - y₀ * a =
          y₀ * (b - a) + (1 / 2 : ℝ) * k * (y₁ - y₀) * (b - a) ^ 2 by ring, hba]
      field_simp; ring
    linarith
  have hsum_int :
      (∑ r ∈ Finset.range k,
          ∫ t in ((r : ℝ) / k)..(((r + 1 : ℕ) : ℝ) / k), Real.negMulLog t) = 1 / 4 := by
    have hpadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := Real.negMulLog) (a := fun r : ℕ ↦ (r : ℝ) / k) (n := k)
      fun r _ ↦ Real.continuous_negMulLog.intervalIntegrable _ _
    simpa [div_self hk_ne, integral_negMulLog_zero_one] using hpadj
  have hk_split : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hshift :
      (∑ r ∈ Finset.range k, Real.negMulLog (((r + 1 : ℕ) : ℝ) / k)) =
        ∑ r ∈ Finset.range k, Real.negMulLog ((r : ℝ) / k) := by
    conv_lhs => enter [1]; rw [hk_split]
    rw [Finset.sum_range_succ, ← hk_split, div_self hk_ne, Real.negMulLog_one, add_zero]
    conv_rhs => enter [1]; rw [hk_split]
    rw [Finset.sum_range_succ']
    simp [Real.negMulLog_zero]
  have htrap :
      (1 / (k : ℝ)) * ∑ r ∈ Finset.range k, Real.negMulLog ((r : ℝ) / k) =
        ∑ r ∈ Finset.range k, (1 / (2 * (k : ℝ))) *
          (Real.negMulLog ((r : ℝ) / k) + Real.negMulLog (((r + 1 : ℕ) : ℝ) / k)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]; ring
  have hle_full : (1 / (k : ℝ)) * ∑ r ∈ Finset.range k, Real.negMulLog ((r : ℝ) / k) ≤ 1 / 4 :=
    (htrap.symm ▸ (Finset.sum_le_sum hsub_le).trans_eq hsum_int)
  have hdrop :
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) ≤
        ∑ r ∈ Finset.range k, Real.negMulLog ((r : ℝ) / k) := by
    have hsplit :
        (∑ r ∈ Finset.range k, Real.negMulLog ((r : ℝ) / k)) =
          (∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) +
            Real.negMulLog (((k - 1 : ℕ) : ℝ) / k) := by
      conv_lhs => rw [hk_split, Finset.sum_range_succ, ← hk_split]
    have hnn := Real.negMulLog_nonneg (div_nonneg (Nat.cast_nonneg _) hk0.le)
      ((div_le_one hk0).mpr (by exact_mod_cast Nat.sub_le k 1))
    linarith
  linarith [mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ 1 / (k : ℝ))]

end AnalyticTools

section LeadConcavity

private lemma log_one_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]

private lemma log_one_fourth : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

private lemma log_one_eighth : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num

private lemma log_one_sixteenth : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num

private lemma log_one_sixtyfourth : Real.log (1 / 64 : ℝ) = -6 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num

private lemma log_three_div_four : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

private lemma log_five_div_eight : Real.log (5 / 8 : ℝ) = Real.log 5 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num

private lemma log_three_div_two : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
  Real.log_div (by norm_num) (by norm_num)

private lemma log_two_div_three : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
  Real.log_div (by norm_num) (by norm_num)

private lemma log_d9 :
    0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 ∧
    1.0986122885 < Real.log 3 ∧ Real.log 3 < 1.0986122888 ∧
    1.6094379123 < Real.log 5 ∧ Real.log 5 < 1.6094379126 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9⟩

private lemma sum_range_sub_pow {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (∑ r ∈ Finset.range (k - 1), ((k : ℝ) - r) ^ p) =
      (∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ p) - 1 := by
  have hrefl := Finset.sum_range_reflect (fun j : ℕ ↦ (j : ℝ) ^ p) (k + 1)
  have hcast : (∑ r ∈ Finset.range (k + 1), (((k + 1 - 1 - r : ℕ) : ℝ)) ^ p) =
      ∑ r ∈ Finset.range (k + 1), ((k : ℝ) - r) ^ p := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  rw [hcast] at hrefl
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hlast : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) ^ p = 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_sub_cancel, one_pow]
  have hsplit : (∑ r ∈ Finset.range (k + 1), ((k : ℝ) - r) ^ p) =
      (∑ r ∈ Finset.range (k - 1), ((k : ℝ) - r) ^ p) + 1 := by
    conv_lhs =>
      rw [Finset.sum_range_succ, sub_self, zero_pow (by omega), add_zero,
        hk1, Finset.sum_range_succ]
    rw [← hk1, hlast]
  linarith only [hrefl, hsplit]

private lemma sum_two_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (2 - (r : ℝ) / k)) =
      ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, 2 - (r : ℝ) / k = 2 - (r : ℝ) * (1 / (k : ℝ)) from fun _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, sum_range_cast, Nat.cast_sub hk, Nat.cast_one]
  field_simp; ring

private lemma sum_one_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k)) = ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, 1 - (r : ℝ) / k = ((k : ℝ) - r) * (1 / (k : ℝ)) from
    fun _ ↦ by field_simp, ← Finset.sum_mul]
  have hsum := sum_range_sub_pow hk (by decide : 1 ≤ 1)
  simp only [pow_one] at hsum
  rw [hsum, sum_range_cast, Nat.cast_add, Nat.cast_one]; field_simp; ring

private lemma sum_one_sub_div_sq {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k) ^ 2) =
      ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / k ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, (1 - (r : ℝ) / k) ^ 2 = ((k : ℝ) - r) ^ 2 * (1 / (k : ℝ) ^ 2) from
    fun _ ↦ by field_simp, ← Finset.sum_mul, sum_range_sub_pow hk (by decide : 1 ≤ 2),
    sum_range_sq_cast, Nat.cast_add, Nat.cast_one]; field_simp; ring

private lemma sum_one_sub_div_cube {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k) ^ 3) =
      (((k : ℝ) * ((k : ℝ) + 1) / 2) ^ 2 - 1) / k ^ 3 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, (1 - (r : ℝ) / k) ^ 3 = ((k : ℝ) - r) ^ 3 * (1 / (k : ℝ) ^ 3) from
    fun _ ↦ by field_simp, ← Finset.sum_mul, sum_range_sub_pow hk (by decide : 1 ≤ 3),
    sum_range_cube_cast, Nat.cast_add, Nat.cast_one]; field_simp; ring

private lemma typeIIILead_le_cubic_fixed {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {r0 t1 r2 t3 C_m L_k L_2a S_nml : ℝ}
    (hr0 : 0 < r0) (ht1 : 0 < t1) (hr2 : 0 < r2) (ht3 : 0 < t3)
    (hkm : L_k - C_m ≤ Real.log ((k : ℝ) / m))
    (h2a : L_2a ≤ Real.log (2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k))
    (hsum : (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) ≤ S_nml) :
    let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k
    let S1 : ℝ := ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k
    let S2 : ℝ := ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / k ^ 2
    let S3 : ℝ := (((k : ℝ) * ((k : ℝ) + 1) / 2) ^ 2 - 1) / k ^ 3
    typeIIILead k m x ≤
      (S3 / k) * x ^ 3 +
      (-2 * (1 + Real.log r0) - (L_k - C_m) + (-Real.log t1 - 1) * α / k +
        (2 / k) * (1 + α) ^ 2 / r2 +
        (Real.log t3 + 1) * (k - 1) * (3 * k + 2) / (2 * k ^ 2) + S2 / k) * x ^ 2 +
      (4 * (1 + Real.log r0) - 2 * r0 + 2 * (L_k - C_m) + 2 * (-Real.log t1 - 1) / k +
        (2 / k) * (1 + α) * (Real.log r2 - 1 + 2 / r2) +
        2 * (-Real.log t3 - 1) * (k - 1) / k - 2 * S1 / k) * x +
      (-2 * (1 + Real.log r0) + 2 * r0 - (L_k - C_m) + t1 / k +
        (2 / k) * (Real.log r2 - 1 + 1 / r2) - (2 + α) / k * L_2a +
        (k - 1) / k * t3 + S_nml) := by
  intro α S1 S2 S3
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hα : 0 ≤ α := div_nonneg (by nlinarith only [hk_ge2]) hk_pos.le
  have h1x_pos : 0 < 1 - x := by linarith only [hx1]
  have hlead := typeIIILead_eq hk1 hm x
  dsimp only at hlead
  have h1 : Real.negMulLog ((1 - x) ^ 2) ≤
      -2 * (1 + Real.log r0) * (1 - x) ^ 2 + 2 * r0 * (1 - x) := by
    have hmul := mul_le_mul_of_nonpos_left (log_ge_approx h1x_pos hr0)
      (by nlinarith only [] : (-2 : ℝ) * (1 - x) ^ 2 ≤ 0)
    have hsq : Real.negMulLog ((1 - x) ^ 2) = -2 * (1 - x) ^ 2 * Real.log (1 - x) := by
      rw [sq, Real.negMulLog_mul, Real.negMulLog_def]; dsimp only; ring
    have hrhs : -2 * (1 - x) ^ 2 * (Real.log r0 + 1 - r0 / (1 - x)) =
        -2 * (1 + Real.log r0) * (1 - x) ^ 2 + 2 * r0 * (1 - x) := by
      have hne : 1 - x ≠ 0 := h1x_pos.ne'; field_simp; ring
    rw [hsq, ← hrhs]; exact hmul
  have h2 : -(1 - x) ^ 2 * Real.log ((k : ℝ) / m) ≤ -(1 - x) ^ 2 * (L_k - C_m) := by
    linarith only [mul_le_mul_of_nonneg_left hkm (sq_nonneg (1 - x))]
  have h3 : (1 / (k : ℝ)) * Real.negMulLog (2 * x + α * x ^ 2) ≤
      (1 / (k : ℝ)) * (t1 + (-Real.log t1 - 1) * (2 * x + α * x ^ 2)) :=
    mul_le_mul_of_nonneg_left (negMulLog_tangent_le ht1 (by positivity)) (by positivity)
  have h4 : -(2 / (k : ℝ)) * Real.negMulLog (1 + (1 + α) * x) ≤
      (2 / (k : ℝ)) * ((Real.log r2 - 1 + 1 / r2) +
        (1 + α) * (Real.log r2 - 1 + 2 / r2) * x + (1 + α) ^ 2 / r2 * x ^ 2) := by
    let u : ℝ := 1 + (1 + α) * x
    have hu : 0 < u := by dsimp [u]; nlinarith only [hα, hx0]
    have hmul := mul_le_mul_of_nonneg_left (log_le_approx hu hr2)
      (by positivity : 0 ≤ (2 / (k : ℝ)) * u)
    have hnml : -(2 / (k : ℝ)) * Real.negMulLog u = (2 / (k : ℝ)) * u * Real.log u := by
      rw [Real.negMulLog_def]; dsimp only; ring
    have hrhs : (2 / (k : ℝ)) * u * (Real.log r2 + u / r2 - 1) =
        (2 / (k : ℝ)) * ((Real.log r2 - 1 + 1 / r2) +
          (1 + α) * (Real.log r2 - 1 + 2 / r2) * x + (1 + α) ^ 2 / r2 * x ^ 2) := by
      dsimp [u]; have hr2_ne : r2 ≠ 0 := hr2.ne'; field_simp; ring
    change -(2 / (k : ℝ)) * Real.negMulLog u ≤ _; rw [hnml, ← hrhs]; exact hmul
  have h5 : (1 / (k : ℝ)) * Real.negMulLog (2 + α) ≤ -(2 + α) / (k : ℝ) * L_2a := by
    have hnml : (1 / (k : ℝ)) * Real.negMulLog (2 + α) =
        -((2 + α) / (k : ℝ) * Real.log (2 + α)) := by
      rw [Real.negMulLog_def]; dsimp only; ring
    have hmul := mul_le_mul_of_nonneg_left (h2a : L_2a ≤ Real.log (2 + α))
      (by positivity : 0 ≤ (2 + α) / (k : ℝ))
    linarith only [hnml, hmul,
      show -((2 + α) / (k : ℝ) * L_2a) = -(2 + α) / (k : ℝ) * L_2a by ring]
  have h6 : (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1),
        Real.negMulLog (2 * x - (2 - (r : ℝ) / k) * x ^ 2) ≤
      ((k : ℝ) - 1) / k * t3 + 2 * (-Real.log t3 - 1) * ((k : ℝ) - 1) / k * x +
        (Real.log t3 + 1) * ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k ^ 2) * x ^ 2 := by
    have hpt : ∀ r ∈ Finset.range (k - 1),
        Real.negMulLog (2 * x - (2 - (r : ℝ) / k) * x ^ 2) ≤
          t3 + (-Real.log t3 - 1) * (2 * x - (2 - (r : ℝ) / k) * x ^ 2) := fun r _ ↦ by
      have hr_nn : 0 ≤ (r : ℝ) / k := div_nonneg (Nat.cast_nonneg r) hk_pos.le
      refine negMulLog_tangent_le ht3 ?_
      rw [show 2 * x - (2 - (r : ℝ) / k) * x ^ 2 = x * (2 - (2 - (r : ℝ) / k) * x) by ring]
      exact mul_nonneg hx0 (by nlinarith only [hx0, hx1, hr_nn])
    have hsum_pt := Finset.sum_le_sum hpt
    simp_rw [show ∀ r : ℕ, t3 + (-Real.log t3 - 1) * (2 * x - (2 - (r : ℝ) / k) * x ^ 2) =
        (t3 + (-Real.log t3 - 1) * (2 * x)) -
          (2 - (r : ℝ) / k) * ((-Real.log t3 - 1) * x ^ 2) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, Nat.cast_sub hk1, Nat.cast_one, sum_two_sub_div hk1] at hsum_pt
    exact (mul_le_mul_of_nonneg_left hsum_pt (by positivity)).trans_eq (by field_simp; ring)
  have h7 : (1 / (k : ℝ)) *
        (-2 * ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - x + (r : ℝ) / k * x)) ≤
      (-2 * S1 / k) * x + (S2 / k) * x ^ 2 + (S3 / k) * x ^ 3 := by
    have hpt : ∀ r ∈ Finset.range (k - 1),
        -2 * Real.negMulLog (1 - x + (r : ℝ) / k * x) ≤
          (1 - (r : ℝ) / k) * (-2 * x) + (1 - (r : ℝ) / k) ^ 2 * x ^ 2 +
            (1 - (r : ℝ) / k) ^ 3 * x ^ 3 := fun r hr ↦ by
      let w : ℝ := 1 - (r : ℝ) / k
      have hrk : (r : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr
        (by exact_mod_cast (Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.sub_le k 1)).le)
      have hw0 : 0 ≤ w := sub_nonneg.mpr hrk
      have hw1 : w ≤ 1 := sub_le_self 1 (div_nonneg (Nat.cast_nonneg r) hk_pos.le)
      have hge := negMulLog_ge_quad_cubic (t := 1 - w * x)
        (by nlinarith only [hw0, hw1, hx0, hx1]) (by nlinarith only [hw0, hx0])
      rw [show 1 - x + (r : ℝ) / k * x = 1 - w * x by dsimp [w]; ring]
      change -2 * Real.negMulLog (1 - w * x) ≤ w * (-2 * x) + w ^ 2 * x ^ 2 + w ^ 3 * x ^ 3
      linarith only [hge, show -2 * ((1 - w * x) * (1 - (1 - w * x)) +
          (1 - w * x) * (1 - (1 - w * x)) ^ 2 / 2) =
        w * (-2 * x) + w ^ 2 * x ^ 2 + w ^ 3 * x ^ 3 by ring]
    have hsum_pt := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_mul, sum_one_sub_div hk1, sum_one_sub_div_sq hk1,
      sum_one_sub_div_cube hk1] at hsum_pt
    rw [Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_pt (by positivity)).trans_eq
      (by dsimp [S1, S2, S3]; ring)
  have h12 : Real.negMulLog ((1 - x) ^ 2) - (1 - x) ^ 2 * Real.log ((k : ℝ) / m) ≤
      (-2 * (1 + Real.log r0) * (1 - x) ^ 2 + 2 * r0 * (1 - x)) - (1 - x) ^ 2 * (L_k - C_m) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add h1 (by linarith only [h2])
  have halg : ∀ a1 s1 s2 s3 : ℝ,
      (-2 * (1 + Real.log r0) * (1 - x) ^ 2 + 2 * r0 * (1 - x)) - (1 - x) ^ 2 * (L_k - C_m) +
        ((1 / (k : ℝ)) * (t1 + (-Real.log t1 - 1) * (2 * x + a1 * x ^ 2)) +
          (2 / (k : ℝ)) * ((Real.log r2 - 1 + 1 / r2) +
            (1 + a1) * (Real.log r2 - 1 + 2 / r2) * x + (1 + a1) ^ 2 / r2 * x ^ 2) +
          -(2 + a1) / (k : ℝ) * L_2a) +
        (((k : ℝ) - 1) / k * t3 + 2 * (-Real.log t3 - 1) * ((k : ℝ) - 1) / k * x +
            (Real.log t3 + 1) * ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k ^ 2) * x ^ 2 +
          ((-2 * s1 / k) * x + (s2 / k) * x ^ 2 + (s3 / k) * x ^ 3) + S_nml) =
        (s3 / k) * x ^ 3 +
          (-2 * (1 + Real.log r0) - (L_k - C_m) + (-Real.log t1 - 1) * a1 / k +
            (2 / k) * (1 + a1) ^ 2 / r2 +
            (Real.log t3 + 1) * (k - 1) * (3 * k + 2) / (2 * k ^ 2) + s2 / k) * x ^ 2 +
          (4 * (1 + Real.log r0) - 2 * r0 + 2 * (L_k - C_m) + 2 * (-Real.log t1 - 1) / k +
            (2 / k) * (1 + a1) * (Real.log r2 - 1 + 2 / r2) +
            2 * (-Real.log t3 - 1) * (k - 1) / k - 2 * s1 / k) * x +
          (-2 * (1 + Real.log r0) + 2 * r0 - (L_k - C_m) + t1 / k +
            (2 / k) * (Real.log r2 - 1 + 1 / r2) - (2 + a1) / k * L_2a +
            (k - 1) / k * t3 + S_nml) := fun _ _ _ _ ↦ by ring
  have hsplit :
      typeIIILead k m x =
        Real.negMulLog ((1 - x) ^ 2) - (1 - x) ^ 2 * Real.log ((k : ℝ) / m) +
          ((1 / (k : ℝ)) * Real.negMulLog (2 * x + α * x ^ 2) +
            (-(2 / (k : ℝ)) * Real.negMulLog (1 + (1 + α) * x)) +
            (1 / (k : ℝ)) * Real.negMulLog (2 + α)) +
          ((1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1),
              Real.negMulLog (2 * x - (2 - (r : ℝ) / k) * x ^ 2) +
            (1 / (k : ℝ)) *
              (-2 * ∑ r ∈ Finset.range (k - 1), Real.negMulLog (1 - x + (r : ℝ) / k * x)) +
            (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k)) := by
    rw [hlead]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hsplit]
  exact (add_le_add (add_le_add h12 (add_le_add (add_le_add h3 h4) h5))
    (add_le_add (add_le_add h6 h7) hsum)).trans_eq (halg α S1 S2 S3)

private lemma typeIIILead_le_cubic_kScaled {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {r0 c1 c2 t3 L_k C_m L_km c_a S_nml : ℝ}
    (hr0 : 0 < r0) (hc1 : 0 < c1) (hc2 : 0 < c2) (ht3 : 0 < t3) (hca_pos : 0 < c_a)
    (hLkm : 1 / 2 ≤ L_km) (hkm : L_km * Real.log k - C_m ≤ Real.log ((k : ℝ) / m))
    (hca : c_a * k ≤ 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k)
    (hLk : L_k ≤ Real.log k)
    (hsum : (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) ≤ S_nml) :
    let u : ℝ := 1 / (k : ℝ)
    let A : ℝ := 1 / 4 + 1 / 2 * u + 1 / 4 * u ^ 2 - u ^ 4
    let B : ℝ :=
      (C_m - L_k * L_km - L_k / 2 - Real.log c1 / 2 - 2 * Real.log r0 +
        3 / 2 * Real.log t3 - 2 / 3 + 1 / (2 * c2)) +
      ((L_k + Real.log c1 - Real.log t3 + 1) / 2 + 1 / c2) * u +
      (L_k + Real.log c1 - Real.log t3 + 1 / 6 - 3 / (2 * c2)) * u ^ 2 +
      (-1 - 2 / c2) * u ^ 3 + (2 / c2) * u ^ 4
    let C : ℝ :=
      (-2 * C_m + 2 * L_k * L_km + L_k - 2 * r0 + Real.log c2 +
        4 * Real.log r0 - 2 * Real.log t3) +
      (-L_k - 2 * Real.log c1 + Real.log c2 + 2 * Real.log t3 - 2 + 2 / c2) * u +
      (-2 * L_k - 2 * Real.log c2 + 4 + 2 / c2) * u ^ 2 + (-4 / c2) * u ^ 3
    let D : ℝ :=
      (C_m - L_k * L_km - L_k / 2 + S_nml + c1 + 2 * r0 + t3 -
        Real.log c_a / 2 - 2 * Real.log r0 - 2) +
      (L_k / 2 - t3 + 2 * Real.log c2 - 3 / 2 * Real.log c_a - 2) * u +
      (L_k + Real.log c_a + 2 / c2) * u ^ 2
    typeIIILead k m x ≤ A * x ^ 3 + B * x ^ 2 + C * x + D := by
  intro u A B C D
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hc2_ne : c2 ≠ 0 := hc2.ne'
  have h2a : Real.log c_a + Real.log k ≤
      Real.log (2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) := by
    rw [← Real.log_mul hca_pos.ne' hk0]; exact Real.log_le_log (mul_pos hca_pos hk_pos) hca
  have hbase := typeIIILead_le_cubic_fixed hk hm hx0 hx1 hr0 (mul_pos hc1 hk_pos)
    (mul_pos hc2 hk_pos) ht3 hkm h2a hsum
  dsimp only at hbase
  rw [Real.log_mul hc1.ne' hk0, Real.log_mul hc2.ne' hk0] at hbase
  have hcoeff_nn : 0 ≤ (L_km + 1 / 2 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) * (1 - x) ^ 2 := by
    have hk_quad : 0 ≤ (k : ℝ) ^ 2 - (k : ℝ) - 2 := by nlinarith only [hk_ge2]
    have heq : 1 / 2 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2 =
        ((k : ℝ) ^ 2 - (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) := by field_simp
    exact mul_nonneg (by linarith [div_nonneg hk_quad (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2)])
      (sq_nonneg _)
  have hlog_rep :
      -((L_km + 1 / 2 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) * (1 - x) ^ 2) * Real.log k ≤
        -((L_km + 1 / 2 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) * (1 - x) ^ 2) * L_k := by
    linarith only [mul_le_mul_of_nonneg_left hLk hcoeff_nn]
  have hid1 :
      ((((((k : ℝ) * ((k : ℝ) + 1) / 2) ^ 2 - 1) / k ^ 3) / k) * x ^ 3 +
        (-2 * (1 + Real.log r0) - (L_km * Real.log k - C_m) +
          (-(Real.log c1 + Real.log k) - 1) * (((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) / k +
          (2 / k) * (1 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) ^ 2 / (c2 * k) +
          (Real.log t3 + 1) * (k - 1) * (3 * k + 2) / (2 * k ^ 2) +
          (((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / k ^ 2) / k) * x ^ 2 +
        (4 * (1 + Real.log r0) - 2 * r0 + 2 * (L_km * Real.log k - C_m) +
          2 * (-(Real.log c1 + Real.log k) - 1) / k +
          (2 / k) * (1 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) *
            (Real.log c2 + Real.log k - 1 + 2 / (c2 * k)) +
          2 * (-Real.log t3 - 1) * (k - 1) / k -
          2 * (((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k) / k) * x +
        (-2 * (1 + Real.log r0) + 2 * r0 - (L_km * Real.log k - C_m) + (c1 * k) / k +
          (2 / k) * (Real.log c2 + Real.log k - 1 + 1 / (c2 * k)) -
          (2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) / k * (Real.log c_a + Real.log k) +
          (k - 1) / k * t3 + S_nml)) -
      (-((L_km + 1 / 2 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) * (1 - x) ^ 2) * Real.log k) =
      (A * x ^ 3 + B * x ^ 2 + C * x + D) -
        (-((L_km + 1 / 2 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) * (1 - x) ^ 2) * L_k) := by
    dsimp [A, B, C, D, u]; field_simp; ring
  linarith only [hbase, hlog_rep, hid1]

private def kScaledCondsNum
    (r0 lr0 c1 lc1 c2 lc2 t3 lt3 L_k C_m L_km lca umin umax a b : ℝ) : Prop :=
  (0 ≤ (L_k + lc1 - lt3 + 1) / 2 + 1 / c2) ∧
  (L_k + lc1 - lt3 + 1 / 6 - 3 / (2 * c2) ≤ 0) ∧
  (0 ≤ -L_k - 2 * lc1 + lc2 + 2 * lt3 - 2 + 2 / c2) ∧
  (0 ≤ -2 * L_k - 2 * lc2 + 4 + 2 / c2) ∧
  (L_k / 2 - t3 + 2 * lc2 - 3 / 2 * lca - 2 ≤ 0) ∧
  (0 ≤ L_k + lca + 2 / c2) ∧
  let Au : ℝ := 1 / 4 + 1 / 2 * umax + 1 / 4 * umax ^ 2 - umin ^ 4
  let Bu : ℝ :=
    (C_m - L_k * L_km - L_k / 2 - lc1 / 2 - 2 * lr0 +
      3 / 2 * lt3 - 2 / 3 + 1 / (2 * c2)) +
    ((L_k + lc1 - lt3 + 1) / 2 + 1 / c2) * umax +
    (L_k + lc1 - lt3 + 1 / 6 - 3 / (2 * c2)) * umin ^ 2 +
    (-1 - 2 / c2) * umin ^ 3 + (2 / c2) * umax ^ 4
  let Cu : ℝ :=
    (-2 * C_m + 2 * L_k * L_km + L_k - 2 * r0 + lc2 +
      4 * lr0 - 2 * lt3) +
    (-L_k - 2 * lc1 + lc2 + 2 * lt3 - 2 + 2 / c2) * umax +
    (-2 * L_k - 2 * lc2 + 4 + 2 / c2) * umax ^ 2 + (-4 / c2) * umin ^ 3
  let Du : ℝ :=
    (C_m - L_k * L_km - L_k / 2 + 1 / 4 + c1 + 2 * r0 + t3 -
      lca / 2 - 2 * lr0 - 2) +
    (L_k / 2 - t3 + 2 * lc2 - 3 / 2 * lca - 2) * umin +
    (L_k + lca + 2 / c2) * umax ^ 2
  (Au * a ^ 3 + Bu * a ^ 2 + Cu * a + Du ≤ 0) ∧
    (Au * a ^ 2 * b + Bu * a * (a + 2 * b) / 3 + Cu * (2 * a + b) / 3 + Du ≤ 0) ∧
    (Au * a * b ^ 2 + Bu * b * (2 * a + b) / 3 + Cu * (a + 2 * b) / 3 + Du ≤ 0) ∧
    (Au * b ^ 3 + Bu * b ^ 2 + Cu * b + Du ≤ 0)

private lemma typeIIILead_kScaled_interval {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {x a b : ℝ}
    (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1 / 2) (hx : x ∈ Set.Icc a b)
    {r0 c1 c2 t3 L_k C_m L_km c_a umin umax : ℝ}
    (hr0 : 0 < r0) (hc1 : 0 < c1) (hc2 : 0 < c2) (ht3 : 0 < t3) (hca_pos : 0 < c_a)
    (hLkm : 1 / 2 ≤ L_km) (hkm : L_km * Real.log k - C_m ≤ Real.log ((k : ℝ) / m))
    (hca : c_a * k ≤ 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) (hLk : L_k ≤ Real.log k)
    (humin0 : 0 ≤ umin) (humin : umin ≤ 1 / (k : ℝ)) (humax : 1 / (k : ℝ) ≤ umax)
    (hcond : kScaledCondsNum r0 (Real.log r0) c1 (Real.log c1) c2 (Real.log c2) t3 (Real.log t3)
      L_k C_m L_km (Real.log c_a) umin umax a b) :
    typeIIILead k m x ≤ 0 := by
  rcases hcond with ⟨hB1, hB2, hC1, hC2, hD1, hD2, hb0, hb1', hb2, hb3⟩
  have hx0 : 0 ≤ x := ha0.trans hx.1
  have hsum : (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) ≤ 1 / 4 :=
    sum_range_nml_div_le (by omega)
  have hcub := typeIIILead_le_cubic_kScaled hk hm hx0 (hx.2.trans hb1) hr0 hc1 hc2 ht3 hca_pos
    hLkm hkm hca hLk hsum
  dsimp only at hcub hb0 hb1' hb2 hb3 ⊢
  let u : ℝ := 1 / (k : ℝ)
  have hu2_le : u ^ 2 ≤ umax ^ 2 := pow_le_pow_left₀ (humin0.trans humin) humax 2
  have hu2_ge : umin ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ humin0 humin 2
  have hu3_ge : umin ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ humin0 humin 3
  have hu4_le : u ^ 4 ≤ umax ^ 4 := pow_le_pow_left₀ (humin0.trans humin) humax 4
  have hu4_ge : umin ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ humin0 humin 4
  let B0 := C_m - L_k * L_km - L_k / 2 - Real.log c1 / 2 - 2 * Real.log r0 +
    3 / 2 * Real.log t3 - 2 / 3 + 1 / (2 * c2)
  let B1 := (L_k + Real.log c1 - Real.log t3 + 1) / 2 + 1 / c2
  let B2 := L_k + Real.log c1 - Real.log t3 + 1 / 6 - 3 / (2 * c2)
  let C0 := -2 * C_m + 2 * L_k * L_km + L_k - 2 * r0 + Real.log c2 +
    4 * Real.log r0 - 2 * Real.log t3
  let C1 := -L_k - 2 * Real.log c1 + Real.log c2 + 2 * Real.log t3 - 2 + 2 / c2
  let C2 := -2 * L_k - 2 * Real.log c2 + 4 + 2 / c2
  let D0 := C_m - L_k * L_km - L_k / 2 + 1 / 4 + c1 + 2 * r0 + t3 -
    Real.log c_a / 2 - 2 * Real.log r0 - 2
  let D1 := L_k / 2 - t3 + 2 * Real.log c2 - 3 / 2 * Real.log c_a - 2
  let D2 := L_k + Real.log c_a + 2 / c2
  let Au := 1 / 4 + 1 / 2 * umax + 1 / 4 * umax ^ 2 - umin ^ 4
  let Bu := B0 + B1 * umax + B2 * umin ^ 2 + (-1 - 2 / c2) * umin ^ 3 + (2 / c2) * umax ^ 4
  let Cu := C0 + C1 * umax + C2 * umax ^ 2 + (-4 / c2) * umin ^ 3
  let Du := D0 + D1 * umin + D2 * umax ^ 2
  have hA : 1 / 4 + 1 / 2 * u + 1 / 4 * u ^ 2 - u ^ 4 ≤ Au := by
    dsimp [Au]; linarith only [humax, hu2_le, hu4_ge]
  have hB3 : -1 - 2 / c2 ≤ 0 := by have : 0 < 2 / c2 := div_pos two_pos hc2; linarith
  have hB : B0 + B1 * u + B2 * u ^ 2 + (-1 - 2 / c2) * u ^ 3 + (2 / c2) * u ^ 4 ≤ Bu :=
    add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left humax hB1))
      (mul_le_mul_of_nonpos_left hu2_ge hB2)) (mul_le_mul_of_nonpos_left hu3_ge hB3))
      (mul_le_mul_of_nonneg_left hu4_le (by positivity))
  have hC : C0 + C1 * u + C2 * u ^ 2 + (-4 / c2) * u ^ 3 ≤ Cu :=
    add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left humax hC1))
      (mul_le_mul_of_nonneg_left hu2_le hC2))
      (mul_le_mul_of_nonpos_left hu3_ge (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc2.le))
  have hD : D0 + D1 * u + D2 * u ^ 2 ≤ Du :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left humin hD1))
      (mul_le_mul_of_nonneg_left hu2_le hD2)
  have hpoly : typeIIILead k m x ≤ Au * x ^ 3 + Bu * x ^ 2 + Cu * x + Du := by
    change typeIIILead k m x ≤ (1 / 4 + 1 / 2 * u + 1 / 4 * u ^ 2 - u ^ 4) * x ^ 3 +
      (B0 + B1 * u + B2 * u ^ 2 + (-1 - 2 / c2) * u ^ 3 + (2 / c2) * u ^ 4) * x ^ 2 +
      (C0 + C1 * u + C2 * u ^ 2 + (-4 / c2) * u ^ 3) * x + (D0 + D1 * u + D2 * u ^ 2) at hcub
    exact hcub.trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hA (pow_nonneg hx0 3))
      (mul_le_mul_of_nonneg_right hB (sq_nonneg x)))
      (mul_le_mul_of_nonneg_right hC hx0)) hD)
  exact hpoly.trans (bernstein_cubic_nonpos hab hx hb0 hb1' hb2 hb3)

private lemma typeIIILead_kScaled_three {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {L_k C_m L_km c_a lca : ℝ} (umin umax : ℝ) (hca_pos : 0 < c_a)
    (hlca : Real.log c_a = lca) (hLkm : 1 / 2 ≤ L_km)
    (hkm : L_km * Real.log k - C_m ≤ Real.log ((k : ℝ) / m))
    (hca : c_a * k ≤ 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k) (hLk : L_k ≤ Real.log k)
    (humin0 : 0 ≤ umin) (humin : umin ≤ 1 / (k : ℝ)) (humax : 1 / (k : ℝ) ≤ umax)
    (h0 : kScaledCondsNum 1 0 (1 / 64) (-6 * Real.log 2) (1 / 8) (-3 * Real.log 2)
      (1 / 8) (-3 * Real.log 2) L_k C_m L_km lca umin umax 0 (1 / 8))
    (h1 : kScaledCondsNum (3 / 4) (Real.log 3 - 2 * Real.log 2) (1 / 16) (-4 * Real.log 2)
      (1 / 4) (-2 * Real.log 2) (1 / 4) (-2 * Real.log 2) L_k C_m L_km lca umin umax
      (1 / 8) (1 / 4))
    (h2 : kScaledCondsNum (5 / 8) (Real.log 5 - 3 * Real.log 2) (1 / 8) (-3 * Real.log 2)
      (1 / 2) (-Real.log 2) (1 / 2) (-Real.log 2) L_k C_m L_km lca umin umax (1 / 4) (1 / 2)) :
    typeIIILead k m x ≤ 0 := by
  by_cases h18 : x ≤ 1 / 8
  · have h0' : kScaledCondsNum 1 (Real.log 1) (1 / 64) (Real.log (1 / 64)) (1 / 8)
        (Real.log (1 / 8)) (1 / 8) (Real.log (1 / 8)) L_k C_m L_km (Real.log c_a)
        umin umax 0 (1 / 8) := by
      rw [Real.log_one, log_one_sixtyfourth, log_one_eighth, hlca]; exact h0
    exact typeIIILead_kScaled_interval hk hm (by norm_num) (by norm_num) (by norm_num) ⟨hx0, h18⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hca_pos hLkm hkm hca hLk
      humin0 humin humax h0'
  · by_cases h14 : x ≤ 1 / 4
    · have h1' : kScaledCondsNum (3 / 4) (Real.log (3 / 4)) (1 / 16) (Real.log (1 / 16)) (1 / 4)
          (Real.log (1 / 4)) (1 / 4) (Real.log (1 / 4)) L_k C_m L_km (Real.log c_a)
          umin umax (1 / 8) (1 / 4) := by
        rw [log_three_div_four, log_one_sixteenth, log_one_fourth, hlca]; exact h1
      exact typeIIILead_kScaled_interval hk hm (by norm_num) (by norm_num) (by norm_num)
        ⟨(not_le.mp h18).le, h14⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hca_pos hLkm hkm hca hLk humin0 humin humax h1'
    · have h2' : kScaledCondsNum (5 / 8) (Real.log (5 / 8)) (1 / 8) (Real.log (1 / 8)) (1 / 2)
          (Real.log (1 / 2)) (1 / 2) (Real.log (1 / 2)) L_k C_m L_km (Real.log c_a)
          umin umax (1 / 4) (1 / 2) := by
        rw [log_five_div_eight, log_one_eighth, log_one_half, hlca]; exact h2
      exact typeIIILead_kScaled_interval hk hm (by norm_num) (by norm_num) (by norm_num)
        ⟨(not_le.mp h14).le, hx1⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hca_pos hLkm hkm hca hLk humin0 humin humax h2'

private def fixedBernNum (k r0 lr0 t1 lt1 r2 lr2 t3 lt3 L_km L_2a S_nml a b : ℝ) : Prop :=
  let α : ℝ := (k * (k - 1) / 2 - 1) / k
  let S1 : ℝ := (k * (k + 1) / 2 - 1) / k
  let S2 : ℝ := (k * (k + 1) * (2 * k + 1) / 6 - 1) / k ^ 2
  let S3 : ℝ := ((k * (k + 1) / 2) ^ 2 - 1) / k ^ 3
  let A : ℝ := S3 / k
  let B : ℝ := -2 * (1 + lr0) - L_km + (-lt1 - 1) * α / k + (2 / k) * (1 + α) ^ 2 / r2 +
    (lt3 + 1) * (k - 1) * (3 * k + 2) / (2 * k ^ 2) + S2 / k
  let C : ℝ := 4 * (1 + lr0) - 2 * r0 + 2 * L_km + 2 * (-lt1 - 1) / k +
    (2 / k) * (1 + α) * (lr2 - 1 + 2 / r2) + 2 * (-lt3 - 1) * (k - 1) / k - 2 * S1 / k
  let D : ℝ := -2 * (1 + lr0) + 2 * r0 - L_km + t1 / k +
    (2 / k) * (lr2 - 1 + 1 / r2) - (2 + α) / k * L_2a + (k - 1) / k * t3 + S_nml
  (A * a ^ 3 + B * a ^ 2 + C * a + D ≤ 0) ∧
    (A * a ^ 2 * b + B * a * (a + 2 * b) / 3 + C * (2 * a + b) / 3 + D ≤ 0) ∧
    (A * a * b ^ 2 + B * b * (2 * a + b) / 3 + C * (a + 2 * b) / 3 + D ≤ 0) ∧
    (A * b ^ 3 + B * b ^ 2 + C * b + D ≤ 0)

private lemma typeIIILead_fixed_three {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {x xmax : ℝ}
    (hx0 : 0 ≤ x) (hxmax : x ≤ xmax) (h14 : 1 / 4 ≤ xmax) (hhalf : xmax ≤ 1 / 2)
    {L_km L_2a S_nml : ℝ}
    (hkm : L_km ≤ Real.log ((k : ℝ) / m))
    (h2a : L_2a ≤ Real.log (2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k))
    (hsum : (1 / (k : ℝ)) * ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k) ≤ S_nml)
    (h0 : fixedBernNum k 1 0 (1 / 4) (-2 * Real.log 2) 1 0 (1 / 8) (-3 * Real.log 2)
      L_km L_2a S_nml 0 (1 / 8))
    (h1 : fixedBernNum k (3 / 4) (Real.log 3 - 2 * Real.log 2) (1 / 2) (-Real.log 2)
      (3 / 2) (Real.log 3 - Real.log 2) (1 / 4) (-2 * Real.log 2) L_km L_2a S_nml (1 / 8) (1 / 4))
    (h2 : fixedBernNum k (5 / 8) (Real.log 5 - 3 * Real.log 2) 1 0 2 (Real.log 2)
      (1 / 2) (-Real.log 2) L_km L_2a S_nml (1 / 4) xmax) :
    typeIIILead k m x ≤ 0 := by
  have hx1 : x ≤ 1 / 2 := hxmax.trans hhalf
  have hkm' : L_km - 0 ≤ Real.log ((k : ℝ) / m) := by linarith
  by_cases h18 : x ≤ 1 / 8
  · have h0' : fixedBernNum k 1 (Real.log 1) (1 / 4) (Real.log (1 / 4)) 1 (Real.log 1) (1 / 8)
        (Real.log (1 / 8)) L_km L_2a S_nml 0 (1 / 8) := by
      rw [Real.log_one, log_one_fourth, log_one_eighth]; exact h0
    have hcub := typeIIILead_le_cubic_fixed hk hm hx0 hx1 (r0 := 1) (t1 := 1 / 4) (r2 := 1)
      (t3 := 1 / 8) (L_k := L_km) (C_m := 0) (L_2a := L_2a) (S_nml := S_nml)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hkm' h2a hsum
    dsimp only [fixedBernNum] at hcub h0'; simp only [sub_zero] at hcub
    exact hcub.trans (bernstein_cubic_nonpos (by norm_num) ⟨hx0, h18⟩
      h0'.1 h0'.2.1 h0'.2.2.1 h0'.2.2.2)
  · by_cases h14' : x ≤ 1 / 4
    · have h1' : fixedBernNum k (3 / 4) (Real.log (3 / 4)) (1 / 2) (Real.log (1 / 2)) (3 / 2)
          (Real.log (3 / 2)) (1 / 4) (Real.log (1 / 4)) L_km L_2a S_nml (1 / 8) (1 / 4) := by
        rw [log_three_div_four, log_one_half, log_three_div_two, log_one_fourth]; exact h1
      have hcub := typeIIILead_le_cubic_fixed hk hm hx0 hx1 (r0 := 3 / 4) (t1 := 1 / 2)
        (r2 := 3 / 2) (t3 := 1 / 4) (L_k := L_km) (C_m := 0) (L_2a := L_2a) (S_nml := S_nml)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hkm' h2a hsum
      dsimp only [fixedBernNum] at hcub h1'; simp only [sub_zero] at hcub
      exact hcub.trans (bernstein_cubic_nonpos (by norm_num) ⟨(not_le.mp h18).le, h14'⟩
        h1'.1 h1'.2.1 h1'.2.2.1 h1'.2.2.2)
    · have h2' : fixedBernNum k (5 / 8) (Real.log (5 / 8)) 1 (Real.log 1) 2 (Real.log 2)
          (1 / 2) (Real.log (1 / 2)) L_km L_2a S_nml (1 / 4) xmax := by
        rw [log_five_div_eight, Real.log_one, log_one_half]; exact h2
      have hcub := typeIIILead_le_cubic_fixed hk hm hx0 hx1 (r0 := 5 / 8) (t1 := 1) (r2 := 2)
        (t3 := 1 / 2) (L_k := L_km) (C_m := 0) (L_2a := L_2a) (S_nml := S_nml)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hkm' h2a hsum
      dsimp only [fixedBernNum] at hcub h2'; simp only [sub_zero] at hcub
      exact hcub.trans (bernstein_cubic_nonpos h14 ⟨(not_le.mp h14').le, hxmax⟩
        h2'.1 h2'.2.1 h2'.2.2.1 h2'.2.2.2)

private lemma nat_le_of_le_sqrt {k m n : ℕ} (hm : (m : ℝ) ≤ Real.sqrt k)
    (hk : k < (n + 1) ^ 2) : m ≤ n := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm_sq : (m : ℝ) ^ 2 ≤ k :=
    (pow_le_pow_left₀ hm_nn hm 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg k))
  have hlt : (m : ℝ) ^ 2 < ((n + 1 : ℕ) : ℝ) ^ 2 := lt_of_le_of_lt hm_sq (by exact_mod_cast hk)
  have hlt_cast : (m : ℝ) < (n + 1 : ℕ) := by nlinarith only [hm_nn, hlt]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_cast)

private lemma log_km_of_le {k m M : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    Real.log k - Real.log M ≤ Real.log ((k : ℝ) / m) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  rw [Real.log_div hk0.ne' hm0.ne']
  linarith [Real.log_le_log hm0 (by exact_mod_cast hmM : (m : ℝ) ≤ M)]

private lemma ca_half_le {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * k ≤ 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [show 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k =
      ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * k) by field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith only [hk1]

private lemma sum_range_nml_div_four :
    (1 / (4 : ℝ)) * ∑ r ∈ Finset.range (4 - 1), Real.negMulLog ((r : ℝ) / 4) ≤
      (1 / 4) * Real.log 2 := by
  have hsum : (∑ r ∈ Finset.range (4 - 1), Real.negMulLog ((r : ℝ) / 4)) = Real.log 2 := by
    rw [show 4 - 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.cast_zero, zero_div, Real.negMulLog_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, show (2 : ℝ) / 4 = 1 / 2 by norm_num]
    simp_rw [Real.negMulLog_def]
    rw [log_one_fourth, log_one_half]; ring
  rw [hsum]

/-- Non-positivity of `typeIIILead` for `(4, 2)` on `[0, 0.469]`. -/
theorem typeIIILead_nonpos_4_2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.469) :
    typeIIILead 4 2 x ≤ 0 := by
  have hkm : Real.log 2 ≤ Real.log ((4 : ℝ) / 2) := by norm_num
  have h2a : Real.log 3 + 1 / 13 ≤ Real.log (2 + ((4 : ℝ) * ((4 : ℝ) - 1) / 2 - 1) / 4) := by
    have h := log_ge_approx (u := 13 / 4) (r := 3) (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith only [h]
  refine typeIIILead_fixed_three (by decide) (by decide) hx0 hx1 (by norm_num) (by norm_num)
    hkm h2a sum_range_nml_div_four ?_ ?_ ?_ <;>
    (dsimp only [fixedBernNum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [log_d9])

/-- Non-positivity of `typeIIILead` for `(5, 3)` on `[0, 0.385]`. -/
theorem typeIIILead_nonpos_5_3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.385) :
    typeIIILead 5 3 x ≤ 0 := by
  have hkm : Real.log 5 - Real.log 3 ≤ Real.log ((5 : ℝ) / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have h2a : 2 * Real.log 2 - 1 / 19 ≤ Real.log (2 + ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / 5) := by
    have h := log_ge_approx (u := 19 / 5) (r := 4) (by norm_num) (by norm_num)
    rw [Real.log_four_eq] at h; norm_num at h ⊢; linarith only [h]
  refine typeIIILead_fixed_three (by decide) (by decide) hx0 hx1 (by norm_num) (by norm_num)
    hkm h2a (sum_range_nml_div_le (k := 5) (by decide)) ?_ ?_ ?_ <;>
    (dsimp only [fixedBernNum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [log_d9])

private lemma typeIIILead_nonpos_5_le2 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : typeIIILead 5 m x ≤ 0 := by
  have hkm : Real.log 5 - Real.log 2 ≤ Real.log ((5 : ℝ) / m) := log_km_of_le (by decide) hm1 hm2
  have h2a : 2 * Real.log 2 - 1 / 19 ≤ Real.log (2 + ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / 5) := by
    have h := log_ge_approx (u := 19 / 5) (r := 4) (by norm_num) (by norm_num)
    rw [Real.log_four_eq] at h; norm_num at h ⊢; linarith only [h]
  refine typeIIILead_fixed_three (by decide) hm1 hx0 hx1 (by norm_num) (by norm_num)
    hkm h2a (sum_range_nml_div_le (k := 5) (by decide)) ?_ ?_ ?_ <;>
    (dsimp only [fixedBernNum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [log_d9])

private lemma typeIIILead_nonpos_6_le2 {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : typeIIILead 6 m x ≤ 0 := by
  have hkm : Real.log 3 ≤ Real.log ((6 : ℝ) / m) := by
    have h6 := log_km_of_le (k := 6) (M := 2) (by decide) hm1 hm2
    norm_num at h6
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h6
    linarith only [h6]
  have h2a : 2 * Real.log 2 + 1 / 13 ≤ Real.log (2 + ((6 : ℝ) * ((6 : ℝ) - 1) / 2 - 1) / 6) := by
    have h := log_ge_approx (u := 13 / 3) (r := 4) (by norm_num) (by norm_num)
    rw [Real.log_four_eq] at h; norm_num at h ⊢; linarith only [h]
  refine typeIIILead_fixed_three (by decide) hm1 hx0 hx1 (by norm_num) (by norm_num)
    hkm h2a (sum_range_nml_div_le (k := 6) (by decide)) ?_ ?_ ?_ <;>
    (dsimp only [fixedBernNum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [log_d9])

private lemma typeIIILead_nonpos_7_8 {k m : ℕ} (hk7 : 7 ≤ k) (hk8 : k ≤ 8)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    typeIIILead k m x ≤ 0 := by
  have hkm : 1 * Real.log k - Real.log 2 ≤ Real.log ((k : ℝ) / m) := by
    simpa only [one_mul, Nat.cast_ofNat] using log_km_of_le (by omega) hm1
      (nat_le_of_le_sqrt (n := 2) hm2 (lt_of_le_of_lt hk8 (by decide)))
  have hca : (2 / 3 : ℝ) * k ≤ 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk8r : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    rw [show 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k =
        ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * k) by field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith only [hk1, hk8r]
  have hLk : Real.log 2 + Real.log 3 + 1 / 7 ≤ Real.log k := by
    have h7 := log_ge_approx (u := 7) (r := 6) (by norm_num) (by norm_num)
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h7
    linarith only [h7, Real.log_le_log (by norm_num) (by exact_mod_cast hk7 : (7 : ℝ) ≤ k)]
  refine typeIIILead_kScaled_three (by omega) hm1 hx0 hx1 (1 / 8) (1 / 7) (by norm_num)
    log_two_div_three (by norm_num) hkm hca hLk (by norm_num)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk8))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk7)) ?_ ?_ ?_ <;>
    (dsimp only [kScaledCondsNum]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num <;> linarith [log_d9])

private lemma typeIIILead_nonpos_9_11 {k m : ℕ} (hk9 : 9 ≤ k) (hk11 : k ≤ 11)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    typeIIILead k m x ≤ 0 := by
  have hkm : 1 * Real.log k - Real.log 3 ≤ Real.log ((k : ℝ) / m) := by
    simpa only [one_mul, Nat.cast_ofNat] using log_km_of_le (by omega) hm1
      (nat_le_of_le_sqrt (n := 3) hm2 (lt_of_le_of_lt hk11 (by decide)))
  have hca : (5 / 8 : ℝ) * k ≤ 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk11r : (k : ℝ) ≤ 11 := by exact_mod_cast hk11
    rw [show 2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / k =
        ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * k) by field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith only [hk1, hk11r]
  have hLk : 2 * Real.log 3 ≤ Real.log k := by
    rw [show 2 * Real.log 3 = Real.log (3 ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk9)
  refine typeIIILead_kScaled_three (by omega) hm1 hx0 hx1 (1 / 11) (1 / 9) (by norm_num)
    log_five_div_eight (by norm_num) hkm hca hLk (by norm_num)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk11))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk9)) ?_ ?_ ?_ <;>
    (dsimp only [kScaledCondsNum]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num <;> linarith [log_d9])

private lemma typeIIILead_nonpos_12_15 {k m : ℕ} (hk12 : 12 ≤ k) (hk15 : k ≤ 15)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    typeIIILead k m x ≤ 0 := by
  have hkm : 1 * Real.log k - Real.log 3 ≤ Real.log ((k : ℝ) / m) := by
    simpa only [one_mul, Nat.cast_ofNat] using log_km_of_le (by omega) hm1
      (nat_le_of_le_sqrt (n := 3) hm2 (lt_of_le_of_lt hk15 (by decide)))
  have hLk : 2 * Real.log 2 + Real.log 3 ≤ Real.log k := by
    have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_four_eq]
    rw [← h12]; exact Real.log_le_log (by norm_num) (by exact_mod_cast hk12)
  refine typeIIILead_kScaled_three (by omega) hm1 hx0 hx1 (1 / 15) (1 / 12) (by norm_num)
    log_one_half (by norm_num) hkm (ca_half_le (by omega)) hLk (by norm_num)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk15))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk12)) ?_ ?_ ?_ <;>
    (dsimp only [kScaledCondsNum]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num <;> linarith [log_d9])

private lemma typeIIILead_nonpos_ge_16 {k m : ℕ} (hk16 : 16 ≤ k)
    (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    typeIIILead k m x ≤ 0 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hkm : (1 / 2 : ℝ) * Real.log k - 0 ≤ Real.log ((k : ℝ) / m) := by
    have hm_sq : (m : ℝ) ^ 2 ≤ k :=
      (pow_le_pow_left₀ hm_pos.le hm2 2).trans_eq (Real.sq_sqrt hk_pos.le)
    have hlog_sq : 2 * Real.log m ≤ Real.log k := by
      rw [show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (pow_pos hm_pos 2) hm_sq
    rw [Real.log_div hk_pos.ne' hm_pos.ne']; linarith only [hlog_sq]
  have hLk : 4 * Real.log 2 ≤ Real.log k := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [← h16]; exact Real.log_le_log (by norm_num) (by exact_mod_cast hk16)
  refine typeIIILead_kScaled_three (by omega) hm1 hx0 hx1 0 (1 / 16) (by norm_num)
    log_one_half (by norm_num) hkm (ca_half_le (by omega)) hLk (by norm_num) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk16)) ?_ ?_ ?_ <;>
    (dsimp only [kScaledCondsNum]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num <;> linarith [log_d9])

/-- Non-positivity of `typeIIILead` for `k ≥ 5`, `1 ≤ m ≤ √k`, and `x ∈ [0, 1 / 2]`. -/
theorem typeIIILead_nonpos_of_sqrt {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    typeIIILead k m x ≤ 0 := by
  by_cases h5 : k = 5
  · subst h5; exact typeIIILead_nonpos_5_le2 hm1 (nat_le_of_le_sqrt hm2 (by decide)) hx0 hx1
  · by_cases h6 : k = 6
    · subst h6; exact typeIIILead_nonpos_6_le2 hm1 (nat_le_of_le_sqrt hm2 (by decide)) hx0 hx1
    · by_cases h8 : k ≤ 8
      · exact typeIIILead_nonpos_7_8 (by omega) h8 hm1 hm2 hx0 hx1
      · by_cases h11 : k ≤ 11
        · exact typeIIILead_nonpos_9_11 (by omega) h11 hm1 hm2 hx0 hx1
        · by_cases h15 : k ≤ 15
          · exact typeIIILead_nonpos_12_15 (by omega) h15 hm1 hm2 hx0 hx1
          · exact typeIIILead_nonpos_ge_16 (by omega) hm1 hm2 hx0 hx1

end LeadConcavity

end Papers.arxiv_2305_19338
