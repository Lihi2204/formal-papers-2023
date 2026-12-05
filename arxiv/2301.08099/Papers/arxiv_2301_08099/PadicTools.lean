module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debopam Chakraborty, Vinodkumar Ghale,
   "Heronian elliptic curves and the size of the $2$-Selmer group", arXiv:2301.08099,
   https://arxiv.org/abs/2301.08099v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08099.HeronianCurve
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-adic Square Criteria, Homogeneous Space Obstructions, and Reciprocity Helpers

This module provides reusable $p$-adic, Hensel lifting, and quadratic reciprocity lemmas supporting
the Section 2 and Section 3 local analyses of Chakraborty and Ghale (`arXiv:2301.08099v1`):

1. **Hensel $p$-adic square criteria**: lifting $a \equiv 1 \pmod 8$ to squares in
   $\mathbb{Q}_2^\times$ and nonzero quadratic residues modulo $p$ to squares in
   $\mathbb{Q}_p^\times$ ($p$ odd).
2. **$p$-adic homogeneous space obstructions**: norm evaluations for squarefree integers,
   divisibility compatibility when $\|z_1\|_p > 1$, impossibility of $p \mid \gcd(b_1, b_2)$ for
   $p \mid n$, and projections of homogeneous space solutions to $\mathbb{Z}/p\mathbb{Z}$.
3. **Legendre reciprocity helpers for $n^2 + 1 = 2q$**: quadratic residue characterization of
   $\pm q \pmod p$ for odd primes $p \mid n$, $q \equiv 1 \pmod 4$, and parity of
   $\Omega_{5, b_1}$ from $(b_1 / q) = 1$.

## Main declarations

- `Papers.arxiv_2301_08099.isSquare_padic_two_of_norm_sub_one_le`,
  `Papers.arxiv_2301_08099.isSquare_padic_two_of_intCast_mod_eight`,
  `Papers.arxiv_2301_08099.isSquare_padic_of_odd_prime_of_isSquare_toZMod`,
  `Papers.arxiv_2301_08099.isSquare_padic_of_odd_prime_intCast`: Hensel square criteria over
  $\mathbb{Q}_2$ and $\mathbb{Q}_p$.
- `Papers.arxiv_2301_08099.homogSol_dvd_iff_of_one_lt_norm`,
  `Papers.arxiv_2301_08099.homogSol_not_both_dvd_of_dvd_n`,
  `Papers.arxiv_2301_08099.homogSol_zmod_of_one_lt_norm`,
  `Papers.arxiv_2301_08099.homogSol_zmod_of_norm_le_one`,
  `Papers.arxiv_2301_08099.homogSol_norm_le_one_of_z₁`: $p$-adic homogeneous space obstruction
  lemmas.
- `Papers.arxiv_2301_08099.isSquare_q_zmod_iff`,
  `Papers.arxiv_2301_08099.odd_sq_add_one_eq_two_mul_mod_four`,
  `Papers.arxiv_2301_08099.isSquare_zmod_q_iff_even_five_count`: quadratic reciprocity helpers
  for $n^2 + 1 = 2q$.

## Source correspondence

- `main.tex` (`arXiv:2301.08099v1`):
  - Section 2, Lemmas 2.2–2.3 (, , lines 169–193) and Section 3
    (lines 194–228): $p$-adic local lifting, modulo-$p$ reduction, and quadratic reciprocity tools.
-/

public section

namespace Papers.arxiv_2301_08099

open WeierstrassCurve PaperLib.WeierstrassCurve NumberField IsDedekindDomain

/-! ### Hensel $p$-adic square criteria -/

/-- Any element `x : ℚ_[2]` satisfying `‖x - 1‖ ≤ 2 ^ (-3)` is a square in `ℚ_[2]`. -/
theorem isSquare_padic_two_of_norm_sub_one_le (x : ℚ_[2])
    (hx : ‖x - 1‖ ≤ (2 : ℝ) ^ (-(3 : ℤ))) : IsSquare x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hlt : (2 : ℝ) ^ (-(3 : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
    norm_num at hx
  have hval2 : TauCeti.natCastValuation ℚ_[2] 2 two_ne_zero ≤ 1 := by
    rw [Padic.natCastValuation_self]
  have hdepth : 2 * TauCeti.natCastValuation ℚ_[2] 2 (two_ne_zero (α := ℚ_[2])) + 1 ≤ 3 := by
    omega
  obtain ⟨u, hu⟩ := TauCeti.unitFiltration_le_range_powMonoidHom_two (two_ne_zero (α := ℚ_[2]))
    (TauCeti.unitFiltration_antitone hdepth
      ((Padic.mem_unitFiltration_iff_norm_sub_one_le (x := Units.mk0 x hx0)
        (by norm_num)).mpr hx))
  exact ⟨(u : ℚ_[2]), by simpa [← pow_two] using (congrArg Units.val hu).symm⟩

/-- Every integer `a ≡ 1 (mod 8)` is a square in `ℚ_[2]`. -/
theorem isSquare_padic_two_of_intCast_mod_eight {a : ℤ} (ha : a % 8 = 1) :
    IsSquare (a : ℚ_[2]) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a - 1 = 8 * m := ⟨(a - 1) / 8, by omega⟩
  have hnorm : ‖(a : ℚ_[2]) - 1‖ ≤ (2 : ℝ) ^ (-(3 : ℤ)) := by
    have heq : (a : ℚ_[2]) - 1 = (2 : ℚ_[2]) ^ 3 * (m : ℚ_[2]) := by
      have hq : ((a - 1 : ℤ) : ℚ_[2]) = ((8 * m : ℤ) : ℚ_[2]) := congrArg Int.cast hm
      push_cast at hq
      linear_combination hq
    have h2n : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [heq, norm_mul, norm_pow, h2n]
    have hmle : ‖(m : ℚ_[2])‖ ≤ 1 :=
      (PadicInt.norm_def (z := (m : ℤ_[2]))).symm.trans_le (PadicInt.norm_le_one _)
    calc ((2 : ℝ)⁻¹) ^ 3 * ‖(m : ℚ_[2])‖ ≤ ((2 : ℝ)⁻¹) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hmle (by positivity)
      _ = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
  exact isSquare_padic_two_of_norm_sub_one_le (a : ℚ_[2]) hnorm

private lemma padicInt_norm_le_inv_of_toZMod_eq_zero {p : ℕ} [hp : Fact p.Prime] (z : ℤ_[p])
    (hz : PadicInt.toZMod z = 0) : ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
  have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; exact hz
  have hnotUnit : ¬ IsUnit z := (IsLocalRing.mem_maximalIdeal _).mp hmem
  have hne1 : ‖(z : ℚ_[p])‖ ≠ 1 := fun h1 ↦
    hnotUnit (PadicInt.isUnit_iff.mpr ((PadicInt.norm_def (z := z)).trans h1))
  have hlt1 : ‖(z : ℚ_[p])‖ < 1 :=
    lt_of_le_of_ne ((PadicInt.norm_def (z := z)).symm.trans_le (PadicInt.norm_le_one z)) hne1
  rcases eq_or_ne (z : ℚ_[p]) 0 with hz0 | hz0
  · rw [hz0, norm_zero]; positivity
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    rw [Padic.norm_eq_zpow_neg_valuation hz0, ← zpow_zero (p : ℝ),
      (zpow_right_strictMono₀ hp1).lt_iff_lt] at hlt1
    rw [Padic.norm_eq_zpow_neg_valuation hz0, (zpow_right_strictMono₀ hp1).le_iff_le]
    omega

/-- Hensel square lifting for odd primes `p`: if `x : ℤ_[p]` has `PadicInt.toZMod x` a nonzero
square in `ZMod p`, then `(x : ℚ_[p])` is a square in `ℚ_[p]`. -/
theorem isSquare_padic_of_odd_prime_of_isSquare_toZMod {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (x : ℤ_[p]) (hx0 : PadicInt.toZMod x ≠ 0)
    (hsq : IsSquare (PadicInt.toZMod x)) : IsSquare (x : ℚ_[p]) := by
  obtain ⟨u₀, hu₀⟩ := hsq
  let w : ℤ_[p] := (u₀.val : ℤ_[p])
  have hw_mod : PadicInt.toZMod w = u₀ := by simp [w]
  have hu₀0 : u₀ ≠ 0 := fun h0 ↦ hx0 (by rw [hu₀, h0, zero_mul])
  have hw_not_max : w ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; simp [hw_mod, hu₀0]
  have hw_unit : IsUnit w := IsLocalRing.notMem_maximalIdeal.mp hw_not_max
  have hwnorm : ‖(w : ℚ_[p])‖ = 1 :=
    (PadicInt.norm_def (z := w)).symm.trans (PadicInt.isUnit_iff.mp hw_unit)
  have hw0 : (w : ℚ_[p]) ≠ 0 := fun h0 ↦ by simp [h0] at hwnorm
  have hdiff_mod : PadicInt.toZMod (x - w ^ 2) = 0 := by
    simp [hw_mod, hu₀, sq]
  have hdiff_norm : ‖(x : ℚ_[p]) - (w : ℚ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    simpa using padicInt_norm_le_inv_of_toZMod_eq_zero (x - w ^ 2) hdiff_mod
  let y : ℚ_[p] := (x : ℚ_[p]) * ((w : ℚ_[p]) ^ 2)⁻¹
  have hynorm : ‖y - 1‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    have hy_eq : y - 1 = ((x : ℚ_[p]) - (w : ℚ_[p]) ^ 2) * ((w : ℚ_[p]) ^ 2)⁻¹ := by
      simp only [y]; rw [sub_mul, mul_inv_cancel₀ (pow_ne_zero 2 hw0)]
    rw [hy_eq, norm_mul, norm_inv, norm_pow, hwnorm, one_pow, inv_one, mul_one]
    exact hdiff_norm
  have hy0 : y ≠ 0 := by
    intro hy0
    have hlt : (p : ℝ) ^ (-(1 : ℤ)) < 1 :=
      zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by norm_num)
    rw [hy0, zero_sub, norm_neg, norm_one] at hynorm
    linarith
  have hval2 : TauCeti.natCastValuation ℚ_[p] 2 two_ne_zero = 0 :=
    Padic.natCastValuation_two p hp2
  have hdepth : 2 * TauCeti.natCastValuation ℚ_[p] 2 (two_ne_zero (α := ℚ_[p])) + 1 ≤ 1 := by
    omega
  obtain ⟨u, hu⟩ := TauCeti.unitFiltration_le_range_powMonoidHom_two (two_ne_zero (α := ℚ_[p]))
    (TauCeti.unitFiltration_antitone hdepth
      ((Padic.mem_unitFiltration_iff_norm_sub_one_le (x := Units.mk0 y hy0)
        (by norm_num)).mpr hynorm))
  refine ⟨(u : ℚ_[p]) * (w : ℚ_[p]), ?_⟩
  have hu2 : (u : ℚ_[p]) ^ 2 = y := by
    simpa [← pow_two] using congrArg Units.val hu
  calc (x : ℚ_[p]) = y * (w : ℚ_[p]) ^ 2 := (inv_mul_cancel_right₀ (pow_ne_zero 2 hw0) _).symm
    _ = (u : ℚ_[p]) ^ 2 * (w : ℚ_[p]) ^ 2 := by rw [hu2]
    _ = ((u : ℚ_[p]) * (w : ℚ_[p])) * ((u : ℚ_[p]) * (w : ℚ_[p])) := by ring

/-- Specialization of `isSquare_padic_of_odd_prime_of_isSquare_toZMod` to integer casts. -/
theorem isSquare_padic_of_odd_prime_intCast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha0 : (a : ZMod p) ≠ 0) (hsq : IsSquare (a : ZMod p)) : IsSquare (a : ℚ_[p]) := by
  have hmod : PadicInt.toZMod (a : ℤ_[p]) = (a : ZMod p) := by simp
  exact isSquare_padic_of_odd_prime_of_isSquare_toZMod hp2 (a : ℤ_[p])
    (hmod ▸ ha0) (hmod ▸ hsq)

/-! ### $p$-adic homogeneous space obstruction helpers -/

/-- If a prime `p` does not divide an integer `a`, then `‖(a : ℚ_[p])‖ = 1`. -/
theorem padic_norm_intCast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : ‖(a : ℚ_[p])‖ = 1 :=
  (PadicInt.norm_def (z := (a : ℤ_[p]))).symm.trans
    (PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr ha))

/-- If a prime `p` divides a squarefree integer `a`, then `‖(a : ℚ_[p])‖ = (p : ℝ)⁻¹`. -/
theorem padic_norm_intCast_eq_inv_of_dvd {p : ℕ} [hp : Fact p.Prime] {a : ℤ}
    (ha : (p : ℤ) ∣ a) (hasf : Squarefree a) : ‖(a : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := ha
  have hk : ¬ (p : ℤ) ∣ k := fun ⟨m, hm⟩ ↦
    (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hasf p ⟨m, by rw [hm]; ring⟩)
  push_cast; rw [norm_mul, Padic.norm_p, padic_norm_intCast_eq_one_of_not_dvd hk, mul_one]

/-- If `(z₁, z₂, z₃)` solves the Heronian homogeneous space over `ℚ_[p]` (`p` prime) for squarefree
`b₁, b₂` and `1 < ‖z₁‖`, then `(p : ℤ) ∣ b₁ ↔ (p : ℤ) ∣ b₂`. -/
theorem homogSol_dvd_iff_of_one_lt_norm {p n : ℕ} [hp : Fact p.Prime] {b₁ b₂ : ℤ}
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂) {z₁ z₂ z₃ : ℚ_[p]}
    (hsol : SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃)
    (hz₁gt : 1 < ‖z₁‖) : ((p : ℤ) ∣ b₁) ↔ ((p : ℤ) ∣ b₂) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₁gt; linarith
  have hz₁neg : z₁.valuation < 0 := by
    rw [Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_zero (p : ℝ),
      (zpow_right_strictMono₀ hp1).lt_iff_lt] at hz₁gt
    omega
  obtain ⟨hz₂0, hz₂val⟩ := homogSol_padic_val_z₁_eq_z₂ hb₁ hb₂ hsol hz₁0 hz₁neg
  have h1 : (b₁ : ℚ_[p]) * z₁ ^ 2 - (b₂ : ℚ_[p]) * z₂ ^ 2 = 1 := by
    simpa using ((splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol).1
  have hdiv : (b₁ : ℚ_[p]) - (b₂ : ℚ_[p]) * (z₂ / z₁) ^ 2 = (z₁ ^ 2)⁻¹ := by
    have hz1sq0 : z₁ ^ 2 ≠ 0 := pow_ne_zero 2 hz₁0
    calc (b₁ : ℚ_[p]) - (b₂ : ℚ_[p]) * (z₂ / z₁) ^ 2 =
          ((b₁ : ℚ_[p]) * z₁ ^ 2 - (b₂ : ℚ_[p]) * z₂ ^ 2) * (z₁ ^ 2)⁻¹ := by
            field_simp [hz1sq0]
      _ = (z₁ ^ 2)⁻¹ := by rw [h1, one_mul]
  have hw_norm : ‖z₂ / z₁‖ = 1 := by
    rw [norm_div, Padic.norm_eq_zpow_neg_valuation hz₂0, Padic.norm_eq_zpow_neg_valuation hz₁0,
      hz₂val, div_self (by positivity)]
  have hrem_lt : ‖(z₁ ^ 2)⁻¹‖ < (p : ℝ)⁻¹ := by
    rw [norm_inv, norm_pow, Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_natCast, ← zpow_mul,
      ← zpow_neg, ← zpow_neg_one, (zpow_right_strictMono₀ hp1).lt_iff_lt]
    omega
  have hnorm_eq : ‖(b₁ : ℚ_[p])‖ = ‖(b₂ : ℚ_[p])‖ := by
    by_contra hne
    have hne' : ‖(b₁ : ℚ_[p])‖ ≠ ‖-((b₂ : ℚ_[p]) * (z₂ / z₁) ^ 2)‖ := by
      rwa [norm_neg, norm_mul, norm_pow, hw_norm, one_pow, mul_one]
    have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne'
    rw [← sub_eq_add_neg, hdiv] at hmax
    have hle1 : ‖(b₁ : ℚ_[p])‖ < (p : ℝ)⁻¹ :=
      lt_of_le_of_lt ((le_max_left _ _).trans_eq hmax.symm) hrem_lt
    by_cases hd₁ : (p : ℤ) ∣ b₁
    · linarith [padic_norm_intCast_eq_inv_of_dvd hd₁ hb₁]
    · linarith [padic_norm_intCast_eq_one_of_not_dvd hd₁, inv_lt_one_of_one_lt₀ hp1]
  refine ⟨fun hd₁ ↦ ?_, fun hd₂ ↦ ?_⟩
  · by_contra hd₂
    linarith [padic_norm_intCast_eq_inv_of_dvd hd₁ hb₁, padic_norm_intCast_eq_one_of_not_dvd hd₂,
      inv_lt_one_of_one_lt₀ hp1]
  · by_contra hd₁
    linarith [padic_norm_intCast_eq_inv_of_dvd hd₂ hb₂, padic_norm_intCast_eq_one_of_not_dvd hd₁,
      inv_lt_one_of_one_lt₀ hp1]

/-- If `p` is a prime dividing `n` and `b₁, b₂` are squarefree, then `(p : ℤ) ∣ b₁`
and `(p : ℤ) ∣ b₂` cannot both hold when `SplitCubicHomogSol` is solvable over `ℚ_[p]`. -/
theorem homogSol_not_both_dvd_of_dvd_n {p n : ℕ} [hp : Fact p.Prime]
    (hpn : p ∣ n) {b₁ b₂ : ℤ} (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂)
    (hpb₁ : (p : ℤ) ∣ b₁) (hpb₂ : (p : ℤ) ∣ b₂) {z₁ z₂ z₃ : ℚ_[p]}
    (hsol : SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃) : False := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨h1, h2⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
  simp only [sub_zero] at h1 h2
  by_cases hz₁ : 1 < ‖z₁‖
  · have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₁; linarith
    have hz₁val : z₁.valuation < 0 := by
      rw [Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_zero (p : ℝ),
        (zpow_right_strictMono₀ hp1).lt_iff_lt] at hz₁
      omega
    have hterm1 : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ = (p : ℝ) ^ (-2 * z₁.valuation - 1) := by
      rw [norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hpb₁ hb₁,
        Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (by positivity)]
      congr 1; push_cast; ring
    have hterm1_gt1 : 1 < ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ := by
      rw [hterm1, ← zpow_zero (p : ℝ), (zpow_right_strictMono₀ hp1).lt_iff_lt]; omega
    have hn_norm : ‖-(n : ℚ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-(2 : ℤ)) := by
      rw [norm_neg, norm_pow]
      obtain ⟨m, rfl⟩ := hpn
      push_cast; rw [norm_mul, Padic.norm_p]
      have hmle : ‖(m : ℚ_[p])‖ ≤ 1 :=
        (PadicInt.norm_def (z := (m : ℤ_[p]))).symm.trans_le (PadicInt.norm_le_one _)
      calc ((p : ℝ)⁻¹ * ‖(m : ℚ_[p])‖) ^ 2 ≤ ((p : ℝ)⁻¹ * 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hmle (by positivity)) 2
        _ = (p : ℝ) ^ (-(2 : ℤ)) := by
            rw [mul_one, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul]; norm_num
    have hlt1 : (p : ℝ) ^ (-(2 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp1 (by norm_num)
    rcases eq_or_ne z₃ 0 with rfl | hz₃0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at h2
      rw [h2] at hterm1_gt1
      linarith
    · have hterm2 : ‖(b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2‖ =
          (p : ℝ) ^ (-2 * z₃.valuation - 2) := by
        rw [norm_mul, norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hpb₁ hb₁,
          padic_norm_intCast_eq_inv_of_dvd hpb₂ hb₂, Padic.norm_eq_zpow_neg_valuation hz₃0,
          ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by positivity),
          ← zpow_add₀ (by positivity)]
        congr 1; push_cast; ring
      have hne_norm : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ ≠
          ‖-((b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2)‖ := by
        rw [norm_neg, hterm1, hterm2]
        intro heq
        have := (zpow_right_strictMono₀ hp1).injective heq
        omega
      have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm
      rw [← sub_eq_add_neg, h2] at hmax
      have hle : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ ≤ (p : ℝ) ^ (-(2 : ℤ)) :=
        ((le_max_left _ _).trans_eq hmax.symm).trans hn_norm
      linarith
  · push Not at hz₁
    have hb₁z₁ : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hpb₁ hb₁]
      calc (p : ℝ)⁻¹ * ‖z₁‖ ^ 2 ≤ (p : ℝ)⁻¹ * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₁ 2) (by positivity)
        _ = (p : ℝ)⁻¹ := by ring
    have hb₂z₂ : ‖(b₂ : ℚ_[p]) * z₂ ^ 2‖ = 1 := by
      have heq : (b₂ : ℚ_[p]) * z₂ ^ 2 = (b₁ : ℚ_[p]) * z₁ ^ 2 + -1 := by linear_combination -h1
      have hne : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ ≠ ‖(-1 : ℚ_[p])‖ := by
        rw [norm_neg, norm_one]; linarith [inv_lt_one_of_one_lt₀ hp1]
      have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [← heq] at hmax
      rw [hmax, norm_neg, norm_one, max_eq_right (hb₁z₁.trans (inv_lt_one_of_one_lt₀ hp1).le)]
    rcases eq_or_ne z₂ 0 with rfl | hz₂0
    · simp at hb₂z₂
    · rw [norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hpb₂ hb₂,
        Padic.norm_eq_zpow_neg_valuation hz₂0, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (by positivity), ← zpow_zero (p : ℝ)] at hb₂z₂
      have := (zpow_right_strictMono₀ hp1).injective hb₂z₂
      omega

/-- When `¬ (p : ℤ) ∣ b₁`, `¬ (p : ℤ) ∣ b₂`, and `1 < ‖z₁‖`, scaling `(z₁, z₂, z₃)` by
`p ^ (-z₁.valuation)` yields nonzero elements `(y₁, y₂, y₃)` in `ZMod p` satisfying
`b₁ * y₁ ^ 2 - b₂ * y₂ ^ 2 = 0` and `b₁ * y₁ ^ 2 - b₁ * b₂ * y₃ ^ 2 = 0`. -/
theorem homogSol_zmod_of_one_lt_norm {p n : ℕ} [hp : Fact p.Prime] {b₁ b₂ : ℤ}
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂)
    (hnb₁ : ¬ (p : ℤ) ∣ b₁) (hnb₂ : ¬ (p : ℤ) ∣ b₂)
    {z₁ z₂ z₃ : ℚ_[p]}
    (hsol : SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃)
    (hz₁ : 1 < ‖z₁‖) :
    ∃ y₁ y₂ y₃ : ZMod p, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0 ∧
      (b₁ : ZMod p) * y₁ ^ 2 - (b₂ : ZMod p) * y₂ ^ 2 = 0 ∧
      (b₁ : ZMod p) * y₁ ^ 2 - (b₁ : ZMod p) * (b₂ : ZMod p) * y₃ ^ 2 = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₁; linarith
  have hz₁neg : z₁.valuation < 0 := by
    rw [Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_zero (p : ℝ),
      (zpow_right_strictMono₀ hp1).lt_iff_lt] at hz₁
    omega
  obtain ⟨hz₂0, hz₂val⟩ := homogSol_padic_val_z₁_eq_z₂ hb₁ hb₂ hsol hz₁0 hz₁neg
  obtain ⟨h1_p, h2_p⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
  simp only [sub_zero] at h1_p h2_p
  have hb₁_norm1 : ‖(b₁ : ℚ_[p])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd hnb₁
  have hb₂_norm1 : ‖(b₂ : ℚ_[p])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd hnb₂
  have hbz₁_norm : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ = (p : ℝ) ^ (-2 * z₁.valuation) := by
    rw [norm_mul, hb₁_norm1, one_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hz₁0,
      ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  have hbz₁_gt1 : 1 < ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ := by
    rw [hbz₁_norm, ← zpow_zero (p : ℝ), (zpow_right_strictMono₀ hp1).lt_iff_lt]; omega
  have hn_le1 : ‖(n : ℚ_[p]) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    have h1n : ‖(n : ℚ_[p])‖ ≤ 1 :=
      (PadicInt.norm_def (z := (n : ℤ_[p]))).symm.trans_le (PadicInt.norm_le_one _)
    nlinarith [norm_nonneg (n : ℚ_[p])]
  have h3_eq : (b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2 =
      (b₁ : ℚ_[p]) * z₁ ^ 2 + (n : ℚ_[p]) ^ 2 := by
    linear_combination -h2_p
  have h3_norm : ‖(b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2‖ = (p : ℝ) ^ (-2 * z₁.valuation) := by
    rw [h3_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := (b₁ : ℚ_[p]) * z₁ ^ 2) (y := (n : ℚ_[p]) ^ 2) (by linarith),
      max_eq_left (by linarith), hbz₁_norm]
  have hz₃0 : z₃ ≠ 0 := fun h0 ↦ by
    rw [h0, sq, mul_zero, mul_zero, norm_zero] at h3_norm
    exact (zpow_pos (by positivity) _).ne h3_norm
  have hz₃val : z₃.valuation = z₁.valuation := by
    rw [norm_mul, norm_mul, hb₁_norm1, hb₂_norm1, one_mul, one_mul, norm_pow,
      Padic.norm_eq_zpow_neg_valuation hz₃0, ← zpow_natCast, ← zpow_mul] at h3_norm
    have := (zpow_right_strictMono₀ hp1).injective h3_norm
    omega
  let k : ℤ := -z₁.valuation
  have hkpos : 0 < k := by omega
  let s : ℚ_[p] := (p : ℚ_[p]) ^ k
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hs_norm : ‖s‖ = (p : ℝ) ^ z₁.valuation := by
    simp only [s, k, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg, neg_neg]
  have hw₁ : ‖s * z₁‖ = 1 := by
    rw [norm_mul, hs_norm, Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_add₀ (by positivity),
      add_neg_cancel, zpow_zero]
  have hw₂ : ‖s * z₂‖ = 1 := by
    rw [norm_mul, hs_norm, Padic.norm_eq_zpow_neg_valuation hz₂0, hz₂val,
      ← zpow_add₀ (by positivity), add_neg_cancel, zpow_zero]
  have hw₃ : ‖s * z₃‖ = 1 := by
    rw [norm_mul, hs_norm, Padic.norm_eq_zpow_neg_valuation hz₃0, hz₃val,
      ← zpow_add₀ (by positivity), add_neg_cancel, zpow_zero]
  have h1' : (b₁ : ℚ_[p]) * (s * z₁) ^ 2 - (b₂ : ℚ_[p]) * (s * z₂) ^ 2 = s ^ 2 := by
    calc (b₁ : ℚ_[p]) * (s * z₁) ^ 2 - (b₂ : ℚ_[p]) * (s * z₂) ^ 2 =
          s ^ 2 * ((b₁ : ℚ_[p]) * z₁ ^ 2 - (b₂ : ℚ_[p]) * z₂ ^ 2) := by ring
      _ = s ^ 2 := by rw [h1_p, mul_one]
  have h2' : (b₁ : ℚ_[p]) * (s * z₁) ^ 2 -
      (b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * (s * z₃) ^ 2 = -(s * (n : ℚ_[p])) ^ 2 := by
    calc (b₁ : ℚ_[p]) * (s * z₁) ^ 2 - (b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * (s * z₃) ^ 2 =
          s ^ 2 * ((b₁ : ℚ_[p]) * z₁ ^ 2 - (b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2) := by ring
      _ = -(s * (n : ℚ_[p])) ^ 2 := by rw [h2_p]; ring
  let u₁ : ℤ_[p] := Padic.lift (s * z₁) hw₁.le
  let u₂ : ℤ_[p] := Padic.lift (s * z₂) hw₂.le
  let u₃ : ℤ_[p] := Padic.lift (s * z₃) hw₃.le
  have hs_sq_norm : ‖s ^ 2‖ = (p : ℝ) ^ (-2 * k) := by
    rw [norm_pow, hs_norm, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have hsr1_le : ‖s ^ 2 / (p : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, hs_sq_norm, Padic.norm_p, ← zpow_neg_one, ← zpow_sub₀ (by positivity),
      ← zpow_zero (p : ℝ), (zpow_right_strictMono₀ hp1).le_iff_le]
    omega
  have hsn_le : ‖s * (n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k) := by
    rw [norm_mul, hs_norm]
    have hn1 : ‖(n : ℚ_[p])‖ ≤ 1 :=
      (PadicInt.norm_def (z := (n : ℤ_[p]))).symm.trans_le (PadicInt.norm_le_one _)
    calc (p : ℝ) ^ z₁.valuation * ‖(n : ℚ_[p])‖ ≤ (p : ℝ) ^ z₁.valuation * 1 :=
          mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = (p : ℝ) ^ (-k) := by simp [k]
  have hsr2_le : ‖(-(s * (n : ℚ_[p])) ^ 2) / (p : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_pow, Padic.norm_p]
    have hnum : ‖s * (n : ℚ_[p])‖ ^ 2 ≤ (p : ℝ) ^ (-2 * k) := by
      calc ‖s * (n : ℚ_[p])‖ ^ 2 ≤ ((p : ℝ) ^ (-k)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsn_le 2
        _ = (p : ℝ) ^ (-2 * k) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    calc ‖s * (n : ℚ_[p])‖ ^ 2 / (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-2 * k) / (p : ℝ)⁻¹ :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 := by
          rw [← zpow_neg_one, ← zpow_sub₀ (by positivity), ← zpow_zero (p : ℝ),
            (zpow_right_strictMono₀ hp1).le_iff_le]
          omega
  let ur1 : ℤ_[p] := Padic.lift (s ^ 2 / (p : ℚ_[p])) hsr1_le
  let ur2 : ℤ_[p] := Padic.lift ((-(s * (n : ℚ_[p])) ^ 2) / (p : ℚ_[p])) hsr2_le
  have hZ1 : (b₁ : ℤ_[p]) * u₁ ^ 2 - (b₂ : ℤ_[p]) * u₂ ^ 2 = (p : ℤ_[p]) * ur1 := by
    apply PadicInt.ext
    change (b₁ : ℚ_[p]) * (s * z₁) ^ 2 - (b₂ : ℚ_[p]) * (s * z₂) ^ 2 =
      (p : ℚ_[p]) * (s ^ 2 / (p : ℚ_[p]))
    rw [h1', mul_div_cancel₀ _ hp0]
  have hZ2 : (b₁ : ℤ_[p]) * u₁ ^ 2 - (b₁ : ℤ_[p]) * (b₂ : ℤ_[p]) * u₃ ^ 2 = (p : ℤ_[p]) * ur2 := by
    apply PadicInt.ext
    change (b₁ : ℚ_[p]) * (s * z₁) ^ 2 - (b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * (s * z₃) ^ 2 =
      (p : ℚ_[p]) * ((-(s * (n : ℚ_[p])) ^ 2) / (p : ℚ_[p]))
    rw [h2', mul_div_cancel₀ _ hp0]
  have hm1 := congrArg PadicInt.toZMod hZ1
  have hm2 := congrArg PadicInt.toZMod hZ2
  simp only [map_sub, map_mul, map_pow, map_intCast, map_natCast,
    CharP.cast_eq_zero, zero_mul] at hm1 hm2
  have hu₁_unit : IsUnit u₁ := PadicInt.isUnit_iff.mpr ((PadicInt.norm_def (z := u₁)).trans hw₁)
  have hu₂_unit : IsUnit u₂ := PadicInt.isUnit_iff.mpr ((PadicInt.norm_def (z := u₂)).trans hw₂)
  have hu₃_unit : IsUnit u₃ := PadicInt.isUnit_iff.mpr ((PadicInt.norm_def (z := u₃)).trans hw₃)
  exact ⟨PadicInt.toZMod u₁, PadicInt.toZMod u₂, PadicInt.toZMod u₃,
    (hu₁_unit.map PadicInt.toZMod).ne_zero,
    (hu₂_unit.map PadicInt.toZMod).ne_zero,
    (hu₃_unit.map PadicInt.toZMod).ne_zero, hm1, hm2⟩

/-- When `‖z₁‖ ≤ 1`, `‖z₂‖ ≤ 1`, and `‖z₃‖ ≤ 1` in `ℚ_[p]`, the homogeneous space equations
project to `ZMod p`. -/
theorem homogSol_zmod_of_norm_le_one {p n : ℕ} [Fact p.Prime] {b₁ b₂ : ℤ}
    {z₁ z₂ z₃ : ℚ_[p]} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) (hz₃ : ‖z₃‖ ≤ 1)
    (hsol : SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃) :
    ∃ x₁ x₂ x₃ : ZMod p,
      (b₁ : ZMod p) * x₁ ^ 2 - (b₂ : ZMod p) * x₂ ^ 2 = 1 ∧
      (b₁ : ZMod p) * x₁ ^ 2 - (b₁ : ZMod p) * (b₂ : ZMod p) * x₃ ^ 2 = -(n : ZMod p) ^ 2 ∧
      (b₁ : ZMod p) * (b₂ : ZMod p) * x₃ ^ 2 - (b₂ : ZMod p) * x₂ ^ 2 = (n : ZMod p) ^ 2 + 1 := by
  obtain ⟨h1, h2⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
  simp only [sub_zero] at h1 h2
  let u₁ : ℤ_[p] := Padic.lift z₁ hz₁
  let u₂ : ℤ_[p] := Padic.lift z₂ hz₂
  let u₃ : ℤ_[p] := Padic.lift z₃ hz₃
  have hZ1 : (b₁ : ℤ_[p]) * u₁ ^ 2 - (b₂ : ℤ_[p]) * u₂ ^ 2 = 1 :=
    PadicInt.ext (by simpa [u₁, u₂] using h1)
  have hZ2 : (b₁ : ℤ_[p]) * u₁ ^ 2 - (b₁ : ℤ_[p]) * (b₂ : ℤ_[p]) * u₃ ^ 2 = -(n : ℤ_[p]) ^ 2 :=
    PadicInt.ext (by simpa [u₁, u₃] using h2)
  refine ⟨PadicInt.toZMod u₁, PadicInt.toZMod u₂, PadicInt.toZMod u₃, ?_, ?_, ?_⟩
  · simpa using congrArg PadicInt.toZMod hZ1
  · simpa using congrArg PadicInt.toZMod hZ2
  · have hm1 := congrArg PadicInt.toZMod hZ1
    have hm2 := congrArg PadicInt.toZMod hZ2
    simp only [map_sub, map_mul, map_pow, map_intCast, map_natCast, map_one, map_neg] at hm1 hm2
    linear_combination hm1 - hm2

/-- When `‖z₁‖ ≤ 1`, `b₁, b₂` are squarefree, and `¬ ((p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂)`, all three
coordinates `z₁, z₂, z₃` have `‖z_i‖ ≤ 1`. -/
theorem homogSol_norm_le_one_of_z₁ {p n : ℕ} [hp : Fact p.Prime] {b₁ b₂ : ℤ}
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂)
    (hnot_both : ¬ ((p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂)) {z₁ z₂ z₃ : ℚ_[p]}
    (hsol : SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃)
    (hz₁ : ‖z₁‖ ≤ 1) : ‖z₂‖ ≤ 1 ∧ ‖z₃‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hsq_le {c : ℤ} (hc : Squarefree c) {z : ℚ_[p]} (hle : ‖(c : ℚ_[p]) * z ^ 2‖ ≤ 1) :
      ‖z‖ ≤ 1 := by
    rcases eq_or_ne z 0 with rfl | hz0; · simp
    by_cases hd : (p : ℤ) ∣ c
    · have hcn := padic_norm_intCast_eq_inv_of_dvd hd hc
      rw [norm_mul, norm_pow, hcn, Padic.norm_eq_zpow_neg_valuation hz0,
        ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by positivity),
        ← zpow_zero (p : ℝ), (zpow_right_strictMono₀ hp1).le_iff_le] at hle
      rw [Padic.norm_eq_zpow_neg_valuation hz0, ← zpow_zero (p : ℝ),
        (zpow_right_strictMono₀ hp1).le_iff_le]; omega
    · have hcn := padic_norm_intCast_eq_one_of_not_dvd hd
      rw [norm_mul, norm_pow, hcn, one_mul] at hle
      nlinarith [norm_nonneg z]
  obtain ⟨h1, h2⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
  simp only [sub_zero] at h1 h2
  have hb₁_le : ‖(b₁ : ℚ_[p])‖ ≤ 1 :=
    (PadicInt.norm_def (z := (b₁ : ℤ_[p]))).symm.trans_le (PadicInt.norm_le_one _)
  have hb₁z₁ : ‖(b₁ : ℚ_[p]) * z₁ ^ 2‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖(b₁ : ℚ_[p])‖ * ‖z₁‖ ^ 2 ≤ 1 * 1 ^ 2 :=
          mul_le_mul hb₁_le (pow_le_pow_left₀ (norm_nonneg _) hz₁ 2) (by positivity) (by norm_num)
      _ = 1 := by ring
  have hb₂z₂ : ‖(b₂ : ℚ_[p]) * z₂ ^ 2‖ ≤ 1 := by
    have heq : (b₂ : ℚ_[p]) * z₂ ^ 2 = (b₁ : ℚ_[p]) * z₁ ^ 2 - 1 := by linear_combination -h1
    rw [heq, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb₁z₁ (by norm_num))
  have hnz₃ : ‖(b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2‖ ≤ 1 := by
    have heq : (b₁ : ℚ_[p]) * (b₂ : ℚ_[p]) * z₃ ^ 2 =
        (b₁ : ℚ_[p]) * z₁ ^ 2 + (n : ℚ_[p]) ^ 2 := by linear_combination -h2
    have hn_le : ‖(n : ℚ_[p]) ^ 2‖ ≤ 1 := by
      rw [norm_pow]
      have h1n : ‖(n : ℚ_[p])‖ ≤ 1 :=
        (PadicInt.norm_def (z := (n : ℤ_[p]))).symm.trans_le (PadicInt.norm_le_one _)
      nlinarith [norm_nonneg (n : ℚ_[p])]
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb₁z₁ hn_le)
  have hprod_norm : ‖(b₁ : ℚ_[p]) * (b₂ : ℚ_[p])‖ = 1 ∨
      ‖(b₁ : ℚ_[p]) * (b₂ : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    by_cases hd₁ : (p : ℤ) ∣ b₁
    · have hd₂ : ¬ (p : ℤ) ∣ b₂ := fun h2 ↦ hnot_both ⟨hd₁, h2⟩
      right; rw [norm_mul, padic_norm_intCast_eq_inv_of_dvd hd₁ hb₁,
        padic_norm_intCast_eq_one_of_not_dvd hd₂, mul_one]
    · by_cases hd₂ : (p : ℤ) ∣ b₂
      · right; rw [norm_mul, padic_norm_intCast_eq_one_of_not_dvd hd₁,
          padic_norm_intCast_eq_inv_of_dvd hd₂ hb₂, one_mul]
      · left; rw [norm_mul, padic_norm_intCast_eq_one_of_not_dvd hd₁,
          padic_norm_intCast_eq_one_of_not_dvd hd₂, mul_one]
  have hz₃ : ‖z₃‖ ≤ 1 := by
    rcases eq_or_ne z₃ 0 with rfl | hz₃0; · simp
    rcases hprod_norm with h1p | hinvp
    · rw [norm_mul, norm_pow, h1p, one_mul] at hnz₃
      nlinarith [norm_nonneg z₃]
    · rw [norm_mul, norm_pow, hinvp, Padic.norm_eq_zpow_neg_valuation hz₃0,
        ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by positivity),
        ← zpow_zero (p : ℝ), (zpow_right_strictMono₀ hp1).le_iff_le] at hnz₃
      rw [Padic.norm_eq_zpow_neg_valuation hz₃0, ← zpow_zero (p : ℝ),
        (zpow_right_strictMono₀ hp1).le_iff_le]; omega
  exact ⟨hsq_le hb₂ hb₂z₂, hz₃⟩

/-! ### Legendre reciprocity helpers for $n^2 + 1 = 2q$ -/

/-- When `n` is odd, `n^2 + 1 = 2 * q`, and `p` is an odd prime dividing `n`, we have
`IsSquare (q : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7` and
`IsSquare (-(q : ZMod p)) ↔ p % 8 = 1 ∨ p % 8 = 3`. -/
theorem isSquare_q_zmod_iff {n q p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq_eq : n ^ 2 + 1 = 2 * q) (hpn : p ∣ n) :
    (IsSquare (q : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7) ∧
    (IsSquare (-(q : ZMod p)) ↔ p % 8 = 1 ∨ p % 8 = 3) := by
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  have h2q : (2 : ZMod p) * (q : ZMod p) = 1 := by
    have hcast : ((n ^ 2 + 1 : ℕ) : ZMod p) = ((2 * q : ℕ) : ZMod p) := congrArg Nat.cast hq_eq
    push_cast at hcast
    rw [hn0] at hcast
    linear_combination -hcast
  have hq0 : (q : ZMod p) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2q; exact zero_ne_one h2q
  have hq_sq : IsSquare (q : ZMod p) ↔ IsSquare (2 : ZMod p) := by
    have heq : (q : ZMod p) = (2 : ZMod p) * (q : ZMod p) ^ 2 := by
      linear_combination -(q : ZMod p) * h2q
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r * (q : ZMod p)⁻¹, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r * (q : ZMod p), ?_⟩⟩
    · calc (2 : ZMod p) = ((2 : ZMod p) * (q : ZMod p) ^ 2) * ((q : ZMod p)⁻¹) ^ 2 := by
              rw [sq, sq]; field_simp [hq0]
        _ = (q : ZMod p) * ((q : ZMod p)⁻¹) ^ 2 := by rw [← heq]
        _ = (r * (q : ZMod p)⁻¹) * (r * (q : ZMod p)⁻¹) := by rw [hr]; ring
    · calc (q : ZMod p) = (2 : ZMod p) * (q : ZMod p) ^ 2 := heq
        _ = (r * (q : ZMod p)) * (r * (q : ZMod p)) := by rw [hr]; ring
  have hnegq_sq : IsSquare (-(q : ZMod p)) ↔ IsSquare (-2 : ZMod p) := by
    have heq : -(q : ZMod p) = (-2 : ZMod p) * (q : ZMod p) ^ 2 := by
      linear_combination (q : ZMod p) * h2q
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r * (q : ZMod p)⁻¹, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r * (q : ZMod p), ?_⟩⟩
    · calc (-2 : ZMod p) = ((-2 : ZMod p) * (q : ZMod p) ^ 2) * ((q : ZMod p)⁻¹) ^ 2 := by
              rw [sq, sq]; field_simp [hq0]
        _ = -(q : ZMod p) * ((q : ZMod p)⁻¹) ^ 2 := by rw [← heq]
        _ = (r * (q : ZMod p)⁻¹) * (r * (q : ZMod p)⁻¹) := by rw [hr]; ring
    · calc -(q : ZMod p) = (-2 : ZMod p) * (q : ZMod p) ^ 2 := heq
        _ = (r * (q : ZMod p)) * (r * (q : ZMod p)) := by rw [hr]; ring
  exact ⟨hq_sq.trans (ZMod.exists_sq_eq_two_iff hp2),
    hnegq_sq.trans (ZMod.exists_sq_eq_neg_two_iff hp2)⟩

/-- If `n` is odd and `n ^ 2 + 1 = 2 * q`, then `q ≡ 1 (mod 4)`. -/
theorem odd_sq_add_one_eq_two_mul_mod_four {n q : ℕ} (hodd : Odd n)
    (hq_eq : n ^ 2 + 1 = 2 * q) : q % 4 = 1 := by
  obtain ⟨m, rfl⟩ := hodd
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : q = 4 * (2 * k ^ 2 + k) + 1 := by
      have h1 : (2 * (2 * k) + 1) ^ 2 + 1 = 2 * (4 * (2 * k ^ 2 + k) + 1) := by ring
      linarith
    omega
  · have : q = 4 * (2 * k ^ 2 + 3 * k + 1) + 1 := by
      have h1 : (2 * (2 * k + 1) + 1) ^ 2 + 1 = 2 * (4 * (2 * k ^ 2 + 3 * k + 1) + 1) := by ring
      linarith
    omega

/-- For odd `n` with `n ^ 2 + 1 = 2 * q` (`q` prime) and a positive squarefree integer `b₁` whose
prime divisors all divide `n` and lie in `{1, 5} (mod 8)`, `b₁` is a square modulo `q` if and only
if the number of prime divisors of `b₁` congruent to `5 (mod 8)` is even. -/
theorem isSquare_zmod_q_iff_even_five_count {n q : ℕ} [hq : Fact q.Prime]
    (hodd : Odd n) (hq_eq : n ^ 2 + 1 = 2 * q) {b₁ : ℤ} (hb₁pos : 0 < b₁)
    (hb₁sf : Squarefree b₁)
    (hb₁_div : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₁ → p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5)) :
    IsSquare (b₁ : ZMod q) ↔ Even (intPrimeModEightCount 5 b₁) := by
  have hleg_prod : ∀ m : ℕ, ∀ x : ℤ, x.natAbs = m → 0 < x → Squarefree x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5)) →
      legendreSym q x = (-1 : ℤ) ^ intPrimeModEightCount 5 x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hxm hxpos hxsf hxdiv
      rcases eq_or_ne x 1 with rfl | hx1
      · simp
      · have hxnat1 : x.natAbs ≠ 1 := by omega
        let p := x.natAbs.minFac
        have hp : p.Prime := Nat.minFac_prime hxnat1
        have : Fact p.Prime := ⟨hp⟩
        have hpx_nat : p ∣ x.natAbs := Nat.minFac_dvd x.natAbs
        have hpx : (p : ℤ) ∣ x := Int.ofNat_dvd_left.mpr hpx_nat
        obtain ⟨hpn, hpmod⟩ := hxdiv p hp hpx
        have hp2 : p ≠ 2 := by omega
        have hp_mod4 : p % 4 = 1 := by omega
        have hq2 : q ≠ 2 := by
          have := odd_sq_add_one_eq_two_mul_mod_four hodd hq_eq; omega
        have hpq_ne : p ≠ q := by
          intro hpq
          have hq_n2 : q ∣ n ^ 2 := dvd_pow (hpq ▸ hpn) (by norm_num : 2 ≠ 0)
          exact hq.out.not_dvd_one ((Nat.dvd_add_iff_right hq_n2).mpr ⟨2, by linarith⟩)
        have hp_leg : legendreSym q p = if p % 8 = 5 then -1 else 1 := by
          have hpz : ((p : ℤ) : ZMod q) ≠ 0 := by
            rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
            exact fun h ↦ hpq_ne ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp h).symm
          have hrec := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp_mod4 hq2).symm.trans
            (isSquare_q_zmod_iff hp2 hq_eq hpn).1
          split_ifs with h5
          · rw [legendreSym.eq_neg_one_iff]
            intro hsq; push_cast at hsq; rw [hrec] at hsq; omega
          · rw [legendreSym.eq_one_iff' q (by exact_mod_cast hpz)]
            rw [hrec]; omega
        obtain ⟨y, hy_eq⟩ := hpx
        have hypos : 0 < y := by nlinarith [Int.natCast_pos.mpr hp.pos]
        have hysf : Squarefree y := fun d hd ↦ hxsf d (hy_eq ▸ dvd_mul_of_dvd_right hd _)
        have hnp_y : ¬ (p : ℤ) ∣ y := fun ⟨u, hu⟩ ↦
          (Nat.prime_iff_prime_int.mp hp).not_isUnit (hxsf p ⟨u, by rw [hy_eq, hu]; ring⟩)
        have hydiv : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ y → r ∣ n ∧ (r % 8 = 1 ∨ r % 8 = 5) :=
          fun r hr hry ↦ hxdiv r hr (hy_eq ▸ dvd_mul_of_dvd_right hry _)
        have hcop : Nat.Coprime p y.natAbs :=
          hp.coprime_iff_not_dvd.mpr (fun h ↦ hnp_y (Int.ofNat_dvd_left.mpr h))
        have hcnt : intPrimeModEightCount 5 x =
            (if p % 8 = 5 then 1 else 0) + intPrimeModEightCount 5 y := by
          rw [hy_eq, intPrimeModEightCount_def, intPrimeModEightCount_def, Int.natAbs_mul,
            Int.natAbs_natCast, primeModEightCount_mul_of_coprime hcop, primeModEightCount_prime]
        have hlt : y.natAbs < m := by
          rw [← hxm, hy_eq, Int.natAbs_mul, Int.natAbs_natCast]
          exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hypos.ne') hp.one_lt
        rw [hy_eq, legendreSym.mul, hp_leg, ih y.natAbs hlt y rfl hypos hysf hydiv, ← hy_eq, hcnt,
          pow_add]
        split_ifs <;> ring
  have hleg := hleg_prod b₁.natAbs b₁ rfl hb₁pos hb₁sf hb₁_div
  have hb₁q0 : (b₁ : ZMod q) ≠ 0 := by
    intro h0
    have hqdvd : (q : ℤ) ∣ b₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ q).mp h0
    obtain ⟨hqn, _⟩ := hb₁_div q hq.out hqdvd
    have hq_n2 : q ∣ n ^ 2 := dvd_pow hqn (by norm_num : 2 ≠ 0)
    exact hq.out.not_dvd_one ((Nat.dvd_add_iff_right hq_n2).mpr ⟨2, by linarith⟩)
  rw [← legendreSym.eq_one_iff q hb₁q0, hleg]
  rcases Nat.even_or_odd (intPrimeModEightCount 5 b₁) with he | ho
  · simp [he, Even.neg_one_pow he]
  · simp [Nat.not_even_iff_odd.mpr ho, Odd.neg_one_pow ho]

end Papers.arxiv_2301_08099
