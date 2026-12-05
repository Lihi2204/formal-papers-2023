module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_04229.GeneralAnsatz
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.Algebra.Polynomial.QuarticResolvent
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# de Sitter Potential: Extrema and Quartic Root Structure

Formalization of the potential analysis, quartic discriminants, Bronshtein–Ferrari extrema
(`r_m`, `r_M`), four-root factorization, and critical double-root factorization in Section 4.4.2
(`Marek_main5.tex` lines 1274–1396, 1507) of Batic, Nowakowski,
and Abdelhaq, *"New vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using
standard Lean axioms.

Source correspondence (`Marek_main5.tex`): `\label{dsV}`,
`\label{aid}`.

Source discrepancies formalized and repaired in this module:
- Lines 1320–1322: reduced cubic discriminant `D = q² + p³` has denominator `110592 λ⁴` (not
  `11059 λ⁴`) and is strictly positive (not negative) under `0 < λ < 27 k⁴ / (512 ℓ⁶)`.
- Line 1345: quartic discriminant `Δ_±` has `- 32 A_± y₁ (k / λ)^(1/3)` (not `+ 32 ...`).
-/

public section

namespace Papers.arxiv_2305_04229

open Filter Set Topology
open scoped Real Topology
open TauCeti

/-! ### Section 1: Potential, Effective Potential, Derivatives, and Quartic Discriminants -/

/-- de Sitter gravitational potential `V(r) = -k/r - λ r²`. -/
noncomputable def V_ds (k lam r : ℝ) : ℝ := -k / r - lam * r ^ 2
theorem V_ds_def : V_ds = fun k lam r ↦ -k / r - lam * r ^ 2 := by rfl
@[simp, grind =] theorem V_ds_apply (k lam r : ℝ) : V_ds k lam r = -k / r - lam * r ^ 2 := by rfl

/-- de Sitter effective potential `(1277)`: `V_eff(r) = ℓ²/(2 r²) - k/r - λ r²`. -/
noncomputable def V_eff_ds (ℓ k lam r : ℝ) : ℝ := ℓ ^ 2 / (2 * r ^ 2) - k / r - lam * r ^ 2
theorem V_eff_ds_def :
    V_eff_ds = fun ℓ k lam r ↦ ℓ ^ 2 / (2 * r ^ 2) - k / r - lam * r ^ 2 := by rfl
@[simp, grind =] theorem V_eff_ds_apply (ℓ k lam r : ℝ) :
    V_eff_ds ℓ k lam r = ℓ ^ 2 / (2 * r ^ 2) - k / r - lam * r ^ 2 := by rfl

/-- First radial derivative of `V_eff_ds`: `(-2 λ r⁴ + k r - ℓ²) / r³`. -/
noncomputable def V_eff'_ds (ℓ k lam r : ℝ) : ℝ := (-2 * lam * r ^ 4 + k * r - ℓ ^ 2) / r ^ 3
theorem V_eff'_ds_def :
    V_eff'_ds = fun ℓ k lam r ↦ (-2 * lam * r ^ 4 + k * r - ℓ ^ 2) / r ^ 3 := by rfl
@[simp, grind =] theorem V_eff'_ds_apply (ℓ k lam r : ℝ) :
    V_eff'_ds ℓ k lam r = (-2 * lam * r ^ 4 + k * r - ℓ ^ 2) / r ^ 3 := by rfl

/-- Second radial derivative of `V_eff_ds`: `(-2 λ r⁴ - 2 k r + 3 ℓ²) / r⁴`. -/
noncomputable def V_eff''_ds (ℓ k lam r : ℝ) : ℝ :=
  (-2 * lam * r ^ 4 - 2 * k * r + 3 * ℓ ^ 2) / r ^ 4
theorem V_eff''_ds_def :
    V_eff''_ds = fun ℓ k lam r ↦ (-2 * lam * r ^ 4 - 2 * k * r + 3 * ℓ ^ 2) / r ^ 4 := by rfl
@[simp, grind =] theorem V_eff''_ds_apply (ℓ k lam r : ℝ) :
    V_eff''_ds ℓ k lam r = (-2 * lam * r ^ 4 - 2 * k * r + 3 * ℓ ^ 2) / r ^ 4 := by rfl

/-- Energy quartic numerator `(1372)`: `Q_ds(r) = 2 λ r⁴ + 2 ℰ r² + 2 k r - ℓ²`. -/
noncomputable def Q_ds (ℓ k lam ℰ r : ℝ) : ℝ :=
  2 * lam * r ^ 4 + 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2
theorem Q_ds_def :
    Q_ds = fun ℓ k lam ℰ r ↦ 2 * lam * r ^ 4 + 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 := by rfl
@[simp, grind =] theorem Q_ds_apply (ℓ k lam ℰ r : ℝ) :
    Q_ds ℓ k lam ℰ r = 2 * lam * r ^ 4 + 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 := by rfl

theorem V_eff_ds_eq_effectivePotential (ℓ k lam r : ℝ) :
    V_eff_ds ℓ k lam r = effectivePotential 1 ℓ (V_ds k lam) r := by
  rw [V_eff_ds_apply, effectivePotential_apply, V_ds_apply]; ring

theorem V_eff_ds_eq_div (ℓ k lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    V_eff_ds ℓ k lam r = (ℓ ^ 2 - 2 * k * r - 2 * lam * r ^ 4) / (2 * r ^ 2) := by
  rw [V_eff_ds_apply]; field_simp [hr]

theorem sub_V_eff_ds_eq_Q_div (ℓ k lam ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ℰ - V_eff_ds ℓ k lam r = Q_ds ℓ k lam ℰ r / (2 * r ^ 2) := by
  rw [V_eff_ds_apply, Q_ds_apply]; field_simp [hr]; ring

theorem hasDerivAt_V_ds (k lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_ds k lam) (k / r ^ 2 - 2 * lam * r) r := by
  have h1 : HasDerivAt (fun ρ ↦ -k / ρ) (k / r ^ 2) r := by
    refine (((hasDerivAt_id r).inv hr).const_mul (-k)).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
    simp only [id_eq]; field_simp [hr]
  have h2 : HasDerivAt (fun ρ ↦ lam * ρ ^ 2) (2 * lam * r) r :=
    ((hasDerivAt_pow 2 r).const_mul lam).congr_deriv (by ring)
  exact (h1.sub h2).congr_of_eventuallyEq (.of_forall fun ρ ↦ by simp [V_ds_apply])

theorem hasDerivAt_V_eff_ds (ℓ k lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam r) r := by
  have h1 : HasDerivAt (fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2)) (-(ℓ ^ 2) / r ^ 3) r := by
    refine (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul
      (ℓ ^ 2 / 2)).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ by simp only [Pi.inv_apply]; ring) |>.congr_deriv ?_
    field_simp [hr]; ring
  refine ((h1.add (hasDerivAt_V_ds k lam hr)).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_))
    |>.congr_deriv ?_
  · simp only [Pi.add_apply, V_eff_ds_apply, V_ds_apply]; ring
  · rw [V_eff'_ds_apply]; field_simp [hr]; ring

theorem hasDerivAt_V_eff'_ds (ℓ k lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff'_ds ℓ k lam) (V_eff''_ds ℓ k lam r) r := by
  have h1 : HasDerivAt (fun ρ ↦ -2 * lam * ρ) (-2 * lam) r :=
    ((hasDerivAt_id r).const_mul (-2 * lam)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ρ ↦ k / ρ ^ 2) (-2 * k / r ^ 3) r := by
    refine (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul k).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
    field_simp [hr]; ring
  have h3 : HasDerivAt (fun ρ ↦ ℓ ^ 2 / ρ ^ 3) (-3 * ℓ ^ 2 / r ^ 4) r := by
    refine (((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (ℓ ^ 2)).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
    field_simp [hr]; ring
  refine (((h1.add h2).sub h3).congr_of_eventuallyEq
    (Filter.Eventually.mono (eventually_ne_nhds hr) fun ρ hρ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.add_apply, V_eff'_ds_apply]; field_simp [hρ]
  · rw [V_eff''_ds_apply]; field_simp [hr]; ring

/-- Quartic discriminant `(1282)` of `V_eff_ds = 0`. -/
theorem quarticDisc_V_eff_ds (ℓ k : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Polynomial.quarticDisc (1 : ℝ) 0 0 (k / lam) (-(ℓ ^ 2) / (2 * lam)) =
      -(27 * k ^ 4 + 32 * lam * ℓ ^ 6) / lam ^ 4 := by
  rw [Polynomial.quarticDisc_depressed]; field_simp [hlam]; ring

theorem quarticDisc_V_eff_ds_neg (ℓ : ℝ) {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    Polynomial.quarticDisc (1 : ℝ) 0 0 (k / lam) (-(ℓ ^ 2) / (2 * lam)) < 0 := by
  rw [quarticDisc_V_eff_ds ℓ k hlam.ne']
  exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hk 4, pow_nonneg (sq_nonneg ℓ) 3])
    (pow_pos hlam 4)

/-- The quartic numerator `2 λ r⁴ + 2 k r - ℓ²` admits one negative and one positive real root. -/
theorem exists_unique_roots_V_eff_ds {ℓ k lam : ℝ} (hℓ : ℓ ≠ 0) (hk : 0 < k) (hlam : 0 < lam) :
    (∃! r : ℝ, r < 0 ∧ 2 * lam * r ^ 4 + 2 * k * r - ℓ ^ 2 = 0) ∧
    (∃! r : ℝ, 0 < r ∧ 2 * lam * r ^ 4 + 2 * k * r - ℓ ^ 2 = 0) := by
  let f : ℝ → ℝ := fun r ↦ 2 * lam * r ^ 4 + 2 * k * r - ℓ ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hf_deriv : ∀ r, HasDerivAt f (8 * lam * r ^ 3 + 2 * k) r := fun r ↦
    ((((hasDerivAt_pow 4 r).const_mul (2 * lam)).add
      ((hasDerivAt_id r).const_mul (2 * k))).sub_const (ℓ ^ 2)).congr_deriv (by ring)
  have hf0 : f 0 < 0 := by dsimp [f]; nlinarith [sq_pos_of_ne_zero hℓ]
  have hf_mono_pos : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont.continuousOn fun x hx ↦ by
      rw [(hf_deriv x).deriv]; simp only [interior_Ici, mem_Ioi] at hx; positivity
  let rStar := -((k / (4 * lam)) ^ ((1 : ℝ) / 3))
  have hrStar_neg : rStar < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hrStar_cube : 8 * lam * rStar ^ 3 + 2 * k = 0 := by
    have hcub : ((k / (4 * lam)) ^ ((1 : ℝ) / 3)) ^ 3 = k / (4 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    dsimp [rStar]; rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, hcub]
    field_simp [hlam.ne']; ring
  have hf_anti_left : StrictAntiOn f (Iic rStar) :=
    strictAntiOn_of_deriv_neg (convex_Iic rStar) hf_cont.continuousOn fun x hx ↦ by
      rw [(hf_deriv x).deriv]; simp only [interior_Iic, mem_Iio] at hx
      linarith [mul_lt_mul_of_pos_left (Odd.strictMono_pow (by decide : Odd 3) hx)
        (by positivity : 0 < 8 * lam)]
  have hf_mono_mid : StrictMonoOn f (Ici rStar) :=
    strictMonoOn_of_deriv_pos (convex_Ici rStar) hf_cont.continuousOn fun x hx ↦ by
      rw [(hf_deriv x).deriv]; simp only [interior_Ici, mem_Ioi] at hx
      linarith [mul_lt_mul_of_pos_left (Odd.strictMono_pow (by decide : Odd 3) hx)
        (by positivity : 0 < 8 * lam)]
  have hfrStar_neg : f rStar < 0 := lt_trans (hf_mono_mid le_rfl hrStar_neg.le hrStar_neg) hf0
  have hpos_ex : ∃ r > 0, f r = 0 := by
    let R : ℝ := 1 + ℓ ^ 2 / (2 * k)
    have hfR : 0 < f R := by
      dsimp [f, R]
      have : 2 * k * (1 + ℓ ^ 2 / (2 * k)) - ℓ ^ 2 = 2 * k := by field_simp [hk.ne']; ring
      linarith [show 0 < 2 * lam * (1 + ℓ ^ 2 / (2 * k)) ^ 4 by positivity]
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo (by dsimp [R]; positivity) hf_cont.continuousOn
      ⟨hf0, hfR⟩
    exact ⟨r, hr.1, hfr⟩
  have hneg_ex : ∃ r < 0, f r = 0 := by
    let M : ℝ := max (-rStar) (1 + (k + ℓ ^ 2) / lam)
    have hM1 : 1 ≤ M := le_trans (by linarith [div_nonneg (by positivity : 0 ≤ k + ℓ ^ 2) hlam.le])
      (le_max_right _ _)
    have hfM : 0 < f (-M) := by
      have h1 : lam + k + ℓ ^ 2 ≤ lam * M := by
        have := (div_le_iff₀ hlam).mp
          (by linarith [le_max_right (-rStar) (1 + (k + ℓ ^ 2) / lam)] :
            (k + ℓ ^ 2) / lam ≤ M - 1)
        linarith
      have hM2 : M ^ 2 ≤ M ^ 4 := by nlinarith [one_le_pow₀ hM1 (n := 2)]
      have hM4 : M ≤ M ^ 4 := by nlinarith [one_le_pow₀ hM1 (n := 3)]
      dsimp [f]; rw [show (-M) ^ 4 = M ^ 4 by ring]
      nlinarith [mul_le_mul_of_nonneg_left hM2 hlam.le, mul_le_mul_of_nonneg_left hM4 hlam.le]
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo' (neg_le.mpr (le_max_left _ _))
      hf_cont.continuousOn ⟨hfrStar_neg, hfM⟩
    exact ⟨r, hr.2.trans hrStar_neg, hfr⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hfr⟩ := hneg_ex
    refine ⟨r, ⟨hr, hfr⟩, fun s ⟨hs, hfs⟩ ↦ ?_⟩
    have h_le : ∀ x < 0, f x = 0 → x ≤ rStar := fun x hx hfx ↦ by
      by_contra hgt; push Not at hgt; linarith [hf_mono_mid hgt.le hrStar_neg.le hx]
    exact hf_anti_left.injOn (h_le s hs hfs) (h_le r hr hfr) (hfs.trans hfr.symm)
  · obtain ⟨r, hr, hfr⟩ := hpos_ex
    exact ⟨r, ⟨hr, hfr⟩, fun s ⟨hs, hfs⟩ ↦ hf_mono_pos.injOn hs.le hr.le (hfs.trans hfr.symm)⟩

/-- Quartic discriminant `(1290)` of `(kva)` and equivalence `(newboundp)` `(1294)`. -/
theorem quarticDisc_crit_ds (ℓ k : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Polynomial.quarticDisc (1 : ℝ) 0 0 (-k / (2 * lam)) (ℓ ^ 2 / (2 * lam)) =
      (512 * lam * ℓ ^ 6 - 27 * k ^ 4) / (16 * lam ^ 4) := by
  rw [Polynomial.quarticDisc_depressed]; field_simp [hlam]; ring

theorem quarticDisc_crit_ds_neg_iff {ℓ k lam : ℝ} (hℓ : ℓ ≠ 0) (hlam : 0 < lam) :
    Polynomial.quarticDisc (1 : ℝ) 0 0 (-k / (2 * lam)) (ℓ ^ 2 / (2 * lam)) < 0 ↔
      lam < 27 * k ^ 4 / (512 * ℓ ^ 6) := by
  rw [quarticDisc_crit_ds ℓ k hlam.ne', div_neg_iff]
  have hden : 0 < 16 * lam ^ 4 := by positivity
  have hℓ6 : 0 < 512 * ℓ ^ 6 := by positivity
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · rw [lt_div_iff₀ hℓ6]; linarith
  · intro hlt; right; exact ⟨by rw [lt_div_iff₀ hℓ6] at hlt; linarith, hden⟩

/-! ### Section 2: Extrema `r_m` and `r_M` via Bronshtein–Ferrari Reduction (`L1298-1370`) -/

/-- Variable shift `(1298)` transforming `(kva)` into `(o)` `(1302)`. -/
theorem crit_ds_shift_eq {ℓ k lam u : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    let c := (k / lam) ^ ((1 : ℝ) / 3)
    (u + c / 2) ^ 4 - (k / (2 * lam)) * (u + c / 2) + ℓ ^ 2 / (2 * lam) =
      u ^ 4 + 2 * c * u ^ 3 + (3 / 2) * c ^ 2 * u ^ 2 + ℓ ^ 2 / (2 * lam) - (3 / 16) * c ^ 4 := by
  intro c
  have hc3 : c ^ 3 = k / lam := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [show k / (2 * lam) = c ^ 3 / 2 by rw [hc3]; ring]; ring

/-- Shift `(1310)` transforming the Bronshtein cubic `(1)` `(1306)` into `(1314)–(1316)`. -/
theorem crit_ds_cubic_shift_eq {ℓ k lam v : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    let c := (k / lam) ^ ((1 : ℝ) / 3)
    let y := v + (1 / 4) * c ^ 2
    let p := -(ℓ ^ 2) / (6 * lam)
    let q := -(k ^ 2) / (64 * lam ^ 2)
    8 * y ^ 3 - 6 * c ^ 2 * y ^ 2 - (4 * ℓ ^ 2 / lam - (3 / 2) * c ^ 4) * y +
        (1 / 8) * c ^ 2 * (8 * ℓ ^ 2 / lam - 3 * c ^ 4) =
      8 * (v ^ 3 + 3 * p * v + 2 * q) := by
  intro c y p q
  have hc3 : c ^ 3 = k / lam := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hc6 : c ^ 6 = k ^ 2 / lam ^ 2 := by rw [show c ^ 6 = (c ^ 3) ^ 2 by ring, hc3]; ring
  dsimp only [y, p, q]
  rw [show 8 * (v + 1 / 4 * c ^ 2) ^ 3 - 6 * c ^ 2 * (v + 1 / 4 * c ^ 2) ^ 2 -
      (4 * ℓ ^ 2 / lam - 3 / 2 * c ^ 4) * (v + 1 / 4 * c ^ 2) +
      1 / 8 * c ^ 2 * (8 * ℓ ^ 2 / lam - 3 * c ^ 4) =
      8 * v ^ 3 - 4 * ℓ ^ 2 / lam * v - (1 / 4) * c ^ 6 by ring, hc6]
  field_simp [hlam.ne']; ring

/-- Repaired discriminant `(1320)`: `D = (27 k⁴ - 512 λ ℓ⁶) / (110592 λ⁴) > 0`. -/
theorem crit_ds_cubic_disc {ℓ k lam : ℝ} (hlam : lam ≠ 0) :
    (-(k ^ 2) / (64 * lam ^ 2)) ^ 2 + (-(ℓ ^ 2) / (6 * lam)) ^ 3 =
      (27 * k ^ 4 - 512 * lam * ℓ ^ 6) / (110592 * lam ^ 4) := by
  field_simp [hlam]; ring

theorem crit_ds_cubic_disc_pos {ℓ k lam : ℝ} (hℓ : ℓ ≠ 0) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    0 < (-(k ^ 2) / (64 * lam ^ 2)) ^ 2 + (-(ℓ ^ 2) / (6 * lam)) ^ 3 := by
  rw [crit_ds_cubic_disc hlam.ne']
  rw [lt_div_iff₀ (by positivity : 0 < 512 * ℓ ^ 6)] at hbound
  exact div_pos (by linarith) (by positivity)

/-- Refutation of errata `(1320)` (`11059 λ⁴`) and `L1322` (`D < 0`). -/
theorem erratum_crit_ds_cubic_disc_denom_and_sign {ℓ k lam : ℝ} (hℓ : ℓ ≠ 0) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    let D := (-(k ^ 2) / (64 * lam ^ 2)) ^ 2 + (-(ℓ ^ 2) / (6 * lam)) ^ 3
    D ≠ (27 * k ^ 4 - 512 * lam * ℓ ^ 6) / (11059 * lam ^ 4) ∧ ¬ (D < 0) := by
  intro D
  have hpos : 0 < D := crit_ds_cubic_disc_pos hℓ hlam hbound
  refine ⟨?_, not_lt.mpr hpos.le⟩
  rw [show D = (27 * k ^ 4 - 512 * lam * ℓ ^ 6) / (110592 * lam ^ 4) from
    crit_ds_cubic_disc hlam.ne']
  have hnum : 0 < 27 * k ^ 4 - 512 * lam * ℓ ^ 6 := by
    rw [lt_div_iff₀ (by positivity : 0 < 512 * ℓ ^ 6)] at hbound; linarith
  intro heq
  field_simp [hlam.ne'] at heq
  nlinarith [pow_pos hlam 4]

/-- Hyperbolic angle `α` `(1325)`: `cosh α = 3 √6 k² / (32 ℓ³ √λ)`. -/
noncomputable def alpha_ds (ℓ k lam : ℝ) : ℝ :=
  Real.arcosh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam))
theorem alpha_ds_def :
    alpha_ds = fun ℓ k lam ↦ Real.arcosh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam)) := by rfl
@[simp, grind =] theorem alpha_ds_apply (ℓ k lam : ℝ) :
    alpha_ds ℓ k lam = Real.arcosh (3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam)) := by rfl

/-- Unique real root `v₁` `(1324)` of the reduced cubic. -/
noncomputable def v1_ds (ℓ k lam : ℝ) : ℝ :=
  2 * ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3)
theorem v1_ds_def :
    v1_ds = fun ℓ k lam ↦ 2 * ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3) := by rfl
@[simp, grind =] theorem v1_ds_apply (ℓ k lam : ℝ) :
    v1_ds ℓ k lam = 2 * ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3) := by rfl

/-- Unique real root `y₁` `(1329)` of the Bronshtein cubic `(1)`. -/
noncomputable def y1_ds (ℓ k lam : ℝ) : ℝ :=
  (1 / 4) * (k / lam) ^ ((2 : ℝ) / 3) + v1_ds ℓ k lam
theorem y1_ds_def :
    y1_ds = fun ℓ k lam ↦ (1 / 4) * (k / lam) ^ ((2 : ℝ) / 3) + v1_ds ℓ k lam := by rfl
@[simp, grind =] theorem y1_ds_apply (ℓ k lam : ℝ) :
    y1_ds ℓ k lam = (1 / 4) * (k / lam) ^ ((2 : ℝ) / 3) + v1_ds ℓ k lam := by rfl

/-- Auxiliary quantity `A` `(1361)`. -/
noncomputable def A_ds (ℓ k lam : ℝ) : ℝ :=
  4 * √(ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3))
theorem A_ds_def :
    A_ds = fun ℓ k lam ↦ 4 * √(ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3)) := by rfl
@[simp, grind =] theorem A_ds_apply (ℓ k lam : ℝ) :
    A_ds ℓ k lam = 4 * √(ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3)) := by rfl

/-- Local minimum `r_m = r_{-,1}` `(1367)` of `V_eff_ds`. -/
noncomputable def rMin_ds (ℓ k lam : ℝ) : ℝ :=
  A_ds ℓ k lam / 4 -
    (1 / (4 * A_ds ℓ k lam)) * √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4)
theorem rMin_ds_def : rMin_ds = fun ℓ k lam ↦ A_ds ℓ k lam / 4 -
    (1 / (4 * A_ds ℓ k lam)) * √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4) := by rfl
@[simp, grind =] theorem rMin_ds_apply (ℓ k lam : ℝ) : rMin_ds ℓ k lam = A_ds ℓ k lam / 4 -
    (1 / (4 * A_ds ℓ k lam)) * √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4) := by rfl

/-- Local maximum `r_M = r_{-,2}` `(1368)` of `V_eff_ds`. -/
noncomputable def rMax_ds (ℓ k lam : ℝ) : ℝ :=
  A_ds ℓ k lam / 4 +
    (1 / (4 * A_ds ℓ k lam)) * √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4)
theorem rMax_ds_def : rMax_ds = fun ℓ k lam ↦ A_ds ℓ k lam / 4 +
    (1 / (4 * A_ds ℓ k lam)) * √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4) := by rfl
@[simp, grind =] theorem rMax_ds_apply (ℓ k lam : ℝ) : rMax_ds ℓ k lam = A_ds ℓ k lam / 4 +
    (1 / (4 * A_ds ℓ k lam)) * √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4) := by rfl

private theorem cosh_arg_gt_one {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    1 < 3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam) := by
  rw [one_lt_div (by positivity)]
  have hsq : (32 * ℓ ^ 3 * √lam) ^ 2 < (3 * √6 * k ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt (by norm_num)]
    rw [lt_div_iff₀ (by positivity : 0 < 512 * ℓ ^ 6)] at hbound; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private theorem one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hp : 0 < Real.exp x := Real.exp_pos x
  have h1 : 0 < (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by positivity
  have h2 : (Real.exp x + (Real.exp x)⁻¹) / 2 - 1 = (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
    field_simp [hp.ne']; ring
  linarith

theorem cosh_alpha_ds {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    Real.cosh (alpha_ds ℓ k lam) = 3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam) :=
  Real.cosh_arcosh (cosh_arg_gt_one hℓ hlam hbound).le

theorem alpha_ds_pos {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) : 0 < alpha_ds ℓ k lam := by
  have hnn : 0 ≤ alpha_ds ℓ k lam := by
    rw [alpha_ds_apply]; exact Real.arcosh_nonneg (cosh_arg_gt_one hℓ hlam hbound).le
  have hne : alpha_ds ℓ k lam ≠ 0 := fun h0 ↦ by
    have hc := cosh_alpha_ds hℓ hlam hbound
    rw [h0, Real.cosh_zero] at hc; linarith [cosh_arg_gt_one hℓ hlam hbound]
  exact lt_of_le_of_ne hnn hne.symm

private theorem cosh_three_mul (x : ℝ) :
    Real.cosh (3 * x) = 4 * Real.cosh x ^ 3 - 3 * Real.cosh x := by
  rw [show 3 * x = 2 * x + x by ring, Real.cosh_add, Real.cosh_two_mul, Real.sinh_two_mul]
  linear_combination -3 * Real.cosh x * Real.cosh_sq_sub_sinh_sq x

/-- `v₁` is the unique real root of the reduced cubic `v³ + 3 p v + 2 q = 0`. -/
theorem v1_ds_is_unique_root {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    let p := -(ℓ ^ 2) / (6 * lam)
    let q := -(k ^ 2) / (64 * lam ^ 2)
    (v1_ds ℓ k lam ^ 3 + 3 * p * v1_ds ℓ k lam + 2 * q = 0) ∧
    (∀ v : ℝ, v ^ 3 + 3 * p * v + 2 * q = 0 → v = v1_ds ℓ k lam) := by
  intro p q
  have hsq6 : √(6 * lam) ^ 2 = 6 * lam := Real.sq_sqrt (by positivity)
  have hsq6m : √(6 * lam) = √6 * √lam := Real.sqrt_mul (by norm_num) lam
  have hc3 : 4 * Real.cosh (alpha_ds ℓ k lam / 3) ^ 3 - 3 * Real.cosh (alpha_ds ℓ k lam / 3) =
      3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam) := by
    rw [← cosh_three_mul, show 3 * (alpha_ds ℓ k lam / 3) = alpha_ds ℓ k lam by ring]
    exact cosh_alpha_ds hℓ hlam hbound
  have hroot : v1_ds ℓ k lam ^ 3 + 3 * p * v1_ds ℓ k lam + 2 * q = 0 := by
    rw [v1_ds_apply]; dsimp only [p, q]
    have hne : √(6 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcalc : (2 * ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3)) ^ 3 +
        3 * (-(ℓ ^ 2) / (6 * lam)) * (2 * ℓ / √(6 * lam) * Real.cosh (alpha_ds ℓ k lam / 3)) =
        (ℓ ^ 3 / (3 * lam * √(6 * lam))) *
          (4 * Real.cosh (alpha_ds ℓ k lam / 3) ^ 3 - 3 * Real.cosh (alpha_ds ℓ k lam / 3)) := by
      field_simp [hne, hlam.ne']; rw [hsq6]; ring
    rw [hcalc, hc3, hsq6m]
    have h6 : √(6 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hl : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [h6, hl, hℓ.ne', hlam.ne']; rw [Real.sq_sqrt hlam.le]; ring
  refine ⟨hroot, fun v hv ↦ ?_⟩
  have hfact : (v - v1_ds ℓ k lam) * (v ^ 2 + v * v1_ds ℓ k lam + v1_ds ℓ k lam ^ 2 + 3 * p) = 0 :=
    by linear_combination hv - hroot
  rcases mul_eq_zero.mp hfact with h1 | h2
  · linarith
  · exfalso
    have hcgt : 1 < Real.cosh (alpha_ds ℓ k lam / 3) :=
      one_lt_cosh_of_pos (by linarith [alpha_ds_pos hℓ hlam hbound])
    have hv1sq : -4 * p < v1_ds ℓ k lam ^ 2 := by
      rw [v1_ds_apply]; dsimp only [p]; rw [mul_pow, div_pow, hsq6]
      have := mul_lt_mul_of_pos_left (show 1 < Real.cosh (alpha_ds ℓ k lam / 3) ^ 2 by nlinarith)
        (by positivity : 0 < (2 * ℓ) ^ 2 / (6 * lam))
      linarith [show -(4 * (-(ℓ ^ 2) / (6 * lam))) = (2 * ℓ) ^ 2 / (6 * lam) by ring]
    have : v ^ 2 + v * v1_ds ℓ k lam + v1_ds ℓ k lam ^ 2 + 3 * p =
        (v + v1_ds ℓ k lam / 2) ^ 2 + (3 / 4) * (v1_ds ℓ k lam ^ 2 + 4 * p) := by ring
    nlinarith [sq_nonneg (v + v1_ds ℓ k lam / 2)]

theorem A_ds_pos {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam) : 0 < A_ds ℓ k lam := by
  rw [A_ds_apply]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.cosh_pos _)))

theorem A_ds_sq_eq {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam) :
    A_ds ℓ k lam ^ 2 = 8 * v1_ds ℓ k lam ∧
    A_ds ℓ k lam ^ 2 = 8 * y1_ds ℓ k lam - 2 * (k / lam) ^ ((2 : ℝ) / 3) := by
  have hc : 0 ≤ Real.cosh (alpha_ds ℓ k lam / 3) := (Real.cosh_pos _).le
  have h1 : A_ds ℓ k lam ^ 2 = 8 * v1_ds ℓ k lam := by
    rw [A_ds_apply, v1_ds_apply, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact ⟨h1, by rw [h1, y1_ds_apply]; ring⟩

theorem A_ds_poly_eq {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    A_ds ℓ k lam ^ 6 - 32 * (ℓ ^ 2 / lam) * A_ds ℓ k lam ^ 2 - 16 * k ^ 2 / lam ^ 2 = 0 := by
  have hv := (v1_ds_is_unique_root hℓ hlam hbound).1
  have hA := (A_ds_sq_eq (k := k) hℓ hlam).1
  have hA6 : A_ds ℓ k lam ^ 6 = 512 * v1_ds ℓ k lam ^ 3 := by
    rw [show A_ds ℓ k lam ^ 6 = (A_ds ℓ k lam ^ 2) ^ 3 by ring, hA]; ring
  rw [hA6, hA]; linear_combination 512 * hv

/-- Identities `(1356)` and `(1357)` for `A_± = ±A_ds`. -/
theorem A_ds_identities {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let A := A_ds ℓ k lam
    let As := s * A
    let c := (k / lam) ^ ((1 : ℝ) / 3)
    As ^ 4 + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y1_ds ℓ k lam = -As ^ 4 ∧
    4 * As ^ 3 * c - 32 * As * y1_ds ℓ k lam * c = -(s * (8 * k / lam * A)) := by
  intro A As c
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc2 : c ^ 2 = (k / lam) ^ ((2 : ℝ) / 3) := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hc3 : c ^ 3 = k / lam := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hA2 : A ^ 2 = 8 * y1_ds ℓ k lam - 2 * c ^ 2 := by rw [hc2]; exact (A_ds_sq_eq hℓ hlam).2
  have hAs2 : As ^ 2 = A ^ 2 := by dsimp [As]; rw [mul_pow, hs2, one_mul]
  refine ⟨by linear_combination (2 * As ^ 2) * (hAs2.trans hA2), ?_⟩
  calc 4 * As ^ 3 * c - 32 * As * y1_ds ℓ k lam * c
      = 4 * As * c * (As ^ 2 - 8 * y1_ds ℓ k lam) := by ring
    _ = 4 * As * c * (-2 * c ^ 2) := by rw [hAs2, hA2]; ring
    _ = -8 * c ^ 3 * (s * A) := by dsimp [As]; ring
    _ = -(s * (8 * k / lam * A)) := by rw [hc3]; ring

/-- Refutation of erratum `(1345)`: `+ 32 A_± y₁ (k/λ)^(1/3)` vs true `- 32 A_± y₁ (k/λ)^(1/3)`. -/
theorem erratum_ds_delta_sign {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let A := A_ds ℓ k lam
    let As := s * A
    let c := (k / lam) ^ ((1 : ℝ) / 3)
    let y₁ := y1_ds ℓ k lam
    let trueDelta := 4 * As ^ 2 * (((As + 2 * c) / 2) ^ 2 - 4 * y₁ * (1 + 2 * c / As))
    trueDelta = As ^ 4 + 4 * As ^ 3 * c + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y₁ -
        32 * As * y₁ * c ∧
      trueDelta ≠ As ^ 4 + 4 * As ^ 3 * c + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y₁ +
        32 * As * y₁ * c := by
  intro A As c y₁ trueDelta
  have hApos : 0 < A := A_ds_pos hℓ hlam
  have hAs_ne : As ≠ 0 := by
    dsimp [As]; rcases hs with rfl | rfl <;>
      [exact mul_ne_zero one_ne_zero hApos.ne'; exact mul_ne_zero (by norm_num) hApos.ne']
  have htrue : trueDelta = As ^ 4 + 4 * As ^ 3 * c + 4 * As ^ 2 * c ^ 2 - 16 * As ^ 2 * y₁ -
      32 * As * y₁ * c := by dsimp only [trueDelta]; field_simp [hAs_ne]; ring
  refine ⟨htrue, ?_⟩
  rw [htrue]; intro heq
  have hy1 : 0 < y₁ := by
    dsimp [y₁]; rw [y1_ds_apply, v1_ds_apply]
    have := Real.cosh_pos (alpha_ds ℓ k lam / 3)
    have := Real.rpow_pos_of_pos (div_pos hk hlam) ((2 : ℝ) / 3)
    positivity
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hAs_ne) hy1.ne') hcpos.ne'
    (by linarith : 64 * As * y₁ * c = 0)

/-- Positivity `0 < 8 k A / λ - A⁴ < A⁴`. -/
theorem radicand_ds_pos {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    0 < 8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4 ∧
    8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4 < A_ds ℓ k lam ^ 4 := by
  have hApos : 0 < A_ds ℓ k lam := A_ds_pos hℓ hlam
  have hpoly := A_ds_poly_eq hℓ hlam hbound
  have hA3_gt : 4 * k / lam < A_ds ℓ k lam ^ 3 :=
    lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hApos.le 3) (by
      have hpos : 0 < 32 * (ℓ ^ 2 / lam) * A_ds ℓ k lam ^ 2 := by positivity
      linarith [show (A_ds ℓ k lam ^ 3) ^ 2 - (4 * k / lam) ^ 2 =
        32 * (ℓ ^ 2 / lam) * A_ds ℓ k lam ^ 2 by linear_combination hpoly])
  have hcgt : 1 < Real.cosh (alpha_ds ℓ k lam / 3) :=
    one_lt_cosh_of_pos (by linarith [alpha_ds_pos hℓ hlam hbound])
  have hA6_lt : (A_ds ℓ k lam ^ 3) ^ 2 < (8 * k / lam) ^ 2 := by
    have hsq6 : √(6 * lam) ^ 2 = 6 * lam := Real.sq_sqrt (by positivity)
    have hA6 : A_ds ℓ k lam ^ 6 =
        (4096 * ℓ ^ 3 / (6 * lam * √(6 * lam))) * Real.cosh (alpha_ds ℓ k lam / 3) ^ 3 := by
      rw [show A_ds ℓ k lam ^ 6 = (A_ds ℓ k lam ^ 2) ^ 3 by ring, (A_ds_sq_eq hℓ hlam).1,
        v1_ds_apply]
      have hne : √(6 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne, hlam.ne']; rw [hsq6]; ring
    have hc3 : 4 * Real.cosh (alpha_ds ℓ k lam / 3) ^ 3 - 3 * Real.cosh (alpha_ds ℓ k lam / 3) =
        3 * √6 * k ^ 2 / (32 * ℓ ^ 3 * √lam) := by
      rw [← cosh_three_mul, show 3 * (alpha_ds ℓ k lam / 3) = alpha_ds ℓ k lam by ring]
      exact cosh_alpha_ds hℓ hlam hbound
    have h64k : (8 * k / lam) ^ 2 =
        (4096 * ℓ ^ 3 / (6 * lam * √(6 * lam))) *
          (4 * Real.cosh (alpha_ds ℓ k lam / 3) ^ 3 - 3 * Real.cosh (alpha_ds ℓ k lam / 3)) := by
      rw [hc3, Real.sqrt_mul (by norm_num) lam]
      have h6 : √(6 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hl : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      field_simp [h6, hl, hℓ.ne', hlam.ne']; rw [Real.sq_sqrt hlam.le]; ring
    have h1 : 0 < Real.cosh (alpha_ds ℓ k lam / 3) ^ 2 - 1 := by nlinarith
    have h2 : 0 < Real.cosh (alpha_ds ℓ k lam / 3) := Real.cosh_pos _
    have hpos : 0 < (4096 * ℓ ^ 3 / (6 * lam * √(6 * lam))) *
        (3 * Real.cosh (alpha_ds ℓ k lam / 3) * (Real.cosh (alpha_ds ℓ k lam / 3) ^ 2 - 1)) := by
      positivity
    linarith [show (8 * k / lam) ^ 2 - (A_ds ℓ k lam ^ 3) ^ 2 =
      (4096 * ℓ ^ 3 / (6 * lam * √(6 * lam))) *
        (3 * Real.cosh (alpha_ds ℓ k lam / 3) * (Real.cosh (alpha_ds ℓ k lam / 3) ^ 2 - 1)) by
      rw [h64k, show (A_ds ℓ k lam ^ 3) ^ 2 = A_ds ℓ k lam ^ 6 by ring, hA6]; ring]
  have hA3_lt : A_ds ℓ k lam ^ 3 < 8 * k / lam := lt_of_pow_lt_pow_left₀ 2 (by positivity) hA6_lt
  have hA4 : A_ds ℓ k lam ^ 3 * A_ds ℓ k lam = A_ds ℓ k lam ^ 4 := by ring
  exact ⟨by linarith [mul_lt_mul_of_pos_right hA3_lt hApos, hA4,
      show 8 * k / lam * A_ds ℓ k lam = 8 * k * A_ds ℓ k lam / lam by ring],
    by linarith [mul_lt_mul_of_pos_right hA3_gt hApos, hA4,
      show 4 * k / lam * A_ds ℓ k lam = 4 * k * A_ds ℓ k lam / lam by ring,
      show 2 * (4 * k * A_ds ℓ k lam / lam) = 8 * k * A_ds ℓ k lam / lam by ring]⟩

/-- Real factorization of `2 λ r⁴ - k r + ℓ²` into `(r - r_m)(r - r_M)` times the positive
quadratic corresponding to the complex conjugate pair `(1365)–(1366)`. -/
theorem crit_ds_factorization {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) (r : ℝ) :
    let A := A_ds ℓ k lam
    2 * lam * r ^ 4 - k * r + ℓ ^ 2 =
      2 * lam * (r - rMin_ds ℓ k lam) * (r - rMax_ds ℓ k lam) *
        ((r + A / 4) ^ 2 + (A ^ 4 + 8 * k * A / lam) / (16 * A ^ 2)) := by
  intro A
  have hApos : 0 < A := A_ds_pos hℓ hlam
  have hrad := (radicand_ds_pos hℓ hk hlam hbound).1
  have hpoly := A_ds_poly_eq hℓ hlam hbound
  have hquad1 : (r - rMin_ds ℓ k lam) * (r - rMax_ds ℓ k lam) =
      r ^ 2 - (A / 2) * r + (A ^ 3 - 4 * k / lam) / (8 * A) := by
    rw [rMin_ds_apply, rMax_ds_apply,
      show (r - (A / 4 - 1 / (4 * A) * √(8 * k * A / lam - A ^ 4))) *
        (r - (A / 4 + 1 / (4 * A) * √(8 * k * A / lam - A ^ 4))) =
        (r - A / 4) ^ 2 - (1 / (4 * A)) ^ 2 * √(8 * k * A / lam - A ^ 4) ^ 2 by ring,
      Real.sq_sqrt hrad.le]; field_simp [hApos.ne', hlam.ne']; ring
  have hquad2 : (r + A / 4) ^ 2 + (A ^ 4 + 8 * k * A / lam) / (16 * A ^ 2) =
      r ^ 2 + (A / 2) * r + (A ^ 3 + 4 * k / lam) / (8 * A) := by
    field_simp [hApos.ne', hlam.ne']; ring
  rw [mul_assoc (2 * lam) (r - rMin_ds ℓ k lam), hquad1, hquad2,
    show 2 * lam * (r ^ 2 - A / 2 * r + (A ^ 3 - 4 * k / lam) / (8 * A)) *
      (r ^ 2 + A / 2 * r + (A ^ 3 + 4 * k / lam) / (8 * A)) =
      2 * lam * r ^ 4 - k * r + lam * (A ^ 6 - 16 * k ^ 2 / lam ^ 2) / (32 * A ^ 2) by
        field_simp [hApos.ne', hlam.ne']; ring,
    show A ^ 6 - 16 * k ^ 2 / lam ^ 2 = 32 * (ℓ ^ 2 / lam) * A ^ 2 by linarith]
  field_simp [hApos.ne', hlam.ne']

theorem rMin_ds_pos_and_lt_rMax {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    0 < rMin_ds ℓ k lam ∧ rMin_ds ℓ k lam < rMax_ds ℓ k lam := by
  have hApos : 0 < A_ds ℓ k lam := A_ds_pos hℓ hlam
  obtain ⟨hrad_pos, hrad_lt⟩ := radicand_ds_pos hℓ hk hlam hbound
  have hsq_lt : √(8 * k * A_ds ℓ k lam / lam - A_ds ℓ k lam ^ 4) < A_ds ℓ k lam ^ 2 := by
    rw [Real.sqrt_lt' (pow_pos hApos 2)]
    linarith [show (A_ds ℓ k lam ^ 2) ^ 2 = A_ds ℓ k lam ^ 4 by ring]
  exact ⟨by rw [rMin_ds_apply, sub_pos]
            exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hsq_lt (by positivity))
              (by field_simp [hApos.ne']),
    by rw [rMin_ds_apply, rMax_ds_apply]
       linarith [mul_pos (by positivity : 0 < 1 / (4 * A_ds ℓ k lam)) (Real.sqrt_pos.mpr hrad_pos)]⟩

theorem crit_ds_eq_zero_rMin_rMax {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    -2 * lam * rMin_ds ℓ k lam ^ 4 + k * rMin_ds ℓ k lam - ℓ ^ 2 = 0 ∧
    -2 * lam * rMax_ds ℓ k lam ^ 4 + k * rMax_ds ℓ k lam - ℓ ^ 2 = 0 ∧
    V_eff'_ds ℓ k lam (rMin_ds ℓ k lam) = 0 ∧
    V_eff'_ds ℓ k lam (rMax_ds ℓ k lam) = 0 := by
  have h1 := crit_ds_factorization hℓ hk hlam hbound (rMin_ds ℓ k lam)
  have h2 := crit_ds_factorization hℓ hk hlam hbound (rMax_ds ℓ k lam)
  simp only [sub_self, mul_zero, zero_mul] at h1 h2
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [V_eff'_ds_apply, show -2 * lam * rMin_ds ℓ k lam ^ 4 + k * rMin_ds ℓ k lam - ℓ ^ 2 = 0 by
      linarith, zero_div]
  · rw [V_eff'_ds_apply, show -2 * lam * rMax_ds ℓ k lam ^ 4 + k * rMax_ds ℓ k lam - ℓ ^ 2 = 0 by
      linarith, zero_div]

theorem V_eff_ds_monotonicity {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    StrictAntiOn (V_eff_ds ℓ k lam) (Ioc 0 (rMin_ds ℓ k lam)) ∧
    StrictMonoOn (V_eff_ds ℓ k lam) (Icc (rMin_ds ℓ k lam) (rMax_ds ℓ k lam)) ∧
    StrictAntiOn (V_eff_ds ℓ k lam) (Ici (rMax_ds ℓ k lam)) := by
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound
  have hApos : 0 < A_ds ℓ k lam := A_ds_pos hℓ hlam
  have hqpos : ∀ r : ℝ, 0 < (r + A_ds ℓ k lam / 4) ^ 2 +
      (A_ds ℓ k lam ^ 4 + 8 * k * A_ds ℓ k lam / lam) / (16 * A_ds ℓ k lam ^ 2) := fun _ ↦ by
    positivity
  have hcont : ∀ s ⊆ Ioi (0 : ℝ), ContinuousOn (V_eff_ds ℓ k lam) s := fun s hs x hx ↦
    (hasDerivAt_V_eff_ds ℓ k lam (hs hx).ne').continuousAt.continuousWithinAt
  have hder : ∀ x > 0, deriv (V_eff_ds ℓ k lam) x =
      -(2 * lam * (x - rMin_ds ℓ k lam) * (x - rMax_ds ℓ k lam) *
        ((x + A_ds ℓ k lam / 4) ^ 2 + (A_ds ℓ k lam ^ 4 + 8 * k * A_ds ℓ k lam / lam) /
          (16 * A_ds ℓ k lam ^ 2))) / x ^ 3 := fun x hx ↦ by
    rw [(hasDerivAt_V_eff_ds ℓ k lam hx.ne').deriv, V_eff'_ds_apply,
      ← crit_ds_factorization hℓ hk hlam hbound x]; ring
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ioc 0 _) (hcont _ fun _ hx ↦ hx.1) fun x hx ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont _ fun _ hx ↦ hrm_pos.trans_le hx.1)
      fun x hx ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) (hcont _ fun _ hx ↦ (hrm_pos.trans hrmM).trans_le hx)
      fun x hx ↦ ?_⟩
  · rw [interior_Ioc] at hx; rw [hder x hx.1]
    have hp : 0 < 2 * lam * (x - rMin_ds ℓ k lam) * (x - rMax_ds ℓ k lam) := by
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (hx.2.trans hrmM))]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hp (hqpos x))) (pow_pos hx.1 3)
  · rw [interior_Icc] at hx; have hxpos : 0 < x := hrm_pos.trans hx.1; rw [hder x hxpos]
    have hp : 2 * lam * (x - rMin_ds ℓ k lam) * (x - rMax_ds ℓ k lam) < 0 := by
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)]
    exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos hp (hqpos x))) (pow_pos hxpos 3)
  · simp only [interior_Ici, mem_Ioi] at hx
    have hxpos : 0 < x := (hrm_pos.trans hrmM).trans hx; rw [hder x hxpos]
    have hp : 0 < 2 * lam * (x - rMin_ds ℓ k lam) * (x - rMax_ds ℓ k lam) := by
      nlinarith [mul_pos (sub_pos.mpr (hrmM.trans hx)) (sub_pos.mpr hx)]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hp (hqpos x))) (pow_pos hxpos 3)

theorem V_eff_ds_at_crit_eq {ℓ k lam r : ℝ} (hr : r ≠ 0)
    (hcrit : -2 * lam * r ^ 4 + k * r - ℓ ^ 2 = 0) :
    V_eff_ds ℓ k lam r = -k / (2 * r) - 2 * lam * r ^ 2 := by
  rw [V_eff_ds_eq_div ℓ k lam hr, show ℓ ^ 2 = k * r - 2 * lam * r ^ 4 by linarith]
  field_simp [hr]; ring

theorem V_eff_ds_rMin_lt_rMax_lt_zero {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    V_eff_ds ℓ k lam (rMin_ds ℓ k lam) < V_eff_ds ℓ k lam (rMax_ds ℓ k lam) ∧
    V_eff_ds ℓ k lam (rMax_ds ℓ k lam) < 0 := by
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound
  have hrM_pos : 0 < rMax_ds ℓ k lam := hrm_pos.trans hrmM
  refine ⟨(V_eff_ds_monotonicity hℓ hk hlam hbound).2.1 ⟨le_rfl, hrmM.le⟩ ⟨hrmM.le, le_rfl⟩ hrmM,
    ?_⟩
  rw [V_eff_ds_at_crit_eq hrM_pos.ne' (crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound).2.1]
  have h1 : 0 < k / (2 * rMax_ds ℓ k lam) := by positivity
  have h2 : 0 < 2 * lam * rMax_ds ℓ k lam ^ 2 := by positivity
  linarith [show -k / (2 * rMax_ds ℓ k lam) = -(k / (2 * rMax_ds ℓ k lam)) by ring]

/-! ### Section 3: Four Ordered Real Roots, Ferrari Reduction, and Critical Double Root -/

/-- Four-root factorization `(1372)–(1376)`: for `V_eff_ds(r_m) < ℰ < V_eff_ds(r_M)`, `Q_ds`
admits four unique ordered real roots `r₀ < 0 < r₁ < r_m < r₂ < r_M < r₃`. -/
theorem exists_unique_four_roots_ds {ℓ k lam ℰ : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6))
    (hE_lo : V_eff_ds ℓ k lam (rMin_ds ℓ k lam) < ℰ)
    (hE_hi : ℰ < V_eff_ds ℓ k lam (rMax_ds ℓ k lam)) :
    ∃ r₀ r₁ r₂ r₃ : ℝ,
      r₀ < 0 ∧ 0 < r₁ ∧ r₁ < rMin_ds ℓ k lam ∧ rMin_ds ℓ k lam < r₂ ∧
      r₂ < rMax_ds ℓ k lam ∧ rMax_ds ℓ k lam < r₃ ∧
      (∀ r : ℝ, Q_ds ℓ k lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) ∧
      (∀ r : ℝ, r ≠ 0 →
        ℰ - V_eff_ds ℓ k lam r = lam / r ^ 2 * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) ∧
      (∀ r : ℝ, Q_ds ℓ k lam ℰ r = 0 ↔ r = r₀ ∨ r = r₁ ∨ r = r₂ ∨ r = r₃) := by
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound
  have hrM_pos : 0 < rMax_ds ℓ k lam := hrm_pos.trans hrmM
  have hQ_cont : Continuous (Q_ds ℓ k lam ℰ) := by
    change Continuous (fun r ↦ 2 * lam * r ^ 4 + 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2); fun_prop
  have hQ0 : Q_ds ℓ k lam ℰ 0 < 0 := by rw [Q_ds_apply]; nlinarith [sq_pos_of_ne_zero hℓ.ne']
  have hQrm : 0 < Q_ds ℓ k lam ℰ (rMin_ds ℓ k lam) := by
    have hpos : 0 < ℰ - V_eff_ds ℓ k lam (rMin_ds ℓ k lam) := sub_pos.mpr hE_lo
    rw [sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hrm_pos.ne',
      div_pos_iff_of_pos_right (by positivity)] at hpos
    exact hpos
  have hQrM : Q_ds ℓ k lam ℰ (rMax_ds ℓ k lam) < 0 := by
    have hneg : ℰ - V_eff_ds ℓ k lam (rMax_ds ℓ k lam) < 0 := sub_neg.mpr hE_hi
    rw [sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hrM_pos.ne', div_neg_iff] at hneg
    rcases hneg with ⟨_, h2⟩ | ⟨h1, _⟩
    · exfalso; linarith [show 0 < 2 * rMax_ds ℓ k lam ^ 2 by positivity]
    · exact h1
  let R : ℝ := max (max (rMax_ds ℓ k lam) (1 : ℝ)) ((|2 * ℰ| + 2 * k + ℓ ^ 2 + 1) / (2 * lam)) + 1
  have hRgt : rMax_ds ℓ k lam < R := by
    dsimp [R]
    linarith [le_trans (le_max_left (rMax_ds ℓ k lam) (1 : ℝ))
      (le_max_left _ ((|2 * ℰ| + 2 * k + ℓ ^ 2 + 1) / (2 * lam)))]
  have hR1 : 2 ≤ R := by
    dsimp [R]
    linarith [le_trans (le_max_right (rMax_ds ℓ k lam) (1 : ℝ))
      (le_max_left _ ((|2 * ℰ| + 2 * k + ℓ ^ 2 + 1) / (2 * lam)))]
  have hQ_large : ∀ s : ℝ, s = R ∨ s = -R → 0 < Q_ds ℓ k lam ℰ s := fun s hs ↦ by
    have habs : |s| = R := by
      rcases hs with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [abs_neg, abs_of_pos (by linarith)]
    have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs, habs]
    have hs4 : s ^ 4 = R ^ 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; ring
    have hdom : |2 * ℰ| + 2 * k + ℓ ^ 2 + 1 ≤ 2 * lam * R := by
      have hle : (|2 * ℰ| + 2 * k + ℓ ^ 2 + 1) / (2 * lam) ≤ R := by
        dsimp [R]; linarith [le_max_right (max (rMax_ds ℓ k lam) 1)
          ((|2 * ℰ| + 2 * k + ℓ ^ 2 + 1) / (2 * lam))]
      exact (div_le_iff₀ (by positivity : 0 < 2 * lam)).mp hle |>.trans_eq (by ring)
    have hE_bd : -(|2 * ℰ| * R ^ 2) ≤ 2 * ℰ * s ^ 2 := by
      rw [hs2]; nlinarith [neg_abs_le (2 * ℰ), sq_nonneg R]
    have hk_bd : -(2 * k * R) ≤ 2 * k * s := by nlinarith [habs ▸ neg_abs_le s]
    have hR2 : R ^ 2 ≤ R ^ 3 := by nlinarith
    have hR1 : R ≤ R ^ 3 := by nlinarith
    have hR3 : 1 ≤ R ^ 3 := by nlinarith
    have h4 : (|2 * ℰ| + 2 * k + ℓ ^ 2 + 1) * R ^ 3 ≤ 2 * lam * R ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right hdom (pow_nonneg (by linarith : 0 ≤ R) 3)]
    rw [Q_ds_apply, hs4]; nlinarith [abs_nonneg (2 * ℰ), sq_nonneg ℓ]
  obtain ⟨r₀, hr₀, hQr₀⟩ := intermediate_value_Ioo' (by linarith : -R ≤ 0) hQ_cont.continuousOn
    ⟨hQ0, hQ_large (-R) (Or.inr rfl)⟩
  obtain ⟨r₁, hr₁, hQr₁⟩ := intermediate_value_Ioo hrm_pos.le hQ_cont.continuousOn ⟨hQ0, hQrm⟩
  obtain ⟨r₂, hr₂, hQr₂⟩ := intermediate_value_Ioo' hrmM.le hQ_cont.continuousOn ⟨hQrM, hQrm⟩
  obtain ⟨r₃, hr₃, hQr₃⟩ := intermediate_value_Ioo hRgt.le hQ_cont.continuousOn
    ⟨hQrM, hQ_large R (Or.inl rfl)⟩
  have hpoly : ∀ r : ℝ, Q_ds ℓ k lam ℰ r =
      2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) := by
    let P : Polynomial ℝ := Polynomial.C (2 * lam) * Polynomial.X ^ 4 +
      Polynomial.C (2 * ℰ) * Polynomial.X ^ 2 + Polynomial.C (2 * k) * Polynomial.X -
      Polynomial.C (ℓ ^ 2)
    let F : Polynomial ℝ := Polynomial.C (2 * lam) * (Polynomial.X - Polynomial.C r₀) *
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃)
    let D : Polynomial ℝ := P - F
    have hP_eval : ∀ r, P.eval r = Q_ds ℓ k lam ℰ r := fun r ↦ by simp [P, Q_ds_apply]
    have hF_eval : ∀ r, F.eval r = 2 * lam * (r - r₀) * (r - r₁) * (r - r₂) * (r - r₃) :=
      fun r ↦ by simp [F]
    have hD_deg : D.natDegree ≤ 3 := by
      have hP_eq : P = Polynomial.quarticPoly (2 * lam) 0 (2 * ℰ) (2 * k) (-(ℓ ^ 2)) := by
        rw [Polynomial.quarticPoly_def]; simp [P, sub_eq_add_neg]
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [show D.coeff n = P.coeff n - F.coeff n from Polynomial.coeff_sub P F n, hP_eq]
      dsimp only [F]; rw [Polynomial.C_mul_prod_four_X_sub_C_eq]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
      · simp [Polynomial.coeff_quarticPoly_four]
      · simp [Polynomial.coeff_quarticPoly_of_gt hgt]
    have hD0 : D = 0 := by
      by_contra hne
      have hS : ({r₀, r₁, r₂, r₃} : Finset ℝ).val ≤ D.roots :=
        (Multiset.le_iff_subset (Finset.nodup _)).mpr fun x hx ↦ by
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
            hP_eval, hF_eval]
          simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> [rw [hQr₀]; rw [hQr₁]; rw [hQr₂]; rw [hQr₃]] <;>
            ring
      have hcard : ({r₀, r₁, r₂, r₃} : Finset ℝ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; linarith [hr₂.2, hr₃.1]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by linarith [hr₁.2, hr₂.1], by linarith [hr₁.2, hr₂.2, hr₃.1]⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by linarith [hr₀.2, hr₁.1], by linarith [hr₀.2, hr₁.2, hr₂.1],
            by linarith [hr₀.2, hr₁.2, hr₂.2, hr₃.1]⟩
      have hle : ({r₀, r₁, r₂, r₃} : Finset ℝ).card ≤ D.roots.card := Multiset.card_le_card hS
      have hbd := Polynomial.card_roots' D; omega
    intro r
    have hev := congrArg (Polynomial.eval r) (sub_eq_zero.mp hD0)
    rw [hP_eval, hF_eval] at hev; linarith
  refine ⟨r₀, r₁, r₂, r₃, hr₀.2, hr₁.1, hr₁.2, hr₂.1, hr₂.2, hr₃.1, hpoly,
    fun r hr ↦ by rw [sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hr, hpoly r]; field_simp [hr],
    fun r ↦ ?_⟩
  rw [hpoly r]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> ring⟩
  have h1 : (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) = 0 :=
    (mul_eq_zero.mp (by linarith : 2 * lam * ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) = 0))
      |>.resolve_left (by positivity)
  rcases mul_eq_zero.mp h1 with h2 | h3
  · rcases mul_eq_zero.mp h2 with h4 | h5
    · rcases mul_eq_zero.mp h4 with h6 | h7
      · exact Or.inl (sub_eq_zero.mp h6)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h7))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h5).symm))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h3).symm))

private theorem ferrari_s_cube {lam ℰ : ℝ} (hlam : 0 < lam) (hE : ℰ < 0) :
    8 * (√(|ℰ| / (6 * lam))) ^ 3 = (2 / 9) * √6 * (|ℰ| / lam) ^ ((3 : ℝ) / 2) := by
  have hEp : 0 < |ℰ| := abs_pos.mpr hE.ne
  have hs2 : √(|ℰ| / (6 * lam)) ^ 2 = |ℰ| / (6 * lam) := Real.sq_sqrt (by positivity)
  have hpow : (|ℰ| / lam) ^ ((3 : ℝ) / 2) = (|ℰ| / lam) * √(|ℰ| / lam) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hs_eq : √(|ℰ| / (6 * lam)) = √(|ℰ| / lam) / √6 := by
    rw [show |ℰ| / (6 * lam) = (|ℰ| / lam) / 6 by ring, Real.sqrt_div (by positivity)]
  rw [hpow, pow_succ, hs2, hs_eq]
  have h6 : √(6 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h6, hlam.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring

/-- Ferrari shift `(1380)` reducing `Q_ds / (2 λ)` to `(aid)` `(1384)` when `ℰ < 0`. -/
theorem quartic_ds_ferrari_shift {ℓ k lam ℰ u : ℝ} (hlam : 0 < lam) (hE : ℰ < 0) :
    let s := √(|ℰ| / (6 * lam))
    Q_ds ℓ k lam ℰ (u + s) / (2 * lam) =
      u ^ 4 + 4 * s * u ^ 3 + (k / lam - (2 / 9) * √6 * (|ℰ| / lam) ^ ((3 : ℝ) / 2)) * u +
        (k / lam) * s - ℓ ^ 2 / (2 * lam) - 5 * ℰ ^ 2 / (36 * lam ^ 2) := by
  intro s
  have hEp : 0 < |ℰ| := abs_pos.mpr hE.ne
  have hs2 : s ^ 2 = -ℰ / (6 * lam) := by rw [Real.sq_sqrt (by positivity), abs_of_neg hE]
  have hs3 : (2 / 9) * √6 * (|ℰ| / lam) ^ ((3 : ℝ) / 2) = 8 * s ^ 3 := (ferrari_s_cube hlam hE).symm
  have hs4 : 5 * s ^ 4 = 5 * ℰ ^ 2 / (36 * lam ^ 2) := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; field_simp [hlam.ne']; ring
  rw [Q_ds_apply, hs3, ← hs4, show ℰ = -6 * lam * s ^ 2 by rw [hs2]; field_simp [hlam.ne']]
  field_simp [hlam.ne']; ring

/-- Ferrari quadratic factorization `(1388)–(1395)` of `(aid)` `(1384)` (identifying `y₀ = y₁ = ỹ₁`
and `B_± = B̃_±`). -/
theorem quartic_ds_ferrari_factor {ℓ k lam ℰ y₁ B η : ℝ} (hlam : 0 < lam) (hE : ℰ < 0)
    (hB : B ≠ 0) (hBsq : B ^ 2 = 8 * y₁ + 8 * |ℰ| / (3 * lam))
    (hy : y₁ ^ 3 + 3 * ((6 * lam * ℓ ^ 2 - ℰ ^ 2) / (36 * lam ^ 2)) * y₁ +
        2 * ((36 * |ℰ| * lam * ℓ ^ 2 + 2 * |ℰ| ^ 3 - 27 * lam * k ^ 2) / (432 * lam ^ 3)) = 0) :
    let s := √(|ℰ| / (6 * lam))
    let rlin := 4 * y₁ * s - k / lam + (2 / 9) * √6 * (|ℰ| / lam) ^ ((3 : ℝ) / 2)
    (η ^ 2 + (B + 4 * s) * (η / 2) + y₁ + rlin / B) *
      (η ^ 2 + (-B + 4 * s) * (η / 2) + y₁ + rlin / (-B)) =
      η ^ 4 + 4 * s * η ^ 3 + (k / lam - (2 / 9) * √6 * (|ℰ| / lam) ^ ((3 : ℝ) / 2)) * η +
        (k / lam) * s - ℓ ^ 2 / (2 * lam) - 5 * ℰ ^ 2 / (36 * lam ^ 2) := by
  intro s rlin
  have hEp : 0 < |ℰ| := abs_pos.mpr hE.ne
  have hs2 : s ^ 2 = |ℰ| / (6 * lam) := Real.sq_sqrt (by positivity)
  dsimp only [rlin]; rw [← ferrari_s_cube hlam hE]
  have hB2 : B ^ 2 = 8 * y₁ + 16 * s ^ 2 := by rw [hBsq, hs2]; ring
  have hE2 : ℰ ^ 2 = 36 * lam ^ 2 * s ^ 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, abs_of_neg hE]; field_simp [hlam.ne']; ring
  have hE3 : |ℰ| ^ 3 = 216 * lam ^ 3 * s ^ 6 := by
    rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]; field_simp [hlam.ne']; ring
  have hy_s : 8 * y₁ ^ 3 + (4 * ℓ ^ 2 / lam - 24 * s ^ 4) * y₁ +
      (8 * ℓ ^ 2 / lam * s ^ 2 + 16 * s ^ 6 - k ^ 2 / lam ^ 2) = 0 := by
    rw [hE2, hE3, show |ℰ| = 6 * lam * s ^ 2 by rw [hs2]; field_simp [hlam.ne']] at hy
    field_simp [hlam.ne'] at hy ⊢; linarith
  have hdiff : (η ^ 2 + (B + 4 * s) * (η / 2) + y₁ + (4 * y₁ * s - k / lam + 8 * s ^ 3) / B) *
      (η ^ 2 + (-B + 4 * s) * (η / 2) + y₁ + (4 * y₁ * s - k / lam + 8 * s ^ 3) / (-B)) -
      (η ^ 4 + 4 * s * η ^ 3 + (k / lam - 8 * s ^ 3) * η + (k / lam) * s -
        ℓ ^ 2 / (2 * lam) - 5 * ℰ ^ 2 / (36 * lam ^ 2)) =
      ((8 * y₁ + 16 * s ^ 2 - B ^ 2) / 4) * η ^ 2 +
        (B ^ 2 * (y₁ ^ 2 - (k / lam) * s + ℓ ^ 2 / (2 * lam) + 5 * s ^ 4) -
          (4 * y₁ * s - k / lam + 8 * s ^ 3) ^ 2) / B ^ 2 := by
    rw [hE2]; field_simp [hB, hlam.ne']; ring
  rw [← sub_eq_zero, hdiff, hB2,
    show (8 * y₁ + 16 * s ^ 2) * (y₁ ^ 2 - k / lam * s + ℓ ^ 2 / (2 * lam) + 5 * s ^ 4) -
      (4 * y₁ * s - k / lam + 8 * s ^ 3) ^ 2 = 0 by linear_combination hy_s]
  ring

/-- Exact negative root `r₀` at critical energy `ℰ_M = V_eff_ds(r_M)` (`L1507–1513`). -/
noncomputable def rCrit0_ds (ℓ k lam : ℝ) : ℝ :=
  -√(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam
theorem rCrit0_ds_def :
    rCrit0_ds = fun ℓ k lam ↦ -√(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam := by rfl
@[simp, grind =] theorem rCrit0_ds_apply (ℓ k lam : ℝ) :
    rCrit0_ds ℓ k lam = -√(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam := by rfl

/-- Exact inner turning point `r₁` at critical energy `ℰ_M = V_eff_ds(r_M)` (`L1507–1509`). -/
noncomputable def rCrit1_ds (ℓ k lam : ℝ) : ℝ :=
  √(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam
theorem rCrit1_ds_def :
    rCrit1_ds = fun ℓ k lam ↦ √(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam := by rfl
@[simp, grind =] theorem rCrit1_ds_apply (ℓ k lam : ℝ) :
    rCrit1_ds ℓ k lam = √(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam := by rfl

/-- Critical-energy factorization (`ℰ = V_eff_ds(r_M)`, `r₂ = r₃ = r_M`):
`Q_ds(r) = 2 λ (r - r₀) (r - r₁) (r_M - r)²` with `r₀ < 0 < r₁ < r_M`. -/
theorem Q_ds_critical_factorization {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    rCrit0_ds ℓ k lam < 0 ∧ 0 < rCrit1_ds ℓ k lam ∧ rCrit1_ds ℓ k lam < rMax_ds ℓ k lam ∧
    ∀ r : ℝ, Q_ds ℓ k lam (V_eff_ds ℓ k lam (rMax_ds ℓ k lam)) r =
      2 * lam * (r - rCrit0_ds ℓ k lam) * (r - rCrit1_ds ℓ k lam) * (rMax_ds ℓ k lam - r) ^ 2 := by
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound
  have hrM_pos : 0 < rMax_ds ℓ k lam := hrm_pos.trans hrmM
  have ⟨hcritm, hcritM, _, _⟩ := crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound
  have hrad_pos : 0 < k / (2 * lam * rMax_ds ℓ k lam) := by positivity
  have hr0_neg : rCrit0_ds ℓ k lam < 0 := by
    rw [rCrit0_ds_apply]; linarith [Real.sqrt_pos.mpr hrad_pos]
  have hr1_pos : 0 < rCrit1_ds ℓ k lam := by
    rw [rCrit1_ds_apply, sub_pos, Real.lt_sqrt hrM_pos.le, lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_ne_zero hℓ.ne', sq_nonneg (rMax_ds ℓ k lam)]
  have hr1_lt : rCrit1_ds ℓ k lam < rMax_ds ℓ k lam := by
    rw [rCrit1_ds_apply]
    have hlt : √(k / (2 * lam * rMax_ds ℓ k lam)) < 2 * rMax_ds ℓ k lam := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
      have hsum : 2 * lam * (rMax_ds ℓ k lam ^ 3 + rMax_ds ℓ k lam ^ 2 * rMin_ds ℓ k lam +
          rMax_ds ℓ k lam * rMin_ds ℓ k lam ^ 2 + rMin_ds ℓ k lam ^ 3) = k :=
        mul_right_cancel₀ (sub_ne_zero.mpr hrmM.ne') (by
          linarith [show (rMax_ds ℓ k lam ^ 3 + rMax_ds ℓ k lam ^ 2 * rMin_ds ℓ k lam +
              rMax_ds ℓ k lam * rMin_ds ℓ k lam ^ 2 + rMin_ds ℓ k lam ^ 3) *
              (rMax_ds ℓ k lam - rMin_ds ℓ k lam) =
              rMax_ds ℓ k lam ^ 4 - rMin_ds ℓ k lam ^ 4 by ring])
      have h1 : rMax_ds ℓ k lam ^ 2 * rMin_ds ℓ k lam < rMax_ds ℓ k lam ^ 3 := by
        nlinarith [sq_pos_of_pos hrM_pos]
      have h2 : rMax_ds ℓ k lam * rMin_ds ℓ k lam ^ 2 < rMax_ds ℓ k lam ^ 3 := by
        have := pow_lt_pow_left₀ hrmM hrm_pos.le (by norm_num : 2 ≠ 0); nlinarith
      have h3 : rMin_ds ℓ k lam ^ 3 < rMax_ds ℓ k lam ^ 3 :=
        pow_lt_pow_left₀ hrmM hrm_pos.le (by norm_num)
      nlinarith
    linarith
  refine ⟨hr0_neg, hr1_pos, hr1_lt, fun r ↦ ?_⟩
  rw [Q_ds_apply, rCrit0_ds_apply, rCrit1_ds_apply, V_eff_ds_at_crit_eq hrM_pos.ne' hcritM]
  have hfac : 2 * lam * (r - (-√(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam)) *
      (r - (√(k / (2 * lam * rMax_ds ℓ k lam)) - rMax_ds ℓ k lam)) * (rMax_ds ℓ k lam - r) ^ 2 =
      2 * lam * ((r + rMax_ds ℓ k lam) ^ 2 - √(k / (2 * lam * rMax_ds ℓ k lam)) ^ 2) *
        (rMax_ds ℓ k lam - r) ^ 2 := by ring
  rw [hfac, Real.sq_sqrt hrad_pos.le,
    show ℓ ^ 2 = k * rMax_ds ℓ k lam - 2 * lam * rMax_ds ℓ k lam ^ 4 by linarith]
  field_simp [hlam.ne', hrM_pos.ne']; ring

end Papers.arxiv_2305_04229
