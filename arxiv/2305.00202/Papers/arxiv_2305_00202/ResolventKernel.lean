module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00202.CayleyHeat
public import Papers.arxiv_2305_00202.GeneratingDefs

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Twisted Resolvent Kernel, Chebyshev Rational Formula, and Holomorphy at $s = 0$

Formalizes Sections 3 and 4 (`main.tex`, lines 590–765) of
Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`): the $\chi_\beta$-twisted resolvent kernel
`twistedResolventKernel` as the Laplace transform of `twistedHeatKernel`, its hyperbolic evaluation
`twistedResolventKernel_eq_hyp`, the spectral formula `twistedResolventKernel_eq_spectral`, the
Chebyshev polynomial rational formula `hypResolvent_eq_chebyshev`, the exact denominator pole
characterization `resolventRat_den_eq_zero_iff`, the global rational identity
`resolventRat_eq_spectralSum` (and untwisted `resolventRatUntwisted_eq_spectralSum`), the
$\beta \to 0$ zero-mode subtraction limits `tendsto_resolventRat_sub_zeroMode_zero*`, and
holomorphy and analytic extension at $s = 0$.

## Main declarations

* **Twisted resolvent kernel & hyperbolic formula**: `twistedResolventKernel`,
  `twistedResolventKernel_def`, `integrableOn_cexp_neg_mul_twistedHeatKernel`, `hypResolvent`,
  `hypResolvent_def`, `twistedResolventKernel_eq_hyp`.
* **Spectral resolvent & Chebyshev rational identities**: `spectralResolventSum`,
  `spectralResolventSum_def`, `resolventSpectralUntwisted`, `resolventSpectralUntwisted_def`,
  `spectralResolventSum_zero_sub`, `twistedResolventKernel_eq_spectral`,
  `analyticOnNhd_twistedResolventKernel`, `hypResolvent_eq_chebyshev`,
  `resolventRat_den_eq_zero_iff`, `resolventRat_eq_spectralSum`,
  `resolventRatUntwisted_eq_spectralSum`.
* **Pole subtraction ($\beta \to 0$) and holomorphy at $s = 0$**:
  `tendsto_resolventRat_sub_zeroMode_zero`, `tendsto_resolventRat_sub_zeroMode_zero_at_zero`,
  `tendsto_hypResolvent_zero`, `analyticOnNhd_hypResolvent_rightHalf`,
  `cexp_mul_resolventRat_eq_hypResolvent`, `cexp_mul_resolventRat_zero`,
  `analyticAt_hypResolvent_ext_zero`, `exists_analyticAt_zero_eqOn_hypResolvent`,
  `analyticAt_resolventRat_zero`, `analyticAt_spectralResolventSum_zero`,
  `analyticAt_resolventSpectralUntwisted_zero`, `tendsto_resolventRatUntwisted_zero`,
  `analyticAt_resolventRatUntwisted_ext_zero`.

## Source correspondence

Corresponds to `main.tex` Sections 3 and 4.

## Formalization Notes

None (all results in Sections 3–4 formalized here hold verbatim under the stated hypotheses, using
the repaired upper summation limit `m - 1` from `Papers.arxiv_2305_00202.spectralHeatSum`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter MeasureTheory Set
open scoped Polynomial Topology

/-! ### Private algebraic and analytic helpers -/

private lemma complex_two_mul_cos (z : ℂ) :
    2 * Complex.cos z = Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

private lemma norm_cexp_two_pi_I_mul_real (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_cexp_neg_two_pi_I_mul_int (β : ℝ) (k : ℤ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ))‖ = 1 := by
  simpa [mul_assoc, neg_mul] using norm_cexp_two_pi_I_mul_real (-β * k)

/-! ### Section 3: Twisted Resolvent Kernel & Chebyshev Rational Formula -/

section ResolventKernel

/-- The `χ_β`-twisted resolvent kernel (Green's function) on `X_m`, defined for `0 < s.re` by
`∫ t in Ioi 0, exp (-s t) K_{X_m, χ_β}(x, y; t) dt` (`eq: green's functioin from HK`). -/
def twistedResolventKernel (m : ℕ) (β : ℝ) (x y : ℤ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * twistedHeatKernel m β x y t

/-- Definitional unfolding of `Papers.arxiv_2305_00202.twistedResolventKernel`. -/
theorem twistedResolventKernel_def (m : ℕ) (β : ℝ) (x y : ℤ) (s : ℂ) :
    twistedResolventKernel m β x y s =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * twistedHeatKernel m β x y t := rfl

/-- Integrability on `(0, ∞)` of `t ↦ exp (-s t) * twistedHeatKernel m β x y t` for `1 ≤ m` and
`0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_twistedHeatKernel {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * twistedHeatKernel m β x y t)
      (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * twistedHeatKernel m β x y t :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).mul
      (continuous_twistedHeatKernel hm β x y)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : ‖Complex.exp (-s * (t : ℂ))‖ = Real.exp (-s.re * t) := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, mul_comm s (t : ℂ), Complex.re_ofReal_mul,
      neg_mul, mul_comm t s.re]
  rw [norm_mul, hexp]
  exact (mul_le_mul_of_nonneg_left (norm_twistedHeatKernel_le_one hm β x y ht.le)
    (Real.exp_pos _).le).trans_eq (mul_one _)

/-- Hyperbolic resolvent kernel `g_{m, ℓ}(s, β)` (`eq: Geen final f-la`, `lem: holom at s=0`). -/
def hypResolvent (m ℓ : ℕ) (β : ℝ) (s : ℂ) : ℂ :=
  (1 / Complex.sqrt (s ^ 2 + 2 * s)) *
    ((Complex.sinh (((m : ℂ) - (ℓ : ℂ)) * Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))) +
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          Complex.sinh ((ℓ : ℂ) * Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s)))) /
      (Complex.cosh ((m : ℂ) * Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))) -
        Complex.cos (2 * Real.pi * (β : ℂ))))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.hypResolvent`. -/
theorem hypResolvent_def (m ℓ : ℕ) (β : ℝ) (s : ℂ) :
    hypResolvent m ℓ β s = (1 / Complex.sqrt (s ^ 2 + 2 * s)) *
      ((Complex.sinh (((m : ℂ) - (ℓ : ℂ)) * Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))) +
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
            Complex.sinh ((ℓ : ℂ) * Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s)))) /
        (Complex.cosh ((m : ℂ) * Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))) -
          Complex.cos (2 * Real.pi * (β : ℂ)))) := rfl

private lemma one_sub_exp_mul_pow_ne_zero {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * w ^ m ≠ 0 := by
  intro h0; have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * w ^ m‖ = 1 := by
    rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, norm_cexp_two_pi_I_mul_real, one_mul, norm_pow] at hnorm
  linarith [pow_lt_one₀ (norm_nonneg w) hw (by omega : m ≠ 0)]

private lemma tsum_cexp_mul_pow_add_mul {m a : ℕ} (hm : 1 ≤ m) (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (j : ℂ)) *
        w ^ (a + j * m)) ∧
      ∑' j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (j : ℂ)) * w ^ (a + j * m) =
        w ^ a * (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * w ^ m)⁻¹ := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * w ^ m
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, norm_cexp_two_pi_I_mul_real, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw (by omega)
  have hrew : (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (j : ℂ)) *
        w ^ (a + j * m)) = fun j : ℕ ↦ w ^ a * z ^ j := by
    ext j; have hpow : z ^ j = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (j : ℂ)) *
        w ^ (j * m) := by
      dsimp only [z]; rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm m j]; congr 2; ring
    rw [hpow, pow_add, mul_left_comm]
  exact ⟨hrew ▸ (summable_geometric_of_norm_lt_one hz).mul_left (w ^ a),
    hrew ▸ by rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz]⟩

private lemma int_add_neg_succ_natAbs {m ℓ : ℕ} (hℓ : ℓ ≤ m) (k : ℕ) :
    ((ℓ : ℤ) + (-(k + 1 : ℕ) : ℤ) * m).natAbs = (k + 1) * m - ℓ := by
  have hle : ℓ ≤ (k + 1) * m := hℓ.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos k))
  have heq : (ℓ : ℤ) + (-(k + 1 : ℕ) : ℤ) * m = -(((k + 1) * m - ℓ : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [heq, Int.natAbs_neg, Int.natAbs_natCast]

private lemma sum_twisted_geom_series_alg {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ m) (β : ℝ)
    {u w S₁ S₂ C : ℂ} (hu : u ≠ 0) (hw : ‖w‖ < 1) (huw : u * w = 1)
    (hs1 : 2 * S₁ = u ^ (m - ℓ) - w ^ (m - ℓ)) (hs2 : 2 * S₂ = u ^ ℓ - w ^ ℓ)
    (hc : 2 * C = u ^ m + w ^ m) :
    ∑' j : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) *
        w ^ ((ℓ : ℤ) + j * m).natAbs =
      (S₁ + Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) * S₂) /
        (C - Complex.cos (2 * Real.pi * (β : ℂ))) := by
  have h1 := tsum_cexp_mul_pow_add_mul (a := ℓ) hm (-β) hw
  have h2 := tsum_cexp_mul_pow_add_mul (a := m - ℓ) hm β hw
  have hpos : (fun n : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * ((n : ℤ) : ℂ)) *
        w ^ ((ℓ : ℤ) + (n : ℤ) * m).natAbs) =
      fun n : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * ((-β : ℝ) : ℂ) * (n : ℂ)) *
        w ^ (ℓ + n * m) := by
    ext n; rw [show ((ℓ : ℤ) + (n : ℤ) * m).natAbs = ℓ + n * m by omega]; congr 2; push_cast; ring
  have hneg : (fun n : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (-((n : ℤ) + 1) : ℤ)) *
        w ^ ((ℓ : ℤ) + -((n : ℤ) + 1) * m).natAbs) =
      fun n : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ)) * w ^ (m - ℓ + n * m)) := by
    ext n
    have hnat : ((ℓ : ℤ) + -((n : ℤ) + 1) * m).natAbs = (n + 1) * m - ℓ := by
      simpa [Int.natCast_add, Int.natCast_one] using int_add_neg_succ_natAbs hℓ n
    rw [hnat, Nat.add_mul, one_mul, Nat.add_sub_assoc hℓ, add_comm (n * m) (m - ℓ), ← mul_assoc,
      ← Complex.exp_add]; congr 2; push_cast; ring
  rw [tsum_of_nat_of_neg_add_one (hpos ▸ h1.1) (hneg ▸ h2.1.mul_left _), hpos, h1.2, hneg,
    tsum_mul_left, h2.2]
  set E1 : ℂ := Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))
  set E2 : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ))
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((-β : ℝ) : ℂ)) = E2 by congr 1; push_cast; ring]
  have hz₁_ne : 1 - E2 * w ^ m ≠ 0 := by
    simpa [E2, neg_mul] using one_sub_exp_mul_pow_ne_zero hm (-β) hw
  have hz₂_ne : 1 - E1 * w ^ m ≠ 0 := one_sub_exp_mul_pow_ne_zero hm β hw
  have hcos := complex_two_mul_cos (2 * Real.pi * (β : ℂ))
  rw [show 2 * (Real.pi : ℂ) * (β : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (β : ℂ) by ring,
    show -(2 * (Real.pi : ℂ) * (β : ℂ)) * Complex.I =
      -2 * Real.pi * Complex.I * (β : ℂ) by ring] at hcos
  have hp_m : u ^ m * w ^ m = 1 := by rw [← mul_pow, huw, one_pow]
  have hp_sub : u ^ (m - ℓ) * w ^ (m - ℓ) = 1 := by rw [← mul_pow, huw, one_pow]
  have hp_ℓ : u ^ ℓ * w ^ ℓ = 1 := by rw [← mul_pow, huw, one_pow]
  have hu_split : u ^ m = u ^ (m - ℓ) * u ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hℓ]
  have hE : E1 * E2 = 1 := by
    dsimp only [E1, E2]; rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) +
      -2 * Real.pi * Complex.I * (β : ℂ) = 0 by ring, Complex.exp_zero]
  have hA : u ^ m * (w ^ ℓ * (1 - E1 * w ^ m) + (1 - E2 * w ^ m) * (E1 * w ^ (m - ℓ))) =
      (u ^ (m - ℓ) - w ^ (m - ℓ)) + E1 * (u ^ ℓ - w ^ ℓ) := by
    calc u ^ m * (w ^ ℓ * (1 - E1 * w ^ m) + (1 - E2 * w ^ m) * (E1 * w ^ (m - ℓ)))
        = u ^ (m - ℓ) * (u ^ ℓ * w ^ ℓ) - E1 * (u ^ m * w ^ m) * w ^ ℓ +
            E1 * (u ^ ℓ * (u ^ (m - ℓ) * w ^ (m - ℓ))) -
            (E1 * E2) * (u ^ m * w ^ m) * w ^ (m - ℓ) := by rw [hu_split]; ring
      _ = _ := by rw [hp_m, hp_sub, hp_ℓ, hE]; ring
  have hB : u ^ m * ((1 - E2 * w ^ m) * (1 - E1 * w ^ m)) = u ^ m + w ^ m - (E1 + E2) := by
    calc u ^ m * ((1 - E2 * w ^ m) * (1 - E1 * w ^ m))
        = u ^ m - (E1 + E2) * (u ^ m * w ^ m) + (E1 * E2) * (u ^ m * w ^ m) * w ^ m := by ring
      _ = _ := by rw [hp_m, hE]; ring
  have hden : C - Complex.cos (2 * Real.pi * (β : ℂ)) ≠ 0 := fun h0 ↦
    (mul_ne_zero (pow_ne_zero m hu) (mul_ne_zero hz₁_ne hz₂_ne)) <| by
      rw [hB]; linear_combination 2 * h0 - hc + hcos
  have hS1 : S₁ = (u ^ (m - ℓ) - w ^ (m - ℓ)) / 2 := by linear_combination hs1 / 2
  have hS2 : S₂ = (u ^ ℓ - w ^ ℓ) / 2 := by linear_combination hs2 / 2
  have hC : C = (u ^ m + w ^ m) / 2 := by linear_combination hc / 2
  have hCos : Complex.cos (2 * Real.pi * (β : ℂ)) = (E1 + E2) / 2 := by linear_combination hcos / 2
  rw [← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, div_add_div _ _ hz₁_ne hz₂_ne,
    div_eq_div_iff (mul_ne_zero hz₁_ne hz₂_ne) hden, hS1, hS2, hC, hCos]
  apply mul_left_cancel₀ (pow_ne_zero m hu)
  calc u ^ m * ((w ^ ℓ * (1 - E1 * w ^ m) + (1 - E2 * w ^ m) * (E1 * w ^ (m - ℓ))) *
          ((u ^ m + w ^ m) / 2 - (E1 + E2) / 2))
      = (u ^ m * (w ^ ℓ * (1 - E1 * w ^ m) + (1 - E2 * w ^ m) * (E1 * w ^ (m - ℓ)))) *
          ((u ^ m + w ^ m - (E1 + E2)) / 2) := by ring
    _ = (u ^ m + w ^ m - (E1 + E2)) *
          ((u ^ (m - ℓ) - w ^ (m - ℓ)) / 2 + E1 * ((u ^ ℓ - w ^ ℓ) / 2)) := by rw [hA]; ring
    _ = u ^ m * (((u ^ (m - ℓ) - w ^ (m - ℓ)) / 2 + E1 * ((u ^ ℓ - w ^ ℓ) / 2)) *
          ((1 - E2 * w ^ m) * (1 - E1 * w ^ m))) := by rw [← hB]; ring

/-- **Hyperbolic formula for the twisted resolvent kernel** (`eq: Geen final f-la`):
for `1 ≤ m`, `β : ℝ`, `x, y : ℤ`, and `s : ℂ` with `0 < s.re`, `twistedResolventKernel m β x y s`
equals `exp (-2π i β (remMod m (x - y) - (x - y)) / m) * hypResolvent m (remMod m (x - y)) β s`. -/
theorem twistedResolventKernel_eq_hyp {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) {s : ℂ}
    (hs : 0 < s.re) :
    twistedResolventKernel m β x y s =
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) *
          ((remMod m (x - y) : ℂ) - ((x - y : ℤ) : ℂ)) / (m : ℂ)) *
        hypResolvent m (remMod m (x - y)) β s := by
  set ℓ : ℕ := remMod m (x - y); have hℓ : ℓ < m := remMod_lt hm (x - y)
  have hrew : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * twistedHeatKernel m β x y t) =
      fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) *
          ((ℓ : ℂ) - ((x - y : ℤ) : ℂ)) / (m : ℂ)) *
        ∑' j : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) *
          (Complex.exp (-s * (t : ℂ)) *
            (PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t : ℂ)) := by
    ext t; rw [twistedHeatKernel_eq_reduced hm, mul_left_comm, ← tsum_mul_left]
    congr 1; exact tsum_congr fun j ↦ by ring
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℤ → ℝ → ℂ := fun j t ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) *
    (Complex.exp (-s * (t : ℂ)) * (PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t : ℂ))
  have hF_int (j : ℤ) : Integrable (F j) μ := by
    refine IntegrableOn.congr_fun
      ((PaperLib.Lattice.integrableOn_cexp_neg_mul_heatKernel (a := 1 / 2)
        (by norm_num) hs ((ℓ : ℤ) + j * m)).const_mul
        (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ))))
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]; rw [PaperLib.Lattice.complexHeatKernel_ofReal]
  set wR : ℝ := s.re + 1 - Real.sqrt (s.re ^ 2 + 2 * s.re)
  have hwR_nn : 0 ≤ wR := by
    have hle : Real.sqrt (s.re ^ 2 + 2 * s.re) ≤ s.re + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hwR_lt : wR < 1 := by
    have hsq : s.re < Real.sqrt (s.re ^ 2 + 2 * s.re) :=
      calc s.re = Real.sqrt (s.re ^ 2) := (Real.sqrt_sq hs.le).symm
        _ < Real.sqrt (s.re ^ 2 + 2 * s.re) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  have hF_norm_int (j : ℤ) : ∫ t, ‖F j t‖ ∂μ =
      (1 / Real.sqrt (s.re ^ 2 + 2 * s.re)) * wR ^ ((ℓ : ℤ) + j * m).natAbs := by
    have hnorm_fun : (fun t : ℝ ↦ ‖F j t‖) = fun t : ℝ ↦
        Real.exp (-s.re * t) * |PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t| := by
      ext t; dsimp only [F]; rw [norm_mul, norm_cexp_neg_two_pi_I_mul_int, one_mul, norm_mul,
        Complex.norm_exp, neg_mul, Complex.neg_re, mul_comm s (t : ℂ), Complex.re_ofReal_mul,
        neg_mul, mul_comm t s.re, Complex.norm_real, Real.norm_eq_abs]
    have hIoi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s.re * t) *
          |PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t| =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s.re * t) *
          PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [abs_of_nonneg (PaperLib.Lattice.heatKernel_nonneg (by norm_num) ht.le _)]
    change ∫ t in Set.Ioi (0 : ℝ), ‖F j t‖ ∂volume = _
    rw [hnorm_fun, hIoi,
      PaperLib.Lattice.integral_Ioi_exp_neg_mul_heatKernel_half hs ((ℓ : ℤ) + j * m)]
  have hF_norm_sum : Summable fun j : ℤ ↦ ∫ t, ‖F j t‖ ∂μ := by
    simp_rw [hF_norm_int]; rw [summable_int_iff_summable_nat_and_neg]
    have hinj1 : Function.Injective (fun j : ℕ ↦ ℓ + j * m) :=
      fun _ _ h ↦ mul_right_cancel₀ (by omega : m ≠ 0) (add_left_cancel h)
    have hinj2 : Function.Injective (fun k : ℕ ↦ (k + 1) * m - ℓ) := fun a b h ↦ by
      dsimp only at h
      have ha : ℓ ≤ (a + 1) * m := hℓ.le.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos a))
      have hb : ℓ ≤ (b + 1) * m := hℓ.le.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos b))
      have hab : (a + 1) * m = (b + 1) * m := by
        rw [← Nat.sub_add_cancel ha, h, Nat.sub_add_cancel hb]
      exact Nat.succ_inj.mp (mul_right_cancel₀ (by omega : m ≠ 0) hab)
    refine ⟨((summable_geometric_of_lt_one hwR_nn hwR_lt).comp_injective hinj1).congr
        (fun j ↦ by
          rw [show ((ℓ : ℤ) + (j : ℤ) * m).natAbs = ℓ + j * m by omega]; rfl) |>.mul_left _, ?_⟩
    have hs1 := ((summable_geometric_of_lt_one hwR_nn hwR_lt).comp_injective hinj2).mul_left
      (1 / Real.sqrt (s.re ^ 2 + 2 * s.re))
    exact ((summable_nat_add_iff (f := fun k : ℕ ↦
      (1 / Real.sqrt (s.re ^ 2 + 2 * s.re)) * wR ^ ((ℓ : ℤ) + (-(k : ℤ)) * m).natAbs) 1).mp
      (hs1.congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [int_add_neg_succ_natAbs hℓ.le k])).congr
      fun k ↦ by simp
  have hterm (j : ℤ) : ∫ t, F j t ∂μ = (1 / Complex.sqrt (s ^ 2 + 2 * s)) *
      (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) *
        (s + 1 - Complex.sqrt (s ^ 2 + 2 * s)) ^ ((ℓ : ℤ) + j * m).natAbs) := by
    have hLap := PaperLib.Lattice.integral_Ioi_cexp_neg_mul_heatKernel_half hs ((ℓ : ℤ) + j * m)
    have hcast : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        (PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
          PaperLib.Lattice.complexHeatKernel (((1 / 2 : ℝ) : ℂ)) ((ℓ : ℤ) + j * m) (t : ℂ) := by
      ext t; rw [PaperLib.Lattice.complexHeatKernel_ofReal]
    calc ∫ t, F j t ∂μ
        = Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) *
            ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
              (PaperLib.Lattice.heatKernel (1 / 2) ((ℓ : ℤ) + j * m) t : ℂ) :=
          integral_const_mul _ _
      _ = _ := by
          rw [hcast]
          have h1 := congrArg
            (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) * ·) hLap
          simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
            h1.trans (by ring)
  rw [twistedResolventKernel_def, hrew, integral_const_mul,
    (integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm]
  simp_rw [hterm, tsum_mul_left]
  set L : ℂ := Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))
  set u : ℂ := Complex.exp L; set w : ℂ := s + 1 - Complex.sqrt (s ^ 2 + 2 * s)
  have hw_eq : w = Complex.exp (-L) := (PaperLib.Complex.exp_neg_log_add_one_add_sqrt hs).symm
  have hu_eq : u = s + 1 + Complex.sqrt (s ^ 2 + 2 * s) :=
    PaperLib.Complex.exp_log_add_one_add_sqrt hs
  have halg := sum_twisted_geom_series_alg hm hℓ.le β (Complex.exp_ne_zero L)
    (PaperLib.Complex.norm_add_one_sub_sqrt_lt_one hs)
    (by
      change u * w = 1; rw [hu_eq, mul_comm (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))]
      exact PaperLib.Complex.add_one_sub_sqrt_mul_add_one_add_sqrt s)
    (S₁ := Complex.sinh (((m : ℂ) - (ℓ : ℂ)) * L)) (S₂ := Complex.sinh ((ℓ : ℂ) * L))
    (C := Complex.cosh ((m : ℂ) * L))
    (by rw [Complex.sinh, ← Nat.cast_sub hℓ.le, Complex.exp_nat_mul,
      show -(((m - ℓ : ℕ) : ℂ) * L) = ((m - ℓ : ℕ) : ℂ) * (-L) by ring,
      Complex.exp_nat_mul, ← hw_eq]; ring)
    (by rw [Complex.sinh, Complex.exp_nat_mul, show -((ℓ : ℂ) * L) = (ℓ : ℂ) * (-L) by ring,
      Complex.exp_nat_mul, ← hw_eq]; ring)
    (by rw [Complex.cosh, Complex.exp_nat_mul, show -((m : ℂ) * L) = (m : ℂ) * (-L) by ring,
      Complex.exp_nat_mul, ← hw_eq]; ring)
  rw [halg, ← hypResolvent_def]

/-- Twisted spectral resolvent sum
`m⁻¹ ∑_{j=0}^{m-1} e^{2π i j r / m} / (s + λ_j(β))`. -/
def spectralResolventSum (m : ℕ) (β : ℝ) (r : ℤ) (s : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
      (s + (circleLaplacianEigenval m β j : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.spectralResolventSum`. -/
theorem spectralResolventSum_def (m : ℕ) (β : ℝ) (r : ℤ) (s : ℂ) :
    spectralResolventSum m β r s = (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
        (s + (circleLaplacianEigenval m β j : ℂ)) := rfl

/-- Untwisted spectral resolvent sum with the `j = 0` mode removed:
`m⁻¹ ∑_{j=1}^{m-1} e^{2π i j r / m} / (s + λ_j(0))`. -/
def resolventSpectralUntwisted (m : ℕ) (r : ℤ) (s : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
      (s + (circleLaplacianEigenval m 0 j : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.resolventSpectralUntwisted`. -/
theorem resolventSpectralUntwisted_def (m : ℕ) (r : ℤ) (s : ℂ) :
    resolventSpectralUntwisted m r s = (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
        (s + (circleLaplacianEigenval m 0 j : ℂ)) := rfl

/-- Subtracting the `j = 0` pole term `((m : ℂ) * s)⁻¹` from `spectralResolventSum m 0 r s` yields
`resolventSpectralUntwisted m r s` when `1 ≤ m`. -/
theorem spectralResolventSum_zero_sub {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (s : ℂ) :
    spectralResolventSum m 0 r s - ((m : ℂ) * s)⁻¹ = resolventSpectralUntwisted m r s := by
  rw [spectralResolventSum_def, resolventSpectralUntwisted_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hm]
  have h0 : circleLaplacianEigenval m 0 0 = 0 := by simp [circleLaplacianEigenval_def]
  rw [h0, Complex.ofReal_zero, add_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, one_div, mul_add, mul_inv]; ring

/-- **Spectral formula for the twisted resolvent kernel** (`eq: green's functioin from spect exp`):
for `1 ≤ m`, `β : ℝ`, `x, y : ℤ`, and `0 < s.re`,
`twistedResolventKernel m β x y s = exp (2π i β (x - y) / m) * spectralResolventSum m β (x - y) s`.
-/
theorem twistedResolventKernel_eq_spectral {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) {s : ℂ}
    (hs : 0 < s.re) :
    twistedResolventKernel m β x y s =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((x - y : ℤ) : ℂ) / (m : ℂ)) *
        spectralResolventSum m β (x - y) s := by
  have hrew : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * twistedHeatKernel m β x y t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range m, ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
          (((j : ℝ) + β : ℝ) : ℂ) * ((x - y : ℤ) : ℂ) / (m : ℂ))) *
        Complex.exp (-(s + (circleLaplacianEigenval m β j : ℂ)) * (t : ℂ)) := by
    ext t; rw [twistedHeatKernel_eq_spectral hm, spectralHeatSum_eq,
      mul_comm (Complex.exp (-s * (t : ℂ))), mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (m : ℂ)⁻¹ * (Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (t : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) *
            ((x - y : ℤ) : ℂ) / (m : ℂ)) * Complex.exp (-s * (t : ℂ))) =
        ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) *
            ((x - y : ℤ) : ℂ) / (m : ℂ))) *
          (Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (t : ℂ))) *
            Complex.exp (-s * (t : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]; congr 2; ring
  have hint (j : ℕ) : IntegrableOn (fun t : ℝ ↦ ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
        (((j : ℝ) + β : ℝ) : ℂ) * ((x - y : ℤ) : ℂ) / (m : ℂ))) *
      Complex.exp (-(s + (circleLaplacianEigenval m β j : ℂ)) * (t : ℂ))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi
      (by simpa using by linarith [circleLaplacianEigenval_nonneg m β j]) 0).const_mul _
  rw [twistedResolventKernel_def, hrew, MeasureTheory.integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [integral_const_mul]
  have hval (j : ℕ) : ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(s + (circleLaplacianEigenval m β j : ℂ)) * (t : ℂ)) =
      (s + (circleLaplacianEigenval m β j : ℂ))⁻¹ := by
    have hre : (-(s + (circleLaplacianEigenval m β j : ℂ))).re < 0 := by
      simpa using by linarith [circleLaplacianEigenval_nonneg m β j]
    rw [integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_div_neg_eq, one_div]
  simp_rw [hval, spectralResolventSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) *
        ((x - y : ℤ) : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((x - y : ℤ) : ℂ) / (m : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((x - y : ℤ) : ℂ) / (m : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring, div_eq_mul_inv]; ring

/-- Holomorphy of `s ↦ twistedResolventKernel m β x y s` on `{s : ℂ | 0 < s.re}` for `1 ≤ m`. -/
theorem analyticOnNhd_twistedResolventKernel {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) :
    AnalyticOnNhd ℂ (twistedResolventKernel m β x y) {s : ℂ | 0 < s.re} := by
  let g : ℂ → ℂ := fun s ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      ((x - y : ℤ) : ℂ) / (m : ℂ)) * spectralResolventSum m β (x - y) s
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : AnalyticOnNhd ℂ g {s : ℂ | 0 < s.re} := fun s hs ↦ by
    refine analyticAt_const.mul (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_))
    have hne : s + (circleLaplacianEigenval m β j : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [circleLaplacianEigenval_nonneg m β j, show 0 < s.re from hs]
    exact analyticAt_const.div ((analyticAt_id : AnalyticAt ℂ id s).add analyticAt_const) hne
  exact fun s hs ↦ (hg s hs).congr (Eventually.mono (hopen.mem_nhds hs)
    fun w hw ↦ (twistedResolventKernel_eq_spectral hm β x y hw).symm)

/-- **Chebyshev polynomial formula for the hyperbolic resolvent** (`lines 714, 723`):
for `ℓ < m`, `β : ℝ`, and `0 < s.re`,
`exp (-2π i β ℓ / m) * hypResolvent m ℓ β s = resolventRat m ℓ β s`. -/
theorem hypResolvent_eq_chebyshev {m ℓ : ℕ} (hℓ : ℓ < m) (β : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        hypResolvent m ℓ β s = resolventRat m (ℓ : ℤ) β s := by
  set θ : ℂ := Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))
  have hcosh : Complex.cosh θ = s + 1 := PaperLib.Complex.cosh_log_add_one_add_sqrt hs
  have hsinh : Complex.sinh θ = Complex.sqrt (s ^ 2 + 2 * s) :=
    PaperLib.Complex.sinh_log_add_one_add_sqrt hs
  have hw_ne : Complex.sqrt (s ^ 2 + 2 * s) ≠ 0 := fun h0 ↦ by
    have hre := PaperLib.Complex.sqrt_sq_add_two_mul_re_pos hs; rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hT : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) = Complex.cosh ((m : ℂ) * θ) := by
    rw [← hcosh, Polynomial.Chebyshev.T_complex_cosh θ (m : ℤ)]; simp
  have hU (k : ℤ) : (Polynomial.Chebyshev.U ℂ (k - 1)).eval (s + 1) =
      Complex.sinh ((k : ℂ) * θ) / Complex.sqrt (s ^ 2 + 2 * s) := by
    have hU' := Polynomial.Chebyshev.U_complex_cosh θ (k - 1)
    rw [hcosh, hsinh] at hU'; apply mul_right_cancel₀ hw_ne
    rw [div_mul_cancel₀ _ hw_ne, hU']; congr 1; push_cast; ring
  have hU1 := hU ((m : ℤ) - (ℓ : ℤ)); have hU2 := hU (ℓ : ℤ); push_cast at hU1 hU2
  dsimp only [θ] at hT hU1 hU2
  rw [hypResolvent_def, resolventRat_def, remMod_of_lt hℓ, hT, hU1, hU2]; congr 1; ring

/-- **Exact pole characterization of the Chebyshev denominator** `T_m(s + 1) - cos (2π β)`:
for `1 ≤ m`, `β : ℝ`, and `s : ℂ`,
`(T_m).eval (s + 1) - cos (2π β) = 0 ↔ ∃ j ∈ Finset.range m, s + λ_j(β) = 0`. -/
theorem resolventRat_den_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (s : ℂ) :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - Complex.cos (2 * Real.pi * (β : ℂ)) = 0 ↔
      ∃ j ∈ Finset.range m, s + (circleLaplacianEigenval m β j : ℂ) = 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam_eq (j : ℕ) : (circleLaplacianEigenval m β j : ℂ) =
      1 - Complex.cos (2 * Real.pi * ((j : ℂ) + (β : ℂ)) / (m : ℂ)) := by
    rw [circleLaplacianEigenval_eq_cos, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]
    push_cast; rfl
  constructor
  · intro hzero; rw [sub_eq_zero] at hzero
    obtain ⟨θ, hθ⟩ := Complex.cos_surjective (s + 1)
    rw [← hθ, Polynomial.Chebyshev.T_complex_cos θ (m : ℤ), Complex.cos_eq_cos_iff] at hzero
    obtain ⟨k', hθ_cos⟩ :
        ∃ k' : ℤ, s + 1 = Complex.cos (2 * Real.pi * ((k' : ℂ) + (β : ℂ)) / (m : ℂ)) := by
      obtain ⟨k, hk | hk⟩ := hzero
      · exact ⟨-k, by rw [← hθ]; congr 1; push_cast; field_simp [hmC]; linear_combination -hk⟩
      · exact ⟨-k, by
          rw [← hθ, ← Complex.cos_neg]; congr 1; push_cast; field_simp [hmC]
          linear_combination -hk⟩
    let j : ℕ := remMod m k'; refine ⟨j, Finset.mem_range.mpr (remMod_lt hm k'), ?_⟩
    have hk_split : k' = (j : ℤ) + k'.ediv m * m := by
      dsimp only [j]; linarith [sub_remMod_eq_mul_ediv hm k']
    have hcast : ((k' : ℂ) + (β : ℂ)) = ((j : ℂ) + (β : ℂ)) + (k'.ediv m : ℂ) * (m : ℂ) := by
      (conv_lhs => rw [hk_split]); push_cast; ring
    have harg : 2 * (Real.pi : ℂ) * ((k' : ℂ) + (β : ℂ)) / (m : ℂ) = 2 * (Real.pi : ℂ) *
        ((j : ℂ) + (β : ℂ)) / (m : ℂ) + (k'.ediv m : ℂ) * (2 * Real.pi) := by
      rw [hcast]; field_simp [hmC]
    rw [harg, Complex.cos_add_int_mul_two_pi] at hθ_cos; linear_combination hθ_cos + hlam_eq j
  · rintro ⟨j, _, hj⟩
    have hcos_eq : s + 1 = Complex.cos (2 * Real.pi * ((j : ℂ) + (β : ℂ)) / (m : ℂ)) := by
      linear_combination hj - hlam_eq j
    rw [hcos_eq, Polynomial.Chebyshev.T_complex_cos,
      show ((m : ℤ) : ℂ) * (2 * Real.pi * ((j : ℂ) + (β : ℂ)) / (m : ℂ)) =
        2 * Real.pi * (β : ℂ) + (j : ℂ) * (2 * Real.pi) by push_cast; field_simp [hmC]; ring,
      Complex.cos_add_nat_mul_two_pi, sub_self]

/-- **Global rational identity** (`eq:resolvent_formula_final`): for `1 ≤ m`, `r : ℤ`, `β : ℝ`,
and every `s : ℂ` not equal to any `-λ_j(β)`, `resolventRat m r β s = spectralResolventSum m β r s`.
-/
theorem resolventRat_eq_spectralSum {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, s + (circleLaplacianEigenval m β j : ℂ) ≠ 0) :
    resolventRat m r β s = spectralResolventSum m β r s := by
  let ℓ : ℕ := remMod m r; have hℓ : ℓ < m := remMod_lt hm r
  have hre_pos {w : ℂ} (hw : 0 < w.re) : resolventRat m r β w = spectralResolventSum m β r w := by
    have hhyp := twistedResolventKernel_eq_hyp hm β r 0 hw
    have hspec := twistedResolventKernel_eq_spectral hm β r 0 hw
    have hcheb := hypResolvent_eq_chebyshev hℓ β hw; simp only [sub_zero] at hhyp hspec
    rw [show resolventRat m r β w = resolventRat m (ℓ : ℤ) β w by
        rw [resolventRat_def, resolventRat_def, remMod_of_lt hℓ], ← hcheb,
      show Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
          hypResolvent m ℓ β w =
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (r : ℂ) / (m : ℂ)) *
          twistedResolventKernel m β r 0 w by
        rw [hhyp, ← mul_assoc, ← Complex.exp_add]; congr 2; ring,
      hspec, ← mul_assoc, ← Complex.exp_add, show -2 * Real.pi * Complex.I * (β : ℂ) * (r : ℂ) /
        (m : ℂ) + 2 * Real.pi * Complex.I * (β : ℂ) * (r : ℂ) / (m : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul]
  let cℓ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ))
  let N₁ : ℂ[X] := Polynomial.C cℓ *
    ((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)).comp (Polynomial.X + 1) +
      Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) *
        (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1)).comp (Polynomial.X + 1))
  let D₁ : ℂ[X] := (Polynomial.Chebyshev.T ℂ (m : ℤ)).comp (Polynomial.X + 1) -
    Polynomial.C (Complex.cos (2 * Real.pi * (β : ℂ)))
  let D₂ : ℂ[X] := ∏ j ∈ Finset.range m,
    (Polynomial.X + Polynomial.C (circleLaplacianEigenval m β j : ℂ))
  let N₂ : ℂ[X] := Polynomial.C ((m : ℂ)⁻¹) * ∑ j ∈ Finset.range m,
    Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ))) *
      ∏ i ∈ (Finset.range m).erase j,
        (Polynomial.X + Polynomial.C (circleLaplacianEigenval m β i : ℂ))
  have hRat_eval (w : ℂ) : resolventRat m r β w = N₁.eval w / D₁.eval w := by
    rw [resolventRat_def]; simp only [N₁, D₁, cℓ, ℓ, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_one]; ring
  have hSpec_eval (w : ℂ)
      (hw : ∀ j ∈ Finset.range m, w + (circleLaplacianEigenval m β j : ℂ) ≠ 0) :
      spectralResolventSum m β r w = N₂.eval w / D₂.eval w := by
    rw [spectralResolventSum_def]
    have hN₂ : N₂.eval w = (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) *
          ∏ i ∈ (Finset.range m).erase j, (w + (circleLaplacianEigenval m β i : ℂ)) := by
      dsimp only [N₂]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
        map_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
    rw [hN₂, mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hprod : D₂.eval w = (w + (circleLaplacianEigenval m β j : ℂ)) *
        ∏ i ∈ (Finset.range m).erase j, (w + (circleLaplacianEigenval m β i : ℂ)) := by
      simp only [D₂, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      exact (Finset.mul_prod_erase (Finset.range m)
        (fun i ↦ w + (circleLaplacianEigenval m β i : ℂ)) hj).symm
    have hsub_ne :
        ∏ i ∈ (Finset.range m).erase j, (w + (circleLaplacianEigenval m β i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hw i (Finset.mem_of_mem_erase hi)
    rw [hprod, mul_comm (w + _), div_mul_eq_div_div, mul_div_cancel_right₀ _ hsub_ne]
  have hD₁_ne (w : ℂ) (hw : ∀ j ∈ Finset.range m, w + (circleLaplacianEigenval m β j : ℂ) ≠ 0) :
      D₁.eval w ≠ 0 := by
    simp only [D₁, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    exact mt (resolventRat_den_eq_zero_iff hm β w).mp (by push Not; exact hw)
  have hD₂_ne (w : ℂ) (hw : ∀ j ∈ Finset.range m, w + (circleLaplacianEigenval m β j : ℂ) ≠ 0) :
      D₂.eval w ≠ 0 := by
    simp only [D₂, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr hw
  have hpoly_eq : N₁ * D₂ = N₂ * D₁ := by
    refine Polynomial.eq_of_infinite_eval_eq (N₁ * D₂) (N₂ * D₁) ?_
    refine (Set.infinite_range_of_injective (Nat.cast_injective.comp Nat.succ_injective)).mono ?_
    rintro _ ⟨k, rfl⟩; let w : ℂ := ((k + 1 : ℕ) : ℂ)
    have hw_re : 0 < w.re := by simp only [w, Complex.natCast_re]; positivity
    have hw_ne : ∀ j ∈ Finset.range m, w + (circleLaplacianEigenval m β j : ℂ) ≠ 0 := by
      intro j _ h0; have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [circleLaplacianEigenval_nonneg m β j, hw_re]
    have heq := hre_pos hw_re
    rw [hRat_eval w, hSpec_eval w hw_ne,
      div_eq_div_iff (hD₁_ne w hw_ne) (hD₂_ne w hw_ne)] at heq
    rw [Function.comp_apply, Nat.succ_eq_add_one]
    simpa only [Set.mem_ofPred_eq, Polynomial.eval_mul] using heq
  have heval := congrArg (Polynomial.eval s) hpoly_eq
  simp only [Polynomial.eval_mul] at heval
  rw [hRat_eval s, hSpec_eval s hs, div_eq_div_iff (hD₁_ne s hs) (hD₂_ne s hs)]; exact heval

/-- **Untwisted global rational identity** (`eq: defn F at beta is 0`): for `1 ≤ m`, `r : ℤ`, and
`s : ℂ` with `(T_m).eval (s + 1) - 1 ≠ 0`,
`resolventRatUntwisted m r s = resolventSpectralUntwisted m r s`. -/
theorem resolventRatUntwisted_eq_spectralSum {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {s : ℂ}
    (hden : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1 ≠ 0) :
    resolventRatUntwisted m r s = resolventSpectralUntwisted m r s := by
  have hden0 : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
      Complex.cos (2 * Real.pi * (0 : ℝ)) ≠ 0 := by simpa using hden
  have hne : ∀ j ∈ Finset.range m, s + (circleLaplacianEigenval m 0 j : ℂ) ≠ 0 := by
    have := mt (resolventRat_den_eq_zero_iff hm 0 s).mpr hden0; push Not at this; exact this
  rw [resolventRatUntwisted_eq_resolventRat_zero, resolventRat_eq_spectralSum hm r 0 hne,
    spectralResolventSum_zero_sub hm]

private lemma resolventRat_sub_zeroMode_eq {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, s + (circleLaplacianEigenval m β j : ℂ) ≠ 0) :
    resolventRat m r β s - ((m : ℂ) * (s + (circleLaplacianEigenval m β 0 : ℂ)))⁻¹ =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
          (s + (circleLaplacianEigenval m β j : ℂ)) := by
  rw [resolventRat_eq_spectralSum hm r β hs, spectralResolventSum_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hm, Nat.cast_zero, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, one_div, mul_add, mul_inv]; ring

/-- Right/twosided limit as `β → 0` removing the `j = 0` mode (`eq: lim as beta to 0`): for
`1 ≤ m`, `r : ℤ`, and `s : ℂ` with `0 ≤ s.re` and `s ≠ 0`. -/
theorem tendsto_resolventRat_sub_zeroMode_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {s : ℂ}
    (hs_re : 0 ≤ s.re) (hs_ne : s ≠ 0) :
    Tendsto (fun β : ℝ ↦
        resolventRat m r β s - ((m : ℂ) * (s + (circleLaplacianEigenval m β 0 : ℂ)))⁻¹)
      (𝓝 0) (𝓝 (resolventSpectralUntwisted m r s)) := by
  have hne_all (β : ℝ) (j : ℕ) : s + (circleLaplacianEigenval m β j : ℂ) ≠ 0 := by
    rcases hs_re.eq_or_lt with hs0 | hs_pos
    · intro hzero; have him := congrArg Complex.im hzero
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
      exact hs_ne (Complex.ext hs0.symm him)
    · intro hzero; have hre := congrArg Complex.re hzero
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [circleLaplacianEigenval_nonneg m β j]
  have hrew : (fun β : ℝ ↦ resolventRat m r β s -
      ((m : ℂ) * (s + (circleLaplacianEigenval m β 0 : ℂ)))⁻¹) =
      fun β : ℝ ↦ (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, Complex.exp (2 * Real.pi * Complex.I *
        (j : ℂ) * (r : ℂ) / (m : ℂ)) / (s + (circleLaplacianEigenval m β j : ℂ)) :=
    funext fun β ↦ resolventRat_sub_zeroMode_eq hm r β fun j _ ↦ hne_all β j
  rw [hrew, resolventSpectralUntwisted_def]
  have hcont : Continuous fun β : ℝ ↦ (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
        (s + (circleLaplacianEigenval m β j : ℂ)) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.div (continuous_const.add (Complex.continuous_ofReal.comp <| by
        rw [show (fun β : ℝ ↦ circleLaplacianEigenval m β j) =
            fun β : ℝ ↦ 2 * Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 from
          funext fun β ↦ circleLaplacianEigenval_def m β j]
        fun_prop))
        fun β ↦ hne_all β j)
  simpa using hcont.continuousAt.tendsto

/-- Punctured/right limit at `s = 0` as `β → 0` removing the `j = 0` mode. -/
theorem tendsto_resolventRat_sub_zeroMode_zero_at_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    Tendsto (fun β : ℝ ↦
        resolventRat m r β 0 - ((m : ℂ) * (0 + (circleLaplacianEigenval m β 0 : ℂ)))⁻¹)
      (𝓝[≠] 0) (𝓝 (resolventSpectralUntwisted m r 0)) := by
  have h_ev : (fun β : ℝ ↦ resolventRat m r β 0 -
      ((m : ℂ) * (0 + (circleLaplacianEigenval m β 0 : ℂ)))⁻¹) =ᶠ[𝓝[≠] 0]
      fun β : ℝ ↦ (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, Complex.exp (2 * Real.pi * Complex.I *
        (j : ℂ) * (r : ℂ) / (m : ℂ)) / (0 + (circleLaplacianEigenval m β j : ℂ)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one), self_mem_nhdsWithin] with β hβ_ball hβ_ne
    have hβ_abs : |β| < 1 := by simpa [Real.norm_eq_abs] using hβ_ball
    have hβ_nint : ∀ k : ℤ, (k : ℝ) ≠ β := fun k hk ↦ hβ_ne <| by
      by_cases hk0 : k = 0
      · simpa [hk0] using hk.symm
      · have h1 : (1 : ℝ) ≤ |((k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        rw [hk] at h1; linarith
    exact resolventRat_sub_zeroMode_eq hm r β fun j _ ↦ by
      rw [zero_add, Complex.ofReal_ne_zero]
      exact (circleLaplacianEigenval_pos_of_not_int hm hβ_nint j).ne'
  refine Tendsto.congr' h_ev.symm ?_
  have hlim : Tendsto (fun β : ℝ ↦ (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
          (0 + (circleLaplacianEigenval m β j : ℂ)))
      (𝓝 0) (𝓝 (resolventSpectralUntwisted m r 0)) := by
    rw [resolventSpectralUntwisted_def]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    have hne0 : (0 : ℂ) + (circleLaplacianEigenval m 0 j : ℂ) ≠ 0 := by
      rw [zero_add, Complex.ofReal_ne_zero]; exact (circleLaplacianEigenval_zero_pos hj.1 hj.2).ne'
    refine tendsto_const_nhds.div
      (tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)) hne0
    rw [show (fun β : ℝ ↦ circleLaplacianEigenval m β j) =
        fun β : ℝ ↦ 2 * Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 from
      funext fun β ↦ circleLaplacianEigenval_def m β j]
    exact Continuous.continuousAt (by fun_prop) |>.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Limit of `hypResolvent m ℓ β s` as `s → 0` in `{0 < s.re}` when `β ∉ ℤ` (`lem: holom at s=0`).
-/
theorem tendsto_hypResolvent_zero {m ℓ : ℕ} (hℓ : ℓ ≤ m) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    Tendsto (hypResolvent m ℓ β) (𝓝[{s : ℂ | 0 < s.re}] 0)
      (𝓝 ((((m - ℓ : ℕ) : ℂ) + (ℓ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) /
        (1 - Complex.cos (2 * Real.pi * (β : ℂ))))) := by
  let L : ℂ → ℂ := fun s ↦ Complex.log (s + 1 + Complex.sqrt (s ^ 2 + 2 * s))
  let u : ℂ → ℂ := fun s ↦ s + 1 + Complex.sqrt (s ^ 2 + 2 * s)
  let w : ℂ → ℂ := fun s ↦ s + 1 - Complex.sqrt (s ^ 2 + 2 * s)
  have hsqrt_tend : Tendsto (fun s : ℂ ↦ Complex.sqrt (s ^ 2 + 2 * s)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun s : ℂ ↦ ‖Complex.sqrt (s ^ 2 + 2 * s)‖) =
        fun s : ℂ ↦ Real.sqrt ‖s ^ 2 + 2 * s‖ := by
      ext s; have hsq : Complex.sqrt (s ^ 2 + 2 * s) ^ 2 = s ^ 2 + 2 * s := by
        rw [Complex.sqrt]; exact Complex.cpow_nat_inv_pow _ two_ne_zero
      rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, hsq]
    rw [hnorm]
    exact (((by fun_prop : Continuous fun s : ℂ ↦ Real.sqrt ‖s ^ 2 + 2 * s‖).continuousAt
      (x := (0 : ℂ))).tendsto).trans_eq (by simp)
  have hadd1 : Tendsto (fun s : ℂ ↦ s + 1) (𝓝 (0 : ℂ)) (𝓝 1) :=
    ((continuous_id.add continuous_const : Continuous fun s : ℂ ↦ s + 1).continuousAt
      (x := (0 : ℂ))).tendsto.trans_eq (by simp)
  have hu_tend : Tendsto u (𝓝 0) (𝓝 1) := by simpa [u] using hadd1.add hsqrt_tend
  have hw_tend : Tendsto w (𝓝 0) (𝓝 1) := by simpa [w] using hadd1.sub hsqrt_tend
  have hratio_tend (k : ℕ) :
      Tendsto (fun s : ℂ ↦ Complex.sinh ((k : ℂ) * L s) / Complex.sqrt (s ^ 2 + 2 * s))
        (𝓝[{s : ℂ | 0 < s.re}] 0) (𝓝 (k : ℂ)) := by
    have h_eq : (fun s : ℂ ↦ Complex.sinh ((k : ℂ) * L s) / Complex.sqrt (s ^ 2 + 2 * s)) =ᶠ[
        𝓝[{s : ℂ | 0 < s.re}] 0]
        fun s : ℂ ↦ ∑ i ∈ Finset.range k, u s ^ i * w s ^ (k - 1 - i) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s.re)
      have hsq_ne : Complex.sqrt (s ^ 2 + 2 * s) ≠ 0 := fun h0 ↦ by
        have hre := PaperLib.Complex.sqrt_sq_add_two_mul_re_pos hs
        rw [h0, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
      have hsinh : Complex.sinh ((k : ℂ) * L s) = (u s ^ k - w s ^ k) / 2 := by
        rw [Complex.sinh, Complex.exp_nat_mul, show -((k : ℂ) * L s) = (k : ℂ) * (-L s) by ring,
          Complex.exp_nat_mul, PaperLib.Complex.exp_log_add_one_add_sqrt hs,
          PaperLib.Complex.exp_neg_log_add_one_add_sqrt hs]
      rw [hsinh, ← geom_sum₂_mul (u s) (w s) k, show u s - w s = 2 * Complex.sqrt (s ^ 2 + 2 * s)
        by dsimp [u, w]; ring, show (∑ i ∈ Finset.range k, u s ^ i * w s ^ (k - 1 - i)) *
          (2 * Complex.sqrt (s ^ 2 + 2 * s)) / 2 / Complex.sqrt (s ^ 2 + 2 * s) =
          (∑ i ∈ Finset.range k, u s ^ i * w s ^ (k - 1 - i)) *
            (Complex.sqrt (s ^ 2 + 2 * s) / Complex.sqrt (s ^ 2 + 2 * s)) by ring,
        div_self hsq_ne, mul_one]
    refine Tendsto.congr' h_eq.symm ?_
    have hsum : Tendsto (fun s : ℂ ↦ ∑ i ∈ Finset.range k, u s ^ i * w s ^ (k - 1 - i)) (𝓝 0)
        (𝓝 (∑ _i ∈ Finset.range k, (1 : ℂ))) :=
      tendsto_finsetSum _ fun i _ ↦ by simpa using (hu_tend.pow i).mul (hw_tend.pow (k - 1 - i))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact hsum.mono_left nhdsWithin_le_nhds
  have hcosh_tend :
      Tendsto (fun s : ℂ ↦ Complex.cosh ((m : ℂ) * L s)) (𝓝[{s : ℂ | 0 < s.re}] 0) (𝓝 1) := by
    have h_eq : (fun s : ℂ ↦ Complex.cosh ((m : ℂ) * L s)) =ᶠ[𝓝[{s : ℂ | 0 < s.re}] 0]
        fun s : ℂ ↦ (u s ^ m + w s ^ m) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s.re)
      rw [Complex.cosh, Complex.exp_nat_mul, show -((m : ℂ) * L s) = (m : ℂ) * (-L s) by ring,
        Complex.exp_nat_mul, PaperLib.Complex.exp_log_add_one_add_sqrt hs,
        PaperLib.Complex.exp_neg_log_add_one_add_sqrt hs]
    refine Tendsto.congr' h_eq.symm ?_
    have hlim : Tendsto (fun s : ℂ ↦ (u s ^ m + w s ^ m) / 2) (𝓝 0) (𝓝 ((1 ^ m + 1 ^ m) / 2)) :=
      ((hu_tend.pow m).add (hw_tend.pow m)).div_const 2
    norm_num at hlim; exact hlim.mono_left nhdsWithin_le_nhds
  have hrew : hypResolvent m ℓ β = fun s : ℂ ↦
      ((Complex.sinh (((m - ℓ : ℕ) : ℂ) * L s) / Complex.sqrt (s ^ 2 + 2 * s)) +
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
            (Complex.sinh ((ℓ : ℂ) * L s) / Complex.sqrt (s ^ 2 + 2 * s))) /
        (Complex.cosh ((m : ℂ) * L s) - Complex.cos (2 * Real.pi * (β : ℂ))) := by
    ext s; rw [hypResolvent_def, Nat.cast_sub hℓ]; ring
  rw [hrew]
  have hlim := ((hratio_tend (m - ℓ)).add
      ((tendsto_const_nhds (x := Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)))).mul
        (hratio_tend ℓ))).div
    (hcosh_tend.sub tendsto_const_nhds) (one_sub_cos_two_pi_mul_ne_zero_complex hβ)
  rwa [mul_comm (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) (ℓ : ℂ)] at hlim

private lemma analyticAt_poly_eval_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (p : ℂ[X]) :
    AnalyticAt ℂ (fun x ↦ p.eval (f x)) z := by
  change AnalyticAt ℂ (fun x ↦ Polynomial.aeval (f x) p) z; exact hf.aeval_polynomial p

private lemma analyticAt_resolventRat_of_den_ne_zero (m : ℕ) (r : ℤ) (β : ℝ) {s : ℂ}
    (hden : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
      Complex.cos (2 * Real.pi * (β : ℂ)) ≠ 0) :
    AnalyticAt ℂ (resolventRat m r β) s := by
  rw [show resolventRat m r β = _ from funext (resolventRat_def m r β)]
  have hadd : AnalyticAt ℂ (fun w : ℂ ↦ w + 1) s :=
    (analyticAt_id : AnalyticAt ℂ id s).add analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.div ((analyticAt_poly_eval_comp hadd _).add
    (analyticAt_const.mul (analyticAt_poly_eval_comp hadd _)))
    ((analyticAt_poly_eval_comp hadd _).sub analyticAt_const) hden)

/-- Holomorphy of `resolventRat m r β` at `s = 0` when `β ∉ ℤ`. -/
theorem analyticAt_resolventRat_zero (m : ℕ) (r : ℤ) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    AnalyticAt ℂ (resolventRat m r β) 0 := by
  have hden : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval ((0 : ℂ) + 1) -
      Complex.cos (2 * Real.pi * (β : ℂ)) ≠ 0 := by
    rw [zero_add, ← Complex.cos_zero, Polynomial.Chebyshev.T_complex_cos, mul_zero,
      Complex.cos_zero]
    exact one_sub_cos_two_pi_mul_ne_zero_complex hβ
  exact analyticAt_resolventRat_of_den_ne_zero m r β hden

/-- On `{s : ℂ | 0 < s.re}` with `ℓ < m`, multiplying `resolventRat m (ℓ : ℤ) β s` by
`exp (2π i β ℓ / m)` recovers `hypResolvent m ℓ β s`. -/
theorem cexp_mul_resolventRat_eq_hypResolvent {m ℓ : ℕ} (hℓ : ℓ < m) (β : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        resolventRat m (ℓ : ℤ) β s = hypResolvent m ℓ β s := by
  rw [← hypResolvent_eq_chebyshev hℓ β hs, ← mul_assoc, ← Complex.exp_add,
    show 2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ) +
      -2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul]

/-- Holomorphy of `hypResolvent m ℓ β` on `{s : ℂ | 0 < s.re}` when `ℓ < m`. -/
theorem analyticOnNhd_hypResolvent_rightHalf {m ℓ : ℕ} (hℓ : ℓ < m) (β : ℝ) :
    AnalyticOnNhd ℂ (hypResolvent m ℓ β) {s : ℂ | 0 < s.re} := by
  have hm : 1 ≤ m := by omega
  let g : ℂ → ℂ := fun s ↦
    Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
      resolventRat m (ℓ : ℤ) β s
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : AnalyticOnNhd ℂ g {s : ℂ | 0 < s.re} := fun s hs ↦ by
    have hden : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
        Complex.cos (2 * Real.pi * (β : ℂ)) ≠ 0 := by
      refine mt (resolventRat_den_eq_zero_iff hm β s).mp ?_
      rintro ⟨j, _, hj⟩
      have hre := congrArg Complex.re hj
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [circleLaplacianEigenval_nonneg m β j, show (0 : ℝ) < s.re from hs]
    exact analyticAt_const.mul (analyticAt_resolventRat_of_den_ne_zero m (ℓ : ℤ) β hden)
  exact fun s hs ↦ (hg s hs).congr (Eventually.mono (hopen.mem_nhds hs) fun w hw ↦
    cexp_mul_resolventRat_eq_hypResolvent hℓ β hw)

/-- Value at `s = 0` of `exp (2π i β ℓ / m) * resolventRat m (ℓ : ℤ) β s` for `ℓ < m` and
`β ∉ ℤ` (`lem: holom at s=0`). -/
theorem cexp_mul_resolventRat_zero {m ℓ : ℕ} (hℓ : ℓ < m) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        resolventRat m (ℓ : ℤ) β 0 =
      (((m - ℓ : ℕ) : ℂ) + (ℓ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) /
        (1 - Complex.cos (2 * Real.pi * (β : ℂ))) := by
  have hden := one_sub_cos_two_pi_mul_ne_zero_complex hβ
  have hT : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval ((0 : ℂ) + 1) = 1 := by
    rw [zero_add, ← Complex.cos_zero, Polynomial.Chebyshev.T_complex_cos, mul_zero,
      Complex.cos_zero]
  have hU (n : ℤ) : (Polynomial.Chebyshev.U ℂ n).eval ((0 : ℂ) + 1) = (n : ℂ) + 1 := by
    simpa only [Finset.range_zero, Finset.prod_empty, Int.cast_one, Nat.cast_one,
      Function.iterate_zero, id_eq, mul_one, one_mul, div_one, zero_add] using
      Polynomial.Chebyshev.iterate_derivative_U_eval_one_eq_div (𝔽 := ℂ) n 0
  have hE : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ) +
      -2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ) = 0 by ring, Complex.exp_zero]
  rw [resolventRat_def, remMod_of_lt hℓ, hT, hU, hU, ← mul_assoc, hE, one_mul]
  have hsub : (((m : ℤ) - (ℓ : ℤ) - 1 : ℤ) : ℂ) + 1 = ((m - ℓ : ℕ) : ℂ) := by
    rw [Nat.cast_sub hℓ.le]; push_cast; ring
  rw [hsub]
  field_simp [hden]
  push_cast; ring

/-- Analyticity at `s = 0` of `s ↦ exp (2π i β ℓ / m) * resolventRat m (ℓ : ℤ) β s` for
`β ∉ ℤ` (`lem: holom at s=0`). -/
theorem analyticAt_hypResolvent_ext_zero (m ℓ : ℕ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    AnalyticAt ℂ (fun s : ℂ ↦
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        resolventRat m (ℓ : ℤ) β s) 0 :=
  analyticAt_const.mul (analyticAt_resolventRat_zero m (ℓ : ℤ) hβ)

/-- Analytic extension of `hypResolvent m ℓ β` across `s = 0` (`lem: holom at s=0`): for `ℓ < m`
and `β ∉ ℤ`, there exists a function `g : ℂ → ℂ` analytic at `0` that agrees with
`hypResolvent m ℓ β` on `{s : ℂ | 0 < s.re}` and equals
`((m - ℓ) + ℓ * exp (2π i β)) / (1 - cos (2π β))` at `s = 0`. -/
theorem exists_analyticAt_zero_eqOn_hypResolvent {m ℓ : ℕ} (hℓ : ℓ < m) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      Set.EqOn g (hypResolvent m ℓ β) {s : ℂ | 0 < s.re} ∧
      g 0 = (((m - ℓ : ℕ) : ℂ) + (ℓ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) /
        (1 - Complex.cos (2 * Real.pi * (β : ℂ))) :=
  ⟨fun s ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
      resolventRat m (ℓ : ℤ) β s,
    analyticAt_hypResolvent_ext_zero m ℓ hβ,
    fun _ hs ↦ cexp_mul_resolventRat_eq_hypResolvent hℓ β hs,
    cexp_mul_resolventRat_zero hℓ hβ⟩

/-- Holomorphy of `spectralResolventSum m β r` at `s = 0` when `1 ≤ m` and `β ∉ ℤ`. -/
theorem analyticAt_spectralResolventSum_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) : AnalyticAt ℂ (spectralResolventSum m β r) 0 := by
  rw [show spectralResolventSum m β r = _ from funext (spectralResolventSum_def m β r)]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_)
  have hne : (0 : ℂ) + (circleLaplacianEigenval m β j : ℂ) ≠ 0 := by
    rw [zero_add, Complex.ofReal_ne_zero]
    exact (circleLaplacianEigenval_pos_of_not_int hm hβ j).ne'
  exact analyticAt_const.div ((analyticAt_id : AnalyticAt ℂ id (0 : ℂ)).add analyticAt_const) hne

/-- Holomorphy of `resolventSpectralUntwisted m r` at `s = 0`. -/
theorem analyticAt_resolventSpectralUntwisted_zero (m : ℕ) (r : ℤ) :
    AnalyticAt ℂ (resolventSpectralUntwisted m r) 0 := by
  rw [show resolventSpectralUntwisted m r = _ from funext (resolventSpectralUntwisted_def m r)]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j hj ↦ ?_)
  rw [Finset.mem_Ico] at hj
  have hne : (0 : ℂ) + (circleLaplacianEigenval m 0 j : ℂ) ≠ 0 := by
    rw [zero_add, Complex.ofReal_ne_zero]; exact (circleLaplacianEigenval_zero_pos hj.1 hj.2).ne'
  exact analyticAt_const.div ((analyticAt_id : AnalyticAt ℂ id (0 : ℂ)).add analyticAt_const) hne

private lemma eventuallyEq_resolventRatUntwisted_punctured {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    resolventRatUntwisted m r =ᶠ[𝓝[≠] (0 : ℂ)] resolventSpectralUntwisted m r := by
  have h_ev : ∀ᶠ s : ℂ in 𝓝[≠] 0,
      s ≠ 0 ∧ ∀ j ∈ Finset.Ico 1 m, s ≠ -(circleLaplacianEigenval m 0 j : ℂ) :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds <|
      (Finset.eventually_all _).mpr fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hne0 : (0 : ℂ) ≠ -(circleLaplacianEigenval m 0 j : ℂ) := by
          rw [ne_eq, eq_comm, neg_eq_zero, ← ne_eq, Complex.ofReal_ne_zero]
          exact (circleLaplacianEigenval_zero_pos hj.1 hj.2).ne'
        exact isOpen_ne.mem_nhds hne0)
  filter_upwards [h_ev] with s ⟨hs0, hs_pos⟩
  refine resolventRatUntwisted_eq_spectralSum hm r <| by
    have h0 : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
        Complex.cos (2 * Real.pi * (0 : ℝ)) ≠ 0 := by
      refine mt (resolventRat_den_eq_zero_iff hm 0 s).mp ?_
      rintro ⟨j, hj, hzero⟩; rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h0' : circleLaplacianEigenval m 0 0 = 0 := by
          rw [circleLaplacianEigenval_def]; simp
        rw [h0', Complex.ofReal_zero, add_zero] at hzero; exact hs0 hzero
      · exact hs_pos j (Finset.mem_Ico.mpr ⟨hj0, hj⟩) (eq_neg_of_add_eq_zero_left hzero)
    simpa using h0

/-- Removable-singularity limit of `resolventRatUntwisted m r` at `s = 0` for `1 ≤ m`. -/
theorem tendsto_resolventRatUntwisted_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    Tendsto (resolventRatUntwisted m r) (𝓝[≠] 0) (𝓝 (resolventSpectralUntwisted m r 0)) :=
  ((analyticAt_resolventSpectralUntwisted_zero m r).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)).congr'
    (eventuallyEq_resolventRatUntwisted_punctured hm r).symm

/-- Holomorphy at `s = 0` of the removable-singularity extension of `resolventRatUntwisted m r`
for `1 ≤ m`. -/
theorem analyticAt_resolventRatUntwisted_ext_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    AnalyticAt ℂ (fun s : ℂ ↦
      if s = 0 then resolventSpectralUntwisted m r 0 else resolventRatUntwisted m r s) 0 := by
  have hp : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      resolventSpectralUntwisted m r s = resolventRatUntwisted m r s :=
    (eventuallyEq_resolventRatUntwisted_punctured hm r).symm
  rw [eventually_nhdsWithin_iff] at hp
  exact (analyticAt_resolventSpectralUntwisted_zero m r).congr
    (by filter_upwards [hp] with s hs; by_cases hs0 : s = 0 <;> simp [hs0, hs])

end ResolventKernel

end

end Papers.arxiv_2305_00202
