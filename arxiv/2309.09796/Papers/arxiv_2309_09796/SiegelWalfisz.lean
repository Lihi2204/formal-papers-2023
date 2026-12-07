module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding, Wenguang Zhai, and Lilu Zhao,
   "On a conjecture of Ramírez Alfonsín and Skałba II",
   arXiv:2309.09796 (v2), https://arxiv.org/abs/2309.09796v2.
   Copyright (c) 2023 Yuchen Ding, Wenguang Zhai, and Lilu Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2309_09796.Defs
public import Papers.arxiv_2309_09796.Errata

import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
import PaperLib.NumberTheory.ClassFieldHecke.Linnik.ContourBounds
import PaperLib.NumberTheory.ClassFieldHecke.SiegelQuadratic
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Multiquadratic.Degree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Dirichlet

/-!
# Siegel–Walfisz Theorem and Section 5 Small-`c` Asymptotics (`arXiv:2309.09796v2`)

This module proves (in Lean with standard axioms) the primitive-character zero-free region
combining Weiss's explicit zero-free region and Siegel's ineffective lower bound, deduces the
uniform Siegel–Walfisz theorem for twisted Chebyshev sums and
`Papers.arxiv_2309_09796.apVonMangoldtSum`, and establishes the small-`c` asymptotic formula
 from Section 5 of Yuchen Ding, Wenguang Zhai, and Lilu Zhao, *On a conjecture of
Ramírez Alfonsín and Skałba II* (`arXiv:2309.09796v2`, `main.tex`).

## Main declarations

- **Weiss + Siegel zero-free region**:
  - `Papers.arxiv_2309_09796.exists_primitive_zero_free_siegel`: for every $\eta > 0$, there
    exist $c_{\mathrm{ZFR}}, C_S > 0$ such that every nontrivial zero $\rho$
    ($0 < \mathrm{Re}\,\rho < 1$) of a primitive nonprincipal Dirichlet $L$-function
    $L(s, \chi)$ modulo $f$ satisfies
    $\min(c_{\mathrm{ZFR}} / \log(f (|\mathrm{Im}\,\rho| + 3)), C_S f^{-\eta}) \le
    1 - \mathrm{Re}\,\rho$.
- **Siegel–Walfisz theorems**:
  - `Papers.arxiv_2309_09796.exists_norm_psiTwist_primitive_le_siegelWalfisz`: uniform
    exponential-saving Siegel–Walfisz bound for `Chebyshev.psiTwist χ x` over primitive
    nonprincipal characters modulo $f \le (\log x)^A$.
  - `Papers.arxiv_2309_09796.exists_abs_apVonMangoldtSum_sub_le_siegelWalfisz`: classical
    Siegel–Walfisz theorem for `Papers.arxiv_2309_09796.apVonMangoldtSum x q m`.
- **Section 5 small-`c` estimates (`main.tex` lines 488–500, )**:
  - `Papers.arxiv_2309_09796.sum_coprime_Icc_eq`: exact identity
    $\sum_{1 \le y \le c,\, (y, c) = 1} y = \frac{1}{2} c \varphi(c)$ for $c > 1$.
  - `Papers.arxiv_2309_09796.exists_abs_sum_coprime_apVonMangoldtSum_sub_mul_half_le`:
    Siegel–Walfisz estimate for
    $\sum_{1 \le y \le c,\, (y, c) = 1} \psi(dy; c, dy) - g_{c,d}/2$.
  - `Papers.arxiv_2309_09796.exists_abs_vonMangoldtRepSum_sub_half_le_of_le_log_rpow`:
    repaired small-`c` asymptotic formula  for $\psi_{c,d} - g_{c,d}/2$ when
    $c \le (\log g_{c,d})^A$.

## Source correspondence

- `main.tex`, Section 5 (lines 480–500):
  - Lines 488–493: `sum_coprime_Icc_eq`,
    `exists_abs_sum_coprime_apVonMangoldtSum_sub_mul_half_le`.
  - Lines 494–500:
    `exists_abs_vonMangoldtRepSum_sub_half_le_of_le_log_rpow`.

## Formalization Notes

See `Papers/arxiv_2309_09796/Errata.lean` for the $O((\log g_{c,d})^2)$ correction to the $+ O(1)$
transitions in  (lines 484–486); the small-$(\log g_{c,d})^2$ error is absorbed
into the sub-exponential term in .
-/

@[expose] public section

namespace Papers.arxiv_2309_09796

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction Topology

/-! ### 1. Elementary Log-Exponential Absorption Helpers -/

private lemma rpow_mul_exp_neg_le {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 ≤ s → s ^ B * Real.exp (-a * s) ≤ K := by
  let m : ℕ := ⌈B⌉₊ + 1
  have hm_ge : B ≤ (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil B]
  have hm_pos : (0 : ℝ) < a ^ m := pow_pos ha m
  let K : ℝ := max 1 ((m.factorial : ℝ) / a ^ m)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs ↦ ?_⟩
  rcases le_or_gt s 1 with hs1 | hs1
  · have h1 : s ^ B ≤ 1 := Real.rpow_le_one hs hs1 hB
    have h2 : Real.exp (-a * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc s ^ B * Real.exp (-a * s) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ K := le_max_left _ _
  · have hexp : (a * s) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * s) :=
      Real.pow_div_factorial_le_exp (a * s) (mul_nonneg ha.le hs) m
    have hsm : s ^ m ≤ (m.factorial : ℝ) / a ^ m * Real.exp (a * s) := by
      have hid : s ^ m = ((a * s) ^ m / (m.factorial : ℝ)) * ((m.factorial : ℝ) / a ^ m) := by
        rw [mul_pow]; field_simp
      rw [hid, mul_comm ((m.factorial : ℝ) / a ^ m)]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
    have hpow_le : s ^ B ≤ s ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le hm_ge
    rw [Real.rpow_natCast] at hpow_le
    calc s ^ B * Real.exp (-a * s) ≤ s ^ m * Real.exp (-a * s) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ ≤ ((m.factorial : ℝ) / a ^ m * Real.exp (a * s)) * Real.exp (-a * s) :=
          mul_le_mul_of_nonneg_right hsm (Real.exp_pos _).le
      _ = (m.factorial : ℝ) / a ^ m * (Real.exp (a * s) * Real.exp (-a * s)) := by ring
      _ = (m.factorial : ℝ) / a ^ m := by
          rw [← Real.exp_add, show a * s + -a * s = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ K := le_max_right _ _

private lemma log_rpow_mul_exp_neg_sqrt_le {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      (Real.log x) ^ A * Real.exp (-a * Real.sqrt (Real.log x)) ≤ K := by
  obtain ⟨K, hK_pos, hK⟩ := rpow_mul_exp_neg_le ha (mul_nonneg two_pos.le hA)
  refine ⟨K, hK_pos, fun x hx ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : Real.log x = (Real.sqrt (Real.log x)) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hlog_nn]
  have hpow : (Real.log x) ^ A = (Real.sqrt (Real.log x)) ^ (2 * A) := by
    conv_lhs => rw [hsq]
    rw [← Real.rpow_mul (Real.sqrt_nonneg _)]
  rw [hpow]
  exact hK (Real.sqrt (Real.log x)) (Real.sqrt_nonneg _)

private lemma two_mul_c_sqrt_log_le_log {c x : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 1 / 4)
    (hx : 2 ≤ x) : 2 * c * Real.sqrt (Real.log x) ≤ Real.log x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log x :=
    hlog2.trans (Real.log_le_log zero_lt_two hx)
  rcases le_or_gt (Real.log x) 1 with hle1 | hgt1
  · have hsqrt1 : Real.sqrt (Real.log x) ≤ 1 := Real.sqrt_le_one.mpr hle1
    have h2c : 2 * c * Real.sqrt (Real.log x) ≤ 1 / 2 := by
      nlinarith [Real.sqrt_nonneg (Real.log x)]
    linarith
  · have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      calc Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log x := Real.sqrt_sq (by linarith)
    nlinarith

private lemma log_rpow_le_mul_exp_neg_sqrt {c A : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 1 / 4)
    (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
      (Real.log x) ^ A ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨K, hK_pos, hK⟩ := log_rpow_mul_exp_neg_sqrt_le hc0 hA
  refine ⟨K, hK_pos, fun x hx ↦ ?_⟩
  have hlog_x : 2 * c * Real.sqrt (Real.log x) ≤ Real.log x :=
    two_mul_c_sqrt_log_le_log hc0.le hc4 hx
  have hexp_le : Real.exp (2 * c * Real.sqrt (Real.log x)) ≤ x :=
    (Real.exp_le_exp.mpr hlog_x).trans_eq (Real.exp_log (by linarith))
  have hK_x := hK x (by linarith)
  calc (Real.log x) ^ A
      = ((Real.log x) ^ A * Real.exp (-c * Real.sqrt (Real.log x))) *
          Real.exp (2 * c * Real.sqrt (Real.log x)) *
          Real.exp (-c * Real.sqrt (Real.log x)) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        have hzero : -c * Real.sqrt (Real.log x) +
            (2 * c * Real.sqrt (Real.log x) + -c * Real.sqrt (Real.log x)) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]
    _ ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have hlt : (4 : ℝ) < Real.exp 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (by norm_num) hlt |>.le

private lemma inv_le_div_of_div_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a / b ≤ x) :
    x⁻¹ ≤ b / a := by
  have hx : 0 < x := lt_of_lt_of_le (div_pos ha hb) h
  rw [inv_eq_one_div, div_le_div_iff₀ hx ha]
  calc 1 * a = b * (a / b) := by field_simp
    _ ≤ b * x := mul_le_mul_of_nonneg_left h hb.le

/-! ### 2. Primitive Zero-Free Region Combining Weiss and Siegel -/

private lemma exists_squarefree_radicand_of_isFundamentalDiscr {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1) :
    ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ TauCeti.Multiquadratic.fundamentalDiscriminant d = D := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, hsf⟩ | ⟨h0, hsf, hmod⟩
  · exact ⟨D, hsf, hD1, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hmod⟩
  · obtain ⟨m, rfl⟩ : (4 : ℤ) ∣ D := Int.dvd_of_emod_eq_zero h0
    rw [Int.mul_ediv_cancel_left m (by norm_num)] at hsf hmod
    have hm1 : m ≠ 1 := by rcases hmod with h | h <;> omega
    have hm4 : m % 4 ≠ 1 := by rcases hmod with h | h <;> omega
    exact ⟨m, hsf, hm1, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hm4⟩

private lemma not_isSquare_rat_of_fundamentalDiscriminant {d D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1)
    (hfd : TauCeti.Multiquadratic.fundamentalDiscriminant d = D) :
    ¬ IsSquare ((d : ℤ) : ℚ) := by
  intro ⟨q, hq⟩
  apply hD.not_isSquare_rat hD1
  obtain ⟨c, _, hc⟩ := TauCeti.Multiquadratic.exists_sq_mul_eq_fundamentalDiscriminant d
  rw [← hfd, ← hc]
  exact ⟨(c : ℚ) * q, by push_cast; rw [hq]; ring⟩

private lemma exists_quadratic_field_of_primitive_quadratic {f : ℕ} [NeZero f]
    {χ : DirichletCharacter ℂ f} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hquad : χ.IsQuadratic) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      Module.finrank ℚ F = 2 ∧
      (NumberField.discr F).natAbs = f ∧
      ∀ {β : ℝ}, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        NumberField.Hecke.dedekindZetaCont F (β : ℂ) = 0 := by
  classical
  set D : ℤ := χ.associatedFundamentalDiscr
  have hD_fd : Int.IsFundamentalDiscr D :=
    χ.isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have hD_abs : D.natAbs = f := χ.natAbs_associatedFundamentalDiscr
  have hf3 : 3 ≤ f := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hD1 : D ≠ 1 := fun h ↦ by
    have : D.natAbs = 1 := by rw [h]; decide
    omega
  obtain ⟨d, hsf, _, hfd⟩ := exists_squarefree_radicand_of_isFundamentalDiscr hD_fd hD1
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) :=
    not_isSquare_rat_of_fundamentalDiscriminant hD_fd hD1 hfd
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (by norm_num : 0 < 2)
  have hα_int : IsIntegral ℚ α := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [hα, show (d : ℂ) = algebraMap ℚ ℂ (d : ℚ) by simp]
    exact isIntegral_algebraMap)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let _ : NumberField F :=
    { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hα_int }
  have hF_fin : Module.finrank ℚ F = 2 := by
    let d' : Fin 1 → ℚ := fun _ ↦ (d : ℚ)
    let root : Fin 1 → ℂ := fun _ ↦ α
    have hroot : ∀ i : Fin 1, root i ^ 2 = algebraMap ℚ ℂ (d' i) := fun _ ↦ by
      simpa [root, d'] using hα
    have hindep : ∀ S : Finset (Fin 1), S.Nonempty → ¬ IsSquare (∏ i ∈ S, d' i) := by
      intro S hSne
      have hS : S = {0} := by
        obtain ⟨i, hi⟩ := hSne
        ext j
        have hi0 : i = 0 := Subsingleton.elim i 0
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hi0 hj0
        simp [hi]
      rw [hS, Finset.prod_singleton]
      exact hnsq
    have hrange : Set.range root = ({α} : Set ℂ) := Set.range_const
    have hdeg := TauCeti.Multiquadratic.finrank_adjoin_range hroot hindep
    have heqF : F = IntermediateField.adjoin ℚ (Set.range root) := by
      dsimp [F]; rw [hrange]
    let e : F ≃ₗ[ℚ] IntermediateField.adjoin ℚ (Set.range root) :=
      (IntermediateField.equivOfEq heqF).toLinearEquiv
    rw [e.finrank_eq]
    simpa using hdeg
  have hdiscr : NumberField.discr F = D := by
    have h1 := TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant
      hsf (by simpa using hα : α ^ 2 = algebraMap ℤ ℂ d) hnsq
    exact h1.trans hfd
  have hdiscr_abs : (NumberField.discr F).natAbs = f := by rw [hdiscr, hD_abs]
  have hF_fd : Int.IsFundamentalDiscr (NumberField.discr F) :=
    TauCeti.Multiquadratic.isFundamentalDiscr_discr hF_fin
  have : NeZero (NumberField.discr F).natAbs := hF_fd.neZero_natAbs
  let χF : DirichletCharacter ℂ (NumberField.discr F).natAbs :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (NumberField.discr F) hF_fd
  have hχF_ne : χF ≠ 1 := by
    intro h1
    have hD_eq1 := (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hF_fd).mp h1
    rw [hdiscr] at hD_eq1
    exact hD1 hD_eq1
  have hL_eq : ∀ s : ℂ, χ.LFunction s = χF.LFunction s := by
    have hLHS : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
      fun z _ ↦ (DirichletCharacter.differentiable_LFunction hne).analyticAt z
    have hRHS : AnalyticOnNhd ℂ χF.LFunction Set.univ :=
      fun z _ ↦ (DirichletCharacter.differentiable_LFunction hχF_ne).analyticAt z
    have hagree : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] χF.LFunction := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
      rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
        DirichletCharacter.LFunction_eq_LSeries χF hz]
      refine LSeries_congr (fun {n} _ ↦ ?_) z
      have h1 : χ (n : ZMod f) = (TauCeti.kroneckerSym D (n : ℤ) : ℂ) :=
        χ.apply_natCast_eq_kroneckerSym hprim hquad n
      have h2 : χF (n : ZMod (NumberField.discr F).natAbs) =
          (TauCeti.kroneckerSym (NumberField.discr F) (n : ℤ) : ℂ) := by
        dsimp [χF]
        rw [← Int.cast_natCast (R := ZMod (NumberField.discr F).natAbs) n,
          TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
          TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
      rw [h1, h2, hdiscr]
    intro s
    exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hagree (Set.mem_univ s)
  refine ⟨F, inferInstance, inferInstance, hF_fin, hdiscr_abs, fun {β} hβ0 hβ1 hLβ ↦ ?_⟩
  have hχF_zero : χF.LFunction (β : ℂ) = 0 := by rw [← hL_eq (β : ℂ)]; exact hLβ
  have hfac := NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_mul_LFunction_of_finrank_eq_two
    hF_fin (by simpa using hβ0 : 0 < (β : ℂ).re)
  have hmul0 : NumberField.Hecke.dedekindZetaMulSubOne F (β : ℂ) = 0 := by
    rw [hfac]
    change NumberField.Hecke.dedekindZetaMulSubOne ℚ (β : ℂ) * χF.LFunction (β : ℂ) = 0
    rw [hχF_zero, mul_zero]
  have hβ0C : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hβ1C : (β : ℂ) ≠ 1 := by exact_mod_cast hβ1.ne
  rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hβ0C hβ1C] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hβ1C)

/-- **Primitive-character zero-free lower bound combining Weiss and Siegel**:
for every $\eta > 0$, there exist $c_{\mathrm{ZFR}}, C_S > 0$ such that every nontrivial zero $\rho$
($0 < \mathrm{Re}\,\rho < 1$) of a primitive nonprincipal Dirichlet $L$-function $L(s, \chi)$
modulo $f$ satisfies
$\min(c_{\mathrm{ZFR}} / \log(f (|\mathrm{Im}\,\rho| + 3)), C_S f^{-\eta}) \le
1 - \mathrm{Re}\,\rho$. -/
theorem exists_primitive_zero_free_siegel (η : ℝ) (hη : 0 < η) :
    ∃ c_ZFR C_S : ℝ, 0 < c_ZFR ∧ 0 < C_S ∧
      ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
          min (c_ZFR / Real.log ((f : ℝ) * (|ρ.im| + 3))) (C_S * (f : ℝ) ^ (-η)) ≤ 1 - ρ.re := by
  obtain ⟨c_ZFR, hc_ZFR, _, _, _, hWeiss⟩ :=
    TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.2.2.2.2.2.1
      (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C_S, hC_S, hSiegel⟩ := NumberField.BrauerSiegel.siegel_quadratic_zero_lower_bound hη
  refine ⟨c_ZFR, C_S, hc_ZFR, hC_S, fun f _ χ hprim hne ρ hρ0 hρ1 hLρ ↦ ?_⟩
  have hf : f ≠ 0 := NeZero.ne f
  have hf3 : 3 ≤ f := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  let 𝔪 := TauCeti.GlobalNumberFields.ratModulus f hf
  let ψ : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪 :=
    (TauCeti.GlobalNumberFields.ratDirichletEquiv f hf).symm χ
  have hray_eq : ∀ s : ℂ, TauCeti.LFunctions.rayClassHeckeL ψ s = χ.LFunction s := fun s ↦ by
    rw [TauCeti.LFunctions.rayClassHeckeL_def, ← DirichletCharacter.toPrimitiveRayClassRat_def]
    exact DirichletCharacter.heckeLFunctionC_toPrimitiveRayClassRat (by omega) hprim s
  obtain ⟨exc, hexc_prop, hZFR⟩ := hWeiss ℚ 𝔪
  have hρ_cs : ρ ∈ TauCeti.LFunctions.criticalStrip :=
    (TauCeti.LFunctions.mem_criticalStrip_iff ρ).mpr ⟨hρ0, hρ1⟩
  have hcond_eq : (TauCeti.LFunctions.modulusAnalyticConductor ℚ 𝔪 : ℝ) *
      (|ρ.im| + 3) ^ Module.finrank ℚ ℚ = (f : ℝ) * (|ρ.im| + 3) := by
    rw [TauCeti.LFunctions.modulusAnalyticConductor_ratModulus hf, Module.finrank_self, pow_one]
  by_cases hex : exc = some (ψ, ρ.re) ∧ ρ.im = 0
  · obtain ⟨hreal_ψ, _, _, _, _⟩ := hexc_prop ψ ρ.re hex.1
    have hψ_sq : ψ ^ 2 = 1 := (TauCeti.ClassFieldTheory.isRealGaloisChar_iff ψ).mp hreal_ψ
    have hχ_sq : χ ^ 2 = 1 := by
      have hmap := congrArg (TauCeti.GlobalNumberFields.ratDirichletEquiv f hf) hψ_sq
      simpa [ψ] using hmap
    have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ_sq
    have hρ_real : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [hex.2])
    have hL_real : χ.LFunction (ρ.re : ℂ) = 0 := by rwa [← hρ_real]
    obtain ⟨F, _, _, hF_fin, hF_discr, hF_zero⟩ :=
      exists_quadratic_field_of_primitive_quadratic hprim hne hquad
    have hS := hSiegel F hF_fin hρ0 hρ1 (hF_zero hρ0 hρ1 hL_real)
    rw [hF_discr] at hS
    exact (min_le_right _ _).trans hS
  · have hdisj : exc ≠ some (ψ, ρ.re) ∨ ρ.im ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hex hcon
    have hW := hZFR ψ ρ hρ_cs (by rw [hray_eq]; exact hLρ) hdisj
    rw [hcond_eq] at hW
    exact (min_le_left _ _).trans hW

/-- Reflected zero-free lower bound on `ρ.re` for primitive nonprincipal Dirichlet characters. -/
theorem exists_primitive_zero_free_siegel_re_ge (η : ℝ) (hη : 0 < η) :
    ∃ c_ZFR C_S : ℝ, 0 < c_ZFR ∧ 0 < C_S ∧
      ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        χ.IsPrimitive → χ ≠ 1 →
        ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
          min (c_ZFR / Real.log ((f : ℝ) * (|ρ.im| + 3))) (C_S * (f : ℝ) ^ (-η)) ≤ ρ.re := by
  obtain ⟨c_ZFR, C_S, hc_ZFR, hC_S, hZFR⟩ := exists_primitive_zero_free_siegel η hη
  refine ⟨c_ZFR, C_S, hc_ZFR, hC_S, fun f _ χ hprim hne ρ hρ0 hρ1 hLρ ↦ ?_⟩
  let ρ' : ℂ := 1 - starRingEnd ℂ ρ
  have hLρ' : χ.LFunction ρ' = 0 :=
    DirichletCharacter.LFunction_one_sub_conj_eq_zero hprim hne hLρ hρ0 hρ1
  have hρ'0 : 0 < ρ'.re := by simp [ρ']; linarith
  have hρ'1 : ρ'.re < 1 := by simp [ρ']; linarith
  have him_eq : |ρ'.im| = |ρ.im| := by simp [ρ']
  have h1 := hZFR f χ hprim hne ρ' hρ'0 hρ'1 hLρ'
  have hre_eq : 1 - ρ'.re = ρ.re := by simp [ρ']
  rwa [him_eq, hre_eq] at h1

/-! ### 3. Primitive Twisted Siegel–Walfisz Theorem -/

private lemma sum_biUnion_le_sum_real {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ s.biUnion f, g b) ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have hnn : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := Finset.sum_nonneg fun b _ ↦ hg b
    linarith

private lemma dirichletZeroCount_symm_le {C_cnt : ℝ} (hC_cnt : 0 < C_cnt)
    (hcnt : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ,
        (DirichletCharacter.dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
          C_cnt * Real.log ((q : ℝ) * (|T| + 4)))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 2 ≤ T) :
    (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ)) ≤
      5 * C_cnt * T * Real.log (4 * (q : ℝ) * T) := by
  classical
  let M : ℕ := ⌈T⌉₊ + 1
  let S_idx : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hM_le : (M : ℝ) ≤ T + 2 := by
    have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp [M]; push_cast; linarith
  have hsub : DirichletCharacter.dirichletZeroFinset χ (-T) T ⊆
      S_idx.biUnion (fun k : ℤ ↦
        DirichletCharacter.dirichletZeroFinset χ ((k : ℝ) - 1) ((k : ℝ) + 1)) := by
    intro ρ hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
    let k : ℤ := ⌊ρ.im⌋
    have hk_le : (k : ℝ) ≤ ρ.im := Int.floor_le ρ.im
    have hk_lt : ρ.im < (k : ℝ) + 1 := Int.lt_floor_add_one ρ.im
    have hk_mem : k ∈ S_idx := by
      rw [Finset.mem_Icc]
      have hMT : T ≤ (M : ℝ) := by
        have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
        dsimp [M]; push_cast; linarith
      constructor
      · have h1' : ((-(M : ℤ) : ℤ) : ℝ) ≤ ρ.im := by push_cast; linarith
        exact Int.le_floor.mpr h1'
      · have h2' : (k : ℝ) ≤ (M : ℝ) := hk_le.trans (hhi.trans hMT)
        exact_mod_cast h2'
    refine Finset.mem_biUnion.mpr ⟨k, hk_mem,
      (DirichletCharacter.mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, by linarith, hk_lt.le⟩⟩
  have hq3 : (3 : ℝ) ≤ q := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hterm : ∀ k ∈ S_idx,
      (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ ((k : ℝ) - 1) ((k : ℝ) + 1),
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ)) ≤
        C_cnt * Real.log (4 * (q : ℝ) * T) := by
    intro k hk
    have hk_abs : |(k : ℝ)| ≤ (M : ℝ) := by
      rw [Finset.mem_Icc] at hk
      exact abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hband := hcnt χ hprim hne (k : ℝ)
    rw [DirichletCharacter.dirichletZeroCount_def] at hband
    push_cast at hband
    have hlog_le : Real.log ((q : ℝ) * (|(k : ℝ)| + 4)) ≤ Real.log (4 * (q : ℝ) * T) := by
      refine Real.log_le_log (by positivity) ?_
      have h4 : |(k : ℝ)| + 4 ≤ 4 * T := by linarith
      calc (q : ℝ) * (|(k : ℝ)| + 4) ≤ (q : ℝ) * (4 * T) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 4 * (q : ℝ) * T := by ring
    exact hband.trans (mul_le_mul_of_nonneg_left hlog_le hC_cnt.le)
  have hcard : (S_idx.card : ℝ) ≤ 5 * T := by
    have hc_int : (S_idx.card : ℤ) = 2 * (M : ℤ) + 1 := by
      dsimp [S_idx]
      rw [Int.card_Icc]
      have hle : -(M : ℤ) ≤ (M : ℤ) + 1 := by omega
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hc_real : (S_idx.card : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hc_int
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * (q : ℝ) * T) :=
    Real.log_nonneg (by nlinarith)
  calc ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ)
      ≤ ∑ ρ ∈ S_idx.biUnion (fun k : ℤ ↦
            DirichletCharacter.dirichletZeroFinset χ ((k : ℝ) - 1) ((k : ℝ) + 1)),
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    _ ≤ ∑ k ∈ S_idx, ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ ((k : ℝ) - 1) ((k : ℝ) + 1),
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) :=
        sum_biUnion_le_sum_real S_idx _ (fun _ ↦ Nat.cast_nonneg _)
    _ ≤ ∑ _k ∈ S_idx, (C_cnt * Real.log (4 * (q : ℝ) * T)) := Finset.sum_le_sum hterm
    _ = (S_idx.card : ℝ) * (C_cnt * Real.log (4 * (q : ℝ) * T)) := by simp
    _ ≤ (5 * T) * (C_cnt * Real.log (4 * (q : ℝ) * T)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 5 * C_cnt * T * Real.log (4 * (q : ℝ) * T) := by ring

private lemma norm_psiTwist_primitive_le_of_large
    {A η c_ZFR C_S C_exp C_cnt c₀ c₂ c K₁ K₂ K₃ : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hc_ZFR : 0 < c_ZFR) (hC_S : 0 < C_S)
    (hC_exp : 0 < C_exp) (hC_cnt : 0 < C_cnt)
    (hc₀_pos : 0 < c₀) (hc₀_ZFR : c₀ ≤ c_ZFR / 2) (hc₀_CS : c₀ ≤ C_S)
    (hc₂_pos : 0 < c₂) (hc₂_4 : c₂ ≤ 1 / 4) (hc₂_c₀ : 4 * c₂ ≤ c₀)
    (hc_pos : 0 < c) (hc_c₂ : 2 * c ≤ c₂)
    (hAη : A * η ≤ 1 / 4)
    (hZFR : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      χ.IsPrimitive → χ ≠ 1 → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        min (c_ZFR / Real.log ((f : ℝ) * (|ρ.im| + 3))) (C_S * (f : ℝ) ^ (-η)) ≤ 1 - ρ.re)
    (hexp : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T → T ≤ x →
        ‖Chebyshev.psiTwist χ x +
          ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          C_exp * (Real.log x + Real.log (q : ℝ) +
            ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
              (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
            x / T * (Real.log ((q : ℝ) * x)) ^ 2))
    (hcnt : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ,
        (DirichletCharacter.dirichletZeroCount χ (T - 1) (T + 1) : ℝ) ≤
          C_cnt * Real.log ((q : ℝ) * (|T| + 4)))
    (hK₂ : 0 < K₂)
    (hK₁_bd : ∀ x : ℝ, 2 ≤ x →
      (Real.log x) ^ (1 : ℝ) ≤ K₁ * x * Real.exp (-c * Real.sqrt (Real.log x)))
    (hK₂_bd : ∀ x : ℝ, 1 ≤ x →
      (Real.log x) ^ (2 : ℝ) * Real.exp (-(c₂ / 2) * Real.sqrt (Real.log x)) ≤ K₂)
    (hK₃_bd : ∀ x : ℝ, 1 ≤ x →
      (Real.log x) ^ (1 : ℝ) * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) ≤ K₃)
    {x : ℝ} {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}
    (hx2 : 2 ≤ x) (hf_le : (f : ℝ) ≤ (Real.log x) ^ A) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hu16 : 16 ≤ Real.log x) (hc₂_u : (1 / c₂) ^ 2 ≤ Real.log x)
    (hu_A : (2 + 4 * A) ^ 4 ≤ Real.log x) :
    ‖Chebyshev.psiTwist χ x‖ ≤
      (C_exp * (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂) +
        10 * C_cnt * (1 + 1 / c₀) * K₃) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  let u : ℝ := Real.log x
  let s : ℝ := Real.sqrt u
  let T : ℝ := Real.exp (c₂ * s)
  have hu1 : 1 ≤ u := by linarith
  have hs4 : 4 ≤ s := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hu16
  have hs_pos : 0 < s := by linarith
  have hss : s * s = u := Real.mul_self_sqrt (by linarith)
  have h2s_le_u : 2 * s ≤ u := by
    calc 2 * s ≤ 4 * s := by linarith
      _ ≤ s * s := mul_le_mul_of_nonneg_right hs4 hs_pos.le
      _ = u := hss
  have hT2 : 2 ≤ T := by
    have hc₂_s : 1 / c₂ ≤ s := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / c₂)]
      exact Real.sqrt_le_sqrt hc₂_u
    have h1_cs : 1 ≤ c₂ * s := by rwa [div_le_iff₀ hc₂_pos, mul_comm] at hc₂_s
    have hlog2 : Real.log 2 ≤ c₂ * s := by linarith [Real.log_two_lt_d9]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
      _ ≤ Real.exp (c₂ * s) := Real.exp_le_exp.mpr hlog2
  have hT_pos : 0 < T := Real.exp_pos _
  have hTx : T ≤ x := by
    have hc₂s : c₂ * s ≤ u := by
      calc c₂ * s ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
        _ ≤ u := by linarith
    calc T = Real.exp (c₂ * s) := rfl
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hc₂s
      _ = x := Real.exp_log hx_pos
  have hf3 : (3 : ℝ) ≤ (f : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hf_pos : (0 : ℝ) < (f : ℝ) := by linarith
  have hlog4_f_T : Real.log (4 * (f : ℝ) * T) ≤ 2 * s := by
    have hu_14 : 2 + 4 * A ≤ u ^ (1 / 4 : ℝ) := by
      have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by linarith)
    have h14_pos : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hsq_14 : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = s := by
      dsimp [s]
      rw [← Real.rpow_add (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
    have hlog_u : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
      have hexp := Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log u)
      rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)] at hexp
      linarith
    have hlog_f : Real.log (f : ℝ) ≤ A * Real.log u := by
      have h1 := Real.log_le_log hf_pos hf_le
      rwa [Real.log_rpow (by linarith)] at h1
    have hlog_prod : Real.log (4 * (f : ℝ) * T) =
        Real.log 4 + Real.log (f : ℝ) + c₂ * s := by
      rw [Real.log_mul (by positivity) hT_pos.ne',
        Real.log_mul (by norm_num) hf_pos.ne', Real.log_exp]
    have hkey : Real.log 4 + A * Real.log u ≤ s := by
      have h1 : Real.log 4 ≤ 2 * u ^ (1 / 4 : ℝ) := by
        have := log_four_le_two; linarith
      have h2 : A * Real.log u ≤ A * (4 * u ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_u hA.le
      calc Real.log 4 + A * Real.log u
          ≤ 2 * u ^ (1 / 4 : ℝ) + A * (4 * u ^ (1 / 4 : ℝ)) := add_le_add h1 h2
        _ = (2 + 4 * A) * u ^ (1 / 4 : ℝ) := by ring
        _ ≤ u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hu_14 (Real.rpow_nonneg (by linarith) _)
        _ = s := hsq_14
    have hc₂s : c₂ * s ≤ s := mul_le_of_le_one_left hs_pos.le (by linarith)
    rw [hlog_prod]
    linarith
  have hlog_f_le : Real.log (f : ℝ) ≤ u := by
    have hle_prod : (f : ℝ) ≤ 4 * (f : ℝ) * T := by
      calc (f : ℝ) ≤ 4 * (f : ℝ) := by linarith
        _ ≤ (4 * (f : ℝ)) * T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h1 : Real.log (f : ℝ) ≤ Real.log (4 * (f : ℝ) * T) :=
      Real.log_le_log hf_pos hle_prod
    linarith
  have hf_pow_eta : c₀ / s ≤ C_S * (f : ℝ) ^ (-η) := by
    have h1 : u ^ (-(1 / 4 : ℝ)) ≤ (f : ℝ) ^ (-η) := by
      calc u ^ (-(1 / 4 : ℝ)) ≤ u ^ (-(A * η)) :=
            Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        _ = (u ^ A) ^ (-η) := by
            rw [← Real.rpow_mul (by linarith)]; congr 1; ring
        _ ≤ (f : ℝ) ^ (-η) :=
            Real.rpow_le_rpow_of_nonpos hf_pos hf_le (neg_nonpos.mpr hη.le)
    have h2 : s⁻¹ ≤ u ^ (-(1 / 4 : ℝ)) := by
      have hsqrt : s⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
        dsimp [s]; rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith)]
      rw [hsqrt]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hs_inv_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr hs_pos.le
    calc c₀ / s = c₀ * s⁻¹ := div_eq_mul_inv _ _
      _ ≤ C_S * u ^ (-(1 / 4 : ℝ)) := mul_le_mul hc₀_CS h2 hs_inv_nn hC_S.le
      _ ≤ C_S * (f : ℝ) ^ (-η) := mul_le_mul_of_nonneg_left h1 hC_S.le
  have hzero_re_bd : ∀ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
      c₀ / s ≤ 1 - ρ.re ∧ c₀ / s ≤ ρ.re := by
    intro ρ hρ
    obtain ⟨hLρ, hρ0, hρ1, hlo, hhi⟩ :=
      (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
    have him_T : |ρ.im| ≤ T := abs_le.mpr ⟨hlo, hhi⟩
    have him3_ge : 3 ≤ |ρ.im| + 3 := by linarith [abs_nonneg ρ.im]
    have him3_le : |ρ.im| + 3 ≤ 4 * T := by linarith
    have hprod_ge : (9 : ℝ) ≤ (f : ℝ) * (|ρ.im| + 3) := by
      calc (9 : ℝ) = 3 * 3 := by norm_num
        _ ≤ (f : ℝ) * (|ρ.im| + 3) := mul_le_mul hf3 him3_ge (by norm_num) hf_pos.le
    have hlog_im_pos : 0 < Real.log ((f : ℝ) * (|ρ.im| + 3)) :=
      Real.log_pos (by linarith)
    have hlog_im_le : Real.log ((f : ℝ) * (|ρ.im| + 3)) ≤ 2 * s := by
      have hmul_le : (f : ℝ) * (|ρ.im| + 3) ≤ 4 * (f : ℝ) * T := by
        calc (f : ℝ) * (|ρ.im| + 3) ≤ (f : ℝ) * (4 * T) :=
              mul_le_mul_of_nonneg_left him3_le hf_pos.le
          _ = 4 * (f : ℝ) * T := by ring
      exact (Real.log_le_log (by linarith) hmul_le).trans hlog4_f_T
    have hcZFR : c₀ / s ≤ c_ZFR / Real.log ((f : ℝ) * (|ρ.im| + 3)) := by
      calc c₀ / s ≤ (c_ZFR / 2) / s := div_le_div_of_nonneg_right hc₀_ZFR hs_pos.le
        _ = c_ZFR / (2 * s) := by ring
        _ ≤ c_ZFR / Real.log ((f : ℝ) * (|ρ.im| + 3)) :=
            div_le_div_of_nonneg_left hc_ZFR.le hlog_im_pos hlog_im_le
    have h1 := hZFR f χ hprim hne ρ hρ0 hρ1 hLρ
    let ρ' : ℂ := 1 - starRingEnd ℂ ρ
    have hLρ' : χ.LFunction ρ' = 0 :=
      DirichletCharacter.LFunction_one_sub_conj_eq_zero hprim hne hLρ hρ0 hρ1
    have hρ'0 : 0 < ρ'.re := by simp [ρ']; linarith
    have hρ'1 : ρ'.re < 1 := by simp [ρ']; linarith
    have him_eq : |ρ'.im| = |ρ.im| := by simp [ρ']
    have h2 := hZFR f χ hprim hne ρ' hρ'0 hρ'1 hLρ'
    rw [him_eq, show (1 - ρ'.re) = ρ.re by simp [ρ']] at h2
    exact ⟨(le_min hcZFR hf_pow_eta).trans h1, (le_min hcZFR hf_pow_eta).trans h2⟩
  have hexp_main := hexp f χ hprim hne x T hx2 hT2 hTx
  have htri : ‖Chebyshev.psiTwist χ x‖ ≤
      ‖Chebyshev.psiTwist χ x +
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ +
      ‖∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ := by
    have h := norm_sub_le
      (Chebyshev.psiTwist χ x +
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
      (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
    simpa using h
  have hunit_sum :
      ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
        (2 * C_cnt / c₀) * u := by
    have hsub_T : DirichletCharacter.dirichletZeroFinset χ (-1) 1 ⊆
        DirichletCharacter.dirichletZeroFinset χ (-T) T := by
      intro ρ hρ
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
      exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, by linarith, by linarith⟩
    have hterm_bd : ∀ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ ≤
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) * (s / c₀) := fun ρ hρ ↦ by
      have hre_bd := (hzero_re_bd ρ (hsub_T hρ)).2
      have hinv := inv_le_div_of_div_le hc₀_pos hs_pos (hre_bd.trans (Complex.re_le_norm ρ))
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    have hcnt1 := hcnt χ hprim hne 0
    rw [zero_sub, zero_add, DirichletCharacter.dirichletZeroCount_def] at hcnt1
    have hlog_4f : Real.log ((f : ℝ) * (|(0 : ℝ)| + 4)) ≤ 2 * s := by
      have hmul_le : (f : ℝ) * (|(0 : ℝ)| + 4) ≤ 4 * (f : ℝ) * T := by
        simp only [abs_zero, zero_add]
        calc (f : ℝ) * 4 ≤ (f : ℝ) * 4 * T := le_mul_of_one_le_right (by positivity) (by linarith)
          _ = 4 * (f : ℝ) * T := by ring
      exact (Real.log_le_log (by positivity) hmul_le).trans hlog4_f_T
    calc ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) * (s / c₀) :=
          Finset.sum_le_sum hterm_bd
      _ = (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ)) * (s / c₀) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C_cnt * Real.log ((f : ℝ) * (|(0 : ℝ)| + 4))) * (s / c₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hs_pos.le hc₀_pos.le)
          exact_mod_cast hcnt1
      _ ≤ (C_cnt * (2 * s)) * (s / c₀) := by gcongr
      _ = (2 * C_cnt / c₀) * u := by rw [← hss]; ring
  have hrem_bd :
      C_exp * (Real.log x + Real.log (f : ℝ) +
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
        x / T * (Real.log ((f : ℝ) * x)) ^ 2) ≤
        (C_exp * (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂)) *
          x * Real.exp (-c * s) := by
    have hu_exp : u ≤ K₁ * x * Real.exp (-c * s) := by
      simpa [u, s, Real.rpow_one] using hK₁_bd x hx2
    have hperron : x / T * (Real.log ((f : ℝ) * x)) ^ 2 ≤
        4 * K₂ * x * Real.exp (-c * s) := by
      have hlog_fx : Real.log ((f : ℝ) * x) ≤ 2 * u := by
        rw [Real.log_mul hf_pos.ne' hx_pos.ne']; linarith
      have hsq_fx : (Real.log ((f : ℝ) * x)) ^ 2 ≤ 4 * u ^ 2 := by
        have hnn : 0 ≤ Real.log ((f : ℝ) * x) :=
          Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
        have h1 : (Real.log ((f : ℝ) * x)) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ hnn hlog_fx 2
        linarith
      have hK₂_x : u ^ 2 * Real.exp (-(c₂ / 2) * s) ≤ K₂ := by
        simpa [u, s, Real.rpow_natCast] using hK₂_bd x (by linarith)
      have hexp_split : Real.exp (-(c₂ * s)) =
          Real.exp (-(c₂ / 2) * s) * Real.exp (-(c₂ / 2) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_c : Real.exp (-(c₂ / 2) * s) ≤ Real.exp (-c * s) :=
        Real.exp_le_exp.mpr (by
          have : c * s ≤ (c₂ / 2) * s := mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
          linarith)
      calc x / T * (Real.log ((f : ℝ) * x)) ^ 2
          ≤ x / T * (4 * u ^ 2) := by gcongr
        _ = 4 * x * (u ^ 2 * Real.exp (-(c₂ / 2) * s)) * Real.exp (-(c₂ / 2) * s) := by
            dsimp [T]; rw [div_eq_mul_inv, ← Real.exp_neg, hexp_split]; ring
        _ ≤ 4 * x * K₂ * Real.exp (-c * s) := by gcongr
        _ = 4 * K₂ * x * Real.exp (-c * s) := by ring
    have hsum_inner : Real.log x + Real.log (f : ℝ) +
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
        x / T * (Real.log ((f : ℝ) * x)) ^ 2 ≤
        (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂) * x * Real.exp (-c * s) := by
      calc Real.log x + Real.log (f : ℝ) +
            ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-1) 1,
              (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
            x / T * (Real.log ((f : ℝ) * x)) ^ 2
          ≤ u + u + (2 * C_cnt / c₀) * u + 4 * K₂ * x * Real.exp (-c * s) := by gcongr
        _ = (2 + 2 * C_cnt / c₀) * u + 4 * K₂ * x * Real.exp (-c * s) := by ring
        _ ≤ (2 + 2 * C_cnt / c₀) * (K₁ * x * Real.exp (-c * s)) +
              4 * K₂ * x * Real.exp (-c * s) := by gcongr
        _ = (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂) * x * Real.exp (-c * s) := by ring
    calc C_exp * _ ≤ C_exp * ((2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂) *
            x * Real.exp (-c * s)) := mul_le_mul_of_nonneg_left hsum_inner hC_exp.le
      _ = (C_exp * (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂)) *
            x * Real.exp (-c * s) := by ring
  have hzero_sum_bd :
      ‖∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        (10 * C_cnt * (1 + 1 / c₀) * K₃) * x * Real.exp (-c * s) := by
    have hterm_bd : ∀ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
        ‖(DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) *
            ((1 + 1 / c₀) * s * x * Real.exp (-c₀ * s)) := fun ρ hρ ↦ by
      have hre := (hzero_re_bd ρ hρ).1
      have hre_lo := (hzero_re_bd ρ hρ).2
      have hinv_le : ‖ρ‖⁻¹ ≤ (1 + 1 / c₀) * s := by
        have h1 := inv_le_div_of_div_le hc₀_pos hs_pos (hre_lo.trans (Complex.re_le_norm ρ))
        have h2 : s / c₀ = (1 / c₀) * s := by ring
        linarith
      have hxr : x ^ ρ.re ≤ x * Real.exp (-c₀ * s) := by
        have hsplit : x ^ ρ.re = x * x ^ (ρ.re - 1) := by
          conv_lhs => rw [show ρ.re = 1 + (ρ.re - 1) by ring]
          rw [Real.rpow_add hx_pos, Real.rpow_one]
        have hexp_re : x ^ (ρ.re - 1) ≤ Real.exp (-c₀ * s) := by
          rw [Real.rpow_def_of_pos hx_pos]
          refine Real.exp_le_exp.mpr ?_
          have hdiv : u * (ρ.re - 1) ≤ u * (-(c₀ / s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have hid : u * (-(c₀ / s)) = -c₀ * s := by
            calc u * (-(c₀ / s)) = (s * s) * (-(c₀ / s)) := by rw [hss]
              _ = -c₀ * s := by field_simp [hs_pos.ne']
          linarith
        rw [hsplit]; exact mul_le_mul_of_nonneg_left hexp_re hx_pos.le
      rw [norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, div_eq_mul_inv]
      calc (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) * (x ^ ρ.re * ‖ρ‖⁻¹)
          ≤ (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) *
              ((x * Real.exp (-c₀ * s)) * ((1 + 1 / c₀) * s)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hxr hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              (Nat.cast_nonneg _)
        _ = (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) *
              ((1 + 1 / c₀) * s * x * Real.exp (-c₀ * s)) := by ring
    have hcntT := dirichletZeroCount_symm_le hC_cnt hcnt χ hprim hne hT2
    have hK₃_x : u * Real.exp (-(c₀ / 4) * s) ≤ K₃ := by
      simpa [u, s, Real.rpow_one] using hK₃_bd x (by linarith)
    have hexp_cmp : Real.exp (c₂ * s) * Real.exp (-c₀ * s) ≤
        Real.exp (-(c₀ / 4) * s) * Real.exp (-c * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : c₂ * s ≤ (c₀ / 4) * s := mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
      have h2 : c * s ≤ (c₀ / 2) * s := mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
      linarith
    calc ‖∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
        ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
            ‖(DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) *
              ((1 + 1 / c₀) * s * x * Real.exp (-c₀ * s)) :=
          Finset.sum_le_sum hterm_bd
      _ = (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T) T,
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ)) *
            ((1 + 1 / c₀) * s * x * Real.exp (-c₀ * s)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (5 * C_cnt * T * Real.log (4 * (f : ℝ) * T)) *
            ((1 + 1 / c₀) * s * x * Real.exp (-c₀ * s)) :=
          mul_le_mul_of_nonneg_right hcntT (by positivity)
      _ ≤ (5 * C_cnt * Real.exp (c₂ * s) * (2 * s)) *
            ((1 + 1 / c₀) * s * x * Real.exp (-c₀ * s)) := by gcongr
      _ = 10 * C_cnt * (1 + 1 / c₀) * x * u *
            (Real.exp (c₂ * s) * Real.exp (-c₀ * s)) := by rw [← hss]; ring
      _ ≤ 10 * C_cnt * (1 + 1 / c₀) * x * u *
            (Real.exp (-(c₀ / 4) * s) * Real.exp (-c * s)) := by gcongr
      _ = 10 * C_cnt * (1 + 1 / c₀) * (u * Real.exp (-(c₀ / 4) * s)) * x * Real.exp (-c * s) := by
          ring
      _ ≤ (10 * C_cnt * (1 + 1 / c₀) * K₃) * x * Real.exp (-c * s) := by
          calc _ ≤ 10 * C_cnt * (1 + 1 / c₀) * K₃ * x * Real.exp (-c * s) := by gcongr
            _ = _ := by ring
  calc ‖Chebyshev.psiTwist χ x‖
      ≤ (C_exp * (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂)) * x * Real.exp (-c * s) +
          (10 * C_cnt * (1 + 1 / c₀) * K₃) * x * Real.exp (-c * s) :=
        htri.trans (add_le_add (hexp_main.trans hrem_bd) hzero_sum_bd)
    _ = (C_exp * (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂) +
          10 * C_cnt * (1 + 1 / c₀) * K₃) * x * Real.exp (-c * s) := by ring

/-- **Uniform exponential-saving Siegel–Walfisz bound for primitive characters**:
for every $A > 0$, there exist constants $c, C > 0$ such that for all $x \ge 2$ and all primitive
nonprincipal Dirichlet characters $\chi$ of modulus $f \le (\log x)^A$,
$\|\psi(x, \chi)\| \le C x \exp(-c \sqrt{\log x})$. -/
theorem exists_norm_psiTwist_primitive_le_siegelWalfisz (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : ℝ) (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ x → (f : ℝ) ≤ (Real.log x) ^ A → χ.IsPrimitive → χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  let η : ℝ := 1 / (4 * max A 1)
  have hη : 0 < η := by positivity
  obtain ⟨c_ZFR, C_S, hc_ZFR, hC_S, hZFR⟩ := exists_primitive_zero_free_siegel η hη
  obtain ⟨C_exp, hC_exp, hexp⟩ := DirichletCharacter.exists_psiTwist_truncated_explicit_formula
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  let c₀ : ℝ := min (c_ZFR / 2) C_S
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) hC_S
  let c₂ : ℝ := min (c₀ / 4) (1 / 4)
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (by norm_num)
  let c : ℝ := min (c₂ / 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let u₀ : ℝ := max 16 (max ((1 / c₂) ^ 2) ((2 + 4 * A) ^ 4))
  obtain ⟨K₁, _, hK₁_bd⟩ := log_rpow_le_mul_exp_neg_sqrt hc_pos (min_le_right _ _) zero_le_one
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := log_rpow_mul_exp_neg_sqrt_le (by positivity : 0 < c₂ / 2)
    (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨K₃, _, hK₃_bd⟩ := log_rpow_mul_exp_neg_sqrt_le (by positivity : 0 < c₀ / 4) zero_le_one
  let C_small : ℝ := 6 * Real.exp (c * Real.sqrt u₀)
  let C_big : ℝ :=
    C_exp * (2 * K₁ + (2 * C_cnt / c₀) * K₁ + 4 * K₂) + 10 * C_cnt * (1 + 1 / c₀) * K₃
  refine ⟨c, max C_small C_big, hc_pos, lt_max_of_lt_left (by positivity),
    fun x f _ χ hx2 hf_le hprim hne ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  by_cases hsmall : Real.log x ≤ u₀
  · have htriv : ‖Chebyshev.psiTwist χ x‖ ≤ 6 * x := by
      rw [Chebyshev.psiTwist_def]
      have h1 : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * χ n‖ ≤
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
      have h2 : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
        Chebyshev.psi_le_const_mul_self hx_pos.le
      have hlog4 : Real.log 4 + 4 ≤ 6 := by linarith [log_four_le_two]
      rw [Chebyshev.psi] at h2
      nlinarith
    have hexp_ge : 1 ≤ Real.exp (c * Real.sqrt u₀) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc ‖Chebyshev.psiTwist χ x‖ ≤ 6 * x := htriv
      _ ≤ (6 * x) * (Real.exp (c * Real.sqrt u₀) *
            Real.exp (-c * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-c * Real.sqrt (Real.log x)) := by dsimp [C_small]; ring
      _ ≤ max C_small C_big * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hAη : A * η ≤ 1 / 4 := by
      dsimp [η]; rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith [le_max_left A 1]
    have hc₂_c₀ : 4 * c₂ ≤ c₀ := by have : c₂ ≤ c₀ / 4 := min_le_left _ _; linarith
    have hc_c₂ : 2 * c ≤ c₂ := by have : c ≤ c₂ / 2 := min_le_left _ _; linarith
    have hbig := norm_psiTwist_primitive_le_of_large hA hη hc_ZFR hC_S hC_exp hC_cnt hc₀_pos
      (min_le_left _ _) (min_le_right _ _) hc₂_pos (min_le_right _ _) hc₂_c₀ hc_pos
      hc_c₂ hAη hZFR hexp hcnt hK₂ hK₁_bd hK₂_bd
      hK₃_bd hx2 hf_le hprim hne ((le_max_left _ _).trans hsmall.le)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hsmall.le)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hsmall.le)
    exact hbig.trans (by gcongr; exact le_max_right _ _)

/-! ### 4. Classical Siegel–Walfisz Theorem for `apVonMangoldtSum` -/

private lemma norm_psiTwist_one_sub_psi_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 2 ≤ x) :
    ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ ≤
      2 * Real.log q * Real.log x := by
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hdiff : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ) =
      -((∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n : ℝ) : ℂ) := by
    rw [Chebyshev.psiTwist_def, Chebyshev.psi, Complex.ofReal_sum, hIoc, ← Finset.sum_sub_distrib,
      Finset.sum_filter, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : Nat.Coprime n q
    · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      simp [hcop, MulChar.one_apply hu]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      simp [hcop, MulChar.map_nonunit _ hnu]
  rw [hdiff, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
  have h1 := sum_Icc_vonMangoldt_not_coprime_le hq N
  have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hN1) hN_le
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  exact h1.trans (mul_le_mul_of_nonneg_left hlogN (by positivity))

/-- **Classical Siegel–Walfisz theorem for `Papers.arxiv_2309_09796.apVonMangoldtSum`**:
for every $A > 0$, there exist constants $c, C > 0$ such that for all $x \ge 2$,
$1 \le q \le (\log x)^A$, and $\gcd(m, q) = 1$,
$|\psi(x; q, m) - x / \varphi(q)| \le C x \exp(-c \sqrt{\log x})$. -/
theorem exists_abs_apVonMangoldtSum_sub_le_siegelWalfisz (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : ℝ) (q : ℕ) (m : ℤ),
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A → IsCoprime m (q : ℤ) →
        |apVonMangoldtSum x q m - x / (q.totient : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨c₁, C₁, hc₁, hC₁, hprim_sw⟩ := exists_norm_psiTwist_primitive_le_siegelWalfisz A hA
  obtain ⟨c₂, C₂, hc₂, hC₂, hPNT⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  let c : ℝ := min c₁ (min c₂ (1 / 4))
  have hc_pos : 0 < c := lt_min hc₁ (lt_min hc₂ (by norm_num))
  have hc_4 : c ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := log_rpow_le_mul_exp_neg_sqrt hc_pos hc_4 (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨c, C₁ + C₂ + 4 * A * K₂, hc_pos, by positivity, fun x q m hx2 hq1 hq_le hm_cop ↦ ?_⟩
  let _ : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (m : ZMod q) :=
    (ZMod.isUnit_intCast_iff_isCoprime m q).mpr (isCoprime_comm.mp hm_cop)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogq_le : Real.log (q : ℝ) ≤ A * Real.log x := by
    have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have h1 : Real.log (q : ℝ) ≤ A * Real.log (Real.log x) := by
      have h := Real.log_le_log (by positivity) hq_le; rwa [Real.log_rpow hlogx_pos] at h
    have h2 : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hA.le)
  have hdefect : 2 * Real.log (q : ℝ) * Real.log x ≤
      2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have h2 : (Real.log x) ^ 2 ≤ K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      simpa [Real.rpow_natCast] using hK₂_bd x hx2
    calc 2 * Real.log (q : ℝ) * Real.log x ≤ 2 * A * (Real.log x) ^ 2 := by nlinarith
      _ ≤ 2 * A * (K₂ * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have horth := Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha_unit x
  let a : ZMod q := (m : ZMod q)
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (· ≠ 1)
  have hsplit : (∑ χ : DirichletCharacter ℂ q, star (χ a) * Chebyshev.psiTwist χ x) =
      Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x +
        ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply ha_unit, star_one, one_mul]
    congr 1; refine Finset.sum_congr (by ext χ; simp [nonprinc]) fun _ _ ↦ rfl
  have hdiff_c : ((apVonMangoldtSum x q m - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ((Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)) +
          ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x) := by
    rw [apVonMangoldtSum_eq_psiMod, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      horth, hsplit]
    have htot_ne : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    field_simp [htot_ne]; ring
  have hexp_c1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₁ := min_le_left _ _; nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hexp_c2 : Real.exp (-c₂ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [Real.sqrt_nonneg (Real.log x)])
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
  have hcard_le : (nonprinc.card : ℝ) ≤ q.totient := by
    have h1 : nonprinc.card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast h1.trans_eq h2
  have hnonprinc_term : ∀ χ ∈ nonprinc,
      ‖star (χ a) * Chebyshev.psiTwist χ x‖ ≤
        (C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    intro χ hχ
    have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let χ₀ := χ.primitiveCharacter
    have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ_ne (by
      rw [← χ.changeLevel_primitiveCharacter, show χ.primitiveCharacter = 1 from h1,
        DirichletCharacter.changeLevel_one])
    have hcond_le : (χ.conductor : ℝ) ≤ (Real.log x) ^ A :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) χ.conductor_dvd_level)).trans hq_le
    have hprim_bd' : ‖Chebyshev.psiTwist χ₀ x‖ ≤
        C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
      (hprim_sw x χ.conductor χ₀ hx2 hcond_le χ.primitiveCharacter_isPrimitive hχ₀_ne).trans
        (mul_le_mul_of_nonneg_left hexp_c1 (by positivity))
    have hred_bd' : ‖Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ₀ x‖ ≤
        2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
      (Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ hx2).trans hdefect
    have hpsi_bd : ‖Chebyshev.psiTwist χ x‖ ≤
        (C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have htri := norm_add_le (Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ₀ x)
        (Chebyshev.psiTwist χ₀ x)
      rw [sub_add_cancel] at htri; linarith
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans hpsi_bd
  have hnorm_diff : |apVonMangoldtSum x q m - Chebyshev.psi x / (q.totient : ℝ)| ≤
      (C₁ + 4 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hn := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hn
    rw [hn]
    have h1_bd : ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ ≤
        2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
      (norm_psiTwist_one_sub_psi_le hq1 hx2).trans hdefect
    have h2_bd : ‖∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖ ≤
        (q.totient : ℝ) * ((C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x))) := by
      calc ‖∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖
          ≤ ∑ χ ∈ nonprinc, ‖star (χ a) * Chebyshev.psiTwist χ x‖ := norm_sum_le _ _
        _ ≤ ∑ _χ ∈ nonprinc, ((C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            Finset.sum_le_sum hnonprinc_term
        _ = (nonprinc.card : ℝ) *
              ((C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x))) := by simp
        _ ≤ (q.totient : ℝ) * ((C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have htot_inv_le : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htot1
    calc (q.totient : ℝ)⁻¹ *
          ‖(Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)) +
            ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖
        ≤ (q.totient : ℝ)⁻¹ *
            (‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ +
              ‖∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (q.totient : ℝ)⁻¹ *
            (2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) +
              (q.totient : ℝ) * ((C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_bd h2_bd) (by positivity)
      _ = (q.totient : ℝ)⁻¹ * (2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x))) +
            (C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          field_simp [htot_pos.ne']
      _ ≤ 1 * (2 * A * K₂ * x * Real.exp (-c * Real.sqrt (Real.log x))) +
            (C₁ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          gcongr
      _ = (C₁ + 4 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have hpnt_div : |Chebyshev.psi x / (q.totient : ℝ) - x / (q.totient : ℝ)| ≤
      C₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← sub_div, abs_div, abs_of_pos htot_pos]
    exact (div_le_self (abs_nonneg _) htot1).trans
      ((hPNT x hx2).trans (mul_le_mul_of_nonneg_left hexp_c2 (by positivity)))
  have htri : |apVonMangoldtSum x q m - x / (q.totient : ℝ)| ≤
      |apVonMangoldtSum x q m - Chebyshev.psi x / (q.totient : ℝ)| +
        |Chebyshev.psi x / (q.totient : ℝ) - x / (q.totient : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (apVonMangoldtSum x q m - Chebyshev.psi x / (q.totient : ℝ))
        (Chebyshev.psi x / (q.totient : ℝ) - x / (q.totient : ℝ))
  linarith

/-! ### 5. Section 5 Small-`c` Estimates (`main.tex` lines 488–500, ) -/

private lemma coprime_Icc_filter_eq_range {c : ℕ} (hc : 1 < c) :
    (Finset.Icc 1 c).filter (Nat.Coprime · c) = (Finset.range c).filter (c.Coprime ·) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
  constructor
  · rintro ⟨⟨_, hyc⟩, hcop⟩
    refine ⟨?_, hcop⟩
    by_contra hlt
    have hy_eq : y = c := by omega
    rw [hy_eq, Nat.coprime_self] at hcop
    omega
  · rintro ⟨hyc, hcop⟩
    refine ⟨⟨?_, hyc.le⟩, hcop⟩
    by_contra hy0
    have hy_eq : y = 0 := by omega
    rw [hy_eq, Nat.coprime_zero_right] at hcop
    omega

private lemma coprime_sub_of_coprime {c y : ℕ} (hyc : y ≤ c) (h : Nat.Coprime y c) :
    Nat.Coprime (c - y) c := by
  refine Nat.coprime_of_dvd fun p hp hpdvd hpc ↦ ?_
  have hpy : p ∣ y := by
    have heq : y = c - (c - y) := by omega
    rw [heq]; exact Nat.dvd_sub hpc hpdvd
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpy hpc)

/-- Exact identity $\sum_{1 \le y \le c,\, (y, c) = 1} y = \frac{1}{2} c \varphi(c)$ for
$c > 1$. -/
theorem sum_coprime_Icc_eq {c : ℕ} (hc : 1 < c) :
    ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c), (y : ℝ) =
      (c : ℝ) * (c.totient : ℝ) / 2 := by
  let S := (Finset.Icc 1 c).filter (Nat.Coprime · c)
  have hcard : S.card = c.totient := by
    dsimp [S]; rw [coprime_Icc_filter_eq_range hc, Nat.totient_eq_card_coprime]
  have hbij : ∑ y ∈ S, (c - y) = ∑ y ∈ S, y := by
    refine Finset.sum_bij (fun y _ ↦ c - y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      have hyc_ne : y ≠ c := by rintro rfl; rw [Nat.coprime_self] at hy; omega
      exact ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime hy.1.2 hy.2⟩
    · intro y₁ hy₁ y₂ hy₂ heq; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂; omega
    · intro y hy; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hy
      have hyc_ne : y ≠ c := by rintro rfl; rw [Nat.coprime_self] at hy; omega
      refine ⟨c - y, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime hy.1.2 hy.2⟩
  have h2_nat : 2 * ∑ y ∈ S, y = S.card * c := by
    calc 2 * ∑ y ∈ S, y = (∑ y ∈ S, y) + ∑ y ∈ S, (c - y) := by rw [hbij]; ring
      _ = ∑ y ∈ S, (y + (c - y)) := (Finset.sum_add_distrib).symm
      _ = ∑ _y ∈ S, c := Finset.sum_congr rfl fun y hy ↦ by
          have hy_le : y ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2; omega
      _ = S.card * c := by simp
  have h2_real : 2 * ∑ y ∈ S, (y : ℝ) = (c : ℝ) * (c.totient : ℝ) := by
    have hr : ((2 * ∑ y ∈ S, y : ℕ) : ℝ) = ((S.card * c : ℕ) : ℝ) := by exact_mod_cast h2_nat
    push_cast at hr; rw [hcard] at hr; linarith
  linarith

private lemma apVonMangoldtSum_le_psi (N : ℝ) (q : ℕ) (m : ℤ) :
    apVonMangoldtSum N q m ≤ Chebyshev.psi N := by
  rw [apVonMangoldtSum_def, Chebyshev.psi_eq_sum_Icc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

private lemma not_two_three_of_le_log_rpow {c d : ℕ} {A : ℝ} (hA : 0 < A)
    (hregime : (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ A) : ¬ (c = 2 ∧ d = 3) := by
  rintro ⟨rfl, rfl⟩
  have hg1 : frobeniusBound 2 3 = 1 := by rw [frobeniusBound_def]
  rw [hg1, Nat.cast_one, Real.log_one, Real.zero_rpow hA.ne'] at hregime
  norm_num at hregime

private lemma abs_sum_coprime_apVonMangoldtSum_small {c d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) (hne23 : ¬ (c = 2 ∧ d = 3))
    (hlog_small : Real.log (frobeniusBound c d : ℝ) < 4) :
    |(∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (frobeniusBound c d : ℝ) / 2| ≤
      ((20 * (54 : ℝ) + 1) * Real.exp (2 * κ)) *
        ((frobeniusBound c d : ℝ) *
          Real.exp (-κ * Real.sqrt (Real.log (frobeniusBound c d)))) := by
  set g : ℕ := frobeniusBound c d
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne23
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hmul_le : (c : ℝ) * (d : ℝ) ≤ (10 / 3 : ℝ) * (g : ℝ) := by
    have h3 : (3 : ℝ) * (c * d) ≤ 10 * (g : ℝ) := by
      exact_mod_cast three_mul_le_ten_mul_frobeniusBound hc hcd hcop hne23
    linarith
  have hc_le_g : c ≤ g := by
    rcases eq_or_lt_of_le (show 2 ≤ c by omega) with rfl | hc3
    · omega
    · have hsq := sq_sub_sub_one_le_frobeniusBound hc hcd
      have : 2 * c + 1 ≤ c ^ 2 := by nlinarith
      dsimp [g]; omega
  have hg_lt_55 : (g : ℝ) < 55 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 < 7.4 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have h4 : Real.exp 4 < 55 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
    calc (g : ℝ) = Real.exp (Real.log (g : ℝ)) := (Real.exp_log hg_pos).symm
      _ < Real.exp 4 := Real.exp_lt_exp.mpr hlog_small
      _ < 55 := h4
  have hc_le_54 : (c : ℝ) ≤ 54 := by
    have hg54 : g ≤ 54 := by
      by_contra hgt; have h55 : (55 : ℝ) ≤ g := by exact_mod_cast (by omega : 55 ≤ g)
      linarith
    exact_mod_cast hc_le_g.trans hg54
  let S := (Finset.Icc 1 c).filter (Nat.Coprime · c)
  have hlog4_le : Real.log 4 + 4 ≤ 6 := by linarith [log_four_le_two]
  have hterm_bd : ∀ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) ≤ 20 * (g : ℝ) := by
    intro y hy
    have hy_le : y ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    have hpsi_bd : Chebyshev.psi (d * y : ℕ) ≤ 6 * ((d * y : ℕ) : ℝ) :=
      (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hlog4_le (Nat.cast_nonneg _))
    have hdy_le : ((d * y : ℕ) : ℝ) ≤ (c : ℝ) * (d : ℝ) := by
      push_cast; nlinarith [show (y : ℝ) ≤ c from Nat.cast_le.mpr hy_le]
    calc apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)
        ≤ Chebyshev.psi (d * y : ℕ) := apVonMangoldtSum_le_psi _ _ _
      _ ≤ 6 * ((d * y : ℕ) : ℝ) := hpsi_bd
      _ ≤ 6 * ((10 / 3 : ℝ) * (g : ℝ)) := by gcongr; exact hdy_le.trans hmul_le
      _ = 20 * (g : ℝ) := by ring
  have hsum_nn : 0 ≤ ∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ by rw [apVonMangoldtSum_def]; positivity
  have hsum_le : ∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) ≤ 20 * 54 * (g : ℝ) := by
    have hcard_le : (S.card : ℝ) ≤ 54 := by
      dsimp [S]; rw [coprime_Icc_filter_eq_range hc, ← Nat.totient_eq_card_coprime]
      exact (Nat.cast_le.mpr (Nat.totient_le c)).trans hc_le_54
    calc ∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)
        ≤ ∑ _y ∈ S, (20 * (g : ℝ)) := Finset.sum_le_sum hterm_bd
      _ = (S.card : ℝ) * (20 * (g : ℝ)) := by simp
      _ ≤ 54 * (20 * (g : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 20 * 54 * (g : ℝ) := by ring
  have habs_le : |(∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2| ≤
      (20 * (54 : ℝ) + 1) * (g : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hexp_ge : 1 ≤ Real.exp (2 * κ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by
    have hsqrt2 : Real.sqrt (Real.log (g : ℝ)) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hlog_small.le
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
  calc |(∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2|
      ≤ (20 * (54 : ℝ) + 1) * (g : ℝ) := habs_le
    _ ≤ ((20 * (54 : ℝ) + 1) * (g : ℝ)) *
          (Real.exp (2 * κ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) :=
        le_mul_of_one_le_right (by positivity) hexp_ge
    _ = ((20 * (54 : ℝ) + 1) * Real.exp (2 * κ)) *
          ((g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by ring

/-- Section 5 Siegel–Walfisz estimate (`main.tex` lines 489–492): for every $A > 0$, there exist
constants $\kappa, C > 0$ such that for all coprime $1 < c < d$ with
$c \le (\log g_{c,d})^A$,
$\left|\sum_{1 \le y \le c,\, (y, c) = 1} \psi(dy; c, dy) - \frac{g_{c,d}}{2}\right| \le
C\left(\frac{g_{c,d}}{c} + g_{c,d} \exp(-\kappa \sqrt{\log g_{c,d}})\right)$. -/
theorem exists_abs_sum_coprime_apVonMangoldtSum_sub_mul_half_le (A : ℝ) (hA : 0 < A) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ c d : ℕ,
      1 < c → c < d → Nat.Coprime c d →
        (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ A →
        |(∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
            apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) -
          (frobeniusBound c d : ℝ) / 2| ≤
          C * ((frobeniusBound c d : ℝ) / (c : ℝ) +
            (frobeniusBound c d : ℝ) *
              Real.exp (-κ * Real.sqrt (Real.log (frobeniusBound c d)))) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hSW⟩ :=
    exists_abs_apVonMangoldtSum_sub_le_siegelWalfisz (2 * A) (by positivity)
  let κ : ℝ := min (c₁ / (2 * Real.sqrt 2)) (1 / 4)
  have hκ_pos : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ_half : 2 * κ ≤ c₁ / Real.sqrt 2 := by
    have h1 : κ ≤ c₁ / (2 * Real.sqrt 2) := min_le_left _ _
    calc 2 * κ ≤ 2 * (c₁ / (2 * Real.sqrt 2)) := by linarith
      _ = c₁ / Real.sqrt 2 := by ring
  obtain ⟨K_A, hK_A, hK_A_bd⟩ := log_rpow_mul_exp_neg_sqrt_le hκ_pos hA.le
  let C_small : ℝ := (20 * (54 : ℝ) + 1) * Real.exp (2 * κ)
  let C_large : ℝ := max (10 / 3 : ℝ) ((5 / 3 : ℝ) * C₁ * K_A)
  refine ⟨κ, max C_small C_large, hκ_pos, lt_max_of_lt_left (by positivity),
    fun c d hc hcd hcop hregime ↦ ?_⟩
  have hne23 : ¬ (c = 2 ∧ d = 3) := not_two_three_of_le_log_rpow hA hregime
  set g : ℕ := frobeniusBound c d
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne23
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hmul_le : (c : ℝ) * (d : ℝ) ≤ (10 / 3 : ℝ) * (g : ℝ) := by
    have h3 : (3 : ℝ) * (c * d) ≤ 10 * (g : ℝ) := by
      exact_mod_cast three_mul_le_ten_mul_frobeniusBound hc hcd hcop hne23
    linarith
  let S := (Finset.Icc 1 c).filter (Nat.Coprime · c)
  have hlogg_pos : 0 < Real.log (g : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 2 ≤ g) : (1 : ℝ) < g)
  by_cases hlog_small : Real.log (g : ℝ) < 4
  · have hsm := abs_sum_coprime_apVonMangoldtSum_small hκ_pos hc hcd hcop hne23 hlog_small
    have hgc_nn : 0 ≤ (g : ℝ) / (c : ℝ) := by positivity
    calc |(∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2|
        ≤ C_small * ((g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := hsm
      _ ≤ max C_small C_large * ((g : ℝ) / (c : ℝ) +
            (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by
          have h1 : C_small ≤ max C_small C_large := le_max_left _ _
          have h2 : (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) ≤
              (g : ℝ) / (c : ℝ) + (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) :=
            le_add_of_nonneg_left hgc_nn
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · push Not at hlog_small
    have hg_lt_d2 : (g : ℝ) < (d : ℝ) ^ 2 := by
      have hg_eq := frobeniusBound_cast_real hc (by omega : 1 < d)
      have hcR : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
      have hc0 : (0 : ℝ) < c := by positivity
      dsimp [g]; rw [hg_eq]; nlinarith
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    have hlogg_lt_2logd : Real.log (g : ℝ) ≤ 2 * Real.log (d : ℝ) := by
      have h1 := Real.log_le_log hg_pos hg_lt_d2.le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have h2_lt_logd : 2 ≤ Real.log (d : ℝ) := by linarith
    have htot_pos : (0 : ℝ) < c.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hmain_eq : ∑ y ∈ S, ((d * y : ℕ) : ℝ) / (c.totient : ℝ) = (c : ℝ) * (d : ℝ) / 2 := by
      calc ∑ y ∈ S, ((d * y : ℕ) : ℝ) / (c.totient : ℝ)
          = ((d : ℝ) / (c.totient : ℝ)) * ∑ y ∈ S, (y : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; push_cast; ring
        _ = ((d : ℝ) / (c.totient : ℝ)) * ((c : ℝ) * (c.totient : ℝ) / 2) := by
            rw [sum_coprime_Icc_eq hc]
        _ = (c : ℝ) * (d : ℝ) / 2 := by field_simp [htot_pos.ne']
    have hcd_diff : |(c : ℝ) * (d : ℝ) / 2 - (g : ℝ) / 2| ≤ (10 / 3 : ℝ) * ((g : ℝ) / (c : ℝ)) := by
      have hg_eq := frobeniusBound_cast_real hc (by omega : 1 < d)
      have hsub : (c : ℝ) * (d : ℝ) / 2 - (g : ℝ) / 2 = ((c : ℝ) + (d : ℝ)) / 2 := by
        dsimp [g]; rw [hg_eq]; ring
      have hc_lt_d : (c : ℝ) < d := by exact_mod_cast hcd
      have hd_le : (d : ℝ) ≤ (10 / 3 : ℝ) * ((g : ℝ) / (c : ℝ)) := by
        have hc_pos : (0 : ℝ) < c := by positivity
        rw [mul_div_assoc', le_div_iff₀ hc_pos, mul_comm (d : ℝ) (c : ℝ)]
        exact hmul_le
      rw [hsub, abs_of_nonneg (by positivity)]
      linarith
    have hsw_term : ∀ y ∈ S,
        |apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) - ((d * y : ℕ) : ℝ) / (c.totient : ℝ)| ≤
          C₁ * ((d * y : ℕ) : ℝ) *
            Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log (g : ℝ))) := by
      intro y hy
      have hy_cop : Nat.Coprime y c := (Finset.mem_filter.mp hy).2
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      have hdy_ge_d : (d : ℝ) ≤ ((d * y : ℕ) : ℝ) := by
        push_cast; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hy1)
      have hdy2 : (2 : ℝ) ≤ ((d * y : ℕ) : ℝ) := by linarith
      have h2_le_logdy : 2 ≤ Real.log ((d * y : ℕ) : ℝ) :=
        h2_lt_logd.trans (Real.log_le_log (by positivity) hdy_ge_d)
      have h2log_sq : 2 * Real.log (d : ℝ) ≤ (Real.log ((d * y : ℕ) : ℝ)) ^ 2 := by
        have h1 : Real.log (d : ℝ) ≤ Real.log ((d * y : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) hdy_ge_d
        nlinarith
      have hc_le_log : (c : ℝ) ≤ (Real.log ((d * y : ℕ) : ℝ)) ^ (2 * A) := by
        have h2 : (Real.log (g : ℝ)) ^ A ≤ ((Real.log ((d * y : ℕ) : ℝ)) ^ 2) ^ A :=
          Real.rpow_le_rpow hlogg_pos.le (hlogg_lt_2logd.trans h2log_sq) hA.le
        have h3 : ((Real.log ((d * y : ℕ) : ℝ)) ^ 2) ^ A =
            (Real.log ((d * y : ℕ) : ℝ)) ^ (2 * A) := by
          rw [← Real.rpow_natCast (Real.log ((d * y : ℕ) : ℝ)) 2, ← Real.rpow_mul (by linarith)]
          norm_cast
        exact hregime.trans (h2.trans_eq h3)
      have hsw_y := hSW ((d * y : ℕ) : ℝ) c ((d * y : ℕ) : ℤ) hdy2 (by omega) hc_le_log
        (Nat.isCoprime_iff_coprime.mpr (hcop.symm.mul_left hy_cop))
      have hsqrt_cmp : Real.sqrt (Real.log (g : ℝ)) / Real.sqrt 2 ≤
          Real.sqrt (Real.log ((d * y : ℕ) : ℝ)) := by
        have h1 := Real.sqrt_le_sqrt (show Real.log (g : ℝ) / 2 ≤ Real.log ((d * y : ℕ) : ℝ) by
          have := Real.log_le_log (by positivity) hdy_ge_d; linarith)
        rwa [Real.sqrt_div hlogg_pos.le] at h1
      have hexp_cmp : Real.exp (-c₁ * Real.sqrt (Real.log ((d * y : ℕ) : ℝ))) ≤
          Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log (g : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hsqrt_cmp hc₁.le
        have hid : c₁ * (Real.sqrt (Real.log (g : ℝ)) / Real.sqrt 2) =
            (c₁ / Real.sqrt 2) * Real.sqrt (Real.log (g : ℝ)) := by ring
        linarith
      exact hsw_y.trans (mul_le_mul_of_nonneg_left hexp_cmp (by positivity))
    have hsw_sum :
        |∑ y ∈ S, (apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) -
            ((d * y : ℕ) : ℝ) / (c.totient : ℝ))| ≤
          ((5 / 3 : ℝ) * C₁ * K_A) * (g : ℝ) *
            Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by
      have hsum_dy : ∑ y ∈ S, ((d * y : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) * (c.totient : ℝ) / 2 := by
        calc ∑ y ∈ S, ((d * y : ℕ) : ℝ)
            = (d : ℝ) * ∑ y ∈ S, (y : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; push_cast; rfl
          _ = (d : ℝ) * ((c : ℝ) * (c.totient : ℝ) / 2) := by rw [sum_coprime_Icc_eq hc]
          _ = (c : ℝ) * (d : ℝ) * (c.totient : ℝ) / 2 := by ring
      have htot_le_c : (c.totient : ℝ) ≤ (Real.log (g : ℝ)) ^ A :=
        (Nat.cast_le.mpr (Nat.totient_le c)).trans hregime
      have hKA_g : (Real.log (g : ℝ)) ^ A * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) ≤ K_A :=
        hK_A_bd (g : ℝ) (by exact_mod_cast (by omega : 1 ≤ g))
      have hexp_split :
          Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log (g : ℝ))) ≤
            Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) *
              Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsqrt_nn := Real.sqrt_nonneg (Real.log (g : ℝ)); nlinarith [hκ_half]
      calc |∑ y ∈ S, (apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) -
              ((d * y : ℕ) : ℝ) / (c.totient : ℝ))|
          ≤ ∑ y ∈ S, |apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) -
              ((d * y : ℕ) : ℝ) / (c.totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ S, (C₁ * ((d * y : ℕ) : ℝ) *
              Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log (g : ℝ)))) :=
            Finset.sum_le_sum hsw_term
        _ = C₁ * Real.exp (-(c₁ / Real.sqrt 2) * Real.sqrt (Real.log (g : ℝ))) *
              ((c : ℝ) * (d : ℝ) * (c.totient : ℝ) / 2) := by
            rw [← hsum_dy, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ C₁ * (Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) *
              Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) *
              (((10 / 3 : ℝ) * (g : ℝ)) * (Real.log (g : ℝ)) ^ A / 2) := by gcongr
        _ = (5 / 3 : ℝ) * C₁ * (g : ℝ) *
              ((Real.log (g : ℝ)) ^ A * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) *
              Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by ring
        _ ≤ ((5 / 3 : ℝ) * C₁ * K_A) * (g : ℝ) *
              Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by
            calc _ ≤ (5 / 3 : ℝ) * C₁ * (g : ℝ) * K_A *
                  Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by gcongr
              _ = _ := by ring
    have htri : |(∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2| ≤
        |∑ y ∈ S, (apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) -
            ((d * y : ℕ) : ℝ) / (c.totient : ℝ))| +
          |(c : ℝ) * (d : ℝ) / 2 - (g : ℝ) / 2| := by
      have heq : (∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2 =
          (∑ y ∈ S, (apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) -
              ((d * y : ℕ) : ℝ) / (c.totient : ℝ))) +
            ((c : ℝ) * (d : ℝ) / 2 - (g : ℝ) / 2) := by
        rw [Finset.sum_sub_distrib, hmain_eq]; ring
      rw [heq]; exact abs_add_le _ _
    have hlarge_1 : (10 / 3 : ℝ) ≤ C_large := le_max_left _ _
    have hlarge_2 : (5 / 3 : ℝ) * C₁ * K_A ≤ C_large := le_max_right _ _
    have hC_ge : C_large ≤ max C_small C_large := le_max_right _ _
    calc |(∑ y ∈ S, apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2|
        ≤ ((5 / 3 : ℝ) * C₁ * K_A) * ((g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) +
            (10 / 3 : ℝ) * ((g : ℝ) / (c : ℝ)) := by linarith
      _ ≤ C_large * ((g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) +
            C_large * ((g : ℝ) / (c : ℝ)) := by gcongr
      _ = C_large * ((g : ℝ) / (c : ℝ) +
            (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by ring
      _ ≤ max C_small C_large * ((g : ℝ) / (c : ℝ) +
            (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by gcongr

/-- **Repaired Section 5 small-`c` asymptotic formula** (, `main.tex` lines
494–500): for every $A > 0$, there exist constants $\kappa, C > 0$ such that for all coprime
$1 < c < d$ with $c \le (\log g_{c,d})^A$,
$\left|\psi_{c,d} - \frac{g_{c,d}}{2}\right| \le
C\left(\frac{g_{c,d}}{c} + g_{c,d} \exp(-\kappa \sqrt{\log g_{c,d}})\right)$. -/
theorem exists_abs_vonMangoldtRepSum_sub_half_le_of_le_log_rpow (A : ℝ) (hA : 0 < A) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ c d : ℕ,
      1 < c → c < d → Nat.Coprime c d →
        (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ A →
        |vonMangoldtRepSum c d - (frobeniusBound c d : ℝ) / 2| ≤
          C * ((frobeniusBound c d : ℝ) / (c : ℝ) +
            (frobeniusBound c d : ℝ) *
              Real.exp (-κ * Real.sqrt (Real.log (frobeniusBound c d)))) := by
  obtain ⟨κ₃, C₃, hκ₃, hC₃, hcop_sw⟩ :=
    exists_abs_sum_coprime_apVonMangoldtSum_sub_mul_half_le A hA
  obtain ⟨c₄, C₄, hc₄, hC₄, hPNT⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  let κ : ℝ := min κ₃ (min c₄ (1 / 4))
  have hκ_pos : 0 < κ := lt_min hκ₃ (lt_min hc₄ (by norm_num))
  have hκ_4 : κ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := log_rpow_le_mul_exp_neg_sqrt hκ_pos hκ_4 (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨κ, max C₃ (C₃ + C₄ + 5 * K₂), hκ_pos, lt_max_of_lt_left hC₃,
    fun c d hc hcd hcop hregime ↦ ?_⟩
  have hne23 : ¬ (c = 2 ∧ d = 3) := not_two_three_of_le_log_rpow hA hregime
  set g : ℕ := frobeniusBound c d
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne23
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
  have hdiff1 := abs_sumEq52Step3_sub_vonMangoldtRepSum_le hc hcd hcop hne23
  have hdiff2 := hPNT (g : ℝ) hg2
  have hdiff3 := hcop_sw c d hc hcd hcop hregime
  have hexp_κ₃ : Real.exp (-κ₃ * Real.sqrt (Real.log (g : ℝ))) ≤
      Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := Real.exp_le_exp.mpr (by
    have : κ ≤ κ₃ := min_le_left _ _; nlinarith [Real.sqrt_nonneg (Real.log (g : ℝ))])
  have hexp_c₄ : Real.exp (-c₄ * Real.sqrt (Real.log (g : ℝ))) ≤
      Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := Real.exp_le_exp.mpr (by
    have : κ ≤ c₄ := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [Real.sqrt_nonneg (Real.log (g : ℝ))])
  have h5log : 5 * (Real.log (g : ℝ)) ^ 2 ≤
      5 * K₂ * (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by
    have h := hK₂_bd (g : ℝ) hg2
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
    calc 5 * (Real.log (g : ℝ)) ^ 2
        ≤ 5 * (K₂ * (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 5 * K₂ * (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) := by ring
  have hdecomp : vonMangoldtRepSum c d - (g : ℝ) / 2 =
      (vonMangoldtRepSum c d - sumEq52Step3 c d) + (Chebyshev.psi g - (g : ℝ)) -
        ((∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
          apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2) := by
    rw [sumEq52Step3_def]; ring
  have htri : |vonMangoldtRepSum c d - (g : ℝ) / 2| ≤
      |sumEq52Step3 c d - vonMangoldtRepSum c d| + |Chebyshev.psi g - (g : ℝ)| +
        |(∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
          apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2| := by
    calc |vonMangoldtRepSum c d - (g : ℝ) / 2|
        = |(vonMangoldtRepSum c d - sumEq52Step3 c d + (Chebyshev.psi g - (g : ℝ))) -
            ((∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
              apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2)| := by rw [hdecomp]
      _ ≤ |vonMangoldtRepSum c d - sumEq52Step3 c d + (Chebyshev.psi g - (g : ℝ))| +
            |(∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
              apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2| := abs_sub _ _
      _ ≤ (|sumEq52Step3 c d - vonMangoldtRepSum c d| + |Chebyshev.psi g - (g : ℝ)|) +
            |(∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
              apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) - (g : ℝ) / 2| := by
          rw [abs_sub_comm (sumEq52Step3 c d)]; gcongr; exact abs_add_le _ _
  have hC₃_le : C₃ ≤ max C₃ (C₃ + C₄ + 5 * K₂) := le_max_left _ _
  have hsum_le : C₃ + C₄ + 5 * K₂ ≤ max C₃ (C₃ + C₄ + 5 * K₂) := le_max_right _ _
  calc |vonMangoldtRepSum c d - (g : ℝ) / 2|
      ≤ 5 * (Real.log (g : ℝ)) ^ 2 +
          C₄ * (g : ℝ) * Real.exp (-c₄ * Real.sqrt (Real.log (g : ℝ))) +
          C₃ * ((g : ℝ) / (c : ℝ) +
            (g : ℝ) * Real.exp (-κ₃ * Real.sqrt (Real.log (g : ℝ)))) := by linarith
    _ ≤ 5 * K₂ * (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) +
          C₄ * (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ))) +
          C₃ * ((g : ℝ) / (c : ℝ) +
            (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by gcongr
    _ = C₃ * ((g : ℝ) / (c : ℝ)) +
          (C₃ + C₄ + 5 * K₂) * ((g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by ring
    _ ≤ max C₃ (C₃ + C₄ + 5 * K₂) * ((g : ℝ) / (c : ℝ) +
          (g : ℝ) * Real.exp (-κ * Real.sqrt (Real.log (g : ℝ)))) := by
        rw [mul_add]; gcongr

end Papers.arxiv_2309_09796
