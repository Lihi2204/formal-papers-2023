module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.CrossingTime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization Notes and Counterexamples (Part 1: Pre-Slow-Dynamics Estimates)

Analytical counterexamples on genuine `Kinetics` parameters and real ODE trajectories for §§2.2
and 3.1–3.3 of Eilertsen, Schnell, and Walcher:
1. Remark before `\eqref{deltastarest}`: `\sqrt{1-x}-1 ≤ -0.9 x` fails; sharp `(5/9) x` bound.
2. `Lemma~\ref{approachlem}`: missing `s₀²` fails (`benchmarkKinetics`); `1/2` steady-state
   coefficient fails (`errataApproachKinetics`).
3. `Proposition~\ref{initlosslowprop}` (`\eqref{lowscr}`): fails without `ε_{SSl} ≤ 1`.
4. `Proposition~\ref{stuplem}` (`\eqref{redinitvalest}`): `t_cross ≤ t_u^\dagger(q)` fails.
5. `Lemma~\ref{enclose}` & `Remark~\ref{mmlowredest2}`: `1/√2` bounds & `L1152 ≤ L1154` fail.
6. `Lemma~\ref{slowestlem}` (b): monotonicity & separation fail without `b < c`.

## Source correspondence
`sm_6_-_preprint.tex` (staged `2023-05-21`), §§2.2, 3.1–3.3;
formalizes `README.md#formalization-notes` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

/-! ### 1. Private Exponential Bounds and ODE Comparison Helpers -/

private lemma exp_ge_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma exp_neg_le_pow_of_nat_le {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (2 / 5 : ℝ) ^ n := by
  have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [exp_ge_taylor4 zero_le_one]
  have hp := pow_le_pow_left₀ (by norm_num) h1 n
  rw [← Real.exp_nat_mul, mul_one] at hp
  calc Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    _ ≤ ((5 / 2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) (hp.trans (Real.exp_le_exp.mpr hx))
    _ = (2 / 5 : ℝ) ^ n := by rw [← inv_pow]; norm_num

private lemma three_fifths_lt_exp_neg_half : (3 / 5 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  have h := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  have hinv := (inv_lt_inv₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))).mpr
    (by linarith : Real.exp (1 / 2 : ℝ) < 5 / 3)
  rw [← Real.exp_neg] at hinv; linarith

private lemma linear_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hle : ∀ r ∈ Ioo a b, c ≤ f' r) : f a + c * (b - a) ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt; · linarith
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf hd
  have hcr := hle r hr; rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hcr; linarith

private lemma linear_upper_of_deriv_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hle : ∀ r ∈ Ioo a b, f' r ≤ c) : f b ≤ f a + c * (b - a) := by
  linarith [linear_lower_of_deriv_ge (a := a) (b := b) (c := -c) (f := fun r ↦ -f r)
    (f' := fun r ↦ -f' r) hab hf.neg (fun r hr ↦ (hd r hr).neg) (fun r hr ↦ neg_le_neg (hle r hr))]

private lemma affine_ode_lower {f f' : ℝ → ℝ} {t0 t1 A B u0 : ℝ} (ht : t0 ≤ t1) (hA : 0 < A)
    (hf_cont : ContinuousOn f (Icc t0 t1)) (hf_deriv : ∀ r ∈ Ioo t0 t1, HasDerivAt f (f' r) r)
    (hineq : ∀ r ∈ Ioo t0 t1, -A * f r + B ≤ f' r) (hinit : u0 ≤ f t0) :
    (u0 - B / A) * Real.exp (-A * (t1 - t0)) + B / A ≤ f t1 := by
  let u : ℝ → ℝ := fun r ↦ (u0 - B / A) * Real.exp (-A * (r - t0)) + B / A
  have hu_d : ∀ r, HasDerivAt u (-A * u r + B) r := fun r ↦ by
    have hl := (((hasDerivAt_id' r).sub_const t0).const_mul (-A)).congr_deriv (mul_one _)
    refine ((hl.exp.const_mul (u0 - B / A)).add_const (B / A)).congr_deriv ?_
    dsimp only [u]; field_simp [hA.ne']; ring
  exact ODE.ode_comparison_le_of_le (a := t0) (b := t1) (K := 0) (F := fun _ y ↦ -A * y + B)
    le_rfl (fun r _ ↦ (hu_d r).continuousAt.continuousWithinAt) hf_cont (fun r _ ↦ hu_d r)
    hf_deriv (fun _ _ _ _ hy ↦ by nlinarith) (fun _ _ ↦ le_rfl) hineq (by simp [u, hinit])
    t1 ⟨ht, le_rfl⟩

private lemma affine_ode_upper {f f' : ℝ → ℝ} {t0 t1 A B u0 : ℝ} (ht : t0 ≤ t1) (hA : 0 < A)
    (hf_cont : ContinuousOn f (Icc t0 t1)) (hf_deriv : ∀ r ∈ Ioo t0 t1, HasDerivAt f (f' r) r)
    (hineq : ∀ r ∈ Ioo t0 t1, f' r ≤ -A * f r + B) (hinit : f t0 ≤ u0) :
    f t1 ≤ (u0 - B / A) * Real.exp (-A * (t1 - t0)) + B / A := by
  have h := affine_ode_lower (f := fun r ↦ -f r) (f' := fun r ↦ -f' r) (B := -B) (u0 := -u0)
    ht hA hf_cont.neg (fun r hr ↦ (hf_deriv r hr).neg) (fun r hr ↦ by linarith [hineq r hr])
    (neg_le_neg hinit)
  linarith [show (-u0 - -B / A) * Real.exp (-A * (t1 - t0)) + -B / A =
    -((u0 - B / A) * Real.exp (-A * (t1 - t0)) + B / A) by ring]

private lemma qssDiff_affine_lower {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {t0 t1 A B u0 : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) (hA : 0 < A)
    (hineq : ∀ r ∈ Ioo t0 t1, -A * (c r - p.qssManifold (s r)) + B ≤
      -p.qssLinearA (s r) * (c r - p.qssManifold (s r)) + p.qssLinearB (s r))
    (hinit : u0 ≤ c t0 - p.qssManifold (s t0)) :
    (u0 - B / A) * Real.exp (-A * (t1 - t0)) + B / A ≤ c t1 - p.qssManifold (s t1) :=
  affine_ode_lower ht hA
    (fun _ hr ↦ (h.hasDerivWithinAt_qssDiff_linear (ht0.trans hr.1)).continuousWithinAt.mono
      (fun _ hu ↦ ht0.trans hu.1))
    (fun _ hr ↦ (h.hasDerivWithinAt_qssDiff_linear (ht0.trans hr.1.le)).hasDerivAt
      (Ici_mem_nhds (ht0.trans_lt hr.1))) hineq hinit

private lemma qssLinearB_eq (p : Kinetics) (sv : ℝ) :
    p.qssLinearB sv = p.k2 * p.km * p.e0 ^ 2 * sv / (p.km + sv) ^ 3 := by
  rw [p.qssLinearB_def, p.qssManifold_def, mul_div_assoc' p.k2, div_mul_div_comm, ← pow_succ]; ring

private lemma k1_mul_add_le_qssLinearA (p : Kinetics) {sv : ℝ} (hsv : 0 ≤ sv) :
    p.k1 * (p.km + sv) ≤ p.qssLinearA sv := by
  rw [p.qssLinearA_def, mul_add, p.k1_mul_km]
  linarith [show 0 ≤ p.km * p.e0 / (p.km + sv) ^ 2 * (p.km1 + p.k1 * sv) by
    positivity [p.km_pos, p.he0, p.hkm1, p.hk1]]

private lemma qssLinearB_ge (p : Kinetics) {sv lo hi : ℝ}
    (hsv : 0 ≤ sv) (hlo : lo ≤ sv) (hhi : sv ≤ hi) :
    p.k2 * p.km * p.e0 ^ 2 * lo / (p.km + hi) ^ 3 ≤ p.qssLinearB sv := by
  rw [qssLinearB_eq]; have hden : 0 < p.km + sv := by linarith [p.km_pos]
  exact div_le_div₀ (by positivity [p.hk2, p.km_pos, p.he0, hsv])
    (mul_le_mul_of_nonneg_left hlo (by positivity [p.hk2, p.km_pos, p.he0]))
    (pow_pos hden 3) (pow_le_pow_left₀ hden.le (by linarith) 3)

private lemma s_ge_s0_one_sub {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {r : ℝ} (hr0 : 0 ≤ r) : p.s0 * (1 - p.k1 * p.e0 * r) ≤ s r := by
  have hlin : 1 - p.k1 * p.e0 * r ≤ Real.exp (-p.k1 * p.e0 * r) := by
    linarith [Real.add_one_le_exp (-p.k1 * p.e0 * r)]
  nlinarith [h.s_ge_s0_exp hr0, p.hs0]

/-! ### 2. Remark Preceding `\eqref{deltastarest}` (TeX L303) -/

/-- Counterexample to `\sqrt{1 - x} - 1 ≤ -0.9 x` (`x = 1/10`) and proof of the sharp true
bound `1 - \sqrt{1 - x} ≤ (5/9) x` for `x ∈ [0, 1/10]`. -/
theorem sqrt_one_sub_le_erratum :
    (∃ x : ℝ, 0 < x ∧ x ≤ 1 / 10 ∧ ¬ (Real.sqrt (1 - x) - 1 ≤ -(9 / 10) * x)) ∧
    ∀ x ∈ Icc (0 : ℝ) (1 / 10), 1 - Real.sqrt (1 - x) ≤ (5 / 9) * x := by
  refine ⟨⟨1 / 10, by norm_num, le_rfl, fun hle ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith : Real.sqrt (1 - 1 / 10) ≤ 91 / 100) 2
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · have hlin : 0 ≤ 1 - (5 / 9 : ℝ) * x := by linarith [hx.1, hx.2]
    have hs := Real.sqrt_le_sqrt (show (1 - (5 / 9 : ℝ) * x) ^ 2 ≤ 1 - x by nlinarith [hx.1, hx.2])
    rw [Real.sqrt_sq hlin] at hs; linarith

namespace Kinetics

/-! ### 3. `Lemma~\ref{approachlem}` (`\eqref{Lestimgen}` and `\eqref{Lestim}`) -/

private lemma benchmarkKinetics_vals :
    benchmarkKinetics.s0 = 100 ∧ benchmarkKinetics.e0 = 5 ∧ benchmarkKinetics.k1 = 1 ∧
    benchmarkKinetics.km1 = 10 ∧ benchmarkKinetics.k2 = 10 ∧ benchmarkKinetics.km = 20 ∧
    benchmarkKinetics.vInfty = 50 ∧ benchmarkKinetics.epsSSl = 1 / 24 ∧
    benchmarkKinetics.epsMM = 1 / 8 ∧ benchmarkKinetics.qssManifold 100 = 25 / 6 := by
  obtain ⟨hkm, -, heps1, -, heps2, hct, -⟩ := benchmarkKinetics_valid
  exact ⟨rfl, rfl, rfl, rfl, rfl, hkm,
    by rw [vInfty_def]; exact (by norm_num : (10 : ℝ) * 5 = 50),
    heps1, heps2, by rw [← show benchmarkKinetics.s0 = 100 from rfl, qssManifold_s0, hct]⟩

private lemma benchmark_tCross_lt_one_tenth {s c : ℝ → ℝ}
    (h : benchmarkKinetics.IsMMSolution s c) : h.tCross < 1 / 10 := by
  by_contra hge; push Not at hge
  obtain ⟨hs0, he0, hk1, -, hk2, hkm, -, -, -, hq0⟩ := benchmarkKinetics_vals
  have hlow := qssDiff_affine_lower h le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (0 : ℝ) < 80) (B := 125 / 432) (u0 := -(25 / 6)) (fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.1.le
      have hL_le := sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hr0 (hr.2.le.trans hge))
      have hs_60 : 60 < s r := by
        have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (show -(1 / 2 : ℝ) ≤ -benchmarkKinetics.k1 * benchmarkKinetics.e0 * r by
            rw [hk1, he0]; nlinarith [hr.2])) (by norm_num : (0 : ℝ) ≤ 100)
        have hexp := h.s_ge_s0_exp hr0; rw [hs0] at hexp; linarith [three_fifths_lt_exp_neg_half]
      have hs_100 : s r ≤ 100 := by simpa only [hs0] using h.s_le_s0 hr0
      have hA := k1_mul_add_le_qssLinearA benchmarkKinetics (h.s_nonneg hr0); rw [hk1, hkm] at hA
      have hB : (125 / 432 : ℝ) ≤ benchmarkKinetics.qssLinearB (s r) := by
        rw [qssLinearB_eq, hk2, hkm, he0, le_div_iff₀ (by positivity)]
        have hid : 432 * (10 * 20 * 5 ^ 2 * s r) - 125 * (20 + s r) ^ 3 =
            125 * (100 - s r) * (s r ^ 2 + 160 * s r - 80) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ 125 * (100 - s r))
          (by nlinarith : 0 ≤ s r ^ 2 + 160 * s r - 80)]
      nlinarith) (by rw [h.c_zero, h.s_zero, hs0, hq0]; norm_num)
  have hexp8 := exp_neg_le_pow_of_nat_le (x := 80 * (1 / 10 - 0 : ℝ)) (n := 8) (by norm_num)
  nlinarith [sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross (by norm_num) hge),
    show (0 : ℝ) < (-(25 / 6) - (125 / 432) / 80) * (2 / 5) ^ 8 + (125 / 432) / 80 by norm_num]

/-- Counterexample to the literal statement of `\eqref{Lestimgen}` in `Lemma~\ref{approachlem}`
(omitting the scaling factor `s₀²`) on `benchmarkKinetics` at `t₀ = 0, t = 11/10` and
`t₀ = h.tCross, t = 11/10`. -/
theorem benchmarkKinetics_lestimgen_literal_erratum {s c : ℝ → ℝ}
    (h : benchmarkKinetics.IsMMSolution s c) :
    (c 0 - benchmarkKinetics.qssManifold (s 0)) ^ 2 *
        Real.exp (-benchmarkKinetics.k1 * benchmarkKinetics.km * (11 / 10 - 0)) +
      (1 / 2 : ℝ) * benchmarkKinetics.epsSSl ^ 2 * benchmarkKinetics.epsMM ^ 2 *
        (1 - Real.exp (-benchmarkKinetics.k1 * benchmarkKinetics.km * (11 / 10 - 0))) <
      (c (11 / 10) - benchmarkKinetics.qssManifold (s (11 / 10))) ^ 2 ∧
    (c h.tCross - benchmarkKinetics.qssManifold (s h.tCross)) ^ 2 *
        Real.exp (-benchmarkKinetics.k1 * benchmarkKinetics.km * (11 / 10 - h.tCross)) +
      (1 / 2 : ℝ) * benchmarkKinetics.epsSSl ^ 2 * benchmarkKinetics.epsMM ^ 2 *
        (1 - Real.exp (-benchmarkKinetics.k1 * benchmarkKinetics.km * (11 / 10 - h.tCross))) <
      (c (11 / 10) - benchmarkKinetics.qssManifold (s (11 / 10))) ^ 2 := by
  let p := benchmarkKinetics
  obtain ⟨hs0, he0, hk1, hkm1, hk2, hkm, hv, heps1, heps2, hq0⟩ := benchmarkKinetics_vals
  have htc : h.tCross < 1 / 10 := benchmark_tCross_lt_one_tenth h
  have hs_1_10 : 60 < s (1 / 10) := by
    have hexp := h.s_ge_s0_exp (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [hs0, show -p.k1 * p.e0 * (1 / 10 : ℝ) = -(1 / 2) by rw [hk1, he0]; norm_num] at hexp
    linarith [three_fifths_lt_exp_neg_half]
  have hs_ge_18 : ∀ r ∈ Icc (1 : ℝ) (11 / 10), 18 < s r := fun r hr ↦ by
    have hlin := linear_lower_of_deriv_ge (a := 1 / 10) (b := r) (c := -(125 / 3))
      (f := s) (f' := fun u ↦ p.mmDriftS (s u) (c u)) (by linarith [hr.1])
      (h.continuousOn_s.mono fun _ hu ↦ mem_Ici.mpr (by linarith [hu.1]))
      (fun u hu ↦ h.hasDerivAt_s (by linarith [hu.1])) fun u hu ↦ by
        have hu0 : 0 ≤ u := by linarith [hu.1]
        have hsn := h.s_nonneg hu0; have hsl : s u ≤ 100 := by simpa only [hs0] using h.s_le_s0 hu0
        have hc := h.qssManifold_le_c_of_tCross_le (htc.le.trans hu.1.le)
        have hd : p.reducedDrift (s u) ≤ p.mmDriftS (s u) (c u) := by
          rw [← p.mmDriftS_qssManifold (by linarith [p.km_pos]), p.mmDriftS_def, p.mmDriftS_def]
          nlinarith [show 0 ≤ p.k1 * s u + p.km1 by rw [hk1, hkm1]; linarith]
        rw [p.reducedDrift_def, hv, hkm] at hd
        linarith [show -(125 / 3 : ℝ) ≤ -50 * s u / (20 + s u) from
          (le_div_iff₀ (by linarith : 0 < 20 + s u)).mpr (by nlinarith)]
    linarith [hr.2]
  have hs_le_73 : ∀ r ∈ Icc (1 : ℝ) (11 / 10), s r ≤ 73 := fun r hr ↦ by
    have hanti := h.strictAntiOn_s.antitoneOn (mem_Ici.mpr (by norm_num))
      (mem_Ici.mpr (by linarith [hr.1])) hr.1
    have hup := h.s_le_upperExp (by norm_num : (0 : ℝ) ≤ 1)
    rw [hs0, hkm1, hk2, hk1, he0, hkm,
      show -(1 * 5 * 20 / (20 + 100) : ℝ) * 1 = -(5 / 6) by norm_num] at hup
    have hexp_le : Real.exp (-(5 / 6 : ℝ)) ≤ 72 / 157 := by
      rw [Real.exp_neg]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 157 / 72)
        (by linarith [exp_ge_taylor4 (x := (5 / 6 : ℝ)) (by norm_num)] :
          (157 / 72 : ℝ) ≤ Real.exp (5 / 6))]
    linarith
  have hlow := qssDiff_affine_lower h (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 11 / 10)
    (by norm_num : (0 : ℝ) < 96) (B := 365000 / 804357) (u0 := 0) (fun r hr ↦ by
      have hs_lo := hs_ge_18 r (Ioo_subset_Icc_self hr)
      have hs_hi := hs_le_73 r (Ioo_subset_Icc_self hr)
      have hL_nn := sub_nonneg.mpr
        (h.qssManifold_le_c_of_tCross_le (htc.le.trans (by linarith [hr.1] : 1 / 10 ≤ r)))
      have hA_le : p.qssLinearA (s r) ≤ 96 := by
        rw [p.qssLinearA_def, hkm, hkm1, hk2, hk1, he0]
        have hfrac : 20 * 5 / (20 + s r) ^ 2 * (10 + 1 * s r) ≤ 100 / 38 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
          nlinarith
        linarith
      have hB_ge : (365000 / 804357 : ℝ) ≤ p.qssLinearB (s r) := by
        rw [qssLinearB_eq, hk2, hkm, he0, le_div_iff₀ (by positivity)]
        have hid : 804357 * (10 * 20 * 5 ^ 2 * s r) - 365000 * (20 + s r) ^ 3 =
            5000 * (73 - s r) * (73 * s r ^ 2 + 9709 * s r - 8000) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ 5000 * (73 - s r))
          (by nlinarith : 0 ≤ 73 * s r ^ 2 + 9709 * s r - 8000)]
      nlinarith) (sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le (by linarith)))
  have hexp9 := exp_neg_le_pow_of_nat_le (x := 96 * (11 / 10 - 1 : ℝ)) (n := 9) (by norm_num)
  let L_lo : ℝ := (365000 / 804357 : ℝ) / 96 * (1 - (2 / 5) ^ 9)
  have hLsq : L_lo ^ 2 ≤ (c (11 / 10) - p.qssManifold (s (11 / 10))) ^ 2 :=
    pow_le_pow_left₀ (by dsimp only [L_lo]; norm_num) (by dsimp only [L_lo]; nlinarith) 2
  refine ⟨?_, ?_⟩
  · rw [h.c_zero, h.s_zero, hs0, hq0, heps1, heps2]
    have hexp22 := exp_neg_le_pow_of_nat_le (x := 22) (n := 22) le_rfl
    rw [show -(22 : ℝ) = -p.k1 * p.km * (11 / 10 - 0) by rw [hk1, hkm]; ring] at hexp22
    nlinarith [Real.exp_pos (-p.k1 * p.km * (11 / 10 - 0)),
      show ((0 - 25 / 6 : ℝ) ^ 2 * (2 / 5) ^ 22 + (1 / 2) * (1 / 24) ^ 2 * (1 / 8) ^ 2) <
        L_lo ^ 2 by dsimp only [L_lo]; norm_num]
  · rw [h.c_tCross, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, heps1, heps2]
    nlinarith [Real.exp_pos (-p.k1 * p.km * (11 / 10 - h.tCross)),
      show (1 / 2 : ℝ) * (1 / 24) ^ 2 * (1 / 8) ^ 2 < L_lo ^ 2 by dsimp only [L_lo]; norm_num]

/-- Parameter set `(s₀, e₀, k₁, k_{-1}, k₂) = (1/100, 1/100, 1, 1/100, 1)` refuting
the steady-state coefficient `1/2` in `\eqref{Lestim}`, `\eqref{Lestimgen}`, `Lemma~\ref{enclose}`,
and `Remark~\ref{mmlowredest2}`. -/
def errataApproachKinetics : Kinetics :=
  ⟨1 / 100, 1 / 100, 1, 1 / 100, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataApproachKinetics`. -/
theorem errataApproachKinetics_def :
    errataApproachKinetics.s0 = 1 / 100 ∧ errataApproachKinetics.e0 = 1 / 100 ∧
    errataApproachKinetics.k1 = 1 ∧ errataApproachKinetics.km1 = 1 / 100 ∧
    errataApproachKinetics.k2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma errataApproachKinetics_vals :
    errataApproachKinetics.km = 101 / 100 ∧ errataApproachKinetics.epsSSl = 1 / 102 ∧
    errataApproachKinetics.epsMM = 100 / 10201 ∧ errataApproachKinetics.cTilde = 1 / 10200 := by
  norm_num [errataApproachKinetics, km_def, epsSSl_def, epsMM_def, cTilde_def]

private lemma errataApproachKinetics_tCross_lt_six {s c : ℝ → ℝ}
    (h : errataApproachKinetics.IsMMSolution s c) : h.tCross < 6 := by
  by_contra hge; push Not at hge
  let p := errataApproachKinetics; obtain ⟨hs0, he0, hk1, -, hk2⟩ := errataApproachKinetics_def
  obtain ⟨hkm, -, -, hct⟩ := errataApproachKinetics_vals
  have hlow := qssDiff_affine_lower h le_rfl (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num : (0 : ℝ) < 101 / 100) (B := 4747 / 5306040000) (u0 := -(1 / 10200))
    (fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.1.le; have hsn := h.s_nonneg hr0
      have hL_le := sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hr0 (hr.2.le.trans hge))
      have hs_ge : (47 / 5000 : ℝ) ≤ s r := by
        have := s_ge_s0_one_sub h hr0; rw [hs0, hk1, he0] at this; nlinarith [hr.2]
      have hs_le : s r ≤ 1 / 100 := by simpa only [hs0] using h.s_le_s0 hr0
      have hA := k1_mul_add_le_qssLinearA p hsn; rw [hk1, hkm] at hA
      have hB := qssLinearB_ge p hsn hs_ge hs_le; rw [hk2, hkm, he0] at hB; nlinarith)
    (by rw [h.c_zero, h.s_zero, p.qssManifold_s0, hct]; norm_num)
  have hexp6 := exp_neg_le_pow_of_nat_le (x := 101 / 100 * (6 - 0 : ℝ)) (n := 6) (by norm_num)
  nlinarith [sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross (by norm_num) hge),
    show (0 : ℝ) < (-1 / 10200 - (4747 / 5306040000) / (101 / 100)) * (2 / 5) ^ 6 +
      (4747 / 5306040000) / (101 / 100) by norm_num]

private lemma errataApproachKinetics_at_14 {s c : ℝ → ℝ}
    (h : errataApproachKinetics.IsMMSolution s c) :
    h.tCross < 6 ∧ (43 / 5000 : ℝ) ≤ s 14 ∧
    (4343 / 5306040000 : ℝ) / (103 / 100) * (1 - (2 / 5) ^ 8) ≤
      c 14 - errataApproachKinetics.qssManifold (s 14) := by
  let p := errataApproachKinetics; have htc := errataApproachKinetics_tCross_lt_six h
  obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataApproachKinetics_def
  obtain ⟨hkm, -, -, -⟩ := errataApproachKinetics_vals
  have hs_ge : ∀ r ∈ Icc h.tCross 14, (43 / 5000 : ℝ) ≤ s r := fun r hr ↦ by
    have := s_ge_s0_one_sub h (h.tCross_pos.le.trans hr.1); rw [hs0, hk1, he0] at this
    nlinarith [hr.2]
  have hlow := qssDiff_affine_lower h h.tCross_pos.le (by linarith : h.tCross ≤ 14)
    (by norm_num : (0 : ℝ) < 103 / 100) (B := 4343 / 5306040000) (u0 := 0) (fun r hr ↦ by
      have hr0 : 0 ≤ r := h.tCross_pos.le.trans hr.1.le; have hsn := h.s_nonneg hr0
      have hL_nn := sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le hr.1.le)
      have hs_le : s r ≤ 1 / 100 := by simpa only [hs0] using h.s_le_s0 hr0
      have hA_le : p.qssLinearA (s r) ≤ 103 / 100 := by
        rw [qssLinearA_def, hkm, hkm1, hk2, hk1, he0]
        have hdiv : (101 / 100 : ℝ) * (1 / 100) / (101 / 100 + s r) ^ 2 ≤ 1 / 101 :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        nlinarith [show (0 : ℝ) ≤ 1 / 100 + 1 * s r by linarith]
      have hB := qssLinearB_ge p hsn (hs_ge r (Ioo_subset_Icc_self hr)) hs_le
      rw [hk2, hkm, he0] at hB; nlinarith) (by rw [h.c_tCross, sub_self])
  have hexp8 := exp_neg_le_pow_of_nat_le (x := 103 / 100 * (14 - h.tCross)) (n := 8) (by linarith)
  refine ⟨htc, hs_ge 14 ⟨by linarith, le_rfl⟩, by rw [neg_mul] at hlow; nlinarith⟩

/-- Refutation of the `1/2` steady-state coefficient in both `\eqref{Lestimgen}` (even with `s₀²`
restored) and `\eqref{Lestim}` on `errataApproachKinetics` at `t = 14`. -/
theorem errataApproachKinetics_approachlem_erratum {s c : ℝ → ℝ}
    (h : errataApproachKinetics.IsMMSolution s c) :
    let p := errataApproachKinetics
    (c h.tCross - p.qssManifold (s h.tCross)) ^ 2 *
        Real.exp (-p.k1 * p.km * (14 - h.tCross)) +
      (1 / 2 : ℝ) * p.s0 ^ 2 * p.epsSSl ^ 2 * p.epsMM ^ 2 *
        (1 - Real.exp (-p.k1 * p.km * (14 - h.tCross))) <
      (c 14 - p.qssManifold (s 14)) ^ 2 ∧
    p.epsSSl ^ 2 * (Real.exp (-p.k1 * p.km * 14) +
        (1 / 2 : ℝ) * p.epsMM ^ 2 * (1 - Real.exp (-p.k1 * p.km * 14))) <
      (c 14 - p.qssManifold (s 14)) ^ 2 / p.s0 ^ 2 := by
  intro p; obtain ⟨-, -, hL_lo⟩ := errataApproachKinetics_at_14 h
  obtain ⟨hs0, -, hk1, -, -⟩ := errataApproachKinetics_def
  obtain ⟨hkm, heps1, heps2, -⟩ := errataApproachKinetics_vals
  let L0 : ℝ := (4343 / 5306040000 : ℝ) / (103 / 100) * (1 - (2 / 5) ^ 8)
  have hLsq : L0 ^ 2 ≤ (c 14 - p.qssManifold (s 14)) ^ 2 := pow_le_pow_left₀ (by norm_num) hL_lo 2
  refine ⟨?_, ?_⟩
  · rw [h.c_tCross, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, hs0, heps1, heps2]
    nlinarith [Real.exp_pos (-p.k1 * p.km * (14 - h.tCross)),
      show (1 / 2 : ℝ) * (1 / 100) ^ 2 * (1 / 102) ^ 2 * (100 / 10201) ^ 2 < L0 ^ 2 by
        dsimp only [L0]; norm_num]
  · rw [hs0, heps1, heps2,
      show -p.k1 * p.km * 14 = -((101 / 100 : ℝ) * 14) by rw [hk1, hkm]; ring]
    have hexp14 := exp_neg_le_pow_of_nat_le (x := (101 / 100 : ℝ) * 14) (n := 14) (by norm_num)
    nlinarith [Real.exp_pos (-((101 / 100 : ℝ) * 14)),
      div_le_div_of_nonneg_right hLsq (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ 2),
      show (1 / 102 : ℝ) ^ 2 * ((1 / 2) * (100 / 10201) ^ 2 + (2 / 5) ^ 14) <
        L0 ^ 2 / (1 / 100 : ℝ) ^ 2 by dsimp only [L0]; norm_num]

/-! ### 4. `Proposition~\ref{initlosslowprop}` Without `ε_{SSl} ≤ 1` (TeX L698–715) -/

/-- Parameter set `(s₀, e₀, k₁, k_{-1}, k₂) = (1, 200, 1, 1, 10)` refuting `\eqref{lowscr}`
when `ε_{SSl} ≤ 1` is omitted (`ε_{SSl} = 50/3 > 1`). -/
def errataInitLossKinetics : Kinetics :=
  ⟨1, 200, 1, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataInitLossKinetics`. -/
theorem errataInitLossKinetics_def :
    errataInitLossKinetics.s0 = 1 ∧ errataInitLossKinetics.e0 = 200 ∧
    errataInitLossKinetics.k1 = 1 ∧ errataInitLossKinetics.km1 = 1 ∧
    errataInitLossKinetics.k2 = 10 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Without `ε_{SSl} ≤ 1`, `\eqref{lowscr}` fails on `errataInitLossKinetics`:
`ε_{SSl} = 50/3 > 1`, `ε_{SSl} log(k₁ K_M / (k₂ ε_{SSl})) < 1`, yet `t_cross < 1/20 < 3 <
t_ℓ^\dagger` and both inequalities of `\eqref{lowscr}` are reversed. -/
theorem errataInitLossKinetics_erratum {s c : ℝ → ℝ}
    (h : errataInitLossKinetics.IsMMSolution s c) :
    let p := errataInitLossKinetics
    1 < p.epsSSl ∧ p.epsSSl * Real.log (p.k1 * p.km / (p.k2 * p.epsSSl)) < 1 ∧
    3 < p.tEllDagger ∧ h.tCross < 1 / 20 ∧
    (p.s0 - h.sCross) / p.s0 < (p.s0 - s p.tEllDagger) / p.s0 ∧
    (p.s0 - s p.tEllDagger) / p.s0 <
      (p.k2 / (2 * p.k1 * (p.km + p.s0))) * p.epsSSl * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
  intro p; obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataInitLossKinetics_def
  have hkm : p.km = 11 := by rw [p.km_def, hkm1, hk2, hk1]; norm_num
  have heps : p.epsSSl = 50 / 3 := by rw [p.epsSSl_def, hkm, he0, hs0]; norm_num
  have htSSl : p.tSSl = 1 / 12 := by rw [p.tSSl_def, hkm, hk1, hs0]; norm_num
  have hratio : p.k1 * p.km / (p.k2 * p.epsSSl) = 33 / 500 := by rw [hk1, hkm, hk2, heps]; norm_num
  have hlog_neg := Real.log_neg (by norm_num : (0 : ℝ) < 33 / 500) (by norm_num)
  have hlog_gt : (23 / 10 : ℝ) < Real.log (500 / 33 : ℝ) := by
    have h10 : Real.exp (23 / 100 : ℝ) ≤ 100 / 77 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    have hexp23 : Real.exp (23 / 10 : ℝ) < 500 / 33 := by
      rw [show (23 / 10 : ℝ) = (10 : ℕ) * (23 / 100 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h10 10).trans_lt (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp23
  have htEll_gt : 3 < p.tEllDagger := by
    rw [p.tEllDagger_def, htSSl, heps, hkm1, hk2, ← Real.log_mul (by norm_num) (by norm_num),
      show (1 / (50 / 3 : ℝ)) * ((1 + 10) / 10) = (500 / 33 : ℝ)⁻¹ by norm_num, Real.log_inv]
    nlinarith
  have hs_up : s (1 / 20) ≤ 1 / 100 := by
    have hup := affine_ode_upper (t0 := 0) (t1 := 1 / 20) (A := 199) (B := 1) (u0 := 1)
      (by norm_num) (by norm_num) (h.continuousOn_s.mono Icc_subset_Ici_self)
      (fun r hr ↦ h.hasDerivAt_s hr.1) (fun r hr ↦ by
        have hr0 : 0 ≤ r := hr.1.le
        have hc1 : c r ≤ 1 := by linarith [h.s_add_c_le_s0 hr0, h.s_nonneg hr0, hs0]
        have hsc := mul_le_of_le_one_right (h.s_nonneg hr0) hc1
        rw [p.mmDriftS_def, hk1, he0, hkm1]; linarith) (by rw [h.s_zero, hs0])
    have hexp9 := exp_neg_le_pow_of_nat_le (x := 199 * (1 / 20 - 0 : ℝ)) (n := 9) (by norm_num)
    nlinarith [show (1 - 1 / 199 : ℝ) * (2 / 5) ^ 9 + 1 / 199 ≤ 1 / 100 by norm_num]
  have hc_low : (2 / 11 : ℝ) < c (1 / 20) := by
    let v : ℝ → ℝ := fun r ↦ (50 / 47 : ℝ) * (Real.exp (-12 * r) - Real.exp (-200 * r))
    have hv_d : ∀ r, HasDerivAt v (-12 * v r + 200 * Real.exp (-200 * r)) r := fun r ↦ by
      refine (((((hasDerivAt_id' r).const_mul (-12)).congr_deriv (mul_one _)).exp.sub
        (((hasDerivAt_id' r).const_mul (-200)).congr_deriv (mul_one _)).exp).const_mul
        (50 / 47)).congr_deriv ?_; dsimp only [v]; ring
    have hc_ge_v := ODE.ode_comparison_le_of_le (a := 0) (b := 1 / 20) (K := 0)
      (F := fun r y ↦ -12 * y + 200 * Real.exp (-200 * r)) le_rfl
      (fun r _ ↦ (hv_d r).continuousAt.continuousWithinAt)
      (h.continuousOn_c.mono Icc_subset_Ici_self) (fun r _ ↦ hv_d r)
      (fun r hr ↦ h.hasDerivAt_c hr.1) (fun _ _ _ _ hy ↦ by nlinarith) (fun _ _ ↦ le_rfl)
      (fun r hr ↦ by
        have hr0 : 0 ≤ r := hr.1.le; have hs_ge := h.s_ge_s0_exp hr0
        rw [hs0, hk1, he0, show (-1 : ℝ) * 200 * r = -200 * r by ring] at hs_ge
        have hs_le : s r ≤ 1 := by simpa only [hs0] using h.s_le_s0 hr0
        rw [p.mmDriftC_def, hk1, he0, hkm1, hk2]; nlinarith [h.c_nonneg hr0])
      (by simp [v, h.c_zero]) (1 / 20) ⟨by norm_num, le_rfl⟩
    have hexp35 : (2 / 5 : ℝ) ≤ Real.exp (-(12 * (1 / 20 : ℝ))) := by
      linarith [Real.add_one_le_exp (-(12 * (1 / 20 : ℝ)))]
    have hexp10 := exp_neg_le_pow_of_nat_le (x := 200 * (1 / 20 : ℝ)) (n := 10) (by norm_num)
    dsimp only [v] at hc_ge_v
    linarith [show (2 / 11 : ℝ) < (50 / 47 : ℝ) * (2 / 5 - (2 / 5) ^ 10) by norm_num]
  have htc_lt : h.tCross < 1 / 20 := by
    by_contra hge; push Not at hge
    have hg_le : p.qssManifold (s (1 / 20)) ≤ 2 / 11 := by
      have hs_nn := h.s_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [p.qssManifold_def, hkm, he0, div_le_iff₀ (by linarith)]; nlinarith
    linarith [h.c_le_qssManifold_of_le_tCross (by norm_num) hge]
  have hs_lt : s p.tEllDagger < h.sCross :=
    h.strictAntiOn_s (mem_Ici.mpr h.tCross_pos.le) (mem_Ici.mpr (by linarith)) (by linarith)
  refine ⟨by rw [heps]; norm_num, by rw [hratio, heps]; nlinarith, htEll_gt, htc_lt,
    div_lt_div_of_pos_right (by linarith) p.hs0, ?_⟩
  rw [show p.k1 * p.km / (p.epsSSl * p.k2) = (500 / 33 : ℝ)⁻¹ by
      rw [hk1, hkm, heps, hk2]; norm_num,
    Real.log_inv, hk2, hk1, hkm, hs0, heps, div_one]
  linarith [h.s_nonneg (by linarith : 0 ≤ p.tEllDagger)]

/-! ### 5. `Proposition~\ref{stuplem}` Without `t_cross ≤ t_u^\dagger(q)` (TeX L875–883) -/

/-- Parameter set `(s₀, e₀, k₁, k_{-1}, k₂) = (1/1000, 1, 1, 1/1000, 1)` refuting
`t_cross ≤ t_u^\dagger(q)` and the first inequality of `\eqref{redinitvalest}` at `q = 99/100`. -/
def errataStuplemKinetics : Kinetics :=
  ⟨1 / 1000, 1, 1, 1 / 1000, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataStuplemKinetics`. -/
theorem errataStuplemKinetics_def :
    errataStuplemKinetics.s0 = 1 / 1000 ∧ errataStuplemKinetics.e0 = 1 ∧
    errataStuplemKinetics.k1 = 1 ∧ errataStuplemKinetics.km1 = 1 / 1000 ∧
    errataStuplemKinetics.k2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma errataStuplem_c_lt_qss {s c : ℝ → ℝ} (h : errataStuplemKinetics.IsMMSolution s c)
    {T : ℝ} (hT_pos : 0 < T) (hT_lt : T < 41 / 50) :
    c T < errataStuplemKinetics.qssManifold (s T) := by
  let p := errataStuplemKinetics; obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataStuplemKinetics_def
  have hkm : p.km = 1001 / 1000 := by rw [p.km_def, hkm1, hk2, hk1]; norm_num
  let u : ℝ → ℝ := fun r ↦ (1 / 1002001 : ℝ) * (1 - Real.exp (-(1001 / 1000) * r)) +
    (1 / 1001 : ℝ) * r * Real.exp (-(1001 / 1002) * r)
  have hu_d : ∀ r, HasDerivAt u (-(1001 / 1000 : ℝ) * u r +
      ((1 / 1001000 : ℝ) + (1 / 1001 : ℝ) * Real.exp (-(1001 / 1002) * r)) +
      (1 / 501000 : ℝ) * r * Real.exp (-(1001 / 1002) * r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun v ↦ (1 / 1002001 : ℝ) * (1 - Real.exp (-(1001 / 1000) * v)))
        ((1 / 1001000 : ℝ) * Real.exp (-(1001 / 1000) * r)) r :=
      (((hasDerivAt_const r 1).sub (((hasDerivAt_id' r).const_mul (-(1001 / 1000 : ℝ))).congr_deriv
        (mul_one _)).exp).const_mul (1 / 1002001 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v ↦ (1 / 1001 : ℝ) * v * Real.exp (-(1001 / 1002) * v))
        ((1 / 1001 : ℝ) * Real.exp (-(1001 / 1002) * r) -
          (1 / 1002 : ℝ) * r * Real.exp (-(1001 / 1002) * r)) r :=
      ((((hasDerivAt_id' r).const_mul (1 / 1001 : ℝ)).congr_deriv (mul_one _)).mul
        (((hasDerivAt_id' r).const_mul (-(1001 / 1002 : ℝ))).congr_deriv
          (mul_one _)).exp).congr_deriv (by ring)
    refine (h1.add h2).congr_deriv ?_; dsimp only [u]; ring
  have hc_le_u : c T ≤ u T := ODE.ode_comparison_le_of_le (a := 0) (b := T) (K := 0)
    (F := fun r y ↦ -(1001 / 1000 : ℝ) * y + s r) le_rfl
    (h.continuousOn_c.mono Icc_subset_Ici_self) (fun r _ ↦ (hu_d r).continuousAt.continuousWithinAt)
    (fun r hr ↦ h.hasDerivAt_c hr.1) (fun r _ ↦ hu_d r) (fun _ _ _ _ hy ↦ by nlinarith)
    (fun r hr ↦ by
      rw [p.mmDriftC_def, hk1, he0, hkm1, hk2]
      nlinarith [mul_nonneg (h.s_nonneg hr.1.le) (h.c_nonneg hr.1.le)])
    (fun r hr ↦ by
      have hsup := h.s_le_upperExp hr.1.le
      rw [hs0, hk1, he0, hkm1, hk2, hkm, show -(1 * 1 * (1001 / 1000 : ℝ) /
        (1001 / 1000 + 1 / 1000)) * r = -(1001 / 1002 : ℝ) * r by ring] at hsup
      linarith only [hsup, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 501000) hr.1.le)
        (Real.exp_pos (-(1001 / 1002 : ℝ) * r)).le])
    (by simp [u, h.c_zero]) T ⟨hT_pos.le, le_rfl⟩
  have hu_lt_g : u T < p.qssManifold (s T) := by
    have hs_ge : (1 / 1000 : ℝ) * Real.exp (-T) ≤ s T := by
      simpa only [hs0, hk1, he0, neg_mul, one_mul] using h.s_ge_s0_exp hT_pos.le
    have hg_ge : (500 / 501 : ℝ) * ((1 / 1000 : ℝ) * Real.exp (-T)) ≤ p.qssManifold (s T) := by
      have hg_mono := p.strictMonoOn_qssManifold.monotoneOn
        (mem_Ici.mpr (by positivity)) (h.s_nonneg hT_pos.le) hs_ge
      rw [p.qssManifold_def, he0, one_mul] at hg_mono
      have hexp1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      refine le_trans ((le_div_iff₀ (by linarith [p.km_pos, Real.exp_pos (-T)])).mpr
        (by rw [hkm]; nlinarith [Real.exp_pos (-T)])) hg_mono
    have hexpT : Real.exp T ≤ 50 / 9 :=
      (Real.exp_bound_div_one_sub_of_interval hT_pos.le (by linarith)).trans
        ((div_le_iff₀ (by linarith)).mpr (by norm_num; linarith))
    have hexp_aT : Real.exp ((1 / 1002 : ℝ) * T) ≤ 1000 / 999 :=
      (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
        ((div_le_iff₀ (by linarith)).mpr (by norm_num; linarith))
    have hterm1 : (1 / 1002001 : ℝ) * (1 - Real.exp (-(1001 / 1000) * T)) ≤
        ((1 / 1000 : ℝ) * Real.exp (-T)) * ((1 / 1001 : ℝ) * T * Real.exp T) := by
      have h1 : (1 / 1002001 : ℝ) * (1 - Real.exp (-(1001 / 1000) * T)) ≤
          (1 / 1001000 : ℝ) * T * (Real.exp (-T) * Real.exp T) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        linarith [Real.add_one_le_exp (-(1001 / 1000 : ℝ) * T)]
      exact h1.trans_eq (by ring)
    have hterm2 : (1 / 1001 : ℝ) * T * Real.exp (-(1001 / 1002) * T) =
        ((1 / 1000 : ℝ) * Real.exp (-T)) * ((1000 / 1001 : ℝ) * T * Real.exp ((1 / 1002) * T)) := by
      rw [show -(1001 / 1002 : ℝ) * T = -T + (1 / 1002) * T by ring, Real.exp_add]; ring
    have hcoef : (1 / 1001 : ℝ) * T * Real.exp T +
        (1000 / 1001 : ℝ) * T * Real.exp ((1 / 1002) * T) < 500 / 501 := by
      nlinarith only [hT_pos, hT_lt, hexpT, hexp_aT]
    have hu_le : u T ≤ ((1 / 1000 : ℝ) * Real.exp (-T)) * ((1 / 1001 : ℝ) * T * Real.exp T +
        (1000 / 1001 : ℝ) * T * Real.exp ((1 / 1002) * T)) := by
      dsimp only [u]; linarith only [hterm1, hterm2]
    linarith only [hu_le, hg_ge,
      mul_lt_mul_of_pos_left hcoef (by positivity : 0 < (1 / 1000 : ℝ) * Real.exp (-T))]
  exact hc_le_u.trans_lt hu_lt_g

/-- On `errataStuplemKinetics` with `q = 99/100`, `ε_{SSl} < 1` and
`ε_{SSl} log(1 + C* / (q ε_{SSl})) < q` hold, yet `t_u^\dagger(q) < t_cross` and
`(s₀ - s(t_u^\dagger(q))) / s₀ < (s₀ - s_cross) / s₀`. -/
theorem errataStuplemKinetics_erratum {s c : ℝ → ℝ}
    (h : errataStuplemKinetics.IsMMSolution s c) :
    let p := errataStuplemKinetics; let q : ℝ := 99 / 100
    0 < q ∧ q < 1 ∧ p.epsSSl < 1 ∧
    p.epsSSl * Real.log (1 + p.cStar / (q * p.epsSSl)) < q ∧
    p.tUDagger q < h.tCross ∧
    (p.s0 - s (p.tUDagger q)) / p.s0 < (p.s0 - h.sCross) / p.s0 := by
  intro p q; obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataStuplemKinetics_def
  have hkm : p.km = 1001 / 1000 := by rw [p.km_def, hkm1, hk2, hk1]; norm_num
  have heps : p.epsSSl = 500 / 501 := by rw [p.epsSSl_def, hkm, he0, hs0]; norm_num
  have htSSl : p.tSSl = 500 / 501 := by rw [p.tSSl_def, hkm, hk1, hs0]; norm_num
  have hcStar : p.cStar = 251001 / 250250 := by rw [p.cStar_def, hk1, hkm, hs0, hk2]; norm_num
  have hlog_lt : Real.log (1 + p.cStar / (q * p.epsSSl)) < 4 / 5 := by
    have harg : 1 + p.cStar / (q * p.epsSSl) < 827 / 375 := by rw [hcStar, heps]; norm_num [q]
    exact (Real.log_lt_iff_lt_exp (by rw [hcStar, heps]; norm_num [q])).mpr
      (harg.trans_le (by linarith [exp_ge_taylor4 (x := (4 / 5 : ℝ)) (by norm_num)]))
  have hT_pos : 0 < p.tUDagger q := p.tUDagger_pos (by norm_num [q])
  have hT_lt : p.tUDagger q < 41 / 50 := by
    rw [p.tUDagger_def, htSSl, show 1 + (1 / p.epsSSl) * (p.cStar / q) =
      1 + p.cStar / (q * p.epsSSl) by ring]
    nlinarith [show (500 / 501 : ℝ) * (1 / q) = 50000 / 49599 by norm_num [q]]
  have htc_gt : p.tUDagger q < h.tCross := by
    by_contra hle; push Not at hle
    linarith only [errataStuplem_c_lt_qss h hT_pos hT_lt, h.qssManifold_le_c_of_tCross_le hle]
  have hs_lt : h.sCross < s (p.tUDagger q) :=
    h.strictAntiOn_s (mem_Ici.mpr hT_pos.le) (mem_Ici.mpr h.tCross_pos.le) htc_gt
  exact ⟨by norm_num [q], by norm_num [q], by rw [heps]; norm_num,
    (mul_lt_mul_of_pos_left hlog_lt p.epsSSl_pos).trans (by rw [heps]; norm_num [q]),
    htc_gt, div_lt_div_of_pos_right (sub_lt_sub_left hs_lt p.s0) p.hs0⟩

/-! ### 6. `Lemma~\ref{enclose}` and `Remark~\ref{mmlowredest2}` (TeX L1108, L1151–1156) -/

/-- Counterexample to the `1/√2` upper bounds in `Lemma~\ref{enclose}` (`\eqref{mmbothest}`) and
`Remark~\ref{mmlowredest2}` (`\eqref{mmlowredest2}`), plus refutation of step `L1152 ≤ L1154` when
`k₂ > k_{-1} + k₁ s₀`, on `errataApproachKinetics` at `t = 14`. -/
theorem errataApproachKinetics_enclose_erratum {s c : ℝ → ℝ}
    (h : errataApproachKinetics.IsMMSolution s c) :
    let p := errataApproachKinetics
    h.tCross ≤ 14 ∧
    p.reducedDrift (s 14) + (1 / Real.sqrt 2) * p.k1 * p.e0 * p.s0 *
        ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
        (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2) < p.mmDriftS (s 14) (c 14) ∧
    p.k1 * p.k2 * p.e0 * s 14 / (p.km1 + p.k2 + p.k1 * s 14) +
      (1 / Real.sqrt 2) * p.k1 * p.e0 * p.s0 *
        ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
        (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2) < p.k2 * c 14 ∧
    p.k1 * p.e0 * p.s0 * ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
        (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2) <
      p.k1 * p.k2 * p.e0 * p.s0 / (p.km1 + p.k2 + p.k1 * p.s0) *
        (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2) := by
  intro p; obtain ⟨htc, hs_ge, hL_lo⟩ := errataApproachKinetics_at_14 h
  obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataApproachKinetics_def
  let L0 : ℝ := (4343 / 5306040000 : ℝ) / (103 / 100) * (1 - (2 / 5) ^ 8)
  let M : ℝ := (1 / 50 : ℝ) * (1 / 100) * (1 / 102) * (100 / 10201)
  have hL_bound : (93 / 5000 : ℝ) * L0 ≤ (p.km1 + p.k1 * s 14) * (c 14 - p.qssManifold (s 14)) :=
    mul_le_mul (by rw [hkm1, hk1]; linarith) hL_lo (by norm_num) (by rw [hkm1, hk1]; linarith)
  have hsqrt_gt : M / Real.sqrt 2 < (93 / 5000 : ℝ) * L0 := by
    have hsq : (M / Real.sqrt 2) ^ 2 < ((93 / 5000 : ℝ) * L0) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; dsimp only [M, L0]; norm_num
    nlinarith [hsq, show 0 ≤ M / Real.sqrt 2 by dsimp only [M]; positivity,
      show 0 ≤ (93 / 5000 : ℝ) * L0 by dsimp only [L0]; norm_num]
  have hid_extra : (1 / Real.sqrt 2) * p.k1 * p.e0 * p.s0 *
        ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
        (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2) = M / Real.sqrt 2 := by
    dsimp only [M]; rw [hk1, he0, hs0, hkm1, hk2]; ring
  have hs14_split : p.mmDriftS (s 14) (c 14) = p.reducedDrift (s 14) +
      (p.km1 + p.k1 * s 14) * (c 14 - p.qssManifold (s 14)) := by
    rw [← p.mmDriftS_qssManifold (by linarith [p.km_pos, h.s_nonneg (by norm_num : (0 : ℝ) ≤ 14)]),
      p.mmDriftS_def, p.mmDriftS_def]; ring
  have hc14_split : p.k2 * c 14 = p.k1 * p.k2 * p.e0 * s 14 / (p.km1 + p.k2 + p.k1 * s 14) +
      p.k2 * (c 14 - p.qssManifold (s 14)) := by rw [p.qssManifold_eq_rate]; ring
  have hk2_L : M / Real.sqrt 2 < p.k2 * (c 14 - p.qssManifold (s 14)) := by
    rw [hk2, one_mul]; linarith [hL_lo, hsqrt_gt, show (0 : ℝ) < L0 by dsimp only [L0]; norm_num]
  exact ⟨by linarith, by linarith, by linarith, by rw [hk1, he0, hs0, hkm1, hk2]; norm_num⟩

end Kinetics

/-! ### 7. `Lemma~\ref{slowestlem}` Part (b) Without `b < c` (TeX L1180) -/

/-- Counterexample to `Lemma~\ref{slowestlem}` part (b) when `b < c` is omitted:
with `a = 1, b = 2, c = 1, t₀ = 0, x₀ = 1`, `x₀ > a b / (c - b) = -2`, yet `x` is strictly
increasing on `[0, ∞)` and `x(10) - y(10) ≥ 10 > 8 = b (x₀ + a)² / (a c)`. -/
theorem errata_slowestlem_b_counterexample :
    ∃ (a b c t0 x0 : ℝ) (x y : ℝ → ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ c < b ∧ a * b / (c - b) < x0 ∧ x t0 = x0 ∧ y t0 = x0 ∧
      (∀ t ∈ Ici t0, 0 < x t ∧ HasDerivWithinAt x (-c * x t / (x t + a) + b) (Ici t0) t) ∧
      (∀ t ∈ Ici t0, 0 < y t ∧ HasDerivWithinAt y (-c * y t / (y t + a)) (Ici t0) t) ∧
      StrictMonoOn x (Ici t0) ∧ ∃ t ∈ Ioi t0, b * (x0 + a) ^ 2 / (a * c) < x t - y t := by
  let v : ℝ → ℝ := fun z ↦ -z / (z + 1) + 2
  have hv : ContDiffOn ℝ 1 v (Ioi (0 : ℝ)) :=
    (contDiffOn_id.neg.div (contDiffOn_id.add contDiffOn_const) fun z hz ↦ by
      have := mem_Ioi.mp hz; simp only [id_eq]; positivity).add contDiffOn_const
  obtain ⟨J, x, hJ_open, hJ_ord, h0J, hx0, hx_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_Ioi hv (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  have hlin_bds : ∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, t ∈ J) →
      1 + T ≤ x T ∧ x T ≤ 1 + 2 * T := fun T hT hsub ↦ by
    have hcont : ContinuousOn x (Icc 0 T) :=
      fun r hr ↦ (hx_sol r (hsub r hr)).2.continuousAt.continuousWithinAt
    have hd : ∀ r ∈ Ioo 0 T, HasDerivAt x (v (x r)) r :=
      fun r hr ↦ (hx_sol r (hsub r (Ioo_subset_Icc_self hr))).2
    have hpos : ∀ r ∈ Ioo 0 T, 0 < x r :=
      fun r hr ↦ mem_Ioi.mp (hx_sol r (hsub r (Ioo_subset_Icc_self hr))).1
    have hlow := linear_lower_of_deriv_ge (a := 0) (b := T) (c := 1) hT hcont hd fun r hr ↦ by
      have := hpos r hr; dsimp [v]; rw [neg_div]
      linarith [(div_lt_one (by linarith)).mpr (by linarith : x r < x r + 1)]
    have hhi := linear_upper_of_deriv_le (a := 0) (b := T) (c := 2) hT hcont hd fun r hr ↦ by
      have := hpos r hr; dsimp [v]; rw [neg_div]
      linarith [div_nonneg this.le (by linarith : 0 ≤ x r + 1)]
    rw [hx0] at hlow hhi; exact ⟨by linarith, by linarith⟩
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      have hb_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε)
        (hlub.1 (hball (by simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε)))
      have hIco : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
        (hescape hbdd (Icc 1 (1 + 2 * sSup J)) isCompact_Icc
          fun _ hz ↦ mem_Ioi.mpr (by linarith [hz.1]))).exists
      have := hlin_bds t ht_Ioo.1.le fun r hr ↦ hIco ⟨hr.1, hr.2.trans_lt ht_Ioo.2⟩
      exact ht_notK ⟨by linarith, by linarith [ht_Ioo.2]⟩
    intro t ht; obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  let py : Kinetics :=
    ⟨1, 2, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let y : ℝ → ℝ := py.lambertReducedSol 1 0 1
  have hy_sol := py.isReducedMMSolFrom_lambertReducedSol (z0 := 1) zero_lt_one 0
  have hx_strict : StrictMonoOn x (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hx_sol t (hIci_sub ht)).2.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hx_sol t (hIci_sub ht.le)).2.deriv]
        have hxpos : 0 < x t := mem_Ioi.mp (hx_sol t (hIci_sub ht.le)).1
        dsimp only [v]; rw [neg_div]
        linarith [(div_lt_one (by linarith)).mpr (by linarith : x t < x t + 1)])
  refine ⟨1, 2, 1, 0, 1, x, y, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hx0,
    hy_sol.init, fun t ht ↦ ⟨mem_Ioi.mp (hx_sol t (hIci_sub ht)).1,
      (hx_sol t (hIci_sub ht)).2.hasDerivWithinAt.congr_deriv (by dsimp only [v]; ring)⟩,
    fun t ht ↦ ⟨hy_sol.pos ht, (hy_sol.hasDerivWithinAt ht).congr_deriv (by
      rw [py.reducedDrift_def, show py.vInfty = 1 by norm_num [py, Kinetics.vInfty_def],
        show py.km = 1 by norm_num [py, Kinetics.km_def]]; ring)⟩,
    hx_strict, 10, by norm_num, by linarith [(hlin_bds 10 (by norm_num)
      fun _ hr ↦ hIci_sub hr.1).1, hy_sol.le_init (t := 10) (by norm_num)]⟩

end Papers.arxiv_2305_12602
