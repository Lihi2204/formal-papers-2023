module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.SlowDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization Notes and Counterexamples (Part 2: Slow-Dynamics Estimates)

Analytical counterexamples on genuine `Kinetics` parameters and real ODE trajectories for the
slow-dynamics propositions in Section 3.3 of Eilertsen, Schnell, and Walcher (`arXiv:2305.12602`):
1. `Proposition~\ref{penultimatepropone}` (`\eqref{mmbothestapp}`, `\eqref{sandwich}`,
   `\eqref{lockup}`):
   - Extra `k₁` factor in the literal upper comparison ODE `\eqref{mmbothestapp}` breaks
     `\eqref{sandwich}` (`errataProp10K1Kinetics`, `errata_penultimatepropone_k1_sandwich`).
   - With `k₁ = 1` and `ε_L < 1`, the `√2` factor in `\eqref{mmbothestapp}` still breaks
     `\eqref{lockup}` (`errataProp10Sqrt2Kinetics`, `errata_penultimatepropone_sqrt2_lockup`).
   - Even for the repaired upper ODE `IsUpperLinearSlowSol`, `\overline{s} - s ≤ s₀ ε_L` in
     `\eqref{lockup}` fails without `ε_L ≤ 1` (`errataProp10LargeEpsKinetics`,
     `errata_penultimatepropone_repaired_without_epsL_le_one`).
2. `Proposition~\ref{penultimatepropeleven}` (`\eqref{mmnwest}`, `\eqref{sandwich2}`):
   - Extra `k₁` factor in the literal upper isocline ODE `\eqref{mmnwest}` breaks
     `\eqref{sandwich2}` and falls below the repaired Lambert $W$ upper bound
     (`errataProp10K1Kinetics`, `errata_penultimatepropeleven_k1_sandwich`).
3. `Proposition~\ref{penultimateproptwelve}` (`\eqref{epslwdef}`):
   - For every `δ ∈ (δ^*, 1)`, `δ / (1 - δ) ≤ δ^* / (1 - δ^*)` is strictly reversed
     (`errata_penultimateproptwelve_delta_ineq`).
   - Consequently `\overline{s}_δ(t) - \underline{s}(t) ≤ s₀ ε_W` fails for `δ > δ^*`
     (`errataProp12Kinetics`, `errata_penultimateproptwelve_epsW_counterexample`).

## Main declarations

- Counterexample kinetics parameters: `Papers.arxiv_2305_12602.errataProp10K1Kinetics`,
  `errataProp10Sqrt2Kinetics`, `errataProp10LargeEpsKinetics`, `errataProp12Kinetics` (with
  `_def` lemmas).
- `errata_penultimatepropone_k1_sandwich`, `errata_penultimatepropone_sqrt2_lockup`,
  `errata_penultimatepropone_repaired_without_epsL_le_one`.
- `errata_penultimatepropeleven_k1_sandwich`.
- `errata_penultimateproptwelve_delta_ineq`, `errata_penultimateproptwelve_epsW_counterexample`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`), §3.3
  (`Proposition~\ref{penultimatepropone}`, `Proposition~\ref{penultimatepropeleven}`,
  `Proposition~\ref{penultimateproptwelve}`), formalized under standard Lean axioms. Existence
  and uniqueness of the underlying trajectories `(s, c)` and `sBar` follow unconditionally from
  `Kinetics.existsUnique_mmSolution` and `Kinetics.existsUnique_upperLinearSlowSol`.

## Formalization Notes

- Refutes the literal `\eqref{mmbothestapp}`, `\eqref{sandwich}`, `\eqref{lockup}`,
  `\eqref{mmnwest}`, `\eqref{sandwich2}`, and `\eqref{epslwdef}` statements in §3.3 as well as
  the upper `\eqref{lockup}` bound when `ε_L > 1` (repaired in `SlowDynamics.lean`).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

/-! ### 1. Private Exponential, ODE Comparison, and Crossing-Time Helpers -/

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

private lemma linear_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hle : ∀ r ∈ Ioo a b, c ≤ f' r) : f a + c * (b - a) ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt; · linarith
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf hd
  have hcr := hle r hr; rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hcr; linarith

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

private lemma clampedDrift_oneSided_lip {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b : ℝ)
    {u₁ u₂ : ℝ} (hu : u₂ ≤ u₁) :
    (-c * max u₁ 0 / (max u₁ 0 + a) + b) - (-c * max u₂ 0 / (max u₂ 0 + a) + b) ≤
      (c / a) * (u₁ - u₂) := by
  set p₁ : ℝ := max u₁ 0; set p₂ : ℝ := max u₂ 0
  have hp₁ : 0 ≤ p₁ := le_max_right _ _; have hp₂ : 0 ≤ p₂ := le_max_right _ _
  have hden₁ : 0 < p₁ + a := by linarith
  have hden₂ : 0 < p₂ + a := by linarith
  have hid : (-c * p₁ / (p₁ + a) + b) - (-c * p₂ / (p₂ + a) + b) =
      -(c * a) * (p₁ - p₂) / ((p₁ + a) * (p₂ + a)) := by
    field_simp [hden₁.ne', hden₂.ne']; ring
  have hp_le : p₂ ≤ p₁ := max_le_max hu le_rfl
  rw [hid]
  have hnonpos : -(c * a) * (p₁ - p₂) / ((p₁ + a) * (p₂ + a)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos hc ha).le) (sub_nonneg.mpr hp_le)) (mul_pos hden₁ hden₂).le
  exact hnonpos.trans (mul_nonneg (div_pos hc ha).le (sub_nonneg.mpr hu))

private lemma eventually_pos_nhdsGT_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {t0 d : ℝ}
    (hd : HasDerivWithinAt f d (Ici t0) t0) (hd_pos : 0 < d) (hf0 : f t0 = 0) :
    ∀ᶠ t in 𝓝[>] t0, 0 < f t := by
  have htend : Tendsto (slope f t0) (𝓝[>] t0) (𝓝 d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hsub : Ici t0 \ {t0} = Ioi t0 := by
      ext x; exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun hx ↦ ⟨hx.le, hx.ne'⟩⟩
    rwa [hsub] at h
  filter_upwards [htend.eventually (lt_mem_nhds hd_pos), eventually_mem_nhdsWithin] with t hst ht
  rw [slope_def_field, hf0, sub_zero] at hst
  exact (div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hst

private lemma s_tCross_ge_of_uppertime {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1) {n : ℕ}
    (hc_lt : 4 * p.cStar < (27 / 10 : ℝ) ^ n) (hq_bnd : 4 * (1 - q) * (n : ℝ) < 1)
    (heps1 : p.epsSSl < 1 / 4) (heps2 : p.epsSSl ≤ (9 / 16 : ℝ) * (q * (1 - q)) ^ 2) :
    q * p.s0 ≤ s h.tCross := by
  have hq0 : 0 < q := by linarith
  have hlog_q_le : q * Real.log (1 / q) ≤ 1 - q := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hq0)) hq0.le
    rw [show q * (1 / q - 1) = 1 - q by field_simp [hq0.ne']] at h1; exact h1
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs; linarith
  have hlog_c_lt : Real.log (4 * p.cStar) < n := by
    rcases eq_or_ne n 0 with rfl | hn
    · linarith [p.one_lt_cStar]
    · have hpow := pow_lt_pow_left₀ hexp1 (by norm_num) hn
      rw [← Real.exp_nat_mul, mul_one] at hpow
      exact (Real.log_lt_log (by linarith [p.cStar_pos]) (hc_lt.trans hpow)).trans_eq
        (Real.log_exp _)
  have hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1 := by
    have hlog_c_pos : 0 < Real.log (4 * p.cStar) := Real.log_pos (by linarith [p.one_lt_cStar])
    have h1 : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) ≤
        4 * (1 - q) * Real.log (4 * p.cStar) := by
      nlinarith [hlog_q_le, hlog_c_pos]
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr hq1)]
  have hexp_neg1 : p.epsSSl < Real.exp (-1) := by
    have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
      have hb := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
    have h1 : Real.exp 1 < 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg, ← one_div]
    exact heps1.trans (one_div_lt_one_div_of_lt (Real.exp_pos 1) h1)
  have heps2_crit : p.epsSSl ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2 := by
    have hlog_ge : 1 - q ≤ Real.log (1 / q) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hq0)
      rwa [inv_div, div_one] at h1
    have hq_prod : q * (1 - q) ≤ q * Real.log (1 / q) := mul_le_mul_of_nonneg_left hlog_ge hq0.le
    have hsq : (q * (1 - q)) ^ 2 ≤ (q * Real.log (1 / q)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)) hq_prod 2
    nlinarith
  obtain ⟨hs_ud, htc_u, hu_ud⟩ :=
    h.uppertime_criteria hq_half hq1 hq_cond hexp_neg1 heps2_crit
  exact hs_ud.trans (h.strictAntiOn_s.antitoneOn (mem_Ici.mpr h.tCross_pos.le)
    (mem_Ici.mpr (h.tCross_pos.le.trans (htc_u.trans hu_ud))) (htc_u.trans hu_ud))

/-! ### 2. `Proposition~\ref{penultimatepropone}` Errata (TeX L1251–1271) -/

/-- Counterexample parameters `(s₀, e₀, k₁, k_{-1}, k₂) = (1, 1/10000, 10, 1, 1)` (`k₁ = 10`)
refuting the literal `k₁` upper comparison ODEs `\eqref{mmbothestapp}` and `\eqref{mmnwest}`. -/
def errataProp10K1Kinetics : Kinetics :=
  ⟨1, 1 / 10000, 10, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataProp10K1Kinetics`. -/
theorem errataProp10K1Kinetics_def :
    errataProp10K1Kinetics.s0 = 1 ∧ errataProp10K1Kinetics.e0 = 1 / 10000 ∧
    errataProp10K1Kinetics.k1 = 10 ∧ errataProp10K1Kinetics.km1 = 1 ∧
    errataProp10K1Kinetics.k2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma errataProp10K1Kinetics_vals :
    errataProp10K1Kinetics.km = 1 / 5 ∧ errataProp10K1Kinetics.vInfty = 1 / 10000 ∧
    errataProp10K1Kinetics.epsSSl = 1 / 12000 ∧ errataProp10K1Kinetics.epsRS = 1 / 2000 ∧
    errataProp10K1Kinetics.cStar = 72 := by
  norm_num [errataProp10K1Kinetics, Kinetics.km_def, Kinetics.vInfty_def,
    Kinetics.epsSSl_def, Kinetics.epsRS_def, Kinetics.cStar_def]

/-- Counterexample to `\eqref{sandwich}` for the literal `\eqref{mmbothestapp}` upper ODE with
extra `k₁` factor (`Proposition~\ref{penultimatepropone}`): on `errataProp10K1Kinetics`,
`\overline{s}_{\mathrm{lit}}(t) < s(t)` at some `t ≥ t_cross`. -/
theorem errata_penultimatepropone_k1_sandwich {s c : ℝ → ℝ}
    (h : errataProp10K1Kinetics.IsMMSolution s c) :
    let p := errataProp10K1Kinetics
    ∃ sBar_lit : ℝ → ℝ,
      sBar_lit h.tCross = s h.tCross ∧
      (∀ t ∈ Ici h.tCross, 0 < sBar_lit t ∧
        HasDerivWithinAt sBar_lit
          (-p.k1 * p.k2 * p.e0 * sBar_lit t / (p.km + sBar_lit t) +
            Real.sqrt 2 * p.k1 * p.e0 * p.s0 *
              ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
              (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2))
          (Ici h.tCross) t) ∧
      ∃ t ∈ Ici h.tCross, sBar_lit t < s t := by
  intro p
  obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataProp10K1Kinetics_def
  obtain ⟨hkm, hv, heps, _, hcStar⟩ := errataProp10K1Kinetics_vals
  let b_lit : ℝ := Real.sqrt 2 * p.k1 * p.e0 * p.s0 *
    ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
    (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2)
  have hb_pos : 0 < b_lit := by
    dsimp only [b_lit]
    positivity [Real.sqrt_pos.mpr zero_lt_two, p.hk1, p.he0, p.hs0, p.hkm1, p.hk2]
  have hc_pos : 0 < p.k1 * p.k2 * p.e0 := by positivity [p.hk1, p.hk2, p.he0]
  have hsTilde_pos : 0 < s h.tCross := h.s_pos h.tCross_pos.le
  obtain ⟨sBar_lit, hsBar_sol, -⟩ := Kinetics.existsUnique_shiftedUpperSlowSol
    p.km_pos hb_pos hc_pos h.tCross hsTilde_pos
  have hsBar_eq : sBar_lit h.tCross = s h.tCross ∧
      ∀ t ∈ Ici h.tCross, 0 < sBar_lit t ∧
        HasDerivWithinAt sBar_lit
          (-p.k1 * p.k2 * p.e0 * sBar_lit t / (p.km + sBar_lit t) + b_lit)
          (Ici h.tCross) t := by
    refine ⟨hsBar_sol.init, fun t ht ↦ ⟨hsBar_sol.pos ht, ?_⟩⟩
    exact (hsBar_sol.hasDerivWithinAt ht).congr_deriv (by rw [add_comm p.km]; ring)
  refine ⟨sBar_lit, hsBar_eq.1, hsBar_eq.2, ?_⟩
  have hs_lo : (97 / 100 : ℝ) ≤ s h.tCross := by
    have hge := s_tCross_ge_of_uppertime h (q := 97 / 100) (by norm_num) (by norm_num) (n := 6)
      (by rw [hcStar]; norm_num) (by norm_num) (by rw [heps]; norm_num) (by rw [heps]; norm_num)
    simpa only [hs0, mul_one] using hge
  have hs_hi : s h.tCross ≤ 1 := by simpa only [hs0] using h.s_le_s0 h.tCross_pos.le
  let d : ℝ := p.reducedDrift (s h.tCross) -
    (-p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross) + b_lit)
  have hd_pos : 0 < d := by
    have h1 : -(1 / 12000 : ℝ) ≤ p.reducedDrift (s h.tCross) := by
      rw [p.reducedDrift_def, hv, hkm, le_div_iff₀ (by linarith)]
      nlinarith
    have h2 : -p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross) ≤ -(97 / 117000 : ℝ) := by
      rw [hk1, hk2, he0, hkm, div_le_iff₀ (by linarith)]
      nlinarith
    have hsqrt2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hb_lt : b_lit < 1 / 2000000 := by
      have hid : b_lit = Real.sqrt 2 * (11 / 48000000) := by
        dsimp only [b_lit]; rw [hk1, he0, hs0, hkm1, hk2]; ring
      rw [hid]; linarith
    dsimp only [d]; linarith
  have hs_deriv : HasDerivWithinAt s (p.reducedDrift (s h.tCross)) (Ici h.tCross) h.tCross := by
    have hd := (h.hasDerivWithinAt_s h.tCross_pos.le).mono (Ici_subset_Ici.mpr h.tCross_pos.le)
    rwa [h.c_tCross, p.mmDriftS_qssManifold (by linarith [p.km_pos])] at hd
  have hsBar_deriv : HasDerivWithinAt sBar_lit
      (-p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross) + b_lit)
      (Ici h.tCross) h.tCross := by
    simpa only [hsBar_eq.1] using (hsBar_eq.2 h.tCross le_rfl).2
  have hev := eventually_pos_nhdsGT_of_hasDerivWithinAt_Ici
    (hs_deriv.sub hsBar_deriv) hd_pos (by simp only [Pi.sub_apply, hsBar_eq.1, sub_self])
  obtain ⟨t, hpos, ht⟩ := (hev.and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht.le, sub_pos.mp hpos⟩

/-- Counterexample parameters `(s₀, e₀, k₁, k_{-1}, k₂) = (1/10, 1/1000, 1, 1, 1)` (`k₁ = 1`,
`ε_L < 1`) refuting `\eqref{lockup}` for the literal `\eqref{mmbothestapp}` upper ODE with
factor `√2`. -/
def errataProp10Sqrt2Kinetics : Kinetics :=
  ⟨1 / 10, 1 / 1000, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataProp10Sqrt2Kinetics`. -/
theorem errataProp10Sqrt2Kinetics_def :
    errataProp10Sqrt2Kinetics.s0 = 1 / 10 ∧ errataProp10Sqrt2Kinetics.e0 = 1 / 1000 ∧
    errataProp10Sqrt2Kinetics.k1 = 1 ∧ errataProp10Sqrt2Kinetics.km1 = 1 ∧
    errataProp10Sqrt2Kinetics.k2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma errataProp10Sqrt2Kinetics_vals :
    errataProp10Sqrt2Kinetics.km = 2 ∧ errataProp10Sqrt2Kinetics.vInfty = 1 / 1000 ∧
    errataProp10Sqrt2Kinetics.epsSSl = 1 / 2100 ∧ errataProp10Sqrt2Kinetics.epsRS = 1 / 2000 ∧
    errataProp10Sqrt2Kinetics.epsL = 231 / 800000 ∧
    errataProp10Sqrt2Kinetics.cStar = 441 / 200 := by
  norm_num [errataProp10Sqrt2Kinetics, Kinetics.km_def, Kinetics.ks_def, Kinetics.vInfty_def,
    Kinetics.epsSSl_def, Kinetics.epsRS_def, Kinetics.epsL_def, Kinetics.cStar_def]

/-- Counterexample to `\eqref{lockup}` for the literal `\eqref{mmbothestapp}` upper ODE with
factor `√2` (`Proposition~\ref{penultimatepropone}`): on `errataProp10Sqrt2Kinetics` (`k₁ = 1`,
`ε_L < 1`), `\overline{s}_{\mathrm{lit}}(t) - s(t) > s₀ ε_L` at `t = t_cross + 200000`. -/
theorem errata_penultimatepropone_sqrt2_lockup {s c : ℝ → ℝ}
    (h : errataProp10Sqrt2Kinetics.IsMMSolution s c) :
    let p := errataProp10Sqrt2Kinetics
    p.epsL < 1 ∧
    ∃ sBar_lit : ℝ → ℝ,
      sBar_lit h.tCross = s h.tCross ∧
      (∀ t ∈ Ici h.tCross, 0 < sBar_lit t ∧
        HasDerivWithinAt sBar_lit
          (-p.k1 * p.k2 * p.e0 * sBar_lit t / (p.km + sBar_lit t) +
            Real.sqrt 2 * p.k1 * p.e0 * p.s0 *
              ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
              (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2))
          (Ici h.tCross) t) ∧
      ∃ t ∈ Ici h.tCross, p.s0 * p.epsL < sBar_lit t - s t := by
  intro p
  obtain ⟨hs0, he0, hk1, hkm1, hk2⟩ := errataProp10Sqrt2Kinetics_def
  obtain ⟨hkm, hv, hepsSSl, hepsRS, hepsL, hcStar⟩ := errataProp10Sqrt2Kinetics_vals
  refine ⟨by rw [hepsL]; norm_num, ?_⟩
  let b_lit : ℝ := Real.sqrt 2 * p.k1 * p.e0 * p.s0 *
    ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) *
    (p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2)
  have hb_pos : 0 < b_lit := by
    dsimp only [b_lit]
    positivity [Real.sqrt_pos.mpr zero_lt_two, p.hk1, p.he0, p.hs0, p.hkm1, p.hk2]
  have hc_pos : 0 < p.k1 * p.k2 * p.e0 := by positivity [p.hk1, p.hk2, p.he0]
  have hsTilde_pos : 0 < s h.tCross := h.s_pos h.tCross_pos.le
  obtain ⟨sBar_lit, hsBar_sol, -⟩ := Kinetics.existsUnique_shiftedUpperSlowSol
    p.km_pos hb_pos hc_pos h.tCross hsTilde_pos
  have hsBar_eq : sBar_lit h.tCross = s h.tCross ∧
      ∀ t ∈ Ici h.tCross, 0 < sBar_lit t ∧
        HasDerivWithinAt sBar_lit
          (-p.k1 * p.k2 * p.e0 * sBar_lit t / (p.km + sBar_lit t) + b_lit)
          (Ici h.tCross) t := by
    refine ⟨hsBar_sol.init, fun t ht ↦ ⟨hsBar_sol.pos ht, ?_⟩⟩
    exact (hsBar_sol.hasDerivWithinAt ht).congr_deriv (by rw [add_comm p.km]; ring)
  refine ⟨sBar_lit, hsBar_eq.1, hsBar_eq.2, ?_⟩
  have hs_lo : (19 / 200 : ℝ) ≤ s h.tCross := by
    have hge := s_tCross_ge_of_uppertime h (q := 19 / 20) (by norm_num) (by norm_num) (n := 3)
      (by rw [hcStar]; norm_num) (by norm_num) (by rw [hepsSSl]; norm_num)
      (by rw [hepsSSl]; norm_num)
    rw [hs0] at hge; linarith
  have hb_eq : b_lit = Real.sqrt 2 * (11 / 840000000) := by
    dsimp only [b_lit]; rw [hk1, he0, hs0, hkm1, hk2]; ring
  have hsqrt_lo : (7 / 5 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt_hi : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hb_lo : (11 / 600000000 : ℝ) < b_lit := by rw [hb_eq]; linarith
  have hb_hi : b_lit < 1 / 10000000 := by rw [hb_eq]; linarith
  have hc_eq : p.k1 * p.k2 * p.e0 = p.vInfty := by rw [p.vInfty_def, hk1, one_mul]
  let xStar : ℝ := p.km * b_lit / (p.vInfty - b_lit)
  have hvb_pos : 0 < p.vInfty - b_lit := by rw [hv]; linarith
  have hxStar_pos : 0 < xStar := div_pos (mul_pos p.km_pos hb_pos) hvb_pos
  have hxStar_lt : xStar < 19 / 200 := by
    have h1 : p.km * b_lit < 1 / 5000000 := by rw [hkm]; linarith
    have h2 : (1 / 2000 : ℝ) < p.vInfty - b_lit := by rw [hv]; linarith
    have h3 : xStar * (p.vInfty - b_lit) = p.km * b_lit := div_mul_cancel₀ _ hvb_pos.ne'
    nlinarith
  have hxStar_gt : p.s0 * p.epsL + 1 / 200000 < xStar := by
    have hx_ge : 2000 * b_lit < xStar := by
      have hdiv : b_lit / (1 / 1000) < b_lit / (p.vInfty - b_lit) :=
        div_lt_div_of_pos_left hb_pos hvb_pos (by rw [hv]; linarith)
      dsimp only [xStar]; rw [hkm]
      linarith [show 2 * (b_lit / (1 / 1000)) = 2000 * b_lit by ring,
        show 2 * b_lit / (p.vInfty - b_lit) = 2 * (b_lit / (p.vInfty - b_lit)) by ring]
    rw [hs0, hepsL]; linarith
  let t : ℝ := h.tCross + 200000
  have ht : h.tCross ≤ t := by dsimp only [t]; linarith
  have hsBar_ge : xStar ≤ sBar_lit t := by
    have hx_root : -(p.k1 * p.k2 * p.e0) * xStar / (xStar + p.km) + b_lit = 0 := by
      rw [hc_eq]
      have hden : xStar + p.km ≠ 0 := by positivity
      have hx_mul : xStar * (p.vInfty - b_lit) = p.km * b_lit := div_mul_cancel₀ _ hvb_pos.ne'
      rw [div_add' _ _ _ hden, div_eq_zero_iff]
      left; linarith
    exact ODE.ode_comparison_le_of_le (a := h.tCross) (b := t) (K := (p.k1 * p.k2 * p.e0) / p.km)
      (F := fun _ u ↦ -(p.k1 * p.k2 * p.e0) * max u 0 / (max u 0 + p.km) + b_lit)
      (div_pos hc_pos p.km_pos).le continuousOn_const
      (hsBar_sol.continuousOn.mono Icc_subset_Ici_self)
      (fun r _ ↦ hasDerivAt_const r xStar) (fun r hr ↦ hsBar_sol.hasDerivAt hr.1)
      (fun _ _ _ _ hu ↦ clampedDrift_oneSided_lip p.km_pos hc_pos b_lit hu)
      (fun _ _ ↦ by rw [max_eq_left hxStar_pos.le, hx_root])
      (fun r hr ↦ by rw [max_eq_left (hsBar_sol.pos hr.1.le).le])
      (by rw [hsBar_sol.init]; exact (hxStar_lt.trans_le hs_lo).le) t ⟨ht, le_rfl⟩
  have hs_up : s t < 1 / 200000 := by
    have hlam := (h.slow_isocline_sandwich le_rfl p.deltaStar_lt_one le_rfl ht).2
    rw [p.lambertReducedSol_def] at hlam
    set arg : ℝ := (s h.tCross / p.km) * Real.exp (s h.tCross / p.km) *
      Real.exp (-((1 - p.deltaStar) * p.k2 * p.e0 * (t - h.tCross) / p.km))
    have hW := (mul_le_mul_of_nonneg_left
      (Real.lambertW_le_self (by positivity)) p.km_pos.le).trans' hlam
    have hkm_arg : p.km * arg = s h.tCross * Real.exp (s h.tCross / p.km) *
        Real.exp (-((1 - p.deltaStar) * p.k2 * p.e0 * (t - h.tCross) / p.km)) := by
      dsimp only [arg]; field_simp [p.km_pos.ne']
    have hs_le : s h.tCross ≤ 1 / 10 := by simpa only [hs0] using h.s_le_s0 h.tCross_pos.le
    have hexp_s : Real.exp (s h.tCross / p.km) < 2 := by
      have hbd := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 20 : ℝ))
        (by norm_num) (by norm_num)
      have hmono : Real.exp (s h.tCross / p.km) ≤ Real.exp (1 / 20) := by
        rw [Real.exp_le_exp, hkm]; linarith
      linarith [show (1 : ℝ) / (1 - 1 / 20) = 20 / 19 by norm_num]
    have hd_lt : p.deltaStar ≤ 1 / 1800 := by
      have hds := p.deltaStar_le_ten_ninths_epsRS (by rw [hepsRS]; norm_num)
      rw [hepsRS] at hds; linarith [hds.1.trans hds.2]
    have hexp_t : Real.exp (-((1 - p.deltaStar) * p.k2 * p.e0 * (t - h.tCross) / p.km)) ≤
        (2 / 5 : ℝ) ^ 20 := by
      apply exp_neg_le_pow_of_nat_le
      dsimp only [t]; rw [hk2, he0, hkm]; nlinarith
    have hprod_le : s h.tCross * Real.exp (s h.tCross / p.km) *
        Real.exp (-((1 - p.deltaStar) * p.k2 * p.e0 * (t - h.tCross) / p.km)) ≤
        (1 / 10) * 2 * (2 / 5 : ℝ) ^ 20 := by
      have h1 : s h.tCross * Real.exp (s h.tCross / p.km) ≤ (1 / 10) * 2 :=
        mul_le_mul hs_le hexp_s.le (Real.exp_pos _).le (by norm_num)
      exact mul_le_mul h1 hexp_t (Real.exp_pos _).le (by norm_num)
    linarith [hW, hkm_arg, show (1 / 10 : ℝ) * 2 * (2 / 5 : ℝ) ^ 20 < 1 / 200000 by norm_num]
  exact ⟨t, ht, by linarith⟩

/-- Counterexample parameters `(s₀, e₀, k₁, k_{-1}, k₂) = (1, 10, 1, 1/2, 1/2)` with `ε_L = 30 > 1`
refuting `\overline{s} - s ≤ s₀ ε_L` in `\eqref{lockup}` when `ε_L ≤ 1` is omitted. -/
def errataProp10LargeEpsKinetics : Kinetics :=
  ⟨1, 10, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataProp10LargeEpsKinetics`. -/
theorem errataProp10LargeEpsKinetics_def :
    errataProp10LargeEpsKinetics.s0 = 1 ∧ errataProp10LargeEpsKinetics.e0 = 10 ∧
    errataProp10LargeEpsKinetics.k1 = 1 ∧ errataProp10LargeEpsKinetics.km1 = 1 / 2 ∧
    errataProp10LargeEpsKinetics.k2 = 1 / 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma errataProp10LargeEpsKinetics_vals :
    errataProp10LargeEpsKinetics.km = 1 ∧ errataProp10LargeEpsKinetics.ks = 1 / 2 ∧
    errataProp10LargeEpsKinetics.vInfty = 5 ∧ errataProp10LargeEpsKinetics.epsL = 30 := by
  norm_num [errataProp10LargeEpsKinetics, Kinetics.km_def, Kinetics.ks_def,
    Kinetics.vInfty_def, Kinetics.epsRS_def, Kinetics.epsL_def]

/-- Counterexample to `\overline{s}(t) - s(t) ≤ s₀ ε_L` (`\eqref{lockup}`) for the repaired
upper ODE `IsUpperLinearSlowSol` when `ε_L ≤ 1` is omitted: on `errataProp10LargeEpsKinetics`
(`ε_L = 30 > 1`), `sBar t - s t > s₀ ε_L` at `t = t_cross + (s₀ ε_L + 1) / 20`. -/
theorem errata_penultimatepropone_repaired_without_epsL_le_one {s c sBar : ℝ → ℝ}
    (h : errataProp10LargeEpsKinetics.IsMMSolution s c)
    (hsBar : errataProp10LargeEpsKinetics.IsUpperLinearSlowSol h.tCross (s h.tCross) sBar) :
    let p := errataProp10LargeEpsKinetics
    1 < p.epsL ∧ ∃ t ∈ Ici h.tCross, p.s0 * p.epsL < sBar t - s t := by
  intro p
  obtain ⟨hs0, he0, _, _, hk2⟩ := errataProp10LargeEpsKinetics_def
  obtain ⟨hkm, hks, hv, hepsL⟩ := errataProp10LargeEpsKinetics_vals
  let t : ℝ := h.tCross + (p.s0 * p.epsL + 1) / 20
  have ht : h.tCross ≤ t := le_add_of_nonneg_right (by positivity [p.hs0, p.epsL_pos])
  have hlin := linear_lower_of_deriv_ge (a := h.tCross) (b := t) (c := 20) ht
    (hsBar.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ hsBar.hasDerivAt hr.1)
    fun r hr ↦ by
      have hpos : 0 < sBar r := hsBar.pos hr.1.le
      rw [p.mmUpperDrift_eq, hkm, hks, hs0, he0, hk2]
      have hfrac : -5 ≤ -(1 / 2 : ℝ) * 10 * sBar r / (1 + sBar r) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      linarith
  have hs_le : s t ≤ s h.tCross :=
    h.strictAntiOn_s.antitoneOn (mem_Ici.mpr h.tCross_pos.le)
      (mem_Ici.mpr (h.tCross_pos.le.trans ht)) ht
  have hdiff_eq : 20 * (t - h.tCross) = p.s0 * p.epsL + 1 := by dsimp only [t]; ring
  refine ⟨by rw [hepsL]; norm_num, t, ht, ?_⟩
  rw [hsBar.init, hdiff_eq] at hlin
  linarith

/-! ### 3. `Proposition~\ref{penultimatepropeleven}` Erratum (TeX L1287–1317) -/

/-- Counterexample to `\eqref{sandwich2}` for the literal `\eqref{mmnwest}` upper ODE with
extra `k₁` factor (`Proposition~\ref{penultimatepropeleven}`): on `errataProp10K1Kinetics`
(`k₁ = 10`) with `δ = δ^*`, `\overline{s}_{\mathrm{lit}}(t) < s(t)` and
`\overline{s}_{\mathrm{lit}}(t) < \overline{s}_δ(t)` at some `t ≥ t_cross`. -/
theorem errata_penultimatepropeleven_k1_sandwich {s c : ℝ → ℝ}
    (h : errataProp10K1Kinetics.IsMMSolution s c) :
    let p := errataProp10K1Kinetics
    let delta := p.deltaStar
    p.deltaStar ≤ delta ∧ delta < 1 ∧
    ∃ sBar_lit : ℝ → ℝ,
      sBar_lit h.tCross = s h.tCross ∧
      (∀ t ∈ Ici h.tCross, 0 < sBar_lit t ∧
        HasDerivWithinAt sBar_lit
          (-(1 - delta) * p.k1 * p.k2 * p.e0 * sBar_lit t / (p.km + sBar_lit t))
          (Ici h.tCross) t) ∧
      ∃ t ∈ Ici h.tCross,
        sBar_lit t < s t ∧
        sBar_lit t < p.lambertReducedSol (1 - delta) h.tCross (s h.tCross) t := by
  intro p delta
  obtain ⟨_, _, hk1, _, _⟩ := errataProp10K1Kinetics_def
  obtain ⟨_, _, _, hepsRS, _⟩ := errataProp10K1Kinetics_vals
  have hsTilde_pos : 0 < s h.tCross := h.s_pos h.tCross_pos.le
  let sBar_lit : ℝ → ℝ := p.lambertReducedSol ((1 - delta) * p.k1) h.tCross (s h.tCross)
  refine ⟨le_rfl, p.deltaStar_lt_one, sBar_lit,
    p.lambertReducedSol_init hsTilde_pos.le _ _, fun t _ ↦
      ⟨p.lambertReducedSol_pos hsTilde_pos _ _ _,
        (p.hasDerivAt_lambertReducedSol hsTilde_pos ((1 - delta) * p.k1) h.tCross t)
          |>.hasDerivWithinAt.congr_deriv (by ring)⟩, ?_⟩
  have hdelta_lt : delta < 1 / 10 := by
    have hds := p.deltaStar_le_ten_ninths_epsRS (by rw [hepsRS]; norm_num)
    rw [hepsRS] at hds
    change p.deltaStar < 1 / 10
    linarith [hds.1.trans hds.2]
  have hrate_pos : 0 < p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross) :=
    div_pos (mul_pos (mul_pos p.hk2 p.he0) hsTilde_pos) (add_pos p.km_pos hsTilde_pos)
  have hs_deriv : HasDerivWithinAt s (p.reducedDrift (s h.tCross)) (Ici h.tCross) h.tCross := by
    have hd := (h.hasDerivWithinAt_s h.tCross_pos.le).mono (Ici_subset_Ici.mpr h.tCross_pos.le)
    rwa [h.c_tCross, p.mmDriftS_qssManifold (by linarith [p.km_pos])] at hd
  have hsBar_deriv : HasDerivWithinAt sBar_lit
      (-(1 - delta) * p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross))
      (Ici h.tCross) h.tCross := by
    have hd := (p.hasDerivAt_lambertReducedSol hsTilde_pos ((1 - delta) * p.k1) h.tCross
      h.tCross).hasDerivWithinAt (s := Ici h.tCross)
    rw [p.lambertReducedSol_init hsTilde_pos.le] at hd
    exact hd.congr_deriv (by ring)
  let z : ℝ → ℝ := p.lambertReducedSol (1 - delta) h.tCross (s h.tCross)
  have hz_deriv : HasDerivWithinAt z
      (-(1 - delta) * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross))
      (Ici h.tCross) h.tCross := by
    have hd := (p.hasDerivAt_lambertReducedSol hsTilde_pos (1 - delta) h.tCross
      h.tCross).hasDerivWithinAt (s := Ici h.tCross)
    rw [p.lambertReducedSol_init hsTilde_pos.le] at hd
    exact hd.congr_deriv (by ring)
  have hd1_pos : 0 < p.reducedDrift (s h.tCross) -
      (-(1 - delta) * p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross)) := by
    rw [p.reducedDrift_def, p.vInfty_def]
    have hid : -(p.k2 * p.e0) * s h.tCross / (p.km + s h.tCross) -
        (-(1 - delta) * p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross)) =
        ((1 - delta) * p.k1 - 1) * (p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross)) := by ring
    rw [hid]
    exact mul_pos (by rw [hk1]; linarith) hrate_pos
  have hd2_pos : 0 < -(1 - delta) * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross) -
      (-(1 - delta) * p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross)) := by
    have hid : -(1 - delta) * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross) -
        (-(1 - delta) * p.k1 * p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross)) =
        (1 - delta) * (p.k1 - 1) * (p.k2 * p.e0 * s h.tCross / (p.km + s h.tCross)) := by ring
    rw [hid]
    exact mul_pos (mul_pos (by linarith) (by rw [hk1]; norm_num)) hrate_pos
  have hev1 := eventually_pos_nhdsGT_of_hasDerivWithinAt_Ici (hs_deriv.sub hsBar_deriv) hd1_pos
    (by simp only [Pi.sub_apply, sBar_lit, p.lambertReducedSol_init hsTilde_pos.le, sub_self])
  have hev2 := eventually_pos_nhdsGT_of_hasDerivWithinAt_Ici (hz_deriv.sub hsBar_deriv) hd2_pos
    (by simp only [Pi.sub_apply, sBar_lit, z, p.lambertReducedSol_init hsTilde_pos.le, sub_self])
  obtain ⟨t, h1, h2, ht⟩ := (hev1.and (hev2.and eventually_mem_nhdsWithin)).exists
  exact ⟨t, ht.le, sub_pos.mp h1, sub_pos.mp h2⟩

/-! ### 4. `Proposition~\ref{penultimateproptwelve}` Errata (TeX L1353–1361) -/

/-- For every `p : Kinetics` and `δ ∈ (δ^*, 1)`, the bound `δ / (1 - δ) ≤ δ^* / (1 - δ^*)` in
`\eqref{epslwdef}` (`Proposition~\ref{penultimateproptwelve}`) is strictly reversed. -/
theorem errata_penultimateproptwelve_delta_ineq (p : Kinetics) {delta : ℝ}
    (hd1 : p.deltaStar < delta) (hd2 : delta < 1) :
    p.deltaStar / (1 - p.deltaStar) < delta / (1 - delta) ∧
      ¬ (delta / (1 - delta) ≤ p.deltaStar / (1 - p.deltaStar)) := by
  have hlt : p.deltaStar / (1 - p.deltaStar) < delta / (1 - delta) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr p.deltaStar_lt_one) (sub_pos.mpr hd2)]
    nlinarith
  exact ⟨hlt, not_le_of_gt hlt⟩

/-- Counterexample parameters `(s₀, e₀, k₁, k_{-1}, k₂) = (1, 1/1000, 1, 1, 1)` refuting
`\overline{s}_δ(t) - \underline{s}(t) ≤ s₀ ε_W` in `\eqref{epslwdef}` for `δ = 1 - 1/100000`. -/
def errataProp12Kinetics : Kinetics :=
  ⟨1, 1 / 1000, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Field values of `errataProp12Kinetics`. -/
theorem errataProp12Kinetics_def :
    errataProp12Kinetics.s0 = 1 ∧ errataProp12Kinetics.e0 = 1 / 1000 ∧
    errataProp12Kinetics.k1 = 1 ∧ errataProp12Kinetics.km1 = 1 ∧
    errataProp12Kinetics.k2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma errataProp12Kinetics_vals :
    errataProp12Kinetics.km = 2 ∧ errataProp12Kinetics.vInfty = 1 / 1000 ∧
    errataProp12Kinetics.epsSSl = 1 / 3000 ∧ errataProp12Kinetics.epsRS = 1 / 2000 ∧
    errataProp12Kinetics.cStar = 9 / 2 := by
  norm_num [errataProp12Kinetics, Kinetics.km_def, Kinetics.vInfty_def,
    Kinetics.epsSSl_def, Kinetics.epsRS_def, Kinetics.cStar_def]

/-- Counterexample to `\overline{s}_δ(t) - \underline{s}(t) ≤ s₀ ε_W` in `\eqref{epslwdef}`
(`Proposition~\ref{penultimateproptwelve}`) when `δ > δ^*`: on `errataProp12Kinetics` with
`δ = 1 - 1/100000`, `δ^* < δ < 1` and `\overline{s}_δ(t) - \underline{s}(t) > s₀ ε_W` at
`t = t_cross + 10000`. -/
theorem errata_penultimateproptwelve_epsW_counterexample {s c : ℝ → ℝ}
    (h : errataProp12Kinetics.IsMMSolution s c) :
    let p := errataProp12Kinetics
    let delta : ℝ := 1 - 1 / 100000
    p.deltaStar < delta ∧ delta < 1 ∧
    ∃ t ∈ Ici h.tCross,
      p.s0 * p.epsW <
        p.lambertReducedSol (1 - delta) h.tCross (s h.tCross) t -
          p.lambertReducedSol 1 h.tCross (s h.tCross) t := by
  intro p delta
  obtain ⟨hs0, he0, _, _, hk2⟩ := errataProp12Kinetics_def
  obtain ⟨hkm, hv, hepsSSl, hepsRS, hcStar⟩ := errataProp12Kinetics_vals
  have hdelta_star : p.deltaStar ≤ 1 / 1800 := by
    have hds := p.deltaStar_le_ten_ninths_epsRS (by rw [hepsRS]; norm_num)
    rw [hepsRS] at hds; linarith [hds.1.trans hds.2]
  refine ⟨by dsimp only [delta]; linarith, by dsimp only [delta]; norm_num, ?_⟩
  have hepsW_lt : p.s0 * p.epsW < 1 / 1000 := by
    rw [p.epsW_def, hs0, hkm, one_mul]
    have hexp_le : Real.exp ((1 : ℝ) / 2 - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hdiv : p.deltaStar / (1 - p.deltaStar) ≤ (1 / 1800 : ℝ) / (1 - 1 / 1800) := by
      rw [div_le_div_iff₀ (sub_pos.mpr p.deltaStar_lt_one) (by norm_num)]
      nlinarith
    have hbd : p.deltaStar / (1 - p.deltaStar) < 1 / 1000 := by linarith
    nlinarith [Real.exp_pos ((1 : ℝ) / 2 - 1)]
  have hs_lo : (19 / 20 : ℝ) ≤ s h.tCross := by
    have hge := s_tCross_ge_of_uppertime h (q := 19 / 20) (by norm_num) (by norm_num) (n := 3)
      (by rw [hcStar]; norm_num) (by norm_num) (by rw [hepsSSl]; norm_num)
      (by rw [hepsSSl]; norm_num)
    simpa only [hs0, mul_one] using hge
  have hsTilde_pos : 0 < s h.tCross := h.s_pos h.tCross_pos.le
  have hsTilde_le : s h.tCross ≤ 1 := by simpa only [hs0] using h.s_le_s0 h.tCross_pos.le
  let t : ℝ := h.tCross + 10000
  have ht : h.tCross ≤ t := by dsimp only [t]; linarith
  let y : ℝ → ℝ := p.lambertReducedSol 1 h.tCross (s h.tCross)
  let z : ℝ → ℝ := p.lambertReducedSol (1 - delta) h.tCross (s h.tCross)
  have hy_sol := p.isReducedMMSolFrom_lambertReducedSol hsTilde_pos h.tCross
  have hy_up : y t ≤ 8 / 125 := by
    have hup := affine_ode_upper (f := y)
      (f' := fun r ↦ -p.vInfty * y r / (p.km + y r)) (t0 := h.tCross) (t1 := t)
      (A := 1 / 3000) (B := 0) (u0 := s h.tCross) ht (by norm_num)
      (hy_sol.continuousOn.mono Icc_subset_Ici_self)
      (fun r hr ↦ (hy_sol.hasDerivAt hr.1).congr_deriv (by rw [p.reducedDrift_def]))
      (fun r hr ↦ by
        have hy_pos : 0 < y r := hy_sol.pos hr.1.le
        have hy_le : y r ≤ 1 := (hy_sol.le_init hr.1.le).trans hsTilde_le
        rw [hv, hkm, add_zero, div_le_iff₀ (by linarith)]
        nlinarith)
      hy_sol.init.le
    have hexp := exp_neg_le_pow_of_nat_le (x := (1 / 3000 : ℝ) * (t - h.tCross)) (n := 3)
      (by dsimp only [t]; norm_num)
    rw [zero_div, sub_zero, add_zero, neg_mul] at hup
    have hmul : s h.tCross * Real.exp (-((1 / 3000 : ℝ) * (t - h.tCross))) ≤ 1 * (2 / 5 : ℝ) ^ 3 :=
      mul_le_mul hsTilde_le hexp (Real.exp_pos _).le zero_le_one
    linarith [show (1 : ℝ) * (2 / 5 : ℝ) ^ 3 = 8 / 125 by norm_num]
  have hz_low : (379981 / 400000 : ℝ) ≤ z t := by
    have hlow := affine_ode_lower (f := z)
      (f' := fun r ↦ -((1 - delta) * p.k2 * p.e0 * z r) / (p.km + z r))
      (t0 := h.tCross) (t1 := t) (A := 1 / 200000000) (B := 0) (u0 := s h.tCross) ht
      (by norm_num) (fun r _ ↦ (p.hasDerivAt_lambertReducedSol hsTilde_pos (1 - delta) h.tCross
        r).continuousAt.continuousWithinAt)
      (fun r _ ↦ p.hasDerivAt_lambertReducedSol hsTilde_pos (1 - delta) h.tCross r)
      (fun r _ ↦ by
        have hz_pos : 0 < z r := p.lambertReducedSol_pos hsTilde_pos (1 - delta) h.tCross r
        rw [add_zero, le_div_iff₀ (by linarith [p.km_pos])]
        dsimp only [delta]; rw [hk2, he0, hkm]; nlinarith)
      (by dsimp only [z]; rw [p.lambertReducedSol_init hsTilde_pos.le])
    have hexp_ge : (19999 / 20000 : ℝ) ≤ Real.exp (-(1 / 200000000 : ℝ) * (t - h.tCross)) := by
      have h1 := Real.add_one_le_exp (-(1 / 200000000 : ℝ) * (t - h.tCross))
      dsimp only [t] at h1 ⊢; linarith
    rw [zero_div, sub_zero, add_zero] at hlow
    have hprod : (19 / 20 : ℝ) * (19999 / 20000 : ℝ) ≤
        s h.tCross * Real.exp (-(1 / 200000000 : ℝ) * (t - h.tCross)) :=
      mul_le_mul hs_lo hexp_ge (by norm_num) (by linarith)
    linarith [show (19 / 20 : ℝ) * (19999 / 20000 : ℝ) = 379981 / 400000 by norm_num]
  exact ⟨t, ht, by linarith⟩

end Papers.arxiv_2305_12602
