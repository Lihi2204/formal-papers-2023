module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.HillCodimInertia
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.OddCutoffH1
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding

public import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jacobi Identity and Sturm–Picone Comparison for Linearized Hill Operators (arXiv:2310.03467)

This module proves nonnegativity and kernel simplicity for `hillOp2` on positive even waves,
`hillOp2` on odd waves positive on $(0, L/2)$, and `hillOp1` on the odd sector for positive even
waves of minimal period $L$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open PeriodicSobolev (toL2 toLower val_add val_smul val_toLower val_zero toL2_apply toL2_toLower)
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-- Lift a classical $C^2$ ODE solution $-f'' + q f = \mu f$ to `ODE.IsSturmLiouvilleSolOn`. -/
theorem isSturmLiouvilleSolOn_of_ode {q f : ℝ → ℝ} {μ : ℝ} {S : Set ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hode : ∀ x : ℝ, -(deriv (deriv f) x) + q x * f x = μ * f x) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ μ - q x) f (deriv f) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro t _
  refine ⟨zero_lt_one, by
    simpa [div_one] using (hf_c2.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt, ?_⟩
  rw [show -((μ - q t) * f t) = deriv (deriv f) t by linarith [hode t]]
  exact ((contDiff_succ_iff_deriv.1 hf_c2).2.2.differentiable
    one_ne_zero t).hasDerivAt.hasDerivWithinAt

/-- Sturm comparison on `[0, L/2]`: a nontrivial solution `u` with eigenvalue `μ < 0` vanishing at
`0` and `L/2` forces any zero-eigenvalue solution `v` to vanish at some point of `(0, L/2)`. -/
theorem sturm_zero_in_half {L μ : ℝ} (hL : 0 < L) {q u v : ℝ → ℝ} (hq : Continuous q)
    (hu_c2 : ContDiff ℝ 2 u) (hv_c2 : ContDiff ℝ 2 v)
    (hu_ode : ∀ x, -(deriv (deriv u) x) + q x * u x = μ * u x)
    (hv_ode : ∀ x, -(deriv (deriv v) x) + q x * v x = 0)
    (hμ : μ < 0) (hu0 : u 0 = 0) (huL : u (L / 2) = 0)
    (hne : ∃ t₀ ∈ Icc (0 : ℝ) (L / 2), u t₀ ≠ 0) : ∃ t ∈ Ioo (0 : ℝ) (L / 2), v t = 0 := by
  obtain ⟨t₀, ht₀, hut₀⟩ := hne
  exact ODE.exists_mem_Ioo_eq_zero_of_lt_q (half_pos hL) (continuousOn_const (c := (1 : ℝ)))
    ((continuous_const (y := μ)).sub hq).continuousOn (continuousOn_const (c := (1 : ℝ)))
    ((continuous_const (y := (0 : ℝ))).sub hq).continuousOn
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by dsimp only [Pi.sub_apply]; linarith)
    (isSturmLiouvilleSolOn_of_ode hu_c2 hu_ode)
    (isSturmLiouvilleSolOn_of_ode (μ := 0) hv_c2 (by simpa using hv_ode))
    hu0 huL ⟨t₀, ht₀, by dsimp only [Pi.sub_apply]; linarith, hut₀⟩

/-- Cauchy uniqueness for $-w'' + q w = 0$ with continuous $L$-periodic potential `q`. -/
theorem secondOrder_ode_unique_zero_periodic_q {L x₀ : ℝ} (hL : 0 < L) {q w : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (hw_c2 : ContDiff ℝ 2 w)
    (hode : ∀ x : ℝ, -(deriv (deriv w) x) + q x * w x = 0)
    (h0 : w x₀ = 0) (h0' : deriv w x₀ = 0) : ∀ x : ℝ, w x = 0 := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hq_cont.continuousOn
  refine secondOrder_ode_unique_zero (hw_c2.differentiable (by norm_num))
    ((contDiff_succ_iff_deriv.1 hw_c2).2.2.differentiable one_ne_zero) (le_max_right C 0)
    (fun x ↦ ?_) h0 h0'
  have hmem := periodMod_mem_Ico hL x
  have hqx : |q x| ≤ max C 0 := by
    rw [periodic_eq_periodMod hq_per x]; exact (hC _ ⟨hmem.1, hmem.2.le⟩).trans (le_max_left _ _)
  rw [show deriv (deriv w) x = q x * w x by linarith [hode x], abs_mul]
  exact mul_le_mul_of_nonneg_right hqx (abs_nonneg _)

/-- Proportionality of two solutions of $-w'' + q w = 0$ vanishing at `x₀` when `v'(x₀) ≠ 0`. -/
theorem secondOrder_ode_sub_smul_eq_zero {L x₀ : ℝ} (hL : 0 < L) {q u v : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (hu_c2 : ContDiff ℝ 2 u)
    (hv_c2 : ContDiff ℝ 2 v) (hu_ode : ∀ x, -(deriv (deriv u) x) + q x * u x = 0)
    (hv_ode : ∀ x, -(deriv (deriv v) x) + q x * v x = 0) (hu0 : u x₀ = 0) (hv0 : v x₀ = 0)
    (hdv0 : deriv v x₀ ≠ 0) : ∀ x : ℝ, u x = (deriv u x₀ / deriv v x₀) * v x := by
  let c : ℝ := deriv u x₀ / deriv v x₀
  have hd1 (r : ℝ) : deriv (fun t ↦ u t - c * v t) r = deriv u r - c * deriv v r :=
    ((hu_c2.differentiable (by norm_num) r).hasDerivAt.fun_sub
      ((hv_c2.differentiable (by norm_num) r).hasDerivAt.const_mul c)).deriv
  intro x; refine sub_eq_zero.1 <| secondOrder_ode_unique_zero_periodic_q (x₀ := x₀) hL hq_cont
    hq_per (hu_c2.sub (contDiff_const.mul hv_c2)) (fun t ↦ ?_) (by simp [hu0, hv0])
    (by rw [hd1 x₀]; dsimp [c]; field_simp [hdv0]; ring) x
  rw [show deriv (fun r ↦ u r - c * v r) = fun r ↦ deriv u r - c * deriv v r from funext hd1,
    (((contDiff_succ_iff_deriv.1 hu_c2).2.2.differentiable one_ne_zero t).hasDerivAt.fun_sub
      (((contDiff_succ_iff_deriv.1 hv_c2).2.2.differentiable one_ne_zero
        t).hasDerivAt.const_mul c)).deriv]
  linear_combination hu_ode t - c * hv_ode t

/-- Any nonzero odd $H^2$ function is nonzero at some point of `[0, L/2]`. -/
theorem exists_mem_Icc_ne_zero_of_odd_ne_zero {L : ℝ} [hL : Fact (0 < L)] {u : H2Per L}
    (hu_odd : IsOddL2 u.val) (hu_ne : u ≠ 0) :
    ∃ t₀ ∈ Icc (0 : ℝ) (L / 2), eval1D (toLower (by omega : 1 ≤ 2) u) t₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hu_o1 : IsOddL2 (toLower (by omega : 1 ≤ 2) u).val := by rwa [val_toLower]
  refine hu_ne (eq_zero_H2_of_eval1D_eq_zero fun x ↦ ?_)
  rw [periodic_eq_periodMod (eval1D_periodic hL.out.ne' _) x]
  set r := periodMod L x; have hmem := periodMod_mem_Ico hL.out x
  by_cases hr : r ≤ L / 2
  · exact hall r ⟨hmem.1, hr⟩
  · have hp := eval1D_periodic hL.out.ne' (toLower (by omega : 1 ≤ 2) u) (-r)
    rw [show -r + L = L - r by ring] at hp
    have h2 := hall (L - r) ⟨by linarith [hmem.2], by linarith⟩
    rw [hp, eval1D_odd_of_isOddL2 hu_o1 r] at h2; linarith

/-- Even reflection symmetry about `c` implies `f'(c) = 0`. -/
theorem deriv_eq_zero_of_symm {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f) {c : ℝ}
    (hsym : ∀ x, f (2 * c - x) = f x) : deriv f c = 0 := by
  have hd : HasDerivAt (fun t ↦ f (2 * c - t)) (-deriv f (2 * c - c)) c :=
    ((hf_c2.differentiable (by norm_num) _).hasDerivAt.comp c
      (by simpa using (hasDerivAt_const c (2 * c)).fun_sub (hasDerivAt_id c))).congr_deriv
      (by ring)
  rw [show (fun t ↦ f (2 * c - t)) = f from funext hsym] at hd
  have h1 := hd.deriv; rw [show 2 * c - c = c by ring] at h1; linarith

private theorem waveSol_reflect_eq_of_deriv_eq_zero {L α ω x₀ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ) (hd0 : deriv φ x₀ = 0) :
    ∀ x : ℝ, φ (2 * x₀ - x) = φ x := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hφ_d := hφ_c2.differentiable (by norm_num)
  have hφ'_d := (contDiff_succ_iff_deriv.1 hφ_c2).2.2.differentiable one_ne_zero
  let g : ℝ → ℝ := fun x ↦ φ (2 * x₀ - x); let w : ℝ → ℝ := fun x ↦ φ x - g x
  have hd_sub (x : ℝ) : HasDerivAt (fun t ↦ 2 * x₀ - t) (-1) x := by
    simpa using (hasDerivAt_const x (2 * x₀)).fun_sub (hasDerivAt_id x)
  have hwd1 (x : ℝ) : HasDerivAt w (deriv φ x + deriv φ (2 * x₀ - x)) x := by
    simpa [w, g, Function.comp_def, sub_neg_eq_add] using
      (hφ_d x).hasDerivAt.fun_sub ((hφ_d (2 * x₀ - x)).hasDerivAt.comp x (hd_sub x))
  have hwd2 (x : ℝ) : HasDerivAt (deriv w)
      (deriv (deriv φ) x - deriv (deriv φ) (2 * x₀ - x)) x := by
    rw [show deriv w = fun t ↦ deriv φ t + deriv φ (2 * x₀ - t) from
      funext fun t ↦ (hwd1 t).deriv]
    simpa [Function.comp_def, sub_eq_add_neg] using
      (hφ'_d x).hasDerivAt.fun_add ((hφ'_d (2 * x₀ - x)).hasDerivAt.comp x (hd_sub x))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hφ_c2.continuous.continuousOn
  let R : ℝ := max C 0; let K : ℝ := (α + 1) * R ^ α
  have hφ_bd (x : ℝ) : |φ x| ≤ R := by
    rw [periodic_eq_periodMod hφ_per x]; exact (hC _ ⟨(periodMod_mem_Ico hL x).1,
      (periodMod_mem_Ico hL x).2.le⟩).trans (le_max_left _ _)
  have hw0 : ∀ x : ℝ, w x = 0 := secondOrder_ode_unique_zero (x₀ := x₀)
    (fun x ↦ (hwd1 x).differentiableAt) (fun x ↦ (hwd2 x).differentiableAt)
    (add_nonneg (abs_nonneg ω)
      (mul_nonneg (add_nonneg hα.le zero_le_one) (Real.rpow_nonneg (le_max_right C 0) α)))
    (fun x ↦ by
      have hmv := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y : ℝ ↦ |y| ^ α * y) (f' := fun y : ℝ ↦ (α + 1) * |y| ^ α)
        (fun y _ ↦ (hasDerivAt_abs_rpow_mul hα y).hasDerivWithinAt)
        (fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (abs_nonneg y) α))]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg y) (abs_le.2 hy) hα.le) (by positivity))
        (abs_le.1 (hφ_bd (2 * x₀ - x))) (abs_le.1 (hφ_bd x))
      rw [show deriv (deriv w) x = ω * w x - (|φ x| ^ α * φ x - |g x| ^ α * g x) by
        rw [(hwd2 x).deriv]; dsimp [w, g]; linarith [hφ_ode x, hφ_ode (2 * x₀ - x)]]
      calc |ω * w x - (|φ x| ^ α * φ x - |g x| ^ α * g x)|
          ≤ |ω * w x| + |(|φ x| ^ α * φ x - |g x| ^ α * g x)| := abs_sub _ _
        _ ≤ |ω| * |w x| + K * |w x| := by
            rw [abs_mul]
            exact add_le_add le_rfl (by simpa only [Real.norm_eq_abs, g, w] using hmv)
        _ = (|ω| + K) * |w x| := by ring)
    (by simp [w, g, two_mul]) (by rw [(hwd1 x₀).deriv]; simp [two_mul, hd0])
  intro x; linarith [hw0 x]

private theorem jacobi_identity_integral {L α ω : ℝ} (hα : 0 < α)
    {φ u : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ) (hφ_pos : ∀ x : ℝ, 0 < φ x)
    (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u L) :
    (∫ x in (0 : ℝ)..L, (-(deriv (deriv u) x) + potential2 α ω φ x * u x) * u x) =
      ∫ x in (0 : ℝ)..L, (deriv u x - (deriv φ x / φ x) * u x) ^ 2 := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hibp := intervalIntegral_ibp_zero_boundary (a := 0) (b := L) hu_c2 (by
    have hp1 := hu_per 0; have hp2 := hu_per.deriv 0; rw [zero_add] at hp1 hp2; rw [hp1, hp2])
  let g : ℝ → ℝ := fun x ↦ (u x) ^ 2 * (deriv φ x / φ x)
  let g' : ℝ → ℝ := fun x ↦ (deriv u x) ^ 2 + potential2 α ω φ x * (u x) ^ 2 -
      (deriv u x - (deriv φ x / φ x) * u x) ^ 2
  have hdg (x : ℝ) : HasDerivAt g (g' x) x := by
    have h1 : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u x * deriv u x) x := by
      simpa [pow_one] using ((hu_c2.differentiable (by norm_num) x).hasDerivAt).fun_pow 2
    have h2 := ((contDiff_succ_iff_deriv.1 hφ_c2).2.2.differentiable one_ne_zero x).hasDerivAt.div
      (hφ_c2.differentiable (by norm_num) x).hasDerivAt (hφ_pos x).ne'
    refine (h1.mul h2).congr_deriv ?_
    have hφ2 : deriv (deriv φ) x = potential2 α ω φ x * φ x := by
      rw [potential2_apply]; linarith [hφ_ode x]
    have hne := (hφ_pos x).ne'; dsimp [g']; rw [hφ2]; field_simp [hne]; ring
  have hi_u2 : IntervalIntegrable (fun x ↦ u x * deriv (deriv u) x) volume 0 L :=
    (hu_c2.continuous.mul ((contDiff_succ_iff_deriv.1 hu_c2).2.2.continuous_deriv
      le_rfl)).intervalIntegrable 0 L
  have hi_du2 : IntervalIntegrable (fun x ↦ (deriv u x) ^ 2) volume 0 L :=
    ((hu_c2.continuous_deriv (by norm_num)).pow 2).intervalIntegrable 0 L
  have hi_pot : IntervalIntegrable (fun x ↦ potential2 α ω φ x * (u x) ^ 2) volume 0 L :=
    ((continuous_potential2 (ω := ω) hα hφ_c2.continuous).mul
      (hu_c2.continuous.pow 2)).intervalIntegrable 0 L
  have hi_sq : IntervalIntegrable (fun x ↦ (deriv u x - (deriv φ x / φ x) * u x) ^ 2)
      volume 0 L := (((hu_c2.continuous_deriv (by norm_num)).sub (((hφ_c2.continuous_deriv
        (by norm_num)).div hφ_c2.continuous fun x ↦ (hφ_pos x).ne').mul
          hu_c2.continuous)).pow 2).intervalIntegrable 0 L
  have hftc : (∫ x in (0 : ℝ)..L, g' x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdg x)
      ((hi_du2.add hi_pot).sub hi_sq)]
    have hp1 := hu_per 0; have hp2 := hφ_per 0; have hp3 := hφ_per.deriv 0
    rw [zero_add] at hp1 hp2 hp3; simp [g, hp1, hp2, hp3]
  have hsplit : (∫ x in (0 : ℝ)..L, g' x) = (∫ x in (0 : ℝ)..L, (deriv u x) ^ 2) +
      (∫ x in (0 : ℝ)..L, potential2 α ω φ x * (u x) ^ 2) -
        (∫ x in (0 : ℝ)..L, (deriv u x - (deriv φ x / φ x) * u x) ^ 2) := by
    dsimp [g']; rw [intervalIntegral.integral_sub (hi_du2.add hi_pot) hi_sq,
      intervalIntegral.integral_add hi_du2 hi_pot]
  have hlhs : (∫ x in (0 : ℝ)..L, (-(deriv (deriv u) x) + potential2 α ω φ x * u x) * u x) =
      -(∫ x in (0 : ℝ)..L, u x * deriv (deriv u) x) +
        (∫ x in (0 : ℝ)..L, potential2 α ω φ x * (u x) ^ 2) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add
      (f := fun x ↦ -(u x * deriv (deriv u) x)) (g := fun x ↦ potential2 α ω φ x * (u x) ^ 2)
      hi_u2.neg hi_pot]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- For any strictly positive $C^2$ $L$-periodic wave solution `φ` of the stationary profile ODE,
the second linearized Hill operator `hillOp2` is nonnegative on `H2Per L` and has one-dimensional
kernel spanned by `φ`. -/
theorem hillOp2_nonneg_and_ker_of_pos {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_pos : ∀ x : ℝ, 0 < φ x) :
    (∀ u : H2Per L,
      0 ≤ ⟪hillOp2 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u, toL2 u⟫_ℝ) ∧
    (∀ u : H2Per L,
      hillOp2 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u = 0 ↔
        ∃ c : ℝ, u = c • ofContDiffPeriodicH2 φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
          ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1) := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hq_c := continuous_potential2 (ω := ω) hα hφ_c2.continuous
  have hq_p := periodic_potential2 (α := α) (ω := ω) hφ_per
  obtain ⟨basis, eigval, eigvec, _, _, hbasis, heig, _⟩ := exists_hill_hilbertBasis L hq_c hq_p
  have heig' (n : ℕ) : hillOpGen hq_c hq_p (eigvec n) = eigval n • toL2 (eigvec n) := by
    rw [hillOpGen_apply]; exact heig n
  have heig_nn (n : ℕ) : 0 ≤ eigval n := by
    obtain ⟨hc2, hode⟩ := hillOpGen_eigen_c2 hq_c hq_p (eigval n) (eigvec n) (heig' n)
    let ψ := eval1D (toLower (by omega) (eigvec n))
    have hjac := jacobi_identity_integral hα hφ_sol hφ_pos hc2 (eval1D_periodic hL.out.ne' _)
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (deriv ψ x - (deriv φ x / φ x) * ψ x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.out.le fun _ _ ↦ sq_nonneg _
    have hcongr : (∫ x in (0 : ℝ)..L, (-(deriv (deriv ψ) x) + potential2 α ω φ x * ψ x) * ψ x) =
        eigval n * ∫ x in (0 : ℝ)..L, (ψ x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hode x]; ring
    have hψ_norm : (∫ x in (0 : ℝ)..L, (ψ x) ^ 2) = 1 := by
      have h1 := inner_toL2_eq_intervalIntegral
        (toLower (by omega) (eigvec n)) (toLower (by omega) (eigvec n))
      rw [toL2_toLower, hbasis n, real_inner_self_eq_norm_sq, basis.orthonormal.1 n, one_pow] at h1
      simpa only [sq] using h1.symm
    rw [hψ_norm, mul_one] at hcongr; dsimp only [ψ] at hnn hcongr; linarith
  refine ⟨fun u ↦ by
    rw [hillOp2_apply, ← hillOpGen_apply, inner_hillOpGen_eq_tsum_eigval hq_c hq_p LinearIsometry.id
      basis eigval eigvec hbasis heig' u (toL2 u) _ rfl rfl]
    exact tsum_nonneg fun n ↦ mul_nonneg (heig_nn n) (sq_nonneg _), fun u ↦ ⟨fun hker ↦ ?_, ?_⟩⟩
  · rw [hillOp2_apply, ← hillOpGen_apply] at hker
    obtain ⟨hc2, hode⟩ := hillOpGen_eigen_c2 hq_c hq_p 0 u (by rw [zero_smul]; exact hker)
    let ψ := eval1D (toLower (by omega) u)
    have hψ_per : Function.Periodic ψ L := eval1D_periodic hL.out.ne' _
    have hint0 : (∫ x in (0 : ℝ)..L, (deriv ψ x - (deriv φ x / φ x) * ψ x) ^ 2) = 0 := by
      rw [← jacobi_identity_integral hα hφ_sol hφ_pos hc2 hψ_per,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x _ ↦ by rw [hode x]; ring,
        intervalIntegral.integral_zero]
    have hf_c : Continuous fun x ↦ (deriv ψ x - (deriv φ x / φ x) * ψ x) ^ 2 :=
      ((hc2.continuous_deriv (by norm_num)).sub (((hφ_c2.continuous_deriv (by norm_num)).div
        hφ_c2.continuous fun x ↦ (hφ_pos x).ne').mul hc2.continuous)).pow 2
    have hzero (x : ℝ) : deriv ψ x - (deriv φ x / φ x) * ψ x = 0 := by
      rw [periodic_eq_periodMod hψ_per x, periodic_eq_periodMod hψ_per.deriv x,
        periodic_eq_periodMod hφ_per x, periodic_eq_periodMod hφ_per.deriv x]
      by_contra hne
      linarith [intervalIntegral.integral_pos hL.out hf_c.continuousOn (fun _ _ ↦ sq_nonneg _)
        ⟨_, ⟨(periodMod_mem_Ico hL.out x).1, (periodMod_mem_Ico hL.out x).2.le⟩,
          sq_pos_of_ne_zero hne⟩]
    have hd_q (x : ℝ) : deriv (fun t ↦ ψ t / φ t) x = 0 := by
      rw [((hc2.differentiable (by norm_num) x).hasDerivAt.fun_div
        (hφ_c2.differentiable (by norm_num) x).hasDerivAt (hφ_pos x).ne').deriv]
      have h1 := congrArg (· * φ x) (hzero x); field_simp [(hφ_pos x).ne'] at h1
      rw [show deriv ψ x * φ x - ψ x * deriv φ x = 0 by linarith, zero_div]
    refine ⟨ψ 0 / φ 0, sub_eq_zero.1 (eq_zero_H2_of_eval1D_eq_zero fun x ↦ ?_)⟩
    rw [map_sub, map_smul, eval1D_sub, eval1D_smul,
      congrFun (eval1D_ofContDiffPeriodicH2 _ _ _) x]
    have hmul := congrArg (· * φ x) (is_const_of_deriv_eq_zero
      ((hc2.differentiable (by norm_num)).fun_div (hφ_c2.differentiable (by norm_num))
        fun x ↦ (hφ_pos x).ne') hd_q x 0)
    rw [div_mul_cancel₀ _ (hφ_pos x).ne'] at hmul; linarith
  · rintro ⟨c, rfl⟩; rw [hillOp2_apply]
    have hφ0 := hillOpGen_ofContDiffPeriodicH2_eq_smul hq_c hq_p φ hφ_c2 hφ_per (μ := 0)
      fun x ↦ by rw [potential2_apply, zero_mul]; linarith [hφ_ode x]
    rw [zero_smul, hillOpGen_apply] at hφ0; simp only [map_smul, ← smul_neg, ← smul_add, hφ0,
      smul_zero]

private theorem hillOpGen_odd_nonneg_and_ker_of_ne_zero_half {L : ℝ} [hL : Fact (0 < L)]
    {q ψ : ℝ → ℝ} (hq_c : Continuous q) (hq_p : Function.Periodic q L)
    (hψ_c2 : ContDiff ℝ 2 ψ) (hψ_p : Function.Periodic ψ L) (hψ_odd : ∀ x : ℝ, ψ (-x) = -ψ x)
    (hψ_ode : ∀ x : ℝ, -(deriv (deriv ψ) x) + q x * ψ x = 0)
    (hψ_ne : ∀ x ∈ Ioo (0 : ℝ) (L / 2), ψ x ≠ 0) :
    (∀ (μ : ℝ) (u : H2Per L), IsOddL2 u.val → u ≠ 0 →
      hillOpGen hq_c hq_p u = μ • toL2 u → 0 ≤ μ) ∧
    (∀ u : H2Per L, IsOddL2 u.val →
      (hillOpGen hq_c hq_p u = 0 ↔ ∃ c : ℝ, u = c • ofContDiffPeriodicH2 ψ hψ_c2 hψ_p)) := by
  have hψ0 : ψ 0 = 0 := by have := hψ_odd 0; rw [neg_zero] at this; linarith
  have hψ_d0 : deriv ψ 0 ≠ 0 := ODE.quasiDeriv_ne_zero_of_eq_zero
    (continuousOn_const (c := (1 : ℝ)))
    ((continuous_const (y := (0 : ℝ))).sub hq_c).continuousOn
    (isSturmLiouvilleSolOn_of_ode (μ := 0) (S := Icc 0 (L / 2)) hψ_c2 (by simpa using hψ_ode))
    ⟨L / 4, ⟨by linarith [hL.out], by linarith [hL.out]⟩,
      hψ_ne (L / 4) ⟨by linarith [hL.out], by linarith [hL.out]⟩⟩
    (left_mem_Icc.2 (half_pos hL.out).le) hψ0
  refine ⟨fun μ u hu_odd hu_ne heig ↦ ?_, fun u hu_odd ↦ ⟨fun hker ↦ ?_, ?_⟩⟩
  · by_contra hμ; push Not at hμ
    obtain ⟨hc2, hode⟩ := hillOpGen_eigen_c2 hq_c hq_p μ u heig
    have hu_o1 : IsOddL2 (toLower (by omega : 1 ≤ 2) u).val := by rwa [val_toLower]
    obtain ⟨t, ht, hψt⟩ := sturm_zero_in_half hL.out hq_c hc2 hψ_c2 hode hψ_ode hμ
      (eval1D_odd_zero hu_o1) (eval1D_odd_half_period hu_o1)
      (exists_mem_Icc_ne_zero_of_odd_ne_zero hu_odd hu_ne)
    exact hψ_ne t ht hψt
  · obtain ⟨hc2, hode⟩ := hillOpGen_eigen_c2 hq_c hq_p 0 u (by rw [zero_smul]; exact hker)
    have hu_o1 : IsOddL2 (toLower (by omega : 1 ≤ 2) u).val := by rwa [val_toLower]
    have hw0 := secondOrder_ode_sub_smul_eq_zero (x₀ := 0) hL.out hq_c hq_p hc2 hψ_c2
      (fun x ↦ by simpa using hode x) hψ_ode (eval1D_odd_zero hu_o1) hψ0 hψ_d0
    refine ⟨deriv (eval1D (toLower (by omega : 1 ≤ 2) u)) 0 / deriv ψ 0,
      sub_eq_zero.1 (eq_zero_H2_of_eval1D_eq_zero fun x ↦ ?_)⟩
    rw [map_sub, map_smul, eval1D_sub, eval1D_smul,
      congrFun (eval1D_ofContDiffPeriodicH2 _ _ _) x]
    exact sub_eq_zero.2 (hw0 x)
  · rintro ⟨c, rfl⟩
    have hψ_ker := hillOpGen_ofContDiffPeriodicH2_eq_smul hq_c hq_p ψ hψ_c2 hψ_p (μ := 0)
      (by simpa using hψ_ode)
    rw [zero_smul, hillOpGen_apply] at hψ_ker; rw [hillOpGen_apply]
    simp only [map_smul, ← smul_neg, ← smul_add, hψ_ker, smul_zero]

/-- For an odd $C^2$ $L$-periodic wave solution `φ` strictly positive on $(0, L/2)$, every odd
eigenfunction of `hillOp2` has nonnegative eigenvalue, and the odd kernel of `hillOp2` is spanned
by `φ`. -/
theorem hillOp2_odd_nonneg_and_ker_of_pos_half {L α ω : ℝ} [Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_odd : ∀ x : ℝ, φ (-x) = -φ x) (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) (L / 2), 0 < φ x) :
    (∀ (μ : ℝ) (u : H2Per L), IsOddL2 u.val → u ≠ 0 →
      hillOp2 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u = μ • toL2 u → 0 ≤ μ) ∧
    (∀ u : H2Per L, IsOddL2 u.val →
      (hillOp2 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u = 0 ↔
        ∃ c : ℝ, u = c • ofContDiffPeriodicH2 φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
          ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1)) := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  simpa only [hillOp2_apply, ← hillOpGen_apply] using hillOpGen_odd_nonneg_and_ker_of_ne_zero_half
    (continuous_potential2 hα hφ_c2.continuous) (periodic_potential2 hφ_per) hφ_c2 hφ_per hφ_odd
    (fun x ↦ by rw [potential2_apply]; linarith [hφ_ode x]) (fun x hx ↦ (hφ_pos x hx).ne')

/-- For a positive even $C^2$ $L$-periodic wave solution `φ` with minimal period `L`, the odd
derivative `φ'` has no zeros on $(0, L/2)$, every odd eigenfunction of `hillOp1` has nonnegative
eigenvalue, and the odd kernel of `hillOp1` is spanned by `φ'`. -/
theorem hillOp1_odd_nonneg_and_ker_of_even_min_period {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_even : ∀ x : ℝ, φ (-x) = φ x) (hφ_min : HasMinimalPeriod φ L) :
    (∀ (μ : ℝ) (u : H2Per L), IsOddL2 u.val → u ≠ 0 →
      hillOp1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u = μ • toL2 u → 0 ≤ μ) ∧
    (∀ u : H2Per L, IsOddL2 u.val →
      (hillOp1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u = 0 ↔
        ∃ c : ℝ, u = c • ofContDiffPeriodicH2 (deriv φ)
          (contDiff_two_deriv_of_waveSol hα hφ_sol).1
          (Function.Periodic.deriv (f := φ)
            ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1))) := by
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  obtain ⟨hφ'_c2, hφ'_ode⟩ := contDiff_two_deriv_of_waveSol hα hφ_sol
  have hφ'_odd (x : ℝ) : deriv φ (-x) = -deriv φ x := by
    have hd : HasDerivAt (fun t ↦ φ (-t)) (-deriv φ (-x)) x := by
      simpa [Function.comp_def] using
        (hφ_c2.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    rw [show (fun t ↦ φ (-t)) = φ from funext hφ_even] at hd; linarith [hd.deriv]
  have hφ'_ne : ∀ x ∈ Ioo (0 : ℝ) (L / 2), deriv φ x ≠ 0 := fun x₀ hx₀ hd0 ↦
    ((hasMinimalPeriod_iff φ L).1 hφ_min).2.2 (2 * x₀) (by linarith [hx₀.1]) (by linarith [hx₀.2])
      fun x ↦ by
        have h1 := waveSol_reflect_eq_of_deriv_eq_zero hL.out hα hφ_sol hd0 (-x)
        rwa [show 2 * x₀ - -x = x + 2 * x₀ by ring, hφ_even x] at h1
  simpa only [hillOp1_apply, ← hillOpGen_apply] using hillOpGen_odd_nonneg_and_ker_of_ne_zero_half
    (continuous_potential1 hα hφ_c2.continuous) (periodic_potential1 hφ_per) hφ'_c2 hφ_per.deriv
    hφ'_odd hφ'_ode hφ'_ne

end Papers.arxiv_2310_03467
