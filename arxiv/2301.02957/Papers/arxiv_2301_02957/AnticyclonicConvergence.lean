module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark,
   "Semi-Analytical Solutions of Shallow Water Waves with Idealised Bottom Topographies",
   arXiv:2301.02957 (v1), https://arxiv.org/abs/2301.02957v1, DOI:
   https://doi.org/10.1080/03091929.2023.2169283. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02957.Defs
public import Papers.arxiv_2301_02957.AnticyclonicVortices
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Convergence and Finite-Time Blow-Up of Anticyclonic Vortex ADM Series

Formalization of Adomian Decomposition Method (ADM) series convergence, finite escape-time
blow-up, and non-degenerate joint-hypothesis witnesses for the anticyclonic vortex solutions
(Conditions IV–VII) in Section 3.2 of Liu and Clark (2023).

## Main declarations

- `condIV_isADMDecompositionOn`, `condV_isADMDecompositionOn`, `condVI_isADMDecompositionOn`,
  `condVII_isADMDecompositionOn`: pointwise convergence of the ADM series to the closed-form
  exact solutions for Conditions IV–VII on the open convergence interval
  `(-π / (2 * |f_bar|), π / (2 * |f_bar|))`.
- `condIV_isADMDecompositionOn_Ico`, `condV_isADMDecompositionOn_Ico`,
  `condVI_isADMDecompositionOn_Ico`, `condVII_isADMDecompositionOn_Ico`: convergence on the
  forward time interval `[0, π / (2 * |f_bar|))`.
- `condIV_escape_time_blowup`, `condVI_escape_time_blowup`: finite-time blow-up of the velocity
  and free-surface height as `t → (π / (2 * |f_bar|))⁻` for Conditions IV and VI.
- `condV_escape_time_blowup`, `condVII_escape_time_blowup`: finite-time blow-up as
  `t → tEsc⁻` (where `tEsc = 3π / (2 * f_bar)` for `f_bar > 0` and `-π / (2 * f_bar)` for
  `f_bar < 0`) for Conditions V and VII.
- `adm_order_n_tan_u_nonvacuous`, `adm_order_n_tan_v_nonvacuous`: non-degenerate
  joint-hypothesis witnesses for Theorems 3.7 and 3.8.

## Source correspondence

- Conditions IV–VII (–,
  –), Theorems 3.7–3.8, and Theorems 3.9–3.10 in Section 3.2 of
  `arXiv:2301.02957v1` (`GAFD-2022-0015-main.tex`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02957

/-! ### Holomorphic Taylor Series and ADM Recurrence Matching -/

private lemma iteratedDeriv_complex_eq_real (n : ℕ) :
    ∀ (F : ℂ → ℂ) (f : ℝ → ℝ) (R : ℝ),
      DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R) →
      (∀ t : ℝ, |t| < R → F (t : ℂ) = (f t : ℂ)) →
      ∀ t : ℝ, |t| < R → iteratedDeriv n F (t : ℂ) = ((iteratedDeriv n f t : ℝ) : ℂ) := by
  induction n with
  | zero =>
    intro F f R _ hEq t ht
    simp only [iteratedDeriv_zero]
    exact hEq t ht
  | succ n ih =>
    intro F f R hd hEq t ht
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih (deriv F) (deriv f) R (hd.deriv Metric.isOpen_ball) (fun s hs ↦ ?_) t ht
    have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, Complex.norm_real] using hs
    have hFc : HasDerivAt F (deriv F (s : ℂ)) (s : ℂ) :=
      (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hs_ball)).hasDerivAt
    have hev : (fun r : ℝ ↦ F (r : ℂ)) =ᶠ[nhds s] fun r : ℝ ↦ (f r : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with r hr
      exact hEq r (abs_lt.mpr hr)
    have hFr : HasDerivAt (fun r : ℝ ↦ (f r : ℂ)) (deriv F (s : ℂ)) s := by
      have hcomp : HasDerivAt (fun r : ℝ ↦ F (r : ℂ)) (deriv F (s : ℂ)) s := by
        simpa [Function.comp_def] using hFc.scomp s Complex.ofRealCLM.hasDerivAt
      exact hcomp.congr_of_eventuallyEq hev.symm
    have hf_re : HasDerivAt f (Complex.re (deriv F (s : ℂ))) s := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hFr
    have hFr' : HasDerivAt (fun r : ℝ ↦ (f r : ℂ))
        ((Complex.re (deriv F (s : ℂ)) : ℝ) : ℂ) s := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf_re
    rw [hf_re.deriv]
    exact hFr.unique hFr'

private lemma taylor_and_contDiff_of_holomorphic {F : ℂ → ℂ} {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R))
    (hEq : ∀ t : ℝ, |t| < R → F (t : ℂ) = (f t : ℂ)) :
    ContDiffAt ℝ ⊤ f 0 ∧
    ∀ t : ℝ, |t| < R →
      HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (Nat.factorial n : ℝ)) * t ^ n) (f t) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hca : ContDiffAt ℂ ⊤ F 0 :=
      (hd.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hR)).contDiffAt
    have hcaR : ContDiffAt ℝ ⊤ F (Complex.ofRealCLM (0 : ℝ)) := by
      simpa using hca.restrict_scalars ℝ
    have h1 : ContDiffAt ℝ ⊤ (F ∘ Complex.ofRealCLM) 0 :=
      hcaR.comp (0 : ℝ) (Complex.ofRealCLM.contDiff.contDiffAt (x := (0 : ℝ)))
    have hre : ContDiffAt ℝ ⊤ (Complex.reCLM ∘ F ∘ Complex.ofRealCLM) 0 :=
      (Complex.reCLM.contDiff.contDiffAt (x := (F ∘ Complex.ofRealCLM) (0 : ℝ))).comp (0 : ℝ) h1
    have hev : (Complex.reCLM ∘ F ∘ Complex.ofRealCLM) =ᶠ[nhds 0] f := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hR, hR⟩] with s hs
      simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.reCLM_apply]
      rw [hEq s (abs_lt.mpr hs), Complex.ofReal_re]
    exact hre.congr_of_eventuallyEq hev.symm
  · have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, Complex.norm_real] using ht
    have hsumC := Complex.hasSum_taylorSeries_on_ball hd ht_ball
    have hterm : ∀ n : ℕ,
        ((Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) - 0) ^ n • iteratedDeriv n F 0) =
          (((iteratedDeriv n f 0 / (Nat.factorial n : ℝ)) * t ^ n : ℝ) : ℂ) := by
      intro n
      have hid := iteratedDeriv_complex_eq_real n F f R hd hEq 0 (by simpa using hR)
      rw [Complex.ofReal_zero] at hid
      rw [hid, sub_zero, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    simp_rw [hterm] at hsumC
    have hsumR : HasSum (fun n : ℕ ↦
        Complex.re (((iteratedDeriv n f 0 / (Nat.factorial n : ℝ)) * t ^ n : ℝ) : ℂ))
        (Complex.re (F (t : ℂ))) := Complex.reCLM.hasSum hsumC
    simpa only [Complex.ofReal_re, hEq t ht] using hsumR

private lemma iteratedDeriv_const_eq (m : ℕ) (c x : ℝ) :
    iteratedDeriv m (fun _ : ℝ ↦ c) x = if m = 0 then c else 0 := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := by ext y; exact deriv_const y c
    rw [hd, ih 0]; simp

private lemma iteratedDeriv_mul_div_factorial (f g : ℝ → ℝ) (m : ℕ)
    (hf : ContDiffAt ℝ m f 0) (hg : ContDiffAt ℝ m g 0) :
    iteratedDeriv m (fun t ↦ f t * g t) 0 / (Nat.factorial m : ℝ) =
      ∑ k ∈ Finset.range (m + 1),
        (iteratedDeriv k f 0 / (Nat.factorial k : ℝ)) *
          (iteratedDeriv (m - k) g 0 / (Nat.factorial (m - k) : ℝ)) := by
  change iteratedDeriv m (f * g) 0 / (Nat.factorial m : ℝ) = _
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk' ↦ ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
  have hch : (m.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ) =
      (Nat.factorial m : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hm0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : (Nat.factorial (m - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp
  rw [← hch]; ring

private lemma tan_u_taylor_coeffs_recurrence {f_bar R : ℝ} (hR : 0 < R)
    {vx vy h0 : ℝ → ℝ}
    (hvx_cd : ContDiffAt ℝ ⊤ vx 0) (hvy_cd : ContDiffAt ℝ ⊤ vy 0) (hh0_cd : ContDiffAt ℝ ⊤ h0 0)
    (hvx_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt vx (-vx t * vy t) t)
    (hvy_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt vy (-f_bar * vx t - vy t ^ 2 - f_bar ^ 2) t)
    (hh0_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt h0 (-vy t * h0 t) t) (m : ℕ) :
    iteratedDeriv (m + 1) vx 0 / (Nat.factorial (m + 1) : ℝ) =
      -(∑ k ∈ Finset.range (m + 1),
        (iteratedDeriv k vx 0 / (Nat.factorial k : ℝ)) *
          (iteratedDeriv (m - k) vy 0 / (Nat.factorial (m - k) : ℝ))) / ((m : ℝ) + 1) ∧
    iteratedDeriv (m + 1) vy 0 / (Nat.factorial (m + 1) : ℝ) =
      (-(∑ k ∈ Finset.range (m + 1),
          (iteratedDeriv k vy 0 / (Nat.factorial k : ℝ)) *
            (iteratedDeriv (m - k) vy 0 / (Nat.factorial (m - k) : ℝ))) -
        f_bar * (iteratedDeriv m vx 0 / (Nat.factorial m : ℝ)) -
        (if m = 0 then f_bar ^ 2 else 0)) / ((m : ℝ) + 1) ∧
    iteratedDeriv (m + 1) h0 0 / (Nat.factorial (m + 1) : ℝ) =
      -(∑ k ∈ Finset.range (m + 1),
        (iteratedDeriv k vy 0 / (Nat.factorial k : ℝ)) *
          (iteratedDeriv (m - k) h0 0 / (Nat.factorial (m - k) : ℝ))) / ((m : ℝ) + 1) := by
  have hnhds : Set.Ioo (-R) R ∈ nhds (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hR, hR⟩
  have hvx_m : ContDiffAt ℝ m vx 0 := hvx_cd.of_le le_top
  have hvy_m : ContDiffAt ℝ m vy 0 := hvy_cd.of_le le_top
  have hh0_m : ContDiffAt ℝ m h0 0 := hh0_cd.of_le le_top
  have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨?_, ?_, ?_⟩
  · have hev : deriv vx =ᶠ[nhds 0] fun t ↦ -(vx t * vy t) := by
      filter_upwards [hnhds] with t ht; rw [(hvx_ode t ht).deriv]; ring
    have hid : iteratedDeriv (m + 1) vx 0 = -iteratedDeriv m (fun t ↦ vx t * vy t) 0 := by
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
      exact iteratedDeriv_neg m (fun t ↦ vx t * vy t) 0
    rw [hid, hfac, ← iteratedDeriv_mul_div_factorial vx vy m hvx_m hvy_m]; field_simp
  · have hev : deriv vy =ᶠ[nhds 0]
        ((fun t ↦ -f_bar * vx t) + (fun t ↦ -(vy t * vy t))) + (fun _ : ℝ ↦ -(f_bar ^ 2)) := by
      filter_upwards [hnhds] with t ht; simp only [Pi.add_apply]; rw [(hvy_ode t ht).deriv]; ring
    have hg1 : ContDiffAt ℝ m (fun t ↦ -f_bar * vx t) 0 := contDiffAt_const.mul hvx_m
    have hg2 : ContDiffAt ℝ m (fun t ↦ -(vy t * vy t)) 0 := (hvy_m.mul hvy_m).neg
    have hg3 : ContDiffAt ℝ m (fun _ : ℝ ↦ -(f_bar ^ 2)) 0 := contDiffAt_const
    have hid : iteratedDeriv (m + 1) vy 0 =
        -f_bar * iteratedDeriv m vx 0 - iteratedDeriv m (fun t ↦ vy t * vy t) 0 -
          (if m = 0 then f_bar ^ 2 else 0) := by
      have hadd := iteratedDeriv_add (hg1.add hg2) hg3
      have hadd1 := iteratedDeriv_add hg1 hg2
      change iteratedDeriv m ((fun t ↦ -f_bar * vx t + -(vy t * vy t)) +
        fun _ : ℝ ↦ -(f_bar ^ 2)) 0 = _ at hadd
      change iteratedDeriv m (fun t ↦ -f_bar * vx t + -(vy t * vy t)) 0 = _ at hadd1
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
      change iteratedDeriv m ((fun t ↦ -f_bar * vx t + -(vy t * vy t)) +
        fun _ : ℝ ↦ -(f_bar ^ 2)) 0 = _
      have hneg : iteratedDeriv m (fun t ↦ -(vy t * vy t)) 0 =
          -iteratedDeriv m (fun t ↦ vy t * vy t) 0 := iteratedDeriv_neg m _ 0
      rw [hadd, hadd1, iteratedDeriv_const_mul_field (-f_bar) vx, hneg, iteratedDeriv_const_eq]
      split_ifs <;> ring
    have hif : (if m = 0 then f_bar ^ 2 else 0) / (Nat.factorial m : ℝ) =
        if m = 0 then f_bar ^ 2 else 0 := by
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [hid, hfac]
    have hdiv : (-f_bar * iteratedDeriv m vx 0 - iteratedDeriv m (fun t ↦ vy t * vy t) 0 -
        (if m = 0 then f_bar ^ 2 else 0)) / (((m : ℝ) + 1) * (Nat.factorial m : ℝ)) =
        (-(iteratedDeriv m (fun t ↦ vy t * vy t) 0 / (Nat.factorial m : ℝ)) -
          f_bar * (iteratedDeriv m vx 0 / (Nat.factorial m : ℝ)) -
          (if m = 0 then f_bar ^ 2 else 0) / (Nat.factorial m : ℝ)) / ((m : ℝ) + 1) := by
      field_simp; ring
    rw [hdiv, iteratedDeriv_mul_div_factorial vy vy m hvy_m hvy_m, hif]
  · have hev : deriv h0 =ᶠ[nhds 0] fun t ↦ -(vy t * h0 t) := by
      filter_upwards [hnhds] with t ht; rw [(hh0_ode t ht).deriv]; ring
    have hid : iteratedDeriv (m + 1) h0 0 = -iteratedDeriv m (fun t ↦ vy t * h0 t) 0 := by
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
      exact iteratedDeriv_neg m (fun t ↦ vy t * h0 t) 0
    rw [hid, hfac, ← iteratedDeriv_mul_div_factorial vy h0 m hvy_m hh0_m]; field_simp

private lemma adomianPoly_zero_slot {u v : ℕ → ℝ} (m : ℕ)
    (hu : ∀ j : ℕ, 1 ≤ j → u j = 0) : adomianPoly u v m = u 0 * v m := by
  rw [adomianPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; rw [hu j (Nat.one_le_iff_ne_zero.mpr hj0), zero_mul]
  · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0'

private lemma adm_tan_u_closed_form_of_ode {F f_bar R : ℝ} (hR : 0 < R)
    {u₀ v₀ h₀ : ℝ → ℝ → ℝ} {vx vy h0 : ℝ → ℝ}
    (hu₀ : ∀ x y : ℝ, u₀ x y = f_bar * y)
    (hv₀ : ∀ x y : ℝ, v₀ x y = vx 0 * x + vy 0 * y)
    (hh₀ : ∀ x y : ℝ, h₀ x y = h0 0)
    (hvx_cd : ContDiffAt ℝ ⊤ vx 0) (hvy_cd : ContDiffAt ℝ ⊤ vy 0) (hh0_cd : ContDiffAt ℝ ⊤ h0 0)
    (hvx_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt vx (-vx t * vy t) t)
    (hvy_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt vy (-f_bar * vx t - vy t ^ 2 - f_bar ^ 2) t)
    (hh0_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt h0 (-vy t * h0 t) t) (n : ℕ) :
    let cX : ℕ → ℝ := fun k ↦ iteratedDeriv k vx 0 / (Nat.factorial k : ℝ)
    let cY : ℕ → ℝ := fun k ↦ iteratedDeriv k vy 0 / (Nat.factorial k : ℝ)
    let cH : ℕ → ℝ := fun k ↦ iteratedDeriv k h0 0 / (Nat.factorial k : ℝ)
    (1 ≤ n → ∀ x y t : ℝ, admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = 0) ∧
    (∀ x y t : ℝ, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t =
      (cX n * t ^ n) * x + (cY n * t ^ n) * y) ∧
    (∀ x y t : ℝ, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = cH n * t ^ n) := by
  intro cX cY cH
  have hv₀' : ∀ x y : ℝ, v₀ x y = 0 + vx 0 * x + vy 0 * y := fun x y ↦ by rw [hv₀ x y]; ring
  have hu_zero : ∀ k : ℕ, 1 ≤ k → ∀ x y t : ℝ,
      admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x y t = 0 := fun k hk x y t ↦
    (adm_tan_u_structure (F := F) hu₀ hv₀' hh₀ k k le_rfl).1 hk x y t
  refine ⟨hu_zero n, ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · exact ⟨fun x y t ↦ by simp [admV_zero, hv₀, cX, cY],
        fun x y t ↦ by simp [admH_zero, hh₀, cH]⟩
    · obtain ⟨hcX, hcY, hcH⟩ :=
        tan_u_taylor_coeffs_recurrence hR hvx_cd hvy_cd hh0_cd hvx_ode hvy_ode hh0_ode m
      have ihV : ∀ k ≤ m, ∀ x y τ : ℝ, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x y τ =
          (cX k * τ ^ k) * x + (cY k * τ ^ k) * y := fun k hk ↦ (ih k (by omega)).1
      have ihH : ∀ k ≤ m, ∀ x y τ : ℝ, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x y τ =
          cH k * τ ^ k := fun k hk ↦ (ih k (by omega)).2
      refine ⟨fun x y t ↦ ?_, fun x y t ↦ ?_⟩
      · rw [admV_succ]
        have hint : ∀ τ : ℝ,
            (-adomianPoly (fun j ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y τ)
                (fun j ↦ partialX (fun x' y' ↦
                  admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) x y) m -
              adomianPoly (fun j ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y τ)
                (fun j ↦ partialY (fun x' y' ↦
                  admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) x y) m -
              (1 / F ^ 2) * partialY (fun x' y' ↦
                admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ) x y -
              f_bar * admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x y τ) =
            ((-(∑ k ∈ Finset.range (m + 1), cX k * cY (m - k))) * x +
              (-(∑ k ∈ Finset.range (m + 1), cY k * cY (m - k)) -
                f_bar * cX m - (if m = 0 then f_bar ^ 2 else 0)) * y) * τ ^ m := by
          intro τ
          have hA1 : adomianPoly (fun j ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y τ)
              (fun j ↦ partialX (fun x' y' ↦
                admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) x y) m =
              (f_bar * y) * (cX m * τ ^ m) := by
            rw [adomianPoly_zero_slot m (fun j hj1 ↦ hu_zero j hj1 x y τ), admU_zero, hu₀]
            have hfn : (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ) =
                fun x' y' ↦ 0 + (cX m * τ ^ m) * x' + (cY m * τ ^ m) * y' := by
              ext x' y'; rw [ihV m le_rfl x' y' τ]; ring
            rw [hfn, partialX_affine]
          have hA2 : adomianPoly (fun j ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y τ)
              (fun j ↦ partialY (fun x' y' ↦
                admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) x y) m =
              ((∑ k ∈ Finset.range (m + 1), cX k * cY (m - k)) * x +
                (∑ k ∈ Finset.range (m + 1), cY k * cY (m - k)) * y) * τ ^ m := by
            rw [adomianPoly_def]
            have hsum : (∑ k ∈ Finset.range (m + 1),
                admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x y τ *
                  partialY (fun x' y' ↦
                    admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - k) x' y' τ) x y) =
                ∑ k ∈ Finset.range (m + 1),
                  ((cX k * cY (m - k) * x) * τ ^ m + (cY k * cY (m - k) * y) * τ ^ m) := by
              refine Finset.sum_congr rfl fun k hk' ↦ ?_
              have hk : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
              have hfn : (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - k) x' y' τ) =
                  fun x' y' ↦ 0 + (cX (m - k) * τ ^ (m - k)) * x' +
                    (cY (m - k) * τ ^ (m - k)) * y' := by
                ext x' y'; rw [ihV (m - k) (Nat.sub_le m k) x' y' τ]; ring
              rw [ihV k hk x y τ, hfn, partialY_affine]
              have hpow : τ ^ k * τ ^ (m - k) = τ ^ m := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              linear_combination (cX k * cY (m - k) * x + cY k * cY (m - k) * y) * hpow
            rw [hsum, Finset.sum_add_distrib]
            simp_rw [← Finset.sum_mul]; ring
          have hH_const : (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ) =
              fun _ _ ↦ cH m * τ ^ m := by ext x' y'; exact ihH m le_rfl x' y' τ
          have hum : f_bar * admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x y τ =
              (if m = 0 then f_bar ^ 2 else 0) * y * τ ^ m := by
            rcases m with _ | k
            · simp [admU_zero, hu₀]; ring
            · rw [hu_zero (k + 1) (by omega) x y τ]; simp
          rw [hA1, hA2, hH_const, partialY_const, hum]; ring
        simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero m), sub_zero]
        dsimp only [cX, cY]; rw [hcX, hcY]; ring
      · rw [admH_succ]
        have hint : ∀ τ : ℝ,
            (-partialX (fun x' y' ↦ adomianPoly
                (fun j ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ)
                (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) x y -
              partialY (fun x' y' ↦ adomianPoly
                (fun j ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ)
                (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) x y -
              partialX (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ * 0) x y -
              partialY (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ * 0) x y) =
            (-(∑ k ∈ Finset.range (m + 1), cY k * cH (m - k))) * τ ^ m := by
          intro τ
          have ha1 : (fun x' y' ↦ adomianPoly
              (fun j ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ)
              (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) =
              fun x' y' ↦ 0 + 0 * x' + (f_bar * (cH m * τ ^ m)) * y' := by
            ext x' y'
            rw [adomianPoly_zero_slot m (fun j hj1 ↦ hu_zero j hj1 x' y' τ),
              admU_zero, hu₀, ihH m le_rfl x' y' τ]; ring
          have ha2 : (fun x' y' ↦ adomianPoly
              (fun j ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ)
              (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) =
              fun x' y' ↦ 0 + ((∑ k ∈ Finset.range (m + 1), cX k * cH (m - k)) * τ ^ m) * x' +
                ((∑ k ∈ Finset.range (m + 1), cY k * cH (m - k)) * τ ^ m) * y' := by
            ext x' y'
            rw [adomianPoly_def]
            have hsum : (∑ k ∈ Finset.range (m + 1),
                admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ *
                  admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - k) x' y' τ) =
                ∑ k ∈ Finset.range (m + 1),
                  ((cX k * cH (m - k) * τ ^ m) * x' + (cY k * cH (m - k) * τ ^ m) * y') := by
              refine Finset.sum_congr rfl fun k hk' ↦ ?_
              have hk : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
              rw [ihV k hk x' y' τ, ihH (m - k) (Nat.sub_le m k) x' y' τ]
              have hpow : τ ^ k * τ ^ (m - k) = τ ^ m := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              linear_combination (cX k * cH (m - k) * x' + cY k * cH (m - k) * y') * hpow
            rw [hsum, Finset.sum_add_distrib]
            simp_rw [← Finset.sum_mul]; ring
          simp only [mul_zero, partialX_const, partialY_const]
          rw [ha1, ha2, partialX_affine, partialY_affine]; ring
        simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero m), sub_zero]
        dsimp only [cY, cH]; rw [hcH]; ring

private lemma adm_tan_u_convergence_of_holomorphic {F f_bar R : ℝ} (hR : 0 < R)
    {u₀ v₀ h₀ : ℝ → ℝ → ℝ} {vx vy h0 : ℝ → ℝ} {FX FY FH : ℂ → ℂ}
    (hu₀ : ∀ x y : ℝ, u₀ x y = f_bar * y)
    (hv₀ : ∀ x y : ℝ, v₀ x y = vx 0 * x + vy 0 * y)
    (hh₀ : ∀ x y : ℝ, h₀ x y = h0 0)
    (hFX_diff : DifferentiableOn ℂ FX (Metric.ball (0 : ℂ) R))
    (hFY_diff : DifferentiableOn ℂ FY (Metric.ball (0 : ℂ) R))
    (hFH_diff : DifferentiableOn ℂ FH (Metric.ball (0 : ℂ) R))
    (hFX_eq : ∀ t : ℝ, |t| < R → FX (t : ℂ) = (vx t : ℂ))
    (hFY_eq : ∀ t : ℝ, |t| < R → FY (t : ℂ) = (vy t : ℂ))
    (hFH_eq : ∀ t : ℝ, |t| < R → FH (t : ℂ) = (h0 t : ℂ))
    (hvx_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt vx (-vx t * vy t) t)
    (hvy_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt vy (-f_bar * vx t - vy t ^ 2 - f_bar ^ 2) t)
    (hh0_ode : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt h0 (-vy t * h0 t) t) :
    IsADMDecompositionOn (Set.Ioo (-R) R) F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀
      (fun _ y _ ↦ f_bar * y) (fun x y t ↦ vx t * x + vy t * y) (fun _ _ t ↦ h0 t) := by
  obtain ⟨hvx_cd, hsumX⟩ := taylor_and_contDiff_of_holomorphic hR hFX_diff hFX_eq
  obtain ⟨hvy_cd, hsumY⟩ := taylor_and_contDiff_of_holomorphic hR hFY_diff hFY_eq
  obtain ⟨hh0_cd, hsumH⟩ := taylor_and_contDiff_of_holomorphic hR hFH_diff hFH_eq
  have hcf := fun n ↦ adm_tan_u_closed_form_of_ode (F := F) hR hu₀ hv₀ hh₀
    hvx_cd hvy_cd hh0_cd hvx_ode hvy_ode hh0_ode n
  rw [isADMDecompositionOn_iff]
  intro x y t ht
  have htr : |t| < R := abs_lt.mpr ht
  have hU0 : HasSum (fun k : ℕ ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x y t) 0 := by
    convert hasSum_zero using 1; ext k; exact (hcf (k + 1)).1 (by omega) x y t
  have hU : HasSum (fun n : ℕ ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t) (f_bar * y) := by
    have hU1 :=
      (hasSum_nat_add_iff (f := fun n ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t) 1).mp hU0
    simpa [admU_zero, hu₀] using hU1
  have hV : HasSum (fun n ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t)
      (vx t * x + vy t * y) := by
    convert ((hsumX t htr).mul_right x).add ((hsumY t htr).mul_right y) using 1
    ext n; exact (hcf n).2.1 x y t
  have hH : HasSum (fun n ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t) (h0 t) := by
    convert hsumH t htr using 1; ext n; exact (hcf n).2.2 x y t
  exact ⟨hU.summable, hV.summable, hH.summable,
    hU.tsum_eq.symm, hV.tsum_eq.symm, hH.tsum_eq.symm⟩

private lemma isADMDecompositionOn_congr {T : Set ℝ} {F f_bar : ℝ} {D u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {u₁ v₁ h₁ u₂ v₂ h₂ : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ x y t : ℝ, t ∈ T → u₁ x y t = u₂ x y t)
    (hv : ∀ x y t : ℝ, t ∈ T → v₁ x y t = v₂ x y t)
    (hh : ∀ x y t : ℝ, t ∈ T → h₁ x y t = h₂ x y t)
    (hADM : IsADMDecompositionOn T F f_bar D u₀ v₀ h₀ u₁ v₁ h₁) :
    IsADMDecompositionOn T F f_bar D u₀ v₀ h₀ u₂ v₂ h₂ := by
  rw [isADMDecompositionOn_iff] at hADM ⊢
  intro x y t ht
  obtain ⟨s1, s2, s3, e1, e2, e3⟩ := hADM x y t ht
  exact ⟨s1, s2, s3, (hu x y t ht).symm.trans e1, (hv x y t ht).symm.trans e2,
    (hh x y t ht).symm.trans e3⟩

private lemma isADMDecompositionOn_swap {T : Set ℝ} {F f_bar : ℝ}
    {u₀ v₀ h₀ : ℝ → ℝ → ℝ} {u v h : ℝ → ℝ → ℝ → ℝ}
    (hADM : IsADMDecompositionOn T F (-f_bar) (fun _ _ ↦ 0)
      (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x')
      (fun x' y' t ↦ v y' x' t) (fun x' y' t ↦ u y' x' t) (fun x' y' t ↦ h y' x' t)) :
    IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h := by
  rw [isADMDecompositionOn_iff] at hADM ⊢
  intro x y t ht
  obtain ⟨s1, s2, s3, e1, e2, e3⟩ := hADM y x t ht
  have heqU : (fun n ↦ admU F (-f_bar) (fun _ _ ↦ 0)
      (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x') n y x t) =
      fun n ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t :=
    funext fun n ↦ (adm_swap_symm F f_bar u₀ v₀ h₀ n).1 y x t
  have heqV : (fun n ↦ admV F (-f_bar) (fun _ _ ↦ 0)
      (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x') n y x t) =
      fun n ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t :=
    funext fun n ↦ (adm_swap_symm F f_bar u₀ v₀ h₀ n).2.1 y x t
  have heqH : (fun n ↦ admH F (-f_bar) (fun _ _ ↦ 0)
      (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x') n y x t) =
      fun n ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t :=
    funext fun n ↦ (adm_swap_symm F f_bar u₀ v₀ h₀ n).2.2 y x t
  rw [heqU] at s1 e1
  rw [heqV] at s2 e2
  rw [heqH] at s3 e3
  exact ⟨s2, s1, s3, e2, e1, e3⟩

/-! ### ADM Series Convergence for Conditions IV–VII -/

private lemma complex_cos_mul_ne_zero_of_mem_ball {f_bar : ℝ} (hf : f_bar ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.pi / (2 * |f_bar|))) :
    Complex.cos ((f_bar : ℂ) * z) ≠ 0 := by
  intro hcos
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hre : ((f_bar : ℂ) * z).re = (2 * (k : ℝ) + 1) * Real.pi / 2 := by rw [hk]; norm_num
  have habs_k : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    rcases le_or_gt (0 : ℤ) k with hk0 | hk0
    · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      rw [abs_of_neg (by linarith)]; linarith
  have habs_re : Real.pi / 2 ≤ |((f_bar : ℂ) * z).re| := by
    rw [hre, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.pi / 2 = 1 * Real.pi / 2 := by ring
      _ ≤ |2 * (k : ℝ) + 1| * Real.pi / 2 := by gcongr
  have hnorm : |((f_bar : ℂ) * z).re| < Real.pi / 2 := by
    have hz' : ‖z‖ < Real.pi / (2 * |f_bar|) := by simpa [Metric.mem_ball] using hz
    calc |((f_bar : ℂ) * z).re|
        ≤ ‖(f_bar : ℂ) * z‖ := Complex.abs_re_le_norm _
      _ = |f_bar| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ < |f_bar| * (Real.pi / (2 * |f_bar|)) := mul_lt_mul_of_pos_left hz' (abs_pos.mpr hf)
      _ = Real.pi / 2 := by field_simp
  linarith

private lemma complex_one_add_sin_mul_ne_zero_of_mem_ball {f_bar : ℝ} (hf : f_bar ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.pi / (2 * |f_bar|))) :
    1 + Complex.sin ((f_bar : ℂ) * z) ≠ 0 := by
  intro hsin
  exact complex_cos_mul_ne_zero_of_mem_ball hf hz
    (Complex.cos_eq_zero_iff_sin_eq.mpr (Or.inr (eq_neg_of_add_eq_zero_right hsin)))

private lemma cos_mul_ne_zero_of_mem_Ioo {f_bar R t : ℝ} (hf : f_bar ≠ 0)
    (hR : R = Real.pi / (2 * |f_bar|)) (ht : t ∈ Set.Ioo (-R) R) :
    Real.cos (f_bar * t) ≠ 0 := by
  have habs : |f_bar * t| < Real.pi / 2 := by
    rw [abs_mul]
    calc |f_bar| * |t| < |f_bar| * R := mul_lt_mul_of_pos_left (abs_lt.mpr ht) (abs_pos.mpr hf)
      _ = Real.pi / 2 := by rw [hR]; field_simp
  exact ne_of_gt (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs))

private lemma condV_condVII_trig_identities (f_bar h₀ x y t : ℝ) (hf : f_bar ≠ 0)
    (hcos : Real.cos (f_bar * t) ≠ 0) :
    1 + Real.sin (f_bar * t) ≠ 0 ∧
    condVExactV f_bar x y t =
      (-f_bar / (1 + Real.sin (f_bar * t))) * x +
        (f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))) * y ∧
    condVExactH f_bar h₀ x y t = h₀ / (1 + Real.sin (f_bar * t)) ∧
    condVIIExactU f_bar x y t =
      (f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))) * x +
        (f_bar / (1 + Real.sin (f_bar * t))) * y ∧
    condVIIExactH f_bar h₀ x y t = h₀ / (1 + Real.sin (f_bar * t)) := by
  have h1sin : 1 + Real.sin (f_bar * t) ≠ 0 := by
    intro h0
    have hs : Real.sin (f_bar * t) = -1 := eq_neg_of_add_eq_zero_right h0
    have hpy := Real.sin_sq_add_cos_sq (f_bar * t)
    rw [hs] at hpy
    exact hcos (sq_eq_zero_iff.mp (by linarith))
  have hcos2 : Real.cos (f_bar * t) ^ 2 = 1 - Real.sin (f_bar * t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (f_bar * t)]
  refine ⟨h1sin, ?_, ?_, ?_, ?_⟩
  · simp only [condVExactV_apply]
    rw [deriv_tan_mul f_bar t hcos, deriv_sec_mul f_bar t hcos, sec_def, Real.tan_eq_sin_div_cos]
    field_simp [hcos, h1sin]; rw [hcos2]; ring
  · simp only [condVExactH_apply]
    rw [deriv_tan_mul f_bar t hcos, deriv_sec_mul f_bar t hcos, sec_def, Real.tan_eq_sin_div_cos]
    field_simp [hf, hcos, h1sin]; rw [hcos2]; ring
  · simp only [condVIIExactU_apply]
    rw [deriv_tan_mul f_bar t hcos, deriv_sec_mul f_bar t hcos, sec_def, Real.tan_eq_sin_div_cos]
    field_simp [hcos, h1sin]; rw [hcos2]; ring
  · simp only [condVIIExactH_apply]
    rw [deriv_tan_mul f_bar t hcos, deriv_sec_mul f_bar t hcos, sec_def, Real.tan_eq_sin_div_cos]
    field_simp [hf, hcos, h1sin]; rw [hcos2]; ring

private lemma condV_condVII_adm_aux {F f_bar h₀ s : ℝ} (hf : f_bar ≠ 0) (hs : s ^ 2 = 1) :
    IsADMDecompositionOn
      (Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)))
      F (s * f_bar) (fun _ _ ↦ 0)
      (fun _ y ↦ (s * f_bar) * y)
      (fun x y ↦ (-s * f_bar) * x + f_bar * y)
      (fun _ _ ↦ h₀)
      (fun _ y _ ↦ (s * f_bar) * y)
      (fun x y t ↦ (-s * f_bar / (1 + Real.sin (f_bar * t))) * x +
        (f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))) * y)
      (fun _ _ t ↦ h₀ / (1 + Real.sin (f_bar * t))) := by
  let R : ℝ := Real.pi / (2 * |f_bar|)
  have hR : 0 < R := by positivity
  let vx : ℝ → ℝ := fun t ↦ -s * f_bar / (1 + Real.sin (f_bar * t))
  let vy : ℝ → ℝ := fun t ↦ f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))
  let h0 : ℝ → ℝ := fun t ↦ h₀ / (1 + Real.sin (f_bar * t))
  let FX : ℂ → ℂ := fun z ↦ -(s : ℂ) * (f_bar : ℂ) / (1 + Complex.sin ((f_bar : ℂ) * z))
  let FY : ℂ → ℂ := fun z ↦
    (f_bar : ℂ) * Complex.cos ((f_bar : ℂ) * z) / (1 + Complex.sin ((f_bar : ℂ) * z))
  let FH : ℂ → ℂ := fun z ↦ (h₀ : ℂ) / (1 + Complex.sin ((f_bar : ℂ) * z))
  have hmul : Differentiable ℂ (fun z : ℂ ↦ (f_bar : ℂ) * z) :=
    differentiable_id.const_mul (f_bar : ℂ)
  have hden_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + Complex.sin ((f_bar : ℂ) * z))
      (Metric.ball 0 R) :=
    (differentiableOn_const 1).add (Complex.differentiable_sin.comp hmul).differentiableOn
  have hode : ∀ t ∈ Set.Ioo (-R) R,
      HasDerivAt vx (-vx t * vy t) t ∧
      HasDerivAt vy (-(s * f_bar) * vx t - vy t ^ 2 - (s * f_bar) ^ 2) t ∧
      HasDerivAt h0 (-vy t * h0 t) t := by
    intro t ht
    have hcos := cos_mul_ne_zero_of_mem_Ioo hf rfl ht
    have h1sin := (condV_condVII_trig_identities f_bar h₀ 0 0 t hf hcos).1
    have hmulR : HasDerivAt (fun r : ℝ ↦ f_bar * r) f_bar t := by
      simpa using (hasDerivAt_id t).const_mul f_bar
    have hsin : HasDerivAt (fun r : ℝ ↦ 1 + Real.sin (f_bar * r))
        (f_bar * Real.cos (f_bar * t)) t := by
      have h1 := (Real.hasDerivAt_sin (f_bar * t)).comp t hmulR
      convert (hasDerivAt_const t (1 : ℝ)).add h1 using 1
      · ext r; rfl
      · simp; ring
    have hcosR : HasDerivAt (fun r : ℝ ↦ f_bar * Real.cos (f_bar * r))
        (-f_bar ^ 2 * Real.sin (f_bar * t)) t := by
      have h1 := ((Real.hasDerivAt_cos (f_bar * t)).comp t hmulR).const_mul f_bar
      convert h1 using 1
      · ext r; rfl
      · simp; ring
    refine ⟨?_, ?_, ?_⟩
    · convert (hasDerivAt_const t (-s * f_bar)).div hsin h1sin using 1
      dsimp only [vx, vy]; field_simp [h1sin]; ring
    · convert hcosR.div hsin h1sin using 1
      have hcos2 : Real.cos (f_bar * t) ^ 2 = 1 - Real.sin (f_bar * t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (f_bar * t)]
      dsimp only [vx, vy]; field_simp [h1sin]; rw [hcos2]
      calc s ^ 2 * (1 + Real.sin (f_bar * t)) - (1 - Real.sin (f_bar * t) ^ 2) -
            s ^ 2 * (1 + Real.sin (f_bar * t)) ^ 2
          = -(s ^ 2 - 1) * Real.sin (f_bar * t) * (1 + Real.sin (f_bar * t)) -
              (Real.sin (f_bar * t) * (1 + Real.sin (f_bar * t)) +
                (1 - Real.sin (f_bar * t) ^ 2)) := by ring
        _ = -(Real.sin (f_bar * t) * (1 + Real.sin (f_bar * t))) -
              (1 - Real.sin (f_bar * t) ^ 2) := by rw [sub_eq_zero.mpr hs]; ring
    · convert (hasDerivAt_const t h₀).div hsin h1sin using 1
      dsimp only [vy, h0]; field_simp [h1sin]; ring
  exact adm_tan_u_convergence_of_holomorphic (F := F) hR
    (FX := FX) (FY := FY) (FH := FH)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    ((differentiableOn_const (-(s : ℂ) * (f_bar : ℂ))).div hden_diff
      (fun z hz ↦ complex_one_add_sin_mul_ne_zero_of_mem_ball hf hz))
    (((differentiableOn_const (f_bar : ℂ)).mul
      (Complex.differentiable_cos.comp hmul).differentiableOn).div hden_diff
      (fun z hz ↦ complex_one_add_sin_mul_ne_zero_of_mem_ball hf hz))
    ((differentiableOn_const (h₀ : ℂ)).div hden_diff
      (fun z hz ↦ complex_one_add_sin_mul_ne_zero_of_mem_ball hf hz))
    (fun t _ ↦ by dsimp only [FX, vx]; push_cast; rfl)
    (fun t _ ↦ by dsimp only [FY, vy]; push_cast; rfl)
    (fun t _ ↦ by dsimp only [FH, h0]; push_cast; rfl)
    (fun t ht ↦ (hode t ht).1) (fun t ht ↦ (hode t ht).2.1) (fun t ht ↦ (hode t ht).2.2)

/-- Pointwise convergence of the ADM series decomposition for Condition IV on
`(-π / (2 * |f_bar|), π / (2 * |f_bar|))`. -/
theorem condIV_isADMDecompositionOn {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn
      (Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condIVInitial f_bar h₀).1 (condIVInitial f_bar h₀).2.1 (condIVInitial f_bar h₀).2.2
      (condIVExactU f_bar) (condIVExactV f_bar) (condIVExactH f_bar h₀) := by
  let R : ℝ := Real.pi / (2 * |f_bar|)
  have hR : 0 < R := by positivity
  let vx : ℝ → ℝ := fun _ ↦ 0
  let vy : ℝ → ℝ := fun t ↦ -f_bar * Real.tan (f_bar * t)
  let h0 : ℝ → ℝ := fun t ↦ h₀ * sec (f_bar * t)
  let FX : ℂ → ℂ := fun _ ↦ 0
  let FY : ℂ → ℂ := fun z ↦
    -(f_bar : ℂ) * (Complex.sin ((f_bar : ℂ) * z) / Complex.cos ((f_bar : ℂ) * z))
  let FH : ℂ → ℂ := fun z ↦ (h₀ : ℂ) * (Complex.cos ((f_bar : ℂ) * z))⁻¹
  have hmul : Differentiable ℂ (fun z : ℂ ↦ (f_bar : ℂ) * z) :=
    differentiable_id.const_mul (f_bar : ℂ)
  have hadm := adm_tan_u_convergence_of_holomorphic (F := F) hR
    (u₀ := (condIVInitial f_bar h₀).1) (v₀ := (condIVInitial f_bar h₀).2.1)
    (h₀ := (condIVInitial f_bar h₀).2.2) (vx := vx) (vy := vy) (h0 := h0)
    (FX := FX) (FY := FY) (FH := FH)
    (fun x y ↦ (condIVInitial_apply f_bar h₀ x y).1)
    (fun x y ↦ by simp [vx, vy]) (fun x y ↦ by simp [h0])
    (differentiableOn_const 0)
    ((differentiableOn_const (-(f_bar : ℂ))).mul
      ((Complex.differentiable_sin.comp hmul).differentiableOn.div
        (Complex.differentiable_cos.comp hmul).differentiableOn
        (fun z hz ↦ complex_cos_mul_ne_zero_of_mem_ball hf hz)))
    ((differentiableOn_const (h₀ : ℂ)).mul
      ((Complex.differentiable_cos.comp hmul).differentiableOn.inv
        (fun z hz ↦ complex_cos_mul_ne_zero_of_mem_ball hf hz)))
    (fun t _ ↦ by simp [FX, vx])
    (fun t _ ↦ by simp only [FY, vy, Real.tan_eq_sin_div_cos]; push_cast; rfl)
    (fun t _ ↦ by simp only [FH, h0, sec_def]; push_cast; rfl)
    (fun t ht ↦ (anticyclonic_vor_a_i (F := F) (h₀ := h₀) hf).2.2.2 t
      (cos_mul_ne_zero_of_mem_Ioo hf rfl ht) |>.2.1)
    (fun t ht ↦ (anticyclonic_vor_a_i (F := F) (h₀ := h₀) hf).2.2.2 t
      (cos_mul_ne_zero_of_mem_Ioo hf rfl ht) |>.2.2.1)
    (fun t ht ↦ by
      convert (anticyclonic_vor_a_i (F := F) (h₀ := h₀) hf).2.2.2 t
        (cos_mul_ne_zero_of_mem_Ioo hf rfl ht) |>.2.2.2 using 1
      ring)
  refine isADMDecompositionOn_congr (fun x y t _ ↦ ?_) (fun x y t _ ↦ ?_)
    (fun x y t _ ↦ ?_) hadm
  · simp
  · simp [vx, vy]; ring
  · simp [h0]

/-- Pointwise convergence of the ADM series decomposition for Condition V on
`(-π / (2 * |f_bar|), π / (2 * |f_bar|))`. -/
theorem condV_isADMDecompositionOn {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn
      (Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condVInitial f_bar h₀).1 (condVInitial f_bar h₀).2.1 (condVInitial f_bar h₀).2.2
      (condVExactU f_bar) (condVExactV f_bar) (condVExactH f_bar h₀) := by
  have hadm := condV_condVII_adm_aux (F := F) (f_bar := f_bar) (h₀ := h₀) (s := 1) hf (by norm_num)
  have hu₀ : (fun (_ y : ℝ) ↦ ((1 : ℝ) * f_bar) * y) = (condVInitial f_bar h₀).1 := by
    ext x y; simp
  have hv₀ : (fun x y : ℝ ↦ (-(1 : ℝ) * f_bar) * x + f_bar * y) = (condVInitial f_bar h₀).2.1 := by
    ext x y; simp
  have hh₀ : (fun (_ _ : ℝ) ↦ h₀) = (condVInitial f_bar h₀).2.2 := by ext x y; simp
  rw [hu₀, hv₀, hh₀] at hadm
  rw [one_mul] at hadm
  refine isADMDecompositionOn_congr (fun x y t _ ↦ ?_) (fun x y t ht ↦ ?_)
    (fun x y t ht ↦ ?_) hadm
  · simp
  · rw [(condV_condVII_trig_identities f_bar h₀ x y t hf
      (cos_mul_ne_zero_of_mem_Ioo hf rfl ht)).2.1]
    ring
  · rw [(condV_condVII_trig_identities f_bar h₀ x y t hf
      (cos_mul_ne_zero_of_mem_Ioo hf rfl ht)).2.2.1]

/-- Pointwise convergence of the ADM series decomposition for Condition VI on
`(-π / (2 * |f_bar|), π / (2 * |f_bar|))`. -/
theorem condVI_isADMDecompositionOn {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn
      (Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condVIInitial f_bar h₀).1 (condVIInitial f_bar h₀).2.1 (condVIInitial f_bar h₀).2.2
      (condVIExactU f_bar) (condVIExactV f_bar) (condVIExactH f_bar h₀) := by
  have hIV := condIV_isADMDecompositionOn (F := F) (h₀ := h₀) (neg_ne_zero.mpr hf)
  rw [abs_neg] at hIV
  refine isADMDecompositionOn_swap ?_
  have hu₀ : (fun x' y' ↦ (condVIInitial f_bar h₀).2.1 y' x') =
      (condIVInitial (-f_bar) h₀).1 := by ext x' y'; simp
  have hv₀ : (fun x' y' ↦ (condVIInitial f_bar h₀).1 y' x') =
      (condIVInitial (-f_bar) h₀).2.1 := by ext x' y'; simp
  have hh₀ : (fun x' y' ↦ (condVIInitial f_bar h₀).2.2 y' x') =
      (condIVInitial (-f_bar) h₀).2.2 := by ext x' y'; simp
  have hu : (fun x' y' t ↦ condVIExactV f_bar y' x' t) = condIVExactU (-f_bar) := by
    ext x' y' t; simp
  have hv : (fun x' y' t ↦ condVIExactU f_bar y' x' t) = condIVExactV (-f_bar) := by
    ext x' y' t; simp [Real.tan_neg]
  have hh : (fun x' y' t ↦ condVIExactH f_bar h₀ y' x' t) = condIVExactH (-f_bar) h₀ := by
    ext x' y' t; simp [sec_def, Real.cos_neg]
  rwa [hu₀, hv₀, hh₀, hu, hv, hh]

/-- Pointwise convergence of the ADM series decomposition for Condition VII on
`(-π / (2 * |f_bar|), π / (2 * |f_bar|))`. -/
theorem condVII_isADMDecompositionOn {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn
      (Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condVIIInitial f_bar h₀).1 (condVIIInitial f_bar h₀).2.1 (condVIIInitial f_bar h₀).2.2
      (condVIIExactU f_bar) (condVIIExactV f_bar) (condVIIExactH f_bar h₀) := by
  have hadm :=
    condV_condVII_adm_aux (F := F) (f_bar := f_bar) (h₀ := h₀) (s := -1) hf (by norm_num)
  have hs : (-1 : ℝ) * f_bar = -f_bar := by ring
  rw [hs] at hadm
  have hsw := isADMDecompositionOn_swap
    (T := Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)))
    (F := F) (f_bar := f_bar)
    (u₀ := (condVIIInitial f_bar h₀).1) (v₀ := (condVIIInitial f_bar h₀).2.1)
    (h₀ := (condVIIInitial f_bar h₀).2.2)
    (u := fun x y t ↦ (f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))) * x +
      (f_bar / (1 + Real.sin (f_bar * t))) * y)
    (v := condVIIExactV f_bar)
    (h := fun _ _ t ↦ h₀ / (1 + Real.sin (f_bar * t)))
  have hu₀ : (fun x' y' ↦ (condVIIInitial f_bar h₀).2.1 y' x') = fun _ y ↦ -f_bar * y := by
    ext x' y'; simp
  have hv₀ : (fun x' y' ↦ (condVIIInitial f_bar h₀).1 y' x') =
      fun x y ↦ (-(-1 : ℝ) * f_bar) * x + f_bar * y := by
    ext x' y'; simp; ring
  have hh₀ : (fun x' y' ↦ (condVIIInitial f_bar h₀).2.2 y' x') = fun _ _ ↦ h₀ := by
    ext x' y'; simp
  have hu : (fun x' y' t ↦ condVIIExactV f_bar y' x' t) = fun _ y _ ↦ -f_bar * y := by
    ext x' y' t; simp
  have hv : (fun x' y' t ↦
      (f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))) * y' +
      (f_bar / (1 + Real.sin (f_bar * t))) * x') =
      fun x y t ↦ (-(-1 : ℝ) * f_bar / (1 + Real.sin (f_bar * t))) * x +
        (f_bar * Real.cos (f_bar * t) / (1 + Real.sin (f_bar * t))) * y := by
    ext x' y' t; ring
  rw [hu₀, hv₀, hh₀, hu, hv] at hsw
  refine isADMDecompositionOn_congr (fun x y t ht ↦ ?_) (fun x y t _ ↦ rfl)
    (fun x y t ht ↦ ?_) (hsw hadm)
  · rw [(condV_condVII_trig_identities f_bar h₀ x y t hf
      (cos_mul_ne_zero_of_mem_Ioo hf rfl ht)).2.2.2.1]
  · rw [(condV_condVII_trig_identities f_bar h₀ x y t hf
      (cos_mul_ne_zero_of_mem_Ioo hf rfl ht)).2.2.2.2]

private lemma ico_half_pi_div_abs_subset_Ioo {f_bar : ℝ} (hf : f_bar ≠ 0) :
    Set.Ico 0 (Real.pi / (2 * |f_bar|)) ⊆
      Set.Ioo (-(Real.pi / (2 * |f_bar|))) (Real.pi / (2 * |f_bar|)) := by
  intro t ht
  have hR : 0 < Real.pi / (2 * |f_bar|) := by positivity
  exact ⟨by linarith [ht.1], ht.2⟩

/-- Pointwise convergence of the ADM series decomposition for Condition IV on
`[0, π / (2 |f_bar|))`. -/
theorem condIV_isADMDecompositionOn_Ico {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condIVInitial f_bar h₀).1 (condIVInitial f_bar h₀).2.1 (condIVInitial f_bar h₀).2.2
      (condIVExactU f_bar) (condIVExactV f_bar) (condIVExactH f_bar h₀) :=
  isADMDecompositionOn_mono (ico_half_pi_div_abs_subset_Ioo hf) (condIV_isADMDecompositionOn hf)

/-- Pointwise convergence of the ADM series decomposition for Condition V on
`[0, π / (2 |f_bar|))`. -/
theorem condV_isADMDecompositionOn_Ico {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condVInitial f_bar h₀).1 (condVInitial f_bar h₀).2.1 (condVInitial f_bar h₀).2.2
      (condVExactU f_bar) (condVExactV f_bar) (condVExactH f_bar h₀) :=
  isADMDecompositionOn_mono (ico_half_pi_div_abs_subset_Ioo hf) (condV_isADMDecompositionOn hf)

/-- Pointwise convergence of the ADM series decomposition for Condition VI on
`[0, π / (2 |f_bar|))`. -/
theorem condVI_isADMDecompositionOn_Ico {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condVIInitial f_bar h₀).1 (condVIInitial f_bar h₀).2.1 (condVIInitial f_bar h₀).2.2
      (condVIExactU f_bar) (condVIExactV f_bar) (condVIExactH f_bar h₀) :=
  isADMDecompositionOn_mono (ico_half_pi_div_abs_subset_Ioo hf) (condVI_isADMDecompositionOn hf)

/-- Pointwise convergence of the ADM series decomposition for Condition VII on
`[0, π / (2 |f_bar|))`. -/
theorem condVII_isADMDecompositionOn_Ico {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsADMDecompositionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|)))
      F f_bar (fun _ _ ↦ 0)
      (condVIIInitial f_bar h₀).1 (condVIIInitial f_bar h₀).2.1 (condVIIInitial f_bar h₀).2.2
      (condVIIExactU f_bar) (condVIIExactV f_bar) (condVIIExactH f_bar h₀) :=
  isADMDecompositionOn_mono (ico_half_pi_div_abs_subset_Ioo hf) (condVII_isADMDecompositionOn hf)

/-! ### Finite Escape Time Blow-Up -/

private lemma tendsto_pos_div_nhdsGT_zero {l : Filter ℝ} {num den : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hnum : Filter.Tendsto num l (nhds L))
    (hden0 : Filter.Tendsto den l (nhds 0)) (hden_pos : ∀ᶠ t in l, 0 < den t) :
    Filter.Tendsto (fun t ↦ num t / den t) l Filter.atTop := by
  have hden_gt : Filter.Tendsto den l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within den hden0 hden_pos
  have hinv : Filter.Tendsto (fun t ↦ (den t)⁻¹) l Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  simpa [div_eq_mul_inv] using hnum.pos_mul_atTop hL hinv

/-- Finite escape-time blow-up for Condition IV: as
`t → (π / (2 * |f_bar|))⁻`, both `|v(x, y, t)|` (for `y ≠ 0`) and `|h(x, y, t)|` (for `h₀ ≠ 0`)
diverge to `+∞`. -/
theorem condIV_escape_time_blowup {f_bar h₀ : ℝ} (hf : f_bar ≠ 0) (hh₀ : h₀ ≠ 0)
    (x y : ℝ) (hy : y ≠ 0) :
    Filter.Tendsto (fun t ↦ |condIVExactV f_bar x y t|)
      (nhdsWithin (Real.pi / (2 * |f_bar|)) (Set.Iio (Real.pi / (2 * |f_bar|))))
      Filter.atTop ∧
    Filter.Tendsto (fun t ↦ |condIVExactH f_bar h₀ x y t|)
      (nhdsWithin (Real.pi / (2 * |f_bar|)) (Set.Iio (Real.pi / (2 * |f_bar|))))
      Filter.atTop := by
  let tEsc : ℝ := Real.pi / (2 * |f_bar|)
  let l : Filter ℝ := nhdsWithin tEsc (Set.Iio tEsc)
  have htEsc_pos : 0 < tEsc := by positivity
  have hev_Ioo : ∀ᶠ t in l, t ∈ Set.Ioo 0 tEsc := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioi.mem_nhds htEsc_pos] with t ht0 ht1
    exact ⟨ht0, ht1⟩
  have hden_pos : ∀ᶠ t in l, 0 < |Real.cos (f_bar * t)| := by
    filter_upwards [hev_Ioo] with t ht
    exact abs_pos.mpr (ico_half_pi_div_abs_subset_cos_ne_zero hf ⟨ht.1.le, ht.2⟩)
  have hmul_tend : Filter.Tendsto (fun t ↦ f_bar * t) l (nhds (f_bar * tEsc)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hcos_esc : Real.cos (f_bar * tEsc) = 0 := by
    rcases lt_trichotomy f_bar 0 with hf_neg | rfl | hf_pos
    · have heq : f_bar * tEsc = -(Real.pi / 2) := by
        dsimp only [tEsc]; rw [abs_of_neg hf_neg]; field_simp
      rw [heq, Real.cos_neg, Real.cos_pi_div_two]
    · exact absurd rfl hf
    · have heq : f_bar * tEsc = Real.pi / 2 := by
        dsimp only [tEsc]; rw [abs_of_pos hf_pos]; field_simp
      rw [heq, Real.cos_pi_div_two]
  have hsin_esc : |Real.sin (f_bar * tEsc)| = 1 := by
    rcases lt_trichotomy f_bar 0 with hf_neg | rfl | hf_pos
    · have heq : f_bar * tEsc = -(Real.pi / 2) := by
        dsimp only [tEsc]; rw [abs_of_neg hf_neg]; field_simp
      rw [heq, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one]
    · exact absurd rfl hf
    · have heq : f_bar * tEsc = Real.pi / 2 := by
        dsimp only [tEsc]; rw [abs_of_pos hf_pos]; field_simp
      rw [heq, Real.sin_pi_div_two, abs_one]
  have hden0 : Filter.Tendsto (fun t ↦ |Real.cos (f_bar * t)|) l (nhds 0) := by
    have h1 : Filter.Tendsto (fun t ↦ |Real.cos (f_bar * t)|) l
        (nhds |Real.cos (f_bar * tEsc)|) :=
      (continuous_abs.comp Real.continuous_cos).continuousAt.tendsto.comp hmul_tend
    rwa [hcos_esc, abs_zero] at h1
  refine ⟨?_, ?_⟩
  · have hnum : Filter.Tendsto (fun t ↦ |f_bar| * |y| * |Real.sin (f_bar * t)|) l
        (nhds (|f_bar| * |y|)) := by
      have h1 : Filter.Tendsto (fun t ↦ |f_bar| * |y| * |Real.sin (f_bar * t)|) l
          (nhds (|f_bar| * |y| * |Real.sin (f_bar * tEsc)|)) :=
        (continuous_const.mul
          (continuous_abs.comp Real.continuous_sin)).continuousAt.tendsto.comp hmul_tend
      rwa [hsin_esc, mul_one] at h1
    have hdiv := tendsto_pos_div_nhdsGT_zero (mul_pos (abs_pos.mpr hf) (abs_pos.mpr hy))
      hnum hden0 hden_pos
    convert hdiv using 1
    ext t
    simp [condIVExactV_apply, Real.tan_eq_sin_div_cos, abs_div, abs_mul, mul_div_assoc]
  · have hnum : Filter.Tendsto (fun _ : ℝ ↦ |h₀|) l (nhds |h₀|) := tendsto_const_nhds
    have hdiv := tendsto_pos_div_nhdsGT_zero (abs_pos.mpr hh₀) hnum hden0 hden_pos
    convert hdiv using 1
    ext t
    simp [condIVExactH_apply, sec_def, abs_mul, div_eq_mul_inv]

/-- Finite escape-time blow-up for Condition VI: as
`t → (π / (2 * |f_bar|))⁻`, both `|u(x, y, t)|` (for `x ≠ 0`) and `|h(x, y, t)|` (for `h₀ ≠ 0`)
diverge to `+∞`. -/
theorem condVI_escape_time_blowup {f_bar h₀ : ℝ} (hf : f_bar ≠ 0) (hh₀ : h₀ ≠ 0)
    (x y : ℝ) (hx : x ≠ 0) :
    Filter.Tendsto (fun t ↦ |condVIExactU f_bar x y t|)
      (nhdsWithin (Real.pi / (2 * |f_bar|)) (Set.Iio (Real.pi / (2 * |f_bar|))))
      Filter.atTop ∧
    Filter.Tendsto (fun t ↦ |condVIExactH f_bar h₀ x y t|)
      (nhdsWithin (Real.pi / (2 * |f_bar|)) (Set.Iio (Real.pi / (2 * |f_bar|))))
      Filter.atTop := by
  have hIV := condIV_escape_time_blowup hf hh₀ y x hx
  have hu : (fun t ↦ |condVIExactU f_bar x y t|) = fun t ↦ |condIVExactV f_bar y x t| := by
    ext t; simp
  have hh : (fun t ↦ |condVIExactH f_bar h₀ x y t|) = fun t ↦ |condIVExactH f_bar h₀ y x t| := by
    ext t; simp
  rwa [hu, hh]

private lemma condV_condVII_escape_aux {f_bar : ℝ} (hf : f_bar ≠ 0) (a b : ℝ) (hb : b ≠ 0) :
    let tEsc : ℝ := if 0 < f_bar then 3 * Real.pi / (2 * f_bar) else -Real.pi / (2 * f_bar)
    0 < tEsc ∧
    (∀ᶠ t in nhdsWithin tEsc (Set.Iio tEsc), Real.cos (f_bar * t) ≠ 0) ∧
    Filter.Tendsto
      (fun t ↦ |(a * Real.cos (f_bar * t) + b) / (1 + Real.sin (f_bar * t))|)
      (nhdsWithin tEsc (Set.Iio tEsc)) Filter.atTop := by
  intro tEsc
  have htEsc_pos : 0 < tEsc := by
    dsimp only [tEsc]
    split_ifs with hf_pos
    · positivity
    · have hf_neg : f_bar < 0 := lt_of_le_of_ne (not_lt.mp hf_pos) hf
      have hneg : 0 < -f_bar := neg_pos.mpr hf_neg
      have : -Real.pi / (2 * f_bar) = Real.pi / (2 * (-f_bar)) := by ring
      rw [this]; positivity
  let l : Filter ℝ := nhdsWithin tEsc (Set.Iio tEsc)
  let t₀ : ℝ := tEsc - Real.pi / |f_bar|
  have ht₀_lt : t₀ < tEsc := by
    dsimp only [t₀]; have : 0 < Real.pi / |f_bar| := by positivity
    linarith
  have hev_Ioo : ∀ᶠ t in l, t ∈ Set.Ioo t₀ tEsc := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioi.mem_nhds ht₀_lt] with t ht0 ht1
    exact ⟨ht0, ht1⟩
  have hcos_ne : ∀ᶠ t in l, Real.cos (f_bar * t) ≠ 0 := by
    filter_upwards [hev_Ioo] with t ht
    rcases lt_trichotomy f_bar 0 with hf_neg | rfl | hf_pos
    · have ht0_eq : t₀ = Real.pi / (2 * f_bar) := by
        dsimp only [t₀, tEsc]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hf_neg.le)), abs_of_neg hf_neg]
        field_simp; ring
      have ht1_eq : tEsc = -Real.pi / (2 * f_bar) := by
        dsimp only [tEsc]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hf_neg.le))
      have h1 : f_bar * t < Real.pi / 2 := by
        have := mul_lt_mul_of_neg_left ht.1 hf_neg; rw [ht0_eq] at this
        convert this using 1; field_simp
      have h2 : -(Real.pi / 2) < f_bar * t := by
        have := mul_lt_mul_of_neg_left ht.2 hf_neg; rw [ht1_eq] at this
        convert this using 1; field_simp
      exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨h2, h1⟩)
    · exact absurd rfl hf
    · have ht0_eq : t₀ = Real.pi / (2 * f_bar) := by
        dsimp only [t₀, tEsc]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf_pos h), abs_of_pos hf_pos]
        field_simp; ring
      have ht1_eq : tEsc = 3 * Real.pi / (2 * f_bar) := by
        dsimp only [tEsc]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hf_pos h)
      have h1 : Real.pi / 2 < f_bar * t := by
        have := mul_lt_mul_of_pos_left ht.1 hf_pos; rw [ht0_eq] at this
        convert this using 1; field_simp
      have h2 : f_bar * t < 3 * Real.pi / 2 := by
        have := mul_lt_mul_of_pos_left ht.2 hf_pos; rw [ht1_eq] at this
        convert this using 1; field_simp
      have hcp : 0 < Real.cos (f_bar * t - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hceq : Real.cos (f_bar * t) = -Real.cos (f_bar * t - Real.pi) := by
        have hpi := Real.cos_add_pi (f_bar * t - Real.pi)
        simp only [sub_add_cancel] at hpi; linarith
      rw [hceq]; linarith
  have hden_pos : ∀ᶠ t in l, 0 < |1 + Real.sin (f_bar * t)| := by
    filter_upwards [hcos_ne] with t hcos
    exact abs_pos.mpr (condV_condVII_trig_identities f_bar 1 0 0 t hf hcos).1
  have hmul_tend : Filter.Tendsto (fun t ↦ f_bar * t) l (nhds (f_bar * tEsc)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have htrig_esc : Real.cos (f_bar * tEsc) = 0 ∧ Real.sin (f_bar * tEsc) = -1 := by
    rcases lt_trichotomy f_bar 0 with hf_neg | rfl | hf_pos
    · have heq : f_bar * tEsc = -(Real.pi / 2) := by
        dsimp only [tEsc]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hf_neg.le))]
        field_simp
      rw [heq, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
      exact ⟨rfl, rfl⟩
    · exact absurd rfl hf
    · have heq : f_bar * tEsc = Real.pi / 2 + Real.pi := by
        dsimp only [tEsc]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf_pos h)]; field_simp; ring
      rw [heq, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, Real.sin_add_pi,
        Real.sin_pi_div_two]
      exact ⟨rfl, rfl⟩
  have hden0 : Filter.Tendsto (fun t ↦ |1 + Real.sin (f_bar * t)|) l (nhds 0) := by
    have h1 : Filter.Tendsto (fun t ↦ |1 + Real.sin (f_bar * t)|) l
        (nhds |1 + Real.sin (f_bar * tEsc)|) :=
      (continuous_abs.comp
        (continuous_const.add Real.continuous_sin)).continuousAt.tendsto.comp hmul_tend
    rw [htrig_esc.2] at h1; norm_num at h1; exact h1
  have hnum : Filter.Tendsto (fun t ↦ |a * Real.cos (f_bar * t) + b|) l (nhds |b|) := by
    have h1 : Filter.Tendsto (fun t ↦ |a * Real.cos (f_bar * t) + b|) l
        (nhds |a * Real.cos (f_bar * tEsc) + b|) :=
      (continuous_abs.comp ((continuous_const.mul Real.continuous_cos).add
        continuous_const)).continuousAt.tendsto.comp hmul_tend
    rwa [htrig_esc.1, mul_zero, zero_add] at h1
  have hdiv := tendsto_pos_div_nhdsGT_zero (abs_pos.mpr hb) hnum hden0 hden_pos
  exact ⟨htEsc_pos, hcos_ne, hdiv.congr' (Filter.Eventually.of_forall fun t ↦ (abs_div _ _).symm)⟩

/-- Finite escape-time blow-up for Condition V: as `t → tEsc⁻`
(where `tEsc = 3π / (2 * f_bar)` for `f_bar > 0` and `-π / (2 * f_bar)` for `f_bar < 0`), both
`|v(x, y, t)|` (for `x ≠ 0`) and `|h(x, y, t)|` (for `h₀ ≠ 0`) diverge to `+∞`. -/
theorem condV_escape_time_blowup {f_bar h₀ : ℝ} (hf : f_bar ≠ 0) (hh₀ : h₀ ≠ 0)
    (x y : ℝ) (hx : x ≠ 0) :
    let tEsc : ℝ := if 0 < f_bar then 3 * Real.pi / (2 * f_bar) else -Real.pi / (2 * f_bar)
    0 < tEsc ∧
    Filter.Tendsto (fun t ↦ |condVExactV f_bar x y t|)
      (nhdsWithin tEsc (Set.Iio tEsc)) Filter.atTop ∧
    Filter.Tendsto (fun t ↦ |condVExactH f_bar h₀ x y t|)
      (nhdsWithin tEsc (Set.Iio tEsc)) Filter.atTop := by
  intro tEsc
  obtain ⟨htEsc_pos, hcos_ne, hV_tend⟩ :=
    condV_condVII_escape_aux hf (f_bar * y) (-f_bar * x) (mul_ne_zero (neg_ne_zero.mpr hf) hx)
  obtain ⟨_, _, hH_tend⟩ := condV_condVII_escape_aux hf 0 h₀ hh₀
  refine ⟨htEsc_pos, ?_, ?_⟩
  · refine hV_tend.congr' ?_
    filter_upwards [hcos_ne] with t hcos
    rw [(condV_condVII_trig_identities f_bar h₀ x y t hf hcos).2.1]
    congr 1; ring
  · refine hH_tend.congr' ?_
    filter_upwards [hcos_ne] with t hcos
    rw [(condV_condVII_trig_identities f_bar h₀ x y t hf hcos).2.2.1]
    congr 1; ring

/-- Finite escape-time blow-up for Condition VII: as `t → tEsc⁻`
(where `tEsc = 3π / (2 * f_bar)` for `f_bar > 0` and `-π / (2 * f_bar)` for `f_bar < 0`), both
`|u(x, y, t)|` (for `y ≠ 0`) and `|h(x, y, t)|` (for `h₀ ≠ 0`) diverge to `+∞`. -/
theorem condVII_escape_time_blowup {f_bar h₀ : ℝ} (hf : f_bar ≠ 0) (hh₀ : h₀ ≠ 0)
    (x y : ℝ) (hy : y ≠ 0) :
    let tEsc : ℝ := if 0 < f_bar then 3 * Real.pi / (2 * f_bar) else -Real.pi / (2 * f_bar)
    0 < tEsc ∧
    Filter.Tendsto (fun t ↦ |condVIIExactU f_bar x y t|)
      (nhdsWithin tEsc (Set.Iio tEsc)) Filter.atTop ∧
    Filter.Tendsto (fun t ↦ |condVIIExactH f_bar h₀ x y t|)
      (nhdsWithin tEsc (Set.Iio tEsc)) Filter.atTop := by
  intro tEsc
  obtain ⟨htEsc_pos, hcos_ne, hU_tend⟩ :=
    condV_condVII_escape_aux hf (f_bar * x) (f_bar * y) (mul_ne_zero hf hy)
  obtain ⟨_, _, hH_tend⟩ := condV_condVII_escape_aux hf 0 h₀ hh₀
  refine ⟨htEsc_pos, ?_, ?_⟩
  · refine hU_tend.congr' ?_
    filter_upwards [hcos_ne] with t hcos
    rw [(condV_condVII_trig_identities f_bar h₀ x y t hf hcos).2.2.2.1]
    congr 1; ring
  · refine hH_tend.congr' ?_
    filter_upwards [hcos_ne] with t hcos
    rw [(condV_condVII_trig_identities f_bar h₀ x y t hf hcos).2.2.2.2]
    congr 1; ring

/-! ### Non-Degenerate Intended-Domain Witnesses for Theorems 3.7 and 3.8 -/

private lemma const_spatial_partials (c : ℝ) :
    ContDiff ℝ 2 (fun _ : ℝ × ℝ ↦ c) ∧
    (∀ x y : ℝ, partialX2 (fun _ _ ↦ c) x y = 0) ∧
    (∀ x y : ℝ, partialY2 (fun _ _ ↦ c) x y = 0) ∧
    (∀ x y : ℝ, partialXY (fun _ _ ↦ c) x y = 0) ∧
    (∀ x y : ℝ, partialX (fun _ _ ↦ c) x y = 0) ∧
    (∀ x y : ℝ, partialY (fun _ _ ↦ c) x y = 0) := by
  have hpx : partialX (fun _ _ : ℝ ↦ c) = fun _ _ ↦ 0 := by ext a b; exact partialX_const c a b
  have hpy : partialY (fun _ _ : ℝ ↦ c) = fun _ _ ↦ 0 := by ext a b; exact partialY_const c a b
  refine ⟨contDiff_const, ?_, ?_, ?_, fun x y ↦ partialX_const c x y,
    fun x y ↦ partialY_const c x y⟩
  · intro x y; rw [partialX2_apply, hpx, partialX_const]
  · intro x y; rw [partialY2_apply, hpy, partialY_const]
  · intro x y; rw [partialXY_apply, hpy, partialX_const]

/-- Non-degenerate joint-hypothesis witness for Lemma 3.5 (`adm_partial_derivative_coeff_tan_u`),
Theorem 3.7 (`adm_order_n_tan_u`), `IsSWESolutionOn`, and `SatisfiesSWEInitial` on
`T = [0, π / 2)` with `F = 1`, `f_bar = 1`, `h₀ = 1` using Condition IV. -/
theorem adm_order_n_tan_u_nonvacuous :
    let T : Set ℝ := Set.Ico 0 (Real.pi / 2)
    let F : ℝ := 1
    let f_bar : ℝ := 1
    let u₀ : ℝ → ℝ → ℝ := (condIVInitial 1 1).1
    let v₀ : ℝ → ℝ → ℝ := (condIVInitial 1 1).2.1
    let h₀ : ℝ → ℝ → ℝ := (condIVInitial 1 1).2.2
    let u : ℝ → ℝ → ℝ → ℝ := condIVExactU 1
    let v : ℝ → ℝ → ℝ → ℝ := condIVExactV 1
    let h : ℝ → ℝ → ℝ → ℝ := condIVExactH 1 1
    (0 : ℝ) ∈ T ∧
    (∀ x y : ℝ, u₀ x y = f_bar * y) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2) ∧
    (∀ x y : ℝ, partialX2 v₀ x y = 0) ∧
    (∀ x y : ℝ, partialY2 v₀ x y = 0) ∧
    (∀ x y : ℝ, partialXY v₀ x y = 0) ∧
    (∀ x y : ℝ, partialX h₀ x y = 0) ∧
    (∀ x y : ℝ, partialY h₀ x y = 0) ∧
    IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h ∧
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h ∧
    SatisfiesSWEInitial u₀ v₀ h₀ u v h ∧
    condIVExactV 1 0 1 (Real.pi / 4) ≠ condIVExactV 1 0 1 0 ∧
    condIVExactH 1 1 0 0 (Real.pi / 4) ≠ condIVExactH 1 1 0 0 0 := by
  intro T F f_bar u₀ v₀ h₀ u v h
  dsimp only [T, F, f_bar, u₀, v₀, h₀, u, v, h]
  have hT_eq : Set.Ico (0 : ℝ) (Real.pi / (2 * |(1 : ℝ)|)) = Set.Ico 0 (Real.pi / 2) := by simp
  have hadm := condIV_isADMDecompositionOn_Ico (F := 1) (f_bar := 1) (h₀ := 1) one_ne_zero
  have hsol := anticyclonic_vor_a_i (F := 1) (f_bar := 1) (h₀ := 1) one_ne_zero
  rw [hT_eq] at hadm hsol
  have hv₀_fn : (condIVInitial 1 1).2.1 = fun _ _ ↦ 0 := by ext x y; simp
  have hh₀_fn : (condIVInitial 1 1).2.2 = fun _ _ ↦ 1 := by ext x y; simp
  have hv₀_pair : (fun p : ℝ × ℝ ↦ (condIVInitial 1 1).2.1 p.1 p.2) = fun _ ↦ 0 := by
    ext p; simp
  have hh₀_pair : (fun p : ℝ × ℝ ↦ (condIVInitial 1 1).2.2 p.1 p.2) = fun _ ↦ 1 := by
    ext p; simp
  obtain ⟨h0_cd, h0_xx, h0_yy, h0_xy, _, _⟩ := const_spatial_partials 0
  obtain ⟨h1_cd, _, _, _, h1_x, h1_y⟩ := const_spatial_partials 1
  have hcos_lt : Real.cos (Real.pi / 4) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  rw [Real.cos_zero] at hcos_lt
  refine ⟨⟨le_rfl, Real.pi_div_two_pos⟩, fun x y ↦ by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hadm, hsol.2.1, hsol.2.2.1, by simp [Real.tan_pi_div_four], ?_⟩
  · rw [hv₀_pair]; exact h0_cd
  · rw [hh₀_pair]; exact h1_cd.of_le (by decide)
  · rw [hv₀_fn]; exact h0_xx
  · rw [hv₀_fn]; exact h0_yy
  · rw [hv₀_fn]; exact h0_xy
  · rw [hh₀_fn]; exact h1_x
  · rw [hh₀_fn]; exact h1_y
  · simp only [condIVExactH_apply, one_mul, mul_zero, sec_def, Real.cos_zero, inv_one]
    exact inv_ne_one.mpr hcos_lt.ne

/-- Non-degenerate joint-hypothesis witness for Lemma 3.6 (`adm_partial_derivative_coeff_tan_v`),
Theorem 3.8 (`adm_order_n_tan_v`), `IsSWESolutionOn`, and `SatisfiesSWEInitial` on
`T = [0, π / 2)` with `F = 1`, `f_bar = 1`, `h₀ = 1` using Condition VI. -/
theorem adm_order_n_tan_v_nonvacuous :
    let T : Set ℝ := Set.Ico 0 (Real.pi / 2)
    let F : ℝ := 1
    let f_bar : ℝ := 1
    let u₀ : ℝ → ℝ → ℝ := (condVIInitial 1 1).1
    let v₀ : ℝ → ℝ → ℝ := (condVIInitial 1 1).2.1
    let h₀ : ℝ → ℝ → ℝ := (condVIInitial 1 1).2.2
    let u : ℝ → ℝ → ℝ → ℝ := condVIExactU 1
    let v : ℝ → ℝ → ℝ → ℝ := condVIExactV 1
    let h : ℝ → ℝ → ℝ → ℝ := condVIExactH 1 1
    (0 : ℝ) ∈ T ∧
    (∀ x y : ℝ, v₀ x y = -f_bar * x) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2) ∧
    (∀ x y : ℝ, partialX2 u₀ x y = 0) ∧
    (∀ x y : ℝ, partialY2 u₀ x y = 0) ∧
    (∀ x y : ℝ, partialXY u₀ x y = 0) ∧
    (∀ x y : ℝ, partialX h₀ x y = 0) ∧
    (∀ x y : ℝ, partialY h₀ x y = 0) ∧
    IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h ∧
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h ∧
    SatisfiesSWEInitial u₀ v₀ h₀ u v h ∧
    condVIExactU 1 1 0 (Real.pi / 4) ≠ condVIExactU 1 1 0 0 ∧
    condVIExactH 1 1 0 0 (Real.pi / 4) ≠ condVIExactH 1 1 0 0 0 := by
  intro T F f_bar u₀ v₀ h₀ u v h
  dsimp only [T, F, f_bar, u₀, v₀, h₀, u, v, h]
  have hT_eq : Set.Ico (0 : ℝ) (Real.pi / (2 * |(1 : ℝ)|)) = Set.Ico 0 (Real.pi / 2) := by simp
  have hadm := condVI_isADMDecompositionOn_Ico (F := 1) (f_bar := 1) (h₀ := 1) one_ne_zero
  have hsol := anticyclonic_vor_b_i (F := 1) (f_bar := 1) (h₀ := 1) one_ne_zero
  rw [hT_eq] at hadm hsol
  have hu₀_fn : (condVIInitial 1 1).1 = fun _ _ ↦ 0 := by ext x y; simp
  have hh₀_fn : (condVIInitial 1 1).2.2 = fun _ _ ↦ 1 := by ext x y; simp
  have hu₀_pair : (fun p : ℝ × ℝ ↦ (condVIInitial 1 1).1 p.1 p.2) = fun _ ↦ 0 := by
    ext p; simp
  have hh₀_pair : (fun p : ℝ × ℝ ↦ (condVIInitial 1 1).2.2 p.1 p.2) = fun _ ↦ 1 := by
    ext p; simp
  obtain ⟨h0_cd, h0_xx, h0_yy, h0_xy, _, _⟩ := const_spatial_partials 0
  obtain ⟨h1_cd, _, _, _, h1_x, h1_y⟩ := const_spatial_partials 1
  have hcos_lt : Real.cos (Real.pi / 4) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  rw [Real.cos_zero] at hcos_lt
  refine ⟨⟨le_rfl, Real.pi_div_two_pos⟩, fun x y ↦ by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hadm, hsol.2.1, hsol.2.2.1, by simp [Real.tan_pi_div_four], ?_⟩
  · rw [hu₀_pair]; exact h0_cd
  · rw [hh₀_pair]; exact h1_cd.of_le (by decide)
  · rw [hu₀_fn]; exact h0_xx
  · rw [hu₀_fn]; exact h0_yy
  · rw [hu₀_fn]; exact h0_xy
  · rw [hh₀_fn]; exact h1_x
  · rw [hh₀_fn]; exact h1_y
  · simp only [condVIExactH_apply, one_mul, mul_zero, sec_def, Real.cos_zero, inv_one]
    exact inv_ne_one.mpr hcos_lt.ne

end Papers.arxiv_2301_02957
