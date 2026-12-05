module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19364.EndpointContinuation
public import Papers.arxiv_2305_19364.RadialContinuation
public import Papers.arxiv_2305_19364.SelfSimilarReductions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Existence and Uniqueness of Radial Profiles (Theorem 1.1, Lemmas 2.2 and 2.3)

Global existence and uniqueness on $[0, \infty)$ (and lifting to classical radial solutions on
$\mathbb{R}^n$) for the odd-$k$ radial $k$-Hessian self-similar profile ODE in Sections 1–2 of
`arXiv:2305.19364`:

* `Papers.arxiv_2305_19364.constant_radial_profile_iff_of_alpha_zero_beta_pos`: uniqueness of the
  constant solution $v(r) = a$ when $\alpha = 0$, $\beta > 0$, and $k$ is odd (Section 2,
  lines 193 and 275).
* `Papers.arxiv_2305_19364.exists_unique_radialProfile_mainth` and
  `Papers.arxiv_2305_19364.exists_profilePDESolution_mainth`: Theorem 1.1,
  global existence, uniqueness, and strict monotonicity $E'(r) > 0$ for odd $1 \le k \le n$,
  $a > 0$, $\beta > 0$, and $\alpha \le \frac{\beta(n - 2k)}{k}$.
* `Papers.arxiv_2305_19364.exists_unique_radialProfile_of_beta_zero` and
  `separable_typeII_blowup_of_odd_gt_one`: Lemma 2.2 for odd $k$, $a > 0$, $\alpha < 0$, $\beta
  = 0$, and the resulting
  separable Type II finite-time blow-up solution $u(t, x) = (T - t)^{-1/(k - 1)} v(\|x\|)$ for
  odd $k > 1$.
* `exists_unique_radialProfile_of_negative_exponents`: Lemma 2.3 for odd $k$, $a > 0$, and $0 >
  n\beta \ge \alpha$.

## Source correspondence

* Section 1 (`k-Hessian_similarity_solutions.tex`, lines 169–180): Theorem 1.1.
* Section 2 (`k-Hessian_similarity_solutions.tex`, lines 193–202, 272–393): proof of Theorem 1.1
  (–), Lemma 2.2 (,
  –), separable Type II blow-up (lines 374–378), and
  Lemma 2.3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2305_19364

/-! ### 1. Flux Integral Identity and Grönwall Bounds -/

/-- Integrated flux identity: for any local solution $v$ on $[0, R)$ with
$1 \le k \le n$ odd, $a \ne 0$, and $\alpha \ne 0$,
$c_{n,k} r^{n - k} (v'(r))^k = -\beta r^n v(r) + (n\beta - \alpha) \int_0^r \tau^{n - 1} v(\tau)
\, d\tau$ for all $r \in (0, R)$. -/
private lemma radial_flux_eq_integral {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R : ℝ} (ha : a ≠ 0) (hα : α ≠ 0) {v : ℝ → ℝ}
    (hv : IsRadialProfileODESolution n k α β a R v) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) =
      -β * r ^ n * v r + ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ := by
  have hk1 : 1 ≤ k := hk.pos
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hdv := (hv.eq_volterraOp_and_origin_limits hk hkn ha hα).2.1 r hr
  have hpow_k : (deriv v r) ^ k =
      -(α * volterraF n k α β v r / hessianRadialConst n k) := by
    rw [hdv, volterraG_def, ← oddRoot_neg, oddRoot_pow hk]
  rw [hpow_k, volterraF_of_pos n k α β v hr.1]
  have h_rn : r ^ (n - k) * r ^ k = r ^ n := by rw [← pow_add]; congr 1; omega
  calc hessianRadialConst n k *
        (r ^ (n - k) * -(α * (r ^ k * ((β / α) * v r +
          (1 - (n : ℝ) * β / α) * (r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ)) /
          hessianRadialConst n k))
      = -(r ^ (n - k) * r ^ k) * (α * ((β / α) * v r +
          (1 - (n : ℝ) * β / α) * (r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ)) := by
        field_simp [hc_pos.ne']
    _ = -r ^ n * (β * v r + (α - (n : ℝ) * β) * (r ^ n)⁻¹ *
          ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ) := by
        rw [h_rn]
        congr 1
        field_simp [hα]
    _ = -β * r ^ n * v r + ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ := by
        have hr_n_ne : r ^ n ≠ 0 := pow_ne_zero n hr.1.ne'
        field_simp [hr_n_ne]
        ring

/-- Linear Grönwall upper bound on $[r_0, R)$: if $v$ is continuous and nonnegative at $r_0$,
differentiable on $(r_0, R)$ with $v'(r) \le C v(r)$ for some $C \ge 0$, then
$v(r) \le v(r_0) \exp(C R)$ for all $r \in [r_0, R)$. -/
private lemma gronwall_exp_le_of_deriv_le {v : ℝ → ℝ} {r₀ R C : ℝ}
    (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hv₀ : 0 ≤ v r₀)
    (hv_cont : ContinuousOn v (Set.Ico r₀ R))
    (hv_diff : DifferentiableOn ℝ v (Set.Ioo r₀ R))
    (hderiv_le : ∀ r ∈ Set.Ioo r₀ R, deriv v r ≤ C * v r) :
    ∀ r ∈ Set.Ico r₀ R, v r ≤ v r₀ * Real.exp (C * R) := by
  intro r hr
  let g : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * v s
  have hg_cont : ContinuousOn g (Set.Icc r₀ r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hv_cont.mono (Set.Icc_subset_Ico_right hr.2))
  have hg_anti : AntitoneOn g (Set.Icc r₀ r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r₀ r) hg_cont ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Set.Ioo r₀ R := ⟨hs.1, hs.2.trans hr.2⟩
      exact (((hasDerivAt_id s).const_mul (-C)).exp.differentiableAt.differentiableWithinAt).mul
        ((hv_diff s hs_Ioo).differentiableAt
          (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)).differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Set.Ioo r₀ R := ⟨hs.1, hs.2.trans hr.2⟩
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-C * t)) (-C * Real.exp (-C * s)) s :=
        (((hasDerivAt_id' s).const_mul (-C)).exp).congr_deriv (by ring)
      have hd_g : HasDerivAt g (Real.exp (-C * s) * (deriv v s - C * v s)) s := by
        refine (hd_exp.mul
          ((hv_diff s hs_Ioo).differentiableAt
            (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)).hasDerivAt).congr_deriv ?_
        ring
      rw [hd_g.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hderiv_le s hs_Ioo))
  have hgr_le : g r ≤ g r₀ := hg_anti ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
  dsimp only [g] at hgr_le
  have hv_le1 : v r ≤ v r₀ * Real.exp (C * (r - r₀)) := by
    have hmul := mul_le_mul_of_nonneg_left hgr_le (Real.exp_pos (C * r)).le
    have h1 : Real.exp (C * r) * (Real.exp (-C * r) * v r) = v r := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    have h2 : Real.exp (C * r) * (Real.exp (-C * r₀) * v r₀) = v r₀ * Real.exp (C * (r - r₀)) := by
      calc Real.exp (C * r) * (Real.exp (-C * r₀) * v r₀)
          = v r₀ * (Real.exp (C * r) * Real.exp (-C * r₀)) := by ring
        _ = v r₀ * Real.exp (C * (r - r₀)) := by rw [← Real.exp_add]; congr 2; ring
    linarith
  have hexp_mono : Real.exp (C * (r - r₀)) ≤ Real.exp (C * R) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith [hr₀, show r < R from hr.2]) hC)
  exact hv_le1.trans (mul_le_mul_of_nonneg_left hexp_mono hv₀)

/-- Monotonicity of a `C²` function on `[0, R)` with positive derivative on `(0, R)`. -/
private lemma monotoneOn_Ico_of_contDiffOn_deriv_pos {v : ℝ → ℝ} {R : ℝ}
    (hv_cont : ContinuousOn v (Set.Ico 0 R))
    (hv_cd2 : ContDiffOn ℝ 2 v (Set.Ioo 0 R))
    (hdv_pos : ∀ r ∈ Set.Ioo 0 R, 0 < deriv v r) :
    MonotoneOn v (Set.Ico 0 R) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 R) hv_cont ?_ ?_
  · rw [interior_Ico]
    intro r hr
    exact ((hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt
      (by norm_num)).differentiableWithinAt
  · rw [interior_Ico]
    intro r hr
    exact (hdv_pos r hr).le

/-- Sublinear power Grönwall bound used in Lemmas 2.2 and 2.3: if $v$ is continuous on $[0, R)$,
$0 < a = v(0) \le v(r)$ on $[0, R)$, $v$ is differentiable on $(0, R)$, and
$0 < v'(r) \le K_0 r v(r)^{1 / k}$ on $(0, R)$ with $1 \le k$ and $K_0 > 0$, then
$v(r) \le a \exp(C R)$ and $|v'(r)| \le C a \exp(C R)$ on $[0, R)$ where
$C = K_0 R a^{1 / k - 1} > 0$. -/
private lemma sublinear_power_apriori_upper {k : ℕ} (hk1 : 1 ≤ k)
    {a R K₀ : ℝ} (ha : 0 < a) (hR : 0 < R) (hK₀ : 0 < K₀) {v : ℝ → ℝ}
    (hv0 : v 0 = a)
    (hv_cont : ContinuousOn v (Set.Ico 0 R))
    (hv_diff : DifferentiableOn ℝ v (Set.Ioo 0 R))
    (hv_ge_a : ∀ r ∈ Set.Ico 0 R, a ≤ v r)
    (hdv_pos : ∀ r ∈ Set.Ioo 0 R, 0 < deriv v r)
    (hdv_le : ∀ r ∈ Set.Ioo 0 R, deriv v r ≤ K₀ * r * v r ^ ((1 : ℝ) / (k : ℝ))) :
    ∃ M_v M_p : ℝ,
      ∀ r ∈ Set.Ico (R / 2) R, v r ≤ M_v ∧ |deriv v r| ≤ M_p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h1k_le_one : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]
    exact_mod_cast hk1
  set C : ℝ := K₀ * R * a ^ ((1 : ℝ) / (k : ℝ) - 1)
  have hC_pos : 0 < C := mul_pos (mul_pos hK₀ hR) (Real.rpow_pos_of_pos ha _)
  have hlin_le : ∀ r ∈ Set.Ioo 0 R, deriv v r ≤ C * v r := by
    intro r hr
    have hvr_ge : a ≤ v r := hv_ge_a r ⟨hr.1.le, hr.2⟩
    have hvr_pos : 0 < v r := lt_of_lt_of_le ha hvr_ge
    have hratio_ge : 1 ≤ v r / a := (one_le_div ha).mpr hvr_ge
    have hrpow_le : (v r / a) ^ ((1 : ℝ) / (k : ℝ)) ≤ v r / a := by
      simpa using Real.rpow_le_rpow_of_exponent_le hratio_ge h1k_le_one
    have hv_pow_le : v r ^ ((1 : ℝ) / (k : ℝ)) ≤ a ^ ((1 : ℝ) / (k : ℝ) - 1) * v r := by
      rw [Real.div_rpow hvr_pos.le ha.le] at hrpow_le
      have h1 : v r ^ ((1 : ℝ) / (k : ℝ)) ≤ (v r / a) * a ^ ((1 : ℝ) / (k : ℝ)) := by
        exact (div_le_iff₀ (Real.rpow_pos_of_pos ha _)).mp hrpow_le
      have ha_sub : a ^ ((1 : ℝ) / (k : ℝ) - 1) = a⁻¹ * a ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_neg_one, mul_comm]
      rw [ha_sub]
      linarith [show (v r / a) * a ^ ((1 : ℝ) / (k : ℝ)) =
        a⁻¹ * a ^ ((1 : ℝ) / (k : ℝ)) * v r by ring]
    calc deriv v r ≤ K₀ * r * v r ^ ((1 : ℝ) / (k : ℝ)) := hdv_le r hr
      _ ≤ K₀ * R * (a ^ ((1 : ℝ) / (k : ℝ) - 1) * v r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr.2.le hK₀.le) hv_pow_le
            (Real.rpow_nonneg hvr_pos.le _) (mul_nonneg hK₀.le hR.le)
      _ = C * v r := by dsimp only [C]; ring
  have hv0_nn : 0 ≤ v 0 := by rw [hv0]; exact ha.le
  have hv_upper := gronwall_exp_le_of_deriv_le le_rfl hC_pos.le hv0_nn hv_cont hv_diff hlin_le
  set M_v : ℝ := v 0 * Real.exp (C * R)
  set M_p : ℝ := C * M_v
  refine ⟨M_v, M_p, fun r hr ↦ ?_⟩
  have hr_0R : r ∈ Set.Ico 0 R := ⟨(half_pos hR).le.trans hr.1, hr.2⟩
  have hr_Ioo : r ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le (half_pos hR) hr.1, hr.2⟩
  have hvr_le : v r ≤ M_v := hv_upper r hr_0R
  refine ⟨hvr_le, ?_⟩
  rw [abs_of_pos (hdv_pos r hr_Ioo)]
  exact (hlin_le r hr_Ioo).trans (mul_le_mul_of_nonneg_left hvr_le hC_pos.le)

/-- Lower bound on $|v'(r)|$ on $[R / 2, R)$ when $|r^{n - k} (v'(r))^k|$ is bounded below by its
value at $R / 2$ ($1 \le k \le n$ odd). -/
private lemma deriv_abs_lower_bound_of_flux_ge_half {n k : ℕ} (hk : Odd k)
    {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (hflux : ∀ r ∈ Set.Ico (R / 2) R,
      |(R / 2) ^ (n - k) * (deriv v (R / 2)) ^ k| ≤ |r ^ (n - k) * (deriv v r) ^ k|)
    (hdv_half : deriv v (R / 2) ≠ 0) :
    ∃ m_p : ℝ, 0 < m_p ∧ ∀ r ∈ Set.Ico (R / 2) R, m_p ≤ |deriv v r| := by
  have hk1 : 1 ≤ k := hk.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hhalf_pos : 0 < R / 2 := half_pos hR
  set F_half : ℝ := |(R / 2) ^ (n - k) * (deriv v (R / 2)) ^ k|
  have hF_half_pos : 0 < F_half :=
    abs_pos.mpr (mul_ne_zero (pow_ne_zero _ hhalf_pos.ne') (pow_ne_zero _ hdv_half))
  set m_p : ℝ := (F_half / R ^ (n - k)) ^ ((1 : ℝ) / (k : ℝ))
  have hm_p_pos : 0 < m_p := Real.rpow_pos_of_pos (div_pos hF_half_pos (pow_pos hR _)) _
  refine ⟨m_p, hm_p_pos, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hhalf_pos hr.1
  have hr_pow_le : r ^ (n - k) ≤ R ^ (n - k) := pow_le_pow_left₀ hr_pos.le hr.2.le _
  have h1 : F_half ≤ r ^ (n - k) * |deriv v r| ^ k := by
    have h := hflux r hr
    rwa [abs_mul, abs_of_pos (pow_pos hr_pos _), abs_pow] at h
  have h2 : F_half ≤ R ^ (n - k) * |deriv v r| ^ k :=
    h1.trans (mul_le_mul_of_nonneg_right hr_pow_le (pow_nonneg (abs_nonneg _) k))
  have h3 : F_half / R ^ (n - k) ≤ |deriv v r| ^ k :=
    (div_le_iff₀ (pow_pos hR _)).mpr (by linarith)
  have h4 := Real.rpow_le_rpow (div_nonneg hF_half_pos.le (pow_nonneg hR.le _)) h3
    (one_div_nonneg.mpr hk_pos.le)
  rw [← Real.rpow_natCast |deriv v r| k, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h4
  exact h4

/-! ### 2. Uniqueness of the Constant Solution for $\alpha = 0, \beta > 0$, $k$ Odd -/

/-- When $\alpha = 0$, $\beta > 0$, $1 \le k \le n$ is odd, and $a > 0$, the constant function
$v(r) = a$ is the unique global radial profile solution on $[0, \infty)$ (Section 2,
lines 193 and 275 of `arXiv:2305.19364`). -/
theorem constant_radial_profile_iff_of_alpha_zero_beta_pos {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    IsGlobalRadialProfileSolution n k 0 β a (fun _ ↦ a) ∧
      ∀ v : ℝ → ℝ, IsGlobalRadialProfileSolution n k 0 β a v →
        ∀ r ≥ 0, v r = a := by
  have hk1 : 1 ≤ k := hk.pos
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  rw [isGlobalRadialProfileSolution_iff]
  refine ⟨⟨continuousOn_const, contDiffOn_const, rfl, hasDerivWithinAt_const 0 (Set.Ici 0) a,
    fun _ _ ↦ ha, fun r (hr : 0 < r) ↦ ?_⟩, fun v hv r hr ↦ ?_⟩
  · have hzero : (fun s : ℝ ↦ s ^ (n - k) * (deriv (fun _ : ℝ ↦ a) s) ^ k) = fun _ ↦ 0 := by
      funext s; simp [Nat.ne_of_gt hk1]
    rw [hzero]; simp
  · obtain ⟨hv_cont, hv_cd, hv0, hv_d0, _, hv_ode⟩ :=
      (isGlobalRadialProfileSolution_iff _ _ _ _ _ _).mp hv
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hv0
    · let F : ℝ → ℝ := fun s ↦ s ^ (n - k) * (deriv v s) ^ k
      have hF_deriv : ∀ s > 0,
          HasDerivAt F (-(β / hessianRadialConst n k) * s ^ n * deriv v s) s := by
        intro s hs
        have hv_at : ContDiffAt ℝ 2 v s := hv_cd.contDiffAt (Ioi_mem_nhds hs)
        have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
          (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        have hF_hd : HasDerivAt F (deriv F s) s :=
          (((differentiableAt_pow (n - k)).mul
            ((hdv_cd.differentiableAt one_ne_zero).pow k))).hasDerivAt
        have h1 := hv_ode s hs
        simp only [zero_mul] at h1
        have h2 : hessianRadialConst n k * (s ^ (n - 1))⁻¹ * deriv F s = -(β * s * deriv v s) := by
          linarith
        have h3 : deriv F s = -(β / hessianRadialConst n k) * s ^ n * deriv v s := by
          have hs1_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hs.ne'
          have hsn : s ^ n = s ^ (n - 1) * s := by
            conv_lhs => rw [← Nat.sub_add_cancel (hk1.trans hkn), pow_succ]
          rw [hsn]
          field_simp [hc_pos.ne', hs1_ne] at h2 ⊢
          linarith
        rwa [h3] at hF_hd
      let G : ℝ → ℝ := fun s ↦ (F s) ^ 2
      have hG_anti : AntitoneOn G (Set.Ioi 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
          (fun s hs ↦ ((hF_deriv s hs).continuousAt.pow 2).continuousWithinAt)
          (fun s hs ↦
            ((hF_deriv s (by simpa [interior_Ioi] using hs)).pow
              2).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ ?_)
        have hs' : 0 < s := by simpa [interior_Ioi] using hs
        have hd_G : HasDerivAt G
            (2 * F s * (-(β / hessianRadialConst n k) * s ^ n * deriv v s)) s :=
          ((hF_deriv s hs').pow 2).congr_deriv (by ring)
        rw [hd_G.deriv]
        have heven : Even (k + 1) := hk.add_odd odd_one
        have hpow_even_nn : 0 ≤ (deriv v s) ^ (k + 1) := heven.pow_nonneg _
        have hpow_split : (deriv v s) ^ k * deriv v s = (deriv v s) ^ (k + 1) := by
          rw [pow_succ]
        have hcalc : (2 : ℝ) * F s * (-(β / hessianRadialConst n k) * s ^ n * deriv v s) =
            -(2 * (β / hessianRadialConst n k) * s ^ (2 * n - k) * (deriv v s) ^ (k + 1)) := by
          dsimp only [F]
          have hsn : s ^ (n - k) * s ^ n = s ^ (2 * n - k) := by
            rw [← pow_add]; congr 1; omega
          calc (2 : ℝ) * (s ^ (n - k) * (deriv v s) ^ k) *
                (-(β / hessianRadialConst n k) * s ^ n * deriv v s)
              = -(2 * (β / hessianRadialConst n k) * (s ^ (n - k) * s ^ n) *
                  ((deriv v s) ^ k * deriv v s)) := by ring
            _ = -(2 * (β / hessianRadialConst n k) * s ^ (2 * n - k) * (deriv v s) ^ (k + 1)) := by
                  rw [hsn, hpow_split]
        rw [hcalc]
        have hpos_coeff : 0 ≤ 2 * (β / hessianRadialConst n k) * s ^ (2 * n - k) *
            (deriv v s) ^ (k + 1) :=
          mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (div_pos hβ hc_pos).le)
            (pow_nonneg hs'.le _)) hpow_even_nn
        linarith
      have hFr0 : ∀ r₀ > 0, F r₀ = 0 := by
        intro r₀ hr₀
        by_contra hF_ne
        set c0 : ℝ := (F r₀) ^ 2
        have hc0_pos : 0 < c0 := sq_pos_of_ne_zero hF_ne
        have hsl_lim : Tendsto (fun s ↦ |(v s - v 0) / s| ^ (2 * k)) (𝓝[>] 0) (𝓝 0) := by
          have hd0 := hasDerivWithinAt_iff_tendsto_slope.mp hv_d0
          have heq_set : (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 := by
            ext u; simp [lt_iff_le_and_ne, eq_comm]
          rw [heq_set] at hd0
          have h1 := ((continuous_abs.tendsto (0 : ℝ)).comp hd0).pow (2 * k)
          rw [abs_zero, zero_pow (by omega : 2 * k ≠ 0)] at h1
          exact h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun s _ ↦ by
            simp [slope_def_field])
        have hev_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(v s - v 0) / s| ^ (2 * k) < c0 :=
          hsl_lim.eventually (gt_mem_nhds hc0_pos)
        have hev_Ioc : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc (0 : ℝ) (min r₀ 1) :=
          Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_min hr₀ zero_lt_one)))
        rcases (hev_lt.and hev_Ioc).exists with ⟨s, hlt_s, hs_Ioc⟩
        obtain ⟨u, hu, hslope⟩ := exists_deriv_eq_slope v hs_Ioc.1
          (hv_cont.mono fun z hz ↦ hz.1)
          ((hv_cd.differentiableOn (by norm_num)).mono fun z hz ↦ hz.1)
        rw [sub_zero] at hslope
        have hu_le_r : u ≤ r₀ := hu.2.le.trans (hs_Ioc.2.trans (min_le_left r₀ 1))
        have hu_le_1 : u ≤ 1 := hu.2.le.trans (hs_Ioc.2.trans (min_le_right r₀ 1))
        have hGr_le_Gu : c0 ≤ G u := hG_anti hu.1 hr₀ hu_le_r
        have hGu_le : G u ≤ |(v s - v 0) / s| ^ (2 * k) := by
          dsimp only [G, F]
          rw [mul_pow, ← pow_mul, ← pow_mul, hslope]
          have heven_2k : Even (2 * k) := even_two.mul_right k
          have hu_pow : u ^ ((n - k) * 2) ≤ 1 := pow_le_one₀ hu.1.le hu_le_1
          have hpow_abs : ((v s - v 0) / s) ^ (k * 2) = |(v s - v 0) / s| ^ (2 * k) := by
            rw [mul_comm k 2, ← heven_2k.pow_abs]
          rw [hpow_abs]
          calc u ^ ((n - k) * 2) * |(v s - v 0) / s| ^ (2 * k)
              ≤ 1 * |(v s - v 0) / s| ^ (2 * k) :=
                mul_le_mul_of_nonneg_right hu_pow (pow_nonneg (abs_nonneg _) _)
            _ = |(v s - v 0) / s| ^ (2 * k) := one_mul _
        linarith
      have hdv_zero : ∀ s > 0, deriv v s = 0 := fun s hs ↦
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hFr0 s hs)).resolve_left (pow_ne_zero _ hs.ne'))
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hr_pos
        (hv_cont.mono fun z hz ↦ hz.1)
        ((hv_cd.differentiableOn (by norm_num)).mono fun z hz ↦ hz.1)
      have h0 : (v r - v 0) / r = 0 := by
        have h1 : (v r - v 0) / (r - 0) = 0 := by rw [← hslope, hdv_zero c hc.1]
        simpa [sub_zero] using h1
      have hsub0 : v r - v 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hr_pos.ne'
      linarith

/-! ### 3. Main Global Existence and Uniqueness Theorem (Theorem 1.1, ) -/

/-- **Theorem 1.1 (, radial profile ODE)**: let $a > 0$,
$\alpha, \beta \in \mathbb{R}$, and let $k$ be an odd integer with $1 \le k \le n$. Assume
: $\alpha \le \frac{\beta(n - 2k)}{k}$ and $\beta > 0$. Then there exists a
unique global radial profile solution $v$ on $[0, \infty)$, and whenever $\alpha \ne 0$
($\delta = \beta / \alpha$), the energy function $E(r) = r^2 v(r)^{2\delta}$ satisfies
$E'(r) > 0$ for all $r > 0$. -/
theorem exists_unique_radialProfile_mainth {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hcond : α ≤ β * ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ)) :
    (∃ v : ℝ → ℝ, IsGlobalRadialProfileSolution n k α β a v ∧
      ∀ w : ℝ → ℝ, IsGlobalRadialProfileSolution n k α β a w → ∀ r ≥ 0, w r = v r) ∧
      (α ≠ 0 → ∀ v : ℝ → ℝ, IsGlobalRadialProfileSolution n k α β a v →
        ∀ r > 0, 0 < deriv (fun s ↦ s ^ 2 * v s ^ (2 * (β / α))) r) := by
  have hk1 : 1 ≤ k := hk.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  by_cases hα : α = 0
  · subst hα
    obtain ⟨hconst, huniq⟩ := constant_radial_profile_iff_of_alpha_zero_beta_pos hk hkn hβ ha
    exact ⟨⟨fun _ ↦ a, hconst, fun w hw r hr ↦ huniq w hw r hr⟩, fun h0 ↦ absurd rfl h0⟩
  · have hcond' : (k : ℝ) * α / β ≤ (n : ℝ) - 2 * (k : ℝ) := by
      rw [div_le_iff₀ hβ]
      have h1 : α * (k : ℝ) ≤ β * ((n : ℝ) - 2 * (k : ℝ)) := (le_div_iff₀ hk_pos).mp hcond
      linarith
    obtain ⟨r_init, v_init, hr_init, hv_init, _, _⟩ :=
      exists_local_radialProfileODESolution hk hkn ha hα
    have hunique_loc : ∀ {R : ℝ}, 0 < R → ∀ {v₁ v₂ : ℝ → ℝ},
        IsRadialProfileODESolution n k α β a R v₁ →
        IsRadialProfileODESolution n k α β a R v₂ →
        ∀ r ∈ Set.Ico 0 R, v₁ r = v₂ r := by
      intro R hR v₁ v₂ hv₁ hv₂
      have hsign := (radialProfile_starlike_and_deriv_sign hk hkn ha hα hβ.ne' hcond' hv₁).2
      refine hv₁.eq_of_deriv_ne_zero hk hkn ha hα hv₂ fun r hr ↦ ?_
      rcases ne_iff_lt_or_gt.mp hα with hα_neg | hα_pos
      · exact (hsign.2 hα_neg r ⟨hr.1, hr.2⟩).ne'
      · exact (hsign.1 hα_pos r ⟨hr.1, hr.2⟩).ne
    have hapriori : ∀ {R : ℝ}, 0 < R → ∀ {v : ℝ → ℝ},
        IsRadialProfileODESolution n k α β a R v →
        ∃ m_v M_v m_p M_p : ℝ, 0 < m_v ∧ 0 < m_p ∧
          ∀ r ∈ Set.Ico (R / 2) R,
            m_v ≤ v r ∧ v r ≤ M_v ∧ m_p ≤ |deriv v r| ∧ |deriv v r| ≤ M_p := by
      intro R hR v hv
      obtain ⟨_, hv_cont, hv_cd2, hv0, _, hv_pos, hv_ode⟩ :=
        (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
      have hstar := radialProfile_starlike_and_deriv_sign hk hkn ha hα hβ.ne' hcond' hv
      set δ : ℝ := β / α
      have hhalf_pos : 0 < R / 2 := half_pos hR
      have hhalf_lt : R / 2 < R := half_lt_self hR
      rcases ne_iff_lt_or_gt.mp hα with hα_neg | hα_pos
      · -- Case $\alpha < 0$
        have hδ_neg : δ < 0 := div_neg_of_pos_of_neg hβ hα_neg
        have hneg_δ_pos : 0 < -δ := neg_pos.mpr hδ_neg
        have hdv_pos : ∀ r ∈ Set.Ioo 0 R, 0 < deriv v r := fun r hr ↦
          hstar.2.2 hα_neg r ⟨hr.1, hr.2⟩
        have hv_mono : MonotoneOn v (Set.Ico 0 R) :=
          monotoneOn_Ico_of_contDiffOn_deriv_pos hv_cont hv_cd2 hdv_pos
        have hv_ge_a : ∀ r ∈ Set.Ico 0 R, a ≤ v r := fun r hr ↦ by
          rw [← hv0]; exact hv_mono ⟨le_rfl, hR⟩ hr hr.1
        set C : ℝ := 1 / ((-δ) * (R / 2))
        have hC_pos : 0 < C := div_pos zero_lt_one (mul_pos hneg_δ_pos hhalf_pos)
        have hdv_le_Cv : ∀ r ∈ Set.Ioo (R / 2) R, deriv v r ≤ C * v r := by
          intro r hr
          have hh_r : 0 < v r + δ * r * deriv v r :=
            hstar.1 r ⟨hhalf_pos.le.trans hr.1.le, hr.2⟩
          have hr_pos : 0 < r := lt_trans hhalf_pos hr.1
          have h1 : (-δ) * r * deriv v r ≤ v r := by
            dsimp only [δ] at hh_r ⊢; linarith
          have h2 : (-δ) * (R / 2) * deriv v r ≤ v r := by
            have hmul : (-δ) * (R / 2) * deriv v r ≤ (-δ) * r * deriv v r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr.1.le hneg_δ_pos.le) (hdv_pos r ⟨hr_pos, hr.2⟩).le
            linarith
          have h3 : deriv v r ≤ v r / ((-δ) * (R / 2)) :=
            (le_div_iff₀ (mul_pos hneg_δ_pos hhalf_pos)).mpr (by linarith)
          dsimp only [C]; rw [one_div_mul_eq_div]; exact h3
        have hv_diff_half : DifferentiableOn ℝ v (Set.Ioo (R / 2) R) := fun r hr ↦
          ((hv_cd2.contDiffAt (Ioo_mem_nhds (lt_trans hhalf_pos hr.1) hr.2)).differentiableAt
            (by norm_num)).differentiableWithinAt
        have hv_upper := gronwall_exp_le_of_deriv_le hhalf_pos.le hC_pos.le
          (hv_pos (R / 2) ⟨hhalf_pos.le, hhalf_lt⟩).le
          (hv_cont.mono (Set.Ico_subset_Ico_left hhalf_pos.le)) hv_diff_half hdv_le_Cv
        set M_v : ℝ := v (R / 2) * Real.exp (C * R)
        set M_p : ℝ := C * M_v
        have hflux_mono :
            MonotoneOn (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) (Set.Ico (R / 2) R) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ico (R / 2) R) ?_ ?_ ?_
          · intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hs.1, hs.2⟩
            have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)
            have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
              (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
            exact ((continuousAt_id.pow (n - k)).mul
              ((hdv_cd.continuousAt).pow k)).continuousWithinAt
          · rw [interior_Ico]
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
            have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)
            have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
              (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
            exact ((differentiableAt_pow (n - k)).mul
              ((hdv_cd.differentiableAt one_ne_zero).pow k)).differentiableWithinAt
          · rw [interior_Ico]
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
            have hode_s := hv_ode s hs_Ioo
            have hh_s : 0 < v s + δ * s * deriv v s := hstar.1 s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
            have h1 : hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
                deriv (fun t ↦ t ^ (n - k) * (deriv v t) ^ k) s =
                (-α) * (v s + δ * s * deriv v s) := by
              have hs1_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hs_Ioo.1.ne'
              dsimp only [δ]; field_simp [hα_neg.ne', hs1_ne] at hode_s ⊢; linarith
            have hpos_prod : 0 ≤ (-α) * (v s + δ * s * deriv v s) :=
              mul_nonneg (neg_nonneg.mpr hα_neg.le) hh_s.le
            have hpos_coeff : 0 < hessianRadialConst n k * (s ^ (n - 1))⁻¹ :=
              mul_pos hc_pos (inv_pos.mpr (pow_pos hs_Ioo.1 _))
            exact nonneg_of_mul_nonneg_right (by linarith) hpos_coeff
        obtain ⟨m_p, hm_p_pos, hm_p_le⟩ := deriv_abs_lower_bound_of_flux_ge_half hk hR
          (fun r hr ↦ by
            have h_ge := hflux_mono ⟨le_rfl, hhalf_lt⟩ hr hr.1
            have h_nonneg : 0 ≤ (R / 2) ^ (n - k) * (deriv v (R / 2)) ^ k :=
              mul_nonneg (pow_nonneg hhalf_pos.le _)
                (pow_nonneg (hdv_pos (R / 2) ⟨hhalf_pos, hhalf_lt⟩).le k)
            rw [abs_of_nonneg h_nonneg, abs_of_nonneg (h_nonneg.trans h_ge)]
            exact h_ge)
          (hdv_pos (R / 2) ⟨hhalf_pos, hhalf_lt⟩).ne'
        refine ⟨a, M_v, m_p, M_p, ha, hm_p_pos, fun r hr ↦ ?_⟩
        have hr_0R : r ∈ Set.Ico 0 R := ⟨hhalf_pos.le.trans hr.1, hr.2⟩
        have hr_Ioo : r ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hr.1, hr.2⟩
        have hvr_le : v r ≤ M_v := hv_upper r hr
        refine ⟨hv_ge_a r hr_0R, hvr_le, hm_p_le r hr, ?_⟩
        rw [abs_of_pos (hdv_pos r hr_Ioo)]
        rcases hr.1.eq_or_lt with rfl | hr_gt
        · have hh_half : 0 < v (R / 2) + δ * (R / 2) * deriv v (R / 2) :=
            hstar.1 (R / 2) ⟨hhalf_pos.le, hhalf_lt⟩
          have h1 : (-δ) * (R / 2) * deriv v (R / 2) ≤ v (R / 2) := by
            dsimp only [δ] at hh_half ⊢; linarith
          have h2 : deriv v (R / 2) ≤ C * v (R / 2) := by
            have h3 : deriv v (R / 2) ≤ v (R / 2) / ((-δ) * (R / 2)) :=
              (le_div_iff₀ (mul_pos hneg_δ_pos hhalf_pos)).mpr (by linarith)
            dsimp only [C]; rw [one_div_mul_eq_div]; exact h3
          exact h2.trans (mul_le_mul_of_nonneg_left hvr_le hC_pos.le)
        · exact (hdv_le_Cv r ⟨hr_gt, hr.2⟩).trans (mul_le_mul_of_nonneg_left hvr_le hC_pos.le)
      · -- Case $\alpha > 0$
        have hδ_pos : 0 < δ := div_pos hβ hα_pos
        have hdv_neg : ∀ r ∈ Set.Ioo 0 R, deriv v r < 0 := fun r hr ↦
          hstar.2.1 hα_pos r ⟨hr.1, hr.2⟩
        have hv_anti : AntitoneOn v (Set.Ico 0 R) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ico 0 R) hv_cont ?_ ?_
          · rw [interior_Ico]
            intro r hr
            exact ((hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt
              (by norm_num)).differentiableWithinAt
          · rw [interior_Ico]
            intro r hr
            exact (hdv_neg r hr).le
        have hv_le_a : ∀ r ∈ Set.Ico 0 R, v r ≤ a := fun r hr ↦ by
          rw [← hv0]; exact hv_anti ⟨le_rfl, hR⟩ hr hr.1
        let E : ℝ → ℝ := fun s ↦ s ^ 2 * v s ^ (2 * δ)
        have hE_mono : MonotoneOn E (Set.Ico (R / 2) R) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ico (R / 2) R) ?_ ?_ ?_
          · intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hs.1, hs.2⟩
            have hd_s := (energy_function_deriv_pos hk hkn ha hα hβ.ne' hcond' hv hs_Ioo).1
            exact hd_s.continuousAt.continuousWithinAt
          · rw [interior_Ico]
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
            exact (energy_function_deriv_pos hk hkn ha hα hβ.ne' hcond' hv
              hs_Ioo).1.differentiableAt.differentiableWithinAt
          · rw [interior_Ico]
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
            exact (energy_function_deriv_pos hk hkn ha hα hβ.ne' hcond' hv hs_Ioo).2.le
        have hE_half_pos : 0 < E (R / 2) :=
          mul_pos (sq_pos_of_pos hhalf_pos)
            (Real.rpow_pos_of_pos (hv_pos (R / 2) ⟨hhalf_pos.le, hhalf_lt⟩) _)
        set m_v : ℝ := (E (R / 2) / R ^ 2) ^ ((1 : ℝ) / (2 * δ))
        have hm_v_pos : 0 < m_v := Real.rpow_pos_of_pos (div_pos hE_half_pos (sq_pos_of_pos hR)) _
        have hv_ge_mv : ∀ r ∈ Set.Ico (R / 2) R, m_v ≤ v r := by
          intro r hr
          have hr_0R : r ∈ Set.Ico 0 R := ⟨hhalf_pos.le.trans hr.1, hr.2⟩
          have hEr_ge : E (R / 2) ≤ E r := hE_mono ⟨le_rfl, hhalf_lt⟩ hr hr.1
          have hEr_le : E r ≤ R ^ 2 * v r ^ (2 * δ) :=
            mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
              rw [abs_of_pos (lt_of_lt_of_le hhalf_pos hr.1), abs_of_pos hR]; exact hr.2.le))
              (Real.rpow_nonneg (hv_pos r hr_0R).le _)
          have hpow_ge : E (R / 2) / R ^ 2 ≤ v r ^ (2 * δ) :=
            (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
          have h1 := Real.rpow_le_rpow (div_nonneg hE_half_pos.le (sq_nonneg R)) hpow_ge
            (one_div_nonneg.mpr (mul_pos two_pos hδ_pos).le)
          rw [← Real.rpow_mul (hv_pos r hr_0R).le,
            mul_one_div_cancel (mul_pos two_pos hδ_pos).ne', Real.rpow_one] at h1
          exact h1
        set M_p : ℝ := a / (δ * (R / 2))
        have hdv_abs_le : ∀ r ∈ Set.Ico (R / 2) R, |deriv v r| ≤ M_p := by
          intro r hr
          have hr_ge_half : R / 2 ≤ r := hr.1
          have hr_0R : r ∈ Set.Ico 0 R := ⟨hhalf_pos.le.trans hr_ge_half, hr.2⟩
          have hr_Ioo : r ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hr_ge_half, hr.2⟩
          have hh_r : 0 < v r + δ * r * deriv v r := hstar.1 r hr_0R
          have hdv_r_neg : deriv v r < 0 := hdv_neg r hr_Ioo
          rw [abs_of_neg hdv_r_neg]
          have h1 : δ * r * (-deriv v r) ≤ v r := by
            dsimp only [δ] at hh_r ⊢; linarith
          have h2 : δ * (R / 2) * (-deriv v r) ≤ v r := by
            have hmul : δ * (R / 2) * (-deriv v r) ≤ δ * r * (-deriv v r) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr_ge_half hδ_pos.le) (neg_nonneg.mpr hdv_r_neg.le)
            linarith
          have h3 : -deriv v r ≤ v r / (δ * (R / 2)) :=
            (le_div_iff₀ (mul_pos hδ_pos hhalf_pos)).mpr (by linarith)
          exact h3.trans (div_le_div_of_nonneg_right (hv_le_a r hr_0R)
            (mul_pos hδ_pos hhalf_pos).le)
        have hflux_anti :
            AntitoneOn (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) (Set.Ico (R / 2) R) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ico (R / 2) R) ?_ ?_ ?_
          · intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hs.1, hs.2⟩
            have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)
            have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
              (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
            exact ((continuousAt_id.pow (n - k)).mul
              ((hdv_cd.continuousAt).pow k)).continuousWithinAt
          · rw [interior_Ico]
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
            have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)
            have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
              (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
            exact ((differentiableAt_pow (n - k)).mul
              ((hdv_cd.differentiableAt one_ne_zero).pow k)).differentiableWithinAt
          · rw [interior_Ico]
            intro s hs
            have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
            have hode_s := hv_ode s hs_Ioo
            have hh_s : 0 < v s + δ * s * deriv v s := hstar.1 s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
            have h1 : hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
                deriv (fun t ↦ t ^ (n - k) * (deriv v t) ^ k) s =
                -(α * (v s + δ * s * deriv v s)) := by
              have hs1_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hs_Ioo.1.ne'
              dsimp only [δ]; field_simp [hα_pos.ne', hs1_ne] at hode_s ⊢; linarith
            have hpos_prod : 0 ≤ α * (v s + δ * s * deriv v s) :=
              mul_nonneg hα_pos.le hh_s.le
            have hpos_coeff : 0 < hessianRadialConst n k * (s ^ (n - 1))⁻¹ :=
              mul_pos hc_pos (inv_pos.mpr (pow_pos hs_Ioo.1 _))
            exact nonpos_of_mul_nonpos_right (by linarith) hpos_coeff
        obtain ⟨m_p, hm_p_pos, hm_p_le⟩ := deriv_abs_lower_bound_of_flux_ge_half hk hR
          (fun r hr ↦ by
            have h_le := hflux_anti ⟨le_rfl, hhalf_lt⟩ hr hr.1
            have h_neg : (R / 2) ^ (n - k) * (deriv v (R / 2)) ^ k < 0 :=
              mul_neg_of_pos_of_neg (pow_pos hhalf_pos _)
                (hk.pow_neg_iff.mpr (hdv_neg (R / 2) ⟨hhalf_pos, hhalf_lt⟩))
            rw [abs_of_neg h_neg, abs_of_neg (lt_of_le_of_lt h_le h_neg)]
            linarith)
          (hdv_neg (R / 2) ⟨hhalf_pos, hhalf_lt⟩).ne
        refine ⟨m_v, a, m_p, M_p, hm_v_pos, hm_p_pos, fun r hr ↦ ?_⟩
        have hr_0R : r ∈ Set.Ico 0 R := ⟨hhalf_pos.le.trans hr.1, hr.2⟩
        exact ⟨hv_ge_mv r hr, hv_le_a r hr_0R, hm_p_le r hr, hdv_abs_le r hr⟩
    obtain ⟨v, hv_glob⟩ := exists_global_radialProfile_of_apriori_bounds hk1 hkn
      ⟨r_init, hr_init, v_init, hv_init⟩ hunique_loc hapriori
    have huniq_glob :
        ∀ w : ℝ → ℝ, IsGlobalRadialProfileSolution n k α β a w → ∀ r ≥ 0, w r = v r := by
      intro w hw r hr
      exact hunique_loc (by linarith : 0 < r + 1)
        (hw.restrict (by linarith : 0 < r + 1))
        (hv_glob.restrict (by linarith : 0 < r + 1)) r ⟨hr, by linarith⟩
    refine ⟨⟨v, hv_glob, huniq_glob⟩, fun _ w hw r hr ↦ ?_⟩
    have h_eq : ∀ s ∈ Set.Ioo 0 (r + 1),
        s ^ 2 * w s ^ (2 * (β / α)) = s ^ 2 * v s ^ (2 * (β / α)) := fun s hs ↦ by
      rw [huniq_glob w hw s hs.1.le]
    have hd_eq : deriv (fun s ↦ s ^ 2 * w s ^ (2 * (β / α))) r =
        deriv (fun s ↦ s ^ 2 * v s ^ (2 * (β / α))) r :=
      Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (Ioo_mem_nhds hr (by linarith : r < r + 1))
          fun s hs ↦ h_eq s hs)
    rw [hd_eq]
    exact (energy_function_deriv_pos hk hkn ha hα hβ.ne' hcond'
      (hv_glob.restrict (by linarith : 0 < r + 1)) ⟨hr, by linarith⟩).2

/-- Euclidean PDE formulation of **Theorem 1.1**: under the hypotheses of
`exists_unique_radialProfile_mainth`, there exists a radial global classical solution
$V(x) = v(\|x\|)$ of $S_k(D^2 V) + \alpha V + \beta \langle x, \nabla V \rangle = 0$ on
$\mathbb{R}^n$ with $V(0) = a$ and $V(x) > 0$ for all $x \in \mathbb{R}^n$. -/
theorem exists_profilePDESolution_mainth {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hcond : α ≤ β * ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ)) :
    ∃ v : ℝ → ℝ,
      IsGlobalRadialProfileSolution n k α β a v ∧
      IsProfilePDESolution n k α β a (fun x ↦ v ‖x‖) := by
  have hk1 : 1 ≤ k := hk.pos
  obtain ⟨⟨v, hv, _⟩, _⟩ := exists_unique_radialProfile_mainth hk hkn ha hβ hcond
  by_cases hα : α = 0
  · subst hα
    have hconst := constant_radial_profile_iff_of_alpha_zero_beta_pos hk hkn hβ ha
    have hv_a : ∀ r ≥ 0, v r = a := hconst.2 v hv
    have hv_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) = fun _ ↦ a := by
      funext x; exact hv_a ‖x‖ (norm_nonneg x)
    refine ⟨v, hv, ?_⟩
    rw [hv_eq]
    have h0_const : IsGlobalRadialProfileSolution n k 0 β a (fun _ ↦ a) := hconst.1
    have hlim1 : Tendsto (fun r : ℝ ↦ deriv (fun _ : ℝ ↦ a) r / r) (𝓝[>] 0) (𝓝 0) := by
      simp
    have hlim2 : Tendsto (deriv (deriv (fun _ : ℝ ↦ a))) (𝓝[>] 0) (𝓝 0) := by
      simp
    exact h0_const.toIsProfilePDESolution hk1 hkn hlim1 hlim2
  · obtain ⟨_, _, hlim1, hlim2⟩ :=
      (hv.restrict zero_lt_one).eq_volterraOp_and_origin_limits hk hkn ha.ne' hα
    exact ⟨v, hv, hv.toIsProfilePDESolution hk1 hkn hlim1 hlim2⟩

/-! ### 4. Global Existence for $\beta = 0, \alpha < 0$ (Lemma 2.2, ) -/

/-- **Lemma 2.2**: let $k$ be odd with $1 \le k \le n$, $a > 0$,
$\alpha < 0$, and $\beta = 0$. Then there exists a unique global radial profile solution $v$ on
$[0, \infty)$, and $V(x) = v(\|x\|)$ solves $S_k(D^2 V) + \alpha V = 0$ on $\mathbb{R}^n$. -/
theorem exists_unique_radialProfile_of_beta_zero {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α a : ℝ} (hα : α < 0) (ha : 0 < a) :
    ∃ v : ℝ → ℝ,
      IsGlobalRadialProfileSolution n k α 0 a v ∧
      IsProfilePDESolution n k α 0 a (fun x ↦ v ‖x‖) ∧
      ∀ w : ℝ → ℝ, IsGlobalRadialProfileSolution n k α 0 a w → ∀ r ≥ 0, w r = v r := by
  have hk1 : 1 ≤ k := hk.pos
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  obtain ⟨r_init, v_init, hr_init, hv_init, _, _⟩ :=
    exists_local_radialProfileODESolution hk hkn ha hα.ne
  have hderiv_pos_loc : ∀ {R : ℝ}, 0 < R → ∀ {v : ℝ → ℝ},
      IsRadialProfileODESolution n k α 0 a R v →
      ∀ r ∈ Set.Ioo 0 R, 0 < deriv v r := by
    intro R hR v hv r hr
    obtain ⟨_, hv_cont, _, _, _, hv_pos, _⟩ :=
      (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
    have hflux := radial_flux_eq_integral hk hkn ha.ne' hα.ne hv hr
    simp only [neg_zero, zero_mul, zero_add] at hflux
    have hint_pos : 0 < ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ := by
      refine intervalIntegral.integral_pos hr.1
        ((continuous_pow (n - 1)).continuousOn.mul
          (hv_cont.mono (Set.Icc_subset_Ico_right hr.2)))
        (fun τ hτ ↦ mul_nonneg (pow_nonneg (show 0 < τ from hτ.1).le _)
          (hv_pos τ ⟨(show 0 < τ from hτ.1).le,
            lt_of_le_of_lt (show τ ≤ r from hτ.2) hr.2⟩).le)
        ⟨r / 2, ⟨(half_pos hr.1).le, (half_lt_self hr.1).le⟩,
          mul_pos (pow_pos (half_pos hr.1) _)
            (hv_pos (r / 2) ⟨(half_pos hr.1).le, (half_lt_self hr.1).trans hr.2⟩)⟩
    have hprod_pos : 0 < hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) := by
      have hneg_α : 0 < -α := neg_pos.mpr hα
      have : 0 < -α * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ := mul_pos hneg_α hint_pos
      linarith
    have hpow_pos : 0 < (deriv v r) ^ k :=
      pos_of_mul_pos_right (pos_of_mul_pos_right hprod_pos hc_pos.le) (pow_pos hr.1 _).le
    by_contra hle; push Not at hle
    exact not_lt.mpr (hk.pow_nonpos hle) hpow_pos
  have hunique_loc : ∀ {R : ℝ}, 0 < R → ∀ {v₁ v₂ : ℝ → ℝ},
      IsRadialProfileODESolution n k α 0 a R v₁ →
      IsRadialProfileODESolution n k α 0 a R v₂ →
      ∀ r ∈ Set.Ico 0 R, v₁ r = v₂ r := by
    intro R hR v₁ v₂ hv₁_sol hv₂_sol
    exact hv₁_sol.eq_of_deriv_ne_zero hk hkn ha hα.ne hv₂_sol fun r hr ↦
      (hderiv_pos_loc hR hv₁_sol r hr).ne'
  have hapriori : ∀ {R : ℝ}, 0 < R → ∀ {v : ℝ → ℝ},
      IsRadialProfileODESolution n k α 0 a R v →
      ∃ m_v M_v m_p M_p : ℝ, 0 < m_v ∧ 0 < m_p ∧
        ∀ r ∈ Set.Ico (R / 2) R,
          m_v ≤ v r ∧ v r ≤ M_v ∧ m_p ≤ |deriv v r| ∧ |deriv v r| ≤ M_p := by
    intro R hR v hv
    obtain ⟨_, hv_cont, hv_cd2, hv0, _, _, hv_ode⟩ :=
      (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
    have hdv_pos := hderiv_pos_loc hR hv
    have hv_mono : MonotoneOn v (Set.Ico 0 R) :=
      monotoneOn_Ico_of_contDiffOn_deriv_pos hv_cont hv_cd2 hdv_pos
    have hv_ge_a : ∀ r ∈ Set.Ico 0 R, a ≤ v r := fun r hr ↦ by
      rw [← hv0]; exact hv_mono ⟨le_rfl, hR⟩ hr hr.1
    set K₀ : ℝ := ((-α) / ((n : ℝ) * hessianRadialConst n k)) ^ ((1 : ℝ) / (k : ℝ))
    have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos
      (div_pos (neg_pos.mpr hα) (mul_pos hn_pos hc_pos)) _
    have hdv_le_pow : ∀ r ∈ Set.Ioo 0 R, deriv v r ≤ K₀ * r * v r ^ ((1 : ℝ) / (k : ℝ)) := by
      intro r hr
      have hflux := radial_flux_eq_integral hk hkn ha.ne' hα.ne hv hr
      simp only [neg_zero, zero_mul, mul_zero, zero_add, zero_sub] at hflux
      have hint_le : ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ ≤ (r ^ n / (n : ℝ)) * v r := by
        have hint1 : ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ ≤
            ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v r := by
          refine intervalIntegral.integral_mono_on hr.1.le
            (((continuous_pow (n - 1)).continuousOn.mul
              (hv_cont.mono (Set.Icc_subset_Ico_right hr.2))).intervalIntegrable_of_Icc hr.1.le)
            (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 r)
            fun τ hτ ↦ mul_le_mul_of_nonneg_left
              (hv_mono ⟨hτ.1, hτ.2.trans_lt hr.2⟩ ⟨hr.1.le, hr.2⟩ hτ.2) (pow_nonneg hτ.1 _)
        rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hn1,
          zero_pow (by omega : n ≠ 0), sub_zero, Nat.cast_sub hn1, Nat.cast_one,
          sub_add_cancel] at hint1
        exact hint1
      have hflux_le : hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) ≤
          (-α) * ((r ^ n / (n : ℝ)) * v r) := by
        rw [hflux]
        exact mul_le_mul_of_nonneg_left hint_le (neg_nonneg.mpr hα.le)
      have h_rn : r ^ n = r ^ (n - k) * r ^ k := by rw [← pow_add]; congr 1; omega
      have hpow_le : (deriv v r) ^ k ≤
          ((-α) / ((n : ℝ) * hessianRadialConst n k)) * r ^ k * v r := by
        have hr_nk_pos : 0 < r ^ (n - k) := pow_pos hr.1 _
        have h1 : (hessianRadialConst n k * r ^ (n - k)) * (deriv v r) ^ k ≤
            (hessianRadialConst n k * r ^ (n - k)) *
              (((-α) / ((n : ℝ) * hessianRadialConst n k)) * r ^ k * v r) := by
          calc (hessianRadialConst n k * r ^ (n - k)) * (deriv v r) ^ k
              = hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) := by ring
            _ ≤ (-α) * ((r ^ n / (n : ℝ)) * v r) := hflux_le
            _ = (hessianRadialConst n k * r ^ (n - k)) *
                  (((-α) / ((n : ℝ) * hessianRadialConst n k)) * r ^ k * v r) := by
                rw [h_rn]; field_simp [hc_pos.ne', hn_pos.ne']
        exact le_of_mul_le_mul_left h1 (mul_pos hc_pos hr_nk_pos)
      have hrpow := Real.rpow_le_rpow (pow_nonneg (hdv_pos r hr).le k) hpow_le
        (one_div_nonneg.mpr hk_pos.le)
      have hvr_pos : 0 < v r := lt_of_lt_of_le ha (hv_ge_a r ⟨hr.1.le, hr.2⟩)
      rw [← Real.rpow_natCast (deriv v r) k, ← Real.rpow_mul (hdv_pos r hr).le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one,
        Real.mul_rpow (mul_nonneg (div_nonneg (neg_nonneg.mpr hα.le)
          (mul_nonneg hn_pos.le hc_pos.le)) (pow_nonneg hr.1.le k)) hvr_pos.le,
        Real.mul_rpow (div_nonneg (neg_nonneg.mpr hα.le) (mul_nonneg hn_pos.le hc_pos.le))
          (pow_nonneg hr.1.le k),
        ← Real.rpow_natCast r k, ← Real.rpow_mul hr.1.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrpow
      exact hrpow
    have hv_diff_0R : DifferentiableOn ℝ v (Set.Ioo 0 R) := fun r hr ↦
      ((hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt
        (by norm_num)).differentiableWithinAt
    obtain ⟨M_v, M_p, hupper⟩ := sublinear_power_apriori_upper hk1 ha hR hK₀_pos hv0
      hv_cont hv_diff_0R hv_ge_a hdv_pos hdv_le_pow
    have hhalf_pos : 0 < R / 2 := half_pos hR
    have hhalf_lt : R / 2 < R := half_lt_self hR
    have hflux_mono : MonotoneOn (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) (Set.Ico (R / 2) R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico (R / 2) R) ?_ ?_ ?_
      · intro s hs
        have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hs.1, hs.2⟩
        have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)
        have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
          (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        exact ((continuousAt_id.pow (n - k)).mul
          ((hdv_cd.continuousAt).pow k)).continuousWithinAt
      · rw [interior_Ico]
        intro s hs
        have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
        have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2)
        have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
          (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        exact ((differentiableAt_pow (n - k)).mul
          ((hdv_cd.differentiableAt one_ne_zero).pow k)).differentiableWithinAt
      · rw [interior_Ico]
        intro s hs
        have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨lt_trans hhalf_pos hs.1, hs.2⟩
        have hode_s := hv_ode s hs_Ioo
        simp only [zero_mul, add_zero] at hode_s
        have h1 : hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
            deriv (fun t ↦ t ^ (n - k) * (deriv v t) ^ k) s = (-α) * v s := by linarith
        have hpos_prod : 0 ≤ (-α) * v s :=
          mul_nonneg (neg_nonneg.mpr hα.le) (ha.trans_le (hv_ge_a s ⟨hs_Ioo.1.le, hs_Ioo.2⟩)).le
        have hpos_coeff : 0 < hessianRadialConst n k * (s ^ (n - 1))⁻¹ :=
          mul_pos hc_pos (inv_pos.mpr (pow_pos hs_Ioo.1 _))
        exact nonneg_of_mul_nonneg_right (by linarith) hpos_coeff
    obtain ⟨m_p, hm_p_pos, hm_p_le⟩ := deriv_abs_lower_bound_of_flux_ge_half hk hR
      (fun r hr ↦ by
        have h_ge := hflux_mono ⟨le_rfl, hhalf_lt⟩ hr hr.1
        have h_nonneg : 0 ≤ (R / 2) ^ (n - k) * (deriv v (R / 2)) ^ k :=
          mul_nonneg (pow_nonneg hhalf_pos.le _)
            (pow_nonneg (hdv_pos (R / 2) ⟨hhalf_pos, hhalf_lt⟩).le k)
        rw [abs_of_nonneg h_nonneg, abs_of_nonneg (h_nonneg.trans h_ge)]
        exact h_ge)
      (hdv_pos (R / 2) ⟨hhalf_pos, hhalf_lt⟩).ne'
    refine ⟨a, M_v, m_p, M_p, ha, hm_p_pos, fun r hr ↦ ?_⟩
    exact ⟨hv_ge_a r ⟨hhalf_pos.le.trans hr.1, hr.2⟩, (hupper r hr).1, hm_p_le r hr,
      (hupper r hr).2⟩
  obtain ⟨v, hv_glob⟩ := exists_global_radialProfile_of_apriori_bounds hk1 hkn
    ⟨r_init, hr_init, v_init, hv_init⟩ hunique_loc hapriori
  obtain ⟨_, _, hlim1, hlim2⟩ :=
    (hv_glob.restrict zero_lt_one).eq_volterraOp_and_origin_limits hk hkn ha.ne' hα.ne
  refine ⟨v, hv_glob, hv_glob.toIsProfilePDESolution hk1 hkn hlim1 hlim2, fun w hw r hr ↦ ?_⟩
  exact hunique_loc (by linarith : 0 < r + 1)
    (hw.restrict (by linarith : 0 < r + 1))
    (hv_glob.restrict (by linarith : 0 < r + 1)) r ⟨hr, by linarith⟩

/-- **Separable Type II finite-time blow-up (Section 2, lines 374–378)**: when $k > 1$ is an odd
integer ($k \le n$), $a > 0$, and $T \in \mathbb{R}$, taking $\alpha = -\frac{1}{k - 1}$ and
$\beta = 0$ in Lemma 2.2 yields a unique positive radial solution $V(x) = v(\|x\|)$ of
$S_k(D^2 V) = \frac{1}{k - 1} V$ in $\mathbb{R}^n$ with $V(0) = a$, and the separated-variables
function $u(t, x) = (T - t)^{-\frac{1}{k - 1}} V(x)$ is a classical Type II self-similar solution
of $u_t = S_k(D^2 u)$ on $(-\infty, T) \times \mathbb{R}^n$ that blows up as $t \uparrow T$. -/
theorem separable_typeII_blowup_of_odd_gt_one {n k : ℕ} (hk : Odd k) (hk1 : 1 < k) (hkn : k ≤ n)
    {a : ℝ} (ha : 0 < a) (T : ℝ) :
    ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
      V 0 = a ∧
      (∀ x, 0 < V x) ∧
      (∀ x, TauCeti.PDE.kHessianOp k V x = (1 / ((k : ℝ) - 1)) * V x) ∧
      IsKHessianEvolutionSolution n k (Set.Iio T)
        (fun t x ↦ (T - t) ^ (-(1 / ((k : ℝ) - 1))) * V x) ∧
      BlowsUpAtTime T (fun t x ↦ (T - t) ^ (-(1 / ((k : ℝ) - 1))) * V x) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by linarith
  set α : ℝ := -(1 / ((k : ℝ) - 1))
  have hα_neg : α < 0 := neg_lt_zero.mpr (div_pos zero_lt_one hk_sub_pos)
  obtain ⟨v, _, hV_pde, _⟩ := exists_unique_radialProfile_of_beta_zero hk hkn hα_neg ha
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v ‖x‖
  obtain ⟨hV_cd, hV0, hV_pos, hV_eq⟩ := (isProfilePDESolution_iff _ _ _ _ _ _).mp hV_pde
  have hsse : IsSelfSimilarExponent k α 0 (-1) := by
    rw [isSelfSimilarExponent_iff]
    dsimp only [α]
    field_simp [hk_sub_pos.ne']
    ring
  have hV_hess : ∀ x, TauCeti.PDE.kHessianOp k V x = (1 / ((k : ℝ) - 1)) * V x := by
    intro x
    have h1 := hV_eq x
    simp only [zero_mul, add_zero] at h1
    dsimp only [V, α] at h1 ⊢
    linarith
  have hevol : IsKHessianEvolutionSolution n k (Set.Iio T)
      (fun t x ↦ (T - t) ^ (-(1 / ((k : ℝ) - 1))) * V x) := by
    have hfun : typeIISolution T α 0 V = fun t x ↦ (T - t) ^ (-(1 / ((k : ℝ) - 1))) * V x := by
      funext t x
      simp [typeIISolution_apply, α, Real.rpow_zero]
    rw [← hfun, isKHessianEvolutionSolution_iff]
    refine ⟨fun t _ ↦ ?_, fun t ht x ↦
      (typeIISolution_pointwise_reduction hsse ht hV_cd.contDiffAt (hV_eq _)).2⟩
    have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ((T - t) ^ (0 : ℝ)) • y) :=
      (((T - t) ^ (0 : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
    have hfun_t : typeIISolution T α 0 V t =
        fun x ↦ (T - t) ^ α * V (((T - t) ^ (0 : ℝ)) • x) := by
      funext x; rw [typeIISolution_apply]
    rw [hfun_t]
    exact contDiff_const.mul (hV_cd.comp hlin)
  have hblowup : BlowsUpAtTime T (fun t x ↦ (T - t) ^ (-(1 / ((k : ℝ) - 1))) * V x) := by
    refine blowsUpAtTime_of_tendsto_atTop 0 ?_
    have h_sub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : t < T) ↦ sub_pos.mpr ht)
      have h1 : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 (T - T)) :=
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
      rwa [sub_self] at h1
    have h_inv : Tendsto (fun t : ℝ ↦ (T - t)⁻¹) (𝓝[<] T) atTop :=
      tendsto_inv_nhdsGT_zero.comp h_sub
    have h_rpow : Tendsto (fun t : ℝ ↦ ((T - t)⁻¹) ^ (1 / ((k : ℝ) - 1))) (𝓝[<] T) atTop :=
      (tendsto_rpow_atTop (div_pos zero_lt_one hk_sub_pos)).comp h_inv
    have h_mul := h_rpow.const_mul_atTop ha
    refine h_mul.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : t < T) ↦ ?_)
    have hTt_pos : 0 < T - t := sub_pos.mpr ht
    dsimp only [V]
    rw [Set.mem_ofPred_eq, hV0, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hTt_pos _),
      abs_of_pos ha, Real.rpow_neg hTt_pos.le, Real.inv_rpow hTt_pos.le, mul_comm]
  exact ⟨V, hV0, hV_pos, hV_hess, hevol, hblowup⟩

/-! ### 5. Global Existence for $0 > n\beta \ge \alpha$ (Lemma 2.3, ) -/

/-- **Lemma 2.3**: let $k$ be odd with $1 \le k \le n$, $a > 0$,
and $0 > n\beta \ge \alpha$. Then there exists a unique global radial profile solution $v$ on
$[0, \infty)$, and $V(x) = v(\|x\|)$ solves
$S_k(D^2 V) + \alpha V + \beta \langle x, \nabla V \rangle = 0$ on $\mathbb{R}^n$. -/
theorem exists_unique_radialProfile_of_negative_exponents {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hβ_neg : (n : ℝ) * β < 0) (hα_le : α ≤ (n : ℝ) * β) :
    ∃ v : ℝ → ℝ,
      IsGlobalRadialProfileSolution n k α β a v ∧
      IsProfilePDESolution n k α β a (fun x ↦ v ‖x‖) ∧
      ∀ w : ℝ → ℝ, IsGlobalRadialProfileSolution n k α β a w → ∀ r ≥ 0, w r = v r := by
  have hk1 : 1 ≤ k := hk.pos
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hβ : β < 0 := neg_of_mul_neg_right hβ_neg hn_pos.le
  have hα : α < 0 := lt_of_le_of_lt hα_le hβ_neg
  have h_nb_sub_α : 0 ≤ (n : ℝ) * β - α := sub_nonneg.mpr hα_le
  obtain ⟨r_init, v_init, hr_init, hv_init, _, _⟩ :=
    exists_local_radialProfileODESolution hk hkn ha hα.ne
  have hderiv_pos_loc : ∀ {R : ℝ}, 0 < R → ∀ {v : ℝ → ℝ},
      IsRadialProfileODESolution n k α β a R v →
      ∀ r ∈ Set.Ioo 0 R, 0 < deriv v r := by
    intro R hR v hv r hr
    obtain ⟨_, hv_cont, _, _, _, hv_pos, _⟩ :=
      (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
    have hflux := radial_flux_eq_integral hk hkn ha.ne' hα.ne hv hr
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ :=
      intervalIntegral.integral_nonneg hr.1.le fun τ hτ ↦
        mul_nonneg (pow_nonneg hτ.1 _) (hv_pos τ ⟨hτ.1, hτ.2.trans_lt hr.2⟩).le
    have hterm1_pos : 0 < (-β) * r ^ n * v r :=
      mul_pos (mul_pos (neg_pos.mpr hβ) (pow_pos hr.1 n))
        (hv_pos r ⟨hr.1.le, hr.2⟩)
    have hterm2_nn : 0 ≤ ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ :=
      mul_nonneg h_nb_sub_α hint_nn
    have hprod_pos : 0 < hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) := by
      linarith
    have hpow_pos : 0 < (deriv v r) ^ k :=
      pos_of_mul_pos_right (pos_of_mul_pos_right hprod_pos hc_pos.le) (pow_pos hr.1 _).le
    by_contra hle; push Not at hle
    exact not_lt.mpr (hk.pow_nonpos hle) hpow_pos
  have hunique_loc : ∀ {R : ℝ}, 0 < R → ∀ {v₁ v₂ : ℝ → ℝ},
      IsRadialProfileODESolution n k α β a R v₁ →
      IsRadialProfileODESolution n k α β a R v₂ →
      ∀ r ∈ Set.Ico 0 R, v₁ r = v₂ r := by
    intro R hR v₁ v₂ hv₁_sol hv₂_sol
    exact hv₁_sol.eq_of_deriv_ne_zero hk hkn ha hα.ne hv₂_sol fun r hr ↦
      (hderiv_pos_loc hR hv₁_sol r hr).ne'
  have hapriori : ∀ {R : ℝ}, 0 < R → ∀ {v : ℝ → ℝ},
      IsRadialProfileODESolution n k α β a R v →
      ∃ m_v M_v m_p M_p : ℝ, 0 < m_v ∧ 0 < m_p ∧
        ∀ r ∈ Set.Ico (R / 2) R,
          m_v ≤ v r ∧ v r ≤ M_v ∧ m_p ≤ |deriv v r| ∧ |deriv v r| ≤ M_p := by
    intro R hR v hv
    obtain ⟨_, hv_cont, hv_cd2, hv0, _, _, _⟩ :=
      (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
    have hdv_pos := hderiv_pos_loc hR hv
    have hv_mono : MonotoneOn v (Set.Ico 0 R) :=
      monotoneOn_Ico_of_contDiffOn_deriv_pos hv_cont hv_cd2 hdv_pos
    have hv_ge_a : ∀ r ∈ Set.Ico 0 R, a ≤ v r := fun r hr ↦ by
      rw [← hv0]; exact hv_mono ⟨le_rfl, hR⟩ hr hr.1
    set K₀ : ℝ := ((-α) / ((n : ℝ) * hessianRadialConst n k)) ^ ((1 : ℝ) / (k : ℝ))
    have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos
      (div_pos (neg_pos.mpr hα) (mul_pos hn_pos hc_pos)) _
    have hdv_le_pow : ∀ r ∈ Set.Ioo 0 R, deriv v r ≤ K₀ * r * v r ^ ((1 : ℝ) / (k : ℝ)) := by
      intro r hr
      have hflux := radial_flux_eq_integral hk hkn ha.ne' hα.ne hv hr
      have hint_le : ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ ≤ (r ^ n / (n : ℝ)) * v r := by
        have hint1 : ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ ≤
            ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v r := by
          refine intervalIntegral.integral_mono_on hr.1.le
            (((continuous_pow (n - 1)).continuousOn.mul
              (hv_cont.mono (Set.Icc_subset_Ico_right hr.2))).intervalIntegrable_of_Icc hr.1.le)
            (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 r)
            fun τ hτ ↦ mul_le_mul_of_nonneg_left
              (hv_mono ⟨hτ.1, hτ.2.trans_lt hr.2⟩ ⟨hr.1.le, hr.2⟩ hτ.2) (pow_nonneg hτ.1 _)
        rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hn1,
          zero_pow (by omega : n ≠ 0), sub_zero, Nat.cast_sub hn1, Nat.cast_one,
          sub_add_cancel] at hint1
        exact hint1
      have hflux_le : hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) ≤
          ((-α) / (n : ℝ)) * r ^ n * v r := by
        have h1 : hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) ≤
            -β * r ^ n * v r + ((n : ℝ) * β - α) * ((r ^ n / (n : ℝ)) * v r) := by
          rw [hflux]
          linarith [mul_le_mul_of_nonneg_left hint_le h_nb_sub_α]
        have h_alg : -β * r ^ n * v r + ((n : ℝ) * β - α) * ((r ^ n / (n : ℝ)) * v r) =
            ((-α) / (n : ℝ)) * r ^ n * v r := by
          field_simp [hn_pos.ne']
          ring
        linarith
      have h_rn : r ^ n = r ^ (n - k) * r ^ k := by rw [← pow_add]; congr 1; omega
      have hpow_le : (deriv v r) ^ k ≤
          ((-α) / ((n : ℝ) * hessianRadialConst n k)) * r ^ k * v r := by
        have hr_nk_pos : 0 < r ^ (n - k) := pow_pos hr.1 _
        have h1 : (hessianRadialConst n k * r ^ (n - k)) * (deriv v r) ^ k ≤
            (hessianRadialConst n k * r ^ (n - k)) *
              (((-α) / ((n : ℝ) * hessianRadialConst n k)) * r ^ k * v r) := by
          calc (hessianRadialConst n k * r ^ (n - k)) * (deriv v r) ^ k
              = hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) := by ring
            _ ≤ ((-α) / (n : ℝ)) * r ^ n * v r := hflux_le
            _ = (hessianRadialConst n k * r ^ (n - k)) *
                  (((-α) / ((n : ℝ) * hessianRadialConst n k)) * r ^ k * v r) := by
                rw [h_rn]; field_simp [hc_pos.ne', hn_pos.ne']
        exact le_of_mul_le_mul_left h1 (mul_pos hc_pos hr_nk_pos)
      have hrpow := Real.rpow_le_rpow (pow_nonneg (hdv_pos r hr).le k) hpow_le
        (one_div_nonneg.mpr hk_pos.le)
      have hvr_pos : 0 < v r := lt_of_lt_of_le ha (hv_ge_a r ⟨hr.1.le, hr.2⟩)
      rw [← Real.rpow_natCast (deriv v r) k, ← Real.rpow_mul (hdv_pos r hr).le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one,
        Real.mul_rpow (mul_nonneg (div_nonneg (neg_nonneg.mpr hα.le)
          (mul_nonneg hn_pos.le hc_pos.le)) (pow_nonneg hr.1.le k)) hvr_pos.le,
        Real.mul_rpow (div_nonneg (neg_nonneg.mpr hα.le) (mul_nonneg hn_pos.le hc_pos.le))
          (pow_nonneg hr.1.le k),
        ← Real.rpow_natCast r k, ← Real.rpow_mul hr.1.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrpow
      exact hrpow
    have hv_diff_0R : DifferentiableOn ℝ v (Set.Ioo 0 R) := fun r hr ↦
      ((hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt
        (by norm_num)).differentiableWithinAt
    obtain ⟨M_v, M_p, hupper⟩ := sublinear_power_apriori_upper hk1 ha hR hK₀_pos hv0
      hv_cont hv_diff_0R hv_ge_a hdv_pos hdv_le_pow
    have hhalf_pos : 0 < R / 2 := half_pos hR
    set F_lo : ℝ := ((-β) * (R / 2) ^ n * a) / (hessianRadialConst n k * R ^ (n - k))
    have hF_lo_pos : 0 < F_lo :=
      div_pos (mul_pos (mul_pos (neg_pos.mpr hβ) (pow_pos hhalf_pos n)) ha)
        (mul_pos hc_pos (pow_pos hR _))
    set m_p : ℝ := F_lo ^ ((1 : ℝ) / (k : ℝ))
    have hm_p_pos : 0 < m_p := Real.rpow_pos_of_pos hF_lo_pos _
    refine ⟨a, M_v, m_p, M_p, ha, hm_p_pos, fun r hr ↦ ?_⟩
    have hr_0R : r ∈ Set.Ico 0 R := ⟨hhalf_pos.le.trans hr.1, hr.2⟩
    have hr_Ioo : r ∈ Set.Ioo 0 R := ⟨lt_of_lt_of_le hhalf_pos hr.1, hr.2⟩
    refine ⟨hv_ge_a r hr_0R, (hupper r hr).1, ?_, (hupper r hr).2⟩
    have hflux := radial_flux_eq_integral hk hkn ha.ne' hα.ne hv hr_Ioo
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ :=
      intervalIntegral.integral_nonneg hr_Ioo.1.le fun τ hτ ↦
        mul_nonneg (pow_nonneg hτ.1 _) (ha.trans_le (hv_ge_a τ ⟨hτ.1, hτ.2.trans_lt hr.2⟩)).le
    have hflux_ge : (-β) * (R / 2) ^ n * a ≤
        hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) := by
      have h1 : (-β) * (R / 2) ^ n * a ≤ (-β) * r ^ n * v r :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhalf_pos.le hr.1 n)
          (neg_nonneg.mpr hβ.le)) (hv_ge_a r hr_0R) ha.le
          (mul_nonneg (neg_nonneg.mpr hβ.le) (pow_nonneg hr_Ioo.1.le n))
      linarith [mul_nonneg h_nb_sub_α hint_nn]
    have hflux_le_R : hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) ≤
        (hessianRadialConst n k * R ^ (n - k)) * (deriv v r) ^ k := by
      have hpow_le : r ^ (n - k) ≤ R ^ (n - k) := pow_le_pow_left₀ hr_Ioo.1.le hr.2.le _
      have hdv_pow_nn : 0 ≤ (deriv v r) ^ k := pow_nonneg (hdv_pos r hr_Ioo).le k
      calc hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k)
          = (hessianRadialConst n k * r ^ (n - k)) * (deriv v r) ^ k := by ring
        _ ≤ (hessianRadialConst n k * R ^ (n - k)) * (deriv v r) ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc_pos.le) hdv_pow_nn
    have hpow_ge : F_lo ≤ (deriv v r) ^ k :=
      (div_le_iff₀ (mul_pos hc_pos (pow_pos hR _))).mpr (by linarith)
    have hrpow := Real.rpow_le_rpow hF_lo_pos.le hpow_ge (one_div_nonneg.mpr hk_pos.le)
    rw [← Real.rpow_natCast (deriv v r) k, ← Real.rpow_mul (hdv_pos r hr_Ioo).le,
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrpow
    rw [abs_of_pos (hdv_pos r hr_Ioo)]
    exact hrpow
  obtain ⟨v, hv_glob⟩ := exists_global_radialProfile_of_apriori_bounds hk1 hkn
    ⟨r_init, hr_init, v_init, hv_init⟩ hunique_loc hapriori
  obtain ⟨_, _, hlim1, hlim2⟩ :=
    (hv_glob.restrict zero_lt_one).eq_volterraOp_and_origin_limits hk hkn ha.ne' hα.ne
  refine ⟨v, hv_glob, hv_glob.toIsProfilePDESolution hk1 hkn hlim1 hlim2, fun w hw r hr ↦ ?_⟩
  exact hunique_loc (by linarith : 0 < r + 1)
    (hw.restrict (by linarith : 0 < r + 1))
    (hv_glob.restrict (by linarith : 0 < r + 1)) r ⟨hr, by linarith⟩

end Papers.arxiv_2305_19364
end
