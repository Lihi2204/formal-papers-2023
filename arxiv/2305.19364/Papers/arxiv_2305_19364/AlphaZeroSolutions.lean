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

public import Papers.arxiv_2305_19364.RadialProfileODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit $\alpha = 0$ Radial Profiles and Self-Similar Evolution Solutions

Exact solutions from the opening of Section 2 of `arXiv:2305.19364` when $\alpha = 0$:

1. **$\alpha = \beta = 0$**: uniqueness of the constant solution $v(r) = a$ among classical radial
   solutions.
2. **$\alpha = 0, \beta \ne 0$**: explicit power-law profiles
   $v_+(r) = a - C_+ r^{\frac{2k}{k-1}}$ on $(0, \bar r)$ ($\beta > 0$, $k$ even) and
   $v_-(r) = a + C_- r^{\frac{2k}{k-1}}$ on $[0, \infty)$ ($\beta < 0$, $k \ge 2$).
3. **Type I and Type II self-similar evolution solutions (,
   , Remark 2)**: the compactly supported expanding-support Type I solution
   for $\beta = \frac{1}{2k}$ ($k$ even) and the global everywhere-blowing-up Type II solution for
   $\beta = -\frac{1}{2k}$, together with the source erratum witness at line 204.

## Main declarations

* `Papers.arxiv_2305_19364.constant_radial_profile_iff_of_alpha_beta_zero`
* `Papers.arxiv_2305_19364.alphaZeroCoeff`,
  `Papers.arxiv_2305_19364.alphaZeroCutoffRadius`,
  `Papers.arxiv_2305_19364.alphaZeroRadialPlus`,
  `Papers.arxiv_2305_19364.alphaZeroRadialMinus`,
  `Papers.arxiv_2305_19364.alphaZeroProfilePlus`,
  `Papers.arxiv_2305_19364.alphaZeroProfileMinus`
* `Papers.arxiv_2305_19364.alphaZeroTypeISolution`,
  `Papers.arxiv_2305_19364.alphaZeroTypeIISolution`
* `Papers.arxiv_2305_19364.alphaZeroProfileMinus_isProfilePDESolution`,
  `Papers.arxiv_2305_19364.alphaZeroProfilePlus_on_cutoff_ball`,
  `Papers.arxiv_2305_19364.alphaZeroTypeIISolution_isSolution_and_blowsUp`,
  `Papers.arxiv_2305_19364.alphaZeroTypeISolution_on_expanding_cone`,
  `Papers.arxiv_2305_19364.alphaZero_selfSimilar_exponent_discrepancy`

## Source correspondence

* Section 2 (`k-Hessian_similarity_solutions.tex`, lines 189–220): ,
  , , and Remark 2.

## Formalization Notes

* Line 204 of `arXiv:2305.19364v1` states in prose that for $\alpha = 0$ the self-similar exponents
  are $\beta = \frac{1}{k}$ (Type I) and $\beta = -\frac{1}{k}$ (Type II), whereas the self-similar
  exponent relation  ($\alpha(k - 1) + 2k\beta = \pm 1$) and the displayed formulas
  – use $\beta = \pm \frac{1}{2k}$. This is verified in
  `alphaZero_selfSimilar_exponent_discrepancy`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2305_19364

/-- Constant solution $v(r) = a$ of the radial profile ODE when $\alpha = \beta = 0$ ($a > 0$),
together with uniqueness among $C^2$ radial solutions when $1 \le k \le n$. -/
theorem constant_radial_profile_iff_of_alpha_beta_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {a : ℝ} (ha : 0 < a) :
    IsGlobalRadialProfileSolution n k 0 0 a (fun _ ↦ a) ∧
      ∀ v : ℝ → ℝ, IsGlobalRadialProfileSolution n k 0 0 a v →
        ∀ r ≥ 0, v r = a := by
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
      have hc_ne : hessianRadialConst n k ≠ 0 := (hessianRadialConst_pos hk1 hkn).ne'
      have hF_deriv : ∀ s > 0, deriv F s = 0 := fun s hs ↦ by
        have h1 := hv_ode s hs
        simp only [zero_mul, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero hc_ne (inv_ne_zero (pow_ne_zero _ hs.ne')))
      have hF_diff : DifferentiableOn ℝ F (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
        have hv_at : ContDiffAt ℝ 2 v s := hv_cd.contDiffAt (Ioi_mem_nhds hs)
        have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
          (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        exact ((differentiableAt_pow (n - k)).mul
          ((hdv_cd.differentiableAt one_ne_zero).pow k)).differentiableWithinAt
      have hF_const : ∀ s > 0, ∀ t > 0, F s = F t := fun s hs t ht ↦ by
        have hmono : MonotoneOn F (Set.Ioi 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ioi 0) hF_diff.continuousOn
            (by simpa [interior_Ioi] using hF_diff)
            (fun u hu ↦ by rw [hF_deriv u (by simpa [interior_Ioi] using hu)])
        have hanti : AntitoneOn F (Set.Ioi 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ioi 0) hF_diff.continuousOn
            (by simpa [interior_Ioi] using hF_diff)
            (fun u hu ↦ by rw [hF_deriv u (by simpa [interior_Ioi] using hu)])
        rcases le_total s t with hst | hts
        · exact le_antisymm (hmono hs ht hst) (hanti hs ht hst)
        · exact le_antisymm (hanti ht hs hts) (hmono ht hs hts)
      have hFr0 : F r = 0 := by
        by_contra hF_ne
        set c0 : ℝ := F 1
        have hF_eq : ∀ s > 0, F s = c0 := fun s hs ↦ hF_const s hs 1 zero_lt_one
        have hc0_ne : c0 ≠ 0 := by rwa [← hF_eq r hr_pos]
        have hbd_dv : ∀ s ∈ Set.Ioc (0 : ℝ) 1, |c0| ≤ |deriv v s| ^ k := fun s hs ↦ by
          have hs_pow : s ^ (n - k) ≤ 1 := pow_le_one₀ hs.1.le hs.2
          have h1 : |c0| = s ^ (n - k) * |deriv v s| ^ k := by
            rw [← hF_eq s hs.1]; simp only [F, abs_mul, abs_pow, abs_of_pos (pow_pos hs.1 _)]
          calc |c0| = s ^ (n - k) * |deriv v s| ^ k := h1
            _ ≤ 1 * |deriv v s| ^ k :=
              mul_le_mul_of_nonneg_right hs_pow (pow_nonneg (abs_nonneg _) k)
            _ = |deriv v s| ^ k := one_mul _
        have hsl_lim : Tendsto (fun s ↦ |(v s - v 0) / s| ^ k) (𝓝[>] 0) (𝓝 0) := by
          have hd0 := hasDerivWithinAt_iff_tendsto_slope.mp hv_d0
          have heq_set : (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 := by
            ext u; simp [lt_iff_le_and_ne, eq_comm]
          rw [heq_set] at hd0
          have h1 := ((continuous_abs.tendsto (0 : ℝ)).comp hd0).pow k
          rw [abs_zero, zero_pow (Nat.ne_of_gt hk1)] at h1
          exact h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun s _ ↦ by
            simp [slope_def_field])
        have hev_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(v s - v 0) / s| ^ k < |c0| :=
          hsl_lim.eventually (gt_mem_nhds (abs_pos.mpr hc0_ne))
        have hev_Ioc : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 :=
          Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))
        rcases (hev_lt.and hev_Ioc).exists with ⟨s, hlt_s, hs_Ioc⟩
        obtain ⟨u, hu, hslope⟩ := exists_deriv_eq_slope v hs_Ioc.1
          (hv_cont.mono fun z hz ↦ hz.1)
          ((hv_cd.differentiableOn (by norm_num)).mono fun z hz ↦ hz.1)
        rw [sub_zero] at hslope
        have hge_u := hbd_dv u ⟨hu.1, hu.2.le.trans hs_Ioc.2⟩
        rw [hslope] at hge_u
        linarith
      have hdv_zero : ∀ s > 0, deriv v s = 0 := fun s hs ↦ by
        have hFs : F s = 0 := by rw [hF_const s hs r hr_pos]; exact hFr0
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hFs).resolve_left (pow_ne_zero _ hs.ne'))
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hr_pos
        (hv_cont.mono fun z hz ↦ hz.1)
        ((hv_cd.differentiableOn (by norm_num)).mono fun z hz ↦ hz.1)
      have h0 : (v r - v 0) / r = 0 := by
        have h1 : (v r - v 0) / (r - 0) = 0 := by rw [← hslope, hdv_zero c hc.1]
        simpa [sub_zero] using h1
      have hsub0 : v r - v 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hr_pos.ne'
      linarith

/-- Explicit profile coefficient $C_\pm$ from  for $k \ge 2$ and
$\alpha = 0$:
$C_\pm = \frac{k - 1}{2k} \Bigl(\frac{(k - 1) |\beta|}{(n(k - 1) + 2k) c_{n,k}}\Bigr)^{1/(k - 1)}$.
-/
def alphaZeroCoeff (n k : ℕ) (b_abs : ℝ) : ℝ :=
  (((k : ℝ) - 1) / (2 * (k : ℝ))) *
    ((((k : ℝ) - 1) * b_abs) /
      (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) * hessianRadialConst n k)) ^
        (1 / ((k : ℝ) - 1))

/-- Definitional unfolding of `alphaZeroCoeff`. -/
theorem alphaZeroCoeff_def (n k : ℕ) (b_abs : ℝ) :
    alphaZeroCoeff n k b_abs =
      (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        ((((k : ℝ) - 1) * b_abs) /
          (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) * hessianRadialConst n k)) ^
            (1 / ((k : ℝ) - 1)) :=
  (rfl)

/-- Positivity of `alphaZeroCoeff n k b_abs` for $2 \le k \le n$ and $b_{\mathrm{abs}} > 0$. -/
theorem alphaZeroCoeff_pos {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {b_abs : ℝ} (hb : 0 < b_abs) :
    0 < alphaZeroCoeff n k b_abs := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos (by omega) hkn
  rw [alphaZeroCoeff_def]
  positivity

/-- Cutoff radius $\bar r = (a / C_+)^{\frac{k - 1}{2k}}$ for the compactly supported $\beta > 0$
branch of . -/
def alphaZeroCutoffRadius (n k : ℕ) (β a : ℝ) : ℝ :=
  (a / alphaZeroCoeff n k β) ^ (((k : ℝ) - 1) / (2 * (k : ℝ)))

/-- Compactly supported radial profile $v_+(r) = a - C_+ r^{\frac{2k}{k - 1}}$ on
$(0, \bar r)$ from  for $\alpha = 0$, $\beta > 0$, and even $k \ge 2$. -/
def alphaZeroRadialPlus (n k : ℕ) (β a r : ℝ) : ℝ :=
  a - alphaZeroCoeff n k β * r ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1))

/-- Global radial profile $v_-(r) = a + C_- r^{\frac{2k}{k - 1}}$ on $[0, \infty)$ from
 for $\alpha = 0$, $\beta < 0$, and $k \ge 2$. -/
def alphaZeroRadialMinus (n k : ℕ) (β a r : ℝ) : ℝ :=
  a + alphaZeroCoeff n k (-β) * r ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1))

/-- Spatial profile $V_+(\xi) = v_+(\|\xi\|)$ on $B(0, \bar r)$ for $\alpha = 0$, $\beta > 0$, and
even $k \ge 2$. -/
def alphaZeroProfilePlus (n k : ℕ) (β a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  alphaZeroRadialPlus n k β a ‖ξ‖

/-- Global spatial profile $V_-(\xi) = v_-(\|\xi\|)$ on $\mathbb{R}^n$ for $\alpha = 0$,
$\beta < 0$, and $k \ge 2$. -/
def alphaZeroProfileMinus (n k : ℕ) (β a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  alphaZeroRadialMinus n k β a ‖ξ‖

/-- Explicit Type I evolution formula  with expanding compact support
$\overline{B(0, t^{\frac{1}{2k}} \bar r)}$ ($k \ge 2$ even):
$u_+(t, x) = \max\bigl(a - C_+ t^{-\frac{1}{k - 1}} \|x\|^{\frac{2k}{k - 1}}, 0\bigr)$. -/
def alphaZeroTypeISolution (n k : ℕ) (a : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ < t ^ (1 / (2 * (k : ℝ))) * alphaZeroCutoffRadius n k (1 / (2 * (k : ℝ))) a then
    a - alphaZeroCoeff n k (1 / (2 * (k : ℝ))) *
      t ^ (-(1 / ((k : ℝ) - 1))) * ‖x‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1))
  else 0

/-- Explicit Type II evolution formula  on $(0, T) \times \mathbb{R}^n$:
$u_-(t, x) = a + C_- (T - t)^{-\frac{1}{k - 1}} \|x\|^{\frac{2k}{k - 1}}$. -/
def alphaZeroTypeIISolution (n k : ℕ) (T a : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  a + alphaZeroCoeff n k (1 / (2 * (k : ℝ))) *
    (T - t) ^ (-(1 / ((k : ℝ) - 1))) * ‖x‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1))

/-- Radial calculus helper for $w(r) = a + \gamma r^{\frac{2k}{k - 1}}$ ($2 \le k \le n$):
since $\frac{2k}{k - 1} > 2$, we have $\lim_{r \to 0^+} w'(r)/r = 0$ and
$\lim_{r \to 0^+} w''(r) = 0$, so $x \mapsto w(\|x\|)$ is globally $C^2(\mathbb{R}^n)$. -/
private lemma alphaZero_power_calculus {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (a γ : ℝ) :
    let p : ℝ := (2 * (k : ℝ)) / ((k : ℝ) - 1)
    let w : ℝ → ℝ := fun r ↦ a + γ * r ^ p
    ContinuousOn w (Set.Ici 0) ∧
      ContDiffOn ℝ 2 w (Set.Ioi 0) ∧
      w 0 = a ∧
      HasDerivWithinAt w 0 (Set.Ici 0) 0 ∧
      Tendsto (fun r ↦ deriv w r / r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (deriv (deriv w)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ r > 0, deriv w r = γ * p * r ^ (((k : ℝ) + 1) / ((k : ℝ) - 1))) ∧
      (∀ r > 0, deriv (fun s ↦ s ^ (n - k) * (deriv w s) ^ k) r =
        (γ * p) ^ k * (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
          r ^ ((n : ℝ) + (2 * (k : ℝ)) / ((k : ℝ) - 1) - 1)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  set p : ℝ := (2 * (k : ℝ)) / ((k : ℝ) - 1)
  have hp_gt2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ hk1_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_sub1 : p - 1 = ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
    dsimp only [p]; field_simp [hk1_ne]; ring
  have hp_sub2_pos : 0 < p - 2 := by linarith
  let w : ℝ → ℝ := fun r ↦ a + γ * r ^ p
  have hw0 : w 0 = a := by simp [w, Real.zero_rpow hp_pos.ne']
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    continuousOn_const.add
      (continuousOn_const.mul (Real.continuous_rpow_const hp_pos.le).continuousOn)
  have hw_cd : ContDiffOn ℝ 2 w (Set.Ioi 0) := fun r (hr : 0 < r) ↦
    (contDiffAt_const.add (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne hr.ne'))).contDiffWithinAt
  have hw_dr : ∀ r > 0, deriv w r = γ * p * r ^ (p - 1) := fun r hr ↦ by
    have hd : HasDerivAt w (0 + γ * (p * r ^ (p - 1))) r :=
      (hasDerivAt_const r a).add ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul γ)
    rw [hd.deriv]; ring
  have hw_d2r : ∀ r > 0, deriv (deriv w) r = γ * p * (p - 1) * r ^ (p - 2) := fun r hr ↦ by
    have hev : deriv w =ᶠ[𝓝 r] fun s ↦ (γ * p) * s ^ (p - 1) :=
      Filter.mem_of_superset (Ioi_mem_nhds hr) fun s hs ↦ hw_dr s hs
    rw [hev.deriv_eq]
    have hd := (Real.hasDerivAt_rpow_const (x := r) (p := p - 1) (Or.inl hr.ne')).const_mul
      (γ * p)
    rw [hd.deriv]; ring_nf
  have hrpow_lim : Tendsto (fun r : ℝ ↦ r ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (p - 2)) (𝓝[≥] 0) (𝓝 ((0 : ℝ) ^ (p - 2))) :=
      (Real.continuous_rpow_const hp_sub2_pos.le).continuousWithinAt
    rw [Real.zero_rpow hp_sub2_pos.ne'] at h1
    exact h1.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hlim1 : Tendsto (fun r ↦ deriv w r / r) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ (γ * p) * r ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrpow_lim.const_mul (γ * p)
    refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    change (γ * p) * r ^ (p - 2) = deriv w r / r
    rw [hw_dr r hr, mul_div_assoc, ← Real.rpow_sub_one hr.ne']; ring_nf
  have hlim2 : Tendsto (deriv (deriv w)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ (γ * p * (p - 1)) * r ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrpow_lim.const_mul (γ * p * (p - 1))
    exact h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦
      (hw_d2r r hr).symm)
  have hw_d0 : HasDerivWithinAt w 0 (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have heq_set : (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 := by
      ext r; simp [lt_iff_le_and_ne, eq_comm]
    rw [heq_set]
    have h1 : Tendsto (fun r ↦ γ * r ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hp1_pos : 0 < p - 1 := by linarith
      have h2 : Tendsto (fun r : ℝ ↦ r ^ (p - 1)) (𝓝[≥] 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        (Real.continuous_rpow_const hp1_pos.le).continuousWithinAt
      rw [Real.zero_rpow hp1_pos.ne'] at h2
      simpa using (h2.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).const_mul γ
    refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    change γ * r ^ (p - 1) = slope w 0 r
    rw [slope_def_field]
    simp only [w, hw0, add_sub_cancel_left, sub_zero]
    rw [mul_div_assoc, ← Real.rpow_sub_one hr.ne']
  refine ⟨hw_cont, hw_cd, hw0, hw_d0, hlim1, hlim2,
    fun r hr ↦ by rw [hw_dr r hr, hp_sub1], fun r hr ↦ ?_⟩
  set q_exp : ℝ := ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)
  have hq_sub1 : q_exp - 1 = (n : ℝ) + p - 1 := by
    dsimp only [q_exp, p]; field_simp [hk1_ne]
  have hev_flux : (fun s ↦ s ^ (n - k) * (deriv w s) ^ k) =ᶠ[𝓝 r]
      fun s ↦ (γ * p) ^ k * s ^ q_exp := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    rw [hw_dr s hs, hp_sub1, mul_pow, ← Real.rpow_natCast s (n - k),
      ← Real.rpow_natCast (s ^ _) k, ← Real.rpow_mul hs.le]
    have hcomm : s ^ ((n - k : ℕ) : ℝ) * ((γ * p) ^ k * s ^ (((k : ℝ) + 1) / ((k : ℝ) - 1) * k)) =
        (γ * p) ^ k * (s ^ ((n - k : ℕ) : ℝ) * s ^ (((k : ℝ) + 1) / ((k : ℝ) - 1) * k)) := by ring
    rw [hcomm, ← Real.rpow_add hs]
    congr 2
    rw [Nat.cast_sub hkn]; dsimp only [q_exp]; field_simp [hk1_ne]; ring
  rw [hev_flux.deriv_eq]
  have hd_s := (Real.hasDerivAt_rpow_const (x := r) (p := q_exp) (Or.inl hr.ne')).const_mul
    ((γ * p) ^ k)
  rw [hd_s.deriv, hq_sub1]
  ring

/-- For $2 \le k \le n$, $\beta < 0$, and $a > 0$, `alphaZeroRadialMinus n k β a` solves
`IsGlobalRadialProfileSolution n k 0 β a` on $[0, \infty)$ and lifts to a global positive $C^2$
profile `IsProfilePDESolution n k 0 β a (alphaZeroProfileMinus n k β a)` on $\mathbb{R}^n$. -/
theorem alphaZeroProfileMinus_isProfilePDESolution {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {β a : ℝ} (hβ : β < 0) (ha : 0 < a) :
    IsGlobalRadialProfileSolution n k 0 β a (alphaZeroRadialMinus n k β a) ∧
      IsProfilePDESolution n k 0 β a (alphaZeroProfileMinus n k β a) := by
  have hk1 : 1 ≤ k := by omega
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hkn)
  have hden_pos : 0 < ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) * hessianRadialConst n k := by
    positivity
  set C_minus : ℝ := alphaZeroCoeff n k (-β)
  have hC_pos : 0 < C_minus := alphaZeroCoeff_pos hk2 hkn (neg_pos.mpr hβ)
  have hcalc := alphaZero_power_calculus (n := n) hk2 hkn a C_minus
  have heq : alphaZeroRadialMinus n k β a =
      fun r ↦ a + C_minus * r ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1)) := rfl
  have hrad : IsGlobalRadialProfileSolution n k 0 β a (alphaZeroRadialMinus n k β a) := by
    rw [heq, isGlobalRadialProfileSolution_iff]
    refine ⟨hcalc.1, hcalc.2.1, hcalc.2.2.1, hcalc.2.2.2.1,
      fun r (hr : 0 ≤ r) ↦ ?_, fun r (hr : 0 < r) ↦ ?_⟩
    · have hrp : 0 ≤ r ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1)) := Real.rpow_nonneg hr _
      nlinarith
    · rw [hcalc.2.2.2.2.2.2.2 r hr, hcalc.2.2.2.2.2.2.1 r hr, zero_mul, add_zero]
      set p : ℝ := (2 * (k : ℝ)) / ((k : ℝ) - 1)
      set base : ℝ := (((k : ℝ) - 1) * (-β)) /
        (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) * hessianRadialConst n k)
      have hbase_pos : 0 < base := div_pos (mul_pos hk1_pos (neg_pos.mpr hβ)) hden_pos
      have hCp : C_minus * p = base ^ (1 / ((k : ℝ) - 1)) := by
        dsimp only [C_minus, alphaZeroCoeff, p, base]; field_simp [hk1_ne, hk_pos.ne']
      have hCpk : (C_minus * p) ^ k = base * (C_minus * p) := by
        rw [hCp, ← Real.rpow_natCast _ k, ← Real.rpow_mul hbase_pos.le]
        have hexp : 1 / ((k : ℝ) - 1) * (k : ℝ) = 1 + 1 / ((k : ℝ) - 1) := by
          field_simp [hk1_ne]; ring
        rw [hexp, Real.rpow_add hbase_pos, Real.rpow_one]
      have hr_pow : (r ^ (n - 1))⁻¹ * r ^ ((n : ℝ) + p - 1) =
          r * r ^ (((k : ℝ) + 1) / ((k : ℝ) - 1)) := by
        have h1 : (r ^ (n - 1))⁻¹ = r ^ (-((n - 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg hr.le, Real.rpow_natCast]
        rw [h1, ← Real.rpow_add hr, ← Real.rpow_one_add' hr.le (by positivity)]
        congr 1; rw [Nat.cast_sub (hk1.trans hkn), Nat.cast_one]
        dsimp only [p]; field_simp [hk1_ne]; ring
      change hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          ((C_minus * p) ^ k * (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
            r ^ ((n : ℝ) + p - 1)) +
        β * r * (C_minus * p * r ^ (((k : ℝ) + 1) / ((k : ℝ) - 1))) = 0
      have hrearr : hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          ((C_minus * p) ^ k * (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
            r ^ ((n : ℝ) + p - 1)) =
          hessianRadialConst n k * (C_minus * p) ^ k *
            (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
            ((r ^ (n - 1))⁻¹ * r ^ ((n : ℝ) + p - 1)) := by ring
      rw [hrearr, hCpk, hr_pow]
      dsimp only [base]
      have hden1_ne : (n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) ≠ 0 := by positivity
      field_simp [hk1_ne, hc_pos.ne', hden1_ne]; ring
  exact ⟨hrad, hrad.toIsProfilePDESolution hk1 hkn hcalc.2.2.2.2.1 hcalc.2.2.2.2.2.1⟩

/-- For even $k \ge 2$ ($k \le n$), $\beta > 0$, and $a > 0$, `alphaZeroRadialPlus n k β a` solves
`IsRadialProfileODESolution n k 0 β a (alphaZeroCutoffRadius n k β a)` on $(0, \bar r)$, vanishes
at $\bar r > 0$, and `alphaZeroProfilePlus n k β a` solves the profile PDE classically on
$B(0, \bar r)$. -/
theorem alphaZeroProfilePlus_on_cutoff_ball {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hk_even : Even k) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    let r_bar : ℝ := alphaZeroCutoffRadius n k β a
    0 < r_bar ∧
      alphaZeroRadialPlus n k β a r_bar = 0 ∧
      IsRadialProfileODESolution n k 0 β a r_bar (alphaZeroRadialPlus n k β a) ∧
      ContDiffOn ℝ 2 (alphaZeroProfilePlus n k β a) (Metric.ball 0 r_bar) ∧
      (∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_bar,
        0 < alphaZeroProfilePlus n k β a ξ ∧
          TauCeti.PDE.kHessianOp k (alphaZeroProfilePlus n k β a) ξ +
            β * inner ℝ ξ (gradient (alphaZeroProfilePlus n k β a) ξ) = 0) := by
  have hk1 : 1 ≤ k := by omega
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  set C_plus : ℝ := alphaZeroCoeff n k β
  have hC_pos : 0 < C_plus := alphaZeroCoeff_pos hk2 hkn hβ
  set p : ℝ := (2 * (k : ℝ)) / ((k : ℝ) - 1)
  have hp_pos : 0 < p := by positivity
  set r_bar : ℝ := alphaZeroCutoffRadius n k β a
  have hr_bar_pos : 0 < r_bar := by dsimp only [r_bar, alphaZeroCutoffRadius]; positivity
  have hr_bar_p : r_bar ^ p = a / C_plus := by
    dsimp only [r_bar, alphaZeroCutoffRadius, p]
    rw [← Real.rpow_mul (div_pos ha hC_pos).le]
    have h1 : ((k : ℝ) - 1) / (2 * (k : ℝ)) * (2 * (k : ℝ) / ((k : ℝ) - 1)) = 1 := by
      field_simp [hk1_ne, hk_pos.ne']
    rw [h1, Real.rpow_one]
  have hv_rbar : alphaZeroRadialPlus n k β a r_bar = 0 := by
    change a - C_plus * r_bar ^ p = 0
    rw [hr_bar_p, mul_div_cancel₀ _ hC_pos.ne', sub_self]
  have hcalc := alphaZero_power_calculus (n := n) hk2 hkn a (-C_plus)
  have heq : alphaZeroRadialPlus n k β a = fun r ↦ a + (-C_plus) * r ^ p := by
    funext r; simp [alphaZeroRadialPlus, C_plus, p, sub_eq_add_neg]
  have hrad : IsRadialProfileODESolution n k 0 β a r_bar (alphaZeroRadialPlus n k β a) := by
    rw [heq, isRadialProfileODESolution_iff]
    refine ⟨hr_bar_pos, hcalc.1.mono fun _ hr ↦ hr.1, hcalc.2.1.mono fun _ hr ↦ hr.1,
      hcalc.2.2.1, hcalc.2.2.2.1, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hr_lt : r ^ p < r_bar ^ p := Real.rpow_lt_rpow hr.1 hr.2 hp_pos
      rw [hr_bar_p, lt_div_iff₀ hC_pos] at hr_lt; linarith
    · rw [hcalc.2.2.2.2.2.2.2 r hr.1, hcalc.2.2.2.2.2.2.1 r hr.1, zero_mul, add_zero]
      set base : ℝ := (((k : ℝ) - 1) * β) /
        (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) * hessianRadialConst n k)
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hkn)
      have hbase_pos : 0 < base := div_pos (mul_pos hk1_pos hβ) (by positivity)
      have hCp : C_plus * p = base ^ (1 / ((k : ℝ) - 1)) := by
        dsimp only [C_plus, alphaZeroCoeff, p, base]; field_simp [hk1_ne, hk_pos.ne']
      have hCpk : ((-C_plus) * p) ^ k = base * (C_plus * p) := by
        have h1 : ((-C_plus) * p) ^ k = (-1 : ℝ) ^ k * (C_plus * p) ^ k := by
          rw [← mul_pow]; congr 1; ring
        rw [h1, hk_even.neg_one_pow, one_mul, hCp, ← Real.rpow_natCast _ k,
          ← Real.rpow_mul hbase_pos.le]
        have hexp : 1 / ((k : ℝ) - 1) * (k : ℝ) = 1 + 1 / ((k : ℝ) - 1) := by
          field_simp [hk1_ne]; ring
        rw [hexp, Real.rpow_add hbase_pos, Real.rpow_one]
      have hr_pow : (r ^ (n - 1))⁻¹ * r ^ ((n : ℝ) + p - 1) =
          r * r ^ (((k : ℝ) + 1) / ((k : ℝ) - 1)) := by
        have h1 : (r ^ (n - 1))⁻¹ = r ^ (-((n - 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg hr.1.le, Real.rpow_natCast]
        rw [h1, ← Real.rpow_add hr.1, ← Real.rpow_one_add' hr.1.le (by positivity)]
        congr 1; rw [Nat.cast_sub (hk1.trans hkn), Nat.cast_one]
        dsimp only [p]; field_simp [hk1_ne]; ring
      change hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          (((-C_plus) * p) ^ k * (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
            r ^ ((n : ℝ) + p - 1)) +
        β * r * ((-C_plus) * p * r ^ (((k : ℝ) + 1) / ((k : ℝ) - 1))) = 0
      have hrearr : hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          (((-C_plus) * p) ^ k * (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
            r ^ ((n : ℝ) + p - 1)) =
          hessianRadialConst n k * ((-C_plus) * p) ^ k *
            (((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) / ((k : ℝ) - 1)) *
            ((r ^ (n - 1))⁻¹ * r ^ ((n : ℝ) + p - 1)) := by ring
      rw [hrearr, hCpk, hr_pow]
      dsimp only [base]
      have hden1_ne : (n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) ≠ 0 := by positivity
      field_simp [hk1_ne, hc_pos.ne', hden1_ne]; ring
  have hlim1 : Tendsto (fun r ↦ deriv (alphaZeroRadialPlus n k β a) r / r) (𝓝[>] 0) (𝓝 0) := by
    rw [heq]; exact hcalc.2.2.2.2.1
  have hlim2 : Tendsto (deriv (deriv (alphaZeroRadialPlus n k β a))) (𝓝[>] 0) (𝓝 0) := by
    rw [heq]; exact hcalc.2.2.2.2.2.1
  have hlift := hrad.lift_to_ball hk1 hkn hlim1 hlim2
  refine ⟨hr_bar_pos, hv_rbar, hrad, hlift.1, fun ξ hξ ↦ ⟨hlift.2.2.1 ξ hξ, ?_⟩⟩
  have hpde := hlift.2.2.2 ξ hξ
  rw [zero_mul, add_zero] at hpde
  exact hpde

/-- Helper: $\tau^{-q} \to +\infty$ as $\tau \to 0^+$ when $q > 0$. -/
private lemma tendsto_rpow_neg_nhdsGT_zero_aux {q : ℝ} (hq : 0 < q) :
    Tendsto (fun τ : ℝ ↦ τ ^ (-q)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun τ : ℝ ↦ (τ⁻¹) ^ q) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hq).comp tendsto_inv_nhdsGT_zero
  refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
  change τ⁻¹ ^ q = τ ^ (-q)
  rw [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]

/-- Exact Type II evolution solution and finite-time blow-up ( and Remark 2):
for $2 \le k \le n$ and $a > 0$, `alphaZeroTypeIISolution n k T a` coincides on $(0, T) \times
\mathbb{R}^n$ with `typeIISolution T 0 (-1/(2k)) (alphaZeroProfileMinus n k (-1/(2k)) a)`, solves
`IsKHessianEvolutionSolution n k (Set.Ioo 0 T)`, and blows up pointwise at every $x \ne 0$ (hence
in $L^\infty$) as $t \uparrow T$. -/
theorem alphaZeroTypeIISolution_isSolution_and_blowsUp {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (T : ℝ) {a : ℝ} (ha : 0 < a) :
    (∀ t < T, ∀ x : EuclideanSpace ℝ (Fin n),
      alphaZeroTypeIISolution n k T a t x =
        typeIISolution T 0 (-(1 / (2 * (k : ℝ))))
          (alphaZeroProfileMinus n k (-(1 / (2 * (k : ℝ)))) a) t x) ∧
      IsKHessianEvolutionSolution n k (Set.Ioo 0 T) (alphaZeroTypeIISolution n k T a) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        Tendsto (fun t ↦ alphaZeroTypeIISolution n k T a t x) (𝓝[<] T) atTop) ∧
      BlowsUpAtTime T (alphaZeroTypeIISolution n k T a) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hk_pos : 0 < (k : ℝ) := by linarith
  set β : ℝ := -(1 / (2 * (k : ℝ)))
  have hβ_neg : β < 0 := by
    dsimp only [β]; linarith [div_pos zero_lt_one (by positivity : 0 < 2 * (k : ℝ))]
  have hneg_β : -β = 1 / (2 * (k : ℝ)) := by dsimp only [β]; ring
  have heq_ansatz : ∀ t < T, ∀ x : EuclideanSpace ℝ (Fin n),
      alphaZeroTypeIISolution n k T a t x =
        typeIISolution T 0 β (alphaZeroProfileMinus n k β a) t x := by
    intro t ht x
    have hτ : 0 < T - t := sub_pos.mpr ht
    have hτ_β : 0 < (T - t) ^ β := Real.rpow_pos_of_pos hτ β
    simp only [alphaZeroTypeIISolution, typeIISolution_apply, Real.rpow_zero, one_mul,
      alphaZeroProfileMinus, alphaZeroRadialMinus, hneg_β, norm_smul, Real.norm_eq_abs,
      abs_of_pos hτ_β]
    rw [Real.mul_rpow hτ_β.le (norm_nonneg x), ← Real.rpow_mul hτ.le]
    have hexp : β * (2 * (k : ℝ) / ((k : ℝ) - 1)) = -(1 / ((k : ℝ) - 1)) := by
      dsimp only [β]; field_simp [hk1_ne, hk_pos.ne']
    rw [hexp]; ring
  have hsse : IsSelfSimilarExponent k 0 β (-1) := by
    rw [isSelfSimilarExponent_iff]; dsimp only [β]; field_simp [hk_pos.ne']; ring
  have hprof := (alphaZeroProfileMinus_isProfilePDESolution (n := n) hk2 hkn hβ_neg ha).2
  have hevol_base := (isKHessianEvolutionSolution_iff _ _ _ _).mp
    (hprof.typeIISolution_isKHessianEvolutionSolution (T := T) hsse)
  have hevol : IsKHessianEvolutionSolution n k (Set.Ioo 0 T) (alphaZeroTypeIISolution n k T a) := by
    rw [isKHessianEvolutionSolution_iff]
    refine ⟨fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
    · rw [show alphaZeroTypeIISolution n k T a t =
          typeIISolution T 0 β (alphaZeroProfileMinus n k β a) t from
        funext fun y ↦ heq_ansatz t ht.2 y]
      exact hevol_base.1 t ht
    · rw [show alphaZeroTypeIISolution n k T a t =
          typeIISolution T 0 β (alphaZeroProfileMinus n k β a) t from
        funext fun y ↦ heq_ansatz t ht.2 y]
      exact (hevol_base.2 t ht x).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds ht.2) fun s hs ↦ heq_ansatz s hs x)
  have hblow_pt : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      Tendsto (fun t ↦ alphaZeroTypeIISolution n k T a t x) (𝓝[<] T) atTop := by
    intro x hx
    have hcoeff_pos : 0 < alphaZeroCoeff n k (1 / (2 * (k : ℝ))) *
        ‖x‖ ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1)) :=
      mul_pos (alphaZeroCoeff_pos hk2 hkn (by positivity))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
    have hsub_lim : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
          continuousAt_const.sub continuousAt_id
        rw [sub_self] at h1
        exact h1.mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T); exact sub_pos.mpr ht
    have hrpow_atTop : Tendsto (fun τ : ℝ ↦ τ ^ (-(1 / ((k : ℝ) - 1)))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero_aux (div_pos zero_lt_one hk1_pos)
    have hadd_atTop := tendsto_atTop_add_const_left _ a
      ((hrpow_atTop.comp hsub_lim).atTop_mul_const hcoeff_pos)
    exact hadd_atTop.congr fun t ↦ by dsimp only [Function.comp_def, alphaZeroTypeIISolution]; ring
  refine ⟨heq_ansatz, hevol, hblow_pt, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_ne : e₀ ≠ 0 := by intro h0; have := congrArg norm h0; simp [e₀] at this
  exact blowsUpAtTime_of_tendsto_atTop e₀ (tendsto_abs_atTop_atTop.comp (hblow_pt e₀ he₀_ne))

/-- Exact Type I evolution solution on the expanding positivity cone ( and
Remark 2): for even $k \ge 2$ ($k \le n$) and $a > 0$, `alphaZeroTypeISolution n k a` vanishes
outside $B(0, t^{\frac{1}{2k}} \bar r)$, is strictly positive on $B(0, t^{\frac{1}{2k}} \bar r)$,
and solves `IsKHessianEvolutionSolutionOn` on the open spacetime cone
$\Omega_+ = \{(t, x) \mid t > 0 \land \|x\| < t^{\frac{1}{2k}} \bar r\}$. -/
theorem alphaZeroTypeISolution_on_expanding_cone {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hk_even : Even k) {a : ℝ} (ha : 0 < a) :
    let β : ℝ := 1 / (2 * (k : ℝ))
    let r_bar : ℝ := alphaZeroCutoffRadius n k β a
    let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
      {p | 0 < p.1 ∧ ‖p.2‖ < p.1 ^ β * r_bar}
    IsKHessianEvolutionSolutionOn n k Ω (alphaZeroTypeISolution n k a) ∧
      (∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        0 < alphaZeroTypeISolution n k a t x ↔ ‖x‖ < t ^ β * r_bar) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hk_pos : 0 < (k : ℝ) := by linarith
  set β : ℝ := 1 / (2 * (k : ℝ))
  have hβ_pos : 0 < β := by positivity
  set r_bar : ℝ := alphaZeroCutoffRadius n k β a
  obtain ⟨hr_bar_pos, _, _, hV_cd, hV_ball⟩ :=
    alphaZeroProfilePlus_on_cutoff_ball (n := n) hk2 hkn hk_even hβ_pos ha
  have hsse : IsSelfSimilarExponent k 0 β 1 := by
    rw [isSelfSimilarExponent_iff]; dsimp only [β]; field_simp [hk_pos.ne']; ring
  have hcone_raw := typeISolution_isKHessianEvolutionSolutionOn (n := n) hsse Metric.isOpen_ball
    hV_cd (fun ξ hξ ↦ by simpa using (hV_ball ξ hξ).2)
  have hmem_iff : ∀ p : ℝ × EuclideanSpace ℝ (Fin n), 0 < p.1 →
      ((p.1 ^ (-β)) • p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_bar ↔
        ‖p.2‖ < p.1 ^ β * r_bar) := fun p hp ↦ by
    have ht_pos : 0 < p.1 ^ β := Real.rpow_pos_of_pos hp β
    have ht_inv : p.1 ^ (-β) = (p.1 ^ β)⁻¹ := Real.rpow_neg hp.le β
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, ht_inv,
      abs_of_pos (inv_pos.mpr ht_pos), inv_mul_lt_iff₀ ht_pos]
  have hΩ_eq : {p : ℝ × EuclideanSpace ℝ (Fin n) |
        0 < p.1 ∧ (p.1 ^ (-β)) • p.2 ∈ Metric.ball 0 r_bar} =
      {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1 ∧ ‖p.2‖ < p.1 ^ β * r_bar} := by
    ext p; exact and_congr_right fun hp ↦ hmem_iff p hp
  rw [hΩ_eq] at hcone_raw
  have hcone := (isKHessianEvolutionSolutionOn_iff _ _ _ _).mp hcone_raw
  have heq_on_Ω : ∀ p ∈ {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1 ∧ ‖p.2‖ < p.1 ^ β * r_bar},
      alphaZeroTypeISolution n k a p.1 p.2 =
        typeISolution 0 β (alphaZeroProfilePlus n k β a) p.1 p.2 := fun p hp ↦ by
    have ht_neg_pos : 0 < p.1 ^ (-β) := Real.rpow_pos_of_pos hp.1 (-β)
    simp only [alphaZeroTypeISolution, β, r_bar, ite_eq_left hp.2, typeISolution_apply, neg_zero,
      Real.rpow_zero, one_mul, alphaZeroProfilePlus, alphaZeroRadialPlus, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_neg_pos]
    rw [Real.mul_rpow ht_neg_pos.le (norm_nonneg p.2), ← Real.rpow_mul hp.1.le]
    have hexp : -β * (2 * (k : ℝ) / ((k : ℝ) - 1)) = -(1 / ((k : ℝ) - 1)) := by
      dsimp only [β]; field_simp [hk1_ne, hk_pos.ne']
    rw [hexp, mul_assoc]
  dsimp only
  rw [isKHessianEvolutionSolutionOn_iff]
  refine ⟨⟨hcone.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun t ht x ↦ ?_⟩
  · have hev_sp : alphaZeroTypeISolution n k a p.1 =ᶠ[𝓝 p.2]
        typeISolution 0 β (alphaZeroProfilePlus n k β a) p.1 := by
      have ho : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < p.1 ^ β * r_bar} :=
        isOpen_lt continuous_norm continuous_const
      filter_upwards [ho.mem_nhds hp.2] with y hy
      exact heq_on_Ω (p.1, y) ⟨hp.1, hy⟩
    exact (hcone.2.1 p hp).congr_of_eventuallyEq hev_sp
  · have hev_t : (fun s ↦ alphaZeroTypeISolution n k a s p.2) =ᶠ[𝓝 p.1]
        fun s ↦ typeISolution 0 β (alphaZeroProfilePlus n k β a) s p.2 := by
      have hsec_o : IsOpen {s : ℝ | (s, p.2) ∈
          {q : ℝ × EuclideanSpace ℝ (Fin n) | 0 < q.1 ∧ ‖q.2‖ < q.1 ^ β * r_bar}} :=
        hcone.1.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hsec_o.mem_nhds hp] with s hs
      exact heq_on_Ω (s, p.2) hs
    have hev_sp : alphaZeroTypeISolution n k a p.1 =ᶠ[𝓝 p.2]
        typeISolution 0 β (alphaZeroProfilePlus n k β a) p.1 := by
      have ho : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < p.1 ^ β * r_bar} :=
        isOpen_lt continuous_norm continuous_const
      filter_upwards [ho.mem_nhds hp.2] with y hy
      exact heq_on_Ω (p.1, y) ⟨hp.1, hy⟩
    have hSk_eq : TauCeti.PDE.kHessianOp k (alphaZeroTypeISolution n k a p.1) p.2 =
        TauCeti.PDE.kHessianOp k
          (typeISolution 0 β (alphaZeroProfilePlus n k β a) p.1) p.2 := by
      rw [TauCeti.PDE.kHessianOp_def, TauCeti.PDE.kHessianOp_def]
      congr 1; ext i j
      rw [TauCeti.PDE.euclidHessian_apply, TauCeti.PDE.euclidHessian_apply]
      have hf1 : (fun y ↦ fderiv ℝ (alphaZeroTypeISolution n k a p.1) y
          (EuclideanSpace.single j 1)) =ᶠ[𝓝 p.2]
          fun y ↦ fderiv ℝ (typeISolution 0 β (alphaZeroProfilePlus n k β a) p.1) y
            (EuclideanSpace.single j 1) := by
        rcases eventuallyEq_iff_exists_mem.mp hev_sp with ⟨W, hW_nhds, hW_eq⟩
        rcases _root_.mem_nhds_iff.mp hW_nhds with ⟨U, hUW, hUo, hpU⟩
        filter_upwards [hUo.mem_nhds hpU] with y hy
        have hy_eq : alphaZeroTypeISolution n k a p.1 =ᶠ[𝓝 y]
            typeISolution 0 β (alphaZeroProfilePlus n k β a) p.1 :=
          Filter.mem_of_superset (hUo.mem_nhds hy) fun z hz ↦ hW_eq (hUW hz)
        rw [hy_eq.fderiv_eq]
      rw [hf1.fderiv_eq]
    rw [hSk_eq]
    exact (hcone.2.2 p hp).congr_of_eventuallyEq hev_t
  · constructor
    · intro hpos
      by_contra hnot
      have h0 : alphaZeroTypeISolution n k a t x = 0 := by
        unfold alphaZeroTypeISolution
        exact ite_eq_right hnot
      linarith
    · intro hlt
      rw [heq_on_Ω (t, x) ⟨ht, hlt⟩, typeISolution_apply, neg_zero, Real.rpow_zero, one_mul]
      exact (hV_ball ((t ^ (-β)) • x) ((hmem_iff (t, x) ht).mpr hlt)).1

/-- Source discrepancy witness (Section 2, line 204 of `arXiv:2305.19364v1`): for $\alpha = 0$
and any
$k \ge 1$, the self-similar exponent relation  ($0 \cdot (k - 1) + 2 k \beta =
\pm 1$) holds if and only if $\beta = \pm \frac{1}{2k}$ (matching the displayed formulas
 and ), whereas the prose values $\beta = \frac{1}{k}$
and $\beta = -\frac{1}{k}$ fail `IsSelfSimilarExponent` and fail the evolution PDE for the
explicit profile `alphaZeroProfileMinus` when $2 \le k \le n$. -/
theorem alphaZero_selfSimilar_exponent_discrepancy {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {a : ℝ} (ha : 0 < a) :
    (∀ β : ℝ, IsSelfSimilarExponent k 0 β 1 ↔ β = 1 / (2 * (k : ℝ))) ∧
      (∀ β : ℝ, IsSelfSimilarExponent k 0 β (-1) ↔ β = -(1 / (2 * (k : ℝ)))) ∧
      ¬ IsSelfSimilarExponent k 0 (1 / (k : ℝ)) 1 ∧
      ¬ IsSelfSimilarExponent k 0 (-(1 / (k : ℝ))) (-1) ∧
      ¬ IsKHessianEvolutionSolution n k (Set.Ioo 0 1)
          (typeIISolution 1 0 (-(1 / (k : ℝ)))
            (alphaZeroProfileMinus n k (-(1 / (k : ℝ))) a)) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hI : ∀ β : ℝ, IsSelfSimilarExponent k 0 β 1 ↔ β = 1 / (2 * (k : ℝ)) := fun β ↦ by
    rw [isSelfSimilarExponent_iff, zero_mul, zero_add]
    constructor <;> intro h
    · field_simp [hk_ne]; linarith
    · rw [h]; field_simp [hk_ne]
  have hII : ∀ β : ℝ, IsSelfSimilarExponent k 0 β (-1) ↔ β = -(1 / (2 * (k : ℝ))) := fun β ↦ by
    rw [isSelfSimilarExponent_iff, zero_mul, zero_add]
    constructor <;> intro h
    · field_simp [hk_ne]; linarith
    · rw [h]; field_simp [hk_ne]
  have hnotI : ¬ IsSelfSimilarExponent k 0 (1 / (k : ℝ)) 1 := by
    rw [hI]; intro h; field_simp [hk_ne] at h; linarith
  have hnotII : ¬ IsSelfSimilarExponent k 0 (-(1 / (k : ℝ))) (-1) := by
    rw [hII]; intro h; field_simp [hk_ne] at h; linarith
  refine ⟨hI, hII, hnotI, hnotII, ?_⟩
  intro hbad
  set β₁ : ℝ := -(1 / (k : ℝ))
  have hβ₁_neg : β₁ < 0 := by dsimp only [β₁]; linarith [div_pos zero_lt_one hk_pos]
  let V₁ : EuclideanSpace ℝ (Fin n) → ℝ := alphaZeroProfileMinus n k β₁ a
  have hV₁_sol := (alphaZeroProfileMinus_isProfilePDESolution (n := n) hk2 hkn hβ₁_neg ha).2
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set t₀ : ℝ := 1 / 2
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [t₀], by norm_num [t₀]⟩
  have hτ₀ : 1 - t₀ = 1 / 2 := by dsimp only [t₀]; norm_num
  have hτ₀_pos : 0 < 1 - t₀ := by rw [hτ₀]; norm_num
  let x₀ : EuclideanSpace ℝ (Fin n) := ((1 - t₀) ^ (-β₁)) • e₀
  have hξ₀ : ((1 - t₀) ^ β₁) • x₀ = e₀ := by
    dsimp only [x₀]
    rw [smul_smul, ← Real.rpow_add hτ₀_pos, add_neg_cancel, Real.rpow_zero, one_smul]
  have hd_eq := (((isKHessianEvolutionSolution_iff _ _ _ _).mp hbad).2 t₀ ht₀_mem x₀).deriv
  have hsub_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t₀ := by
    simpa using (hasDerivAt_id' t₀).const_sub 1
  have hb_d : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ β₁) (-β₁ * (1 - t₀) ^ (β₁ - 1)) t₀ := by
    have h1 := (Real.hasDerivAt_rpow_const (x := 1 - t₀) (p := β₁) (Or.inl hτ₀_pos.ne')).comp
      t₀ hsub_d
    exact h1.congr_deriv (by ring)
  have hb_pos : 0 < (1 - t₀) ^ β₁ := Real.rpow_pos_of_pos hτ₀_pos β₁
  obtain ⟨hV₁_cd, _, _, hV₁_eq⟩ := (isProfilePDESolution_iff _ _ _ _ _ _).mp hV₁_sol
  have hd_true : HasDerivAt (fun s ↦ typeIISolution 1 0 β₁ V₁ s x₀)
      (fderiv ℝ V₁ e₀ ((-β₁ * (1 - t₀) ^ (β₁ - 1)) • x₀)) t₀ := by
    have hcomp := (hV₁_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t₀ (hb_d.smul_const x₀)
    rw [hξ₀] at hcomp
    have heq_f : (fun s ↦ typeIISolution 1 0 β₁ V₁ s x₀) =
        (V₁ ∘ fun s ↦ ((1 - s) ^ β₁) • x₀) :=
      funext fun s ↦ by simp [typeIISolution_apply]
    rwa [heq_f]
  have hd_lhs : deriv (fun s ↦ typeIISolution 1 0 β₁ V₁ s x₀) t₀ =
      (-β₁ / (1 - t₀)) * inner ℝ e₀ (gradient V₁ e₀) := by
    rw [hd_true.deriv]
    have hsmul : (-β₁ * (1 - t₀) ^ (β₁ - 1)) • x₀ = (-β₁ / (1 - t₀)) • e₀ := by
      rw [Real.rpow_sub_one hτ₀_pos.ne']
      dsimp only [x₀]
      rw [smul_smul]
      congr 1
      have h1 : (1 - t₀) ^ β₁ * (1 - t₀) ^ (-β₁) = 1 := by
        rw [← Real.rpow_add hτ₀_pos, add_neg_cancel, Real.rpow_zero]
      calc -β₁ * ((1 - t₀) ^ β₁ * (1 - t₀)⁻¹) * (1 - t₀) ^ (-β₁)
          = (-β₁ * (1 - t₀)⁻¹) * ((1 - t₀) ^ β₁ * (1 - t₀) ^ (-β₁)) := by ring
        _ = -β₁ / (1 - t₀) := by rw [h1, mul_one, div_eq_mul_inv]
    rw [hsmul, map_smul, smul_eq_mul]
    simp [inner_gradient_right]
  have hd_rhs : TauCeti.PDE.kHessianOp k (typeIISolution 1 0 β₁ V₁ t₀) x₀ =
      ((1 - t₀) ^ β₁) ^ (2 * k) * (-β₁ * inner ℝ e₀ (gradient V₁ e₀)) := by
    have hfun : typeIISolution 1 0 β₁ V₁ t₀ = fun y ↦ V₁ (((1 - t₀) ^ β₁) • y) := by
      funext y; simp [typeIISolution_apply]
    rw [hfun, kHessianOp_comp_smul k ((1 - t₀) ^ β₁) hV₁_cd.contDiffAt, hξ₀]
    have hpde := hV₁_eq e₀
    simp only [zero_mul, add_zero] at hpde
    have hSk : TauCeti.PDE.kHessianOp k V₁ e₀ = -β₁ * inner ℝ e₀ (gradient V₁ e₀) := by linarith
    rw [hSk]
  rw [hd_lhs, hd_rhs] at hd_eq
  have he₀_ne : e₀ ≠ 0 := by intro h0; have := congrArg norm h0; simp [he₀_norm] at this
  have hcalc := alphaZero_power_calculus (n := n) hk2 hkn a (alphaZeroCoeff n k (-β₁))
  have hv_cd_at : ContDiffAt ℝ 2 (alphaZeroRadialMinus n k β₁ a) ‖e₀‖ :=
    hcalc.2.1.contDiffAt (Ioi_mem_nhds (by rw [he₀_norm]; exact zero_lt_one))
  have hinn_pos : 0 < inner ℝ e₀ (gradient V₁ e₀) := by
    change 0 < inner ℝ e₀ (gradient (fun y ↦ alphaZeroRadialMinus n k β₁ a ‖y‖) e₀)
    rw [(gradient_radial_ne_zero he₀_ne (hv_cd_at.differentiableAt (by norm_num))).2,
      he₀_norm, one_mul]
    have hdr := hcalc.2.2.2.2.2.2.1 1 zero_lt_one
    change 0 < deriv (fun r ↦ a + alphaZeroCoeff n k (-β₁) * r ^ ((2 * (k : ℝ)) / ((k : ℝ) - 1))) 1
    rw [hdr, Real.one_rpow, mul_one]
    have hC_pos : 0 < alphaZeroCoeff n k (-β₁) := alphaZeroCoeff_pos hk2 hkn (neg_pos.mpr hβ₁_neg)
    have hp_pos : 0 < (2 * (k : ℝ)) / ((k : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk1_p : 0 < (k : ℝ) - 1 := by linarith
      positivity
    positivity
  have hpow_rhs : ((1 - t₀) ^ β₁) ^ (2 * k) = 4 := by
    rw [← Real.rpow_natCast _ (2 * k), ← Real.rpow_mul hτ₀_pos.le]
    have hexp : β₁ * ((2 * k : ℕ) : ℝ) = -2 := by
      dsimp only [β₁]; push_cast; field_simp [hk_ne]
    rw [hexp, hτ₀, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hdiv_lhs : -β₁ / (1 - t₀) = (-β₁) * 2 := by rw [hτ₀]; ring
  rw [hpow_rhs, hdiv_lhs] at hd_eq
  have hβ₁_pos : 0 < -β₁ := neg_pos.mpr hβ₁_neg
  nlinarith

end Papers.arxiv_2305_19364
end
