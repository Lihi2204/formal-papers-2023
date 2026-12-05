module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.GlobalConvergence

/-!
# Sublinear Convergence Rate of OPGA (Theorem 4.2)

This module formalizes **Theorem 4.2** of Guo, Ying, Lavaei, and
Shen (`arXiv:2305.17567v1`, `sec/4_convergence.tex:38-53`, `appendix/appendix_D.tex:1-154`):
under the $\Theta(1/t)$ step-size schedule $\eta^t = d_\eta / (t + 1)$ with $d_\eta = 2 / \gamma$,
both the squared distance of the OPGA price path to the unique stationary Nash equilibrium and the
squared distance of the reference price path to the unique stationary Nash equilibrium decay at rate
$\mathcal{O}(1/t)$ for all $t \ge 1$:
$$\|\mathbf{p}^{\star\star} - \mathbf{p}^t\|_2^2 \le \frac{d_p}{t}, \qquad
  \|\mathbf{p}^{\star\star} - \mathbf{r}^t\|_2^2 \le \frac{d_r}{t}, \qquad \forall t \ge 1.$$

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.opga_lyapH_quadratic_step_bound`:
  Local quadratic Lyapunov contraction step.
- `Papers.arxiv_2305_17567.DuopolyMarket.opga_ref_sub_price_sq_le_div_sq`:
  $\mathcal{O}(1/t^2)$ decay of $\|\mathbf{r}^t - \mathbf{p}^t\|_2^2$ for all $t \ge 1$.
- `Papers.arxiv_2305_17567.DuopolyMarket.exists_sublinear_convergence_rate`:
  **Theorem 4.2**: explicit $\Theta(1/t)$ step-sizes and
  constants $d_p, d_r > 0$ achieving $\mathcal{O}(1/t)$ convergence of prices and reference prices.

## Source correspondence

- Section 4 (`sec/4_convergence.tex:38-53`): Theorem 4.2 statement and proof overview.
- Appendix D (`appendix/appendix_D.tex:1-154`): Full inductive proof of Theorem 4.2.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section RateHelperBounds

variable (m : DuopolyMarket)

/-- Auxiliary constant $\hat{k} := \sqrt{2} \max_{i \in \{H, L\}} (b_i + c_i)$. -/
noncomputable def rateKHat : ℝ :=
  Real.sqrt 2 * max (m.b .H + m.c .H) (m.b .L + m.c .L)

/-- Definitional equality for `rateKHat`. -/
theorem rateKHat_def :
    m.rateKHat = Real.sqrt 2 * max (m.b .H + m.c .H) (m.b .L + m.c .L) := by
  rfl

/-- Strict positivity of `rateKHat`. -/
theorem rateKHat_pos : 0 < m.rateKHat := by
  rw [rateKHat_def]
  have hH := m.beta_pos .H
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hmax : 0 < max (m.b .H + m.c .H) (m.b .L + m.c .L) :=
    lt_of_lt_of_le hH (le_max_left _ _)
  positivity

/-- Auxiliary constant $k(\gamma) := (l_r \hat{k})^2 / \gamma$. -/
noncomputable def rateK (gamma : ℝ) : ℝ :=
  (m.lrConst * m.rateKHat) ^ 2 / gamma

/-- Definitional equality for `rateK`. -/
theorem rateK_def (gamma : ℝ) :
    m.rateK gamma = (m.lrConst * m.rateKHat) ^ 2 / gamma := by
  rfl

/-- Strict positivity of `rateK` for `gamma > 0`. -/
theorem rateK_pos {gamma : ℝ} (hgamma : 0 < gamma) : 0 < m.rateK gamma := by
  rw [rateK_def]
  have hlr := m.lrConst_pos
  have hkh := m.rateKHat_pos
  positivity

/-- Reference-error contraction factor $\lambda := (1 + \alpha^2) / 2 \in (0, 1)$. -/
noncomputable def rateLam : ℝ :=
  (1 + m.alpha ^ 2) / 2

/-- Definitional equality for `rateLam`. -/
theorem rateLam_def : m.rateLam = (1 + m.alpha ^ 2) / 2 := by
  rfl

/-- Strict positivity of `rateLam`. -/
theorem rateLam_pos : 0 < m.rateLam := by
  rw [rateLam_def]
  have : 0 ≤ m.alpha ^ 2 := sq_nonneg _
  linarith

/-- Strict upper bound `rateLam < 1`. -/
theorem rateLam_lt_one : m.rateLam < 1 := by
  rw [rateLam_def]
  have h1 : m.alpha ^ 2 < 1 := by
    have ha := m.halpha_nonneg
    have hlt := m.halpha_lt
    nlinarith
  linarith

/-- Step-size variance coefficient $\lambda_0 := \frac{1 + \alpha^2}{1 - \alpha^2} C_1 > 0$. -/
noncomputable def rateLamZero : ℝ :=
  (1 + m.alpha ^ 2) / (1 - m.alpha ^ 2) * m.lyapHQuadCoeff

/-- Definitional equality for `rateLamZero`. -/
theorem rateLamZero_def :
    m.rateLamZero = (1 + m.alpha ^ 2) / (1 - m.alpha ^ 2) * m.lyapHQuadCoeff := by
  rfl

/-- Strict positivity of `1 - alpha^2`. -/
theorem one_sub_alpha_sq_pos : 0 < 1 - m.alpha ^ 2 := by
  have ha := m.halpha_nonneg
  have hlt := m.halpha_lt
  nlinarith

/-- Strict positivity of `rateLamZero`. -/
theorem rateLamZero_pos : 0 < m.rateLamZero := by
  rw [rateLamZero_def]
  have h1 : 0 < 1 + m.alpha ^ 2 := by
    have := sq_nonneg m.alpha
    linarith
  have h2 : 0 < 1 - m.alpha ^ 2 := m.one_sub_alpha_sq_pos
  have h3 : 0 < m.lyapHQuadCoeff := m.lyapHQuadCoeff_pos
  positivity

/-- Local quadratic Lyapunov contraction step:
when $\mathcal{H}(\mathbf{p}) \ge \gamma \|\mathbf{p} - \mathbf{p}^{\star\star}\|_2^2$,
$$\|\mathbf{p}^{\star\star} - \mathbf{p}^+\|_2^2 \le
  (1 - \eta \gamma)\|\mathbf{p}^{\star\star} - \mathbf{p}\|_2^2 +
  \eta^2 C_1 + \eta k(\gamma) \|\mathbf{r} - \mathbf{p}\|_2^2.$$ -/
theorem opga_lyapH_quadratic_step_bound (hsne : m.sne ∈ m.priceBox)
    {gamma eta : ℝ} (hgamma : 0 < gamma) (heta : 0 ≤ eta)
    {p r : PriceVec} (hp : p ∈ m.priceBox)
    (hquad : gamma * ‖p - m.sne‖ ^ 2 ≤ m.lyapH p) :
    ‖m.sne - m.opgaNextPrice eta p r‖ ^ 2 ≤
      (1 - eta * gamma) * ‖m.sne - p‖ ^ 2 +
        eta ^ 2 * m.lyapHQuadCoeff + eta * m.rateK gamma * ‖r - p‖ ^ 2 := by
  have hraw := m.opga_lyapH_step_bound_raw hsne heta hp (r := r)
  have hsymm : ‖m.sne - p‖ = ‖p - m.sne‖ := norm_sub_rev _ _
  have hH_le : -2 * eta * m.lyapH p ≤ -2 * eta * gamma * ‖m.sne - p‖ ^ 2 := by
    rw [hsymm]
    nlinarith
  let B_w : ℝ := max (m.b .H + m.c .H) (m.b .L + m.c .L)
  have hBw : 0 < B_w := lt_of_lt_of_le (m.beta_pos .H) (le_max_left _ _)
  have hl1_l2 : |m.sne .H - p .H| + |m.sne .L - p .L| ≤
      Real.sqrt 2 * ‖m.sne - p‖ := by
    have hsq : (|m.sne .H - p .H| + |m.sne .L - p .L|) ^ 2 ≤
        (Real.sqrt 2 * ‖m.sne - p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, priceVec_sub_norm_sq]
      nlinarith [sq_nonneg (|m.sne .H - p .H| - |m.sne .L - p .L|),
        sq_abs (m.sne .H - p .H), sq_abs (m.sne .L - p .L)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hweighted_le :
      (m.b .H + m.c .H) * |m.sne .H - p .H| +
        (m.b .L + m.c .L) * |m.sne .L - p .L| ≤
      m.rateKHat * ‖m.sne - p‖ := by
    have h1 :
        (m.b .H + m.c .H) * |m.sne .H - p .H| +
          (m.b .L + m.c .L) * |m.sne .L - p .L| ≤
        B_w * (|m.sne .H - p .H| + |m.sne .L - p .L|) := by
      nlinarith [le_max_left (m.b .H + m.c .H) (m.b .L + m.c .L),
        le_max_right (m.b .H + m.c .H) (m.b .L + m.c .L),
        abs_nonneg (m.sne .H - p .H), abs_nonneg (m.sne .L - p .L)]
    have h2 : B_w * (|m.sne .H - p .H| + |m.sne .L - p .L|) ≤
        B_w * (Real.sqrt 2 * ‖m.sne - p‖) :=
      mul_le_mul_of_nonneg_left hl1_l2 hBw.le
    rw [rateKHat_def]
    linarith [show B_w * (Real.sqrt 2 * ‖m.sne - p‖) =
      (Real.sqrt 2 * B_w) * ‖m.sne - p‖ by ring]
  have hamgm :
      2 * (m.lrConst * m.rateKHat) * ‖r - p‖ * ‖m.sne - p‖ ≤
        gamma * ‖m.sne - p‖ ^ 2 + m.rateK gamma * ‖r - p‖ ^ 2 := by
    have hsq_nn : 0 ≤ (gamma * ‖m.sne - p‖ - m.lrConst * m.rateKHat * ‖r - p‖) ^ 2 :=
      sq_nonneg _
    have hmul_eq : gamma * m.rateK gamma = (m.lrConst * m.rateKHat) ^ 2 := by
      rw [rateK_def]
      field_simp [hgamma.ne']
    have hscaled : 0 ≤ gamma *
        (gamma * ‖m.sne - p‖ ^ 2 + m.rateK gamma * ‖r - p‖ ^ 2 -
          2 * (m.lrConst * m.rateKHat) * ‖r - p‖ * ‖m.sne - p‖) := by
      calc
        0 ≤ (gamma * ‖m.sne - p‖ - m.lrConst * m.rateKHat * ‖r - p‖) ^ 2 := hsq_nn
        _ = gamma * (gamma * ‖m.sne - p‖ ^ 2 -
              2 * (m.lrConst * m.rateKHat) * ‖r - p‖ * ‖m.sne - p‖) +
            (m.lrConst * m.rateKHat) ^ 2 * ‖r - p‖ ^ 2 := by ring
        _ = gamma * (gamma * ‖m.sne - p‖ ^ 2 + m.rateK gamma * ‖r - p‖ ^ 2 -
              2 * (m.lrConst * m.rateKHat) * ‖r - p‖ * ‖m.sne - p‖) := by
            rw [← hmul_eq]
            ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hscaled hgamma)
  have hcross_le :
      2 * eta * m.lrConst * ‖r - p‖ *
        ((m.b .H + m.c .H) * |m.sne .H - p .H| +
          (m.b .L + m.c .L) * |m.sne .L - p .L|) ≤
      eta * (gamma * ‖m.sne - p‖ ^ 2 + m.rateK gamma * ‖r - p‖ ^ 2) := by
    have hcoeff : 0 ≤ 2 * eta * m.lrConst * ‖r - p‖ := by
      have := m.lrConst_pos
      positivity
    calc
      2 * eta * m.lrConst * ‖r - p‖ *
          ((m.b .H + m.c .H) * |m.sne .H - p .H| +
            (m.b .L + m.c .L) * |m.sne .L - p .L|)
          ≤ 2 * eta * m.lrConst * ‖r - p‖ * (m.rateKHat * ‖m.sne - p‖) :=
            mul_le_mul_of_nonneg_left hweighted_le hcoeff
      _ = eta * (2 * (m.lrConst * m.rateKHat) * ‖r - p‖ * ‖m.sne - p‖) := by ring
      _ ≤ eta * (gamma * ‖m.sne - p‖ ^ 2 + m.rateK gamma * ‖r - p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hamgm heta
  linarith

/-- One-step squared tracking-error recurrence:
$$\|\mathbf{r}^{t+1} - \mathbf{p}^{t+1}\|_2^2 \le
  \lambda \|\mathbf{r}^t - \mathbf{p}^t\|_2^2 + \lambda_0 (\eta^t)^2.$$ -/
theorem opga_ref_sub_price_sq_step {eta : ℕ → ℝ} {p0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (r0 : PriceVec) (t : ℕ) (heta : 0 ≤ eta t) :
    ‖m.opgaRef eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 (t + 1)‖ ^ 2 ≤
      m.rateLam * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ^ 2 +
        m.rateLamZero * eta t ^ 2 := by
  set pt := m.opgaPrice eta p0 r0 t
  set rt := m.opgaRef eta p0 r0 t
  set p1 := m.opgaPrice eta p0 r0 (t + 1)
  set r1 := m.opgaRef eta p0 r0 (t + 1)
  have hp_box : pt ∈ m.priceBox := m.opgaPrice_mem_priceBox eta (r0 := r0) hp0 t
  have hstep_sq : ‖pt - p1‖ ^ 2 ≤ eta t ^ 2 * m.lyapHQuadCoeff := by
    have hcoord : ∀ i : Firm, (pt i - p1 i) ^ 2 ≤
        eta t ^ 2 * m.mgBound ^ 2 * (m.b i + m.c i) ^ 2 := by
      intro i
      have hβ : 0 < m.b i + m.c i := m.beta_pos i
      have hproj : |p1 i - pt i| ≤ eta t * (m.b i + m.c i) * m.mgBound := by
        dsimp only [p1]
        rw [opgaPrice_succ, opgaNextPrice_apply]
        have h1 := m.abs_projPrice_sub_le_of_mem (hp_box i)
          (x := pt i + eta t * ((m.b i + m.c i) * m.scaledGrad i pt rt))
        have hadd : pt i + eta t * ((m.b i + m.c i) * m.scaledGrad i pt rt) - pt i =
            eta t * ((m.b i + m.c i) * m.scaledGrad i pt rt) := by ring
        rw [hadd, abs_mul, abs_mul, abs_of_nonneg heta, abs_of_pos hβ] at h1
        have hg := m.abs_scaledGrad_le_mgBound i hp_box rt
        nlinarith [mul_nonneg heta hβ.le]
      have hsq : (pt i - p1 i) ^ 2 ≤ (eta t * (m.b i + m.c i) * m.mgBound) ^ 2 := by
        rw [abs_sub_comm] at hproj
        have h1 := pow_le_pow_left₀ (abs_nonneg (pt i - p1 i)) hproj 2
        simpa [sq_abs] using h1
      linarith [show (eta t * (m.b i + m.c i) * m.mgBound) ^ 2 =
        eta t ^ 2 * m.mgBound ^ 2 * (m.b i + m.c i) ^ 2 by ring]
    rw [priceVec_sub_norm_sq, lyapHQuadCoeff_def]
    linarith [hcoord .H, hcoord .L]
  have hdiff_eq : r1 - p1 = m.alpha • (rt - pt) + (pt - p1) := by
    ext i
    dsimp only [r1]
    rw [opgaRef_succ]
    simp only [nextRefPrice_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hnorm_sq : ‖r1 - p1‖ ^ 2 ≤
      m.alpha ^ 2 * ‖rt - pt‖ ^ 2 + ‖pt - p1‖ ^ 2 +
        2 * (m.alpha * ‖rt - pt‖) * ‖pt - p1‖ := by
    have htri : ‖r1 - p1‖ ≤ m.alpha * ‖rt - pt‖ + ‖pt - p1‖ := by
      rw [hdiff_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg m.halpha_nonneg]
    have hsq : ‖r1 - p1‖ ^ 2 ≤ (m.alpha * ‖rt - pt‖ + ‖pt - p1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [show (m.alpha * ‖rt - pt‖ + ‖pt - p1‖) ^ 2 =
      m.alpha ^ 2 * ‖rt - pt‖ ^ 2 + ‖pt - p1‖ ^ 2 +
        2 * (m.alpha * ‖rt - pt‖) * ‖pt - p1‖ by ring]
  have h1ma2 : 0 < 1 - m.alpha ^ 2 := m.one_sub_alpha_sq_pos
  have hamgm : 2 * (m.alpha * ‖rt - pt‖) * ‖pt - p1‖ ≤
      ((1 - m.alpha ^ 2) / 2) * ‖rt - pt‖ ^ 2 +
        (2 * m.alpha ^ 2 / (1 - m.alpha ^ 2)) * ‖pt - p1‖ ^ 2 := by
    have hscaled : 0 ≤ (1 - m.alpha ^ 2) *
        (((1 - m.alpha ^ 2) / 2) * ‖rt - pt‖ ^ 2 +
          (2 * m.alpha ^ 2 / (1 - m.alpha ^ 2)) * ‖pt - p1‖ ^ 2 -
          2 * (m.alpha * ‖rt - pt‖) * ‖pt - p1‖) := by
      have heq_sq : (1 / 2 : ℝ) *
          ((1 - m.alpha ^ 2) * ‖rt - pt‖ - 2 * m.alpha * ‖pt - p1‖) ^ 2 =
        (1 - m.alpha ^ 2) *
          (((1 - m.alpha ^ 2) / 2) * ‖rt - pt‖ ^ 2 +
            (2 * m.alpha ^ 2 / (1 - m.alpha ^ 2)) * ‖pt - p1‖ ^ 2 -
            2 * (m.alpha * ‖rt - pt‖) * ‖pt - p1‖) := by
        field_simp [h1ma2.ne']
        ring
      rw [← heq_sq]
      positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hscaled h1ma2)
  have hcomb : ‖r1 - p1‖ ^ 2 ≤
      m.rateLam * ‖rt - pt‖ ^ 2 + ((1 + m.alpha ^ 2) / (1 - m.alpha ^ 2)) * ‖pt - p1‖ ^ 2 := by
    have hlam_eq : m.alpha ^ 2 + (1 - m.alpha ^ 2) / 2 = m.rateLam := by
      rw [rateLam_def]
      ring
    have hcoeff_eq : 1 + 2 * m.alpha ^ 2 / (1 - m.alpha ^ 2) =
        (1 + m.alpha ^ 2) / (1 - m.alpha ^ 2) := by
      field_simp [h1ma2.ne']
      ring
    nlinarith [sq_nonneg ‖rt - pt‖, sq_nonneg ‖pt - p1‖]
  have hcoeff_nonneg : 0 ≤ (1 + m.alpha ^ 2) / (1 - m.alpha ^ 2) := by
    have : 0 ≤ m.alpha ^ 2 := sq_nonneg _
    positivity
  have hlast : ((1 + m.alpha ^ 2) / (1 - m.alpha ^ 2)) * ‖pt - p1‖ ^ 2 ≤
      m.rateLamZero * eta t ^ 2 := by
    rw [rateLamZero_def]
    calc
      ((1 + m.alpha ^ 2) / (1 - m.alpha ^ 2)) * ‖pt - p1‖ ^ 2
          ≤ ((1 + m.alpha ^ 2) / (1 - m.alpha ^ 2)) * (eta t ^ 2 * m.lyapHQuadCoeff) :=
            mul_le_mul_of_nonneg_left hstep_sq hcoeff_nonneg
      _ = (1 + m.alpha ^ 2) / (1 - m.alpha ^ 2) * m.lyapHQuadCoeff * eta t ^ 2 := by ring
  linarith

/-- Faster $\mathcal{O}(1/t^2)$ decay of the reference-price tracking error for step-sizes
$\eta^t = d_\eta / (t + 1)$ ($d_\eta \ge 0$), uniformly over all feasible initial vectors
$\mathbf{p}^0, \mathbf{r}^0 \in \mathcal{P}^2$:
$$\exists d_{rp} > 0,\ \forall \mathbf{p}^0, \mathbf{r}^0 \in \mathcal{P}^2,\ \forall t \ge 1,\
  \|\mathbf{r}^t - \mathbf{p}^t\|_2^2 \le \frac{d_{rp}}{t^2}.$$ -/
theorem opga_ref_sub_price_sq_le_div_sq {d_eta : ℝ} (hd_eta : 0 ≤ d_eta) :
    ∃ d_rp > 0, ∀ {p0 r0 : PriceVec}, p0 ∈ m.priceBox → r0 ∈ m.priceBox →
      ∀ t ≥ 1,
        ‖m.opgaRef (fun s ↦ d_eta / ((s : ℝ) + 1)) p0 r0 t -
            m.opgaPrice (fun s ↦ d_eta / ((s : ℝ) + 1)) p0 r0 t‖ ^ 2 ≤
          d_rp / (t : ℝ) ^ 2 := by
  let eta : ℕ → ℝ := fun s ↦ d_eta / ((s : ℝ) + 1)
  have heta_nonneg : ∀ s, 0 ≤ eta s := fun s ↦ by
    dsimp only [eta]
    positivity
  let lam : ℝ := m.rateLam
  have hlam_pos : 0 < lam := m.rateLam_pos
  have hlam_lt : lam < 1 := m.rateLam_lt_one
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt
  let N_lam : ℕ := Nat.ceil (2 * (lam + 1) / (1 - lam)) + 2
  have hN_ge2 : 2 ≤ N_lam := Nat.le_add_left 2 _
  have hN_ge1 : 1 ≤ N_lam := le_trans (by norm_num) hN_ge2
  let d_rp : ℝ := max (2 * m.rateLamZero * d_eta ^ 2 / (1 - lam) + 1)
    (2 * (N_lam : ℝ) ^ 2 * (m.pMax - m.pMin) ^ 2)
  have hdrp_pos : 0 < d_rp := by
    have hnn : 0 ≤ 2 * m.rateLamZero * d_eta ^ 2 / (1 - lam) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two m.rateLamZero_pos.le) (sq_nonneg d_eta))
        h1mlam.le
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hdrp_rec : 2 * m.rateLamZero * d_eta ^ 2 / (1 - lam) ≤ d_rp :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hdrp_box : 2 * (N_lam : ℝ) ^ 2 * (m.pMax - m.pMin) ^ 2 ≤ d_rp := le_max_right _ _
  refine ⟨d_rp, hdrp_pos, fun {p0 r0} hp0 hr0 ↦ ?_⟩
  have hsmall : ∀ t : ℕ, 1 ≤ t → t ≤ N_lam →
      ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤ d_rp / (t : ℝ) ^ 2 := by
    intro t ht1 htN
    have ht_pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ ht_pos]
    have hdiam := m.priceVec_sub_norm_sq_le_of_mem_priceBox
      (m.opgaRef_mem_priceBox eta hp0 hr0 t) (m.opgaPrice_mem_priceBox eta (r0 := r0) hp0 t)
    have ht_sq : (t : ℝ) ^ 2 ≤ (N_lam : ℝ) ^ 2 := by
      have h1 : (t : ℝ) ≤ (N_lam : ℝ) := Nat.cast_le.mpr htN
      nlinarith
    calc
      ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ^ 2 * (t : ℝ) ^ 2
          ≤ (2 * (m.pMax - m.pMin) ^ 2) * (N_lam : ℝ) ^ 2 :=
            mul_le_mul hdiam ht_sq (by positivity) (by positivity)
      _ = 2 * (N_lam : ℝ) ^ 2 * (m.pMax - m.pMin) ^ 2 := by ring
      _ ≤ d_rp := hdrp_box
  have hlarge : ∀ k : ℕ,
      ‖m.opgaRef eta p0 r0 (N_lam + k) - m.opgaPrice eta p0 r0 (N_lam + k)‖ ^ 2 ≤
        d_rp / ((N_lam + k : ℕ) : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero =>
        simpa using hsmall N_lam hN_ge1 le_rfl
    | succ k ih =>
        set s := N_lam + k
        have hsucc : N_lam + (k + 1) = s + 1 := by omega
        rw [hsucc]
        have hs_ge_N : N_lam ≤ s := Nat.le_add_right N_lam k
        have hs_ge1 : 1 ≤ s := hN_ge1.trans hs_ge_N
        have hstep := m.opga_ref_sub_price_sq_step hp0 r0 s (heta_nonneg s)
        have hrec_bound :
            m.rateLam * ‖m.opgaRef eta p0 r0 s - m.opgaPrice eta p0 r0 s‖ ^ 2 +
              m.rateLamZero * eta s ^ 2 ≤
            lam * (d_rp / (s : ℝ) ^ 2) + m.rateLamZero * (d_eta ^ 2 / ((s + 1 : ℕ) : ℝ) ^ 2) := by
          have h1 : m.rateLam * ‖m.opgaRef eta p0 r0 s - m.opgaPrice eta p0 r0 s‖ ^ 2 ≤
              lam * (d_rp / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left ih hlam_pos.le
          have h2 : eta s ^ 2 = d_eta ^ 2 / ((s + 1 : ℕ) : ℝ) ^ 2 := by
            dsimp only [eta]
            rw [div_pow]
            push_cast
            ring
          rw [h2]
          linarith [m.rateLamZero_pos]
        have hratio : (1 / (s : ℝ) ^ 2) ≤ ((lam + 1) / (2 * lam)) / ((s + 1 : ℕ) : ℝ) ^ 2 := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
          have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hceil : 2 * (lam + 1) / (1 - lam) ≤ (N_lam : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
          have hmul_ceil : 2 * (lam + 1) ≤ (1 - lam) * (s : ℝ) := by
            have h1 : 2 * (lam + 1) ≤ (N_lam : ℝ) * (1 - lam) :=
              (div_le_iff₀ h1mlam).mp hceil
            have h2 : (N_lam : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_ge_N
            nlinarith
          have hs1_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
          rw [hs1_cast]
          have hprod : (2 * (lam + 1)) * (s : ℝ) ≤ ((1 - lam) * (s : ℝ)) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right hmul_ceil hs_pos.le
          have hprod_lin : 2 * (lam * (s : ℝ)) + 2 * (s : ℝ) ≤
              (s : ℝ) ^ 2 - lam * (s : ℝ) ^ 2 := by linarith
          have hmul_lin : 2 * lam + 2 ≤ (s : ℝ) - lam * (s : ℝ) := by linarith
          have hlhs : 1 * (2 * lam * ((s : ℝ) + 1) ^ 2) =
              2 * (lam * (s : ℝ) ^ 2) + 4 * (lam * (s : ℝ)) + 2 * lam := by ring
          have hrhs : (lam + 1) * (s : ℝ) ^ 2 = lam * (s : ℝ) ^ 2 + (s : ℝ) ^ 2 := by ring
          linarith
        have hquad_step :
            lam * (d_rp / (s : ℝ) ^ 2) + m.rateLamZero * (d_eta ^ 2 / ((s + 1 : ℕ) : ℝ) ^ 2) ≤
              (((lam + 1) / 2) * d_rp + m.rateLamZero * d_eta ^ 2) / ((s + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : lam * (d_rp / (s : ℝ) ^ 2) = (lam * d_rp) * (1 / (s : ℝ) ^ 2) := by ring
          have h2 : (lam * d_rp) * (1 / (s : ℝ) ^ 2) ≤
              (lam * d_rp) * (((lam + 1) / (2 * lam)) / ((s + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          have h3 : (lam * d_rp) * (((lam + 1) / (2 * lam)) / ((s + 1 : ℕ) : ℝ) ^ 2) =
              (((lam + 1) / 2) * d_rp) / ((s + 1 : ℕ) : ℝ) ^ 2 := by
            field_simp [hlam_pos.ne']
          have h4 : m.rateLamZero * (d_eta ^ 2 / ((s + 1 : ℕ) : ℝ) ^ 2) =
              (m.rateLamZero * d_eta ^ 2) / ((s + 1 : ℕ) : ℝ) ^ 2 := by ring
          rw [h1, h4, add_div]
          linarith
        have hcoeff_le : ((lam + 1) / 2) * d_rp + m.rateLamZero * d_eta ^ 2 ≤ d_rp := by
          have h1 : 2 * m.rateLamZero * d_eta ^ 2 ≤ d_rp * (1 - lam) :=
            (div_le_iff₀ h1mlam).mp hdrp_rec
          linarith
        have hfinal :
            (((lam + 1) / 2) * d_rp + m.rateLamZero * d_eta ^ 2) / ((s + 1 : ℕ) : ℝ) ^ 2 ≤
              d_rp / ((s + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcoeff_le (by positivity)
        linarith
  intro t ht1
  rcases le_or_gt t N_lam with htN | htN
  · exact hsmall t ht1 htN
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htN.le
    exact hlarge k

end RateHelperBounds

section Theorem42

variable (m : DuopolyMarket)

private theorem not_summable_one_div_add_one :
    ¬ Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) := by
  have hdyadic : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤
      ∑ k ∈ Finset.range (2 ^ n), 1 / ((k : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        rw [hpow, Finset.sum_range_add]
        have htail : (1 / 2 : ℝ) ≤
            ∑ j ∈ Finset.range (2 ^ n), 1 / (((2 ^ n + j : ℕ) : ℝ) + 1) := by
          have hterm : ∀ j ∈ Finset.range (2 ^ n),
              1 / (2 * (2 ^ n : ℝ)) ≤ 1 / (((2 ^ n + j : ℕ) : ℝ) + 1) := by
            intro j hj
            rw [Finset.mem_range] at hj
            have hle : ((2 ^ n + j : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ n : ℝ) := by
              have hj_le : (j : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hj
              push_cast
              linarith
            exact one_div_le_one_div_of_le (by positivity) hle
          have hsum := Finset.sum_le_sum hterm
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat] at hsum
          have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
          have heq : (2 ^ n : ℝ) * (1 / (2 * (2 ^ n : ℝ))) = 1 / 2 := by
            field_simp [h2n]
          linarith
        have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
        rw [hn_cast]
        linarith
  intro hsum
  obtain ⟨B, hB⟩ := hsum.hasSum.tendsto_sum_nat.bddAbove_range
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
  have hmem : ∑ k ∈ Finset.range (2 ^ n), 1 / ((k : ℝ) + 1) ∈
      Set.range (fun N ↦ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) := ⟨2 ^ n, rfl⟩
  have hle := hB hmem
  have hd := hdyadic n
  linarith

/-- Sublinear $\mathcal{O}(1/t)$ convergence rate: when $\mathbf{p}^{\star\star} \in \mathcal{P}^2$,
there exists a market-dependent step-size constant $d_\eta > 0$ such that for any initial vectors
$\mathbf{p}^0, \mathbf{r}^0 \in \mathcal{P}^2$ under $\eta^t = d_\eta / (t + 1)$, there exist
$d_p, d_r > 0$ such that for every $t \ge 1$,
$$\|\mathbf{p}^{\star\star} - \mathbf{p}^t\|_2^2 \le \frac{d_p}{t}
  \quad\text{and}\quad
  \|\mathbf{p}^{\star\star} - \mathbf{r}^t\|_2^2 \le \frac{d_r}{t}.$$ -/
theorem exists_sublinear_convergence_rate (hsne : m.sne ∈ m.priceBox) :
    ∃ d_eta > 0, ∀ {p0 r0 : PriceVec}, p0 ∈ m.priceBox → r0 ∈ m.priceBox →
      ∃ (d_p d_r : ℝ), 0 < d_p ∧ 0 < d_r ∧
        ∀ t ≥ 1,
          ‖m.sne - m.opgaPrice (fun s ↦ d_eta / ((s : ℝ) + 1)) p0 r0 t‖ ^ 2 ≤
            d_p / (t : ℝ) ∧
          ‖m.sne - m.opgaRef (fun s ↦ d_eta / ((s : ℝ) + 1)) p0 r0 t‖ ^ 2 ≤
            d_r / (t : ℝ) := by
  obtain ⟨gamma, hgamma, U, hU_open, hsne_U, hU_low⟩ := m.exists_lyapH_quadratic_lowerBound
  let d_eta : ℝ := 2 / gamma
  have hd_eta : 0 < d_eta := div_pos zero_lt_two hgamma
  let eta : ℕ → ℝ := fun s ↦ d_eta / ((s : ℝ) + 1)
  have heta_nonneg : ∀ s, 0 ≤ eta s := fun s ↦ by
    dsimp only [eta]
    positivity
  have heta_anti : Antitone eta := fun i j hij ↦ by
    dsimp only [eta]
    exact div_le_div_of_nonneg_left hd_eta.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have heta_tendsto : Filter.Tendsto eta Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun s : ℕ ↦ (s : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  have heta_div : ¬ Summable eta := by
    intro hsum
    have hmul : Summable (fun s : ℕ ↦ (1 / d_eta) * eta s) := hsum.mul_left (1 / d_eta)
    have heq : (fun s : ℕ ↦ (1 / d_eta) * eta s) = fun s : ℕ ↦ 1 / ((s : ℝ) + 1) := by
      ext s
      dsimp only [eta]
      field_simp [hd_eta.ne']
    rw [heq] at hmul
    exact not_summable_one_div_add_one hmul
  obtain ⟨d_rp, hdrp_pos, hrp_all⟩ := m.opga_ref_sub_price_sq_le_div_sq hd_eta.le
  refine ⟨d_eta, hd_eta, fun {p0 r0} hp0 hr0 ↦ ?_⟩
  obtain ⟨hprice_lim, _⟩ := m.global_convergence_opga hsne (r0 := r0) hp0
    heta_anti heta_tendsto heta_div
  obtain ⟨T_raw, hT_raw⟩ := Filter.eventually_atTop.mp (hprice_lim (hU_open.mem_nhds hsne_U))
  let T_eps0 : ℕ := max 1 T_raw
  have hT_ge1 : 1 ≤ T_eps0 := le_max_left 1 T_raw
  have hT_U : ∀ t ≥ T_eps0, m.opgaPrice eta p0 r0 t ∈ U := fun t ht ↦
    hT_raw t ((le_max_right 1 T_raw).trans ht)
  have hrp_rate := hrp_all hp0 hr0
  have hC1 : 0 < m.lyapHQuadCoeff := m.lyapHQuadCoeff_pos
  have hK : 0 < m.rateK gamma := m.rateK_pos hgamma
  let C_3 : ℝ := m.lyapHQuadCoeff * d_eta ^ 2 + d_eta * m.rateK gamma * d_rp / (T_eps0 : ℝ)
  have hC3_pos : 0 < C_3 := by positivity
  let d_p : ℝ := max C_3 (2 * (T_eps0 : ℝ) * (m.pMax - m.pMin) ^ 2)
  have hdp_pos : 0 < d_p := lt_of_lt_of_le hC3_pos (le_max_left _ _)
  have hdp_C3 : C_3 ≤ d_p := le_max_left _ _
  have hdp_box : 2 * (T_eps0 : ℝ) * (m.pMax - m.pMin) ^ 2 ≤ d_p := le_max_right _ _
  have hp_small : ∀ t : ℕ, 1 ≤ t → t ≤ T_eps0 →
      ‖m.sne - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤ d_p / (t : ℝ) := by
    intro t ht1 htT
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [le_div_iff₀ ht_pos]
    have hdiam := m.priceVec_sub_norm_sq_le_of_mem_priceBox
      hsne (m.opgaPrice_mem_priceBox eta (r0 := r0) hp0 t)
    have ht_le : (t : ℝ) ≤ (T_eps0 : ℝ) := Nat.cast_le.mpr htT
    calc
      ‖m.sne - m.opgaPrice eta p0 r0 t‖ ^ 2 * (t : ℝ)
          ≤ (2 * (m.pMax - m.pMin) ^ 2) * (T_eps0 : ℝ) :=
            mul_le_mul hdiam ht_le (by positivity) (by positivity)
      _ = 2 * (T_eps0 : ℝ) * (m.pMax - m.pMin) ^ 2 := by ring
      _ ≤ d_p := hdp_box
  have hp_large : ∀ k : ℕ,
      ‖m.sne - m.opgaPrice eta p0 r0 (T_eps0 + k)‖ ^ 2 ≤
        d_p / ((T_eps0 + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
        simpa using hp_small T_eps0 hT_ge1 le_rfl
    | succ k ih =>
        set s := T_eps0 + k
        have hsucc : T_eps0 + (k + 1) = s + 1 := by omega
        rw [hsucc, opgaPrice_succ]
        have hs_ge_T : T_eps0 ≤ s := Nat.le_add_right T_eps0 k
        have hs_ge1 : 1 ≤ s := hT_ge1.trans hs_ge_T
        have hp_box : m.opgaPrice eta p0 r0 s ∈ m.priceBox :=
          m.opgaPrice_mem_priceBox eta (r0 := r0) hp0 s
        have hstep := m.opga_lyapH_quadratic_step_bound hsne hgamma (heta_nonneg s) hp_box
          (r := m.opgaRef eta p0 r0 s) (hU_low _ (hT_U s hs_ge_T))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
        have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        have h1m_eq : 1 - eta s * gamma = ((s : ℝ) - 1) / ((s : ℝ) + 1) := by
          dsimp only [eta, d_eta]
          field_simp [hgamma.ne', hs1_pos.ne']
          ring
        have h1m_nonneg : 0 ≤ ((s : ℝ) - 1) / ((s : ℝ) + 1) := by
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
          exact div_nonneg (sub_nonneg.mpr hs1) hs1_pos.le
        have hterm1 : (1 - eta s * gamma) * ‖m.sne - m.opgaPrice eta p0 r0 s‖ ^ 2 ≤
            (((s : ℝ) - 1) / ((s : ℝ) + 1)) * (d_p / (s : ℝ)) := by
          rw [h1m_eq]
          exact mul_le_mul_of_nonneg_left ih h1m_nonneg
        have hterm2 : eta s ^ 2 * m.lyapHQuadCoeff ≤
            (m.lyapHQuadCoeff * d_eta ^ 2) / ((s : ℝ) * ((s : ℝ) + 1)) := by
          have heq : eta s ^ 2 * m.lyapHQuadCoeff =
              (m.lyapHQuadCoeff * d_eta ^ 2) / ((s : ℝ) + 1) ^ 2 := by
            dsimp only [eta]
            rw [div_pow]
            ring
          rw [heq]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have hterm3 : eta s * m.rateK gamma *
            ‖m.opgaRef eta p0 r0 s - m.opgaPrice eta p0 r0 s‖ ^ 2 ≤
            (d_eta * m.rateK gamma * d_rp / (T_eps0 : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1)) := by
          have hrp := hrp_rate s hs_ge1
          have h1 : eta s * m.rateK gamma *
              ‖m.opgaRef eta p0 r0 s - m.opgaPrice eta p0 r0 s‖ ^ 2 ≤
              (d_eta / ((s : ℝ) + 1)) * m.rateK gamma * (d_rp / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hrp (mul_nonneg (heta_nonneg s) hK.le)
          have heq1 : (d_eta / ((s : ℝ) + 1)) * m.rateK gamma * (d_rp / (s : ℝ) ^ 2) =
              ((d_eta * m.rateK gamma * d_rp) / (s : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1)) := by
            field_simp [hs_pos.ne', hs1_pos.ne']
          have hT_pos : (0 : ℝ) < (T_eps0 : ℝ) := by positivity
          have hT_le_s : (T_eps0 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_ge_T
          have hdiv_le : (d_eta * m.rateK gamma * d_rp) / (s : ℝ) ≤
              (d_eta * m.rateK gamma * d_rp) / (T_eps0 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hT_pos hT_le_s
          have h2 : ((d_eta * m.rateK gamma * d_rp) / (s : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1)) ≤
              (d_eta * m.rateK gamma * d_rp / (T_eps0 : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hdiv_le (by positivity)
          linarith
        have hsum_step :
            (((s : ℝ) - 1) / ((s : ℝ) + 1)) * (d_p / (s : ℝ)) +
              (m.lyapHQuadCoeff * d_eta ^ 2) / ((s : ℝ) * ((s : ℝ) + 1)) +
              (d_eta * m.rateK gamma * d_rp / (T_eps0 : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1)) ≤
            d_p / ((s + 1 : ℕ) : ℝ) := by
          have hs1_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
          rw [hs1_cast]
          have hcomb :
              (((s : ℝ) - 1) / ((s : ℝ) + 1)) * (d_p / (s : ℝ)) +
                (m.lyapHQuadCoeff * d_eta ^ 2) / ((s : ℝ) * ((s : ℝ) + 1)) +
                (d_eta * m.rateK gamma * d_rp / (T_eps0 : ℝ)) / ((s : ℝ) * ((s : ℝ) + 1)) =
              (((s : ℝ) - 1) * d_p + C_3) / ((s : ℝ) * ((s : ℝ) + 1)) := by
            dsimp only [C_3]
            field_simp [hs_pos.ne', hs1_pos.ne']
            ring
          rw [hcomb, div_le_div_iff₀ (by positivity) hs1_pos]
          have hnum : ((s : ℝ) - 1) * d_p + C_3 ≤ (s : ℝ) * d_p := by linarith [hdp_C3]
          calc
            (((s : ℝ) - 1) * d_p + C_3) * ((s : ℝ) + 1)
                ≤ ((s : ℝ) * d_p) * ((s : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right hnum hs1_pos.le
            _ = d_p * ((s : ℝ) * ((s : ℝ) + 1)) := by ring
        linarith
  have hp_rate : ∀ t ≥ 1, ‖m.sne - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤ d_p / (t : ℝ) := by
    intro t ht1
    rcases le_or_gt t T_eps0 with htT | htT
    · exact hp_small t ht1 htT
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htT.le
      exact hp_large k
  let d_r : ℝ := 2 * d_p + 2 * d_rp
  have hdr_pos : 0 < d_r := by positivity
  refine ⟨d_p, d_r, hdp_pos, hdr_pos, fun t ht1 ↦ ⟨hp_rate t ht1, ?_⟩⟩
  have htri : ‖m.sne - m.opgaRef eta p0 r0 t‖ ≤
      ‖m.sne - m.opgaPrice eta p0 r0 t‖ +
        ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ := by
    have heq : m.sne - m.opgaRef eta p0 r0 t =
        (m.sne - m.opgaPrice eta p0 r0 t) -
          (m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t) := by abel
    rw [heq]
    exact norm_sub_le _ _
  have hsq_tri : ‖m.sne - m.opgaRef eta p0 r0 t‖ ^ 2 ≤
      2 * ‖m.sne - m.opgaPrice eta p0 r0 t‖ ^ 2 +
        2 * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ^ 2 := by
    have h1 : ‖m.sne - m.opgaRef eta p0 r0 t‖ ^ 2 ≤
        (‖m.sne - m.opgaPrice eta p0 r0 t‖ +
          ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖m.sne - m.opgaPrice eta p0 r0 t‖ -
      ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖)]
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hrp_le_t : d_rp / (t : ℝ) ^ 2 ≤ d_rp / (t : ℝ) :=
    div_le_div_of_nonneg_left hdrp_pos.le ht_pos (by nlinarith)
  have hp_t : ‖m.sne - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤ d_p / (t : ℝ) := hp_rate t ht1
  have hrp_t : ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤ d_rp / (t : ℝ) ^ 2 :=
    hrp_rate t ht1
  change ‖m.sne - m.opgaRef eta p0 r0 t‖ ^ 2 ≤ d_r / (t : ℝ)
  have hd_r_eq : d_r / (t : ℝ) = 2 * (d_p / (t : ℝ)) + 2 * (d_rp / (t : ℝ)) := by
    dsimp only [d_r]
    ring
  rw [hd_r_eq]
  linarith

end Theorem42

end DuopolyMarket

end Papers.arxiv_2305_17567
