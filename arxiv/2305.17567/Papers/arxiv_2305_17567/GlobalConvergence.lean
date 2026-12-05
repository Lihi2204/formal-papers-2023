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

public import Papers.arxiv_2305_17567.GlobalConvergencePart1

/-!
# Global Convergence of OPGA (Theorem 4.1 & Remark 4.1)

This module formalizes **Part 2** of the proof of
**Theorem 4.1**,
combines Part 1 and Part 2 to establish global convergence of both the OPGA price path
$\{\mathbf{p}^t\}_{t \ge 0}$ and reference price path $\{\mathbf{r}^t\}_{t \ge 0}$ to the unique
stationary Nash equilibrium $\mathbf{p}^{\star\star}$, and proves the constant step-size
neighborhood-capture and forward-invariance property in **Remark 4.1**
of Guo, Ying, Lavaei, and Shen (`arXiv:2305.17567v1`, `sec/4_convergence.tex:5-60`,
`appendix/appendix_C.tex:323-395`).

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.opga_lyapH_step_bound_raw`:
  One-step quadratic Lyapunov inequality
  retaining the $\ell_1$-weighted coordinate error term.
- `Papers.arxiv_2305_17567.DuopolyMarket.opga_lyapH_step_bound`:
  Box-bounded one-step $\mathcal{H}$-Lyapunov descent inequality.
- `Papers.arxiv_2305_17567.DuopolyMarket.opga_ball_invariant_of_small_step`:
  Forward invariance of
  $N^2_{\epsilon_0} = \{\mathbf{p} \mid \|\mathbf{p} - \mathbf{p}^{\star\star}\|_2 < \epsilon_0\}$
  under small step-sizes and small reference-price tracking error (**Part 2**,
  `appendix/appendix_C.tex:323-395`).
- `Papers.arxiv_2305_17567.DuopolyMarket.global_convergence_opga`:
  **Theorem 4.1**: global convergence of OPGA prices and
  reference prices to the unique SNE under diminishing step-sizes.
- `Papers.arxiv_2305_17567.DuopolyMarket.exists_const_step_neighborhood_invariance`:
  **Remark 4.1**: eventual capture and invariance in $N^2_\epsilon$
  under sufficiently small constant step-sizes $\eta^t \equiv \eta_0$.

## Source correspondence

- Section 4 (`sec/4_convergence.tex:5-31, 55-60`): Theorem 4.1 and Remark 4.1.
- Appendix C (`appendix/appendix_C.tex:323-395`): Proof of Part 2.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section Part2LocalDescent

variable (m : DuopolyMarket)

/-- Quadratic step-size coefficient $C_1 := M_G^2 \sum_{i \in \{H, L\}} (b_i + c_i)^2$. -/
noncomputable def lyapHQuadCoeff : ℝ :=
  m.mgBound ^ 2 * ((m.b .H + m.c .H) ^ 2 + (m.b .L + m.c .L) ^ 2)

/-- Definitional equality for `lyapHQuadCoeff`. -/
theorem lyapHQuadCoeff_def :
    m.lyapHQuadCoeff = m.mgBound ^ 2 * ((m.b .H + m.c .H) ^ 2 + (m.b .L + m.c .L) ^ 2) := by
  rfl

/-- Strict positivity of `lyapHQuadCoeff`. -/
theorem lyapHQuadCoeff_pos : 0 < m.lyapHQuadCoeff := by
  rw [lyapHQuadCoeff_def]
  have hmg := m.mgBound_pos
  have hH := m.beta_pos .H
  have hL := m.beta_pos .L
  positivity

/-- Reference-error coefficient
$C_2 := 2 l_r (\overline{p} - \underline{p}) \sum_{i \in \{H, L\}} (b_i + c_i)$. -/
noncomputable def lyapHRefCoeff : ℝ :=
  2 * m.lrConst * (m.pMax - m.pMin) * ((m.b .H + m.c .H) + (m.b .L + m.c .L))

/-- Definitional equality for `lyapHRefCoeff`. -/
theorem lyapHRefCoeff_def :
    m.lyapHRefCoeff =
      2 * m.lrConst * (m.pMax - m.pMin) * ((m.b .H + m.c .H) + (m.b .L + m.c .L)) := by
  rfl

/-- Non-negativity of `lyapHRefCoeff`. -/
theorem lyapHRefCoeff_nonneg : 0 ≤ m.lyapHRefCoeff := by
  rw [lyapHRefCoeff_def]
  have hlr := m.lrConst_pos
  have hp : 0 ≤ m.pMax - m.pMin := sub_nonneg.mpr m.hp
  have hH := m.beta_pos .H
  have hL := m.beta_pos .L
  positivity

/-- Coordinatewise squared-distance step inequality:
$$|p_i^{\star\star} - p_i^+|^2 \le |p_i^{\star\star} - p_i|^2
  - 2 \eta (b_i + c_i) G_i(\mathbf{p}, \mathbf{p}) (p_i^{\star\star} - p_i)
  + (\eta M_G (b_i + c_i))^2
  + 2 \eta (b_i + c_i) |p_i^{\star\star} - p_i| l_r \|\mathbf{r} - \mathbf{p}\|_2.$$ -/
theorem coord_opgaNextPrice_sq_sub_le (hsne : m.sne ∈ m.priceBox) (i : Firm)
    {eta : ℝ} (heta : 0 ≤ eta) {p r : PriceVec} (hp : p ∈ m.priceBox) :
    (m.sne i - m.opgaNextPrice eta p r i) ^ 2 ≤
      (m.sne i - p i) ^ 2 -
        2 * eta * (m.b i + m.c i) * m.scaledGrad i p p * (m.sne i - p i) +
        eta ^ 2 * m.mgBound ^ 2 * (m.b i + m.c i) ^ 2 +
        2 * eta * m.lrConst * ‖r - p‖ * ((m.b i + m.c i) * |m.sne i - p i|) := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  set z : ℝ := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)
  have hproj : |m.sne i - m.opgaNextPrice eta p r i| ≤ |m.sne i - z| := by
    rw [opgaNextPrice_apply, abs_sub_comm (m.sne i), abs_sub_comm (m.sne i)]
    exact m.abs_projPrice_sub_le_of_mem (hsne i)
  have hsq : (m.sne i - m.opgaNextPrice eta p r i) ^ 2 ≤ (m.sne i - z) ^ 2 := by
    have h1 := sq_le_sq.mpr (hproj.trans_eq (abs_abs _).symm)
    simpa [sq_abs] using h1
  have hexp : (m.sne i - z) ^ 2 =
      (m.sne i - p i) ^ 2 -
        2 * eta * (m.b i + m.c i) * m.scaledGrad i p p * (m.sne i - p i) +
        (eta * (m.b i + m.c i) * m.scaledGrad i p r) ^ 2 +
        2 * eta * (m.b i + m.c i) * (m.scaledGrad i p p - m.scaledGrad i p r) *
          (m.sne i - p i) := by
    simp only [z]
    ring
  have hgrad_sq : (eta * (m.b i + m.c i) * m.scaledGrad i p r) ^ 2 ≤
      eta ^ 2 * m.mgBound ^ 2 * (m.b i + m.c i) ^ 2 := by
    have hg := m.abs_scaledGrad_le_mgBound i hp r
    have hg2 : m.scaledGrad i p r ^ 2 ≤ m.mgBound ^ 2 := by
      have h1 := sq_le_sq.mpr (hg.trans_eq (abs_of_pos m.mgBound_pos).symm)
      simpa [sq_abs] using h1
    have hcoeff : 0 ≤ eta ^ 2 * (m.b i + m.c i) ^ 2 := by positivity
    calc
      (eta * (m.b i + m.c i) * m.scaledGrad i p r) ^ 2
          = eta ^ 2 * (m.b i + m.c i) ^ 2 * m.scaledGrad i p r ^ 2 := by ring
      _ ≤ eta ^ 2 * (m.b i + m.c i) ^ 2 * m.mgBound ^ 2 :=
            mul_le_mul_of_nonneg_left hg2 hcoeff
      _ = eta ^ 2 * m.mgBound ^ 2 * (m.b i + m.c i) ^ 2 := by ring
  have hcross : 2 * eta * (m.b i + m.c i) * (m.scaledGrad i p p - m.scaledGrad i p r) *
      (m.sne i - p i) ≤
      2 * eta * m.lrConst * ‖r - p‖ * ((m.b i + m.c i) * |m.sne i - p i|) := by
    have hlip : m.scaledGrad i p p - m.scaledGrad i p r ≤ m.lrConst * ‖r - p‖ := by
      have h1 := (abs_le.mp (m.abs_scaledGrad_sub_scaledGrad_ref_le i p p r)).2
      rwa [norm_sub_rev] at h1
    have hcoeff : 0 ≤ 2 * eta * (m.b i + m.c i) := by positivity
    calc
      2 * eta * (m.b i + m.c i) * (m.scaledGrad i p p - m.scaledGrad i p r) *
          (m.sne i - p i)
          ≤ |2 * eta * (m.b i + m.c i) * (m.scaledGrad i p p - m.scaledGrad i p r) *
              (m.sne i - p i)| := le_abs_self _
      _ = (2 * eta * (m.b i + m.c i)) * |m.scaledGrad i p p - m.scaledGrad i p r| *
            |m.sne i - p i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hcoeff]
      _ ≤ (2 * eta * (m.b i + m.c i)) * (m.lrConst * ‖r - p‖) *
            |m.sne i - p i| := by
            have hlip_abs : |m.scaledGrad i p p - m.scaledGrad i p r| ≤ m.lrConst * ‖r - p‖ := by
              have h1 := m.abs_scaledGrad_sub_scaledGrad_ref_le i p p r
              rwa [norm_sub_rev] at h1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlip_abs hcoeff) (abs_nonneg _)
      _ = 2 * eta * m.lrConst * ‖r - p‖ * ((m.b i + m.c i) * |m.sne i - p i|) := by ring
  linarith

/-- Raw one-step quadratic Lyapunov inequality retaining the coordinate error term
$|p_i^{\star\star} - p_i|$. -/
theorem opga_lyapH_step_bound_raw (hsne : m.sne ∈ m.priceBox)
    {eta : ℝ} (heta : 0 ≤ eta) {p r : PriceVec} (hp : p ∈ m.priceBox) :
    ‖m.sne - m.opgaNextPrice eta p r‖ ^ 2 ≤
      ‖m.sne - p‖ ^ 2 - 2 * eta * m.lyapH p + eta ^ 2 * m.lyapHQuadCoeff +
        2 * eta * m.lrConst * ‖r - p‖ *
          ((m.b .H + m.c .H) * |m.sne .H - p .H| +
            (m.b .L + m.c .L) * |m.sne .L - p .L|) := by
  have cH := m.coord_opgaNextPrice_sq_sub_le hsne .H heta hp (r := r)
  have cL := m.coord_opgaNextPrice_sq_sub_le hsne .L heta hp (r := r)
  rw [priceVec_sub_norm_sq, priceVec_sub_norm_sq, lyapH_def, lyapHQuadCoeff_def]
  linarith

/-- Box-bounded one-step quadratic Lyapunov inequality:
$$\|\mathbf{p}^{\star\star} - \mathbf{p}^+\|_2^2 \le \|\mathbf{p}^{\star\star} - \mathbf{p}\|_2^2
  - \eta \big(2 \mathcal{H}(\mathbf{p}) - \eta C_1 - C_2 \|\mathbf{r} - \mathbf{p}\|_2\big).$$ -/
theorem opga_lyapH_step_bound (hsne : m.sne ∈ m.priceBox)
    {eta : ℝ} (heta : 0 ≤ eta) {p r : PriceVec} (hp : p ∈ m.priceBox) :
    ‖m.sne - m.opgaNextPrice eta p r‖ ^ 2 ≤
      ‖m.sne - p‖ ^ 2 -
        eta * (2 * m.lyapH p - eta * m.lyapHQuadCoeff - m.lyapHRefCoeff * ‖r - p‖) := by
  have hraw := m.opga_lyapH_step_bound_raw hsne heta hp (r := r)
  have hbox_diff : ∀ i : Firm, |m.sne i - p i| ≤ m.pMax - m.pMin := by
    intro i
    have hs := hsne i
    have hp_i := hp i
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hp_i.1, hp_i.2]
  have hβH : 0 ≤ m.b .H + m.c .H := (m.beta_pos .H).le
  have hβL : 0 ≤ m.b .L + m.c .L := (m.beta_pos .L).le
  have hsum_le :
      (m.b .H + m.c .H) * |m.sne .H - p .H| +
        (m.b .L + m.c .L) * |m.sne .L - p .L| ≤
      (m.pMax - m.pMin) * ((m.b .H + m.c .H) + (m.b .L + m.c .L)) := by
    nlinarith [hbox_diff .H, hbox_diff .L]
  have hcoeff : 0 ≤ 2 * eta * m.lrConst * ‖r - p‖ := by
    have := m.lrConst_pos
    positivity
  have hmul :
      2 * eta * m.lrConst * ‖r - p‖ *
        ((m.b .H + m.c .H) * |m.sne .H - p .H| +
          (m.b .L + m.c .L) * |m.sne .L - p .L|) ≤
      eta * (m.lyapHRefCoeff * ‖r - p‖) := by
    calc
      2 * eta * m.lrConst * ‖r - p‖ *
          ((m.b .H + m.c .H) * |m.sne .H - p .H| +
            (m.b .L + m.c .L) * |m.sne .L - p .L|)
          ≤ 2 * eta * m.lrConst * ‖r - p‖ *
              ((m.pMax - m.pMin) * ((m.b .H + m.c .H) + (m.b .L + m.c .L))) :=
            mul_le_mul_of_nonneg_left hsum_le hcoeff
      _ = eta * (m.lyapHRefCoeff * ‖r - p‖) := by
            rw [lyapHRefCoeff_def]
            ring
  linarith

/-- Local forward invariance of $N^2_{\epsilon_0} = \{\mathbf{p} \mid
\|\mathbf{p} - \mathbf{p}^{\star\star}\|_2 < \epsilon_0\}$: if
$\mathcal{H}(\mathbf{p}) \ge \gamma \|\mathbf{p} - \mathbf{p}^{\star\star}\|_2^2$ on
$B(\mathbf{p}^{\star\star}, \epsilon_0)$, and for all $t \ge T_{\mathrm{inv}}$ the step-sizes
$\eta^t \in [0, \eta_{\max}]$ and tracking errors $\|\mathbf{r}^t - \mathbf{p}^t\|_2 \le r_{\max}$
satisfy
$$\eta_{\max} (\eta_{\max} C_1 + C_2 r_{\max}) \le \frac{\epsilon_0^2}{4}
  \quad\text{and}\quad
  \eta_{\max} C_1 + C_2 r_{\max} \le \frac{\gamma \epsilon_0^2}{2},$$
then $\|\mathbf{p}^{T_{\mathrm{inv}}} - \mathbf{p}^{\star\star}\|_2 < \epsilon_0$ implies
$\|\mathbf{p}^t - \mathbf{p}^{\star\star}\|_2 < \epsilon_0$ for all $t \ge T_{\mathrm{inv}}$. -/
theorem opga_ball_invariant_of_small_step (hsne : m.sne ∈ m.priceBox)
    {gamma eps0 eta_max r_max : ℝ} (hgamma : 0 < gamma) (heps0 : 0 < eps0)
    (hquad_low : ∀ p ∈ Metric.ball m.sne eps0,
      gamma * ‖p - m.sne‖ ^ 2 ≤ m.lyapH p)
    (hcond1 : eta_max * (eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max) ≤ eps0 ^ 2 / 4)
    (hcond2 : eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max ≤ gamma * eps0 ^ 2 / 2)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (heta_nonneg : ∀ t, 0 ≤ eta t) (T_inv : ℕ)
    (htail : ∀ t ≥ T_inv, eta t ≤ eta_max ∧
      ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ r_max)
    (hinit : ‖m.opgaPrice eta p0 r0 T_inv - m.sne‖ < eps0) :
    ∀ t ≥ T_inv, ‖m.opgaPrice eta p0 r0 t - m.sne‖ < eps0 := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
      have hk := ih (Nat.le_add_right T_inv k)
      set s := T_inv + k
      have hs_ge : T_inv ≤ s := Nat.le_add_right T_inv k
      have hsucc : T_inv + (k + 1) = s + 1 := by omega
      rw [hsucc, opgaPrice_succ]
      set p := m.opgaPrice eta p0 r0 s
      set r := m.opgaRef eta p0 r0 s
      have hp_box : p ∈ m.priceBox := m.opgaPrice_mem_priceBox eta (r0 := r0) hp0 s
      have hp_ball : p ∈ Metric.ball m.sne eps0 := by
        rwa [Metric.mem_ball, dist_eq_norm]
      have hH_ge : gamma * ‖p - m.sne‖ ^ 2 ≤ m.lyapH p := hquad_low p hp_ball
      have hH_nonneg : 0 ≤ m.lyapH p := by
        have : 0 ≤ gamma * ‖p - m.sne‖ ^ 2 := by positivity
        linarith
      have hstep := m.opga_lyapH_step_bound hsne (heta_nonneg s) hp_box (r := r)
      have hnorm_symm : ‖m.sne - p‖ = ‖p - m.sne‖ := norm_sub_rev _ _
      have hnorm_next_symm :
          ‖m.opgaNextPrice (eta s) p r - m.sne‖ =
            ‖m.sne - m.opgaNextPrice (eta s) p r‖ := norm_sub_rev _ _
      have herr_le : eta s * m.lyapHQuadCoeff + m.lyapHRefCoeff * ‖r - p‖ ≤
          eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max := by
        have h1 : eta s * m.lyapHQuadCoeff ≤ eta_max * m.lyapHQuadCoeff :=
          mul_le_mul_of_nonneg_right (htail s hs_ge).1 m.lyapHQuadCoeff_pos.le
        have h2 : m.lyapHRefCoeff * ‖r - p‖ ≤ m.lyapHRefCoeff * r_max :=
          mul_le_mul_of_nonneg_left (htail s hs_ge).2 m.lyapHRefCoeff_nonneg
        linarith
      have herr_nonneg : 0 ≤ eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max := by
        have h1 : 0 ≤ eta s * m.lyapHQuadCoeff :=
          mul_nonneg (heta_nonneg s) m.lyapHQuadCoeff_pos.le
        have h2 : 0 ≤ m.lyapHRefCoeff * ‖r - p‖ :=
          mul_nonneg m.lyapHRefCoeff_nonneg (norm_nonneg _)
        linarith
      have hnext_sq_lt : ‖m.opgaNextPrice (eta s) p r - m.sne‖ ^ 2 < eps0 ^ 2 := by
        rw [hnorm_next_symm]
        rcases lt_or_ge ‖p - m.sne‖ (eps0 / 2) with hhalf | hhalf
        · have hsq_half : ‖m.sne - p‖ ^ 2 < eps0 ^ 2 / 4 := by
            rw [hnorm_symm]
            nlinarith [norm_nonneg (p - m.sne)]
          have hprod_le :
              eta s * (eta s * m.lyapHQuadCoeff + m.lyapHRefCoeff * ‖r - p‖) ≤
                eta_max * (eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max) :=
            mul_le_mul (htail s hs_ge).1 herr_le
              (add_nonneg (mul_nonneg (heta_nonneg s) m.lyapHQuadCoeff_pos.le)
                (mul_nonneg m.lyapHRefCoeff_nonneg (norm_nonneg _)))
              (le_trans (heta_nonneg s) (htail s hs_ge).1)
          have h2H : 0 ≤ eta s * (2 * m.lyapH p) := by
            have := heta_nonneg s
            positivity
          nlinarith [sq_pos_of_pos heps0]
        · have hsq_half : eps0 ^ 2 / 4 ≤ ‖p - m.sne‖ ^ 2 := by nlinarith
          have h2H_ge : eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max ≤
              2 * m.lyapH p := by nlinarith
          have hdesc_nonneg :
              0 ≤ eta s * (2 * m.lyapH p - eta s * m.lyapHQuadCoeff -
                m.lyapHRefCoeff * ‖r - p‖) :=
            mul_nonneg (heta_nonneg s) (by linarith)
          have hsq_lt : ‖m.sne - p‖ ^ 2 < eps0 ^ 2 := by
            rw [hnorm_symm]
            nlinarith [norm_nonneg (p - m.sne)]
          linarith
      nlinarith [norm_nonneg (m.opgaNextPrice (eta s) p r - m.sne),
        sq_nonneg (‖m.opgaNextPrice (eta s) p r - m.sne‖ - eps0)]

end Part2LocalDescent

section MainTheorems

variable (m : DuopolyMarket)

/-- Global convergence of OPGA: when $\mathbf{p}^{\star\star} \in \mathcal{P}^2$,
$\mathbf{p}^0 \in \mathcal{P}^2$, and the step-sizes $\{\eta^t\}_{t \ge 0}$ are non-increasing
and satisfy $\lim_{t \to \infty} \eta^t = 0$ and $\sum_{t=0}^{\infty} \eta^t = \infty$, both the
OPGA price path $\{\mathbf{p}^t\}_{t \ge 0}$ and the reference price path
$\{\mathbf{r}^t\}_{t \ge 0}$ converge to $\mathbf{p}^{\star\star}$. -/
theorem global_convergence_opga (hsne : m.sne ∈ m.priceBox)
    {eta : ℕ → ℝ} {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (heta_anti : Antitone eta)
    (heta_tendsto : Filter.Tendsto eta Filter.atTop (nhds 0)) (heta_div : ¬ Summable eta) :
    Filter.Tendsto (m.opgaPrice eta p0 r0) Filter.atTop (nhds m.sne) ∧
      Filter.Tendsto (m.opgaRef eta p0 r0) Filter.atTop (nhds m.sne) := by
  have heta_nonneg : ∀ t, 0 ≤ eta t := fun t ↦
    le_of_tendsto heta_tendsto (Filter.eventually_atTop.mpr ⟨t, fun _ hs ↦ heta_anti hs⟩)
  obtain ⟨gamma, hgamma, U, hU_open, hsne_U, hU_low⟩ := m.exists_lyapH_quadratic_lowerBound
  obtain ⟨r_U, hr_U_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open m.sne hsne_U
  have hprice_tendsto :
      Filter.Tendsto (m.opgaPrice eta p0 r0) Filter.atTop (nhds m.sne) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    let eps' : ℝ := min eps r_U
    have heps' : 0 < eps' := lt_min heps hr_U_pos
    have hball_sub : Metric.ball m.sne eps' ⊆ U :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball_U
    have hC1 : 0 < m.lyapHQuadCoeff := m.lyapHQuadCoeff_pos
    have hC2_nn : 0 ≤ m.lyapHRefCoeff := m.lyapHRefCoeff_nonneg
    let B_err : ℝ := min (eps' ^ 2 / 4) (gamma * eps' ^ 2 / 2)
    have hB_err : 0 < B_err := lt_min (by positivity) (by positivity)
    let eta_max : ℝ := min 1 (B_err / (2 * m.lyapHQuadCoeff))
    have heta_max : 0 < eta_max := lt_min zero_lt_one (by positivity)
    let r_max : ℝ := B_err / (2 * (m.lyapHRefCoeff + 1))
    have hr_max : 0 < r_max := by positivity
    have hsum_bound : eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max ≤ B_err := by
      have h1 : eta_max * m.lyapHQuadCoeff ≤ B_err / 2 := by
        have hle : eta_max ≤ B_err / (2 * m.lyapHQuadCoeff) := min_le_right _ _
        calc
          eta_max * m.lyapHQuadCoeff ≤ (B_err / (2 * m.lyapHQuadCoeff)) * m.lyapHQuadCoeff :=
            mul_le_mul_of_nonneg_right hle hC1.le
          _ = B_err / 2 := by field_simp [hC1.ne']
      have h2 : m.lyapHRefCoeff * r_max ≤ B_err / 2 := by
        have hle : m.lyapHRefCoeff ≤ m.lyapHRefCoeff + 1 := le_add_of_nonneg_right zero_le_one
        calc
          m.lyapHRefCoeff * r_max ≤ (m.lyapHRefCoeff + 1) * r_max :=
            mul_le_mul_of_nonneg_right hle hr_max.le
          _ = B_err / 2 := by
            dsimp only [r_max]
            have hpos : m.lyapHRefCoeff + 1 ≠ 0 := by linarith
            field_simp [hpos]
      linarith
    have hcond1 :
        eta_max * (eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max) ≤ eps' ^ 2 / 4 := by
      have h1 : eta_max * (eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max) ≤
          1 * B_err :=
        mul_le_mul (min_le_left _ _) hsum_bound (by positivity) zero_le_one
      linarith [min_le_left (eps' ^ 2 / 4) (gamma * eps' ^ 2 / 2)]
    have hcond2 :
        eta_max * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max ≤ gamma * eps' ^ 2 / 2 :=
      hsum_bound.trans (min_le_right _ _)
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (heta_tendsto (Iic_mem_nhds heta_max))
    have hrp_tendsto : Filter.Tendsto
        (fun t ↦ ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖) Filter.atTop (nhds 0) := by
      simpa using (m.tendsto_refPrice_sub_price_zero eta p0 r0 hp0 heta_tendsto).norm
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hrp_tendsto (Iic_mem_nhds hr_max))
    let B_w : ℝ := max (m.b .H + m.c .H) (m.b .L + m.c .L)
    have hBw : 0 < B_w := lt_of_lt_of_le (m.beta_pos .H) (le_max_left _ _)
    let eps1 : ℝ := eps' / B_w
    have heps1 : 0 < eps1 := div_pos heps' hBw
    have hfreq := m.frequently_weightedL1Dist_lt hsne (r0 := r0) hp0 heta_anti
      heta_tendsto heta_div heps1
    obtain ⟨T_inv, hT_ge, hT_w⟩ := Filter.frequently_atTop.mp hfreq (max N1 N2)
    have hinit : ‖m.opgaPrice eta p0 r0 T_inv - m.sne‖ < eps' := by
      have hnorm := m.norm_le_weightedL1Dist (m.opgaPrice eta p0 r0 T_inv)
      have hmul : B_w * m.weightedL1Dist (m.opgaPrice eta p0 r0 T_inv) < B_w * eps1 :=
        mul_lt_mul_of_pos_left hT_w hBw
      have hBw_eq : B_w * eps1 = eps' := by
        dsimp only [eps1]
        field_simp [hBw.ne']
      linarith
    have hinv := m.opga_ball_invariant_of_small_step hsne hgamma heps'
      (fun p hp ↦ hU_low p (hball_sub hp)) hcond1 hcond2 hp0 heta_nonneg T_inv
      (fun s hs ↦ ⟨hN1 s ((le_max_left _ _).trans (hT_ge.trans hs)),
        hN2 s ((le_max_right _ _).trans (hT_ge.trans hs))⟩) hinit
    refine ⟨T_inv, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hinv t ht).trans_le (min_le_left _ _)
  refine ⟨hprice_tendsto, ?_⟩
  have hsub := m.tendsto_refPrice_sub_price_zero eta p0 r0 hp0 heta_tendsto
  have hsum := hsub.add hprice_tendsto
  simpa using hsum

/-- Constant step-size neighborhood capture and invariance: when
$\mathbf{p}^{\star\star} \in \mathcal{P}^2$, for any sufficiently small target radius
$\epsilon_0 > 0$, there exists a step-size threshold $\overline{\eta} > 0$ such that for every
constant step-size $\eta^t \equiv \eta_0 \in (0, \overline{\eta}]$, any initial price
$\mathbf{p}^0 \in \mathcal{P}^2$, and any initial reference price $\mathbf{r}^0$, the OPGA price
path enters $N^2_{\epsilon_0}$ in finite time and remains inside $N^2_{\epsilon_0}$ for all
subsequent periods. -/
theorem exists_const_step_neighborhood_invariance (hsne : m.sne ∈ m.priceBox) :
    ∃ eps_bar > 0, ∀ {eps0 : ℝ}, 0 < eps0 → eps0 ≤ eps_bar →
      ∃ eta_bar > 0, ∀ {eta0 : ℝ}, 0 < eta0 → eta0 ≤ eta_bar →
        ∀ {p0 r0 : PriceVec}, p0 ∈ m.priceBox →
          ∃ T_inv : ℕ, ∀ t ≥ T_inv,
            ‖m.opgaPrice (fun _ ↦ eta0) p0 r0 t - m.sne‖ < eps0 := by
  obtain ⟨gamma, hgamma, U, hU_open, hsne_U, hU_low⟩ := m.exists_lyapH_quadratic_lowerBound
  obtain ⟨r_U, hr_U_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open m.sne hsne_U
  refine ⟨r_U, hr_U_pos, fun {eps0} heps0 heps0_le ↦ ?_⟩
  have hball_sub : Metric.ball m.sne eps0 ⊆ U :=
    (Metric.ball_subset_ball heps0_le).trans hball_U
  let B_w : ℝ := max (m.b .H + m.c .H) (m.b .L + m.c .L)
  have hBw : 0 < B_w := lt_of_lt_of_le (m.beta_pos .H) (le_max_left _ _)
  let eps1 : ℝ := eps0 / B_w
  have heps1 : 0 < eps1 := div_pos heps0 hBw
  obtain ⟨delta_eta, hde_pos, delta_r, hdr_pos, hpart1⟩ := m.exists_part1_thresholds hsne heps1
  have hC1 : 0 < m.lyapHQuadCoeff := m.lyapHQuadCoeff_pos
  have hC2_nn : 0 ≤ m.lyapHRefCoeff := m.lyapHRefCoeff_nonneg
  let B_err : ℝ := min (eps0 ^ 2 / 4) (gamma * eps0 ^ 2 / 2)
  have hB_err : 0 < B_err := lt_min (by positivity) (by positivity)
  let r_max : ℝ := min delta_r (B_err / (2 * (m.lyapHRefCoeff + 1)))
  have hr_max : 0 < r_max := lt_min hdr_pos (by positivity)
  have hmg : 0 < m.mgBound := m.mgBound_pos
  let C_step : ℝ := Real.sqrt 2 * B_w * m.mgBound
  have hC_step : 0 < C_step := by positivity
  have h1ma : 0 < 1 - m.alpha := m.one_sub_alpha_pos
  let eta_bar : ℝ := min delta_eta
    (min (min 1 (B_err / (2 * m.lyapHQuadCoeff)))
      ((r_max / 2) * (1 - m.alpha) / C_step))
  have heta_bar : 0 < eta_bar :=
    lt_min hde_pos (lt_min (lt_min zero_lt_one (by positivity)) (by positivity))
  refine ⟨eta_bar, heta_bar, fun {eta0} heta0_pos heta0_le {p0 r0} hp0 ↦ ?_⟩
  let eta : ℕ → ℝ := fun _ ↦ eta0
  have heta_nonneg : ∀ t, 0 ≤ eta t := fun _ ↦ heta0_pos.le
  have heta_div : ¬ Summable eta := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hlim : Filter.Tendsto eta Filter.atTop (nhds eta0) := tendsto_const_nhds
    exact heta0_pos.ne' (tendsto_nhds_unique hlim h0)
  have hstep_norm : ∀ t : ℕ,
      ‖m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t‖ ≤ eta0 * C_step := by
    intro t
    have hp_t : m.opgaPrice eta p0 r0 t ∈ m.priceBox :=
      m.opgaPrice_mem_priceBox eta (r0 := r0) hp0 t
    have hcoord : ∀ i : Firm,
        |m.opgaPrice eta p0 r0 (t + 1) i - m.opgaPrice eta p0 r0 t i| ≤
          eta0 * B_w * m.mgBound := by
      intro i
      have heta_t : eta t = eta0 := rfl
      rw [opgaPrice_succ, opgaNextPrice_apply, heta_t]
      have hproj := m.abs_projPrice_sub_le_of_mem (hp_t i)
        (x := m.opgaPrice eta p0 r0 t i +
          eta0 * ((m.b i + m.c i) *
            m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)))
      have hadd : m.opgaPrice eta p0 r0 t i +
          eta0 * ((m.b i + m.c i) *
            m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)) -
          m.opgaPrice eta p0 r0 t i =
          eta0 * ((m.b i + m.c i) *
            m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)) := by ring
      rw [hadd, abs_mul, abs_mul, abs_of_pos heta0_pos, abs_of_pos (m.beta_pos i)] at hproj
      have hg := m.abs_scaledGrad_le_mgBound i hp_t (m.opgaRef eta p0 r0 t)
      have hb : m.b i + m.c i ≤ B_w := by
        cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hprod : (m.b i + m.c i) *
          |m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)| ≤
            B_w * m.mgBound :=
        mul_le_mul hb hg (abs_nonneg _) hBw.le
      calc
        |m.projPrice (m.opgaPrice eta p0 r0 t i +
            eta0 * ((m.b i + m.c i) *
              m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t))) -
            m.opgaPrice eta p0 r0 t i|
            ≤ eta0 * ((m.b i + m.c i) *
                |m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)|) := hproj
        _ ≤ eta0 * (B_w * m.mgBound) := mul_le_mul_of_nonneg_left hprod heta0_pos.le
        _ = eta0 * B_w * m.mgBound := by ring
    have hsq : ‖m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤
        (eta0 * C_step) ^ 2 := by
      rw [priceVec_sub_norm_sq]
      have hH := hcoord .H
      have hL := hcoord .L
      have hH2 : (m.opgaPrice eta p0 r0 (t + 1) .H - m.opgaPrice eta p0 r0 t .H) ^ 2 ≤
          (eta0 * B_w * m.mgBound) ^ 2 := by
        have h1 := sq_le_sq.mpr (hH.trans_eq (abs_of_nonneg (by positivity)).symm)
        simpa [sq_abs] using h1
      have hL2 : (m.opgaPrice eta p0 r0 (t + 1) .L - m.opgaPrice eta p0 r0 t .L) ^ 2 ≤
          (eta0 * B_w * m.mgBound) ^ 2 := by
        have h1 := sq_le_sq.mpr (hL.trans_eq (abs_of_nonneg (by positivity)).symm)
        simpa [sq_abs] using h1
      have hC_sq : (eta0 * C_step) ^ 2 = 2 * (eta0 * B_w * m.mgBound) ^ 2 := by
        dsimp only [C_step]
        calc
          (eta0 * (Real.sqrt 2 * B_w * m.mgBound)) ^ 2
              = Real.sqrt 2 ^ 2 * (eta0 * B_w * m.mgBound) ^ 2 := by ring
          _ = 2 * (eta0 * B_w * m.mgBound) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg heta0_pos.le hC_step.le)).2
  have hrec : ∀ t : ℕ, ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤
      m.alpha ^ t * ‖r0 - p0‖ + r_max / 2 := by
    intro t
    induction t with
    | zero =>
        simp only [opgaRef_zero, opgaPrice_zero, pow_zero, one_mul]
        linarith
    | succ t ih =>
        have hstep_eq : m.opgaRef eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 (t + 1) =
            m.alpha • (m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t) -
              (m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t) := by
          ext i
          rw [opgaRef_succ]
          simp only [nextRefPrice_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have htri : ‖m.opgaRef eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 (t + 1)‖ ≤
            m.alpha * ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ +
              ‖m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t‖ := by
          rw [hstep_eq]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg m.halpha_nonneg]
        have hstep_le : eta0 * C_step ≤ (r_max / 2) * (1 - m.alpha) := by
          have h1 : eta0 ≤ (r_max / 2) * (1 - m.alpha) / C_step :=
            heta0_le.trans ((min_le_right _ _).trans (min_le_right _ _))
          calc
            eta0 * C_step ≤ ((r_max / 2) * (1 - m.alpha) / C_step) * C_step :=
              mul_le_mul_of_nonneg_right h1 hC_step.le
            _ = (r_max / 2) * (1 - m.alpha) := by field_simp [hC_step.ne']
        have hmul := mul_le_mul_of_nonneg_left ih m.halpha_nonneg
        have hs := hstep_norm t
        have hpow : m.alpha * (m.alpha ^ t * ‖r0 - p0‖ + r_max / 2) +
            (r_max / 2) * (1 - m.alpha) = m.alpha ^ (t + 1) * ‖r0 - p0‖ + r_max / 2 := by
          rw [pow_succ']
          ring
        linarith
  have hpow_lim : Filter.Tendsto (fun t : ℕ ↦ m.alpha ^ t * ‖r0 - p0‖)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℕ ↦ m.alpha ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one m.halpha_nonneg m.halpha_lt
    simpa using h0.mul_const ‖r0 - p0‖
  obtain ⟨T_r, hTr⟩ := Filter.eventually_atTop.mp (hpow_lim (Iic_mem_nhds (half_pos hr_max)))
  have hr_tail : ∀ t ≥ T_r, ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖ ≤ r_max := by
    intro t ht
    have hTr_t : m.alpha ^ t * ‖r0 - p0‖ ≤ r_max / 2 := hTr t ht
    linarith [hrec t]
  have heta_de : eta0 ≤ delta_eta := heta0_le.trans (min_le_left _ _)
  obtain ⟨T_inv, hT_inv_ge, hT_w⟩ := hpart1 eta p0 r0 T_r hp0 heta_nonneg heta_div
    (fun t ht ↦ ⟨heta_de, (hr_tail t ht).trans (min_le_left _ _)⟩)
  have hinit : ‖m.opgaPrice eta p0 r0 T_inv - m.sne‖ < eps0 := by
    have hnorm := m.norm_le_weightedL1Dist (m.opgaPrice eta p0 r0 T_inv)
    have hmul : B_w * m.weightedL1Dist (m.opgaPrice eta p0 r0 T_inv) < B_w * eps1 :=
      mul_lt_mul_of_pos_left hT_w hBw
    have hBw_eq : B_w * eps1 = eps0 := by
      dsimp only [eps1]
      field_simp [hBw.ne']
    linarith
  have heta_one : eta0 ≤ 1 :=
    heta0_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have heta_C1 : eta0 ≤ B_err / (2 * m.lyapHQuadCoeff) :=
    heta0_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsum_bound : eta0 * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max ≤ B_err := by
    have h1 : eta0 * m.lyapHQuadCoeff ≤ B_err / 2 := by
      calc
        eta0 * m.lyapHQuadCoeff ≤ (B_err / (2 * m.lyapHQuadCoeff)) * m.lyapHQuadCoeff :=
          mul_le_mul_of_nonneg_right heta_C1 hC1.le
        _ = B_err / 2 := by field_simp [hC1.ne']
    have h2 : m.lyapHRefCoeff * r_max ≤ B_err / 2 := by
      have hle_c2 : m.lyapHRefCoeff ≤ m.lyapHRefCoeff + 1 := le_add_of_nonneg_right zero_le_one
      have hle_r : r_max ≤ B_err / (2 * (m.lyapHRefCoeff + 1)) := min_le_right _ _
      calc
        m.lyapHRefCoeff * r_max ≤ (m.lyapHRefCoeff + 1) * (B_err / (2 * (m.lyapHRefCoeff + 1))) :=
          mul_le_mul hle_c2 hle_r hr_max.le (by positivity)
        _ = B_err / 2 := by
          have hpos : m.lyapHRefCoeff + 1 ≠ 0 := by linarith
          field_simp [hpos]
    linarith
  have hcond1 : eta0 * (eta0 * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max) ≤ eps0 ^ 2 / 4 := by
    have h1 : eta0 * (eta0 * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max) ≤ 1 * B_err :=
      mul_le_mul heta_one hsum_bound (by positivity) zero_le_one
    linarith [min_le_left (eps0 ^ 2 / 4) (gamma * eps0 ^ 2 / 2)]
  have hcond2 : eta0 * m.lyapHQuadCoeff + m.lyapHRefCoeff * r_max ≤ gamma * eps0 ^ 2 / 2 :=
    hsum_bound.trans (min_le_right _ _)
  exact ⟨T_inv, m.opga_ball_invariant_of_small_step hsne hgamma heps0
    (fun p hp ↦ hU_low p (hball_sub hp)) hcond1 hcond2 hp0 heta_nonneg T_inv
    (fun t ht ↦ ⟨le_rfl, hr_tail t (hT_inv_ge.trans ht)⟩) hinit⟩

end MainTheorems

end DuopolyMarket

end Papers.arxiv_2305_17567
