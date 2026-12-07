module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v2),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07900.Defs

import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# LAN Ratio Cancellation, Gaussian Moment Bounds, and MLE Tightness

Formalizes the local asymptotic normality (LAN) likelihood-ratio cancellation and uniform ball
concentration (`[MORV22, Lemma 5]`), shifted Gaussian moment and tail bounds (Eqs. 16–20),
and tightness of $\Delta_{n,\theta^*} = \sqrt{n}(\hat{\theta}^{ML}_n - \theta^*)$ under `(A0)`
for Ruchira Ray, Marco Avella Medina, and Cynthia Rush, *Asymptotics for power posterior mean
estimation* (`arXiv:2310.07900v2`, Section IV-A).

## Main declarations

* `Papers.arxiv_2310_07900.scaledRatio_eq_exp_lanRemainder`: algebraic LAN cancellation identity
  for $\frac{\phi_n(h)\pi_{n,\alpha}^{LAN}(g \mid X^n)}{\pi_{n,\alpha}^{LAN}(h \mid X^n)\phi_n(g)}$.
* `Papers.arxiv_2310_07900.exists_ball_radius_tendsto_and_lrRatio_small`: `[MORV22, Lemma 5]`
  uniform smallness of $f_n^+(g, h)$ and $f_n^-(g, h)$ on growing balls $\overline{B_0(r_n)}$ with
  $r_n \to \infty$ and $r_n / \sqrt{n} \to 0$ under `(A1)` and `(A2)`.
* `Papers.arxiv_2310_07900.integral_norm_rpow_mul_scaledLimitingGaussianDensity_le`: uniform
  moment bound for $\int \|h\|_2^m \phi_n(h)\,dh$ when $\|\Delta_{n,\theta^*}\|_2 \le C$
  (Eqs. 16–19).
* `Papers.arxiv_2310_07900.tendsto_tail_integral_scaledLimitingGaussianDensity`: tail decay
  $\int_{\|h\|_2 > r_n} \|h\|_2^m \phi_n(h)\,dh \to 0$ uniformly on
  $\{\|\Delta_{n,\theta^*}\|_2 \le C\}$ as $r_n \to \infty$ (Eq. 20).
* `Papers.arxiv_2310_07900.exists_bound_eventually_measureReal_norm_gt_lt`: tightness
  $\Delta_{n,\theta^*} = O_{P_{0,n}}(1)$ derived from Assumption `(A0)`.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07900v2`, Section IV-A):

* Eqs. (10)–(12) (lines 227–233) and `[MORV22, Lemma 5]`:
  `scaledRatio_eq_exp_lanRemainder`, `exists_ball_radius_tendsto_and_lrRatio_small`.
* Eqs. (16)–(20) and `(A0)` tightness:
  `integral_norm_rpow_mul_scaledLimitingGaussianDensity_le`,
  `tendsto_tail_integral_scaledLimitingGaussianDensity`,
  `exists_bound_eventually_measureReal_norm_gt_lt`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

/-! ### 1. LAN Likelihood-Ratio Cancellation -/

section LANCancellation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_inv_smul_posDef {α : ℝ} (hα : 0 < α) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (α⁻¹ • V⁻¹)⁻¹ = α • V := by
  have hdet : IsUnit V.det := hV.det_pos.ne'.isUnit
  have hmul : (α⁻¹ • V⁻¹) * (α • V) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul,
      Matrix.nonsing_inv_mul V hdet]
  exact Matrix.inv_eq_right_inv hmul

/-- Strict positivity of `scaledLimitingGaussianDensity` when $\alpha > 0$ and $V \succ 0$. -/
lemma scaledLimitingGaussianDensity_pos {α : ℝ} (hα : 0 < α) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (h : EuclideanSpace ℝ ι) :
    0 < scaledLimitingGaussianDensity α n θHat θStar V h := by
  rw [scaledLimitingGaussianDensity_def]
  have hCov : (α⁻¹ • V⁻¹).PosDef := hV.inv.smul (inv_pos.mpr hα)
  exact multivariateGaussianPDFReal_pos hCov.det_pos _ h

private lemma scaledLimitingGaussianDensity_ratio {α : ℝ} (hα : 0 < α) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (g h : EuclideanSpace ℝ ι) :
    scaledLimitingGaussianDensity α n θHat θStar V h /
      scaledLimitingGaussianDensity α n θHat θStar V g =
    Real.exp (α *
      ((⟪h, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ -
          (1 / 2 : ℝ) * ⟪h, V.toEuclideanLin h⟫) -
        (⟪g, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ -
          (1 / 2 : ℝ) * ⟪g, V.toEuclideanLin g⟫))) := by
  set Δ := Real.sqrt (n : ℝ) • (θHat - θStar)
  have hCov : (α⁻¹ • V⁻¹).PosDef := hV.inv.smul (inv_pos.mpr hα)
  set C₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (α⁻¹ • V⁻¹).det ^ (-(1 : ℝ) / 2)
  have hC_pos : 0 < C₀ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hCov.det_pos _)
  have hnum : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal Δ (α⁻¹ • V⁻¹) x =
        C₀ * Real.exp (-⟪x - Δ, (α • V).toEuclideanLin (x - Δ)⟫ / 2) := by
    intro x
    rw [multivariateGaussianPDFReal_def, inv_inv_smul_posDef hα hV]
  rw [scaledLimitingGaussianDensity_def, hnum h, hnum g,
    mul_div_mul_left _ _ hC_pos.ne', ← Real.exp_sub]
  congr 1
  have hsym : ∀ x y : EuclideanSpace ℝ ι,
      ⟪x, V.toEuclideanLin y⟫ = ⟪y, V.toEuclideanLin x⟫ := fun x y ↦
    calc
      ⟪x, V.toEuclideanLin y⟫ = ⟪V.toEuclideanLin y, x⟫ := real_inner_comm _ _
      _ = ⟪y, V.toEuclideanLin x⟫ :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hV.isHermitian y x
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      ⟪x - Δ, (α • V).toEuclideanLin (x - Δ)⟫ =
        α * (⟪x, V.toEuclideanLin x⟫ - 2 * ⟪x, V.toEuclideanLin Δ⟫ + ⟪Δ, V.toEuclideanLin Δ⟫) := by
    intro x
    have hlin : (α • V).toEuclideanLin (x - Δ) =
        α • (V.toEuclideanLin x - V.toEuclideanLin Δ) := by
      rw [map_smul, LinearMap.smul_apply, map_sub]
    rw [hlin, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, hsym Δ x]
    set qxx : ℝ := ⟪x, V.toEuclideanLin x⟫
    set qxΔ : ℝ := ⟪x, V.toEuclideanLin Δ⟫
    set qΔΔ : ℝ := ⟪Δ, V.toEuclideanLin Δ⟫
    clear_value qxx qxΔ qΔΔ Δ C₀
    ring
  rw [hquad h, hquad g]
  set qhh : ℝ := ⟪h, V.toEuclideanLin h⟫
  set qhΔ : ℝ := ⟪h, V.toEuclideanLin Δ⟫
  set qgg : ℝ := ⟪g, V.toEuclideanLin g⟫
  set qgΔ : ℝ := ⟪g, V.toEuclideanLin Δ⟫
  set qΔΔ : ℝ := ⟪Δ, V.toEuclideanLin Δ⟫
  clear_value qhh qhΔ qgg qgΔ qΔΔ Δ C₀
  ring

private lemma likelihood_rpow_ratio_eq_exp {f : EuclideanSpace ℝ ι → ℝ}
    {θHat θStar : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} {n : ℕ}
    {g h : EuclideanSpace ℝ ι} (α : ℝ)
    (hfStar : 0 < f θStar)
    (hfg : 0 < f (θStar + (Real.sqrt n)⁻¹ • g))
    (hfh : 0 < f (θStar + (Real.sqrt n)⁻¹ • h)) :
    (f (θStar + (Real.sqrt n)⁻¹ • g)) ^ α / (f (θStar + (Real.sqrt n)⁻¹ • h)) ^ α =
      Real.exp (α *
        ((⟪g, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ -
            (1 / 2 : ℝ) * ⟪g, V.toEuclideanLin g⟫ + lanRemainder f θHat θStar V n g) -
          (⟪h, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ -
            (1 / 2 : ℝ) * ⟪h, V.toEuclideanLin h⟫ + lanRemainder f θHat θStar V n h))) := by
  have hrem : ∀ u : EuclideanSpace ℝ ι, 0 < f (θStar + (Real.sqrt n)⁻¹ • u) →
      Real.log (f (θStar + (Real.sqrt n)⁻¹ • u)) =
        Real.log (f θStar) +
          (⟪u, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ -
            (1 / 2 : ℝ) * ⟪u, V.toEuclideanLin u⟫ + lanRemainder f θHat θStar V n u) := by
    intro u hfu
    rw [lanRemainder_def, Real.log_div hfu.ne' hfStar.ne']
    ring
  rw [← Real.div_rpow hfg.le hfh.le, Real.rpow_def_of_pos (div_pos hfg hfh),
    Real.log_div hfg.ne' hfh.ne', hrem g hfg, hrem h hfh]
  congr 1
  set qgg : ℝ := ⟪g, V.toEuclideanLin g⟫
  set qgΔ : ℝ := ⟪g, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫
  set qhh : ℝ := ⟪h, V.toEuclideanLin h⟫
  set qhΔ : ℝ := ⟪h, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫
  set rg : ℝ := lanRemainder f θHat θStar V n g
  set rh : ℝ := lanRemainder f θHat θStar V n h
  clear_value qgg qgΔ qhh qhΔ rg rh
  ring

/-- **LAN Ratio Cancellation**: inside $\Theta$ where $f, \pi > 0$ and for $\alpha > 0$,
$V \succ 0$, and $n \ge 1$, the quadratic and score terms in
$\frac{\phi_n(h)\pi_{n,\alpha}^{LAN}(g)}{\pi_{n,\alpha}^{LAN}(h)\phi_n(g)}$ cancel identically,
leaving only
$\exp(\alpha(R_n(g) - R_n(h))) \cdot
  \frac{\pi(\theta^* + g/\sqrt{n})}{\pi(\theta^* + h/\sqrt{n})}$. -/
theorem scaledRatio_eq_exp_lanRemainder {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {θHat θStar : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hZ : 0 < powerPosteriorNormConst f π Θ α)
    {g h : EuclideanSpace ℝ ι}
    (hgΘ : θStar + (Real.sqrt n)⁻¹ • g ∈ Θ) (hhΘ : θStar + (Real.sqrt n)⁻¹ • h ∈ Θ)
    (hfStar : 0 < f θStar)
    (hfg : 0 < f (θStar + (Real.sqrt n)⁻¹ • g)) (hfh : 0 < f (θStar + (Real.sqrt n)⁻¹ • h)) :
    (scaledLimitingGaussianDensity α n θHat θStar V h *
        scaledPowerPosteriorDensity f π Θ α n θStar g) /
      (scaledPowerPosteriorDensity f π Θ α n θStar h *
        scaledLimitingGaussianDensity α n θHat θStar V g) =
    Real.exp (α * (lanRemainder f θHat θStar V n g - lanRemainder f θHat θStar V n h)) *
      (π (θStar + (Real.sqrt n)⁻¹ • g) / π (θStar + (Real.sqrt n)⁻¹ • h)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnpow_ne : (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hpost_ratio :
      scaledPowerPosteriorDensity f π Θ α n θStar g /
        scaledPowerPosteriorDensity f π Θ α n θStar h =
      ((f (θStar + (Real.sqrt n)⁻¹ • g)) ^ α / (f (θStar + (Real.sqrt n)⁻¹ • h)) ^ α) *
        (π (θStar + (Real.sqrt n)⁻¹ • g) / π (θStar + (Real.sqrt n)⁻¹ • h)) := by
    rw [scaledPowerPosteriorDensity_def]
    dsimp only
    rw [powerPosteriorDensity_apply_of_mem hgΘ, powerPosteriorDensity_apply_of_mem hhΘ,
      mul_div_mul_left _ _ hnpow_ne, div_div_div_cancel_right₀ hZ.ne', mul_div_mul_comm]
  have hrearrange :
      (scaledLimitingGaussianDensity α n θHat θStar V h *
          scaledPowerPosteriorDensity f π Θ α n θStar g) /
        (scaledPowerPosteriorDensity f π Θ α n θStar h *
          scaledLimitingGaussianDensity α n θHat θStar V g) =
      (scaledLimitingGaussianDensity α n θHat θStar V h /
          scaledLimitingGaussianDensity α n θHat θStar V g) *
        (scaledPowerPosteriorDensity f π Θ α n θStar g /
          scaledPowerPosteriorDensity f π Θ α n θStar h) := by
    ring
  rw [hrearrange, hpost_ratio, scaledLimitingGaussianDensity_ratio hα n θHat θStar hV g h,
    likelihood_rpow_ratio_eq_exp (V := V) (θHat := θHat) α hfStar hfg hfh,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  set qgg : ℝ := ⟪g, V.toEuclideanLin g⟫
  set qgΔ : ℝ := ⟪g, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫
  set qhh : ℝ := ⟪h, V.toEuclideanLin h⟫
  set qhΔ : ℝ := ⟪h, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫
  set rg : ℝ := lanRemainder f θHat θStar V n g
  set rh : ℝ := lanRemainder f θHat θStar V n h
  ring

end LANCancellation

/-! ### 2. Uniform Likelihood-Ratio Discrepancy Control on Growing Balls -/

section UniformBallControl

private lemma exists_seq_tendsto_of_forall_tendsto {a : ℕ → ℕ → ℝ}
    (ha_nonneg : ∀ k n, 0 ≤ a k n)
    (ha_tendsto : ∀ k, Tendsto (a k) atTop (𝓝 (0 : ℝ)))
    (M : ℕ → ℕ) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      (∀ᶠ n in atTop, M (R n) ≤ n) ∧
      Tendsto (fun n ↦ a (R n) n) atTop (𝓝 0) := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, M k ≤ N ∧ ∀ n ≥ N, a k n < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ha_tendsto k).eventually (eventually_lt_nhds hpos))
    exact ⟨max (M k) N₁, le_max_left _ _, fun n hn ↦ hN₁ n (le_trans (le_max_right _ _) hn)⟩
  choose N₀ hM₀ hN₀ using hN
  let N : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [N]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k, N₀ k ≤ N k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let R : ℕ → ℕ := fun n ↦ sSup {k : ℕ | N k ≤ n}
  have hR_bdd : ∀ n : ℕ, BddAbove {k : ℕ | N k ≤ n} := fun n ↦
    ⟨n, fun k hk ↦ le_trans (hN_strict.id_le k) hk⟩
  have hR_ge : ∀ k : ℕ, ∀ n ≥ N k, k ≤ R n := fun k n hn ↦ le_csSup (hR_bdd n) hn
  have hR_tendsto : Tendsto R atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨N b, fun n hn ↦ hR_ge b n hn⟩
  have h_mem : ∀ n ≥ N 0, R n ∈ {k : ℕ | N k ≤ n} := fun n hn ↦
    Nat.sSup_mem ⟨0, hn⟩ (hR_bdd n)
  have h_M_ev : ∀ᶠ n in atTop, M (R n) ≤ n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact le_trans (hM₀ (R n)) (le_trans (hN_ge (R n)) (h_mem n hn))
  have h_bound : ∀ n ≥ N 0, a (R n) n ≤ (1 : ℝ) / ((R n : ℝ) + 1) := fun n hn ↦
    (hN₀ (R n) n (le_trans (hN_ge (R n)) (h_mem n hn))).le
  have h_inv_tendsto : Tendsto (fun n ↦ (1 : ℝ) / ((R n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hR_tendsto
  refine ⟨R, hR_tendsto, h_M_ev,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_tendsto
      (Eventually.of_forall fun n ↦ ha_nonneg (R n) n) ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact h_bound n hn

private lemma tendsto_prior_ratio_ball {ι : Type*} [Fintype ι]
    {π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {θStar : EuclideanSpace ℝ ι}
    (hA1 : AssumptionA1 π Θ θStar)
    {r : ℕ → ℝ}
    (hr_div : Tendsto (fun n ↦ r n / Real.sqrt n) atTop (𝓝 (0 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      Metric.closedBall θStar (r n / Real.sqrt n) ⊆ Θ ∧
      (∀ θ ∈ Metric.closedBall θStar (r n / Real.sqrt n), 0 < π θ) ∧
      (∀ g ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
        ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
          1 - ε ≤ π (θStar + (Real.sqrt n)⁻¹ • g) / π (θStar + (Real.sqrt n)⁻¹ • h)) := by
  rw [assumptionA1_def] at hA1
  rcases hA1 with ⟨δ, hδ, hball_sub, hπ_cont, hπ_pos⟩
  have hcomp : IsCompact (Metric.closedBall θStar (δ / 2)) := isCompact_closedBall θStar (δ / 2)
  have hsub : Metric.closedBall θStar (δ / 2) ⊆ Metric.ball θStar δ :=
    Metric.closedBall_subset_ball (by linarith)
  have hπ_cont_comp : ContinuousOn π (Metric.closedBall θStar (δ / 2)) := hπ_cont.mono hsub
  obtain ⟨θmin, hθmin_mem, hθmin⟩ :=
    hcomp.exists_isMinOn ⟨θStar, Metric.mem_closedBall_self (by positivity)⟩ hπ_cont_comp
  set m₀ := π θmin
  have hm₀ : 0 < m₀ := hπ_pos θmin (hsub hθmin_mem)
  have huc : UniformContinuousOn π (Metric.closedBall θStar (δ / 2)) :=
    hcomp.uniformContinuousOn_of_continuous hπ_cont_comp
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := huc (ε * m₀) (mul_pos hε hm₀)
  filter_upwards [eventually_ge_atTop 1,
    hr_div.eventually (eventually_lt_nhds (half_pos hδ)),
    hr_div.eventually (eventually_lt_nhds (half_pos hη₀_pos))] with n hn hr_δ hr_η
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have h_cb_sub : Metric.closedBall θStar (r n / Real.sqrt n) ⊆ Metric.closedBall θStar (δ / 2) :=
    Metric.closedBall_subset_closedBall hr_δ.le
  refine ⟨h_cb_sub.trans (hsub.trans hball_sub),
    fun θ hθ ↦ hπ_pos θ (hsub (h_cb_sub hθ)), ?_⟩
  intro g hg h hh
  have hmap : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
      θStar + (Real.sqrt n)⁻¹ • u ∈ Metric.closedBall θStar (r n / Real.sqrt n) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hsqrt_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hu hsqrt_pos.le
  have hg' := hmap g hg
  have hh' := hmap h hh
  have hπh_ge : m₀ ≤ π (θStar + (Real.sqrt n)⁻¹ • h) := hθmin (h_cb_sub hh')
  have hπh_pos : 0 < π (θStar + (Real.sqrt n)⁻¹ • h) := lt_of_lt_of_le hm₀ hπh_ge
  have hdist_gh : dist (θStar + (Real.sqrt n)⁻¹ • g) (θStar + (Real.sqrt n)⁻¹ • h) < η₀ := by
    rw [Metric.mem_closedBall] at hg' hh'
    calc
      dist (θStar + (Real.sqrt n)⁻¹ • g) (θStar + (Real.sqrt n)⁻¹ • h) ≤
          dist (θStar + (Real.sqrt n)⁻¹ • g) θStar +
            dist θStar (θStar + (Real.sqrt n)⁻¹ • h) := dist_triangle _ _ _
      _ = dist (θStar + (Real.sqrt n)⁻¹ • g) θStar +
            dist (θStar + (Real.sqrt n)⁻¹ • h) θStar := by rw [dist_comm θStar]
      _ ≤ r n / Real.sqrt n + r n / Real.sqrt n := add_le_add hg' hh'
      _ < η₀ := by linarith
  have hdiff : dist (π (θStar + (Real.sqrt n)⁻¹ • g)) (π (θStar + (Real.sqrt n)⁻¹ • h)) < ε * m₀ :=
    hη₀ _ (h_cb_sub hg') _ (h_cb_sub hh') hdist_gh
  rw [Real.dist_eq, abs_lt] at hdiff
  rw [le_div_iff₀ hπh_pos]
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **`[MORV22, Lemma 5]` (Uniform Likelihood-Ratio Discrepancy Control on Growing Balls)**:
under Assumptions `(A1)` and `(A2)` and model regularity, there exists a sequence of radii
$r_n \to \infty$ with $r_n / \sqrt{n} \to 0$ such that for every $\eta > 0$,
$P_{0,n}(\{\sup_{g,h \in \overline{B_0(r_n)}} f_n^+(g,h) > \eta\}) \to 0$ and
$P_{0,n}(\{\sup_{g,h \in \overline{B_0(r_n)}} f_n^-(g,h) > \eta\}) \to 0$ as $n \to \infty$,
while eventually $\overline{B_{\theta^*}(r_n/\sqrt{n})} \subseteq \Theta$ and $\pi > 0$ on
$\overline{B_{\theta^*}(r_n/\sqrt{n})}$, and $f_n > 0$ on
$\{\theta^*\} \cup \overline{B_{\theta^*}(r_n/\sqrt{n})}$ with $P_{0,n}$-probability tending
to $1$. -/
theorem exists_ball_radius_tendsto_and_lrRatio_small
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V) :
    ∃ r : ℕ → ℝ,
      (∀ n, 1 ≤ r n) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ r n / Real.sqrt n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        Metric.closedBall θStar (r n / Real.sqrt n) ⊆ Θ ∧
        (∀ θ ∈ Metric.closedBall θStar (r n / Real.sqrt n), 0 < π θ)) ∧
      Tendsto (fun n ↦ (P₀ n).real
        {ω | ¬ (0 < f n ω θStar ∧
          ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
            0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h))})
        atTop (𝓝 0) ∧
      (∀ η > 0,
        Tendsto (fun n ↦ (P₀ n).real
          {ω | η < sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            lrRatioPos (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
              (scaledLimitingGaussianDensity α n (θHat n ω) θStar V) p.1 p.2) ''
            (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n)))})
          atTop (𝓝 0)) ∧
      (∀ η > 0,
        Tendsto (fun n ↦ (P₀ n).real
          {ω | η < sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            lrRatioNeg (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
              (scaledLimitingGaussianDensity α n (θHat n ω) θStar V) p.1 p.2) ''
            (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n)))})
          atTop (𝓝 0)) := by
  rw [isRegularStatisticalModel_def] at hReg
  rw [assumptionA2_def] at hA2
  rcases hReg with ⟨hα, _, _, hπ_nn, _, _, _, hZ_pos⟩
  rcases hA2 with ⟨hV, hf_pos_ball, hA2_rem⟩
  let goodBall : ℕ → (n : ℕ) → Ω n → Prop := fun k n ω ↦
    0 < f n ω θStar ∧
      (∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (k + 1 : ℕ),
        0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h)) ∧
      BddAbove ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) ''
        Metric.closedBall (0 : EuclideanSpace ℝ ι) (k + 1 : ℕ))
  let a₁ : ℕ → ℕ → ℝ := fun k n ↦
    (P₀ n).real {ω | (1 : ℝ) / ((k : ℝ) + 1) <
      sSup ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) ''
        Metric.closedBall (0 : EuclideanSpace ℝ ι) (k + 1 : ℕ))}
  let a₂ : ℕ → ℕ → ℝ := fun k n ↦ (P₀ n).real {ω | ¬ goodBall k n ω}
  let a : ℕ → ℕ → ℝ := fun k n ↦ a₁ k n + a₂ k n
  have ha_tendsto : ∀ k, Tendsto (a k) atTop (𝓝 (0 : ℝ)) := by
    intro k
    have h1 : Tendsto (a₁ k) atTop (𝓝 (0 : ℝ)) :=
      hA2_rem (Metric.closedBall 0 (k + 1 : ℕ)) (isCompact_closedBall 0 _)
        ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
    have h2 : Tendsto (a₂ k) atTop (𝓝 (0 : ℝ)) :=
      hf_pos_ball (Metric.closedBall 0 (k + 1 : ℕ)) (isCompact_closedBall 0 _)
    simpa only [a, add_zero] using h1.add h2
  obtain ⟨R, hR_tendsto, _, haR_tendsto⟩ :=
    exists_seq_tendsto_of_forall_tendsto
      (fun _ _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg) ha_tendsto (fun _ ↦ 1)
  let r : ℕ → ℝ := fun n ↦ min ((R n + 1 : ℕ) : ℝ) ((n : ℝ) ^ (1 / 4 : ℝ) + 1)
  have hr_ge_one : ∀ n, 1 ≤ r n := fun n ↦
    le_min (by exact_mod_cast Nat.succ_pos (R n))
      (by linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 4 : ℝ)])
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ zero_le_one.trans (hr_ge_one n)
  have hr_tendsto : Tendsto r atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hR' : Tendsto (fun n ↦ ((R n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hR_tendsto)
    have hq' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [hR'.eventually_ge_atTop B, hq'.eventually_ge_atTop B] with n h1 h2
    exact le_min h1 h2
  have hr_div : Tendsto (fun n ↦ r n / Real.sqrt n) atTop (𝓝 (0 : ℝ)) := by
    have h_upper : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ) + 1) / Real.sqrt n)
        atTop (𝓝 (0 : ℝ)) := by
      have h_eq : (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ) + 1) / Real.sqrt n) =ᶠ[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, add_mul, one_mul,
          ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 2
        norm_num
      refine Tendsto.congr' h_eq.symm ?_
      simpa only [Function.comp_def, add_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).add
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun n ↦ div_nonneg (hr_nonneg n) (Real.sqrt_nonneg n)) ?_
    refine Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg n)
  have h_prior_ev := tendsto_prior_ratio_ball hA1 hr_div (by norm_num : (0 : ℝ) < 1 / 2)
  have h_ball_ev : ∀ᶠ n in atTop,
      Metric.closedBall θStar (r n / Real.sqrt n) ⊆ Θ ∧
      (∀ θ ∈ Metric.closedBall θStar (r n / Real.sqrt n), 0 < π θ) := by
    filter_upwards [h_prior_ev] with n ⟨hΘ, hπ, _⟩
    exact ⟨hΘ, hπ⟩
  have h_f_pos_tendsto : Tendsto (fun n ↦ (P₀ n).real
      {ω | ¬ (0 < f n ω θStar ∧
        ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
          0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h))})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haR_tendsto
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    refine Eventually.of_forall fun n ↦ ?_
    have h_sub : {ω | ¬ (0 < f n ω θStar ∧
        ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
          0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h))} ⊆
        {ω | ¬ goodBall (R n) n ω} := by
      intro ω hω hgood
      apply hω
      refine ⟨hgood.1, fun h hh ↦ hgood.2.1 h ?_⟩
      exact Metric.closedBall_subset_closedBall (min_le_left _ _) hh
    exact (measureReal_mono h_sub).trans (le_add_of_nonneg_left measureReal_nonneg)
  have h_pos_tendsto : ∀ η > 0,
      Tendsto (fun n ↦ (P₀ n).real
        {ω | η < sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioPos (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
            (scaledLimitingGaussianDensity α n (θHat n ω) θStar V) p.1 p.2) ''
          (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n)))})
        atTop (𝓝 0) := by
    intro η hη
    let η' : ℝ := min (1 / 2 : ℝ) (min (η / 4) (η / (8 * α)))
    have hη' : 0 < η' :=
      lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have h_prior_η' := tendsto_prior_ratio_ball hA1 hr_div hη'
    have hR_small : ∀ᶠ n in atTop, (1 : ℝ) / ((R n : ℝ) + 1) ≤ η' :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hR_tendsto).eventually (eventually_le_nhds hη')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haR_tendsto
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, h_ball_ev, h_prior_η', hR_small] with
      n hn ⟨hΘ_sub, _⟩ ⟨_, _, hπ_ratio⟩ hR_le
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have h_sub_union : {ω | η < sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioPos (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
          (scaledLimitingGaussianDensity α n (θHat n ω) θStar V) p.1 p.2) ''
        (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n)))} ⊆
        {ω | (1 : ℝ) / ((R n : ℝ) + 1) <
          sSup ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) ''
            Metric.closedBall (0 : EuclideanSpace ℝ ι) (R n + 1 : ℕ))} ∪
        {ω | ¬ goodBall (R n) n ω} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω
      by_cases hgood : goodBall (R n) n ω
      · left
        rw [mem_ofPred_eq]
        by_contra h_not_gt
        push Not at h_not_gt
        have h_rem_le : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
            |lanRemainder (f n ω) (θHat n ω) θStar V n u| ≤ η' := by
          intro u hu
          have hu_R : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R n + 1 : ℕ) :=
            Metric.closedBall_subset_closedBall (min_le_left _ _) hu
          exact le_trans (le_csSup hgood.2.2 ⟨u, hu_R, rfl⟩) (le_trans h_not_gt hR_le)
        have h_mem_Θ : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
            θStar + (Real.sqrt n)⁻¹ • u ∈ Θ := by
          intro u hu
          apply hΘ_sub
          rw [Metric.mem_closedBall, dist_zero_right] at hu
          rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hu hsqrt_pos.le
        have hf_pos_ball_rn : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
            0 < f n ω (θStar + (Real.sqrt n)⁻¹ • u) := fun u hu ↦
          hgood.2.1 u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu)
        have h_pt_le : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n),
            lrRatioPos (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
              (scaledLimitingGaussianDensity α n (θHat n ω) θStar V) p.1 p.2 ≤ η / 2 := by
          rintro ⟨g, h⟩ ⟨hg, hh⟩
          dsimp only
          rw [lrRatioPos_def, posPart_apply, max_le_iff]
          refine ⟨by positivity, ?_⟩
          have h_ratio := scaledRatio_eq_exp_lanRemainder (π := π) (θHat := θHat n ω) hα hn hV
            (hZ_pos n ω) (h_mem_Θ h hh) (h_mem_Θ g hg) hgood.1
            (hf_pos_ball_rn h hh) (hf_pos_ball_rn g hg)
          have h_rem_diff : -(2 * η') ≤
              lanRemainder (f n ω) (θHat n ω) θStar V n h -
                lanRemainder (f n ω) (θHat n ω) θStar V n g := by
            have h1 := (abs_le.mp (h_rem_le h hh)).1
            have h2 := (abs_le.mp (h_rem_le g hg)).2
            linarith
          have hη'_le_half_one : η' ≤ 1 / 2 := min_le_left _ _
          have hη'_le_quarter_eta : η' ≤ η / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          have h_exp_ge : 1 - η / 4 ≤
              Real.exp (α * (lanRemainder (f n ω) (θHat n ω) θStar V n h -
                lanRemainder (f n ω) (θHat n ω) θStar V n g)) := by
            have hη'_bound : η' ≤ η / (8 * α) := le_trans (min_le_right _ _) (min_le_right _ _)
            have h2α : 2 * α * η' ≤ η / 4 := by
              have h8 := (le_div_iff₀ (by positivity : 0 < 8 * α)).mp hη'_bound
              have h28 : 2 * α * η' ≤ η' * (8 * α) := by nlinarith [hα.le, hη'.le]
              linarith
            have hmul : -(2 * α * η') ≤
                α * (lanRemainder (f n ω) (θHat n ω) θStar V n h -
                  lanRemainder (f n ω) (θHat n ω) θStar V n g) := by
              have h1 := mul_le_mul_of_nonneg_left h_rem_diff hα.le
              have h2 : α * -(2 * η') = -(2 * α * η') := by ring
              linarith
            have hlin : 1 - η / 4 ≤
                α * (lanRemainder (f n ω) (θHat n ω) θStar V n h -
                  lanRemainder (f n ω) (θHat n ω) θStar V n g) + 1 := by
              linarith
            exact le_trans hlin (Real.add_one_le_exp _)
          have h_pi_ge : 1 - η / 4 ≤
              π (θStar + (Real.sqrt n)⁻¹ • h) / π (θStar + (Real.sqrt n)⁻¹ • g) := by
            linarith [hπ_ratio h hh g hg]
          have h_comm :
              (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h *
                scaledLimitingGaussianDensity α n (θHat n ω) θStar V g) /
              (scaledLimitingGaussianDensity α n (θHat n ω) θStar V h *
                scaledPowerPosteriorDensity (f n ω) π Θ α n θStar g) =
              (scaledLimitingGaussianDensity α n (θHat n ω) θStar V g *
                scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) /
              (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar g *
                scaledLimitingGaussianDensity α n (θHat n ω) θStar V h) := by ring
          rcases le_total 0 (1 - η / 4) with hq | hq
          · have h_prod_ge : (1 - η / 4) * (1 - η / 4) ≤
                (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h *
                  scaledLimitingGaussianDensity α n (θHat n ω) θStar V g) /
                (scaledLimitingGaussianDensity α n (θHat n ω) θStar V h *
                  scaledPowerPosteriorDensity (f n ω) π Θ α n θStar g) := by
              rw [h_comm, h_ratio]
              exact mul_le_mul h_exp_ge h_pi_ge hq (by positivity)
            nlinarith [sq_nonneg (η / 4)]
          · have h_nonneg : 0 ≤
                (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h *
                  scaledLimitingGaussianDensity α n (θHat n ω) θStar V g) /
                (scaledLimitingGaussianDensity α n (θHat n ω) θStar V h *
                  scaledPowerPosteriorDensity (f n ω) π Θ α n θStar g) := by
              rw [h_comm, h_ratio]
              exact mul_nonneg (Real.exp_pos _).le
                (div_nonneg (hπ_nn _ (h_mem_Θ h hh)) (hπ_nn _ (h_mem_Θ g hg)))
            linarith
        have h_ne : ((Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n))).Nonempty :=
          ⟨(0, 0), ⟨Metric.mem_closedBall_self (hr_nonneg n),
            Metric.mem_closedBall_self (hr_nonneg n)⟩⟩
        have h_sup_le : sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            lrRatioPos (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
              (scaledLimitingGaussianDensity α n (θHat n ω) θStar V) p.1 p.2) ''
            (Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n) ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ ι) (r n))) ≤ η / 2 :=
          csSup_le (h_ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h_pt_le p hp)
        linarith
      · exact Or.inr hgood
    exact (measureReal_mono h_sub_union).trans (measureReal_union_le _ _)
  refine ⟨r, hr_ge_one, hr_tendsto, hr_div, h_ball_ev, h_f_pos_tendsto, h_pos_tendsto, ?_⟩
  intro η hη
  simpa only [sSup_lrRatioNeg_eq_sSup_lrRatioPos] using h_pos_tendsto η hη

end UniformBallControl

/-! ### 3. Shifted Gaussian Moments and Tail Bounds -/

section ShiftedGaussianMoments

private lemma norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] (x y : E)
    {m : ℝ} (hm : 0 ≤ m) :
    ‖x + y‖ ^ m ≤ (2 : ℝ) ^ m * (‖x‖ ^ m + ‖y‖ ^ m) := by
  have h1 : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc
      ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  calc
    ‖x + y‖ ^ m ≤ (2 * max ‖x‖ ‖y‖) ^ m := Real.rpow_le_rpow (norm_nonneg _) h1 hm
    _ = (2 : ℝ) ^ m * (max ‖x‖ ‖y‖) ^ m :=
      Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ m * (‖x‖ ^ m + ‖y‖ ^ m) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total ‖x‖ ‖y‖ with hxy | hxy
      · rw [max_eq_right hxy]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [max_eq_left hxy]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

private lemma norm_pow_two_mul_succ_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (N : ℕ)
    (z : EuclideanSpace ℝ ι) :
    ‖z‖ ^ (2 * (N + 1)) ≤ (Fintype.card ι : ℝ) ^ (N + 1) * ∑ i : ι, (z.ofLp i) ^ (2 * (N + 1)) := by
  have hsq : ‖z‖ ^ 2 = ∑ i : ι, (z.ofLp i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [pow_mul, hsq]
  have hpow := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset ι)
    (fun i ↦ (z.ofLp i) ^ 2) (p := ((N + 1 : ℕ) : ℝ))
    (by exact_mod_cast Nat.succ_pos N)
  simp only [abs_sq, Real.rpow_natCast] at hpow
  have hcard : ((Finset.univ : Finset ι).card : ℝ) ^ (((N + 1 : ℕ) : ℝ) - 1) ≤
      (Fintype.card ι : ℝ) ^ (N + 1) := by
    rw [Finset.card_univ]
    have hc_ge : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hc_ge (by push_cast; linarith)
  calc
    (∑ i : ι, (z.ofLp i) ^ 2) ^ (N + 1) ≤
        ((Finset.univ : Finset ι).card : ℝ) ^ (((N + 1 : ℕ) : ℝ) - 1) *
          ∑ i : ι, ((z.ofLp i) ^ 2) ^ (N + 1) := hpow
    _ ≤ (Fintype.card ι : ℝ) ^ (N + 1) * ∑ i : ι, (z.ofLp i) ^ (2 * (N + 1)) := by
      refine mul_le_mul hcard ?_ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sq_nonneg _) _)
        (pow_nonneg (Nat.cast_nonneg _) _)
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← pow_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrability of `‖z‖ ^ m` under `multivariateGaussian μ cov` for any real `m ≥ 0`. -/
theorem integrable_norm_rpow_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ m) (multivariateGaussian μ cov) := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp [integrable_const (1 : ℝ)]
  by_cases hne : Nonempty ι
  · let N : ℕ := Nat.ceil (m / 2)
    have hm_le : m ≤ (2 * (N + 1) : ℕ) := by
      have h1 : m / 2 ≤ N := Nat.le_ceil (m / 2)
      push_cast
      linarith
    have h_even_int : ∀ i : ι, Integrable (fun z : EuclideanSpace ℝ ι ↦ (z.ofLp i) ^ (2 * (N + 1)))
        (multivariateGaussian μ cov) := by
      intro i
      have hcoord : (fun z : EuclideanSpace ℝ ι ↦ (z.ofLp i) ^ (2 * (N + 1))) =
          (fun x : ℝ ↦ x ^ (2 * (N + 1))) ∘
            (fun z : EuclideanSpace ℝ ι ↦ ⟪EuclideanSpace.single i 1, z⟫) := by
        ext z
        simp [EuclideanSpace.inner_single_left]
      rw [hcoord, ← integrable_map_measure (by fun_prop) (by fun_prop),
        map_inner_multivariateGaussian μ (EuclideanSpace.single i 1) hcov]
      have hmem : MemLp (id : ℝ → ℝ) (2 * (N + 1) : ℕ)
          (gaussianReal ⟪EuclideanSpace.single i 1, μ⟫
            (Real.toNNReal ⟪EuclideanSpace.single i 1,
              cov.toEuclideanLin (EuclideanSpace.single i 1)⟫)) :=
        memLp_id_gaussianReal' (2 * (N + 1) : ℕ) (ENNReal.natCast_ne_top _)
      have hint_norm := hmem.integrable_norm_pow (by positivity : 2 * (N + 1) ≠ 0)
      refine hint_norm.congr (ae_of_all _ fun x ↦ ?_)
      simp [Real.norm_eq_abs, pow_mul, sq_abs]
    have h_sum_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, (z.ofLp i) ^ (2 * (N + 1)))
        (multivariateGaussian μ cov) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset ι) (by simp) ?_
      intro a s ha ih
      simp only [Finset.sum_insert ha]
      exact (h_even_int a).add ih
    have h_dom : Integrable (fun z : EuclideanSpace ℝ ι ↦
        (1 : ℝ) + (Fintype.card ι : ℝ) ^ (N + 1) * ∑ i : ι, (z.ofLp i) ^ (2 * (N + 1)))
        (multivariateGaussian μ cov) :=
      (integrable_const 1).add (h_sum_int.const_mul _)
    refine h_dom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    have h1 : ‖z‖ ^ m ≤ 1 + ‖z‖ ^ (2 * (N + 1)) := by
      rcases le_total ‖z‖ 1 with hz | hz
      · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg z) hz hm)
          (pow_nonneg (norm_nonneg z) _)
      · rw [← Real.rpow_natCast]
        exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le hz hm_le)
    exact le_trans h1 (add_le_add_right (norm_pow_two_mul_succ_le_sum N z) 1)
  · rw [not_nonempty_iff] at hne
    have h0 : (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ m) = 0 := by
      ext z
      rw [Subsingleton.elim z 0, norm_zero, Real.zero_rpow hm_pos.ne', Pi.zero_apply]
    rw [h0]
    exact integrable_zero _ _ _

/-- **Uniform Shifted Gaussian Moment Bound (Eqs. 16–19)**: for $\alpha > 0$, $V \succ 0$,
$m \ge 0$, and $C \ge 0$, whenever $\|\sqrt{n}(\hat{\theta}^{ML} - \theta^*)\|_2 \le C$,
$\int_{\mathbb{R}^\iota} \|h\|_2^m \phi_n(h)\,dh$ is bounded by a finite constant depending only on
$(\iota, \alpha, V, m, C)$. -/
theorem integral_norm_rpow_mul_scaledLimitingGaussianDensity_le
    {α : ℝ} (hα : 0 < α) (n : ℕ) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {m C : ℝ} (hm : 0 ≤ m)
    (hΔ : ‖Real.sqrt n • (θHat - θStar)‖ ≤ C) :
    ∫ h, ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h ∂volume ≤
      (2 : ℝ) ^ m * (C ^ m +
        ∫ z, ‖z‖ ^ m ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) (α⁻¹ • V⁻¹)) := by
  set Δ := Real.sqrt (n : ℝ) • (θHat - θStar)
  set cov := α⁻¹ • V⁻¹
  have hCov : cov.PosDef := hV.inv.smul (inv_pos.mpr hα)
  have h_with :
      (∫ h, ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h ∂volume) =
      ∫ h, ‖h‖ ^ m ∂multivariateGaussian Δ cov := by
    rw [scaledLimitingGaussianDensity_def]
    have h_int := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (measurable_multivariateGaussianPDFReal Δ cov).aemeasurable
      (ae_of_all _ fun h ↦ multivariateGaussianPDFReal_nonneg Δ cov h) (fun h ↦ ‖h‖ ^ m)
    simp only [smul_eq_mul, mul_comm, ← multivariateGaussianPDF_def] at h_int
    rw [← h_int, multivariateGaussian_eq_withDensity hCov Δ]
  have h_shift : multivariateGaussian Δ cov =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) cov).map (fun z ↦ Δ + z) := by
    simpa [one_smul] using (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      hCov.posSemidef Δ 1).symm
  rw [h_with, h_shift, integral_map (by fun_prop) (by fun_prop)]
  have hint_z := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    hCov.posSemidef hm
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ ι ↦ (2 : ℝ) ^ m * (C ^ m + ‖z‖ ^ m))
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) cov) :=
    ((integrable_const (C ^ m)).add hint_z).const_mul _
  calc
    ∫ z, ‖Δ + z‖ ^ m ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov ≤
        ∫ z, (2 : ℝ) ^ m * (C ^ m + ‖z‖ ^ m)
          ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_rhs (ae_of_all _ fun z ↦ ?_)
      refine le_trans (norm_add_rpow_le Δ z hm) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      exact add_le_add_left (Real.rpow_le_rpow (norm_nonneg _) hΔ hm) _
    _ = (2 : ℝ) ^ m * (C ^ m +
          ∫ z, ‖z‖ ^ m ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov) := by
      rw [integral_const_mul, integral_add (integrable_const _) hint_z, integral_const]
      simp

/-- **Uniform Shifted Gaussian Tail Decay (Eq. 20)**: for $\alpha > 0$, $V \succ 0$, $m \ge 0$,
$C \ge 0$, and $r_n \to \infty$,
$\sup_{\|\Delta_{n,\theta^*}\| \le C} \int_{\|h\|_2 > r_n} \|h\|_2^m \phi_n(h)\,dh \to 0$
as $n \to \infty$. -/
theorem tendsto_tail_integral_scaledLimitingGaussianDensity
    {α : ℝ} (hα : 0 < α) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {m C : ℝ} (hm : 0 ≤ m)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ θHat θStar : EuclideanSpace ℝ ι,
      ‖Real.sqrt n • (θHat - θStar)‖ ≤ C →
      ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
        ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h ∂volume < ε := by
  let M : ℝ := (2 : ℝ) ^ (m + 1) * (C ^ (m + 1) +
    ∫ z, ‖z‖ ^ (m + 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) (α⁻¹ • V⁻¹))
  have h_inv_tendsto : Tendsto (fun n : ℕ ↦ (r n)⁻¹ * (M + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero.comp hr).mul tendsto_const_nhds
  have h1_ev : ∀ᶠ n : ℕ in atTop, 0 < r n := hr.eventually (eventually_gt_atTop 0)
  have h2_ev : ∀ᶠ n : ℕ in atTop, (r n)⁻¹ * (M + 1) < ε :=
    h_inv_tendsto.eventually (eventually_lt_nhds hε)
  filter_upwards [h1_ev, h2_ev] with n hr_pos h_small θHat θStar hΔ
  have hmeas : MeasurableSet {h : EuclideanSpace ℝ ι | r n < ‖h‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hint_m1 : Integrable (fun h ↦ ‖h‖ ^ (m + 1) *
      scaledLimitingGaussianDensity α n θHat θStar V h) volume := by
    have hCov : (α⁻¹ • V⁻¹).PosDef := hV.inv.smul (inv_pos.mpr hα)
    have h1 := integrable_norm_rpow_multivariateGaussian
      (Real.sqrt (n : ℝ) • (θHat - θStar)) hCov.posSemidef (by linarith : 0 ≤ m + 1)
    rw [multivariateGaussian_eq_withDensity hCov _,
      integrable_withDensity_iff (measurable_multivariateGaussianPDF _ _)
        (ae_of_all _ fun h ↦ multivariateGaussianPDF_lt_top _ _ h)] at h1
    refine h1.congr (ae_of_all _ fun h ↦ ?_)
    simp [scaledLimitingGaussianDensity_def, toReal_multivariateGaussianPDF]
  have hpt : ∀ h ∈ {h : EuclideanSpace ℝ ι | r n < ‖h‖},
      ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h ≤
        (r n)⁻¹ * (‖h‖ ^ (m + 1) * scaledLimitingGaussianDensity α n θHat θStar V h) := by
    intro h hh
    rw [mem_ofPred_eq] at hh
    have h1 : 1 ≤ (r n)⁻¹ * ‖h‖ := by
      rw [inv_mul_eq_div, one_le_div hr_pos]
      exact hh.le
    have hpow : ‖h‖ * ‖h‖ ^ m = ‖h‖ ^ (m + 1) := by
      rw [Real.rpow_add_one (lt_trans hr_pos hh).ne', mul_comm]
    calc
      ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h =
          1 * (‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h) := (one_mul _).symm
      _ ≤ ((r n)⁻¹ * ‖h‖) * (‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h) :=
        mul_le_mul_of_nonneg_right h1
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
            (scaledLimitingGaussianDensity_nonneg α n θHat θStar V h))
      _ = (r n)⁻¹ * (‖h‖ ^ (m + 1) * scaledLimitingGaussianDensity α n θHat θStar V h) := by
        rw [← hpow]
        ring
  have hdom : IntegrableOn (fun h ↦ (r n)⁻¹ *
      (‖h‖ ^ (m + 1) * scaledLimitingGaussianDensity α n θHat θStar V h))
      {h : EuclideanSpace ℝ ι | r n < ‖h‖} volume :=
    (hint_m1.const_mul _).integrableOn
  have hint_tail : IntegrableOn (fun h ↦ ‖h‖ ^ m *
      scaledLimitingGaussianDensity α n θHat θStar V h)
      {h : EuclideanSpace ℝ ι | r n < ‖h‖} volume := by
    refine hdom.mono'
      (((continuous_norm.rpow_const fun _ ↦ Or.inr hm).measurable.mul
        (measurable_scaledLimitingGaussianDensity α n θHat θStar V)).aestronglyMeasurable)
      ((ae_restrict_mem hmeas).mono fun h hh ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
      (scaledLimitingGaussianDensity_nonneg α n θHat θStar V h))]
    exact hpt h hh
  have hm1_bound := integral_norm_rpow_mul_scaledLimitingGaussianDensity_le hα n θHat θStar hV
    (by linarith : 0 ≤ m + 1) hΔ
  calc
    ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
        ‖h‖ ^ m * scaledLimitingGaussianDensity α n θHat θStar V h ∂volume ≤
      ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
        (r n)⁻¹ * (‖h‖ ^ (m + 1) * scaledLimitingGaussianDensity α n θHat θStar V h) ∂volume :=
      setIntegral_mono_on hint_tail hdom hmeas hpt
    _ = (r n)⁻¹ * ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
          ‖h‖ ^ (m + 1) * scaledLimitingGaussianDensity α n θHat θStar V h ∂volume :=
      integral_const_mul _ _
    _ ≤ (r n)⁻¹ * ∫ h,
          ‖h‖ ^ (m + 1) * scaledLimitingGaussianDensity α n θHat θStar V h ∂volume := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
      exact setIntegral_le_integral hint_m1 (ae_of_all _ fun h ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
          (scaledLimitingGaussianDensity_nonneg α n θHat θStar V h))
    _ ≤ (r n)⁻¹ * M := mul_le_mul_of_nonneg_left hm1_bound (inv_nonneg.mpr hr_pos.le)
    _ ≤ (r n)⁻¹ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr_pos.le)
    _ < ε := h_small

end ShiftedGaussianMoments

/-! ### 4. Tightness of Scaled MLE Fluctuations under (A0) -/

section MLETightness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Tightness of $\Delta_{n,\theta^*}$ under `(A0)`**: since
$\sqrt{n}(\hat{\theta}^{ML}_n - \theta^*) \xrightarrow{d} \mathcal{N}(0, \tilde{V}_{\theta^*})$,
for every $\delta > 0$ there exists $C > 0$ such that
$P_{0,n}(\{\|\sqrt{n}(\hat{\theta}^{ML}_n - \theta^*)\|_2 > C\}) < \delta$ for all sufficiently
large $n$. -/
theorem exists_bound_eventually_measureReal_norm_gt_lt
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {Θ : Set (EuclideanSpace ℝ ι)} {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V_tilde : Matrix ι ι ℝ}
    (hA0 : AssumptionA0 P₀ Θ θHat θStar V_tilde)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ᶠ n in atTop,
      (P₀ n).real {ω | C < ‖Real.sqrt n • (θHat n ω - θStar)‖} < δ := by
  rw [assumptionA0_def] at hA0
  rcases hA0 with ⟨_, _, _, _, h_conv⟩
  let ν : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 V_tilde
  have h_iInter : (⋂ m : ℕ, {x : EuclideanSpace ℝ ι | (m : ℝ) ≤ ‖x‖}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt ‖x‖
  have h_nu_tendsto : Tendsto (fun m : ℕ ↦ ν {x : EuclideanSpace ℝ ι | (m : ℝ) ≤ ‖x‖})
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h_anti : Antitone (fun m : ℕ ↦ {x : EuclideanSpace ℝ ι | (m : ℝ) ≤ ‖x‖}) := by
      intro m₁ m₂ hm x hx
      rw [mem_ofPred_eq] at hx ⊢
      exact le_trans (Nat.cast_le.mpr hm) hx
    have h_meas : ∀ m : ℕ, NullMeasurableSet {x : EuclideanSpace ℝ ι | (m : ℝ) ≤ ‖x‖} ν :=
      fun m ↦ (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
    have h_i := tendsto_measure_iInter_atTop h_meas h_anti ⟨0, measure_ne_top ν _⟩
    simpa [h_iInter, Function.comp_def] using h_i
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (h_nu_tendsto.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))))
  let C : ℝ := (m₀ : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  let F : Set (EuclideanSpace ℝ ι) := {x : EuclideanSpace ℝ ι | (m₀ : ℝ) ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have h_limsup : (atTop.limsup fun n ↦ ((P₀ n).map
      (fun ω ↦ Real.sqrt n • (θHat n ω - θStar))) F) ≤ ν F := by
    have h_pm := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h_conv.tendsto hF_closed
    simpa [ν] using h_pm
  have h_lt_ofReal : (atTop.limsup fun n ↦ ((P₀ n).map
      (fun ω ↦ Real.sqrt n • (θHat n ω - θStar))) F) < ENNReal.ofReal (δ / 2) :=
    lt_of_le_of_lt h_limsup (hm₀ m₀ le_rfl)
  have h_ev_ennreal : ∀ᶠ n in atTop,
      ((P₀ n).map (fun ω ↦ Real.sqrt n • (θHat n ω - θStar))) F < ENNReal.ofReal (δ / 2) :=
    eventually_lt_of_limsup_lt h_lt_ofReal
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [h_ev_ennreal] with n hn
  have h_sub : {ω | C < ‖Real.sqrt n • (θHat n ω - θStar)‖} ⊆
      (fun ω ↦ Real.sqrt n • (θHat n ω - θStar)) ⁻¹' F := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    rw [mem_preimage, mem_ofPred_eq]
    dsimp only [C] at hω
    linarith
  have h_map_eq : ((P₀ n).map (fun ω ↦ Real.sqrt n • (θHat n ω - θStar))) F =
      (P₀ n) ((fun ω ↦ Real.sqrt n • (θHat n ω - θStar)) ⁻¹' F) :=
    Measure.map_apply_of_aemeasurable (h_conv.forall_aemeasurable n) hF_closed.measurableSet
  rw [h_map_eq] at hn
  have h_le : (P₀ n) {ω | C < ‖Real.sqrt n • (θHat n ω - θStar)‖} < ENNReal.ofReal (δ / 2) :=
    lt_of_le_of_lt (measure_mono h_sub) hn
  have h_real : (P₀ n).real {ω | C < ‖Real.sqrt n • (θHat n ω - θStar)‖} ≤ δ / 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  linarith

end MLETightness

end Papers.arxiv_2310_07900
