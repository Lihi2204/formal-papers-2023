module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17729.SpectralCandidate

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Converse Spectral Equivalence: From Alternative Spectral Equations to Baxter's $TQ$-Equation

Formalizes the converse direction of the spectral equivalence in Section 1 of Sergey Sergeev's
*Bethe Ansatz and Rogers-Ramanujan-type identities* (`arXiv:2303.17729v1`, Eqs. 16–17):
given an auxiliary transfer matrix $t(x)$ (`IsTransferMatrix`) whose Wronskian $\Theta(x)$
admits a $\theta$-function factorization $\Theta(x) = \Theta_0 \prod_{k=0}^{N-1} \theta_q(x / z_k)$
with pairwise disjoint $q$-orbits $\{q^m z_k\}_{m \in \mathbb{Z}}$, any solution $\{z_k\}$ of the
alternative spectral equations `SpectralBAE2` (Eq. 17) whose $q$-orbits satisfy the upward and
downward nondegeneracy conditions (or directly vanish in `spectralNumerator`) produces a polynomial
$Q(x)$ of degree at most $S$ agreeing with the $\theta$-ratio candidate `spectralCandidate` (Eq. 16)
and solving Baxter's $TQ$-equation (`BaxterTQEquation`, Eq. 1):

1. **Removable singularity at $0$**: iterating Baxter's $TQ$-difference equation on dyadic-like
   $q$-annuli near $0$ bounds $x^K Q_{\mathrm{fun}}(x)$ for large $K$, yielding an entire extension
   via Riemann's removable singularity theorem and repeated `dslope` division using the
   non-resonance condition $\omega q^{S + k} \xi^N \ne 1$.
2. **Polynomial growth at $\infty$ and degree bound $\le S$**: iterating Baxter's $TQ$-equation on
   expanding $q^{-1}$-annuli bounds $Q_{\mathrm{entire}}(x) = O(|x|^D)$ as $|x| \to \infty$;
   Liouville's polynomial theorem yields $Q \in \mathbb{C}[X]$, and matching top coefficients via
   the dual non-resonance condition $\omega^{-1} q^{S + m} \xi^N \ne 1$ forces $\deg Q \le S$.

## Main declarations

* `Papers.arxiv_2303_17729.baxterTQEquation_of_spectralBAE2_orbits`: converse spectral theorem
  constructing $Q \in \mathbb{C}[X]$ of degree $\le S$ solving `BaxterTQEquation` directly from
  vanishing of `spectralNumerator` on the $q$-orbits $\{q^m z_k\}_{m \in \mathbb{Z}}$.
* `Papers.arxiv_2303_17729.spectralBAE2_implies_baxterTQEquation`: converse spectral equivalence
  (Eq. 17 $\implies$ Eq. 1) deducing `BaxterTQEquation` from `SpectralBAE2` together with upward
  and downward $q$-orbit nondegeneracy of $H$ and $H'$.
* `Papers.arxiv_2303_17729.baxterTQEquation_of_spectralBAE2_orbits_full`: full converse spectral
  theorem from $q$-orbit vanishing when $1 - \omega q^S \xi^N \ne 0$, additionally establishing
  $Q(0) = 1$, `BetheAnsatzEquations`, the leading-coefficient relation
  $Q.\mathrm{coeff}\; S \cdot \omega (1 - \omega^{-1} q^S \xi^N) = (1 - \omega q^S \xi^N) \kappa'$,
  and exact degree $\deg Q = S$ when $\kappa' \ne 0$ and $1 - \omega^{-1} q^S \xi^N \ne 0$.
* `Papers.arxiv_2303_17729.spectralBAE2_implies_baxterTQEquation_full`: full converse spectral
  equivalence (Eq. 17 $\implies$ Eqs. 1, 4, 16) when $1 - \omega q^S \xi^N \ne 0$, deducing all
  conclusions of `baxterTQEquation_of_spectralBAE2_orbits_full` from `SpectralBAE2` and upward /
  downward $q$-orbit nondegeneracy.
* `Papers.arxiv_2303_17729.spectralBAE2_implies_baxterTQEquation_of_roots`: root-only converse
  spectral equivalence (Eq. 17 $\implies$ Eqs. 1, 4, 14, 16) when $1 - \omega q^S \xi^N \ne 0$,
  deriving the $\theta$-factorization of $\Theta$ from $N$ nonzero disjoint-orbit roots with
  product $\omega^{-1}$ and a nonvanishing point of $\Theta$.

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (`\label{Q2}`), lines 193–196, and Eq. (`\label{BAE2}`), lines 197–202:
    `baxterTQEquation_of_spectralBAE2_orbits`, `spectralBAE2_implies_baxterTQEquation`,
    `baxterTQEquation_of_spectralBAE2_orbits_full`, `spectralBAE2_implies_baxterTQEquation_full`,
    `spectralBAE2_implies_baxterTQEquation_of_roots`.
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Removable singularity at $0$ from Baxter's $TQ$-difference equation -/

private lemma exists_entire_of_differentiableOn_compl_zero_baxterTQ {t : Polynomial ℂ} {q ξ ω : ℂ}
    {N S : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    {Q_fun : ℂ → ℂ} (hdiff : DifferentiableOn ℂ Q_fun {0}ᶜ)
    (hTQ : ∀ x : ℂ, x ≠ 0 →
      t.eval x * Q_fun x =
        (1 - ξ * x) ^ N * Q_fun (q * x) + ω * q ^ S * (ξ - x) ^ N * Q_fun (x / q)) :
    ∃ Q_entire : ℂ → ℂ, Differentiable ℂ Q_entire ∧ ∀ x : ℂ, x ≠ 0 → Q_entire x = Q_fun x := by
  have hnq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hr₀_pos : 0 < if ξ = 0 then (1 : ℝ) else min 1 (1 / (2 * ‖ξ‖)) := by
    split_ifs with hξ
    · norm_num
    · exact lt_min zero_lt_one (div_pos zero_lt_one (mul_pos two_pos (norm_pos_iff.mpr hξ)))
  let r₀ : ℝ := if ξ = 0 then 1 else min 1 (1 / (2 * ‖ξ‖))
  have h1ξ_pos : ∀ y : ℂ, ‖y‖ ≤ r₀ → (1 / 2 : ℝ) ≤ ‖1 - ξ * y‖ := by
    intro y hy
    by_cases hξ : ξ = 0
    · simp [hξ]
      norm_num
    · have hy_le : ‖y‖ ≤ 1 / (2 * ‖ξ‖) := by
        have hr : r₀ ≤ 1 / (2 * ‖ξ‖) := by
          dsimp only [r₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
          exact min_le_right _ _
        exact hy.trans hr
      have hξy : ‖ξ * y‖ ≤ 1 / 2 := by
        rw [norm_mul]
        calc ‖ξ‖ * ‖y‖ ≤ ‖ξ‖ * (1 / (2 * ‖ξ‖)) :=
              mul_le_mul_of_nonneg_left hy_le (norm_nonneg ξ)
          _ = 1 / 2 := by field_simp [norm_ne_zero_iff.mpr hξ]
      calc (1 / 2 : ℝ) = ‖(1 : ℂ)‖ - 1 / 2 := by norm_num
        _ ≤ ‖(1 : ℂ)‖ - ‖ξ * y‖ := sub_le_sub_left hξy _
        _ ≤ ‖1 - ξ * y‖ := norm_sub_norm_le 1 (ξ * y)
  let A_in : Set ℂ := Metric.closedBall (0 : ℂ) (r₀ / ‖q‖) \ Metric.ball 0 (‖q‖ * r₀)
  have hA_comp : IsCompact A_in :=
    (isCompact_closedBall (0 : ℂ) (r₀ / ‖q‖)).diff Metric.isOpen_ball
  have hA_sub : A_in ⊆ {0}ᶜ := by
    intro x hx hx0
    have h0 : x = 0 := Set.mem_singleton_iff.mp hx0
    subst h0
    simp only [A_in, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      not_lt, norm_zero] at hx
    linarith [mul_pos hnq0 hr₀_pos]
  obtain ⟨M₀, hM₀⟩ := hA_comp.bddAbove_image (hdiff.continuousOn.norm.mono hA_sub)
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ x ∈ A_in, ‖Q_fun x‖ ≤ M := fun x hx ↦
    (hM₀ (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) r₀).bddAbove_image
    t.continuous.norm.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) r₀).bddAbove_image
    ((continuous_const.mul ((continuous_const.sub continuous_id).pow N)).norm.continuousOn)
  let C : ℝ := max 1 (2 ^ N * (max C₁ 0 + max C₂ 0))
  have hC_ge_one : 1 ≤ C := le_max_left _ _
  have hstep_in : ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ r₀ →
      ‖Q_fun (q * y)‖ ≤ C * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ := by
    intro y hy0 hy_le
    have h1ξ : (1 / 2 : ℝ) ^ N ≤ ‖(1 - ξ * y) ^ N‖ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (by norm_num) (h1ξ_pos y hy_le) N
    have h1ξ_pos' : 0 < ‖(1 - ξ * y) ^ N‖ := lt_of_lt_of_le (by positivity) h1ξ
    have ht_le : ‖t.eval y‖ ≤ max C₁ 0 :=
      (hC₁ (Set.mem_image_of_mem _ (Metric.mem_closedBall.mpr (by simpa using hy_le)))).trans
        (le_max_left _ _)
    have hω_le : ‖ω * q ^ S * (ξ - y) ^ N‖ ≤ max C₂ 0 :=
      (hC₂ (Set.mem_image_of_mem _ (Metric.mem_closedBall.mpr (by simpa using hy_le)))).trans
        (le_max_left _ _)
    have hTQ_y := hTQ y hy0
    have hmul_le : ‖(1 - ξ * y) ^ N‖ * ‖Q_fun (q * y)‖ ≤
        (max C₁ 0 + max C₂ 0) * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ := by
      have heq : (1 - ξ * y) ^ N * Q_fun (q * y) =
          t.eval y * Q_fun y - ω * q ^ S * (ξ - y) ^ N * Q_fun (y / q) := by
        linear_combination -hTQ_y
      calc ‖(1 - ξ * y) ^ N‖ * ‖Q_fun (q * y)‖
          = ‖(1 - ξ * y) ^ N * Q_fun (q * y)‖ := (norm_mul _ _).symm
        _ = ‖t.eval y * Q_fun y - ω * q ^ S * (ξ - y) ^ N * Q_fun (y / q)‖ := by rw [heq]
        _ ≤ ‖t.eval y * Q_fun y‖ + ‖ω * q ^ S * (ξ - y) ^ N * Q_fun (y / q)‖ := norm_sub_le _ _
        _ = ‖t.eval y‖ * ‖Q_fun y‖ + ‖ω * q ^ S * (ξ - y) ^ N‖ * ‖Q_fun (y / q)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ max C₁ 0 * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ +
              max C₂ 0 * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ :=
            add_le_add
              (mul_le_mul ht_le (le_max_left _ _) (norm_nonneg _) (le_max_right _ _))
              (mul_le_mul hω_le (le_max_right _ _) (norm_nonneg _) (le_max_right _ _))
        _ = (max C₁ 0 + max C₂ 0) * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ := by ring
    have hinv_le : (‖(1 - ξ * y) ^ N‖)⁻¹ ≤ 2 ^ N := by
      calc (‖(1 - ξ * y) ^ N‖)⁻¹ ≤ ((1 / 2 : ℝ) ^ N)⁻¹ :=
            inv_anti₀ (by positivity) h1ξ
        _ = ((1 / 2 : ℝ)⁻¹) ^ N := (inv_pow (1 / 2 : ℝ) N).symm
        _ = 2 ^ N := by norm_num
    calc ‖Q_fun (q * y)‖
        = (‖(1 - ξ * y) ^ N‖)⁻¹ * (‖(1 - ξ * y) ^ N‖ * ‖Q_fun (q * y)‖) := by
          rw [inv_mul_cancel_left₀ h1ξ_pos'.ne']
      _ ≤ 2 ^ N * ((max C₁ 0 + max C₂ 0) * max ‖Q_fun y‖ ‖Q_fun (y / q)‖) :=
          mul_le_mul hinv_le hmul_le (by positivity) (by positivity)
      _ = (2 ^ N * (max C₁ 0 + max C₂ 0)) * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ := by ring
      _ ≤ C * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (le_trans (norm_nonneg _) (le_max_left _ _))
  have hshell : ∀ m : ℕ, ∀ x : ℂ,
      ‖q‖ ^ (m + 1) * r₀ ≤ ‖x‖ → ‖x‖ ≤ r₀ / ‖q‖ → ‖Q_fun x‖ ≤ M * C ^ m := by
    intro m
    induction m with
    | zero =>
      intro x hx1 hx2
      simp only [zero_add, pow_one, pow_zero, mul_one] at hx1 ⊢
      exact hM_bound x ⟨by simpa using hx2, by simpa using hx1⟩
    | succ m ih =>
      intro x hx1 hx2
      by_cases hprev : ‖q‖ ^ (m + 1) * r₀ ≤ ‖x‖
      · calc ‖Q_fun x‖ ≤ M * C ^ m := ih x hprev hx2
          _ = M * C ^ m * 1 := by ring
          _ ≤ M * C ^ m * C := mul_le_mul_of_nonneg_left hC_ge_one (by positivity)
          _ = M * C ^ (m + 1) := by rw [pow_succ]; ring
      · push Not at hprev
        let y : ℂ := x / q
        have hy0 : y ≠ 0 := by
          intro hy
          have hpos : 0 < ‖q‖ ^ (m + 2) * r₀ := mul_pos (pow_pos hnq0 _) hr₀_pos
          have hx0 : x = 0 := (div_eq_zero_iff.mp hy).resolve_right hq0
          rw [hx0, norm_zero] at hx1
          linarith
        have hy_lo : ‖q‖ ^ (m + 1) * r₀ ≤ ‖y‖ := by
          dsimp only [y]
          rw [norm_div, le_div_iff₀ hnq0]
          calc ‖q‖ ^ (m + 1) * r₀ * ‖q‖ = ‖q‖ ^ (m + 2) * r₀ := by rw [pow_succ]; ring
            _ ≤ ‖x‖ := hx1
        have hy_hi : ‖y‖ ≤ r₀ := by
          dsimp only [y]
          rw [norm_div, div_le_iff₀ hnq0]
          calc ‖x‖ ≤ ‖q‖ ^ (m + 1) * r₀ := hprev.le
            _ = (‖q‖ ^ m * r₀) * ‖q‖ := by rw [pow_succ]; ring
            _ ≤ r₀ * ‖q‖ := mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left hr₀_pos.le (pow_le_one₀ hnq0.le hq1.le)) hnq0.le
        have hy_hi2 : ‖y‖ ≤ r₀ / ‖q‖ :=
          hy_hi.trans (le_div_self hr₀_pos.le hnq0 hq1.le)
        have hyq_lo : ‖q‖ ^ (m + 1) * r₀ ≤ ‖y / q‖ := by
          calc ‖q‖ ^ (m + 1) * r₀ ≤ ‖y‖ := hy_lo
            _ ≤ ‖y‖ / ‖q‖ := le_div_self (norm_nonneg y) hnq0 hq1.le
            _ = ‖y / q‖ := (norm_div y q).symm
        have hyq_hi : ‖y / q‖ ≤ r₀ / ‖q‖ := by
          rw [norm_div]
          exact div_le_div_of_nonneg_right hy_hi hnq0.le
        have hqy_eq : q * y = x := mul_div_cancel₀ x hq0
        calc ‖Q_fun x‖ = ‖Q_fun (q * y)‖ := by rw [hqy_eq]
          _ ≤ C * max ‖Q_fun y‖ ‖Q_fun (y / q)‖ := hstep_in y hy0 hy_hi
          _ ≤ C * (M * C ^ m) :=
            mul_le_mul_of_nonneg_left (max_le (ih y hy_lo hy_hi2) (ih (y / q) hyq_lo hyq_hi))
              (by positivity)
          _ = M * C ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt C (one_lt_inv₀ hnq0 |>.mpr hq1)
  have hK_ge : C ≤ (‖q‖⁻¹) ^ K := hK.le
  have hdown : ∀ j ≤ K, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ x : ℂ, x ≠ 0 → g x = x ^ (K - j) * Q_fun x := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      let fK : ℂ → ℂ := fun x ↦ x ^ K * Q_fun x
      have hfK_diff : DifferentiableOn ℂ fK (Metric.ball (0 : ℂ) r₀ \ {0}) := by
        intro x hx
        exact ((differentiableAt_id.pow K).mul
          (hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hx.2))).differentiableWithinAt
      have hfK_bdd : BddAbove (norm ∘ fK '' (Metric.ball (0 : ℂ) r₀ \ {0})) := by
        refine ⟨M * r₀ ^ K, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [Metric.mem_ball, dist_zero_right, Set.mem_sdiff,
          Set.mem_singleton_iff] at hx
        have hx0 : x ≠ 0 := hx.2
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have ht_zero : Tendsto (fun m : ℕ ↦ ‖q‖ ^ (m + 1) * r₀) atTop (nhds 0) := by
          simpa using ((tendsto_add_atTop_iff_nat 1).mpr
            (tendsto_pow_atTop_nhds_zero_of_lt_one hnq0.le hq1)).mul_const r₀
        have hex : ∃ m : ℕ, ‖q‖ ^ (m + 1) * r₀ ≤ ‖x‖ :=
          (ht_zero.eventually (Iio_mem_nhds hnx)).exists.imp fun _ hm ↦ hm.le
        classical
        let m := Nat.find hex
        have hm_spec : ‖q‖ ^ (m + 1) * r₀ ≤ ‖x‖ := Nat.find_spec hex
        have hx_hi2 : ‖x‖ ≤ r₀ / ‖q‖ :=
          hx.1.le.trans (le_div_self hr₀_pos.le hnq0 hq1.le)
        have hQx : ‖Q_fun x‖ ≤ M * C ^ m := hshell m x hm_spec hx_hi2
        have hCm : ‖x‖ ^ K * C ^ m ≤ r₀ ^ K := by
          by_cases hm0 : m = 0
          · rw [hm0, pow_zero, mul_one]
            exact pow_le_pow_left₀ (norm_nonneg x) hx.1.le K
          · have hm_lt : ‖x‖ < ‖q‖ ^ m * r₀ := by
              have hmin := Nat.find_min hex (show m - 1 < m from
                Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
              push Not at hmin
              rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)] at hmin
            have hpow_le : ‖x‖ ^ K ≤ (‖q‖ ^ m * r₀) ^ K :=
              pow_le_pow_left₀ (norm_nonneg x) hm_lt.le K
            have hCK : C ^ m ≤ ((‖q‖⁻¹) ^ K) ^ m := pow_le_pow_left₀ (by positivity) hK_ge m
            have hqq : ‖q‖ ^ m * (‖q‖⁻¹) ^ m = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hnq0.ne', one_pow]
            calc ‖x‖ ^ K * C ^ m
                ≤ (‖q‖ ^ m * r₀) ^ K * ((‖q‖⁻¹) ^ K) ^ m :=
                  mul_le_mul hpow_le hCK (by positivity) (by positivity)
              _ = (‖q‖ ^ m * (‖q‖⁻¹) ^ m) ^ K * r₀ ^ K := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K m]
                  ring
              _ = r₀ ^ K := by rw [hqq, one_pow, one_mul]
        dsimp only [Function.comp_apply, fK]
        rw [norm_mul, norm_pow]
        calc ‖x‖ ^ K * ‖Q_fun x‖ ≤ ‖x‖ ^ K * (M * C ^ m) :=
              mul_le_mul_of_nonneg_left hQx (by positivity)
          _ = M * (‖x‖ ^ K * C ^ m) := by ring
          _ ≤ M * r₀ ^ K := mul_le_mul_of_nonneg_left hCm hM_nonneg
      have hupd_ball := Complex.differentiableOn_update_limUnder_of_bddAbove
        (Metric.ball_mem_nhds (0 : ℂ) hr₀_pos) hfK_diff hfK_bdd
      let g₀ : ℂ → ℂ := Function.update fK 0 (limUnder (nhdsWithin (0 : ℂ) {0}ᶜ) fK)
      refine ⟨g₀, fun x ↦ ?_, fun x hx0 ↦ ?_⟩
      · by_cases hx : x = 0
        · subst hx
          exact hupd_ball.differentiableAt (Metric.ball_mem_nhds (0 : ℂ) hr₀_pos)
        · have h_ev : ∀ᶠ y in nhds x, g₀ y = fK y := by
            filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
            exact Function.update_of_ne hy _ _
          exact (((differentiableAt_id.pow K).mul
            (hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hx))).congr_of_eventuallyEq
            h_ev)
      · exact Function.update_of_ne hx0 _ _
    | succ j ih =>
      intro hjK
      obtain ⟨g, hg_diff, hg_eq⟩ := ih (Nat.le_of_succ_le hjK)
      let k : ℕ := K - j
      have hk_pos : 1 ≤ k := by dsimp only [k]; omega
      have hk_sub : K - (j + 1) = k - 1 := by dsimp only [k]; omega
      have hg0 : g 0 = 0 := by
        have hrel : ∀ x : ℂ, x ≠ 0 →
            t.eval x * g x =
              (1 - ξ * x) ^ N * q ^ (-(k : ℤ)) * g (q * x) +
                ω * q ^ S * (ξ - x) ^ N * q ^ k * g (x / q) := by
          intro x hx0
          have hqx0 : q * x ≠ 0 := mul_ne_zero hq0 hx0
          have hxq0 : x / q ≠ 0 := div_ne_zero hx0 hq0
          rw [hg_eq x hx0, hg_eq (q * x) hqx0, hg_eq (x / q) hxq0]
          have hTQ_x := hTQ x hx0
          have hpow1 : (q * x) ^ k = q ^ k * x ^ k := mul_pow q x k
          have hpow2 : (x / q) ^ k = x ^ k / q ^ k := div_pow x q k
          rw [hpow1, hpow2, zpow_neg, zpow_natCast]
          have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
          calc t.eval x * (x ^ k * Q_fun x)
              = x ^ k * (t.eval x * Q_fun x) := by ring
            _ = x ^ k * ((1 - ξ * x) ^ N * Q_fun (q * x) +
                  ω * q ^ S * (ξ - x) ^ N * Q_fun (x / q)) := by rw [hTQ_x]
            _ = (1 - ξ * x) ^ N * (q ^ k)⁻¹ * (q ^ k * x ^ k * Q_fun (q * x)) +
                  ω * q ^ S * (ξ - x) ^ N * q ^ k * (x ^ k / q ^ k * Q_fun (x / q)) := by
                field_simp [hqk0]
        let lhs : ℂ → ℂ := fun x ↦ t.eval x * g x
        let rhs : ℂ → ℂ := fun x ↦
          (1 - ξ * x) ^ N * q ^ (-(k : ℤ)) * g (q * x) +
            ω * q ^ S * (ξ - x) ^ N * q ^ k * g (x / q)
        have hlhs_cont : Continuous lhs := t.continuous.mul hg_diff.continuous
        have hrhs_cont : Continuous rhs :=
          ((((continuous_const.sub (continuous_const.mul continuous_id)).pow N).mul
            continuous_const).mul
            (hg_diff.continuous.comp (continuous_const.mul continuous_id))).add
          ((((continuous_const.mul ((continuous_const.sub continuous_id).pow N)).mul
            continuous_const).mul (hg_diff.continuous.comp (continuous_id.div_const q))))
        have heq_all : lhs = rhs := by
          refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hlhs_cont hrhs_cont fun x hx ↦ ?_
          exact hrel x hx
        have hev0 := congrFun heq_all 0
        dsimp only [lhs, rhs] at hev0
        simp only [mul_zero, sub_zero, one_pow, one_mul, zero_div] at hev0
        have ht0 : t.eval 0 = 1 + ω * q ^ S * ξ ^ N := by
          rw [← coeff_zero_eq_eval_zero, (isTransferMatrix_iff.mp ht).2.2.1]
        rw [ht0] at hev0
        have hfac : (1 - q ^ (-(k : ℤ))) * (1 - ω * q ^ (S + k) * ξ ^ N) * g 0 = 0 := by
          have hqk_cancel : q ^ (-(k : ℤ)) * q ^ k = 1 := by
            rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hq0)]
          calc (1 - q ^ (-(k : ℤ))) * (1 - ω * q ^ (S + k) * ξ ^ N) * g 0
              = (1 + ω * q ^ S * ξ ^ N) * g 0 -
                  (q ^ (-(k : ℤ)) * g 0 + ω * q ^ S * ξ ^ N * q ^ k * g 0) -
                  (1 - q ^ (-(k : ℤ)) * q ^ k) * (ω * q ^ S * ξ ^ N * g 0) := by
                rw [pow_add]
                ring
            _ = 0 := by rw [hqk_cancel, sub_self, zero_mul, sub_zero, sub_eq_zero.mpr hev0]
        have h1qk : 1 - q ^ (-(k : ℤ)) ≠ 0 := by
          intro h0
          have hnorm : ‖q ^ (-(k : ℤ))‖ = 1 := by
            have : q ^ (-(k : ℤ)) = 1 := (sub_eq_zero.mp h0).symm
            rw [this, norm_one]
          rw [norm_zpow, zpow_neg, zpow_natCast, inv_eq_one] at hnorm
          have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ hnq0.le hq1 (by omega)
          linarith
        have h1res : 1 - ω * q ^ (S + k) * ξ ^ N ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (hres k hk_pos))
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h1qk h1res)
      refine ⟨dslope g 0, fun x ↦ ((hg_diff.analyticAt x).dslope 0).differentiableAt,
        fun x hx0 ↦ ?_⟩
      rw [dslope_of_ne g hx0, slope_def_field, hg0, sub_zero, sub_zero, hg_eq x hx0, hk_sub]
      change x ^ k * Q_fun x / x = x ^ (k - 1) * Q_fun x
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos) with ⟨k', hk'⟩
      rw [hk', Nat.succ_sub_one, pow_succ']
      field_simp [hx0]
  obtain ⟨Q_entire, hQ_ent_diff, hQ_ent_eq⟩ := hdown K le_rfl
  refine ⟨Q_entire, hQ_ent_diff, fun x hx0 ↦ ?_⟩
  simpa using hQ_ent_eq x hx0

/-! ### Polynomial growth at $\infty$, Liouville's theorem, and degree bound $\le S$ -/

private lemma exists_poly_of_entire_baxterTQ {t : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {Q_entire : ℂ → ℂ} (hdiff : Differentiable ℂ Q_entire)
    (hTQ : ∀ x : ℂ, x ≠ 0 →
      t.eval x * Q_entire x =
        (1 - ξ * x) ^ N * Q_entire (q * x) + ω * q ^ S * (ξ - x) ^ N * Q_entire (x / q)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ S ∧ ∀ x : ℂ, Q_entire x = Q.eval x := by
  have hnq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let R₀ : ℝ := max 1 (2 * ‖ξ‖ + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hξy_ge : ∀ y : ℂ, R₀ ≤ ‖y‖ → (1 / 2 : ℝ) * ‖y‖ ≤ ‖ξ - y‖ := by
    intro y hy
    have h2ξ : 2 * ‖ξ‖ ≤ R₀ := by
      have : 2 * ‖ξ‖ + 1 ≤ R₀ := le_max_right _ _
      linarith
    calc (1 / 2 : ℝ) * ‖y‖ = ‖y‖ - (1 / 2 : ℝ) * ‖y‖ := by ring
      _ ≤ ‖y‖ - (1 / 2 : ℝ) * R₀ := sub_le_sub_left (by linarith) _
      _ ≤ ‖y‖ - ‖ξ‖ := sub_le_sub_left (by linarith) _
      _ ≤ ‖ξ - y‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y ξ
  let A_out : Set ℂ := Metric.closedBall (0 : ℂ) (R₀ / ‖q‖) \ Metric.ball 0 (‖q‖ * R₀)
  have hA_comp : IsCompact A_out :=
    (isCompact_closedBall (0 : ℂ) (R₀ / ‖q‖)).diff Metric.isOpen_ball
  obtain ⟨M₀, hM₀⟩ := hA_comp.bddAbove_image hdiff.continuous.norm.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ x ∈ A_out, ‖Q_entire x‖ ≤ M := fun x hx ↦
    (hM₀ (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  let Ct : ℝ := ∑ i ∈ Finset.range (t.natDegree + 1), ‖t.coeff i‖
  have ht_asymp : ∀ y : ℂ, R₀ ≤ ‖y‖ → ‖t.eval y‖ ≤ Ct * ‖y‖ ^ N := by
    intro y hy
    have hy1 : 1 ≤ ‖y‖ := hR₀_ge1.trans hy
    rw [t.eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (t.natDegree + 1), t.coeff i * y ^ i‖
        ≤ ∑ i ∈ Finset.range (t.natDegree + 1), ‖t.coeff i * y ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (t.natDegree + 1), ‖t.coeff i‖ * ‖y‖ ^ i := by
          simp [norm_pow]
      _ ≤ ∑ i ∈ Finset.range (t.natDegree + 1), ‖t.coeff i‖ * ‖y‖ ^ N := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN : i ≤ N := by
            have := Finset.mem_range.mp hi
            have := (isTransferMatrix_iff.mp ht).2.1
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 hiN) (norm_nonneg _)
      _ = Ct * ‖y‖ ^ N := by rw [← Finset.sum_mul]
  let c_low : ℝ := ‖ω‖ * ‖q‖ ^ S * (1 / 2 : ℝ) ^ N
  have hc_low_pos : 0 < c_low :=
    mul_pos (mul_pos (norm_pos_iff.mpr hω) (pow_pos hnq0 S)) (by positivity)
  let C' : ℝ := max 1 ((Ct + (1 + ‖ξ‖) ^ N) / c_low)
  have hC'_ge_one : 1 ≤ C' := le_max_left _ _
  have hstep_out : ∀ y : ℂ, R₀ ≤ ‖y‖ →
      ‖Q_entire (y / q)‖ ≤ C' * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro hy0
      rw [hy0, norm_zero] at hy
      linarith
    have hy1 : 1 ≤ ‖y‖ := hR₀_ge1.trans hy
    have hyN_pos : 0 < ‖y‖ ^ N := pow_pos (lt_of_lt_of_le zero_lt_one hy1) N
    have h1ξ_le : ‖(1 - ξ * y) ^ N‖ ≤ (1 + ‖ξ‖) ^ N * ‖y‖ ^ N := by
      have h1 : ‖1 - ξ * y‖ ≤ (1 + ‖ξ‖) * ‖y‖ := by
        calc ‖1 - ξ * y‖ ≤ ‖(1 : ℂ)‖ + ‖ξ * y‖ := norm_sub_le _ _
          _ = 1 + ‖ξ‖ * ‖y‖ := by rw [norm_one, norm_mul]
          _ ≤ ‖y‖ + ‖ξ‖ * ‖y‖ := by gcongr
          _ = (1 + ‖ξ‖) * ‖y‖ := by ring
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 N
    have hden_ge : c_low * ‖y‖ ^ N ≤ ‖ω * q ^ S * (ξ - y) ^ N‖ := by
      have h1 : (1 / 2 : ℝ) ^ N * ‖y‖ ^ N ≤ ‖ξ - y‖ ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hξy_ge y hy) N
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      dsimp only [c_low]
      calc ‖ω‖ * ‖q‖ ^ S * (1 / 2 : ℝ) ^ N * ‖y‖ ^ N
          = (‖ω‖ * ‖q‖ ^ S) * ((1 / 2 : ℝ) ^ N * ‖y‖ ^ N) := by ring
        _ ≤ (‖ω‖ * ‖q‖ ^ S) * ‖ξ - y‖ ^ N :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hTQ_y := hTQ y hy0
    have hmul_le : (c_low * ‖y‖ ^ N) * ‖Q_entire (y / q)‖ ≤
        (Ct + (1 + ‖ξ‖) ^ N) * ‖y‖ ^ N * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ := by
      have heq : ω * q ^ S * (ξ - y) ^ N * Q_entire (y / q) =
          t.eval y * Q_entire y - (1 - ξ * y) ^ N * Q_entire (q * y) := by
        linear_combination -hTQ_y
      calc (c_low * ‖y‖ ^ N) * ‖Q_entire (y / q)‖
          ≤ ‖ω * q ^ S * (ξ - y) ^ N‖ * ‖Q_entire (y / q)‖ :=
            mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)
        _ = ‖ω * q ^ S * (ξ - y) ^ N * Q_entire (y / q)‖ := (norm_mul _ _).symm
        _ = ‖t.eval y * Q_entire y - (1 - ξ * y) ^ N * Q_entire (q * y)‖ := by rw [heq]
        _ ≤ ‖t.eval y * Q_entire y‖ + ‖(1 - ξ * y) ^ N * Q_entire (q * y)‖ := norm_sub_le _ _
        _ = ‖t.eval y‖ * ‖Q_entire y‖ + ‖(1 - ξ * y) ^ N‖ * ‖Q_entire (q * y)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (Ct * ‖y‖ ^ N) * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ +
              ((1 + ‖ξ‖) ^ N * ‖y‖ ^ N) * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ :=
            add_le_add
              (mul_le_mul (ht_asymp y hy) (le_max_left _ _) (norm_nonneg _) (by positivity))
              (mul_le_mul h1ξ_le (le_max_right _ _) (norm_nonneg _) (by positivity))
        _ = (Ct + (1 + ‖ξ‖) ^ N) * ‖y‖ ^ N * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ := by ring
    have hdiv_le : ‖Q_entire (y / q)‖ ≤
        ((Ct + (1 + ‖ξ‖) ^ N) / c_low) * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_low_pos]
      have hmul' : (‖Q_entire (y / q)‖ * c_low) * ‖y‖ ^ N ≤
          ((Ct + (1 + ‖ξ‖) ^ N) * max ‖Q_entire y‖ ‖Q_entire (q * y)‖) * ‖y‖ ^ N := by
        calc (‖Q_entire (y / q)‖ * c_low) * ‖y‖ ^ N
            = (c_low * ‖y‖ ^ N) * ‖Q_entire (y / q)‖ := by ring
          _ ≤ (Ct + (1 + ‖ξ‖) ^ N) * ‖y‖ ^ N * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ := hmul_le
          _ = ((Ct + (1 + ‖ξ‖) ^ N) * max ‖Q_entire y‖ ‖Q_entire (q * y)‖) * ‖y‖ ^ N := by ring
      exact le_of_mul_le_mul_right hmul' hyN_pos
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (le_trans (norm_nonneg _) (le_max_left _ _)))
  have hshell_out : ∀ m : ℕ, ∀ x : ℂ,
      ‖q‖ * R₀ ≤ ‖x‖ → ‖x‖ ≤ R₀ / ‖q‖ ^ (m + 1) → ‖Q_entire x‖ ≤ M * C' ^ m := by
    intro m
    induction m with
    | zero =>
      intro x hx1 hx2
      simp only [zero_add, pow_one, pow_zero, mul_one] at hx2 ⊢
      exact hM_bound x ⟨by simpa using hx2, by simpa using hx1⟩
    | succ m ih =>
      intro x hx1 hx2
      by_cases hprev : ‖x‖ ≤ R₀ / ‖q‖ ^ (m + 1)
      · calc ‖Q_entire x‖ ≤ M * C' ^ m := ih x hx1 hprev
          _ = M * C' ^ m * 1 := by ring
          _ ≤ M * C' ^ m * C' := mul_le_mul_of_nonneg_left hC'_ge_one (by positivity)
          _ = M * C' ^ (m + 1) := by rw [pow_succ]; ring
      · push Not at hprev
        let y : ℂ := q * x
        have hy_ge_R₀ : R₀ ≤ ‖y‖ := by
          dsimp only [y]
          rw [norm_mul]
          have h1 : R₀ / ‖q‖ ^ m < ‖q‖ * ‖x‖ := by
            rw [div_lt_iff₀ (pow_pos hnq0 m)]
            calc R₀ < ‖x‖ * ‖q‖ ^ (m + 1) := (div_lt_iff₀ (pow_pos hnq0 (m + 1))).mp hprev
              _ = ‖q‖ * ‖x‖ * ‖q‖ ^ m := by rw [pow_succ]; ring
          have h2 : R₀ ≤ R₀ / ‖q‖ ^ m :=
            le_div_self hR₀_pos.le (pow_pos hnq0 m) (pow_le_one₀ hnq0.le hq1.le)
          linarith
        have hy_lo : ‖q‖ * R₀ ≤ ‖y‖ :=
          (mul_le_of_le_one_left hR₀_pos.le hq1.le).trans hy_ge_R₀
        have hy_hi : ‖y‖ ≤ R₀ / ‖q‖ ^ (m + 1) := by
          dsimp only [y]
          rw [norm_mul, le_div_iff₀ (pow_pos hnq0 (m + 1))]
          calc ‖q‖ * ‖x‖ * ‖q‖ ^ (m + 1) = ‖x‖ * ‖q‖ ^ (m + 2) := by rw [pow_succ']; ring
            _ ≤ R₀ := (le_div_iff₀ (pow_pos hnq0 (m + 2))).mp hx2
        have hqy_lo : ‖q‖ * R₀ ≤ ‖q * y‖ := by
          dsimp only [y]
          rw [norm_mul, norm_mul]
          have hlt : R₀ < ‖q‖ * ‖x‖ := lt_of_le_of_lt
            (le_div_self hR₀_pos.le (pow_pos hnq0 m) (pow_le_one₀ hnq0.le hq1.le))
            (by
              rw [div_lt_iff₀ (pow_pos hnq0 m)]
              calc R₀ < ‖x‖ * ‖q‖ ^ (m + 1) := (div_lt_iff₀ (pow_pos hnq0 (m + 1))).mp hprev
                _ = ‖q‖ * ‖x‖ * ‖q‖ ^ m := by rw [pow_succ]; ring)
          exact (mul_lt_mul_of_pos_left hlt hnq0).le
        have hqy_hi : ‖q * y‖ ≤ R₀ / ‖q‖ ^ (m + 1) := by
          calc ‖q * y‖ = ‖q‖ * ‖y‖ := norm_mul q y
            _ ≤ 1 * (R₀ / ‖q‖ ^ (m + 1)) := mul_le_mul hq1.le hy_hi (norm_nonneg y) zero_le_one
            _ = R₀ / ‖q‖ ^ (m + 1) := one_mul _
        have hyq_eq : y / q = x := mul_div_cancel_left₀ x hq0
        calc ‖Q_entire x‖ = ‖Q_entire (y / q)‖ := by rw [hyq_eq]
          _ ≤ C' * max ‖Q_entire y‖ ‖Q_entire (q * y)‖ := hstep_out y hy_ge_R₀
          _ ≤ C' * (M * C' ^ m) :=
            mul_le_mul_of_nonneg_left (max_le (ih y hy_lo hy_hi) (ih (q * y) hqy_lo hqy_hi))
              (by positivity)
          _ = M * C' ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt C' (one_lt_inv₀ hnq0 |>.mpr hq1)
  have hD_ge : C' ≤ (‖q‖⁻¹) ^ D := hD.le
  obtain ⟨M_ball, _⟩ := (isCompact_closedBall (0 : ℂ) R₀).bddAbove_image
    hdiff.continuous.norm.continuousOn
  let C_big : ℝ := max (max M_ball 0) (M * (‖q‖ * R₀)⁻¹ ^ D)
  have h_isBigO : Asymptotics.IsBigO (Bornology.cobounded ℂ) Q_entire (· ^ D) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_big, ?_⟩
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) R₀] with x hx_ge
    have hq_inv_gt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hnq0).mpr hq1
    have ht_inf : Tendsto (fun m : ℕ ↦ R₀ * (‖q‖⁻¹) ^ (m + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hR₀_pos
        ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_atTop_of_one_lt hq_inv_gt))
    have hex : ∃ m : ℕ, ‖x‖ ≤ R₀ / ‖q‖ ^ (m + 1) := by
      obtain ⟨m, hm⟩ := (ht_inf.eventually (Filter.eventually_ge_atTop ‖x‖)).exists
      refine ⟨m, ?_⟩
      rwa [div_eq_mul_inv, ← inv_pow]
    classical
    let m := Nat.find hex
    have hm_spec : ‖x‖ ≤ R₀ / ‖q‖ ^ (m + 1) := Nat.find_spec hex
    have hx_lo : ‖q‖ * R₀ ≤ ‖x‖ := (mul_le_of_le_one_left hR₀_pos.le hq1.le).trans hx_ge
    have hQx : ‖Q_entire x‖ ≤ M * C' ^ m := hshell_out m x hx_lo hm_spec
    have hCm : C' ^ m ≤ (‖q‖ * R₀)⁻¹ ^ D * ‖x‖ ^ D := by
      by_cases hm0 : m = 0
      · rw [hm0, pow_zero]
        have h1 : 1 ≤ (‖q‖ * R₀)⁻¹ * ‖x‖ := by
          rw [mul_comm, ← div_eq_mul_inv, one_le_div (mul_pos hnq0 hR₀_pos)]
          exact hx_lo
        rw [← mul_pow]
        exact one_le_pow₀ h1
      · have hm_gt : R₀ / ‖q‖ ^ m < ‖x‖ := by
          have hmin := Nat.find_min hex (show m - 1 < m from
            Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
          push Not at hmin
          rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)] at hmin
        have hpow_le : (‖q‖⁻¹) ^ m ≤ (‖q‖ * R₀)⁻¹ * ‖x‖ := by
          have h1 : R₀ * (‖q‖⁻¹) ^ m < ‖x‖ := by
            rwa [div_eq_mul_inv, ← inv_pow] at hm_gt
          have hpos : 0 < ‖q‖ * R₀ := mul_pos hnq0 hR₀_pos
          rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
          calc (‖q‖⁻¹) ^ m * (‖q‖ * R₀) = (R₀ * (‖q‖⁻¹) ^ m) * ‖q‖ := by ring
            _ ≤ ‖x‖ * 1 := mul_le_mul h1.le hq1.le hnq0.le (by positivity)
            _ = ‖x‖ := mul_one _
        calc C' ^ m ≤ ((‖q‖⁻¹) ^ D) ^ m := pow_le_pow_left₀ (by positivity) hD_ge m
          _ = ((‖q‖⁻¹) ^ m) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((‖q‖ * R₀)⁻¹ * ‖x‖) ^ D := pow_le_pow_left₀ (by positivity) hpow_le D
          _ = (‖q‖ * R₀)⁻¹ ^ D * ‖x‖ ^ D := mul_pow _ _ D
    rw [norm_pow]
    calc ‖Q_entire x‖ ≤ M * C' ^ m := hQx
      _ ≤ M * ((‖q‖ * R₀)⁻¹ ^ D * ‖x‖ ^ D) := mul_le_mul_of_nonneg_left hCm hM_nonneg
      _ = (M * (‖q‖ * R₀)⁻¹ ^ D) * ‖x‖ ^ D := by ring
      _ ≤ C_big * ‖x‖ ^ D :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg x) D)
  obtain ⟨Q, _, hQ_eval⟩ := hdiff.exists_eq_polynomial_eval_of_isBigO_pow h_isBigO
  have hQ_eval_pt : ∀ z : ℂ, Q_entire z = Q.eval z := fun z ↦ congrFun hQ_eval z
  have hQ_poly_eq : t * Q =
      (1 - C ξ * X) ^ N * Q.comp (C q * X) +
        C (ω * q ^ S) * (C ξ - X) ^ N * Q.comp (C q⁻¹ * X) := by
    apply Polynomial.funext
    intro x
    have heq_cont : Continuous (fun y : ℂ ↦ t.eval y * Q.eval y) := t.continuous.mul Q.continuous
    have hrhs_cont : Continuous (fun y : ℂ ↦
        ((1 - C ξ * X) ^ N * Q.comp (C q * X) +
          C (ω * q ^ S) * (C ξ - X) ^ N * Q.comp (C q⁻¹ * X)).eval y) :=
      Polynomial.continuous _
    have h_all := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) heq_cont hrhs_cont fun y hy ↦ ?_
    · rw [eval_mul]
      exact congrFun h_all x
    · simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow, eval_comp]
      rw [← hQ_eval_pt, ← hQ_eval_pt, ← hQ_eval_pt]
      simpa [div_eq_mul_inv, mul_comm y q⁻¹] using hTQ y hy
  have hQ_deg : Q.natDegree ≤ S := by
    by_contra hgt
    push Not at hgt
    set d := Q.natDegree
    have hcomp_lin : ∀ {c : ℂ}, c ≠ 0 →
        (Q.comp (C c * X)).natDegree ≤ d ∧ (Q.comp (C c * X)).coeff d = Q.coeff d * c ^ d := by
      intro c hc0
      have hdeg_cX : (C c * X).natDegree = 1 := natDegree_C_mul_X c hc0
      have hne_cX : (C c * X).natDegree ≠ 0 := by omega
      have hdeg_eq : (Q.comp (C c * X)).natDegree = d := by
        dsimp only [d]
        rw [natDegree_comp, hdeg_cX, mul_one]
      refine ⟨hdeg_eq.le, ?_⟩
      have hlc := leadingCoeff_comp hne_cX (p := Q)
      rw [leadingCoeff, leadingCoeff, hdeg_eq, leadingCoeff_C_mul_X] at hlc
      exact hlc
    have hcoeff_eq := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N + d)) hQ_poly_eq
    have hlhs_coeff : (t * Q).coeff (N + d) =
        ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * Q.coeff d := by
      rw [coeff_mul_add_eq_of_natDegree_le (isTransferMatrix_iff.mp ht).2.1 le_rfl,
        (isTransferMatrix_iff.mp ht).2.2.2]
    have hp1_deg : ((1 - C ξ * X) ^ N).natDegree ≤ N := by
      calc ((1 - C ξ * X) ^ N).natDegree ≤ N * (1 - C ξ * X).natDegree := natDegree_pow_le
        _ ≤ N * 1 := Nat.mul_le_mul_left N
            ((natDegree_sub_le _ _).trans
              (max_le (by simp) ((natDegree_C_mul_le ξ X).trans (by simp))))
        _ = N := mul_one N
    have hp1_coeff : ((1 - C ξ * X) ^ N).coeff N = (-ξ) ^ N := by
      have heq : (1 - C ξ * X : Polynomial ℂ) = C (-ξ) * X + C 1 := by
        simp [sub_eq_add_neg, add_comm]
      rw [heq]
      have hdeg1 : (C (-ξ) * X + C 1 : Polynomial ℂ).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le (-ξ) X).trans (by simp)) (by simp))
      have hc : (C (-ξ) * X + C 1 : Polynomial ℂ).coeff 1 = -ξ := by
        rw [coeff_add, coeff_C_mul_X, coeff_C]
        simp
      have hpow := coeff_pow_of_natDegree_le hdeg1 (m := N)
      rwa [mul_one, hc] at hpow
    have hp2_deg : ((C ξ - X) ^ N).natDegree ≤ N := by
      calc ((C ξ - X) ^ N).natDegree ≤ N * (C ξ - X).natDegree := natDegree_pow_le
        _ ≤ N * 1 := Nat.mul_le_mul_left N ((natDegree_sub_le _ _).trans (by simp))
        _ = N := mul_one N
    have hp2_coeff : ((C ξ - X) ^ N).coeff N = (-1 : ℂ) ^ N := by
      have heq : (C ξ - X : Polynomial ℂ) = C (-1 : ℂ) * X + C ξ := by
        simp [sub_eq_add_neg, add_comm]
      rw [heq]
      have hdeg1 : (C (-1 : ℂ) * X + C ξ : Polynomial ℂ).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le (-1 : ℂ) X).trans (by simp)) (by simp))
      have hc : (C (-1 : ℂ) * X + C ξ : Polynomial ℂ).coeff 1 = -1 := by
        rw [coeff_add, coeff_C_mul_X, coeff_C]
        simp
      have hpow := coeff_pow_of_natDegree_le hdeg1 (m := N)
      rwa [mul_one, hc] at hpow
    obtain ⟨hq1_deg, hq1_coeff⟩ := hcomp_lin hq0
    obtain ⟨hq2_deg, hq2_coeff⟩ := hcomp_lin (inv_ne_zero hq0)
    have hrhs1_coeff : ((1 - C ξ * X) ^ N * Q.comp (C q * X)).coeff (N + d) =
        (-ξ) ^ N * (Q.coeff d * q ^ d) := by
      rw [coeff_mul_add_eq_of_natDegree_le hp1_deg hq1_deg, hp1_coeff, hq1_coeff]
    have hrhs2_coeff :
        (C (ω * q ^ S) * (C ξ - X) ^ N * Q.comp (C q⁻¹ * X)).coeff (N + d) =
          ω * q ^ S * ((-1 : ℂ) ^ N * (Q.coeff d * (q⁻¹) ^ d)) := by
      rw [mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hp2_deg hq2_deg,
        hp2_coeff, hq2_coeff]
    rw [hlhs_coeff, coeff_add, hrhs1_coeff, hrhs2_coeff,
      show (-ξ) ^ N = (-1 : ℂ) ^ N * ξ ^ N by rw [neg_eq_neg_one_mul, mul_pow]] at hcoeff_eq
    let m : ℕ := d - S
    have hm_pos : 1 ≤ m := by dsimp only [m]; omega
    have hd_eq : d = S + m := by dsimp only [m]; omega
    have hfac : (-1 : ℂ) ^ N * ω * (1 - (q⁻¹) ^ m) * (1 - ω⁻¹ * q ^ (S + m) * ξ ^ N) *
        Q.coeff d = 0 := by
      have hq_inv_pow : q ^ S * (q⁻¹) ^ d = (q⁻¹) ^ m := by
        rw [hd_eq, pow_add, inv_pow, inv_pow]
        field_simp [pow_ne_zero S hq0, pow_ne_zero m hq0]
      have hq_cancel : q ^ (S + m) * (q⁻¹) ^ m = q ^ S := by
        rw [pow_add, inv_pow]
        field_simp [pow_ne_zero m hq0]
      calc (-1 : ℂ) ^ N * ω * (1 - (q⁻¹) ^ m) * (1 - ω⁻¹ * q ^ (S + m) * ξ ^ N) * Q.coeff d
          = (-1 : ℂ) ^ N * (ω - ω * (q⁻¹) ^ m - q ^ (S + m) * ξ ^ N +
              (q ^ (S + m) * (q⁻¹) ^ m) * ξ ^ N) * Q.coeff d := by
            field_simp [hω]
            ring
        _ = (-1 : ℂ) ^ N * (ω - ω * (q ^ S * (q⁻¹) ^ d) - q ^ d * ξ ^ N +
              q ^ S * ξ ^ N) * Q.coeff d := by
            rw [hq_inv_pow, hq_cancel, ← hd_eq]
        _ = ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * Q.coeff d -
              ((-1 : ℂ) ^ N * ξ ^ N * (Q.coeff d * q ^ d) +
                ω * q ^ S * ((-1 : ℂ) ^ N * (Q.coeff d * (q⁻¹) ^ d))) := by ring
        _ = 0 := sub_eq_zero.mpr hcoeff_eq
    have h1_neg : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have h1_qinv : 1 - (q⁻¹) ^ m ≠ 0 := by
      intro h0
      have hnorm : ‖(q⁻¹) ^ m‖ = 1 := by
        have : (q⁻¹) ^ m = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      rw [norm_pow, norm_inv] at hnorm
      have hgt1 : 1 < (‖q‖⁻¹) ^ m := one_lt_pow₀ ((one_lt_inv₀ hnq0).mpr hq1) (by omega)
      linarith
    have h1_res' : 1 - ω⁻¹ * q ^ (S + m) * ξ ^ N ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hres' m hm_pos))
    have hQd_ne : Q.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro hQ0
      have hd0 : d = 0 := by dsimp only [d]; rw [hQ0, natDegree_zero]
      omega)
    exact hQd_ne ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h1_neg hω) h1_qinv) h1_res'))
  exact ⟨Q, hQ_deg, hQ_eval_pt⟩

/-! ### Main converse spectral equivalence theorems -/

/-- **Converse spectral theorem from $q$-orbit vanishing**: if $t(x)$ is an auxiliary transfer
matrix (`IsTransferMatrix`) whose Wronskian $\Theta(x)$ has a $\theta$-function factorization
$\Theta(x) = \Theta_0 \prod_{k=0}^{N-1} \theta_q(x / z_k)$ with pairwise disjoint $q$-orbits and
`spectralNumerator` vanishes along every $q$-orbit $\{q^m z_k\}_{m \in \mathbb{Z}}$, then
`spectralCandidate` (Eq. 16) extends to a polynomial $Q(x)$ of degree at most $S$ solving
Baxter's $TQ$-equation (`BaxterTQEquation`, Eq. 1). -/
theorem baxterTQEquation_of_spectralBAE2_orbits {t : Polynomial ℂ} {q ξ ω κ' Θ_0 : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hΘ0 : Θ_0 ≠ 0) {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 →
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
        Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k))
    (hG_orbits : ∀ k : Fin N, ∀ m : ℤ,
      spectralNumerator (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S
        (q ^ m * z k) = 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ S ∧ BaxterTQEquation t Q q ξ ω N S ∧
      ∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0 →
        Q.eval x =
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x := by
  obtain ⟨Q_fun, hdiff, hcand, hTQ_compl⟩ :=
    exists_differentiableOn_compl_zero_baxterTQ_of_orbits hq0 hq1 hω ht hres hres' hΘ0 hz_ne
      hz_disj hΘ_prod hG_orbits
  obtain ⟨Q_entire, hent_diff, hent_eq⟩ :=
    exists_entire_of_differentiableOn_compl_zero_baxterTQ hq0 hq1 ht hres hdiff hTQ_compl
  have hTQ_ent : ∀ x : ℂ, x ≠ 0 →
      t.eval x * Q_entire x =
        (1 - ξ * x) ^ N * Q_entire (q * x) + ω * q ^ S * (ξ - x) ^ N * Q_entire (x / q) := by
    intro x hx
    have hqx : q * x ≠ 0 := mul_ne_zero hq0 hx
    have hxq : x / q ≠ 0 := div_ne_zero hx hq0
    rw [hent_eq x hx, hent_eq (q * x) hqx, hent_eq (x / q) hxq]
    exact hTQ_compl x hx
  obtain ⟨Q, hQdeg, hQ_eval⟩ :=
    exists_poly_of_entire_baxterTQ hq0 hq1 hω ht hres' hent_diff hTQ_ent
  refine ⟨Q, hQdeg, baxterTQEquation_iff.mpr fun x ↦ ?_, fun x hx hΘx ↦ ?_⟩
  · have heq_cont : Continuous (fun y : ℂ ↦ t.eval y * Q.eval y) := t.continuous.mul Q.continuous
    have hrhs_cont : Continuous (fun y : ℂ ↦
        (1 - ξ * y) ^ N * Q.eval (q * y) + ω * q ^ S * (ξ - y) ^ N * Q.eval (y / q)) :=
      (((continuous_const.sub (continuous_const.mul continuous_id)).pow N).mul
        (Q.continuous.comp (continuous_const.mul continuous_id))).add
      (((continuous_const.mul ((continuous_const.sub continuous_id).pow N))).mul
        (Q.continuous.comp (continuous_id.div_const q)))
    have h_all := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) heq_cont hrhs_cont fun y hy ↦ ?_
    · exact congrFun h_all x
    · rw [← hQ_eval, ← hQ_eval, ← hQ_eval]
      exact hTQ_ent y hy
  · rw [← hQ_eval, hent_eq x hx, hcand x hx hΘx]

/-- **Converse spectral equivalence (Eq. 17 $\implies$ Eq. 1)**: if $t(x)$ is an auxiliary transfer
matrix (`IsTransferMatrix`) whose Wronskian $\Theta(x)$ has a $\theta$-function factorization
$\Theta(x) = \Theta_0 \prod_{k=0}^{N-1} \theta_q(x / z_k)$ with pairwise disjoint $q$-orbits,
$\{z_k\}$ solves the alternative spectral equations `SpectralBAE2` (Eq. 17) with parameter
$\kappa'$, and the upward/downward nondegeneracy conditions hold along
$\{q^n z_k\}_{n \in \mathbb{N}}$ and $\{q^{-n} z_k\}_{n \in \mathbb{N}}$, then `spectralCandidate`
(Eq. 16) extends to a polynomial $Q(x)$ of degree at most $S$ solving Baxter's $TQ$-equation
(`BaxterTQEquation`, Eq. 1). -/
theorem spectralBAE2_implies_baxterTQEquation {t : Polynomial ℂ} {q ξ ω κ' Θ_0 : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hΘ0 : Θ_0 ≠ 0) {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 →
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
        Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k))
    (hBAE2 : SpectralBAE2 (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ κ' N S z)
    (h_up : ∀ k : Fin N, ∀ n : ℕ,
      auxH t N S q ξ ω (q ^ n * z k) ≠ 0 ∨
        (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t N S q ξ ω (q ^ n * z k) ≠ 0))
    (h_down : ∀ k : Fin N, ∀ n : ℕ,
      auxHPrime t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
        (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
          auxH t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ S ∧ BaxterTQEquation t Q q ξ ω N S ∧
      ∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0 →
        Q.eval x =
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x := by
  have hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0 := by
    intro k
    rw [hΘ_prod (z k) (hz_ne k),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ TauCeti.qTheta q (z k / z i))
        (Finset.mem_univ k),
      div_self (hz_ne k), TauCeti.qTheta_one, zero_mul, mul_zero]
  exact baxterTQEquation_of_spectralBAE2_orbits hq0 hq1 hω ht hres hres' hΘ0 hz_ne hz_disj
    hΘ_prod (spectralNumerator_eq_zero_zpow hq0 hq1 hω ht hres hres' hz_ne hz_root hBAE2 h_up
      h_down)

private lemma exists_wronskianTheta_ne_zero {q Θ_0 : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hΘ0 : Θ_0 ≠ 0) {N : ℕ} {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    {Θ : ℂ → ℂ}
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 → Θ x = Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k)) :
    ∃ x₀ : ℂ, x₀ ≠ 0 ∧ Θ x₀ ≠ 0 := by
  have huniq_m : ∀ (k : Fin N) {m₁ m₂ : ℤ},
      ‖q‖ < ‖q ^ m₁ * z k‖ → ‖q ^ m₁ * z k‖ ≤ 1 →
      ‖q‖ < ‖q ^ m₂ * z k‖ → ‖q ^ m₂ * z k‖ ≤ 1 → m₁ = m₂ := by
    have hlt_false : ∀ (k : Fin N) {a b : ℤ}, a < b →
        ‖q ^ a * z k‖ ≤ 1 → ‖q‖ < ‖q ^ b * z k‖ → False := by
      intro k a b hab ha1 hb_gt
      let d : ℕ := (b - a).toNat
      have hmul : q ^ b * z k = q ^ d * (q ^ a * z k) := by
        rw [show b = a + (d : ℤ) by dsimp only [d]; omega, zpow_add₀ hq0, zpow_natCast]; ring
      have hqd_le : ‖q‖ ^ d ≤ ‖q‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by dsimp only [d]; omega : 1 ≤ d)
      have hnorm_le : ‖q ^ b * z k‖ ≤ ‖q‖ := by
        rw [hmul, norm_mul, norm_pow]
        exact (mul_le_mul hqd_le ha1 (norm_nonneg _) (norm_nonneg q)).trans (by simp)
      linarith
    intro k m₁ m₂ hm₁_gt hm₁_le hm₂_gt hm₂_le
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact False.elim (hlt_false k hlt hm₁_le hm₂_gt)
    · rfl
    · exact False.elim (hlt_false k hgt hm₂_le hm₁_gt)
  let step : ℝ := (1 - ‖q‖) / ((N : ℝ) + 2)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hq1) (by positivity)
  let u : Fin (N + 1) → ℝ := fun i ↦ ‖q‖ + ((i.val : ℝ) + 1) * step
  let w : Fin (N + 1) → ℂ := fun i ↦ (u i : ℂ)
  have hu_gt : ∀ i : Fin (N + 1), ‖q‖ < u i := fun i ↦ by
    dsimp only [u]; linarith [mul_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1) hstep_pos]
  have hu_le : ∀ i : Fin (N + 1), u i ≤ 1 := fun i ↦ by
    dsimp only [u, step]
    have hi_le : (i.val : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast i.isLt
    have hfrac : ((i.val : ℝ) + 1) * ((1 - ‖q‖) / ((N : ℝ) + 2)) ≤ 1 - ‖q‖ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      nlinarith [sub_pos.mpr hq1]
    linarith
  have hw_norm : ∀ i : Fin (N + 1), ‖w i‖ = u i := fun i ↦ by
    simp [w, Complex.norm_real, abs_of_pos (lt_of_le_of_lt (norm_nonneg q) (hu_gt i))]
  have hw_ne : ∀ i : Fin (N + 1), w i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [hw_norm i]; exact (lt_of_le_of_lt (norm_nonneg q) (hu_gt i)).ne')
  have hw_inj : Function.Injective w := fun i₁ i₂ heq ↦ by
    have hreal : u i₁ = u i₂ := Complex.ofReal_inj.mp heq
    have hmul : ((i₁.val : ℝ) + 1) * step = ((i₂.val : ℝ) + 1) * step := by
      dsimp only [u] at hreal; linarith
    exact Fin.ext (Nat.cast_injective (R := ℝ)
      (by linarith [mul_right_cancel₀ hstep_pos.ne' hmul]))
  by_contra h_all
  push Not at h_all
  have hex_orbit : ∀ i : Fin (N + 1), ∃ k : Fin N, ∃ m : ℤ, w i = q ^ m * z k := fun i ↦ by
    have h0 := h_all (w i) (hw_ne i)
    rw [hΘ_prod (w i) (hw_ne i)] at h0
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hΘ0)
    have hm_ex : ∃ m : ℤ, w i / z k = q ^ m := by
      by_contra hnot
      push Not at hnot
      exact TauCeti.qTheta_ne_zero hq1 hnot hk0
    obtain ⟨m, hm⟩ := hm_ex
    exact ⟨k, m, (div_eq_iff (hz_ne k)).mp hm⟩
  classical
  let k_of : Fin (N + 1) → Fin N := fun i ↦ (hex_orbit i).choose
  obtain ⟨i₁, i₂, hi_ne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k_of (by simp)
  obtain ⟨m₁, hm₁⟩ := (hex_orbit i₁).choose_spec
  obtain ⟨m₂, hm₂⟩ := (hex_orbit i₂).choose_spec
  change w i₁ = q ^ m₁ * z (k_of i₁) at hm₁
  change w i₂ = q ^ m₂ * z (k_of i₂) at hm₂
  rw [hk_eq] at hm₁
  have hm_eq : m₁ = m₂ := huniq_m (k_of i₂)
    (by rw [← hm₁, hw_norm i₁]; exact hu_gt i₁) (by rw [← hm₁, hw_norm i₁]; exact hu_le i₁)
    (by rw [← hm₂, hw_norm i₂]; exact hu_gt i₂) (by rw [← hm₂, hw_norm i₂]; exact hu_le i₂)
  exact hi_ne (hw_inj (by rw [hm₁, hm₂, hm_eq]))

/-- Full converse spectral theorem from $q$-orbit vanishing when $1 - \omega q^S \xi^N \ne 0$:
constructs a polynomial $Q(x)$ of degree at most $S$ with $Q(0) = 1$ solving both Baxter's
$TQ$-equation (`BaxterTQEquation`, Eq. 1) and the Bethe-Ansatz equations
(`BetheAnsatzEquations`, Eq. 4), matching `spectralCandidate` (Eq. 16) away from zeros of
$\Theta(x)$, satisfying $Q.\mathrm{coeff}\; S \cdot \omega (1 - \omega^{-1} q^S \xi^N) =
(1 - \omega q^S \xi^N) \kappa'$, and having exact degree $\deg Q = S$ whenever $\kappa' \ne 0$
and $1 - \omega^{-1} q^S \xi^N \ne 0$. -/
theorem baxterTQEquation_of_spectralBAE2_orbits_full {t : Polynomial ℂ} {q ξ ω κ' Θ_0 : ℂ}
    {N S : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hden : 1 - ω * q ^ S * ξ ^ N ≠ 0)
    (hΘ0 : Θ_0 ≠ 0) {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 →
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
        Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k))
    (hG_orbits : ∀ k : Fin N, ∀ m : ℤ,
      spectralNumerator (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S
        (q ^ m * z k) = 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ S ∧ Q.eval 0 = 1 ∧
      BaxterTQEquation t Q q ξ ω N S ∧ BetheAnsatzEquations Q q ξ ω N S ∧
      Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) = (1 - ω * q ^ S * ξ ^ N) * κ' ∧
      (κ' ≠ 0 → 1 - ω⁻¹ * q ^ S * ξ ^ N ≠ 0 → Q.natDegree = S) ∧
      ∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0 →
        Q.eval x =
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x := by
  obtain ⟨Q, hQdeg, hTQ, hcand⟩ :=
    baxterTQEquation_of_spectralBAE2_orbits hq0 hq1 hω ht hres hres' hΘ0 hz_ne hz_disj hΘ_prod
      hG_orbits
  have hBAE : BetheAnsatzEquations Q q ξ ω N S :=
    betheAnsatzEquations_of_baxterTQEquation hTQ
  set H := auxH t N S q ξ ω
  set H' := auxHPrime t N S q ξ ω
  set Θ := wronskianTheta H H' q ξ N S
  obtain ⟨x₀, hx₀, hΘx₀⟩ := exists_wronskianTheta_ne_zero hq0 hq1 hΘ0 hz_ne hΘ_prod
  have hΘ_zpow : ∀ r : ℤ, Θ (q ^ r * x₀) ≠ 0 := by
    intro r
    induction r using Int.induction_on with
    | zero => rw [zpow_zero, one_mul]; exact hΘx₀
    | succ n ih =>
      have hxn : q ^ (n : ℤ) * x₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx₀
      have hsh : Θ (q ^ (n : ℤ) * x₀) =
          ω * (-(q ^ (n : ℤ) * x₀)) ^ N * Θ (q * (q ^ (n : ℤ) * x₀)) :=
        wronskianTheta_qShift hq0 hq1 hω ht hres hres' hxn
      have hmul : q ^ ((n : ℤ) + 1) * x₀ = q * (q ^ (n : ℤ) * x₀) := by
        rw [zpow_add_one₀ hq0]; ring
      rw [hmul]
      intro h0
      rw [h0, mul_zero] at hsh
      exact ih hsh
    | pred n ih =>
      have hxn : q ^ (-(n : ℤ) - 1) * x₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx₀
      have hsh : Θ (q ^ (-(n : ℤ) - 1) * x₀) =
          ω * (-(q ^ (-(n : ℤ) - 1) * x₀)) ^ N * Θ (q * (q ^ (-(n : ℤ) - 1) * x₀)) :=
        wronskianTheta_qShift hq0 hq1 hω ht hres hres' hxn
      have hmul : q * (q ^ (-(n : ℤ) - 1) * x₀) = q ^ (-(n : ℤ)) * x₀ := by
        rw [← mul_assoc, ← zpow_one_add₀ hq0]; ring_nf
      rw [hmul] at hsh
      rw [hsh]
      exact mul_ne_zero (mul_ne_zero hω (pow_ne_zero N (neg_ne_zero.mpr hxn))) ih
  let c₁ : ℂ := (Q.eval 0 - 1) * (1 - ω * q ^ S * ξ ^ N)
  let c₂ : ℂ := Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) - (1 - ω * q ^ S * ξ ^ N) * κ'
  have hrel : ∀ x : ℂ, x ≠ 0 → Θ x ≠ 0 →
      c₁ * (H' x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N) +
        c₂ * (x ^ S * (-x) ^ N * H x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N) = 0 := by
    intro x hx hΘx
    have hmul1 := q_mul_wronskianTheta_eq_general hq0 hq1 hω ht hres hres' hQdeg hTQ hx
    have hmul2 : Q.eval x * Θ x = spectralNumerator H H' q ξ ω κ' N S x := by
      rw [hcand x hx hΘx, spectralCandidate_apply, div_mul_cancel₀ _ hΘx]
    rw [hmul2, spectralNumerator_apply] at hmul1
    dsimp only [c₁, c₂]
    linear_combination -hmul1
  have hQ0 : Q.eval 0 = 1 := by
    by_contra hne
    have hc₁ : c₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hden
    let α : ℂ := c₂ / c₁
    have hG_nat : ∀ m : ℕ, spectralNumerator H H' q ξ ω α N S (q ^ m * x₀) = 0 := by
      intro m
      have hx : q ^ m * x₀ ≠ 0 := mul_ne_zero (pow_ne_zero m hq0) hx₀
      have hΘx : Θ (q ^ m * x₀) ≠ 0 := by simpa only [zpow_natCast] using hΘ_zpow (m : ℤ)
      have hr := hrel (q ^ m * x₀) hx hΘx
      rw [spectralNumerator_apply]
      have hdiv : c₁ * (H' (q ^ m * x₀) * (TauCeti.qPochhammerInf (ξ * (q ^ m * x₀)) q) ^ N +
          α * (q ^ m * x₀) ^ S * (-(q ^ m * x₀)) ^ N * H (q ^ m * x₀) *
            (TauCeti.qPochhammerInf (ξ / (q ^ m * x₀)) q) ^ N) = 0 := by
        dsimp only [α]
        calc c₁ * (H' (q ^ m * x₀) * (TauCeti.qPochhammerInf (ξ * (q ^ m * x₀)) q) ^ N +
              (c₂ / c₁) * (q ^ m * x₀) ^ S * (-(q ^ m * x₀)) ^ N * H (q ^ m * x₀) *
                (TauCeti.qPochhammerInf (ξ / (q ^ m * x₀)) q) ^ N)
            = c₁ * (H' (q ^ m * x₀) * (TauCeti.qPochhammerInf (ξ * (q ^ m * x₀)) q) ^ N) +
                (c₁ * (c₂ / c₁)) * ((q ^ m * x₀) ^ S * (-(q ^ m * x₀)) ^ N * H (q ^ m * x₀) *
                  (TauCeti.qPochhammerInf (ξ / (q ^ m * x₀)) q) ^ N) := by ring
          _ = c₁ * (H' (q ^ m * x₀) * (TauCeti.qPochhammerInf (ξ * (q ^ m * x₀)) q) ^ N) +
                c₂ * ((q ^ m * x₀) ^ S * (-(q ^ m * x₀)) ^ N * H (q ^ m * x₀) *
                  (TauCeti.qPochhammerInf (ξ / (q ^ m * x₀)) q) ^ N) := by
              rw [mul_div_cancel₀ _ hc₁]
          _ = 0 := hr
      rw [(mul_eq_zero.mp hdiv).resolve_left hc₁, mul_zero]
    have htend : Tendsto (fun m : ℕ ↦ ‖ξ * x₀‖ * ‖q‖ ^ m) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := ‖ξ * x₀‖)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
    let m : ℕ := M₀ + 1
    have hnorm_lt : ‖ξ * (q ^ m * x₀)‖ < 1 := by
      calc ‖ξ * (q ^ m * x₀)‖ = ‖ξ * x₀‖ * ‖q‖ ^ m := by
            rw [show ξ * (q ^ m * x₀) = (ξ * x₀) * q ^ m by ring, norm_mul, norm_pow]
        _ < 1 := hM₀ m (Nat.le_succ M₀)
    let x : ℂ := q ^ m * x₀
    have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero m hq0) hx₀
    have hx_div : x / q = q ^ M₀ * x₀ := by
      dsimp only [x, m]
      rw [pow_succ]
      field_simp [hq0]
    have hG_div : spectralNumerator H H' q ξ ω α N S (x / q) = 0 := by
      rw [hx_div]
      exact hG_nat M₀
    have hid := spectralNumerator_wronskian_shift_first H H' ξ ω α N S hq0 hq1 hx
    rw [hG_nat m, hG_div, mul_zero, mul_zero, sub_zero] at hid
    have hΘx : Θ x ≠ 0 := by simpa only [x, zpow_natCast] using hΘ_zpow (m : ℤ)
    have hpoch_ne : (TauCeti.qPochhammerInf (ξ * x) q) ^ N ≠ 0 :=
      pow_ne_zero N (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hnorm_lt)
    have hxq_ne : (-(x / q)) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr (div_ne_zero hx hq0))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hden hxq_ne) hpoch_ne) hΘx hid.symm
  have hc₂ : c₂ = 0 := by
    by_contra hc₂_ne
    have hterm2_zero : ∀ x : ℂ, x ≠ 0 → Θ x ≠ 0 →
        x ^ S * (-x) ^ N * H x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N = 0 := by
      intro x hx hΘx
      have hr := hrel x hx hΘx
      have hc₁_zero : c₁ = 0 := by simp [c₁, hQ0]
      rw [hc₁_zero, zero_mul, zero_add] at hr
      exact (mul_eq_zero.mp hr).resolve_left hc₂_ne
    have hG_diff_zpow : ∀ m : ℕ,
        spectralNumerator H H' q ξ ω 1 N S (q ^ (-(m : ℤ)) * x₀) =
          spectralNumerator H H' q ξ ω 0 N S (q ^ (-(m : ℤ)) * x₀) := by
      intro m
      have hx : q ^ (-(m : ℤ)) * x₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx₀
      have hΘx : Θ (q ^ (-(m : ℤ)) * x₀) ≠ 0 := hΘ_zpow (-(m : ℤ))
      have ht2 := hterm2_zero (q ^ (-(m : ℤ)) * x₀) hx hΘx
      rw [spectralNumerator_apply, spectralNumerator_apply, one_mul, zero_mul, zero_mul,
        zero_mul, zero_mul, add_zero, ht2, add_zero]
    have htend : Tendsto (fun m : ℕ ↦ ‖ξ / x₀‖ * ‖q‖ ^ (m + 2)) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := ‖ξ / x₀‖)).mul
        ((tendsto_add_atTop_iff_nat 2).mpr
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1))
    obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds zero_lt_one)).exists
    let x : ℂ := q ^ (-((m + 1 : ℕ) : ℤ)) * x₀
    have hx : x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx₀
    have hx_div : x / q = q ^ (-((m + 2 : ℕ) : ℤ)) * x₀ := by
      dsimp only [x]
      have hexp : (-((m + 2 : ℕ) : ℤ)) = (-((m + 1 : ℕ) : ℤ)) + (-1 : ℤ) := by omega
      rw [hexp, zpow_add₀ hq0, zpow_neg_one]
      ring
    have hnorm_lt : ‖ξ / (x / q)‖ < 1 := by
      rw [hx_div]
      have heq : ξ / (q ^ (-((m + 2 : ℕ) : ℤ)) * x₀) = (ξ / x₀) * q ^ (m + 2) := by
        rw [zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero (m + 2) hq0, hx₀]
      rw [heq, norm_mul, norm_pow]
      exact hm
    have hid1 := spectralNumerator_wronskian_shift_second H H' ξ ω 1 N S hq0 hq1 hx
    have hid0 := spectralNumerator_wronskian_shift_second H H' ξ ω 0 N S hq0 hq1 hx
    have hGx : spectralNumerator H H' q ξ ω 1 N S x =
        spectralNumerator H H' q ξ ω 0 N S x := hG_diff_zpow (m + 1)
    have hGxq : spectralNumerator H H' q ξ ω 1 N S (x / q) =
        spectralNumerator H H' q ξ ω 0 N S (x / q) := by
      rw [hx_div]; exact hG_diff_zpow (m + 2)
    rw [hGx, hGxq, hid0, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul, neg_zero] at hid1
    have hΘx : Θ x ≠ 0 := hΘ_zpow (-((m + 1 : ℕ) : ℤ))
    have hxq_ne : x / q ≠ 0 := div_ne_zero hx hq0
    have hpoch_ne : (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N ≠ 0 :=
      pow_ne_zero N (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hnorm_lt)
    have hprod_ne : (1 - ω * q ^ S * ξ ^ N) * (x / q) ^ S * (-(x / q)) ^ N *
        (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N * Θ x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hden (pow_ne_zero S hxq_ne))
        (pow_ne_zero N (neg_ne_zero.mpr hxq_ne))) hpoch_ne) hΘx
    have hprod_zero : (1 - ω * q ^ S * ξ ^ N) * (x / q) ^ S * (-(x / q)) ^ N *
        (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N * Θ x = 0 := by
      change (1 - ω * q ^ S * ξ ^ N) * (x / q) ^ S * (-(x / q)) ^ N *
        (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N * wronskianTheta H H' q ξ N S x = 0
      rw [mul_one] at hid1
      exact neg_eq_zero.mp hid1.symm
    exact hprod_ne hprod_zero
  have hcoeffS : Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) = (1 - ω * q ^ S * ξ ^ N) * κ' :=
    sub_eq_zero.mp hc₂
  have hdeg_eq : κ' ≠ 0 → 1 - ω⁻¹ * q ^ S * ξ ^ N ≠ 0 → Q.natDegree = S := by
    intro hκ' _
    have hrhs_ne : (1 - ω * q ^ S * ξ ^ N) * κ' ≠ 0 := mul_ne_zero hden hκ'
    rw [← hcoeffS] at hrhs_ne
    have hQcS : Q.coeff S ≠ 0 := fun h0 ↦ hrhs_ne (by rw [h0, zero_mul, zero_mul])
    exact natDegree_eq_of_le_of_coeff_ne_zero hQdeg hQcS
  exact ⟨Q, hQdeg, hQ0, hTQ, hBAE, hcoeffS, hdeg_eq, hcand⟩

/-- Full converse spectral equivalence (Eq. 17 $\implies$ Eqs. 1, 4, 16) when
$1 - \omega q^S \xi^N \ne 0$: from `SpectralBAE2` and upward/downward $q$-orbit nondegeneracy,
produces $Q \in \mathbb{C}[X]$ of degree $\le S$ with $Q(0) = 1$, solving both `BaxterTQEquation`
and `BetheAnsatzEquations`, agreeing with `spectralCandidate`, and having exact degree $\deg Q = S$
whenever $\kappa' \ne 0$ and $1 - \omega^{-1} q^S \xi^N \ne 0$. -/
theorem spectralBAE2_implies_baxterTQEquation_full {t : Polynomial ℂ} {q ξ ω κ' Θ_0 : ℂ}
    {N S : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hden : 1 - ω * q ^ S * ξ ^ N ≠ 0)
    (hΘ0 : Θ_0 ≠ 0) {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 →
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
        Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k))
    (hBAE2 : SpectralBAE2 (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ κ' N S z)
    (h_up : ∀ k : Fin N, ∀ n : ℕ,
      auxH t N S q ξ ω (q ^ n * z k) ≠ 0 ∨
        (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t N S q ξ ω (q ^ n * z k) ≠ 0))
    (h_down : ∀ k : Fin N, ∀ n : ℕ,
      auxHPrime t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
        (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
          auxH t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ S ∧ Q.eval 0 = 1 ∧
      BaxterTQEquation t Q q ξ ω N S ∧ BetheAnsatzEquations Q q ξ ω N S ∧
      Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) = (1 - ω * q ^ S * ξ ^ N) * κ' ∧
      (κ' ≠ 0 → 1 - ω⁻¹ * q ^ S * ξ ^ N ≠ 0 → Q.natDegree = S) ∧
      ∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0 →
        Q.eval x =
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x := by
  have hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0 := by
    intro k
    rw [hΘ_prod (z k) (hz_ne k),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ TauCeti.qTheta q (z k / z i))
        (Finset.mem_univ k),
      div_self (hz_ne k), TauCeti.qTheta_one, zero_mul, mul_zero]
  exact baxterTQEquation_of_spectralBAE2_orbits_full hq0 hq1 hω ht hres hres' hden hΘ0 hz_ne
    hz_disj hΘ_prod (spectralNumerator_eq_zero_zpow hq0 hq1 hω ht hres hres' hz_ne hz_root hBAE2
      h_up h_down)

/-- Root-only converse spectral equivalence (Eq. 17 $\implies$ Eqs. 1, 4, 14, 16) when
$1 - \omega q^S \xi^N \ne 0$: given a transfer matrix $t$ (`IsTransferMatrix`), a nonvanishing
point of $\Theta$, and $N$ nonzero roots $z_0, \dots, z_{N-1}$ of $\Theta$ in pairwise disjoint
$q$-orbits with $\prod_{k=0}^{N-1} z_k = \omega^{-1}$ solving `SpectralBAE2` and satisfying
upward/downward $q$-orbit nondegeneracy, constructs $Q \in \mathbb{C}[X]$ of degree $\le S$ with
$Q(0) = 1$ solving both `BaxterTQEquation` and `BetheAnsatzEquations` and matching
`spectralCandidate`. -/
theorem spectralBAE2_implies_baxterTQEquation_of_roots {t : Polynomial ℂ} {q ξ ω κ' : ℂ}
    {N S : ℕ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hden : 1 - ω * q ^ S * ξ ^ N ≠ 0)
    (hne : ∃ x₀ : ℂ, x₀ ≠ 0 ∧
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x₀ ≠ 0)
    {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hz_prod : (∏ k : Fin N, z k) = ω⁻¹)
    (hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0)
    (hBAE2 : SpectralBAE2 (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ κ' N S z)
    (h_up : ∀ k : Fin N, ∀ n : ℕ,
      auxH t N S q ξ ω (q ^ n * z k) ≠ 0 ∨
        (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t N S q ξ ω (q ^ n * z k) ≠ 0))
    (h_down : ∀ k : Fin N, ∀ n : ℕ,
      auxHPrime t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
        (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
          auxH t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ S ∧ Q.eval 0 = 1 ∧
      BaxterTQEquation t Q q ξ ω N S ∧ BetheAnsatzEquations Q q ξ ω N S ∧
      Q.coeff S * ω * (1 - ω⁻¹ * q ^ S * ξ ^ N) = (1 - ω * q ^ S * ξ ^ N) * κ' ∧
      (κ' ≠ 0 → 1 - ω⁻¹ * q ^ S * ξ ^ N ≠ 0 → Q.natDegree = S) ∧
      ∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0 →
        Q.eval x =
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x := by
  obtain ⟨Θ₀, hΘ₀, hΘ_prod⟩ :=
    wronskianTheta_theta_factorization_of_roots (isTransferMatrix_iff.mp ht).1 hq0 hq1 hω ht hres
      hres' hne hz_ne hz_disj hz_prod hz_root
  exact spectralBAE2_implies_baxterTQEquation_full hq0 hq1 hω ht hres hres' hden hΘ₀ hz_ne
    hz_disj hΘ_prod hBAE2 h_up h_down

end Papers.arxiv_2303_17729
