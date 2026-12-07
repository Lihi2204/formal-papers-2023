module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v3), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.DeformedBinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Convergence of the $(u,v)$-Deformed $(s,t)$-Binomial Series

This module formalizes the convergence analysis in Section 3.2 (Theorems 2 and 3, and the
$(1 \ominus_{1,v} z)^{(-1)}$ entire-convergence corollary) of Ronald Orozco López
(`arXiv:2306.07431v3`), under standard Lean axioms:
- Exact consecutive-term ratio identities for $(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$;
- Ratio-test convergence criteria in the regimes $|uv| < |t|$ (entire function),
  $|uv| = |t|$ (open convergence disk depending on
  $|q| = |\varphi'_{s,t}/\varphi_{s,t}| \lessgtr 1$),
  and $|uv| > |t|$ (convergence at $x = 0$ and divergence for $x \ne 0$) (Theorem 2);
- The classical specialization $(1 \oplus_{u,v} x)^{(\alpha)}$ (limiting case
  $(s, t) \to (2, -1)$) for $|uv| < 1$, $|uv| = 1$, and $|uv| > 1$ (Theorem 3), together with
  entire convergence of $(1 \ominus_{1,v} z)^{(-1)}$ for $|v| < 1$.
-/

namespace Papers.arxiv_2306_07431

open Filter Topology

/-! ### Private Ratio-Test and Asymptotic Helpers -/

private lemma summable_of_ratio_eventually_le {f : ℕ → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ᶠ k in atTop, ‖f (k + 1)‖ ≤ r * ‖f k‖) : Summable f := by
  rw [eventually_atTop] at h
  rcases h with ⟨N, hN⟩
  have hbound : ∀ m : ℕ, ‖f (N + m)‖ ≤ ‖f N‖ * r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hk := hN (N + k) (Nat.le_add_right N k)
      rw [Nat.add_assoc] at hk
      calc
        ‖f (N + (k + 1))‖ ≤ r * ‖f (N + k)‖ := hk
        _ ≤ r * (‖f N‖ * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = ‖f N‖ * r ^ (k + 1) := by rw [pow_succ]; ring
  have hgeom : Summable (fun m : ℕ => ‖f N‖ * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left ‖f N‖
  have hshift : Summable (fun m : ℕ => f (m + N)) := by
    have hs : Summable (fun m : ℕ => f (N + m)) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom).of_norm
    simpa [Nat.add_comm] using hs
  exact (summable_nat_add_iff N).mp hshift

private lemma not_summable_of_ratio_eventually_ge {f : ℕ → ℂ} (hne : ∀ᶠ k in atTop, f k ≠ 0)
    (h : ∀ᶠ k in atTop, ‖f k‖ ≤ ‖f (k + 1)‖) : ¬ Summable f := by
  intro hsum
  have hlim : Tendsto f atTop (nhds 0) := hsum.tendsto_atTop_zero
  have hnorm : Tendsto (fun k => ‖f k‖) atTop (nhds 0) := by
    simpa using hlim.norm
  rcases eventually_atTop.mp (hne.and h) with ⟨N, hN⟩
  have hpos : 0 < ‖f N‖ := norm_pos_iff.mpr (hN N le_rfl).1
  have hmono : ∀ m : ℕ, ‖f N‖ ≤ ‖f (N + m)‖ := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hk := (hN (N + k) (Nat.le_add_right N k)).2
      rw [Nat.add_assoc] at hk
      exact ih.trans hk
  have hev : ∀ᶠ k in atTop, ‖f N‖ ≤ ‖f k‖ := by
    rw [eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hmono m
  have hcontr : ‖f N‖ ≤ 0 := ge_of_tendsto hnorm hev
  linarith

/-- Uniform two-sided asymptotic bounds for `‖p₁^(α - k) - p₂^(α - k)‖ / ‖p₁^(k+1) - p₂^(k+1)‖`
when `0 < ‖p₂‖ < ‖p₁‖` and `0 < δ < 1`. -/
private lemma cpow_diff_quot_bounds {p₁ p₂ : ℂ} (hp₂ : p₂ ≠ 0) (hlt : ‖p₂‖ < ‖p₁‖)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ᶠ k : ℕ in atTop,
      ‖p₁ ^ (α - k) - p₂ ^ (α - k)‖ / ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖ ≤
        ((1 + δ) / (1 - δ)) * (‖p₂ ^ α‖ / ‖p₁‖) * (‖p₂‖ * ‖p₁‖)⁻¹ ^ k) ∧
    (∀ᶠ k : ℕ in atTop,
      ((1 - δ) / (1 + δ)) * (‖p₂ ^ α‖ / ‖p₁‖) * (‖p₂‖ * ‖p₁‖)⁻¹ ^ k ≤
        ‖p₁ ^ (α - k) - p₂ ^ (α - k)‖ / ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖) := by
  have hp₂_pos : 0 < ‖p₂‖ := norm_pos_iff.mpr hp₂
  have hp₁_pos : 0 < ‖p₁‖ := hp₂_pos.trans hlt
  have hp₁ : p₁ ≠ 0 := norm_ne_zero_iff.mp hp₁_pos.ne'
  have hr_lt : ‖p₂‖ / ‖p₁‖ < 1 := (div_lt_one hp₁_pos).mpr hlt
  have hr_lim : Tendsto (fun k : ℕ => (‖p₂‖ / ‖p₁‖) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt
  have hp₂_a : 0 < ‖p₂ ^ α‖ := norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hp₂))
  have heps : 0 < min δ (δ * ‖p₂ ^ α‖ / (‖p₁ ^ α‖ + 1)) := by positivity
  have hev := (tendsto_order.mp hr_lim).2 _ heps
  have hdom : ∀ᶠ k in atTop, ‖p₁ ^ α‖ * (‖p₁‖ ^ k)⁻¹ ≤ δ * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ := by
    refine hev.mono fun k hk => ?_
    have hk2 : (‖p₂‖ / ‖p₁‖) ^ k < δ * ‖p₂ ^ α‖ / (‖p₁ ^ α‖ + 1) :=
      lt_of_lt_of_le hk (min_le_right _ _)
    rw [div_pow, div_lt_iff₀ (pow_pos hp₁_pos k)] at hk2
    have h1 : ‖p₁ ^ α‖ * ‖p₂‖ ^ k ≤
        (‖p₁ ^ α‖ / (‖p₁ ^ α‖ + 1)) * (δ * ‖p₂ ^ α‖ * ‖p₁‖ ^ k) := by
      have hm := mul_le_mul_of_nonneg_left hk2.le (norm_nonneg (p₁ ^ α))
      calc
        ‖p₁ ^ α‖ * ‖p₂‖ ^ k ≤
            ‖p₁ ^ α‖ * (δ * ‖p₂ ^ α‖ / (‖p₁ ^ α‖ + 1) * ‖p₁‖ ^ k) := hm
        _ = (‖p₁ ^ α‖ / (‖p₁ ^ α‖ + 1)) * (δ * ‖p₂ ^ α‖ * ‖p₁‖ ^ k) := by ring
    have h2 : ‖p₁ ^ α‖ / (‖p₁ ^ α‖ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : ‖p₁ ^ α‖ * ‖p₂‖ ^ k ≤ δ * ‖p₂ ^ α‖ * ‖p₁‖ ^ k :=
      h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (by simp))
    rw [← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos hp₁_pos k) (pow_pos hp₂_pos k)]
    linarith
  have hden : ∀ᶠ k in atTop,
      (1 - δ) * ‖p₁‖ ^ (k + 1) ≤ ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖ ∧
      ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖ ≤ (1 + δ) * ‖p₁‖ ^ (k + 1) := by
    refine hev.mono fun k hk => ?_
    have hk1 : (‖p₂‖ / ‖p₁‖) ^ (k + 1) ≤ δ :=
      (pow_le_pow_of_le_one (by positivity) hr_lt.le (Nat.le_succ k)).trans
        (hk.le.trans (min_le_left _ _))
    rw [div_pow, div_le_iff₀ (pow_pos hp₁_pos (k + 1))] at hk1
    have hlow := norm_sub_norm_le (p₁ ^ (k + 1)) (p₂ ^ (k + 1))
    have hhigh := norm_sub_le (p₁ ^ (k + 1)) (p₂ ^ (k + 1))
    rw [norm_pow, norm_pow] at hlow hhigh
    exact ⟨by linarith, by linarith⟩
  refine ⟨(hdom.and hden).mono fun k ⟨hm, hdl, _⟩ => ?_,
    (hdom.and hden).mono fun k ⟨hm, _, hdu⟩ => ?_⟩
  · have hnum : ‖p₁ ^ (α - k) - p₂ ^ (α - k)‖ ≤ (1 + δ) * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ := by
      rw [Complex.cpow_sub _ _ hp₁, Complex.cpow_sub _ _ hp₂, Complex.cpow_natCast,
        Complex.cpow_natCast]
      calc
        ‖p₁ ^ α / p₁ ^ k - p₂ ^ α / p₂ ^ k‖ ≤
            ‖p₁ ^ α / p₁ ^ k‖ + ‖p₂ ^ α / p₂ ^ k‖ := norm_sub_le _ _
        _ = ‖p₁ ^ α‖ * (‖p₁‖ ^ k)⁻¹ + ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ := by
          rw [norm_div, norm_div, norm_pow, norm_pow, div_eq_mul_inv, div_eq_mul_inv]
        _ ≤ δ * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ + ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ := by gcongr
        _ = (1 + δ) * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ := by ring
    have hpos_den : 0 < (1 - δ) * ‖p₁‖ ^ (k + 1) := by
      have : 0 < 1 - δ := sub_pos.mpr hδ1
      positivity
    calc
      ‖p₁ ^ (α - ↑k) - p₂ ^ (α - ↑k)‖ / ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖ ≤
          ((1 + δ) * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹) / ((1 - δ) * ‖p₁‖ ^ (k + 1)) :=
        div_le_div₀ (by positivity) hnum hpos_den hdl
      _ = ((1 + δ) / (1 - δ)) * (‖p₂ ^ α‖ / ‖p₁‖) * (‖p₂‖ * ‖p₁‖)⁻¹ ^ k := by
        rw [pow_succ, mul_inv, mul_pow, inv_pow, inv_pow]
        field_simp [hp₁_pos.ne', (pow_pos hp₂_pos k).ne', (pow_pos hp₁_pos k).ne',
          (sub_ne_zero.mpr hδ1.ne')]
  · have hnum : (1 - δ) * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹ ≤ ‖p₁ ^ (α - k) - p₂ ^ (α - k)‖ := by
      rw [Complex.cpow_sub _ _ hp₁, Complex.cpow_sub _ _ hp₂, Complex.cpow_natCast,
        Complex.cpow_natCast]
      have htri := norm_sub_norm_le (p₂ ^ α / p₂ ^ k) (p₁ ^ α / p₁ ^ k)
      rw [norm_sub_rev, norm_div, norm_div, norm_pow, norm_pow, div_eq_mul_inv,
        div_eq_mul_inv] at htri
      linarith
    have hpos_den : 0 < ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖ := by
      have htri := norm_sub_norm_le (p₁ ^ (k + 1)) (p₂ ^ (k + 1))
      rw [norm_pow, norm_pow] at htri
      have hp : ‖p₂‖ ^ (k + 1) < ‖p₁‖ ^ (k + 1) :=
        pow_lt_pow_left₀ hlt hp₂_pos.le (Nat.succ_ne_zero k)
      linarith
    calc
      ((1 - δ) / (1 + δ)) * (‖p₂ ^ α‖ / ‖p₁‖) * (‖p₂‖ * ‖p₁‖)⁻¹ ^ k =
          ((1 - δ) * ‖p₂ ^ α‖ * (‖p₂‖ ^ k)⁻¹) / ((1 + δ) * ‖p₁‖ ^ (k + 1)) := by
        rw [pow_succ, mul_inv, mul_pow, inv_pow, inv_pow]
        field_simp [hp₁_pos.ne', (pow_pos hp₂_pos k).ne', (pow_pos hp₁_pos k).ne']
      _ ≤ ‖p₁ ^ (α - ↑k) - p₂ ^ (α - ↑k)‖ / ‖p₁ ^ (k + 1) - p₂ ^ (k + 1)‖ :=
        div_le_div₀ (by positivity) hnum hpos_den hdu

public section

/-! ### Section 3.2: Convergence of the $(u,v)$-Deformed $(s,t)$-Binomial Series -/

/-- The $k$-th coefficient $\fibonomial{\alpha}{k}_{s,t} u^{\binom{\alpha-k}{2}} v^{\binom{k}{2}}$
of $(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$. -/
noncomputable def deformedBinomCoeff (s t u v α : ℂ) (k : ℕ) : ℂ :=
  fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k

lemma deformedBinomCoeff_def (s t u v α : ℂ) (k : ℕ) :
    deformedBinomCoeff s t u v α k =
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k := by rfl

lemma deformedBinomSeries_one_left_eq_tsum (s t u v x α : ℂ) :
    deformedBinomSeries s t u v 1 x α =
      ∑' k : ℕ, deformedBinomCoeff s t u v α k * x ^ k := by
  simp only [deformedBinomSeries_def, deformedBinomCoeff_def, Complex.one_cpow, mul_one]

/-- Any power series $\sum c_k R^k$ converging at a real radius $R$ converges at every
$z \in \mathbb{C}$ with $\lVert z \rVert < R$. -/
lemma summable_pow_of_summable_real {c : ℕ → ℂ} {R : ℝ}
    (hsum : Summable (fun k : ℕ => c k * (R : ℂ) ^ k)) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun k : ℕ => c k * z ^ k) := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  have hlim : Tendsto (fun k : ℕ => ‖c k * (R : ℂ) ^ k‖) atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 one_pos)
  have hgeom : Summable (fun k : ℕ => (‖z‖ / R) ^ k) :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr hz)
  have htail : Summable (fun k : ℕ => c (k + N) * z ^ (k + N)) := by
    refine Summable.of_norm_bounded (hgeom.comp_injective (add_left_injective N)) fun k => ?_
    have hk : ‖c (k + N) * (R : ℂ) ^ (k + N)‖ < 1 := hN (k + N) (Nat.le_add_left N k)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hk
    have hRk : (0 : ℝ) < R ^ (k + N) := pow_pos hR _
    dsimp only [Function.comp_def]
    rw [norm_mul, norm_pow, div_pow, ← mul_one ((‖z‖ ^ (k + N)) / R ^ (k + N))]
    calc
      ‖c (k + N)‖ * ‖z‖ ^ (k + N) =
          (‖c (k + N)‖ * R ^ (k + N)) * (‖z‖ ^ (k + N) / R ^ (k + N)) := by
        field_simp [hRk.ne']
      _ ≤ 1 * (‖z‖ ^ (k + N) / R ^ (k + N)) := mul_le_mul_of_nonneg_right hk.le (by positivity)
      _ = ‖z‖ ^ (k + N) / R ^ (k + N) * 1 := by ring
  exact (summable_nat_add_iff N).mp htail

/-- Term-by-term differentiability of a complex power series inside a real convergence disk
`Metric.ball 0 R`. -/
lemma hasDerivAt_tsum_pow_of_summable_real {c : ℕ → ℂ} {R : ℝ} (hR0 : 0 < R)
    (hsum : Summable (fun k : ℕ => c k * (R : ℂ) ^ k)) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (fun w : ℂ => ∑' k : ℕ, c k * w ^ k)
      (∑' k : ℕ, c (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k) z := by
  set R₁ : ℝ := (‖z‖ + R) / 2
  have hR₁0 : 0 < R₁ := by dsimp only [R₁]; linarith [norm_nonneg z]
  have hzR₁ : ‖z‖ < R₁ := by dsimp only [R₁]; linarith
  have hR₁R : R₁ < R := by dsimp only [R₁]; linarith
  have hlim : Tendsto (fun k : ℕ => ‖c k * (R : ℂ) ^ k‖) atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 one_pos)
  have hr_lt : R₁ / R < 1 := (div_lt_one hR0).mpr hR₁R
  have hlin_sum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (R₁ / R) ^ k) := by
    have hq_lim : Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (R₁ / R))
        atTop (nhds (1 * (R₁ / R))) := by
      have hk_lim : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
          atTop (nhds 1) := by
        have h1 : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
            fun k : ℕ => 1 + 1 / ((k : ℝ) + 1) := by
          ext k; push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
        rw [h1]
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact hk_lim.mul_const (R₁ / R)
    have hlt_mid : 1 * (R₁ / R) < (R₁ / R + 1) / 2 := by linarith
    refine summable_of_ratio_norm_eventually_le (r := (R₁ / R + 1) / 2)
      (by linarith) ?_
    filter_upwards [(tendsto_order.mp hq_lim).2 _ hlt_mid] with k hk
    have ha0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * (R₁ / R) ^ k := by positivity
    have ha1 : 0 ≤ ((k + 2 : ℕ) : ℝ) * (R₁ / R) ^ (k + 1) := by positivity
    rw [Real.norm_of_nonneg ha1, Real.norm_of_nonneg ha0, pow_succ]
    calc
      ((k + 2 : ℕ) : ℝ) * ((R₁ / R) ^ k * (R₁ / R)) =
          ((((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (R₁ / R)) *
            (((k + 1 : ℕ) : ℝ) * (R₁ / R) ^ k) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1]
      _ ≤ ((R₁ / R + 1) / 2) * (((k + 1 : ℕ) : ℝ) * (R₁ / R) ^ k) :=
        mul_le_mul_of_nonneg_right hk.le ha0
  have hR₁_sum : Summable (fun k : ℕ => ‖c (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R₁ ^ k) := by
    have htail : Summable (fun k : ℕ =>
        ‖c (k + N + 1)‖ * ((k + N + 1 : ℕ) : ℝ) * R₁ ^ (k + N)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        ((hlin_sum.comp_injective (add_left_injective N)).mul_left (1 / R))
      have hk := hN (k + N + 1) (by omega)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le] at hk
      have hR₁_pow : R₁ ^ (k + N) = R ^ (k + N) * (R₁ / R) ^ (k + N) := by
        rw [← mul_pow, mul_div_cancel₀ _ hR0.ne']
      calc
        ‖c (k + N + 1)‖ * ((k + N + 1 : ℕ) : ℝ) * R₁ ^ (k + N) =
            (‖c (k + N + 1)‖ * R ^ (k + N + 1)) *
              ((1 / R) * (((k + N + 1 : ℕ) : ℝ) * (R₁ / R) ^ (k + N))) := by
          rw [hR₁_pow, pow_succ R (k + N)]; field_simp [hR0.ne', (pow_pos hR0 _).ne']
        _ ≤ 1 * ((1 / R) * (((k + N + 1 : ℕ) : ℝ) * (R₁ / R) ^ (k + N))) :=
          mul_le_mul_of_nonneg_right hk.le (by positivity)
        _ = (1 / R) * (((k + N + 1 : ℕ) : ℝ) * (R₁ / R) ^ (k + N)) := one_mul _
    exact (summable_nat_add_iff N).mp (by
      simpa only [Function.comp_def, Nat.add_right_comm] using htail)
  let g : ℕ → ℂ → ℂ := fun k w => c k * w ^ k
  let g' : ℕ → ℂ → ℂ := fun k w => if k = 0 then 0 else c k * (k : ℂ) * w ^ (k - 1)
  let u : ℕ → ℝ := fun k => if k = 0 then 0 else ‖c k‖ * (k : ℝ) * R₁ ^ (k - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using hR₁_sum
  have hg : ∀ k y, y ∈ Metric.ball (0 : ℂ) R₁ → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero => simp only [g, g', pow_zero, mul_one, ↓reduceIte]; exact hasDerivAt_const y _
    | succ m =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simpa [mul_assoc] using ((hasDerivAt_pow (m + 1) y).const_mul (c (m + 1)))
  have hg' : ∀ k y, y ∈ Metric.ball (0 : ℂ) R₁ → ‖g' k y‖ ≤ u k := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_pow,
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy.le m) (by positivity)
  have hg0 : Summable (fun k : ℕ => g k 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [g, hk0]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R₁).isPreconnected hg hg' (Metric.mem_ball_self hR₁0) hg0
    (by simpa [Metric.mem_ball, dist_zero_right] using hzR₁)
  have hsum_g' : Summable (fun k : ℕ => g' k z) :=
    Summable.of_norm_bounded hu fun k => hg' k z (by simpa [Metric.mem_ball] using hzR₁)
  have hshift : (∑' k : ℕ, g' k z) = ∑' k : ℕ, c (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    rw [hsum_g'.tsum_eq_zero_add]; simp [g']
  simpa only [g, hshift] using hd

/-- At $z = 0$, a power series convergent on `Metric.ball 0 R` ($R > 0$) has derivative $c_1$. -/
lemma hasDerivAt_tsum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR0 : 0 < R)
    (hsum : Summable (fun k : ℕ => c k * (R : ℂ) ^ k)) :
    HasDerivAt (fun w : ℂ => ∑' k : ℕ, c k * w ^ k) (c 1) 0 := by
  have hd := hasDerivAt_tsum_pow_of_summable_real hR0 hsum (z := 0) (by simpa using hR0)
  have hsum1 : (∑' k : ℕ, c (k + 1) * ((k + 1 : ℕ) : ℂ) * (0 : ℂ) ^ k) = c 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  rwa [hsum1] at hd

/-- Every everywhere-convergent complex power series is entire (`Differentiable ℂ`). -/
lemma differentiable_tsum_pow_of_forall_summable {c : ℕ → ℂ}
    (hsum : ∀ x : ℂ, Summable (fun k : ℕ => c k * x ^ k)) :
    Differentiable ℂ (fun x : ℂ => ∑' k : ℕ, c k * x ^ k) := fun z =>
  (hasDerivAt_tsum_pow_of_summable_real (R := ‖z‖ + 1) (by positivity)
    (hsum ((‖z‖ + 1 : ℝ) : ℂ)) (by linarith)).differentiableAt

/-- Exact ratio relation between consecutive coefficients of
$(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$:
$c_{k+1} \{k+1\}_{s,t} u^{\alpha - k - 1} = c_k \{\alpha - k\}_{s,t} v^k$ (`eqn_nbs` ratio,
line 481). -/
theorem deformedBinomCoeff_succ_mul (s t : ℂ) {u v : ℂ} (hu : u ≠ 0)
    (hfac : ∀ k : ℕ, genFibFactorial s t k ≠ 0) (α : ℂ) (k : ℕ) :
    deformedBinomCoeff s t u v α (k + 1) * (genFib s t (k + 1) * u ^ (α - k - 1)) =
      deformedBinomCoeff s t u v α k * (genFib s t (α - k) * v ^ k) := by
  have hfib : fibonomial s t α (k + 1) * genFib s t ((k : ℂ) + 1) =
      fibonomial s t α k * genFib s t (α - k) := by
    rw [fibonomial_succ]
    have hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0 := by
      have h1 := hfac (k + 1); rw [genFibFactorial_succ] at h1; exact right_ne_zero_of_mul h1
    field_simp [hfk1]
  have hu_exp : u ^ chooseTwo (α - ((k + 1 : ℕ) : ℂ)) * u ^ (α - k - 1) =
      u ^ chooseTwo (α - k) := by
    rw [← Complex.cpow_add _ _ hu]; congr 1; simp only [chooseTwo_def]; push_cast; ring
  have hv_exp : v ^ chooseTwo ((k + 1 : ℕ) : ℂ) = v ^ chooseTwo k * v ^ k := by
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [chooseTwo_natCast (k + 1), chooseTwo_natCast k, Complex.cpow_natCast,
      Complex.cpow_natCast, hch, pow_add]
  simp only [deformedBinomCoeff_def]; push_cast
  calc
    fibonomial s t α (k + 1) * u ^ chooseTwo (α - ((k : ℂ) + 1)) * v ^ chooseTwo ((k : ℂ) + 1) *
        (genFib s t ((k : ℂ) + 1) * u ^ (α - ↑k - 1)) =
      (fibonomial s t α (k + 1) * genFib s t ((k : ℂ) + 1)) *
        (u ^ chooseTwo (α - ↑(k + 1)) * u ^ (α - ↑k - 1)) * v ^ chooseTwo ↑(k + 1) := by
      push_cast; ring
    _ = (fibonomial s t α k * genFib s t (α - ↑k)) *
        u ^ chooseTwo (α - ↑k) * (v ^ chooseTwo ↑k * v ^ k) := by rw [hfib, hu_exp, hv_exp]
    _ = _ := by ring

/-- Exact norm equation for consecutive coefficients of $(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$. -/
lemma norm_deformedBinomCoeff_succ {s t u v : ℂ} (hu : u ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (α : ℂ) (k : ℕ) :
    ‖deformedBinomCoeff s t u v α (k + 1)‖ =
      ‖deformedBinomCoeff s t u v α k‖ *
        (‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖) *
        (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) := by
  have hfac : ∀ m : ℕ, genFibFactorial s t m ≠ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [genFibFactorial_succ]
      have hfj : genFib s t ((j : ℂ) + 1) ≠ 0 := by
        simpa [Nat.cast_succ] using hfk (j + 1) (by omega)
      exact mul_ne_zero ih hfj
  have hrel := deformedBinomCoeff_succ_mul (v := v) s t hu hfac α k
  have hnorm := congrArg norm hrel
  simp only [norm_mul, norm_pow] at hnorm
  have hfk1 : ‖genFib s t (k + 1)‖ ≠ 0 := by
    have h1 : genFib s t ((k + 1 : ℕ) : ℂ) ≠ 0 := hfk (k + 1) (by omega)
    push_cast at h1
    exact norm_ne_zero_iff.mpr h1
  have hu1 : u ^ (α - k - 1) = u ^ (α - 1) / u ^ k := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_sub _ _ hu]
    congr 1
    ring
  have hu_norm : ‖u ^ (α - k - 1)‖ = ‖u ^ (α - 1)‖ * (‖u‖ ^ k)⁻¹ := by
    rw [hu1, norm_div, norm_pow, div_eq_mul_inv]
  have hu_a1 : ‖u ^ (α - 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  rw [hu_norm] at hnorm
  rw [norm_mul, mul_pow]
  field_simp [hfk1, hu_a1] at hnorm ⊢
  linarith

private lemma norm_phi'_mul_phi (s t : ℂ) : ‖phi' s t‖ * ‖phi s t‖ = ‖t‖ := by
  rw [← norm_mul, mul_comm, phi_mul_phi', norm_neg]

/-- Theorem 2(1) (line 473): if $t \ne 0$, $s^2 + 4t \ne 0$, $u \ne 0$,
$|uv| < |t|$, and $|q| = |\varphi'_{s,t}/\varphi_{s,t}| \ne 1$, then
$(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$ converges for every $x \in \mathbb{C}$ (entire function). -/
theorem deformedBinom_summable_of_mul_lt {s t u v : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hu : u ≠ 0) (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hq : ‖phi' s t / phi s t‖ ≠ 1) (huv : ‖u * v‖ < ‖t‖) (α x : ℂ) :
    Summable (fun k : ℕ => deformedBinomCoeff s t u v α k * x ^ k) := by
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hdiff : ‖phi s t - phi' s t‖ ≠ 0 := norm_ne_zero_iff.mpr (phi_sub_phi'_ne_zero hd)
  have hprod := norm_phi'_mul_phi s t
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  have hratio_lt : ‖u * v‖ / ‖t‖ < 1 := (div_lt_one ht_pos).mpr huv
  have hgeom_lim : Tendsto (fun k : ℕ => (‖u * v‖ / ‖t‖) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
  obtain ⟨C, hC_pos, hfib_bound⟩ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖ ≤ C * (‖phi' s t‖ * ‖phi s t‖)⁻¹ ^ k := by
    rcases lt_or_gt_of_ne hq with hq_lt | hq_gt
    · have hlt : ‖phi' s t‖ < ‖phi s t‖ := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hφ)] at hq_lt; exact hq_lt
      refine ⟨3 * (‖phi' s t ^ α‖ / ‖phi s t‖) + 1, by positivity,
        (cpow_diff_quot_bounds hφ' hlt α (δ := 1 / 2) (by norm_num) (by norm_num)).1.mono
          fun k hk => ?_⟩
      rw [genFib_def, genFib_def, norm_div, norm_div, div_div_div_cancel_right₀ hdiff]
      have h1 : ‖phi s t ^ ((k : ℂ) + 1) - phi' s t ^ ((k : ℂ) + 1)‖ =
          ‖phi s t ^ (k + 1) - phi' s t ^ (k + 1)‖ := by norm_cast
      rw [h1]
      refine hk.trans ?_
      have hp : 0 ≤ (‖phi' s t‖ * ‖phi s t‖)⁻¹ ^ k := by positivity
      have hnorm_eq : (1 + (1 : ℝ) / 2) / (1 - 1 / 2) = 3 := by norm_num
      rw [hnorm_eq]; nlinarith
    · have hgt : ‖phi s t‖ < ‖phi' s t‖ := by
        rw [norm_div, one_lt_div (norm_pos_iff.mpr hφ)] at hq_gt; exact hq_gt
      refine ⟨3 * (‖phi s t ^ α‖ / ‖phi' s t‖) + 1, by positivity,
        (cpow_diff_quot_bounds hφ hgt α (δ := 1 / 2) (by norm_num) (by norm_num)).1.mono
          fun k hk => ?_⟩
      rw [genFib_def, genFib_def, norm_div, norm_div, div_div_div_cancel_right₀ hdiff]
      have h1 : ‖phi s t ^ ((k : ℂ) + 1) - phi' s t ^ ((k : ℂ) + 1)‖ =
          ‖phi s t ^ (k + 1) - phi' s t ^ (k + 1)‖ := by norm_cast
      rw [h1, norm_sub_rev (phi s t ^ (α - ↑k)), norm_sub_rev (phi s t ^ (k + 1)),
        mul_comm ‖phi' s t‖]
      refine hk.trans ?_
      have hp : 0 ≤ (‖phi s t‖ * ‖phi' s t‖)⁻¹ ^ k := by positivity
      have hnorm_eq : (1 + (1 : ℝ) / 2) / (1 - 1 / 2) = 3 := by norm_num
      rw [hnorm_eq]; nlinarith
  have hK_pos : 0 < C * ‖x‖ / ‖u ^ (α - 1)‖ + 1 := by positivity
  have hev_small : ∀ᶠ k in atTop,
      (‖u * v‖ / ‖t‖) ^ k < (1 / 2) / (C * ‖x‖ / ‖u ^ (α - 1)‖ + 1) :=
    (tendsto_order.mp hgeom_lim).2 _ (by positivity)
  refine summable_of_ratio_eventually_le (r := 1 / 2) (by norm_num) (by norm_num) ?_
  refine (hfib_bound.and hev_small).mono fun k ⟨hfb, hsm⟩ => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_deformedBinomCoeff_succ hu hfk α k]
  calc
    ‖deformedBinomCoeff s t u v α k‖ * (‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖) *
        (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) ≤
      ‖deformedBinomCoeff s t u v α k‖ * (C * (‖phi' s t‖ * ‖phi s t‖)⁻¹ ^ k) *
        (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) := by gcongr
    _ = (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) *
          ((C * ‖x‖ / ‖u ^ (α - 1)‖) * (‖u * v‖ / ‖t‖) ^ k) := by rw [hprod, div_pow]; ring
    _ ≤ (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (C * ‖x‖ / ‖u ^ (α - 1)‖) * (‖u * v‖ / ‖t‖) ^ k ≤
          (C * ‖x‖ / ‖u ^ (α - 1)‖ + 1) * ((1 / 2) / (C * ‖x‖ / ‖u ^ (α - 1)‖ + 1)) :=
        mul_le_mul (by linarith) hsm.le (by positivity) hK_pos.le
      have hne : C * ‖x‖ / ‖u ^ (α - 1)‖ + 1 ≠ 0 := hK_pos.ne'
      field_simp [hne] at h1 ⊢; linarith
    _ = (1 / 2) * (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) := mul_comm _ _

/-- Theorem 2(1) (line 473, entireness): when $t \ne 0$, $s^2 + 4t \ne 0$, $u \ne 0$,
$|uv| < |t|$, and $|q| \ne 1$, the series $x \mapsto (1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$
is an entire function (`Differentiable ℂ`). -/
theorem deformedBinomSeries_differentiable_of_mul_lt {s t u v : ℂ} (ht : t ≠ 0)
    (hd : s ^ 2 + 4 * t ≠ 0) (hu : u ≠ 0) (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hq : ‖phi' s t / phi s t‖ ≠ 1) (huv : ‖u * v‖ < ‖t‖) (α : ℂ) :
    Differentiable ℂ (fun x => deformedBinomSeries s t u v 1 x α) := by
  have hfun : (fun x => deformedBinomSeries s t u v 1 x α) =
      fun x => ∑' k : ℕ, deformedBinomCoeff s t u v α k * x ^ k := by
    ext x; exact deformedBinomSeries_one_left_eq_tsum s t u v x α
  rw [hfun]
  exact differentiable_tsum_pow_of_forall_summable
    (deformedBinom_summable_of_mul_lt ht hd hu hfk hq huv α)

/-- Theorem 2(2a) (line 474): if $t \ne 0$, $s^2 + 4t \ne 0$, $u \ne 0$, $|uv| = |t|$, and
$0 < |q| < 1$ where $q = \varphi'_{s,t}/\varphi_{s,t}$, then
$(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$ converges on the disk
$|x| < |\varphi_{s,t} u^{\alpha-1} / \varphi'_{s,t}{}^\alpha|$ (which equals
$|(\varphi_{s,t}/\varphi'_{s,t})(u/\varphi'_{s,t})^{\alpha-1}|$ for $\alpha \in \mathbb{R}$). -/
theorem deformedBinom_summable_of_mul_eq_lt_one {s t u v : ℂ} (ht : t ≠ 0)
    (hd : s ^ 2 + 4 * t ≠ 0) (hu : u ≠ 0) (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hq : ‖phi' s t / phi s t‖ < 1) (huv : ‖u * v‖ = ‖t‖) (α x : ℂ)
    (hx : ‖x‖ < ‖phi s t‖ * ‖u ^ (α - 1)‖ / ‖phi' s t ^ α‖) :
    Summable (fun k : ℕ => deformedBinomCoeff s t u v α k * x ^ k) := by
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hdiff : ‖phi s t - phi' s t‖ ≠ 0 := norm_ne_zero_iff.mpr (phi_sub_phi'_ne_zero hd)
  have hprod := norm_phi'_mul_phi s t
  have hφ_pos : 0 < ‖phi s t‖ := norm_pos_iff.mpr hφ
  have hφ'_pos : 0 < ‖phi' s t‖ := norm_pos_iff.mpr hφ'
  have hlt : ‖phi' s t‖ < ‖phi s t‖ := by
    rw [norm_div, div_lt_one hφ_pos] at hq; exact hq
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  have hφ'_a : 0 < ‖phi' s t ^ α‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hφ'))
  set L : ℝ := ‖x‖ * ‖phi' s t ^ α‖ / (‖phi s t‖ * ‖u ^ (α - 1)‖)
  have hL0 : 0 ≤ L := by positivity
  have hL1 : L < 1 := by
    dsimp only [L]; rw [div_lt_one (by positivity)]; rwa [lt_div_iff₀ hφ'_a] at hx
  set δ : ℝ := (1 - L) / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  set r : ℝ := ((1 + δ) / (1 - δ)) * L
  have hr0 : 0 ≤ r := by have : 0 < 1 - δ := sub_pos.mpr hδ1; positivity
  have hr1 : r < 1 := by
    dsimp only [r, δ]
    have hden : 0 < 1 - (1 - L) / 4 := by linarith
    rw [div_mul_eq_mul_div, div_lt_one hden]; nlinarith
  refine summable_of_ratio_eventually_le hr0 hr1 ?_
  refine Filter.Eventually.mono (cpow_diff_quot_bounds hφ' hlt α hδ0 hδ1).1 fun k hk => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_deformedBinomCoeff_succ hu hfk α k,
    huv, ← hprod]
  have hfib_eq : ‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖ =
      ‖phi s t ^ (α - ↑k) - phi' s t ^ (α - ↑k)‖ / ‖phi s t ^ (k + 1) - phi' s t ^ (k + 1)‖ := by
    rw [genFib_def, genFib_def, norm_div, norm_div, div_div_div_cancel_right₀ hdiff]
    congr 1; norm_cast
  rw [hfib_eq]
  calc
    ‖deformedBinomCoeff s t u v α k‖ *
        (‖phi s t ^ (α - ↑k) - phi' s t ^ (α - ↑k)‖ /
          ‖phi s t ^ (k + 1) - phi' s t ^ (k + 1)‖) *
        ((‖phi' s t‖ * ‖phi s t‖) ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) ≤
      ‖deformedBinomCoeff s t u v α k‖ *
        (((1 + δ) / (1 - δ)) * (‖phi' s t ^ α‖ / ‖phi s t‖) * (‖phi' s t‖ * ‖phi s t‖)⁻¹ ^ k) *
        ((‖phi' s t‖ * ‖phi s t‖) ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) := by gcongr
    _ = r * (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) := by
      dsimp only [r, L]; rw [inv_pow]
      have hp : (‖phi' s t‖ * ‖phi s t‖) ^ k ≠ 0 := pow_ne_zero k (by positivity)
      field_simp [hp, hφ_pos.ne', hu_a1.ne']

/-- Theorem 2(2b) (line 474): if $t \ne 0$, $s^2 + 4t \ne 0$, $u \ne 0$, $|uv| = |t|$, and
$|q| > 1$ where $q = \varphi'_{s,t}/\varphi_{s,t}$, then $(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$
converges on $|x| < |\varphi'_{s,t} u^{\alpha-1} / \varphi_{s,t}^\alpha|$ (which equals
$|(\varphi'_{s,t}/u)(u/\varphi_{s,t})^\alpha|$ whenever $\alpha \in \mathbb{R}$). -/
theorem deformedBinom_summable_of_mul_eq_gt_one {s t u v : ℂ} (ht : t ≠ 0)
    (hd : s ^ 2 + 4 * t ≠ 0) (hu : u ≠ 0) (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hq : 1 < ‖phi' s t / phi s t‖) (huv : ‖u * v‖ = ‖t‖) (α x : ℂ)
    (hx : ‖x‖ < ‖phi' s t‖ * ‖u ^ (α - 1)‖ / ‖phi s t ^ α‖) :
    Summable (fun k : ℕ => deformedBinomCoeff s t u v α k * x ^ k) := by
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hdiff : ‖phi s t - phi' s t‖ ≠ 0 := norm_ne_zero_iff.mpr (phi_sub_phi'_ne_zero hd)
  have hprod := norm_phi'_mul_phi s t
  have hφ_pos : 0 < ‖phi s t‖ := norm_pos_iff.mpr hφ
  have hφ'_pos : 0 < ‖phi' s t‖ := norm_pos_iff.mpr hφ'
  have hgt : ‖phi s t‖ < ‖phi' s t‖ := by
    rw [norm_div, one_lt_div hφ_pos] at hq; exact hq
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  have hφ_a : 0 < ‖phi s t ^ α‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hφ))
  set L : ℝ := ‖x‖ * ‖phi s t ^ α‖ / (‖phi' s t‖ * ‖u ^ (α - 1)‖)
  have hL0 : 0 ≤ L := by positivity
  have hL1 : L < 1 := by
    dsimp only [L]; rw [div_lt_one (by positivity)]; rwa [lt_div_iff₀ hφ_a] at hx
  set δ : ℝ := (1 - L) / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  set r : ℝ := ((1 + δ) / (1 - δ)) * L
  have hr0 : 0 ≤ r := by have : 0 < 1 - δ := sub_pos.mpr hδ1; positivity
  have hr1 : r < 1 := by
    dsimp only [r, δ]
    have hden : 0 < 1 - (1 - L) / 4 := by linarith
    rw [div_mul_eq_mul_div, div_lt_one hden]; nlinarith
  refine summable_of_ratio_eventually_le hr0 hr1 ?_
  refine Filter.Eventually.mono (cpow_diff_quot_bounds hφ hgt α hδ0 hδ1).1 fun k hk => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_deformedBinomCoeff_succ hu hfk α k,
    huv, ← hprod]
  have hfib_eq : ‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖ =
      ‖phi' s t ^ (α - ↑k) - phi s t ^ (α - ↑k)‖ / ‖phi' s t ^ (k + 1) - phi s t ^ (k + 1)‖ := by
    rw [genFib_def, genFib_def, norm_div, norm_div, div_div_div_cancel_right₀ hdiff,
      norm_sub_rev (phi s t ^ (α - ↑k)), norm_sub_rev (phi s t ^ ((k : ℂ) + 1))]
    congr 1; norm_cast
  rw [hfib_eq]
  calc
    ‖deformedBinomCoeff s t u v α k‖ *
        (‖phi' s t ^ (α - ↑k) - phi s t ^ (α - ↑k)‖ /
          ‖phi' s t ^ (k + 1) - phi s t ^ (k + 1)‖) *
        ((‖phi' s t‖ * ‖phi s t‖) ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) ≤
      ‖deformedBinomCoeff s t u v α k‖ *
        (((1 + δ) / (1 - δ)) * (‖phi s t ^ α‖ / ‖phi' s t‖) * (‖phi s t‖ * ‖phi' s t‖)⁻¹ ^ k) *
        ((‖phi' s t‖ * ‖phi s t‖) ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) := by gcongr
    _ = r * (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) := by
      dsimp only [r, L]
      rw [mul_comm ‖phi s t‖ ‖phi' s t‖, inv_pow]
      have hp : (‖phi' s t‖ * ‖phi s t‖) ^ k ≠ 0 := pow_ne_zero k (by positivity)
      field_simp [hp, hφ'_pos.ne', hu_a1.ne']

/-- Theorem 2(3) (line 475): $(1 \oplus_{u,v} x)_{s,t}^{(\alpha)}$ converges at $x = 0$
(with sum $1$), and if $|uv| > |t|$, $|q| \ne 1$, and $\{\alpha - k\}_{s,t} \ne 0$ for all $k$,
then it diverges for every $x \ne 0$. -/
theorem deformedBinom_summable_at_zero (s t u v α : ℂ) :
    Summable (fun k : ℕ => deformedBinomCoeff s t u v α k * (0 : ℂ) ^ k) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  have hk0 : k ≠ 0 := by simpa using hk
  simp [hk0]

theorem deformedBinom_not_summable_of_mul_gt {s t u v : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hu : u ≠ 0) (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hq : ‖phi' s t / phi s t‖ ≠ 1) (huv : ‖t‖ < ‖u * v‖) (α : ℂ)
    (hfa : ∀ k : ℕ, genFib s t (α - k) ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    ¬ Summable (fun k : ℕ => deformedBinomCoeff s t u v α k * x ^ k) := by
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hdiff : ‖phi s t - phi' s t‖ ≠ 0 := norm_ne_zero_iff.mpr (phi_sub_phi'_ne_zero hd)
  have hprod := norm_phi'_mul_phi s t
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  have hratio_gt : 1 < ‖u * v‖ / ‖t‖ := (one_lt_div ht_pos).mpr huv
  have hgeom_top : Tendsto (fun k : ℕ => (‖u * v‖ / ‖t‖) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt
  obtain ⟨c, hc_pos, hfib_low⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * (‖phi' s t‖ * ‖phi s t‖)⁻¹ ^ k ≤ ‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖ := by
    rcases lt_or_gt_of_ne hq with hq_lt | hq_gt
    · have hlt : ‖phi' s t‖ < ‖phi s t‖ := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hφ)] at hq_lt; exact hq_lt
      have hφ'_a : 0 < ‖phi' s t ^ α‖ :=
        norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hφ'))
      have hφ_p : 0 < ‖phi s t‖ := norm_pos_iff.mpr hφ
      refine ⟨((1 - (1 : ℝ) / 2) / (1 + 1 / 2)) * (‖phi' s t ^ α‖ / ‖phi s t‖), by positivity,
        (cpow_diff_quot_bounds hφ' hlt α (δ := 1 / 2) (by norm_num) (by norm_num)).2.mono
          fun k hk => ?_⟩
      rw [genFib_def, genFib_def, norm_div, norm_div, div_div_div_cancel_right₀ hdiff]
      have h1 : ‖phi s t ^ ((k : ℂ) + 1) - phi' s t ^ ((k : ℂ) + 1)‖ =
          ‖phi s t ^ (k + 1) - phi' s t ^ (k + 1)‖ := by norm_cast
      rw [h1]
      exact hk
    · have hgt : ‖phi s t‖ < ‖phi' s t‖ := by
        rw [norm_div, one_lt_div (norm_pos_iff.mpr hφ)] at hq_gt; exact hq_gt
      have hφ_a : 0 < ‖phi s t ^ α‖ :=
        norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hφ))
      have hφ'_p : 0 < ‖phi' s t‖ := norm_pos_iff.mpr hφ'
      refine ⟨((1 - (1 : ℝ) / 2) / (1 + 1 / 2)) * (‖phi s t ^ α‖ / ‖phi' s t‖), by positivity,
        (cpow_diff_quot_bounds hφ hgt α (δ := 1 / 2) (by norm_num) (by norm_num)).2.mono
          fun k hk => ?_⟩
      rw [genFib_def, genFib_def, norm_div, norm_div, div_div_div_cancel_right₀ hdiff]
      have h1 : ‖phi s t ^ ((k : ℂ) + 1) - phi' s t ^ ((k : ℂ) + 1)‖ =
          ‖phi s t ^ (k + 1) - phi' s t ^ (k + 1)‖ := by norm_cast
      rw [h1, norm_sub_rev (phi s t ^ (α - ↑k)), norm_sub_rev (phi s t ^ (k + 1)),
        mul_comm ‖phi' s t‖]
      exact hk
  have hfib_ne : ∀ k : ℕ, fibonomial s t α k ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [fibonomial_succ]
      have hnum : genFib s t (α - (m : ℂ)) ≠ 0 := hfa m
      have hden : genFib s t ((m : ℂ) + 1) ≠ 0 := by
        simpa [Nat.cast_succ] using hfk (m + 1) (by omega)
      exact mul_ne_zero ih (div_ne_zero hnum hden)
  have hne_term : ∀ k : ℕ, deformedBinomCoeff s t u v α k * x ^ k ≠ 0 := by
    intro k
    refine mul_ne_zero ?_ (pow_ne_zero k hx)
    simp only [deformedBinomCoeff_def]
    refine mul_ne_zero (mul_ne_zero (hfib_ne k) (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))) ?_
    by_cases hv : v = 0
    · subst hv; simp at huv; linarith [norm_nonneg t]
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hv)
  have hev_big : ∀ᶠ k in atTop,
      ‖u ^ (α - 1)‖ / (c * ‖x‖) ≤ (‖u * v‖ / ‖t‖) ^ k :=
    tendsto_atTop.mp hgeom_top _
  refine not_summable_of_ratio_eventually_ge (Eventually.of_forall hne_term) ?_
  refine (hfib_low.and hev_big).mono fun k ⟨hfl, hbg⟩ => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_deformedBinomCoeff_succ hu hfk α k]
  calc
    ‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k =
        (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) * 1 := (mul_one _).symm
    _ ≤ (‖deformedBinomCoeff s t u v α k‖ * ‖x‖ ^ k) *
          ((c * ‖x‖ / ‖u ^ (α - 1)‖) * (‖u * v‖ / ‖t‖) ^ k) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hbg (show 0 ≤ c * ‖x‖ / ‖u ^ (α - 1)‖ by positivity)
      have hne1 : c * ‖x‖ ≠ 0 := by positivity
      have hne2 : ‖u ^ (α - 1)‖ ≠ 0 := hu_a1.ne'
      field_simp [hne1, hne2] at h1 ⊢
      linarith
    _ = ‖deformedBinomCoeff s t u v α k‖ *
          (c * (‖phi' s t‖ * ‖phi s t‖)⁻¹ ^ k) *
          (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) := by
      rw [hprod, div_pow]; ring
    _ ≤ ‖deformedBinomCoeff s t u v α k‖ *
          (‖genFib s t (α - k)‖ / ‖genFib s t (k + 1)‖) *
          (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) := by gcongr

/-! ### Theorem 3: Classical Specialization $(s, t) = (2, -1)$ -/

/-- The $k$-th coefficient $\binom{\alpha}{k} u^{\binom{\alpha-k}{2}} v^{\binom{k}{2}}$ of the
classical deformed binomial series $(1 \oplus_{u,v} x)^{(\alpha)}$ (the limiting specialization
$(s, t) \to (2, -1)$ where $\{z\}_{2,-1} = z$). -/
noncomputable def classicalBinomCoeff (u v α : ℂ) (k : ℕ) : ℂ :=
  ((∏ j ∈ Finset.range k, (α - j)) / (k.factorial : ℂ)) *
    u ^ chooseTwo (α - k) * v ^ chooseTwo k

lemma classicalBinomCoeff_def (u v α : ℂ) (k : ℕ) :
    classicalBinomCoeff u v α k =
      ((∏ j ∈ Finset.range k, (α - j)) / (k.factorial : ℂ)) *
        u ^ chooseTwo (α - k) * v ^ chooseTwo k := by rfl

/-- The classical $(u,v)$-deformed binomial series
$(1 \oplus_{u,v} x)^{(\alpha)} = \sum_{k=0}^\infty \binom{\alpha}{k} u^{\binom{\alpha-k}{2}}
v^{\binom{k}{2}} x^k$ (line 497 / 562, limiting specialization $(s,t) = (2, -1)$). -/
noncomputable def classicalBinomSeries (u v x α : ℂ) : ℂ :=
  ∑' k : ℕ, classicalBinomCoeff u v α k * x ^ k

lemma classicalBinomSeries_def (u v x α : ℂ) :
    classicalBinomSeries u v x α = ∑' k : ℕ, classicalBinomCoeff u v α k * x ^ k := by
  rfl

lemma norm_classicalBinomCoeff_succ {u v : ℂ} (hu : u ≠ 0) (α : ℂ) (k : ℕ) :
    ‖classicalBinomCoeff u v α (k + 1)‖ =
      ‖classicalBinomCoeff u v α k‖ *
        (‖α - k‖ / ‖((k + 1 : ℕ) : ℂ)‖) *
        (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) := by
  have hrel : classicalBinomCoeff u v α (k + 1) * (((k + 1 : ℕ) : ℂ) * u ^ (α - k - 1)) =
      classicalBinomCoeff u v α k * ((α - k) * v ^ k) := by
    have hbin : ((∏ j ∈ Finset.range (k + 1), (α - j)) / ((k + 1).factorial : ℂ)) *
          ((k + 1 : ℕ) : ℂ) =
        ((∏ j ∈ Finset.range k, (α - j)) / (k.factorial : ℂ)) * (α - k) := by
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
    have hu_exp : u ^ chooseTwo (α - ((k + 1 : ℕ) : ℂ)) * u ^ (α - k - 1) =
        u ^ chooseTwo (α - k) := by
      rw [← Complex.cpow_add _ _ hu]
      congr 1
      simp only [chooseTwo_def]
      push_cast
      ring
    have hv_exp : v ^ chooseTwo ((k + 1 : ℕ) : ℂ) = v ^ chooseTwo k * v ^ k := by
      have h1 : chooseTwo ((k + 1 : ℕ) : ℂ) = (((k + 1).choose 2 : ℕ) : ℂ) :=
        chooseTwo_natCast (k + 1)
      have h2 : chooseTwo k = ((k.choose 2 : ℕ) : ℂ) := chooseTwo_natCast k
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [h1, h2, Complex.cpow_natCast, Complex.cpow_natCast, hch, pow_add]
    simp only [classicalBinomCoeff_def]
    calc
      ((∏ j ∈ Finset.range (k + 1), (α - ↑j)) / ((k + 1).factorial : ℂ)) *
          u ^ chooseTwo (α - ↑(k + 1)) * v ^ chooseTwo ↑(k + 1) *
          (((k + 1 : ℕ) : ℂ) * u ^ (α - ↑k - 1)) =
        (((∏ j ∈ Finset.range (k + 1), (α - ↑j)) / ((k + 1).factorial : ℂ)) *
          ((k + 1 : ℕ) : ℂ)) * (u ^ chooseTwo (α - ↑(k + 1)) * u ^ (α - ↑k - 1)) *
          v ^ chooseTwo ↑(k + 1) := by ring
      _ = (((∏ j ∈ Finset.range k, (α - ↑j)) / (k.factorial : ℂ)) * (α - ↑k)) *
          u ^ chooseTwo (α - ↑k) * (v ^ chooseTwo ↑k * v ^ k) := by
        rw [hbin, hu_exp, hv_exp]
      _ = _ := by ring
  have hnorm := congrArg norm hrel
  simp only [norm_mul, norm_pow] at hnorm
  have hk1 : ‖((k + 1 : ℕ) : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hu1 : u ^ (α - k - 1) = u ^ (α - 1) / u ^ k := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_sub _ _ hu]
    congr 1
    ring
  have hu_norm : ‖u ^ (α - k - 1)‖ = ‖u ^ (α - 1)‖ * (‖u‖ ^ k)⁻¹ := by
    rw [hu1, norm_div, norm_pow, div_eq_mul_inv]
  have hu_a1 : ‖u ^ (α - 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  rw [hu_norm] at hnorm
  rw [norm_mul, mul_pow]
  field_simp [hk1, hu_a1] at hnorm ⊢
  linarith

/-- Theorem 3(1)–(3): convergence of the classical deformed binomial series
$(1 \oplus_{u,v} x)^{(\alpha)}$ in the regimes $|uv| < 1$ (entire), $|uv| = 1$
($|x| < |u^{\alpha - 1}|$), and $|uv| > 1$ (converges at $x = 0$, and diverges for
$x \ne 0$ when $\alpha - k \ne 0$ for all $k \in \mathbb{N}$). -/
theorem classicalBinom_summable_of_mul_lt {u v : ℂ} (hu : u ≠ 0)
    (huv : ‖u * v‖ < 1) (α x : ℂ) :
    Summable (fun k : ℕ => classicalBinomCoeff u v α k * x ^ k) := by
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  have hlim_ratio : Tendsto
      (fun k : ℕ => (‖α - k‖ / ‖((k + 1 : ℕ) : ℂ)‖) * (‖u * v‖ ^ k * ‖x‖ / ‖u ^ (α - 1)‖))
      atTop (nhds 0) := by
    have h1 : ∀ k : ℕ, ‖α - k‖ / ‖((k + 1 : ℕ) : ℂ)‖ ≤ ‖α‖ + 1 := by
      intro k
      calc
        ‖α - k‖ / ‖((k + 1 : ℕ) : ℂ)‖ ≤ (‖α‖ + ‖(k : ℂ)‖) / ‖((k + 1 : ℕ) : ℂ)‖ := by
          gcongr; exact norm_sub_le _ _
        _ = (‖α‖ + (k : ℝ)) / ((k : ℝ) + 1) := by
          rw [Complex.norm_natCast, Complex.norm_natCast]; push_cast; rfl
        _ ≤ ‖α‖ + 1 := by
          rw [div_le_iff₀ (by positivity)]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have ha0 : 0 ≤ ‖α‖ := norm_nonneg α
          nlinarith
    have hgeom : Tendsto (fun k : ℕ => (‖α‖ + 1) * (‖x‖ / ‖u ^ (α - 1)‖) * ‖u * v‖ ^ k)
        atTop (nhds 0) := by
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) huv
      simpa using hg.const_mul ((‖α‖ + 1) * (‖x‖ / ‖u ^ (α - 1)‖))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun k => ?_)
    calc
      ‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖ * (‖u * v‖ ^ k * ‖x‖ / ‖u ^ (α - 1)‖) ≤
          (‖α‖ + 1) * (‖u * v‖ ^ k * ‖x‖ / ‖u ^ (α - 1)‖) := by gcongr; exact h1 k
      _ = (‖α‖ + 1) * (‖x‖ / ‖u ^ (α - 1)‖) * ‖u * v‖ ^ k := by ring
  refine summable_of_ratio_eventually_le (r := 1 / 2) (by norm_num) (by norm_num) ?_
  refine ((tendsto_order.mp hlim_ratio).2 (1 / 2) (by norm_num)).mono fun k hk => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_classicalBinomCoeff_succ hu α k]
  calc
    ‖classicalBinomCoeff u v α k‖ * (‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) *
        (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) =
      (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) *
        ((‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) * (‖u * v‖ ^ k * ‖x‖ / ‖u ^ (α - 1)‖)) := by ring
    _ ≤ (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hk.le (by positivity)
    _ = (1 / 2) * (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) := mul_comm _ _

theorem classicalBinom_summable_of_mul_eq {u v : ℂ} (hu : u ≠ 0)
    (huv : ‖u * v‖ = 1) (α x : ℂ) (hx : ‖x‖ < ‖u ^ (α - 1)‖) :
    Summable (fun k : ℕ => classicalBinomCoeff u v α k * x ^ k) := by
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  set L : ℝ := ‖x‖ / ‖u ^ (α - 1)‖
  have hL0 : 0 ≤ L := by positivity
  have hL1 : L < 1 := (div_lt_one hu_a1).mpr hx
  set r : ℝ := (1 + L) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  refine summable_of_ratio_eventually_le hr0 hr1 ?_
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (‖α‖ / ((1 - L) / 2))
  refine ⟨N, fun k hk => ?_⟩
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_classicalBinomCoeff_succ hu α k,
    huv, one_pow]
  have hquot : ‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖ ≤ 1 + (1 - L) / 2 := by
    have hk_eq : ‖((k + 1 : ℕ) : ℂ)‖ = (k : ℝ) + 1 := by
      rw [Complex.norm_natCast]; push_cast; rfl
    rw [hk_eq, div_le_iff₀ (by positivity)]
    have htri : ‖α - ↑k‖ ≤ ‖α‖ + (k : ℝ) := by
      simpa [Complex.norm_natCast] using norm_sub_le α (k : ℂ)
    have hNk : ‖α‖ ≤ ((1 - L) / 2) * (k : ℝ) := by
      have hk_real : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h1 : ‖α‖ < (N : ℝ) * ((1 - L) / 2) := (div_lt_iff₀ (by linarith)).mp hN
      nlinarith
    linarith
  have hprod_le : (1 + (1 - L) / 2) * L ≤ r := by dsimp only [r]; nlinarith
  calc
    ‖classicalBinomCoeff u v α k‖ * (‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) *
        (1 / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) =
      (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) *
        ((‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) * L) := by dsimp only [L]; ring
    _ ≤ (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) * ((1 + (1 - L) / 2) * L) := by gcongr
    _ ≤ (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) * r :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = r * (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) := mul_comm _ _

/-- Theorem 3(3): $(1 \oplus_{u,v} x)^{(\alpha)}$ converges at $x = 0$ (and if $|uv| > 1$ and
$\alpha - k \ne 0$ for all $k \in \mathbb{N}$, then it diverges for every $x \ne 0$). -/
theorem classicalBinom_summable_at_zero (u v α : ℂ) :
    Summable (fun k : ℕ => classicalBinomCoeff u v α k * (0 : ℂ) ^ k) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  have hk0 : k ≠ 0 := by simpa using hk
  simp [hk0]

theorem classicalBinom_not_summable_of_mul_gt {u v : ℂ} (hu : u ≠ 0)
    (huv : 1 < ‖u * v‖) (α : ℂ) (hfa : ∀ k : ℕ, α - k ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    ¬ Summable (fun k : ℕ => classicalBinomCoeff u v α k * x ^ k) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu_a1 : 0 < ‖u ^ (α - 1)‖ :=
    norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  have hne_term : ∀ k : ℕ, classicalBinomCoeff u v α k * x ^ k ≠ 0 := by
    intro k
    refine mul_ne_zero ?_ (pow_ne_zero k hx)
    simp only [classicalBinomCoeff_def]
    refine mul_ne_zero (mul_ne_zero (div_ne_zero ?_ ?_) ?_) ?_
    · rw [Finset.prod_ne_zero_iff]; intro i _; exact hfa i
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hu)
    · by_cases hv : v = 0
      · subst hv; simp at huv; linarith
      · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hv)
  have hgeom_top : Tendsto (fun k : ℕ => ‖u * v‖ ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt huv
  have hquot_low : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ ‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖ := by
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖α‖ + 1)
    refine ⟨N, fun k hk => ?_⟩
    have hk_eq : ‖((k + 1 : ℕ) : ℂ)‖ = (k : ℝ) + 1 := by
      rw [Complex.norm_natCast]; push_cast; rfl
    rw [hk_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    have htri := norm_sub_norm_le (k : ℂ) α
    rw [norm_sub_rev, Complex.norm_natCast] at htri
    have hNk : 2 * ‖α‖ + 1 < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
    linarith
  have hev_big : ∀ᶠ k in atTop, 2 * ‖u ^ (α - 1)‖ / ‖x‖ ≤ ‖u * v‖ ^ k :=
    tendsto_atTop.mp hgeom_top _
  refine not_summable_of_ratio_eventually_ge (Eventually.of_forall hne_term) ?_
  refine (hquot_low.and hev_big).mono fun k ⟨hql, hbg⟩ => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, norm_classicalBinomCoeff_succ hu α k]
  calc
    ‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k =
        (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) * 1 := (mul_one _).symm
    _ ≤ (‖classicalBinomCoeff u v α k‖ * ‖x‖ ^ k) *
          ((‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) * (‖u * v‖ ^ k * ‖x‖ / ‖u ^ (α - 1)‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        (1 : ℝ) = (1 / 2) * (2 * ‖u ^ (α - 1)‖ / ‖x‖ * ‖x‖ / ‖u ^ (α - 1)‖) := by
          field_simp [hx_pos.ne', hu_a1.ne']
        _ ≤ (‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) * (‖u * v‖ ^ k * ‖x‖ / ‖u ^ (α - 1)‖) := by gcongr
    _ = ‖classicalBinomCoeff u v α k‖ * (‖α - ↑k‖ / ‖((k + 1 : ℕ) : ℂ)‖) *
          (‖u * v‖ ^ k / ‖u ^ (α - 1)‖) * (‖x‖ ^ k * ‖x‖) := by ring

/-- Corollary for $(1 \ominus_{1,v} z)^{(-1)}$: when $|v| < 1$, the $(1,v)$-deformed
negative-first binomial series $(1 \oplus_{1,v} (-z))^{(-1)}$ converges for every
$z \in \mathbb{C}$. -/
theorem classicalBinom_neg_one_sub_summable {v : ℂ} (hv : ‖v‖ < 1) (z : ℂ) :
    Summable (fun k : ℕ => classicalBinomCoeff 1 v (-1) k * (-z) ^ k) :=
  classicalBinom_summable_of_mul_lt one_ne_zero (by rw [one_mul]; exact hv) (-1) (-z)

/-- Theorem 3(1) (line 497, entireness): when $u \ne 0$ and $|uv| < 1$, the classical deformed
binomial series $x \mapsto (1 \oplus_{u,v} x)^{(\alpha)}$ is an entire function
(`Differentiable ℂ`). -/
theorem classicalBinomSeries_differentiable_of_mul_lt {u v : ℂ} (hu : u ≠ 0)
    (huv : ‖u * v‖ < 1) (α : ℂ) :
    Differentiable ℂ (fun x => classicalBinomSeries u v x α) := by
  have hfun : (fun x => classicalBinomSeries u v x α) =
      fun x => ∑' k : ℕ, classicalBinomCoeff u v α k * x ^ k := by
    ext x; exact classicalBinomSeries_def u v x α
  rw [hfun]
  exact differentiable_tsum_pow_of_forall_summable (classicalBinom_summable_of_mul_lt hu huv α)

/-- Entireness corollary for $(1 \ominus_{1,v} z)^{(-1)}$ (line 503): when $|v| < 1$,
$z \mapsto (1 \oplus_{1,v} (-z))^{(-1)}$ is entire (`Differentiable ℂ`). -/
theorem classicalBinom_neg_one_sub_differentiable {v : ℂ} (hv : ‖v‖ < 1) :
    Differentiable ℂ (fun z => classicalBinomSeries 1 v (-z) (-1)) :=
  (classicalBinomSeries_differentiable_of_mul_lt one_ne_zero
    (by rw [one_mul]; exact hv) (-1)).comp differentiable_neg

end

end Papers.arxiv_2306_07431
