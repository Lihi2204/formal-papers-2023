module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Morrey

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Gagliardo-to-Hölder Asymptotics and Smooth Approximation

Asymptotic convergence of Gagliardo seminorms to the Hölder seminorm (Lemma `lemmaasymp`),
lower semicontinuity to the limiting Hölder seminorm, and Hölder-nonexpansive $C_0^1(\Omega)$
approximation for H. Bueno and A. H. S. Medeiros, *On the limiting problems for two eigenvalue
systems and variations* (`arXiv:2304.00315`), proved under standard Lean axioms.

## Main results

- `holderSeminorm_le_liminf_gagliardo`: lower semicontinuity from $W_0^{s, p_n}(\Omega)$ to the
  limiting $s$-Hölder seminorm.
- `lemma_asymp`: Lemma `lemmaasymp` (`main.tex:500-504`), showing $u \in W_0^{\sigma,p}(\Omega)$
  for all $p \ge q$ and $[u]_{\sigma,p} \to |u|_\sigma$.
- `exists_smooth_approx_holder`: uniform $C_0^1(\Omega)$ approximation without increasing the
  $\sigma$-Hölder seminorm.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Private Helpers -/

private theorem volume_ball_rn (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ N) * volume (ball (0 : Rn N) 1) := by
  simpa [finrank_euclideanSpace_fin] using
    Measure.addHaar_ball_of_pos (volume : Measure (Rn N)) x hr

private theorem volume_real_ball_one_pos : 0 < volume.real (ball (0 : Rn N) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private theorem volume_real_ball_rn (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ N * volume.real (ball (0 : Rn N) 1) := by
  rw [measureReal_def, volume_ball_rn x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le N), measureReal_def]

private theorem volume_real_ball_pos (x : Rn N) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) := by
  rw [volume_real_ball_rn x hr]; exact mul_pos (pow_pos hr N) volume_real_ball_one_pos

private theorem tendsto_const_mul_rpow_one_div {α : Type*} {l : Filter α} {p : α → ℝ}
    (hp : Tendsto p l atTop) {c A : ℝ} (hA : 0 < A) :
    Tendsto (fun n ↦ c * A ^ ((1 : ℝ) / p n)) l (𝓝 c) := by
  have h2 : Tendsto (fun n ↦ A ^ ((1 : ℝ) / p n)) l (𝓝 (A ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hA.ne').tendsto.comp (tendsto_const_nhds.div_atTop hp)
  simpa only [Real.rpow_zero, mul_one] using h2.const_mul c

private theorem compl_nonempty_of_isBounded [NeZero N] (hΩb : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : Rn N)
  refine ⟨(max R 0 + 1) • EuclideanSpace.single ⟨0, hNpos⟩ 1, fun hmem ↦ ?_⟩
  have h1 := mem_closedBall.mp (hR hmem)
  simp [norm_smul, abs_of_pos (by positivity : 0 < max R 0 + 1)] at h1
  linarith [le_max_left R 0]

private theorem holderWith_of_abs_le {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) {u : Rn N → ℝ}
    (h : ∀ x y : Rn N, |u x - u y| ≤ C * ‖x - y‖ ^ σ) :
    HolderWith C.toNNReal σ.toNNReal u := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg _), Real.coe_toNNReal σ hσ,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)

private theorem holderSeminorm_bound {σ : ℝ} (hσ : 0 ≤ σ) {u : Rn N → ℝ}
    (hu : MemHolder σ.toNNReal u) (x y : Rn N) :
    |u x - u y| ≤ holderSeminorm σ u * ‖x - y‖ ^ σ := by
  have h := hu.holderWith x y
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg _),
    Real.coe_toNNReal σ hσ, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h
  rw [holderSeminorm_apply]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))).mp h

private theorem ball_prod_dist_bounds {x₀ y₀ : Rn N} {δ : ℝ} (hδ : δ ≤ ‖x₀ - y₀‖ / 4)
    {x y : Rn N} (hx : x ∈ ball x₀ δ) (hy : y ∈ ball y₀ δ) :
    ‖x₀ - y₀‖ / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x₀ - y₀‖ + 2 * δ := by
  rw [mem_ball, dist_eq_norm] at hx hy
  constructor
  · have h1 : ‖x₀ - y₀‖ ≤ ‖x₀ - x‖ + ‖x - y‖ + ‖y - y₀‖ := by
      calc ‖x₀ - y₀‖ = ‖(x₀ - x) + (x - y) + (y - y₀)‖ := by abel_nf
        _ ≤ ‖(x₀ - x) + (x - y)‖ + ‖y - y₀‖ := norm_add_le _ _
        _ ≤ ‖x₀ - x‖ + ‖x - y‖ + ‖y - y₀‖ := add_le_add_left (norm_add_le _ _) _
    rw [norm_sub_rev x₀ x] at h1; linarith
  · calc ‖x - y‖ = ‖(x - x₀) + (x₀ - y₀) - (y - y₀)‖ := by abel_nf
      _ ≤ ‖(x - x₀) + (x₀ - y₀)‖ + ‖y - y₀‖ := norm_sub_le _ _
      _ ≤ ‖x - x₀‖ + ‖x₀ - y₀‖ + ‖y - y₀‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖x₀ - y₀‖ + 2 * δ := by linarith


private theorem gagliardo_enorm_rpow_eq {r p : ℝ} (hp : 0 < p) (u : Rn N → ℝ) (z : Rn N × Rn N) :
    ‖MeasureTheory.gagliardoDiffQuotient N r p u z‖ₑ ^ p =
      ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) := by
  rw [MeasureTheory.gagliardoDiffQuotient_apply]
  by_cases h : z.1 = z.2
  · simp [h, ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _),
      ENNReal.div_rpow_of_nonneg _ _ hp.le, ← Real.eNorm_eq_ofReal_abs]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hp.ne']

private theorem gagliardoReal_ge_of_ball_lower {σ p c δ M : ℝ} (hp : 0 < p)
    (hc : 0 ≤ c) (hM : 0 < M) {x₀ y₀ : Rn N} {w : Rn N → ℝ}
    (hw : gagliardo σ p w ≠ ⊤)
    (hdist : ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ M)
    (hlb : ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, c * ‖x - y‖ ^ σ ≤ |w x - w y|) :
    c * (volume.real (ball x₀ δ) * volume.real (ball y₀ δ) / M ^ N) ^ (1 / p) ≤
      gagliardoReal σ p w := by
  let B := ball x₀ δ ×ˢ ball y₀ δ
  have hle_pow : ENNReal.ofReal (c ^ p / M ^ N) * (volume (ball x₀ δ) * volume (ball y₀ δ)) ≤
      gagliardo σ p w ^ p := by
    rw [gagliardo_pow_eq_lintegral hp]
    calc ENNReal.ofReal (c ^ p / M ^ N) * (volume (ball x₀ δ) * volume (ball y₀ δ))
        = ∫⁻ _ in B, ENNReal.ofReal (c ^ p / M ^ N) ∂(volume.prod volume) := by
          rw [setLIntegral_const, Measure.prod_prod]
      _ ≤ ∫⁻ z in B, ‖w z.1 - w z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + σ * p)
            ∂(volume.prod volume) :=
          setLIntegral_mono' (measurableSet_ball.prod measurableSet_ball) fun z hz ↦ by
            obtain ⟨hpos, hleM⟩ := hdist z.1 hz.1 z.2 hz.2
            rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ENNReal.ofReal_rpow_of_pos hpos,
              ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hnum : c ^ p * ‖z.1 - z.2‖ ^ (σ * p) ≤ |w z.1 - w z.2| ^ p := by
              rw [Real.rpow_mul (norm_nonneg _),
                ← Real.mul_rpow hc (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (by positivity) (hlb z.1 hz.1 z.2 hz.2) hp.le
            rw [Real.rpow_add hpos, div_le_div_iff₀ (pow_pos hM N) (by positivity)]
            calc c ^ p * (‖z.1 - z.2‖ ^ (N : ℝ) * ‖z.1 - z.2‖ ^ (σ * p))
                = (c ^ p * ‖z.1 - z.2‖ ^ (σ * p)) * ‖z.1 - z.2‖ ^ N := by
                  rw [Real.rpow_natCast]; ring
              _ ≤ |w z.1 - w z.2| ^ p * M ^ N :=
                  mul_le_mul hnum (pow_le_pow_left₀ hpos.le hleM N) (by positivity) (by positivity)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hrpow := ENNReal.rpow_le_rpow hle_pow (one_div_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hrpow
  have hto := ENNReal.toReal_mono hw hrpow
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← gagliardoReal_apply] at hto
  have h1 : (c ^ p / M ^ N * (volume.real (ball x₀ δ) * volume.real (ball y₀ δ))) ^ (1 / p) =
      c * (volume.real (ball x₀ δ) * volume.real (ball y₀ δ) / M ^ N) ^ (1 / p) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]
  exact h1.symm.le.trans hto

/-- Shared open-ball neighborhood lemma: if `c' < |u₀ x₀ - u₀ y₀| / ‖x₀ - y₀‖ ^ σ`, then there
exist `δ, m, M > 0` such that `m ≤ ‖x - y‖ ≤ M` and `c' * ‖x - y‖ ^ σ ≤ |u₀ x - u₀ y|` on
`ball x₀ δ × ball y₀ δ`. -/
private theorem exists_ball_quotient_lower {σ c' : ℝ} {u₀ : Rn N → ℝ} (hu₀ : Continuous u₀)
    {x₀ y₀ : Rn N} (hxy : x₀ ≠ y₀) (hgt : c' < |u₀ x₀ - u₀ y₀| / ‖x₀ - y₀‖ ^ σ) :
    ∃ δ > 0, ∃ m > 0, ∃ M > 0,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ,
        m ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ M ∧ c' * ‖x - y‖ ^ σ ≤ |u₀ x - u₀ y| := by
  have hd : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hcont_q :
      ContinuousAt (fun z : Rn N × Rn N ↦ |u₀ z.1 - u₀ z.2| / ‖z.1 - z.2‖ ^ σ) (x₀, y₀) :=
    (((hu₀.comp continuous_fst).sub (hu₀.comp continuous_snd)).abs.continuousAt).div
      (((continuous_fst.sub continuous_snd).norm.continuousAt).rpow_const (Or.inl hd.ne'))
      (Real.rpow_pos_of_pos hd σ).ne'
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont_q
    (|u₀ x₀ - u₀ y₀| / ‖x₀ - y₀‖ ^ σ - c') (sub_pos.mpr hgt)
  let δ : ℝ := min (δ₀ / 2) (‖x₀ - y₀‖ / 4)
  refine ⟨δ, lt_min (half_pos hδ₀) (by positivity), ‖x₀ - y₀‖ / 2, half_pos hd, ‖x₀ - y₀‖ + 2 * δ,
    by have : 0 < δ := lt_min (half_pos hδ₀) (by positivity); positivity, fun x hx y hy ↦ ?_⟩
  have hdb := ball_prod_dist_bounds (min_le_right _ _) hx hy
  refine ⟨hdb.1, hdb.2, ?_⟩
  have hclose := hball (show dist (x, y) (x₀, y₀) < δ₀ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (mem_ball.mp hx) (by linarith [min_le_left (δ₀ / 2) (‖x₀ - y₀‖ / 4)]),
      lt_of_lt_of_le (mem_ball.mp hy) (by linarith [min_le_left (δ₀ / 2) (‖x₀ - y₀‖ / 4)])⟩)
  rw [Real.dist_eq] at hclose
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos ((half_pos hd).trans_le hdb.1) σ)).mp
    (by linarith [(abs_lt.mp hclose).1])).le

/-- Lower semicontinuity from $W_0^{s, p_n}(\Omega)$ to the limiting Hölder seminorm
$|u_0|_s \le L$ as $p_n \to \infty$. -/
theorem holderSeminorm_le_liminf_gagliardo (hΩb : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1) {pseq : ℕ → ℝ} (hp : Tendsto pseq atTop atTop)
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ}
    (huc : ∀ n, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ sSup (Set.range fun x ↦ |u n x - u₀ x|)) atTop (𝓝 0))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ᶠ n in atTop, gagliardoReal s (pseq n) (u n) ≤ L)
    (hfin : ∀ᶠ n in atTop, gagliardo s (pseq n) (u n) ≠ ⊤) :
    MemHolder s.toNNReal u₀ ∧ holderSeminorm s u₀ ≤ L := by
  rw [memC0_iff] at hu₀c
  have huc' : ∀ n, Continuous (u n) ∧ ∀ x, x ∉ Ω → u n x = 0 := fun n ↦ (memC0_iff _ _).mp (huc n)
  have hbdd_diff : ∀ n : ℕ, BddAbove (Set.range fun x ↦ |u n x - u₀ x|) := fun n ↦ by
    obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
      ((huc' n).1.sub hu₀c.1).continuousOn
    refine ⟨max C 0, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    by_cases hx : x ∈ Ω
    · rw [← Real.norm_eq_abs]; exact (hC x (subset_closure hx)).trans (le_max_left _ _)
    · rw [(huc' n).2 x hx, hu₀c.2 x hx, sub_self, abs_zero]; exact le_max_right _ _
  have hhw : HolderWith L.toNNReal s.toNNReal u₀ := holderWith_of_abs_le hL hs0.le fun x₀ y₀ ↦ by
    by_cases hxy : x₀ = y₀
    · rw [hxy, sub_self, abs_zero]; positivity
    · have hd : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos hd s)]
      set Q : ℝ := |u₀ x₀ - u₀ y₀| / ‖x₀ - y₀‖ ^ s
      by_contra hlt; push Not at hlt
      let c : ℝ := max (Q / 2) ((L + Q) / 2)
      have hc0 : 0 < c := (half_pos (hL.trans_lt hlt)).trans_le (le_max_left _ _)
      have hcQ : c < Q := max_lt (half_lt_self (hL.trans_lt hlt)) (by linarith)
      have hLc : L < c := (by linarith : L < (L + Q) / 2).trans_le (le_max_right _ _)
      set c' : ℝ := (c + Q) / 2 with hc'_def
      obtain ⟨δ, hδ, m, hm, M, hM, hball⟩ :=
        exists_ball_quotient_lower hu₀c.1 hxy (show c' < Q by linarith [hc'_def])
      let η : ℝ := (c' - c) * m ^ s / 2
      have hη : 0 < η := div_pos (mul_pos (by linarith [hc'_def])
        (Real.rpow_pos_of_pos hm s)) zero_lt_two
      let A : ℝ := volume.real (ball x₀ δ) * volume.real (ball y₀ δ) / M ^ N
      have hA : 0 < A :=
        div_pos (mul_pos (volume_real_ball_pos x₀ hδ) (volume_real_ball_pos y₀ hδ)) (pow_pos hM N)
      have hev_le : ∀ᶠ n in atTop, c * A ^ (1 / pseq n) ≤ L := by
        filter_upwards [hunif.eventually (gt_mem_nhds hη), hp.eventually (eventually_gt_atTop 0),
          hbound, hfin] with n hun hpn hbn hfn
        refine (gagliardoReal_ge_of_ball_lower hpn hc0.le hM hfn
          (fun x hx y hy ↦ ⟨hm.trans_le (hball x hx y hy).1, (hball x hx y hy).2.1⟩)
          (fun x hx y hy ↦ ?_)).trans hbn
        obtain ⟨hm_le, _, h1⟩ := hball x hx y hy
        have hux : |u n x - u₀ x| ≤ η := (le_csSup (hbdd_diff n) ⟨x, rfl⟩).trans hun.le
        have huy : |u n y - u₀ y| ≤ η := (le_csSup (hbdd_diff n) ⟨y, rfl⟩).trans hun.le
        have htri : |u₀ x - u₀ y| ≤ |u n x - u₀ x| + |u n x - u n y| + |u n y - u₀ y| := by
          calc |u₀ x - u₀ y| = |(u₀ x - u n x) + (u n x - u n y) + (u n y - u₀ y)| := by ring_nf
            _ ≤ |u₀ x - u n x| + |u n x - u n y| + |u n y - u₀ y| :=
                (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
            _ = _ := by rw [abs_sub_comm]
        have hpow : (c' - c) * m ^ s ≤ (c' - c) * ‖x - y‖ ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hm_le hs0.le) (by linarith [hc'_def])
        have hη_eq : 2 * η = (c' - c) * m ^ s := by simp only [η]; ring
        linarith
      exact absurd (le_of_tendsto (tendsto_const_mul_rpow_one_div hp hA) hev_le) (not_le.mpr hLc)
  refine ⟨hhw.memHolder, ?_⟩
  rw [holderSeminorm_apply]
  have hle : (nnHolderNorm s.toNNReal u₀ : ℝ) ≤ (L.toNNReal : ℝ) := by
    exact_mod_cast hhw.nnholderNorm_le
  rwa [Real.coe_toNNReal L hL] at hle

/-! ### Section 4: Lemma `lemma_asymp` -/

private theorem abs_le_holderSeminorm_mul_distBoundary [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {σ : ℝ} (hσ0 : 0 < σ) {u : Rn N → ℝ} (hu : MemC0Holder Ω σ u) (x : Rn N) :
    |u x| ≤ holderSeminorm σ u * (distBoundary Ω x) ^ σ := by
  rw [memC0Holder_iff, memC0_iff] at hu
  have hcompl_ne : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hΩb
  have hle_eps : ∀ ε > 0, |u x| ≤ holderSeminorm σ u * (distBoundary Ω x + ε) ^ σ := fun ε hε ↦ by
    obtain ⟨w, hw, hdist⟩ := (Metric.infDist_lt_iff hcompl_ne).mp
      (lt_add_of_pos_right (Metric.infDist x Ωᶜ) hε)
    calc |u x| = |u x - u w| := by rw [hu.1.2 w hw, sub_zero]
      _ ≤ holderSeminorm σ u * ‖x - w‖ ^ σ := holderSeminorm_bound hσ0.le hu.2 x w
      _ ≤ holderSeminorm σ u * (distBoundary Ω x + ε) ^ σ := by
          rw [← dist_eq_norm, distBoundary_apply]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist.le hσ0.le)
            (by rw [holderSeminorm_apply]; exact NNReal.coe_nonneg _)
  have htend : Tendsto (fun n : ℕ ↦ holderSeminorm σ u * (distBoundary Ω x + (1 : ℝ) / (n + 1)) ^ σ)
      atTop (𝓝 (holderSeminorm σ u * (distBoundary Ω x) ^ σ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ distBoundary Ω x + (1 : ℝ) / ((n : ℝ) + 1)) atTop
        (𝓝 (distBoundary Ω x + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h1
    exact (((Real.continuous_rpow_const hσ0.le).tendsto _).comp h1).const_mul _
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hle_eps _ (by positivity))

/-- Lemma `lemmaasymp` (`main.tex:500-504`): if $u \in C_0^{0,\sigma}(\overline{\Omega}) \cap
W^{\sigma, q}(\Omega)$ with $0 < \sigma < 1$ and $q > 1$, then $u \in W_0^{\sigma, p}(\Omega)$
for all $p \ge q$ and $[u]_{\sigma, p} \to |u|_\sigma$ as $p \to \infty$. -/
theorem lemma_asymp [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {σ q : ℝ} (hσ0 : 0 < σ) (_hσ1 : σ < 1) (hq : 1 < q)
    {u : Rn N → ℝ} (huH : MemC0Holder Ω σ u) (huW : MemWsp Ω σ q u) :
    (∀ p ≥ q, MemW0sp Ω σ p u) ∧
      Tendsto (fun p ↦ gagliardoReal σ p u) atTop (𝓝 (holderSeminorm σ u)) := by
  have huH' : (Continuous u ∧ ∀ x, x ∉ Ω → u x = 0) ∧ MemHolder σ.toNNReal u := by
    simpa only [memC0Holder_iff, memC0_iff] using huH
  have huW' : MemLp u (ENNReal.ofReal q) (volume.restrict Ω) ∧
      MeasureTheory.gagliardoSeminorm N σ q Ω volume u ≠ ⊤ := (memWsp_iff _ _ _ _).mp huW
  have hq0 : 0 < q := zero_lt_one.trans hq
  set H : ℝ := holderSeminorm σ u
  have hH0 : 0 ≤ H := by simp only [H, holderSeminorm_apply]; exact NNReal.coe_nonneg _
  have hcompl_ne : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hΩb
  -- Step 1: `gagliardo σ q u ≠ ⊤` by splitting into `Ω×Ω`, `Ω×Ωᶜ`, `Ωᶜ×Ω`.
  have hgq_ne_top : gagliardo σ q u ≠ ⊤ := by
    have hpow_lt : gagliardo σ q u ^ q < ⊤ := by
      rw [gagliardo_pow_eq_lintegral hq0]
      let f : Rn N × Rn N → ℝ≥0∞ := fun z ↦
        ‖u z.1 - u z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + σ * q)
      have hf_meas : Measurable f :=
        ((((huH'.1.1.measurable.comp measurable_fst).sub
          (huH'.1.1.measurable.comp measurable_snd)).eNorm).pow_const q).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      have hI1 : ∫⁻ z, (Ω ×ˢ Ω).indicator f z ∂(volume.prod volume) < ⊤ := by
        rw [lintegral_indicator (hΩo.measurableSet.prod hΩo.measurableSet), ← Measure.prod_restrict]
        have hWq_pow : MeasureTheory.gagliardoSeminorm N σ q Ω volume u ^ q < ⊤ :=
          ENNReal.rpow_lt_top_of_nonneg hq0.le huW'.2
        rw [MeasureTheory.gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hWq_pow
        convert hWq_pow using 1
        exact lintegral_congr fun z ↦ (gagliardo_enorm_rpow_eq hq0 u z).symm
      let C_out : ℝ≥0∞ := ENNReal.ofReal (H ^ q * ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-(σ * q))))) *
        volume (ball (0 : Rn N) 1)
      have hCout_lt : C_out < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
      have hrow_out : ∀ x ∈ Ω, ∫⁻ y in Ωᶜ, f (x, y) ≤ C_out := fun x hx ↦ by
        set ρ : ℝ := distBoundary Ω x with hρ_def
        have hρ : 0 < ρ := by
          rw [hρ_def, distBoundary_apply]
          exact (Metric.infDist_pos_iff_notMem_closure hcompl_ne).mp (by
            rwa [hΩo.isClosed_compl.closure_eq, mem_compl_iff, not_not])
        have hux : ‖u x‖ₑ ^ q ≤ ENNReal.ofReal (H ^ q * ρ ^ (σ * q)) := by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
          refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _)
            (abs_le_holderSeminorm_mul_distBoundary hΩb hσ0 huH x) hq0.le).trans_eq (by
              rw [Real.mul_rpow hH0 (by positivity), ← Real.rpow_mul hρ.le]))
        have hsub : Ωᶜ ⊆ (ball x ρ)ᶜ := fun y hy ↦ by
          simp only [mem_compl_iff, mem_ball, not_lt, hρ_def, distBoundary_apply]
          rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hy
        calc ∫⁻ y in Ωᶜ, f (x, y)
            ≤ ∫⁻ y in Ωᶜ, ENNReal.ofReal (H ^ q * ρ ^ (σ * q)) * ‖y - x‖ₑ ^ (-((N : ℝ) + σ * q)) :=
              setLIntegral_mono' hΩo.isClosed_compl.measurableSet fun y hy ↦ by
                simp only [f, huH'.1.2 y hy, sub_zero]
                rw [← neg_sub y x, eNorm_neg, ENNReal.div_eq_inv_mul, mul_comm, ENNReal.rpow_neg]
                gcongr
          _ ≤ ENNReal.ofReal (H ^ q * ρ ^ (σ * q)) *
                ∫⁻ y in (ball x ρ)ᶜ, ‖y - x‖ₑ ^ (-((N : ℝ) + σ * q)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
          _ ≤ ENNReal.ofReal (H ^ q * ρ ^ (σ * q)) *
                (ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-(σ * q))) * ρ ^ (-(σ * q))) *
                  volume (ball (0 : Rn N) 1)) := by
              gcongr; exact lintegral_outer_shift (mul_pos hσ0 hq0) hρ x
          _ = C_out := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
              have hc : ρ ^ (σ * q) * ρ ^ (-(σ * q)) = 1 := by
                rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
              linear_combination H ^ q * ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-(σ * q)))) * hc
      have hI2 : ∫⁻ z, (Ω ×ˢ Ωᶜ).indicator f z ∂(volume.prod volume) ≤ volume Ω * C_out := by
        rw [lintegral_indicator (hΩo.measurableSet.prod hΩo.isClosed_compl.measurableSet),
          ← Measure.prod_restrict, lintegral_prod _ hf_meas.aemeasurable]
        exact (setLIntegral_mono' hΩo.measurableSet hrow_out).trans_eq
          ((setLIntegral_const _ _).trans (mul_comm _ _))
      have hI3 : ∫⁻ z, (Ωᶜ ×ˢ Ω).indicator f z ∂(volume.prod volume) ≤ volume Ω * C_out := by
        rw [lintegral_indicator (hΩo.isClosed_compl.measurableSet.prod hΩo.measurableSet),
          ← Measure.prod_restrict, lintegral_prod_symm _ hf_meas.aemeasurable]
        refine (setLIntegral_congr_fun hΩo.measurableSet fun y _ ↦
          setLIntegral_congr_fun hΩo.isClosed_compl.measurableSet fun x _ ↦ by
            simp only [f]; rw [← neg_sub (u y) (u x), eNorm_neg, ← neg_sub y x, eNorm_neg]).trans_le
          ((setLIntegral_mono' hΩo.measurableSet hrow_out).trans_eq
            ((setLIntegral_const _ _).trans (mul_comm _ _)))
      have hm1 := hf_meas.indicator (hΩo.measurableSet.prod hΩo.measurableSet)
      have hm2 := hf_meas.indicator (hΩo.measurableSet.prod hΩo.isClosed_compl.measurableSet)
      calc ∫⁻ z, f z ∂(volume.prod volume)
          ≤ ∫⁻ z, (((Ω ×ˢ Ω).indicator f + (Ω ×ˢ Ωᶜ).indicator f) z + (Ωᶜ ×ˢ Ω).indicator f z)
              ∂(volume.prod volume) := lintegral_mono fun ⟨x, y⟩ ↦ by
                by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω <;>
                  simp [f, hx, hy, huH'.1.2, ENNReal.zero_rpow_of_pos hq0]
        _ = (∫⁻ z, (Ω ×ˢ Ω).indicator f z ∂(volume.prod volume)) +
              (∫⁻ z, (Ω ×ˢ Ωᶜ).indicator f z ∂(volume.prod volume)) +
              (∫⁻ z, (Ωᶜ ×ˢ Ω).indicator f z ∂(volume.prod volume)) := by
            rw [lintegral_add_left (hm1.add hm2)]
            simp_rw [Pi.add_apply]; rw [lintegral_add_left hm1]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hI1,
              hI2.trans_lt (ENNReal.mul_lt_top hΩb.measure_lt_top hCout_lt)⟩,
              hI3.trans_lt (ENNReal.mul_lt_top hΩb.measure_lt_top hCout_lt)⟩
    intro htop; rw [htop, ENNReal.top_rpow_of_pos hq0] at hpow_lt; exact lt_irrefl ⊤ hpow_lt
  -- Step 2: interpolation for `p ≥ q`.
  have hinterp : ∀ p ≥ q,
      gagliardo σ p u ≤ ENNReal.ofReal H ^ (1 - q / p) * gagliardo σ q u ^ (q / p) := fun p hp ↦ by
    have hp0 : 0 < p := hq0.trans_le hp
    have hpow : gagliardo σ p u ^ p ≤ ENNReal.ofReal H ^ (p - q) * gagliardo σ q u ^ q := by
      rw [gagliardo_pow_eq_lintegral hp0, gagliardo_pow_eq_lintegral hq0,
        ← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun z ↦ ?_
      by_cases hxy : z.1 = z.2
      · simp [hxy, ENNReal.zero_rpow_of_pos hp0]
      · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hne0 : ‖z.1 - z.2‖ₑ ≠ 0 := by simp [sub_eq_zero, hxy]
        have h1 : ‖u z.1 - u z.2‖ₑ ^ (p - q) ≤
            ENNReal.ofReal H ^ (p - q) * ‖z.1 - z.2‖ₑ ^ (σ * (p - q)) := by
          rw [ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hp)]
          refine ENNReal.rpow_le_rpow ?_ (sub_nonneg.mpr hp)
          rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
            ← ENNReal.ofReal_mul hH0]
          exact ENNReal.ofReal_le_ofReal (holderSeminorm_bound hσ0.le huH'.2 z.1 z.2)
        have h2 : ‖u z.1 - u z.2‖ₑ ^ p = ‖u z.1 - u z.2‖ₑ ^ (p - q) * ‖u z.1 - u z.2‖ₑ ^ q := by
          by_cases hu0 : ‖u z.1 - u z.2‖ₑ = 0
          · simp [hu0, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos hq0]
          · rw [← ENNReal.rpow_add _ _ hu0 eNorm_ne_top, sub_add_cancel]
        have h3 : ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + σ * p) =
            ‖z.1 - z.2‖ₑ ^ (σ * (p - q)) * ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + σ * q) := by
          rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top]; congr 1; ring
        have hden0 : ‖z.1 - z.2‖ₑ ^ (σ * (p - q)) ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0) eNorm_ne_top).ne'
        have hdent : ‖z.1 - z.2‖ₑ ^ (σ * (p - q)) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hσ0.le (sub_nonneg.mpr hp)) eNorm_ne_top
        rw [h2, h3]
        refine (ENNReal.div_le_div_right
          (mul_le_mul_of_nonneg_right h1 zero_le) _).trans_eq ?_
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hden0) (Or.inl hdent),
          ENNReal.div_eq_inv_mul]
        calc (‖z.1 - z.2‖ₑ ^ (σ * (p - q)))⁻¹ * (‖z.1 - z.2‖ₑ ^ ((N : ℝ) + σ * q))⁻¹ *
              (ENNReal.ofReal H ^ (p - q) * ‖z.1 - z.2‖ₑ ^ (σ * (p - q)) *
                ‖u z.1 - u z.2‖ₑ ^ q)
            = ENNReal.ofReal H ^ (p - q) * ((‖z.1 - z.2‖ₑ ^ ((N : ℝ) + σ * q))⁻¹ *
                ‖u z.1 - u z.2‖ₑ ^ q) * ((‖z.1 - z.2‖ₑ ^ (σ * (p - q)))⁻¹ *
                ‖z.1 - z.2‖ₑ ^ (σ * (p - q))) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hden0 hdent, mul_one]
    have hr := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hr
    rwa [show (p - q) * (1 / p) = 1 - q / p by field_simp [hp0.ne'],
      show q * (1 / p) = q / p by ring] at hr
  have hmem : ∀ p ≥ q, MemW0sp Ω σ p u := fun p hp ↦ by
    have hp0 : 0 < p := hq0.trans_le hp
    rw [memW0sp_iff, memC0_iff]
    exact ⟨huH'.1, ((hinterp p hp).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp hp0.le))
        ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hq0.le hp0.le) hgq_ne_top))).ne⟩
  refine ⟨hmem, ?_⟩
  -- Step 3: convergence `gagliardoReal σ p u → H`.
  rcases hH0.eq_or_lt with hH_eq | hH_pos
  · have hcu : ∀ x y, u x = u y := huH'.2.nnHolderNorm_eq_zero.mp (by
      have : (nnHolderNorm σ.toNNReal u : ℝ) = 0 := by
        simpa [H, holderSeminorm_apply] using hH_eq.symm
      exact_mod_cast this)
    rw [← hH_eq]
    refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop q) fun p hp ↦ ?_)
    have hp0 : 0 < p := hq0.trans_le hp
    have hpow0 : gagliardo σ p u ^ p = 0 := by
      rw [gagliardo_pow_eq_lintegral hp0]
      exact (lintegral_congr fun z ↦ by
        rw [hcu z.1 z.2, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0,
          ENNReal.zero_div]).trans lintegral_zero
    have h0 : gagliardo σ p u = 0 := by
      by_contra hne
      have := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) ((memW0sp_iff _ _ _ _).mp (hmem p hp)).2
        (p := p)
      rw [hpow0] at this; exact lt_irrefl 0 this
    dsimp only; rw [gagliardoReal_apply, h0, ENNReal.toReal_zero]
  · have hupper : ∀ p ≥ q,
        gagliardoReal σ p u ≤ H ^ (1 - q / p) * gagliardoReal σ q u ^ (q / p) := fun p hp ↦ by
      have hp0 : 0 < p := hq0.trans_le hp
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (sub_nonneg.mpr (div_le_one_of_le₀ hp hp0.le)) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq0.le hp0.le) hgq_ne_top)) (hinterp p hp)
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hH0, ← gagliardoReal_apply, ← gagliardoReal_apply] at hto
    have hlower : ∀ c, 0 < c → c < H →
        ∃ A > 0, ∀ p ≥ q, c * A ^ (1 / p) ≤ gagliardoReal σ p u := fun c hc0 hcH ↦ by
      obtain ⟨x₀, y₀, hxy, hgt⟩ : ∃ x₀ y₀ : Rn N, x₀ ≠ y₀ ∧ c * ‖x₀ - y₀‖ ^ σ < |u x₀ - u y₀| := by
        by_contra hall; push Not at hall
        have hle : (nnHolderNorm σ.toNNReal u : ℝ) ≤ (c.toNNReal : ℝ) := by
          exact_mod_cast (holderWith_of_abs_le hc0.le hσ0.le fun x y ↦ by
            by_cases hxy : x = y
            · rw [hxy, sub_self, abs_zero]; positivity
            · exact hall x y hxy).nnholderNorm_le
        rw [Real.coe_toNNReal c hc0.le, ← holderSeminorm_apply] at hle; linarith
      obtain ⟨δ, hδ, m, hm, M, hM, hball⟩ := exists_ball_quotient_lower huH'.1.1 hxy
        ((lt_div_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) σ)).mpr hgt)
      refine ⟨volume.real (ball x₀ δ) * volume.real (ball y₀ δ) / M ^ N,
        div_pos (mul_pos (volume_real_ball_pos x₀ hδ) (volume_real_ball_pos y₀ hδ)) (pow_pos hM N),
        fun p hp ↦ gagliardoReal_ge_of_ball_lower (hq0.trans_le hp) hc0.le hM
          ((memW0sp_iff _ _ _ _).mp (hmem p hp)).2
          (fun x hx y hy ↦ ⟨hm.trans_le (hball x hx y hy).1, (hball x hx y hy).2.1⟩)
          (fun x hx y hy ↦ (hball x hx y hy).2.2)⟩
    have hgq_pos : 0 < gagliardoReal σ q u := by
      obtain ⟨A, hA, hlb⟩ := hlower (H / 2) (half_pos hH_pos) (half_lt_self hH_pos)
      exact lt_of_lt_of_le (by positivity) (hlb q le_rfl)
    have htend_up : Tendsto (fun p : ℝ ↦ H ^ (1 - q / p) * gagliardoReal σ q u ^ (q / p))
        atTop (𝓝 H) := by
      have hqp : Tendsto (fun p : ℝ ↦ q / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa only [Function.comp_def, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] using
        ((Real.continuousAt_const_rpow hH_pos.ne').tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hqp)).mul
        ((Real.continuousAt_const_rpow hgq_pos.ne').tendsto.comp hqp)
    rw [Metric.tendsto_atTop]; intro ε hε
    let c : ℝ := max (H / 2) (H - ε / 2)
    have hc0 : 0 < c := (half_pos hH_pos).trans_le (le_max_left _ _)
    obtain ⟨A, hA, hlb⟩ := hlower c hc0 (max_lt (half_lt_self hH_pos) (by linarith))
    obtain ⟨P, hP⟩ := eventually_atTop.mp ((eventually_ge_atTop q).and
      ((htend_up.eventually (gt_mem_nhds (lt_add_of_pos_right H hε))).and
        ((tendsto_const_mul_rpow_one_div tendsto_id hA (c := c)).eventually (lt_mem_nhds
          ((by linarith : H - ε < H - ε / 2).trans_le (le_max_right _ _))))))
    refine ⟨P, fun p hp ↦ ?_⟩
    obtain ⟨hpq, hup_lt, hlo_gt⟩ := hP p hp
    dsimp only [id_eq] at hlo_gt
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hlb p hpq], by linarith [hupper p hpq]⟩

/-! ### Section 5: Smooth Hölder-Nonexpansive Approximation -/

private def softThresh (δ z : ℝ) : ℝ := max (z - δ) 0 - max (-z - δ) 0

private theorem softThresh_abs_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    |softThresh δ z - z| ≤ δ := by
  simp only [softThresh, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem softThresh_lipschitz {δ : ℝ} (hδ : 0 ≤ δ) (a b : ℝ) :
    |softThresh δ a - softThresh δ b| ≤ |a - b| := by
  simp only [softThresh, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private theorem softThresh_eq_zero {δ z : ℝ} (hz : |z| ≤ δ) : softThresh δ z = 0 := by
  have ⟨h1, h2⟩ := abs_le.mp hz
  simp only [softThresh, max_eq_right (by linarith : z - δ ≤ 0),
    max_eq_right (by linarith : -z - δ ≤ 0), sub_self]

/-- Smooth $C_0^1(\Omega)$ approximation of $u \in C_0^{0,\sigma}(\overline{\Omega})$ within
$\varepsilon$ in the supremum norm without increasing the $\sigma$-Hölder seminorm. -/
theorem exists_smooth_approx_holder [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {σ : ℝ} (hσ0 : 0 < σ) (_hσ1 : σ < 1) {u : Rn N → ℝ} (hu : MemC0Holder Ω σ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Rn N → ℝ, IsC01 w ∧ (∀ x, x ∉ Ω → w x = 0) ∧ (∀ x, |w x - u x| < ε) ∧
      holderSeminorm σ w ≤ holderSeminorm σ u := by
  have hu' : (Continuous u ∧ ∀ x, x ∉ Ω → u x = 0) ∧ MemHolder σ.toNNReal u := by
    simpa only [memC0Holder_iff, memC0_iff] using hu
  set H : ℝ := holderSeminorm σ u
  have hH0 : 0 ≤ H := by simp only [H, holderSeminorm_apply]; exact NNReal.coe_nonneg _
  set δ : ℝ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  let v : Rn N → ℝ := fun x ↦ softThresh δ (u x)
  have hv_cont : Continuous v :=
    ((hu'.1.1.sub continuous_const).max continuous_const).sub
      ((hu'.1.1.neg.sub continuous_const).max continuous_const)
  have hv_hold : ∀ x y, |v x - v y| ≤ H * ‖x - y‖ ^ σ := fun x y ↦
    (softThresh_lipschitz hδ.le (u x) (u y)).trans (holderSeminorm_bound hσ0.le hu'.2 x y)
  let K : Set (Rn N) := {x : Rn N | δ ≤ |u x|}
  have hK_sub : K ⊆ Ω := fun x hx ↦ by
    by_contra hnot; have : |u x| = 0 := by rw [hu'.1.2 x hnot, abs_zero]
    linarith [show δ ≤ |u x| from hx]
  have hK_cpt : IsCompact K :=
    isCompact_of_isClosed_isBounded (isClosed_le continuous_const hu'.1.1.abs) (hΩb.subset hK_sub)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, (isC01_iff _).mpr ⟨contDiff_const, HasCompactSupport.zero⟩, fun _ _ ↦ rfl,
      fun x ↦ ?_, by simp [holderSeminorm_apply, hH0]⟩
    simpa only [Pi.zero_apply, zero_sub, abs_neg] using
      (not_le.mp (by simp [K, hK_empty] : x ∉ K)).trans (by linarith [hδ_def] : δ < ε)
  · obtain ⟨x_min, hx_min, hmin⟩ :=
      hK_cpt.exists_isMinOn hK_ne (Metric.continuous_infDist_pt Ωᶜ).continuousOn
    let ρ₀ : ℝ := Metric.infDist x_min Ωᶜ
    have hρ₀ : 0 < ρ₀ := (Metric.infDist_pos_iff_notMem_closure
      (compl_nonempty_of_isBounded hΩb)).mp (by
      rw [hΩo.isClosed_compl.closure_eq, mem_compl_iff, not_not]; exact hK_sub hx_min)
    let r : ℝ := min (ρ₀ / 2) ((ε / (3 * (H + 1))) ^ (1 / σ)) / 2
    have hr : 0 < r := by
      have : 0 < (ε / (3 * (H + 1))) ^ (1 / σ) := Real.rpow_pos_of_pos (by positivity) _
      positivity
    have hr_lt_ρ₀ : r < ρ₀ := by
      have : min (ρ₀ / 2) ((ε / (3 * (H + 1))) ^ (1 / σ)) ≤ ρ₀ / 2 := min_le_left _ _
      change min (ρ₀ / 2) ((ε / (3 * (H + 1))) ^ (1 / σ)) / 2 < ρ₀; linarith
    have hr_holder : H * r ^ σ < ε / 3 := by
      have hr_lt : r < (ε / (3 * (H + 1))) ^ (1 / σ) :=
        (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt
          (half_lt_self (Real.rpow_pos_of_pos (by positivity) _))
      have hpow : r ^ σ < ε / (3 * (H + 1)) :=
        (Real.rpow_lt_rpow hr.le hr_lt hσ0).trans_eq (by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ0.ne', Real.rpow_one])
      calc H * r ^ σ ≤ H * (ε / (3 * (H + 1))) := mul_le_mul_of_nonneg_left hpow.le hH0
        _ < (H + 1) * (ε / (3 * (H + 1))) := mul_lt_mul_of_pos_right (lt_add_one H) (by positivity)
        _ = ε / 3 := by field_simp [(by linarith : H + 1 ≠ 0)]
    let φ : ContDiffBump (0 : Rn N) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let w : Rn N → ℝ := (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
    have hw_zero : ∀ x, x ∉ Ω → w x = 0 := fun x hx ↦ by
      have hv_ball : ∀ y ∈ ball x φ.rOut, v y = 0 := fun y hy ↦ by
        refine softThresh_eq_zero (not_le.mp fun hmem ↦ ?_).le
        rw [mem_ball] at hy
        have h1 : ρ₀ ≤ Metric.infDist y Ωᶜ := hmin hmem
        have h2 : Metric.infDist y Ωᶜ ≤ dist y x :=
          Metric.infDist_le_dist_of_mem (x := y) (s := Ωᶜ) hx
        have h3 : φ.rOut = r := rfl
        linarith
      have hvx : v x = 0 := hv_ball x (mem_ball_self φ.rOut_pos)
      rw [← hvx]; exact φ.normed_convolution_eq_right fun y hy ↦ (hv_ball y hy).trans hvx.symm
    have hw_hold : HolderWith (nnHolderNorm σ.toNNReal u) σ.toNNReal w := by
      have hpt : ∀ x y : Rn N, |w x - w y| ≤ H * ‖x - y‖ ^ σ := fun x y ↦ by
        have hint : ∀ z : Rn N, Integrable (fun t : Rn N ↦ φ.normed volume t * v (z - t)) volume :=
          fun z ↦ (φ.continuous_normed.mul
            (hv_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            φ.hasCompactSupport_normed.mul_right
        rw [show w x = ∫ t : Rn N, φ.normed volume t * v (x - t) by simp [w, convolution_def],
          show w y = ∫ t : Rn N, φ.normed volume t * v (y - t) by simp [w, convolution_def],
          ← integral_sub (hint x) (hint y)]
        calc |∫ t : Rn N, (φ.normed volume t * v (x - t) - φ.normed volume t * v (y - t))|
            ≤ ∫ t : Rn N, |φ.normed volume t * v (x - t) - φ.normed volume t * v (y - t)| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun t : Rn N ↦ φ.normed volume t * v (x - t) - φ.normed volume t * v (y - t))
          _ ≤ ∫ t : Rn N, φ.normed volume t * (H * ‖x - y‖ ^ σ) :=
              integral_mono ((hint x).sub (hint y)).abs
                ((φ.continuous_normed.integrable_of_hasCompactSupport
                  φ.hasCompactSupport_normed).mul_const _) fun t ↦ by
                rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
                refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
                simpa [sub_sub_sub_cancel_right] using hv_hold (x - t) (y - t)
          _ = H * ‖x - y‖ ^ σ := by rw [integral_mul_const, φ.integral_normed, one_mul]
      simpa only [H, holderSeminorm_apply, Real.toNNReal_coe] using
        holderWith_of_abs_le hH0 hσ0.le hpt
    refine ⟨w, (isC01_iff _).mpr ⟨φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := 1)) hv_cont.locallyIntegrable,
      HasCompactSupport.of_support_subset_isCompact hΩb.isCompact_closure fun x hx ↦
        subset_closure (by by_contra h; exact hx (hw_zero x h))⟩, hw_zero, fun x ↦ ?_, ?_⟩
    · have h1 : |w x - v x| ≤ H * r ^ σ := by
        simpa only [Real.dist_eq] using
          φ.dist_normed_convolution_le hv_cont.aestronglyMeasurable fun y hy ↦ by
            rw [Real.dist_eq]
            exact (hv_hold y x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
              (by simpa [mem_ball, dist_eq_norm] using hy.le) hσ0.le) hH0)
      linarith [abs_sub_le (w x) (v x) (u x), softThresh_abs_sub_le hδ.le (u x)]
    · change holderSeminorm σ w ≤ holderSeminorm σ u
      rw [holderSeminorm_apply, holderSeminorm_apply]; exact_mod_cast hw_hold.nnholderNorm_le


end

end Papers.arxiv_2304_00315
