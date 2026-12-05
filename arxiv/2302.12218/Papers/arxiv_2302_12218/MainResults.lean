module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Pan, "An Elementary Proof of the
   Prime Number Theorem based on M\"obius Function", arXiv:2302.12218 (v1),
   https://arxiv.org/abs/2302.12218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12218.Lemmas

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Main Theorems of `arXiv:2302.12218v1` (Prime Number Theorem via Möbius Function)

This module formalizes Section 4 of Junda Pan's paper
*"An Elementary Proof of the Prime Number Theorem based on Möbius Function"* (`arXiv:2302.12218v1`):

- **Theorem 1** (`theorem1_limsup_abs_scaledMertensLogAvg_eq_zero`,
  `tendsto_scaledMertensLogAvg_zero`):
  $\ell := \limsup_{x \to +\infty} |\mathcal{H}(x)| = 0$ and
  $\lim_{x \to +\infty} \mathcal{H}(x) = 0$.
- **Main Result, Equation (2)** (`tendsto_mertens_div_zero`):
  $\lim_{x \to +\infty} \frac{M(x)}{x} = 0$.
- **Equations (24)–(25) & Corollary 1** (`scaledMertens_sub_cesaro_tendsto_zero`,
  `limsup_abs_scaledMertens_eq_zero`, `corollary1_tendsto_scaledMertens_zero`):
  $|H(x)| \le \frac{1}{x} \int_0^x |H(y)|\,dy + o(1)$, $\limsup_{x \to +\infty} |H(x)| = 0$,
  and $\lim_{x \to +\infty} H(x) = 0$.

All proofs in this module are unconditional under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped Topology

namespace Papers.arxiv_2302_12218

/-! ### Contraction Iteration $(1 + \lambda)^n$ -/

private lemma one_add_mul_le_one_add_pow {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ n : ℕ, 1 + (n : ℝ) * lam ≤ (1 + lam) ^ n
  | 0 => by simp
  | n + 1 => by
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      have ih := one_add_mul_le_one_add_pow hlam n
      have hnn : 0 ≤ (n : ℝ) * lam ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg lam)
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + lam)]

/-! ### Block Contraction and Kernel Smoothing in Logarithmic Coordinates -/

private lemma continuousOn_constant_sign_of_ne_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hnz : ∀ t ∈ Set.Icc a b, f t ≠ 0) :
    (∀ t ∈ Set.Icc a b, 0 ≤ f t) ∨ (∀ t ∈ Set.Icc a b, f t ≤ 0) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨t₁, ht₁, hlt₁⟩, ⟨t₂, ht₂, hgt₂⟩⟩
  rcases le_total t₁ t₂ with h12 | h21
  · obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc h12
      (hf_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2)) ⟨hlt₁.le, hgt₂.le⟩
    exact hnz t₀ ⟨ht₁.1.trans ht₀.1, ht₀.2.trans ht₂.2⟩ hft₀
  · obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc' h21
      (hf_cont.mono (Set.Icc_subset_Icc ht₂.1 ht₁.2)) ⟨hlt₁.le, hgt₂.le⟩
    exact hnz t₀ ⟨ht₂.1.trans ht₀.1, ht₀.2.trans ht₁.2⟩ hft₀

private lemma integral_abs_logCoordMertensAvg_block_le {M₀ α η a : ℝ}
    (hM₀ : 0 < M₀)
    (hInt : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → |∫ u in u₁..u₂, logCoordMertensAvg u| ≤ M₀)
    (hα : 0 < α) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hbnd : ∀ u ∈ Set.Icc a (a + (4 * M₀ / α + 1)), |logCoordMertensAvg u| ≤ α + η) :
    let L : ℝ := 4 * M₀ / α + 1
    let δ : ℝ := min (L / 2) (α / 8)
    (∫ u in a..(a + L), |logCoordMertensAvg u|) ≤ α * (1 - δ / (4 * L)) * L + η * L := by
  intro L δ
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_half : δ ≤ L / 2 := min_le_left _ _
  have hδ_le_eighth : δ ≤ α / 8 := min_le_right _ _
  have hexists_small : ∃ u₀ ∈ Set.Icc a (a + L), |logCoordMertensAvg u₀| ≤ α / 2 := by
    by_contra hnot
    push Not at hnot
    have hnz : ∀ u ∈ Set.Icc a (a + L), logCoordMertensAvg u ≠ 0 := fun u hu hzero ↦ by
      have h1 := hnot u hu
      rw [hzero, abs_zero] at h1
      linarith
    have hint_ge : (α / 2) * L ≤ ∫ u in a..(a + L), |logCoordMertensAvg u| := by
      calc (α / 2) * L = ∫ _ in a..(a + L), (α / 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in a..(a + L), |logCoordMertensAvg u| :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (continuous_logCoordMertensAvg.abs.intervalIntegrable a (a + L))
              fun u hu ↦ (hnot u hu).le
    have hint_le : (∫ u in a..(a + L), |logCoordMertensAvg u|) ≤ M₀ := by
      rcases continuousOn_constant_sign_of_ne_zero
          continuous_logCoordMertensAvg.continuousOn hnz with hpos | hneg
      · have heq : (∫ u in a..(a + L), |logCoordMertensAvg u|) =
            ∫ u in a..(a + L), logCoordMertensAvg u := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact abs_of_nonneg (hpos u hu)
        exact heq ▸ (le_abs_self _).trans (hInt a (a + L) ha (by linarith))
      · have heq : (∫ u in a..(a + L), |logCoordMertensAvg u|) =
            -(∫ u in a..(a + L), logCoordMertensAvg u) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact abs_of_nonpos (hneg u hu)
        exact heq ▸ (neg_le_abs _).trans (hInt a (a + L) ha (by linarith))
    have hgt : M₀ < (α / 2) * L := by
      dsimp [L]; field_simp [hα.ne']; linarith
    linarith
  obtain ⟨u₀, hu₀, hgu₀⟩ := hexists_small
  let p : ℝ := if u₀ ≤ a + L / 2 then u₀ else u₀ - δ
  let q : ℝ := if u₀ ≤ a + L / 2 then u₀ + δ else u₀
  have hap : a ≤ p := by
    dsimp [p]; split_ifs with h
    · exact hu₀.1
    · push Not at h; linarith
  have hpq : p ≤ q := by dsimp [p, q]; split_ifs <;> linarith
  have hqb : q ≤ a + L := by
    dsimp [q]; split_ifs with h
    · linarith
    · exact hu₀.2
  have hlen_pq : q - p = δ := by dsimp [p, q]; split_ifs <;> ring
  have hsmall_pq : ∀ u ∈ Set.Icc p q, |logCoordMertensAvg u| ≤ 3 * α / 4 := by
    intro u hu
    have hdist : |u - u₀| ≤ δ := by
      dsimp [p, q] at hu
      split_ifs at hu
      · rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      · rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
    have hlip := abs_logCoordMertensAvg_sub_le (ha.trans hu₀.1)
      (ha.trans (hap.trans hu.1))
    have htri := abs_add_le (logCoordMertensAvg u₀)
      (logCoordMertensAvg u - logCoordMertensAvg u₀)
    rw [add_sub_cancel] at htri
    linarith
  have hi1 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume a p :=
    continuous_logCoordMertensAvg.abs.intervalIntegrable a p
  have hi2 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume p q :=
    continuous_logCoordMertensAvg.abs.intervalIntegrable p q
  have hi3 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume q (a + L) :=
    continuous_logCoordMertensAvg.abs.intervalIntegrable q (a + L)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  have hint1 : (∫ u in a..p, |logCoordMertensAvg u|) ≤ (α + η) * (p - a) := by
    calc (∫ u in a..p, |logCoordMertensAvg u|)
        ≤ ∫ _ in a..p, (α + η) :=
          intervalIntegral.integral_mono_on hap hi1 intervalIntegrable_const
            fun u hu ↦ hbnd u ⟨hu.1, hu.2.trans (hpq.trans hqb)⟩
      _ = (α + η) * (p - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hint2 : (∫ u in p..q, |logCoordMertensAvg u|) ≤ (3 * α / 4) * δ := by
    calc (∫ u in p..q, |logCoordMertensAvg u|)
        ≤ ∫ _ in p..q, (3 * α / 4) :=
          intervalIntegral.integral_mono_on hpq hi2 intervalIntegrable_const hsmall_pq
      _ = (3 * α / 4) * (q - p) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (3 * α / 4) * δ := by rw [hlen_pq]
  have hint3 : (∫ u in q..(a + L), |logCoordMertensAvg u|) ≤ (α + η) * (a + L - q) := by
    calc (∫ u in q..(a + L), |logCoordMertensAvg u|)
        ≤ ∫ _ in q..(a + L), (α + η) :=
          intervalIntegral.integral_mono_on hqb hi3 intervalIntegrable_const
            fun u hu ↦ hbnd u ⟨(hap.trans hpq).trans hu.1, hu.2⟩
      _ = (α + η) * (a + L - q) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have halg : (α + η) * (p - a) + (3 * α / 4) * δ + (α + η) * (a + L - q) ≤
      α * (1 - δ / (4 * L)) * L + η * L := by
    have hrem : p - a + (a + L - q) = L - δ := by linarith
    have heq1 : (α + η) * (p - a) + (3 * α / 4) * δ + (α + η) * (a + L - q) =
        (α + η) * (L - δ) + (3 * α / 4) * δ := by
      calc (α + η) * (p - a) + (3 * α / 4) * δ + (α + η) * (a + L - q)
          = (α + η) * (p - a + (a + L - q)) + (3 * α / 4) * δ := by ring
        _ = (α + η) * (L - δ) + (3 * α / 4) * δ := by rw [hrem]
    have heq2 : α * (1 - δ / (4 * L)) * L = α * L - α * δ / 4 := by
      field_simp [hL_pos.ne']
    rw [heq1, heq2]; nlinarith
  linarith

private lemma integral_abs_logCoordMertensAvg_subinterval_le {M₀ α η u₀ : ℝ}
    (hM₀ : 0 < M₀)
    (hInt : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → |∫ u in u₁..u₂, logCoordMertensAvg u| ≤ M₀)
    (hα : 0 < α) (hη : 0 ≤ η) (hu₀ : 0 ≤ u₀)
    (hbnd : ∀ u : ℝ, u₀ ≤ u → |logCoordMertensAvg u| ≤ α + η)
    {v S : ℝ} (hv : u₀ ≤ v) (hS : v ≤ S) :
    let L : ℝ := 4 * M₀ / α + 1
    let δ : ℝ := min (L / 2) (α / 8)
    (∫ u in v..S, |logCoordMertensAvg u|) ≤
      (α * (1 - δ / (4 * L)) + η) * (S - v) + (α + η) * L := by
  intro L δ
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hδ_le_half : δ ≤ L / 2 := min_le_left _ _
  have hc_nn : 0 ≤ α * (1 - δ / (4 * L)) + η := by
    have h1 : δ / (4 * L) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hblocks : ∀ k : ℕ,
      (∫ u in v..(v + (k : ℝ) * L), |logCoordMertensAvg u|) ≤
        (α * (1 - δ / (4 * L)) + η) * ((k : ℝ) * L) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep_eq : v + ((k + 1 : ℕ) : ℝ) * L = (v + (k : ℝ) * L) + L := by
          push_cast; ring
        rw [hstep_eq]
        have hi1 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume
            v (v + (k : ℝ) * L) :=
          continuous_logCoordMertensAvg.abs.intervalIntegrable v (v + (k : ℝ) * L)
        have hi2 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume
            (v + (k : ℝ) * L) ((v + (k : ℝ) * L) + L) :=
          continuous_logCoordMertensAvg.abs.intervalIntegrable
            (v + (k : ℝ) * L) ((v + (k : ℝ) * L) + L)
        have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hkL_nn : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg k) hL_pos.le
        have hvk_nn : 0 ≤ v + (k : ℝ) * L :=
          (hu₀.trans hv).trans (le_add_of_nonneg_right hkL_nn)
        have hblk := integral_abs_logCoordMertensAvg_block_le hM₀ hInt hα hη hvk_nn
          fun u hu ↦ hbnd u (hv.trans ((le_add_of_nonneg_right hkL_nn).trans hu.1))
        have hrhs : (α * (1 - δ / (4 * L)) + η) * ((k : ℝ) * L) +
            (α * (1 - δ / (4 * L)) * L + η * L) =
            (α * (1 - δ / (4 * L)) + η) * (((k : ℝ) + 1) * L) := by ring
        push_cast
        linarith
  set N : ℕ := ⌊(S - v) / L⌋₊
  have hNL_le : (N : ℝ) * L ≤ S - v :=
    (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hS) hL_pos.le))
  have hS_lt : S - v < ((N + 1 : ℕ) : ℝ) * L := by
    have h1 := Nat.lt_floor_add_one ((S - v) / L)
    push_cast
    exact (div_lt_iff₀ hL_pos).mp h1
  have hv_le_vNL : v ≤ v + (N : ℝ) * L := le_add_of_nonneg_right (by positivity)
  have hvNL_le_S : v + (N : ℝ) * L ≤ S := by linarith
  have hi1 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume
      v (v + (N : ℝ) * L) :=
    continuous_logCoordMertensAvg.abs.intervalIntegrable v (v + (N : ℝ) * L)
  have hi2 : IntervalIntegrable (fun u ↦ |logCoordMertensAvg u|) MeasureTheory.volume
      (v + (N : ℝ) * L) S :=
    continuous_logCoordMertensAvg.abs.intervalIntegrable (v + (N : ℝ) * L) S
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have htail : (∫ u in (v + (N : ℝ) * L)..S, |logCoordMertensAvg u|) ≤ (α + η) * L := by
    calc (∫ u in (v + (N : ℝ) * L)..S, |logCoordMertensAvg u|)
        ≤ ∫ _ in (v + (N : ℝ) * L)..S, (α + η) :=
          intervalIntegral.integral_mono_on hvNL_le_S hi2 intervalIntegrable_const
            fun u hu ↦ hbnd u (hv.trans (hv_le_vNL.trans hu.1))
      _ = (α + η) * (S - (v + (N : ℝ) * L)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (α + η) * L := by
          have hrem_le : S - (v + (N : ℝ) * L) ≤ L := by push_cast at hS_lt; linarith
          exact mul_le_mul_of_nonneg_left hrem_le (by linarith)
  have hbN := hblocks N
  have hmul_le : (α * (1 - δ / (4 * L)) + η) * ((N : ℝ) * L) ≤
      (α * (1 - δ / (4 * L)) + η) * (S - v) :=
    mul_le_mul_of_nonneg_left hNL_le hc_nn
  linarith

private lemma integral_mul_sub_eq_integral_integral {φ : ℝ → ℝ} (hφ : Continuous φ)
    {u₀ S : ℝ} :
    (∫ w in u₀..S, φ w * (S - w)) = ∫ v in u₀..S, ∫ w in u₀..v, φ w := by
  let G₁ : ℝ → ℝ := fun v ↦ ∫ w in u₀..v, φ w
  have hG₁ : ∀ v : ℝ, HasDerivAt G₁ (φ v) v := fun v ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable u₀ v)
      (hφ.stronglyMeasurableAtFilter MeasureTheory.volume (nhds v)) hφ.continuousAt
  have hG₁_cont : Continuous G₁ :=
    continuous_iff_continuousAt.mpr fun v ↦ (hG₁ v).continuousAt
  let G₂ : ℝ → ℝ := fun v ↦ G₁ v * (S - v) + ∫ t in u₀..v, G₁ t
  have hG₂ : ∀ v ∈ Set.uIcc u₀ S, HasDerivAt G₂ (φ v * (S - v)) v := fun v _ ↦ by
    have hmul := (hG₁ v).mul ((hasDerivAt_const v S).sub (hasDerivAt_id v))
    have hint := intervalIntegral.integral_hasDerivAt_right (hG₁_cont.intervalIntegrable u₀ v)
      (hG₁_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds v)) hG₁_cont.continuousAt
    have heq : φ v * (S - v) + G₁ v * (0 - 1) + G₁ v = φ v * (S - v) := by ring
    exact heq ▸ hmul.add hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG₂
    ((hφ.mul (continuous_const.sub continuous_id)).intervalIntegrable u₀ S)
  have hG₂_S : G₂ S = ∫ t in u₀..S, G₁ t := by dsimp [G₂]; ring
  have hG₂_u₀ : G₂ u₀ = 0 := by dsimp [G₂, G₁]; simp
  rw [hftc, hG₂_S, hG₂_u₀, sub_zero]

/-! ### Theorem 1: $\limsup_{x \to +\infty} |\mathcal{H}(x)| = 0$ -/

private lemma kernel_integral_tail_bound {u₀ S q E₀ : ℝ}
    (hu₀_nn : 0 ≤ u₀) (hu₀_le_S : u₀ ≤ S) (hq : 0 ≤ q) (hE₀ : 0 ≤ E₀)
    (hbnd_sub : ∀ {v : ℝ}, u₀ ≤ v → v ≤ S →
      (∫ w in u₀..v, |logCoordMertensAvg w|) ≤ q * (v - u₀) + E₀) :
    (∫ w in u₀..S, |logCoordMertensAvg w| * (S - w)) ≤
      1 / 2 * q * S ^ 2 + E₀ * S := by
  rw [integral_mul_sub_eq_integral_integral continuous_logCoordMertensAvg.abs]
  have hlin_int : (∫ v in u₀..S, (q * (v - u₀) + E₀)) =
      1 / 2 * q * (S - u₀) ^ 2 + E₀ * (S - u₀) := by
    let F : ℝ → ℝ := fun v ↦ 1 / 2 * q * (v - u₀) ^ 2 + E₀ * (v - u₀)
    have hF : ∀ v ∈ Set.uIcc u₀ S, HasDerivAt F (q * (v - u₀) + E₀) v := fun v _ ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - u₀) (1 - 0) v :=
        (hasDerivAt_id v).sub (hasDerivAt_const v u₀)
      rw [sub_zero] at hsub
      have h1 := ((hsub.pow 2).const_mul (1 / 2 * q)).add (hsub.const_mul E₀)
      have heq : 1 / 2 * q * (2 * (v - u₀) ^ 1 * 1) + E₀ * 1 = q * (v - u₀) + E₀ := by ring
      exact heq ▸ h1
    have hint_lin : IntervalIntegrable (fun v : ℝ ↦ q * (v - u₀) + E₀) volume u₀ S :=
      (((continuous_id.sub continuous_const).const_mul q).add
        continuous_const).intervalIntegrable u₀ S
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_lin]
    dsimp [F]; ring
  have hG_cont : Continuous (fun v : ℝ ↦ ∫ w in u₀..v, |logCoordMertensAvg w|) := by
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    exact (intervalIntegral.integral_hasDerivAt_right
      (continuous_logCoordMertensAvg.abs.intervalIntegrable u₀ v)
      (continuous_logCoordMertensAvg.abs.stronglyMeasurableAtFilter
        MeasureTheory.volume (nhds v))
      continuous_logCoordMertensAvg.abs.continuousAt).continuousAt
  have hmono : (∫ v in u₀..S, ∫ w in u₀..v, |logCoordMertensAvg w|) ≤
      ∫ v in u₀..S, (q * (v - u₀) + E₀) :=
    intervalIntegral.integral_mono_on hu₀_le_S (hG_cont.intervalIntegrable u₀ S)
      ((((continuous_id.sub continuous_const).const_mul q).add
        continuous_const).intervalIntegrable u₀ S)
      fun v hv ↦ hbnd_sub hv.1 hv.2
  have hSq_le : (S - u₀) ^ 2 ≤ S ^ 2 := by nlinarith
  have hSu_le : S - u₀ ≤ S := by linarith
  have hterm1 : 1 / 2 * q * (S - u₀) ^ 2 ≤ 1 / 2 * q * S ^ 2 :=
    mul_le_mul_of_nonneg_left hSq_le (by positivity)
  have hterm2 : E₀ * (S - u₀) ≤ E₀ * S := mul_le_mul_of_nonneg_left hSu_le hE₀
  linarith

private lemma scaledMertensLogAvg_contraction_step {ℓ M₀ C₁ α : ℝ}
    (hℓ_pos : 0 < ℓ) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁)
    (hInt : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → |∫ u in u₁..u₂, logCoordMertensAvg u| ≤ M₀)
    (hLem1 : ∀ {x : ℝ}, 0 < x →
      |scaledMertensLogAvg x| ≤
        (2 / x) * (∫ w in (0 : ℝ)..(Real.sqrt x),
          |logCoordMertensAvg w| * (Real.sqrt x - w)) + C₁ / Real.sqrt x)
    (hℓ_eq : Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop = ℓ)
    (hα_ge : ℓ ≤ α) (hα_le_one : α ≤ 1) :
    let L : ℝ := 4 * M₀ / ℓ + 1
    let δ_min : ℝ := min ((4 * M₀ + 1) / 2) (ℓ / 8)
    let c : ℝ := δ_min / (4 * L)
    let lam : ℝ := c / (1 - c)
    ℓ ≤ α / (1 + lam) := by
  intro L δ_min c lam
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hδ_min_pos : 0 < δ_min := lt_min (by positivity) (by linarith)
  have hδ_min_le_half : δ_min ≤ L / 2 := by
    have h1 : (4 * M₀ + 1) / 2 ≤ L / 2 := by
      dsimp [L]
      have hdiv : 4 * M₀ / 1 ≤ 4 * M₀ / ℓ :=
        div_le_div_of_nonneg_left (by positivity) hℓ_pos (hα_ge.trans hα_le_one)
      linarith
    exact (min_le_left _ _).trans h1
  have hc_pos : 0 < c := div_pos hδ_min_pos (by positivity)
  have hc_lt_one : c < 1 := by
    dsimp [c]; rw [div_lt_one (by positivity)]; linarith
  have hlam_pos : 0 < lam := div_pos hc_pos (sub_pos.mpr hc_lt_one)
  have hcontr_id : 1 - c = 1 / (1 + lam) := by
    dsimp [lam]; field_simp [(sub_pos.mpr hc_lt_one).ne']; ring
  have hα_pos : 0 < α := hℓ_pos.trans_le hα_ge
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ |scaledMertensLogAvg x|) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall abs_scaledMertensLogAvg_le_one)⟩
  have hcobdd_above : IsCoboundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ |scaledMertensLogAvg x|) :=
    ⟨0, fun a ha ↦ by
      rcases (eventually_map.mp ha).exists with ⟨x, hx⟩
      exact (abs_nonneg _).trans hx⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η : ℝ := ε / 2
  have hη_pos : 0 < η := by positivity
  have hlim_lt : Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop < α + η := by
    rw [hℓ_eq]; linarith
  have hev_H : ∀ᶠ x in atTop, |scaledMertensLogAvg x| < α + η :=
    Filter.eventually_lt_of_limsup_lt hlim_lt hbdd_above
  rw [eventually_atTop] at hev_H
  obtain ⟨X₀, hX₀⟩ := hev_H
  set u₀ : ℝ := max 1 (Real.sqrt (max 0 X₀))
  have hu₀_ge_one : 1 ≤ u₀ := le_max_left _ _
  have hu₀_nn : 0 ≤ u₀ := by linarith
  have hbnd_g : ∀ u : ℝ, u₀ ≤ u → |logCoordMertensAvg u| ≤ α + η := by
    intro u hu
    have hu_nn : 0 ≤ u := hu₀_nn.trans hu
    have hsq_ge : max 0 X₀ ≤ u ^ 2 := by
      have h1 : Real.sqrt (max 0 X₀) ≤ u := (le_max_right _ _).trans hu
      calc max 0 X₀ = Real.sqrt (max 0 X₀) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
        _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [logCoordMertensAvg_eq_scaledMertensLogAvg_sq hu_nn]
    exact (hX₀ (u ^ 2) ((le_max_right _ _).trans hsq_ge)).le
  set Lα : ℝ := 4 * M₀ / α + 1
  set δα : ℝ := min (Lα / 2) (α / 8)
  have hLα_pos : 0 < Lα := by dsimp [Lα]; positivity
  have hLα_le : Lα ≤ L := by dsimp [Lα, L]; gcongr
  have hδ_min_le_δα : δ_min ≤ δα := by
    dsimp [δ_min, δα]
    have h1 : (4 * M₀ + 1) / 2 ≤ Lα / 2 := by
      dsimp [Lα]
      have hdiv : 4 * M₀ / 1 ≤ 4 * M₀ / α :=
        div_le_div_of_nonneg_left (by positivity) hα_pos hα_le_one
      linarith
    exact le_min (min_le_of_left_le h1) (min_le_of_right_le (by linarith))
  have hratio_le : c ≤ δα / (4 * Lα) := by
    dsimp [c]
    calc δ_min / (4 * L) ≤ δα / (4 * L) := div_le_div_of_nonneg_right hδ_min_le_δα (by positivity)
      _ ≤ δα / (4 * Lα) :=
          div_le_div_of_nonneg_left (hδ_min_pos.trans_le hδ_min_le_δα).le (by positivity)
            (by linarith)
  have hbnd_sub : ∀ {v : ℝ}, u₀ ≤ v →
      (∫ u in u₀..v, |logCoordMertensAvg u|) ≤
        (α / (1 + lam) + η) * (v - u₀) + (α + η) * L := by
    intro v hv
    have hsub := integral_abs_logCoordMertensAvg_subinterval_le hM₀ hInt hα_pos hη_pos.le hu₀_nn
      hbnd_g le_rfl hv
    dsimp only at hsub
    have h1 : α * (1 - δα / (4 * Lα)) + η ≤ α / (1 + lam) + η := by
      have h2 : α * (1 - δα / (4 * Lα)) ≤ α * (1 - c) := by nlinarith
      have h3 : α * (1 - c) = α / (1 + lam) := by rw [hcontr_id]; ring
      linarith
    have h4 : (α * (1 - δα / (4 * Lα)) + η) * (v - u₀) ≤
        (α / (1 + lam) + η) * (v - u₀) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hv)
    have h5 : (α + η) * Lα ≤ (α + η) * L :=
      mul_le_mul_of_nonneg_left hLα_le (by linarith)
    linarith
  set E₀ : ℝ := (α + η) * L
  have hE₀_nn : 0 ≤ E₀ := by dsimp [E₀]; positivity
  set K : ℝ := 2 * u₀ + 2 * E₀ + C₁
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hev_bound : ∀ᶠ x in atTop, |scaledMertensLogAvg x| ≤ α / (1 + lam) + ε := by
    filter_upwards [eventually_ge_atTop (max (u₀ ^ 2) ((K / η) ^ 2 + 1))] with x hx
    have hu₀_sq_le : u₀ ^ 2 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := lt_of_lt_of_le (sq_pos_of_pos (by linarith : 0 < u₀)) hu₀_sq_le
    set S : ℝ := Real.sqrt x
    have hu₀_le_S : u₀ ≤ S := by
      calc u₀ = Real.sqrt (u₀ ^ 2) := (Real.sqrt_sq hu₀_nn).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hu₀_sq_le
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hx_pos
    have hS_sq : S ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hS_gt_Kη : K / η < S := by
      have h1 : (K / η) ^ 2 < x := by linarith [(le_max_right (u₀ ^ 2) _).trans hx]
      calc K / η = Real.sqrt ((K / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt x := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have hi1 : IntervalIntegrable
        (fun w ↦ |logCoordMertensAvg w| * (S - w)) MeasureTheory.volume 0 u₀ :=
      (continuous_logCoordMertensAvg.abs.mul
        (continuous_const.sub continuous_id)).intervalIntegrable (0 : ℝ) u₀
    have hi2 : IntervalIntegrable
        (fun w ↦ |logCoordMertensAvg w| * (S - w)) MeasureTheory.volume u₀ S :=
      (continuous_logCoordMertensAvg.abs.mul
        (continuous_const.sub continuous_id)).intervalIntegrable u₀ S
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hint_head : (∫ w in (0 : ℝ)..u₀, |logCoordMertensAvg w| * (S - w)) ≤ u₀ * S := by
      calc (∫ w in (0 : ℝ)..u₀, |logCoordMertensAvg w| * (S - w))
          ≤ ∫ _ in (0 : ℝ)..u₀, S :=
            intervalIntegral.integral_mono_on hu₀_nn hi1 intervalIntegrable_const
              fun w hw ↦ by
                have h1 : |logCoordMertensAvg w| ≤ 1 := abs_logCoordMertensAvg_le_one w
                have h2 : S - w ≤ S := by linarith [hw.1]
                have h3 : 0 ≤ S - w := by linarith [hw.2, hu₀_le_S]
                nlinarith
        _ = u₀ * S := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hint_tail := kernel_integral_tail_bound hu₀_nn hu₀_le_S
      (by positivity : 0 ≤ α / (1 + lam) + η) hE₀_nn (fun {v} hv _ ↦ hbnd_sub hv)
    have hlem := hLem1 hx_pos
    have hmul2 : (2 / x) * (∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w)) ≤
        α / (1 + lam) + η + (2 * u₀ + 2 * E₀) / S := by
      rw [hS_sq] at hint_tail
      have htot : (∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w)) ≤
          1 / 2 * (α / (1 + lam) + η) * x + (u₀ + E₀) * S := by linarith
      calc (2 / x) * (∫ w in (0 : ℝ)..S, |logCoordMertensAvg w| * (S - w))
          ≤ (2 / x) * (1 / 2 * (α / (1 + lam) + η) * x + (u₀ + E₀) * S) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = α / (1 + lam) + η + (2 * u₀ + 2 * E₀) / S := by
            have hSS : x = S * S := by nlinarith [hS_sq]
            rw [mul_add]; congr 1
            · field_simp [hx_pos.ne']
            · rw [hSS]; field_simp [hS_pos.ne']
    have hK_err : K / S ≤ η := by
      rw [div_le_iff₀ hS_pos]
      rw [div_lt_iff₀ hη_pos] at hS_gt_Kη
      linarith
    have hadd_err : (2 * u₀ + 2 * E₀) / S + C₁ / S = K / S := by
      dsimp [K]; ring
    dsimp [η] at hmul2 hK_err
    linarith
  rw [← hℓ_eq]
  exact Filter.limsup_le_of_le hcobdd_above (eventually_map.mpr hev_bound)

private lemma limsup_abs_scaledMertensLogAvg_le_zero :
    Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop ≤ 0 := by
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ |scaledMertensLogAvg x|) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall abs_scaledMertensLogAvg_le_one)⟩
  have hcobdd_above : IsCoboundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ |scaledMertensLogAvg x|) :=
    ⟨0, fun a ha ↦ by
      rcases (eventually_map.mp ha).exists with ⟨x, hx⟩
      exact (abs_nonneg _).trans hx⟩
  have hℓ_le_one : Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop ≤ 1 :=
    Filter.limsup_le_of_le hcobdd_above
      (eventually_map.mpr (Eventually.of_forall abs_scaledMertensLogAvg_le_one))
  by_contra hnot
  set ℓ : ℝ := Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop
  have hℓ_pos : 0 < ℓ := lt_of_not_ge hnot
  obtain ⟨M₀, hM₀, hInt⟩ := exists_bound_abs_integral_logCoordMertensAvg
  obtain ⟨C₁, hC₁, hLem1⟩ := lemma1_scaledMertensLogAvg_bound
  let L : ℝ := 4 * M₀ / ℓ + 1
  let δ_min : ℝ := min ((4 * M₀ + 1) / 2) (ℓ / 8)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hδ_min_pos : 0 < δ_min := lt_min (by positivity) (by linarith)
  have hδ_min_le_half : δ_min ≤ L / 2 := by
    have h1 : (4 * M₀ + 1) / 2 ≤ L / 2 := by
      dsimp [L]
      have hdiv : 4 * M₀ / 1 ≤ 4 * M₀ / ℓ :=
        div_le_div_of_nonneg_left (by positivity) hℓ_pos hℓ_le_one
      linarith
    exact (min_le_left _ _).trans h1
  let c : ℝ := δ_min / (4 * L)
  have hc_pos : 0 < c := div_pos hδ_min_pos (by positivity)
  have hc_lt_one : c < 1 := by
    dsimp [c]; rw [div_lt_one (by positivity)]; linarith
  let lam : ℝ := c / (1 - c)
  have hlam_pos : 0 < lam := div_pos hc_pos (sub_pos.mpr hc_lt_one)
  have hstep : ∀ {α : ℝ}, ℓ ≤ α → α ≤ 1 → ℓ ≤ α / (1 + lam) := fun hα1 hα2 ↦
    scaledMertensLogAvg_contraction_step hℓ_pos hM₀ hC₁ hInt hLem1 rfl hα1 hα2
  have hiter : ∀ n : ℕ, ℓ ≤ 1 / (1 + lam) ^ n := by
    intro n
    induction n with
    | zero => simpa using hℓ_le_one
    | succ n ih =>
        have hpos_n : 0 < (1 + lam) ^ n := pow_pos (by linarith) n
        have h1_le : 1 ≤ (1 + lam) ^ n := one_le_pow₀ (by linarith)
        have hle_one : 1 / (1 + lam) ^ n ≤ 1 := (div_le_one hpos_n).mpr h1_le
        have h1 : ℓ ≤ (1 / (1 + lam) ^ n) / (1 + lam) := hstep ih hle_one
        have heq : (1 / (1 + lam) ^ n) / (1 + lam) = 1 / (1 + lam) ^ (n + 1) := by
          rw [div_div, pow_succ]
        exact heq ▸ h1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ℓ * lam))
  have hden_gt : 1 / ℓ < (1 + lam) ^ N := by
    rw [div_lt_iff₀ (mul_pos hℓ_pos hlam_pos)] at hN
    rw [div_lt_iff₀ hℓ_pos]
    have h1 := one_add_mul_le_one_add_pow hlam_pos.le N
    nlinarith
  have hN_bound := hiter N
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 + lam) N)] at hN_bound
  rw [div_lt_iff₀ hℓ_pos] at hden_gt
  linarith

/-- Convergence $\lim_{x \to +\infty} \mathcal{H}(x) = 0$. -/
theorem tendsto_scaledMertensLogAvg_zero :
    Tendsto scaledMertensLogAvg atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ |scaledMertensLogAvg x|) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall abs_scaledMertensLogAvg_le_one)⟩
  have hlt : Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop < ε :=
    limsup_abs_scaledMertensLogAvg_le_zero.trans_lt hε
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt hbdd)
  refine ⟨X₀, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hX₀ x hx

/-- **Theorem 1** of `arXiv:2302.12218v1`:
$\ell := \limsup_{x \to +\infty} |\mathcal{H}(x)| = 0$. -/
theorem theorem1_limsup_abs_scaledMertensLogAvg_eq_zero :
    Filter.limsup (fun x : ℝ ↦ |scaledMertensLogAvg x|) atTop = 0 :=
  (tendsto_zero_iff_norm_tendsto_zero.mp tendsto_scaledMertensLogAvg_zero).limsup_eq

/-- Convergence $\lim_{u \to +\infty} g(u) = 0$ where $g(u) = e^{-u}\mathcal{F}(e^u)$. -/
theorem tendsto_logCoordMertensAvg_zero :
    Tendsto logCoordMertensAvg atTop (nhds 0) := by
  have hcomp : Tendsto (fun u : ℝ ↦ scaledMertensLogAvg (u ^ 2)) atTop (nhds 0) :=
    tendsto_scaledMertensLogAvg_zero.comp (tendsto_pow_atTop (by norm_num))
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact (logCoordMertensAvg_eq_scaledMertensLogAvg_sq hu).symm

/-- Convergence $\lim_{x \to +\infty} \mathcal{F}(x) / x = 0$. -/
theorem tendsto_mertensLogAvg_div_zero :
    Tendsto (fun x : ℝ ↦ mertensLogAvg x / x) atTop (nhds 0) := by
  have hcomp : Tendsto (fun x : ℝ ↦ logCoordMertensAvg (Real.log x)) atTop (nhds 0) :=
    tendsto_logCoordMertensAvg_zero.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [logCoordMertensAvg_apply, Real.exp_log hx, Real.exp_neg, Real.exp_log hx]
  ring

/-! ### Main Result (Eq. 2), Equation (24), and Corollary 1 -/

private lemma mertens_measurable : Measurable ArithmeticFunction.mertens := by
  have h1 : ArithmeticFunction.mertens =
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)) ∘ Nat.floor := by
    ext x
    exact ArithmeticFunction.mertens_def x
  rw [h1]
  exact (measurable_of_countable _).comp Nat.floor_mono.measurable

/-- **Prime Number Theorem in Möbius form (Equation 2 of `arXiv:2302.12218v1`)**:
$\lim_{x \to +\infty} \frac{M(x)}{x} = 0$, where $M(x) = \sum_{1 \le n \le x} \mu(n)$. -/
theorem tendsto_mertens_div_zero :
    Tendsto (fun x : ℝ ↦ ArithmeticFunction.mertens x / x) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 4) (ε / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_tenth : δ ≤ ε / 10 := min_le_right _ _
  have hF_ev :=
    (Metric.tendsto_atTop.mp tendsto_mertensLogAvg_div_zero) (δ ^ 2) (sq_pos_of_pos hδ_pos)
  obtain ⟨X₀, hX₀⟩ := hF_ev
  refine ⟨max (max 2 (1 / δ)) X₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 (1 / δ)).trans ((le_max_left _ X₀).trans hx)
  have hx_inv_δ : 1 / δ ≤ x := (le_max_right 2 (1 / δ)).trans ((le_max_left _ X₀).trans hx)
  have h1_le_δx : 1 ≤ δ * x := by
    have h1 := (div_le_iff₀ hδ_pos).mp hx_inv_δ
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set y : ℝ := (1 + δ) * x
  have hxy : x ≤ y := by dsimp [y]; nlinarith
  have hy_ge : max (max 2 (1 / δ)) X₀ ≤ y := hx.trans hxy
  have hFx : |mertensLogAvg x| ≤ δ ^ 2 * x := by
    have h1 := hX₀ x ((le_max_right _ X₀).trans hx)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0] at h1
    exact h1.le
  have hFy : |mertensLogAvg y| ≤ δ ^ 2 * y := by
    have h1 := hX₀ y ((le_max_right _ X₀).trans hy_ge)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hx0.trans_le hxy),
      div_lt_iff₀ (hx0.trans_le hxy)] at h1
    exact h1.le
  have hint_m_1x :
      IntervalIntegrable (fun t : ℝ ↦ ArithmeticFunction.mertens t / t) volume 1 x := by
    refine IntervalIntegrable.mono_fun'
      (g := fun _ : ℝ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact (mertens_measurable.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hx1] at ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [ht.1] : 0 < t),
        div_le_one (by linarith [ht.1] : 0 < t)]
      exact ArithmeticFunction.abs_mertens_le (by linarith [ht.1] : 0 ≤ t)
  have hint_m_xy :
      IntervalIntegrable (fun t : ℝ ↦ ArithmeticFunction.mertens t / t) volume x y := by
    refine IntervalIntegrable.mono_fun'
      (g := fun _ : ℝ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact (mertens_measurable.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hxy] at ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [ht.1] : 0 < t),
        div_le_one (by linarith [ht.1] : 0 < t)]
      exact ArithmeticFunction.abs_mertens_le (by linarith [ht.1] : 0 ≤ t)
  have hint_c_xy :
      IntervalIntegrable (fun t : ℝ ↦ ArithmeticFunction.mertens x / t) volume x y := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    exact (continuousOn_const.div continuousOn_id fun s hs ↦ by
      rw [Set.uIcc_of_le hxy] at hs; simp only [id_eq]; linarith [hs.1]) t ht
  have hint_sub : (∫ t in x..y, ArithmeticFunction.mertens t / t) =
      mertensLogAvg y - mertensLogAvg x := by
    have h1 := mertensLogAvg_eq_integral hx1
    have h2 := mertensLogAvg_eq_integral (hx1.trans hxy)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_m_1x hint_m_xy
    linarith
  have hint_bd : |∫ t in x..y, ArithmeticFunction.mertens t / t| ≤ 3 * δ ^ 2 * x := by
    rw [hint_sub]
    have htri := abs_sub (mertensLogAvg y) (mertensLogAvg x)
    have hδ2x_nn : 0 ≤ δ ^ 2 * x := by positivity
    have hy_bd : δ ^ 2 * y ≤ 2 * δ ^ 2 * x := by
      dsimp [y]; nlinarith
    linarith
  have hint_const : (∫ t in x..y, ArithmeticFunction.mertens x / t) =
      ArithmeticFunction.mertens x * Real.log (1 + δ) := by
    have hd : ∀ t ∈ Set.uIcc x y,
        HasDerivAt (fun s : ℝ ↦ ArithmeticFunction.mertens x * Real.log s)
          (ArithmeticFunction.mertens x / t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hxy] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 := (Real.hasDerivAt_log ht0).const_mul (ArithmeticFunction.mertens x)
      have heq : ArithmeticFunction.mertens x * t⁻¹ = ArithmeticFunction.mertens x / t :=
        (div_eq_mul_inv _ _).symm
      exact heq ▸ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c_xy, ← mul_sub,
      ← Real.log_div (hx0.trans_le hxy).ne' hx0.ne']
    have hyx : y / x = 1 + δ := by dsimp [y]; field_simp [hx0.ne']
    rw [hyx]
  have hint_diff :
      |∫ t in x..y, (ArithmeticFunction.mertens t / t - ArithmeticFunction.mertens x / t)| ≤
        2 * δ ^ 2 * x := by
    calc |∫ t in x..y, (ArithmeticFunction.mertens t / t - ArithmeticFunction.mertens x / t)|
        ≤ ∫ t in x..y, |ArithmeticFunction.mertens t / t - ArithmeticFunction.mertens x / t| :=
          intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ _ in x..y, (2 * δ) := by
          refine intervalIntegral.integral_mono_on hxy (hint_m_xy.sub hint_c_xy).abs
            intervalIntegrable_const fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [← sub_div, abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
          have hsub := abs_mertens_sub_le hx1 ht.1
          have hy_sub : t - x ≤ δ * x := by dsimp [y] at ht; linarith [ht.2]
          nlinarith [ht.1]
      _ = 2 * δ ^ 2 * x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [y]; ring
  have hint_m_sub_c :
      (∫ t in x..y, (ArithmeticFunction.mertens t / t - ArithmeticFunction.mertens x / t)) =
      (∫ t in x..y, ArithmeticFunction.mertens t / t) -
        (∫ t in x..y, ArithmeticFunction.mertens x / t) :=
    intervalIntegral.integral_sub hint_m_xy hint_c_xy
  have hlog_ge : 4 / 5 * δ ≤ Real.log (1 + δ) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + δ))
    rw [Real.log_inv] at h1
    have h2 : δ / (1 + δ) ≤ Real.log (1 + δ) := by
      have heq : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by
        field_simp [(by linarith : (1 + δ) ≠ 0)]; ring
      linarith
    have h3 : 4 / 5 * δ ≤ δ / (1 + δ) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + δ)]; nlinarith
    linarith
  have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hM_log_le : |ArithmeticFunction.mertens x| * Real.log (1 + δ) ≤ 5 * δ ^ 2 * x := by
    have htri := abs_sub (∫ t in x..y, ArithmeticFunction.mertens t / t)
      (∫ t in x..y, (ArithmeticFunction.mertens t / t - ArithmeticFunction.mertens x / t))
    have hsub_eq : (∫ t in x..y, ArithmeticFunction.mertens t / t) -
        (∫ t in x..y, (ArithmeticFunction.mertens t / t - ArithmeticFunction.mertens x / t)) =
        ∫ t in x..y, ArithmeticFunction.mertens x / t := by linarith
    rw [hsub_eq, hint_const, abs_mul, abs_of_pos hlog_pos] at htri
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  have h1 : |ArithmeticFunction.mertens x| * (4 / 5 * δ) ≤ 5 * δ ^ 2 * x :=
    (mul_le_mul_of_nonneg_left hlog_ge (abs_nonneg _)).trans hM_log_le
  nlinarith

/-- **Corollary 1** of `arXiv:2302.12218v1`:
$\lim_{x \to +\infty} H(x) = 0$, where $H(x) = e^{-\sqrt{x}} M(e^{\sqrt{x}})$. -/
theorem corollary1_tendsto_scaledMertens_zero :
    Tendsto scaledMertens atTop (nhds 0) := by
  have harg : Tendsto (fun x : ℝ ↦ Real.exp (Real.sqrt x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp Real.tendsto_sqrt_atTop
  have hcomp : Tendsto (fun x : ℝ ↦ ArithmeticFunction.mertens (Real.exp (Real.sqrt x)) /
      Real.exp (Real.sqrt x)) atTop (nhds 0) :=
    tendsto_mertens_div_zero.comp harg
  refine hcomp.congr fun x ↦ ?_
  rw [scaledMertens_apply, Real.exp_neg, div_eq_mul_inv, mul_comm]

/-- **Equation (24)** of `arXiv:2302.12218v1`:
$|H(x)| - \frac{1}{x} \int_0^x |H(y)|\,dy \to 0$ as $x \to +\infty$, establishing
$|H(x)| \le \frac{1}{x} \int_0^x |H(y)|\,dy + o(1)$. -/
theorem scaledMertens_sub_cesaro_tendsto_zero :
    Tendsto (fun x : ℝ ↦
      |scaledMertens x| - (1 / x) * (∫ y in (0 : ℝ)..x, |scaledMertens y|))
      atTop (nhds 0) := by
  have habs_H : Tendsto (fun x : ℝ ↦ |scaledMertens x|) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp corollary1_tendsto_scaledMertens_zero
  have hces : Tendsto (fun x : ℝ ↦
      (1 / x) * (∫ y in (0 : ℝ)..x, |scaledMertens y|)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at habs_H ⊢
    intro ε hε
    obtain ⟨X₀, hX₀⟩ := habs_H (ε / 2) (by positivity)
    set M₀ : ℝ := max 0 X₀
    refine ⟨max (M₀ + 1) (2 * M₀ / ε + 1), fun x hx ↦ ?_⟩
    have hM₀_p1 : M₀ + 1 ≤ x := (le_max_left (M₀ + 1) (2 * M₀ / ε + 1)).trans hx
    have hM₀_le_x : M₀ ≤ x := by linarith
    have hM₀_nn : 0 ≤ M₀ := le_max_left 0 X₀
    have hx0 : 0 < x := by linarith
    have hint_fn : ∀ a b : ℝ,
        IntervalIntegrable (fun y : ℝ ↦ |scaledMertens y|) volume a b := by
      intro a b
      refine IntervalIntegrable.mono_fun'
        (g := fun _ : ℝ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
      · have hm : Measurable scaledMertens := by
          rw [scaledMertens_def]
          exact (Real.measurable_exp.comp Real.continuous_sqrt.measurable.neg).mul
            (mertens_measurable.comp (Real.measurable_exp.comp Real.continuous_sqrt.measurable))
        exact hm.norm.aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_scaledMertens_le_one y
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 M₀) (hint_fn M₀ x)
    have hint1 : (∫ y in (0 : ℝ)..M₀, |scaledMertens y|) ≤ M₀ := by
      calc (∫ y in (0 : ℝ)..M₀, |scaledMertens y|)
          ≤ ∫ _ in (0 : ℝ)..M₀, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (le_max_left 0 X₀) (hint_fn 0 M₀)
              intervalIntegrable_const fun y _ ↦ abs_scaledMertens_le_one y
        _ = M₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hint2 : (∫ y in M₀..x, |scaledMertens y|) ≤ (ε / 2) * (x - M₀) := by
      calc (∫ y in M₀..x, |scaledMertens y|)
          ≤ ∫ _ in M₀..x, (ε / 2) :=
            intervalIntegral.integral_mono_on hM₀_le_x (hint_fn M₀ x)
              intervalIntegrable_const fun y hy ↦ by
                have h1 := hX₀ y ((le_max_right 0 X₀).trans hy.1)
                rw [Real.dist_eq, sub_zero, abs_abs] at h1
                exact h1.le
        _ = (ε / 2) * (x - M₀) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..x, |scaledMertens y| :=
      intervalIntegral.integral_nonneg hx0.le fun _ _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hx0),
      abs_of_nonneg hint_nn, one_div, inv_mul_lt_iff₀ hx0]
    have hM₀_lt : M₀ < (ε / 2) * x := by
      have h1 : 2 * M₀ / ε < x := by linarith [(le_max_right (M₀ + 1) _).trans hx]
      rw [div_lt_iff₀ hε] at h1
      nlinarith
    nlinarith
  simpa using habs_H.sub hces

/-- **Equation (25)** of `arXiv:2302.12218v1`:
$\limsup_{x \to +\infty} |H(x)| = 0$. -/
theorem limsup_abs_scaledMertens_eq_zero :
    Filter.limsup (fun x : ℝ ↦ |scaledMertens x|) atTop = 0 :=
  (tendsto_zero_iff_norm_tendsto_zero.mp corollary1_tendsto_scaledMertens_zero).limsup_eq

end Papers.arxiv_2302_12218
