module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "A note on
   connectedness of Blaschke products", arXiv:2302.00830, https://arxiv.org/abs/2302.00830v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00830.FineSubsequence

import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Stolz Interpolation, One-Component Blaschke Products, and Factor Existence on $\mathcal{H}_{SC}$

This module formalizes Tse's Stolz-domain interpolation criterion, Cima–Mortini's one-component
Blaschke theorem, and the interpolating one-component factor theorem of Section 2 under standard
Lean axioms for Yue Xin and Bingzhe Hou, *"A note on connectedness of Blaschke products"*
(`arXiv:2302.00830v1`):

1. **Stolz-domain interpolation equivalence**:
   `isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle`,
   `isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzDomain`, and
   `isHInftyInterpolatingSeq_iff_isWeaklySeparatedSeq_of_stolzDomain`, proving K. Tse's theorem
   that a sequence $z : \mathbb{N} \to B(0, 1)$ contained in an open or closed Stolz domain at
   $\xi \in \partial\mathbb{D}$ ($|\xi| = 1$) is uniformly Blaschke separated
   (`Complex.IsUniformlySeparatedSeq`, equivalently $H^\infty$-interpolating
   `Complex.IsHInftyInterpolatingSeq`) if and only if it is separated
   (`Complex.IsWeaklySeparatedSeq`).
2. **One-component criterion for Stolz-separated Blaschke products**:
   `isOneComponentInner_of_stolzAngle_of_separated` and
   `isOneComponentInner_of_stolzDomain_of_separated`, proving Cima–Mortini Corollary 2.5 that if
   $B$ is a Blaschke product whose zeros lie in a Stolz domain, are separated, and satisfy
   $\rho(z_n, z_{n+1}) \le \eta_0 < 1$, then $B$ is a one-component inner function
   (`IsOneComponentInner B`).
3. **Fine sequences and $\mathcal{H}_{SC}$ interpolating one-component factors**:
   `exists_stolzAngle_tail_of_isFineZeroSeq`, `isWeaklySeparatedSeq_of_isFineZeroSeq`,
   `isUniformlySeparatedSeq_of_isFineZeroSeq`,
   `exists_interpolating_oneComponent_factor_of_memFineStripConeClass`, and
   `exists_interpolating_oneComponent_factor_of_memStripConeBlaschkeClass`, proving that every
   $B \in \mathcal{H}_{SC}$ admits an inner Blaschke factor that is simultaneously interpolating and
   one-component.

## Main declarations

- `Papers.arxiv_2302_00830.isCarlesonSeq_of_stolzAngle_of_isWeaklySeparatedSeq`,
  `Papers.arxiv_2302_00830.isCarlesonSeq_of_stolzDomain_of_isWeaklySeparatedSeq`
- `Papers.arxiv_2302_00830.isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle`,
  `Papers.arxiv_2302_00830.isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzDomain`,
  `Papers.arxiv_2302_00830.isHInftyInterpolatingSeq_iff_isWeaklySeparatedSeq_of_stolzDomain`
- `Papers.arxiv_2302_00830.isOneComponentInner_of_stolzAngle_of_separated`,
  `Papers.arxiv_2302_00830.isOneComponentInner_of_stolzDomain_of_separated`
- `Papers.arxiv_2302_00830.exists_stolzAngle_tail_of_isFineZeroSeq`
- `Papers.arxiv_2302_00830.isWeaklySeparatedSeq_of_isFineZeroSeq`
- `Papers.arxiv_2302_00830.isUniformlySeparatedSeq_of_isFineZeroSeq`
- `Papers.arxiv_2302_00830.exists_interpolating_oneComponent_factor_of_memFineStripConeClass`
- `Papers.arxiv_2302_00830.exists_interpolating_oneComponent_factor_of_memStripConeBlaschkeClass`

## Source correspondence

- Section 1, Tse's theorem (`\cite{KF}`, p. 2):
  `isCarlesonSeq_of_stolzAngle_of_isWeaklySeparatedSeq`,
  `isCarlesonSeq_of_stolzDomain_of_isWeaklySeparatedSeq`,
  `isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle`,
  `isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzDomain`,
  `isHInftyInterpolatingSeq_iff_isWeaklySeparatedSeq_of_stolzDomain`.
- Lemma 2.8 (`\label{separ}`, p. 10, Corollary 2.5 of `\cite{Jo}`):
  `isOneComponentInner_of_stolzAngle_of_separated`,
  `isOneComponentInner_of_stolzDomain_of_separated`.
- Theorem 2.9 (`\label{one-c}`, pp. 10–11):
  `exists_stolzAngle_tail_of_isFineZeroSeq`, `isWeaklySeparatedSeq_of_isFineZeroSeq`,
  `isUniformlySeparatedSeq_of_isFineZeroSeq`,
  `exists_interpolating_oneComponent_factor_of_memFineStripConeClass`,
  `exists_interpolating_oneComponent_factor_of_memStripConeBlaschkeClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00830

open Set Metric Filter MeasureTheory Topology PaperLib
open scoped ComplexConjugate ENNReal NNReal

/-! ### 1. Tse's Stolz-domain separation–interpolation equivalence -/

private lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha₀ ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha₀]
    have h1 : (∑ b ∈ t a₀ ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a₀, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ b ∈ t a₀ ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb ↦
          hf a₀ (Finset.mem_insert_self a₀ s) b (Finset.mem_inter.mp hb).1
      linarith
    exact h1.trans (add_le_add le_rfl (ih fun a ha b hb ↦ hf a (Finset.mem_insert_of_mem ha) b hb))

/-- Euclidean distance lower bound for separated disc points: if $\rho(a, b) \ge \delta \ge 0$ for
$a, b \in B(0, 1)$, then $\|a - b\| \ge \frac{\delta}{2} (1 - \|a\|) + \frac{\delta}{2} (1 -
\|b\|)$. -/
private lemma norm_sub_ge_of_pseudoHyperbolicExpr_ge {a b : ℂ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hph : δ ≤ TauCeti.pseudoHyperbolicExpr a b) :
    (δ / 2) * (1 - ‖a‖) + (δ / 2) * (1 - ‖b‖) ≤ ‖a - b‖ := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ha_lt.le hb_lt
  have hden_ge : 1 - ‖a‖ * ‖b‖ ≤ ‖1 - starRingEnd ℂ b * a‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ b * a)
    rwa [norm_one, norm_mul, Complex.norm_conj, mul_comm ‖b‖ ‖a‖] at htri
  have h1 : δ * (1 - ‖a‖ * ‖b‖) ≤ ‖a - b‖ := by
    rw [TauCeti.pseudoHyperbolicExpr_def, norm_div] at hph
    have hm := (le_div_iff₀ hden_pos).mp hph
    exact (mul_le_mul_of_nonneg_left hden_ge hδ0).trans hm
  have h2 : (1 - ‖a‖) + (1 - ‖b‖) ≤ 2 * (1 - ‖a‖ * ‖b‖) := by
    nlinarith [norm_nonneg a, norm_nonneg b]
  nlinarith

/-- Finite Euclidean ball-packing bound in $\mathbb{C}$: if $s \subseteq \mathbb{N}$ is finite and
every $n \in s$ has $z_n \in \overline{B}(c, R)$ ($R \ge 0$) with pairwise disjoint open balls
$B(z_n, r)$ ($r > 0$), then $s.\mathrm{card} \cdot r^2 \le (R + r)^2$. -/
private lemma card_mul_sq_le_of_pairwise_disjoint_balls {z : ℕ → ℂ} {s : Finset ℕ}
    {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hmem : ∀ n ∈ s, z n ∈ closedBall c R)
    (hdisj : (s : Set ℕ).PairwiseDisjoint (fun n ↦ ball (z n) r)) :
    (s.card : ℝ) * r ^ 2 ≤ (R + r) ^ 2 := by
  have hsub : (⋃ n ∈ s, ball (z n) r) ⊆ ball c (R + r) := by
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨n, hn, hw_ball⟩
    rw [mem_ball] at hw_ball ⊢
    have hzn : dist (z n) c ≤ R := mem_closedBall.mp (hmem n hn)
    linarith [dist_triangle w (z n) c]
  have hvol_le : volume (⋃ n ∈ s, ball (z n) r) ≤ volume (ball c (R + r)) := measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)] at hvol_le
  simp_rw [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hRR : 0 ≤ R + r := by linarith
  have h1 : ENNReal.ofReal ((s.card : ℝ) * r ^ 2 * Real.pi) ≤
      ENNReal.ofReal ((R + r) ^ 2 * Real.pi) := by
    have hpi : ((NNReal.pi : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have hL : (s.card : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * ↑NNReal.pi) =
        ENNReal.ofReal ((s.card : ℝ) * r ^ 2 * Real.pi) := by
      rw [hpi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    have hR' : ENNReal.ofReal (R + r) ^ 2 * ↑NNReal.pi =
        ENNReal.ofReal ((R + r) ^ 2 * Real.pi) := by
      rw [hpi, ← ENNReal.ofReal_pow hRR, ← ENNReal.ofReal_mul (sq_nonneg _)]
    rwa [hL, hR'] at hvol_le
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  exact le_of_mul_le_mul_right h2 Real.pi_pos

/-- Every separated sequence in a Stolz domain `Complex.stolzAngle ξ A` ($|\xi| = 1$) is a Carleson
sequence (`Complex.IsCarlesonSeq`). -/
theorem isCarlesonSeq_of_stolzAngle_of_isWeaklySeparatedSeq {z : ℕ → ℂ} {ξ : ℂ} {A : ℝ}
    (hξ : ‖ξ‖ = 1)
    (hstolz : ∀ n, z n ∈ Complex.stolzAngle ξ A)
    (hsep : Complex.IsWeaklySeparatedSeq z) :
    Complex.IsCarlesonSeq z := by
  classical
  have hA : 1 ≤ A := by
    obtain ⟨hz0, hlt0⟩ := Complex.mem_stolzAngle_iff.mp (hstolz 0)
    have hpos0 : 0 < 1 - ‖z 0‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz0)
    have hge0 : 1 - ‖z 0‖ ≤ ‖z 0 - ξ‖ := by
      have htri := norm_sub_norm_le ξ (z 0)
      rwa [hξ, norm_sub_rev] at htri
    nlinarith
  obtain ⟨hzb, δ₀, hδ₀, hpair⟩ := hsep
  set δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ one_pos
  have hpair' : ∀ m n : ℕ, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) :=
    fun m n hmn ↦ (min_le_left _ _).trans (hpair m n hmn)
  set K : ℝ := (4 * A / δ + 1) ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨32 * (4 * K), Complex.isCarlesonSeqWith_of_carlesonSquare_bound (by positivity) hzb ?_⟩
  intro a len hlen0 _hlen1
  rw [Complex.carlesonCountingMeasure_apply z Complex.measurableSet_carlesonSquare]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  set s : Finset ℕ := Finset.range N
  let s' : Finset ℕ := s.filter (fun n ↦ z n ∈ Complex.carlesonSquare a len)
  have hsum_eq : (∑ n ∈ s,
      (Complex.carlesonSquare a len).indicator (fun w ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n)) =
      ∑ n ∈ s', ENNReal.ofReal (1 - ‖z n‖ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ z n ∈ Complex.carlesonSquare a len)]
    have hzero : (∑ n ∈ s.filter (fun n ↦ z n ∉ Complex.carlesonSquare a len),
        (Complex.carlesonSquare a len).indicator
          (fun w ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hn).2 _
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (Finset.mem_filter.mp hn).2 _
  rw [hsum_eq]
  rcases s'.eq_empty_or_nonempty with hs'0 | hs'_ne
  · rw [hs'0, Finset.sum_empty]; exact bot_le
  · obtain ⟨n_min, _hn_min, hmin_all⟩ := s'.exists_min_image (fun n ↦ 1 - ‖z n‖) hs'_ne
    have hpos_min : 0 < (1 - ‖z n_min‖) / len :=
      div_pos (sub_pos.mpr (mem_ball_zero_iff.mp (hzb n_min))) hlen0
    obtain ⟨M, hM_lt⟩ := exists_pow_lt_of_lt_one hpos_min (by norm_num : (1 / 2 : ℝ) < 1)
    let Ak : ℕ → Finset ℕ := fun k ↦
      s'.filter (fun n ↦ (1 / 2 : ℝ) ^ (k + 1) * len < 1 - ‖z n‖ ∧
        1 - ‖z n‖ ≤ (1 / 2 : ℝ) ^ k * len)
    have hcov_s' : s' ⊆ (Finset.range (M + 1)).biUnion Ak := by
      intro n hn
      have hmem_cs : z n ∈ Complex.carlesonSquare a len := (Finset.mem_filter.mp hn).2
      have hn_le_len : 1 - ‖z n‖ ≤ len := hmem_cs.2.2
      have h2 : (1 / 2 : ℝ) ^ M * len < 1 - ‖z n_min‖ := (lt_div_iff₀ hlen0).mp hM_lt
      have h3 : 1 - ‖z n_min‖ ≤ 1 - ‖z n‖ := hmin_all n hn
      have hM_bound : (1 / 2 : ℝ) ^ (M + 1) * len < 1 - ‖z n‖ := by
        have h1 : (1 / 2 : ℝ) ^ (M + 1) < (1 / 2 : ℝ) ^ M :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self M)
        nlinarith
      have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * len < 1 - ‖z n‖ := ⟨M, hM_bound⟩
      let k₀ := Nat.find hex_k
      have hk₀_gt : (1 / 2 : ℝ) ^ (k₀ + 1) * len < 1 - ‖z n‖ := Nat.find_spec hex_k
      have hk₀_le_M : k₀ ≤ M := Nat.find_min' hex_k hM_bound
      have hk₀_upper : 1 - ‖z n‖ ≤ (1 / 2 : ℝ) ^ k₀ * len := by
        rcases eq_or_ne k₀ 0 with hk0 | hk_pos
        · rw [hk0]; simpa using hn_le_len
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos
          have hj_lt : j < k₀ := by omega
          rw [hj]
          exact not_lt.mp (Nat.find_min hex_k hj_lt)
      exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le_M),
        Finset.mem_filter.mpr ⟨hn, hk₀_gt, hk₀_upper⟩⟩
    have hcard_Ak : ∀ k : ℕ, ((Ak k).card : ℝ) ≤ K := by
      intro k
      set h := (1 / 2 : ℝ) ^ k * len
      have hh_pos : 0 < h := by dsimp only [h]; positivity
      set r := (δ / 4) * h
      have hr_pos : 0 < r := by dsimp only [r]; positivity
      have hA_nn : 0 ≤ A := by linarith
      have hmem_cb : ∀ n ∈ Ak k, z n ∈ closedBall ξ (A * h) := by
        intro n hn
        have hn_hi : 1 - ‖z n‖ ≤ h := (Finset.mem_filter.mp hn).2.2
        rw [mem_closedBall, dist_eq_norm]
        exact (Complex.mem_stolzAngle_iff.mp (hstolz n)).2.le.trans
          (mul_le_mul_of_nonneg_left hn_hi hA_nn)
      have hdisj : ((Ak k : Set ℕ)).PairwiseDisjoint (fun n ↦ ball (z n) r) := by
        intro m hm n hn hmn
        refine Metric.ball_disjoint_ball ?_
        have hm_lo : h / 2 < 1 - ‖z m‖ := by
          have := (Finset.mem_filter.mp hm).2.1
          dsimp only [h]; rw [pow_succ] at this; linarith
        have hn_lo : h / 2 < 1 - ‖z n‖ := by
          have := (Finset.mem_filter.mp hn).2.1
          dsimp only [h]; rw [pow_succ] at this; linarith
        have hge := norm_sub_ge_of_pseudoHyperbolicExpr_ge hδ_pos.le (hzb m) (hzb n)
          (hpair' m n hmn)
        rw [dist_eq_norm]; dsimp only [r]; nlinarith
      have hpack := card_mul_sq_le_of_pairwise_disjoint_balls hr_pos (mul_nonneg hA_nn hh_pos.le)
        hmem_cb hdisj
      have hrew : (A * h + r) ^ 2 = K * r ^ 2 := by
        dsimp only [K, r]; field_simp [hδ_pos.ne', hh_pos.ne']
      exact le_of_mul_le_mul_right (hpack.trans_eq hrew) (pow_pos hr_pos 2)
    have hnn_term : ∀ n : ℕ, 0 ≤ 1 - ‖z n‖ ^ 2 := fun n ↦
      sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_ball_zero_iff.mp (hzb n)).le)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn_term n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_real : (∑ n ∈ s', (1 - ‖z n‖ ^ 2)) ≤
        ∑ k ∈ Finset.range (M + 1), ∑ n ∈ Ak k, (1 - ‖z n‖ ^ 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov_s' fun n _ _ ↦ hnn_term n).trans
        (finset_sum_biUnion_le_of_nonneg fun _ _ n _ ↦ hnn_term n)
    have hAk_sum : ∀ k : ℕ, (∑ n ∈ Ak k, (1 - ‖z n‖ ^ 2)) ≤ 2 * K * len * (1 / 2 : ℝ) ^ k := by
      intro k
      have hterm_le : ∀ n ∈ Ak k, 1 - ‖z n‖ ^ 2 ≤ 2 * ((1 / 2 : ℝ) ^ k * len) := by
        intro n hn
        have hn_hi := (Finset.mem_filter.mp hn).2.2
        have hlt1 := (mem_ball_zero_iff.mp (hzb n)).le
        nlinarith [norm_nonneg (z n)]
      calc ∑ n ∈ Ak k, (1 - ‖z n‖ ^ 2)
          ≤ ∑ _n ∈ Ak k, 2 * ((1 / 2 : ℝ) ^ k * len) := Finset.sum_le_sum hterm_le
        _ = ((Ak k).card : ℝ) * (2 * ((1 / 2 : ℝ) ^ k * len)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * (2 * ((1 / 2 : ℝ) ^ k * len)) :=
            mul_le_mul_of_nonneg_right (hcard_Ak k) (by positivity)
        _ = 2 * K * len * (1 / 2 : ℝ) ^ k := by ring
    have hgeom : ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num),
        show ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (M + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M + 1)]
    calc ∑ n ∈ s', (1 - ‖z n‖ ^ 2)
        ≤ ∑ k ∈ Finset.range (M + 1), ∑ n ∈ Ak k, (1 - ‖z n‖ ^ 2) := hsum_real
      _ ≤ ∑ k ∈ Finset.range (M + 1), 2 * K * len * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hAk_sum k
      _ = (2 * K * len) * ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * K * len) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * K * len := by ring

/-- **Tse's Stolz-Domain Interpolation Theorem** (open Stolz angle form): a sequence
$z : \mathbb{N} \to B(0, 1)$ contained in `Complex.stolzAngle ξ A` ($|\xi| = 1$) is uniformly
Blaschke separated (`Complex.IsUniformlySeparatedSeq`) if and only if it is separated
(`Complex.IsWeaklySeparatedSeq`). -/
theorem isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle {z : ℕ → ℂ} {ξ : ℂ} {A : ℝ}
    (hξ : ‖ξ‖ = 1) (hstolz : ∀ n, z n ∈ Complex.stolzAngle ξ A) :
    Complex.IsUniformlySeparatedSeq z ↔ Complex.IsWeaklySeparatedSeq z :=
  ⟨Complex.IsUniformlySeparatedSeq.isWeaklySeparatedSeq, fun hsep ↦
    hsep.isUniformlySeparatedSeq_of_isCarlesonSeq
      (isCarlesonSeq_of_stolzAngle_of_isWeaklySeparatedSeq hξ hstolz hsep)⟩

private lemma mem_stolzAngle_add_one_of_mem_stolzDomain {ξ z : ℂ} {C : ℝ}
    (hξ : ‖ξ‖ = 1) (hz : z ∈ stolzDomain ξ C) :
    z ∈ Complex.stolzAngle ξ (C + 1) := by
  obtain ⟨hball, hle⟩ := (mem_stolzDomain_iff_norm_sub_le hξ C).mp hz
  have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hball)
  exact Complex.mem_stolzAngle_iff.mpr ⟨hball, by linarith⟩

/-- Every separated sequence in a closed Stolz domain `stolzDomain ξ C` ($|\xi| = 1$) is a Carleson
sequence (`Complex.IsCarlesonSeq`). -/
theorem isCarlesonSeq_of_stolzDomain_of_isWeaklySeparatedSeq {z : ℕ → ℂ} {ξ : ℂ} {C : ℝ}
    (hξ : ‖ξ‖ = 1) (hstolz : ∀ n, z n ∈ stolzDomain ξ C)
    (hsep : Complex.IsWeaklySeparatedSeq z) :
    Complex.IsCarlesonSeq z :=
  isCarlesonSeq_of_stolzAngle_of_isWeaklySeparatedSeq hξ
    (fun n ↦ mem_stolzAngle_add_one_of_mem_stolzDomain hξ (hstolz n)) hsep

/-- **Tse's Stolz-Domain Interpolation Theorem** (closed Stolz domain form,
$\{z \in B(0, 1) : |1 - \bar{\xi} z| \le C (1 - |z|)\}$): a sequence in `stolzDomain ξ C`
($|\xi| = 1$) is uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq`) if and only if it
is separated (`Complex.IsWeaklySeparatedSeq`). -/
theorem isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzDomain {z : ℕ → ℂ} {ξ : ℂ} {C : ℝ}
    (hξ : ‖ξ‖ = 1) (hstolz : ∀ n, z n ∈ stolzDomain ξ C) :
    Complex.IsUniformlySeparatedSeq z ↔ Complex.IsWeaklySeparatedSeq z :=
  isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle hξ
    (fun n ↦ mem_stolzAngle_add_one_of_mem_stolzDomain hξ (hstolz n))

/-- **Tse's Stolz-Domain $H^\infty$-Interpolation Criterion**: a sequence in `stolzDomain ξ C`
($|\xi| = 1$) is $H^\infty$-interpolating (`Complex.IsHInftyInterpolatingSeq`) if and only if it is
separated (`Complex.IsWeaklySeparatedSeq`). -/
theorem isHInftyInterpolatingSeq_iff_isWeaklySeparatedSeq_of_stolzDomain {z : ℕ → ℂ} {ξ : ℂ}
    {C : ℝ} (hξ : ‖ξ‖ = 1) (hstolz : ∀ n, z n ∈ stolzDomain ξ C) :
    Complex.IsHInftyInterpolatingSeq z ↔ Complex.IsWeaklySeparatedSeq z :=
  isUniformlySeparatedSeq_iff_isHInftyInterpolatingSeq.symm.trans
    (isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzDomain hξ hstolz)

/-! ### 2. Cima–Mortini Corollary 2.5: Stolz-separated Blaschke products are one-component -/

/-- Pointwise evaluation of `(Complex.hInftyCoord ^ m).1 ⟨w, hw⟩`. -/
private lemma coe_hInftyCoord_pow_apply (m : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (Complex.hInftyCoord ^ m).1 ⟨w, hw⟩ = w ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change Complex.hInftyCoord.1 ⟨w, hw⟩ * (Complex.hInftyCoord ^ k).1 ⟨w, hw⟩ = _
    rw [ih, pow_succ']; rfl

/-- No uniformly bounded-away-from-zero component of `{‖B‖ < η}` for an inner function $B \in
\mathcal{F}$: if $V := \mathrm{connectedComponentIn}\;(\mathrm{innerSublevelSet}\;B\;\eta)\;w_0$
($\eta \in (0, 1)$, $w_0 \in \mathrm{innerSublevelSet}\;B\;\eta$) satisfies
$\varepsilon_0 \le \|B(w)\|$ for all $w \in V$ with some $\varepsilon_0 > 0$, then a contradiction
follows via subharmonic Poisson majorization and Fatou's unimodular radial boundary theorem. -/
private lemma false_of_forall_norm_ge_on_connectedComponentIn_innerSublevelSet
    (B : InnerFunctionSpace) {η ε₀ : ℝ} (_hη0 : 0 < η) (hη1 : η < 1) (hε₀ : 0 < ε₀)
    {w₀ : ℂ} (hw₀ : w₀ ∈ innerSublevelSet B η)
    (hge_V : ∀ w ∈ connectedComponentIn (innerSublevelSet B η) w₀,
      ε₀ ≤ ‖Complex.bcfZeroExtend B.1.1 w‖) :
    False := by
  classical
  let f : ℂ → ℂ := Complex.bcfZeroExtend B.1.1
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend B.1).differentiableOn
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf_diff.analyticOnNhd isOpen_ball
  let Ω : Set ℂ := innerSublevelSet B η
  have hΩ_open : IsOpen Ω := hf_diff.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  let V : Set ℂ := connectedComponentIn Ω w₀
  have hV_open : IsOpen V := hΩ_open.connectedComponentIn
  have hw₀_V : w₀ ∈ V := mem_connectedComponentIn hw₀
  have hV_sub_Ω : V ⊆ Ω := connectedComponentIn_subset Ω w₀
  have hV_sub_ball : V ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ (hV_sub_Ω hw).1
  have hbd_eq : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ∈ closure V → ζ ∉ V → ‖f ζ‖ = η := by
    intro ζ hζ_ball hζ_cl hζ_notV
    have _hne_bot : (𝓝[V] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ_cl
    have hle : ‖f ζ‖ ≤ η := by
      have hcont_at : ContinuousWithinAt (fun w ↦ ‖f w‖) (ball (0 : ℂ) 1) ζ :=
        hf_diff.continuousOn.norm ζ hζ_ball
      exact le_of_tendsto (hcont_at.mono hV_sub_ball) <|
        eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun w hw ↦ (hV_sub_Ω hw).2.le
    have hge : η ≤ ‖f ζ‖ := by
      by_contra hlt
      have hζ_Ω : ζ ∈ Ω := ⟨hζ_ball, not_le.mp hlt⟩
      have hprec : IsPreconnected (insert ζ V) :=
        isPreconnected_connectedComponentIn.subset_closure
          (subset_insert ζ V) (insert_subset hζ_cl subset_closure)
      have hins_Ω : insert ζ V ⊆ Ω := insert_subset hζ_Ω hV_sub_Ω
      exact hζ_notV (hprec.subset_connectedComponentIn (mem_insert_of_mem ζ hw₀_V) hins_Ω
        (mem_insert ζ V))
    exact le_antisymm hle hge
  let u : ℂ → ℝ := fun w ↦ if w ∈ V then Real.log η - Real.log ‖f w‖ else 0
  have hu_pos_w₀ : 0 < u w₀ := by
    dsimp only [u]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hw₀_V h]
    have hw₀_pos : 0 < ‖f w₀‖ := hε₀.trans_le (hge_V w₀ hw₀_V)
    exact sub_pos.mpr (Real.log_lt_log hw₀_pos hw₀.2)
  have hu_nn : ∀ w : ℂ, 0 ≤ u w := fun w ↦ by
    dsimp only [u]; split_ifs with hwV
    · exact sub_nonneg.mpr (Real.log_le_log (hε₀.trans_le (hge_V w hwV)) (hV_sub_Ω hwV).2.le)
    · exact le_rfl
  set M_u : ℝ := max 1 (Real.log η - Real.log ε₀)
  have hM_u_pos : 0 < M_u := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hu_le_M : ∀ w : ℂ, u w ≤ M_u := fun w ↦ by
    dsimp only [u]; split_ifs with hwV
    · exact (sub_le_sub_left (Real.log_le_log hε₀ (hge_V w hwV)) _).trans (le_max_right _ _)
    · exact hM_u_pos.le
  have hu_cont : ContinuousOn u (ball (0 : ℂ) 1) := by
    intro z hz
    by_cases hzV : z ∈ V
    · have hfnz : f z ≠ 0 := norm_ne_zero_iff.mp (hε₀.trans_le (hge_V z hzV)).ne'
      have hc1 : ContinuousAt (fun w ↦ Real.log η - Real.log ‖f w‖) z :=
        continuousAt_const.sub <|
          (hf_an z hz).continuousAt.norm.log (norm_ne_zero_iff.mpr hfnz)
      refine (hc1.congr ?_).continuousWithinAt
      filter_upwards [hV_open.mem_nhds hzV] with w hwV
      dsimp only [u]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hwV h).symm
    · by_cases hz_cl : z ∈ closure V
      · have hfz_eq : ‖f z‖ = η := hbd_eq z hz hz_cl hzV
        have hc1 : ContinuousAt (fun w ↦ Real.log η - Real.log ‖f w‖) z :=
          continuousAt_const.sub <|
            (hf_an z hz).continuousAt.norm.log (by linarith)
        have hc1_z : Real.log η - Real.log ‖f z‖ = 0 := by rw [hfz_eq, sub_self]
        rw [ContinuousWithinAt, show u z = 0 by simp [u, hzV], Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hc1 ε hε
        refine ⟨δ, hδ_pos, fun w _ hw_dist ↦ ?_⟩
        dsimp only [u]; split_ifs with hwV
        · simpa [hc1_z] using hδ hw_dist
        · simp [hε]
      · have hc0 : ContinuousAt (fun _ : ℂ ↦ (0 : ℝ)) z := continuousAt_const
        refine (hc0.congr ?_).continuousWithinAt
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz_cl] with w hw_ncl
        have hw_notV : w ∉ V := fun hwV ↦ hw_ncl (subset_closure hwV)
        dsimp only [u]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hw_notV).symm
  have hu_harm_V : InnerProductSpace.HarmonicOnNhd u V := by
    intro z hzV
    have hfnz : f z ≠ 0 := norm_ne_zero_iff.mp (hε₀.trans_le (hge_V z hzV)).ne'
    have hh : InnerProductSpace.HarmonicAt (fun w ↦ Real.log η - Real.log ‖f w‖) z :=
      (InnerProductSpace.harmonicAt_const (c := Real.log η)).sub
        ((hf_an z (hV_sub_ball hzV)).harmonicAt_log_norm hfnz)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr hh
    filter_upwards [hV_open.mem_nhds hzV] with w hwV
    dsimp only [u]; exact ite_eq_left_iff.mpr fun h ↦ absurd hwV h
  have hu_le_pois : ∀ {r : ℝ}, ‖w₀‖ < r → r < 1 →
      u w₀ ≤ ∫ s : UnitAddCircle,
        poissonKernel 0 w₀ ((r : ℂ) * (AddCircle.toCircle s : ℂ)) *
          u ((r : ℂ) * (AddCircle.toCircle s : ℂ)) := by
    intro r hr_gt hr_lt1
    have hr_pos : 0 < r := (norm_nonneg w₀).trans_lt hr_gt
    have hu_sph : ContinuousOn u (sphere (0 : ℂ) |r|) := by
      rw [abs_of_pos hr_pos]
      exact hu_cont.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr_lt1))
    have hu_ci : CircleIntegrable u 0 r :=
      ContinuousOn.circleIntegrable' ((abs_of_nonneg hr_pos.le).symm ▸ hu_sph)
    let H : ℂ → ℝ := fun z ↦
      if z ∈ ball (0 : ℂ) r then TauCeti.planarPoissonIntegral u 0 r z else u z
    have hH_harm : InnerProductSpace.HarmonicOnNhd H (ball (0 : ℂ) r) := by
      intro z hz
      have hh := TauCeti.harmonicOnNhd_planarPoissonIntegral hu_ci z (by
        rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hr_pos]
        exact (mem_ball_zero_iff.mp hz).ne)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr hh
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      dsimp only [H]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hH_cont : ContinuousOn H (closedBall (0 : ℂ) r) := by
      intro z hz
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
      · exact (hH_harm z (mem_ball_zero_iff.mpr hlt)).1.continuousAt.continuousWithinAt
      · have hz_sph : z ∈ sphere (0 : ℂ) |r| := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos]; exact heq
        have hlim_in := TauCeti.tendsto_planarPoissonIntegral hu_sph hz_sph
        rw [abs_of_pos hr_pos] at hlim_in
        have hz_not_ball : z ∉ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; linarith
        have hHz : H z = u z := ite_eq_right_iff.mpr fun h ↦ absurd h hz_not_ball
        rw [ContinuousWithinAt, hHz, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_in ε hε
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
          (hu_cont z (mem_ball_zero_iff.mpr (heq.trans_lt hr_lt1))) ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy_cb hy_dist ↦ ?_⟩
        dsimp only [H]; split_ifs with hy_ball
        · exact hδ₁ hy_ball (hy_dist.trans_le (min_le_left _ _))
        · exact hδ₂ (closedBall_subset_ball hr_lt1 hy_cb) (hy_dist.trans_le (min_le_right _ _))
    let U_r : Set ℂ := V ∩ ball (0 : ℂ) r
    have hUr_open : IsOpen U_r := hV_open.inter isOpen_ball
    have hUr_bdd : Bornology.IsBounded U_r :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := r)).subset inter_subset_right
    have hUr_cl_sub_cb : closure U_r ⊆ closedBall (0 : ℂ) r :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
    have hUr_cl_sub_ball1 : closure U_r ⊆ ball (0 : ℂ) 1 :=
      hUr_cl_sub_cb.trans (closedBall_subset_ball hr_lt1)
    have hle_fr : ∀ ζ ∈ frontier U_r, u ζ ≤ H ζ := by
      intro ζ hζ_fr
      rw [hUr_open.frontier_eq] at hζ_fr
      by_cases hζ_ball : ζ ∈ ball (0 : ℂ) r
      · have hζ_notV : ζ ∉ V := fun hV ↦ hζ_fr.2 ⟨hV, hζ_ball⟩
        have huζ : u ζ = 0 := by simp [u, hζ_notV]
        have hHζ_nn : 0 ≤ H ζ := by
          dsimp only [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hζ_ball h]
          exact TauCeti.planarPoissonIntegral_nonneg (by rwa [abs_of_pos hr_pos])
            fun y _ ↦ hu_nn y
        linarith
      · dsimp only [H]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hζ_ball]
    have hw₀_Ur : w₀ ∈ closure U_r := subset_closure ⟨hw₀_V, mem_ball_zero_iff.mpr hr_gt⟩
    have hcomp := (hu_harm_V.mono inter_subset_left).subharmonicOn.le_of_le_frontier
      hUr_open hUr_bdd (hu_cont.mono hUr_cl_sub_ball1) (hH_harm.mono inter_subset_right)
      (hH_cont.mono hUr_cl_sub_cb) hle_fr w₀ hw₀_Ur
    have hHw₀ : H w₀ = TauCeti.planarPoissonIntegral u 0 r w₀ :=
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_ball_zero_iff.mpr hr_gt) h
    rw [hHw₀, TauCeti.planarPoissonIntegral_def] at hcomp
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z : ℂ ↦ poissonKernel 0 w₀ z * u z) 0 r
    simp only [add_zero] at hhaar
    rwa [hhaar]
  have hw₀_lt1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀.1
  set MK : ℝ := 4 / (1 - ‖w₀‖) ^ 2
  have hMK_pos : 0 < MK := by positivity
  let rad : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrad_tend1 : Tendsto rad atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hrad_tend : Tendsto rad atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrad_tend1
      (Eventually.of_forall fun n ↦ sub_lt_self 1 (by positivity))
  have hrad_gt_w₀ : ∀ᶠ n : ℕ in atTop, ‖w₀‖ < rad n ∧ (1 + ‖w₀‖) / 2 ≤ rad n :=
    (hrad_tend1.eventually (lt_mem_nhds hw₀_lt1)).and
      ((hrad_tend1.eventually (lt_mem_nhds (by linarith : (1 + ‖w₀‖) / 2 < 1))).mono
        fun _ h ↦ h.le)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hrad_gt_w₀
  let F_seq : ℕ → UnitAddCircle → ℝ := fun n s ↦
    poissonKernel 0 w₀ ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)) *
      u ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F_seq n) volume := fun n ↦ by
    have hr_lt1 : rad (n + N₀) < 1 := sub_lt_self 1 (by positivity)
    have hr_gt : ‖w₀‖ < rad (n + N₀) := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hr_pos : 0 < rad (n + N₀) := (norm_nonneg w₀).trans_lt hr_gt
    have hc_emb : Continuous (fun s : UnitAddCircle ↦
        (rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)) :=
      continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)
    have hcK : Continuous (fun s : UnitAddCircle ↦
        poissonKernel 0 w₀ ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := w₀)
        (s := sphere (0 : ℂ) (rad (n + N₀))) fun h ↦
          hr_gt.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous hc_emb fun s ↦ by
        rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr_pos.le]
    have hcu : Continuous (fun s : UnitAddCircle ↦
        u ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))) :=
      hu_cont.comp_continuous hc_emb fun s ↦ by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr_pos.le]
        exact hr_lt1
    exact (hcK.mul hcu).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ s : UnitAddCircle ∂volume, ‖F_seq n s‖ ≤ MK * M_u := fun n ↦
    Eventually.of_forall fun s ↦ by
      obtain ⟨hr_gt, hr_mid⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      have hr_pos : 0 < rad (n + N₀) := (norm_nonneg w₀).trans_lt hr_gt
      set ζ := (rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)
      have hζ_norm : ‖ζ‖ = rad (n + N₀) := by
        dsimp only [ζ]; rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr_pos.le]
      have hK_nn : 0 ≤ poissonKernel 0 w₀ ζ :=
        TauCeti.poissonKernel_nonneg (by simp [hζ_norm, hr_gt.le])
      have hK_le : poissonKernel 0 w₀ ζ ≤ MK := by
        rw [poissonKernel_def, sub_zero, sub_zero, hζ_norm]
        have hden_ge : (1 - ‖w₀‖) / 2 ≤ ‖ζ - w₀‖ := by
          have htri := norm_sub_norm_le ζ w₀; rw [hζ_norm] at htri; linarith
        have hden_sq : ((1 - ‖w₀‖) / 2) ^ 2 ≤ ‖ζ - w₀‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) hden_ge 2
        have hnum_le : rad (n + N₀) ^ 2 - ‖w₀‖ ^ 2 ≤ 1 := by
          have hr_lt1 : rad (n + N₀) < 1 := sub_lt_self 1 (by positivity)
          nlinarith [norm_nonneg w₀]
        calc (rad (n + N₀) ^ 2 - ‖w₀‖ ^ 2) / ‖ζ - w₀‖ ^ 2
            ≤ 1 / ((1 - ‖w₀‖) / 2) ^ 2 := div_le_div₀ zero_le_one hnum_le (by positivity) hden_sq
          _ = MK := by dsimp only [MK]; field_simp [(sub_pos.mpr hw₀_lt1).ne']; ring
      dsimp only [F_seq]
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hu_nn ζ))]
      exact mul_le_mul hK_le (hu_le_M ζ) (hu_nn ζ) hMK_pos.le
  have hF_ae_zero : ∀ᵐ s : UnitAddCircle ∂volume, Tendsto (fun n ↦ F_seq n s) atTop (𝓝 0) := by
    filter_upwards [(Complex.isInnerElement_iff.mp B.2).2] with s ⟨L, hL, hL_norm⟩
    have hrad_sub : Tendsto (fun n : ℕ ↦ rad (n + N₀)) atTop (𝓝[<] 1) :=
      hrad_tend.comp (tendsto_add_atTop_nat N₀)
    have hlim_norm : Tendsto (fun r : ℝ ↦
        ‖f ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have ht := tendsto_norm.comp (Complex.hasRadialBoundaryLimitAt_iff.mp hL)
      rwa [hL_norm] at ht
    have hev_gt_η : ∀ᶠ r : ℝ in 𝓝[<] 1, η < ‖f ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖ :=
      hlim_norm.eventually (lt_mem_nhds hη1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrad_sub.eventually hev_gt_η] with n hgt
    have hnot_V : (rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ) ∉ V := fun hV ↦
      lt_irrefl _ ((hV_sub_Ω hV).2.trans hgt)
    dsimp only [F_seq, u]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_V, mul_zero]
  have hint_tend := tendsto_integral_of_dominated_convergence (fun _ ↦ MK * M_u)
    hF_meas (integrable_const _) hF_bound hF_ae_zero
  rw [integral_zero] at hint_tend
  have hle_zero : u w₀ ≤ 0 := ge_of_tendsto hint_tend <| Eventually.of_forall fun n ↦
    hu_le_pois (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1 (sub_lt_self 1 (by positivity))
  linarith

/-- Hyperbolic geodesic segment in $B(0, 1)$ joining two disc points $a, b \in B(0, 1)$: there
exists a continuous path $\Gamma : \mathbb{R} \to \mathbb{C}$ with $\Gamma(0) = a$, $\Gamma(1) = b$,
and $\Gamma(t) \in B(0, 1)$, $\rho(\Gamma(t), a) \le \rho(a, b)$ for all $t \in [0, 1]$. -/
private lemma exists_continuous_geodesic_segment {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    ∃ Γ : ℝ → ℂ, Continuous Γ ∧ Γ 0 = a ∧ Γ 1 = b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ ball (0 : ℂ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        TauCeti.pseudoHyperbolicExpr (Γ t) a ≤ TauCeti.pseudoHyperbolicExpr a b) := by
  let za : TauCeti.PoincareDisc :=
    Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk a (mem_ball_zero_iff.mp ha))
  let zb : TauCeti.PoincareDisc :=
    Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk b (mem_ball_zero_iff.mp hb))
  obtain ⟨γ, hγ_iso, hγ0, hγd⟩ := TauCeti.PoincareDisc.exists_isometry_apply_zero_apply_dist za zb
  set D : ℝ := dist za zb
  have hD_nn : 0 ≤ D := dist_nonneg
  let φ : TauCeti.PoincareDisc → ℂ := fun p ↦ (TauCeti.PoincareDisc.toUnitDiscHomeomorph p : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.UnitDisc.continuous_coe.comp TauCeti.PoincareDisc.toUnitDiscHomeomorph.continuous
  let Γ : ℝ → ℂ := fun t ↦ φ (γ (t * D))
  have hΓ_cont : Continuous Γ := hφ_cont.comp (hγ_iso.continuous.comp (by fun_prop))
  have hφ_eq : ∀ p : TauCeti.PoincareDisc, φ p = (TauCeti.PoincareDisc.toUnitDisc p : ℂ) :=
    fun p ↦ by dsimp only [φ]; rw [TauCeti.PoincareDisc.toUnitDiscHomeomorph_apply]
  have hφ_za : φ za = a := by
    rw [hφ_eq, TauCeti.PoincareDisc.toUnitDisc_toPoincare]; rfl
  have hφ_zb : φ zb = b := by
    rw [hφ_eq, TauCeti.PoincareDisc.toUnitDisc_toPoincare]; rfl
  refine ⟨Γ, hΓ_cont, by dsimp only [Γ]; rw [zero_mul, hγ0, hφ_za],
    by dsimp only [Γ]; rw [one_mul, hγd, hφ_zb], fun t _ ↦ ?_, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  · exact mem_ball_zero_iff.mpr (TauCeti.PoincareDisc.toUnitDiscHomeomorph (γ (t * D))).norm_lt_one
  · have hdist_le : dist (γ (t * D)) za ≤ D := by
      rw [← hγ0, hγ_iso.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht0 hD_nn)]
      exact mul_le_of_le_one_left hD_nn ht1
    have hd1 : TauCeti.hyperbolicDist (Γ t) a = dist (γ (t * D)) za := by
      dsimp only [Γ]; rw [TauCeti.PoincareDisc.dist_eq, hφ_eq, ← hφ_za, hφ_eq]
    have hd2 : TauCeti.hyperbolicDist a b = D := by
      dsimp only [D]; rw [TauCeti.PoincareDisc.dist_eq, ← hφ_za, ← hφ_zb, hφ_eq, hφ_eq]
    rw [← hd1, ← hd2, TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def] at hdist_le
    have hp1 : TauCeti.pseudoHyperbolicExpr (Γ t) a ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (Γ t) a],
        TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
          (mem_ball_zero_iff.mpr
            (TauCeti.PoincareDisc.toUnitDiscHomeomorph (γ (t * D))).norm_lt_one) ha⟩
    have hp2 : TauCeti.pseudoHyperbolicExpr a b ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg a b],
        TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball ha hb⟩
    exact (Real.artanh_le_artanh_iff hp1 hp2).mp hdist_le

/-- Pointwise upper bound $\|B(w)\| \le \rho(w, z_k)$ on $B(0, 1)$ for each zero $z_k$ of a
Blaschke product $B$ (`IsBlaschkeProductWithZeros B z`), as well as $\|B(w)\| \le \|w\|^m$. -/
private lemma norm_bcfZeroExtend_le_pseudoHyperbolicExpr_and_pow {B : InnerFunctionSpace}
    {u : Circle} {m : ℕ} {z : ℕ → ℂ} {hz : Complex.IsBlaschkeSeq z}
    (hBeq : B.1 = Complex.hInftyCoord ^ m * Complex.blaschkeSeqHInfty u hz)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∀ k : ℕ, ‖Complex.bcfZeroExtend B.1.1 w‖ ≤ TauCeti.pseudoHyperbolicExpr w (z k)) ∧
      ‖Complex.bcfZeroExtend B.1.1 w‖ ≤ ‖w‖ ^ m := by
  rw [hBeq, Complex.bcfZeroExtend_of_mem _ hw]
  change (∀ k : ℕ, ‖((Complex.hInftyCoord ^ m).1 ⟨w, hw⟩) *
      (Complex.blaschkeSeqHInfty u hz).1 ⟨w, hw⟩‖ ≤ TauCeti.pseudoHyperbolicExpr w (z k)) ∧
    ‖((Complex.hInftyCoord ^ m).1 ⟨w, hw⟩) * (Complex.blaschkeSeqHInfty u hz).1 ⟨w, hw⟩‖ ≤ ‖w‖ ^ m
  rw [norm_mul, coe_hInftyCoord_pow_apply m hw, norm_pow, Complex.norm_blaschkeSeqHInfty_apply]
  have hw_pow_le1 : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
  have hm_prod := Complex.multipliable_pseudoHyperbolicExpr hz hw
  refine ⟨fun k ↦ ?_, ?_⟩
  · have htprod_le : (∏' j : ℕ, TauCeti.pseudoHyperbolicExpr w (z j)) ≤
        TauCeti.pseudoHyperbolicExpr w (z k) := by
      refine (le_of_tendsto hm_prod.hasProd ?_).trans_eq
        (Finset.prod_singleton (fun j : ℕ ↦ TauCeti.pseudoHyperbolicExpr w (z j)) k)
      filter_upwards [Filter.eventually_ge_atTop {k}] with s hs
      exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
        (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hz.1 j)).le)
    exact (mul_le_of_le_one_left (tprod_nonneg fun _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      hw_pow_le1).trans htprod_le
  · have htprod_le1 : (∏' j : ℕ, TauCeti.pseudoHyperbolicExpr w (z j)) ≤ 1 :=
      le_of_tendsto hm_prod.hasProd <| Eventually.of_forall fun s ↦
        Finset.prod_le_one₀ (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          fun j _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hz.1 j)).le
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) m) htprod_le1

/-- **Cima–Mortini One-Component Criterion** (open Stolz angle form): let $B \in \mathcal{F}$ be a
Blaschke product with zero sequence $\{z_n\}$ contained in `Complex.stolzAngle ξ A` ($|\xi| = 1$)
such that $\{z_n\}$ is separated (`Complex.IsWeaklySeparatedSeq z`) and
$\rho(z_n, z_{n+1}) \le \eta_0 < 1$ for all $n$. Then $B$ is a one-component inner function
(`IsOneComponentInner B`). -/
theorem isOneComponentInner_of_stolzAngle_of_separated {B : InnerFunctionSpace} {z : ℕ → ℂ}
    {ξ : ℂ} {A η₀ : ℝ}
    (hB : IsBlaschkeProductWithZeros B z)
    (hξ : ‖ξ‖ = 1)
    (hstolz : ∀ n, z n ∈ Complex.stolzAngle ξ A)
    (hsep : Complex.IsWeaklySeparatedSeq z)
    (hη₀_lt1 : η₀ < 1)
    (hstep : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ η₀) :
    IsOneComponentInner B := by
  rcases hB with ⟨u, m, hz_bl, _hne, hBeq⟩
  have hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1 := hz_bl.1
  have hus : Complex.IsUniformlySeparatedSeq z :=
    (isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle hξ hstolz).mpr hsep
  obtain ⟨_, δ_raw, hδ_raw, hprod_raw⟩ := hus
  set δ : ℝ := min δ_raw 1
  have hδ_pos : 0 < δ := lt_min hδ_raw one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hprod : ∀ k : ℕ,
      (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) ∧
        δ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k) :=
    fun k ↦ ⟨(hprod_raw k).1, (min_le_left _ _).trans (hprod_raw k).2⟩
  set η₁ : ℝ := max (max η₀ (1 / 2)) ‖z 0‖
  have hη₁_lt1 : η₁ < 1 :=
    max_lt (max_lt hη₀_lt1 (by norm_num)) (mem_ball_zero_iff.mp (hz_ball 0))
  set η : ℝ := (1 + η₁) / 2
  have hη_gt_η₁ : η₁ < η := by dsimp only [η]; linarith
  have hη_pos : 0 < η := lt_trans (lt_of_lt_of_le (by norm_num)
    ((le_max_right _ _).trans (le_max_left _ _))) hη_gt_η₁
  have hη_lt1 : η < 1 := by dsimp only [η]; linarith
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, ?_⟩
  let f : ℂ → ℂ := Complex.bcfZeroExtend B.1.1
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend B.1).differentiableOn
  -- Every zero `z n` belongs to `Ω := innerSublevelSet B η` with `f (z n) = 0`.
  have hzn_zero : ∀ n : ℕ, f (z n) = 0 := fun n ↦ by
    dsimp only [f]
    rw [hBeq, Complex.bcfZeroExtend_of_mem _ (hz_ball n)]
    change ((Complex.hInftyCoord ^ m).1 ⟨z n, hz_ball n⟩) *
      (Complex.blaschkeSeqHInfty u hz_bl).1 ⟨z n, hz_ball n⟩ = 0
    have h0 : (Complex.blaschkeSeqHInfty u hz_bl).1 ⟨z n, hz_ball n⟩ = 0 :=
      (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hz_bl ⟨z n, hz_ball n⟩).mpr ⟨n, rfl⟩
    rw [h0, mul_zero]
  have hzn_mem : ∀ n : ℕ, z n ∈ innerSublevelSet B η := fun n ↦
    ⟨hz_ball n, by change ‖f (z n)‖ < η; rw [hzn_zero n, norm_zero]; exact hη_pos⟩
  -- Step A: All zeros `z n` lie in `connectedComponentIn (innerSublevelSet B η) (z 0)`.
  have hzn_conn : ∀ n : ℕ, z n ∈ connectedComponentIn (innerSublevelSet B η) (z 0) := by
    intro n
    induction n with
    | zero => exact mem_connectedComponentIn (hzn_mem 0)
    | succ k ih =>
      obtain ⟨Γ, hΓ_cont, hΓ0, hΓ1, hΓ_ball, hΓ_ph⟩ :=
        exists_continuous_geodesic_segment (hz_ball k) (hz_ball (k + 1))
      have hseg_sub : Γ '' Set.Icc (0 : ℝ) 1 ⊆ innerSublevelSet B η := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨hΓ_ball t ht, ?_⟩
        calc ‖Complex.bcfZeroExtend B.1.1 (Γ t)‖
            ≤ TauCeti.pseudoHyperbolicExpr (Γ t) (z k) :=
              (norm_bcfZeroExtend_le_pseudoHyperbolicExpr_and_pow hBeq (hΓ_ball t ht)).1 k
          _ ≤ TauCeti.pseudoHyperbolicExpr (z k) (z (k + 1)) := hΓ_ph t ht
          _ ≤ η₀ := hstep k
          _ ≤ η₁ := (le_max_left _ _).trans (le_max_left _ _)
          _ < η := hη_gt_η₁
      have hprec_seg : IsPreconnected (Γ '' Set.Icc (0 : ℝ) 1) :=
        (convex_Icc (0 : ℝ) 1).isPreconnected.image Γ hΓ_cont.continuousOn
      have hzk_seg : z k ∈ Γ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hΓ0⟩
      have hzk1_seg : z (k + 1) ∈ Γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hΓ1⟩
      rw [connectedComponentIn_eq ih]
      exact hprec_seg.subset_connectedComponentIn hzk_seg hseg_sub hzk1_seg
  -- If `m ≥ 1`, then `0 ∈ connectedComponentIn (innerSublevelSet B η) (z 0)` via `t ↦ t * z 0`.
  have hzero_conn : m ≠ 0 → (0 : ℂ) ∈ connectedComponentIn (innerSublevelSet B η) (z 0) := by
    intro hm_ne
    let γ₀ : ℝ → ℂ := fun t ↦ (t : ℂ) * z 0
    have hγ₀_sub : γ₀ '' Set.Icc (0 : ℝ) 1 ⊆ innerSublevelSet B η := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hnorm_le : ‖(t : ℂ) * z 0‖ ≤ ‖z 0‖ := by
        rw [norm_mul, Complex.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have hball : γ₀ t ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (hnorm_le.trans_lt (mem_ball_zero_iff.mp (hz_ball 0)))
      refine ⟨hball, ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      calc ‖Complex.bcfZeroExtend B.1.1 (γ₀ t)‖
          ≤ ‖γ₀ t‖ ^ (k + 1) :=
            (norm_bcfZeroExtend_le_pseudoHyperbolicExpr_and_pow hBeq hball).2
        _ ≤ ‖γ₀ t‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.mp hball).le
            (Nat.succ_le_succ (Nat.zero_le k))
        _ = ‖γ₀ t‖ := pow_one _
        _ ≤ ‖z 0‖ := hnorm_le
        _ ≤ η₁ := le_max_right _ _
        _ < η := hη_gt_η₁
    have hprec : IsPreconnected (γ₀ '' Set.Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image γ₀ (by fun_prop)
    exact hprec.subset_connectedComponentIn ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ₀]⟩ hγ₀_sub
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₀]⟩
  -- Step B: Every point `w₀ ∈ innerSublevelSet B η` belongs to the component of `z 0`!
  refine ⟨⟨z 0, hzn_mem 0⟩, ?_⟩
  have hsub_comp : innerSublevelSet B η ⊆ connectedComponentIn (innerSublevelSet B η) (z 0) := by
    intro w₀ hw₀
    let V : Set ℂ := connectedComponentIn (innerSublevelSet B η) w₀
    -- Suffices to show `V` meets `{z n}` or (when `m ≠ 0`) `{0}`, OR if `V` contains a point `w₁`
    -- with `‖w₁‖ ≥ 1/2` and `‖f w₁‖ < ε_far`, connect `w₁` to some `z k` by a geodesic!
    set c_exp : ℝ := Real.exp (-((8 + 232 * Real.log (1 / δ)) / (η / 2)))
    set ε_far : ℝ := (1 / 2 : ℝ) ^ m * c_exp
    have hε_far_pos : 0 < ε_far := by dsimp only [ε_far, c_exp]; positivity
    by_cases hnear_zero : ∃ w₁ ∈ V, 1 / 2 ≤ ‖w₁‖ ∧ ‖f w₁‖ < ε_far
    · -- `w₁` is within pseudo-hyperbolic distance `< η / 2` of some `z k`, hence `z k ∈ V`!
      obtain ⟨w₁, hw₁_V, hw₁_norm, hw₁_small⟩ := hnear_zero
      have hw₁_ball : w₁ ∈ ball (0 : ℂ) 1 := (connectedComponentIn_subset _ _ hw₁_V).1
      have hB0_lt : ‖(Complex.blaschkeSeqHInfty u hz_bl).1 ⟨w₁, hw₁_ball⟩‖ < c_exp := by
        by_contra hge
        push Not at hge
        have hpow_ge : (1 / 2 : ℝ) ^ m ≤ ‖w₁‖ ^ m :=
          pow_le_pow_left₀ (by norm_num) hw₁_norm m
        have hfw₁ : ‖f w₁‖ = ‖w₁‖ ^ m *
            ‖(Complex.blaschkeSeqHInfty u hz_bl).1 ⟨w₁, hw₁_ball⟩‖ := by
          dsimp only [f]
          rw [hBeq, Complex.bcfZeroExtend_of_mem _ hw₁_ball]
          change ‖((Complex.hInftyCoord ^ m).1 ⟨w₁, hw₁_ball⟩) *
            (Complex.blaschkeSeqHInfty u hz_bl).1 ⟨w₁, hw₁_ball⟩‖ = _
          rw [norm_mul, coe_hInftyCoord_pow_apply m hw₁_ball, norm_pow]
        have : ε_far ≤ ‖f w₁‖ := by
          rw [hfw₁]
          exact mul_le_mul hpow_ge hge (by dsimp only [c_exp]; positivity) (by positivity)
        linarith
      have hex_k : ∃ k : ℕ, TauCeti.pseudoHyperbolicExpr w₁ (z k) < η / 2 := by
        by_contra hall
        push Not at hall
        have hge_exp := Complex.exp_le_norm_blaschkeSeqHInfty_of_sep u hδ_pos hδ_le1
          (half_pos hη_pos) hz_ball hprod (w := ⟨w₁, hw₁_ball⟩) hall
        have hcongr : Complex.blaschkeSeqHInfty u
            (Complex.IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz_ball, δ, hδ_pos, hprod⟩) =
            Complex.blaschkeSeqHInfty u hz_bl := by
          apply Subtype.ext; ext y; rfl
        rw [hcongr] at hge_exp
        dsimp only [c_exp] at hB0_lt
        linarith
      obtain ⟨k, hk_close⟩ := hex_k
      obtain ⟨Γ, hΓ_cont, hΓ0, hΓ1, hΓ_ball, hΓ_ph⟩ :=
        exists_continuous_geodesic_segment (hz_ball k) hw₁_ball
      have hseg_sub : Γ '' Set.Icc (0 : ℝ) 1 ⊆ innerSublevelSet B η := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨hΓ_ball t ht, ?_⟩
        calc ‖Complex.bcfZeroExtend B.1.1 (Γ t)‖
            ≤ TauCeti.pseudoHyperbolicExpr (Γ t) (z k) :=
              (norm_bcfZeroExtend_le_pseudoHyperbolicExpr_and_pow hBeq (hΓ_ball t ht)).1 k
          _ ≤ TauCeti.pseudoHyperbolicExpr (z k) w₁ := hΓ_ph t ht
          _ = TauCeti.pseudoHyperbolicExpr w₁ (z k) := TauCeti.pseudoHyperbolicExpr_comm _ _
          _ < η / 2 := hk_close
          _ < η := half_lt_self hη_pos
      have hprec_seg : IsPreconnected (Γ '' Set.Icc (0 : ℝ) 1) :=
        (convex_Icc (0 : ℝ) 1).isPreconnected.image Γ hΓ_cont.continuousOn
      have hzk_in_V : z k ∈ V :=
        hprec_seg.subset_connectedComponentIn ⟨1, ⟨zero_le_one, le_rfl⟩, hΓ1⟩ hseg_sub
          ⟨0, ⟨le_rfl, zero_le_one⟩, hΓ0⟩
          |> fun h ↦ by
            have hw₁_eq : connectedComponentIn (innerSublevelSet B η) w₁ = V :=
              (connectedComponentIn_eq hw₁_V).symm
            rwa [hw₁_eq] at h
      have heq1 : connectedComponentIn (innerSublevelSet B η) (z 0) =
          connectedComponentIn (innerSublevelSet B η) (z k) :=
        connectedComponentIn_eq (hzn_conn k)
      have heq2 : V = connectedComponentIn (innerSublevelSet B η) (z k) :=
        connectedComponentIn_eq hzk_in_V
      rw [heq1, ← heq2]
      exact mem_connectedComponentIn hw₀
    · -- For every `w ∈ V` with `1 / 2 ≤ ‖w‖`, we have `ε_far ≤ ‖f w‖`!
      push Not at hnear_zero
      by_cases hzero_V : ∃ z_hit ∈ V, f z_hit = 0
      · -- A zero `z_hit ∈ V` of `f` must be either `0` (with `m ≠ 0`) or `z k` for some `k`!
        obtain ⟨z_hit, hzhit_V, hzhit_0⟩ := hzero_V
        have hzhit_ball : z_hit ∈ ball (0 : ℂ) 1 := (connectedComponentIn_subset _ _ hzhit_V).1
        dsimp only [f] at hzhit_0
        rw [hBeq, Complex.bcfZeroExtend_of_mem _ hzhit_ball] at hzhit_0
        change ((Complex.hInftyCoord ^ m).1 ⟨z_hit, hzhit_ball⟩) *
          (Complex.blaschkeSeqHInfty u hz_bl).1 ⟨z_hit, hzhit_ball⟩ = 0 at hzhit_0
        rw [coe_hInftyCoord_pow_apply m hzhit_ball] at hzhit_0
        rcases mul_eq_zero.mp hzhit_0 with hpow0 | hbl0
        · have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero] at hpow0; exact one_ne_zero hpow0
          have hz_eq0 : z_hit = 0 := eq_zero_of_pow_eq_zero hpow0
          subst hz_eq0
          have heq1 : connectedComponentIn (innerSublevelSet B η) (z 0) =
              connectedComponentIn (innerSublevelSet B η) 0 :=
            connectedComponentIn_eq (hzero_conn hm_ne)
          have heq2 : V = connectedComponentIn (innerSublevelSet B η) 0 :=
            connectedComponentIn_eq hzhit_V
          rw [heq1, ← heq2]
          exact mem_connectedComponentIn hw₀
        · obtain ⟨k, hk_eq⟩ :=
            (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hz_bl ⟨z_hit, hzhit_ball⟩).mp hbl0
          change z_hit = z k at hk_eq
          subst hk_eq
          have heq1 : connectedComponentIn (innerSublevelSet B η) (z 0) =
              connectedComponentIn (innerSublevelSet B η) (z k) :=
            connectedComponentIn_eq (hzn_conn k)
          have heq2 : V = connectedComponentIn (innerSublevelSet B η) (z k) :=
            connectedComponentIn_eq hzhit_V
          rw [heq1, ← heq2]
          exact mem_connectedComponentIn hw₀
      · exfalso
        push Not at hzero_V
        let K : Set ℂ := closure V ∩ closedBall (0 : ℂ) (1 / 2)
        have hK_compact : IsCompact K :=
          (isCompact_closedBall (0 : ℂ) (1 / 2)).inter_left isClosed_closure
        have hK_sub_ball : K ⊆ ball (0 : ℂ) 1 :=
          inter_subset_right.trans (closedBall_subset_ball (by norm_num))
        have hK_pos : ∀ ζ ∈ K, 0 < ‖f ζ‖ := by
          intro ζ ⟨hζ_cl, hζ_cb⟩
          have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hζ_cb
          by_cases hζ_V : ζ ∈ V
          · exact norm_pos_iff.mpr (hzero_V ζ hζ_V)
          · by_contra hle0
            have hlt_η : ‖f ζ‖ < η := (not_lt.mp hle0).trans_lt hη_pos
            have hζ_Ω : ζ ∈ innerSublevelSet B η := ⟨hζ_ball, hlt_η⟩
            have hprec : IsPreconnected (insert ζ V) :=
              isPreconnected_connectedComponentIn.subset_closure
                (subset_insert ζ V) (insert_subset hζ_cl subset_closure)
            have hins : insert ζ V ⊆ innerSublevelSet B η :=
              insert_subset hζ_Ω (connectedComponentIn_subset _ _)
            exact hζ_V (hprec.subset_connectedComponentIn
              (mem_insert_of_mem ζ (mem_connectedComponentIn hw₀)) hins (mem_insert ζ V))
        obtain ⟨ε_in, hε_in_pos, hε_in_le⟩ : ∃ ε_in > 0, ∀ ζ ∈ K, ε_in ≤ ‖f ζ‖ := by
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine ⟨1, one_pos, fun _ h ↦ ?_⟩; rw [hKe] at h; exact False.elim h
          · obtain ⟨ζ₀, hζ₀_K, hmin⟩ :=
              hK_compact.exists_isMinOn hKne (hf_diff.continuousOn.mono hK_sub_ball).norm
            exact ⟨‖f ζ₀‖, hK_pos ζ₀ hζ₀_K, fun ζ hζ ↦ hmin hζ⟩
        exact false_of_forall_norm_ge_on_connectedComponentIn_innerSublevelSet B hη_pos hη_lt1
          (lt_min hε_far_pos hε_in_pos) hw₀ fun w hw_V ↦ by
            by_cases hw_half : 1 / 2 ≤ ‖w‖
            · exact (min_le_left _ _).trans (hnear_zero w hw_V hw_half)
            · exact (min_le_right _ _).trans
                (hε_in_le w ⟨subset_closure hw_V,
                  mem_closedBall_zero_iff.mpr (not_le.mp hw_half).le⟩)
  have heq_all : innerSublevelSet B η = connectedComponentIn (innerSublevelSet B η) (z 0) :=
    Subset.antisymm hsub_comp (connectedComponentIn_subset _ _)
  rw [heq_all]
  exact isPreconnected_connectedComponentIn

/-- **Cima–Mortini One-Component Criterion** (closed Stolz domain form,
$\{z \in B(0, 1) : |1 - \bar{\xi} z| \le C (1 - |z|)\}$): let $B \in \mathcal{F}$ be a Blaschke
product with zero sequence $\{z_n\}$ contained in `stolzDomain ξ C` ($|\xi| = 1$) such that
$\{z_n\}$ is separated (`Complex.IsWeaklySeparatedSeq z`) and $\rho(z_n, z_{n+1}) \le \eta_0 < 1$
for all $n$. Then $B$ is a one-component inner function (`IsOneComponentInner B`). -/
theorem isOneComponentInner_of_stolzDomain_of_separated {B : InnerFunctionSpace} {z : ℕ → ℂ}
    (hBz : IsBlaschkeProductWithZeros B z) {ξ : ℂ} {C : ℝ} (hξ : ‖ξ‖ = 1)
    (hstolz : ∀ n, z n ∈ stolzDomain ξ C) (hsep : Complex.IsWeaklySeparatedSeq z)
    {η₀ : ℝ} (hη₀ : η₀ < 1)
    (hstep : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ η₀) :
    IsOneComponentInner B :=
  isOneComponentInner_of_stolzAngle_of_separated hBz hξ
    (fun n ↦ mem_stolzAngle_add_one_of_mem_stolzDomain hξ (hstolz n)) hsep hη₀ hstep

/-! ### 3. Fine sequences, Stolz-domain tails, and Theorem 2.9 -/

/-- Pseudo-hyperbolic distance in Cayley coordinates: for $a, b \in B(0, 1)$,
$\rho(a, b) = \left|\frac{\varphi(a) - \varphi(b)}{\overline{\varphi(a)} + \varphi(b)}\right|$. -/
theorem pseudoHyperbolicExpr_eq_cayley {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr a b =
      ‖(cayley a - cayley b) / (starRingEnd ℂ (cayley a) + cayley b)‖ := by
  have ha1 : 1 - a ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha
  have hb1 : 1 - b ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb
  set u := cayley a
  set v := cayley b
  have hu1 : u + 1 ≠ 0 := by
    have hre : 0 < u.re := (bijOn_cayleyAt_ball norm_one).mapsTo ha
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hv1 : v + 1 ≠ 0 := by
    have hre : 0 < v.re := (bijOn_cayleyAt_ball norm_one).mapsTo hb
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have ha_eq : a = (u - 1) / (u + 1) := by
    have h := (cayleyAtInv_cayleyAt one_ne_zero ha1).symm
    rw [cayleyAtInv_apply, one_mul] at h
    exact h
  have hb_eq : b = (v - 1) / (v + 1) := by
    have h := (cayleyAtInv_cayleyAt one_ne_zero hb1).symm
    rw [cayleyAtInv_apply, one_mul] at h
    exact h
  rw [TauCeti.pseudoHyperbolicExpr_def, ha_eq, hb_eq]
  have hnum : (u - 1) / (u + 1) - (v - 1) / (v + 1) =
      2 * (u - v) / ((u + 1) * (v + 1)) := by
    field_simp [hu1, hv1]; ring
  have hden : 1 - starRingEnd ℂ ((v - 1) / (v + 1)) * ((u - 1) / (u + 1)) =
      2 * (u + starRingEnd ℂ v) / ((u + 1) * (starRingEnd ℂ v + 1)) := by
    have hcv1 : starRingEnd ℂ v + 1 ≠ 0 := by
      have : starRingEnd ℂ v + 1 = starRingEnd ℂ (v + 1) := by simp
      rw [this]; exact star_ne_zero.mpr hv1
    simp only [map_div₀, map_sub, map_add, map_one]
    field_simp [hu1, hcv1]; ring
  rw [hnum, hden, norm_div, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    show ‖starRingEnd ℂ v + 1‖ = ‖v + 1‖ by rw [← Complex.norm_conj (v + 1)]; simp]
  have hp_ne : ‖u + 1‖ * ‖v + 1‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hu1) (norm_ne_zero_iff.mpr hv1)
  have hconj_eq : ‖u + starRingEnd ℂ v‖ = ‖starRingEnd ℂ u + v‖ := by
    rw [← Complex.norm_conj (u + starRingEnd ℂ v)]; simp [add_comm]
  rw [div_div_div_cancel_right₀ hp_ne, mul_div_mul_left _ _ (by norm_num : ‖(2 : ℂ)‖ ≠ 0),
    hconj_eq, ← norm_div]

/-- Every fine zero sequence in a strip cone with vertex $\xi$ ($|\xi| = 1$) has a tail (and hence,
with a sufficiently large aperture $A \ge 1$, the entire sequence!) contained in a Stolz domain
`Complex.stolzAngle ξ A`. -/
theorem exists_stolzAngle_tail_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ∃ (ξ : ℂ) (A : ℝ) (N : ℕ), ‖ξ‖ = 1 ∧ 1 ≤ A ∧ ∀ n ≥ N, z n ∈ Complex.stolzAngle ξ A := by
  rcases hz with ⟨ξ, θ, T₁, T₂, hξ, hθ, _, _, hmem, _, htend, _, _, _, _, _, _⟩
  let z' : ℕ → ℂ := fun n ↦ starRingEnd ℂ ξ * z n
  have hz'_mem : ∀ n, z' n ∈ stripCone 1 θ T₁ T₂ := fun n ↦
    (mem_stripCone_iff_conj_mul_mem hξ θ T₁ T₂).mp (hmem n)
  have hnorm_sub : ∀ n, ‖(1 : ℂ) - z' n‖ = ‖ξ - z n‖ := fun n ↦ by
    have hmul : ξ * ((1 : ℂ) - z' n) = ξ - z n := by
      dsimp only [z']
      rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow,
        one_mul]
    rw [← hmul, norm_mul, hξ, one_mul]
  have hz'_tend : Tendsto (fun n ↦ ‖(1 : ℂ) - z' n‖) atTop (𝓝 0) := by
    simpa [hnorm_sub] using htend
  have hstrip_im : ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, |(cayley (z' n)).im - Real.cot θ * (cayley (z' n)).re| ≤ M := by
    set c₁ := stripLineIntercept θ T₁
    set c₂ := stripLineIntercept θ T₂
    refine ⟨max |c₁| |c₂|, by positivity, fun n ↦ ?_⟩
    have hw := ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ T₁ T₂).mp (hz'_mem n)).2
    rw [mem_stripRegion_iff, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot] at hw
    change 0 < (cayley (z' n)).re ∧
      (cayley (z' n)).im - Real.cot θ * (cayley (z' n)).re ∈ Set.uIcc c₁ c₂ at hw
    rcases Set.mem_uIcc.mp hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le c₁, le_max_left |c₁| |c₂|],
        by linarith [le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_abs_le c₂, le_max_right |c₁| |c₂|],
        by linarith [le_abs_self c₁, le_max_left |c₁| |c₂|]⟩
  obtain ⟨M, hM_nn, hM_le⟩ := hstrip_im
  have hre_top : Tendsto (fun n ↦ (cayley (z' n)).re) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    set R : ℝ := max 1 B
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hden_pos : 0 < (|Real.cot θ| + 1) * R + M + 1 := by positivity
    set δ₀ : ℝ := min (1 / 2) (1 / ((|Real.cot θ| + 1) * R + M + 1))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (one_div_pos.mpr hden_pos)
    filter_upwards [hz'_tend.eventually (gt_mem_nhds hδ₀_pos)] with n hn
    have h1add : (3 / 2 : ℝ) ≤ ‖(1 : ℂ) + z' n‖ := by
      have htri := norm_add_le ((1 : ℂ) + z' n) ((1 : ℂ) - z' n)
      rw [show (1 : ℂ) + z' n + (1 - z' n) = 2 by ring, Complex.norm_ofNat] at htri
      linarith [(min_le_left _ _ : δ₀ ≤ 1 / 2)]
    have hsub_pos : 0 < ‖(1 : ℂ) - z' n‖ :=
      norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hz'_mem n).1)
    have hc_norm : 1 / δ₀ ≤ ‖cayley (z' n)‖ := by
      rw [cayley_apply, norm_div]
      calc 1 / δ₀ ≤ (3 / 2) / δ₀ := div_le_div_of_nonneg_right (by norm_num) hδ₀_pos.le
        _ ≤ ‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) - z' n‖ := div_le_div₀ (by positivity) h1add hsub_pos hn.le
    have hc_gt : (|Real.cot θ| + 1) * R + M < ‖cayley (z' n)‖ := by
      have hle : δ₀ ≤ 1 / ((|Real.cot θ| + 1) * R + M + 1) := min_le_right _ _
      have hinv : (|Real.cot θ| + 1) * R + M + 1 ≤ 1 / δ₀ := by
        rw [le_one_div hden_pos hδ₀_pos]; exact hle
      linarith
    have him_le : |(cayley (z' n)).im| ≤ |Real.cot θ| * (cayley (z' n)).re + M := by
      have hre_pos : 0 < (cayley (z' n)).re :=
        (bijOn_cayleyAt_ball norm_one).mapsTo (hz'_mem n).1
      have h1 := abs_add_le ((cayley (z' n)).im - Real.cot θ * (cayley (z' n)).re)
        (Real.cot θ * (cayley (z' n)).re)
      rw [sub_add_cancel, abs_mul, abs_of_pos hre_pos] at h1
      linarith [hM_le n]
    have hnorm_le : ‖cayley (z' n)‖ ≤ (|Real.cot θ| + 1) * (cayley (z' n)).re + M := by
      have hre_pos : 0 < (cayley (z' n)).re :=
        (bijOn_cayleyAt_ball norm_one).mapsTo (hz'_mem n).1
      have htri := Complex.norm_le_abs_re_add_abs_im (cayley (z' n))
      rw [abs_of_pos hre_pos] at htri
      linarith
    have hmul_lt : (|Real.cot θ| + 1) * R < (|Real.cot θ| + 1) * (cayley (z' n)).re := by linarith
    have hR_lt : R < (cayley (z' n)).re := lt_of_mul_lt_mul_left hmul_lt (by positivity)
    exact (le_max_right 1 B).trans hR_lt.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hre_top.eventually_ge_atTop (M + 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hz'_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set A : ℝ := 4 * (|Real.cot θ| + 2) + 1
  refine ⟨ξ, A, max N₁ N₂, hξ,
    by dsimp only [A]; linarith [abs_nonneg (Real.cot θ)], fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  rw [Complex.mem_stolzAngle_iff]
  refine ⟨(hmem n).1, ?_⟩
  rw [norm_sub_rev, ← hnorm_sub]
  have hre_ge : M + 1 ≤ (cayley (z' n)).re := hN₁ n hn₁
  have hre_pos : 0 < (cayley (z' n)).re := by linarith
  have him_le : |(cayley (z' n)).im| ≤ (|Real.cot θ| + 1) * (cayley (z' n)).re := by
    have h1 := abs_add_le ((cayley (z' n)).im - Real.cot θ * (cayley (z' n)).re)
      (Real.cot θ * (cayley (z' n)).re)
    rw [sub_add_cancel, abs_mul, abs_of_pos hre_pos] at h1
    nlinarith [hM_le n]
  have hnorm_le : ‖cayley (z' n)‖ ≤ (|Real.cot θ| + 2) * (cayley (z' n)).re := by
    have htri := Complex.norm_le_abs_re_add_abs_im (cayley (z' n))
    rw [abs_of_pos hre_pos] at htri
    linarith
  have h1add_ge : (3 / 2 : ℝ) ≤ ‖(1 : ℂ) + z' n‖ := by
    have htri := norm_add_le ((1 : ℂ) + z' n) ((1 : ℂ) - z' n)
    rw [show (1 : ℂ) + z' n + (1 - z' n) = 2 by ring, Complex.norm_ofNat] at htri
    linarith [hN₂ n hn₂]
  have hsub_pos : 0 < ‖(1 : ℂ) - z' n‖ :=
    norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hz'_mem n).1)
  have hc_re := re_cayleyAt (z := z' n) norm_one
  change (cayley (z' n)).re = (1 - ‖z' n‖ ^ 2) / ‖(1 : ℂ) - z' n‖ ^ 2 at hc_re
  have hc_norm_eq : ‖cayley (z' n)‖ = ‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) - z' n‖ := by
    rw [cayley_apply, norm_div]
  rw [hc_norm_eq, hc_re] at hnorm_le
  have hmul := mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg ‖(1 : ℂ) - z' n‖)
  have hL : (‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) - z' n‖) * ‖(1 : ℂ) - z' n‖ ^ 2 =
      ‖(1 : ℂ) + z' n‖ * ‖(1 : ℂ) - z' n‖ := by field_simp [hsub_pos.ne']
  have hR : (|Real.cot θ| + 2) * ((1 - ‖z' n‖ ^ 2) / ‖(1 : ℂ) - z' n‖ ^ 2) *
      ‖(1 : ℂ) - z' n‖ ^ 2 = (|Real.cot θ| + 2) * (1 - ‖z' n‖ ^ 2) := by
    field_simp [hsub_pos.ne']
  rw [hL, hR] at hmul
  have h1z2 : 1 - ‖z' n‖ ^ 2 ≤ 2 * (1 - ‖z' n‖) := by
    have hz'_lt1 : ‖z' n‖ < 1 := mem_ball_zero_iff.mp (hz'_mem n).1
    nlinarith [norm_nonneg (z' n)]
  have hnorm_zn : ‖z' n‖ = ‖z n‖ := by
    dsimp only [z']; rw [norm_mul, Complex.norm_conj, hξ, one_mul]
  rw [← hnorm_zn]
  have h1_pos : 0 < 1 - ‖z' n‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz'_mem n).1)
  have hbound : (3 / 2) * ‖(1 : ℂ) - z' n‖ ≤ 2 * (|Real.cot θ| + 2) * (1 - ‖z' n‖) := by
    calc (3 / 2) * ‖(1 : ℂ) - z' n‖
        ≤ ‖(1 : ℂ) + z' n‖ * ‖(1 : ℂ) - z' n‖ :=
          mul_le_mul_of_nonneg_right h1add_ge hsub_pos.le
      _ ≤ (|Real.cot θ| + 2) * (1 - ‖z' n‖ ^ 2) := hmul
      _ ≤ (|Real.cot θ| + 2) * (2 * (1 - ‖z' n‖)) :=
          mul_le_mul_of_nonneg_left h1z2 (by positivity)
      _ = 2 * (|Real.cot θ| + 2) * (1 - ‖z' n‖) := by ring
  dsimp only [A]
  nlinarith

/-- Every fine zero sequence is separated (`Complex.IsWeaklySeparatedSeq`), proved via the Cayley
boundary-modulus ratio bound. -/
theorem isWeaklySeparatedSeq_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    Complex.IsWeaklySeparatedSeq z := by
  rcases hz with ⟨ξ, θ, T₁, T₂, hξ, _, _, _, hmem, _, htend, _,
    ⟨N₀, _, C₂, hC₁, hC₁₂, hC₂_lt1, hrat⟩, _, hmono_re, _, _⟩
  have hC₂_pos : 0 < C₂ := hC₁.trans_le hC₁₂
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  have hinj : Function.Injective z := fun m n hmn ↦
    hmono_re.injective (congrArg (fun w ↦ (cayleyAt ξ w).re) hmn)
  let z' : ℕ → ℂ := fun n ↦ starRingEnd ℂ ξ * z n
  have hz'_ball : ∀ n, z' n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hξ, one_mul]
    exact mem_ball_zero_iff.mp (hball n)
  have hnorm_sub : ∀ n, ‖(1 : ℂ) - z' n‖ = ‖ξ - z n‖ := fun n ↦ by
    have hmul : ξ * ((1 : ℂ) - z' n) = ξ - z n := by
      dsimp only [z']
      rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow,
        one_mul]
    rw [← hmul, norm_mul, hξ, one_mul]
  have hph_rot : ∀ m n, TauCeti.pseudoHyperbolicExpr (z' m) (z' n) =
      TauCeti.pseudoHyperbolicExpr (z m) (z n) := fun m n ↦ by
    dsimp only [z']
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def,
      ← mul_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      show ξ * starRingEnd ℂ (z n) * (starRingEnd ℂ ξ * z m) =
        (ξ * starRingEnd ℂ ξ) * (starRingEnd ℂ (z n) * z m) by ring,
      Complex.mul_conj', hξ, Complex.ofReal_one, one_pow, one_mul,
      norm_div, norm_mul, Complex.norm_conj, hξ, one_mul, norm_div]
  have hz'_tend_one : Tendsto z' atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev, hnorm_sub] using htend
  have h1add_tend : Tendsto (fun n ↦ ‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) + z' (n + 1)‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ ‖(1 : ℂ) + z' n‖) atTop (𝓝 ‖(1 : ℂ) + 1‖) :=
      (continuous_norm.tendsto _).comp (tendsto_const_nhds.add hz'_tend_one)
    rw [show ‖(1 : ℂ) + 1‖ = (2 : ℝ) by norm_num] at h1
    have hsucc : Tendsto (fun n ↦ ‖(1 : ℂ) + z' (n + 1)‖) atTop (𝓝 2) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have hdiv := h1.div hsucc two_ne_zero
    rwa [div_self two_ne_zero] at hdiv
  have hgt_one : 1 < (1 + C₂) / (2 * C₂) := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h1add_tend.eventually (gt_mem_nhds hgt_one))
  set N : ℕ := max N₀ N₁
  have hcay_pos : ∀ n, 0 < ‖cayley (z' n)‖ := fun n ↦
    norm_pos_iff.mpr fun h0 ↦ by
      have hre := (bijOn_cayleyAt_ball norm_one).mapsTo (hz'_ball n)
      change 0 < (cayley (z' n)).re at hre
      rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hcay_step : ∀ n ≥ N, ‖cayley (z' n)‖ / ‖cayley (z' (n + 1))‖ ≤ (C₂ + 1) / 2 := by
    intro n hn
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
    have hsub_n : ‖(1 : ℂ) - z' n‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hz'_ball n))
    have hsub_n1 : ‖(1 : ℂ) - z' (n + 1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hz'_ball (n + 1)))
    have h1add_le : ‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) + z' (n + 1)‖ ≤ (1 + C₂) / (2 * C₂) :=
      (hN₁ n hn₁).le
    have h1sub_le : ‖(1 : ℂ) - z' (n + 1)‖ / ‖(1 : ℂ) - z' n‖ ≤ C₂ := by
      rw [hnorm_sub, hnorm_sub, ← norm_div]; exact (hrat n hn₀).2
    have hrew : ‖cayley (z' n)‖ / ‖cayley (z' (n + 1))‖ =
        (‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) + z' (n + 1)‖) *
          (‖(1 : ℂ) - z' (n + 1)‖ / ‖(1 : ℂ) - z' n‖) := by
      rw [cayley_apply, cayley_apply, norm_div, norm_div]
      field_simp [hsub_n, hsub_n1]
    rw [hrew]
    calc (‖(1 : ℂ) + z' n‖ / ‖(1 : ℂ) + z' (n + 1)‖) *
            (‖(1 : ℂ) - z' (n + 1)‖ / ‖(1 : ℂ) - z' n‖)
        ≤ ((1 + C₂) / (2 * C₂)) * C₂ :=
          mul_le_mul h1add_le h1sub_le (by positivity) (by positivity)
      _ = (C₂ + 1) / 2 := by field_simp [hC₂_pos.ne']; ring
  have hcay_lt : ∀ {n m : ℕ}, N ≤ n → n < m →
      ‖cayley (z' n)‖ / ‖cayley (z' m)‖ ≤ (C₂ + 1) / 2 := by
    intro n m hNn hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    clear hnm
    induction d with
    | zero => simpa using hcay_step n hNn
    | succ k ih =>
      have hstep := hcay_step (n + k + 1) (by omega)
      have hprod_eq : ‖cayley (z' n)‖ / ‖cayley (z' (n + (k + 1) + 1))‖ =
          (‖cayley (z' n)‖ / ‖cayley (z' (n + k + 1))‖) *
            (‖cayley (z' (n + k + 1))‖ / ‖cayley (z' (n + k + 1 + 1))‖) := by
        rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega,
          div_mul_div_cancel₀ (hcay_pos (n + k + 1)).ne']
      rw [hprod_eq]
      calc (‖cayley (z' n)‖ / ‖cayley (z' (n + k + 1))‖) *
              (‖cayley (z' (n + k + 1))‖ / ‖cayley (z' (n + k + 1 + 1))‖)
          ≤ ((C₂ + 1) / 2) * ((C₂ + 1) / 2) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ ≤ ((C₂ + 1) / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (C₂ + 1) / 2 := mul_one _
  have htail_sep : ∀ {n m : ℕ}, N ≤ n → n < m →
      (1 - C₂) / (3 + C₂) ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) := by
    intro n m hNn hnm
    rw [← hph_rot, pseudoHyperbolicExpr_eq_cayley (hz'_ball m) (hz'_ball n), norm_div]
    set u := cayley (z' m)
    set v := cayley (z' n)
    have hu_pos : 0 < ‖u‖ := hcay_pos m
    have hrat_uv : ‖v‖ / ‖u‖ ≤ (C₂ + 1) / 2 := hcay_lt hNn hnm
    have hv_le : ‖v‖ ≤ ((C₂ + 1) / 2) * ‖u‖ := (div_le_iff₀ hu_pos).mp hrat_uv
    have hnum_ge : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
    have hden_le : ‖starRingEnd ℂ u + v‖ ≤ ‖u‖ + ‖v‖ :=
      (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
    have hden_pos : 0 < ‖starRingEnd ℂ u + v‖ := by
      have hre_u : 0 < u.re := (bijOn_cayleyAt_ball norm_one).mapsTo (hz'_ball m)
      have hre_v : 0 < v.re := (bijOn_cayleyAt_ball norm_one).mapsTo (hz'_ball n)
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
      linarith
    have h1 : (1 - C₂) / (3 + C₂) ≤ (‖u‖ - ‖v‖) / (‖u‖ + ‖v‖) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
    exact h1.trans (div_le_div₀ (norm_nonneg _) hnum_ge hden_pos hden_le)
  have hnorm_tend1 : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    have h1 : Tendsto z atTop (𝓝 ξ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using htend
    have h2 := (continuous_norm.tendsto ξ).comp h1
    rwa [hξ] at h2
  have hindiv_sep : ∀ i : ℕ, ∃ δ_i > 0, ∀ j : ℕ, j ≠ i →
      δ_i ≤ TauCeti.pseudoHyperbolicExpr (z j) (z i) := by
    intro i
    have hzi_lt1 : ‖z i‖ < 1 := mem_ball_zero_iff.mp (hball i)
    set r_mid : ℝ := (1 + ‖z i‖) / 2
    obtain ⟨M_i, hM_i⟩ := eventually_atTop.mp
      (hnorm_tend1.eventually (lt_mem_nhds (by dsimp only [r_mid]; linarith : r_mid < 1)))
    have htail_i : ∀ j ≥ M_i, (1 - ‖z i‖) / 4 ≤ TauCeti.pseudoHyperbolicExpr (z j) (z i) := by
      intro j hj
      have hzj_gt : r_mid < ‖z j‖ := hM_i j hj
      have hrev := TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one
        (mem_ball_zero_iff.mp (hball j)) hzi_lt1
      have hden_le : 1 - ‖z j‖ * ‖z i‖ ≤ 2 := by nlinarith [norm_nonneg (z j), norm_nonneg (z i)]
      have hden_pos : 0 < 1 - ‖z j‖ * ‖z i‖ := by
        nlinarith [mem_ball_zero_iff.mp (hball j), norm_nonneg (z j), norm_nonneg (z i)]
      have hnum_ge : (1 - ‖z i‖) / 2 ≤ |‖z j‖ - ‖z i‖| := by
        have : (1 - ‖z i‖) / 2 < ‖z j‖ - ‖z i‖ := by dsimp only [r_mid] at hzj_gt; linarith
        exact this.le.trans (le_abs_self _)
      calc (1 - ‖z i‖) / 4 = ((1 - ‖z i‖) / 2) / 2 := by ring
        _ ≤ |‖z j‖ - ‖z i‖| / (1 - ‖z j‖ * ‖z i‖) :=
            div_le_div₀ (abs_nonneg _) hnum_ge hden_pos hden_le
        _ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z i) := hrev
    classical
    let S_i : Finset ℝ := insert ((1 - ‖z i‖) / 4)
      (((Finset.range M_i).erase i).image (fun j ↦ TauCeti.pseudoHyperbolicExpr (z j) (z i)))
    let δ_i : ℝ := S_i.min' (Finset.insert_nonempty _ _)
    have hδ_i_pos : 0 < δ_i := by
      dsimp only [δ_i]
      rcases Finset.mem_insert.mp (S_i.min'_mem (Finset.insert_nonempty _ _)) with heq | hmem_im
      · rw [heq]; linarith
      · rcases Finset.mem_image.mp hmem_im with ⟨j, hj_er, hjeq⟩
        rw [← hjeq, TauCeti.pseudoHyperbolicExpr_def, norm_div]
        exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
          (Finset.mem_erase.mp hj_er).1 (hinj h)))
          (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
            (mem_ball_zero_iff.mp (hball j)).le hzi_lt1)
    refine ⟨δ_i, hδ_i_pos, fun j hji ↦ ?_⟩
    rcases lt_or_ge j M_i with hj_lt | hj_ge
    · exact S_i.min'_le _ <| Finset.mem_insert_of_mem <|
        Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_range.mpr hj_lt⟩, rfl⟩
    · exact (S_i.min'_le _ (Finset.mem_insert_self _ _)).trans (htail_i j hj_ge)
  choose δ_ind hδ_ind_pos hδ_ind_le using hindiv_sep
  classical
  let S_all : Finset ℝ := insert ((1 - C₂) / (3 + C₂)) ((Finset.range N).image δ_ind)
  let δ_all : ℝ := S_all.min' (Finset.insert_nonempty _ _)
  have hδ_all_pos : 0 < δ_all := by
    dsimp only [δ_all]
    rcases Finset.mem_insert.mp (S_all.min'_mem (Finset.insert_nonempty _ _)) with heq | hmem_im
    · rw [heq]; exact div_pos (by linarith) (by linarith)
    · rcases Finset.mem_image.mp hmem_im with ⟨i, _, hieq⟩
      rw [← hieq]; exact hδ_ind_pos i
  refine ⟨hball, δ_all, hδ_all_pos, fun m n hmn ↦ ?_⟩
  rcases lt_or_ge (min m n) N with hmin_lt | hmin_ge
  · rcases le_total m n with hle | hle
    · rw [min_eq_left hle] at hmin_lt
      rw [TauCeti.pseudoHyperbolicExpr_comm]
      exact (S_all.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmin_lt, rfl⟩))).trans
        (hδ_ind_le m n hmn.symm)
    · rw [min_eq_right hle] at hmin_lt
      exact (S_all.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hmin_lt, rfl⟩))).trans
        (hδ_ind_le n m hmn)
  · rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [TauCeti.pseudoHyperbolicExpr_comm]
      exact (S_all.min'_le _ (Finset.mem_insert_self _ _)).trans
        (htail_sep ((le_min_iff.mp hmin_ge).1) hlt)
    · exact absurd rfl hmn
    · exact (S_all.min'_le _ (Finset.mem_insert_self _ _)).trans
        (htail_sep ((le_min_iff.mp hmin_ge).2) hgt)

/-- Every fine zero sequence is uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq`),
hence $H^\infty(\mathbb{D})$-interpolating. -/
theorem isUniformlySeparatedSeq_of_isFineZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    Complex.IsUniformlySeparatedSeq z := by
  -- Enlarge the Stolz aperture from `exists_stolzAngle_tail_of_isFineZeroSeq` to cover the
  -- finitely many initial terms `n < N` as well, then apply Tse's theorem!
  obtain ⟨ξ, A₀, N, hξ, _, htail⟩ := exists_stolzAngle_tail_of_isFineZeroSeq hz
  have hsep := isWeaklySeparatedSeq_of_isFineZeroSeq hz
  classical
  let S_A : Finset ℝ := insert A₀
    ((Finset.range N).image (fun n ↦ (‖z n - ξ‖ + 1) / (1 - ‖z n‖)))
  let A : ℝ := S_A.max' (Finset.insert_nonempty _ _)
  have hstolz_all : ∀ n : ℕ, z n ∈ Complex.stolzAngle ξ A := by
    intro n
    rcases lt_or_ge n N with hn | hn
    · rw [Complex.mem_stolzAngle_iff]
      refine ⟨hsep.1 n, ?_⟩
      have h1_pos : 0 < 1 - ‖z n‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hsep.1 n))
      have hle_A : (‖z n - ξ‖ + 1) / (1 - ‖z n‖) ≤ A :=
        S_A.le_max' _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
      have hm := (div_le_iff₀ h1_pos).mp hle_A
      linarith
    · have ht := Complex.mem_stolzAngle_iff.mp (htail n hn)
      refine Complex.mem_stolzAngle_iff.mpr ⟨ht.1, ht.2.trans_le ?_⟩
      exact mul_le_mul_of_nonneg_right (S_A.le_max' _ (Finset.mem_insert_self _ _))
        (sub_nonneg.mpr (mem_ball_zero_iff.mp ht.1).le)
  exact (isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle hξ hstolz_all).mpr hsep

/-- Every Blaschke product $B \in \widetilde{\mathcal{H}}_{SC}$ has an inner Blaschke factor $B_1$
that is simultaneously interpolating (`IsInterpolatingBlaschke B₁`) and one-component
(`IsOneComponentInner B₁`). -/
theorem exists_interpolating_oneComponent_factor_of_memFineStripConeClass
    {B : InnerFunctionSpace} (hB : MemFineStripConeClass B) :
    ∃ B₁ : InnerFunctionSpace,
      HasInnerFactor B₁ B ∧ IsInterpolatingBlaschke B₁ ∧ IsOneComponentInner B₁ := by
  rcases hB with ⟨z, hBz, hfine⟩
  obtain ⟨ξ, A, N, hξ, _, htail_stolz⟩ := exists_stolzAngle_tail_of_isFineZeroSeq hfine
  have hsep_all := isWeaklySeparatedSeq_of_isFineZeroSeq hfine
  -- Extract the tail factor `z₁ := fun k ↦ z (k + N)` via `hasInnerFactor_blaschkeInner_comp`!
  let φ : ℕ → ℕ := fun k ↦ k + N
  have hφ_inj : Function.Injective φ := add_left_injective N
  obtain ⟨B₁, hz₁_bl, hB₁_eq, hB₁_zeros, hfac⟩ := hasInnerFactor_blaschkeInner_comp hBz hφ_inj
  have hz₁_stolz : ∀ k : ℕ, (z ∘ φ) k ∈ Complex.stolzAngle ξ A :=
    fun k ↦ htail_stolz (k + N) (Nat.le_add_left N k)
  have hz₁_sep : Complex.IsWeaklySeparatedSeq (z ∘ φ) := by
    obtain ⟨hzb, δ, hδ, hpair⟩ := hsep_all
    exact ⟨fun k ↦ hzb (φ k), δ, hδ, fun m n hmn ↦ hpair (φ m) (φ n) (hφ_inj.ne hmn)⟩
  have hz₁_us : Complex.IsUniformlySeparatedSeq (z ∘ φ) :=
    (isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle hξ hz₁_stolz).mpr hz₁_sep
  have hB₁_interp : IsInterpolatingBlaschke B₁ := by
    rw [hB₁_eq, isInterpolatingBlaschke_blaschkeInner_iff]
    exact hz₁_us
  -- Consecutive pseudo-hyperbolic bound from `IsFineZeroSeq`!
  rcases hfine with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, δ_step, _, _, hδ_lt1, hρ⟩, _, _, _, _, _⟩
  have hB₁_oneComp : IsOneComponentInner B₁ :=
    isOneComponentInner_of_stolzAngle_of_separated hB₁_zeros hξ hz₁_stolz hz₁_sep hδ_lt1
      fun k ↦ by
        change TauCeti.pseudoHyperbolicExpr (z (k + N)) (z (k + 1 + N)) ≤ δ_step
        rw [Nat.add_right_comm k 1 N]
        exact (hρ (k + N)).2
  exact ⟨B₁, hfac, hB₁_interp, hB₁_oneComp⟩

/-- **Interpolating One-Component Factor Theorem on $\mathcal{H}_{SC}$**: every Blaschke product
$B \in \mathcal{H}_{SC}$ has an interpolating and one-component Blaschke product factor. -/
theorem exists_interpolating_oneComponent_factor_of_memStripConeBlaschkeClass
    {B : InnerFunctionSpace} (hB : MemStripConeBlaschkeClass B) :
    ∃ (B₁ : InnerFunctionSpace) (z₁ : ℕ → ℂ),
      IsBlaschkeProductWithZeros B₁ z₁ ∧
      HasInnerFactor B₁ B ∧
      IsInterpolatingBlaschke B₁ ∧
      IsOneComponentInner B₁ := by
  obtain ⟨Btilde, hBtilde_fine, hfac_tilde⟩ := exists_fine_factor hB
  rcases hBtilde_fine with ⟨z, hBz, hfine⟩
  obtain ⟨ξ, A, N, hξ, _, htail_stolz⟩ := exists_stolzAngle_tail_of_isFineZeroSeq hfine
  have hsep_all := isWeaklySeparatedSeq_of_isFineZeroSeq hfine
  let φ : ℕ → ℕ := fun k ↦ k + N
  have hφ_inj : Function.Injective φ := add_left_injective N
  obtain ⟨B₁, hz₁_bl, hB₁_eq, hB₁_zeros, hfac₁⟩ := hasInnerFactor_blaschkeInner_comp hBz hφ_inj
  have hz₁_stolz : ∀ k : ℕ, (z ∘ φ) k ∈ Complex.stolzAngle ξ A :=
    fun k ↦ htail_stolz (k + N) (Nat.le_add_left N k)
  have hz₁_sep : Complex.IsWeaklySeparatedSeq (z ∘ φ) := by
    obtain ⟨hzb, δ, hδ, hpair⟩ := hsep_all
    exact ⟨fun k ↦ hzb (φ k), δ, hδ, fun m n hmn ↦ hpair (φ m) (φ n) (hφ_inj.ne hmn)⟩
  have hz₁_us : Complex.IsUniformlySeparatedSeq (z ∘ φ) :=
    (isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_of_stolzAngle hξ hz₁_stolz).mpr hz₁_sep
  have hB₁_interp : IsInterpolatingBlaschke B₁ := by
    rw [hB₁_eq, isInterpolatingBlaschke_blaschkeInner_iff]
    exact hz₁_us
  rcases hfine with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, δ_step, _, _, hδ_lt1, hρ⟩, _, _, _, _, _⟩
  have hB₁_oneComp : IsOneComponentInner B₁ :=
    isOneComponentInner_of_stolzAngle_of_separated hB₁_zeros hξ hz₁_stolz hz₁_sep hδ_lt1
      fun k ↦ by
        change TauCeti.pseudoHyperbolicExpr (z (k + N)) (z (k + 1 + N)) ≤ δ_step
        rw [Nat.add_right_comm k 1 N]
        exact (hρ (k + N)).2
  exact ⟨B₁, z ∘ φ, hB₁_zeros, hfac₁.trans hfac_tilde, hB₁_interp, hB₁_oneComp⟩

end Papers.arxiv_2302_00830
