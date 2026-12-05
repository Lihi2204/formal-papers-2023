module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Random sampling and unisolvent interpolation by almost everywhere analytic
   functions", arXiv:2303.14074, https://arxiv.org/abs/2303.14074. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14074.KernelPositivity

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Linear Independence of Singular Radial Basis Kernels and Univariate Thin-Plate Splines

This module proves the two linear-independence mechanisms used in Corollary 0.1 of Dell'Accio,
Sommariva, and Vianello (`arXiv:2303.14074`, lines 222–236) for polyharmonic spline radial basis
functions (radial powers and thin-plate splines):

1. **General linear independence from center singularities
   (`linearIndependent_of_not_analyticAt_center`)**:
   if continuous functions $f_0, \dots, f_{m-1}$ on an open set $\Omega \subseteq \mathbb{R}^d$
   ($d \ge 1$) are real-analytic away from pairwise distinct centers
   $\xi_0, \dots, \xi_{m-1} \in \Omega$ and fail to be real-analytic at their respective centers
   $\xi_j$, then their restrictions to the punctured domain
   $\Omega \setminus \{\xi_0, \dots, \xi_{m-1}\}$ are linearly independent over $\mathbb{R}$.
2. **Univariate thin-plate spline linear independence
   (`linearIndependent_polyharmonicKernel_oneDim_component`)**:
   in dimension $d = 1$, for even $k \ge 2$ and pairwise distinct centers
   $\xi_0, \dots, \xi_{m-1}$ in an open connected subset $\Omega \subseteq \mathbb{R}^1$, the
   thin-plate splines $x \mapsto |x - \xi_j|^k \log |x - \xi_j|$ are linearly independent on every
   connected component of $\Omega \setminus \{\xi_0, \dots, \xi_{m-1}\}$, proved by unilateral
   power-series coefficient-shifting obstruction and interval propagation.

## Main declarations

* `Papers.arxiv_2303_14074.linearIndependent_of_not_analyticAt_center`: linear independence on
  punctured domains from center non-analyticity.
* `Papers.arxiv_2303_14074.linearIndependent_polyharmonicKernel_oneDim_component`: univariate
  thin-plate spline linear independence on every connected component.

## Source correspondence

`mainAML.tex` (`arXiv:2303.14074`):
* Lines 222–236 (proof of Corollary 0.1 for multivariate RP/TPS and univariate TPS):
  `linearIndependent_of_not_analyticAt_center`,
  `linearIndependent_polyharmonicKernel_oneDim_component`.

## Formalization Notes

None.
-/

public section

open Set Topology Filter
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2303_14074

/-! ### 1. Linear Independence from Center Non-Analyticity -/

private lemma analyticAt_finset_sum_utps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ S, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∑ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticAt_const (v := (0 : ℝ)) (x := x)
  | insert a s ha ih =>
    have hrew : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If $f_0, \dots, f_{m-1}$ are continuous on $\mathbb{R}^d$ ($d \ge 1$), real-analytic away from
pairwise distinct centers $\xi_0, \dots, \xi_{m-1} \in \Omega$, and non-analytic at their
respective centers $\xi_j$, then the restrictions of $f_0, \dots, f_{m-1}$ to the punctured set
$\Omega \setminus \{\xi_0, \dots, \xi_{m-1}\}$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_of_not_analyticAt_center {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {m : ℕ} {ξ : Fin m → EuclideanSpace ℝ (Fin d)} (hξ : Function.Injective ξ)
    (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ∀ j : Fin m, Continuous (f j.1))
    (hf_an : ∀ j : Fin m, ∀ x ≠ ξ j, AnalyticAt ℝ (f j.1) x)
    (hf_not_an : ∀ j : Fin m, ¬ AnalyticAt ℝ (f j.1) (ξ j)) :
    LinearIndependent ℝ
      (fun j : Fin m ↦
        fun x : (Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin d))) : Set _) ↦
          f j.1 x.1) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Finset.univ.image ξ
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvanish_punct : ∀ x ∈ Ω \ S, ∑ j : Fin m, c j * f j.1 x = 0 := by
    intro x hx
    have h0 := congrFun hc ⟨x, hx⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
  have hvanish_all : ∀ x ∈ Ω, ∑ j : Fin m, c j * f j.1 x = 0 := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hxS
      let S' : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.univ.image ξ).erase (ξ j₀)
      let U : Set (EuclideanSpace ℝ (Fin d)) := Ω \ (S' : Set (EuclideanSpace ℝ (Fin d)))
      have hU_open : IsOpen U := hΩ_open.sdiff S'.finite_toSet.isClosed
      have hξU : ξ j₀ ∈ U := ⟨hξΩ j₀, by simp [S']⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU_open.mem_nhds hξU)
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ξ j₀ + t • e₀
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hF_cont :
          Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin m, c j * f j.1 y) := by
        fun_prop
      have heq_pos : ∀ t ∈ Set.Ioo (0 : ℝ) r,
          (∑ j : Fin m, c j * f j.1 (γ t)) = 0 := by
        intro t ht
        refine hvanish_punct (γ t) ⟨?_, ?_⟩
        · refine (hr_sub ?_).1
          rw [Metric.mem_ball, dist_eq_norm]
          simp [γ, norm_smul, he₀, abs_of_pos ht.1, ht.2]
        · intro hmemS
          have hmemU : γ t ∈ U := hr_sub (by
            rw [Metric.mem_ball, dist_eq_norm]
            simp [γ, norm_smul, he₀, abs_of_pos ht.1, ht.2])
          have hne : γ t ≠ ξ j₀ := by
            intro heq
            have hnorm : ‖γ t - ξ j₀‖ = 0 := by rw [heq, sub_self, norm_zero]
            simp [γ, norm_smul, he₀, abs_of_pos ht.1] at hnorm
            linarith [ht.1]
          exact hmemU.2 (Finset.mem_erase.mpr ⟨hne, by simpa [S] using hmemS⟩)
      have hlim_zero : Tendsto (fun t : ℝ ↦ ∑ j : Fin m, c j * f j.1 (γ t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' <| by
          filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr_pos)] with t ht
          exact (heq_pos t ht).symm
      have hlim_val : Tendsto (fun t : ℝ ↦ ∑ j : Fin m, c j * f j.1 (γ t))
          (𝓝[>] (0 : ℝ)) (𝓝 (∑ j : Fin m, c j * f j.1 (ξ j₀))) := by
        have h0 : γ 0 = ξ j₀ := by simp [γ]
        have ht0 := ((hF_cont.comp hγ_cont).continuousAt (x := (0 : ℝ))).tendsto
        simp only [Function.comp_apply, h0] at ht0
        exact ht0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      exact tendsto_nhds_unique hlim_val hlim_zero
    · exact hvanish_punct x ⟨hx, hxS⟩
  intro j₀
  by_contra hcj₀
  have hrep : ∀ x ∈ Ω,
      f j₀.1 x = -(c j₀)⁻¹ * ∑ j ∈ Finset.univ.erase j₀, c j * f j.1 x := by
    intro x hx
    have h0 := hvanish_all x hx
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at h0
    have hmul : c j₀ * f j₀.1 x = -(∑ j ∈ Finset.univ.erase j₀, c j * f j.1 x) := by linarith
    calc f j₀.1 x = (c j₀)⁻¹ * (c j₀ * f j₀.1 x) := by field_simp [hcj₀]
      _ = -(c j₀)⁻¹ * ∑ j ∈ Finset.univ.erase j₀, c j * f j.1 x := by rw [hmul]; ring
  have han_rhs :
      AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
        -(c j₀)⁻¹ * ∑ j ∈ Finset.univ.erase j₀, c j * f j.1 x) (ξ j₀) := by
    refine analyticAt_const.mul (analyticAt_finset_sum_utps _ fun j hj ↦ ?_)
    have hjne : ξ j₀ ≠ ξ j := hξ.ne (Finset.ne_of_mem_erase hj).symm
    exact analyticAt_const.mul (hf_an j (ξ j₀) hjne)
  have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦
      -(c j₀)⁻¹ * ∑ j ∈ Finset.univ.erase j₀, c j * f j.1 x) =ᶠ[𝓝 (ξ j₀)] f j₀.1 := by
    filter_upwards [hΩ_open.mem_nhds (hξΩ j₀)] with x hx
    exact (hrep x hx).symm
  exact hf_not_an j₀ (han_rhs.congr hev)

/-! ### 2. Univariate Thin-Plate Spline Linear Independence -/

private lemma not_eventuallyEq_Ioi_pow_mul_log_analyticAt (m : ℕ)
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ¬ ((fun t : ℝ ↦ t ^ (2 * m) * Real.log t) =ᶠ[𝓝[>] 0] g) := by
  intro hev
  obtain ⟨r, hf⟩ := hg.hasFPowerSeriesAt
  set p := FormalMultilinearSeries.ofScalars ℝ fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℝ)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Metric.eball_mem_nhds (0 : ℝ) hf.r_pos)
  obtain ⟨ε, hε_pos, hε_eq⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ' : ℝ := min δ ε
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hε_pos
  have hseries_apply : ∀ (s : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (x : ℝ),
      s n (fun _ ↦ x) = s.coeff n * x ^ n := by
    intro s n x
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hball_le : ENNReal.ofReal δ' ≤ r := by
    by_cases hr_top : r = ⊤
    · simp [hr_top]
    · rw [← ENNReal.ofReal_toReal hr_top]
      apply ENNReal.ofReal_le_ofReal
      by_contra hlt
      push Not at hlt
      have hmem : r.toReal ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hlt.trans_le (min_le_left _ _)
      have heb := hδ_ball hmem
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr_top] at heb
      exact lt_irrefl r heb
  suffices hvanish : ∀ j : ℕ, j ≤ 2 * m →
      ∃ (f_j : ℝ → ℝ) (q : FormalMultilinearSeries ℝ ℝ ℝ),
        HasFPowerSeriesOnBall f_j q 0 (ENNReal.ofReal δ') ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) δ', f_j t = t ^ (2 * m - j) * Real.log t by
    obtain ⟨f_end, q, hq, hq_eq⟩ := hvanish (2 * m) le_rfl
    have hlim_f : Tendsto f_end (𝓝[>] (0 : ℝ)) (𝓝 (f_end 0)) :=
      hq.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_eq : f_end =ᶠ[𝓝[>] 0] Real.log := by
      filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hδ'_pos)] with t ⟨ht0, ht1⟩
      simpa using hq_eq t ⟨ht0, ht1⟩
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero (f_end 0)
      (hlim_f.congr' hlog_eq)
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨g, p, hf.mono (ENNReal.ofReal_pos.mpr hδ'_pos) hball_le, fun t ht ↦ ?_⟩
    have hball_eps : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_right _ _)
    exact (hε_eq ⟨hball_eps, Set.mem_Ioi.mpr ht.1⟩).symm
  | succ j ih =>
    intro hj
    obtain ⟨f_j, q, hq, hq_eq⟩ := ih (Nat.le_of_succ_le hj)
    have hsub_pos : 1 ≤ 2 * m - j := by omega
    have hq0 : q.coeff 0 = 0 := by
      have h0 := hq.hasSum (y := 0) (Metric.mem_eball_self hq.r_pos)
      simp only [zero_add, hseries_apply] at h0
      have hsingle : HasSum (fun n : ℕ ↦ q.coeff n * (0 : ℝ) ^ n) (q.coeff 0) := by
        simpa using hasSum_single 0 (fun n hn ↦ by simp [hn] : ∀ n ≠ 0, q.coeff n * (0 : ℝ) ^ n = 0)
      have hlim1 : Tendsto f_j (𝓝[>] (0 : ℝ)) (𝓝 (q.coeff 0)) := by
        have htend :=
          hq.analyticAt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [← hsingle.unique h0] at htend
      have hlim2 : Tendsto f_j (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hev_j : f_j =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t ^ (2 * m - j - 1) * (t * Real.log t) := by
          filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hδ'_pos)] with t ⟨ht0, ht1⟩
          rw [hq_eq t ⟨ht0, ht1⟩, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hsub_pos]
        refine Tendsto.congr' hev_j.symm ?_
        have hmul0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * t ^ ((1 / 2 : ℝ))) ?_ ?_
          · filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)] with t ⟨ht0, ht1⟩
            have ht0' : 0 < t := ht0
            have ht1' : t < 1 := ht1
            have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0'.le ht1'.le
            have hlog_bound : -(1 / 2 : ℝ) * Real.log t ≤ t ^ (-(1 / 2 : ℝ)) - 1 := by
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0' (-(1 / 2 : ℝ)))
              rwa [Real.log_rpow ht0'] at h1
            have habs : ‖t * Real.log t‖ = -(t * Real.log t) := by
              rw [Real.norm_eq_abs,
                abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0'.le hlog_nonpos)]
            rw [habs]
            have h2t : 0 < 2 * t := mul_pos two_pos ht0'
            have hstep := mul_le_mul_of_nonneg_left hlog_bound h2t.le
            have hmul_le : -(t * Real.log t) ≤ 2 * (t * t ^ (-(1 / 2 : ℝ))) := by linarith
            have hpow_eq : t * t ^ (-(1 / 2 : ℝ)) = t ^ ((1 / 2 : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one t]
              rw [← Real.rpow_add ht0']; congr 1; norm_num
            linarith
          · simpa using (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
              (x := (0 : ℝ))).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul 2
        have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (2 * m - j - 1)) (𝓝[>] (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (2 * m - j - 1))) :=
          ((continuous_pow (2 * m - j - 1)).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using hpow0.mul hmul0
      exact tendsto_nhds_unique hlim1 hlim2
    refine ⟨fun t : ℝ ↦ ∑' n : ℕ, q.coeff (n + 1) * t ^ n,
      FormalMultilinearSeries.ofScalars ℝ fun n ↦ q.coeff (n + 1),
      hasFPowerSeriesOnBall_shift_one hq hq0, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht_eball : t ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal δ') := by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le |>.mpr ht.2
    have hqsum := hq.hasSum (y := t) ht_eball
    simp only [zero_add, hseries_apply] at hqsum
    have hqsum' : HasSum (fun n : ℕ ↦ q.coeff n * t ^ n)
        (f_j t + ∑ i ∈ Finset.range 1, q.coeff i * t ^ i) := by
      simpa [hq0] using hqsum
    rw [← hasSum_nat_add_iff 1] at hqsum'
    have hmul : HasSum (fun n : ℕ ↦ t * (q.coeff (n + 1) * t ^ n)) (f_j t) := by
      refine hqsum'.congr_fun fun n ↦ by rw [pow_succ]; ring
    have hdiv_sum : HasSum (fun n : ℕ ↦ q.coeff (n + 1) * t ^ n) (f_j t / t) := by
      have hd := hmul.div_const t
      have heq_f : (fun n : ℕ ↦ t * (q.coeff (n + 1) * t ^ n) / t) =
          fun n : ℕ ↦ q.coeff (n + 1) * t ^ n := by
        ext n; exact mul_div_cancel_left₀ _ ht0
      rwa [heq_f] at hd
    have htsum_eq : (∑' n : ℕ, q.coeff (n + 1) * t ^ n) = t ^ (2 * m - (j + 1)) * Real.log t := by
      rw [hdiv_sum.tsum_eq, hq_eq t ht, show 2 * m - j = (2 * m - (j + 1)) + 1 by omega, pow_succ]
      field_simp [ht0]
    exact htsum_eq

private lemma eq_zero_of_eventuallyEq_nhdsGT_polyharmonicProfile {k : ℕ} (hk_even : Even k)
    {ξ c : ℝ} {g : ℝ → ℝ} (hg : AnalyticAt ℝ g ξ)
    (hev : (fun x : ℝ ↦ c * RadialBasis.polyharmonicProfile k |x - ξ|) =ᶠ[𝓝[>] ξ] g) :
    c = 0 := by
  by_contra hc
  obtain ⟨r, rfl⟩ := hk_even
  have hshift : AnalyticAt ℝ (fun t : ℝ ↦ c⁻¹ * g (ξ + t)) 0 := by
    refine analyticAt_const.mul ?_
    have hg0 : AnalyticAt ℝ g (ξ + 0) := by simpa using hg
    exact hg0.comp (analyticAt_const.add analyticAt_id)
  have hev0 : (fun t : ℝ ↦ t ^ (2 * r) * Real.log t) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ c⁻¹ * g (ξ + t) := by
    obtain ⟨ε, hε_pos, hε_eq⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε_pos, fun t ⟨ht_ball, ht_pos⟩ ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    have hx_ball : ξ + t ∈ Metric.ball ξ ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
    have hx_gt : ξ + t ∈ Set.Ioi ξ := by simp [Set.mem_Ioi.mp ht_pos]
    have hval : c * RadialBasis.polyharmonicProfile (r + r) |(ξ + t) - ξ| = g (ξ + t) :=
      hε_eq ⟨hx_ball, hx_gt⟩
    rw [add_sub_cancel_left, RadialBasis.polyharmonicProfile_of_even ⟨r, rfl⟩,
      abs_of_pos (Set.mem_Ioi.mp ht_pos), show r + r = 2 * r by omega] at hval
    calc t ^ (2 * r) * Real.log t = c⁻¹ * (c * (t ^ (2 * r) * Real.log t)) := by field_simp [hc]
      _ = c⁻¹ * g (ξ + t) := by rw [hval]
  exact not_eventuallyEq_Ioi_pow_mul_log_analyticAt r hshift hev0

private lemma eq_zero_of_eventuallyEq_nhdsLT_polyharmonicProfile {k : ℕ} (hk_even : Even k)
    {ξ c : ℝ} {g : ℝ → ℝ} (hg : AnalyticAt ℝ g ξ)
    (hev : (fun x : ℝ ↦ c * RadialBasis.polyharmonicProfile k |x - ξ|) =ᶠ[𝓝[<] ξ] g) :
    c = 0 := by
  by_contra hc
  obtain ⟨r, rfl⟩ := hk_even
  have hshift : AnalyticAt ℝ (fun t : ℝ ↦ c⁻¹ * g (ξ - t)) 0 := by
    refine analyticAt_const.mul ?_
    have hg0 : AnalyticAt ℝ g (ξ - 0) := by simpa using hg
    exact hg0.comp (analyticAt_const.sub analyticAt_id)
  have hev0 : (fun t : ℝ ↦ t ^ (2 * r) * Real.log t) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ c⁻¹ * g (ξ - t) := by
    obtain ⟨ε, hε_pos, hε_eq⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε_pos, fun t ⟨ht_ball, ht_pos⟩ ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    have hx_ball : ξ - t ∈ Metric.ball ξ ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg]
      simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
    have hx_lt : ξ - t ∈ Set.Iio ξ := by simp [Set.mem_Iio, Set.mem_Ioi.mp ht_pos]
    have hval : c * RadialBasis.polyharmonicProfile (r + r) |(ξ - t) - ξ| = g (ξ - t) :=
      hε_eq ⟨hx_ball, hx_lt⟩
    rw [sub_sub_cancel_left, abs_neg, RadialBasis.polyharmonicProfile_of_even ⟨r, rfl⟩,
      abs_of_pos (Set.mem_Ioi.mp ht_pos), show r + r = 2 * r by omega] at hval
    calc t ^ (2 * r) * Real.log t = c⁻¹ * (c * (t ^ (2 * r) * Real.log t)) := by field_simp [hc]
      _ = c⁻¹ * g (ξ - t) := by rw [hval]
  exact not_eventuallyEq_Ioi_pow_mul_log_analyticAt r hshift hev0

private lemma analyticAt_polyharmonicProfile_oneDim_of_ne (k : ℕ) {x ξ : ℝ} (hxξ : x ≠ ξ) :
    AnalyticAt ℝ (fun z : ℝ ↦ RadialBasis.polyharmonicProfile k |z - ξ|) x := by
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun z ↦ EuclideanSpace.single 0 z
  have he_lin : e = fun z : ℝ ↦ z • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    ext z i; fin_cases i; simp [e]
  have he_an : AnalyticAt ℝ e x := by
    rw [he_lin]; exact analyticAt_id.smul analyticAt_const
  have hne : e x ≠ e ξ := by
    intro h
    have h0 : e x 0 = e ξ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    exact hxξ (by simpa [e] using h0)
  have hker : AnalyticAt ℝ (fun z : ℝ ↦ RadialBasis.polyharmonicKernel k (e z) (e ξ)) x :=
    (analyticAt_polyharmonicKernel_of_ne k hne).comp he_an
  have heq : (fun z : ℝ ↦ RadialBasis.polyharmonicKernel k (e z) (e ξ)) =
      fun z : ℝ ↦ RadialBasis.polyharmonicProfile k |z - ξ| := by
    ext z
    have hnorm : ‖e z - e ξ‖ = |z - ξ| := by
      have h1 : e z - e ξ = EuclideanSpace.single 0 (z - ξ) := by
        ext i; fin_cases i; simp [e]
      rw [h1]; simp [Real.norm_eq_abs]
    simp [RadialBasis.polyharmonicKernel_def, hnorm]
  rwa [heq] at hker

private lemma not_analyticAt_polyharmonicProfile_oneDim_self {k : ℕ} (hk : 1 ≤ k) (ξ : ℝ) :
    ¬ AnalyticAt ℝ (fun z : ℝ ↦ RadialBasis.polyharmonicProfile k |z - ξ|) ξ := by
  intro h
  have hshift : AnalyticAt ℝ (fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t|) 0 := by
    have h0 : AnalyticAt ℝ (fun z : ℝ ↦ RadialBasis.polyharmonicProfile k |z - ξ|) (ξ + 0) := by
      simpa using h
    have hc : AnalyticAt ℝ (fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |(ξ + t) - ξ|) 0 :=
      h0.comp (analyticAt_const.add analyticAt_id)
    simpa using hc
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v 0
  have he_an : AnalyticAt ℝ e 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).analyticAt 0
  have h0' : AnalyticAt ℝ (fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t|) (e 0) := by
    have he0 : e 0 = 0 := by simp [e]
    rw [he0]; exact hshift
  have hcomp : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 1) ↦
      RadialBasis.polyharmonicKernel k v 0) 0 := by
    have h1 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 1) ↦
        RadialBasis.polyharmonicProfile k |e v|) 0 :=
      h0'.comp he_an
    have heq : (fun v : EuclideanSpace ℝ (Fin 1) ↦ RadialBasis.polyharmonicProfile k |e v|) =
        fun v : EuclideanSpace ℝ (Fin 1) ↦ RadialBasis.polyharmonicKernel k v 0 := by
      ext v
      simp [RadialBasis.polyharmonicKernel_def, e, EuclideanSpace.norm_eq,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rwa [heq] at h1
  exact not_analyticAt_polyharmonicKernel_self le_rfl hk 0 hcomp

/-- **Univariate thin-plate spline linear independence on connected components**: in dimension
$d = 1$, for even $k \ge 2$ and pairwise distinct centers $\xi_0, \dots, \xi_{m-1}$ in an open
connected subset $\Omega \subseteq \mathbb{R}^1$, the thin-plate splines
$x \mapsto \phi_k(\|x - \xi_j\|_2) = |x - \xi_j|^k \log |x - \xi_j|$ are linearly independent on
every connected component `connectedComponentIn (Ω \ {ξ_0, ..., ξ_{m-1}}) u` of the punctured
domain. -/
theorem linearIndependent_polyharmonicKernel_oneDim_component
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {m : ℕ} {ξ : Fin m → EuclideanSpace ℝ (Fin 1)} (hξ : Function.Injective ξ)
    (hξΩ : ∀ j : Fin m, ξ j ∈ Ω)
    {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1)))) :
    LinearIndependent ℝ
      (fun j : Fin m ↦
        fun x : connectedComponentIn
            (Ω \ (Finset.univ.image ξ : Set (EuclideanSpace ℝ (Fin 1)))) u ↦
          RadialBasis.polyharmonicKernel k x.1 (ξ j)) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := Finset.univ.image ξ
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Ω \ S
  have hpunct_open : IsOpen U := hΩ_open.sdiff (Finset.univ.image ξ).finite_toSet.isClosed
  have hcomp_open : IsOpen (connectedComponentIn U u) := hpunct_open.connectedComponentIn
  have hu_mem : u ∈ connectedComponentIn U u := mem_connectedComponentIn hu
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v 0
  let lift : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
  have hproj_lift : ∀ t : ℝ, proj (lift t) = t := fun t ↦ by simp [proj, lift]
  have hlift_proj : ∀ v : EuclideanSpace ℝ (Fin 1), lift (proj v) = v := fun v ↦ by
    ext i; fin_cases i; simp [proj, lift]
  let ξR : Fin m → ℝ := fun j ↦ proj (ξ j)
  have hξR_inj : Function.Injective ξR := fun i j hij ↦
    hξ (by rw [← hlift_proj (ξ i), ← hlift_proj (ξ j)]; exact congrArg lift hij)
  let ΩR : Set ℝ := proj '' Ω
  have hΩR_open : IsOpen ΩR := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨v, hv, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩ_open.mem_nhds hv)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (proj v) hr_pos) fun s hs ↦ ?_
    refine ⟨lift s, hr_sub ?_, hproj_lift s⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖lift s - v‖ = |s - proj v| := by
      have h1 : lift s - v = lift (s - proj v) := by
        ext i; fin_cases i; simp [lift, proj]
      rw [h1]; simp [lift, Real.norm_eq_abs]
    rw [hnorm]; simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hΩR_conn : IsConnected ΩR :=
    hΩ_conn.image proj (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousOn
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hcomp_open.mem_nhds hu_mem)
  let pts : Finset ℝ := insert (proj u) (Finset.univ.image ξR)
  have hpts_ne : pts.Nonempty := ⟨proj u, Finset.mem_insert_self _ _⟩
  have hpts_sub : (pts : Set ℝ) ⊆ ΩR := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact ⟨u, hu.1, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨ξ j, hξΩ j, rfl⟩
  let m₀ : ℝ := pts.min' hpts_ne
  let M₀ : ℝ := pts.max' hpts_ne
  have hm₀_mem : m₀ ∈ ΩR := hpts_sub (Finset.min'_mem pts hpts_ne)
  have hM₀_mem : M₀ ∈ ΩR := hpts_sub (Finset.max'_mem pts hpts_ne)
  have hIcc_sub : Set.Icc m₀ M₀ ⊆ ΩR := hΩR_conn.isPreconnected.Icc_subset hm₀_mem hM₀_mem
  obtain ⟨δa, hδa_pos, _⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩR_open.mem_nhds hm₀_mem)
  obtain ⟨δb, hδb_pos, _⟩ := Metric.nhds_basis_ball.mem_iff.mp (hΩR_open.mem_nhds hM₀_mem)
  let a : ℝ := m₀ - δa / 2
  let b : ℝ := M₀ + δb / 2
  have hξR_Ioo : ∀ j : Fin m, ξR j ∈ Set.Ioo a b := by
    intro j
    have hmem : ξR j ∈ pts :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    dsimp [a, b]
    exact ⟨by linarith [Finset.min'_le pts _ hmem], by linarith [Finset.le_max' pts _ hmem]⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvanish_Ioo0 : ∀ t ∈ Set.Ioo (proj u - r₀ / 2) (proj u + r₀ / 2),
      (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) = 0 := by
    intro t ht
    have hmem_ball : lift t ∈ Metric.ball u r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : lift t - u = lift (t - proj u) := by ext i; fin_cases i; simp [lift, proj]
      rw [h1]; simp only [lift, PiLp.norm_single, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hmem_comp : lift t ∈ connectedComponentIn U u := hr₀_sub hmem_ball
    have h0 := congrFun hc ⟨lift t, hmem_comp⟩
    have hterm : ∀ j : Fin m,
        RadialBasis.polyharmonicKernel k (lift t) (ξ j) =
          RadialBasis.polyharmonicProfile k |t - ξR j| := by
      intro j
      have h1 : lift t - ξ j = lift (t - ξR j) := by ext i; fin_cases i; simp [lift, proj, ξR]
      rw [RadialBasis.polyharmonicKernel_def, h1]
      simp [lift, Real.norm_eq_abs]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, hterm] using h0
  suffices hind : ∀ n : ℕ, ∀ u₁ v₁ : ℝ,
      a ≤ u₁ → u₁ < v₁ → v₁ ≤ b →
      (Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u₁ v₁).card ≤ n →
      (∀ t ∈ Set.Ioo u₁ v₁,
        (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) = 0) →
      ∀ j : Fin m, c j = 0 by
    have hmin_le : m₀ ≤ proj u := Finset.min'_le pts _ (Finset.mem_insert_self _ _)
    have hle_max : proj u ≤ M₀ := Finset.le_max' pts _ (Finset.mem_insert_self _ _)
    let u₀ : ℝ := max a (proj u - r₀ / 2)
    let v₀ : ℝ := min b (proj u + r₀ / 2)
    have hu₀v₀ : u₀ < v₀ := by
      dsimp [u₀, v₀, a, b]
      exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
    exact hind m u₀ v₀ (le_max_left _ _) hu₀v₀ (min_le_left _ _)
      ((Finset.card_filter_le _ _).trans (by simp))
      (fun t ht ↦ hvanish_Ioo0 t ⟨lt_of_le_of_lt (le_max_right _ _) ht.1,
        lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
  intro n
  induction n with
  | zero =>
    intro u₁ v₁ _ _ _ hcard hvanish j
    have hemp : (Finset.univ.filter fun i : Fin m ↦ ξR i ∉ Set.Ioo u₁ v₁) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hj_in : ξR j ∈ Set.Ioo u₁ v₁ := by
      by_contra hnot
      have hmem : j ∈ Finset.univ.filter fun i : Fin m ↦ ξR i ∉ Set.Ioo u₁ v₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
      rw [hemp] at hmem; exact Finset.notMem_empty j hmem
    by_contra hcj
    have hrep : ∀ t ∈ Set.Ioo u₁ v₁,
        RadialBasis.polyharmonicProfile k |t - ξR j| =
          -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
            c i * RadialBasis.polyharmonicProfile k |t - ξR i| := by
      intro t ht
      have h0 := hvanish t ht
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h0
      have hmul : c j * RadialBasis.polyharmonicProfile k |t - ξR j| =
          -(∑ i ∈ Finset.univ.erase j, c i * RadialBasis.polyharmonicProfile k |t - ξR i|) := by
        linarith
      calc RadialBasis.polyharmonicProfile k |t - ξR j|
          = (c j)⁻¹ * (c j * RadialBasis.polyharmonicProfile k |t - ξR j|) := by field_simp [hcj]
        _ = -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
              c i * RadialBasis.polyharmonicProfile k |t - ξR i| := by rw [hmul]; ring
    have han_rhs : AnalyticAt ℝ (fun t : ℝ ↦
        -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
          c i * RadialBasis.polyharmonicProfile k |t - ξR i|) (ξR j) := by
      refine analyticAt_const.mul (analyticAt_finset_sum_utps _ fun i hi ↦ ?_)
      have hine : ξR j ≠ ξR i := hξR_inj.ne (Finset.ne_of_mem_erase hi).symm
      exact analyticAt_const.mul (analyticAt_polyharmonicProfile_oneDim_of_ne k hine)
    have hev : (fun t : ℝ ↦ -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
        c i * RadialBasis.polyharmonicProfile k |t - ξR i|) =ᶠ[𝓝 (ξR j)]
        fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t - ξR j| := by
      filter_upwards [Ioo_mem_nhds hj_in.1 hj_in.2] with t ht
      exact (hrep t ht).symm
    exact not_analyticAt_polyharmonicProfile_oneDim_self (by omega : 1 ≤ k) (ξR j)
      (han_rhs.congr hev)
  | succ n ih =>
    intro u₁ v₁ hau huv hvb hcard hvanish
    have hc_inside : ∀ j : Fin m, ξR j ∈ Set.Ioo u₁ v₁ → c j = 0 := by
      intro j hj_in
      by_contra hcj
      have hrep : ∀ t ∈ Set.Ioo u₁ v₁,
          RadialBasis.polyharmonicProfile k |t - ξR j| =
            -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
              c i * RadialBasis.polyharmonicProfile k |t - ξR i| := by
        intro t ht
        have h0 := hvanish t ht
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h0
        have hmul : c j * RadialBasis.polyharmonicProfile k |t - ξR j| =
            -(∑ i ∈ Finset.univ.erase j, c i * RadialBasis.polyharmonicProfile k |t - ξR i|) := by
          linarith
        calc RadialBasis.polyharmonicProfile k |t - ξR j|
            = (c j)⁻¹ * (c j * RadialBasis.polyharmonicProfile k |t - ξR j|) := by field_simp [hcj]
          _ = -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
                c i * RadialBasis.polyharmonicProfile k |t - ξR i| := by rw [hmul]; ring
      have han_rhs : AnalyticAt ℝ (fun t : ℝ ↦
          -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
            c i * RadialBasis.polyharmonicProfile k |t - ξR i|) (ξR j) := by
        refine analyticAt_const.mul (analyticAt_finset_sum_utps _ fun i hi ↦ ?_)
        have hine : ξR j ≠ ξR i := hξR_inj.ne (Finset.ne_of_mem_erase hi).symm
        exact analyticAt_const.mul (analyticAt_polyharmonicProfile_oneDim_of_ne k hine)
      have hev : (fun t : ℝ ↦ -(c j)⁻¹ * ∑ i ∈ Finset.univ.erase j,
          c i * RadialBasis.polyharmonicProfile k |t - ξR i|) =ᶠ[𝓝 (ξR j)]
          fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t - ξR j| := by
        filter_upwards [Ioo_mem_nhds hj_in.1 hj_in.2] with t ht
        exact (hrep t ht).symm
      exact not_analyticAt_polyharmonicProfile_oneDim_self (by omega : 1 ≤ k) (ξR j)
        (han_rhs.congr hev)
    let out : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u₁ v₁
    have hsum_out : ∀ t : ℝ,
        (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) =
          ∑ j ∈ out, c j * RadialBasis.polyharmonicProfile k |t - ξR j| := by
      intro t
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin m ↦ ξR j ∉ Set.Ioo u₁ v₁)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ ξR j ∉ Set.Ioo u₁ v₁),
            c j * RadialBasis.polyharmonicProfile k |t - ξR j|) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_in : ξR j ∈ Set.Ioo u₁ v₁ := not_not.mp (Finset.mem_filter.mp hj).2
        simp [hc_inside j hj_in]
      rw [hzero, add_zero]
    by_cases hout_empty : out = ∅
    · intro j
      have hj_in : ξR j ∈ Set.Ioo u₁ v₁ := by
        by_contra hnot
        have hmem : j ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
        rw [hout_empty] at hmem; exact Finset.notMem_empty j hmem
      exact hc_inside j hj_in
    · have hout_ne : out.Nonempty := Finset.nonempty_iff_ne_empty.mpr hout_empty
      let leftSet : Finset (Fin m) := out.filter fun j : Fin m ↦ ξR j ≤ u₁
      by_cases hleft_ne : leftSet.Nonempty
      · obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image leftSet ξR hleft_ne
        let u' : ℝ := ξR jstar
        have hjstar_out : jstar ∈ out := (Finset.mem_filter.mp hjstar_mem).1
        have hu'_le : u' ≤ u₁ := (Finset.mem_filter.mp hjstar_mem).2
        have ha_lt_u' : a < u' := (hξR_Ioo jstar).1
        let leftPts : Finset ℝ := insert a ((leftSet.erase jstar).image ξR)
        have hleftPts_ne : leftPts.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
        let u'' : ℝ := leftPts.max' hleftPts_ne
        have hau'' : a ≤ u'' := Finset.le_max' leftPts _ (Finset.mem_insert_self _ _)
        have hu''_lt_u' : u'' < u' := by
          rw [Finset.max'_lt_iff]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hmem
          · exact ha_lt_u'
          · obtain ⟨j, hj_er, rfl⟩ := Finset.mem_image.mp hmem
            obtain ⟨hjne, hj_left⟩ := Finset.mem_erase.mp hj_er
            exact lt_of_le_of_ne (hjstar_max j hj_left) (hξR_inj.ne hjne)
        have hno_out_u''_v : ∀ j ∈ out.erase jstar, ξR j ∉ Set.Ioo u'' v₁ := by
          intro j hj_er hmem
          obtain ⟨hjne, hj_out⟩ := Finset.mem_erase.mp hj_er
          have hj_not_uv : ξR j ∉ Set.Ioo u₁ v₁ := (Finset.mem_filter.mp hj_out).2
          by_cases hju : ξR j ≤ u₁
          · have hj_left : j ∈ leftSet := Finset.mem_filter.mpr ⟨hj_out, hju⟩
            have hj_pts : ξR j ∈ leftPts := Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hjne, hj_left⟩))
            have hle := Finset.le_max' leftPts _ hj_pts
            linarith [hmem.1]
          · have hvj : v₁ ≤ ξR j := by
              by_contra hlt; exact hj_not_uv ⟨not_le.mp hju, not_le.mp hlt⟩
            linarith [hmem.2]
        let g : ℝ → ℝ := fun t ↦
          -∑ j ∈ out.erase jstar, c j * RadialBasis.polyharmonicProfile k |t - ξR j|
        have hg_an : AnalyticOnNhd ℝ g (Set.Ioo u'' v₁) := by
          intro t ht
          refine AnalyticAt.neg (analyticAt_finset_sum_utps _ fun j hj ↦ ?_)
          have htne : t ≠ ξR j := fun heq ↦ hno_out_u''_v j hj (heq ▸ ht)
          exact analyticAt_const.mul (analyticAt_polyharmonicProfile_oneDim_of_ne k htne)
        have hF_eq_u'v : EqOn
            (fun t : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|)
            0 (Set.Ioo u' v₁) := by
          have hF_an : AnalyticOnNhd ℝ
              (fun t : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|)
              (Set.Ioo u' v₁) := by
            intro t ht
            have heq_f :
                (fun s : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |s - ξR j|) =
                fun s : ℝ ↦ c jstar * RadialBasis.polyharmonicProfile k |s - u'| - g s := by
              ext s
              rw [hsum_out s, ← Finset.add_sum_erase out _ hjstar_out]
              dsimp [g, u']; ring
            rw [heq_f]
            refine (analyticAt_const.mul (analyticAt_polyharmonicProfile_oneDim_of_ne k
              (ne_of_gt ht.1))).sub (hg_an t ⟨hu''_lt_u'.trans ht.1, ht.2⟩)
          have hmid_mem : (u₁ + v₁) / 2 ∈ Set.Ioo u' v₁ :=
            ⟨by linarith, by linarith⟩
          have hfreq : ∃ᶠ t in 𝓝[≠] ((u₁ + v₁) / 2),
              (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) =
                (0 : ℝ → ℝ) t := by
            refine Filter.Eventually.frequently ?_
            filter_upwards [nhdsWithin_le_nhds
              (Ioo_mem_nhds (by linarith : u₁ < (u₁ + v₁) / 2)
                (by linarith : (u₁ + v₁) / 2 < v₁))] with t ht
            exact hvanish t ht
          exact hF_an.eqOn_of_preconnected_of_frequently_eq (fun _ _ ↦ analyticAt_const)
            isPreconnected_Ioo hmid_mem hfreq
        have hcjstar : c jstar = 0 := by
          refine eq_zero_of_eventuallyEq_nhdsGT_polyharmonicProfile hk_even
            (hg_an u' ⟨hu''_lt_u', hu'_le.trans_lt huv⟩) ?_
          refine Metric.mem_nhdsWithin_iff.mpr
            ⟨v₁ - u', sub_pos.mpr (hu'_le.trans_lt huv), fun t ⟨ht_ball, ht_gt⟩ ↦ ?_⟩
          have ht_lt_v : t < v₁ := by
            have habs : |t - u'| < v₁ - u' := by
              simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
            rw [abs_of_pos (sub_pos.mpr (Set.mem_Ioi.mp ht_gt))] at habs
            linarith
          have h0 := hF_eq_u'v ⟨Set.mem_Ioi.mp ht_gt, ht_lt_v⟩
          simp only [Pi.zero_apply] at h0
          rw [hsum_out t, ← Finset.add_sum_erase out _ hjstar_out] at h0
          dsimp [g, u']
          linarith
        have hF_eq_u''v : ∀ t ∈ Set.Ioo u'' v₁,
            (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) = 0 := by
          have heq_f :
              (fun s : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |s - ξR j|) =
              fun s : ℝ ↦ -g s := by
            ext s
            rw [hsum_out s, ← Finset.add_sum_erase out _ hjstar_out, hcjstar, zero_mul, zero_add]
            dsimp [g]; ring
          have hF_an : AnalyticOnNhd ℝ
              (fun t : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|)
              (Set.Ioo u'' v₁) := by
            rw [heq_f]; exact fun t ht ↦ (hg_an t ht).neg
          have hmid_mem : (u₁ + v₁) / 2 ∈ Set.Ioo u'' v₁ :=
            ⟨by linarith, by linarith⟩
          have hfreq : ∃ᶠ t in 𝓝[≠] ((u₁ + v₁) / 2),
              (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) =
                (0 : ℝ → ℝ) t := by
            refine Filter.Eventually.frequently ?_
            filter_upwards [nhdsWithin_le_nhds
              (Ioo_mem_nhds (by linarith : u₁ < (u₁ + v₁) / 2)
                (by linarith : (u₁ + v₁) / 2 < v₁))] with t ht
            exact hvanish t ht
          intro t ht
          exact hF_an.eqOn_of_preconnected_of_frequently_eq (fun _ _ ↦ analyticAt_const)
            isPreconnected_Ioo hmid_mem hfreq ht
        have hcard_lt : (Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u'' v₁).card ≤ n := by
          have hss : (Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u'' v₁) ⊂ out := by
            refine ⟨fun j hj ↦ ?_, fun hnot ↦ ?_⟩
            · dsimp [out] at hj ⊢
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact fun (hmem : ξR j ∈ Set.Ioo u₁ v₁) ↦
                hj ⟨(hu''_lt_u'.trans_le hu'_le).trans hmem.1, hmem.2⟩
            · have hmem : jstar ∈ Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u'' v₁ :=
                hnot hjstar_out
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have hjstar_in : ξR jstar ∈ Set.Ioo u'' v₁ := ⟨hu''_lt_u', hu'_le.trans_lt huv⟩
              exact hmem hjstar_in
          have hlt := Finset.card_lt_card hss
          dsimp [out] at hlt
          omega
        exact ih u'' v₁ hau'' (hu''_lt_u'.trans (hu'_le.trans_lt huv)) hvb hcard_lt hF_eq_u''v
      · have hright_ne : out.Nonempty := hout_ne
        obtain ⟨jstar, hjstar_out, hjstar_min⟩ := Finset.exists_min_image out ξR hright_ne
        let v' : ℝ := ξR jstar
        have hv_le' : v₁ ≤ v' := by
          by_contra hlt
          have hnot_left : ¬ ξR jstar ≤ u₁ :=
            fun hle ↦ hleft_ne ⟨jstar, Finset.mem_filter.mpr ⟨hjstar_out, hle⟩⟩
          exact (Finset.mem_filter.mp hjstar_out).2 ⟨not_le.mp hnot_left, not_le.mp hlt⟩
        have hv'_lt_b : v' < b := (hξR_Ioo jstar).2
        let rightPts : Finset ℝ := insert b ((out.erase jstar).image ξR)
        have hrightPts_ne : rightPts.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
        let v'' : ℝ := rightPts.min' hrightPts_ne
        have hv''_le_b : v'' ≤ b := Finset.min'_le rightPts _ (Finset.mem_insert_self _ _)
        have hv'_lt_v'' : v' < v'' := by
          rw [Finset.lt_min'_iff]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hmem
          · exact hv'_lt_b
          · obtain ⟨j, hj_er, rfl⟩ := Finset.mem_image.mp hmem
            obtain ⟨hjne, hj_out⟩ := Finset.mem_erase.mp hj_er
            exact lt_of_le_of_ne (hjstar_min j hj_out) (hξR_inj.ne hjne.symm)
        have hno_out_u_v'' : ∀ j ∈ out.erase jstar, ξR j ∉ Set.Ioo u₁ v'' := by
          intro j hj_er hmem
          have hj_pts : ξR j ∈ rightPts := Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hj_er)
          have hle := Finset.min'_le rightPts _ hj_pts
          linarith [hmem.2]
        let g : ℝ → ℝ := fun t ↦
          -∑ j ∈ out.erase jstar, c j * RadialBasis.polyharmonicProfile k |t - ξR j|
        have hg_an : AnalyticOnNhd ℝ g (Set.Ioo u₁ v'') := by
          intro t ht
          refine AnalyticAt.neg (analyticAt_finset_sum_utps _ fun j hj ↦ ?_)
          have htne : t ≠ ξR j := fun heq ↦ hno_out_u_v'' j hj (heq ▸ ht)
          exact analyticAt_const.mul (analyticAt_polyharmonicProfile_oneDim_of_ne k htne)
        have hF_eq_uv' : EqOn
            (fun t : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|)
            0 (Set.Ioo u₁ v') := by
          have hF_an : AnalyticOnNhd ℝ
              (fun t : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|)
              (Set.Ioo u₁ v') := by
            intro t ht
            have heq_f :
                (fun s : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |s - ξR j|) =
                fun s : ℝ ↦ c jstar * RadialBasis.polyharmonicProfile k |s - v'| - g s := by
              ext s
              rw [hsum_out s, ← Finset.add_sum_erase out _ hjstar_out]
              dsimp [g, v']; ring
            rw [heq_f]
            refine (analyticAt_const.mul
              (analyticAt_polyharmonicProfile_oneDim_of_ne k (ne_of_lt ht.2))).sub
              (hg_an t ⟨ht.1, ht.2.trans hv'_lt_v''⟩)
          have hmid_mem : (u₁ + v₁) / 2 ∈ Set.Ioo u₁ v' :=
            ⟨by linarith, by linarith⟩
          have hfreq : ∃ᶠ t in 𝓝[≠] ((u₁ + v₁) / 2),
              (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) =
                (0 : ℝ → ℝ) t := by
            refine Filter.Eventually.frequently ?_
            filter_upwards [nhdsWithin_le_nhds
              (Ioo_mem_nhds (by linarith : u₁ < (u₁ + v₁) / 2)
                (by linarith : (u₁ + v₁) / 2 < v₁))] with t ht
            exact hvanish t ht
          exact hF_an.eqOn_of_preconnected_of_frequently_eq (fun _ _ ↦ analyticAt_const)
            isPreconnected_Ioo hmid_mem hfreq
        have hcjstar : c jstar = 0 := by
          refine eq_zero_of_eventuallyEq_nhdsLT_polyharmonicProfile hk_even
            (hg_an v' ⟨huv.trans_le hv_le', hv'_lt_v''⟩) ?_
          refine Metric.mem_nhdsWithin_iff.mpr
            ⟨v' - u₁, sub_pos.mpr (huv.trans_le hv_le'), fun t ⟨ht_ball, ht_lt⟩ ↦ ?_⟩
          have hu_lt_t : u₁ < t := by
            have habs : |t - v'| < v' - u₁ := by
              simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
            rw [abs_of_neg (sub_neg.mpr (Set.mem_Iio.mp ht_lt))] at habs
            linarith
          have h0 := hF_eq_uv' ⟨hu_lt_t, Set.mem_Iio.mp ht_lt⟩
          simp only [Pi.zero_apply] at h0
          rw [hsum_out t, ← Finset.add_sum_erase out _ hjstar_out] at h0
          dsimp [g, v']
          linarith
        have hF_eq_uv'' : ∀ t ∈ Set.Ioo u₁ v'',
            (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) = 0 := by
          have heq_f :
              (fun s : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |s - ξR j|) =
              fun s : ℝ ↦ -g s := by
            ext s
            rw [hsum_out s, ← Finset.add_sum_erase out _ hjstar_out, hcjstar, zero_mul, zero_add]
            dsimp [g]; ring
          have hF_an : AnalyticOnNhd ℝ
              (fun t : ℝ ↦ ∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|)
              (Set.Ioo u₁ v'') := by
            rw [heq_f]; exact fun t ht ↦ (hg_an t ht).neg
          have hmid_mem : (u₁ + v₁) / 2 ∈ Set.Ioo u₁ v'' :=
            ⟨by linarith, by linarith⟩
          have hfreq : ∃ᶠ t in 𝓝[≠] ((u₁ + v₁) / 2),
              (∑ j : Fin m, c j * RadialBasis.polyharmonicProfile k |t - ξR j|) =
                (0 : ℝ → ℝ) t := by
            refine Filter.Eventually.frequently ?_
            filter_upwards [nhdsWithin_le_nhds
              (Ioo_mem_nhds (by linarith : u₁ < (u₁ + v₁) / 2)
                (by linarith : (u₁ + v₁) / 2 < v₁))] with t ht
            exact hvanish t ht
          intro t ht
          exact hF_an.eqOn_of_preconnected_of_frequently_eq (fun _ _ ↦ analyticAt_const)
            isPreconnected_Ioo hmid_mem hfreq ht
        have hcard_lt : (Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u₁ v'').card ≤ n := by
          have hss : (Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u₁ v'') ⊂ out := by
            refine ⟨fun j hj ↦ ?_, fun hnot ↦ ?_⟩
            · dsimp [out] at hj ⊢
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact fun (hmem : ξR j ∈ Set.Ioo u₁ v₁) ↦
                hj ⟨hmem.1, hmem.2.trans (hv_le'.trans_lt hv'_lt_v'')⟩
            · have hmem : jstar ∈ Finset.univ.filter fun j : Fin m ↦ ξR j ∉ Set.Ioo u₁ v'' :=
                hnot hjstar_out
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have hjstar_in : ξR jstar ∈ Set.Ioo u₁ v'' := ⟨huv.trans_le hv_le', hv'_lt_v''⟩
              exact hmem hjstar_in
          have hlt := Finset.card_lt_card hss
          dsimp [out] at hlt
          omega
        exact ih u₁ v'' hau ((huv.trans_le hv_le').trans hv'_lt_v'') hv''_le_b hcard_lt hF_eq_uv''

end Papers.arxiv_2303_14074
