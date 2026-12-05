module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05197.KaczmarzModel

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Almost Sure and `L^1` Convergence of Banach Space SGD for Exact Data

This module formalizes Section 3.1 of Z. Kereta and B. Jin, *On the Convergence of Stochastic
Gradient Descent for Linear Inverse Problems in Banach Spaces* (`arXiv:2302.05197v1`):
- Deterministic pathwise convergence of SGD iterates (`pathwise_sgd_convergence`),
- Almost sure convergence of standard SGD to the solution set and to the minimum norm solution
  `x†` under `∑ μ_k = ∞` and `∑ μ_k^{p^*} < ∞` (`thm:as_lin_convergence`),
- Polynomial step-size schedule `μ_k = μ_0 k^{-β}` verification (`1 / p^* < β ≤ 1`),
- `L^1` convergence of Bregman distances, norm moments `1 ≤ s ≤ p`, and dual `p^*`-moments when `X`
  is uniformly smooth (`thm:L1_lin_convergence`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_05197

section ElementaryRealHelpers

private lemma tendsto_of_succ_le_add_summable {a d : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a (k + 1) ≤ a k + d k) (hd : Summable d) :
    ∃ v : ℝ, Tendsto a atTop (𝓝 v) := by
  let S : ℕ → ℝ := fun k ↦ a k + (∑' j, d j - ∑ j ∈ Finset.range k, d j)
  have hS_anti : Antitone S := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp only [S]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have htail_bdd : ∀ k, -∑' j, |d j| ≤ ∑' j, d j - ∑ j ∈ Finset.range k, d j := by
    intro k
    have hd_abs : Summable (fun j ↦ |d j|) := hd.abs
    have hsum_add : ∑ j ∈ Finset.range k, d j + ∑' j, d (j + k) = ∑' j, d j :=
      hd.sum_add_tsum_nat_add k
    have hdiff : ∑' j, d j - ∑ j ∈ Finset.range k, d j = ∑' j, d (j + k) := by linarith
    have htail_le : ∑' j, |d (j + k)| ≤ ∑' j, |d j| := by
      have hsum_abs := hd_abs.sum_add_tsum_nat_add k
      have hpref_nonneg : 0 ≤ ∑ j ∈ Finset.range k, |d j| :=
        Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      linarith
    have habs_le : |∑' j, d (j + k)| ≤ ∑' j, |d (j + k)| := by
      change |∑' j, (d ∘ fun x ↦ x + k) j| ≤ ∑' j, |(d ∘ fun x ↦ x + k) j|
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (hd.comp_injective (add_left_injective k)).norm
    rw [hdiff]
    linarith [neg_le_of_abs_le (habs_le.trans htail_le)]
  have hS_bdd : BddBelow (Set.range S) := by
    refine ⟨-∑' j, |d j|, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [S]
    linarith [ha k, htail_bdd k]
  have hS_lim : Tendsto S atTop (𝓝 (sInf (Set.range S))) :=
    tendsto_atTop_ciInf hS_anti hS_bdd
  have htail_lim : Tendsto (fun k ↦ ∑' j, d j - ∑ j ∈ Finset.range k, d j) atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := ∑' j, d j).sub hd.hasSum.tendsto_sum_nat
    rwa [sub_self] at h1
  refine ⟨sInf (Set.range S), ?_⟩
  have ha_eq : a = fun k ↦ S k - (∑' j, d j - ∑ j ∈ Finset.range k, d j) := by
    ext k
    dsimp only [S]
    ring
  rw [ha_eq]
  simpa using hS_lim.sub htail_lim

end ElementaryRealHelpers

section PathwiseConvergence

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace.IsSmoothNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every exact solution of `A_i xHat = y_i` for all `i` is a fixed point of `sgdStep`. -/
theorem sgdStep_eq_self_of_sol [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {jY : Y → StrongDual ℝ Y}
    (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w) (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (μ_val : ℝ) (i : Fin N) (xHat : X) (hx : ∀ j : Fin N, A j xHat = y j) :
    sgdStep p jY A y μ_val i xHat = xHat := by
  rw [sgdStep_def, stochGrad_def, hx i, sub_self, selection_zero hq hjY, map_zero,
    smul_zero, sub_zero]
  exact dualInvMap_dualityMapP hp xHat

omit [CompleteSpace X] [NormedSpace.IsSmoothNorm X] in
private lemma sum_norm_le_of_totalObj [NeZero N] {q : ℝ} (hq : 1 < q) (A : Fin N → X →L[ℝ] Y)
    (y : Fin N → Y) (x : X) :
    (∑ i : Fin N, ‖A i x - y i‖) ^ q ≤ q * (N : ℝ) ^ q * totalObj q A y x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ q)).map_sum_le
    (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹)
    (p := fun i : Fin N ↦ ‖A i x - y i‖)
    (fun _ _ ↦ by positivity) (by simp [hN_pos.ne']) (fun i _ ↦ norm_nonneg _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
    ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_mul hN_pos.le, neg_one_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hN_pos.le q)
  have hcancel : (N : ℝ) ^ q * ((N : ℝ) ^ (-q) * (∑ i : Fin N, ‖A i x - y i‖) ^ q) =
      (∑ i : Fin N, ‖A i x - y i‖) ^ q := by
    rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hrhs : (N : ℝ) ^ q * ((N : ℝ) ^ (-1 : ℝ) * ∑ i : Fin N, ‖A i x - y i‖ ^ q) =
      q * (N : ℝ) ^ q * totalObj q A y x := by
    have hq0 : q ≠ 0 := by linarith
    simp_rw [totalObj_def, blockObj_def]
    rw [← Finset.sum_div, ← mul_assoc, ← Real.rpow_add hN_pos]
    have hadd_eq : q + -1 = q - 1 := by ring
    rw [hadd_eq, Real.rpow_sub_one hN_pos.ne' q]
    field_simp
  rwa [hcancel, hrhs] at hmul

/-- **Deterministic pathwise convergence theorem for SGD** (`thm:as_lin_convergence`,
`thm:L1_q_Kaczmarz_convergence`): for any `q > 1` and single-valued selection `jY` of `J_q^Y` on an
arbitrary normed space `Y`, if a sample path `u k = x_k(ω)` generated with non-negative step sizes
`μ_{k+1}` (`∑_{k=1}^∞ μ_k = ∞`, `∑_{k=1}^∞ μ_k^{p^*} < ∞`) and indices `ι_k` has bounded Bregman
distance to `x†` and summable weighted objective `∑_{k=0}^∞ μ_{k+1} Ψ_q(u_k) < ∞`, then there
exists `xHat : X` with `A_i xHat = y_i` for all `i` such that `u_k → xHat` strongly in `X` and
`B_p(u_k, xHat) → 0`. Moreover, if `J_p^X(x_0) ∈ closure (range A^*)`, then `xHat = x†`. -/
theorem pathwise_sgd_convergence [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hX : NormedSpace.IsPConvex X p)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : IsMinNormSolution (kaczmarzOp r A) (WithLp.toLp r y) xDagger)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_div : ¬ Summable (fun k ↦ μ (k + 1)))
    (hμ_qStar : Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent p))
    (ι : ℕ → Fin N) (u : ℕ → X)
    (hrec : ∀ k, u (k + 1) = sgdStep p jY A y (μ (k + 1)) (ι (k + 1)) (u k))
    (hbreg_bdd : BddAbove (Set.range (fun k ↦ bregman p (u k) xDagger)))
    (hsum_obj : Summable (fun k ↦ μ (k + 1) * totalObj q A y (u k))) :
    (∃ xHat : X, (∀ i : Fin N, A i xHat = y i) ∧
      Tendsto (fun k ↦ bregman p (u k) xHat) atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 xHat)) ∧
    (NormedSpace.dualityMapP p (u 0) ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) →
      Tendsto (fun k ↦ bregman p (u k) xDagger) atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 xDagger)) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hqStar_pos : 0 < qStar := hpq.symm.pos
  obtain ⟨⟨C, hC_pos, hC⟩, hG_ex⟩ := hX.exists_dual_bregman_constants hp
  obtain ⟨G, hG_pos, hG_raw⟩ := hG_ex hpq
  have hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) qStar G := hG_raw
  have hxDagger_sol : ∀ i : Fin N, A i xDagger = y i := fun i ↦ by
    simpa using congrArg (fun z ↦ z i) hxDagger.1
  have hmod_ker : ∀ z : X,
      NormedSpace.dualityMapP p z ∈
        closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
          StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
            Set (StrongDual ℝ X)) →
      (∀ i : Fin N, A i z = y i) → z = xDagger := fun z hz hAz ↦ by
    refine minNormSolution_eq_of_mem_closure hp hX (kaczmarzOp r A) (WithLp.toLp r y)
      hxDagger z hz ?_
    ext i
    simp [hAz i, hxDagger_sol i]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨B₀, hB₀⟩ := hbreg_bdd
  have hB₀_nonneg : 0 ≤ B₀ := (bregman_nonneg hp (u 0) xDagger).trans (hB₀ ⟨0, rfl⟩)
  set R : ℝ := ((2 * (p / (p - 1))) ^ p * max (‖xDagger‖ ^ p) B₀) ^ ((1 : ℝ) / p)
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ R := fun k ↦ by
    have hkB : bregman p (u k) xDagger ≤ B₀ := hB₀ ⟨k, rfl⟩
    have hcoer := bregman_coercivity hp hkB
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hcoer
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hbreg_conv_of_sol : ∀ xHat : X, (∀ i : Fin N, A i xHat = y i) →
      ∃ v : ℝ, Tendsto (fun k ↦ bregman p (u k) xHat) atTop (𝓝 v) := by
    intro xHat hxHat
    set M₀ : ℝ := maxBlockNorm A * (R + ‖xHat‖)
    have hM₀_nonneg : 0 ≤ M₀ :=
      mul_nonneg (maxBlockNorm_nonneg A) (add_nonneg hR_nonneg (norm_nonneg xHat))
    set C₁ : ℝ := G / qStar * (maxBlockNorm A * M₀ ^ (q - 1)) ^ qStar
    refine tendsto_of_succ_le_add_summable (fun k ↦ bregman_nonneg hp (u k) xHat) (fun k ↦ ?_)
      ((hμ_qStar.const_smul C₁).congr fun k ↦ by rw [smul_eq_mul, mul_comm])
    rw [hrec k]
    have hdesc := bregman_sgdStep_le hp hG jY A y (μ (k + 1)) (ι (k + 1)) (u k) xHat
    rw [abs_of_nonneg (hμ_nonneg (k + 1))] at hdesc
    have hpair_pos : 0 ≤ μ (k + 1) * (stochGrad jY A y (ι (k + 1)) (u k)) (u k - xHat) := by
      rw [stochGrad_apply_sub hq hjY A y (ι (k + 1)) (u k) xHat (hxHat _)]
      exact mul_nonneg (hμ_nonneg (k + 1))
        (mul_nonneg hq_pos.le (blockObj_nonneg hq_pos.le A y _ _))
    have hres_le : ‖A (ι (k + 1)) (u k) - y (ι (k + 1))‖ ≤ M₀ := by
      rw [← hxHat (ι (k + 1)), ← map_sub]
      calc
        ‖A (ι (k + 1)) (u k - xHat)‖
          ≤ ‖A (ι (k + 1))‖ * ‖u k - xHat‖ := (A _).le_opNorm _
        _ ≤ maxBlockNorm A * (‖u k‖ + ‖xHat‖) :=
            mul_le_mul (norm_le_maxBlockNorm A _) (norm_sub_le _ _)
              (norm_nonneg _) (maxBlockNorm_nonneg A)
        _ ≤ maxBlockNorm A * (R + ‖xHat‖) :=
            mul_le_mul_of_nonneg_left (add_le_add (hu_bdd k) le_rfl) (maxBlockNorm_nonneg A)
    have hgrad_le : ‖stochGrad jY A y (ι (k + 1)) (u k)‖ ≤ maxBlockNorm A * M₀ ^ (q - 1) := by
      refine (norm_stochGrad_le hq hjY A y (ι (k + 1)) (u k)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hres_le (by linarith)) (maxBlockNorm_nonneg A)
    have hgrad_pow :
        G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y (ι (k + 1)) (u k)‖ ^ qStar ≤
          C₁ * μ (k + 1) ^ qStar := by
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hgrad_le hqStar_pos.le
      calc
        G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y (ι (k + 1)) (u k)‖ ^ qStar
          ≤ G / qStar * μ (k + 1) ^ qStar * (maxBlockNorm A * M₀ ^ (q - 1)) ^ qStar :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (div_nonneg hG_pos.le hqStar_pos.le) (Real.rpow_nonneg (hμ_nonneg _) _))
        _ = C₁ * μ (k + 1) ^ qStar := by ring
    linarith
  have hex_sol : ∃ xHat : X, (∀ i : Fin N, A i xHat = y i) ∧
      Tendsto (fun k ↦ bregman p (u k) xHat) atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 xHat) := by
    have hconverge_from_subseq : ∀ xHat : X, (∀ i : Fin N, A i xHat = y i) →
        ∀ m : ℕ → ℕ, StrictMono m → Tendsto (fun j ↦ u (m j)) atTop (𝓝 xHat) →
        Tendsto (fun k ↦ bregman p (u k) xHat) atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xHat) := by
      intro xHat hxHat m hm_mono hxHat_lim
      obtain ⟨v, hv⟩ := hbreg_conv_of_sol xHat hxHat
      have hsub_breg :
          Tendsto (fun j ↦ bregman p (u (m j)) xHat) atTop (𝓝 (bregman p xHat xHat)) :=
        ((NormedSpace.continuous_bregmanDist_right hp xHat).continuousAt.tendsto.comp hxHat_lim)
      rw [bregman_self] at hsub_breg
      have hv0 : v = 0 := tendsto_nhds_unique (hv.comp hm_mono.tendsto_atTop) hsub_breg
      rw [hv0] at hv
      refine ⟨hv, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hv (C / p * ε ^ p) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have hlow := bregman_lower_bound hp hC (u k) xHat
      rw [← neg_sub (u k) xHat, norm_neg] at hlow
      have hbk : bregman p (u k) xHat < C / p * ε ^ p := by
        have h := hK k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (bregman_nonneg hp (u k) xHat)] at h
      have hpow_lt : ‖u k - xHat‖ ^ p < ε ^ p :=
        (mul_lt_mul_iff_right₀ (by positivity : 0 < C / p)).mp (hlow.trans_lt hbk)
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp_pos).mp hpow_lt
    by_cases hhit : ∃ k₀ : ℕ, ∀ i : Fin N, A i (u k₀) = y i
    · obtain ⟨k₀, hk₀⟩ := hhit
      have hconst : ∀ s : ℕ, u (k₀ + s) = u k₀ := fun s ↦ by
        induction s with
        | zero => rfl
        | succ s ih =>
          rw [← Nat.add_assoc, hrec (k₀ + s), ih]
          exact sgdStep_eq_self_of_sol hp hq hjY A y (μ (k₀ + s + 1)) (ι (k₀ + s + 1)) (u k₀) hk₀
      have hsub_lim : Tendsto (fun j ↦ u (k₀ + j)) atTop (𝓝 (u k₀)) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ (hconst j).symm)
      exact ⟨u k₀, hk₀, hconverge_from_subseq (u k₀) hk₀ (fun j ↦ k₀ + j)
        (fun a b hab ↦ Nat.add_lt_add_left hab k₀) hsub_lim⟩
    · push Not at hhit
      let f : ℕ → ℝ := fun k ↦ ∑ i : Fin N, ‖A i (u k) - y i‖
      have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by
        by_contra hle
        push Not at hle
        have hf0 : f k = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg _)] at hf0
        obtain ⟨i, hi⟩ := hhit k
        exact hi (sub_eq_zero.mp (norm_eq_zero.mp (hf0 i (Finset.mem_univ i))))
      have hex_small : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, K < k ∧ f k < ε := by
        intro K ε hε
        by_contra hnone
        push Not at hnone
        have hΨ_lb : ∀ k ≥ K + 1, ε ^ q / (q * (N : ℝ) ^ q) ≤ totalObj q A y (u k) := by
          intro k hk
          have hle := sum_norm_le_of_totalObj hq A y (u k)
          have hε_le : ε ^ q ≤ (f k) ^ q :=
            Real.rpow_le_rpow hε.le (hnone k hk) hq_pos.le
          have hden_pos : 0 < q * (N : ℝ) ^ q := by positivity
          exact (div_le_iff₀ hden_pos).mpr (by linarith)
        have hcomp : Summable (fun k ↦ ε ^ q / (q * (N : ℝ) ^ q) * μ (k + 1)) := by
          have hshift : Summable (fun k ↦ μ (k + K + 2) * totalObj q A y (u (k + K + 1))) :=
            ((summable_nat_add_iff (K + 1)).mpr hsum_obj).congr fun k ↦ by ring_nf
          have hcmp : ∀ k, ε ^ q / (q * (N : ℝ) ^ q) * μ (k + K + 2) ≤
              μ (k + K + 2) * totalObj q A y (u (k + K + 1)) := fun k ↦ by
            rw [mul_comm _ (μ (k + K + 2))]
            exact mul_le_mul_of_nonneg_left (hΨ_lb (k + K + 1) (by omega)) (hμ_nonneg _)
          have hshift_c : Summable (fun k ↦ ε ^ q / (q * (N : ℝ) ^ q) * μ (k + K + 2)) :=
            Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hμ_nonneg _)) hcmp hshift
          exact ((summable_nat_add_iff (K + 1)).mp
            (hshift_c.congr fun k ↦ by ring_nf))
        have hpos_c : 0 < ε ^ q / (q * (N : ℝ) ^ q) := by positivity
        exact hμ_div ((hcomp.const_smul (ε ^ q / (q * (N : ℝ) ^ q))⁻¹).congr fun k ↦ by
          rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos_c.ne', one_mul])
      have hstep_sub : ∀ (K : ℕ) (t : ℝ), 0 < t →
          ∃ k : ℕ, K < k ∧ f k < t ∧ ∀ m < k, m ≤ K ∨ f k < f m := by
        intro K t ht
        classical
        have hex : ∃ k : ℕ, K < k ∧ f k < t := hex_small K t ht
        refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m hm ↦ ?_⟩
        by_cases hmK : m ≤ K
        · exact Or.inl hmK
        · refine Or.inr ?_
          have hm_gt : K < m := Nat.lt_of_not_ge hmK
          have hnot : ¬ (K < m ∧ f m < t) := Nat.find_min hex hm
          have hfm_ge : t ≤ f m := le_of_not_gt fun hlt ↦ hnot ⟨hm_gt, hlt⟩
          exact (Nat.find_spec hex).2.trans_le hfm_ge
      choose next_idx hnext_gt hnext_lt hnext_min using hstep_sub
      let n : ℕ → ℕ := Nat.rec 0 fun j prev ↦
        next_idx prev (min (f prev / 2) ((1 / 2 : ℝ) ^ (j + 1)))
          (lt_min (half_pos (hf_pos prev)) (by positivity))
      have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ hnext_gt _ _ _
      have hn_decay : ∀ j : ℕ, j ≠ 0 → f (n j) < (1 / 2 : ℝ) ^ j := fun j hj ↦ by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        exact (hnext_lt _ _ _).trans_le (min_le_right _ _)
      have hn_step_halve : ∀ j : ℕ, f (n (j + 1)) < f (n j) / 2 := fun j ↦
        (hnext_lt _ _ _).trans_le (min_le_left _ _)
      have hn_min : ∀ j : ℕ, ∀ m < n j, f (n j) < f m := by
        intro j
        induction j with
        | zero =>
          intro m hm
          exact False.elim (Nat.not_lt_zero m hm)
        | succ j ih =>
          intro m hm
          rcases hnext_min (n j) (min (f (n j) / 2) ((1 / 2 : ℝ) ^ (j + 1)))
            (lt_min (half_pos (hf_pos (n j))) (by positivity)) m hm with hm_le | hlt
          · have hstep1 : f (n (j + 1)) < f (n j) :=
              (hn_step_halve j).trans (half_lt_self (hf_pos (n j)))
            rcases eq_or_lt_of_le hm_le with rfl | hm_lt
            · exact hstep1
            · exact hstep1.trans (ih m hm_lt)
          · exact hlt
      have hnorm_bdd : ∀ j : ℕ, ‖u (n j)‖ ^ p ∈ Metric.closedBall (0 : ℝ) (R ^ p) := fun j ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hu_bdd (n j)) hp_pos.le
      obtain ⟨_, _, τ₁, hτ₁_mono, hτ₁_lim⟩ :=
        (isCompact_closedBall (0 : ℝ) (R ^ p)).tendsto_subseq hnorm_bdd
      set n₁ : ℕ → ℕ := n ∘ τ₁
      have hXStar_refl :
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) :=
        TauCeti.surjective_inclusionInDoubleDual_strongDual
          (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (E := X))
      have hJ_compact : IsCompact (closure (toWeakSpace ℝ (StrongDual ℝ X) ''
          Set.range (fun j ↦ NormedSpace.dualityMapP p (u (n₁ j))))) := by
        refine TauCeti.isCompact_closure_toWeakSpace_of_isBounded hXStar_refl ?_
        rw [Metric.isBounded_iff]
        refine ⟨2 * R ^ (p - 1), ?_⟩
        rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
        rw [dist_eq_norm]
        have h1 : ‖NormedSpace.dualityMapP p (u (n₁ j₁))‖ ≤ R ^ (p - 1) := by
          rw [NormedSpace.norm_dualityMapP hp]
          exact Real.rpow_le_rpow (norm_nonneg _) (hu_bdd (n₁ j₁)) (by linarith)
        have h2 : ‖NormedSpace.dualityMapP p (u (n₁ j₂))‖ ≤ R ^ (p - 1) := by
          rw [NormedSpace.norm_dualityMapP hp]
          exact Real.rpow_le_rpow (norm_nonneg _) (hu_bdd (n₁ j₂)) (by linarith)
        exact (norm_sub_le _ _).trans (by linarith)
      rw [TauCeti.isCompact_closure_toWeakSpace_iff] at hJ_compact
      obtain ⟨fLim, τ₂, hτ₂_mono, hτ₂_weak⟩ :=
        hJ_compact (fun j ↦ NormedSpace.dualityMapP p (u (n₁ j))) (fun j ↦ ⟨j, rfl⟩)
      set m : ℕ → ℕ := n₁ ∘ τ₂
      have hm_mono : StrictMono m := hn_mono.comp (hτ₁_mono.comp hτ₂_mono)
      have hm_norm_cauchy : CauchySeq (fun j ↦ ‖u (m j)‖ ^ p) :=
        (hτ₁_lim.comp hτ₂_mono.tendsto_atTop).cauchySeq
      have hm_J_cauchy : ∀ z : X,
          CauchySeq (fun j ↦ (NormedSpace.dualityMapP p (u (m j))) z) := by
        intro z
        have heval_lim : Tendsto (fun j ↦ (NormedSpace.dualityMapP p (u (m j))) z) atTop
            (𝓝 (fLim z)) :=
          ((WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ X)).flip
            (NormedSpace.inclusionInDoubleDual ℝ X z)).tendsto
              (toWeakSpace ℝ (StrongDual ℝ X) fLim)).comp hτ₂_weak
        exact heval_lim.cauchySeq
      have hI_bound : ∀ l k : ℕ, l ≤ k →
          ‖(NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
            (u (m k) - xDagger)‖ ≤
            q * (N : ℝ) ^ q * ∑ s ∈ Finset.Ico (m l) (m k), μ (s + 1) * totalObj q A y (u s) := by
        intro l k hlk
        have hml_le : m l ≤ m k := hm_mono.monotone hlk
        have htele :
            (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
              (u (m k) - xDagger) =
              ∑ s ∈ Finset.Ico (m l) (m k),
                (NormedSpace.dualityMapP p (u (s + 1)) - NormedSpace.dualityMapP p (u s))
                  (u (m k) - xDagger) := by
          have hsum_clm : ∀ a b : ℕ, a ≤ b →
              NormedSpace.dualityMapP p (u b) - NormedSpace.dualityMapP p (u a) =
                ∑ s ∈ Finset.Ico a b,
                  (NormedSpace.dualityMapP p (u (s + 1)) - NormedSpace.dualityMapP p (u s)) := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ b hab ih =>
              rw [Finset.sum_Ico_succ_top hab, ← ih]
              abel
          rw [hsum_clm (m l) (m k) hml_le, sum_apply]
        rw [htele, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [Finset.mem_Ico] at hs
        have hstep_J :
            NormedSpace.dualityMapP p (u (s + 1)) - NormedSpace.dualityMapP p (u s) =
              -(μ (s + 1) • stochGrad jY A y (ι (s + 1)) (u s)) := by
          rw [hrec s, sgdStep_def, dualityMapP_dualInvMap hp]
          abel
        rw [hstep_J, neg_apply, abs_neg, smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (hμ_nonneg (s + 1))]
        have hsg_eval :
            |stochGrad jY A y (ι (s + 1)) (u s) (u (m k) - xDagger)| ≤
              q * (N : ℝ) ^ q * totalObj q A y (u s) := by
          rw [stochGrad_def, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp,
            Function.comp_apply, map_sub, hxDagger_sol (ι (s + 1))]
          change |jY (A (ι (s + 1)) (u s) - y (ι (s + 1)))
            (A (ι (s + 1)) (u (m k)) - y (ι (s + 1)))| ≤ q * (N : ℝ) ^ q * totalObj q A y (u s)
          rw [← Real.norm_eq_abs]
          have hcs1 :
              ‖jY (A (ι (s + 1)) (u s) - y (ι (s + 1)))
                (A (ι (s + 1)) (u (m k)) - y (ι (s + 1)))‖ ≤
                ‖jY (A (ι (s + 1)) (u s) - y (ι (s + 1)))‖ *
                  ‖A (ι (s + 1)) (u (m k)) - y (ι (s + 1))‖ :=
            (jY _).le_opNorm _
          have hjY_norm :
              ‖jY (A (ι (s + 1)) (u s) - y (ι (s + 1)))‖ =
                ‖A (ι (s + 1)) (u s) - y (ι (s + 1))‖ ^ (q - 1) :=
            ((NormedSpace.mem_dualitySetP_iff_of_one_lt hq).mp (hjY _)).2
          rw [hjY_norm] at hcs1
          have hterm1 : ‖A (ι (s + 1)) (u s) - y (ι (s + 1))‖ ≤ f s :=
            Finset.single_le_sum (f := fun i : Fin N ↦ ‖A i (u s) - y i‖)
              (fun i _ ↦ norm_nonneg _) (Finset.mem_univ (ι (s + 1)))
          have hterm2 : ‖A (ι (s + 1)) (u (m k)) - y (ι (s + 1))‖ ≤ f (m k) :=
            Finset.single_le_sum (f := fun i : Fin N ↦ ‖A i (u (m k)) - y i‖)
              (fun i _ ↦ norm_nonneg _) (Finset.mem_univ (ι (s + 1)))
          have hfm_le : f (m k) ≤ f s := (hn_min (τ₁ (τ₂ k)) s hs.2).le
          have hpow_q1 : ‖A (ι (s + 1)) (u s) - y (ι (s + 1))‖ ^ (q - 1) ≤ f s ^ (q - 1) :=
            Real.rpow_le_rpow (norm_nonneg _) hterm1 (by linarith)
          have hprod_le : f s ^ (q - 1) * f (m k) ≤ f s ^ q := by
            have h1 := mul_le_mul_of_nonneg_left hfm_le
              (Real.rpow_nonneg (hf_pos s).le (q - 1))
            have h2 : f s ^ (q - 1) * f s = f s ^ q := by
              rw [← Real.rpow_add_one (hf_pos s).ne', sub_add_cancel]
            exact h1.trans_eq h2
          calc
            ‖jY (A (ι (s + 1)) (u s) - y (ι (s + 1)))
                (A (ι (s + 1)) (u (m k)) - y (ι (s + 1)))‖
              ≤ ‖A (ι (s + 1)) (u s) - y (ι (s + 1))‖ ^ (q - 1) *
                  ‖A (ι (s + 1)) (u (m k)) - y (ι (s + 1))‖ := hcs1
            _ ≤ f s ^ (q - 1) * f (m k) :=
                mul_le_mul hpow_q1 hterm2 (norm_nonneg _) (Real.rpow_nonneg (hf_pos s).le (q - 1))
            _ ≤ f s ^ q := hprod_le
            _ ≤ q * (N : ℝ) ^ q * totalObj q A y (u s) := sum_norm_le_of_totalObj hq A y (u s)
        exact (mul_le_mul_of_nonneg_left hsg_eval (hμ_nonneg (s + 1))).trans_eq (by ring)
      have hm_cauchy : CauchySeq (fun j ↦ u (m j)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        set δ : ℝ := C / p * ε ^ p
        have hδ_pos : 0 < δ := by positivity
        have hp_inv_nonneg : 0 ≤ (p - 1) / p := by
          have : 0 ≤ p - 1 := by linarith
          positivity
        rw [Metric.cauchySeq_iff] at hm_norm_cauchy
        obtain ⟨J₁, hJ₁⟩ := hm_norm_cauchy (δ / 3) (by positivity)
        have hxD_cauchy := hm_J_cauchy xDagger
        rw [Metric.cauchySeq_iff] at hxD_cauchy
        obtain ⟨J₂, hJ₂⟩ := hxD_cauchy (δ / 3) (by positivity)
        obtain ⟨s₀, hs₀⟩ := Metric.cauchySeq_iff.mp (summable_iff_cauchySeq_finset.mp hsum_obj)
          (δ / (3 * (q * (N : ℝ) ^ q))) (by positivity)
        set S_tail : ℕ := s₀.sup id + 1
        set J : ℕ := max (max J₁ J₂) S_tail
        refine ⟨J, fun l hl k hk ↦ ?_⟩
        rw [dist_eq_norm]
        wlog hlk : l ≤ k generalizing l k
        · rw [norm_sub_rev]
          exact this k hk l hl (le_of_not_ge hlk)
        have hJ₁_l : J₁ ≤ l := (le_max_left J₁ J₂ |>.trans (le_max_left _ _)).trans hl
        have hJ₁_k : J₁ ≤ k := (le_max_left J₁ J₂ |>.trans (le_max_left _ _)).trans hk
        have hJ₂_l : J₂ ≤ l := (le_max_right J₁ J₂ |>.trans (le_max_left _ _)).trans hl
        have hJ₂_k : J₂ ≤ k := (le_max_right J₁ J₂ |>.trans (le_max_left _ _)).trans hk
        have hS_l : S_tail ≤ m l := (le_max_right _ S_tail |>.trans hl).trans
          (hm_mono.id_le l)
        have hdirect :
            bregman p (u (m l)) (u (m k)) =
              (p - 1) / p * (‖u (m l)‖ ^ p - ‖u (m k)‖ ^ p) +
                (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
                  xDagger +
                (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
                  (u (m k) - xDagger) := by
          rw [bregman_eq_add_sub hp (u (m l)) (u (m k))]
          have hp_eq :
              (NormedSpace.dualityMapP p (u (m l))) (u (m k)) =
                (NormedSpace.dualityMapP p (u (m k))) (u (m k)) -
                  (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
                    xDagger -
                  (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
                    (u (m k) - xDagger) := by
            simp only [sub_apply, map_sub]
            ring
          rw [hp_eq, NormedSpace.dualityMapP_apply_self hp (u (m k))]
          have hp0 : p ≠ 0 := by linarith
          have hdiv : (p - 1) / p * ‖u (m l)‖ ^ p + ‖u (m k)‖ ^ p / p - ‖u (m k)‖ ^ p =
              (p - 1) / p * (‖u (m l)‖ ^ p - ‖u (m k)‖ ^ p) := by
            field_simp
            ring
          linarith
        have ht1 : (p - 1) / p * (‖u (m l)‖ ^ p - ‖u (m k)‖ ^ p) ≤ δ / 3 := by
          have hp_le_one : (p - 1) / p ≤ 1 := by
            rw [div_le_one hp_pos]
            linarith
          have habs : |‖u (m l)‖ ^ p - ‖u (m k)‖ ^ p| < δ / 3 := by
            simpa [Real.dist_eq] using hJ₁ l hJ₁_l k hJ₁_k
          calc
            (p - 1) / p * (‖u (m l)‖ ^ p - ‖u (m k)‖ ^ p)
              ≤ (p - 1) / p * |‖u (m l)‖ ^ p - ‖u (m k)‖ ^ p| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hp_inv_nonneg
            _ ≤ 1 * (δ / 3) := mul_le_mul hp_le_one habs.le (abs_nonneg _) zero_le_one
            _ = δ / 3 := one_mul _
        have ht2 :
            (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l))) xDagger ≤
              δ / 3 := by
          rw [sub_apply]
          have habs : |(NormedSpace.dualityMapP p (u (m k))) xDagger -
              (NormedSpace.dualityMapP p (u (m l))) xDagger| < δ / 3 := by
            simpa [Real.dist_eq] using hJ₂ k hJ₂_k l hJ₂_l
          exact (le_abs_self _).trans habs.le
        have ht3 :
            (NormedSpace.dualityMapP p (u (m k)) - NormedSpace.dualityMapP p (u (m l)))
              (u (m k) - xDagger) < δ / 3 := by
          refine (le_abs_self _).trans_lt ?_
          rw [← Real.norm_eq_abs]
          refine (hI_bound l k hlk).trans_lt ?_
          have hsum_ico :
              ∑ s ∈ Finset.Ico (m l) (m k), μ (s + 1) * totalObj q A y (u s) <
                δ / (3 * (q * (N : ℝ) ^ q)) := by
            have hdisj : Disjoint s₀ (Finset.Ico (m l) (m k)) := by
              rw [Finset.disjoint_left]
              intro s hs0 hs_ico
              have hle_sup : s ≤ s₀.sup id := Finset.le_sup (f := id) hs0
              have hm_le : m l ≤ s := (Finset.mem_Ico.mp hs_ico).1
              omega
            have hspec := hs₀ (s₀ ∪ Finset.Ico (m l) (m k)) Finset.subset_union_left s₀ le_rfl
            rw [Finset.sum_union hdisj, Real.dist_eq, add_sub_cancel_left,
              abs_of_nonneg (Finset.sum_nonneg fun s _ ↦
                mul_nonneg (hμ_nonneg _) (totalObj_nonneg hq_pos.le A y (u s)))] at hspec
            exact hspec
          have hcq_pos : 0 < q * (N : ℝ) ^ q := by positivity
          calc
            q * (N : ℝ) ^ q * ∑ s ∈ Finset.Ico (m l) (m k), μ (s + 1) * totalObj q A y (u s)
              < q * (N : ℝ) ^ q * (δ / (3 * (q * (N : ℝ) ^ q))) :=
                mul_lt_mul_of_pos_left hsum_ico hcq_pos
            _ = δ / 3 := by
                field_simp
        have hbreg_lt : bregman p (u (m l)) (u (m k)) < δ := by linarith
        have hlow := bregman_lower_bound hp hC (u (m l)) (u (m k))
        rw [norm_sub_rev]
        have hpow_lt : C / p * ‖u (m k) - u (m l)‖ ^ p < C / p * ε ^ p :=
          hlow.trans_lt (hbreg_lt.trans_eq rfl)
        have hnorm_pow_lt : ‖u (m k) - u (m l)‖ ^ p < ε ^ p :=
          (mul_lt_mul_iff_right₀ (by positivity : 0 < C / p)).mp hpow_lt
        exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp_pos).mp hnorm_pow_lt
      obtain ⟨xHat, hxHat_lim⟩ := cauchySeq_tendsto_of_complete hm_cauchy
      have hxHat_sol : ∀ i : Fin N, A i xHat = y i := by
        intro i
        have hAi_lim : Tendsto (fun j ↦ ‖A i (u (m j)) - y i‖) atTop (𝓝 ‖A i xHat - y i‖) :=
          ((A i).continuous.sub continuous_const).norm.tendsto xHat |>.comp hxHat_lim
        have hAi_le : ∀ j : ℕ, 1 ≤ j → ‖A i (u (m j)) - y i‖ ≤ (1 / 2 : ℝ) ^ j := by
          intro j hj
          have hmem : τ₁ (τ₂ j) ≠ 0 := by
            have hle : j ≤ τ₁ (τ₂ j) := (hτ₁_mono.comp hτ₂_mono).id_le j
            omega
          have h1 : ‖A i (u (m j)) - y i‖ ≤ f (m j) :=
            Finset.single_le_sum (f := fun l : Fin N ↦ ‖A l (u (m j)) - y l‖)
              (fun l _ ↦ norm_nonneg _) (Finset.mem_univ i)
          have h2 : (1 / 2 : ℝ) ^ (τ₁ (τ₂ j)) ≤ (1 / 2 : ℝ) ^ j :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) ((hτ₁_mono.comp hτ₂_mono).id_le j)
          exact h1.trans ((hn_decay _ hmem).le.trans h2)
        have hpow_lim : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hnorm_zero : ‖A i xHat - y i‖ = 0 := by
          refine le_antisymm ?_ (norm_nonneg _)
          exact le_of_tendsto_of_tendsto hAi_lim hpow_lim
            (eventually_atTop.mpr ⟨1, hAi_le⟩)
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
      exact ⟨xHat, hxHat_sol, hconverge_from_subseq xHat hxHat_sol m hm_mono hxHat_lim⟩
  refine ⟨hex_sol, fun hu₀_range ↦ ?_⟩
  obtain ⟨xHat, hxHat_sol, hbreg_lim, hu_lim⟩ := hex_sol
  have hu_range : ∀ k : ℕ, NormedSpace.dualityMapP p (u k) ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) := by
    set R_sub : Submodule ℝ (StrongDual ℝ X) :=
      (ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range
    set S : Submodule ℝ (StrongDual ℝ X) := R_sub.topologicalClosure
    intro k
    change NormedSpace.dualityMapP p (u k) ∈ S
    induction k with
    | zero => exact hu₀_range
    | succ k ih =>
      rw [hrec k, sgdStep_def, dualityMapP_dualInvMap hp]
      refine S.sub_mem ih (S.smul_mem _ ((Submodule.le_topologicalClosure R_sub) ?_))
      set g : StrongDual ℝ Y := jY (A (ι (k + 1)) (u k) - y (ι (k + 1)))
      refine ⟨g.comp (PiLp.proj r (fun _ : Fin N ↦ Y) (ι (k + 1))), ?_⟩
      ext z
      rfl
  have hxHat_range : NormedSpace.dualityMapP p xHat ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) :=
    dualityMapP_mem_closure_of_tendsto hp _ hu_lim hu_range
  have hxHat_eq : xHat = xDagger := hmod_ker xHat hxHat_range hxHat_sol
  rw [hxHat_eq] at hbreg_lim hu_lim
  exact ⟨hbreg_lim, hu_lim⟩

end PathwiseConvergence

section AlmostSureAndL1Convergence

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace.IsSmoothNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Almost sure convergence of Banach space SGD** (`thm:as_lin_convergence`):
under `∑_{k=1}^∞ μ_k = ∞`, `∑_{k=1}^∞ μ_k^{p^*} < ∞` (`μ_k ≥ 0`), and Assumption `ass:space-basic`
(`Y` arbitrary with single-valued selection `jY` of `J_p^Y`):
1. `(x_k)` converges almost surely to a solution of `A x = y`, and
   `ℙ(lim_{k→∞} inf_{\tilde{x} ∈ X_{min}} ‖x_k - \tilde{x}‖ = 0) = 1`;
2. If `J_p^X(x_0) ∈ closure (range A^*)`, then `B_p(x_k, x†) → 0` and `x_k → x†` almost surely. -/
theorem as_convergence_kaczmarz [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p : ℝ} (hp : 1 < p) (hX : NormedSpace.IsPConvex X p)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : IsMinNormSolution (kaczmarzOp r A) (WithLp.toLp r y) xDagger)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_div : ¬ Summable (fun k ↦ μ (k + 1)))
    (hμ_qStar : Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent p))
    (x₀ : X) {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹) :
    (∀ᵐ ω ∂prob,
      ∃ xHat : X, (∀ i : Fin N, A i xHat = y i) ∧
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xHat)) ∧
    prob {ω : Ω |
      Tendsto (fun k ↦ sInf {d : ℝ | ∃ xTilde : X,
        (∀ i : Fin N, A i xTilde = y i) ∧ d = ‖sgdIterates p jY A y μ x₀ idx k ω - xTilde‖})
        atTop (𝓝 0)} = 1 ∧
    (NormedSpace.dualityMapP p x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) →
      ∀ᵐ ω ∂prob,
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xDagger)) := by
  have hp_pos : 0 < p := by linarith
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < qStar := hpq.symm.pos
  obtain ⟨⟨C, hC_pos, hC⟩, hG_ex⟩ := hX.exists_dual_bregman_constants hp
  obtain ⟨G, hG_pos, hG_raw⟩ := hG_ex hpq
  have hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) qStar G := hG_raw
  have hxDagger_sol : ∀ i : Fin N, A i xDagger = y i := fun i ↦ by
    simpa using congrArg (fun z ↦ z i) hxDagger.1
  have hexp : (p - 1) * qStar = p := by
    have hp0 : p ≠ 0 := by linarith
    have hq0 : qStar ≠ 0 := by linarith
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp0, hq0] at hconj
    linarith
  set stepFn : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x
  let V : ℕ → Ω → ℝ := fun k ω ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger
  set c₀ : ℝ := maxBlockNorm A ^ (qStar + p) * (p / C) * (G / qStar)
  have hc₀_nonneg : 0 ≤ c₀ :=
    mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg A) _) (div_nonneg hp_pos.le hC_pos.le))
      (div_nonneg hG_pos.le hq_pos.le)
  let β : ℕ → Ω → ℝ := fun k _ ↦ c₀ * μ (k + 1) ^ qStar
  let D : ℕ → Ω → ℝ := fun k ω ↦
    p * μ (k + 1) * totalObj p A y (sgdIterates p jY A y μ x₀ idx k ω)
  let ξ : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hV_adp : StronglyAdapted ℱ V := fun k ↦ by
    have hrew : V k = fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger := by
      ext ω
      dsimp only [V]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    exact stronglyMeasurable_comp_pathPrefix idx k
      (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
      (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger)
  have hβ_adp : StronglyAdapted ℱ β := fun _ ↦ stronglyMeasurable_const
  have hD_adp : StronglyAdapted ℱ D := fun k ↦ by
    have hrew : D k = fun ω ↦
        p * μ (k + 1) * totalObj p A y (pathEval stepFn x₀ k (pathPrefix idx k ω)) := by
      ext ω
      dsimp only [D]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    exact stronglyMeasurable_comp_pathPrefix idx k
      (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
      (fun σ ↦ p * μ (k + 1) * totalObj p A y (pathEval stepFn x₀ k σ))
  have hξ_adp : StronglyAdapted ℱ ξ := fun _ ↦ stronglyMeasurable_const
  have hV_int : ∀ k, Integrable (V k) prob := fun k ↦ by
    have hrew : V k = fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger := by
      ext ω
      dsimp only [V]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx k
      (fun σ ↦ ‖bregman p (pathEval stepFn x₀ k σ) xDagger‖)
    exact Integrable.of_bound
      ((stronglyMeasurable_comp_pathPrefix idx k
        (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
        (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger)).mono (ℱ.le k)).aestronglyMeasurable
      B (Eventually.of_forall hB)
  have hcond_le : ∀ k,
      prob[V (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ (1 + β k ω) * V k ω - D k ω + ξ k ω := by
    intro k
    let H : X → Fin N → ℝ := fun x j ↦
      bregman p x xDagger - μ (k + 1) * (stochGrad jY A y j x) (x - xDagger) +
        G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y j x‖ ^ qStar
    have hpwise : ∀ ω : Ω,
        V (k + 1) ω ≤ H (pathEval stepFn x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω) := by
      intro ω
      have hpath := congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω
      dsimp only [V, H]
      rw [← hpath]
      have hdesc := bregman_sgdStep_le hp hG jY A y (μ (k + 1)) (idx (k + 1) ω)
        (sgdIterates p jY A y μ x₀ idx k ω) xDagger
      rwa [abs_of_nonneg (hμ_nonneg (k + 1))] at hdesc
    have hH_int :
        Integrable (fun ω ↦ H (pathEval stepFn x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω))
          prob := by
      let H' : (Fin k → Fin N) × Fin N → ℝ := fun ⟨σ, j⟩ ↦ H (pathEval stepFn x₀ k σ) j
      obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx (k + 1)
        (fun σ ↦ ‖H (pathEval stepFn x₀ k fun m ↦ σ (Fin.castSucc m)) (σ ⟨k, Nat.lt_succ_self k⟩)‖)
      have hm1 : Measurable[ℱ (k + 1)] (pathPrefix idx k) :=
        measurable_pathPrefix idx k
          (fun m hm ↦ (h_adap m).mono (ℱ.mono (hm.trans (Nat.le_succ k))) le_rfl)
      have hm2 : Measurable[ℱ (k + 1)] (idx (k + 1)) := h_adap (k + 1)
      have hm_pair : Measurable (fun ω ↦ H' (pathPrefix idx k ω, idx (k + 1) ω)) :=
        (measurable_of_finite H').comp ((hm1.prodMk hm2).mono (ℱ.le (k + 1)) le_rfl)
      refine Integrable.of_bound hm_pair.stronglyMeasurable.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ ?_)
      have hBω := hB ω
      have hsub_eq :
          (fun m : Fin k ↦ pathPrefix idx (k + 1) ω (Fin.castSucc m)) = pathPrefix idx k ω := rfl
      have hlast_eq : pathPrefix idx (k + 1) ω ⟨k, Nat.lt_succ_self k⟩ = idx (k + 1) ω := rfl
      rwa [hsub_eq, hlast_eq] at hBω
    have hmono := MeasureTheory.condExp_mono (m := ℱ k) (hV_int (k + 1)) hH_int
      (Eventually.of_forall hpwise)
    have hce := condExp_comp_pathPrefix ℱ prob idx h_adap h_indep h_unif k
      (fun σ j ↦ H (pathEval stepFn x₀ k σ) j)
    filter_upwards [hmono, hce] with ω hω1 hω2
    refine hω1.trans (hω2.le.trans ?_)
    set xk : X := pathEval stepFn x₀ k (pathPrefix idx k ω)
    have hVxk : V k ω = bregman p xk xDagger := by
      dsimp only [V]
      rw [congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω]
    have hDxk : D k ω = p * μ (k + 1) * totalObj p A y xk := by
      dsimp only [D]
      rw [congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum1 : (∑ j : Fin N, bregman p xk xDagger) = (N : ℝ) * bregman p xk xDagger := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum2 : (∑ j : Fin N, μ (k + 1) * (stochGrad jY A y j xk) (xk - xDagger)) =
        (N : ℝ) * (p * μ (k + 1) * totalObj p A y xk) := by
      have hterm : ∀ j : Fin N, μ (k + 1) * (stochGrad jY A y j xk) (xk - xDagger) =
          p * μ (k + 1) * blockObj p A y j xk := fun j ↦ by
        rw [stochGrad_apply_sub hp hjY A y j xk xDagger (hxDagger_sol j)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [totalObj_def]
      field_simp
    have hsum3 : (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y j xk‖ ^ qStar) ≤
        (N : ℝ) *
          (p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar * totalObj p A y xk) := by
      have hterm : ∀ j : Fin N, ‖stochGrad jY A y j xk‖ ^ qStar ≤
          maxBlockNorm A ^ qStar * (p * blockObj p A y j xk) := fun j ↦ by
        have h1 := norm_stochGrad_le hp hjY A y j xk
        have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
        rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), hexp] at hpow
        have hblock : p * blockObj p A y j xk = ‖A j xk - y j‖ ^ p := by
          rw [blockObj_def, mul_div_cancel₀ _ hp_pos.ne']
        rwa [hblock]
      have hle_sum :
          (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y j xk‖ ^ qStar) ≤
          ∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
            (maxBlockNorm A ^ qStar * (p * blockObj p A y j xk)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j)
          (mul_nonneg (div_nonneg hG_pos.le hq_pos.le) (Real.rpow_nonneg (hμ_nonneg _) qStar))
      have hmul_sum :
          (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
            (maxBlockNorm A ^ qStar * (p * blockObj p A y j xk))) =
            p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar *
              ∑ j : Fin N, blockObj p A y j xk := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have htot_eq : ∑ j : Fin N, blockObj p A y j xk = (N : ℝ) * totalObj p A y xk := by
        rw [totalObj_def]
        field_simp
      rw [hmul_sum, htot_eq] at hle_sum
      linarith
    have havg : (N : ℝ)⁻¹ * ∑ j : Fin N, H xk j ≤
        bregman p xk xDagger - p * μ (k + 1) * totalObj p A y xk +
          p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar * totalObj p A y xk := by
      dsimp only [H]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, hsum2, mul_add, mul_sub]
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (bregman p xk xDagger), inv_mul_cancel₀ hN_pos.ne', one_mul,
        ← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (p * μ (k + 1) * totalObj p A y xk),
        inv_mul_cancel₀ hN_pos.ne', one_mul]
      have h3' := mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr hN_pos.le)
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) _, inv_mul_cancel₀ hN_pos.ne', one_mul] at h3'
      linarith
    have hobj_breg : totalObj p A y xk ≤ maxBlockNorm A ^ p / C * bregman p xk xDagger :=
      totalObj_le_bregman hp hC A y xk xDagger hxDagger_sol
    have hmax_pow : maxBlockNorm A ^ qStar * maxBlockNorm A ^ p = maxBlockNorm A ^ (qStar + p) := by
      rcases eq_or_lt_of_le (maxBlockNorm_nonneg A) with h0 | hpos
      · rw [← h0, Real.zero_rpow hq_pos.ne', zero_mul, Real.zero_rpow (by linarith)]
      · exact (Real.rpow_add hpos qStar p).symm
    have hrem :
        p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar * totalObj p A y xk ≤
          β k ω * bregman p xk xDagger := by
      dsimp only [β, c₀]
      have hpref_nn : 0 ≤ p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar :=
        mul_nonneg
          (mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (maxBlockNorm_nonneg A) _))
            (div_nonneg hG_pos.le hq_pos.le))
          (Real.rpow_nonneg (hμ_nonneg (k + 1)) _)
      calc
        p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar * totalObj p A y xk
          ≤ p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar *
              (maxBlockNorm A ^ p / C * bregman p xk xDagger) :=
            mul_le_mul_of_nonneg_left hobj_breg hpref_nn
        _ = ((maxBlockNorm A ^ qStar * maxBlockNorm A ^ p) * (p / C) * (G / qStar) *
              μ (k + 1) ^ qStar) * bregman p xk xDagger := by ring
        _ = (maxBlockNorm A ^ (qStar + p) * (p / C) * (G / qStar) * μ (k + 1) ^ qStar) *
              bregman p xk xDagger := by rw [hmax_pow]
    dsimp only [ξ]
    rw [hVxk, hDxk]
    linarith
  have hasm : MeasureTheory.IsAlmostSupermartingale V β D ξ ℱ prob :=
    MeasureTheory.isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int,
        fun k ↦ Eventually.of_forall fun ω ↦ bregman_nonneg hp _ _,
        fun k ↦ Eventually.of_forall fun ω ↦
          mul_nonneg hc₀_nonneg (Real.rpow_nonneg (hμ_nonneg _) _),
        fun k ↦ Eventually.of_forall fun ω ↦
          mul_nonneg (mul_nonneg hp_pos.le (hμ_nonneg _))
            (totalObj_nonneg (q := p) hp_pos.le A y _),
        fun k ↦ Eventually.of_forall fun _ ↦ le_rfl,
        hcond_le⟩
  have hβ_sum : ∀ᵐ ω ∂prob, Summable (fun k ↦ β k ω) :=
    Eventually.of_forall fun _ ↦ (hμ_qStar.const_smul c₀).congr fun k ↦ by
      simp [β, smul_eq_mul, mul_comm]
  have hξ_sum : ∀ᵐ ω ∂prob, Summable (fun k ↦ ξ k ω) :=
    Eventually.of_forall fun _ ↦ summable_zero
  obtain ⟨hD_sum_ae, hV_lim_ae⟩ := hasm.ae_summable_and_exists_tendsto hβ_sum hξ_sum
  have hae_path : ∀ᵐ ω ∂prob,
      (∃ xHat : X, (∀ i : Fin N, A i xHat = y i) ∧
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xHat)) ∧
      (NormedSpace.dualityMapP p x₀ ∈
        closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
          StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
            Set (StrongDual ℝ X)) →
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xDagger)) := by
    filter_upwards [hD_sum_ae, hV_lim_ae] with ω hD_sum ⟨v, _, hv⟩
    have hV_bdd :
        BddAbove (Set.range (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger)) :=
      hv.bddAbove_range
    have hobj_sum :
        Summable (fun k ↦ μ (k + 1) * totalObj p A y (sgdIterates p jY A y μ x₀ idx k ω)) := by
      have h1 : Summable (fun k ↦ p⁻¹ * (p * μ (k + 1) *
          totalObj p A y (sgdIterates p jY A y μ x₀ idx k ω))) := hD_sum.mul_left p⁻¹
      exact h1.congr fun k ↦ by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    exact pathwise_sgd_convergence r hp hp hX hjY A y xDagger hxDagger
      μ hμ_nonneg hμ_div hμ_qStar (fun k ↦ idx k ω) (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω)
      (fun _ ↦ rfl) hV_bdd hobj_sum
  refine ⟨hae_path.mono (fun _ h ↦ h.1), ?_, fun hx₀ ↦ hae_path.mono (fun _ h ↦ h.2 hx₀)⟩
  set S : Set Ω := {ω : Ω |
    Tendsto (fun k ↦ sInf {d : ℝ | ∃ xTilde : X,
      (∀ i : Fin N, A i xTilde = y i) ∧ d = ‖sgdIterates p jY A y μ x₀ idx k ω - xTilde‖})
      atTop (𝓝 0)}
  have hae_S : ∀ᵐ ω ∂prob, ω ∈ S := by
    filter_upwards [hae_path] with ω ⟨⟨xHat, hxHat_sol, _, hxHat_lim⟩, _⟩
    have hnorm_lim : Tendsto (fun k ↦ ‖sgdIterates p jY A y μ x₀ idx k ω - xHat‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hxHat_lim
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hnorm_lim
    · refine le_csInf ⟨‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖, ?_⟩ ?_
      · exact ⟨xDagger, hxDagger_sol, rfl⟩
      · intro d hd
        obtain ⟨_, _, rfl⟩ := hd
        exact norm_nonneg _
    · refine csInf_le ⟨0, ?_⟩ ⟨xHat, hxHat_sol, rfl⟩
      intro d hd
      obtain ⟨_, _, rfl⟩ := hd
      exact norm_nonneg _
  have hS_null : prob Sᶜ = 0 := ae_iff.mp hae_S
  refine le_antisymm prob_le_one ?_
  have huniv : prob Set.univ ≤ prob S + prob Sᶜ :=
    (measure_mono (fun ω _ ↦ em (ω ∈ S))).trans (measure_union_le S Sᶜ)
  rw [measure_univ, hS_null, add_zero] at huniv
  exact huniv

/-- **Polynomial step-size verification** (`SGD.tex:593-596`): for `μ_k = μ_0 k^{-β}` with
`μ_0 > 0`, `1 < p`, and `1 / p^* < β ≤ 1`, both `∑_{k=1}^∞ μ_k = ∞` and
`∑_{k=1}^∞ μ_k^{p^*} < ∞` hold. -/
theorem summable_polyStepsize {μ₀ β p : ℝ} (hμ₀ : 0 < μ₀) (hp : 1 < p)
    (hβ_low : 1 / Real.conjExponent p < β) (hβ_high : β ≤ 1) :
    ¬ Summable (fun k : ℕ ↦ μ₀ * ((k + 1 : ℕ) : ℝ) ^ (-β)) ∧
    Summable (fun k : ℕ ↦ (μ₀ * ((k + 1 : ℕ) : ℝ) ^ (-β)) ^ Real.conjExponent p) := by
  set qStar : ℝ := Real.conjExponent p
  have hq_pos : 0 < qStar := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hβ_pos : 0 < β := lt_trans (one_div_pos.mpr hq_pos) hβ_low
  refine ⟨?_, ?_⟩
  · intro hsum
    have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-β)) :=
      (hsum.const_smul μ₀⁻¹).congr fun k ↦ by
        rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hμ₀.ne', one_mul]
    have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ β)⁻¹) := by
      have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-β)) := h1
      rw [← summable_nat_add_iff 1]
      exact hshift.congr fun k ↦ by
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    rw [Real.summable_nat_rpow_inv] at h2
    linarith
  · have hqβ : 1 < qStar * β := by
      rw [one_div] at hβ_low
      calc
        1 = qStar * qStar⁻¹ := (mul_inv_cancel₀ hq_pos.ne').symm
        _ < qStar * β := mul_lt_mul_of_pos_left hβ_low hq_pos
    have hbase : Summable (fun k : ℕ ↦ (((k : ℝ) ^ (qStar * β))⁻¹)) :=
      Real.summable_nat_rpow_inv.mpr hqβ
    have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(qStar * β))) := by
      have h := (summable_nat_add_iff 1).mpr hbase
      exact h.congr fun k ↦ by
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    have heq : (fun k : ℕ ↦ (μ₀ * ((k + 1 : ℕ) : ℝ) ^ (-β)) ^ qStar) =
        fun k : ℕ ↦ μ₀ ^ qStar * ((k + 1 : ℕ) : ℝ) ^ (-(qStar * β)) := by
      ext k
      rw [Real.mul_rpow hμ₀.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), neg_mul, mul_comm β qStar]
    rw [heq]
    exact (hshift.const_smul (μ₀ ^ qStar)).congr fun k ↦ by rw [smul_eq_mul]

/-- **`L^1` convergence of Banach space SGD** (`thm:L1_lin_convergence`):
under the conditions of `as_convergence_kaczmarz` with `J_p^X(x_0) ∈ closure (range A^*)` and
`L_max^{p^*} (G_{p^*} / p^*) μ_{k+1}^{p^* - 1} ≤ 1` for all `k`:
1. `lim_{k→∞} 𝔼[B_p(x_k, x†)] = 0`;
2. For all `1 ≤ s ≤ p`, `lim_{k→∞} 𝔼[‖x_k - x†‖^s] = 0`;
3. If `X` is additionally uniformly smooth, `lim_{k→∞} 𝔼[‖J_p^X(x_k) - J_p^X(x†)‖^{p^*}] = 0`. -/
theorem L1_convergence_kaczmarz [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p G : ℝ} (hp : 1 < p)
    (hX : NormedSpace.IsPConvex X p)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : IsMinNormSolution (kaczmarzOp r A) (WithLp.toLp r y) xDagger)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_div : ¬ Summable (fun k ↦ μ (k + 1)))
    (hμ_qStar : Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent p))
    (hμ_bound : ∀ k, maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
      μ (k + 1) ^ (Real.conjExponent p - 1) ≤ 1)
    (x₀ : X)
    (hx₀ : NormedSpace.dualityMapP p x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹) :
    Tendsto (fun k ↦ ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob)
      atTop (𝓝 0) ∧
    (∀ s : ℝ, 1 ≤ s → s ≤ p →
      Tendsto (fun k ↦ ∫ ω, ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ s ∂prob)
        atTop (𝓝 0)) ∧
    (NormedSpace.IsUniformlySmooth X →
      Tendsto (fun k ↦
        ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) -
          NormedSpace.dualityMapP p xDagger‖ ^ Real.conjExponent p ∂prob)
        atTop (𝓝 0)) := by
  have hxDagger_sol : ∀ i : Fin N, A i xDagger = y i := fun i ↦ by
    simpa using congrArg (fun z ↦ z i) hxDagger.1
  have hp_pos : 0 < p := by linarith
  obtain ⟨⟨C, hC_pos, hC⟩, _⟩ := hX.exists_dual_bregman_constants hp
  have hG_pos : 0 < G := hG.1
  set qStar : ℝ := Real.conjExponent p
  have hq_pos : 0 < qStar := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hae := (as_convergence_kaczmarz r hp hX hjY A y xDagger hxDagger μ
    hμ_nonneg hμ_div hμ_qStar x₀ ℱ prob idx h_adap h_indep h_unif).2.2 hx₀
  set stepFn : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x
  have hmeas_fn : ∀ (φ : X → ℝ) (k : ℕ),
      AEStronglyMeasurable (fun ω ↦ φ (sgdIterates p jY A y μ x₀ idx k ω)) prob := fun φ k ↦ by
    have hrew : (fun ω ↦ φ (sgdIterates p jY A y μ x₀ idx k ω)) =
        fun ω ↦ φ (pathEval stepFn x₀ k (pathPrefix idx k ω)) := by
      ext ω
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    exact ((stronglyMeasurable_comp_pathPrefix idx k
      (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
      (fun σ ↦ φ (pathEval stepFn x₀ k σ))).mono (ℱ.le k)).aestronglyMeasurable
  have hbreg_le : ∀ k : ℕ, ∀ ω : Ω,
      bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ≤ bregman p x₀ xDagger :=
    bregman_sgdIterates_le_initial hp hG hjY A y xDagger hxDagger_sol μ hμ_nonneg hμ_bound x₀ idx
  have hL1_breg :
      Tendsto (fun k ↦ ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob)
        atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ bregman p x₀ xDagger)
      (hmeas_fn (fun x ↦ bregman p x xDagger))
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (bregman_nonneg hp _ _)]
        exact hbreg_le k ω)
      (hae.mono fun _ h ↦ h.1)
    simpa only [integral_zero] using hdom
  have hL1_norm : ∀ s : ℝ, 1 ≤ s → s ≤ p →
      Tendsto (fun k ↦ ∫ ω, ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ s ∂prob)
        atTop (𝓝 0) := by
    intro s hs1 hsp
    have hs_pos : 0 < s := by linarith
    set M_s : ℝ := (p / C * bregman p x₀ xDagger) ^ (s / p)
    have hbound : ∀ k : ℕ, ∀ ω : Ω,
        ‖‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ s‖ ≤ M_s := by
      intro k ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
      have hlow := bregman_lower_bound hp hC (sgdIterates p jY A y μ x₀ idx k ω) xDagger
      rw [← neg_sub (sgdIterates p jY A y μ x₀ idx k ω) xDagger, norm_neg] at hlow
      have hnp :
          ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ p ≤ p / C * bregman p x₀ xDagger := by
        calc
          ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ p
            = p / C * (C / p * ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ p) := by
              field_simp
          _ ≤ p / C * bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
          _ ≤ p / C * bregman p x₀ xDagger :=
              mul_le_mul_of_nonneg_left (hbreg_le k ω) (by positivity)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hnp
        (by positivity : 0 ≤ s / p)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ s hp_pos.ne'] at hpow
    have hae_s : ∀ᵐ ω ∂prob,
        Tendsto (fun k ↦ ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ s) atTop (𝓝 0) := by
      filter_upwards [hae] with ω ⟨_, hω⟩
      have hlim : Tendsto (fun k ↦ ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ ^ s) atTop
          (𝓝 (‖xDagger - xDagger‖ ^ s)) :=
        ((continuous_norm.tendsto _).comp (hω.sub tendsto_const_nhds)).rpow_const
          (Or.inr hs_pos.le)
      simpa [sub_self, Real.zero_rpow hs_pos.ne'] using hlim
    have hdom := tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ M_s)
      (hmeas_fn (fun x ↦ ‖x - xDagger‖ ^ s))
      (integrable_const _)
      (fun k ↦ Eventually.of_forall (hbound k))
      hae_s
    simpa only [integral_zero] using hdom
  refine ⟨hL1_breg, hL1_norm, fun hX_usmooth ↦ ?_⟩
  set R : ℝ :=
    ((2 * (p / (p - 1))) ^ p * max (‖xDagger‖ ^ p) (bregman p x₀ xDagger)) ^ ((1 : ℝ) / p)
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hu_bdd : ∀ k : ℕ, ∀ ω : Ω, ‖sgdIterates p jY A y μ x₀ idx k ω‖ ≤ R := by
    intro k ω
    have hcoer := bregman_coercivity hp (hbreg_le k ω)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hcoer
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  set M_J : ℝ := (R ^ (p - 1) + ‖xDagger‖ ^ (p - 1)) ^ qStar
  have hbound_J : ∀ k : ℕ, ∀ ω : Ω,
      ‖‖NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) -
        NormedSpace.dualityMapP p xDagger‖ ^ qStar‖ ≤ M_J := by
    intro k ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) qStar)]
    have htri : ‖NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) -
        NormedSpace.dualityMapP p xDagger‖ ≤ R ^ (p - 1) + ‖xDagger‖ ^ (p - 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [NormedSpace.norm_dualityMapP hp, NormedSpace.norm_dualityMapP hp]
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hu_bdd k ω) (by linarith)) le_rfl
    exact Real.rpow_le_rpow (norm_nonneg _) htri hq_pos.le
  have hae_J : ∀ᵐ ω ∂prob,
      Tendsto (fun k ↦ ‖NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) -
        NormedSpace.dualityMapP p xDagger‖ ^ qStar) atTop (𝓝 0) := by
    filter_upwards [hae] with ω ⟨_, hω⟩
    have hJ_cont : Continuous (NormedSpace.dualityMapP (E := X) p) :=
      continuous_dualityMapP (X := X) hp
    have hlim :
        Tendsto (fun k ↦ ‖NormedSpace.dualityMapP p (sgdIterates p jY A y μ x₀ idx k ω) -
          NormedSpace.dualityMapP p xDagger‖ ^ qStar) atTop
          (𝓝 (‖NormedSpace.dualityMapP p xDagger - NormedSpace.dualityMapP p xDagger‖ ^ qStar)) :=
      (((hJ_cont.tendsto xDagger).comp hω).sub tendsto_const_nhds).norm.rpow_const
        (Or.inr hq_pos.le)
    simpa [sub_self, Real.zero_rpow hq_pos.ne'] using hlim
  have hdom := tendsto_integral_of_dominated_convergence
    (fun _ : Ω ↦ M_J)
    (hmeas_fn (fun x ↦ ‖NormedSpace.dualityMapP p x - NormedSpace.dualityMapP p xDagger‖ ^ qStar))
    (integrable_const _)
    (fun k ↦ Eventually.of_forall (hbound_J k))
    hae_J
  simpa only [integral_zero] using hdom

end AlmostSureAndL1Convergence

end Papers.arxiv_2302_05197
