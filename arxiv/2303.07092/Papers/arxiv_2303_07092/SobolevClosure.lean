/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.SobolevSpace

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Instances.ENNReal

/-!
# $\mathcal{D}_0$ Closure Characterization, Lower Semicontinuity, and Bounded-Degree Subsets

Formalizes Sections 3.4–3.6 of *Harris' criterion and Hardy inequalities on graphs*
(`arXiv:2303.07092`): the space $\mathcal{D}_0$ and the characterization
$H_0^{1,p}(X, m) = \mathcal{D}_0 \cap \ell^p(X, m)$ (Proposition 3.4), pointwise lower
semicontinuity of the restricted energy $\mathcal{Q}_0$ via reflexivity and Mazur's lemma
(Proposition 3.5), and the $p$-energy bound on sets where $\deg / m$ is bounded (Lemma 3.6).

## Main declarations

* `Papers.arxiv_2303_07092.InD0`, `inD0_def`, `inH01p_iff_inD0_and_memEllP` (Proposition 3.4).
* `Papers.arxiv_2303_07092.pEnergyZeroENN`, `pEnergyZeroENN_def`,
  `pEnergyZeroENN_le_liminf`, `inD0_of_bounded_liminf` (Proposition 3.5).
* `Papers.arxiv_2303_07092.pEnergyENN_indicator_le_of_deg_div_le`,
  `pEnergy_indicator_le_of_deg_div_le`, `inH01p_of_support_subset_deg_div_bdd` (Lemma 3.6).

## Source correspondence

* Section 3 (lines 589–693): Proposition 3.4,
  Proposition 3.5,
  Lemma 3.6.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

open scoped H1p

private lemma exists_convex_comb_tendsto_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {u : ℕ → E} {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (x : E) (σ : ℕ → ℕ) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      StrictMono σ ∧ (∀ N i, i ∈ s N → 0 ≤ w N i) ∧ (∀ N, (∑ i ∈ s N, w N i) = 1) ∧
        Tendsto (fun N ↦ ∑ i ∈ s N, w N i • u (σ (N + i))) atTop (𝓝 x) := by
  have hmem : ∀ n, u n ∈ Metric.closedBall (0 : E) R := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR n
  have hcomp : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 R
  have hcomp_cl : IsCompact (closure (toWeakSpace ℝ E '' Metric.closedBall (0 : E) R)) := by
    rw [hcomp.isClosed.closure_eq]
    exact hcomp
  obtain ⟨x, σ, hσ, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_cl hmem
  obtain ⟨s, w, hw_nonneg, hw_sum, hconv⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak
  exact ⟨x, σ, s, w, hσ, hw_nonneg, hw_sum, hconv⟩

private lemma tendsto_pointwise_convex_comb {X : Type*} {fSeq : ℕ → X → ℝ} {f : X → ℝ}
    (hf : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x))) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (hw_nonneg : ∀ N i, i ∈ s N → 0 ≤ w N i)
    (hw_sum : ∀ N, (∑ i ∈ s N, w N i) = 1) (x : X) :
    Tendsto (fun N ↦ ∑ i ∈ s N, w N i * fSeq (σ (N + i)) x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK := Metric.tendsto_nhds.mp (hf x) ε hε
  rw [eventually_atTop] at hK ⊢
  obtain ⟨M, hM⟩ := hK
  refine ⟨M, fun N hN ↦ ?_⟩
  have hsub : |∑ i ∈ s N, w N i * fSeq (σ (N + i)) x - f x| =
      |∑ i ∈ s N, w N i * (fSeq (σ (N + i)) x - f x)| := by
    congr 1
    calc (∑ i ∈ s N, w N i * fSeq (σ (N + i)) x) - f x
        = (∑ i ∈ s N, w N i * fSeq (σ (N + i)) x) - (∑ i ∈ s N, w N i) * f x := by
          rw [hw_sum N, one_mul]
      _ = ∑ i ∈ s N, w N i * (fSeq (σ (N + i)) x - f x) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Real.dist_eq, hsub]
  have hle : |∑ i ∈ s N, w N i * (fSeq (σ (N + i)) x - f x)| ≤
      ∑ i ∈ s N, w N i * |fSeq (σ (N + i)) x - f x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw_nonneg N i hi)]
  by_cases hne : (s N).Nonempty
  · have hlt : ∑ i ∈ s N, w N i * |fSeq (σ (N + i)) x - f x| < ∑ i ∈ s N, w N i * ε := by
      have hterm_le : ∀ i ∈ s N, w N i * |fSeq (σ (N + i)) x - f x| ≤ w N i * ε := fun i hi ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg N i hi)
        have hidx : M ≤ σ (N + i) := le_trans hN (le_trans (Nat.le_add_right N i) (hσ.id_le _))
        simpa only [Real.dist_eq] using (hM (σ (N + i)) hidx).le
      have hpos_i : ∃ i ∈ s N, 0 < w N i := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ i ∈ s N, w N i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnone i hi) (hw_nonneg N i hi)
        linarith [hw_sum N]
      obtain ⟨i₀, hi₀, hwi₀⟩ := hpos_i
      refine Finset.sum_lt_sum hterm_le ⟨i₀, hi₀, ?_⟩
      refine mul_lt_mul_of_pos_left ?_ hwi₀
      have hidx : M ≤ σ (N + i₀) := le_trans hN (le_trans (Nat.le_add_right N i₀) (hσ.id_le _))
      simpa only [Real.dist_eq] using hM (σ (N + i₀)) hidx
    calc |∑ i ∈ s N, w N i * (fSeq (σ (N + i)) x - f x)|
        ≤ ∑ i ∈ s N, w N i * |fSeq (σ (N + i)) x - f x| := hle
      _ < ∑ i ∈ s N, w N i * ε := hlt
      _ = (∑ i ∈ s N, w N i) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [hw_sum N, one_mul]
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : (∑ i ∈ s N, w N i) = 0 := by simp [hne]
    linarith [hw_sum N]

private lemma pEnergy_rpow_max_le {X : Type*} (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    {f g : X → ℝ} (hf : HasFiniteEnergy G p f) (hg : HasFiniteEnergy G p g) :
    pEnergy G p (fun x ↦ max (f x) (g x)) ^ (1 / p) ≤
      pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have heq : (fun x ↦ max (f x) (g x)) = -fun x ↦ min (-f x) (-g x) := by
    ext x
    simp [min_neg_neg]
  have hneg : ∀ u : X → ℝ, pEnergy G p (-u) = pEnergy G p u := fun u ↦ by
    simp only [pEnergy_def, pEnergyENN_def]
    congr 2
    refine tsum_congr fun xy ↦ ?_
    simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  rw [heq, hneg]
  have h1 := pEnergy_inf_rpow_le G hp (hasFiniteEnergy_neg G hp0 hf) (hasFiniteEnergy_neg G hp0 hg)
  dsimp only [Pi.neg_apply] at h1
  simpa only [hneg] using h1

private lemma pEnergy_rpow_triang_add {X : Type*} (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    {f g : X → ℝ} (hf : HasFiniteEnergy G p f) (hg : HasFiniteEnergy G p g) :
    pEnergy G p (f + g) ^ (1 / p) ≤ pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hadd := hasFiniteEnergy_add G hp hf hg
  have hmem_f := (memLp_edgeEmbedFun_iff G hp0 f).mpr hf
  have hmem_g := (memLp_edgeEmbedFun_iff G hp0 g).mpr hg
  have hmem_add := (memLp_edgeEmbedFun_iff G hp0 (f + g)).mpr hadd
  let toE := fun (u : X → ℝ) (hu : HasFiniteEnergy G p u) ↦
    ((memLp_edgeEmbedFun_iff G hp0 u).mpr hu).toLp (edgeEmbedFun G u)
  have hnorm : ∀ (u : X → ℝ) (hu : HasFiniteEnergy G p u),
      ‖toE u hu‖ = pEnergy G p u ^ (1 / p) := fun u hu ↦ by
    rw [Lp.norm_toLp, eLpNorm_edgeEmbedFun G hp0 u, ← ENNReal.toReal_rpow, pEnergy_def]
  have heq : toE (f + g) hadd = toE f hf + toE g hg := by
    dsimp only [toE]
    rw [← MemLp.toLp_add hmem_f hmem_g]
    refine (MemLp.toLp_eq_toLp_iff hmem_add (hmem_f.add hmem_g)).mpr
      (Filter.Eventually.of_forall fun e ↦ ?_)
    simp only [Pi.add_apply, edgeEmbedFun_def]
    ring
  calc pEnergy G p (f + g) ^ (1 / p)
      = ‖toE (f + g) hadd‖ := (hnorm _ hadd).symm
    _ = ‖toE f hf + toE g hg‖ := by rw [heq]
    _ ≤ ‖toE f hf‖ + ‖toE g hg‖ := norm_add_le _ _
    _ = pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by rw [hnorm _ hf, hnorm _ hg]

private lemma pEnergy_rpow_triang_sub {X : Type*} (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    {f g : X → ℝ} (hf : HasFiniteEnergy G p f) (hg : HasFiniteEnergy G p g) :
    pEnergy G p (f - g) ^ (1 / p) ≤ pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hneg_eq : pEnergy G p (-g) = pEnergy G p g := by
    simp only [pEnergy_def, pEnergyENN_def]
    congr 2
    refine tsum_congr fun xy ↦ ?_
    simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  rw [sub_eq_add_neg]
  simpa only [hneg_eq] using pEnergy_rpow_triang_add G hp hf (hasFiniteEnergy_neg G hp0 hg)

section D0AndH0

variable {X : Type*}

/-! ### Characterization $H_0^{1,p}(X, m) = \mathcal{D}_0 \cap \ell^p(X, m)$ (Proposition 3.4) -/

/-- Membership in $\mathcal{D}_0$: finite $p$-energy and approximability by finitely supported
functions in $p$-energy and pointwise. -/
def InD0 (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : Prop :=
  HasFiniteEnergy G p f ∧ ∃ φ : ℕ → X → ℝ,
    (∀ n, Set.Finite (Function.support (φ n))) ∧
    Tendsto (fun n ↦ pEnergy G p (f - φ n)) atTop (𝓝 0) ∧
    ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x))

lemma inD0_def (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) :
    InD0 G p f ↔ HasFiniteEnergy G p f ∧ ∃ φ : ℕ → X → ℝ,
      (∀ n, Set.Finite (Function.support (φ n))) ∧
      Tendsto (fun n ↦ pEnergy G p (f - φ n)) atTop (𝓝 0) ∧
      ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) :=
  Iff.rfl

private lemma inD0_of_inH01p (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 ≤ p) {f : X → ℝ} (hf : InH01p G m p f) :
    InD0 G p f ∧ MemEllP m p f := by
  let : Fact (∀ x, 0 < m x) := ⟨hm⟩
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨⟨hE, hmEll⟩, φ, hsupp, hφ, hlim⟩ := (inH01p_def G m p f).mp hf
  refine ⟨⟨hE, φ, hsupp, ?_, ?_⟩, hmEll⟩
  · exact squeeze_zero (fun _ ↦ pEnergy_nonneg _ _ _)
      (fun n ↦ le_add_of_nonneg_right (Real.rpow_nonneg (ellPNorm_nonneg _ _ _) _)) hlim
  · intro x
    have hnorm0 : Tendsto (fun n ↦ ellPNorm m p (f - φ n) ^ p) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Real.rpow_nonneg (ellPNorm_nonneg _ _ _) _)
        (fun n ↦ le_add_of_nonneg_left (pEnergy_nonneg _ _ _)) hlim
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hmem_sub : ∀ n, MemEllP m p (f - φ n) := fun n ↦ by
      rw [sub_eq_add_neg]
      exact H1p.memEllP_add (fun y ↦ (hm y).le) hp hmEll
        (by simpa using H1p.memEllP_smul m hp0 (-1) (hφ n).2)
    have hpoint : ∀ n, |f x - φ n x| ^ p * m x ≤ ellPNorm m p (f - φ n) ^ p := fun n ↦ by
      have hsum := (memEllP_iff_summable hm p (f - φ n)).mp (hmem_sub n)
      have hle := hsum.le_tsum x fun y _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm y).le
      exact hle.trans_eq (ellPNorm_rpow_eq_tsum (fun y ↦ (hm y).le) hp0 hsum).symm
    have hmul0 : Tendsto (fun n ↦ |f x - φ n x| ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ |f x - φ n x| ^ p * m x) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le)
          hpoint hnorm0
      simpa [(hm x).ne'] using h1.div_const (m x)
    have hcomp : Tendsto (fun n ↦ (|f x - φ n x| ^ p) ^ (1 / p)) atTop (𝓝 0) := by
      have h1 :=
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp hmul0
      have h0' : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_pos.mpr hp0).ne'
      rwa [Function.comp_def, h0'] at h1
    have habs0 : Tendsto (fun n ↦ |f x - φ n x|) atTop (𝓝 0) := by
      refine hcomp.congr fun n ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hsub0 : Tendsto (fun n ↦ f x - φ n x) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds] at habs0 ⊢
      simpa [Real.dist_eq, sub_zero] using habs0
    have hlim : Tendsto (fun n ↦ f x - (f x - φ n x)) atTop (𝓝 (f x - 0)) :=
      (tendsto_const_nhds (x := f x)).sub hsub0
    rw [sub_zero] at hlim
    simpa only [sub_sub_cancel] using hlim

private lemma tendsto_ellPNorm_of_dominated {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p)
    {ψ : ℕ → X → ℝ} {f : X → ℝ} (hf : MemEllP m p f) (hdom : ∀ n x, |ψ n x| ≤ |f x|)
    (hpt : ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ellPNorm m p (f - ψ n) ^ p) atTop (𝓝 0) := by
  have hsum_f : Summable fun x ↦ |f x| ^ p * m x := (memEllP_iff_summable hm p f).mp hf
  have hbound : ∀ n x, ‖|f x - ψ n x| ^ p * m x‖ ≤ 2 ^ p * (|f x| ^ p * m x) := fun n x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le)]
    have htri : |f x - ψ n x| ≤ 2 * |f x| := by
      calc |f x - ψ n x| ≤ |f x| + |ψ n x| := abs_sub _ _
        _ ≤ |f x| + |f x| := add_le_add_right (hdom n x) _
        _ = 2 * |f x| := by ring
    have hrpow : |f x - ψ n x| ^ p ≤ 2 ^ p * |f x| ^ p := by
      simpa [Real.mul_rpow zero_le_two (abs_nonneg _)] using
        Real.rpow_le_rpow (abs_nonneg _) htri hp.le
    calc |f x - ψ n x| ^ p * m x ≤ (2 ^ p * |f x| ^ p) * m x :=
          mul_le_mul_of_nonneg_right hrpow (hm x).le
      _ = 2 ^ p * (|f x| ^ p * m x) := by ring
  have hlim_x : ∀ x, Tendsto (fun n ↦ |f x - ψ n x| ^ p * m x) atTop (𝓝 0) := fun x ↦ by
    have hsub : Tendsto (fun n ↦ f x - ψ n x) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := f x)).sub (hpt x)
    have h0 : Tendsto (fun n ↦ |f x - ψ n x|) atTop (𝓝 0) := by
      simpa [abs_zero] using hsub.abs
    have hcomp := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp h0
    have hz : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
    simpa [Function.comp_def, hz] using hcomp.mul_const (m x)
  have htsum_tend : Tendsto (fun n ↦ ∑' x, |f x - ψ n x| ^ p * m x) atTop (𝓝 0) := by
    have ht0 : (∑' _ : X, (0 : ℝ)) = 0 := tsum_zero
    rw [← ht0]
    exact tendsto_tsum_of_dominated_convergence (hsum_f.mul_left (2 ^ p)) hlim_x
      (Eventually.of_forall hbound)
  refine htsum_tend.congr fun n ↦ ?_
  have hmem_n : MemEllP m p (f - ψ n) := by
    rw [memEllP_iff_summable hm p]
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le) (fun x ↦ ?_)
      (hsum_f.mul_left (2 ^ p))
    simpa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le)] using
      hbound n x
  exact (ellPNorm_rpow_eq_tsum (fun x ↦ (hm x).le) hp
    ((memEllP_iff_summable hm p _).mp hmem_n)).symm

private lemma hasFiniteEnergy_trunc_bound (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hfE : HasFiniteEnergy G p f) {φ : ℕ → X → ℝ}
    (hφE : ∀ n, HasFiniteEnergy G p (φ n))
    (hφQ : Tendsto (fun n ↦ pEnergy G p (f - φ n)) atTop (𝓝 0)) :
    BddAbove (range fun n ↦ pEnergy G p (fun x ↦ max (min (φ n x) |f x|) (-|f x|))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have hφ_rpow : Tendsto (fun n ↦ pEnergy G p (f - φ n) ^ (1 / p)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_rpow_const h1p.le).continuousAt.tendsto.comp hφQ
    have h0' : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow h1p.ne'
    rwa [Function.comp_def, h0'] at hcomp
  obtain ⟨B0, hB0⟩ := hφ_rpow.bddAbove_range
  have habsf : HasFiniteEnergy G p (fun x ↦ |f x|) := by
    rw [hasFiniteEnergy_def]
    exact lt_of_le_of_lt (pEnergyENN_abs_le G hp0.le f) ((hasFiniteEnergy_def G p f).mp hfE)
  have hneg_absf : HasFiniteEnergy G p (fun x ↦ -|f x|) := hasFiniteEnergy_neg G hp0 habsf
  have hneg_abs_eq : pEnergy G p (fun x ↦ -|f x|) = pEnergy G p (fun x ↦ |f x|) := by
    simp only [pEnergy_def, pEnergyENN_def]
    congr 2
    refine tsum_congr fun xy ↦ ?_
    simp only [neg_sub_neg, abs_sub_comm]
  have habs_le : pEnergy G p (fun x ↦ |f x|) ^ (1 / p) ≤ pEnergy G p f ^ (1 / p) :=
    Real.rpow_le_rpow (pEnergy_nonneg _ _ _) (pEnergy_abs_le G hp0.le hfE) h1p.le
  refine ⟨(B0 + 3 * pEnergy G p f ^ (1 / p)) ^ p, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hminE : HasFiniteEnergy G p (fun x ↦ min (φ n x) |f x|) := by
    have h := pEnergyENN_inf_rpow_le G hp (φ n) (fun x ↦ |f x|)
    rw [hasFiniteEnergy_def]
    have hlt : pEnergyENN G p (φ n) ^ (1 / p) +
        pEnergyENN G p (fun x ↦ |f x|) ^ (1 / p) < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg h1p.le ((hasFiniteEnergy_def G p _).mp (hφE n)).ne,
         ENNReal.rpow_lt_top_of_nonneg h1p.le ((hasFiniteEnergy_def G p _).mp habsf).ne⟩
    have hlt' := lt_of_le_of_lt h hlt
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos h1p] at hlt'
    exact lt_irrefl ⊤ hlt'
  have hφ_le : pEnergy G p (φ n) ^ (1 / p) ≤ B0 + pEnergy G p f ^ (1 / p) := by
    have heq_φ : φ n = f - (f - φ n) := by ext x; simp
    have hsub := hasFiniteEnergy_sub G hp hfE (hφE n)
    calc pEnergy G p (φ n) ^ (1 / p)
        = pEnergy G p (f - (f - φ n)) ^ (1 / p) := by rw [← heq_φ]
      _ ≤ pEnergy G p f ^ (1 / p) + pEnergy G p (f - φ n) ^ (1 / p) :=
          pEnergy_rpow_triang_sub G hp hfE hsub
      _ ≤ pEnergy G p f ^ (1 / p) + B0 := add_le_add_right (hB0 (mem_range_self n)) _
      _ = B0 + pEnergy G p f ^ (1 / p) := add_comm _ _
  have hψ_rpow :
      pEnergy G p (fun x ↦ max (min (φ n x) |f x|) (-|f x|)) ^ (1 / p) ≤
        B0 + 3 * pEnergy G p f ^ (1 / p) := by
    calc pEnergy G p (fun x ↦ max (min (φ n x) |f x|) (-|f x|)) ^ (1 / p)
        ≤ pEnergy G p (fun x ↦ min (φ n x) |f x|) ^ (1 / p) +
            pEnergy G p (fun x ↦ -|f x|) ^ (1 / p) :=
          pEnergy_rpow_max_le G hp hminE hneg_absf
      _ ≤ (pEnergy G p (φ n) ^ (1 / p) + pEnergy G p (fun x ↦ |f x|) ^ (1 / p)) +
            pEnergy G p (fun x ↦ |f x|) ^ (1 / p) := by
          rw [hneg_abs_eq]
          exact add_le_add_left (pEnergy_inf_rpow_le G hp (hφE n) habsf) _
      _ ≤ (B0 + pEnergy G p f ^ (1 / p) + pEnergy G p f ^ (1 / p)) +
            pEnergy G p f ^ (1 / p) :=
          add_le_add (add_le_add hφ_le habs_le) habs_le
      _ = B0 + 3 * pEnergy G p f ^ (1 / p) := by ring
  calc pEnergy G p (fun x ↦ max (min (φ n x) |f x|) (-|f x|))
      = (pEnergy G p (fun x ↦ max (min (φ n x) |f x|) (-|f x|)) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (pEnergy_nonneg _ _ _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ (B0 + 3 * pEnergy G p f ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg (pEnergy_nonneg _ _ _) _) hψ_rpow hp0.le

private lemma inH01p_of_inD0_and_memEllP_aux (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp1 : Fact (1 ≤ p)] (hp : 1 < p) {f : X → ℝ}
    (hfD : InD0 G p f) (hfL : MemEllP m p f) :
    InH01p G m p f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1.out
  obtain ⟨hfE, φ, hsupp, hφQ, hφpt⟩ := (inD0_def G p f).mp hfD
  let ψ : ℕ → X → ℝ := fun n x ↦ max (min (φ n x) |f x|) (-|f x|)
  have hψ_supp : ∀ n, Set.Finite (Function.support (ψ n)) := fun n ↦
    (hsupp n).subset fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, ψ] at hx ⊢
      intro h0
      apply hx
      have hmin0 : min (0 : ℝ) |f x| = 0 := min_eq_left (abs_nonneg (f x))
      have hmax0 : max (0 : ℝ) (-|f x|) = 0 := max_eq_left (neg_nonpos.mpr (abs_nonneg (f x)))
      rw [h0, hmin0, hmax0]
  have hψ_dom : ∀ n x, |ψ n x| ≤ |f x| := fun n x ↦ by
    rw [abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self (abs_nonneg _))⟩
  have hψ_pt : ∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 (f x)) := fun x ↦ by
    have hmin := (hφpt x).min (tendsto_const_nhds (x := |f x|))
    have hmax := hmin.max (tendsto_const_nhds (x := -|f x|))
    have heq : max (min (f x) |f x|) (-|f x|) = f x := by
      rw [min_eq_left (le_abs_self (f x)), max_eq_left (neg_abs_le (f x))]
    rwa [heq] at hmax
  have hψ_E : ∀ n, HasFiniteEnergy G p (ψ n) := fun n ↦
    H1p.hasFiniteEnergy_of_finite_support G hp0 (hψ_supp n)
  have hψ_M : ∀ n, MemEllP m p (ψ n) := fun n ↦
    H1p.memEllP_of_finite_support m hp0 (hψ_supp n)
  let ψH : ℕ → H01p G m p := fun n ↦
    ⟨⟨ψ n, hψ_E n, hψ_M n⟩,
      (CcSubmodule G m p).le_topologicalClosure ((mem_ccSubmodule_iff G m p _).mpr (hψ_supp n))⟩
  have hφE : ∀ n, HasFiniteEnergy G p (φ n) := fun n ↦
    H1p.hasFiniteEnergy_of_finite_support G hp0 (hsupp n)
  obtain ⟨MQ, hMQ⟩ := hasFiniteEnergy_trunc_bound G hp1.out hfE hφE hφQ
  have hsum_f : Summable fun x ↦ |f x| ^ p * m x := (memEllP_iff_summable hm.out p f).mp hfL
  have hf_norm_eq : ellPNorm m p f ^ p = ∑' x, |f x| ^ p * m x :=
    ellPNorm_rpow_eq_tsum (fun x ↦ (hm.out x).le) hp0 hsum_f
  have hψ_bdd : ∃ R : ℝ, ∀ n, ‖ψH n‖ ≤ R := by
    refine ⟨(max MQ 0 + ellPNorm m p f ^ p) ^ (1 / p), fun n ↦ ?_⟩
    have hnorm_n : ‖ψH n‖ ^ p = pEnergy G p (ψ n) + ellPNorm m p (ψ n) ^ p :=
      H1p.norm_rpow_eq G m p (ψH n).1
    have hL_le : ellPNorm m p (ψ n) ^ p ≤ ellPNorm m p f ^ p := by
      have hsum_n : Summable fun x ↦ |ψ n x| ^ p * m x :=
        (memEllP_iff_summable hm.out p (ψ n)).mp (hψ_M n)
      rw [ellPNorm_rpow_eq_tsum (fun x ↦ (hm.out x).le) hp0 hsum_n, hf_norm_eq]
      refine hsum_n.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hψ_dom n x) hp0.le) (hm.out x).le) hsum_f
    have hpow_le : ‖ψH n‖ ^ p ≤ max MQ 0 + ellPNorm m p f ^ p := by
      rw [hnorm_n]
      exact add_le_add ((hMQ (mem_range_self n)).trans (le_max_left _ _)) hL_le
    calc ‖ψH n‖
        = (‖ψH n‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (max MQ 0 + ellPNorm m p f ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le
            (one_div_nonneg.mpr hp0.le)
  obtain ⟨R, hR⟩ := hψ_bdd
  obtain ⟨g, σ, s, w, hσ, hw_nonneg, hw_sum, hconv⟩ :=
    exists_convex_comb_tendsto_of_bounded (E := H01p G m p) (u := ψH)
      (H01p.surjective_inclusionInDoubleDual G m hp) hR
  have hg_pt : ∀ x, g.1 x = f x := fun x ↦ by
    have h1 : Tendsto (fun N ↦ (∑ i ∈ s N, w N i • ψH (σ (N + i))).1 x) atTop (𝓝 (g.1 x)) :=
      H1p.tendsto_apply_of_tendsto G m p ((continuous_subtype_val.tendsto g).comp hconv) x
    have h1' : Tendsto (fun N ↦ ∑ i ∈ s N, w N i * ψ (σ (N + i)) x) atTop (𝓝 (g.1 x)) := by
      refine h1.congr fun N ↦ ?_
      clear h1
      induction s N using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Submodule.coe_add, H1p.coe_add, Pi.add_apply,
          Submodule.coe_smul_of_tower, H1p.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finset.sum_insert ha, ih]
    have h2 : Tendsto (fun N ↦ ∑ i ∈ s N, w N i * ψ (σ (N + i)) x) atTop (𝓝 (f x)) :=
      tendsto_pointwise_convex_comb hψ_pt σ hσ s w hw_nonneg hw_sum x
    exact tendsto_nhds_unique h1' h2
  have hf_eq_g : (⟨f, hfE, hfL⟩ : H1p G m p) = g.1 := by
    ext x
    exact (hg_pt x).symm
  rw [inH01p_iff_mem_H01p G m p]
  refine ⟨⟨hfE, hfL⟩, ?_⟩
  rw [hf_eq_g]
  exact g.2

private lemma inH01p_of_inD0_and_memEllP (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hfD : InD0 G p f) (hfL : MemEllP m p f) :
    InH01p G m p f :=
  let : Fact (∀ x, 0 < m x) := ⟨hm⟩
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  inH01p_of_inD0_and_memEllP_aux G m p hp hfD hfL

/-- Proposition 3.4: for `1 < p < ∞`, $H_0^{1,p}(X, m) = \mathcal{D}_0 \cap \ell^p(X, m)$. -/
theorem inH01p_iff_inD0_and_memEllP (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) (f : X → ℝ) :
    InH01p G m p f ↔ InD0 G p f ∧ MemEllP m p f :=
  ⟨fun h ↦ inD0_of_inH01p G hm hp.le h, fun ⟨hD, hL⟩ ↦ inH01p_of_inD0_and_memEllP G hm hp hD hL⟩

end D0AndH0

section LowerSemicontinuity

variable {X : Type*}

/-! ### Lower semicontinuity of $\mathcal{Q}_0$ (Proposition 3.5) -/

/-- Extended functional $\mathcal{Q}_0(f)$, equal to $\mathcal{Q}(f)$ for $f \in \mathcal{D}_0$
and $\infty$ otherwise. -/
def pEnergyZeroENN (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : ℝ≥0∞ :=
  by classical exact if InD0 G p f then pEnergyENN G p f else ⊤

lemma pEnergyZeroENN_def (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) :
    pEnergyZeroENN G p f = by classical exact if InD0 G p f then pEnergyENN G p f else ⊤ :=
  rfl

lemma pEnergyZeroENN_eq_of_inD0 (G : WeightedGraph X) (p : ℝ) {f : X → ℝ} (hf : InD0 G p f) :
    pEnergyZeroENN G p f = pEnergyENN G p f := by
  classical
  simp [pEnergyZeroENN, hf]

lemma pEnergyZeroENN_eq_top_of_not_inD0 (G : WeightedGraph X) (p : ℝ) {f : X → ℝ}
    (hf : ¬InD0 G p f) : pEnergyZeroENN G p f = ⊤ := by
  classical
  simp [pEnergyZeroENN, hf]

private lemma countable_support_of_inD0 {G : WeightedGraph X} {p : ℝ} {f : X → ℝ}
    (hf : InD0 G p f) : (Function.support f).Countable := by
  obtain ⟨_, φ, hsupp, _, hpt⟩ := (inD0_def G p f).mp hf
  have hsub : Function.support f ⊆ ⋃ n : ℕ, Function.support (φ n) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, mem_iUnion] at hx ⊢
    by_contra hnone
    push Not at hnone
    have h0 : Tendsto (fun n ↦ φ n x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ (hnone n).symm
    exact hx (tendsto_nhds_unique (hpt x) h0)
  exact (Set.countable_iUnion fun n ↦ (hsupp n).countable).mono hsub

private lemma exists_cc_approx_of_seq {G : WeightedGraph X} {p : ℝ} (hp : 0 < p)
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} (hD0 : ∀ n, InD0 G p (fSeq n))
    (hpt : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x))) :
    ∃ φ : ℕ → X → ℝ,
      (∀ n, Set.Finite (Function.support (φ n))) ∧
      (∀ n, pEnergy G p (fSeq n - φ n) ≤ (1 / ((n : ℝ) + 1)) ^ p) ∧
      (∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x))) := by
  have hwit : ∀ n, ∃ ψ : ℕ → X → ℝ,
      (∀ m, Set.Finite (Function.support (ψ m))) ∧
      Tendsto (fun m ↦ pEnergy G p (fSeq n - ψ m)) atTop (𝓝 0) ∧
      ∀ x, Tendsto (fun m ↦ ψ m x) atTop (𝓝 (fSeq n x)) := fun n ↦
    ((inD0_def G p (fSeq n)).mp (hD0 n)).2
  choose ψ hψ_supp hψ_Q hψ_pt using hwit
  let S : Set X := ⋃ n : ℕ, Function.support (fSeq n)
  let T : Set X := S ∪ ⋃ n : ℕ, ⋃ m : ℕ, Function.support (ψ n m)
  have hS_count : S.Countable := Set.countable_iUnion fun n ↦ countable_support_of_inD0 (hD0 n)
  have hT_count : T.Countable :=
    hS_count.union (Set.countable_iUnion fun n ↦ Set.countable_iUnion fun m ↦
      (hψ_supp n m).countable)
  have hf_supp : Function.support f ⊆ T := fun x hx ↦ Or.inl <| by
    simp only [Function.mem_support, ne_eq] at hx
    by_contra hxS
    have h0 : ∀ n, fSeq n x = 0 := fun n ↦ by
      by_contra hne
      exact hxS (Set.mem_iUnion.mpr ⟨n, hne⟩)
    have hlim0 : Tendsto (fun n ↦ fSeq n x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ (h0 n).symm
    exact hx (tendsto_nhds_unique (hpt x) hlim0)
  rcases eq_empty_or_nonempty T with hT | hT
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ by simp, ?_, ?_⟩
    · intro n
      have hf0 : fSeq n = 0 := by
        ext x
        by_contra hx
        have hxT : x ∈ T := Or.inl (Set.mem_iUnion.mpr ⟨n, hx⟩)
        rw [hT] at hxT
        exact hxT
      simpa [hf0, pEnergy_def, pEnergyENN_def, Real.zero_rpow hp.ne'] using
        Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) p
    · intro x
      have hf0 : f x = 0 := by
        by_contra hx
        have hxT : x ∈ T := hf_supp hx
        rw [hT] at hxT
        exact hxT
      simp [hf0]
  obtain ⟨enum, henum⟩ := hT_count.exists_surjective hT
  have hchoose : ∀ n : ℕ, ∃ m : ℕ,
      pEnergy G p (fSeq n - ψ n m) ≤ (1 / ((n : ℝ) + 1)) ^ p ∧
      ∀ k ≤ n, |fSeq n (enum k : X) - ψ n m (enum k : X)| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hevQ : ∀ᶠ m in atTop, pEnergy G p (fSeq n - ψ n m) < (1 / ((n : ℝ) + 1)) ^ p :=
      (tendsto_order.mp (hψ_Q n)).2 _ (Real.rpow_pos_of_pos (by positivity) p)
    have hevPt : ∀ k ∈ Finset.range (n + 1),
        ∀ᶠ m in atTop, |fSeq n (enum k : X) - ψ n m (enum k : X)| < 1 / ((n : ℝ) + 1) :=
      fun k _ ↦ by
        have hsub : Tendsto (fun m ↦ fSeq n (enum k : X) - ψ n m (enum k : X)) atTop (𝓝 0) := by
          simpa [sub_self] using
            (tendsto_const_nhds (x := fSeq n (enum k : X))).sub (hψ_pt n (enum k : X))
        have h0 : Tendsto (fun m ↦ |fSeq n (enum k : X) - ψ n m (enum k : X)|) atTop (𝓝 0) := by
          simpa [abs_zero] using hsub.abs
        exact (tendsto_order.mp h0).2 _ (by positivity)
    have hevAll : ∀ᶠ m in atTop, pEnergy G p (fSeq n - ψ n m) < (1 / ((n : ℝ) + 1)) ^ p ∧
        ∀ k ∈ Finset.range (n + 1),
          |fSeq n (enum k : X) - ψ n m (enum k : X)| < 1 / ((n : ℝ) + 1) :=
      hevQ.and ((Filter.eventually_all_finset (Finset.range (n + 1))).mpr hevPt)
    obtain ⟨m, hmQ, hmPt⟩ := hevAll.exists
    exact ⟨m, hmQ.le, fun k hk ↦ hmPt k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose m hmQ hmPt using hchoose
  refine ⟨fun n ↦ ψ n (m n), fun n ↦ hψ_supp n (m n), hmQ, fun x ↦ ?_⟩
  by_cases hxT : x ∈ T
  · obtain ⟨k, hk⟩ := henum ⟨x, hxT⟩
    have hxk : (enum k : X) = x := congrArg Subtype.val hk
    have hdiff0 : Tendsto (fun n ↦ ψ n (m n) x - fSeq n x) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [eventually_atTop]
      refine ⟨max k N, fun n hn ↦ ?_⟩
      have h1 : |fSeq n x - ψ n (m n) x| < 1 / ((n : ℝ) + 1) :=
        hxk ▸ hmPt n k (le_trans (le_max_left k N) hn)
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
        exact le_trans (le_max_right k N) hn
      rw [Real.dist_eq, sub_zero, abs_sub_comm]
      exact h1.trans (h2.trans_lt hN)
    have hlim := hdiff0.add (hpt x)
    rw [zero_add] at hlim
    simpa only [sub_add_cancel] using hlim
  · have hf0 : f x = 0 := by
      by_contra hx0
      exact hxT (hf_supp hx0)
    have hψ0 : ∀ n, ψ n (m n) x = 0 := fun n ↦ by
      by_contra hx0
      exact hxT (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨m n, hx0⟩⟩))
    simp [hf0, hψ0]

private lemma inD0_of_bounded_tendsto {G : WeightedGraph X} {p : ℝ} (hp : 1 < p)
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} (hD0 : ∀ n, InD0 G p (fSeq n))
    (hpt : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x))) {R : ℝ}
    (hbdd : ∀ n, pEnergy G p (fSeq n) ≤ R) :
    InD0 G p f := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
  have hp1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hp)).mpr hp
  have huc : UniformConvexSpace (Lp ℝ (ENNReal.ofReal p) (edgeMeasure G p)) :=
    MeasureTheory.Lp.uniformConvexSpace hp1_enn ENNReal.ofReal_ne_top
  have hRefl :
      Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ (ENNReal.ofReal p) (edgeMeasure G p))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hfE : HasFiniteEnergy G p f := by
    rw [hasFiniteEnergy_def]
    have hliminf := pEnergyENN_le_liminf G hp0 hpt
    have hle : Filter.liminf (fun n ↦ pEnergyENN G p (fSeq n)) atTop ≤ ENNReal.ofReal R := by
      refine Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
      have hn_ne : pEnergyENN G p (fSeq n) ≠ ⊤ := ((hasFiniteEnergy_def G p _).mp (hD0 n).1).ne
      rw [← ENNReal.ofReal_toReal hn_ne]
      exact ENNReal.ofReal_le_ofReal (hbdd n)
    exact lt_of_le_of_lt (hliminf.trans hle) ENNReal.ofReal_lt_top
  obtain ⟨φ, hφ_supp, hφ_Q, hφ_pt⟩ := exists_cc_approx_of_seq hp0 hD0 hpt
  have hφ_E : ∀ n, HasFiniteEnergy G p (φ n) := fun n ↦
    H1p.hasFiniteEnergy_of_finite_support G hp0 (hφ_supp n)
  let toE := fun (u : X → ℝ) (hu : HasFiniteEnergy G p u) ↦
    ((memLp_edgeEmbedFun_iff G hp0 u).mpr hu).toLp (edgeEmbedFun G u)
  have hnorm : ∀ (u : X → ℝ) (hu : HasFiniteEnergy G p u),
      ‖toE u hu‖ = pEnergy G p u ^ (1 / p) := fun u hu ↦ by
    rw [Lp.norm_toLp, eLpNorm_edgeEmbedFun G hp0 u, ← ENNReal.toReal_rpow, pEnergy_def]
  have hR_norm : ∀ n, ‖toE (φ n) (hφ_E n)‖ ≤ 1 + max R 0 ^ (1 / p) := fun n ↦ by
    have heq_φ : φ n = fSeq n - (fSeq n - φ n) := by ext x; simp
    have hsub := hasFiniteEnergy_sub G hp1 (hD0 n).1 (hφ_E n)
    have h1 : pEnergy G p (φ n) ^ (1 / p) ≤
        pEnergy G p (fSeq n) ^ (1 / p) + pEnergy G p (fSeq n - φ n) ^ (1 / p) := by
      calc pEnergy G p (φ n) ^ (1 / p)
          = pEnergy G p (fSeq n - (fSeq n - φ n)) ^ (1 / p) := by rw [← heq_φ]
        _ ≤ pEnergy G p (fSeq n) ^ (1 / p) + pEnergy G p (fSeq n - φ n) ^ (1 / p) :=
            pEnergy_rpow_triang_sub G hp1 (hD0 n).1 hsub
    have h2 : pEnergy G p (fSeq n) ^ (1 / p) ≤ max R 0 ^ (1 / p) :=
      Real.rpow_le_rpow (pEnergy_nonneg _ _ _) ((hbdd n).trans (le_max_left _ _))
        (one_div_nonneg.mpr hp0.le)
    have h3 : pEnergy G p (fSeq n - φ n) ^ (1 / p) ≤ 1 := by
      have hpow : pEnergy G p (fSeq n - φ n) ^ (1 / p) ≤ ((1 / ((n : ℝ) + 1)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (pEnergy_nonneg _ _ _) (hφ_Q n) (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
      exact hpow.trans (div_le_self zero_le_one (by linarith))
    rw [hnorm (φ n) (hφ_E n)]
    linarith
  obtain ⟨gE, σ, s, w, hσ, hw_nonneg, hw_sum, hconv⟩ :=
    exists_convex_comb_tendsto_of_bounded hRefl hR_norm
  let ψ : ℕ → X → ℝ := fun N x ↦ ∑ i ∈ s N, w N i * φ (σ (N + i)) x
  have hψ_supp : ∀ N, Set.Finite (Function.support (ψ N)) := fun N ↦ by
    have hfin : (s N : Set ℕ).Finite := (s N).finite_toSet
    have hsub : Function.support (ψ N) ⊆ ⋃ i ∈ s N, Function.support (φ (σ (N + i))) := by
      intro x hx
      simp only [Function.mem_support, ne_eq, mem_iUnion] at hx ⊢
      by_contra hnone
      push Not at hnone
      apply hx
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [hnone i hi]
    exact (hfin.biUnion fun i _ ↦ hφ_supp (σ (N + i))).subset hsub
  have hψ_E : ∀ N, HasFiniteEnergy G p (ψ N) := fun N ↦
    H1p.hasFiniteEnergy_of_finite_support G hp0 (hψ_supp N)
  have hψ_toE : ∀ N,
      toE (ψ N) (hψ_E N) = ∑ i ∈ s N, w N i • toE (φ (σ (N + i))) (hφ_E (σ (N + i))) := by
    intro N
    have hmem_ψ := (memLp_edgeEmbedFun_iff G hp0 (ψ N)).mpr (hψ_E N)
    have hsum_eq : ∀ e : EdgeIndex G,
        edgeEmbedFun G (ψ N) e = ∑ i ∈ s N, w N i * edgeEmbedFun G (φ (σ (N + i))) e := fun e ↦ by
      simp only [edgeEmbedFun_def, ψ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_mem : MemLp (fun e ↦ ∑ i ∈ s N, w N i * edgeEmbedFun G (φ (σ (N + i))) e)
        (ENNReal.ofReal p) (edgeMeasure G p) :=
      hmem_ψ.ae_eq (Filter.Eventually.of_forall hsum_eq)
    have hsum_toLp :
        hsum_mem.toLp (fun e ↦ ∑ i ∈ s N, w N i * edgeEmbedFun G (φ (σ (N + i))) e) =
          ∑ i ∈ s N, w N i • toE (φ (σ (N + i))) (hφ_E (σ (N + i))) := by
      classical
      have hsub : ∀ t : Finset ℕ,
          MemLp (fun e ↦ ∑ i ∈ t, w N i * edgeEmbedFun G (φ (σ (N + i))) e)
            (ENNReal.ofReal p) (edgeMeasure G p) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact (Lp.memLp (0 : Lp ℝ (ENNReal.ofReal p) (edgeMeasure G p))).ae_eq
            (Lp.coeFn_zero ℝ (ENNReal.ofReal p) (edgeMeasure G p))
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((memLp_edgeEmbedFun_iff G hp0 (φ (σ (N + a)))).mpr
            (hφ_E (σ (N + a)))).const_smul (w N a)).add ih
      have heq_t : ∀ t : Finset ℕ,
          (hsub t).toLp (fun e ↦ ∑ i ∈ t, w N i * edgeEmbedFun G (φ (σ (N + i))) e) =
            ∑ i ∈ t, w N i • toE (φ (σ (N + i))) (hφ_E (σ (N + i))) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.ext ((MemLp.coeFn_toLp (hsub ∅)).trans
            (Lp.coeFn_zero ℝ (ENNReal.ofReal p) (edgeMeasure G p)).symm)
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, ← ih]
          have hmem_a := ((memLp_edgeEmbedFun_iff G hp0 (φ (σ (N + a)))).mpr
            (hφ_E (σ (N + a))))
          rw [← MemLp.toLp_const_smul (w N a) hmem_a,
            ← MemLp.toLp_add (hmem_a.const_smul (w N a)) (hsub t)]
          refine (MemLp.toLp_eq_toLp_iff (hsub (insert a t))
            ((hmem_a.const_smul (w N a)).add (hsub t))).mpr (Filter.Eventually.of_forall fun e ↦ ?_)
          simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (MemLp.toLp_eq_toLp_iff hsum_mem (hsub (s N))).mpr
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans (heq_t (s N))
    refine Eq.trans ?_ hsum_toLp
    exact (MemLp.toLp_eq_toLp_iff hmem_ψ hsum_mem).mpr (Filter.Eventually.of_forall hsum_eq)
  have hcauchy : ∀ ε > 0, ∃ N₀, ∀ M ≥ N₀, ∀ N ≥ N₀, pEnergy G p (ψ M - ψ N) < ε := by
    intro ε hε
    have hεp : 0 < (ε / 2) ^ (1 / p) := Real.rpow_pos_of_pos (half_pos hε) _
    have hc : CauchySeq fun N ↦ ∑ i ∈ s N, w N i • toE (φ (σ (N + i))) (hφ_E (σ (N + i))) :=
      hconv.cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hc ((ε / 2) ^ (1 / p)) hεp
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    have hdist := hN₀ M hM N hN
    rw [← hψ_toE M, ← hψ_toE N, dist_eq_norm] at hdist
    have hsubE : HasFiniteEnergy G p (ψ M - ψ N) :=
      hasFiniteEnergy_sub G hp1 (hψ_E M) (hψ_E N)
    have heq_sub : toE (ψ M - ψ N) hsubE = toE (ψ M) (hψ_E M) - toE (ψ N) (hψ_E N) := by
      have hmemM := (memLp_edgeEmbedFun_iff G hp0 (ψ M)).mpr (hψ_E M)
      have hmemN := (memLp_edgeEmbedFun_iff G hp0 (ψ N)).mpr (hψ_E N)
      have hmemMN := (memLp_edgeEmbedFun_iff G hp0 (ψ M - ψ N)).mpr hsubE
      dsimp only [toE]
      rw [← MemLp.toLp_sub hmemM hmemN]
      refine (MemLp.toLp_eq_toLp_iff hmemMN (hmemM.sub hmemN)).mpr
        (Filter.Eventually.of_forall fun e ↦ ?_)
      simp only [edgeEmbedFun_def, Pi.sub_apply]
      ring
    rw [← heq_sub, hnorm _ hsubE] at hdist
    have hrpow : pEnergy G p (ψ M - ψ N) < ((ε / 2) ^ (1 / p)) ^ p := by
      have h0 : 0 ≤ pEnergy G p (ψ M - ψ N) ^ (1 / p) := Real.rpow_nonneg (pEnergy_nonneg _ _ _) _
      have hp_lt := Real.rpow_lt_rpow h0 hdist hp0
      rwa [← Real.rpow_mul (pEnergy_nonneg _ _ _), one_div_mul_cancel hp0.ne',
        Real.rpow_one] at hp_lt
    rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
    exact hrpow.trans (half_lt_self hε)
  have hψ_pt : ∀ x, Tendsto (fun N ↦ ψ N x) atTop (𝓝 (f x)) := fun x ↦
    tendsto_pointwise_convex_comb hφ_pt σ hσ s w hw_nonneg hw_sum x
  refine ⟨hfE, ψ, hψ_supp, ?_, hψ_pt⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (half_pos hε)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hliminf := pEnergyENN_le_liminf G hp0 (fun x ↦ by
    simpa only [Pi.sub_apply] using (hψ_pt x).sub (tendsto_const_nhds (x := ψ N x)))
  have hlim_sub : Filter.liminf (fun M ↦ pEnergyENN G p (ψ M - ψ N)) atTop ≤
      ENNReal.ofReal (ε / 2) := by
    refine Filter.liminf_le_of_frequently_le' ?_
    refine (eventually_atTop.mpr ⟨N₀, fun M hM ↦ ?_⟩).frequently
    have hM_lt := hN₀ M hM N hN
    have hne : pEnergyENN G p (ψ M - ψ N) ≠ ⊤ :=
      ((hasFiniteEnergy_def G p _).mp (hasFiniteEnergy_sub G hp1 (hψ_E M) (hψ_E N))).ne
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal hM_lt.le
  have hle_ENN : pEnergyENN G p (f - ψ N) ≤ ENNReal.ofReal (ε / 2) := hliminf.trans hlim_sub
  have hle_real : pEnergy G p (f - ψ N) ≤ ε / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ENN
    rwa [ENNReal.toReal_ofReal (half_pos hε).le, ← pEnergy_def] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pEnergy_nonneg _ _ _)]
  exact hle_real.trans_lt (half_lt_self hε)

/-- Proposition 3.5: for `1 < p < ∞`, $\mathcal{Q}_0$ is lower semicontinuous with respect to
pointwise convergence. -/
theorem pEnergyZeroENN_le_liminf (G : WeightedGraph X) {p : ℝ} (hp : 1 < p)
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} (htend : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x))) :
    pEnergyZeroENN G p f ≤ Filter.liminf (fun n ↦ pEnergyZeroENN G p (fSeq n)) atTop := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  by_cases htop : Filter.liminf (fun n ↦ pEnergyZeroENN G p (fSeq n)) atTop = ⊤
  · rw [htop]
    exact le_top
  set L := Filter.liminf (fun n ↦ pEnergyZeroENN G p (fSeq n)) atTop
  have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr htop
  let R : ℝ := L.toReal + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hfreq : ∃ᶠ n in atTop, pEnergyZeroENN G p (fSeq n) < ENNReal.ofReal R := by
    have hR : L < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by linarith)
    exact Filter.frequently_lt_of_liminf_lt (u := fun n ↦ pEnergyZeroENN G p (fSeq n)) (h := hR)
  obtain ⟨σ, hσ, hσ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hσ_D0 : ∀ k, InD0 G p (fSeq (σ k)) := fun k ↦ by
    by_contra hnot
    have hk := hσ_lt k
    rw [pEnergyZeroENN_eq_top_of_not_inD0 G p hnot] at hk
    exact (not_lt_of_ge le_top) (hk.trans ENNReal.ofReal_lt_top)
  have hσ_bdd : ∀ k, pEnergy G p (fSeq (σ k)) ≤ R := fun k ↦ by
    have hk := hσ_lt k
    rw [pEnergyZeroENN_eq_of_inD0 G p (hσ_D0 k)] at hk
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk.le
    rw [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg zero_le_one), ← pEnergy_def] at h1
    exact h1
  have hf_D0 : InD0 G p f :=
    inD0_of_bounded_tendsto hp hσ_D0 (fun x ↦ (htend x).comp hσ.tendsto_atTop) hσ_bdd
  rw [pEnergyZeroENN_eq_of_inD0 G p hf_D0]
  calc pEnergyENN G p f
      ≤ Filter.liminf (fun n ↦ pEnergyENN G p (fSeq n)) atTop := pEnergyENN_le_liminf G hp0 htend
    _ ≤ Filter.liminf (fun n ↦ pEnergyZeroENN G p (fSeq n)) atTop := by
        refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        classical
        by_cases hn : InD0 G p (fSeq n)
        · simp [pEnergyZeroENN_eq_of_inD0 G p hn]
        · rw [pEnergyZeroENN_eq_top_of_not_inD0 G p hn]
          exact le_top

/-- Proposition 3.5 (consequence): if `(pEnergyZeroENN G p (fSeq n))` has finite liminf
(in particular, is bounded), then the pointwise limit lies in $\mathcal{D}_0$. -/
theorem inD0_of_bounded_liminf (G : WeightedGraph X) {p : ℝ} (hp : 1 < p)
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} (htend : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x)))
    (hlt : Filter.liminf (fun n ↦ pEnergyZeroENN G p (fSeq n)) atTop < ⊤) :
    InD0 G p f := by
  have hle : pEnergyZeroENN G p f < ⊤ := (pEnergyZeroENN_le_liminf G hp htend).trans_lt hlt
  by_contra hnot
  rw [pEnergyZeroENN_eq_top_of_not_inD0 G p hnot] at hle
  exact lt_irrefl ⊤ hle

end LowerSemicontinuity

section BoundedDegreeSubsets

variable {X : Type*}

/-! ### Sets of bounded degree (Lemma 3.6) -/

private lemma abs_sub_rpow_le_two_pow {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1 : |a - b| ≤ 2 * max |a| |b| := by
    calc |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ 2 * max |a| |b| := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have h2 : |a - b| ^ p ≤ 2 ^ p * max |a| |b| ^ p := by
    simpa [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))] using
      Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
  have h3 : max |a| |b| ^ p ≤ |a| ^ p + |b| ^ p := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two _))

/-- Lemma 3.6 (extended energy estimate): if `deg x ≤ C * m x` on `K`, then
`pEnergyENN G p (K.indicator f) ≤
  ENNReal.ofReal ((2 ^ (p + 1) + 2) * C / p) * ellPEnergy m p (K.indicator f)`. -/
theorem pEnergyENN_indicator_le_of_deg_div_le (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 ≤ p) {K : Set X} {C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ x ∈ K, G.deg x ≤ C * m x) (f : X → ℝ) :
    pEnergyENN G p (K.indicator f) ≤
      ENNReal.ofReal ((2 ^ (p + 1) + 2) * C / p) * ellPEnergy m p (K.indicator f) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let g : X → ℝ := K.indicator f
  have hsharp : ∀ x y : X,
      ENNReal.ofReal (G.b x y * |g x - g y| ^ p) ≤
        (if x ∈ K ∧ y ∈ K then
          ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p)) +
            ENNReal.ofReal (2 ^ p * (G.b x y * |g y| ^ p))
        else
          ENNReal.ofReal (G.b x y * |g x| ^ p) + ENNReal.ofReal (G.b x y * |g y| ^ p)) := by
    intro x y
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · simp only [hx, hy, and_self, ↓reduceIte]
        rw [← ENNReal.ofReal_add
          (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _)))
          (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _)))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left (abs_sub_rpow_le_two_pow hp (g x) (g y))
          (G.b_nonneg x y)
        linarith
      · simp only [hx, hy, and_false, ↓reduceIte]
        have hgy : g y = 0 := Set.indicator_of_notMem hy f
        rw [hgy, sub_zero]
        exact le_add_of_nonneg_right bot_le
    · by_cases hy : y ∈ K
      · simp only [hx, hy, false_and, ↓reduceIte]
        have hgx : g x = 0 := Set.indicator_of_notMem hx f
        rw [hgx, zero_sub, abs_neg]
        exact le_add_of_nonneg_left bot_le
      · simp only [hx, hy, and_false, ↓reduceIte]
        have hgx : g x = 0 := Set.indicator_of_notMem hx f
        have hgy : g y = 0 := Set.indicator_of_notMem hy f
        simp [hgx, hgy, Real.zero_rpow hp0.ne']
  have htsum_split :
      (∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1 - g xy.2| ^ p)) ≤
        (∑' xy : X × X,
          if xy.1 ∈ K ∧ xy.2 ∈ K then ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.1| ^ p))
          else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1| ^ p)) +
        (∑' xy : X × X,
          if xy.1 ∈ K ∧ xy.2 ∈ K then ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.2| ^ p))
          else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.2| ^ p)) := by
    rw [← tsum_add]
    refine tsum_le_tsum fun ⟨x, y⟩ ↦ ?_
    have h1 := hsharp x y
    by_cases hxy : x ∈ K ∧ y ∈ K
    · simpa [hxy] using h1
    · simpa [hxy] using h1
  have hsymm_eq :
      (∑' xy : X × X,
        if xy.1 ∈ K ∧ xy.2 ∈ K then ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.2| ^ p))
        else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.2| ^ p)) =
      (∑' xy : X × X,
        if xy.1 ∈ K ∧ xy.2 ∈ K then ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.1| ^ p))
        else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1| ^ p)) := by
    rw [← (Equiv.prodComm X X).tsum_eq]
    refine tsum_congr fun ⟨x, y⟩ ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_comm, G.b_symm y x]
  have hhalf_le :
      (∑' xy : X × X,
        if xy.1 ∈ K ∧ xy.2 ∈ K then ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.1| ^ p))
        else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1| ^ p)) ≤
      ENNReal.ofReal ((2 ^ p + 1) * C) * ellPEnergy m p g := by
    rw [tsum_prod', ellPEnergy_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ K
    · have hrow_split :
          (∑' y : X,
            if x ∈ K ∧ y ∈ K then ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p))
            else ENNReal.ofReal (G.b x y * |g x| ^ p)) ≤
          ENNReal.ofReal (2 ^ p * C * |g x| ^ p * m x) +
            ENNReal.ofReal (C * |g x| ^ p * m x) := by
        have hsplit_xy :
            (∑' y : X,
              if x ∈ K ∧ y ∈ K then ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p))
              else ENNReal.ofReal (G.b x y * |g x| ^ p)) ≤
            (∑' y : X, if y ∈ K then ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p)) else 0) +
              (∑' y : X, if y ∉ K then ENNReal.ofReal (G.b x y * |g x| ^ p) else 0) := by
          rw [← tsum_add]
          refine tsum_le_tsum fun y ↦ ?_
          by_cases hy : y ∈ K <;> simp [hx, hy]
        have hsum_in : Summable fun y ↦ if y ∈ K then G.b x y else 0 :=
          (G.summable_b x).of_nonneg_of_le
            (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg])
            (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg])
        have hsum_out : Summable fun y ↦ if y ∉ K then G.b x y else 0 :=
          (G.summable_b x).of_nonneg_of_le
            (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg])
            (fun y ↦ by by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg])
        have h1 : (∑' y : X, if y ∈ K then ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p)) else 0) ≤
            ENNReal.ofReal (2 ^ p * G.deg x * |g x| ^ p) := by
          have heq :
              (fun y ↦ if y ∈ K then ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p)) else 0) =
                fun y ↦ ENNReal.ofReal ((if y ∈ K then G.b x y else 0) * (2 ^ p * |g x| ^ p)) := by
            ext y
            by_cases hy : y ∈ K
            · simp only [hy, ↓reduceIte]
              congr 1
              ring
            · simp [hy]
          have hnn1 : ∀ y, 0 ≤ (if y ∈ K then G.b x y else 0) * (2 ^ p * |g x| ^ p) := fun y ↦
            mul_nonneg (by by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg])
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (abs_nonneg _) _))
          rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn1 (hsum_in.mul_right _), tsum_mul_right]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_deg : (∑' y, if y ∈ K then G.b x y else 0) ≤ G.deg x := by
            rw [WeightedGraph.deg_def]
            refine hsum_in.tsum_le_tsum (fun y ↦ ?_) (G.summable_b x)
            by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg]
          calc (∑' y, if y ∈ K then G.b x y else 0) * (2 ^ p * |g x| ^ p)
              ≤ G.deg x * (2 ^ p * |g x| ^ p) :=
                mul_le_mul_of_nonneg_right hle_deg
                  (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (abs_nonneg _) _))
            _ = 2 ^ p * G.deg x * |g x| ^ p := by ring
        have h2 : (∑' y : X, if y ∉ K then ENNReal.ofReal (G.b x y * |g x| ^ p) else 0) ≤
            ENNReal.ofReal (G.deg x * |g x| ^ p) := by
          have heq : (fun y ↦ if y ∉ K then ENNReal.ofReal (G.b x y * |g x| ^ p) else 0) =
              fun y ↦ ENNReal.ofReal ((if y ∉ K then G.b x y else 0) * |g x| ^ p) := by
            ext y
            by_cases hy : y ∈ K <;> simp [hy]
          have hnn2 : ∀ y, 0 ≤ (if y ∉ K then G.b x y else 0) * |g x| ^ p := fun y ↦
            mul_nonneg (by by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg])
              (Real.rpow_nonneg (abs_nonneg _) _)
          rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn2 (hsum_out.mul_right _), tsum_mul_right]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_deg : (∑' y, if y ∉ K then G.b x y else 0) ≤ G.deg x := by
            rw [WeightedGraph.deg_def]
            refine hsum_out.tsum_le_tsum (fun y ↦ ?_) (G.summable_b x)
            by_cases hy : y ∈ K <;> simp [hy, G.b_nonneg]
          exact mul_le_mul_of_nonneg_right hle_deg (Real.rpow_nonneg (abs_nonneg _) _)
        have hdeg_le : G.deg x ≤ C * m x := hdeg x hx
        have h1' :
            (∑' y : X, if y ∈ K then ENNReal.ofReal (2 ^ p * (G.b x y * |g x| ^ p)) else 0) ≤
              ENNReal.ofReal (2 ^ p * C * |g x| ^ p * m x) := by
          refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
          calc 2 ^ p * G.deg x * |g x| ^ p
              ≤ 2 ^ p * (C * m x) * |g x| ^ p := by gcongr
            _ = 2 ^ p * C * |g x| ^ p * m x := by ring
        have h2' : (∑' y : X, if y ∉ K then ENNReal.ofReal (G.b x y * |g x| ^ p) else 0) ≤
            ENNReal.ofReal (C * |g x| ^ p * m x) := by
          refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
          calc G.deg x * |g x| ^ p
              ≤ (C * m x) * |g x| ^ p := by gcongr
            _ = C * |g x| ^ p * m x := by ring
        exact hsplit_xy.trans (add_le_add h1' h2')
      refine hrow_split.trans ?_
      have hpos1 : 0 ≤ 2 ^ p * C * |g x| ^ p * m x :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hC)
          (Real.rpow_nonneg (abs_nonneg _) _)) (hm x).le
      have hpos2 : 0 ≤ C * |g x| ^ p * m x :=
        mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)) (hm x).le
      rw [← ENNReal.ofReal_add hpos1 hpos2,
        ← ENNReal.ofReal_mul (mul_nonneg
          (add_nonneg (Real.rpow_nonneg zero_le_two _) zero_le_one) hC)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    · have hgx : g x = 0 := Set.indicator_of_notMem hx f
      simp [hx, hgx, Real.zero_rpow hp0.ne']
  rw [pEnergyENN_def, ← ENNReal.ofReal_inv_of_pos hp0]
  calc (ENNReal.ofReal p⁻¹) * ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1 - g xy.2| ^ p)
      ≤ (ENNReal.ofReal p⁻¹) *
          (2 * ENNReal.ofReal ((2 ^ p + 1) * C) * ellPEnergy m p g) := by
        refine mul_le_mul_right ?_ _
        calc ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1 - g xy.2| ^ p)
            ≤ (∑' xy : X × X,
                if xy.1 ∈ K ∧ xy.2 ∈ K then
                  ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.1| ^ p))
                else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1| ^ p)) +
              (∑' xy : X × X,
                if xy.1 ∈ K ∧ xy.2 ∈ K then
                  ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.1| ^ p))
                else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1| ^ p)) := by
              simpa only [hsymm_eq] using htsum_split
          _ = 2 * ∑' xy : X × X,
                if xy.1 ∈ K ∧ xy.2 ∈ K then
                  ENNReal.ofReal (2 ^ p * (G.b xy.1 xy.2 * |g xy.1| ^ p))
                else ENNReal.ofReal (G.b xy.1 xy.2 * |g xy.1| ^ p) := (two_mul _).symm
          _ ≤ 2 * (ENNReal.ofReal ((2 ^ p + 1) * C) * ellPEnergy m p g) :=
              mul_le_mul_right hhalf_le 2
          _ = 2 * ENNReal.ofReal ((2 ^ p + 1) * C) * ellPEnergy m p g := by ring
    _ = ENNReal.ofReal ((2 ^ (p + 1) + 2) * C / p) * ellPEnergy m p g := by
        rw [← mul_assoc]
        congr 1
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le)]
        congr 1
        rw [Real.rpow_add zero_lt_two p 1, Real.rpow_one]
        ring

/-- Lemma 3.6 (real $p$-energy bound): if `deg / m ≤ C` on `K` and `f ∈ ℓ^p(X, m)` with
`supp f ⊆ K`, then `pEnergy G p f ≤ ((2 ^ (p + 1) + 2) * C / p) * ∑' x, |f x|^p * m x`. -/
theorem pEnergy_indicator_le_of_deg_div_le (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 ≤ p) {K : Set X} {C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ x ∈ K, G.deg x ≤ C * m x) {f : X → ℝ} (hsupp : Function.support f ⊆ K)
    (hf : MemEllP m p f) :
    pEnergy G p f ≤ ((2 ^ (p + 1) + 2) * C / p) * ∑' x, |f x| ^ p * m x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hind : K.indicator f = f := Set.indicator_eq_self.mpr hsupp
  have hENN := pEnergyENN_indicator_le_of_deg_div_le G hm hp hC hdeg f
  rw [hind] at hENN
  have hsum : Summable fun x ↦ |f x| ^ p * m x := (memEllP_iff_summable hm p f).mp hf
  have htop : ENNReal.ofReal ((2 ^ (p + 1) + 2) * C / p) * ellPEnergy m p f ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((memEllP_def m p f).mp hf).ne
  have hreal := ENNReal.toReal_mono htop hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ellPEnergy_eq_ofReal_tsum (fun x ↦ (hm x).le) p hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le), ← pEnergy_def] at hreal
  exact hreal

/-- Lemma 3.6 (Sobolev inclusion): if `deg / m` is bounded on `K`, then every `f ∈ ℓ^p(X, m)`
supported in `K` belongs to `H_0^{1,p}(X, m)`. -/
theorem inH01p_of_support_subset_deg_div_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 ≤ p) {K : Set X} {C : ℝ}
    (hdeg : ∀ x ∈ K, G.deg x ≤ C * m x) {f : X → ℝ} (hsupp : Function.support f ⊆ K)
    (hf : MemEllP m p f) :
    InH01p G m p f := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hdeg' : ∀ x ∈ K, G.deg x ≤ max C 0 * m x := fun x hx ↦
    (hdeg x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hm x).le)
  have hE : HasFiniteEnergy G p f := by
    rw [hasFiniteEnergy_def]
    have hENN := pEnergyENN_indicator_le_of_deg_div_le G hm hp hC hdeg' f
    rw [Set.indicator_eq_self.mpr hsupp] at hENN
    exact lt_of_le_of_lt hENN (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((memEllP_def m p f).mp hf))
  have hin : InH1p G m p f := ⟨hE, hf⟩
  have hsum_f : Summable fun x ↦ |f x| ^ p * m x := (memEllP_iff_summable hm p f).mp hf
  have hS_count : (Function.support f).Countable := by
    have hsum_abs : Summable fun x ↦ |f x| ^ p * m x := hsum_f
    have hsub : Function.support f ⊆ Function.support fun x ↦ |f x| ^ p * m x := fun x hx ↦ by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      exact mul_ne_zero ((Real.rpow_ne_zero (abs_nonneg _) hp0.ne').mpr (abs_ne_zero.mpr hx))
        (hm x).ne'
    exact hsum_abs.countable_support.mono hsub
  rcases eq_empty_or_nonempty (Function.support f) with hsf | hsf
  · have hf0 : f = 0 := Function.support_eq_empty_iff.mp hsf
    subst hf0
    exact inH01p_of_finite_support G m hp (by simp)
  obtain ⟨enum, henum⟩ := hS_count.exists_surjective hsf
  let A : ℕ → Finset X := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ (enum k : X))
  let φ : ℕ → X → ℝ := fun n ↦ (A n : Set X).indicator f
  have hsupp_φ : ∀ n, Set.Finite (Function.support (φ n)) := fun n ↦
    (A n).finite_toSet.subset (Set.support_indicator_subset)
  have hin_φ : ∀ n, InH1p G m p (φ n) := fun n ↦
    ⟨H1p.hasFiniteEnergy_of_finite_support G hp0 (hsupp_φ n),
     H1p.memEllP_of_finite_support m hp0 (hsupp_φ n)⟩
  have hdiff_supp : ∀ n, Function.support (f - φ n) ⊆ K := fun n x hx ↦ by
    apply hsupp
    simp only [Function.mem_support, ne_eq, Pi.sub_apply, φ] at hx ⊢
    by_contra hx0
    apply hx
    simp [hx0]
  have hdiff_mem : ∀ n, MemEllP m p (f - φ n) := fun n ↦ by
    rw [memEllP_iff_summable hm p]
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le) (fun x ↦ ?_) hsum_f
    have hle : |f x - φ n x| ≤ |f x| := by
      by_cases hxA : x ∈ A n
      · simp [φ, Set.indicator_of_mem (Finset.mem_coe.mpr hxA)]
      · simp [φ, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hxA)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hle hp0.le) (hm x).le
  have hdom : ∀ n x, |φ n x| ≤ |f x| := fun n x ↦ by
    by_cases hxA : x ∈ A n
    · simp [φ, Set.indicator_of_mem (Finset.mem_coe.mpr hxA)]
    · simp [φ, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hxA)]
  have hpt : ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) := fun x ↦ by
    by_cases hxf : x ∈ Function.support f
    · obtain ⟨k, hk⟩ := henum ⟨x, hxf⟩
      have hxk : (enum k : X) = x := congrArg Subtype.val hk
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨k, fun n hn ↦ ?_⟩
      have hxA : x ∈ A n := Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hxk⟩
      exact (Set.indicator_of_mem (Finset.mem_coe.mpr hxA) f).symm
    · have hx0 : f x = 0 := by simpa [Function.mem_support] using hxf
      refine tendsto_const_nhds.congr fun n ↦ ?_
      by_cases hxA : x ∈ A n
      · simp [φ, Set.indicator_of_mem (Finset.mem_coe.mpr hxA), hx0]
      · simp [φ, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hxA), hx0]
  have hell_tend : Tendsto (fun n ↦ ellPNorm m p (f - φ n) ^ p) atTop (𝓝 0) :=
    tendsto_ellPNorm_of_dominated hm hp0 hf hdom hpt
  have hQ_tend : Tendsto (fun n ↦ pEnergy G p (f - φ n)) atTop (𝓝 0) := by
    let Mconst := (2 ^ (p + 1) + 2) * max C 0 / p
    have hmul0 : Tendsto (fun n ↦ Mconst * ellPNorm m p (f - φ n) ^ p) atTop (𝓝 0) := by
      simpa using hell_tend.const_mul Mconst
    refine squeeze_zero (fun n ↦ pEnergy_nonneg _ _ _) (fun n ↦ ?_) hmul0
    have hsum_n := (memEllP_iff_summable hm p (f - φ n)).mp (hdiff_mem n)
    have h1 := pEnergy_indicator_le_of_deg_div_le G hm hp hC hdeg' (hdiff_supp n) (hdiff_mem n)
    rwa [← ellPNorm_rpow_eq_tsum (fun x ↦ (hm x).le) hp0 hsum_n] at h1
  refine ⟨hin, φ, hsupp_φ, hin_φ, ?_⟩
  simpa using hQ_tend.add hell_tend

end BoundedDegreeSubsets

end Papers.arxiv_2303_07092
