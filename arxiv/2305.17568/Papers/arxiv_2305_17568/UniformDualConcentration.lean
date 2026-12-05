module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17568/README.md.
-/

public import Papers.arxiv_2305_17568.PrimalDualConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Simultaneous Uniform-Dual Batch Concentration and Sample-Complexity Scalings

Formalization of the simultaneous uniform-dual single-batch estimator concentration bound
(`prop_estimators_uniform_dual`) and the $\mathcal{O}(\epsilon^2)$ / $\mathcal{O}(\epsilon)$
sample-complexity error scalings (`estimatorEps_sample_bounds`) for Donghao Ying, Yunkai Zhang,
Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe
Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.prop_estimators_uniform_dual`: single-batch high-probability
  concentration bound holding simultaneously for all $\mu \in \mathbb{R}^n$ and all
  $\mu' \in \mathcal{U} = [0, \overline{\mu}]^n$, resolving the batch-dependence of $\mu^{t+1}$
  in `app/appendix4.tex:520–530`.
* `Papers.arxiv_2305_17568.estimatorEps_sample_bounds`: elimination of $\log(1/\delta)$ from
  `estimatorEps1`, `estimatorEpsMu`, `estimatorEps2`, and `estimatorEpsTheta` under the
  Theorem 4.6 parameter scalings.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`, Appendix D (`app/appendix4.tex`, lines 294–563).

## Formalization Notes

- In `app/appendix4.tex` lines 520–530, $\mathcal{T}_2$ applies concentration to $\mathcal{L}_i^t$
  conditioned on $\mathcal{F}^{t-1}$, although $\mu^{t+1}$ depends on the same batch
  $\mathcal{B}^t$; `prop_estimators_uniform_dual` repairs this using linearity in $\mu^{t+1}$ and
  a union bound over $\mathcal{N}_i^\kappa$.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section UniformDualConcentration

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

private theorem sum_fin_pow_le_inv_one_sub {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (H : ℕ) :
    ∑ k : Fin H, γ ^ (k : ℕ) ≤ (1 - γ)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ γ ^ k), geom_sum_eq hγ₁.ne]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hγH : 0 ≤ γ ^ H := pow_nonneg hγ₀ H
  have heq : (γ ^ H - 1) / (γ - 1) = (1 - γ ^ H) * (1 - γ)⁻¹ := by
    have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
    field_simp [h1γ.ne', hγ1]; ring
  rw [heq]; nlinarith [inv_nonneg.mpr h1γ.le]

private theorem localOccL2Norm_eq_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    localOccL2Norm v = ‖WithLp.toLp 2 v‖ := by
  rw [localOccL2Norm_def, PiLp.norm_eq_of_L2]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private def occIndVec (i : Fin n) (sa : GlobalState S × GlobalAction A) :
    EuclideanSpace ℝ (S i × A i) :=
  WithLp.toLp 2 fun p : S i × A i ↦
    @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) 1 0

private theorem norm_occIndVec_le_one (i : Fin n) (sa : GlobalState S × GlobalAction A) :
    ‖occIndVec i sa‖ ≤ 1 := by
  classical
  have hsq : ‖occIndVec i sa‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrew : ∀ p : S i × A i,
        ‖(occIndVec i sa).ofLp p‖ ^ 2 = if p = (sa.1 i, sa.2 i) then (1 : ℝ) else 0 := fun p ↦ by
      have hp : (sa.1 i = p.1 ∧ sa.2 i = p.2) ↔ p = (sa.1 i, sa.2 i) :=
        ⟨fun h ↦ Prod.ext h.1.symm h.2.symm,
          fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩
      change ‖@ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) 1 0‖ ^ 2 = _
      rw [ite_congr (propext hp) (fun _ ↦ rfl) (fun _ ↦ rfl)]; split_ifs <;> norm_num
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  nlinarith [norm_nonneg (occIndVec i sa)]

omit [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] in
private theorem sum_occIndVec_eq_trajLocalOccupancy (i : Fin n) (γ : ℝ) {H : ℕ}
    (τ : Fin H → GlobalState S × GlobalAction A) :
    (∑ k : Fin H, (γ ^ (k : ℕ)) • occIndVec i (τ k)) =
      WithLp.toLp 2 (trajLocalOccupancy i γ τ) := by
  ext p; rw [WithLp.ofLp_sum, Finset.sum_apply, trajLocalOccupancy_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (γ ^ (k : ℕ)) *
      @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) 1 0 =
    @ite ℝ ((τ k).1 i = p.1 ∧ (τ k).2 i = p.2) (Classical.propDecidable _) (γ ^ (k : ℕ)) 0
  split_ifs <;> ring

private theorem prob_empiricalLocalOccupancy_delta {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    {B H : ℕ} (hB : 0 < B) {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < 1) :
    let μ₀ := ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist (globalPolicy π) H
    let P_B : Measure (Fin B → Fin H → GlobalState S × GlobalAction A) :=
      Measure.pi (fun _ : Fin B ↦ μ₀.toMeasure)
    1 - δ₁ ≤ P_B.real { batch | localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
        fun p ↦ localOccupancy mdp π i p.1 p.2) ≤ estimatorEps1 mdp.discount δ₁ B H } := by
  intro μ₀ P_B
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  let Φ : (Fin H → GlobalState S × GlobalAction A) → EuclideanSpace ℝ (S i × A i) :=
    fun τ ↦ WithLp.toLp 2 (trajLocalOccupancy i mdp.discount τ)
  let EΦ : EuclideanSpace ℝ (S i × A i) := ∑ τ, (μ₀ τ).toReal • Φ τ
  let lamStar : EuclideanSpace ℝ (S i × A i) :=
    WithLp.toLp 2 (fun p ↦ localOccupancy mdp π i p.1 p.2)
  have hΦ_bdd : ∀ τ, ‖Φ τ‖ ≤ (1 - mdp.discount)⁻¹ := fun τ ↦ by
    rw [← localOccL2Norm_eq_norm_toLp]
    exact localOccL2Norm_trajLocalOccupancy_le i mdp.discount_nonneg mdp.discount_lt_one τ
  have hbias : ‖EΦ - lamStar‖ ≤ mdp.discount ^ H / (1 - mdp.discount) := by
    have h1 := ProbabilityTheory.norm_sum_trajectoryPMF_sub_sum_policyOccupancyFlow_le
      mdp.globalTransition mdp.initDist mdp.discount_nonneg mdp.discount_lt_one
      (globalPolicy π) H (norm_occIndVec_le_one i)
    have hE : (∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • occIndVec i (τ k)) = EΦ :=
      Finset.sum_congr rfl fun τ _ ↦ by rw [sum_occIndVec_eq_trajLocalOccupancy]
    have hL : (∑ sa : GlobalState S × GlobalAction A,
        ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
          mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal) (globalPolicy π) sa •
            occIndVec i sa) = lamStar := by
      ext p; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [← globalOccupancy_def]
      dsimp only [lamStar]; rw [localOccupancy_def]; refine Finset.sum_congr rfl fun sa _ ↦ ?_
      change globalOccupancy mdp π sa *
          @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) 1 0 =
        @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _)
          (globalOccupancy mdp π sa) 0
      split_ifs <;> ring
    rw [hE, hL, one_mul] at h1; exact h1
  have hconc := prob_empiricalMean_hilbert_norm_sq_le μ₀ hB Φ
    (inv_nonneg.mpr h1γ.le) hΦ_bdd hδ₁_pos hδ₁_lt
  refine hconc.trans (measureReal_mono fun batch hbatch ↦ ?_)
  rw [Set.mem_ofPred_eq] at hbatch ⊢
  have hdiff_norm : localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
      fun p ↦ localOccupancy mdp π i p.1 p.2) =
      ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ := by
    rw [localOccL2Norm_eq_norm_toLp]; congr 1; ext p
    simp only [Φ, empiricalLocalOccupancy_def, lamStar, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hdiff_norm, estimatorEps1_def]
  have htri : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ ^ 2 ≤
      2 * ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ‖ ^ 2 + 2 * ‖EΦ - lamStar‖ ^ 2 := by
    have h1 : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ ≤
        ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ‖ + ‖EΦ - lamStar‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ) (EΦ - lamStar)
    have hsq := sq_le_sq'
      (by linarith [norm_nonneg (((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar)]) h1
    nlinarith [sq_nonneg (‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - EΦ‖ - ‖EΦ - lamStar‖)]
  have hbias_sq : ‖EΦ - lamStar‖ ^ 2 ≤ (mdp.discount ^ H / (1 - mdp.discount)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (EΦ - lamStar)]) hbias
  refine Real.le_sqrt_of_sq_le ((by linarith [hbatch, hbias_sq] :
    ‖((B : ℝ)⁻¹ • ∑ b : Fin B, Φ (batch b)) - lamStar‖ ^ 2 ≤
      2 * ((2 - 8 * Real.log δ₁) * ((1 - mdp.discount)⁻¹) ^ 2 / (B : ℝ)) +
        2 * (mdp.discount ^ H / (1 - mdp.discount)) ^ 2).trans_eq ?_)
  have hpow : (mdp.discount ^ H) ^ 2 = mdp.discount ^ (2 * H) := by rw [← pow_mul, mul_comm H 2]
  rw [div_pow, hpow]; field_simp [h1γ.ne', hBpos.ne']; ring

private theorem abs_sub_le_mul_localOccL2Norm_subsimplex {Si Ai : Type*} [Fintype Si]
    [Fintype Ai] {γ M_r : ℝ} {u : (Si × Ai → ℝ) → ℝ}
    (hdiff : ∀ lam ∈ localOccupancySubsimplex Si Ai γ, DifferentiableAt ℝ u lam)
    (hgrad : ∀ lam ∈ localOccupancySubsimplex Si Ai γ, localOccL2Norm (eucGrad u lam) ≤ M_r)
    {lam₁ lam₂ : Si × Ai → ℝ} (h₁ : lam₁ ∈ localOccupancySubsimplex Si Ai γ)
    (h₂ : lam₂ ∈ localOccupancySubsimplex Si Ai γ) :
    |u lam₁ - u lam₂| ≤ M_r * localOccL2Norm (lam₁ - lam₂) := by
  let seg : ℝ → (Si × Ai → ℝ) := fun t ↦ lam₂ + t • (lam₁ - lam₂)
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ localOccupancySubsimplex Si Ai γ := by
    intro t ⟨ht0, ht1⟩
    have heq : seg t = (1 - t) • lam₂ + t • lam₁ := by
      ext p; simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [heq]; exact convex_localOccupancySubsimplex Si Ai γ h₂ h₁ (sub_nonneg.mpr ht1) ht0 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t' ↦ u (seg t')) (fderiv ℝ u (seg t) (lam₁ - lam₂)) (Set.Icc 0 1) t :=
    fun t ht ↦ ((hdiff _ (hseg_mem t ht)).hasFDerivAt.comp_hasDerivAt t (by
      simpa [seg] using
        ((hasDerivAt_id t).smul_const (lam₁ - lam₂)).const_add lam₂)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (seg t) (lam₁ - lam₂)‖ ≤ M_r * localOccL2Norm (lam₁ - lam₂) := fun t ht ↦ by
    rw [Real.norm_eq_abs, fderiv_eq_sum_eucGrad_mul]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Si × Ai))
      (fun p ↦ eucGrad u (seg t) p) (fun p ↦ (lam₁ - lam₂) p)
    rw [← localOccL2Norm_sq, ← localOccL2Norm_sq, ← mul_pow, ← sq_abs] at hsq
    have hcs : |∑ p : Si × Ai, eucGrad u (seg t) p * (lam₁ - lam₂) p| ≤
        localOccL2Norm (eucGrad u (seg t)) * localOccL2Norm (lam₁ - lam₂) := by
      nlinarith [abs_nonneg (∑ p : Si × Ai, eucGrad u (seg t) p * (lam₁ - lam₂) p),
        mul_nonneg (localOccL2Norm_nonneg (eucGrad u (seg t)))
          (localOccL2Norm_nonneg (lam₁ - lam₂))]
    exact hcs.trans (mul_le_mul_of_nonneg_right (hgrad _ (hseg_mem t ht)) (localOccL2Norm_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h1s : seg 1 = lam₁ := by simp [seg]
  have h0s : seg 0 = lam₂ := by simp [seg]
  rw [h1s, h0s, Real.norm_eq_abs] at hmvt; simpa using hmvt

private theorem norm_sq_add_four_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have htri : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b + c + d)]) htri
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

private def pgTermF (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (θ : GlobalParam Θ)
    (Qf : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) : Θ i :=
  ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • (((1 / (n : ℝ)) *
    ∑ j ∈ kHopNeighbors mdp.graph κ i, Qf j (projState _ (τ k).1, projAction _ (τ k).2)) •
    localScore π i (θ i) (τ k).1 ((τ k).2 i))

private def pgTermG (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (θ : GlobalParam Θ)
    (Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i j : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) : Θ i :=
  ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • (((1 / (n : ℝ)) *
    Qg j (projState _ (τ k).1, projAction _ (τ k).2)) •
    localScore π i (θ i) (τ k).1 ((τ k).2 i))

private theorem trajPolicyGradTerm_eq_split (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) :
    trajPolicyGradTerm mdp π κ θ μ Qf Qg i τ =
      pgTermF mdp π κ θ Qf i τ +
        ∑ j ∈ kHopNeighbors mdp.graph κ i, (μ j) • pgTermG mdp π κ θ Qg i j τ := by
  simp only [trajPolicyGradTerm_def, pgTermF, pgTermG, mul_add, Finset.sum_add_distrib, add_smul,
    smul_add]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul]; congr 1; ring

private theorem norm_pgTermF_le (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A)
    (κ : ℕ) (θ : GlobalParam Θ)
    (Qf : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) {M_π B_Q : ℝ}
    (hM_π : 0 ≤ M_π) (hB_Q : 0 ≤ B_Q)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hQf : ∀ j p, |Qf j p| ≤ B_Q) :
    ‖pgTermF mdp π κ θ Qf i τ‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q * M_π / ((n : ℝ) * (1 - mdp.discount)) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  dsimp only [pgTermF]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin H, ‖_‖
      ≤ ∑ k : Fin H, mdp.discount ^ (k : ℕ) *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q / (n : ℝ) * M_π) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg mdp.discount_nonneg _),
          Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hscore (τ k).1 ((τ k).2 i))
          (norm_nonneg _) (by positivity)) (pow_nonneg mdp.discount_nonneg _)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hsum : |∑ j ∈ kHopNeighbors mdp.graph κ i,
              Qf j (projState _ (τ k).1, projAction _ (τ k).2)| ≤
            ((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ kHopNeighbors mdp.graph κ i,
                |Qf j (projState _ (τ k).1, projAction _ (τ k).2)|
              ≤ ∑ _j ∈ kHopNeighbors mdp.graph κ i, B_Q := Finset.sum_le_sum fun j _ ↦ hQf j _
            _ = ((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q := by
                rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    _ = (∑ k : Fin H, mdp.discount ^ (k : ℕ)) *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q / (n : ℝ) * M_π) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - mdp.discount)⁻¹ *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q / (n : ℝ) * M_π) :=
        mul_le_mul_of_nonneg_right
          (sum_fin_pow_le_inv_one_sub mdp.discount_nonneg mdp.discount_lt_one H) (by positivity)
    _ = ((kHopNeighbors mdp.graph κ i).card : ℝ) * B_Q * M_π /
          ((n : ℝ) * (1 - mdp.discount)) := by field_simp [hn.ne', h1γ.ne']

private theorem norm_pgTermG_le (mdp : MultiAgentCMDP n S A) (π : ParamFactorizedPolicy Θ S A)
    (κ : ℕ) (θ : GlobalParam Θ)
    (Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i j : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A) {M_π B_Q : ℝ}
    (hM_π : 0 ≤ M_π) (hB_Q : 0 ≤ B_Q)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hQg : ∀ p, |Qg j p| ≤ B_Q) :
    ‖pgTermG mdp π κ θ Qg i j τ‖ ≤ B_Q * M_π / ((n : ℝ) * (1 - mdp.discount)) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  dsimp only [pgTermG]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin H, ‖_‖
      ≤ ∑ k : Fin H, mdp.discount ^ (k : ℕ) * (B_Q / (n : ℝ) * M_π) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg mdp.discount_nonneg _),
          Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hscore (τ k).1 ((τ k).2 i))
          (norm_nonneg _) (by positivity)) (pow_nonneg mdp.discount_nonneg _)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hQg _) (by positivity)).trans_eq (by ring)
    _ = (∑ k : Fin H, mdp.discount ^ (k : ℕ)) * (B_Q / (n : ℝ) * M_π) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - mdp.discount)⁻¹ * (B_Q / (n : ℝ) * M_π) :=
        mul_le_mul_of_nonneg_right
          (sum_fin_pow_le_inv_one_sub mdp.discount_nonneg mdp.discount_lt_one H) (by positivity)
    _ = B_Q * M_π / ((n : ℝ) * (1 - mdp.discount)) := by field_simp [hn.ne', h1γ.ne']

private theorem abs_kHopQAvg_le {n : ℕ} (N : Finset (Fin n)) (μ : Fin n → ℝ) (qf qg : Fin n → ℝ)
    {B_Q μBar : ℝ} (hμBar : 0 ≤ μBar) (hμ : ∀ j, |μ j| ≤ μBar)
    (hqf : ∀ j, |qf j| ≤ B_Q) (hqg : ∀ j, |qg j| ≤ B_Q) :
    |(1 / (n : ℝ)) * ∑ j ∈ N, (qf j + μ j * qg j)| ≤
      (N.card : ℝ) * (1 + μBar) * B_Q / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / (n : ℝ) * |∑ j ∈ N, (qf j + μ j * qg j)|
        ≤ 1 / (n : ℝ) * ∑ _j ∈ N, ((1 + μBar) * B_Q) := mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            have habs : |qf j + μ j * qg j| ≤ |qf j| + |μ j| * |qg j| := by
              rw [← abs_mul]; exact abs_add_le _ _
            exact habs.trans (add_le_add (hqf j)
              (mul_le_mul (hμ j) (hqg j) (abs_nonneg _) hμBar) |>.trans_eq (by ring))))
          (by positivity)
      _ = (N.card : ℝ) * (1 + μBar) * B_Q / (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem norm_trajPolicyGradTerm_sub_le (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf₁ Qg₁ Qf₂ Qg₂ : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    (i : Fin n) {H : ℕ} (τ : Fin H → GlobalState S × GlobalAction A)
    {M_π μBar ΔQ : ℝ} (hM_π : 0 ≤ M_π) (hμBar : 0 ≤ μBar) (hΔQ : 0 ≤ ΔQ)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar)
    (hQf : ∀ j p, |Qf₁ j p - Qf₂ j p| ≤ ΔQ) (hQg : ∀ j p, |Qg₁ j p - Qg₂ j p| ≤ ΔQ) :
    ‖trajPolicyGradTerm mdp π κ θ μ Qf₁ Qg₁ i τ -
        trajPolicyGradTerm mdp π κ θ μ Qf₂ Qg₂ i τ‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
        ((n : ℝ) * (1 - mdp.discount)) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  rw [trajPolicyGradTerm_def, trajPolicyGradTerm_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin H, ‖_‖
      ≤ ∑ k : Fin H, mdp.discount ^ (k : ℕ) *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * ΔQ / (n : ℝ) * M_π) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (pow_nonneg mdp.discount_nonneg _), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg mdp.discount_nonneg _)
        have hrew : (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              (Qf₁ j (projState _ (τ k).1, projAction _ (τ k).2) +
                μ j * Qg₁ j (projState _ (τ k).1, projAction _ (τ k).2)) -
            (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              (Qf₂ j (projState _ (τ k).1, projAction _ (τ k).2) +
                μ j * Qg₂ j (projState _ (τ k).1, projAction _ (τ k).2)) =
            (1 / (n : ℝ)) * ∑ j ∈ kHopNeighbors mdp.graph κ i,
              ((Qf₁ j (projState _ (τ k).1, projAction _ (τ k).2) -
                  Qf₂ j (projState _ (τ k).1, projAction _ (τ k).2)) +
                μ j * (Qg₁ j (projState _ (τ k).1, projAction _ (τ k).2) -
                  Qg₂ j (projState _ (τ k).1, projAction _ (τ k).2))) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
        rw [hrew]
        exact mul_le_mul (abs_kHopQAvg_le _ μ _ _ hμBar hμ (fun j ↦ hQf j _)
          (fun j ↦ hQg j _)) (hscore (τ k).1 ((τ k).2 i)) (norm_nonneg _) (by positivity)
    _ = (∑ k : Fin H, mdp.discount ^ (k : ℕ)) *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * ΔQ / (n : ℝ) * M_π) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - mdp.discount)⁻¹ *
          (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * ΔQ / (n : ℝ) * M_π) :=
        mul_le_mul_of_nonneg_right
          (sum_fin_pow_le_inv_one_sub mdp.discount_nonneg mdp.discount_lt_one H) (by positivity)
    _ = ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
          ((n : ℝ) * (1 - mdp.discount)) := by field_simp [hn.ne', h1γ.ne']

private theorem norm_empiricalPolicyGrad_sub_le (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (Qf₁ Qg₁ Qf₂ Qg₂ : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ)
    {B H : ℕ} (hB : 0 < B) (batch : Fin B → Fin H → GlobalState S × GlobalAction A)
    (i : Fin n) {M_π μBar ΔQ : ℝ} (hM_π : 0 ≤ M_π) (hμBar : 0 ≤ μBar) (hΔQ : 0 ≤ ΔQ)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar)
    (hQf : ∀ j p, |Qf₁ j p - Qf₂ j p| ≤ ΔQ) (hQg : ∀ j p, |Qg₁ j p - Qg₂ j p| ≤ ΔQ) :
    ‖empiricalPolicyGrad mdp π κ θ μ Qf₁ Qg₁ batch i -
        empiricalPolicyGrad mdp π κ θ μ Qf₂ Qg₂ batch i‖ ≤
      ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
        ((n : ℝ) * (1 - mdp.discount)) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [empiricalPolicyGrad_apply, empiricalPolicyGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
    norm_trajPolicyGradTerm_sub_le mdp π κ θ μ Qf₁ Qg₁ Qf₂ Qg₂ i (batch b) hM_π hμBar hΔQ hscore
      hμ hQf hQg)) (inv_nonneg.mpr hBpos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hBpos.ne']

private theorem norm_sum_trajPolicyGradTerm_sub_truncated_le
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n) (H : ℕ)
    {M_r M_π μBar : ℝ} (hMr : 0 ≤ M_r) (hμBar : 0 ≤ μBar)
    (hf : ∀ j p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hg : ∀ j p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π) (hμ : ∀ j, |μ j| ≤ μBar) :
    let μ₀ := ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
      (globalPolicy (evalParamPolicy π θ)) H
    let Qf : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j p ↦ truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
    let Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j p ↦ truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
    ‖(∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • trajPolicyGradTerm mdp π κ θ μ Qf Qg i τ) -
      truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i‖ ≤
      mdp.discount ^ H * ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
        ((n : ℝ) * (1 - mdp.discount) ^ 2) := by
  intro μ₀ Qf Qg
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  let vec : GlobalState S × GlobalAction A → Θ i := fun sa ↦ ((1 / (n : ℝ)) *
      ∑ j ∈ kHopNeighbors mdp.graph κ i, (Qf j (projState _ sa.1, projAction _ sa.2) +
        μ j * Qg j (projState _ sa.1, projAction _ sa.2))) • localScore π i (θ i) sa.1 (sa.2 i)
  have hvec_bdd : ∀ sa : GlobalState S × GlobalAction A,
      ‖vec sa‖ ≤ ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
        ((n : ℝ) * (1 - mdp.discount)) := fun sa ↦ by
    dsimp only [vec]; rw [norm_smul, Real.norm_eq_abs]
    have hq := abs_kHopQAvg_le (kHopNeighbors mdp.graph κ i) μ
      (fun j ↦ Qf j (projState _ sa.1, projAction _ sa.2))
      (fun j ↦ Qg j (projState _ sa.1, projAction _ sa.2)) hμBar hμ
      (fun j ↦ abs_truncatedShadowQValue_le j (prob.f j) mdp κ _ sBar aBar (hf j) _ _)
      (fun j ↦ abs_truncatedShadowQValue_le j (prob.g j) mdp κ _ sBar aBar (hg j) _ _)
    exact (mul_le_mul hq (hscore sa.1 (sa.2 i)) (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hn.ne', h1γ.ne'])
  have htrunc := ProbabilityTheory.norm_sum_trajectoryPMF_sub_sum_policyOccupancyFlow_le
    mdp.globalTransition mdp.initDist mdp.discount_nonneg mdp.discount_lt_one
    (globalPolicy (evalParamPolicy π θ)) H hvec_bdd
  have hlim : (∑ sa : GlobalState S × GlobalAction A,
      ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal)
        (globalPolicy (evalParamPolicy π θ)) sa • vec sa) =
      truncatedPolicyGrad mdp prob π κ θ μ sBar aBar i := by
    rw [truncatedPolicyGrad_def, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hoc := globalOccupancy_eq_discountedStateOccupancy_mul mdp (evalParamPolicy π θ) (s, a)
    have hocc : ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s' ↦ (mdp.initDist s').toReal)
        (globalPolicy (evalParamPolicy π θ)) (s, a) =
        (1 - mdp.discount)⁻¹ * (discountedStateOccupancy mdp (evalParamPolicy π θ) s *
          (globalPolicy (evalParamPolicy π θ) s a).toReal) := by
      rw [← globalOccupancy_def]; have hmul := congrArg ((1 - mdp.discount)⁻¹ * ·) hoc
      dsimp at hmul; rwa [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul] at hmul
    dsimp only [vec, Qf, Qg]; simp only [smul_smul]; congr 1; rw [hocc]; ring
  have hsum_eq : (∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • trajPolicyGradTerm mdp π κ θ μ Qf Qg i τ) =
      ∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • ∑ k : Fin H, (mdp.discount ^ (k : ℕ)) • vec (τ k) :=
    Finset.sum_congr rfl fun τ _ ↦ congr_arg _ (trajPolicyGradTerm_def _ _ _ _ _ _ _ _ _)
  rw [hsum_eq]; rw [hlim] at htrunc
  exact htrunc.trans_eq (by field_simp [hn.ne', h1γ.ne'])

private theorem estimatorEps2_combine_eq (c u Mr Mπ L_lam ε₀ ε₁ γ qErr t n B : ℝ) (H : ℕ)
    (hn : n ≠ 0) (h1γ : 1 - γ ≠ 0) (hMr : Mr ≠ 0) (hB : B ≠ 0) :
    4 * ((c * (1 + u) * Mπ * (Mr * ε₀ + L_lam * ε₁ / (1 - γ)) / (n * (1 - γ))) ^ 2 +
        t * (c * (1 + u) * Mr * Mπ / (n * (1 - γ) ^ 2)) ^ 2 / B +
        (γ ^ H * c * (1 + u) * Mr * Mπ / (n * (1 - γ) ^ 2)) ^ 2 +
        ((1 + u) * Mπ * qErr / (1 - γ)) ^ 2) =
      c ^ 2 / n ^ 2 * (4 * ((1 + u) * Mr * Mπ / (1 - γ) ^ 2) ^ 2 *
        (((1 - γ) * ε₀ + L_lam * ε₁ / Mr) ^ 2 + t / B + γ ^ (2 * H))) +
        4 * ((1 + u) * Mπ * qErr / (1 - γ)) ^ 2 := by
  have hpow : γ ^ (2 * H) = (γ ^ H) ^ 2 := by rw [mul_comm 2 H, pow_mul]
  rw [hpow]; field_simp [hn, h1γ, hMr, hB]

/-- **Simultaneous uniform-dual single-batch concentration**: for a fixed $\theta \in \Theta$ and
an $\varepsilon_0$-accurate Q-evaluator table `evalQ`, a single batch of $B$ length-$H$ trajectories
satisfies the occupancy, dual-gradient, and truncated policy-gradient error bounds simultaneously
for **all** $\mu \in \mathbb{R}^n$ and **all** $\mu' \in \mathcal{U} = [0, \overline{\mu}]^n$
with probability at least $1 - n(n + 2)\delta_1$. This repairs the batch-dependent $\mu^{t+1}$
concentration gap in `app/appendix4.tex:520-530`. -/
theorem prop_estimators_uniform_dual [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ)
    (sBar : GlobalState S) (aBar : GlobalAction A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ M_r μBar ε₀ δ₁ qErr : ℝ}
    {B H K_eval : ℕ} (hn : 0 < n) (hB : 0 < B) (hε₀ : 0 < ε₀)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < 1 / ((n : ℝ) * ((n : ℝ) + 2)))
    (hqErr : 0 ≤ qErr) (hμBar : 0 ≤ μBar)
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hMr_pos : 0 < M_r)
    (hMr : ∀ (i : Fin n) (lam : S i × A i → ℝ),
      lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) × SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (hQacc_pt : ∀ θ' ∈ ThetaSet, ∀ (i : Fin n) (r : S i × A i → ℝ),
      ‖evalQ i θ' r K_eval -
        fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ') i κ r sBar aBar p.1 p.2‖ ≤
        ‖r‖ * ε₀)
    (hq_f : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.f j) qErr)
    (hq_g : ∀ j, HasShadowQDecay mdp κ (evalParamPolicy π θ) j (prob.g j) qErr) :
    let P_B : Measure (Fin B → Fin H → GlobalState S × GlobalAction A) :=
      Measure.pi fun _ : Fin B ↦
        (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ)) H).toMeasure
    1 - (n : ℝ) * ((n : ℝ) + 2) * δ₁ ≤ P_B.real
      { batch : Fin B → Fin H → GlobalState S × GlobalAction A |
        (∀ i : Fin n,
          localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
            fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
            estimatorEps1 mdp.discount δ₁ B H) ∧
        (∀ μ : EuclideanSpace ℝ (Fin n),
          ‖empiricalDualGrad prob mdp.discount batch -
            gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
              prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ‖ ^ 2 ≤
            estimatorEpsMu M_r mdp.discount δ₁ n B H) ∧
        (∀ μNext ∈ dualBox n μBar,
          ‖empiricalPolicyGrad mdp π κ θ μNext.ofLp
              (fun j ↦ evalQ j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval)
              (fun j ↦ evalQ j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval)
              batch -
            gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ‖ ^ 2 ≤
            estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₁ qErr B H) } := by
  intro P_B
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hδ₁_lt_one : δ₁ < 1 :=
    hδ₁_lt.trans_le (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hlog_neg : Real.log δ₁ < 0 := Real.log_neg hδ₁_pos hδ₁_lt_one
  have hrad_nn : 0 ≤ (2 - 8 * Real.log δ₁) / (B : ℝ) := div_nonneg (by linarith) hB_pos.le
  obtain ⟨hL_pos, hutil_all⟩ := (hasUtilityLipschitzGrad_iff mdp prob L_lam).mp hutil
  obtain ⟨hM_π_pos, _, hpol_at, _⟩ :=
    (hasBoundedScoreAndSmoothUtilities_iff mdp prob π ThetaSet M_π L_θ).mp hpol
  obtain ⟨hscore_all, _, _⟩ := hpol_at θ hθ
  have hMr_f_ex : ∀ j p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ) p| ≤ M_r :=
    fun j p ↦ by
      rw [shadowReward_def]
      exact (abs_apply_le_localOccL2Norm _ p).trans
        (hMr j _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).1
  have hMr_g_ex : ∀ j p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ) p| ≤ M_r :=
    fun j p ↦ by
      rw [shadowReward_def]
      exact (abs_apply_le_localOccL2Norm _ p).trans
        (hMr j _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).2
  let μ₀ := ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
    (globalPolicy (evalParamPolicy π θ)) H
  let Qhat_f : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
    fun j p ↦ truncatedShadowQValue j (prob.f j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
  let Qhat_g : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
    fun j p ↦ truncatedShadowQValue j (prob.g j) mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
  let M_X : Fin n → ℝ := fun i ↦
    ((kHopNeighbors mdp.graph κ i).card : ℝ) * M_r * M_π / ((n : ℝ) * (1 - mdp.discount) ^ 2)
  let M_Y : ℝ := M_r * M_π / ((n : ℝ) * (1 - mdp.discount) ^ 2)
  let M_G : Fin n → ℝ := fun i ↦
    ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
      ((n : ℝ) * (1 - mdp.discount) ^ 2)
  let EX : ∀ i : Fin n, Θ i := fun i ↦
    ∑ τ : Fin H → GlobalState S × GlobalAction A, (μ₀ τ).toReal • pgTermF mdp π κ θ Qhat_f i τ
  let EY : ∀ i j : Fin n, Θ i := fun i j ↦
    ∑ τ : Fin H → GlobalState S × GlobalAction A, (μ₀ τ).toReal • pgTermG mdp π κ θ Qhat_g i j τ
  let Good₁ : Fin n → Set (Fin B → Fin H → GlobalState S × GlobalAction A) := fun i ↦
    { batch | localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
      fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
      estimatorEps1 mdp.discount δ₁ B H }
  let GoodF : Fin n → Set (Fin B → Fin H → GlobalState S × GlobalAction A) := fun i ↦
    { batch | ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) - EX i‖ ^ 2 ≤
      (2 - 8 * Real.log δ₁) * (M_X i) ^ 2 / (B : ℝ) }
  let GoodG : ∀ i : Fin n, Fin n → Set (Fin B → Fin H → GlobalState S × GlobalAction A) :=
    fun i j ↦
      { batch | ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j‖ ^ 2 ≤
        (2 - 8 * Real.log δ₁) * M_Y ^ 2 / (B : ℝ) }
  have hBad₁ : ∀ i : Fin n, P_B.real (Good₁ i)ᶜ ≤ δ₁ := fun i ↦ by
    have h1 := prob_empiricalLocalOccupancy_delta mdp (evalParamPolicy π θ) i (H := H) hB
      hδ₁_pos hδ₁_lt_one
    have hcomp : P_B.real (Good₁ i)ᶜ = 1 - P_B.real (Good₁ i) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    dsimp only [Good₁] at hcomp; linarith
  have hBadF : ∀ i : Fin n, P_B.real (GoodF i)ᶜ ≤ δ₁ := fun i ↦ by
    have hbdd : ∀ τ : Fin H → GlobalState S × GlobalAction A,
        ‖pgTermF mdp π κ θ Qhat_f i τ‖ ≤ M_X i := fun τ ↦
      (norm_pgTermF_le mdp π κ θ Qhat_f i τ hM_π_pos.le (div_nonneg hMr_pos.le h1γ.le)
        (fun s ai ↦ (hscore_all i s ai).2.2)
        (fun j p ↦ abs_truncatedShadowQValue_le j (prob.f j) mdp κ _ sBar aBar (hMr_f_ex j)
          p.1 p.2)).trans_eq (by dsimp only [M_X]; field_simp [hn_pos.ne', h1γ.ne'])
    have h2 := prob_empiricalMean_hilbert_norm_sq_le μ₀ hB (pgTermF mdp π κ θ Qhat_f i)
      (M := M_X i) (by positivity) hbdd hδ₁_pos hδ₁_lt_one
    have hcomp : P_B.real (GoodF i)ᶜ = 1 - P_B.real (GoodF i) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    dsimp only [GoodF] at hcomp; linarith
  have hBadG : ∀ i j : Fin n, P_B.real (GoodG i j)ᶜ ≤ δ₁ := fun i j ↦ by
    have hbdd : ∀ τ : Fin H → GlobalState S × GlobalAction A,
        ‖pgTermG mdp π κ θ Qhat_g i j τ‖ ≤ M_Y := fun τ ↦
      (norm_pgTermG_le mdp π κ θ Qhat_g i j τ hM_π_pos.le (div_nonneg hMr_pos.le h1γ.le)
        (fun s ai ↦ (hscore_all i s ai).2.2)
        (fun p ↦ abs_truncatedShadowQValue_le j (prob.g j) mdp κ _ sBar aBar (hMr_g_ex j)
          p.1 p.2)).trans_eq (by dsimp only [M_Y]; field_simp [hn_pos.ne', h1γ.ne'])
    have h2 := prob_empiricalMean_hilbert_norm_sq_le μ₀ hB (pgTermG mdp π κ θ Qhat_g i j)
      (M := M_Y) (by positivity) hbdd hδ₁_pos hδ₁_lt_one
    have hcomp : P_B.real (GoodG i j)ᶜ = 1 - P_B.real (GoodG i j) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    dsimp only [GoodG] at hcomp; linarith
  let BadBatch : Set (Fin B → Fin H → GlobalState S × GlobalAction A) :=
    ⋃ i : Fin n, ((Good₁ i)ᶜ ∪ (GoodF i)ᶜ ∪
      ⋃ j : kHopNeighbors mdp.graph κ i, (GoodG i j.1)ᶜ)
  have hGoodBatch : 1 - (n : ℝ) * ((n : ℝ) + 2) * δ₁ ≤ P_B.real BadBatchᶜ := by
    have hBad : P_B.real BadBatch ≤ (n : ℝ) * ((n : ℝ) + 2) * δ₁ := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ ((n : ℝ) + 2) * δ₁)
        fun i _ ↦ ?_).trans_eq ?_
      · have hu1 := measureReal_union_le (μ := P_B) ((Good₁ i)ᶜ ∪ (GoodF i)ᶜ)
          (⋃ j : kHopNeighbors mdp.graph κ i, (GoodG i j.1)ᶜ)
        have hu2 := measureReal_union_le (μ := P_B) (Good₁ i)ᶜ (GoodF i)ᶜ
        have huG : P_B.real (⋃ j : kHopNeighbors mdp.graph κ i, (GoodG i j.1)ᶜ) ≤
            (n : ℝ) * δ₁ := by
          refine (measureReal_iUnion_fintype_le _).trans ?_
          refine (Finset.sum_le_sum fun j _ ↦ hBadG i j.1).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          have hcard : ((kHopNeighbors mdp.graph κ i).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ (kHopNeighbors mdp.graph κ i)).trans_eq
              (Fintype.card_fin n)
          exact mul_le_mul_of_nonneg_right hcard hδ₁_pos.le
        exact (hu1.trans (add_le_add (hu2.trans (add_le_add (hBad₁ i) (hBadF i))) huG)).trans_eq
          (by ring)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  refine hGoodBatch.trans (measureReal_mono fun batch hbatch ↦ ?_)
  have h1 : ∀ i : Fin n, localOccL2Norm (empiricalLocalOccupancy i mdp.discount batch -
      fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) ≤
      estimatorEps1 mdp.discount δ₁ B H := fun i ↦ by
    by_contra hnot; exact hbatch (Set.mem_iUnion.mpr ⟨i, Or.inl (Or.inl hnot)⟩)
  have hF : ∀ i : Fin n,
      ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) - EX i‖ ^ 2 ≤
        (2 - 8 * Real.log δ₁) * (M_X i) ^ 2 / (B : ℝ) := fun i ↦ by
    by_contra hnot; exact hbatch (Set.mem_iUnion.mpr ⟨i, Or.inl (Or.inr hnot)⟩)
  have hG : ∀ i : Fin n, ∀ j ∈ kHopNeighbors mdp.graph κ i,
      ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j‖ ^ 2 ≤
        (2 - 8 * Real.log δ₁) * M_Y ^ 2 / (B : ℝ) := fun i j hj ↦ by
    by_contra hnot
    exact hbatch (Set.mem_iUnion.mpr ⟨i, Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hnot⟩)⟩)
  have hemp_mem : ∀ i : Fin n, empiricalLocalOccupancy i mdp.discount batch ∈
      localOccupancySubsimplex (S i) (A i) mdp.discount := fun i ↦
    empiricalLocalOccupancy_mem_localOccupancySubsimplex i mdp.discount_nonneg mdp.discount_lt_one
      hB batch
  have h2 : ∀ i : Fin n,
      ‖empiricalShadowReward i (prob.f i) mdp.discount batch -
        shadowReward i (prob.f i) mdp (evalParamPolicy π θ)‖ ≤
          L_lam * estimatorEps1 mdp.discount δ₁ B H ∧
      ‖empiricalShadowReward i (prob.g i) mdp.discount batch -
        shadowReward i (prob.g i) mdp (evalParamPolicy π θ)‖ ≤
          L_lam * estimatorEps1 mdp.discount δ₁ B H := fun i ↦ by
    have hlip := (hutil_all i).2 _ (hemp_mem i) _
      (localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ) i)
    rw [empiricalShadowReward_def, empiricalShadowReward_def, shadowReward_def, shadowReward_def]
    exact ⟨hlip.1.trans (mul_le_mul_of_nonneg_left (h1 i) hL_pos.le),
      hlip.2.trans (mul_le_mul_of_nonneg_left (h1 i) hL_pos.le)⟩
  have h3 : ∀ i : Fin n,
      ‖evalQ i θ (empiricalShadowReward i (prob.f i) mdp.discount batch) K_eval - Qhat_f i‖ ≤
          M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₁ B H / (1 - mdp.discount) ∧
      ‖evalQ i θ (empiricalShadowReward i (prob.g i) mdp.discount batch) K_eval - Qhat_g i‖ ≤
          M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₁ B H / (1 - mdp.discount) := by
    have hq_aux : ∀ (i : Fin n) (u : (S i × A i → ℝ) → ℝ),
        localOccL2Norm (empiricalShadowReward i u mdp.discount batch) ≤ M_r →
        ‖empiricalShadowReward i u mdp.discount batch -
            shadowReward i u mdp (evalParamPolicy π θ)‖ ≤
          L_lam * estimatorEps1 mdp.discount δ₁ B H →
        ‖evalQ i θ (empiricalShadowReward i u mdp.discount batch) K_eval -
          fun p ↦ truncatedShadowQValue i u mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2‖ ≤
          M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₁ B H / (1 - mdp.discount) := by
      intro i u hr_bdd hr_err
      let rHat := empiricalShadowReward i u mdp.discount batch
      let rStar := shadowReward i u mdp (evalParamPolicy π θ)
      let Qmid : SubState S (kHopNeighbors mdp.graph κ i) ×
          SubAction A (kHopNeighbors mdp.graph κ i) → ℝ :=
        fun p ↦ truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ rHat sBar aBar p.1 p.2
      let Qst : SubState S (kHopNeighbors mdp.graph κ i) ×
          SubAction A (kHopNeighbors mdp.graph κ i) → ℝ :=
        fun p ↦ truncatedShadowQValue i u mdp κ (evalParamPolicy π θ) sBar aBar p.1 p.2
      have htri : ‖evalQ i θ rHat K_eval - Qst‖ ≤
          ‖evalQ i θ rHat K_eval - Qmid‖ + ‖Qmid - Qst‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (evalQ i θ rHat K_eval - Qmid) (Qmid - Qst)
      have ha : ‖evalQ i θ rHat K_eval - Qmid‖ ≤ M_r * ε₀ :=
        (hQacc_pt θ hθ i rHat).trans (mul_le_mul_of_nonneg_right
          ((pi_norm_le_localOccL2Norm rHat).trans hr_bdd) hε₀.le)
      have hε1 : 0 ≤ estimatorEps1 mdp.discount δ₁ B H := estimatorEps1_nonneg _ _ _ _
      have hb :
          ‖Qmid - Qst‖ ≤ L_lam * estimatorEps1 mdp.discount δ₁ B H / (1 - mdp.discount) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have hsub_q : Qmid p - Qst p =
            truncatedLocalRewardQValue mdp (evalParamPolicy π θ) i κ (rHat - rStar)
              sBar aBar p.1 p.2 := by
          dsimp only [Qmid, Qst]
          rw [truncatedLocalRewardQValue_def, truncatedLocalRewardQValue_def,
            truncatedShadowQValue_def, shadowQValue_def, localRewardQValue_sub]
        rw [hsub_q]
        exact abs_truncatedLocalRewardQValue_le mdp (evalParamPolicy π θ) i κ (rHat - rStar)
          (fun q ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (rHat - rStar) q).trans hr_err)
          sBar aBar p.1 p.2
      exact htri.trans (add_le_add ha hb)
    intro i
    exact ⟨hq_aux i (prob.f i) (by rw [empiricalShadowReward_def]; exact (hMr i _ (hemp_mem i)).1)
        (h2 i).1,
      hq_aux i (prob.g i) (by rw [empiricalShadowReward_def]; exact (hMr i _ (hemp_mem i)).2)
        (h2 i).2⟩
  refine ⟨h1, fun μ ↦ ?_, fun μNext hμNext ↦ ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2, estimatorEpsMu_def]
    calc
      ∑ i : Fin n, ‖(empiricalDualGrad prob mdp.discount batch -
            gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
              prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, ((1 / (n : ℝ)) * (M_r * estimatorEps1 mdp.discount δ₁ B H)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖empiricalDualGrad prob mdp.discount batch i -
            gradient (fun μ' : EuclideanSpace ℝ (Fin n) ↦
              prob.lagrangian mdp (evalParamPolicy π θ) μ'.ofLp) μ i‖ ^ 2 ≤ _
          rw [empiricalDualGrad_apply, gradient_lagrangianParam_dual_apply,
            SafeMARLProblem.constraintValue_def, Real.norm_eq_abs]
          have hrew : 1 / (n : ℝ) * prob.g i (empiricalLocalOccupancy i mdp.discount batch) -
              prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2) / (n : ℝ) =
              1 / (n : ℝ) * (prob.g i (empiricalLocalOccupancy i mdp.discount batch) -
                prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)) := by ring
          rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
          have hg_lip := abs_sub_le_mul_localOccL2Norm_subsimplex
            (fun lam hlam ↦ ((hutil_all i).1 lam hlam).2) (fun lam hlam ↦ (hMr i lam hlam).2)
            (hemp_mem i) (localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ) i)
          have hε1 : 0 ≤ estimatorEps1 mdp.discount δ₁ B H := estimatorEps1_nonneg _ _ _ _
          have habs_le := mul_le_mul_of_nonneg_left
            (hg_lip.trans (mul_le_mul_of_nonneg_left (h1 i) hMr_pos.le))
            (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
          exact sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (by positivity)) habs_le
      _ = (M_r * estimatorEps1 mdp.discount δ₁ B H) ^ 2 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  · have hμNext_abs : ∀ j : Fin n, |μNext.ofLp j| ≤ μBar := fun j ↦ by
      have hj := mem_dualBox_iff.mp hμNext j
      change |μNext j| ≤ μBar; rw [abs_of_nonneg hj.1]; exact hj.2
    let Qtilde_f : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j ↦ evalQ j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval
    let Qtilde_g : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
        SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
      fun j ↦ evalQ j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval
    let ΔQ : ℝ := M_r * ε₀ + L_lam * estimatorEps1 mdp.discount δ₁ B H / (1 - mdp.discount)
    have hΔQ_nn : 0 ≤ ΔQ := by
      dsimp only [ΔQ]; have := estimatorEps1_nonneg mdp.discount δ₁ B H; positivity
    rw [PiLp.norm_sq_eq_of_L2, estimatorEpsTheta_def]
    have hcoord : ∀ i : Fin n,
        ‖(empiricalPolicyGrad mdp π κ θ μNext.ofLp Qtilde_f Qtilde_g batch -
            gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ).ofLp i‖ ^
            2 ≤
          ((kHopNeighbors mdp.graph κ i).card : ℝ) ^ 2 / (n : ℝ) ^ 2 *
              estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₁ B H +
            estimatorEps3 M_π μBar mdp.discount qErr := fun i ↦ by
      let gTilde := empiricalPolicyGrad mdp π κ θ μNext.ofLp Qtilde_f Qtilde_g batch i
      let Li := empiricalPolicyGrad mdp π κ θ μNext.ofLp Qhat_f Qhat_g batch i
      let EL := ∑ τ : Fin H → GlobalState S × GlobalAction A,
        (μ₀ τ).toReal • trajPolicyGradTerm mdp π κ θ μNext.ofLp Qhat_f Qhat_g i τ
      let gHat := truncatedPolicyGrad mdp prob π κ θ μNext.ofLp sBar aBar i
      let gExact := gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μNext.ofLp) θ i
      have h4split : ‖gTilde - gExact‖ ^ 2 ≤
          4 * (‖gTilde - Li‖ ^ 2 + ‖Li - EL‖ ^ 2 + ‖EL - gHat‖ ^ 2 + ‖gHat - gExact‖ ^ 2) := by
        have hsp : gTilde - gExact =
            (gTilde - Li) + (Li - EL) + (EL - gHat) + (gHat - gExact) := by abel
        rw [hsp]; exact norm_sq_add_four_le _ _ _ _
      have hT1 : ‖gTilde - Li‖ ^ 2 ≤ (((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) *
          M_π * ΔQ / ((n : ℝ) * (1 - mdp.discount))) ^ 2 := by
        have hb := norm_empiricalPolicyGrad_sub_le mdp π κ θ μNext.ofLp Qtilde_f Qtilde_g Qhat_f
          Qhat_g hB batch i hM_π_pos.le hμBar hΔQ_nn (fun s ai ↦ (hscore_all i s ai).2.2)
          hμNext_abs
          (fun j p ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Qtilde_f j - Qhat_f j) p).trans
            (h3 j).1)
          (fun j p ↦ (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Qtilde_g j - Qhat_g j) p).trans
            (h3 j).2)
        have hnn : 0 ≤ ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_π * ΔQ /
            ((n : ℝ) * (1 - mdp.discount)) := by positivity
        exact sq_le_sq' (by linarith [norm_nonneg (gTilde - Li)]) hb
      have hT2 : ‖Li - EL‖ ^ 2 ≤ (2 - 8 * Real.log δ₁) * (M_G i) ^ 2 / (B : ℝ) := by
        have hLi_eq : Li =
            ((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) +
              ∑ j ∈ kHopNeighbors mdp.graph κ i,
                (μNext.ofLp j) • ((B : ℝ)⁻¹ • ∑ b : Fin B,
                  pgTermG mdp π κ θ Qhat_g i j (batch b)) := by
          dsimp only [Li]; rw [empiricalPolicyGrad_apply]
          simp_rw [trajPolicyGradTerm_eq_split, Finset.sum_add_distrib, smul_add]
          congr 1
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.smul_sum, smul_comm]
        have hEL_eq : EL = EX i + ∑ j ∈ kHopNeighbors mdp.graph κ i, (μNext.ofLp j) • EY i j := by
          dsimp only [EL, EX, EY]
          simp_rw [trajPolicyGradTerm_eq_split, smul_add, Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun τ _ ↦ smul_comm _ _ _
        let sRad : ℝ := Real.sqrt ((2 - 8 * Real.log δ₁) / (B : ℝ))
        have hX_norm : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) - EX i‖ ≤
            sRad * M_X i := by
          have hsq : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) -
              EX i‖ ^ 2 ≤ (sRad * M_X i) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hrad_nn]
            exact (hF i).trans_eq (by ring)
          nlinarith [norm_nonneg (((B : ℝ)⁻¹ • ∑ b : Fin B,
            pgTermF mdp π κ θ Qhat_f i (batch b)) - EX i),
            mul_nonneg (Real.sqrt_nonneg ((2 - 8 * Real.log δ₁) / (B : ℝ)))
              (by positivity : 0 ≤ M_X i)]
        have hY_norm : ∀ j ∈ kHopNeighbors mdp.graph κ i,
            ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j‖ ≤
              sRad * M_Y := fun j hj ↦ by
          have hsq : ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) -
              EY i j‖ ^ 2 ≤ (sRad * M_Y) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hrad_nn]
            exact (hG i j hj).trans_eq (by ring)
          nlinarith [norm_nonneg (((B : ℝ)⁻¹ • ∑ b : Fin B,
            pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j),
            mul_nonneg (Real.sqrt_nonneg ((2 - 8 * Real.log δ₁) / (B : ℝ)))
              (by positivity : 0 ≤ M_Y)]
        have hdiff_eq : Li - EL =
            (((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) - EX i) +
              ∑ j ∈ kHopNeighbors mdp.graph κ i, (μNext.ofLp j) •
                (((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j) := by
          rw [hLi_eq, hEL_eq, add_sub_add_comm, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
        have hsum_G :
            ‖∑ j ∈ kHopNeighbors mdp.graph κ i, (μNext.ofLp j) •
                (((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j)‖ ≤
              ((kHopNeighbors mdp.graph κ i).card : ℝ) * μBar * (sRad * M_Y) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j ∈ kHopNeighbors mdp.graph κ i,
                ‖(μNext.ofLp j) •
                  (((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j)‖
              ≤ ∑ _j ∈ kHopNeighbors mdp.graph κ i, (μBar * (sRad * M_Y)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hμNext_abs j) (hY_norm j hj) (norm_nonneg _) hμBar
            _ = ((kHopNeighbors mdp.graph κ i).card : ℝ) * μBar * (sRad * M_Y) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hnorm_diff : ‖Li - EL‖ ≤ sRad * M_G i := by
          rw [hdiff_eq]
          refine (norm_add_le _ _).trans ?_
          calc ‖((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermF mdp π κ θ Qhat_f i (batch b)) - EX i‖ +
                ‖∑ j ∈ kHopNeighbors mdp.graph κ i, (μNext.ofLp j) •
                  (((B : ℝ)⁻¹ • ∑ b : Fin B, pgTermG mdp π κ θ Qhat_g i j (batch b)) - EY i j)‖
              ≤ sRad * M_X i +
                  ((kHopNeighbors mdp.graph κ i).card : ℝ) * μBar * (sRad * M_Y) :=
                add_le_add hX_norm hsum_G
            _ = sRad * M_G i := by dsimp only [M_X, M_Y, M_G]; ring
        have hsq := sq_le_sq' (by linarith [norm_nonneg (Li - EL)]) hnorm_diff
        refine hsq.trans_eq ?_
        dsimp only [sRad]; rw [mul_pow, Real.sq_sqrt hrad_nn]; ring
      have hT3 : ‖EL - gHat‖ ^ 2 ≤ (mdp.discount ^ H * ((kHopNeighbors mdp.graph κ i).card : ℝ) *
          (1 + μBar) * M_r * M_π / ((n : ℝ) * (1 - mdp.discount) ^ 2)) ^ 2 := by
        have hdisc_pow : 0 ≤ mdp.discount ^ H := pow_nonneg mdp.discount_nonneg H
        exact sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _))
          (norm_sum_trajPolicyGradTerm_sub_truncated_le mdp prob π κ θ μNext.ofLp
            sBar aBar i H hMr_pos.le hμBar hMr_f_ex hMr_g_ex
            (fun s ai ↦ (hscore_all i s ai).2.2) hμNext_abs)
      have hT4 : ‖gHat - gExact‖ ^ 2 ≤ ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2 :=
        sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _))
          (norm_truncatedPolicyGrad_sub_le_of_decay mdp prob π κ θ μNext.ofLp sBar aBar i
            hμBar hqErr (fun j s aj ↦ (hscore_all j s aj).1) (fun j s aj ↦ (hscore_all j s aj).2.1)
            (fun j ↦ ((hutil_all j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).1)
            (fun j ↦ ((hutil_all j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).2)
            (fun s ai ↦ (hscore_all i s ai).2.2) hμNext_abs hq_f hq_g)
      change ‖gTilde - gExact‖ ^ 2 ≤ _
      refine (by linarith [h4split, hT1, hT2, hT3, hT4] :
        ‖gTilde - gExact‖ ^ 2 ≤ 4 * ((((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) *
            M_π * ΔQ / ((n : ℝ) * (1 - mdp.discount))) ^ 2 +
          (2 - 8 * Real.log δ₁) * (M_G i) ^ 2 / (B : ℝ) +
          (mdp.discount ^ H * ((kHopNeighbors mdp.graph κ i).card : ℝ) * (1 + μBar) * M_r * M_π /
            ((n : ℝ) * (1 - mdp.discount) ^ 2)) ^ 2 +
          ((1 + μBar) * M_π * qErr / (1 - mdp.discount)) ^ 2)).trans_eq ?_
      rw [estimatorEps2_def, estimatorEps3_def]; dsimp only [ΔQ, M_G]
      exact estimatorEps2_combine_eq _ μBar M_r M_π L_lam ε₀
        (estimatorEps1 mdp.discount δ₁ B H) mdp.discount qErr (2 - 8 * Real.log δ₁) (n : ℝ)
        (B : ℝ) H hn_pos.ne' h1γ.ne' hMr_pos.ne' hB_pos.ne'
    refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

end UniformDualConcentration

/-! ### 2. Sample-Complexity Scaling Bounds for `estimatorEpsMu` and `estimatorEpsTheta` -/

section SampleComplexityScalings

variable {n : ℕ} {S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

private theorem conc_B_le_of_ceil {n T B : ℕ} {δ c_B eps R_n : ℝ}
    (hδ₁_pos : 0 < δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1)))
    (hδ₁_lt : δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1)) < 1)
    (hlog_ge : Real.log 2 ≤ -Real.log (δ / (2 * (n : ℝ) * ((T : ℝ) + 1))))
    (hlog_bound : 2 - 8 * Real.log (δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1))) ≤
      R_n * (-Real.log (δ / (2 * (n : ℝ) * ((T : ℝ) + 1)))))
    (hc_B : 0 < c_B) (heps₀ : 0 < eps) (hRn_nn : 0 ≤ R_n)
    (hB_def : B = Nat.ceil (c_B * (-Real.log (δ / (2 * (n : ℝ) * ((T : ℝ) + 1)))) *
      eps ^ (-2 : ℝ))) :
    let δ₁ : ℝ := δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1))
    1 ≤ B ∧ (2 - 8 * Real.log δ₁) / (B : ℝ) ≤ (R_n / c_B) * eps ^ 2 := by
  intro δ₁
  let δ₀ : ℝ := δ / (2 * (n : ℝ) * ((T : ℝ) + 1))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneg_log_pos : 0 < -Real.log δ₀ := lt_of_lt_of_le hlog2 hlog_ge
  have hlog_δ₀_ne : Real.log δ₀ ≠ 0 := neg_ne_zero.mp hneg_log_pos.ne'
  have heps_rpow : eps ^ (-2 : ℝ) = (eps ^ 2)⁻¹ := by
    rw [Real.rpow_neg heps₀.le]; norm_cast
  have hargB_pos : 0 < c_B * (-Real.log δ₀) * eps ^ (-2 : ℝ) := by positivity
  have hB1 : 1 ≤ B := hB_def ▸ Nat.one_le_ceil_iff.mpr hargB_pos
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hB_ge : c_B * (-Real.log δ₀) / eps ^ 2 ≤ (B : ℝ) := by
    rw [hB_def, heps_rpow, ← div_eq_mul_inv]
    exact Nat.le_ceil _
  have h1B : 1 / (B : ℝ) ≤ eps ^ 2 / (c_B * (-Real.log δ₀)) := by
    rw [div_le_div_iff₀ hB_pos (by positivity)]
    calc 1 * (c_B * (-Real.log δ₀)) = eps ^ 2 * (c_B * (-Real.log δ₀) / eps ^ 2) := by
          field_simp [heps₀.ne']
      _ ≤ eps ^ 2 * (B : ℝ) := mul_le_mul_of_nonneg_left hB_ge (sq_nonneg eps)
  have hneg_δ₁ : Real.log δ₁ < 0 := Real.log_neg hδ₁_pos hδ₁_lt
  have h28_nn : 0 ≤ 2 - 8 * Real.log δ₁ := by linarith
  refine ⟨hB1, ?_⟩
  calc (2 - 8 * Real.log δ₁) / (B : ℝ)
      = (2 - 8 * Real.log δ₁) * (1 / (B : ℝ)) := by ring
    _ ≤ (R_n * (-Real.log δ₀)) * (eps ^ 2 / (c_B * (-Real.log δ₀))) :=
        mul_le_mul hlog_bound h1B (by positivity) (mul_nonneg hRn_nn hneg_log_pos.le)
    _ = (R_n / c_B) * eps ^ 2 := by field_simp [hc_B.ne', hlog_δ₀_ne]

private theorem estimatorEps1_sq_sample_le {γ δ₁ c_B eps R_n : ℝ} {B H : ℕ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 1 ≤ B) (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < 1)
    (hconc_B : (2 - 8 * Real.log δ₁) / (B : ℝ) ≤ (R_n / c_B) * eps ^ 2)
    (hγ2H : γ ^ (2 * H) ≤ eps ^ 2) :
    (estimatorEps1 γ δ₁ B H) ^ 2 ≤ (2 * (R_n / c_B + 1) / (1 - γ) ^ 2) * eps ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [estimatorEps1_def]
  have hpow_nn : 0 ≤ γ ^ (2 * H) := pow_nonneg hγ₀ _
  have hlogδ₁_neg : Real.log δ₁ < 0 := Real.log_neg hδ₁_pos hδ₁_lt
  have hnum_nn : 0 ≤ 4 + 2 * γ ^ (2 * H) * (B : ℝ) - 16 * Real.log δ₁ := by
    have h1 : 0 ≤ 2 * γ ^ (2 * H) * (B : ℝ) := by positivity
    linarith
  rw [Real.sq_sqrt (div_nonneg hnum_nn (by positivity))]
  have heq : (4 + 2 * γ ^ (2 * H) * (B : ℝ) - 16 * Real.log δ₁) / ((1 - γ) ^ 2 * (B : ℝ)) =
      (2 / (1 - γ) ^ 2) * ((2 - 8 * Real.log δ₁) / (B : ℝ) + γ ^ (2 * H)) := by
    field_simp [h1γ.ne', hB_pos.ne']; ring
  rw [heq]
  calc (2 / (1 - γ) ^ 2) * ((2 - 8 * Real.log δ₁) / (B : ℝ) + γ ^ (2 * H))
      ≤ (2 / (1 - γ) ^ 2) * ((R_n / c_B) * eps ^ 2 + eps ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hconc_B hγ2H) (by positivity)
    _ = (2 * (R_n / c_B + 1) / (1 - γ) ^ 2) * eps ^ 2 := by ring

private theorem estimatorEps2_sample_le {L_lam M_r M_π μBar γ c_eval c_B eps δ₁ R_n C_1 : ℝ}
    {B H : ℕ} (hγ₁ : γ < 1) (hL_lam : 0 < L_lam) (hMr : 0 < M_r)
    (hc_eval : 0 < c_eval) (hc_B : 0 < c_B) (hRn : 0 < R_n) (hC₁ : 0 < C_1)
    (heps₀ : 0 < eps) (heps₁ : eps ≤ 1)
    (hsq1 : (estimatorEps1 γ δ₁ B H) ^ 2 ≤ C_1 * eps ^ 2)
    (hconc_B : (2 - 8 * Real.log δ₁) / (B : ℝ) ≤ (R_n / c_B) * eps ^ 2)
    (hγ2H : γ ^ (2 * H) ≤ eps ^ 2) :
    estimatorEps2 L_lam M_r M_π μBar γ (c_eval * Real.sqrt eps) δ₁ B H ≤
      (4 * ((1 + μBar) * M_r * M_π / (1 - γ) ^ 2) ^ 2 *
        (((1 - γ) * c_eval + L_lam * Real.sqrt C_1 / M_r) ^ 2 + (R_n / c_B + 1))) * eps := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hε1 : 0 ≤ estimatorEps1 γ δ₁ B H := estimatorEps1_nonneg _ _ _ _
  have heps1_le : estimatorEps1 γ δ₁ B H ≤ Real.sqrt C_1 * eps := by
    have hsq : (estimatorEps1 γ δ₁ B H) ^ 2 ≤ (Real.sqrt C_1 * eps) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC₁.le]; exact hsq1
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have heps_le_sqrt : eps ≤ Real.sqrt eps :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right heps₀.le heps₁)
  have heps_sq_le : eps ^ 2 ≤ eps := by
    rw [sq]; exact mul_le_of_le_one_right heps₀.le heps₁
  rw [estimatorEps2_def]
  have hlin : (1 - γ) * (c_eval * Real.sqrt eps) + L_lam * estimatorEps1 γ δ₁ B H / M_r ≤
      ((1 - γ) * c_eval + L_lam * Real.sqrt C_1 / M_r) * Real.sqrt eps := by
    have h1 : (1 - γ) * (c_eval * Real.sqrt eps) = (1 - γ) * c_eval * Real.sqrt eps := by ring
    have h2 : L_lam * estimatorEps1 γ δ₁ B H / M_r ≤
        (L_lam * Real.sqrt C_1 / M_r) * Real.sqrt eps := by
      calc L_lam * estimatorEps1 γ δ₁ B H / M_r
          ≤ L_lam * (Real.sqrt C_1 * eps) / M_r := by gcongr
        _ = (L_lam * Real.sqrt C_1 / M_r) * eps := by ring
        _ ≤ (L_lam * Real.sqrt C_1 / M_r) * Real.sqrt eps :=
            mul_le_mul_of_nonneg_left heps_le_sqrt (by positivity)
    linarith
  have hlin_nn : 0 ≤ (1 - γ) * (c_eval * Real.sqrt eps) + L_lam * estimatorEps1 γ δ₁ B H / M_r :=
    by positivity
  have hlin_sq :
      ((1 - γ) * (c_eval * Real.sqrt eps) + L_lam * estimatorEps1 γ δ₁ B H / M_r) ^ 2 ≤
        ((1 - γ) * c_eval + L_lam * Real.sqrt C_1 / M_r) ^ 2 * eps :=
    (pow_le_pow_left₀ hlin_nn hlin 2).trans_eq (by rw [mul_pow, Real.sq_sqrt heps₀.le])
  have htail : (2 - 8 * Real.log δ₁) / (B : ℝ) + γ ^ (2 * H) ≤ (R_n / c_B + 1) * eps := by
    calc (2 - 8 * Real.log δ₁) / (B : ℝ) + γ ^ (2 * H)
        ≤ (R_n / c_B) * eps ^ 2 + eps ^ 2 := add_le_add hconc_B hγ2H
      _ = (R_n / c_B + 1) * eps ^ 2 := by ring
      _ ≤ (R_n / c_B + 1) * eps := mul_le_mul_of_nonneg_left heps_sq_le (by positivity)
  rw [add_assoc]
  refine (mul_le_mul_of_nonneg_left (add_le_add hlin_sq htail)
    (mul_nonneg (zero_le_four : (0 : ℝ) ≤ 4)
      (sq_nonneg ((1 + μBar) * M_r * M_π / (1 - γ) ^ 2)))).trans_eq ?_
  ring

/-- Scaling bounds for `estimatorEps1`, `estimatorEpsMu`, `estimatorEps2`, and `estimatorEpsTheta`
under the Theorem 4.6 parameter choices $H = \lceil \log(1/\epsilon)/(1-\gamma)\rceil + 1$,
$B = \lceil c_B (-\log \delta_0) \epsilon^{-2} \rceil$, $\varepsilon_0 = c_0 \sqrt{\epsilon}$,
and $\delta_1 = \delta / (n(n+2)(T+1))$, eliminating all dependence on $\log(1/\delta)$ in the
error thresholds. -/
theorem estimatorEps_sample_bounds (mdp : MultiAgentCMDP n S A)
    {L_lam M_r M_π μBar c_eval c_B qErr eps δ : ℝ} {T κ : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hL_lam : 0 < L_lam) (hMr : 0 < M_r) (hM_π : 0 < M_π)
    (hμBar : 0 ≤ μBar) (hc_eval : 0 < c_eval) (hc_B : 0 < c_B) (_hqErr : 0 ≤ qErr)
    (heps₀ : 0 < eps) (heps₁ : eps ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let δ₀ : ℝ := δ / (2 * (n : ℝ) * ((T : ℝ) + 1))
    let δ₁ : ℝ := δ / (((n : ℝ) * ((n : ℝ) + 2)) * ((T : ℝ) + 1))
    let ε₀ : ℝ := c_eval * Real.sqrt eps
    let B : ℕ := Nat.ceil (c_B * (-Real.log δ₀) * eps ^ (-2 : ℝ))
    let H : ℕ := Nat.ceil (Real.log (1 / eps) / (1 - mdp.discount)) + 1
    let R_n : ℝ := 2 / Real.log 2 + 8 * (1 + Real.log (((n : ℝ) + 2) / 2) / Real.log 2)
    let C_1 : ℝ := 2 * (R_n / c_B + 1) / (1 - mdp.discount) ^ 2
    let C_μ : ℝ := M_r ^ 2 * C_1 / (n : ℝ)
    let C_2 : ℝ := 4 * ((1 + μBar) * M_r * M_π / (1 - mdp.discount) ^ 2) ^ 2 *
      (((1 - mdp.discount) * c_eval + L_lam * Real.sqrt C_1 / M_r) ^ 2 + (R_n / c_B + 1))
    let C_θ : ℝ := (n : ℝ) * C_2
    0 < R_n ∧ 0 < C_1 ∧ 0 < C_μ ∧ 0 < C_2 ∧ 0 < C_θ ∧ 0 < ε₀ ∧ 1 ≤ B ∧ 1 ≤ H ∧
      δ₁ < 1 / ((n : ℝ) * ((n : ℝ) + 2)) ∧
      (estimatorEps1 mdp.discount δ₁ B H) ^ 2 ≤ C_1 * eps ^ 2 ∧
      estimatorEpsMu M_r mdp.discount δ₁ n B H ≤ C_μ * eps ^ 2 ∧
      estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₁ B H ≤ C_2 * eps ∧
      estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₁ qErr B H ≤
        C_θ * eps + (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr := by
  intro δ₀ δ₁ ε₀ B H R_n C_1 C_μ C_2 C_θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hδ₀_pos, _, hδ₁_pos, hδ₁_lt, hlogδ₀, hlog_bound⟩ :=
    neg_log_delta1_le hn hT hδ₀ hδ₁
  obtain ⟨hH1, hγ2H⟩ := discount_pow_two_mul_le_sq mdp.discount_nonneg mdp.discount_lt_one
    heps₀ heps₁
  have hRn_pos : 0 < R_n := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hlogn : 0 ≤ Real.log (((n : ℝ) + 2) / 2) := Real.log_nonneg (by linarith)
    dsimp only [R_n]; positivity
  have hC₁_pos : 0 < C_1 := by dsimp only [C_1]; positivity
  have hCμ_pos : 0 < C_μ := by dsimp only [C_μ]; positivity
  have hC₂_pos : 0 < C_2 := by dsimp only [C_2]; positivity
  have hCθ_pos : 0 < C_θ := by dsimp only [C_θ]; positivity
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  obtain ⟨hB1, hconc_B⟩ := conc_B_le_of_ceil hδ₁_pos hδ₁_lt hlogδ₀ hlog_bound hc_B heps₀
    hRn_pos.le (rfl : B = _)
  have hδ₁_bound : δ₁ < 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    dsimp only [δ₁]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have hnn2 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 2) := by positivity
    nlinarith
  have hsq1 : (estimatorEps1 mdp.discount δ₁ B H) ^ 2 ≤ C_1 * eps ^ 2 :=
    estimatorEps1_sq_sample_le mdp.discount_nonneg mdp.discount_lt_one hB1 hδ₁_pos hδ₁_lt
      hconc_B hγ2H
  have hμ_le : estimatorEpsMu M_r mdp.discount δ₁ n B H ≤ C_μ * eps ^ 2 := by
    rw [estimatorEpsMu_def, mul_pow]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg M_r)) hn_pos.le).trans_eq
      (by dsimp only [C_μ]; ring)
  have h2_le : estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₁ B H ≤ C_2 * eps :=
    estimatorEps2_sample_le mdp.discount_lt_one hL_lam hMr hc_eval hc_B hRn_pos
      hC₁_pos heps₀ heps₁ hsq1 hconc_B hγ2H
  have hθ_le : estimatorEpsTheta mdp κ L_lam M_r M_π μBar ε₀ δ₁ qErr B H ≤
      C_θ * eps + (n : ℝ) * estimatorEps3 M_π μBar mdp.discount qErr := by
    rw [estimatorEpsTheta_def]
    have hdeg_sum : ∑ i : Fin n, ((kHopNeighbors mdp.graph κ i).card : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
        (n : ℝ) := by
      calc ∑ i : Fin n, ((kHopNeighbors mdp.graph κ i).card : ℝ) ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hcard : ((kHopNeighbors mdp.graph κ i).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (kHopNeighbors mdp.graph κ i)).trans_eq
                (Fintype.card_fin n)
            rw [div_le_one (by positivity)]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h28_nn : 0 ≤ 2 - 8 * Real.log δ₁ := by
      have : Real.log δ₁ < 0 := Real.log_neg hδ₁_pos hδ₁_lt
      linarith
    have heps2_nn : 0 ≤ estimatorEps2 L_lam M_r M_π μBar mdp.discount ε₀ δ₁ B H := by
      rw [estimatorEps2_def]
      exact mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (sq_nonneg _) (div_nonneg h28_nn (Nat.cast_nonneg B)))
          (pow_nonneg mdp.discount_nonneg _))
    have hprod := mul_le_mul hdeg_sum h2_le heps2_nn hn_pos.le
    exact add_le_add (hprod.trans_eq (by dsimp only [C_θ]; ring)) le_rfl
  exact ⟨hRn_pos, hC₁_pos, hCμ_pos, hC₂_pos, hCθ_pos, hε₀_pos, hB1, hH1, hδ₁_bound, hsq1, hμ_le,
    h2_le, hθ_le⟩

end SampleComplexityScalings

end Papers.arxiv_2305_17568
