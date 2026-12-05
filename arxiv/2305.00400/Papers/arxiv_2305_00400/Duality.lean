module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import Papers.arxiv_2305_00400.Defs

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# LinDistFlow OPF: Conic Dual Derivation, Strong Duality, and KKT Slackness

This module formalizes Section III duality and KKT results for the reduced LinDistFlow Optimal
Power Flow (LDF-OPF) problem of Bose, Chen, and Zhang (`arXiv:2305.00400v1`):

1. **Two-variable conic infimum**: closed-form evaluation of `conicPairInf θ φ μ` as `0` when
   `‖(θ, φ)‖ ≤ μ` and `⊥` when `μ < ‖(θ, φ)‖`, together with the pointwise nonnegativity bound
   `norm_pair_mul_add_nonneg`.
2. **Augmented Lagrangian and weak duality**: the augmented Lagrangian `LinDistFlowOpf.lagrangian`,
   its reduction to `dualObj` plus conic pair terms under dual stationarity, nonemptiness of
   `DualFeasible`, exact primal-dual slack decomposition `reducedObj_sub_dualObj_eq`, pointwise
   and optimal weak duality, and `⊥ < dualOptVal ≤ reducedOptVal`.
3. **Unconditional strong duality and Slater attainment**: via the convex lower-semicontinuous
   perturbation value function over finite-dimensional Euclidean perturbations, we prove
   `dualOptVal_eq_reducedOptVal` unconditionally via `TauCeti.exists_affine_le_of_lt`, primal
   attainment `exists_isReducedOptimal_of_nonempty` via compactness, dual attainment
   `ReducedSlater.exists_isDualOptimal` via `geometric_hahn_banach_point_open`, and existence of
   Assumption 1 KKT solutions `ReducedSlater.exists_isAssumption1Kkt`.
4. **Consequences of Assumption 1**: zero duality gap (`IsAssumption1Kkt.reducedOptVal_eq_dualObj`
   and `IsAssumption1Kkt.reducedObj_eq_dualObj`), conic complementary slackness
   (`IsAssumption1Kkt.conic_term_eq_zero`), vanishing of conic multipliers off
   `N.bindingBranches` (`IsAssumption1Kkt.eq_zero_of_notMem_bindingBranches`), and restriction of
   `∑ i, (θ_i s_i + φ_i t_i)` to binding branches.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `conicPairInf`, `norm_pair_mul_add_nonneg`, `conicPairInf_eq_zero_of_le`,
  `conicPairInf_eq_bot_of_lt`.
- `LinDistFlowOpf.lagrangian`, `LinDistFlowOpf.lagrangian_eq_dualObj_add`,
  `LinDistFlowOpf.dualObj_le_lagrangian_of_dualFeasible`, `LinDistFlowOpf.dualFeasible_nonempty`,
  `LinDistFlowOpf.reducedObj_sub_dualObj_eq`, `LinDistFlowOpf.dualObj_le_reducedObj`,
  `LinDistFlowOpf.dualOptVal_le_reducedOptVal`.
- `LinDistFlowOpf.dualOptVal_eq_reducedOptVal`,
  `LinDistFlowOpf.ReducedSlater.exists_isDualOptimal`,
  `LinDistFlowOpf.exists_isReducedOptimal_of_nonempty`,
  `LinDistFlowOpf.ReducedSlater.exists_isAssumption1Kkt`.
- `LinDistFlowOpf.IsAssumption1Kkt.reducedOptVal_eq_dualObj`,
  `LinDistFlowOpf.IsAssumption1Kkt.conic_term_eq_zero`,
  `LinDistFlowOpf.IsAssumption1Kkt.eq_zero_of_notMem_bindingBranches`,
  `LinDistFlowOpf.IsAssumption1Kkt.sum_theta_sVec_add_phi_tVec_eq`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Section III: augmented Lagrangian, conic infimum evaluation (generalized
  here to all `\mu \in \mathbb{R}`), and conic dual problem.
- Section III: Assumption 1 KKT conditions, strong duality,
  and complementary slackness (including the forced conic identity
  `Γ.mu i * fBar.ofLp i + (Γ.theta i * y_i + Γ.phi i * z_i) = 0` from zero duality gap,
  with `+` matching `θ_i (y_i - ...) + φ_i (z_i - ...) + μ_i (‖(y_i, z_i)‖ - f̄_i)`).

## Formalization notes

- In `\label{eqc2}` (reactive stationarity), `arXiv:2305.00400v1` prints
  `-\sum_{i=1}^n \phi_i t_i`, whereas differentiating the reactive branch-flow constraint yields
  `-\sum_{i=1}^n \phi_i r_i`; this module uses the `rVec` form from `LinDistFlowOpf.DualFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Two-variable conic infimum helper -/

/-- Infimum of the linear-plus-norm function `(y, z) ↦ θ y + φ z + μ ‖(y, z)‖₂` over `ℝ × ℝ` in
`EReal`. -/
noncomputable def conicPairInf (θ φ μ : ℝ) : EReal :=
  sInf ((fun p : ℝ × ℝ ↦
    ((θ * p.1 + φ * p.2 + μ * ‖WithLp.toLp 2 p‖ : ℝ) : EReal)) '' Set.univ)

theorem conicPairInf_def (θ φ μ : ℝ) :
    conicPairInf θ φ μ =
      sInf ((fun p : ℝ × ℝ ↦
        ((θ * p.1 + φ * p.2 + μ * ‖WithLp.toLp 2 p‖ : ℝ) : EReal)) '' Set.univ) := rfl

private lemma norm_toLp2_pair_sq (a b : ℝ) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Cauchy–Schwarz pointwise lower bound: when `‖(θ, φ)‖₂ ≤ μ`, the conic pair expression
`θ y + φ z + μ ‖(y, z)‖₂` is nonnegative for all `(y, z) ∈ ℝ × ℝ`. -/
theorem norm_pair_mul_add_nonneg {θ φ μ : ℝ} (hμ : ‖WithLp.toLp 2 (θ, φ)‖ ≤ μ) (y z : ℝ) :
    0 ≤ θ * y + φ * z + μ * ‖WithLp.toLp 2 (y, z)‖ := by
  have hsq : (θ * y + φ * z) ^ 2 ≤
      (‖WithLp.toLp 2 (θ, φ)‖ * ‖WithLp.toLp 2 (y, z)‖) ^ 2 := by
    rw [mul_pow, norm_toLp2_pair_sq, norm_toLp2_pair_sq]
    nlinarith [sq_nonneg (θ * z - φ * y)]
  have hbounds := abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 (θ, φ)‖ * ‖WithLp.toLp 2 (y, z)‖ ≤ μ * ‖WithLp.toLp 2 (y, z)‖ :=
    mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
  linarith [hbounds.1]

/-- When `‖(θ, φ)‖₂ ≤ μ`, the infimum of `θ y + φ z + μ ‖(y, z)‖₂` over `(y, z) ∈ ℝ × ℝ` is `0`. -/
theorem conicPairInf_eq_zero_of_le {θ φ μ : ℝ} (h : ‖WithLp.toLp 2 (θ, φ)‖ ≤ μ) :
    conicPairInf θ φ μ = 0 := by
  rw [conicPairInf_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · refine (sInf_le (Set.mem_image_of_mem _ (Set.mem_univ (0, 0)))).trans_eq ?_
    simp
  · rintro _ ⟨p, -, rfl⟩
    exact EReal.coe_nonneg.mpr (norm_pair_mul_add_nonneg h p.1 p.2)

/-- When `μ < ‖(θ, φ)‖₂`, the infimum of `θ y + φ z + μ ‖(y, z)‖₂` over `(y, z) ∈ ℝ × ℝ` is
`⊥`. -/
theorem conicPairInf_eq_bot_of_lt {θ φ μ : ℝ} (h : μ < ‖WithLp.toLp 2 (θ, φ)‖) :
    conicPairInf θ φ μ = ⊥ := by
  rw [conicPairInf_def]
  have hlt : ∀ M : ℝ, ∃ p : ℝ × ℝ, θ * p.1 + φ * p.2 + μ * ‖WithLp.toLp 2 p‖ < M := by
    intro M
    by_cases h0 : ‖WithLp.toLp 2 (θ, φ)‖ = 0
    · have hsq : θ ^ 2 + φ ^ 2 = 0 := by rw [← norm_toLp2_pair_sq, h0]; ring
      have hθ : θ = 0 := by nlinarith [sq_nonneg φ]
      have hφ : φ = 0 := by nlinarith [sq_nonneg θ]
      have hμneg : μ < 0 := h0 ▸ h
      refine ⟨((|M| + 1) / (-μ), 0), ?_⟩
      have hnorm : ‖WithLp.toLp 2 ((|M| + 1) / (-μ), (0 : ℝ))‖ = (|M| + 1) / (-μ) := by
        rw [WithLp.norm_toLp_fst, Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith))]
      have hmul : μ * ((|M| + 1) / (-μ)) = -(|M| + 1) := by field_simp [hμneg.ne]
      rw [hθ, hφ, hnorm]; linarith [neg_abs_le M]
    · have hpos : 0 < ‖WithLp.toLp 2 (θ, φ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      set d : ℝ := ‖WithLp.toLp 2 (θ, φ)‖ - μ
      have hd : 0 < d := sub_pos.mpr h
      set t : ℝ := (|M| + 1) / (‖WithLp.toLp 2 (θ, φ)‖ * d)
      refine ⟨(-t * θ, -t * φ), ?_⟩
      have ht : 0 ≤ t := div_nonneg (by positivity) (mul_nonneg hpos.le hd.le)
      have hsmul : WithLp.toLp 2 (-t * θ, -t * φ) = (-t) • WithLp.toLp 2 (θ, φ) := by
        rw [← WithLp.toLp_smul]; exact congrArg (WithLp.toLp 2) (Prod.ext (by simp) (by simp))
      have hnorm : ‖WithLp.toLp 2 (-t * θ, -t * φ)‖ = t * ‖WithLp.toLp 2 (θ, φ)‖ := by
        rw [hsmul, norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
      have hsq : θ * (-t * θ) + φ * (-t * φ) = -t * ‖WithLp.toLp 2 (θ, φ)‖ ^ 2 := by
        rw [norm_toLp2_pair_sq]; ring
      rw [hnorm, hsq]
      have hsimp : -t * ‖WithLp.toLp 2 (θ, φ)‖ ^ 2 + μ * (t * ‖WithLp.toLp 2 (θ, φ)‖) =
          -(t * (‖WithLp.toLp 2 (θ, φ)‖ * d)) := by simp only [d]; ring
      have hprod : t * (‖WithLp.toLp 2 (θ, φ)‖ * d) = |M| + 1 := by
        simp only [t]; field_simp [hpos.ne', hd.ne']
      rw [hsimp, hprod]
      linarith [neg_abs_le M]
  induction hval : sInf ((fun p : ℝ × ℝ ↦
      ((θ * p.1 + φ * p.2 + μ * ‖WithLp.toLp 2 p‖ : ℝ) : EReal)) '' Set.univ) using EReal.rec with
  | bot => rfl
  | top =>
    have h0 := sInf_le (Set.mem_image_of_mem (fun p : ℝ × ℝ ↦
      ((θ * p.1 + φ * p.2 + μ * ‖WithLp.toLp 2 p‖ : ℝ) : EReal)) (Set.mem_univ (0, 0)))
    rw [hval] at h0; simp at h0
  | coe a =>
    obtain ⟨p, hp⟩ := hlt a
    have hle := sInf_le (Set.mem_image_of_mem (fun p : ℝ × ℝ ↦
      ((θ * p.1 + φ * p.2 + μ * ‖WithLp.toLp 2 p‖ : ℝ) : EReal)) (Set.mem_univ p))
    rw [hval, EReal.coe_le_coe_iff] at hle
    linarith

/-! ### 2. Augmented Lagrangian and weak duality -/

private lemma inner_euclidean_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

section WeakDuality

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

/-- Augmented Lagrangian `L(p_g, q_g, y, z, Γ)` for the reduced LDF-OPF problem with auxiliary
branch flow variables `y, z : Fin n → ℝ`. -/
noncomputable def LinDistFlowOpf.lagrangian (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) (y z : Fin n → ℝ) (Γ : DualMultipliers N) : ℝ :=
  inner ℝ P.tildeCg pg +
    Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH)) +
    Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp) +
    Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax) +
    Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp) +
    Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax) +
    ∑ i : Fin n,
      (Γ.theta i * (y i - inner ℝ (N.rVec i) pg - inner ℝ (N.sVec i) ℓ) +
        Γ.phi i * (z i - inner ℝ (N.rVec i) qg - inner ℝ (N.tVec i) ℓ) +
        Γ.mu i * (‖WithLp.toLp 2 (y i, z i)‖ - fBar.ofLp i))

theorem LinDistFlowOpf.lagrangian_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) (y z : Fin n → ℝ) (Γ : DualMultipliers N) :
    P.lagrangian ℓ fBar pg qg y z Γ =
      inner ℝ P.tildeCg pg +
        Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH)) +
        Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp) +
        Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax) +
        Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp) +
        Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax) +
        ∑ i : Fin n,
          (Γ.theta i * (y i - inner ℝ (N.rVec i) pg - inner ℝ (N.sVec i) ℓ) +
            Γ.phi i * (z i - inner ℝ (N.rVec i) qg - inner ℝ (N.tVec i) ℓ) +
            Γ.mu i * (‖WithLp.toLp 2 (y i, z i)‖ - fBar.ofLp i)) := rfl

private lemma LinDistFlowOpf.lagrangian_eq_stationarity_add (ℓ : LoadDemand N)
    (fBar : BranchLimit n) (pg qg : GenVec N) (y z : Fin n → ℝ) (Γ : DualMultipliers N) :
    P.lagrangian ℓ fBar pg qg y z Γ =
      (P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
          (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp)) ⬝ᵥ pg.ofLp +
        (P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
          (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp)) ⬝ᵥ qg.ofLp +
        P.dualObj ℓ fBar Γ +
        ∑ i : Fin n,
          (Γ.theta i * y i + Γ.phi i * z i + Γ.mu i * ‖WithLp.toLp 2 (y i, z i)‖) := by
  rw [P.lagrangian_def, P.dualObj_def]
  have hp1 : inner ℝ P.tildeCg pg = P.tildeCg.ofLp ⬝ᵥ pg.ofLp := inner_euclidean_eq_dotProduct _ _
  have hMp : Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp) = (P.linMpᵀ *ᵥ Γ.lam) ⬝ᵥ pg.ofLp := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hMq : Γ.lam ⬝ᵥ (P.linMq *ᵥ qg.ofLp) = (P.linMqᵀ *ᵥ Γ.lam) ⬝ᵥ qg.ofLp := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hrp : ∑ i : Fin n, Γ.theta i * inner ℝ (N.rVec i) pg =
      (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) ⬝ᵥ pg.ofLp := by
    simp only [inner_euclidean_eq_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hrq : ∑ i : Fin n, Γ.phi i * inner ℝ (N.rVec i) qg =
      (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp) ⬝ᵥ qg.ofLp := by
    simp only [inner_euclidean_eq_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hp1, dotProduct_sub, dotProduct_add, hMp, hMq,
    dotProduct_comm Γ.lam (P.linG *ᵥ ℓ.ofLp + P.linH)]
  simp only [dotProduct_sub, add_dotProduct, sub_dotProduct]
  rw [← hrp, ← hrq]
  simp only [mul_sub, neg_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

/-- Under the primal real and reactive stationarity equations of `DualFeasible`, the augmented
Lagrangian equals `P.dualObj ℓ fBar Γ` plus the conic pair sum over branches. -/
theorem LinDistFlowOpf.lagrangian_eq_dualObj_add (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) (y z : Fin n → ℝ) {Γ : DualMultipliers N}
    (hp : P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
        (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0)
    (hq : P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
        (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp) = 0) :
    P.lagrangian ℓ fBar pg qg y z Γ =
      P.dualObj ℓ fBar Γ +
        ∑ i : Fin n,
          (Γ.theta i * y i + Γ.phi i * z i + Γ.mu i * ‖WithLp.toLp 2 (y i, z i)‖) := by
  rw [P.lagrangian_eq_stationarity_add, hp, hq, zero_dotProduct, zero_dotProduct, zero_add,
    zero_add]

/-- Every dual-feasible multiplier `Γ` yields `P.dualObj ℓ fBar Γ ≤ P.lagrangian ℓ fBar pg qg y z Γ`
for all `(pg, qg, y, z)`. -/
theorem LinDistFlowOpf.dualObj_le_lagrangian_of_dualFeasible (ℓ : LoadDemand N)
    (fBar : BranchLimit n) (pg qg : GenVec N) (y z : Fin n → ℝ) {Γ : DualMultipliers N}
    (hΓ : P.DualFeasible Γ) :
    P.dualObj ℓ fBar Γ ≤ P.lagrangian ℓ fBar pg qg y z Γ := by
  rcases P.dualFeasible_iff.mp hΓ with ⟨hp, hq, hsoc, -, -, -⟩
  rw [P.lagrangian_eq_dualObj_add ℓ fBar pg qg y z hp hq]
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ ↦
    norm_pair_mul_add_nonneg (hsoc i) (y i) (z i)

/-- The conic dual feasible set `{Γ | P.DualFeasible Γ}` is unconditionally nonempty. -/
theorem LinDistFlowOpf.dualFeasible_nonempty : {Γ | P.DualFeasible Γ}.Nonempty := by
  refine ⟨⟨0, fun g ↦ max (P.tildeCg.ofLp g) 0, fun g ↦ max (-P.tildeCg.ofLp g) 0,
    0, 0, 0, 0, 0⟩, ?_⟩
  change P.DualFeasible _
  rw [P.dualFeasible_iff]
  refine ⟨?_, by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  ext g
  simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_smul, Finset.sum_const_zero, sub_zero,
    Pi.add_apply, Pi.sub_apply, add_zero]
  rcases le_total 0 (P.tildeCg.ofLp g) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Exact primal-dual gap identity expressing `P.reducedObj pg - P.dualObj ℓ fBar Γ` as a sum of
linear and conic slack terms whenever `Γ` satisfies the dual stationarity equations. -/
theorem LinDistFlowOpf.reducedObj_sub_dualObj_eq (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) {Γ : DualMultipliers N}
    (hp : P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
        (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0)
    (hq : P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
        (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp) = 0) :
    P.reducedObj pg - P.dualObj ℓ fBar Γ =
      Γ.lam ⬝ᵥ (P.linG *ᵥ ℓ.ofLp + P.linH - (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp)) +
        Γ.alphaLb ⬝ᵥ (pg.ofLp - P.pgMin) +
        Γ.alphaUb ⬝ᵥ (P.pgMax - pg.ofLp) +
        Γ.betaLb ⬝ᵥ (qg.ofLp - P.qgMin) +
        Γ.betaUb ⬝ᵥ (P.qgMax - qg.ofLp) +
        ∑ i : Fin n,
          (Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) +
            (Γ.theta i * N.branchRealFlow i pg ℓ + Γ.phi i * N.branchImagFlow i qg ℓ +
              Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖)) := by
  let y : Fin n → ℝ := fun i ↦ N.branchRealFlow i pg ℓ
  let z : Fin n → ℝ := fun i ↦ N.branchImagFlow i qg ℓ
  have hlag := P.lagrangian_eq_dualObj_add ℓ fBar pg qg y z hp hq
  have hy : ∀ i : Fin n, y i - inner ℝ (N.rVec i) pg - inner ℝ (N.sVec i) ℓ = 0 := fun i ↦ by
    simp only [y, N.branchRealFlow_def]; ring
  have hz : ∀ i : Fin n, z i - inner ℝ (N.rVec i) qg - inner ℝ (N.tVec i) ℓ = 0 := fun i ↦ by
    simp only [z, N.branchImagFlow_def]; ring
  have hvec : ∀ i : Fin n, WithLp.toLp 2 (y i, z i) = N.branchFlowVec i pg qg ℓ := fun i ↦ by
    rw [N.branchFlowVec_def]
  rw [P.lagrangian_def, ← P.reducedObj_def] at hlag
  simp_rw [hy, hz, hvec, mul_zero, zero_add] at hlag
  have hsum : ∑ i : Fin n,
      (Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) +
        (Γ.theta i * y i + Γ.phi i * z i + Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖)) =
      ∑ i : Fin n, (Γ.theta i * y i + Γ.phi i * z i + Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖) -
        ∑ i : Fin n, Γ.mu i * (‖N.branchFlowVec i pg qg ℓ‖ - fBar.ofLp i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdots :
      Γ.lam ⬝ᵥ (P.linG *ᵥ ℓ.ofLp + P.linH - (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp)) =
        -(Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH))) ∧
      Γ.alphaLb ⬝ᵥ (pg.ofLp - P.pgMin) = -(Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp)) ∧
      Γ.alphaUb ⬝ᵥ (P.pgMax - pg.ofLp) = -(Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax)) ∧
      Γ.betaLb ⬝ᵥ (qg.ofLp - P.qgMin) = -(Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp)) ∧
      Γ.betaUb ⬝ᵥ (P.qgMax - qg.ofLp) = -(Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax)) := by
    simp only [← dotProduct_neg, neg_sub, and_self]
  rw [hdots.1, hdots.2.1, hdots.2.2.1, hdots.2.2.2.1, hdots.2.2.2.2]
  change _ = _ + ∑ i : Fin n,
    (Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) +
      (Γ.theta i * y i + Γ.phi i * z i + Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖))
  rw [hsum]
  linarith

private lemma LinDistFlowOpf.slacks_nonneg {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hprim : P.ReducedFeasible ℓ fBar pg qg) (hdual : P.DualFeasible Γ) :
    0 ≤ Γ.lam ⬝ᵥ (P.linG *ᵥ ℓ.ofLp + P.linH - (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp)) ∧
    0 ≤ Γ.alphaLb ⬝ᵥ (pg.ofLp - P.pgMin) ∧
    0 ≤ Γ.alphaUb ⬝ᵥ (P.pgMax - pg.ofLp) ∧
    0 ≤ Γ.betaLb ⬝ᵥ (qg.ofLp - P.qgMin) ∧
    0 ≤ Γ.betaUb ⬝ᵥ (P.qgMax - qg.ofLp) ∧
    0 ≤ ∑ i : Fin n,
      (Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) +
        (Γ.theta i * N.branchRealFlow i pg ℓ + Γ.phi i * N.branchImagFlow i qg ℓ +
          Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖)) := by
  rcases P.reducedFeasible_iff.mp hprim with ⟨hlin, hbox, hcon⟩
  rcases P.dualFeasible_iff.mp hdual with ⟨-, -, hsoc, hlam, hαβ, hμ⟩
  refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) (sub_nonneg.mpr (hlin r)),
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hαβ g).1 (sub_nonneg.mpr (hbox g).1),
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hαβ g).2.1 (sub_nonneg.mpr (hbox g).2.1),
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hαβ g).2.2.1 (sub_nonneg.mpr (hbox g).2.2.1),
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hαβ g).2.2.2 (sub_nonneg.mpr (hbox g).2.2.2),
    Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (hμ i) (sub_nonneg.mpr (hcon i))) ?_⟩
  simpa [N.branchFlowVec_def] using
    norm_pair_mul_add_nonneg (hsoc i) (N.branchRealFlow i pg ℓ) (N.branchImagFlow i qg ℓ)

/-- Pointwise weak duality: every dual-feasible `Γ` and primal-feasible `(pg, qg)` satisfy
`P.dualObj ℓ fBar Γ ≤ P.reducedObj pg`. -/
theorem LinDistFlowOpf.dualObj_le_reducedObj {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hprim : P.ReducedFeasible ℓ fBar pg qg) (hdual : P.DualFeasible Γ) :
    P.dualObj ℓ fBar Γ ≤ P.reducedObj pg := by
  rcases P.dualFeasible_iff.mp hdual with ⟨hp, hq, -, -, -, -⟩
  have hgap := P.reducedObj_sub_dualObj_eq ℓ fBar pg qg hp hq
  have ⟨h1, h2, h3, h4, h5, h6⟩ := P.slacks_nonneg hprim hdual
  linarith

/-- Optimal weak duality: `P.dualOptVal ℓ fBar ≤ P.reducedOptVal ℓ fBar`. -/
theorem LinDistFlowOpf.dualOptVal_le_reducedOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.dualOptVal ℓ fBar ≤ P.reducedOptVal ℓ fBar := by
  rw [P.dualOptVal_def, P.reducedOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨⟨pg, qg⟩, hpg, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (P.dualObj_le_reducedObj hpg hΓ)

/-- The dual optimal value is strictly greater than `⊥`. -/
theorem LinDistFlowOpf.bot_lt_dualOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    ⊥ < P.dualOptVal ℓ fBar := by
  obtain ⟨Γ, hΓ⟩ := P.dualFeasible_nonempty
  have h1 : (⊥ : EReal) < (P.dualObj ℓ fBar Γ : EReal) := EReal.bot_lt_coe _
  have h2 : (P.dualObj ℓ fBar Γ : EReal) ≤ P.dualOptVal ℓ fBar := by
    rw [P.dualOptVal_def]
    exact le_sSup (Set.mem_image_of_mem _ hΓ)
  exact lt_of_lt_of_le h1 h2

/-- The primal reduced optimal value is strictly greater than `⊥`. -/
theorem LinDistFlowOpf.bot_lt_reducedOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    ⊥ < P.reducedOptVal ℓ fBar :=
  (P.bot_lt_dualOptVal ℓ fBar).trans_le (P.dualOptVal_le_reducedOptVal ℓ fBar)

end WeakDuality

/-! ### 3. Perturbation analysis, unconditional strong duality, and attainment -/

section Perturbation

private abbrev PertIdx {n : ℕ} (N : RadialNetwork n) : Type :=
  LinConsIdx n ⊕ GenBus N ⊕ GenBus N ⊕ GenBus N ⊕ GenBus N ⊕ Fin n ⊕ Fin n ⊕ Fin n

private abbrev PertSpace {n : ℕ} (N : RadialNetwork n) : Type :=
  EuclideanSpace ℝ (PertIdx N)

private def idxLin {n : ℕ} {N : RadialNetwork n} (r : LinConsIdx n) : PertIdx N := .inl r
private def idxPlb {n : ℕ} {N : RadialNetwork n} (g : GenBus N) : PertIdx N := .inr (.inl g)
private def idxPub {n : ℕ} {N : RadialNetwork n} (g : GenBus N) : PertIdx N := .inr (.inr (.inl g))
private def idxQlb {n : ℕ} {N : RadialNetwork n} (g : GenBus N) : PertIdx N :=
  .inr (.inr (.inr (.inl g)))
private def idxQub {n : ℕ} {N : RadialNetwork n} (g : GenBus N) : PertIdx N :=
  .inr (.inr (.inr (.inr (.inl g))))
private def idxY {n : ℕ} {N : RadialNetwork n} (i : Fin n) : PertIdx N :=
  .inr (.inr (.inr (.inr (.inr (.inl i)))))
private def idxZ {n : ℕ} {N : RadialNetwork n} (i : Fin n) : PertIdx N :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
private def idxF {n : ℕ} {N : RadialNetwork n} (i : Fin n) : PertIdx N :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))

private def pertLin {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (r : LinConsIdx n) : ℝ :=
  u.ofLp (idxLin r)
private def pertPlb {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (g : GenBus N) : ℝ :=
  u.ofLp (idxPlb g)
private def pertPub {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (g : GenBus N) : ℝ :=
  u.ofLp (idxPub g)
private def pertQlb {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (g : GenBus N) : ℝ :=
  u.ofLp (idxQlb g)
private def pertQub {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (g : GenBus N) : ℝ :=
  u.ofLp (idxQub g)
private def pertY {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (i : Fin n) : ℝ :=
  u.ofLp (idxY i)
private def pertZ {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (i : Fin n) : ℝ :=
  u.ofLp (idxZ i)
private def pertF {n : ℕ} {N : RadialNetwork n} (u : PertSpace N) (i : Fin n) : ℝ :=
  u.ofLp (idxF i)

private def mkPert {n : ℕ} {N : RadialNetwork n}
    (uLin : LinConsIdx n → ℝ) (uPlb uPub uQlb uQub : GenBus N → ℝ)
    (uY uZ uF : Fin n → ℝ) : PertSpace N :=
  WithLp.toLp 2 <| Sum.elim uLin <| Sum.elim uPlb <| Sum.elim uPub <| Sum.elim uQlb <|
    Sum.elim uQub <| Sum.elim uY <| Sum.elim uZ uF

private noncomputable def pertBasis {n : ℕ} {N : RadialNetwork n} (j : PertIdx N) :
    PertSpace N := by
  classical
  exact WithLp.toLp 2 (Pi.single j (1 : ℝ))

private lemma pertBasis_apply_self {n : ℕ} {N : RadialNetwork n} (j : PertIdx N) :
    (pertBasis j).ofLp j = 1 := by
  classical
  simp [pertBasis]

private lemma pertBasis_apply_ne {n : ℕ} {N : RadialNetwork n} {j k : PertIdx N} (h : k ≠ j) :
    (pertBasis j).ofLp k = 0 := by
  classical
  simp [pertBasis, h]

private lemma pert_clm_eq {n : ℕ} {N : RadialNetwork n} (ψ : PertSpace N →L[ℝ] ℝ)
    (u : PertSpace N) :
    ψ u =
      (∑ r : LinConsIdx n, pertLin u r * ψ (pertBasis (idxLin r))) +
      (∑ g : GenBus N, pertPlb u g * ψ (pertBasis (idxPlb g))) +
      (∑ g : GenBus N, pertPub u g * ψ (pertBasis (idxPub g))) +
      (∑ g : GenBus N, pertQlb u g * ψ (pertBasis (idxQlb g))) +
      (∑ g : GenBus N, pertQub u g * ψ (pertBasis (idxQub g))) +
      (∑ i : Fin n, pertY u i * ψ (pertBasis (idxY i))) +
      (∑ i : Fin n, pertZ u i * ψ (pertBasis (idxZ i))) +
      (∑ i : Fin n, pertF u i * ψ (pertBasis (idxF i))) := by
  have hu : u = ∑ j : PertIdx N, u.ofLp j • pertBasis j := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [pertBasis_apply_ne hj.symm]) (by simp)]
    simp [pertBasis_apply_self]
  conv_lhs => rw [hu, map_sum]
  simp only [map_smul, smul_eq_mul, Fintype.sum_sum_type]
  simp only [pertLin, pertPlb, pertPub, pertQlb, pertQub, pertY, pertZ, pertF, idxLin, idxPlb,
    idxPub, idxQlb, idxQub, idxY, idxZ, idxF]
  ring

private lemma continuous_pert_coord {n : ℕ} {N : RadialNetwork n} (j : PertIdx N) :
    Continuous (fun u : PertSpace N ↦ u.ofLp j) :=
  (PiLp.continuous_apply 2 (fun _ : PertIdx N ↦ ℝ) j).comp continuous_id

private noncomputable def LinDistFlowOpf.PertFeasible {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (u : PertSpace N) (pg qg : GenVec N) : Prop :=
  (∀ r : LinConsIdx n,
    (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r - (P.linG *ᵥ ℓ.ofLp + P.linH) r ≤
      pertLin u r) ∧
  (∀ g : GenBus N,
    P.pgMin g - pg.ofLp g ≤ pertPlb u g ∧
    pg.ofLp g - P.pgMax g ≤ pertPub u g ∧
    P.qgMin g - qg.ofLp g ≤ pertQlb u g ∧
    qg.ofLp g - P.qgMax g ≤ pertQub u g) ∧
  ∀ i : Fin n,
    ‖WithLp.toLp 2 (N.branchRealFlow i pg ℓ + pertY u i,
      N.branchImagFlow i qg ℓ + pertZ u i)‖ ≤ fBar.ofLp i + pertF u i

private noncomputable def LinDistFlowOpf.pertOptVal {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (u : PertSpace N) : EReal :=
  sInf ((fun x : GenVec N × GenVec N ↦ (P.reducedObj x.1 : EReal)) ''
    {x | P.PertFeasible ℓ fBar u x.1 x.2})

private lemma LinDistFlowOpf.pertOptVal_le_of_pertFeasible {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) {ℓ : LoadDemand N} {fBar : BranchLimit n} {u : PertSpace N}
    {pg qg : GenVec N} (h : P.PertFeasible ℓ fBar u pg qg) :
    P.pertOptVal ℓ fBar u ≤ (P.reducedObj pg : EReal) :=
  sInf_le ⟨(pg, qg), h, rfl⟩

private lemma LinDistFlowOpf.reducedOptVal_le_of_feasible {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} (h : P.ReducedFeasible ℓ fBar pg qg) :
    P.reducedOptVal ℓ fBar ≤ (P.reducedObj pg : EReal) := by
  rw [P.reducedOptVal_def]
  exact sInf_le ⟨(pg, qg), h, rfl⟩

private lemma LinDistFlowOpf.pertFeasible_zero_iff {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) (pg qg : GenVec N) :
    P.PertFeasible ℓ fBar 0 pg qg ↔ P.ReducedFeasible ℓ fBar pg qg := by
  rw [P.reducedFeasible_iff]
  simp only [LinDistFlowOpf.PertFeasible, pertLin, pertPlb, pertPub, pertQlb, pertQub, pertY,
    pertZ, pertF, PiLp.zero_apply, sub_nonpos, add_zero, ← N.branchFlowVec_def]

private lemma LinDistFlowOpf.pertOptVal_zero {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.pertOptVal ℓ fBar 0 = P.reducedOptVal ℓ fBar := by
  rw [LinDistFlowOpf.pertOptVal, P.reducedOptVal_def]
  congr 1
  ext y
  simp [P.pertFeasible_zero_iff]

private lemma LinDistFlowOpf.pertOptVal_ne_bot {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) (u : PertSpace N) :
    P.pertOptVal ℓ fBar u ≠ ⊥ := by
  let lb : ℝ := ∑ g : GenBus N,
    min (P.tildeCg.ofLp g * (P.pgMin g - pertPlb u g))
      (P.tildeCg.ofLp g * (P.pgMax g + pertPub u g))
  have hlb : (lb : EReal) ≤ P.pertOptVal ℓ fBar u := by
    rw [LinDistFlowOpf.pertOptVal]
    refine le_sInf ?_
    rintro _ ⟨⟨pg, qg⟩, hfeas, rfl⟩
    rw [EReal.coe_le_coe_iff, P.reducedObj_def, inner_euclidean_eq_dotProduct]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hbox := hfeas.2.1 g
    rcases le_total 0 (P.tildeCg.ofLp g) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith [hbox.1]) hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith [hbox.2.1]) hc)
  exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe lb) hlb)

private lemma LinDistFlowOpf.pertFeasible_add_smul {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    {u₁ u₂ : PertSpace N} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    (h₁ : P.PertFeasible ℓ fBar u₁ pg₁ qg₁) (h₂ : P.PertFeasible ℓ fBar u₂ pg₂ qg₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.PertFeasible ℓ fBar (a • u₁ + b • u₂) (a • pg₁ + b • pg₂) (a • qg₁ + b • qg₂) := by
  have hsub : ∀ x₁ x₂ k : ℝ, k - (a * x₁ + b * x₂) = a * (k - x₁) + b * (k - x₂) ∧
      (a * x₁ + b * x₂) - k = a * (x₁ - k) + b * (x₂ - k) := fun x₁ x₂ k ↦
    ⟨calc k - (a * x₁ + b * x₂) = (a + b) * k - (a * x₁ + b * x₂) := by rw [hab, one_mul]
      _ = _ := by ring,
     calc (a * x₁ + b * x₂) - k = (a * x₁ + b * x₂) - (a + b) * k := by rw [hab, one_mul]
      _ = _ := by ring⟩
  have hadd : ∀ x₁ x₂ y₁ y₂ z : ℝ, (a * x₁ + b * x₂ + z) + (a * y₁ + b * y₂) =
      a * (x₁ + z + y₁) + b * (x₂ + z + y₂) := fun x₁ x₂ y₁ y₂ z ↦ by
    calc (a * x₁ + b * x₂ + z) + (a * y₁ + b * y₂)
        = (a * x₁ + b * x₂ + (a + b) * z) + (a * y₁ + b * y₂) := by rw [hab, one_mul]
      _ = _ := by ring
  refine ⟨fun r ↦ ?_, fun g ↦ ?_, fun i ↦ ?_⟩
  · let c := (P.linG *ᵥ ℓ.ofLp + P.linH) r
    have heq : (P.linMp *ᵥ (a • pg₁ + b • pg₂).ofLp +
          P.linMq *ᵥ (a • qg₁ + b • qg₂).ofLp) r - c =
        a * ((P.linMp *ᵥ pg₁.ofLp + P.linMq *ᵥ qg₁.ofLp) r - c) +
          b * ((P.linMp *ᵥ pg₂.ofLp + P.linMq *ᵥ qg₂.ofLp) r - c) := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_smul,
        WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (a * (P.linMp *ᵥ pg₁.ofLp) r + b * (P.linMp *ᵥ pg₂.ofLp) r +
            (a * (P.linMq *ᵥ qg₁.ofLp) r + b * (P.linMq *ᵥ qg₂.ofLp) r)) - c
          = (a * ((P.linMp *ᵥ pg₁.ofLp) r + (P.linMq *ᵥ qg₁.ofLp) r) +
              b * ((P.linMp *ᵥ pg₂.ofLp) r + (P.linMq *ᵥ qg₂.ofLp) r)) - c := by ring
        _ = _ := (hsub _ _ c).2
        _ = _ := by ring
    have hrhs : pertLin (a • u₁ + b • u₂) r = a * pertLin u₁ r + b * pertLin u₂ r := by
      simp [pertLin]
    rw [show (P.linG *ᵥ ℓ.ofLp + P.linH) r = c from rfl, heq, hrhs]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.1 r) ha)
      (mul_le_mul_of_nonneg_left (h₂.1 r) hb)
  · have hb₁ := h₁.2.1 g; have hb₂ := h₂.2.1 g
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [pertPlb, (hsub _ _ (P.pgMin g)).1] using
        add_le_add (mul_le_mul_of_nonneg_left hb₁.1 ha) (mul_le_mul_of_nonneg_left hb₂.1 hb)
    · simpa [pertPub, (hsub _ _ (P.pgMax g)).2] using
        add_le_add (mul_le_mul_of_nonneg_left hb₁.2.1 ha) (mul_le_mul_of_nonneg_left hb₂.2.1 hb)
    · simpa [pertQlb, (hsub _ _ (P.qgMin g)).1] using
        add_le_add (mul_le_mul_of_nonneg_left hb₁.2.2.1 ha)
          (mul_le_mul_of_nonneg_left hb₂.2.2.1 hb)
    · simpa [pertQub, (hsub _ _ (P.qgMax g)).2] using
        add_le_add (mul_le_mul_of_nonneg_left hb₁.2.2.2 ha)
          (mul_le_mul_of_nonneg_left hb₂.2.2.2 hb)
  · have hre : N.branchRealFlow i (a • pg₁ + b • pg₂) ℓ + pertY (a • u₁ + b • u₂) i =
        a * (N.branchRealFlow i pg₁ ℓ + pertY u₁ i) +
          b * (N.branchRealFlow i pg₂ ℓ + pertY u₂ i) := by
      simp only [N.branchRealFlow_def, inner_add_right, inner_smul_right, pertY, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      exact hadd _ _ _ _ _
    have him : N.branchImagFlow i (a • qg₁ + b • qg₂) ℓ + pertZ (a • u₁ + b • u₂) i =
        a * (N.branchImagFlow i qg₁ ℓ + pertZ u₁ i) +
          b * (N.branchImagFlow i qg₂ ℓ + pertZ u₂ i) := by
      simp only [N.branchImagFlow_def, inner_add_right, inner_smul_right, pertZ, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      exact hadd _ _ _ _ _
    have hvec : WithLp.toLp 2
          (N.branchRealFlow i (a • pg₁ + b • pg₂) ℓ + pertY (a • u₁ + b • u₂) i,
            N.branchImagFlow i (a • qg₁ + b • qg₂) ℓ + pertZ (a • u₁ + b • u₂) i) =
        a • WithLp.toLp 2 (N.branchRealFlow i pg₁ ℓ + pertY u₁ i,
            N.branchImagFlow i qg₁ ℓ + pertZ u₁ i) +
          b • WithLp.toLp 2 (N.branchRealFlow i pg₂ ℓ + pertY u₂ i,
            N.branchImagFlow i qg₂ ℓ + pertZ u₂ i) :=
      congrArg (WithLp.toLp 2) (Prod.ext hre him)
    have hf : fBar.ofLp i + pertF (a • u₁ + b • u₂) i =
        a * (fBar.ofLp i + pertF u₁ i) + b * (fBar.ofLp i + pertF u₂ i) := by
      simp only [pertF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simpa [add_comm, add_left_comm] using
        hadd (0 : ℝ) 0 (u₁.ofLp (idxF i)) (u₂.ofLp (idxF i)) (fBar.ofLp i)
    rw [hvec, hf]
    calc
      ‖a • WithLp.toLp 2 (N.branchRealFlow i pg₁ ℓ + pertY u₁ i,
            N.branchImagFlow i qg₁ ℓ + pertZ u₁ i) +
          b • WithLp.toLp 2 (N.branchRealFlow i pg₂ ℓ + pertY u₂ i,
            N.branchImagFlow i qg₂ ℓ + pertZ u₂ i)‖
        ≤ ‖a • WithLp.toLp 2 (N.branchRealFlow i pg₁ ℓ + pertY u₁ i,
            N.branchImagFlow i qg₁ ℓ + pertZ u₁ i)‖ +
          ‖b • WithLp.toLp 2 (N.branchRealFlow i pg₂ ℓ + pertY u₂ i,
            N.branchImagFlow i qg₂ ℓ + pertZ u₂ i)‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp 2 (N.branchRealFlow i pg₁ ℓ + pertY u₁ i,
            N.branchImagFlow i qg₁ ℓ + pertZ u₁ i)‖ +
          b * ‖WithLp.toLp 2 (N.branchRealFlow i pg₂ ℓ + pertY u₂ i,
            N.branchImagFlow i qg₂ ℓ + pertZ u₂ i)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (fBar.ofLp i + pertF u₁ i) + b * (fBar.ofLp i + pertF u₂ i) :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 i) ha)
            (mul_le_mul_of_nonneg_left (h₂.2.2 i) hb)

private lemma LinDistFlowOpf.convex_epigraph_pertOptVal {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    Convex ℝ {p : PertSpace N × ℝ | P.pertOptVal ℓ fBar p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨u₁, r₁⟩
  rcases p₂ with ⟨u₂, r₂⟩
  change P.pertOptVal ℓ fBar u₁ ≤ (r₁ : EReal) at hp₁
  change P.pertOptVal ℓ fBar u₂ ≤ (r₂ : EReal) at hp₂
  change P.pertOptVal ℓ fBar (a • u₁ + b • u₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  have hε : ∀ ε : ℝ, 0 < ε →
      P.pertOptVal ℓ fBar (a • u₁ + b • u₂) ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
    intro ε hpos
    have h₁ : P.pertOptVal ℓ fBar u₁ < ((r₁ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hp₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have h₂ : P.pertOptVal ℓ fBar u₂ < ((r₂ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hp₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [LinDistFlowOpf.pertOptVal, sInf_lt_iff] at h₁ h₂
    obtain ⟨_, ⟨⟨pg₁, qg₁⟩, hfeas₁, rfl⟩, hobj₁⟩ := h₁
    obtain ⟨_, ⟨⟨pg₂, qg₂⟩, hfeas₂, rfl⟩, hobj₂⟩ := h₂
    rw [EReal.coe_lt_coe_iff] at hobj₁ hobj₂
    have hfeas := P.pertFeasible_add_smul ℓ fBar hfeas₁ hfeas₂ ha hb hab
    have hle : P.pertOptVal ℓ fBar (a • u₁ + b • u₂) ≤
        (P.reducedObj (a • pg₁ + b • pg₂) : EReal) :=
      P.pertOptVal_le_of_pertFeasible hfeas
    refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hobj : P.reducedObj (a • pg₁ + b • pg₂) =
        a * P.reducedObj pg₁ + b * P.reducedObj pg₂ := by
      simp only [P.reducedObj_def, inner_add_right, inner_smul_right]
    rw [hobj]
    nlinarith [mul_le_mul_of_nonneg_left hobj₁.le ha, mul_le_mul_of_nonneg_left hobj₂.le hb]
  by_contra! hlt
  induction hval : P.pertOptVal ℓ fBar (a • u₁ + b • u₂) using EReal.rec with
  | bot => exact P.pertOptVal_ne_bot ℓ fBar (a • u₁ + b • u₂) hval
  | top =>
    have h1 := hε 1 zero_lt_one
    rw [hval] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  | coe y =>
    rw [hval, EReal.coe_lt_coe_iff] at hlt
    have hhalf := hε ((y - (a * r₁ + b * r₂)) / 2) (by linarith)
    rw [hval, EReal.coe_le_coe_iff] at hhalf
    linarith

private lemma LinDistFlowOpf.isClosed_pertFeasible {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    IsClosed {p : PertSpace N × GenVec N × GenVec N | P.PertFeasible ℓ fBar p.1 p.2.1 p.2.2} := by
  have h1 : IsClosed {p : PertSpace N × GenVec N × GenVec N |
      ∀ r : LinConsIdx n,
        (P.linMp *ᵥ p.2.1.ofLp + P.linMq *ᵥ p.2.2.ofLp) r - (P.linG *ᵥ ℓ.ofLp + P.linH) r ≤
          pertLin p.1 r} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ ((continuous_pert_coord (idxLin r)).comp
        continuous_fst)
    refine Continuous.sub ?_ continuous_const
    have hMp : Continuous fun p : PertSpace N × GenVec N × GenVec N ↦
        (P.linMp *ᵥ p.2.1.ofLp) r := by
      have heq : (fun p : PertSpace N × GenVec N × GenVec N ↦ (P.linMp *ᵥ p.2.1.ofLp) r) =
          fun p ↦ inner ℝ (WithLp.toLp 2 (P.linMp r)) p.2.1 := by
        ext p; simp [inner_euclidean_eq_dotProduct, Matrix.mulVec, dotProduct]
      rw [heq]
      exact continuous_const.inner (continuous_fst.comp continuous_snd)
    have hMq : Continuous fun p : PertSpace N × GenVec N × GenVec N ↦
        (P.linMq *ᵥ p.2.2.ofLp) r := by
      have heq : (fun p : PertSpace N × GenVec N × GenVec N ↦ (P.linMq *ᵥ p.2.2.ofLp) r) =
          fun p ↦ inner ℝ (WithLp.toLp 2 (P.linMq r)) p.2.2 := by
        ext p; simp [inner_euclidean_eq_dotProduct, Matrix.mulVec, dotProduct]
      rw [heq]
      exact continuous_const.inner (continuous_snd.comp continuous_snd)
    exact hMp.add hMq
  have h2 : IsClosed {p : PertSpace N × GenVec N × GenVec N |
      ∀ g : GenBus N,
        P.pgMin g - p.2.1.ofLp g ≤ pertPlb p.1 g ∧
        p.2.1.ofLp g - P.pgMax g ≤ pertPub p.1 g ∧
        P.qgMin g - p.2.2.ofLp g ≤ pertQlb p.1 g ∧
        p.2.2.ofLp g - P.qgMax g ≤ pertQub p.1 g} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun g ↦ ?_
    have hpg : Continuous fun p : PertSpace N × GenVec N × GenVec N ↦ p.2.1.ofLp g :=
      ((PiLp.continuous_apply 2 (fun _ : GenBus N ↦ ℝ) g).comp continuous_fst).comp continuous_snd
    have hqg : Continuous fun p : PertSpace N × GenVec N × GenVec N ↦ p.2.2.ofLp g :=
      ((PiLp.continuous_apply 2 (fun _ : GenBus N ↦ ℝ) g).comp continuous_snd).comp continuous_snd
    exact (isClosed_le (continuous_const.sub hpg)
        ((continuous_pert_coord (idxPlb g)).comp continuous_fst)).inter
      ((isClosed_le (hpg.sub continuous_const)
        ((continuous_pert_coord (idxPub g)).comp continuous_fst)).inter
      ((isClosed_le (continuous_const.sub hqg)
        ((continuous_pert_coord (idxQlb g)).comp continuous_fst)).inter
      (isClosed_le (hqg.sub continuous_const)
        ((continuous_pert_coord (idxQub g)).comp continuous_fst))))
  have h3 : IsClosed {p : PertSpace N × GenVec N × GenVec N |
      ∀ i : Fin n,
        ‖WithLp.toLp 2 (N.branchRealFlow i p.2.1 ℓ + pertY p.1 i,
          N.branchImagFlow i p.2.2 ℓ + pertZ p.1 i)‖ ≤ fBar.ofLp i + pertF p.1 i} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ (continuous_const.add
        ((continuous_pert_coord (idxF i)).comp continuous_fst))
    have hre : Continuous fun p : PertSpace N × GenVec N × GenVec N ↦
        N.branchRealFlow i p.2.1 ℓ + pertY p.1 i :=
      (((continuous_const.inner continuous_id).add continuous_const).comp
        (continuous_fst.comp continuous_snd)).add
        ((continuous_pert_coord (idxY i)).comp continuous_fst)
    have him : Continuous fun p : PertSpace N × GenVec N × GenVec N ↦
        N.branchImagFlow i p.2.2 ℓ + pertZ p.1 i :=
      (((continuous_const.inner continuous_id).add continuous_const).comp
        (continuous_snd.comp continuous_snd)).add
        ((continuous_pert_coord (idxZ i)).comp continuous_fst)
    exact continuous_norm.comp
      ((WithLp.prod_continuous_toLp (p := 2) (α := ℝ) (β := ℝ)).comp (hre.prodMk him))
  exact h1.inter (h2.inter h3)

private lemma norm_genVec_le_of_box {n : ℕ} {N : RadialNetwork n} (x : GenVec N)
    (a b : GenBus N → ℝ) (h : ∀ g : GenBus N, a g ≤ x.ofLp g ∧ x.ofLp g ≤ b g) :
    ‖x‖ ≤ Real.sqrt (∑ g : GenBus N, (|a g| + |b g|) ^ 2) := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (∑ g : GenBus N, (|a g| + |b g|) ^ 2)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun g _ ↦ sq_nonneg _)]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    rw [Real.norm_eq_abs]
    have habs : |x.ofLp g| ≤ |a g| + |b g| := by
      rw [abs_le]
      exact ⟨by linarith [(h g).1, neg_abs_le (a g), abs_nonneg (b g)],
        by linarith [(h g).2, le_abs_self (b g), abs_nonneg (a g)]⟩
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  nlinarith [norm_nonneg x, Real.sqrt_nonneg (∑ g : GenBus N, (|a g| + |b g|) ^ 2)]

private lemma LinDistFlowOpf.pertFeasible_mem_closedBall {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) (C : ℝ)
    {u : PertSpace N} {pg qg : GenVec N} (hfeas : P.PertFeasible ℓ fBar u pg qg)
    (hu : ∀ j : PertIdx N, |u.ofLp j| ≤ C) :
    (pg, qg) ∈ Metric.closedBall (0 : GenVec N × GenVec N)
      (max (Real.sqrt (∑ g : GenBus N, (|P.pgMin g - C| + |P.pgMax g + C|) ^ 2))
           (Real.sqrt (∑ g : GenBus N, (|P.qgMin g - C| + |P.qgMax g + C|) ^ 2))) := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hbox := hfeas.2.1
  have hp := norm_genVec_le_of_box pg (fun g ↦ P.pgMin g - C) (fun g ↦ P.pgMax g + C) fun g ↦
    ⟨by have h1 : |pertPlb u g| ≤ C := hu (idxPlb g)
        linarith [(hbox g).1, le_abs_self (pertPlb u g)],
     by have h2 : |pertPub u g| ≤ C := hu (idxPub g)
        linarith [(hbox g).2.1, le_abs_self (pertPub u g)]⟩
  have hq := norm_genVec_le_of_box qg (fun g ↦ P.qgMin g - C) (fun g ↦ P.qgMax g + C) fun g ↦
    ⟨by have h1 : |pertQlb u g| ≤ C := hu (idxQlb g)
        linarith [(hbox g).2.2.1, le_abs_self (pertQlb u g)],
     by have h2 : |pertQub u g| ≤ C := hu (idxQub g)
        linarith [(hbox g).2.2.2, le_abs_self (pertQub u g)]⟩
  exact max_le (hp.trans (le_max_left _ _)) (hq.trans (le_max_right _ _))

private lemma closedBall_tendsto_subseq {n : ℕ} {N : RadialNetwork n}
    (seq : ℕ → GenVec N × GenVec N) (R : ℝ)
    (hball : ∀ k, seq k ∈ Metric.closedBall (0 : GenVec N × GenVec N) R) :
    ∃ (pg₀ qg₀ : GenVec N) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ seq (φ k)) Filter.atTop (nhds (pg₀, qg₀)) := by
  obtain ⟨⟨pg₀, qg₀⟩, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : GenVec N × GenVec N) R).tendsto_subseq hball
  exact ⟨pg₀, qg₀, φ, hφ, hlim⟩

private lemma LinDistFlowOpf.pertOptVal_seq_exists {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) (r : ℝ)
    (u : ℕ → PertSpace N) (hu_mem : ∀ k : ℕ, P.pertOptVal ℓ fBar (u k) ≤ (r : EReal)) :
    ∃ seq : ℕ → GenVec N × GenVec N,
      (∀ k, P.PertFeasible ℓ fBar (u k) (seq k).1 (seq k).2) ∧
      (∀ k, P.reducedObj (seq k).1 < r + 1 / ((k : ℝ) + 1)) := by
  have hex : ∀ k : ℕ, ∃ x : GenVec N × GenVec N,
      P.PertFeasible ℓ fBar (u k) x.1 x.2 ∧ P.reducedObj x.1 < r + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : P.pertOptVal ℓ fBar (u k) < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
      lt_of_le_of_lt (hu_mem k) (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (by positivity)))
    rw [LinDistFlowOpf.pertOptVal, sInf_lt_iff] at hk
    obtain ⟨_, ⟨x, hfeas, rfl⟩, hobj⟩ := hk
    exact ⟨x, hfeas, EReal.coe_lt_coe_iff.mp hobj⟩
  obtain ⟨seq, hseq⟩ := Classical.axiom_of_choice hex
  exact ⟨seq, fun k ↦ (hseq k).1, fun k ↦ (hseq k).2⟩

private lemma LinDistFlowOpf.pertOptVal_limit_le {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) (r : ℝ)
    (u : ℕ → PertSpace N) (u₀ : PertSpace N)
    (hu_mem : ∀ k : ℕ, P.pertOptVal ℓ fBar (u k) ≤ (r : EReal))
    (hu_dist : ∀ k : ℕ, dist (u k) u₀ < 1 / ((k : ℝ) + 1)) :
    P.pertOptVal ℓ fBar u₀ ≤ (r : EReal) := by
  obtain ⟨seq, hfeas, hobj⟩ := P.pertOptVal_seq_exists ℓ fBar r u hu_mem
  have hC : ∃ C : ℝ, ∀ k (j : PertIdx N), |(u k).ofLp j| ≤ C := by
    refine ⟨‖u₀‖ + 1, fun k j ↦ ?_⟩
    have hd1 : dist (u k) u₀ < 1 :=
      (hu_dist k).trans_le (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])
        (by positivity))
    have hnorm : ‖u k‖ ≤ ‖u₀‖ + 1 := by
      calc ‖u k‖ = ‖u₀ + (u k - u₀)‖ := by simp
        _ ≤ ‖u₀‖ + ‖u k - u₀‖ := norm_add_le _ _
        _ ≤ ‖u₀‖ + 1 := by rw [← dist_eq_norm]; linarith
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u k) j).trans hnorm
  obtain ⟨C, hcoord⟩ := hC
  obtain ⟨pg₀, qg₀, φ, hφ, hlim⟩ := closedBall_tendsto_subseq seq _ fun k ↦
    P.pertFeasible_mem_closedBall ℓ fBar C (hfeas k) (hcoord k)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds u₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    exact ⟨K, fun k hk ↦ (hu_dist k).trans_le <|
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
        hK.le⟩
  have hfeas₀ : P.PertFeasible ℓ fBar u₀ pg₀ qg₀ :=
    (P.isClosed_pertFeasible ℓ fBar).mem_of_tendsto
      ((hu_lim.comp hφ.tendsto_atTop).prodMk_nhds hlim)
      (Filter.Eventually.of_forall fun k ↦ hfeas (φ k))
  have hred_cont : Continuous (fun x : GenVec N × GenVec N ↦ P.reducedObj x.1) :=
    (continuous_const.inner continuous_id).comp continuous_fst
  have hobj_lim : Filter.Tendsto (fun k ↦ P.reducedObj (seq (φ k)).1) Filter.atTop
      (nhds (P.reducedObj pg₀)) := hred_cont.continuousAt.tendsto.comp hlim
  have hr_lim : Filter.Tendsto (fun k ↦ r + 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds r) := by
    simpa using (tendsto_const_nhds (x := r)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  exact (P.pertOptVal_le_of_pertFeasible hfeas₀).trans
    (EReal.coe_le_coe_iff.mpr (le_of_tendsto_of_tendsto' hobj_lim hr_lim fun k ↦ (hobj (φ k)).le))

private lemma LinDistFlowOpf.isClosed_sublevel_pertOptVal {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) (r : ℝ) :
    IsClosed {u : PertSpace N | P.pertOptVal ℓ fBar u ≤ (r : EReal)} := by
  rw [← closure_subset_iff_isClosed]
  intro u₀ hu₀
  rw [Metric.mem_closure_iff] at hu₀
  have hex : ∀ k : ℕ, ∃ u : PertSpace N,
      P.pertOptVal ℓ fBar u ≤ (r : EReal) ∧ dist u u₀ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨u, hu, hd⟩ := hu₀ (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, dist_comm u₀ u ▸ hd⟩
  obtain ⟨u, hu⟩ := Classical.axiom_of_choice hex
  exact P.pertOptVal_limit_le ℓ fBar r u u₀ (fun k ↦ (hu k).1) (fun k ↦ (hu k).2)

private lemma LinDistFlowOpf.lowerSemicontinuous_pertOptVal {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    LowerSemicontinuous (P.pertOptVal ℓ fBar) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a using EReal.rec with
  | bot =>
    have heq : P.pertOptVal ℓ fBar ⁻¹' Set.Iic ⊥ = ∅ := by
      ext u; simp [P.pertOptVal_ne_bot ℓ fBar u]
    rw [heq]; exact isClosed_empty
  | top =>
    have heq : P.pertOptVal ℓ fBar ⁻¹' Set.Iic ⊤ = Set.univ := by ext u; simp
    rw [heq]; exact isClosed_univ
  | coe r =>
    simpa [Set.preimage, Set.Iic] using P.isClosed_sublevel_pertOptVal ℓ fBar r

private noncomputable def LinDistFlowOpf.pertBase {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n) : PertSpace N :=
  mkPert (fun r ↦ -(P.linG *ᵥ ℓ.ofLp + P.linH) r) P.pgMin (-P.pgMax) P.qgMin (-P.qgMax)
    (fun i ↦ -N.branchRealFlow i 0 ℓ) (fun i ↦ -N.branchImagFlow i 0 ℓ) (fun i ↦ -fBar.ofLp i)

private lemma LinDistFlowOpf.pertFeasible_u0_add {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (Δu : PertSpace N) (hlin : ∀ r, 0 ≤ pertLin Δu r)
    (hplb : ∀ g, 0 ≤ pertPlb Δu g) (hpub : ∀ g, 0 ≤ pertPub Δu g)
    (hqlb : ∀ g, 0 ≤ pertQlb Δu g) (hqub : ∀ g, 0 ≤ pertQub Δu g)
    (hcon : ∀ i, ‖WithLp.toLp 2 (pertY Δu i, pertZ Δu i)‖ ≤ pertF Δu i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.PertFeasible ℓ fBar (P.pertBase ℓ fBar + t • Δu) 0 0 := by
  let u₀ := P.pertBase ℓ fBar
  refine ⟨fun r ↦ ?_, fun g ↦ ⟨?_, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · have h0 : (P.linMp *ᵥ (0 : GenVec N).ofLp + P.linMq *ᵥ (0 : GenVec N).ofLp) r -
        (P.linG *ᵥ ℓ.ofLp + P.linH) r = pertLin u₀ r := by
      simp [u₀, pertBase, pertLin, mkPert, idxLin]
    have hp : pertLin (u₀ + t • Δu) r = pertLin u₀ r + t * pertLin Δu r := rfl
    rw [h0, hp]; linarith [mul_nonneg ht (hlin r)]
  · change P.pgMin g - 0 ≤ pertPlb u₀ g + t * pertPlb Δu g
    have h0 : pertPlb u₀ g = P.pgMin g := rfl
    linarith [mul_nonneg ht (hplb g)]
  · change 0 - P.pgMax g ≤ pertPub u₀ g + t * pertPub Δu g
    have h0 : pertPub u₀ g = -P.pgMax g := rfl
    linarith [mul_nonneg ht (hpub g)]
  · change P.qgMin g - 0 ≤ pertQlb u₀ g + t * pertQlb Δu g
    have h0 : pertQlb u₀ g = P.qgMin g := rfl
    linarith [mul_nonneg ht (hqlb g)]
  · change 0 - P.qgMax g ≤ pertQub u₀ g + t * pertQub Δu g
    have h0 : pertQub u₀ g = -P.qgMax g := rfl
    linarith [mul_nonneg ht (hqub g)]
  · have hy0 : N.branchRealFlow i 0 ℓ + pertY (u₀ + t • Δu) i = t * pertY Δu i := by
      change N.branchRealFlow i 0 ℓ + (-N.branchRealFlow i 0 ℓ + t * pertY Δu i) = _; ring
    have hz0 : N.branchImagFlow i 0 ℓ + pertZ (u₀ + t • Δu) i = t * pertZ Δu i := by
      change N.branchImagFlow i 0 ℓ + (-N.branchImagFlow i 0 ℓ + t * pertZ Δu i) = _; ring
    have hf0 : fBar.ofLp i + pertF (u₀ + t • Δu) i = t * pertF Δu i := by
      change fBar.ofLp i + (-fBar.ofLp i + t * pertF Δu i) = _; ring
    rw [hy0, hz0, hf0, show WithLp.toLp 2 (t * pertY Δu i, t * pertZ Δu i) =
        t • WithLp.toLp 2 (pertY Δu i, pertZ Δu i) from
      congrArg (WithLp.toLp 2) (Prod.ext rfl rfl), norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hcon i) ht

private noncomputable def pertDual {n : ℕ} {N : RadialNetwork n} (ψ : PertSpace N →L[ℝ] ℝ) :
    DualMultipliers N where
  lam r := -ψ (pertBasis (idxLin r))
  alphaLb g := -ψ (pertBasis (idxPlb g))
  alphaUb g := -ψ (pertBasis (idxPub g))
  betaLb g := -ψ (pertBasis (idxQlb g))
  betaUb g := -ψ (pertBasis (idxQub g))
  theta i := -ψ (pertBasis (idxY i))
  phi i := -ψ (pertBasis (idxZ i))
  mu i := -ψ (pertBasis (idxF i))

private lemma LinDistFlowOpf.pert_ray_nonpos {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (ψ : PertSpace N →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ u : PertSpace N, ((ψ u + c : ℝ) : EReal) ≤ P.pertOptVal ℓ fBar u)
    (Δu : PertSpace N)
    (hΔ : ∀ t : ℝ, 0 ≤ t → P.PertFeasible ℓ fBar (P.pertBase ℓ fBar + t • Δu) 0 0) :
    ψ Δu ≤ 0 := by
  let u₀ := P.pertBase ℓ fBar
  have hbound : ∀ t : ℝ, 0 ≤ t → ψ u₀ + c + t * ψ Δu ≤ 0 := fun t ht ↦ by
    have h3 := EReal.coe_le_coe_iff.mp
      ((hle (u₀ + t • Δu)).trans (P.pertOptVal_le_of_pertFeasible (hΔ t ht)))
    have h0 : P.reducedObj (0 : GenVec N) = 0 := by simp [P.reducedObj_def]
    rw [h0, map_add, map_smul, smul_eq_mul] at h3; linarith
  by_contra! hpos
  have hbad := hbound ((1 - (ψ u₀ + c)) / ψ Δu ⊔ 0) (le_max_right _ _)
  have heq : ((1 - (ψ u₀ + c)) / ψ Δu) * ψ Δu = 1 - (ψ u₀ + c) := by field_simp [hpos.ne']
  have hlin : 1 - (ψ u₀ + c) ≤ ((1 - (ψ u₀ + c)) / ψ Δu ⊔ 0) * ψ Δu :=
    heq.symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  linarith

private lemma LinDistFlowOpf.pert_nonneg_basis {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (ψ : PertSpace N →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ u : PertSpace N, ((ψ u + c : ℝ) : EReal) ≤ P.pertOptVal ℓ fBar u)
    (idx : PertIdx N) (hy : ∀ i : Fin n, idx ≠ idxY i) (hz : ∀ i : Fin n, idx ≠ idxZ i) :
    0 ≤ -ψ (pertBasis idx) := by
  suffices h : ψ (pertBasis idx) ≤ 0 by linarith
  have h01 : ∀ k : PertIdx N, 0 ≤ (pertBasis idx).ofLp k := fun k ↦ by
    by_cases h : k = idx
    · subst h; rw [pertBasis_apply_self]; norm_num
    · rw [pertBasis_apply_ne h]
  exact P.pert_ray_nonpos ℓ fBar ψ c hle (pertBasis idx) fun t ht ↦
    P.pertFeasible_u0_add ℓ fBar (pertBasis idx) (fun r ↦ h01 (idxLin r))
      (fun g ↦ h01 (idxPlb g)) (fun g ↦ h01 (idxPub g)) (fun g ↦ h01 (idxQlb g))
      (fun g ↦ h01 (idxQub g)) (fun i ↦ by
        change ‖WithLp.toLp 2 ((pertBasis idx).ofLp (idxY i), (pertBasis idx).ofLp (idxZ i))‖ ≤
          (pertBasis idx).ofLp (idxF i)
        rw [pertBasis_apply_ne (fun h ↦ hy i h.symm), pertBasis_apply_ne (fun h ↦ hz i h.symm)]
        simpa using h01 (idxF i)) ht

private lemma LinDistFlowOpf.pert_soc_le {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (ψ : PertSpace N →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ u : PertSpace N, ((ψ u + c : ℝ) : EReal) ≤ P.pertOptVal ℓ fBar u) (i : Fin n) :
    ‖WithLp.toLp 2 ((pertDual ψ).theta i, (pertDual ψ).phi i)‖ ≤ (pertDual ψ).mu i := by
  let Γ := pertDual ψ
  let nrm : ℝ := ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖
  let Δu : PertSpace N := mkPert 0 0 0 0 0 (fun j ↦ if j = i then -Γ.theta i else 0)
    (fun j ↦ if j = i then -Γ.phi i else 0) (fun j ↦ if j = i then nrm else 0)
  have hΔ : ψ Δu ≤ 0 := P.pert_ray_nonpos ℓ fBar ψ c hle Δu fun t ht ↦
    P.pertFeasible_u0_add ℓ fBar Δu (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun j ↦ by
        change ‖WithLp.toLp 2 (if j = i then -Γ.theta i else 0,
            if j = i then -Γ.phi i else 0)‖ ≤ if j = i then nrm else 0
        by_cases hij : j = i
        · subst hij; simp only [ite_true]
          have hneg : WithLp.toLp 2 (-Γ.theta j, -Γ.phi j) =
              (-1 : ℝ) • WithLp.toLp 2 (Γ.theta j, Γ.phi j) := by
            rw [← WithLp.toLp_smul]; exact congrArg (WithLp.toLp 2) (Prod.ext (by simp) (by simp))
          rw [hneg, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg, one_mul]
        · simp [hij]) ht
  have hψΔ : ψ Δu = nrm ^ 2 - nrm * Γ.mu i := by
    rw [pert_clm_eq ψ Δu]
    have h0 : (∑ r : LinConsIdx n, pertLin Δu r * ψ (pertBasis (idxLin r))) +
        (∑ g : GenBus N, pertPlb Δu g * ψ (pertBasis (idxPlb g))) +
        (∑ g : GenBus N, pertPub Δu g * ψ (pertBasis (idxPub g))) +
        (∑ g : GenBus N, pertQlb Δu g * ψ (pertBasis (idxQlb g))) +
        (∑ g : GenBus N, pertQub Δu g * ψ (pertBasis (idxQub g))) = 0 := by
      simp [Δu, pertLin, pertPlb, pertPub, pertQlb, pertQub, mkPert, idxLin, idxPlb, idxPub,
        idxQlb, idxQub]
    have hyS : ∑ j : Fin n, pertY Δu j * ψ (pertBasis (idxY j)) = -Γ.theta i * -Γ.theta i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Δu, pertY, mkPert, idxY, hj]) (by simp)]
      simp [Δu, pertY, mkPert, idxY, Γ, pertDual]
    have hzS : ∑ j : Fin n, pertZ Δu j * ψ (pertBasis (idxZ j)) = -Γ.phi i * -Γ.phi i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Δu, pertZ, mkPert, idxZ, hj]) (by simp)]
      simp [Δu, pertZ, mkPert, idxZ, Γ, pertDual]
    have hfS : ∑ j : Fin n, pertF Δu j * ψ (pertBasis (idxF j)) = nrm * -Γ.mu i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Δu, pertF, mkPert, idxF, hj]) (by simp)]
      simp [Δu, pertF, mkPert, idxF, Γ, pertDual]
    rw [h0, zero_add, hyS, hzS, hfS, norm_toLp2_pair_sq]; linarith
  rw [hψΔ] at hΔ
  have hμ := P.pert_nonneg_basis ℓ fBar ψ c hle (idxF i) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h)
  by_cases hnrm : nrm = 0
  · change nrm ≤ (pertDual ψ).mu i
    rw [hnrm]
    exact hμ
  · have hnrm_pos : 0 < nrm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnrm)
    nlinarith

private lemma LinDistFlowOpf.pert_lagrangian_tight {n : ℕ} {N : RadialNetwork n}
    (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (ψ : PertSpace N →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ u : PertSpace N, ((ψ u + c : ℝ) : EReal) ≤ P.pertOptVal ℓ fBar u)
    (pg qg : GenVec N) : c ≤ P.lagrangian ℓ fBar pg qg 0 0 (pertDual ψ) := by
  let Γ := pertDual ψ
  let uT : PertSpace N := mkPert
    (fun r ↦ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r - (P.linG *ᵥ ℓ.ofLp + P.linH) r)
    (fun g ↦ P.pgMin g - pg.ofLp g) (fun g ↦ pg.ofLp g - P.pgMax g)
    (fun g ↦ P.qgMin g - qg.ofLp g) (fun g ↦ qg.ofLp g - P.qgMax g)
    (fun i ↦ -N.branchRealFlow i pg ℓ) (fun i ↦ -N.branchImagFlow i qg ℓ) (fun i ↦ -fBar.ofLp i)
  have huT_feas : P.PertFeasible ℓ fBar uT pg qg := by
    refine ⟨fun r ↦ ?_, fun g ↦ ⟨?_, ?_, ?_, ?_⟩, fun i ↦ ?_⟩ <;>
      simp [uT, pertLin, pertPlb, pertPub, pertQlb, pertQub, pertY, pertZ, pertF, mkPert,
        idxLin, idxPlb, idxPub, idxQlb, idxQub, idxY, idxZ, idxF]
  have h3 : ψ uT + c ≤ P.reducedObj pg :=
    EReal.coe_le_coe_iff.mp ((hle uT).trans (P.pertOptVal_le_of_pertFeasible huT_feas))
  have hdots_neg : ∀ {α : Type} [Fintype α] (u v : α → ℝ),
      -(∑ x : α, u x * -v x) = ∑ x : α, v x * u x := fun u v ↦ by
    simp [mul_neg, Finset.sum_neg_distrib, mul_comm]
  have hψuT : -ψ uT =
      Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH)) +
        Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp) + Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax) +
        Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp) + Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax) +
        ∑ i : Fin n,
          (Γ.theta i * (0 - inner ℝ (N.rVec i) pg - inner ℝ (N.sVec i) ℓ) +
            Γ.phi i * (0 - inner ℝ (N.rVec i) qg - inner ℝ (N.tVec i) ℓ) +
            Γ.mu i * (‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ - fBar.ofLp i)) := by
    rw [pert_clm_eq ψ uT]
    have hzero : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by simp
    have hl : ∀ r, ψ (pertBasis (idxLin r)) = -Γ.lam r := fun _ ↦ (neg_neg _).symm
    have hal : ∀ g, ψ (pertBasis (idxPlb g)) = -Γ.alphaLb g := fun _ ↦ (neg_neg _).symm
    have hau : ∀ g, ψ (pertBasis (idxPub g)) = -Γ.alphaUb g := fun _ ↦ (neg_neg _).symm
    have hbl : ∀ g, ψ (pertBasis (idxQlb g)) = -Γ.betaLb g := fun _ ↦ (neg_neg _).symm
    have hbu : ∀ g, ψ (pertBasis (idxQub g)) = -Γ.betaUb g := fun _ ↦ (neg_neg _).symm
    have hy : ∀ i, ψ (pertBasis (idxY i)) = -Γ.theta i := fun _ ↦ (neg_neg _).symm
    have hz : ∀ i, ψ (pertBasis (idxZ i)) = -Γ.phi i := fun _ ↦ (neg_neg _).symm
    have hf : ∀ i, ψ (pertBasis (idxF i)) = -Γ.mu i := fun _ ↦ (neg_neg _).symm
    change -(
      (∑ r : LinConsIdx n, _ * ψ (pertBasis (idxLin r))) +
      (∑ g : GenBus N, (P.pgMin g - pg.ofLp g) * ψ (pertBasis (idxPlb g))) +
      (∑ g : GenBus N, (pg.ofLp g - P.pgMax g) * ψ (pertBasis (idxPub g))) +
      (∑ g : GenBus N, (P.qgMin g - qg.ofLp g) * ψ (pertBasis (idxQlb g))) +
      (∑ g : GenBus N, (qg.ofLp g - P.qgMax g) * ψ (pertBasis (idxQub g))) +
      (∑ i : Fin n, -N.branchRealFlow i pg ℓ * ψ (pertBasis (idxY i))) +
      (∑ i : Fin n, -N.branchImagFlow i qg ℓ * ψ (pertBasis (idxZ i))) +
      (∑ i : Fin n, -fBar.ofLp i * ψ (pertBasis (idxF i)))) = _
    simp only [hl, hal, hau, hbl, hbu, hy, hz, hf, dotProduct]
    have hsplit : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ,
        -(a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) =
          (-a₁) + (-a₂) + (-a₃) + (-a₄) + (-a₅) + -(a₆ + a₇ + a₈) :=
      fun _ _ _ _ _ _ _ _ ↦ by ring
    rw [hsplit, hdots_neg (v := Γ.lam), hdots_neg (v := Γ.alphaLb), hdots_neg (v := Γ.alphaUb),
      hdots_neg (v := Γ.betaLb), hdots_neg (v := Γ.betaUb)]
    simp only [N.branchRealFlow_def, N.branchImagFlow_def, hzero, zero_sub, mul_neg, neg_mul,
      neg_neg, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlag_eq : P.lagrangian ℓ fBar pg qg 0 0 Γ = P.reducedObj pg - ψ uT := by
    have hz0 : ∀ i : Fin n, (0 : Fin n → ℝ) i = 0 := fun _ ↦ rfl
    rw [P.lagrangian_def, ← P.reducedObj_def, sub_eq_add_neg (P.reducedObj pg) (ψ uT), hψuT]
    simp only [hz0]; ring
  linarith

private lemma LinDistFlowOpf.exists_dualFeasible_of_affine_le_pertOptVal {n : ℕ}
    {N : RadialNetwork n} (P : LinDistFlowOpf N) (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (ψ : PertSpace N →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ u : PertSpace N, ((ψ u + c : ℝ) : EReal) ≤ P.pertOptVal ℓ fBar u) :
    ∃ Γ : DualMultipliers N, P.DualFeasible Γ ∧ c ≤ P.dualObj ℓ fBar Γ := by
  let Γ := pertDual ψ
  have hstat : ∀ pg qg : GenVec N,
      c ≤ (P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
            (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp)) ⬝ᵥ pg.ofLp +
          (P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
            (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp)) ⬝ᵥ qg.ofLp +
          P.dualObj ℓ fBar Γ := fun pg qg ↦ by
    simpa using (P.pert_lagrangian_tight ℓ fBar ψ c hle pg qg).trans_eq
      (P.lagrangian_eq_stationarity_add ℓ fBar pg qg 0 0 Γ)
  have hzero_vec : ∀ v : GenBus N → ℝ,
      (∀ x : GenVec N, c ≤ v ⬝ᵥ x.ofLp + P.dualObj ℓ fBar Γ) → v = 0 := by
    intro v hv_bound; ext g; by_contra hv
    let t : ℝ := (c - P.dualObj ℓ fBar Γ - 1) / v g
    have h1 := hv_bound (WithLp.toLp 2 (Pi.single g t))
    have hdot : v ⬝ᵥ (WithLp.toLp 2 (Pi.single g t)).ofLp = v g * t := dotProduct_single v t g
    rw [hdot] at h1
    have hmul : v g * t = c - P.dualObj ℓ fBar Γ - 1 := by simp only [t]; exact mul_div_cancel₀ _ hv
    linarith
  refine ⟨Γ, ?_, by simpa using hstat 0 0⟩
  rw [P.dualFeasible_iff]
  exact ⟨hzero_vec _ fun pg ↦ by simpa using hstat pg 0,
    hzero_vec _ fun qg ↦ by simpa using hstat 0 qg,
    fun i ↦ P.pert_soc_le ℓ fBar ψ c hle i,
    fun r ↦ P.pert_nonneg_basis ℓ fBar ψ c hle (idxLin r) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h),
    fun g ↦ ⟨P.pert_nonneg_basis ℓ fBar ψ c hle (idxPlb g) (fun _ h ↦ by cases h)
        (fun _ h ↦ by cases h),
      P.pert_nonneg_basis ℓ fBar ψ c hle (idxPub g) (fun _ h ↦ by cases h)
        (fun _ h ↦ by cases h),
      P.pert_nonneg_basis ℓ fBar ψ c hle (idxQlb g) (fun _ h ↦ by cases h)
        (fun _ h ↦ by cases h),
      P.pert_nonneg_basis ℓ fBar ψ c hle (idxQub g) (fun _ h ↦ by cases h)
        (fun _ h ↦ by cases h)⟩,
    fun i ↦ P.pert_nonneg_basis ℓ fBar ψ c hle (idxF i) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h)⟩

end Perturbation

section StrongDuality

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

/-- Unconditional strong duality: the conic dual optimal value equals the primal reduced optimal
value for every demand `ℓ` and branch limit `fBar`. -/
theorem LinDistFlowOpf.dualOptVal_eq_reducedOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.dualOptVal ℓ fBar = P.reducedOptVal ℓ fBar := by
  refine le_antisymm (P.dualOptVal_le_reducedOptVal ℓ fBar) ?_
  refine EReal.ge_of_forall_gt_iff_ge.mp fun r hr ↦ ?_
  rw [← P.pertOptVal_zero ℓ fBar] at hr
  obtain ⟨ψ, c, hle, h0⟩ := TauCeti.exists_affine_le_of_lt
    (P.convex_epigraph_pertOptVal ℓ fBar)
    (P.lowerSemicontinuous_pertOptVal ℓ fBar)
    (P.pertOptVal_ne_bot ℓ fBar) hr
  have hc : c = r := by simpa using h0
  subst hc
  obtain ⟨Γ, hΓ, hrc⟩ := P.exists_dualFeasible_of_affine_le_pertOptVal ℓ fBar ψ c hle
  have h1 : (c : EReal) ≤ (P.dualObj ℓ fBar Γ : EReal) := EReal.coe_le_coe_iff.mpr hrc
  have h2 : (P.dualObj ℓ fBar Γ : EReal) ≤ P.dualOptVal ℓ fBar := by
    rw [P.dualOptVal_def]
    exact le_sSup (Set.mem_image_of_mem _ hΓ)
  exact h1.trans h2

/-- Under Slater's strict feasibility condition, the conic dual problem attains its optimal value at
some dual-feasible multiplier bundle `Γ`. -/
theorem LinDistFlowOpf.ReducedSlater.exists_isDualOptimal {ℓ : LoadDemand N} {fBar : BranchLimit n}
    (hS : P.ReducedSlater ℓ fBar) :
    ∃ Γ : DualMultipliers N, P.IsDualOptimal ℓ fBar Γ ∧
      (P.dualObj ℓ fBar Γ : EReal) = P.reducedOptVal ℓ fBar := by
  rw [P.reducedSlater_def] at hS
  obtain ⟨pg₀, qg₀, hlin, hbox, hcon⟩ := hS
  have hfeas₀ : P.ReducedFeasible ℓ fBar pg₀ qg₀ := by
    rw [P.reducedFeasible_iff]
    exact ⟨fun r ↦ (hlin r).le, fun g ↦ ⟨(hbox g).1.le, (hbox g).2.1.le, (hbox g).2.2.1.le,
      (hbox g).2.2.2.le⟩, fun i ↦ (hcon i).le⟩
  have hle_top : P.reducedOptVal ℓ fBar ≤ (P.reducedObj pg₀ : EReal) :=
    P.reducedOptVal_le_of_feasible hfeas₀
  have hne_top : P.reducedOptVal ℓ fBar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_top
  have hne_bot : P.reducedOptVal ℓ fBar ≠ ⊥ := (P.bot_lt_reducedOptVal ℓ fBar).ne'
  set v₀ : ℝ := (P.reducedOptVal ℓ fBar).toReal
  have hv₀ : (v₀ : EReal) = P.reducedOptVal ℓ fBar := EReal.coe_toReal hne_top hne_bot
  let E : Set (PertSpace N × ℝ) :=
    {p : PertSpace N × ℝ | P.pertOptVal ℓ fBar p.1 ≤ (p.2 : EReal)}
  have hE_conv : Convex ℝ E := P.convex_epigraph_pertOptVal ℓ fBar
  let U : Set (PertSpace N) :=
    (⋂ r : LinConsIdx n, {u | (P.linMp *ᵥ pg₀.ofLp + P.linMq *ᵥ qg₀.ofLp) r -
      (P.linG *ᵥ ℓ.ofLp + P.linH) r < pertLin u r}) ∩
    (⋂ g : GenBus N, {u | P.pgMin g - pg₀.ofLp g < pertPlb u g}) ∩
    (⋂ g : GenBus N, {u | pg₀.ofLp g - P.pgMax g < pertPub u g}) ∩
    (⋂ g : GenBus N, {u | P.qgMin g - qg₀.ofLp g < pertQlb u g}) ∩
    (⋂ g : GenBus N, {u | qg₀.ofLp g - P.qgMax g < pertQub u g}) ∩
    (⋂ i : Fin n, {u | ‖WithLp.toLp 2 (N.branchRealFlow i pg₀ ℓ + pertY u i,
      N.branchImagFlow i qg₀ ℓ + pertZ u i)‖ < fBar.ofLp i + pertF u i})
  have hU_open : IsOpen U := by
    refine IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter
      (isOpen_iInter_of_finite fun r ↦
        isOpen_lt continuous_const (continuous_pert_coord (idxLin r)))
      (isOpen_iInter_of_finite fun g ↦
        isOpen_lt continuous_const (continuous_pert_coord (idxPlb g))))
      (isOpen_iInter_of_finite fun g ↦
        isOpen_lt continuous_const (continuous_pert_coord (idxPub g))))
      (isOpen_iInter_of_finite fun g ↦
        isOpen_lt continuous_const (continuous_pert_coord (idxQlb g))))
      (isOpen_iInter_of_finite fun g ↦
        isOpen_lt continuous_const (continuous_pert_coord (idxQub g))))
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt
        (continuous_norm.comp ((WithLp.prod_continuous_toLp (p := 2) (α := ℝ) (β := ℝ)).comp
          ((continuous_const.add (continuous_pert_coord (idxY i))).prodMk
            (continuous_const.add (continuous_pert_coord (idxZ i))))))
        (continuous_const.add (continuous_pert_coord (idxF i))))
  have h0_mem_U : (0 : PertSpace N) ∈ U :=
    ⟨⟨⟨⟨⟨Set.mem_iInter.mpr fun r ↦ by simpa [pertLin, idxLin] using sub_neg.mpr (hlin r),
      Set.mem_iInter.mpr fun g ↦ by simpa [pertPlb, idxPlb] using sub_neg.mpr (hbox g).1⟩,
      Set.mem_iInter.mpr fun g ↦ by simpa [pertPub, idxPub] using sub_neg.mpr (hbox g).2.1⟩,
      Set.mem_iInter.mpr fun g ↦ by simpa [pertQlb, idxQlb] using sub_neg.mpr (hbox g).2.2.1⟩,
      Set.mem_iInter.mpr fun g ↦ by simpa [pertQub, idxQub] using sub_neg.mpr (hbox g).2.2.2⟩,
      Set.mem_iInter.mpr fun i ↦ by
        simpa [pertY, pertZ, pertF, idxY, idxZ, idxF, ← N.branchFlowVec_def] using hcon i⟩
  have hU_sub : U ×ˢ Set.Ioi (P.reducedObj pg₀) ⊆ E := by
    rintro ⟨u, t⟩ ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ht⟩
    have hfeas_u : P.PertFeasible ℓ fBar u pg₀ qg₀ :=
      ⟨fun r ↦ (Set.mem_iInter.mp h1 r).le,
       fun g ↦ ⟨(Set.mem_iInter.mp h2 g).le, (Set.mem_iInter.mp h3 g).le,
         (Set.mem_iInter.mp h4 g).le, (Set.mem_iInter.mp h5 g).le⟩,
       fun i ↦ (Set.mem_iInter.mp h6 i).le⟩
    exact (P.pertOptVal_le_of_pertFeasible hfeas_u).trans
      (EReal.coe_le_coe_iff.mpr (Set.mem_Ioi.mp ht).le)
  have hE_int_sub : U ×ˢ Set.Ioi (P.reducedObj pg₀) ⊆ interior E :=
    interior_maximal hU_sub (hU_open.prod isOpen_Ioi)
  have hE_int_ne : (interior E).Nonempty :=
    ⟨((0 : PertSpace N), P.reducedObj pg₀ + 1),
      hE_int_sub ⟨h0_mem_U, Set.mem_Ioi.mpr (lt_add_one _)⟩⟩
  have hnot_int : ((0 : PertSpace N), v₀) ∉ interior E := by
    intro hmem
    have hnhds : (fun t : ℝ ↦ ((0 : PertSpace N), t)) ⁻¹' interior E ∈ nhds v₀ :=
      (isOpen_interior.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem' : ((0 : PertSpace N), v₀ - δ / 2) ∈ E := interior_subset <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ), hδ]
    change P.pertOptVal ℓ fBar 0 ≤ ((v₀ - δ / 2 : ℝ) : EReal) at hmem'
    rw [P.pertOptVal_zero ℓ fBar, ← hv₀, EReal.coe_le_coe_iff] at hmem'
    linarith
  obtain ⟨φ, hsep⟩ := geometric_hahn_banach_point_open hE_conv.interior isOpen_interior hnot_int
  have hE_le : ∀ p ∈ E, φ ((0 : PertSpace N), v₀) ≤ φ p := fun p hp ↦ by
    refine closure_minimal (fun q hq ↦ (hsep q hq).le) (isClosed_Ici.preimage φ.continuous) ?_
    rw [hE_conv.closure_interior_eq_closure_of_nonempty_interior hE_int_ne]
    exact subset_closure hp
  let ψ' : PertSpace N →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ (PertSpace N) ℝ)
  let a : ℝ := φ ((0 : PertSpace N), (1 : ℝ))
  have hφ : ∀ (u : PertSpace N) (t : ℝ), φ (u, t) = ψ' u + t * a := fun u t ↦ by
    have hut : ((u, t) : PertSpace N × ℝ) = (u, 0) + t • ((0 : PertSpace N), (1 : ℝ)) := by simp
    rw [hut, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have ha : 0 < a := by
    let T : ℝ := max (P.reducedObj pg₀ + 1) (v₀ + 1)
    have hT_int : ((0 : PertSpace N), T) ∈ interior E :=
      hE_int_sub ⟨h0_mem_U, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)⟩
    have hlt := hsep _ hT_int
    rw [hφ, hφ, map_zero, zero_add, zero_add] at hlt
    have hvT : 0 < T - v₀ := by have : v₀ + 1 ≤ T := le_max_right _ _; linarith
    nlinarith
  let ψ : PertSpace N →L[ℝ] ℝ := (-a⁻¹) • ψ'
  have haff : ∀ u : PertSpace N, ((ψ u + v₀ : ℝ) : EReal) ≤ P.pertOptVal ℓ fBar u := by
    intro u
    induction hval : P.pertOptVal ℓ fBar u using EReal.rec with
    | bot => exact absurd hval (P.pertOptVal_ne_bot ℓ fBar u)
    | top => exact le_top
    | coe y =>
      have hle_φ := hE_le (u, y) (by change P.pertOptVal ℓ fBar u ≤ (y : EReal); rw [hval])
      rw [hφ, hφ, map_zero, zero_add] at hle_φ
      rw [EReal.coe_le_coe_iff, ← mul_le_mul_iff_left₀ ha]
      have hψ_val : ψ u = (-a⁻¹) * ψ' u := by simp [ψ, smul_eq_mul]
      have hlhs : ((-a⁻¹) * ψ' u + v₀) * a = -ψ' u + v₀ * a := by field_simp [ha.ne']
      rw [hψ_val]; linarith
  obtain ⟨Γ, hΓ, hvΓ⟩ := P.exists_dualFeasible_of_affine_le_pertOptVal ℓ fBar ψ v₀ haff
  have hle_v0 : ∀ Γ', P.DualFeasible Γ' → P.dualObj ℓ fBar Γ' ≤ v₀ := fun Γ' hΓ' ↦ by
    have h1 : (P.dualObj ℓ fBar Γ' : EReal) ≤ P.dualOptVal ℓ fBar := by
      rw [P.dualOptVal_def]; exact le_sSup (Set.mem_image_of_mem _ hΓ')
    exact EReal.coe_le_coe_iff.mp
      ((h1.trans (P.dualOptVal_le_reducedOptVal ℓ fBar)).trans_eq hv₀.symm)
  have heq_v0 : P.dualObj ℓ fBar Γ = v₀ := le_antisymm (hle_v0 Γ hΓ) hvΓ
  refine ⟨Γ, ?_, heq_v0 ▸ hv₀⟩
  rw [P.isDualOptimal_iff]; exact ⟨hΓ, fun Γ' hΓ' ↦ (hle_v0 Γ' hΓ').trans_eq heq_v0.symm⟩

/-- Whenever the reduced primal feasible set is nonempty, the reduced LDF-OPF problem attains its
minimum at some feasible `(pg, qg)`. -/
theorem LinDistFlowOpf.exists_isReducedOptimal_of_nonempty {ℓ : LoadDemand N}
    {fBar : BranchLimit n}
    (hne : {x : GenVec N × GenVec N | P.ReducedFeasible ℓ fBar x.1 x.2}.Nonempty) :
    ∃ pg qg : GenVec N, P.IsReducedOptimal ℓ fBar pg qg := by
  let S : Set (GenVec N × GenVec N) :=
    {x : GenVec N × GenVec N | P.ReducedFeasible ℓ fBar x.1 x.2}
  have hS_closed : IsClosed S := by
    have heq : S = (fun x : GenVec N × GenVec N ↦ ((0 : PertSpace N), x)) ⁻¹'
        {p : PertSpace N × GenVec N × GenVec N | P.PertFeasible ℓ fBar p.1 p.2.1 p.2.2} := by
      ext ⟨pg, qg⟩; simp [S, P.pertFeasible_zero_iff]
    rw [heq]
    exact (P.isClosed_pertFeasible ℓ fBar).preimage (continuous_const.prodMk continuous_id)
  set R₁ : ℝ := Real.sqrt (∑ g : GenBus N, (|P.pgMin g| + |P.pgMax g|) ^ 2)
  set R₂ : ℝ := Real.sqrt (∑ g : GenBus N, (|P.qgMin g| + |P.qgMax g|) ^ 2)
  have hS_sub : S ⊆ Metric.closedBall (0 : GenVec N × GenVec N) (max R₁ R₂) := by
    rintro ⟨pg, qg⟩ hfeas
    have hbox := (P.reducedFeasible_iff.mp hfeas).2.1
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((norm_genVec_le_of_box pg P.pgMin P.pgMax fun g ↦ ⟨(hbox g).1, (hbox g).2.1⟩).trans
        (le_max_left _ _))
      ((norm_genVec_le_of_box qg P.qgMin P.qgMax fun g ↦ ⟨(hbox g).2.2.1, (hbox g).2.2.2⟩).trans
        (le_max_right _ _))
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : GenVec N × GenVec N) (max R₁ R₂)).of_isClosed_subset hS_closed
      hS_sub
  have hcont : Continuous (fun x : GenVec N × GenVec N ↦ P.reducedObj x.1) :=
    (continuous_const.inner continuous_id).comp continuous_fst
  obtain ⟨⟨pg, qg⟩, hmem, hmin⟩ := hS_compact.exists_isMinOn hne hcont.continuousOn
  refine ⟨pg, qg, ?_⟩
  rw [P.isReducedOptimal_iff]
  exact ⟨hmem, fun pg' qg' hfeas' ↦ hmin (a := (pg', qg')) hfeas'⟩

/-- Under Slater's strict feasibility condition `P.ReducedSlater ℓ fBar`, there exists a primal-dual
solution `(pg, qg, Γ)` satisfying `P.IsAssumption1Kkt ℓ fBar pg qg Γ`. -/
theorem LinDistFlowOpf.ReducedSlater.exists_isAssumption1Kkt {ℓ : LoadDemand N}
    {fBar : BranchLimit n} (hS : P.ReducedSlater ℓ fBar) :
    ∃ (pg qg : GenVec N) (Γ : DualMultipliers N), P.IsAssumption1Kkt ℓ fBar pg qg Γ := by
  have hne : {x : GenVec N × GenVec N | P.ReducedFeasible ℓ fBar x.1 x.2}.Nonempty := by
    obtain ⟨pg₀, qg₀, hlin, hbox, hcon⟩ := P.reducedSlater_def ℓ fBar ▸ hS
    exact ⟨(pg₀, qg₀), P.reducedFeasible_iff.mpr ⟨fun r ↦ (hlin r).le,
      fun g ↦ ⟨(hbox g).1.le, (hbox g).2.1.le, (hbox g).2.2.1.le, (hbox g).2.2.2.le⟩,
      fun i ↦ (hcon i).le⟩⟩
  obtain ⟨pg, qg, hprim_opt⟩ := P.exists_isReducedOptimal_of_nonempty hne
  obtain ⟨Γ, hdual_opt, hd_eq⟩ := hS.exists_isDualOptimal
  have hopt_eq : (P.reducedObj pg : EReal) = P.reducedOptVal ℓ fBar := by
    refine le_antisymm ?_ (P.reducedOptVal_le_of_feasible (P.isReducedOptimal_iff.mp hprim_opt).1)
    rw [P.reducedOptVal_def]; refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((P.isReducedOptimal_iff.mp hprim_opt).2 pg' qg' hfeas')
  have hgap0 : P.reducedObj pg - P.dualObj ℓ fBar Γ = 0 := by
    linarith [EReal.coe_eq_coe_iff.mp (hopt_eq.trans hd_eq.symm)]
  have hprim := (P.isReducedOptimal_iff.mp hprim_opt).1
  have hdual := (P.isDualOptimal_iff.mp hdual_opt).1
  rcases P.dualFeasible_iff.mp hdual with ⟨hp, hq, -, -, -, -⟩
  have hgap := P.reducedObj_sub_dualObj_eq ℓ fBar pg qg hp hq
  rw [hgap0] at hgap
  have ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ := P.slacks_nonneg hprim hdual
  have hzs :
      Γ.lam ⬝ᵥ (P.linG *ᵥ ℓ.ofLp + P.linH - (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp)) = 0 ∧
      Γ.alphaLb ⬝ᵥ (pg.ofLp - P.pgMin) = 0 ∧ Γ.alphaUb ⬝ᵥ (P.pgMax - pg.ofLp) = 0 ∧
      Γ.betaLb ⬝ᵥ (qg.ofLp - P.qgMin) = 0 ∧ Γ.betaUb ⬝ᵥ (P.qgMax - qg.ofLp) = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨pg, qg, Γ, ?_⟩
  rw [P.isAssumption1Kkt_iff]
  refine ⟨hprim_opt, hdual_opt, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dotProduct_neg, neg_sub] using neg_eq_zero.mpr hzs.1
  · simpa [dotProduct_neg, neg_sub] using neg_eq_zero.mpr hzs.2.1
  · simpa [dotProduct_neg, neg_sub] using neg_eq_zero.mpr hzs.2.2.1
  · simpa [dotProduct_neg, neg_sub] using neg_eq_zero.mpr hzs.2.2.2.1
  · simpa [dotProduct_neg, neg_sub] using neg_eq_zero.mpr hzs.2.2.2.2

end StrongDuality

/-! ### 4. Consequences of Assumption 1 and conic complementary slackness -/

section Assumption1Consequences

variable {n : ℕ} {N : RadialNetwork n} {P : LinDistFlowOpf N}

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, the reduced primal optimal value equals the dual
objective at `Γ`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.reducedOptVal_eq_dualObj
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    P.reducedOptVal ℓ fBar = (P.dualObj ℓ fBar Γ : EReal) := by
  rcases P.isAssumption1Kkt_iff.mp h with ⟨-, hdual_opt, -, -, -, -, -⟩
  rcases P.isDualOptimal_iff.mp hdual_opt with ⟨hdual, hmax⟩
  have hdual_val : P.dualOptVal ℓ fBar = (P.dualObj ℓ fBar Γ : EReal) := by
    rw [P.dualOptVal_def]
    refine le_antisymm (sSup_le ?_) (le_sSup (Set.mem_image_of_mem _ hdual))
    rintro _ ⟨Γ', hΓ', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmax Γ' hΓ')
  rw [← P.dualOptVal_eq_reducedOptVal ℓ fBar, hdual_val]

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, the primal objective at `(pg, qg)` equals the dual
objective at `Γ`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.reducedObj_eq_dualObj
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    P.reducedObj pg = P.dualObj ℓ fBar Γ := by
  have hprim_opt := (P.isAssumption1Kkt_iff.mp h).1
  have hprim_val : P.reducedOptVal ℓ fBar = (P.reducedObj pg : EReal) := by
    refine le_antisymm (P.reducedOptVal_le_of_feasible (P.isReducedOptimal_iff.mp hprim_opt).1) ?_
    rw [P.reducedOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((P.isReducedOptimal_iff.mp hprim_opt).2 pg' qg' hfeas')
  exact EReal.coe_eq_coe_iff.mp (hprim_val.symm.trans h.reducedOptVal_eq_dualObj)

private lemma LinDistFlowOpf.IsAssumption1Kkt.conic_slack_sum_eq_zero
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    ∑ i : Fin n,
      (Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) +
        (Γ.theta i * N.branchRealFlow i pg ℓ + Γ.phi i * N.branchImagFlow i qg ℓ +
          Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖)) = 0 := by
  have hgap0 : P.reducedObj pg - P.dualObj ℓ fBar Γ = 0 := sub_eq_zero.mpr h.reducedObj_eq_dualObj
  rcases P.isAssumption1Kkt_iff.mp h with ⟨_, hdual_opt, hcs1, hcs2, hcs3, hcs4, hcs5⟩
  rcases P.dualFeasible_iff.mp (P.isDualOptimal_iff.mp hdual_opt).1 with ⟨hp, hq, -, -, -, -⟩
  have hgap := P.reducedObj_sub_dualObj_eq ℓ fBar pg qg hp hq
  rw [show Γ.lam ⬝ᵥ (P.linG *ᵥ ℓ.ofLp + P.linH - (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp)) = 0
      by simpa [dotProduct_neg, neg_sub] using congrArg Neg.neg hcs1,
    show Γ.alphaLb ⬝ᵥ (pg.ofLp - P.pgMin) = 0
      by simpa [dotProduct_neg, neg_sub] using congrArg Neg.neg hcs2,
    show Γ.alphaUb ⬝ᵥ (P.pgMax - pg.ofLp) = 0
      by simpa [dotProduct_neg, neg_sub] using congrArg Neg.neg hcs3,
    show Γ.betaLb ⬝ᵥ (qg.ofLp - P.qgMin) = 0
      by simpa [dotProduct_neg, neg_sub] using congrArg Neg.neg hcs4,
    show Γ.betaUb ⬝ᵥ (P.qgMax - qg.ofLp) = 0
      by simpa [dotProduct_neg, neg_sub] using congrArg Neg.neg hcs5] at hgap
  linarith

private lemma LinDistFlowOpf.IsAssumption1Kkt.conic_term_parts_eq_zero
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) (i : Fin n) :
    Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) = 0 ∧
      Γ.theta i * N.branchRealFlow i pg ℓ + Γ.phi i * N.branchImagFlow i qg ℓ +
        Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖ = 0 := by
  rcases P.isAssumption1Kkt_iff.mp h with ⟨hprim_opt, hdual_opt, -, -, -, -, -⟩
  have hcon := (P.reducedFeasible_iff.mp (P.isReducedOptimal_iff.mp hprim_opt).1).2.2
  rcases P.dualFeasible_iff.mp (P.isDualOptimal_iff.mp hdual_opt).1 with ⟨-, -, hsoc, -, -, hμ⟩
  have hterm_nonneg : ∀ j : Fin n,
      0 ≤ Γ.mu j * (fBar.ofLp j - ‖N.branchFlowVec j pg qg ℓ‖) +
        (Γ.theta j * N.branchRealFlow j pg ℓ + Γ.phi j * N.branchImagFlow j qg ℓ +
          Γ.mu j * ‖N.branchFlowVec j pg qg ℓ‖) := fun j ↦ by
    refine add_nonneg (mul_nonneg (hμ j) (sub_nonneg.mpr (hcon j))) ?_
    simpa [N.branchFlowVec_def] using
      norm_pair_mul_add_nonneg (hsoc j) (N.branchRealFlow j pg ℓ) (N.branchImagFlow j qg ℓ)
  have hi_sum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp
    h.conic_slack_sum_eq_zero i (Finset.mem_univ i)
  have ha : 0 ≤ Γ.mu i * (fBar.ofLp i - ‖N.branchFlowVec i pg qg ℓ‖) :=
    mul_nonneg (hμ i) (sub_nonneg.mpr (hcon i))
  have hb : 0 ≤ Γ.theta i * N.branchRealFlow i pg ℓ + Γ.phi i * N.branchImagFlow i qg ℓ +
      Γ.mu i * ‖N.branchFlowVec i pg qg ℓ‖ := by
    simpa [N.branchFlowVec_def] using
      norm_pair_mul_add_nonneg (hsoc i) (N.branchRealFlow i pg ℓ) (N.branchImagFlow i qg ℓ)
  exact ⟨by linarith, by linarith⟩

/-- Conic complementary slackness implied by `P.IsAssumption1Kkt ℓ fBar pg qg Γ`: for every
branch `i`, `μ_i f̄_i + (θ_i y_i + φ_i z_i) = 0`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.conic_term_eq_zero
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) (i : Fin n) :
    Γ.mu i * fBar.ofLp i +
      (Γ.theta i * N.branchRealFlow i pg ℓ + Γ.phi i * N.branchImagFlow i qg ℓ) = 0 := by
  have ⟨h1, h2⟩ := h.conic_term_parts_eq_zero i
  linarith

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, the conic dual multipliers `(μ_i, θ_i, φ_i)` vanish
on every branch `i` outside `N.bindingBranches pg qg ℓ fBar`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.eq_zero_of_notMem_bindingBranches
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) {i : Fin n}
    (hi : i ∉ N.bindingBranches pg qg ℓ fBar) :
    Γ.mu i = 0 ∧ Γ.theta i = 0 ∧ Γ.phi i = 0 := by
  have ⟨h1, _⟩ := h.conic_term_parts_eq_zero i
  have hne : ‖N.branchFlowVec i pg qg ℓ‖ ≠ fBar.ofLp i := by rwa [N.mem_bindingBranches_iff] at hi
  have hμ0 : Γ.mu i = 0 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne.symm)
  have hdual_opt := (P.isAssumption1Kkt_iff.mp h).2.1
  have hsoc := (P.dualFeasible_iff.mp (P.isDualOptimal_iff.mp hdual_opt).1).2.2.1 i
  rw [hμ0] at hsoc
  have hnorm0 : ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖ = 0 := le_antisymm hsoc (norm_nonneg _)
  have hsq : Γ.theta i ^ 2 + Γ.phi i ^ 2 = 0 := by rw [← norm_toLp2_pair_sq, hnorm0]; ring
  exact ⟨hμ0, by nlinarith [sq_nonneg (Γ.phi i)], by nlinarith [sq_nonneg (Γ.theta i)]⟩

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, the sum `∑ i, (θ_i s_i + φ_i t_i)` restricts to the
binding branches `N.bindingBranches pg qg ℓ fBar`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.sum_theta_sVec_add_phi_tVec_eq
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (h : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    ∑ i : Fin n, (Γ.theta i • N.sVec i + Γ.phi i • N.tVec i) =
      ∑ i ∈ N.bindingBranches pg qg ℓ fBar, (Γ.theta i • N.sVec i + Γ.phi i • N.tVec i) := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have ⟨_, hθ0, hφ0⟩ := h.eq_zero_of_notMem_bindingBranches hi
  simp [hθ0, hφ0]

end Assumption1Consequences

end Papers.arxiv_2305_00400
