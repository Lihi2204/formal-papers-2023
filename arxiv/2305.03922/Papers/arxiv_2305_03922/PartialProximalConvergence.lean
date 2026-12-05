module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03922.PartialProximalALM

/-!
# Partial Proximal Penalty Dual-Primal ALM: Convergence and Counterexamples

This module formalizes the variational convergence analysis, unconditional worst-case $O(1/t)$
ergodic convergence rate, global iterate convergence under unproximalized block injectivity, and
rank-deficient counterexamples for the partial proximal penalty dual-primal augmented Lagrangian
method under standard Lean axioms for `arXiv:2305.03922v1`:

- **Step variational and three-point inequalities**: `partial_step_variational_ineq`,
  `partialEq_step_variational_ineq`, `partial_three_point_ineq`, and
  `partialEq_three_point_ineq`.
- **Worst-case $O(1/t)$ ergodic rate**: `partial_ergodic_rate` and `partialEq_ergodic_rate`,
  holding unconditionally without full column rank on unproximalized blocks.
- **Fejér contraction, quasi-Fejér monotonicity, and global iterate convergence**:
  `partial_fejer_contraction`, `partialEq_fejer_contraction`, `partial_isMetricQuasiFejer`,
  `partialEq_isMetricQuasiFejer`, `partial_tendsto_multiViSolutionSet`,
  `partialEq_tendsto_multiViSolutionSet`, `partialIter_tendsto_multiViSolutionSet`,
  `partialIter_eqDualCone_tendsto_multiViSolutionSet`,
  `partialIter_ineqDualCone_tendsto_multiViSolutionSet`, and
  `partialEqIter_tendsto_multiViSolutionSet`.
- **Sharpness and divergence counterexamples**: `erratum_partialMetricMatrix_not_posDef` proving
  that when `p₁ < p` and an unproximalized block fails full column rank, `partialMetricMatrix` is
  not positive definite, the unproximalized primal subproblem fails to have a unique minimizer, and
  valid partial proximal trajectories can diverge.

## Main declarations

- `Papers.arxiv_2305_03922.partial_step_variational_ineq`,
  `Papers.arxiv_2305_03922.partialEq_step_variational_ineq`,
  `Papers.arxiv_2305_03922.partial_three_point_ineq`,
  `Papers.arxiv_2305_03922.partialEq_three_point_ineq`.
- `Papers.arxiv_2305_03922.partial_ergodic_rate`,
  `Papers.arxiv_2305_03922.partialEq_ergodic_rate`.
- `Papers.arxiv_2305_03922.partial_fejer_contraction`,
  `Papers.arxiv_2305_03922.partialEq_fejer_contraction`,
  `Papers.arxiv_2305_03922.partial_isMetricQuasiFejer`,
  `Papers.arxiv_2305_03922.partialEq_isMetricQuasiFejer`,
  `Papers.arxiv_2305_03922.partial_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.partialEq_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.partialIter_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.partialIter_eqDualCone_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.partialIter_ineqDualCone_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.partialEqIter_tendsto_multiViSolutionSet`.
- `Papers.arxiv_2305_03922.erratum_partialMetricMatrix_not_posDef`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`), Section 5:
- Lemma 5.1 (`\label{lem5.1}`, `\label{5.2}`): `partial_step_variational_ineq`,
  `partialEq_step_variational_ineq`.
- Convergence and worst-case $O(1/t)$ ergodic rate (`\label{pro5.1}` and Remark on lines 937–939):
  `partial_three_point_ineq`, `partialEq_three_point_ineq`, `partial_ergodic_rate`,
  `partialEq_ergodic_rate`, `partial_fejer_contraction`, `partialEq_fejer_contraction`,
  `partial_isMetricQuasiFejer`, `partialEq_isMetricQuasiFejer`,
  `partial_tendsto_multiViSolutionSet`, `partialEq_tendsto_multiViSolutionSet`,
  `partialIter_tendsto_multiViSolutionSet`, `partialIter_eqDualCone_tendsto_multiViSolutionSet`,
  `partialIter_ineqDualCone_tendsto_multiViSolutionSet`,
  `partialEqIter_tendsto_multiViSolutionSet`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_03922

/-! ### 1. Variational Inequalities, Ergodic Rate, Contraction, and Global Convergence -/

section Convergence

private lemma lowerSemicontinuousOn_multiObj {p : ℕ} {d : Fin p → ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hθ_lsc : ∀ i : Fin p, LowerSemicontinuousOn (θ i) (X i)) :
    LowerSemicontinuousOn (multiObj θ) (multiPrimalSet X) := by
  have hterm : ∀ i : Fin p,
      LowerSemicontinuousOn (fun x : MultiPrimal p d ↦ θ i (x.ofLp i)) (multiPrimalSet X) := by
    intro i
    have hcont : ContinuousOn (fun x : MultiPrimal p d ↦ x.ofLp i) (multiPrimalSet X) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).continuousOn
    have hmaps : Set.MapsTo (fun x : MultiPrimal p d ↦ x.ofLp i) (multiPrimalSet X) (X i) :=
      fun _ hx ↦ hx i
    exact (hθ_lsc i).comp hcont hmaps
  have heq : multiObj θ = fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin p)), θ i (x.ofLp i) :=
    funext (multiObj_def θ)
  rw [heq]
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lowerSemicontinuousOn_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih

private lemma partial_ergodic_sum_expand {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ω : ℕ → MultiPrimalDual p d m) (ωRef : MultiPrimalDual p d m) (t : ℕ) :
    (∑ k ∈ Finset.range (t + 1),
      (multiObj θ (ω (k + 1)).fst - multiObj θ ωRef.fst +
        ⟪ω (k + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ)) =
    (∑ k ∈ Finset.range (t + 1), multiObj θ (ω (k + 1)).fst) -
      ((t + 1 : ℕ) : ℝ) * multiObj θ ωRef.fst +
      ((t + 1 : ℕ) : ℝ) *
        ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ := by
  have hcast_pos : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  congr 1
  rw [← sum_inner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have herg_sum : ∑ k ∈ Finset.range (t + 1), ω (k + 1) =
      ((t + 1 : ℕ) : ℝ) • ADMM.ergodicAvg ω (t + 1) := by
    rw [ADMM.ergodicAvg_def, smul_smul, mul_inv_cancel₀ hcast_pos.ne', one_smul]
  rw [herg_sum, ← smul_sub, real_inner_smul_left]

private lemma partial_ergodic_step_bound {qNext qCur qStep fRef fNext ip : ℝ}
    (hq : 0 ≤ (1 / 2) * qStep)
    (h3 : (1 / 2) * (qNext - qCur) + (1 / 2) * qStep ≤ fRef - fNext + -ip) :
    fNext - fRef + ip ≤ (1 / 2) * qCur - (1 / 2) * qNext := by
  linarith

private lemma partial_ergodic_finish {S fRef ip q0 fErg N : ℝ} (hN : 0 < N)
    (hsum : S - N * fRef + N * ip ≤ (1 / 2) * q0)
    (hjensen : fErg ≤ N⁻¹ * S) :
    fErg - fRef + ip ≤ (1 / (2 * N)) * q0 := by
  have hne : N ≠ 0 := hN.ne'
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
  have hlhs : N⁻¹ * (S - N * fRef + N * ip) = N⁻¹ * S - fRef + ip := by field_simp [hne]
  have hrhs : N⁻¹ * ((1 / 2) * q0) = (1 / (2 * N)) * q0 := by field_simp [hne]
  rw [hlhs, hrhs] at hmul
  linarith

section Trajectories

variable {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
variable {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
variable {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
variable {Λ : Set (EuclideanSpace ℝ (Fin m))}
  {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
variable {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
variable {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}

/-- Step variational inequality for any trajectory `ω` of the `Λ`-projected partial proximal
penalty dual-primal ALM. -/
theorem partial_step_variational_ineq [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X Λ ∧
      ∀ ωRef ∈ multiOmegaSet X Λ,
        dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp
            ((partialMetricMatrix p₁ A Q β).mulVec
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp) ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b (ω (k + 1))⟫_ℝ := by
  obtain ⟨hlam_eq, hblocks⟩ := hω k
  have hx_mem : ∀ i : Fin p, (ω (k + 1)).fst.ofLp i ∈ X i := fun i ↦ (hblocks i).1
  have hlam_mem : (ω (k + 1)).snd ∈ Λ :=
    hlam_eq ▸ partialDualUpdate_mem Λ hΛne hΛcl hΛcv A b β _ _
  refine ⟨⟨hx_mem, hlam_mem⟩, fun ωRef ⟨hxRef, hlamRef⟩ ↦ ?_⟩
  have hblock_vi : ∀ i : Fin p,
      ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
        Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i)
            ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ ≤
        θ i (ωRef.fst.ofLp i) - θ i ((ω (k + 1)).fst.ofLp i) +
          ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
            -(Matrix.toEuclideanLin (A i)ᵀ (ω (k + 1)).snd)⟫_ℝ := by
    intro i
    have hM_psd : (partialBlockMatrix p₁ A Q β i).PosSemidef :=
      posSemidef_partialBlockMatrix A (hβ i) (hQ i)
    have hmin_reg : IsMinOn (fun xi ↦ θ i xi +
        quadRegTerm (Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • (ω (k + 1)).snd - (ω k).snd))
          ⟪(2 : ℝ) • (ω (k + 1)).snd - (ω k).snd, b⟫_ℝ
          (partialBlockMatrix p₁ A Q β i) ((ω k).fst.ofLp i) xi)
        (X i) ((ω (k + 1)).fst.ofLp i) := by
      intro xi hxi
      have h := (hblocks i).2 hxi
      change partialPrimalObj p₁ θ A b Q β i ((ω k).fst.ofLp i) (ω k).snd (ω (k + 1)).snd
          ((ω (k + 1)).fst.ofLp i) ≤
        partialPrimalObj p₁ θ A b Q β i ((ω k).fst.ofLp i) (ω k).snd (ω (k + 1)).snd xi at h
      rwa [partialPrimalObj_eq_add_quadRegTerm, partialPrimalObj_eq_add_quadRegTerm] at h
    have hvi := ((isMinOn_add_quadRegTerm_iff (hθ i) _ _ hM_psd ((ω k).fst.ofLp i)).mp
      ⟨hx_mem i, hmin_reg⟩).2 (ωRef.fst.ofLp i) (hxRef i)
    have hvec :
        -(Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • (ω (k + 1)).snd - (ω k).snd)) +
          Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i)
            ((ω (k + 1)).fst.ofLp i - (ω k).fst.ofLp i) =
        -(Matrix.toEuclideanLin (A i)ᵀ (ω (k + 1)).snd) -
          (Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i)
              ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) -
            Matrix.toEuclideanLin (A i)ᵀ ((ω k).snd - (ω (k + 1)).snd)) := by
      have htwo : (2 : ℝ) • (ω (k + 1)).snd - (ω k).snd =
          (ω (k + 1)).snd - ((ω k).snd - (ω (k + 1)).snd) := by rw [two_smul]; abel
      have hrev : (ω (k + 1)).fst.ofLp i - (ω k).fst.ofLp i =
          -((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) := (neg_sub _ _).symm
      rw [htwo, hrev, map_sub, map_neg]; abel
    rw [hvec, inner_sub_right] at hvi
    linarith
  have hsum_primal := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock_vi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← multiObj_def,
    ← multiObj_def] at hsum_primal
  have hdual_raw := inner_sub_projDualCone_dual_step_nonneg Λ hΛne hΛcl hΛcv
    (ω k).snd (multiResidual A b (ω k).fst) (partialDualStep_pos hβ) hlamRef
  dsimp only at hdual_raw
  rw [← partialDualUpdate_def, ← hlam_eq] at hdual_raw
  have hinv_inv : (partialDualStep β)⁻¹ = ∑ i : Fin p, (β i)⁻¹ := by
    rw [partialDualStep_def, inv_inv]
  have hdual_vec :
      multiResidual A b (ω k).fst +
        (partialDualStep β)⁻¹ • ((ω (k + 1)).snd - (ω k).snd) =
      multiResidual A b (ω (k + 1)).fst -
        (-(∑ i : Fin p,
            Matrix.toEuclideanLin (A i) ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i)) +
          (∑ i : Fin p, (β i)⁻¹) • ((ω k).snd - (ω (k + 1)).snd)) := by
    have hres : multiResidual A b (ω k).fst =
        multiResidual A b (ω (k + 1)).fst +
          ∑ i : Fin p,
            Matrix.toEuclideanLin (A i) ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) := by
      rw [← multiResidual_sub A b (ω k).fst (ω (k + 1)).fst]; abel
    have hrev : (ω (k + 1)).snd - (ω k).snd = -((ω k).snd - (ω (k + 1)).snd) :=
      (neg_sub _ _).symm
    rw [hres, hrev, smul_neg, hinv_inv]; abel
  rw [hdual_vec, inner_sub_right] at hdual_raw
  rw [dotProduct_partialMetricMatrix, WithLp.prod_inner_apply, PiLp.inner_apply]
  change (∑ i : Fin p,
      ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
        Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i)
            ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ) +
    ⟪ωRef.snd - (ω (k + 1)).snd,
      -(∑ i : Fin p, Matrix.toEuclideanLin (A i) ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i)) +
        (∑ i : Fin p, (β i)⁻¹) • ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ ≤
    multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
      ((∑ i : Fin p, ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
          -(Matrix.toEuclideanLin (A i)ᵀ (ω (k + 1)).snd)⟫_ℝ) +
        ⟪ωRef.snd - (ω (k + 1)).snd, multiResidual A b (ω (k + 1)).fst⟫_ℝ)
  linarith

/-- Specialization of `partial_step_variational_ineq` to `IsEqPartialPDPALMTraj`. -/
theorem partialEq_step_variational_ineq [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsEqPartialPDPALMTraj p₁ θ X A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet X (eqDualCone m),
        dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp
            ((partialMetricMatrix p₁ A Q β).mulVec
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp) ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b (ω (k + 1))⟫_ℝ :=
  partial_step_variational_ineq hθ hβ hQ
    ((isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) k

/-- Three-point variational inequality for `IsPartialPDPALMTraj` (holding unconditionally without
full column rank). -/
theorem partial_three_point_ineq [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X Λ ∧
      ∀ ωRef ∈ multiOmegaSet X Λ,
        (1 / 2) *
            (quadForm (partialMetricMatrix p₁ A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp -
              quadForm (partialMetricMatrix p₁ A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp) +
          (1 / 2) *
            quadForm (partialMetricMatrix p₁ A Q β)
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b ωRef⟫_ℝ := by
  obtain ⟨hmem, hvi⟩ := partial_step_variational_ineq hθ hβ hQ hω k
  have hH_symm : (partialMetricMatrix p₁ A Q β).IsSymm :=
    isSymm_partialMetricMatrix p₁ A β fun i hi ↦
      Matrix.isHermitian_iff_isSymm.mp (hQ i hi).isHermitian
  refine ⟨hmem, fun ωRef hωRef ↦ ?_⟩
  have hstep := hvi ωRef hωRef
  rw [inner_multiSaddleOperator_eq A b ωRef (ω (k + 1))] at hstep
  have hpol := quadForm_polarization_three hH_symm (multiPrimalDualEquiv p d m ωRef).ofLp
    (multiPrimalDualEquiv p d m (ω k)).ofLp (multiPrimalDualEquiv p d m (ω (k + 1))).ofLp
  have hsub : ∀ p₀ q₀ : MultiPrimalDual p d m,
      (multiPrimalDualEquiv p d m p₀).ofLp - (multiPrimalDualEquiv p d m q₀).ofLp =
        (multiPrimalDualEquiv p d m (p₀ - q₀)).ofLp := by
    intro p₀ q₀; rw [← WithLp.ofLp_sub, ← map_sub]
  rw [hsub, hsub, hsub] at hpol
  linarith

/-- Specialization of `partial_three_point_ineq` to `IsEqPartialPDPALMTraj`. -/
theorem partialEq_three_point_ineq [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsEqPartialPDPALMTraj p₁ θ X A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet X (eqDualCone m),
        (1 / 2) *
            (quadForm (partialMetricMatrix p₁ A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp -
              quadForm (partialMetricMatrix p₁ A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp) +
          (1 / 2) *
            quadForm (partialMetricMatrix p₁ A Q β)
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b ωRef⟫_ℝ :=
  partial_three_point_ineq hθ hβ hQ
    ((isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) k

/-- Worst-case $O(1/t)$ ergodic variational convergence rate for `IsPartialPDPALMTraj`, holding
unconditionally for arbitrary `A i` (without full column rank). -/
theorem partial_ergodic_rate [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω) (t : ℕ) :
    ADMM.ergodicAvg ω (t + 1) ∈ multiOmegaSet X Λ ∧
      ∀ ωRef ∈ multiOmegaSet X Λ,
        multiObj θ (ADMM.ergodicAvg ω (t + 1)).fst - multiObj θ ωRef.fst +
          ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (partialMetricMatrix p₁ A Q β)
              (multiPrimalDualEquiv p d m (ωRef - ω 0)).ofLp := by
  have hN_pos : 0 < t + 1 := Nat.succ_pos t
  have hcast_pos : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hw_nn : ∀ k ∈ Finset.range (t + 1), 0 ≤ ((t + 1 : ℕ) : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hcast_pos.le
  have hw_sum : ∑ _k ∈ Finset.range (t + 1), ((t + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hcast_pos.ne']
  have hmem_each : ∀ k : ℕ, ω (k + 1) ∈ multiOmegaSet X Λ :=
    fun k ↦ (partial_three_point_ineq hθ hβ hQ hω k).1
  have hΩ_conv : Convex ℝ (multiOmegaSet X Λ) :=
    convex_multiOmegaSet (fun i ↦ (hθ i).1) hΛcv
  have herg_mem : ADMM.ergodicAvg ω (t + 1) ∈ multiOmegaSet X Λ := by
    rw [ADMM.ergodicAvg_def, Finset.smul_sum]
    exact hΩ_conv.sum_mem hw_nn hw_sum fun k _ ↦ hmem_each k
  refine ⟨herg_mem, fun ωRef hωRef ↦ ?_⟩
  have hH_psd : (partialMetricMatrix p₁ A Q β).PosSemidef := posSemidef_partialMetricMatrix A hβ hQ
  let dSeq : ℕ → ℝ := fun k ↦
    (1 / 2) * quadForm (partialMetricMatrix p₁ A Q β)
      (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp
  have hstep_le : ∀ k : ℕ,
      multiObj θ (ω (k + 1)).fst - multiObj θ ωRef.fst +
        ⟪ω (k + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ ≤ dSeq k - dSeq (k + 1) := by
    intro k
    have h3pt := (partial_three_point_ineq hθ hβ hQ hω k).2 ωRef hωRef
    have hnn : 0 ≤ (1 / 2) *
        quadForm (partialMetricMatrix p₁ A Q β)
          (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp :=
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posSemidef hH_psd _)
    have hneg_in : ⟪ωRef - ω (k + 1), multiSaddleOperator A b ωRef⟫_ℝ =
        -⟪ω (k + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ := by
      rw [← neg_sub (ω (k + 1)) ωRef, inner_neg_left]
    rw [hneg_in] at h3pt
    exact partial_ergodic_step_bound hnn h3pt
  have hsum_le :
      (∑ k ∈ Finset.range (t + 1),
        (multiObj θ (ω (k + 1)).fst - multiObj θ ωRef.fst +
          ⟪ω (k + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ)) ≤ dSeq 0 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (t + 1)) ↦ hstep_le k
    rw [Finset.sum_range_sub' dSeq (t + 1)] at h1
    have hd_nn : 0 ≤ dSeq (t + 1) :=
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posSemidef hH_psd _)
    exact le_trans h1 (sub_le_self _ hd_nn)
  have hφ_conv : ConvexOn ℝ (multiOmegaSet X Λ)
      (fun z : MultiPrimalDual p d m ↦ multiObj θ z.fst) :=
    ⟨hΩ_conv, fun _ h₁ _ h₂ _ _ ha hb hab ↦ (convexOn_multiObj hθ).2 h₁.1 h₂.1 ha hb hab⟩
  have hjensen : multiObj θ (ADMM.ergodicAvg ω (t + 1)).fst ≤
      ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1), multiObj θ (ω (k + 1)).fst := by
    rw [ADMM.ergodicAvg_def, Finset.smul_sum, Finset.mul_sum]
    exact hφ_conv.map_sum_le hw_nn hw_sum fun k _ ↦ hmem_each k
  rw [partial_ergodic_sum_expand] at hsum_le
  have hres := partial_ergodic_finish hcast_pos hsum_le hjensen
  rwa [Nat.cast_succ t] at hres

/-- Specialization of `partial_ergodic_rate` to `IsEqPartialPDPALMTraj`. -/
theorem partialEq_ergodic_rate [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsEqPartialPDPALMTraj p₁ θ X A b Q β ω) (t : ℕ) :
    ADMM.ergodicAvg ω (t + 1) ∈ multiOmegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet X (eqDualCone m),
        multiObj θ (ADMM.ergodicAvg ω (t + 1)).fst - multiObj θ ωRef.fst +
          ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (partialMetricMatrix p₁ A Q β)
              (multiPrimalDualEquiv p d m (ωRef - ω 0)).ofLp :=
  partial_ergodic_rate hθ hβ hQ
    ((isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) t

/-- Strict `H`-weighted Fejér contraction inequality for `IsPartialPDPALMTraj`. -/
theorem partial_fejer_contraction [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω)
    {ωStar : MultiPrimalDual p d m} (hωStar : ωStar ∈ multiViSolutionSet θ X Λ A b) (k : ℕ) :
    quadForm (partialMetricMatrix p₁ A Q β)
        (multiPrimalDualEquiv p d m (ω (k + 1) - ωStar)).ofLp ≤
      quadForm (partialMetricMatrix p₁ A Q β)
          (multiPrimalDualEquiv p d m (ω k - ωStar)).ofLp -
        quadForm (partialMetricMatrix p₁ A Q β)
          (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp := by
  obtain ⟨hStar_mem, hStar_vi⟩ := mem_multiViSolutionSet_iff.mp hωStar
  obtain ⟨hk_mem, h3pt⟩ := partial_three_point_ineq hθ hβ hQ hω k
  have hineq := h3pt ωStar hStar_mem
  have hopt := hStar_vi (ω (k + 1)) hk_mem
  have hneg_inner : ⟪ωStar - ω (k + 1), multiSaddleOperator A b ωStar⟫_ℝ =
      -⟪ω (k + 1) - ωStar, multiSaddleOperator A b ωStar⟫_ℝ := by
    rw [← neg_sub (ω (k + 1)) ωStar, inner_neg_left]
  have hrev : ∀ p₀ q₀ : MultiPrimalDual p d m,
      quadForm (partialMetricMatrix p₁ A Q β) (multiPrimalDualEquiv p d m (p₀ - q₀)).ofLp =
        quadForm (partialMetricMatrix p₁ A Q β) (multiPrimalDualEquiv p d m (q₀ - p₀)).ofLp := by
    intro p₀ q₀; rw [← neg_sub q₀ p₀, map_neg]; exact quadForm_neg _ _
  rw [hneg_inner, hrev ωStar (ω (k + 1)), hrev ωStar (ω k)] at hineq
  linarith

/-- Specialization of `partial_fejer_contraction` to `IsEqPartialPDPALMTraj`. -/
theorem partialEq_fejer_contraction [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsEqPartialPDPALMTraj p₁ θ X A b Q β ω)
    {ωStar : MultiPrimalDual p d m}
    (hωStar : ωStar ∈ multiViSolutionSet θ X (eqDualCone m) A b) (k : ℕ) :
    quadForm (partialMetricMatrix p₁ A Q β)
        (multiPrimalDualEquiv p d m (ω (k + 1) - ωStar)).ofLp ≤
      quadForm (partialMetricMatrix p₁ A Q β)
          (multiPrimalDualEquiv p d m (ω k - ωStar)).ofLp -
        quadForm (partialMetricMatrix p₁ A Q β)
          (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp :=
  partial_fejer_contraction hθ hβ hQ
    ((isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of any `IsPartialPDPALMTraj` trajectory. -/
theorem partial_isMetricQuasiFejer [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω) :
    IsMetricQuasiFejer (partialMetricMatrix p₁ A Q β)
      (multiPrimalDualEquiv p d m '' multiViSolutionSet θ X Λ A b)
      (fun k ↦ multiPrimalDualEquiv p d m (ω k)) := by
  refine isMetricQuasiFejer_of_contraction (posSemidef_partialMetricMatrix A hβ hQ) ?_
  rintro _ ⟨ωStar, hωStar, rfl⟩ k
  simp only [← map_sub]
  exact partial_fejer_contraction hθ hβ hQ hω hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of any `IsEqPartialPDPALMTraj` trajectory. -/
theorem partialEq_isMetricQuasiFejer [NeZero p]
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsEqPartialPDPALMTraj p₁ θ X A b Q β ω) :
    IsMetricQuasiFejer (partialMetricMatrix p₁ A Q β)
      (multiPrimalDualEquiv p d m '' multiViSolutionSet θ X (eqDualCone m) A b)
      (fun k ↦ multiPrimalDualEquiv p d m (ω k)) :=
  partial_isMetricQuasiFejer hθ hβ hQ
    ((isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω)

/-- Global iterate convergence of any `IsPartialPDPALMTraj` trajectory to a multi-block
variational inequality saddle point `ωBar ∈ multiViSolutionSet θ X Λ A b` when `1 ≤ p₁`, `p₁ ≤ p`,
`∀ i, 0 < β i`, `∀ i, i.val < p₁ → (Q i).PosDef`, and every unproximalized matrix `A i` (`p₁ ≤ i`)
has injective matrix-vector product. -/
theorem partial_tendsto_multiViSolutionSet
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (hXcl : ∀ i : Fin p, IsClosed (X i))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i))
    (hθ_lsc : ∀ i : Fin p, LowerSemicontinuousOn (θ i) (X i))
    (hβ : ∀ i : Fin p, 0 < β i) (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosDef)
    (hA : ∀ i : Fin p, p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (hsol : (multiViSolutionSet θ X Λ A b).Nonempty)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω) :
    ∃ ωBar ∈ multiViSolutionSet θ X Λ A b, Tendsto ω atTop (𝓝 ωBar) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (Nat.zero_lt_of_lt hp₁_pos) hp₁_le
  have : NeZero p := ⟨hp_pos.ne'⟩
  let M := partialMetricMatrix p₁ A Q β
  have hM : M.PosDef := (posDef_partialMetricMatrix_iff hp₁_pos hp₁_le A hβ hQ).mpr hA
  let U : Set (EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m)) :=
    multiPrimalDualEquiv p d m '' multiViSolutionSet θ X Λ A b
  let u : ℕ → EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) :=
    fun k ↦ multiPrimalDualEquiv p d m (ω k)
  have hU : U.Nonempty := hsol.image _
  have hQ_psd : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef := fun i hi ↦ (hQ i hi).posSemidef
  have hcontr : ∀ z ∈ U, ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤
      quadForm M (u k - z).ofLp - quadForm M (u k - u (k + 1)).ofLp := by
    rintro _ ⟨ωStar, hωStar, rfl⟩ k
    simp only [u, ← map_sub]
    exact partial_fejer_contraction hθ hβ hQ_psd hω hωStar k
  obtain ⟨-, -, -, hdiff_zero, hlim_of_subseq⟩ := tendsto_of_metric_fejer_contraction hM hU hcontr
  have hObj_lsc : LowerSemicontinuousOn (multiObj θ) (multiPrimalSet X) :=
    lowerSemicontinuousOn_multiObj hθ_lsc
  obtain ⟨uLim, ⟨ωLim, hωLim, rfl⟩, huLim⟩ := hlim_of_subseq fun uBar φ hφ hsub ↦ by
    let ωBar : MultiPrimalDual p d m := (multiPrimalDualEquiv p d m).symm uBar
    have huBar_eq : multiPrimalDualEquiv p d m ωBar = uBar :=
      (multiPrimalDualEquiv p d m).apply_symm_apply uBar
    have hsub_ω : Tendsto (fun j ↦ ω (φ j + 1)) atTop (𝓝 ωBar) := by
      have h := ((multiPrimalDualEquiv p d m).symm.continuous.tendsto uBar).comp hsub
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, u] using h
    have hmem_each : ∀ j : ℕ, ω (φ j + 1) ∈ multiOmegaSet X Λ :=
      fun j ↦ (partial_step_variational_ineq hθ hβ hQ_psd hω (φ j)).1
    have hωBar_mem : ωBar ∈ multiOmegaSet X Λ :=
      (isClosed_multiOmegaSet hXcl hΛcl).mem_of_tendsto hsub_ω (Eventually.of_forall hmem_each)
    have hωBar_vi : ωBar ∈ multiViSolutionSet θ X Λ A b := by
      rw [mem_multiViSolutionSet_iff]
      refine ⟨hωBar_mem, fun ωRef hωRef ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      set δ : ℝ := -(multiObj θ ωRef.fst - multiObj θ ωBar.fst +
        ⟪ωRef - ωBar, multiSaddleOperator A b ωBar⟫_ℝ)
      have hδ_pos : 0 < δ := neg_pos.mpr hlt
      have hsub_fst : Tendsto (fun j ↦ (ω (φ j + 1)).fst) atTop (𝓝 ωBar.fst) :=
        ((WithLp.fstL 2 ℝ _ _).continuous.tendsto ωBar).comp hsub_ω
      have hsub_fst_X : Tendsto (fun j ↦ (ω (φ j + 1)).fst) atTop
          (𝓝[multiPrimalSet X] ωBar.fst) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsub_fst, Eventually.of_forall fun j ↦ (hmem_each j).1⟩
      have hev_lsc : ∀ᶠ j in atTop, multiObj θ ωBar.fst - δ / 3 <
          multiObj θ (ω (φ j + 1)).fst :=
        hsub_fst_X.eventually
          (hObj_lsc ωBar.fst hωBar_mem.1 (multiObj θ ωBar.fst - δ / 3) (by linarith))
      have hcont_F : Tendsto
          (fun j ↦ ⟪ωRef - ω (φ j + 1), multiSaddleOperator A b (ω (φ j + 1))⟫_ℝ)
          atTop (𝓝 ⟪ωRef - ωBar, multiSaddleOperator A b ωBar⟫_ℝ) :=
        (tendsto_const_nhds.sub hsub_ω).inner
          (((continuous_multiSaddleOperator A b).tendsto ωBar).comp hsub_ω)
      have hstep_sub : Tendsto (fun j ↦ u (φ j) - u (φ j + 1)) atTop (𝓝 0) :=
        hdiff_zero.comp hφ.tendsto_atTop
      let LM : EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) →L[ℝ]
          EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) :=
        (Matrix.toEuclideanLin M).toContinuousLinearMap
      have hM_zero : Tendsto (fun j ↦
          ⟪multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1)), LM (u (φ j) - u (φ j + 1))⟫_ℝ)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1))) atTop
            (𝓝 (multiPrimalDualEquiv p d m (ωRef - ωBar))) :=
          ((multiPrimalDualEquiv p d m).continuous.tendsto (ωRef - ωBar)).comp
            (tendsto_const_nhds.sub hsub_ω)
        have h2 : Tendsto (fun j ↦ LM (u (φ j) - u (φ j + 1))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, map_zero] using (LM.continuous.tendsto 0).comp hstep_sub
        simpa only [inner_zero_right] using h1.inner h2
      have hev_F : ∀ᶠ j in atTop,
          ⟪ωRef - ω (φ j + 1), multiSaddleOperator A b (ω (φ j + 1))⟫_ℝ <
            ⟪ωRef - ωBar, multiSaddleOperator A b ωBar⟫_ℝ + δ / 3 :=
        hcont_F.eventually (gt_mem_nhds (by linarith))
      have hev_M : ∀ᶠ j in atTop,
          -(δ / 3) < ⟪multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1)),
            LM (u (φ j) - u (φ j + 1))⟫_ℝ :=
        hM_zero.eventually (lt_mem_nhds (by linarith))
      obtain ⟨j, ⟨hj_lsc, hj_F⟩, hj_M⟩ := ((hev_lsc.and hev_F).and hev_M).exists
      have hstep_j := (partial_step_variational_ineq hθ hβ hQ_psd hω (φ j)).2 ωRef hωRef
      have hdot_eq : dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1))).ofLp
          (M.mulVec (multiPrimalDualEquiv p d m (ω (φ j) - ω (φ j + 1))).ofLp) =
          ⟪multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1)), LM (u (φ j) - u (φ j + 1))⟫_ℝ := by
        have hu_sub : multiPrimalDualEquiv p d m (ω (φ j) - ω (φ j + 1)) =
            u (φ j) - u (φ j + 1) := map_sub _ _ _
        rw [hu_sub, ← inner_toEuclideanLin_right]; rfl
      change dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1))).ofLp
        (M.mulVec (multiPrimalDualEquiv p d m (ω (φ j) - ω (φ j + 1))).ofLp) ≤
        multiObj θ ωRef.fst - multiObj θ (ω (φ j + 1)).fst +
          ⟪ωRef - ω (φ j + 1), multiSaddleOperator A b (ω (φ j + 1))⟫_ℝ at hstep_j
      rw [hdot_eq] at hstep_j
      linarith
    exact ⟨ωBar, hωBar_vi, huBar_eq⟩
  refine ⟨ωLim, hωLim, ?_⟩
  have h := ((multiPrimalDualEquiv p d m).symm.continuous.tendsto
    (multiPrimalDualEquiv p d m ωLim)).comp huLim
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, u] using h

/-- Specialization of `partial_tendsto_multiViSolutionSet` to `IsEqPartialPDPALMTraj`. -/
theorem partialEq_tendsto_multiViSolutionSet
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (hXcl : ∀ i : Fin p, IsClosed (X i))
    (hθ : ∀ i : Fin p, ConvexOn ℝ (X i) (θ i))
    (hθ_lsc : ∀ i : Fin p, LowerSemicontinuousOn (θ i) (X i))
    (hβ : ∀ i : Fin p, 0 < β i) (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosDef)
    (hA : ∀ i : Fin p, p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (hsol : (multiViSolutionSet θ X (eqDualCone m) A b).Nonempty)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsEqPartialPDPALMTraj p₁ θ X A b Q β ω) :
    ∃ ωBar ∈ multiViSolutionSet θ X (eqDualCone m) A b, Tendsto ω atTop (𝓝 ωBar) :=
  partial_tendsto_multiViSolutionSet hp₁_pos hp₁_le hXcl (eqDualCone_nonempty m)
    (isClosed_eqDualCone m) (convex_eqDualCone m) hθ hθ_lsc hβ hQ hA hsol
    ((isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω)

/-- Global convergence of the concrete `partialIter` sequence on a closed convex dual cone `Λ`. -/
theorem partialIter_tendsto_multiViSolutionSet (p₁ : ℕ)
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, i.val < p₁ → (Q i).PosDef)
    (hA : ∀ i, p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (hsol : (multiViSolutionSet θ X Λ A b).Nonempty) (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X Λ A b,
      Tendsto (partialIter p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω₀)
        atTop (𝓝 ωBar) :=
  partial_tendsto_multiViSolutionSet hp₁_pos hp₁_le hXcl hΛne hΛcl hΛcv hθ hθ_lsc hβ hQ hA hsol
    (isPartialPDPALMTraj_partialIter p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β
      hβ hQ hA ω₀)

/-- Global convergence and primal optimality of `partialIter` on `Λ = eqDualCone m`. -/
theorem partialIter_eqDualCone_tendsto_multiViSolutionSet (p₁ : ℕ)
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, i.val < p₁ → (Q i).PosDef)
    (hA : ∀ i, p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (hsol : (multiViSolutionSet θ X (eqDualCone m) A b).Nonempty) (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X (eqDualCone m) A b,
      (ωBar.fst ∈ multiEqFeasibleSet X A b ∧
        IsMinOn (multiObj θ) (multiEqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (partialIter p₁ X hXne hXcl (eqDualCone m) (eqDualCone_nonempty m)
        (isClosed_eqDualCone m) (convex_eqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ hA ω₀)
        atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := partialIter_tendsto_multiViSolutionSet p₁ hp₁_pos hp₁_le X hXne
    hXcl (eqDualCone m) (eqDualCone_nonempty m) (isClosed_eqDualCone m) (convex_eqDualCone m)
    θ hθ hθ_lsc A b Q β hβ hQ hA hsol ω₀
  exact ⟨ωBar, hωBar,
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωBar).eqFeasible_and_isMinOn, hlim⟩

/-- Global convergence, complementary slackness, and primal optimality of `partialIter` on
`Λ = ineqDualCone m` (`∑ i, A_i x_i ≥ b`). -/
theorem partialIter_ineqDualCone_tendsto_multiViSolutionSet (p₁ : ℕ)
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, i.val < p₁ → (Q i).PosDef)
    (hA : ∀ i, p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (hsol : (multiViSolutionSet θ X (ineqDualCone m) A b).Nonempty)
    (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X (ineqDualCone m) A b,
      (ωBar.fst ∈ multiIneqFeasibleSet X A b ∧
        ⟪ωBar.snd, multiResidual A b ωBar.fst⟫_ℝ = 0 ∧
        IsMinOn (multiObj θ) (multiIneqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (partialIter p₁ X hXne hXcl (ineqDualCone m) (ineqDualCone_nonempty m)
        (isClosed_ineqDualCone m) (convex_ineqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ hA ω₀)
        atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := partialIter_tendsto_multiViSolutionSet p₁ hp₁_pos hp₁_le X hXne
    hXcl (ineqDualCone m) (ineqDualCone_nonempty m) (isClosed_ineqDualCone m)
    (convex_ineqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ hA hsol ω₀
  exact ⟨ωBar, hωBar,
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωBar).ineqFeasible_and_isMinOn, hlim⟩

/-- Global convergence and primal optimality of `partialEqIter`. -/
theorem partialEqIter_tendsto_multiViSolutionSet (p₁ : ℕ)
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, i.val < p₁ → (Q i).PosDef)
    (hA : ∀ i, p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (hsol : (multiViSolutionSet θ X (eqDualCone m) A b).Nonempty) (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X (eqDualCone m) A b,
      (ωBar.fst ∈ multiEqFeasibleSet X A b ∧
        IsMinOn (multiObj θ) (multiEqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω₀) atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := partialEq_tendsto_multiViSolutionSet hp₁_pos hp₁_le hXcl hθ hθ_lsc
    hβ hQ hA hsol (isEqPartialPDPALMTraj_partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β
      hβ hQ hA ω₀)
  exact ⟨ωBar, hωBar,
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωBar).eqFeasible_and_isMinOn, hlim⟩

end Trajectories

end Convergence

/-! ### 2. Counterexamples for Unproximalized Rank-Deficient Blocks -/

section Counterexamples

private lemma partial_posDef_one_matrix (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun hu0 ↦ hx (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp) hu0)
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  rw [hstar, hux, ← quadForm_def, quadForm_one_ofLp]
  exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)

/-- Concrete counterexample with `p = 2, p₁ = 1` (`1 ≤ p₁` and `p₁ < p`), `m = 1`, `d = ![1, 2]`
(`m < d 1`), `A 0 = [[1]]`, `A 1 = [[1, 0]]`, `β = 1`, `Q = 1` (all `Q i` positive definite),
`θ = 0`, `X_i = Set.univ`, `b = 0`:
1. `partialMetricMatrix 1 A Q β` fails to be positive definite (`¬ PosDef`).
2. The unproximalized `i = 1` block subproblem in the partial proximal penalty dual-primal ALM
   fails to have a unique minimizer on `X 1` at `ω = 0, λ^{k+1} = 0`.
3. There exists a valid trajectory `ω : ℕ → MultiPrimalDual 2 d 1` satisfying `IsPartialPDPALMTraj`
   and `IsEqPartialPDPALMTraj` (with `x_1^k = (0, k)`) that is unbounded
   (`¬ IsBounded (Set.range ω)`). -/
theorem erratum_partialMetricMatrix_not_posDef :
    let d : Fin 2 → ℕ := ![1, 2]
    let A : ∀ i : Fin 2, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦
      Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0
    let Q : ∀ i : Fin 2, Matrix (Fin (d i)) (Fin (d i)) ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Set (EuclideanSpace ℝ (Fin (d i))) := fun _ ↦ Set.univ
    let θ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ _ ↦ 0
    let b : EuclideanSpace ℝ (Fin 1) := 0
    (∀ i : Fin 2, 0 < β i) ∧
      (∀ i : Fin 2, (Q i).PosDef) ∧
      (multiViSolutionSet θ X (eqDualCone 1) A b).Nonempty ∧
      ¬ (partialMetricMatrix 1 A Q β).PosDef ∧
      (¬ ∃! x₁ : EuclideanSpace ℝ (Fin (d 1)),
        x₁ ∈ X 1 ∧ IsMinOn (partialPrimalObj 1 θ A b Q β 1 0 0 0) (X 1) x₁) ∧
      ∃ ω : ℕ → MultiPrimalDual 2 d 1,
        IsEqPartialPDPALMTraj 1 θ X A b Q β ω ∧
        IsPartialPDPALMTraj 1 θ X (eqDualCone 1) (eqDualCone_nonempty 1) (isClosed_eqDualCone 1)
          (convex_eqDualCone 1) A b Q β ω ∧
        ¬ Bornology.IsBounded (Set.range ω) := by
  intro d A Q β X θ b
  have hβ : ∀ i : Fin 2, 0 < β i := fun _ ↦ zero_lt_one
  have hQ : ∀ i : Fin 2, (Q i).PosDef := fun i ↦ partial_posDef_one_matrix (d i)
  have hsol : (multiViSolutionSet θ X (eqDualCone 1) A b).Nonempty := by
    refine ⟨0, mem_multiViSolutionSet_iff.mpr ⟨⟨fun _ ↦ trivial, mem_eqDualCone _⟩, fun ω _ ↦ ?_⟩⟩
    have hS0 : multiSaddleOperator A b (0 : MultiPrimalDual 2 d 1) = 0 := by
      rw [multiSaddleOperator_def]
      have h0fst : (0 : MultiPrimalDual 2 d 1).fst = 0 := rfl
      have h0snd : (0 : MultiPrimalDual 2 d 1).snd = 0 := rfl
      rw [h0fst, h0snd]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · apply WithLp.ofLp_injective 2
        ext i
        simp
      · simp [multiResidual_def, b]
    rw [hS0, inner_zero_right, add_zero]
    simp [θ, multiObj_def]
  have hnot_inj : ¬ Function.Injective (A 1).mulVec := by
    intro hinj
    let e₁ : Fin (d 1) → ℝ := fun j ↦ if j.val = 0 then 0 else 1
    have hmul : (A 1).mulVec e₁ = (A 1).mulVec 0 := by
      ext j
      fin_cases j
      simp only [A, e₁, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x.val = 0
      · simp [hx]
      · simp [hx]
    have h0 : e₁ = 0 := hinj hmul
    have h1 := congrFun h0 ⟨1, by decide⟩
    simp [e₁] at h1
  have hnot_pd : ¬ (partialMetricMatrix 1 A Q β).PosDef := by
    rw [posDef_partialMetricMatrix_iff (by norm_num) (by norm_num) A hβ (fun i _ ↦ hQ i)]
    push Not
    exact ⟨1, le_rfl, hnot_inj⟩
  have hnot_uniq : ¬ ∃! x₁ : EuclideanSpace ℝ (Fin (d 1)),
      x₁ ∈ X 1 ∧ IsMinOn (partialPrimalObj 1 θ A b Q β 1 0 0 0) (X 1) x₁ := by
    rintro ⟨xStar, _, hx_uniq⟩
    let v₀ : EuclideanSpace ℝ (Fin (d 1)) := 0
    let v₁ : EuclideanSpace ℝ (Fin (d 1)) :=
      WithLp.toLp 2 fun j ↦ if j.val = 0 then (0 : ℝ) else 1
    have hmin_eq : ∀ xi : EuclideanSpace ℝ (Fin (d 1)),
        Matrix.toEuclideanLin (A 1) xi = 0 →
        IsMinOn (partialPrimalObj 1 θ A b Q β 1 0 0 0) (X 1) xi := by
      intro xi hAxi x _
      have hge : (1 : ℕ) ≤ (1 : Fin 2).val := le_rfl
      change partialPrimalObj 1 θ A b Q β 1 0 0 0 xi ≤ partialPrimalObj 1 θ A b Q β 1 0 0 0 x
      have hlhs : partialPrimalObj 1 θ A b Q β 1 0 0 0 xi = 0 := by
        rw [partialPrimalObj_ge θ A b Q β hge]
        simp [θ, hAxi]
      have hrhs : 0 ≤ partialPrimalObj 1 θ A b Q β 1 0 0 0 x := by
        rw [partialPrimalObj_ge θ A b Q β hge]
        have h0 : θ 1 x - ⟪(2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) - 0,
            Matrix.toEuclideanLin (A 1) x - b⟫_ℝ = 0 := by simp [θ]
        rw [h0, zero_add]
        exact mul_nonneg (div_nonneg (hβ 1).le (by norm_num)) (sq_nonneg _)
      exact hlhs.symm ▸ hrhs
    have hv₀_A : Matrix.toEuclideanLin (A 1) v₀ = 0 := map_zero _
    have hv₁_A : Matrix.toEuclideanLin (A 1) v₁ = 0 := by
      apply WithLp.ofLp_injective 2
      ext j
      fin_cases j
      change ((A 1).mulVec v₁.ofLp) 0 = 0
      simp only [Matrix.mulVec, dotProduct, A, v₁, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x.val = 0
      · simp [hx]
      · simp [hx]
    have h0_eq : v₀ = xStar := hx_uniq v₀ ⟨trivial, hmin_eq v₀ hv₀_A⟩
    have h1_eq : v₁ = xStar := hx_uniq v₁ ⟨trivial, hmin_eq v₁ hv₁_A⟩
    have hv_eq : v₀ = v₁ := h0_eq.trans h1_eq.symm
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (d 1)) ↦ z.ofLp ⟨1, by decide⟩) hv_eq
    simp [v₀, v₁] at hcoord
  let ω : ℕ → MultiPrimalDual 2 d 1 := fun k ↦
    mkMultiPrimalDual
      (WithLp.toLp 2 fun i ↦ match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => WithLp.toLp 2 fun j ↦ if j.val = 0 then (0 : ℝ) else (k : ℝ))
      0
  have hω_A1 : ∀ k : ℕ, Matrix.toEuclideanLin (A 1) ((ω k).fst.ofLp 1) = 0 := by
    intro k
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j
    change ((A 1).mulVec ((ω k).fst.ofLp 1).ofLp) 0 = 0
    simp only [Matrix.mulVec, dotProduct, A, ω, fst_mkMultiPrimalDual, Matrix.of_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x.val = 0
    · simp [hx]
    · simp [hx]
  have hω_A0 : ∀ k : ℕ, Matrix.toEuclideanLin (A 0) ((ω k).fst.ofLp 0) = 0 := by
    intro k
    have h0 : (ω k).fst.ofLp 0 = 0 := rfl
    rw [h0, map_zero]
  have hω_res : ∀ k : ℕ, multiResidual A b (ω k).fst = 0 := by
    intro k
    rw [multiResidual_def, Fin.sum_univ_two, hω_A0 k, hω_A1 k, add_zero, sub_zero]
  have hω_eqTraj : IsEqPartialPDPALMTraj 1 θ X A b Q β ω := by
    intro k
    refine ⟨?_, fun i ↦ ⟨trivial, ?_⟩⟩
    · have hsnd : (ω (k + 1)).snd = 0 := rfl
      have hksnd : (ω k).snd = 0 := rfl
      rw [partialEqDualUpdate_def, hω_res k, smul_zero, sub_zero, hsnd, hksnd]
    · fin_cases i
      · dsimp only
        have hsnd : (ω (k + 1)).snd = 0 := rfl
        have hksnd : (ω k).snd = 0 := rfl
        have hfst0 : (ω (k + 1)).fst.ofLp 0 = 0 := rfl
        have hkfst0 : (ω k).fst.ofLp 0 = 0 := rfl
        intro x _
        have hlt : (0 : Fin 2).val < 1 := Nat.zero_lt_one
        change partialPrimalObj 1 θ A b Q β 0 ((ω k).fst.ofLp 0) (ω k).snd (ω (k + 1)).snd
            ((ω (k + 1)).fst.ofLp 0) ≤
          partialPrimalObj 1 θ A b Q β 0 ((ω k).fst.ofLp 0) (ω k).snd (ω (k + 1)).snd x
        have hlhs : partialPrimalObj 1 θ A b Q β 0 ((ω k).fst.ofLp 0) (ω k).snd (ω (k + 1)).snd
            ((ω (k + 1)).fst.ofLp 0) = 0 := by
          rw [partialPrimalObj_lt θ A b Q β hlt, hsnd, hksnd, hfst0, hkfst0, sub_self,
            WithLp.ofLp_zero, quadForm_zero]
          simp [θ]
        have hrhs : 0 ≤ partialPrimalObj 1 θ A b Q β 0 ((ω k).fst.ofLp 0) (ω k).snd
            (ω (k + 1)).snd x := by
          rw [partialPrimalObj_lt θ A b Q β hlt, hsnd, hksnd, hkfst0]
          have h0 : θ 0 x - ⟪(2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) - 0,
              Matrix.toEuclideanLin (A 0) x - b⟫_ℝ = 0 := by simp [θ]
          rw [h0, zero_add]
          exact add_nonneg (mul_nonneg (div_nonneg (hβ 0).le (by norm_num)) (sq_nonneg _))
            (mul_nonneg (by norm_num)
              (quadForm_nonneg_of_posSemidef (hQ 0).posSemidef (x - 0).ofLp))
        exact hlhs.symm ▸ hrhs
      · dsimp only
        have hsnd : (ω (k + 1)).snd = 0 := rfl
        have hksnd : (ω k).snd = 0 := rfl
        intro x _
        have hge : (1 : ℕ) ≤ (1 : Fin 2).val := le_rfl
        change partialPrimalObj 1 θ A b Q β 1 ((ω k).fst.ofLp 1) (ω k).snd (ω (k + 1)).snd
            ((ω (k + 1)).fst.ofLp 1) ≤
          partialPrimalObj 1 θ A b Q β 1 ((ω k).fst.ofLp 1) (ω k).snd (ω (k + 1)).snd x
        have hlhs : partialPrimalObj 1 θ A b Q β 1 ((ω k).fst.ofLp 1) (ω k).snd (ω (k + 1)).snd
            ((ω (k + 1)).fst.ofLp 1) = 0 := by
          rw [partialPrimalObj_ge θ A b Q β hge, hsnd, hksnd, map_sub, hω_A1 (k + 1), hω_A1 k,
            sub_self]
          simp [θ]
        have hrhs : 0 ≤ partialPrimalObj 1 θ A b Q β 1 ((ω k).fst.ofLp 1) (ω k).snd
            (ω (k + 1)).snd x := by
          rw [partialPrimalObj_ge θ A b Q β hge, hsnd, hksnd]
          have h0 : θ 1 x - ⟪(2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) - 0,
              Matrix.toEuclideanLin (A 1) x - b⟫_ℝ = 0 := by simp [θ]
          rw [h0, zero_add]
          exact mul_nonneg (div_nonneg (hβ 1).le (by norm_num)) (sq_nonneg _)
        exact hlhs.symm ▸ hrhs
  have hω_traj : IsPartialPDPALMTraj 1 θ X (eqDualCone 1) (eqDualCone_nonempty 1)
      (isClosed_eqDualCone 1) (convex_eqDualCone 1) A b Q β ω :=
    (isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj (eqDualCone_nonempty 1)
      (isClosed_eqDualCone 1) (convex_eqDualCone 1)).mpr hω_eqTraj
  have hω_unbdd : ¬ Bornology.IsBounded (Set.range ω) := by
    intro hbdd
    rw [isBounded_iff_forall_norm_le] at hbdd
    obtain ⟨C, hC⟩ := hbdd
    obtain ⟨K, hK⟩ := exists_nat_gt C
    have hle := hC (ω K) (Set.mem_range_self K)
    have hnorm_k : (K : ℝ) ≤ ‖ω K‖ := by
      have h1 : (K : ℝ) ≤ ‖(ω K).fst.ofLp 1‖ := by
        have hcomp : |(↑K : ℝ)| ≤ ‖(ω K).fst.ofLp 1‖ := by
          have := PiLp.norm_apply_le ((ω K).fst.ofLp 1) ⟨1, by decide⟩
          simpa [ω, Real.norm_eq_abs] using this
        exact le_trans (le_abs_self _) hcomp
      have h2 : ‖(ω K).fst.ofLp 1‖ ≤ ‖(ω K).fst‖ :=
        PiLp.norm_apply_le (ω K).fst (1 : Fin 2)
      have h3 : ‖(ω K).fst‖ ≤ ‖ω K‖ := by
        have hsq : ‖(ω K).fst‖ ^ 2 ≤ ‖ω K‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          linarith [sq_nonneg ‖(ω K).snd‖]
        exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
      exact h1.trans (h2.trans h3)
    linarith
  exact ⟨hβ, hQ, hsol, hnot_pd, hnot_uniq, ⟨ω, hω_eqTraj, hω_traj, hω_unbdd⟩⟩

end Counterexamples

end Papers.arxiv_2305_03922
