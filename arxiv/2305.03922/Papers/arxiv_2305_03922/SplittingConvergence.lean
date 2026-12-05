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

public import Papers.arxiv_2305_03922.SplittingALM

/-!
# Multi-Block Splitting Penalty Dual-Primal ALM: Convergence and Counterexample

This module formalizes the variational convergence analysis, worst-case $O(1/t)$ ergodic
convergence rate, and literal dual step-size counterexample for the multi-block splitting penalty
dual-primal augmented Lagrangian method under standard Lean axioms for `arXiv:2305.03922v1`:

- **Step variational and three-point inequalities**: `split_step_variational_ineq`,
  `splitEq_step_variational_ineq`, `split_three_point_ineq`, and `splitEq_three_point_ineq`.
- **Fejér contraction and quasi-Fejér monotonicity**: `split_fejer_contraction`,
  `splitEq_fejer_contraction`, `split_isMetricQuasiFejer`, and `splitEq_isMetricQuasiFejer`.
- **Global iterate convergence**: `split_tendsto_multiViSolutionSet`,
  `splitEq_tendsto_multiViSolutionSet`, `splitIter_tendsto_multiViSolutionSet`,
  `splitIter_eqDualCone_tendsto_multiViSolutionSet`,
  `splitIter_ineqDualCone_tendsto_multiViSolutionSet`, and `splitEqIter_tendsto_multiViSolutionSet`.
- **Worst-case $O(1/t)$ ergodic rate**: `split_ergodic_rate` and `splitEq_ergodic_rate`.
- **Counterexample for the literal dual step size**: `erratum_literal_split_counterexample`.

## Main declarations

- `Papers.arxiv_2305_03922.split_step_variational_ineq`,
  `Papers.arxiv_2305_03922.splitEq_step_variational_ineq`,
  `Papers.arxiv_2305_03922.split_three_point_ineq`,
  `Papers.arxiv_2305_03922.splitEq_three_point_ineq`,
  `Papers.arxiv_2305_03922.split_fejer_contraction`,
  `Papers.arxiv_2305_03922.splitEq_fejer_contraction`,
  `Papers.arxiv_2305_03922.split_isMetricQuasiFejer`,
  `Papers.arxiv_2305_03922.splitEq_isMetricQuasiFejer`.
- `Papers.arxiv_2305_03922.split_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.splitEq_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.splitIter_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.splitIter_eqDualCone_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.splitIter_ineqDualCone_tendsto_multiViSolutionSet`,
  `Papers.arxiv_2305_03922.splitEqIter_tendsto_multiViSolutionSet`.
- `Papers.arxiv_2305_03922.split_ergodic_rate`,
  `Papers.arxiv_2305_03922.splitEq_ergodic_rate`.
- `Papers.arxiv_2305_03922.erratum_literal_split_counterexample`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`), Section 4:
- Lemma 4.1 (`\label{lem4.1}`, `\label{4.6}`): `split_step_variational_ineq`,
  `splitEq_step_variational_ineq`.
- Remark 4.1 (lines 748–750): `split_three_point_ineq`, `split_fejer_contraction`,
  `split_isMetricQuasiFejer`, `split_tendsto_multiViSolutionSet`,
  `splitIter_tendsto_multiViSolutionSet`, `splitEqIter_tendsto_multiViSolutionSet`,
  `split_ergodic_rate`, `splitEq_ergodic_rate`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_03922

/-! ### 1. Variational Inequality, Contraction, Convergence, and Ergodic Rate -/

section Convergence

/-- Step variational inequality for any trajectory `ω` of the `Λ`-projected multi-block splitting
penalty dual-primal ALM: `ω (k + 1) ∈ multiOmegaSet X Λ` and
`(ωRef - ω^{k+1})ᵀ H (ω^k - ω^{k+1}) ≤ multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
  ⟪ωRef - ω (k + 1), multiSaddleOperator A b (ω (k + 1))⟫_ℝ` for all `ωRef ∈ multiOmegaSet X Λ`. -/
theorem split_step_variational_ineq {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X Λ ∧
      ∀ ωRef ∈ multiOmegaSet X Λ,
        dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp
            ((splitMetricMatrix A Q β).mulVec
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp) ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b (ω (k + 1))⟫_ℝ := by
  obtain ⟨hlam_eq, hx_step⟩ := hω k
  have hlam_mem : (ω (k + 1)).snd ∈ Λ :=
    hlam_eq ▸ splitDualUpdate_mem Λ hΛne hΛcl hΛcv A b β _ _
  refine ⟨⟨fun i ↦ (hx_step i).1, hlam_mem⟩, fun ωRef ⟨hxRef, hlamRef⟩ ↦ ?_⟩
  have hblock_vi : ∀ i : Fin p,
      ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
          Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i)
            ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ ≤
        θ i (ωRef.fst.ofLp i) - θ i ((ω (k + 1)).fst.ofLp i) +
          ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
            -(Matrix.toEuclideanLin (A i)ᵀ (ω (k + 1)).snd)⟫_ℝ := by
    intro i
    have hMi_psd : (β i • ((A i)ᵀ * A i) + Q i).PosSemidef :=
      posSemidef_splitBlockMatrix (A i) (hβ i).le (hQ i)
    have hmin_reg : IsMinOn (fun xi ↦ θ i xi +
        quadRegTerm (Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • (ω (k + 1)).snd - (ω k).snd))
          ⟪(2 : ℝ) • (ω (k + 1)).snd - (ω k).snd, b⟫_ℝ
          (β i • ((A i)ᵀ * A i) + Q i) ((ω k).fst.ofLp i) xi)
        (X i) ((ω (k + 1)).fst.ofLp i) := by
      intro xi hxi
      have h := (hx_step i).2 hxi
      change splitPrimalObj (θ i) (A i) b (Q i) (β i) ((ω k).fst.ofLp i) (ω k).snd
          (ω (k + 1)).snd ((ω (k + 1)).fst.ofLp i) ≤
        splitPrimalObj (θ i) (A i) b (Q i) (β i) ((ω k).fst.ofLp i) (ω k).snd
          (ω (k + 1)).snd xi at h
      rwa [splitPrimalObj_eq_add_quadRegTerm, splitPrimalObj_eq_add_quadRegTerm] at h
    have hvi_i := ((isMinOn_add_quadRegTerm_iff (hθ i) _ _ hMi_psd
      ((ω k).fst.ofLp i)).mp ⟨(hx_step i).1, hmin_reg⟩).2 (ωRef.fst.ofLp i) (hxRef i)
    have hvec_i :
        -(Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • (ω (k + 1)).snd - (ω k).snd)) +
          Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i)
            ((ω (k + 1)).fst.ofLp i - (ω k).fst.ofLp i) =
        -(Matrix.toEuclideanLin (A i)ᵀ (ω (k + 1)).snd) -
          (Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i)
            ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) -
            Matrix.toEuclideanLin (A i)ᵀ ((ω k).snd - (ω (k + 1)).snd)) := by
      have htwo : (2 : ℝ) • (ω (k + 1)).snd - (ω k).snd =
          (ω (k + 1)).snd - ((ω k).snd - (ω (k + 1)).snd) := by
        rw [two_smul]
        abel
      have hrev : (ω (k + 1)).fst.ofLp i - (ω k).fst.ofLp i =
          -((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) :=
        (neg_sub ((ω k).fst.ofLp i) ((ω (k + 1)).fst.ofLp i)).symm
      rw [htwo, hrev, map_sub, map_neg]
      abel
    rw [hvec_i, inner_sub_right] at hvi_i
    linarith
  have hsum_primal :
      (∑ i : Fin p, ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
          Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i)
            ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ) ≤
      multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
        ∑ i : Fin p, ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
          -(Matrix.toEuclideanLin (A i)ᵀ (ω (k + 1)).snd)⟫_ℝ := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock_vi i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← multiObj_def, ← multiObj_def] at hsum
    exact hsum
  have hτ : 0 < splitDualStepSize β := splitDualStepSize_pos hβ
  have hdual_raw := inner_sub_projDualCone_dual_step_nonneg Λ hΛne hΛcl hΛcv
    (ω k).snd (multiResidual A b (ω k).fst) hτ hlamRef
  dsimp only at hdual_raw
  rw [← splitDualUpdate_def, ← hlam_eq, inv_splitDualStepSize] at hdual_raw
  have hdual_vec :
      multiResidual A b (ω k).fst + (∑ i : Fin p, (β i)⁻¹) • ((ω (k + 1)).snd - (ω k).snd) =
      multiResidual A b (ω (k + 1)).fst -
        (-(∑ i : Fin p, Matrix.toEuclideanLin (A i) ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i)) +
          (∑ i : Fin p, (β i)⁻¹) • ((ω k).snd - (ω (k + 1)).snd)) := by
    have hrev : (ω (k + 1)).snd - (ω k).snd = -((ω k).snd - (ω (k + 1)).snd) :=
      (neg_sub (ω k).snd (ω (k + 1)).snd).symm
    have hres_diff : multiResidual A b (ω k).fst - multiResidual A b (ω (k + 1)).fst =
        ∑ i : Fin p, Matrix.toEuclideanLin (A i) ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) :=
      multiResidual_sub A b (ω k).fst (ω (k + 1)).fst
    rw [hrev, smul_neg]
    have heq : multiResidual A b (ω k).fst =
        multiResidual A b (ω (k + 1)).fst +
          ∑ i : Fin p, Matrix.toEuclideanLin (A i) ((ω k).fst.ofLp i - (ω (k + 1)).fst.ofLp i) := by
      rw [← hres_diff]
      abel
    rw [heq]
    abel
  rw [hdual_vec, inner_sub_right] at hdual_raw
  rw [dotProduct_splitMetricMatrix, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  change (∑ i : Fin p,
      ⟪ωRef.fst.ofLp i - (ω (k + 1)).fst.ofLp i,
        Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i)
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

/-- Specialization of `split_step_variational_ineq` to unprojected equality-constraint trajectories
`IsEqSplitPDPALMTraj` on `eqDualCone m`. -/
theorem splitEq_step_variational_ineq {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m} (hω : IsEqSplitPDPALMTraj θ X A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet X (eqDualCone m),
        dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp
            ((splitMetricMatrix A Q β).mulVec
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp) ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b (ω (k + 1))⟫_ℝ :=
  split_step_variational_ineq hθ hβ hQ
    ((isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) k

/-- Three-point variational inequality for any trajectory `ω` of the `Λ`-projected multi-block
splitting penalty dual-primal ALM. -/
theorem split_three_point_ineq {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X Λ ∧
      ∀ ωRef ∈ multiOmegaSet X Λ,
        (1 / 2) *
            (quadForm (splitMetricMatrix A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp -
              quadForm (splitMetricMatrix A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp) +
          (1 / 2) *
            quadForm (splitMetricMatrix A Q β)
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b ωRef⟫_ℝ := by
  obtain ⟨hmem, hvi⟩ := split_step_variational_ineq hθ hβ hQ hω k
  have hH_symm : (splitMetricMatrix A Q β).IsSymm :=
    isSymm_splitMetricMatrix A β fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hQ i).isHermitian
  refine ⟨hmem, fun ωRef hωRef ↦ ?_⟩
  have hstep := hvi ωRef hωRef
  rw [inner_multiSaddleOperator_eq A b ωRef (ω (k + 1))] at hstep
  have hpol := quadForm_polarization_three hH_symm
    (multiPrimalDualEquiv p d m ωRef).ofLp
    (multiPrimalDualEquiv p d m (ω k)).ofLp
    (multiPrimalDualEquiv p d m (ω (k + 1))).ofLp
  have hsub1 : (multiPrimalDualEquiv p d m ωRef).ofLp -
      (multiPrimalDualEquiv p d m (ω (k + 1))).ofLp =
      (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp := by
    rw [map_sub]
    rfl
  have hsub2 : (multiPrimalDualEquiv p d m ωRef).ofLp -
      (multiPrimalDualEquiv p d m (ω k)).ofLp =
      (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp := by
    rw [map_sub]
    rfl
  have hsub3 : (multiPrimalDualEquiv p d m (ω k)).ofLp -
      (multiPrimalDualEquiv p d m (ω (k + 1))).ofLp =
      (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp := by
    rw [map_sub]
    rfl
  rw [hsub1, hsub2, hsub3] at hpol
  linarith

/-- Specialization of `split_three_point_ineq` to unprojected equality-constraint trajectories
`IsEqSplitPDPALMTraj` on `eqDualCone m`. -/
theorem splitEq_three_point_ineq {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m} (hω : IsEqSplitPDPALMTraj θ X A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ multiOmegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet X (eqDualCone m),
        (1 / 2) *
            (quadForm (splitMetricMatrix A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω (k + 1))).ofLp -
              quadForm (splitMetricMatrix A Q β)
                (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp) +
          (1 / 2) *
            quadForm (splitMetricMatrix A Q β)
              (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp ≤
          multiObj θ ωRef.fst - multiObj θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), multiSaddleOperator A b ωRef⟫_ℝ :=
  split_three_point_ineq hθ hβ hQ
    ((isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) k

/-- Strict `H`-weighted Fejér contraction inequality for the `Λ`-projected multi-block splitting
penalty dual-primal ALM. -/
theorem split_fejer_contraction {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω)
    {ωStar : MultiPrimalDual p d m} (hωStar : ωStar ∈ multiViSolutionSet θ X Λ A b) (k : ℕ) :
    quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω (k + 1) - ωStar)).ofLp ≤
      quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω k - ωStar)).ofLp -
        quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp := by
  obtain ⟨hStar_mem, hStar_vi⟩ := mem_multiViSolutionSet_iff.mp hωStar
  obtain ⟨hk_mem, h3pt⟩ := split_three_point_ineq hθ hβ hQ hω k
  have hineq := h3pt ωStar hStar_mem
  have hopt := hStar_vi (ω (k + 1)) hk_mem
  have hneg_inner : ⟪ωStar - ω (k + 1), multiSaddleOperator A b ωStar⟫_ℝ =
      -⟪ω (k + 1) - ωStar, multiSaddleOperator A b ωStar⟫_ℝ := by
    rw [← neg_sub (ω (k + 1)) ωStar, inner_neg_left]
  have hrev1 :
      quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ωStar - ω (k + 1))).ofLp =
        quadForm (splitMetricMatrix A Q β)
          (multiPrimalDualEquiv p d m (ω (k + 1) - ωStar)).ofLp := by
    rw [← neg_sub (ω (k + 1)) ωStar, map_neg]
    exact quadForm_neg _ _
  have hrev2 :
      quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ωStar - ω k)).ofLp =
        quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω k - ωStar)).ofLp := by
    rw [← neg_sub (ω k) ωStar, map_neg]
    exact quadForm_neg _ _
  rw [hneg_inner, hrev1, hrev2] at hineq
  linarith

/-- Specialization of `split_fejer_contraction` to unprojected equality-constraint trajectories
`IsEqSplitPDPALMTraj` on `eqDualCone m`. -/
theorem splitEq_fejer_contraction {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m} (hω : IsEqSplitPDPALMTraj θ X A b Q β ω)
    {ωStar : MultiPrimalDual p d m}
    (hωStar : ωStar ∈ multiViSolutionSet θ X (eqDualCone m) A b) (k : ℕ) :
    quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω (k + 1) - ωStar)).ofLp ≤
      quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω k - ωStar)).ofLp -
        quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp :=
  split_fejer_contraction hθ hβ hQ
    ((isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of any `IsSplitPDPALMTraj` trajectory with respect to
`multiViSolutionSet θ X Λ A b`. -/
theorem split_isMetricQuasiFejer {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) :
    IsMetricQuasiFejer (splitMetricMatrix A Q β)
      (multiPrimalDualEquiv p d m '' multiViSolutionSet θ X Λ A b)
      (fun k ↦ multiPrimalDualEquiv p d m (ω k)) := by
  refine isMetricQuasiFejer_of_contraction (posDef_splitMetricMatrix A hβ hQ).posSemidef ?_
  rintro _ ⟨ωStar, hωStar, rfl⟩ k
  simp only [← map_sub]
  exact split_fejer_contraction hθ hβ (fun i ↦ (hQ i).posSemidef) hω hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of any unprojected equality-constraint trajectory
`IsEqSplitPDPALMTraj` with respect to `multiViSolutionSet θ X (eqDualCone m) A b`. -/
theorem splitEq_isMetricQuasiFejer {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    {ω : ℕ → MultiPrimalDual p d m} (hω : IsEqSplitPDPALMTraj θ X A b Q β ω) :
    IsMetricQuasiFejer (splitMetricMatrix A Q β)
      (multiPrimalDualEquiv p d m '' multiViSolutionSet θ X (eqDualCone m) A b)
      (fun k ↦ multiPrimalDualEquiv p d m (ω k)) :=
  split_isMetricQuasiFejer hθ hβ hQ
    ((isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω)

private lemma lowerSemicontinuousOn_multiObj {p : ℕ} {d : Fin p → ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i)) :
    LowerSemicontinuousOn (multiObj θ) (multiPrimalSet X) := by
  refine lowerSemicontinuousOn_sum (s := multiPrimalSet X) (a := Finset.univ) fun i _ ↦ ?_
  have hcont : ContinuousOn (fun y : MultiPrimal p d ↦ y.ofLp i) (multiPrimalSet X) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).continuousOn
  have hmaps : Set.MapsTo (fun y : MultiPrimal p d ↦ y.ofLp i) (multiPrimalSet X) (X i) :=
    fun _ hy ↦ hy i
  exact (hθ_lsc i).comp hcont hmaps

/-- Global iterate convergence of any `IsSplitPDPALMTraj` trajectory of the `Λ`-projected
multi-block splitting penalty dual-primal ALM to a saddle point
`ωBar ∈ multiViSolutionSet θ X Λ A b`. -/
theorem split_tendsto_multiViSolutionSet {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    (hXcl : ∀ i, IsClosed (X i)) (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (hsol : (multiViSolutionSet θ X Λ A b).Nonempty)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) :
    ∃ ωBar ∈ multiViSolutionSet θ X Λ A b, Tendsto ω atTop (𝓝 ωBar) := by
  let M := splitMetricMatrix A Q β
  have hM : M.PosDef := posDef_splitMetricMatrix A hβ hQ
  let U : Set (EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m)) :=
    multiPrimalDualEquiv p d m '' multiViSolutionSet θ X Λ A b
  let u : ℕ → EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) :=
    fun k ↦ multiPrimalDualEquiv p d m (ω k)
  have hU : U.Nonempty := hsol.image _
  have hcontr : ∀ z ∈ U, ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤
      quadForm M (u k - z).ofLp - quadForm M (u k - u (k + 1)).ofLp := by
    rintro _ ⟨ωStar, hωStar, rfl⟩ k
    simp only [u, ← map_sub]
    exact split_fejer_contraction hθ hβ (fun i ↦ (hQ i).posSemidef) hω hωStar k
  obtain ⟨-, -, -, hdiff_zero, hlim_of_subseq⟩ := tendsto_of_metric_fejer_contraction hM hU hcontr
  have hobj_lsc := lowerSemicontinuousOn_multiObj hθ_lsc
  obtain ⟨uLim, ⟨ωLim, hωLim, rfl⟩, huLim⟩ := hlim_of_subseq fun uBar φ hφ hsub ↦ by
    let ωBar : MultiPrimalDual p d m := (multiPrimalDualEquiv p d m).symm uBar
    have huBar_eq : multiPrimalDualEquiv p d m ωBar = uBar :=
      (multiPrimalDualEquiv p d m).apply_symm_apply uBar
    have hsub_ω : Tendsto (fun j ↦ ω (φ j + 1)) atTop (𝓝 ωBar) := by
      have h := ((multiPrimalDualEquiv p d m).symm.continuous.tendsto uBar).comp hsub
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, u] using h
    have hmem_each : ∀ j : ℕ, ω (φ j + 1) ∈ multiOmegaSet X Λ :=
      fun j ↦ (split_step_variational_ineq hθ hβ (fun i ↦ (hQ i).posSemidef) hω (φ j)).1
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
      have hsub_fst_X : Tendsto (fun j ↦ (ω (φ j + 1)).fst) atTop (𝓝[multiPrimalSet X] ωBar.fst) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsub_fst, Eventually.of_forall fun j ↦ (hmem_each j).1⟩
      have hev_lsc : ∀ᶠ j in atTop,
          multiObj θ ωBar.fst - δ / 3 < multiObj θ (ω (φ j + 1)).fst :=
        hsub_fst_X.eventually
          (hobj_lsc ωBar.fst hωBar_mem.1 (multiObj θ ωBar.fst - δ / 3) (by linarith))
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
          have hcomp := (LM.continuous.tendsto 0).comp hstep_sub
          simpa only [Function.comp_def, map_zero] using hcomp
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
      have hstep_j := (split_step_variational_ineq hθ hβ (fun i ↦ (hQ i).posSemidef)
        hω (φ j)).2 ωRef hωRef
      have hdot_eq : dotProduct (multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1))).ofLp
          (M.mulVec (multiPrimalDualEquiv p d m (ω (φ j) - ω (φ j + 1))).ofLp) =
          ⟪multiPrimalDualEquiv p d m (ωRef - ω (φ j + 1)), LM (u (φ j) - u (φ j + 1))⟫_ℝ := by
        have hu_sub : multiPrimalDualEquiv p d m (ω (φ j) - ω (φ j + 1)) =
            u (φ j) - u (φ j + 1) :=
          map_sub _ _ _
        rw [hu_sub, ← inner_toEuclideanLin_right]
        rfl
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

/-- Specialization of `split_tendsto_multiViSolutionSet` to unprojected equality-constraint
trajectories `IsEqSplitPDPALMTraj` on `eqDualCone m`. -/
theorem splitEq_tendsto_multiViSolutionSet {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    (hXcl : ∀ i, IsClosed (X i)) (hθ : ∀ i, ConvexOn ℝ (X i) (θ i))
    (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (hsol : (multiViSolutionSet θ X (eqDualCone m) A b).Nonempty)
    {ω : ℕ → MultiPrimalDual p d m} (hω : IsEqSplitPDPALMTraj θ X A b Q β ω) :
    ∃ ωBar ∈ multiViSolutionSet θ X (eqDualCone m) A b, Tendsto ω atTop (𝓝 ωBar) :=
  split_tendsto_multiViSolutionSet hXcl (eqDualCone_nonempty m) (isClosed_eqDualCone m)
    (convex_eqDualCone m) hθ hθ_lsc hβ hQ hsol
    ((isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω)

/-- Global iterate convergence of the concrete `splitIter` sequence on a general closed convex dual
cone `Λ`. -/
theorem splitIter_tendsto_multiViSolutionSet {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (hsol : (multiViSolutionSet θ X Λ A b).Nonempty) (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X Λ A b,
      Tendsto (splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀)
        atTop (𝓝 ωBar) :=
  split_tendsto_multiViSolutionSet hXcl hΛne hΛcl hΛcv hθ hθ_lsc hβ hQ hsol
    (isSplitPDPALMTraj_splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀)

/-- Global convergence and primal optimality of `splitIter` specialized to linear equality
constraints `Λ = eqDualCone m`. -/
theorem splitIter_eqDualCone_tendsto_multiViSolutionSet {p : ℕ} [NeZero p] {d : Fin p → ℕ}
    {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (hsol : (multiViSolutionSet θ X (eqDualCone m) A b).Nonempty)
    (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X (eqDualCone m) A b,
      (ωBar.fst ∈ multiEqFeasibleSet X A b ∧
        IsMinOn (multiObj θ) (multiEqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (splitIter X hXne hXcl (eqDualCone m) (eqDualCone_nonempty m)
        (isClosed_eqDualCone m) (convex_eqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ ω₀)
        atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := splitIter_tendsto_multiViSolutionSet X hXne hXcl (eqDualCone m)
    (eqDualCone_nonempty m) (isClosed_eqDualCone m) (convex_eqDualCone m) θ hθ hθ_lsc
    A b Q β hβ hQ hsol ω₀
  exact ⟨ωBar, hωBar,
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωBar).eqFeasible_and_isMinOn, hlim⟩

/-- Global convergence, complementary slackness, and primal optimality of `splitIter` specialized
to linear inequality constraints `Λ = ineqDualCone m`. -/
theorem splitIter_ineqDualCone_tendsto_multiViSolutionSet {p : ℕ} [NeZero p] {d : Fin p → ℕ}
    {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (hsol : (multiViSolutionSet θ X (ineqDualCone m) A b).Nonempty)
    (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X (ineqDualCone m) A b,
      (ωBar.fst ∈ multiIneqFeasibleSet X A b ∧
        ⟪ωBar.snd, multiResidual A b ωBar.fst⟫_ℝ = 0 ∧
        IsMinOn (multiObj θ) (multiIneqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (splitIter X hXne hXcl (ineqDualCone m) (ineqDualCone_nonempty m)
        (isClosed_ineqDualCone m) (convex_ineqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ ω₀)
        atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := splitIter_tendsto_multiViSolutionSet X hXne hXcl (ineqDualCone m)
    (ineqDualCone_nonempty m) (isClosed_ineqDualCone m) (convex_ineqDualCone m) θ hθ hθ_lsc
    A b Q β hβ hQ hsol ω₀
  exact ⟨ωBar, hωBar,
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωBar).ineqFeasible_and_isMinOn, hlim⟩

/-- Global convergence and primal optimality of the concrete unprojected equality-constraint
iterate sequence `splitEqIter`. -/
theorem splitEqIter_tendsto_multiViSolutionSet {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (hsol : (multiViSolutionSet θ X (eqDualCone m) A b).Nonempty)
    (ω₀ : MultiPrimalDual p d m) :
    ∃ ωBar ∈ multiViSolutionSet θ X (eqDualCone m) A b,
      (ωBar.fst ∈ multiEqFeasibleSet X A b ∧
        IsMinOn (multiObj θ) (multiEqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀) atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := splitEq_tendsto_multiViSolutionSet hXcl hθ hθ_lsc hβ hQ hsol
    (isEqSplitPDPALMTraj_splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀)
  exact ⟨ωBar, hωBar,
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωBar).eqFeasible_and_isMinOn, hlim⟩

private lemma splitMetricMatrix_posSemidef {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef) :
    (splitMetricMatrix A Q β).PosSemidef := by
  have hH_symm : (splitMetricMatrix A Q β).IsSymm :=
    isSymm_splitMetricMatrix A β fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hQ i).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hH_symm) fun v ↦ ?_
  let u : EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) := WithLp.toLp 2 v
  let ωv : MultiPrimalDual p d m := (multiPrimalDualEquiv p d m).symm u
  have hωv_ofLp : (multiPrimalDualEquiv p d m ωv).ofLp = v := by simp [ωv, u]
  have hstar : star v = v := rfl
  rw [hstar, ← hωv_ofLp, ← quadForm_def, quadForm_splitMetricMatrix A Q hβ ωv]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ quadForm_nonneg_of_posSemidef (hQ i) _)

private lemma split_ergodic_sum_expand {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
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

private lemma split_ergodic_step_bound {qNext qCur qStep fRef fNext ip : ℝ}
    (hq : 0 ≤ (1 / 2) * qStep)
    (h3 : (1 / 2) * (qNext - qCur) + (1 / 2) * qStep ≤ fRef - fNext + -ip) :
    fNext - fRef + ip ≤ (1 / 2) * qCur - (1 / 2) * qNext := by
  linarith

private lemma split_ergodic_finish {S fRef ip q0 fErg N : ℝ} (hN : 0 < N)
    (hsum : S - N * fRef + N * ip ≤ (1 / 2) * q0)
    (hjensen : fErg ≤ N⁻¹ * S) :
    fErg - fRef + ip ≤ (1 / (2 * N)) * q0 := by
  have hne : N ≠ 0 := hN.ne'
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
  have hlhs : N⁻¹ * (S - N * fRef + N * ip) = N⁻¹ * S - fRef + ip := by field_simp [hne]
  have hrhs : N⁻¹ * ((1 / 2) * q0) = (1 / (2 * N)) * q0 := by field_simp [hne]
  rw [hlhs, hrhs] at hmul
  linarith

/-- Worst-case $O(1/t)$ ergodic variational convergence rate for the `Λ`-projected multi-block
splitting penalty dual-primal ALM on `ADMM.ergodicAvg ω (t + 1)`. -/
theorem split_ergodic_rate {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m}
    (hω : IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) (t : ℕ) :
    ADMM.ergodicAvg ω (t + 1) ∈ multiOmegaSet X Λ ∧
      ∀ ωRef ∈ multiOmegaSet X Λ,
        multiObj θ (ADMM.ergodicAvg ω (t + 1)).fst - multiObj θ ωRef.fst +
          ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ωRef - ω 0)).ofLp := by
  have hN_pos : 0 < t + 1 := Nat.succ_pos t
  have hcast_pos : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hw_nn : ∀ k ∈ Finset.range (t + 1), 0 ≤ ((t + 1 : ℕ) : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hcast_pos.le
  have hw_sum : ∑ _k ∈ Finset.range (t + 1), ((t + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hcast_pos.ne']
  have hmem_each : ∀ k : ℕ, ω (k + 1) ∈ multiOmegaSet X Λ :=
    fun k ↦ (split_three_point_ineq hθ hβ hQ hω k).1
  have hΩ_conv : Convex ℝ (multiOmegaSet X Λ) :=
    convex_multiOmegaSet (fun i ↦ (hθ i).1) hΛcv
  have herg_mem : ADMM.ergodicAvg ω (t + 1) ∈ multiOmegaSet X Λ := by
    rw [ADMM.ergodicAvg_def, Finset.smul_sum]
    exact hΩ_conv.sum_mem hw_nn hw_sum fun k _ ↦ hmem_each k
  refine ⟨herg_mem, fun ωRef hωRef ↦ ?_⟩
  have hH_psd : (splitMetricMatrix A Q β).PosSemidef := splitMetricMatrix_posSemidef A hβ hQ
  let dSeq : ℕ → ℝ := fun k ↦
    (1 / 2) * quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ωRef - ω k)).ofLp
  have hstep_le : ∀ k : ℕ,
      multiObj θ (ω (k + 1)).fst - multiObj θ ωRef.fst +
        ⟪ω (k + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ ≤ dSeq k - dSeq (k + 1) := by
    intro k
    have h3pt := (split_three_point_ineq hθ hβ hQ hω k).2 ωRef hωRef
    have hnn : 0 ≤ (1 / 2) *
        quadForm (splitMetricMatrix A Q β)
          (multiPrimalDualEquiv p d m (ω k - ω (k + 1))).ofLp :=
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posSemidef hH_psd _)
    have hneg_in : ⟪ωRef - ω (k + 1), multiSaddleOperator A b ωRef⟫_ℝ =
        -⟪ω (k + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ := by
      rw [← neg_sub (ω (k + 1)) ωRef, inner_neg_left]
    rw [hneg_in] at h3pt
    exact split_ergodic_step_bound hnn h3pt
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
  rw [split_ergodic_sum_expand] at hsum_le
  have hres := split_ergodic_finish hcast_pos hsum_le hjensen
  rwa [Nat.cast_succ t] at hres

/-- Specialization of `split_ergodic_rate` to unprojected equality-constraint trajectories
`IsEqSplitPDPALMTraj` on `eqDualCone m`. -/
theorem splitEq_ergodic_rate {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosSemidef)
    {ω : ℕ → MultiPrimalDual p d m} (hω : IsEqSplitPDPALMTraj θ X A b Q β ω) (t : ℕ) :
    ADMM.ergodicAvg ω (t + 1) ∈ multiOmegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet X (eqDualCone m),
        multiObj θ (ADMM.ergodicAvg ω (t + 1)).fst - multiObj θ ωRef.fst +
          ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, multiSaddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m (ωRef - ω 0)).ofLp :=
  split_ergodic_rate hθ hβ hQ
    ((isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) t

end Convergence

/-! ### 2. Counterexample for the Literal Printed Dual Step Size -/

section Counterexamples

private noncomputable def litCounterStep : MultiPrimalDual 2 (fun _ ↦ 1) 1 →
    MultiPrimalDual 2 (fun _ ↦ 1) 1 := fun ω ↦
  let x0 : ℝ := (ω.fst.ofLp 0).ofLp 0
  let x1 : ℝ := (ω.fst.ofLp 1).ofLp 0
  let l : ℝ := ω.snd.ofLp 0
  let lNext : ℝ := l - 2 * (x0 + x1)
  let dx : ℝ := (2 * lNext - l) / 2
  mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦
      if i = 0 then (x0 + dx) else (x1 + dx))
    (WithLp.toLp 2 fun _ ↦ lNext)

private noncomputable def litCounterSeq (ω₀ : MultiPrimalDual 2 (fun _ ↦ 1) 1) :
    ℕ → MultiPrimalDual 2 (fun _ ↦ 1) 1
  | 0 => ω₀
  | k + 1 => litCounterStep (litCounterSeq ω₀ k)

private lemma litCounterSeq_recurrence (ω₀ : MultiPrimalDual 2 (fun _ ↦ 1) 1) (k : ℕ) :
    ((litCounterSeq ω₀ (k + 1)).snd.ofLp 0 =
        (litCounterSeq ω₀ k).snd.ofLp 0 -
          2 * (((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
            ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0)) ∧
      (((litCounterSeq ω₀ (k + 1)).fst.ofLp 0).ofLp 0 +
          ((litCounterSeq ω₀ (k + 1)).fst.ofLp 1).ofLp 0 =
        -3 * (((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
            ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0) +
          (litCounterSeq ω₀ k).snd.ofLp 0) := by
  have hl : (litCounterSeq ω₀ (k + 1)).snd.ofLp 0 =
      (litCounterSeq ω₀ k).snd.ofLp 0 -
        2 * (((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
          ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0) := by
    simp [litCounterSeq, litCounterStep]
  have hs : ((litCounterSeq ω₀ (k + 1)).fst.ofLp 0).ofLp 0 +
        ((litCounterSeq ω₀ (k + 1)).fst.ofLp 1).ofLp 0 =
      -3 * (((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
          ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0) +
        (litCounterSeq ω₀ k).snd.ofLp 0 := by
    simp only [litCounterSeq, litCounterStep, fst_mkMultiPrimalDual, WithLp.ofLp_toLp]
    norm_num
    ring
  exact ⟨hl, hs⟩

private lemma litCounterSeq_growth (k : ℕ) :
    let ω₀ : MultiPrimalDual 2 (fun _ ↦ 1) 1 :=
      mkMultiPrimalDual (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)) 0
    let s : ℝ := ((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
      ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0
    let l : ℝ := (litCounterSeq ω₀ k).snd.ofLp 0
    (k % 2 = 0 → 2 * (2 : ℝ) ^ k ≤ s ∧ 0 ≤ l ∧ l ≤ s) ∧
      (k % 2 = 1 → s ≤ -(2 * (2 : ℝ) ^ k) ∧ s ≤ l ∧ l ≤ 0) := by
  intro ω₀
  induction k with
  | zero =>
    dsimp only
    have hs0 : ((litCounterSeq ω₀ 0).fst.ofLp 0).ofLp 0 +
        ((litCounterSeq ω₀ 0).fst.ofLp 1).ofLp 0 = 2 := by
      simp [litCounterSeq, ω₀]
      norm_num
    have hl0 : (litCounterSeq ω₀ 0).snd.ofLp 0 = 0 := by simp [litCounterSeq, ω₀]
    rw [hs0, hl0]
    exact ⟨fun _ ↦ by norm_num, fun h ↦ by omega⟩
  | succ k ih =>
    dsimp only at ih ⊢
    set sk : ℝ := ((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
      ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0
    set lk : ℝ := (litCounterSeq ω₀ k).snd.ofLp 0
    set sk1 : ℝ := ((litCounterSeq ω₀ (k + 1)).fst.ofLp 0).ofLp 0 +
      ((litCounterSeq ω₀ (k + 1)).fst.ofLp 1).ofLp 0
    set lk1 : ℝ := (litCounterSeq ω₀ (k + 1)).snd.ofLp 0
    set pk : ℝ := (2 : ℝ) ^ k
    have hrec := litCounterSeq_recurrence ω₀ k
    have hl_rec : lk1 = lk - 2 * sk := hrec.1
    have hs_rec : sk1 = -3 * sk + lk := hrec.2
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * pk := by
      dsimp only [pk]
      ring
    have hpk : 0 ≤ pk := by
      dsimp only [pk]
      positivity
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · obtain ⟨hsk, hlk0, hlks⟩ := ih.1 hk0
      refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      rw [hpow]
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨hsk, hslk, hlk0⟩ := ih.2 hk1
      refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      rw [hpow]
      exact ⟨by linarith, by linarith, by linarith⟩

private lemma litCounterSeq_not_isBounded :
    let ω₀ : MultiPrimalDual 2 (fun _ ↦ 1) 1 :=
      mkMultiPrimalDual (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)) 0
    ¬ Bornology.IsBounded (Set.range (litCounterSeq ω₀)) := by
  intro ω₀ hbdd
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  have hpow : ∀ k : ℕ, 2 * (2 : ℝ) ^ k ≤ 2 * C := by
    intro k
    have habs : 2 * (2 : ℝ) ^ k ≤
        |((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0 +
          ((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0| := by
      have hg := litCounterSeq_growth k
      dsimp only at hg
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨hge, -, -⟩ := hg.1 hk0
        have hpos : 0 ≤ 2 * (2 : ℝ) ^ k := by positivity
        rw [abs_of_nonneg (by linarith)]
        exact hge
      · obtain ⟨hle, -, -⟩ := hg.2 hk1
        have hpos : 0 ≤ 2 * (2 : ℝ) ^ k := by positivity
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hfst_le : ‖(litCounterSeq ω₀ k).fst‖ ≤ ‖litCounterSeq ω₀ k‖ := by
      have hsq : ‖(litCounterSeq ω₀ k).fst‖ ^ 2 ≤ ‖litCounterSeq ω₀ k‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(litCounterSeq ω₀ k).snd‖]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    have h0 : |((litCounterSeq ω₀ k).fst.ofLp 0).ofLp 0| ≤
        ‖litCounterSeq ω₀ k‖ :=
      (PiLp.norm_apply_le _ (0 : Fin 1)).trans
        ((PiLp.norm_apply_le (litCounterSeq ω₀ k).fst (0 : Fin 2)).trans hfst_le)
    have h1 : |((litCounterSeq ω₀ k).fst.ofLp 1).ofLp 0| ≤
        ‖litCounterSeq ω₀ k‖ :=
      (PiLp.norm_apply_le _ (0 : Fin 1)).trans
        ((PiLp.norm_apply_le (litCounterSeq ω₀ k).fst (1 : Fin 2)).trans hfst_le)
    exact (habs.trans ((abs_add_le _ _).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (hC _ (mem_range_self k)) (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    have hnat : ∀ n : ℕ, n ≤ 2 ^ n := fun n ↦ Nat.le_of_lt n.lt_two_pow_self
    exact_mod_cast hnat N
  linarith [hpow N, le_max_left C 0]

private lemma posDef_one_split (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun hu0 ↦ hx (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp) hu0)
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  rw [hstar, hux, ← quadForm_def, quadForm_one_ofLp]
  exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)

/-- Concrete `p = 2` equality-constrained counterexample on genuine Euclidean carriers satisfying
all standing assumptions (`0 ∈ multiViSolutionSet`, `Q i = 1`, `β i = 1`) showing that the literal
printed dual step size `splitLiteralStepSize β = 2` violates the step variational inequality at
`k = 0` and produces an exponentially diverging trajectory. -/
theorem erratum_literal_split_counterexample :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Set (EuclideanSpace ℝ (Fin (d i))) := fun _ ↦ Set.univ
    let θ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ _ ↦ 0
    let A : ∀ i : Fin 2, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let Q : ∀ i : Fin 2, Matrix (Fin (d i)) (Fin (d i)) ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let ω₀ : MultiPrimalDual 2 d 1 :=
      mkMultiPrimalDual (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)) 0
    ∃ ωLit : ℕ → MultiPrimalDual 2 d 1,
      ωLit 0 = ω₀ ∧
      (∀ i : Fin 2, 0 < β i ∧ (Q i).PosDef) ∧
      (0 : MultiPrimalDual 2 d 1) ∈ multiViSolutionSet θ X (eqDualCone 1) A b ∧
      IsLiteralSplitPDPALMTraj θ X A b Q β ωLit ∧
      (¬ ∀ ωRef ∈ multiOmegaSet X (eqDualCone 1),
        dotProduct (multiPrimalDualEquiv 2 d 1 (ωRef - ωLit 1)).ofLp
            ((splitMetricMatrix A Q β).mulVec
              (multiPrimalDualEquiv 2 d 1 (ωLit 0 - ωLit 1)).ofLp) ≤
          multiObj θ ωRef.fst - multiObj θ (ωLit 1).fst +
            ⟪ωRef - ωLit 1, multiSaddleOperator A b (ωLit 1)⟫_ℝ) ∧
      ¬ Bornology.IsBounded (Set.range ωLit) ∧
      ¬ ∃ ωBar : MultiPrimalDual 2 d 1, Tendsto ωLit atTop (𝓝 ωBar) := by
  intro d X θ A b Q β ω₀
  refine ⟨litCounterSeq ω₀, rfl, fun i ↦ ⟨zero_lt_one, posDef_one_split (d i)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_multiViSolutionSet_iff]
    refine ⟨⟨fun _ ↦ trivial, mem_eqDualCone _⟩, fun ω _ ↦ ?_⟩
    have h0fst : (0 : MultiPrimalDual 2 d 1).fst = 0 := rfl
    have h0snd : (0 : MultiPrimalDual 2 d 1).snd = 0 := rfl
    have hS0 : multiSaddleOperator A b (0 : MultiPrimalDual 2 d 1) = 0 := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · apply WithLp.ofLp_injective 2
        ext i r
        simp [h0snd]
      · simp [multiResidual_def, h0fst, b]
    rw [hS0, inner_zero_right, add_zero]
    simp [θ, multiObj_def]
  · intro k
    have hlam_eq : (litCounterSeq ω₀ (k + 1)).snd =
        splitLiteralDualUpdate A b β (litCounterSeq ω₀ k).snd (litCounterSeq ω₀ k).fst := by
      ext j
      fin_cases j
      simp only [litCounterSeq, litCounterStep, splitLiteralDualUpdate_def,
        splitLiteralStepSize_def, multiResidual_def, snd_mkMultiPrimalDual, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.toLpLin_apply, one_mulVec, b, sub_zero, WithLp.ofLp_toLp, A]
      norm_num
    refine ⟨hlam_eq, fun i ↦ ⟨trivial, fun xi _ ↦ ?_⟩⟩
    have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
        splitPrimalObj (θ i) (A i) b (Q i) (β i) ((litCounterSeq ω₀ k).fst.ofLp i)
          (litCounterSeq ω₀ k).snd (litCounterSeq ω₀ (k + 1)).snd z =
        (z.ofLp 0 - ((litCounterSeq ω₀ (k + 1)).fst.ofLp i).ofLp 0) ^ 2 +
          (((litCounterSeq ω₀ k).fst.ofLp i).ofLp 0 ^ 2 -
            ((litCounterSeq ω₀ (k + 1)).fst.ofLp i).ofLp 0 ^ 2) := by
      intro z
      rw [splitPrimalObj_def, EuclideanSpace.norm_sq_eq]
      simp only [θ, A, b, Q, β, Matrix.toLpLin_apply, one_mulVec, sub_zero, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_toLp]
      rw [quadForm_one_ofLp, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      fin_cases i <;>
      · simp only [litCounterSeq, litCounterStep, fst_mkMultiPrimalDual, snd_mkMultiPrimalDual,
          WithLp.ofLp_toLp]
        norm_num
        ring
    change splitPrimalObj (θ i) (A i) b (Q i) (β i) ((litCounterSeq ω₀ k).fst.ofLp i)
        (litCounterSeq ω₀ k).snd (litCounterSeq ω₀ (k + 1)).snd
        ((litCounterSeq ω₀ (k + 1)).fst.ofLp i) ≤
      splitPrimalObj (θ i) (A i) b (Q i) (β i) ((litCounterSeq ω₀ k).fst.ofLp i)
        (litCounterSeq ω₀ k).snd (litCounterSeq ω₀ (k + 1)).snd xi
    rw [hobj_eq, hobj_eq]
    have hsq : 0 ≤ (xi.ofLp 0 - ((litCounterSeq ω₀ (k + 1)).fst.ofLp i).ofLp 0) ^ 2 := sq_nonneg _
    rw [sub_self, zero_pow (by norm_num)]
    linarith
  · intro hvi
    let ωRef : MultiPrimalDual 2 d 1 :=
      mkMultiPrimalDual 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    have hmem : ωRef ∈ multiOmegaSet X (eqDualCone 1) := ⟨fun _ ↦ trivial, mem_eqDualCone _⟩
    have hineq := hvi ωRef hmem
    have hω1 : litCounterSeq ω₀ 1 =
        mkMultiPrimalDual (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (-3 : ℝ))
          (WithLp.toLp 2 fun _ ↦ (-4 : ℝ)) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · apply WithLp.ofLp_injective 2
        ext i r
        fin_cases i <;> fin_cases r <;>
        · simp [litCounterSeq, litCounterStep, ω₀]
          norm_num
      · ext j
        fin_cases j
        simp [litCounterSeq, litCounterStep, ω₀]
        norm_num
    have hω0 : litCounterSeq ω₀ 0 = ω₀ := rfl
    rw [dotProduct_splitMetricMatrix, WithLp.prod_inner_apply, PiLp.inner_apply,
      PiLp.inner_apply, hω1, hω0] at hineq
    have hF1 : multiSaddleOperator A b
        (mkMultiPrimalDual (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-3 : ℝ))
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (-4 : ℝ))) =
        mkMultiPrimalDual (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ))
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (-6 : ℝ)) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · apply WithLp.ofLp_injective 2
        ext i r; simp [A]
      · ext j; simp [multiResidual_def, A, b]; norm_num
    rw [hF1] at hineq
    refine absurd hineq ?_
    simp [ω₀, ωRef, θ, multiObj_def, A, Q, β, PiLp.inner_apply]
    norm_num
  · exact litCounterSeq_not_isBounded
  · rintro ⟨ωBar, hlim⟩
    exact litCounterSeq_not_isBounded (Metric.isBounded_range_of_tendsto _ hlim)

end Counterexamples

end Papers.arxiv_2305_03922
