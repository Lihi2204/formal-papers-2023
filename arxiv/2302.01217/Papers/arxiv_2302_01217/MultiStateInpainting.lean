module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litu Rout, Advait Parulekar, Constantine
   Caramanis, Sanjay Shakkottai, "A Theoretical Justification for Image Inpainting using
   Denoising Diffusion Probabilistic Models", arXiv:2302.01217 (v1),
   https://arxiv.org/abs/2302.01217v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01217.MultiStateReverseSampling

/-!
# Multi-State Inpainting Without Resampling (`arXiv:2302.01217v1`)

This module formalizes Theorem 12 (`thm:inp-d-dim-t-states`) and Appendix A.8
(`subsec:thm-inp-d-dim-t-states`) of Rout, Parulekar, Caramanis, and Shakkottai
(`arXiv:2302.01217v1`):

1. **Multi-State Inpainting Markov Recursion (`multiStateInpaintStep`,
   `multiStateInpaintDownward`, `multiStateInpaintWithoutResampling`)**:
   - At each intermediate state $t \in \{1, \dots, T - 1\}$, combines the aligned reverse drift and
     dispersion on masked coordinates $\mathbf{D}(\mathbf{m})$ with the forward marginal sample on
     known coordinates $\mathbf{D}(\mathbf{1} - \mathbf{m})$, without intermediate resampling.
2. **Exact Pathwise Unrolling (`multiStateInpaintWithoutResampling_eq`)**:
   - Proves the exact decomposition into the attenuated prior term
     $\frac{1}{\sqrt{2}}(\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m}))^{T-1}
     \mathbf{A}\mathbf{A}^T\overleftarrow{\mathbf{x}_T}$, the attenuated observation sum
     $(\sum_{t=1}^{T-1}(1/\sqrt{2})^{t/T}\sqrt{\bar{\alpha}_t}
     (\mathbf{A}\mathbf{A}^T\mathbf{D}(\mathbf{m}))^{t-1})
     \mathbf{A}\mathbf{A}^T\mathbf{D}(\mathbf{1}-\mathbf{m})\overrightarrow{\mathbf{x}_0}$, and
     collective forward and reverse dispersion sums (`multiStateCollectiveFwdDispersion`,
     `multiStateCollectiveRevDispersion`).
3. **Collective Dispersion Covariances and Exact Gaussian Laws (`multiStateCollectiveFwdCov`,
   `multiStateCollectiveRevCov`, `multiStateCollectiveFwdDispersion_law_eq`,
   `multiStateCollectiveRevDispersion_law_eq`, `multiStateInpaintWithoutResampling_law_eq`)**:
   - Constructs the exact positive semidefinite collective covariance matrices
     $\overrightarrow{\bar{\Sigma}}$ and $\overleftarrow{\bar{\Sigma}}$ (including the exact
     schedule cancellation `multiStateCollectiveRevCov_eq` to $\frac{1}{2(T - 1)}$ weights) and
     identifies the pushforward distributions of the collective dispersion terms and the full
     inpainted sample via characteristic functions (`Measure.ext_of_charFun`).
4. **General Multi-State RePaint$^+$ Algorithm (`alg:repaint-inference-general`)**:
   - Defines `multiStateRepaintPlusStep`, `multiStateRepaintPlusPreResample`,
     `multiStateRepaintPlusStage`, `multiStateRepaintPlusDownward`, and
     `multiStateRepaintPlusGeneral` with $R$ inner forward-pushforward resampling rounds at each
     intermediate state $t \in \{2, \dots, T\}$ and final $t = 1$ stage.
   - Proves exact specializations to `multiStateInpaintWithoutResampling` at $R = 1$
     (`multiStateRepaintPlusDownward_resamples_one_final_eq`,
     `multiStateRepaintPlusGeneral_resamples_one_eq`) and to two-state `repaintPlusTwoState` at
     $T = 1$ (`multiStateRepaintPlusGeneral_one_eq_repaintPlusTwoState`) for all $R$.

## Main declarations

* `Papers.arxiv_2302_01217.multiStateInpaintStep`
* `Papers.arxiv_2302_01217.multiStateInpaintDownward`
* `Papers.arxiv_2302_01217.multiStateInpaintWithoutResampling`
* `Papers.arxiv_2302_01217.multiStateCollectiveFwdDispersion`
* `Papers.arxiv_2302_01217.multiStateCollectiveRevDispersion`
* `Papers.arxiv_2302_01217.multiStateInpaintWithoutResampling_eq`
* `Papers.arxiv_2302_01217.multiStateCollectiveFwdCov`
* `Papers.arxiv_2302_01217.multiStateCollectiveRevCov`
* `Papers.arxiv_2302_01217.multiStateCollectiveFwdCov_eq`
* `Papers.arxiv_2302_01217.multiStateCollectiveRevCov_eq`
* `Papers.arxiv_2302_01217.multiStateCollectiveFwdDispersion_law_eq`
* `Papers.arxiv_2302_01217.multiStateCollectiveRevDispersion_law_eq`
* `Papers.arxiv_2302_01217.multiStateInpaintSignalMean`
* `Papers.arxiv_2302_01217.multiStateInpaintPriorCov`
* `Papers.arxiv_2302_01217.multiStateInpaintWithoutResampling_law_eq`
* `Papers.arxiv_2302_01217.multiStateInpaintWithoutResampling_nonvacuity`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusStep`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusPreResample`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusStage`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusDownward`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusGeneral`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusDownward_resamples_one_eq`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusDownward_resamples_one_final_eq`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusGeneral_resamples_one_eq`
* `Papers.arxiv_2302_01217.multiStateRepaintPlusGeneral_one_eq_repaintPlusTwoState`

## Source correspondence

* Section 3.1, Algorithm 3 (`alg:repaint-inference-general`):
  `multiStateRepaintPlusStep`, `multiStateRepaintPlusPreResample`, `multiStateRepaintPlusStage`,
  `multiStateRepaintPlusDownward`, `multiStateRepaintPlusGeneral`,
  `multiStateRepaintPlusDownward_resamples_one_eq`,
  `multiStateRepaintPlusDownward_resamples_one_final_eq`,
  `multiStateRepaintPlusGeneral_resamples_one_eq`,
  `multiStateRepaintPlusGeneral_one_eq_repaintPlusTwoState`.
* Section 3.2.4 (`subsec:main-slow-jump`), Theorem 12 (`thm:inp-d-dim-t-states`) & Appendix A.8
  (`subsec:thm-inp-d-dim-t-states`): `multiStateInpaintStep`, `multiStateInpaintDownward`,
  `multiStateInpaintWithoutResampling`, `multiStateCollectiveFwdDispersion`,
  `multiStateCollectiveRevDispersion`, `multiStateInpaintWithoutResampling_eq`,
  `multiStateCollectiveFwdCov`, `multiStateCollectiveRevCov`,
  `multiStateCollectiveFwdCov_eq`, `multiStateCollectiveRevCov_eq`,
  `multiStateCollectiveFwdDispersion_law_eq`, `multiStateCollectiveRevDispersion_law_eq`,
  `multiStateInpaintSignalMean`, `multiStateInpaintPriorCov`,
  `multiStateInpaintWithoutResampling_law_eq`, `multiStateInpaintWithoutResampling_nonvacuity`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2302_01217

section MultiStateInpaintingWithoutResampling

variable {d k : ℕ}

/-- One intermediate inpainting step at state $t$ ($1 \le t \le T - 1$) of the $(T + 1)$-state
reverse Markov process without resampling (Appendix A.8, lines 2920–2930):
$\overleftarrow{\mathbf{x}_t} =
\mathbf{D}(\mathbf{m})(\omega \bar{\nu} \mathbf{A}\mathbf{A}^T \overleftarrow{\mathbf{x}_{t+1}} +
\xi_{t+1} \sqrt{\beta_{t+1}} \overleftarrow{\boldsymbol{\epsilon}_{t+1}}) +
\mathbf{D}(\mathbf{1} - \mathbf{m})(\sqrt{\bar{\alpha}_t}\overrightarrow{\mathbf{x}_0} +
\sqrt{1 - \bar{\alpha}_t}\overrightarrow{\boldsymbol{\epsilon}_t})$. -/
noncomputable def multiStateInpaintStep (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) (T t : ℕ)
    (x0True xNext εFwd εRev : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  inpaintCombine m
    (matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) xNext +
      (multiStateDispersionCoeff β T (t + 1) * Real.sqrt (β (t + 1))) • εRev)
    (forwardMarginalSample β t x0True εFwd)

/-- Downward state recursion $\overleftarrow{\mathbf{x}_{T - n}}$ after $n$ intermediate inpainting
steps from $\overleftarrow{\mathbf{x}_T}$ ($0 \le n \le T - 1$). -/
noncomputable def multiStateInpaintDownward (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) (T : ℕ)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xT
  | n + 1 =>
      multiStateInpaintStep A β m νBar T (T - 1 - n) x0True
        (multiStateInpaintDownward A β m νBar T x0True xT εFwd εRev n)
        (εFwd (T - 1 - n)) (εRev (T - n))

/-- The final output
$\overleftarrow{\mathbf{x}_0} = (\omega_1 \bar{\nu} \mathbf{A}\mathbf{A}^T)
\overleftarrow{\mathbf{x}_1}$ of the $(T + 1)$-state reverse Markov process with inpainting at
every intermediate state $t \in \{1, \dots, T - 1\}$ without resampling. -/
noncomputable def multiStateInpaintWithoutResampling (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) (T : ℕ)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
    (multiStateInpaintDownward A β m νBar T x0True xT εFwd εRev (T - 1))

/-- Explicit collective forward dispersion sum in the $(T + 1)$-state inpainting process without
resampling (Appendix A.8, lines 2968–2995). -/
noncomputable def multiStateCollectiveFwdDispersion (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ)
    (εFwd : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ s ∈ Finset.range (T - 1),
    (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
        Real.sqrt (1 - alphaBar β (s + 1))) •
      matVecMul ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))
        (εFwd (s + 1)))

/-- Explicit collective reverse dispersion sum in the $(T + 1)$-state inpainting process without
resampling (Appendix A.8, lines 2997–3012). -/
noncomputable def multiStateCollectiveRevDispersion (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ)
    (εRev : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ s ∈ Finset.range (T - 1),
    (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
        multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
      matVecMul ((A * Aᵀ * maskDiag m) ^ (s + 1)) (εRev (s + 2)))

private lemma multiStateInpaintDownward_unroll (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) (T : ℕ)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (hn : n ≤ T) :
    let w := multiStateDriftCoeff νBar T * νBar
    let M := maskDiag m * (A * Aᵀ)
    multiStateInpaintDownward A β m νBar T x0True xT εFwd εRev n =
      w ^ n • matVecMul (M ^ n) xT +
        ∑ j ∈ Finset.range n,
          (w ^ j * Real.sqrt (alphaBar β (T - n + j))) •
            matVecMul (M ^ j * maskDiag (complMask m)) x0True +
        ∑ j ∈ Finset.range n,
          (w ^ j * Real.sqrt (1 - alphaBar β (T - n + j))) •
            matVecMul (M ^ j * maskDiag (complMask m)) (εFwd (T - n + j)) +
        ∑ j ∈ Finset.range n,
          (w ^ j * multiStateDispersionCoeff β T (T - n + j + 1) *
              Real.sqrt (β (T - n + j + 1))) •
            matVecMul (M ^ j * maskDiag m) (εRev (T - n + j + 1)) := by
  intro w M
  induction n with
  | zero => simp [multiStateInpaintDownward]
  | succ n ih =>
    have hnLt : n < T := by omega
    have hIdx : ∀ j : ℕ, T - (n + 1) + (j + 1) = T - n + j := by omega
    have hIdx0 : T - 1 - n = T - (n + 1) + 0 := by omega
    have hIdxRev0 : T - n = T - (n + 1) + 0 + 1 := by omega
    have ih' := ih (Nat.le_of_lt hnLt)
    rw [multiStateInpaintDownward, multiStateInpaintStep, inpaintCombine_def,
      forwardMarginalSample_def, ih']
    have hLinM : ∀ v : EuclideanSpace ℝ (Fin d),
        matVecMul (maskDiag m)
          (matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) v) =
        w • matVecMul M v := by
      intro v
      dsimp [w, M]
      rw [smul_matVecMul, matVecMul_smul, matVecMul_mul]
    simp only [matVecMul_add, matVecMul_smul, hLinM, Finset.sum_range_succ']
    have hTerm0 :
        w ^ n • w • matVecMul M (matVecMul (M ^ n) xT) =
          w ^ (n + 1) • matVecMul (M ^ (n + 1)) xT := by
      rw [matVecMul_mul, ← pow_succ', smul_smul, mul_comm (w ^ n) w, ← pow_succ']
    have hSum1 :
        w • matVecMul M
            (∑ j ∈ Finset.range n,
              (w ^ j * Real.sqrt (alphaBar β (T - n + j))) •
                matVecMul (M ^ j * maskDiag (complMask m)) x0True) +
          Real.sqrt (alphaBar β (T - 1 - n)) •
            matVecMul (maskDiag (complMask m)) x0True =
        (∑ k₁ ∈ Finset.range n,
            (w ^ (k₁ + 1) * Real.sqrt (alphaBar β (T - (n + 1) + (k₁ + 1)))) •
              matVecMul (M ^ (k₁ + 1) * maskDiag (complMask m)) x0True) +
          (w ^ 0 * Real.sqrt (alphaBar β (T - (n + 1) + 0))) •
            matVecMul (M ^ 0 * maskDiag (complMask m)) x0True := by
      have hLast1 :
          Real.sqrt (alphaBar β (T - 1 - n)) •
              matVecMul (maskDiag (complMask m)) x0True =
            (w ^ 0 * Real.sqrt (alphaBar β (T - (n + 1) + 0))) •
              matVecMul (M ^ 0 * maskDiag (complMask m)) x0True := by
        rw [pow_zero, pow_zero, one_mul, Matrix.one_mul, hIdx0]
      rw [hLast1]
      congr 1
      have hLin : ∀ s : Finset ℕ,
          w • matVecMul M
            (∑ j ∈ s,
              (w ^ j * Real.sqrt (alphaBar β (T - n + j))) •
                matVecMul (M ^ j * maskDiag (complMask m)) x0True) =
          ∑ j ∈ s,
            (w ^ (j + 1) * Real.sqrt (alphaBar β (T - (n + 1) + (j + 1)))) •
              matVecMul (M ^ (j + 1) * maskDiag (complMask m)) x0True := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons j s hjs ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, matVecMul_add, smul_add, ihs,
            matVecMul_smul, matVecMul_mul, ← Matrix.mul_assoc, ← pow_succ',
            smul_smul, hIdx j, pow_succ']
          ring_nf
      exact hLin (Finset.range n)
    have hSum2 :
        w • matVecMul M
            (∑ j ∈ Finset.range n,
              (w ^ j * Real.sqrt (1 - alphaBar β (T - n + j))) •
                matVecMul (M ^ j * maskDiag (complMask m)) (εFwd (T - n + j))) +
          Real.sqrt (1 - alphaBar β (T - 1 - n)) •
            matVecMul (maskDiag (complMask m)) (εFwd (T - 1 - n)) =
        (∑ k₁ ∈ Finset.range n,
            (w ^ (k₁ + 1) * Real.sqrt (1 - alphaBar β (T - (n + 1) + (k₁ + 1)))) •
              matVecMul (M ^ (k₁ + 1) * maskDiag (complMask m))
                (εFwd (T - (n + 1) + (k₁ + 1)))) +
          (w ^ 0 * Real.sqrt (1 - alphaBar β (T - (n + 1) + 0))) •
            matVecMul (M ^ 0 * maskDiag (complMask m))
              (εFwd (T - (n + 1) + 0)) := by
      have hLast2 :
          Real.sqrt (1 - alphaBar β (T - 1 - n)) •
              matVecMul (maskDiag (complMask m)) (εFwd (T - 1 - n)) =
            (w ^ 0 * Real.sqrt (1 - alphaBar β (T - (n + 1) + 0))) •
              matVecMul (M ^ 0 * maskDiag (complMask m)) (εFwd (T - (n + 1) + 0)) := by
        rw [pow_zero, pow_zero, one_mul, Matrix.one_mul, hIdx0]
      rw [hLast2]
      congr 1
      have hLin : ∀ s : Finset ℕ,
          w • matVecMul M
            (∑ j ∈ s,
              (w ^ j * Real.sqrt (1 - alphaBar β (T - n + j))) •
                matVecMul (M ^ j * maskDiag (complMask m)) (εFwd (T - n + j))) =
          ∑ j ∈ s,
            (w ^ (j + 1) * Real.sqrt (1 - alphaBar β (T - (n + 1) + (j + 1)))) •
              matVecMul (M ^ (j + 1) * maskDiag (complMask m))
                (εFwd (T - (n + 1) + (j + 1))) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons j s hjs ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, matVecMul_add, smul_add, ihs,
            matVecMul_smul, matVecMul_mul, ← Matrix.mul_assoc, ← pow_succ',
            smul_smul, hIdx j, pow_succ']
          ring_nf
      exact hLin (Finset.range n)
    have hSum3 :
        w • matVecMul M
            (∑ j ∈ Finset.range n,
              (w ^ j * multiStateDispersionCoeff β T (T - n + j + 1) *
                  Real.sqrt (β (T - n + j + 1))) •
                matVecMul (M ^ j * maskDiag m) (εRev (T - n + j + 1))) +
          (multiStateDispersionCoeff β T (T - 1 - n + 1) *
              Real.sqrt (β (T - 1 - n + 1))) •
            matVecMul (maskDiag m) (εRev (T - n)) =
        (∑ k₁ ∈ Finset.range n,
            (w ^ (k₁ + 1) *
                multiStateDispersionCoeff β T (T - (n + 1) + (k₁ + 1) + 1) *
                Real.sqrt (β (T - (n + 1) + (k₁ + 1) + 1))) •
              matVecMul (M ^ (k₁ + 1) * maskDiag m)
                (εRev (T - (n + 1) + (k₁ + 1) + 1))) +
          (w ^ 0 * multiStateDispersionCoeff β T (T - (n + 1) + 0 + 1) *
              Real.sqrt (β (T - (n + 1) + 0 + 1))) •
            matVecMul (M ^ 0 * maskDiag m)
              (εRev (T - (n + 1) + 0 + 1)) := by
      have hIdxSub : T - 1 - n + 1 = T - (n + 1) + 0 + 1 := by omega
      have hLast3 :
          (multiStateDispersionCoeff β T (T - 1 - n + 1) *
              Real.sqrt (β (T - 1 - n + 1))) •
              matVecMul (maskDiag m) (εRev (T - n)) =
            (w ^ 0 * multiStateDispersionCoeff β T (T - (n + 1) + 0 + 1) *
              Real.sqrt (β (T - (n + 1) + 0 + 1))) •
              matVecMul (M ^ 0 * maskDiag m) (εRev (T - (n + 1) + 0 + 1)) := by
        rw [pow_zero, pow_zero, one_mul, Matrix.one_mul, hIdxSub, hIdxRev0]
      rw [hLast3]
      congr 1
      have hLin : ∀ s : Finset ℕ,
          w • matVecMul M
            (∑ j ∈ s,
              (w ^ j * multiStateDispersionCoeff β T (T - n + j + 1) *
                  Real.sqrt (β (T - n + j + 1))) •
                matVecMul (M ^ j * maskDiag m) (εRev (T - n + j + 1))) =
          ∑ j ∈ s,
            (w ^ (j + 1) *
                multiStateDispersionCoeff β T (T - (n + 1) + (j + 1) + 1) *
                Real.sqrt (β (T - (n + 1) + (j + 1) + 1))) •
              matVecMul (M ^ (j + 1) * maskDiag m)
                (εRev (T - (n + 1) + (j + 1) + 1)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons j s hjs ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, matVecMul_add, smul_add, ihs,
            matVecMul_smul, matVecMul_mul, ← Matrix.mul_assoc, ← pow_succ',
            smul_smul, hIdx j, pow_succ']
          ring_nf
      exact hLin (Finset.range n)
    rw [hTerm0, ← hSum1, ← hSum2, ← hSum3]
    abel

/-- Closed-form decomposition of the $(T + 1)$-state reverse Markov process with inpainting at
intermediate states without resampling (Theorem 12 & Appendix A.8): for
$\omega_t = \omega = \frac{1}{\bar{\nu}\sqrt{2}^{1/T}}$, $\bar{\nu} \ne 0$, and $T \ge 1$, the
generated sample $\overleftarrow{\mathbf{x}_0}$ satisfies
$$\overleftarrow{\mathbf{x}_0} =
\frac{1}{\sqrt{2}}(\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m}))^{T-1}
\mathbf{A}\mathbf{A}^T \overleftarrow{\mathbf{x}_T} +
\left(\sum_{t=1}^{T-1} \left(\frac{1}{\sqrt{2}}\right)^{t/T} \sqrt{\bar{\alpha}_t}
(\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m}))^{t-1}\right)
\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{1} - \mathbf{m})\overrightarrow{\mathbf{x}_0}$$
plus the collective forward and reverse dispersion terms. -/
theorem multiStateInpaintWithoutResampling_eq (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : 1 ≤ T)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d)) :
    multiStateInpaintWithoutResampling A β m νBar T x0True xT εFwd εRev =
      (1 / Real.sqrt 2) •
          matVecMul ((A * Aᵀ * maskDiag m) ^ (T - 1) * (A * Aᵀ)) xT +
        matVecMul
          (∑ s ∈ Finset.range (T - 1),
            ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
                Real.sqrt (alphaBar β (s + 1))) •
              (A * Aᵀ * maskDiag m) ^ s)
          (matVecMul (A * Aᵀ * maskDiag (complMask m)) x0True) +
        multiStateCollectiveFwdDispersion A β m T εFwd +
        multiStateCollectiveRevDispersion A β m T εRev := by
  set w := multiStateDriftCoeff νBar T * νBar
  have hTNe : T ≠ 0 := by omega
  have hw : w = (1 / Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ)) := by
    dsimp [w]
    have hDrift :
        multiStateDriftCoeff νBar T * νBar =
          1 / (Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ)) := by
      rw [multiStateDriftCoeff_def]
      field_simp
    rw [hDrift, Real.div_rpow zero_le_one (Real.sqrt_nonneg 2), Real.one_rpow]
  have hwPow : ∀ j : ℕ,
      w ^ (j + 1) = (1 / Real.sqrt 2) ^ (((j + 1 : ℕ) : ℝ) / (T : ℝ)) := by
    intro j
    have hPos : 0 ≤ 1 / Real.sqrt 2 := by positivity
    rw [hw, ← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul hPos, one_div_mul_eq_div]
  have hwPowT : w ^ T = 1 / Real.sqrt 2 :=
    multiStateDriftCoeff_mul_pow hν hTNe
  have hShift : ∀ n : ℕ,
      (A * Aᵀ) * (maskDiag m * (A * Aᵀ)) ^ n =
        (A * Aᵀ * maskDiag m) ^ n * (A * Aᵀ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (A * Aᵀ) * (maskDiag m * (A * Aᵀ)) ^ (n + 1)
          = ((A * Aᵀ) * (maskDiag m * (A * Aᵀ)) ^ n) * (maskDiag m * (A * Aᵀ)) := by
            rw [pow_succ, ← Matrix.mul_assoc]
        _ = ((A * Aᵀ * maskDiag m) ^ n * (A * Aᵀ)) * (maskDiag m * (A * Aᵀ)) := by
            rw [ih]
        _ = ((A * Aᵀ * maskDiag m) ^ n * (A * Aᵀ * maskDiag m)) * (A * Aᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (A * Aᵀ * maskDiag m) ^ (n + 1) * (A * Aᵀ) := by
            rw [← pow_succ]
  rw [multiStateInpaintWithoutResampling,
    multiStateInpaintDownward_unroll A β m νBar T x0True xT εFwd εRev (T - 1) (Nat.sub_le T 1)]
  set M := maskDiag m * (A * Aᵀ)
  have hTSub : T - (T - 1) = 1 := by omega
  have hLinMap : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d)),
      matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) (∑ a ∈ s, f a) =
        ∑ a ∈ s, matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) (f a) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ihs =>
      rw [Finset.sum_cons, Finset.sum_cons, matVecMul_add, ihs]
  have hMatSum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (v : EuclideanSpace ℝ (Fin d)),
      matVecMul (∑ j ∈ s, f j) v = ∑ j ∈ s, matVecMul (f j) v := by
    intro s f v
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ihs =>
      rw [Finset.sum_cons, Finset.sum_cons, add_matVecMul, ihs]
  simp only [matVecMul_add, hLinMap]
  congr 1
  · congr 1
    · congr 1
      · have hT1 : (T - 1) + 1 = T := Nat.sub_add_cancel hT
        change matVecMul (w • (A * Aᵀ)) (w ^ (T - 1) • matVecMul (M ^ (T - 1)) xT) = _
        rw [matVecMul_smul, smul_matVecMul, matVecMul_mul, smul_smul, mul_comm (w ^ (T - 1)),
          ← pow_succ' w (T - 1), hT1, hwPowT, hShift (T - 1)]
      · rw [hMatSum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change matVecMul (w • (A * Aᵀ))
            ((w ^ s * Real.sqrt (alphaBar β (T - (T - 1) + s))) •
              matVecMul (M ^ s * maskDiag (complMask m)) x0True) =
          matVecMul
            (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
                Real.sqrt (alphaBar β (s + 1))) •
              (A * Aᵀ * maskDiag m) ^ s)
            (matVecMul (A * Aᵀ * maskDiag (complMask m)) x0True)
        rw [matVecMul_smul, smul_matVecMul, matVecMul_mul,
          ← Matrix.mul_assoc (A * Aᵀ) (M ^ s) (maskDiag (complMask m)), hShift s,
          Matrix.mul_assoc ((A * Aᵀ * maskDiag m) ^ s) (A * Aᵀ) (maskDiag (complMask m)),
          ← matVecMul_mul ((A * Aᵀ * maskDiag m) ^ s),
          smul_matVecMul (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
            Real.sqrt (alphaBar β (s + 1)))),
          smul_smul, hTSub, add_comm 1 s]
        have hCoeff :
            w ^ s * Real.sqrt (alphaBar β (s + 1)) * w =
              (1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
                Real.sqrt (alphaBar β (s + 1)) := by
          rw [mul_comm, ← mul_assoc, ← pow_succ' w s, hwPow s]
        rw [hCoeff]
    · rw [multiStateCollectiveFwdDispersion]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change matVecMul (w • (A * Aᵀ))
          ((w ^ s * Real.sqrt (1 - alphaBar β (T - (T - 1) + s))) •
            matVecMul (M ^ s * maskDiag (complMask m)) (εFwd (T - (T - 1) + s))) =
        (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
            Real.sqrt (1 - alphaBar β (s + 1))) •
          matVecMul ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))
            (εFwd (s + 1)))
      rw [matVecMul_smul, smul_matVecMul, matVecMul_mul,
        ← Matrix.mul_assoc (A * Aᵀ) (M ^ s) (maskDiag (complMask m)), hShift s,
        Matrix.mul_assoc ((A * Aᵀ * maskDiag m) ^ s) (A * Aᵀ) (maskDiag (complMask m)),
        smul_smul, hTSub, add_comm 1 s]
      have hCoeff :
          w ^ s * Real.sqrt (1 - alphaBar β (s + 1)) * w =
            (1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
              Real.sqrt (1 - alphaBar β (s + 1)) := by
        rw [mul_comm, ← mul_assoc, ← pow_succ' w s, hwPow s]
      rw [hCoeff]
  · rw [multiStateCollectiveRevDispersion]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hPowSucc :
        (A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ) * maskDiag m =
          (A * Aᵀ * maskDiag m) ^ (s + 1) := by
      rw [Matrix.mul_assoc ((A * Aᵀ * maskDiag m) ^ s) (A * Aᵀ) (maskDiag m),
        ← pow_succ (A * Aᵀ * maskDiag m) s]
    change matVecMul (w • (A * Aᵀ))
        ((w ^ s * multiStateDispersionCoeff β T (T - (T - 1) + s + 1) *
            Real.sqrt (β (T - (T - 1) + s + 1))) •
          matVecMul (M ^ s * maskDiag m) (εRev (T - (T - 1) + s + 1))) =
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        matVecMul ((A * Aᵀ * maskDiag m) ^ (s + 1)) (εRev (s + 2)))
    rw [matVecMul_smul, smul_matVecMul, matVecMul_mul,
      ← Matrix.mul_assoc (A * Aᵀ) (M ^ s) (maskDiag m), hShift s, hPowSucc, smul_smul,
      hTSub, add_comm 1 s]
    have hS2 : s + 1 + 1 = s + 2 := by omega
    have hCoeff :
        w ^ s * multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2)) * w =
          (1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
            multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2)) := by
      rw [mul_comm _ w, ← mul_assoc, ← mul_assoc, ← pow_succ' w s, hwPow s]
    rw [hS2, hCoeff]

/-- Covariance matrix $\overrightarrow{\bar{\Sigma}}$ of the collective forward dispersion
`multiStateCollectiveFwdDispersion` under independent noise
$\overrightarrow{\boldsymbol{\epsilon}}_{1:T-1} \stackrel{\mathrm{iid}}{\sim}
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$. -/
noncomputable def multiStateCollectiveFwdCov (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ s ∈ Finset.range (T - 1),
    let M := ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
      Real.sqrt (1 - alphaBar β (s + 1))) •
        ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))
    M * Mᵀ

/-- Covariance matrix $\overleftarrow{\bar{\Sigma}}$ of the collective reverse dispersion
`multiStateCollectiveRevDispersion` under independent noise
$\overleftarrow{\boldsymbol{\epsilon}}_{2:T} \stackrel{\mathrm{iid}}{\sim}
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$. -/
noncomputable def multiStateCollectiveRevCov (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ s ∈ Finset.range (T - 1),
    let M := ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
      multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        (A * Aᵀ * maskDiag m) ^ (s + 1)
    M * Mᵀ

/-- The collective forward dispersion covariance `multiStateCollectiveFwdCov A β m T` is always
positive semidefinite. -/
lemma multiStateCollectiveFwdCov_posSemidef (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ) :
    (multiStateCollectiveFwdCov A β m T).PosSemidef :=
  posSemidef_sum_mul_transpose_self (Finset.range (T - 1)) _

/-- The collective reverse dispersion covariance `multiStateCollectiveRevCov A β m T` is always
positive semidefinite. -/
lemma multiStateCollectiveRevCov_posSemidef (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ) :
    (multiStateCollectiveRevCov A β m T).PosSemidef :=
  posSemidef_sum_mul_transpose_self (Finset.range (T - 1)) _

/-- Explicit variance formula for `multiStateCollectiveFwdCov` when $\bar{\alpha}_t \le 1$ for
$1 \le t \le T - 1$. -/
theorem multiStateCollectiveFwdCov_eq (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℕ → ℝ} (m : Fin d → ℝ) {T : ℕ}
    (hBar : ∀ s ∈ Finset.range (T - 1), alphaBar β (s + 1) ≤ 1) :
    multiStateCollectiveFwdCov A β m T =
      ∑ s ∈ Finset.range (T - 1),
        (((1 : ℝ) / 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - alphaBar β (s + 1))) •
          (((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m))) *
            ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))ᵀ) := by
  rw [multiStateCollectiveFwdCov]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only
  set K := (A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m))
  set r : ℝ := (((s + 1 : ℕ) : ℝ) / (T : ℝ))
  have h12 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hHalf : (1 / Real.sqrt 2) ^ r * (1 / Real.sqrt 2) ^ r = ((1 : ℝ) / 2) ^ r := by
    rw [← Real.mul_rpow h12 h12, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  have hBarSub : 0 ≤ 1 - alphaBar β (s + 1) := sub_nonneg.mpr (hBar s hs)
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  calc
    ((1 / Real.sqrt 2) ^ r * Real.sqrt (1 - alphaBar β (s + 1))) *
        ((1 / Real.sqrt 2) ^ r * Real.sqrt (1 - alphaBar β (s + 1)))
      = ((1 / Real.sqrt 2) ^ r * (1 / Real.sqrt 2) ^ r) *
          (Real.sqrt (1 - alphaBar β (s + 1)) * Real.sqrt (1 - alphaBar β (s + 1))) := by ring
    _ = ((1 : ℝ) / 2) ^ r * (1 - alphaBar β (s + 1)) := by
          rw [hHalf, Real.mul_self_sqrt hBarSub]

/-- Exact schedule cancellation in `multiStateCollectiveRevCov` for $T \ge 2$ and
$\beta_t > 0$ ($2 \le t \le T$): each step coefficient squares to $\frac{1}{2(T - 1)}$. -/
theorem multiStateCollectiveRevCov_eq (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℕ → ℝ} (m : Fin d → ℝ) {T : ℕ} (hT : 2 ≤ T)
    (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 < β t) :
    multiStateCollectiveRevCov A β m T =
      ∑ s ∈ Finset.range (T - 1),
        (1 / (2 * ((T : ℝ) - 1))) •
          ((A * Aᵀ * maskDiag m) ^ (s + 1) * ((A * Aᵀ * maskDiag m) ^ (s + 1))ᵀ) := by
  have hTNe : T ≠ 0 := by omega
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTNe
  have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hw1 :
      (multiStateDriftCoeff 1 T * 1) = (1 / Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ)) := by
    rw [multiStateDriftCoeff_def, mul_one, one_mul,
      Real.div_rpow zero_le_one (Real.sqrt_nonneg 2), Real.one_rpow]
  rw [multiStateCollectiveRevCov]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only
  have hsLt : s < T - 1 := Finset.mem_range.mp hs
  have hβs : 0 < β (s + 2) := hβ (s + 2) (by omega) (by omega)
  have hSq := multiStateDispersion_step_weight_sq (νBar := 1) one_ne_zero hT
    (by omega : 1 ≤ s + 2) hβs
  have hSub : s + 2 - 1 = s + 1 := by omega
  rw [hSub, hw1] at hSq
  have hPow :
      ((1 / Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ))) ^ (s + 1) =
        (1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) := by
    rw [← Real.rpow_natCast _ (s + 1), ← Real.rpow_mul (by positivity : 0 ≤ 1 / Real.sqrt 2),
      one_div_mul_eq_div]
  rw [hPow] at hSq
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  congr 1

/-- Under i.i.d. forward noise
$\overrightarrow{\boldsymbol{\epsilon}}_{1:T-1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$,
the collective forward dispersion `multiStateCollectiveFwdDispersion A β m T` is distributed as
$\mathcal{N}(\mathbf{0}, \overrightarrow{\bar{\Sigma}})$. -/
theorem multiStateCollectiveFwdDispersion_law_eq (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ) :
    (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun ε ↦ multiStateCollectiveFwdDispersion A β m T
          (fun t ↦ if h : 1 ≤ t ∧ t - 1 < T - 1 then ε ⟨t - 1, h.2⟩ else 0)) =
      multivariateGaussian 0 (multiStateCollectiveFwdCov A β m T) := by
  set MFwd : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    ((1 / Real.sqrt 2) ^ (((s.1 + 1 : ℕ) : ℝ) / (T : ℝ)) *
        Real.sqrt (1 - alphaBar β (s.1 + 1))) •
      ((A * Aᵀ * maskDiag m) ^ s.1 * (A * Aᵀ * maskDiag (complMask m)))
  have hFun :
      (fun ε : Fin (T - 1) → EuclideanSpace ℝ (Fin d) ↦
        multiStateCollectiveFwdDispersion A β m T
          (fun t ↦ if h : 1 ≤ t ∧ t - 1 < T - 1 then ε ⟨t - 1, h.2⟩ else 0)) =
      (fun ε ↦ ∑ s : Fin (T - 1), matVecMul (MFwd s) (ε s)) := by
    funext ε
    rw [multiStateCollectiveFwdDispersion, ← Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          Real.sqrt (1 - alphaBar β (s + 1))) •
        matVecMul ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))
          (if h : 1 ≤ s + 1 ∧ s + 1 - 1 < T - 1 then ε ⟨s + 1 - 1, h.2⟩ else 0)) (T - 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : 1 ≤ s.1 + 1 := by omega
    have hSub : s.1 + 1 - 1 = s.1 := by omega
    have hLt : s.1 + 1 - 1 < T - 1 := by omega
    have hIdx : (⟨s.1 + 1 - 1, hLt⟩ : Fin (T - 1)) = s := Fin.ext hSub
    rw [dite_eq_left ⟨h1, hLt⟩, hIdx, smul_matVecMul]
  have hCov : ∑ s : Fin (T - 1), MFwd s * (MFwd s)ᵀ = multiStateCollectiveFwdCov A β m T := by
    rw [multiStateCollectiveFwdCov, Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          Real.sqrt (1 - alphaBar β (s + 1))) •
        ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))) *
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          Real.sqrt (1 - alphaBar β (s + 1))) •
        ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m))))ᵀ) (T - 1)]
  rw [hFun, map_pi_sum_matVecMul_stdGaussian, hCov]

/-- Under i.i.d. reverse noise
$\overleftarrow{\boldsymbol{\epsilon}}_{2:T} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$,
the collective reverse dispersion `multiStateCollectiveRevDispersion A β m T` is distributed as
$\mathcal{N}(\mathbf{0}, \overleftarrow{\bar{\Sigma}})$. -/
theorem multiStateCollectiveRevDispersion_law_eq (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ) :
    (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun ε ↦ multiStateCollectiveRevDispersion A β m T
          (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then ε ⟨t - 2, h.2⟩ else 0)) =
      multivariateGaussian 0 (multiStateCollectiveRevCov A β m T) := by
  set MRev : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    ((1 / Real.sqrt 2) ^ (((s.1 + 1 : ℕ) : ℝ) / (T : ℝ)) *
        multiStateDispersionCoeff β T (s.1 + 2) * Real.sqrt (β (s.1 + 2))) •
      (A * Aᵀ * maskDiag m) ^ (s.1 + 1)
  have hFun :
      (fun ε : Fin (T - 1) → EuclideanSpace ℝ (Fin d) ↦
        multiStateCollectiveRevDispersion A β m T
          (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then ε ⟨t - 2, h.2⟩ else 0)) =
      (fun ε ↦ ∑ s : Fin (T - 1), matVecMul (MRev s) (ε s)) := by
    funext ε
    rw [multiStateCollectiveRevDispersion, ← Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        matVecMul ((A * Aᵀ * maskDiag m) ^ (s + 1))
          (if h : 2 ≤ s + 2 ∧ s + 2 - 2 < T - 1 then ε ⟨s + 2 - 2, h.2⟩ else 0)) (T - 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h2 : 2 ≤ s.1 + 2 := by omega
    have hSub : s.1 + 2 - 2 = s.1 := by omega
    have hLt : s.1 + 2 - 2 < T - 1 := by omega
    have hIdx : (⟨s.1 + 2 - 2, hLt⟩ : Fin (T - 1)) = s := Fin.ext hSub
    rw [dite_eq_left ⟨h2, hLt⟩, hIdx, smul_matVecMul]
  have hCov : ∑ s : Fin (T - 1), MRev s * (MRev s)ᵀ = multiStateCollectiveRevCov A β m T := by
    rw [multiStateCollectiveRevCov, Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        (A * Aᵀ * maskDiag m) ^ (s + 1)) *
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        (A * Aᵀ * maskDiag m) ^ (s + 1))ᵀ) (T - 1)]
  rw [hFun, map_pi_sum_matVecMul_stdGaussian, hCov]

/-- Mean signal contribution
$\left(\sum_{t=1}^{T-1} (1/\sqrt{2})^{t/T}\sqrt{\bar{\alpha}_t}
(\mathbf{A}\mathbf{A}^T\mathbf{D}(\mathbf{m}))^{t-1}\right)
\mathbf{A}\mathbf{A}^T\mathbf{D}(\mathbf{1}-\mathbf{m})\overrightarrow{\mathbf{x}_0}$
of the $(T + 1)$-state inpainting process without resampling (Theorem 12). -/
noncomputable def multiStateInpaintSignalMean (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (T : ℕ)
    (x0True : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul
    (∑ s ∈ Finset.range (T - 1),
      ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          Real.sqrt (alphaBar β (s + 1))) •
        (A * Aᵀ * maskDiag m) ^ s)
    (matVecMul (A * Aᵀ * maskDiag (complMask m)) x0True)

/-- Covariance contribution of the prior $\overleftarrow{\mathbf{x}_T} \sim
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ in the $(T + 1)$-state inpainting process without
resampling: $\frac{1}{2} \mathbf{P}_T \mathbf{P}_T^T$ with
$\mathbf{P}_T := (\mathbf{A}\mathbf{A}^T\mathbf{D}(\mathbf{m}))^{T-1}\mathbf{A}\mathbf{A}^T$. -/
noncomputable def multiStateInpaintPriorCov (A : Matrix (Fin d) (Fin k) ℝ)
    (m : Fin d → ℝ) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 : ℝ) / 2) •
    (((A * Aᵀ * maskDiag m) ^ (T - 1) * (A * Aᵀ)) *
      ((A * Aᵀ * maskDiag m) ^ (T - 1) * (A * Aᵀ))ᵀ)

/-- Full Gaussian distribution law of Theorem 12 (`thm:inp-d-dim-t-states`): for fixed true
signal $\overrightarrow{\mathbf{x}_0}$, under independent $\overleftarrow{\mathbf{x}_T} \sim
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$,
$\overrightarrow{\boldsymbol{\epsilon}}_{1:T-1} \stackrel{\mathrm{iid}}{\sim}
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$, and
$\overleftarrow{\boldsymbol{\epsilon}}_{2:T} \stackrel{\mathrm{iid}}{\sim}
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ with $\bar{\nu} \ne 0$ and $T \ge 1$, the output of
`multiStateInpaintWithoutResampling` has distribution
$\mathcal{N}(\boldsymbol{\mu}_{\mathrm{sig}}, \Sigma_{\mathrm{prior}} +
\overrightarrow{\bar{\Sigma}} + \overleftarrow{\bar{\Sigma}})$. -/
theorem multiStateInpaintWithoutResampling_law_eq (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : 1 ≤ T)
    (x0True : EuclideanSpace ℝ (Fin d)) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
          (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))))).map
        (fun p ↦ multiStateInpaintWithoutResampling A β m νBar T x0True p.1
          (fun t ↦ if h : 1 ≤ t ∧ t - 1 < T - 1 then p.2.1 ⟨t - 1, h.2⟩ else 0)
          (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2.2 ⟨t - 2, h.2⟩ else 0)) =
      multivariateGaussian (multiStateInpaintSignalMean A β m T x0True)
        (multiStateInpaintPriorCov A m T +
          multiStateCollectiveFwdCov A β m T +
          multiStateCollectiveRevCov A β m T) := by
  set μ₀ := multiStateInpaintSignalMean A β m T x0True
  set M₀ : Matrix (Fin d) (Fin d) ℝ :=
    (1 / Real.sqrt 2) • ((A * Aᵀ * maskDiag m) ^ (T - 1) * (A * Aᵀ))
  set MFwd : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    ((1 / Real.sqrt 2) ^ (((s.1 + 1 : ℕ) : ℝ) / (T : ℝ)) *
        Real.sqrt (1 - alphaBar β (s.1 + 1))) •
      ((A * Aᵀ * maskDiag m) ^ s.1 * (A * Aᵀ * maskDiag (complMask m)))
  set MRev : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    ((1 / Real.sqrt 2) ^ (((s.1 + 1 : ℕ) : ℝ) / (T : ℝ)) *
        multiStateDispersionCoeff β T (s.1 + 2) * Real.sqrt (β (s.1 + 2))) •
      (A * Aᵀ * maskDiag m) ^ (s.1 + 1)
  have hFun :
      (fun p : EuclideanSpace ℝ (Fin d) ×
          ((Fin (T - 1) → EuclideanSpace ℝ (Fin d)) ×
            (Fin (T - 1) → EuclideanSpace ℝ (Fin d))) ↦
        multiStateInpaintWithoutResampling A β m νBar T x0True p.1
          (fun t ↦ if h : 1 ≤ t ∧ t - 1 < T - 1 then p.2.1 ⟨t - 1, h.2⟩ else 0)
          (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2.2 ⟨t - 2, h.2⟩ else 0)) =
      (fun p ↦ μ₀ + matVecMul M₀ p.1 +
        ∑ i : Fin (T - 1), matVecMul (MFwd i) (p.2.1 i) +
        ∑ j : Fin (T - 1), matVecMul (MRev j) (p.2.2 j)) := by
    funext p
    rw [multiStateInpaintWithoutResampling_eq A β m hν hT x0True p.1 _ _]
    have hPrior :
        (1 / Real.sqrt 2) • matVecMul ((A * Aᵀ * maskDiag m) ^ (T - 1) * (A * Aᵀ)) p.1 =
          matVecMul M₀ p.1 := by
      dsimp [M₀]
      rw [smul_matVecMul]
    have hFwd :
        multiStateCollectiveFwdDispersion A β m T
            (fun t ↦ if h : 1 ≤ t ∧ t - 1 < T - 1 then p.2.1 ⟨t - 1, h.2⟩ else 0) =
          ∑ i : Fin (T - 1), matVecMul (MFwd i) (p.2.1 i) := by
      rw [multiStateCollectiveFwdDispersion, ← Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
        ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
            Real.sqrt (1 - alphaBar β (s + 1))) •
          matVecMul ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))
            (if h : 1 ≤ s + 1 ∧ s + 1 - 1 < T - 1 then p.2.1 ⟨s + 1 - 1, h.2⟩ else 0))
        (T - 1)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : 1 ≤ s.1 + 1 := by omega
      have hSub : s.1 + 1 - 1 = s.1 := by omega
      have hLt : s.1 + 1 - 1 < T - 1 := by omega
      have hIdx : (⟨s.1 + 1 - 1, hLt⟩ : Fin (T - 1)) = s := Fin.ext hSub
      rw [dite_eq_left ⟨h1, hLt⟩, hIdx]
      dsimp [MFwd]
      rw [smul_matVecMul]
    have hRev :
        multiStateCollectiveRevDispersion A β m T
            (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2.2 ⟨t - 2, h.2⟩ else 0) =
          ∑ j : Fin (T - 1), matVecMul (MRev j) (p.2.2 j) := by
      rw [multiStateCollectiveRevDispersion, ← Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
        ((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
            multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
          matVecMul ((A * Aᵀ * maskDiag m) ^ (s + 1))
            (if h : 2 ≤ s + 2 ∧ s + 2 - 2 < T - 1 then p.2.2 ⟨s + 2 - 2, h.2⟩ else 0))
        (T - 1)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h2 : 2 ≤ s.1 + 2 := by omega
      have hSub : s.1 + 2 - 2 = s.1 := by omega
      have hLt : s.1 + 2 - 2 < T - 1 := by omega
      have hIdx : (⟨s.1 + 2 - 2, hLt⟩ : Fin (T - 1)) = s := Fin.ext hSub
      rw [dite_eq_left ⟨h2, hLt⟩, hIdx]
      dsimp [MRev]
      rw [smul_matVecMul]
    rw [hPrior, hFwd, hRev]
    change _ + μ₀ + _ + _ = μ₀ + _ + _ + _
    abel
  have hM₀Cov : M₀ * M₀ᵀ = multiStateInpaintPriorCov A m T := by
    dsimp [M₀]
    rw [multiStateInpaintPriorCov, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  have hFwdCov : ∑ i : Fin (T - 1), MFwd i * (MFwd i)ᵀ = multiStateCollectiveFwdCov A β m T := by
    rw [multiStateCollectiveFwdCov, Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          Real.sqrt (1 - alphaBar β (s + 1))) •
        ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m)))) *
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          Real.sqrt (1 - alphaBar β (s + 1))) •
        ((A * Aᵀ * maskDiag m) ^ s * (A * Aᵀ * maskDiag (complMask m))))ᵀ) (T - 1)]
  have hRevCov : ∑ j : Fin (T - 1), MRev j * (MRev j)ᵀ = multiStateCollectiveRevCov A β m T := by
    rw [multiStateCollectiveRevCov, Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        (A * Aᵀ * maskDiag m) ^ (s + 1)) *
      (((1 / Real.sqrt 2) ^ (((s + 1 : ℕ) : ℝ) / (T : ℝ)) *
          multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        (A * Aᵀ * maskDiag m) ^ (s + 1))ᵀ) (T - 1)]
  rw [hFun, map_prod_pi_pair_add_matVecMul_stdGaussian, hM₀Cov, hFwdCov, hRevCov]

/-- Non-vacuity witness for Theorem 12 (`thm:inp-d-dim-t-states`): on the concrete non-degenerate
$(T + 1)$-state model $d = 2, k = 1, T = 2$, $\mathbf{A} = [1/\sqrt{2}; 1/\sqrt{2}]$,
$\mathbf{m} = [0; 1]$, $\beta_0 = 0$, $\beta_1 = \beta_2 = 1/2$, and
$\overrightarrow{\mathbf{x}_0} = \mathbf{A}[1]$, all hypotheses of `IsOrthonormalModel A`,
`IsValidInpaintingMask A m` ($\lambda_{\max} \le 1/\sqrt{2} < 1$), `0 < multiStateBarNu β 2`, and
`multiStateInpaintWithoutResampling_law_eq` hold jointly, with nonzero signal mean and nonzero
collective forward/reverse covariances (`multiStateCollectiveRevCov_eq`). -/
theorem multiStateInpaintWithoutResampling_nonvacuity :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 1 / Real.sqrt 2)
    let β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
    let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let x0True : EuclideanSpace ℝ (Fin 2) := dataSample A (WithLp.toLp 2 (fun _ ↦ 1))
    IsOrthonormalModel A ∧
      IsValidInpaintingMask A m ∧
      maskSpectralNorm A m ≤ 1 / Real.sqrt 2 ∧
      β 0 = 0 ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1) ∧
      0 < multiStateBarNu β 2 ∧
      multiStateInpaintSignalMean A β m 2 x0True ≠ 0 ∧
      multiStateCollectiveFwdCov A β m 2 ≠ 0 ∧
      multiStateCollectiveRevCov A β m 2 ≠ 0 ∧
      multiStateCollectiveRevCov A β m 2 =
        ∑ s ∈ Finset.range 1,
          (1 / (2 * ((2 : ℝ) - 1))) •
            ((A * Aᵀ * maskDiag m) ^ (s + 1) * ((A * Aᵀ * maskDiag m) ^ (s + 1))ᵀ) ∧
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
          ((Measure.pi (fun _ : Fin 1 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2)))).prod
            (Measure.pi (fun _ : Fin 1 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2)))))).map
          (fun p ↦ multiStateInpaintWithoutResampling A β m (multiStateBarNu β 2) 2 x0True p.1
            (fun t ↦ if h : 1 ≤ t ∧ t - 1 < 1 then p.2.1 ⟨t - 1, h.2⟩ else 0)
            (fun t ↦ if h : 2 ≤ t ∧ t - 2 < 1 then p.2.2 ⟨t - 2, h.2⟩ else 0)) =
        multivariateGaussian (multiStateInpaintSignalMean A β m 2 x0True)
          (multiStateInpaintPriorCov A m 2 +
            multiStateCollectiveFwdCov A β m 2 +
            multiStateCollectiveRevCov A β m 2) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 1 / Real.sqrt 2)
  set β : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 : ℝ) / 2
  set m : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  set x0True : EuclideanSpace ℝ (Fin 2) := dataSample A (WithLp.toLp 2 (fun _ ↦ 1))
  have hSq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hA : IsOrthonormalModel A := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.one_apply_eq]
    calc
      (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
        = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 2 / 2 := by rw [hSq2]
      _ = 1 := by norm_num
  have hmBin : IsBinaryMask m := by
    intro i
    fin_cases i
    · left; rfl
    · right; rfl
  have hAAt : ∀ i j : Fin 2, (A * Aᵀ) i j = (1 : ℝ) / 2 := by
    intro i j
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    calc
      (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
        = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [hSq2]
  have hMaskMulEntry : ∀ i j : Fin 2,
      (A * Aᵀ * maskDiag m) i j = if j = 0 then 0 else (1 : ℝ) / 2 := by
    intro i j
    fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, maskDiag_def, m, hAAt]
  have hComplEntry : ∀ i j : Fin 2,
      (A * Aᵀ * maskDiag (complMask m)) i j = if j = 0 then (1 : ℝ) / 2 else 0 := by
    intro i j
    fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, maskDiag_def, complMask_def, m, hAAt]
  have hSpecLe : maskSpectralNorm A m ≤ 1 / Real.sqrt 2 := by
    rw [maskSpectralNorm_def, ← norm_matCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have h0 : (matVecMul (A * Aᵀ * maskDiag m) x).ofLp 0 = ((1 : ℝ) / 2) * x.ofLp 1 := by
      simp [matVecMul_apply, mulVec, dotProduct, Fin.sum_univ_two, hMaskMulEntry]
    have h1 : (matVecMul (A * Aᵀ * maskDiag m) x).ofLp 1 = ((1 : ℝ) / 2) * x.ofLp 1 := by
      simp [matVecMul_apply, mulVec, dotProduct, Fin.sum_univ_two, hMaskMulEntry]
    rw [matCLM_apply, EuclideanSpace.norm_sq_eq, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
    simp_rw [Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hNonneg0 : 0 ≤ (x.ofLp 0) ^ 2 := sq_nonneg (x.ofLp 0)
    linarith
  have hSqrt2Gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hm : IsValidInpaintingMask A m :=
    ⟨hmBin, hSpecLe.trans_lt ((div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr hSqrt2Gt1)⟩
  have hSched : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → 0 < β t ∧ β t < 1 := by
    intro t ht1 ht2
    interval_cases t <;> simp [β] <;> norm_num
  have hBarNuPos : 0 < multiStateBarNu β 2 :=
    multiStateBarNu_pos_of_beta (by norm_num) hSched
  have h2Sub1 : (2 : ℕ) - 1 = 1 := rfl
  have hx00 : x0True.ofLp 0 = 1 / Real.sqrt 2 := by
    simp [x0True, dataSample_def, matVecMul_apply, mulVec, dotProduct, A]
  have hBar1 : alphaBar β 1 = (1 : ℝ) / 2 := by
    simp [alphaBar_succ, alphaBar_zero, alphaStep_def, β]
    norm_num
  have hMeanNe : multiStateInpaintSignalMean A β m 2 x0True ≠ 0 := by
    intro h0
    have hCoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    have hCompl0 : (matVecMul (A * Aᵀ * maskDiag (complMask m)) x0True).ofLp 0 =
        ((1 : ℝ) / 2) * (1 / Real.sqrt 2) := by
      simp [matVecMul_apply, mulVec, dotProduct, hComplEntry, hx00]
    rw [multiStateInpaintSignalMean, h2Sub1, Finset.sum_range_one] at hCoord
    dsimp only at hCoord
    rw [pow_zero, smul_matVecMul, one_matVecMul] at hCoord
    simp only [zero_add, Nat.cast_one, Nat.cast_ofNat, hBar1, PiLp.smul_apply, smul_eq_mul,
      hCompl0, PiLp.zero_apply] at hCoord
    have hPos :
        0 < ((1 / Real.sqrt 2) ^ ((1 : ℝ) / 2) * Real.sqrt ((1 : ℝ) / 2)) *
          (((1 : ℝ) / 2) * (1 / Real.sqrt 2)) := by positivity
    exact hPos.ne' hCoord
  have hFwdCovNe : multiStateCollectiveFwdCov A β m 2 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 0) 0
    have hMul00 :
        ((A * Aᵀ * maskDiag (complMask m)) * (A * Aᵀ * maskDiag (complMask m))ᵀ) 0 0 =
          (1 : ℝ) / 4 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
        hComplEntry, hComplEntry]
      norm_num
    rw [multiStateCollectiveFwdCov, h2Sub1, Finset.sum_range_one] at hEntry
    rw [pow_zero, Matrix.one_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.smul_apply, hMul00, smul_eq_mul] at hEntry
    simp only [zero_add, Nat.cast_one, Nat.cast_ofNat, hBar1, Matrix.zero_apply] at hEntry
    have hPos :
        0 < ((1 / Real.sqrt 2) ^ ((1 : ℝ) / 2) * Real.sqrt (1 - (1 : ℝ) / 2)) *
            ((1 / Real.sqrt 2) ^ ((1 : ℝ) / 2) * Real.sqrt (1 - (1 : ℝ) / 2)) *
          ((1 : ℝ) / 4) := by
      have hSub : (0 : ℝ) < 1 - (1 : ℝ) / 2 := by norm_num
      positivity
    exact hPos.ne' hEntry
  have hRevCovEq :
      multiStateCollectiveRevCov A β m 2 =
        ∑ s ∈ Finset.range 1,
          (1 / (2 * ((2 : ℝ) - 1))) •
            ((A * Aᵀ * maskDiag m) ^ (s + 1) * ((A * Aᵀ * maskDiag m) ^ (s + 1))ᵀ) :=
    multiStateCollectiveRevCov_eq A m le_rfl fun t ht2 htT ↦ (hSched t (by omega) htT).1
  have hRevCovNe : multiStateCollectiveRevCov A β m 2 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 0) 0
    rw [hRevCovEq, Finset.sum_range_one, zero_add, pow_one] at hEntry
    have hMul00 : ((A * Aᵀ * maskDiag m) * (A * Aᵀ * maskDiag m)ᵀ) 0 0 = (1 : ℝ) / 4 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
        hMaskMulEntry, hMaskMulEntry]
      norm_num
    simp only [Matrix.smul_apply, hMul00, smul_eq_mul, Matrix.zero_apply] at hEntry
    norm_num at hEntry
  have hLaw := multiStateInpaintWithoutResampling_law_eq A β m hBarNuPos.ne' (T := 2) (by norm_num)
    x0True
  exact ⟨hA, hm, hSpecLe, rfl, hSched, hBarNuPos, hMeanNe, hFwdCovNe, hRevCovNe, hRevCovEq, hLaw⟩

end MultiStateInpaintingWithoutResampling

/-! ### Algorithm 3: General Multi-State RePaint$^+$ with Resampling -/

section MultiStateRepaintPlusGeneral

variable {d k : ℕ}

/-- One inner-loop inpainting step of Algorithm 3 (`alg:repaint-inference-general`) at diffusion
time $t \ge 1$ with aligned drift operator $\mathbf{W}_t$, dispersion coefficient $\xi_t$,
variance schedule $\beta$, and mask $\mathbf{m}$: when $t > 1$, combines the aligned reverse
transition $\mathbf{W}_t \mathbf{x}_{\mathrm{curr}} + \xi_t \sqrt{\beta_t}
\overleftarrow{\boldsymbol{\epsilon}}$ on masked coordinates with the forward marginal
$\overrightarrow{\mathbf{x}_{t-1}}$ on observed coordinates; when $t = 1$, sets
$\overrightarrow{\boldsymbol{\epsilon}} = \mathbf{0}$ and
$\overleftarrow{\boldsymbol{\epsilon}} = \mathbf{0}$. -/
noncomputable def multiStateRepaintPlusStep (W : Matrix (Fin d) (Fin d) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (ξ_t : ℝ) (t : ℕ)
    (x0True xCurr εFwd εRev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  inpaintCombine m
    (matVecMul W xCurr + if 1 < t then (ξ_t * Real.sqrt (β t)) • εRev else 0)
    (forwardMarginalSample β (t - 1) x0True (if 1 < t then εFwd else 0))

lemma multiStateRepaintPlusStep_one (W : Matrix (Fin d) (Fin d) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (ξ_1 : ℝ)
    (x0True xCurr εFwd εRev : EuclideanSpace ℝ (Fin d)) :
    multiStateRepaintPlusStep W β m ξ_1 1 x0True xCurr εFwd εRev =
      inpaintCombine m (matVecMul W xCurr) x0True := by
  simp [multiStateRepaintPlusStep, forwardMarginalSample_def]

/-- Inner resampling loop state after $r$ completed rounds at outer time step $t$ of Algorithm 3
(`alg:repaint-inference-general`), including the conditional forward pushforward step
`forwardStepSample (β t) xInpaint (εRes r)` when $t > 1$ (and leaving `xInpaint` unchanged as
$\overleftarrow{\mathbf{x}_1} \leftarrow \overleftarrow{\mathbf{x}_0}$ when $t = 1$). -/
noncomputable def multiStateRepaintPlusPreResample (W : Matrix (Fin d) (Fin d) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (ξ_t : ℝ) (t : ℕ)
    (x0True xStart : EuclideanSpace ℝ (Fin d))
    (εFwd εRev εRes : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xStart
  | r + 1 =>
      let xInpaint := multiStateRepaintPlusStep W β m ξ_t t x0True
        (multiStateRepaintPlusPreResample W β m ξ_t t x0True xStart εFwd εRev εRes r)
        (εFwd r) (εRev r)
      if 1 < t then forwardStepSample (β t) xInpaint (εRes r) else xInpaint

/-- Output of the $R$-round inner resampling loop at outer time step $t$ of Algorithm 3
(`alg:repaint-inference-general`), returning `xStart` when $R = 0$ and terminating after the
final inpainting step at round $r = R$ (without forward pushforward when $r = R$). -/
noncomputable def multiStateRepaintPlusStage (W : Matrix (Fin d) (Fin d) ℝ)
    (β : ℕ → ℝ) (m : Fin d → ℝ) (ξ_t : ℝ) (t : ℕ)
    (x0True xStart : EuclideanSpace ℝ (Fin d))
    (εFwd εRev εRes : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xStart
  | r + 1 =>
      multiStateRepaintPlusStep W β m ξ_t t x0True
        (multiStateRepaintPlusPreResample W β m ξ_t t x0True xStart εFwd εRev εRes r)
        (εFwd r) (εRev r)

/-- Downward outer-loop state $\overleftarrow{\mathbf{x}_{T - n}}$ after $n$ intermediate stages
($t = T, T - 1, \dots, T - n + 1$ for $0 \le n \le T - 1$), each running $R$ inner resampling
rounds in Algorithm 3 (`alg:repaint-inference-general`). -/
noncomputable def multiStateRepaintPlusDownward
    (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (β : ℕ → ℝ) (ξ : ℕ → ℝ) (m : Fin d → ℝ)
    (T R : ℕ) (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev εRes : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xT
  | n + 1 =>
      let t := T - n
      multiStateRepaintPlusStage (W t) β m (ξ t) t x0True
        (multiStateRepaintPlusDownward W β ξ m T R x0True xT εFwd εRev εRes n)
        (εFwd (t - 1)) (εRev t) (εRes t) R

/-- Full Algorithm 3 (`alg:repaint-inference-general`) output $\overleftarrow{\hat{\mathbf{x}}_0}$
with $T \ge 1$ diffusion states, $R$ inner resampling rounds per state, aligned drift operators
$\{\mathbf{W}_t\}_{t \ge 1}$, and aligned dispersion coefficients $\{\xi_t\}_{t \ge 1}$: runs
the intermediate stages $t = T, \dots, 2$ via `multiStateRepaintPlusDownward`, runs the $t = 1$
stage for $R$ rounds, and finishes with the final $t = 1$ aligned drift
$\mathbf{W}_1 \overleftarrow{\mathbf{x}_1}$. -/
noncomputable def multiStateRepaintPlusGeneral
    (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (β : ℕ → ℝ) (ξ : ℕ → ℝ) (m : Fin d → ℝ)
    (T R : ℕ) (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev εRes : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let x1Pre := multiStateRepaintPlusDownward W β ξ m T R x0True xT εFwd εRev εRes (T - 1)
  let x1Post := multiStateRepaintPlusStage (W 1) β m (ξ 1) 1 x0True x1Pre
    (εFwd 0) (εRev 1) (εRes 1) R
  matVecMul (W 1) x1Post

/-- Specialization of Algorithm 3 (`alg:repaint-inference-general`) downward recursion to $R = 1$
resampling round per state with the aligned Theorem 11–12 operators
$\mathbf{W}_t = \omega \bar{\nu} \mathbf{A}\mathbf{A}^T$ and
$\xi_t = \sqrt{\frac{2^{(t-1)/T}}{2\beta_t(T - 1)}}$: for all $n \le T - 1$,
`multiStateRepaintPlusDownward` agrees identically with `multiStateInpaintDownward`. -/
theorem multiStateRepaintPlusDownward_resamples_one_eq
    (A : Matrix (Fin d) (Fin k) ℝ) (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) {T : ℕ}
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d))
    (εRes : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (hn : n ≤ T - 1) :
    multiStateRepaintPlusDownward
        (fun _ ↦ (multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
        β (multiStateDispersionCoeff β T) m T 1 x0True xT
        (fun t _ ↦ εFwd t) (fun t _ ↦ εRev t) εRes n =
      multiStateInpaintDownward A β m νBar T x0True xT εFwd εRev n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hGt : 1 < T - n := by omega
    have hSub : T - n - 1 = T - 1 - n := by omega
    have hSucc : T - 1 - n + 1 = T - n := by omega
    simp only [multiStateRepaintPlusDownward, multiStateRepaintPlusStage,
      multiStateRepaintPlusPreResample, multiStateRepaintPlusStep,
      ih (Nat.le_of_lt hn), hGt, ↓reduceIte, hSub,
      multiStateInpaintDownward, multiStateInpaintStep, hSucc]

/-- Applying the final $t = 1$ aligned drift
$\mathbf{W}_1 = \omega \bar{\nu} \mathbf{A}\mathbf{A}^T$ directly to the $R = 1$ downward state
`multiStateRepaintPlusDownward ... (T - 1)` recovers Theorem 12's
`multiStateInpaintWithoutResampling` identically. -/
theorem multiStateRepaintPlusDownward_resamples_one_final_eq
    (A : Matrix (Fin d) (Fin k) ℝ) (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) (T : ℕ)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d))
    (εRes : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
        (multiStateRepaintPlusDownward
          (fun _ ↦ (multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
          β (multiStateDispersionCoeff β T) m T 1 x0True xT
          (fun t _ ↦ εFwd t) (fun t _ ↦ εRev t) εRes (T - 1)) =
      multiStateInpaintWithoutResampling A β m νBar T x0True xT εFwd εRev := by
  rw [multiStateRepaintPlusDownward_resamples_one_eq A β m νBar x0True xT εFwd εRev εRes
    (T - 1) le_rfl, multiStateInpaintWithoutResampling]

/-- Full Algorithm 3 (`multiStateRepaintPlusGeneral`) at $R = 1$ with the Theorem 11–12 aligned
weights $\mathbf{W}_t = \omega \bar{\nu} \mathbf{A}\mathbf{A}^T$ equals one final aligned
$t = 0$ inpainting step `repaintPlusStep (W 1) m x0True` applied to Theorem 12's
`multiStateInpaintWithoutResampling` output. -/
theorem multiStateRepaintPlusGeneral_resamples_one_eq
    (A : Matrix (Fin d) (Fin k) ℝ) (β : ℕ → ℝ) (m : Fin d → ℝ) (νBar : ℝ) (T : ℕ)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev : ℕ → EuclideanSpace ℝ (Fin d))
    (εRes : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    let W1 := (multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)
    multiStateRepaintPlusGeneral
        (fun _ ↦ W1)
        β (multiStateDispersionCoeff β T) m T 1 x0True xT
        (fun t _ ↦ εFwd t) (fun t _ ↦ εRev t) εRes =
      repaintPlusStep W1 m x0True
        (multiStateInpaintWithoutResampling A β m νBar T x0True xT εFwd εRev) := by
  dsimp only [multiStateRepaintPlusGeneral, multiStateRepaintPlusStage,
    multiStateRepaintPlusPreResample]
  rw [multiStateRepaintPlusStep_one,
    multiStateRepaintPlusDownward_resamples_one_eq A β m νBar x0True xT εFwd εRev εRes
      (T - 1) le_rfl]
  rfl

/-- Specialization of Algorithm 3 (`alg:repaint-inference-general`) to the two-state case $T = 1$:
when $\beta_1 < 1$ and the $t = 1$ drift operator is aligned via
$\mathbf{W}_1 = \frac{1}{\sqrt{1 - \beta_1}}\boldsymbol{\theta}^* = \mathbf{A}\mathbf{A}^T$,
`multiStateRepaintPlusGeneral` reproduces Algorithm 2's `repaintPlusTwoState` identically for
every resampling count $R : \mathbb{N}$. -/
theorem multiStateRepaintPlusGeneral_one_eq_repaintPlusTwoState
    (A : Matrix (Fin d) (Fin k) ℝ) (W : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {β : ℕ → ℝ} (hβ : β 1 < 1)
    (hW1 : W 1 = (Real.sqrt (1 - β 1))⁻¹ • optimalTwoStateWeights A (β 1))
    (ξ : ℕ → ℝ) (m : Fin d → ℝ) (R : ℕ)
    (x0True xT : EuclideanSpace ℝ (Fin d))
    (εFwd εRev εRes : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    multiStateRepaintPlusGeneral W β ξ m 1 R x0True xT εFwd εRev εRes =
      repaintPlusTwoState A m x0True xT R := by
  have hAligned : W 1 = A * Aᵀ := by
    rw [hW1, inv_sqrt_smul_optimalTwoStateWeights A hβ]
  have hPre : ∀ r : ℕ,
      matVecMul (A * Aᵀ)
          (multiStateRepaintPlusPreResample (A * Aᵀ) β m (ξ 1) 1 x0True xT
            (εFwd 0) (εRev 1) (εRes 1) r) =
        repaintPlusTwoState A m x0True xT r := by
    intro r
    induction r with
    | zero => simp [multiStateRepaintPlusPreResample]
    | succ r ih =>
      simp only [multiStateRepaintPlusPreResample, Nat.lt_irrefl, ↓reduceIte,
        multiStateRepaintPlusStep_one, repaintPlusTwoState_succ, ← ih]
  rw [multiStateRepaintPlusGeneral]
  simp only [Nat.sub_self, multiStateRepaintPlusDownward]
  cases R with
  | zero =>
    simp [multiStateRepaintPlusStage, hAligned]
  | succ r =>
    simp only [multiStateRepaintPlusStage, multiStateRepaintPlusStep_one, hAligned,
      repaintPlusTwoState_succ, hPre r]

end MultiStateRepaintPlusGeneral

end Papers.arxiv_2302_01217

end
