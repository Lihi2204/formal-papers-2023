module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu, Daniel M. Tartakovsky, "Learning
   Nonautonomous Systems via Dynamic Mode Decomposition", arXiv:2306.15618 (v1),
   https://arxiv.org/abs/2306.15618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15618.ManifoldInterp
public import Papers.arxiv_2306_15618.ModifiedSystem
public import Papers.arxiv_2306_15618.OfflineDMD

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online PROM Rollout, Pipeline Integration, and Two-Source Error Decomposition

This module formalizes the online prediction phase, end-to-end offline-to-online pipeline
integration, and two-source global prediction error analysis for Dynamic Mode Decomposition (DMD)
of nonautonomous systems under standard Lean axioms.

Given sequences of online reduced-order bases (ROBs) $\mathbf{V}_k \in \mathbb{R}^{N \times r}$
and parametric reduced-order model (PROM) matrices $\mathbf{K}_{r, k} \in \mathbb{R}^{r \times r}$,
the online reduced rollout evolves iteratively as $\mathbf{y}_{r, k+1} = \mathbf{K}_{r, k}
\mathbf{y}_{r, k}$, lifts to ambient observable predictions $\mathbf{y}_k = \mathbf{V}_k
\mathbf{y}_{r, k}$, and reconstructs state predictions via a left inverse $\mathbf{g}^{-1}$. We
connect the compressed upper-triangular cross-Gramians precomputed in `OfflineDMD` directly to
Grassmann logarithm interpolation and orthogonal Procrustes alignment in `ManifoldInterp`, verify
gauge equivariance of DMD Galerkin reduction under $O(r)$, establish exact modified- and
true-system grid reconstruction theorems (including nodal training-parameter recovery), and prove
the discrete telescoping two-source error bound combining parameterization Grönwall stability with
one-step surrogate defects.

## Main declarations

* `Papers.arxiv_2306_15618.onlineReducedRollout`,
  `Papers.arxiv_2306_15618.onlineObservablePred`,
  `Papers.arxiv_2306_15618.onlineStatePred`,
  `Papers.arxiv_2306_15618.onlineStatePred_zero_eq`: online reduced-order rollout, lifted
  observable trajectory, state reconstruction, and exactness of initial state projection.
* `Papers.arxiv_2306_15618.robCrossGramian_stiefel`,
  `Papers.arxiv_2306_15618.reconstructCrossGramian_stiefel`,
  `Papers.arxiv_2306_15618.procrustes_minimizes_frobenius_of_reconstructCrossGramian`,
  `Papers.arxiv_2306_15618.procrustesTransformROM_reducedKoopmanOp`,
  `Papers.arxiv_2306_15618.procrustesTransformROM_dmdReducedOp`: algebraic bridges from
  upper-triangular offline cross-Gramians to Grassmann logarithm and orthogonal Procrustes
  alignment, and $O(r)$-gauge compatibility of DMD Galerkin reduction.
* `Papers.arxiv_2306_15618.onlineObservablePred_eq_evalObservables_modified_grid`,
  `Papers.arxiv_2306_15618.onlineStatePred_eq_modified_solution_grid`,
  `Papers.arxiv_2306_15618.onlineStatePred_eq_modified_solution_grid_of_invariant`,
  `Papers.arxiv_2306_15618.onlineStatePred_eq_modified_solution_nodal_dmd`,
  `Papers.arxiv_2306_15618.onlineStatePred_eq_true_solution_grid`: end-to-end exact
  reconstruction on the modified and true system grids, including nodal DMD/PROM recovery.
* `Papers.arxiv_2306_15618.norm_true_sub_modified_le`,
  `Papers.arxiv_2306_15618.norm_modified_sub_predictor_le`,
  `Papers.arxiv_2306_15618.norm_true_sub_onlineStatePred_le`,
  `Papers.arxiv_2306_15618.norm_localParamFlow_sub_onlineStatePred_step_le`,
  `Papers.arxiv_2306_15618.norm_observable_step_defect_decomp`: two-source global error
  decomposition combining input-parameterization Grönwall bounds with discrete surrogate
  telescoping bounds and observable-space residual decomposition.
* `Papers.arxiv_2306_15618.exists_online_nonautonomous_three_by_two_benchmark`: concrete
  nonautonomous benchmark on `StateSpace 2` with quadratic input $\Gamma(t) = t^2$,
  $3$-observable lifting dictionary, $3 \times 2$ Koopman-invariant ROB, exact DMD recovery, and
  explicit two-source error verification.

## Source correspondence

* Section 3.2.3, `\label{eq:ROM-state}`:
  `onlineReducedRollout`, `onlineReducedRollout_const`, `onlineObservablePred`, `onlineStatePred`,
  `onlineObservablePred_zero_eq`, `onlineStatePred_zero_eq`.
* Section 3.2.3 & Section 3.2.4:
  `robCrossGramian_stiefel`, `reconstructCrossGramian_stiefel`,
  `grassmannProjSlope_eq_reconstructCrossGramian`,
  `procrustes_minimizes_frobenius_of_reconstructCrossGramian`,
  `procrustesTransformROM_reducedKoopmanOp`, `procrustesTransformROM_dmdReducedOp`,
  `onlineStatePred_eq_modified_solution_grid`,
  `onlineStatePred_eq_modified_solution_nodal_dmd`,
  `onlineStatePred_eq_true_solution_grid`.
* Section 4.1 (line 553, two-source error decomposition): `norm_true_sub_modified_le`,
  `norm_modified_sub_predictor_le`, `norm_modified_sub_predictor_uniform_le`,
  `norm_true_sub_onlineStatePred_le`, `norm_localParamFlow_sub_onlineStatePred_step_le`,
  `norm_observable_step_defect_decomp`, `norm_true_sub_onlineStatePred_le_observable_defect`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set
open scoped Matrix NNReal

namespace Papers.arxiv_2306_15618

/-! ### 1. Online PROM Iteration and State Reconstruction -/

section OnlineRollout

/-- Online reduced-order observable rollout
$\mathbf{y}_r(t_{k+1}) = \mathbf{K}_r(k) \mathbf{y}_r(t_k)$ starting from reduced initial
condition $\mathbf{y}_{r, 0} \in \mathbb{R}^r$. -/
def onlineReducedRollout {r : ℕ} (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ) :
    ℕ → (Fin r → ℝ)
  | 0 => y_r0
  | k + 1 => K_r k *ᵥ onlineReducedRollout K_r y_r0 k

/-- Initial value of `onlineReducedRollout` at step $0$. -/
@[simp, grind =]
theorem onlineReducedRollout_zero {r : ℕ} (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) :
    onlineReducedRollout K_r y_r0 0 = y_r0 := by rfl

/-- One-step recurrence for `onlineReducedRollout` at step $k + 1$. -/
@[simp, grind =]
theorem onlineReducedRollout_succ {r : ℕ} (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (k : ℕ) :
    onlineReducedRollout K_r y_r0 (k + 1) = K_r k *ᵥ onlineReducedRollout K_r y_r0 k := by rfl

/-- Autonomous specialization of `onlineReducedRollout`: for a constant reduced operator
$\mathbf{K}_r \equiv \mathbf{A}$, the $k$-th iterate is $\mathbf{A}^k \mathbf{y}_{r, 0}$. -/
theorem onlineReducedRollout_const {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ)
    (k : ℕ) :
    onlineReducedRollout (fun _ ↦ A) y_r0 k = (A ^ k) *ᵥ y_r0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [onlineReducedRollout_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Congruence of `onlineReducedRollout` under agreement of reduced operators on steps
$j < k$. -/
theorem onlineReducedRollout_congr {r : ℕ} {K₁ K₂ : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (y_r0 : Fin r → ℝ) {k : ℕ} (hK : ∀ j < k, K₁ j = K₂ j) :
    onlineReducedRollout K₁ y_r0 k = onlineReducedRollout K₂ y_r0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [onlineReducedRollout_succ, onlineReducedRollout_succ,
        hK k (Nat.lt_succ_self k), ih fun j hj ↦ hK j (Nat.lt_succ_of_lt hj)]

/-- Additivity of `onlineReducedRollout` in the initial reduced vector $\mathbf{y}_{r, 0}$. -/
theorem onlineReducedRollout_add {r : ℕ} (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y₁ y₂ : Fin r → ℝ) (k : ℕ) :
    onlineReducedRollout K_r (y₁ + y₂) k =
      onlineReducedRollout K_r y₁ k + onlineReducedRollout K_r y₂ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Matrix.mulVec_add]

/-- Homogeneity of `onlineReducedRollout` under scalar multiplication of the initial reduced
vector $\mathbf{y}_{r, 0}$. -/
theorem onlineReducedRollout_smul {r : ℕ} (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (c : ℝ)
    (y_r0 : Fin r → ℝ) (k : ℕ) :
    onlineReducedRollout K_r (c • y_r0) k = c • onlineReducedRollout K_r y_r0 k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Matrix.mulVec_smul]

/-- Reconstructed full-order observable prediction
$\mathbf{y}(t_k) = \mathbf{V}_k \mathbf{y}_r(t_k) \in \mathbb{R}^N$. -/
def onlineObservablePred {N r : ℕ} (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ) (k : ℕ) : Fin N → ℝ :=
  V k *ᵥ onlineReducedRollout K_r y_r0 k

/-- Definitional unfolding of `onlineObservablePred`. -/
theorem onlineObservablePred_def {N r : ℕ} (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ) (k : ℕ) :
    onlineObservablePred V K_r y_r0 k = V k *ᵥ onlineReducedRollout K_r y_r0 k := by rfl

/-- Initial value of `onlineObservablePred` at step $0$. -/
@[simp, grind =]
theorem onlineObservablePred_zero {N r : ℕ} (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ) :
    onlineObservablePred V K_r y_r0 0 = V 0 *ᵥ y_r0 := by rfl

/-- One-step evaluation formula for `onlineObservablePred` at step $k + 1$. -/
@[simp, grind =]
theorem onlineObservablePred_succ {N r : ℕ} (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ) (k : ℕ) :
    onlineObservablePred V K_r y_r0 (k + 1) =
      V (k + 1) *ᵥ (K_r k *ᵥ onlineReducedRollout K_r y_r0 k) := by rfl

/-- Reconstructed online state trajectory
$\mathbf{S}_{\mathrm{DMD}}(t_k) = \mathbf{g}^{-1}(\mathbf{V}_k \mathbf{y}_r(t_k)) \in M$. -/
def onlineStatePred {M : Type*} {N r : ℕ} (g_inv : (Fin N → ℝ) → M)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (k : ℕ) : M :=
  g_inv (onlineObservablePred V K_r y_r0 k)

/-- Definitional unfolding of `onlineStatePred`. -/
theorem onlineStatePred_def {M : Type*} {N r : ℕ} (g_inv : (Fin N → ℝ) → M)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (k : ℕ) :
    onlineStatePred g_inv V K_r y_r0 k = g_inv (onlineObservablePred V K_r y_r0 k) := by rfl

/-- Initial value of `onlineStatePred` at step $0$. -/
@[simp, grind =]
theorem onlineStatePred_zero {M : Type*} {N r : ℕ} (g_inv : (Fin N → ℝ) → M)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) :
    onlineStatePred g_inv V K_r y_r0 0 = g_inv (V 0 *ᵥ y_r0) := by rfl

/-- One-step evaluation formula for `onlineStatePred` at step $k + 1$. -/
@[simp, grind =]
theorem onlineStatePred_succ {M : Type*} {N r : ℕ} (g_inv : (Fin N → ℝ) → M)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (k : ℕ) :
    onlineStatePred g_inv V K_r y_r0 (k + 1) =
      g_inv (V (k + 1) *ᵥ (K_r k *ᵥ onlineReducedRollout K_r y_r0 k)) := by rfl

/-- Exact lifting of the orthogonal projection $\mathbf{y}_{r, 0} = \mathbf{V}_0^\top
\mathbf{g}(\mathbf{S}_0)$ when $\mathbf{g}(\mathbf{S}_0)$ lies in the column space of
$\mathbf{V}_0$ and $\mathbf{V}_0^\top \mathbf{V}_0 = \mathbf{I}_r$. -/
theorem mulVec_transpose_mulVec_eq_of_mem_range {N r : ℕ} {V₀ : Matrix (Fin N) (Fin r) ℝ}
    (hV₀ : V₀ᵀ * V₀ = 1) {y : Fin N → ℝ} (hy : y ∈ LinearMap.range V₀.mulVecLin) :
    V₀ *ᵥ (V₀ᵀ *ᵥ y) = y := by
  obtain ⟨z, hz⟩ := hy
  change V₀ *ᵥ z = y at hz
  have hmul : V₀ᵀ *ᵥ (V₀ *ᵥ z) = (V₀ᵀ * V₀) *ᵥ z := by rw [Matrix.mulVec_mulVec]
  rw [← hz, hmul, hV₀, Matrix.one_mulVec]

/-- Exactness of initial observable reconstruction at $k = 0$ when $\mathbf{y}_{r, 0} =
\mathbf{V}_0^\top \mathbf{g}(\mathbf{S}_0)$, $\mathbf{g}(\mathbf{S}_0) \in
\mathrm{range}(\mathbf{V}_0)$, and $\mathbf{V}_0^\top \mathbf{V}_0 = \mathbf{I}_r$. -/
theorem onlineObservablePred_zero_eq {M : Type*} {N r : ℕ} (g : Fin N → M → ℝ) (S₀ : M)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {y_r0 : Fin r → ℝ} (hy0 : y_r0 = (V 0)ᵀ *ᵥ evalObservables g S₀)
    (hrange : evalObservables g S₀ ∈ LinearMap.range (V 0).mulVecLin)
    (hV₀ : (V 0)ᵀ * V 0 = 1) :
    onlineObservablePred V K_r y_r0 0 = evalObservables g S₀ := by
  rw [onlineObservablePred_zero, hy0]
  exact mulVec_transpose_mulVec_eq_of_mem_range hV₀ hrange

/-- Exactness of initial state reconstruction $\mathbf{S}_{\mathrm{DMD}}(0) = \mathbf{S}_0$
when $\mathbf{y}_{r, 0} = \mathbf{V}_0^\top \mathbf{g}(\mathbf{S}_0)$,
$\mathbf{g}(\mathbf{S}_0) \in \mathrm{range}(\mathbf{V}_0)$,
$\mathbf{V}_0^\top \mathbf{V}_0 = \mathbf{I}_r$, and $\mathbf{g}^{-1}$ is a left inverse of
$\mathbf{g}$. -/
theorem onlineStatePred_zero_eq {M : Type*} {N r : ℕ} (g : Fin N → M → ℝ)
    (g_inv : (Fin N → ℝ) → M) (hg_inv : ∀ x, g_inv (evalObservables g x) = x) (S₀ : M)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {y_r0 : Fin r → ℝ} (hy0 : y_r0 = (V 0)ᵀ *ᵥ evalObservables g S₀)
    (hrange : evalObservables g S₀ ∈ LinearMap.range (V 0).mulVecLin)
    (hV₀ : (V 0)ᵀ * V 0 = 1) :
    onlineStatePred g_inv V K_r y_r0 0 = S₀ := by
  rw [onlineStatePred_def, onlineObservablePred_zero_eq g S₀ V K_r hy0 hrange hV₀, hg_inv]

end OnlineRollout

/-! ### 2. Offline-to-Online Cross-Gramian and Procrustes-DMD Bridges -/

section CrossGramianAndProcrustesBridges

/-- The offline cross-Gramian `robCrossGramian` evaluated on two Stiefel frames
$\mathbf{V}_{m_0}, \mathbf{V}_m \in \mathcal{ST}(r, N)$ equals the exact overlap matrix
$\mathbf{V}_{m_0}^\top \mathbf{V}_m$. -/
theorem robCrossGramian_stiefel {r N : ℕ} (V₁ V₂ : StiefelManifold r N) :
    robCrossGramian V₁.1 V₂.1 = V₁.1ᵀ * V₂.1 :=
  robCrossGramian_def V₁.1 V₂.1

/-- The compressed upper-triangular cross-Gramian table from the offline DMD step reconstructs
every pairwise overlap matrix $\mathbf{V}_{m_0}^\top \mathbf{V}_m$ exactly by matrix
transposition, without accessing ambient $N$-dimensional vectors during overlap evaluation. -/
theorem reconstructCrossGramian_stiefel {r N nMC : ℕ} (V : Fin nMC → StiefelManifold r N)
    (m₀ m : Fin nMC) :
    reconstructCrossGramian
        (fun p : {q : Fin nMC × Fin nMC // q.1 ≤ q.2} ↦
          robCrossGramian (V p.1.1).1 (V p.1.2).1)
        m₀ m =
      (V m₀).1ᵀ * (V m).1 := by
  have h := reconstructCrossGramian_eq_robCrossGramian (fun i ↦ (V i).1) m₀ m
  simpa only [robCrossGramian_def] using h

/-- Invertibility of the Stiefel overlap matrix $(\mathbf{V}_{m_0})^\top \mathbf{V}_m$ is
equivalent to invertibility of the compressed cross-Gramian reconstructed from upper-triangular
offline output. -/
theorem isUnit_overlap_iff_isUnit_reconstructCrossGramian {r N nMC : ℕ}
    (V : Fin nMC → StiefelManifold r N) (m₀ m : Fin nMC) :
    IsUnit ((V m₀).1ᵀ * (V m).1) ↔
      IsUnit
        (reconstructCrossGramian
          (fun p : {q : Fin nMC × Fin nMC // q.1 ≤ q.2} ↦
            robCrossGramian (V p.1.1).1 (V p.1.2).1)
          m₀ m) := by
  rw [reconstructCrossGramian_stiefel]

/-- Expresses `grassmannProjSlope (V m₀) (V m)` directly using the reconstructed offline
cross-Gramian $\mathbf{P}^{(m_0, m)}$ in place of $\mathbf{V}_{m_0}^\top \mathbf{V}_m$. -/
theorem grassmannProjSlope_eq_reconstructCrossGramian {r N nMC : ℕ}
    (V : Fin nMC → StiefelManifold r N) (m₀ m : Fin nMC) :
    grassmannProjSlope (V m₀) (V m) =
      (1 - (V m₀).1 * (V m₀).1ᵀ) * (V m).1 *
        (reconstructCrossGramian
          (fun p : {q : Fin nMC × Fin nMC // q.1 ≤ q.2} ↦
            robCrossGramian (V p.1.1).1 (V p.1.2).1)
          m₀ m)⁻¹ := by
  rw [reconstructCrossGramian_stiefel, grassmannProjSlope_def]

/-- Evaluates `grassmannLog` from any thin SVD of the slope matrix assembled via the
reconstructed offline cross-Gramian $\mathbf{P}^{(m_0, m)}$. -/
theorem grassmannLog_eq_of_isThinSVD_reconstructCrossGramian {r N nMC : ℕ} (hr : r ≤ N)
    (V : Fin nMC → StiefelManifold r N) (m₀ m : Fin nMC)
    (hP : IsUnit ((V m₀).1ᵀ * (V m).1)) {U : StiefelManifold r N} {Ω : Fin r → ℝ}
    {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (hSVD :
      IsThinSVD
        ((1 - (V m₀).1 * (V m₀).1ᵀ) * (V m).1 *
          (reconstructCrossGramian
            (fun p : {q : Fin nMC × Fin nMC // q.1 ≤ q.2} ↦
              robCrossGramian (V p.1.1).1 (V p.1.2).1)
            m₀ m)⁻¹)
        U Ω W) :
    grassmannLog hr (V m₀) (V m) hP =
      U.1 * Matrix.diagonal (Real.arctan ∘ Ω) * W.1ᵀ := by
  rw [← grassmannProjSlope_eq_reconstructCrossGramian V m₀ m] at hSVD
  exact grassmannLog_eq_of_isThinSVD hr (V m₀) (V m) hP hSVD

/-- End-to-end Procrustes optimality from compressed offline cross-Gramian storage: any
$r \times r$ orthogonal SVD of the reconstructed cross-Gramian $\mathbf{P}^{(m, m_0)}$
produces the exact optimal orthogonal alignment $\mathbf{S}_m = \mathbf{U} \mathbf{Z}^\top \in
O(r)$ minimizing $\|\mathbf{V}_m \mathbf{S} - \mathbf{V}_{m_0}\|_F$ over $O(r)$, without
evaluating $N$-dimensional inner products online. -/
theorem procrustes_minimizes_frobenius_of_reconstructCrossGramian {r N nMC : ℕ}
    (V : Fin nMC → StiefelManifold r N) (m m₀ : Fin nMC)
    (U Z : Matrix.orthogonalGroup (Fin r) ℝ) (σ : Fin r → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD :
      reconstructCrossGramian
          (fun p : {q : Fin nMC × Fin nMC // q.1 ≤ q.2} ↦
            robCrossGramian (V p.1.1).1 (V p.1.2).1)
          m m₀ =
        U.1 * Matrix.diagonal σ * Z.1ᵀ) :
    U.1 * Z.1ᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      ∀ S : Matrix.orthogonalGroup (Fin r) ℝ,
        frobeniusNorm ((V m).1 * (U.1 * Z.1ᵀ) - (V m₀).1) ≤
          frobeniusNorm ((V m).1 * S.1 - (V m₀).1) := by
  rw [reconstructCrossGramian_stiefel] at hSVD
  exact procrustes_minimizes_frobenius (V m) (V m₀) U Z σ hσ hSVD

/-- Compatibility of orthogonal Procrustes congruence with Galerkin Koopman projection:
`procrustesTransformROM S_m (reducedKoopmanOp V_m.1 K) =
reducedKoopmanOp (stiefelMulOrthogonal V_m S_m).1 K`. -/
theorem procrustesTransformROM_reducedKoopmanOp {r N : ℕ} (V_m : StiefelManifold r N)
    (S_m : Matrix.orthogonalGroup (Fin r) ℝ) (K : Matrix (Fin N) (Fin N) ℝ) :
    procrustesTransformROM S_m (reducedKoopmanOp V_m.1 K) =
      reducedKoopmanOp (stiefelMulOrthogonal V_m S_m).1 K := by
  rw [procrustesTransformROM_def, reducedKoopmanOp_real, reducedKoopmanOp_real,
    coe_stiefelMulOrthogonal, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Right $O(r)$-gauge transformation of an exact rank-$r$ SVD: transforming the left Stiefel
factor by $\mathbf{V}_m \mapsto \mathbf{V}_m \mathbf{S}_m$, the right factor by
$\mathbf{Z} \mapsto \mathbf{Z} \mathbf{S}_m$, and the core by
$\boldsymbol{\Sigma} \mapsto \mathbf{S}_m^\top \boldsymbol{\Sigma} \mathbf{S}_m$ preserves
`IsExactRankRSVD`. -/
theorem IsExactRankRSVD.mul_orthogonal {N nSnap r : ℕ}
    {Y₁ : Matrix (Fin N) (Fin nSnap) ℝ} {V_m : StiefelManifold r N}
    {Sigma : Matrix (Fin r) (Fin r) ℝ} {Z : Matrix (Fin nSnap) (Fin r) ℝ}
    (hSVD : IsExactRankRSVD Y₁ V_m.1 Sigma Z)
    (S_m : Matrix.orthogonalGroup (Fin r) ℝ) :
    IsExactRankRSVD Y₁ (stiefelMulOrthogonal V_m S_m).1
      (procrustesTransformROM S_m Sigma) (Z * S_m.1) := by
  rw [isExactRankRSVD_iff] at hSVD ⊢
  rcases hSVD with ⟨_, hZ, hSigma, hY⟩
  have hS_mul : S_m.1 * S_m.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := S_m.1)).mp S_m.2
  have hSt_mul : S_m.1ᵀ * S_m.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (A := S_m.1)).mp S_m.2
  refine ⟨?_, ?_, (isUnit_procrustesTransformROM_iff S_m Sigma).mpr hSigma, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      stiefelManifold_transpose_mul_self (stiefelMulOrthogonal V_m S_m)
  · simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]
    have hZt : Zᵀ * Z = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hZ
    rw [← Matrix.mul_assoc Zᵀ Z, hZt, Matrix.one_mul, hSt_mul]
  · simp only [Matrix.conjTranspose_eq_transpose_of_trivial, coe_stiefelMulOrthogonal,
      procrustesTransformROM_def, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S_m.1 S_m.1ᵀ, hS_mul, Matrix.one_mul,
      ← Matrix.mul_assoc S_m.1 S_m.1ᵀ, hS_mul, Matrix.one_mul]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hY

private theorem inv_procrustesTransformROM {r : ℕ}
    (S_m : Matrix.orthogonalGroup (Fin r) ℝ) (Sigma : Matrix (Fin r) (Fin r) ℝ) :
    (procrustesTransformROM S_m Sigma)⁻¹ = procrustesTransformROM S_m Sigma⁻¹ := by
  have hS_mul : S_m.1 * S_m.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := S_m.1)).mp S_m.2
  have hSt_mul : S_m.1ᵀ * S_m.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (A := S_m.1)).mp S_m.2
  by_cases hdet : Sigma.det = 0
  · have hdet' : (procrustesTransformROM S_m Sigma).det = 0 := by
      rw [procrustesTransformROM_def, Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hdet', Ring.inverse_zero, zero_smul, zero_smul,
      procrustesTransformROM_def, Matrix.mul_zero, Matrix.zero_mul]
  · have hdet_unit : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hdet
    refine Matrix.inv_eq_right_inv ?_
    simp only [procrustesTransformROM_def, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S_m.1 S_m.1ᵀ, hS_mul, Matrix.one_mul,
      ← Matrix.mul_assoc Sigma Sigma⁻¹, Matrix.mul_nonsing_inv Sigma hdet_unit,
      Matrix.one_mul, hSt_mul]

/-- Gauge compatibility of orthogonal Procrustes congruence with `dmdReducedOp`: transforming the
DMD reduced operator by `procrustesTransformROM S_m` matches `dmdReducedOp` evaluated on the
$O(r)$-rotated SVD factors `stiefelMulOrthogonal V_m S_m`, `Z * S_m.1`, and
`procrustesTransformROM S_m Sigma`. -/
theorem procrustesTransformROM_dmdReducedOp {N nSnap r : ℕ} (V_m : StiefelManifold r N)
    (S_m : Matrix.orthogonalGroup (Fin r) ℝ) (Y₂ : Matrix (Fin N) (Fin nSnap) ℝ)
    (Z : Matrix (Fin nSnap) (Fin r) ℝ) (Sigma : Matrix (Fin r) (Fin r) ℝ) :
    procrustesTransformROM S_m (dmdReducedOp V_m.1 Y₂ Z Sigma) =
      dmdReducedOp (stiefelMulOrthogonal V_m S_m).1 Y₂ (Z * S_m.1)
        (procrustesTransformROM S_m Sigma) := by
  have hS_mul : S_m.1 * S_m.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := S_m.1)).mp S_m.2
  rw [procrustesTransformROM_def, dmdReducedOp_def, dmdReducedOp_def,
    inv_procrustesTransformROM S_m Sigma, procrustesTransformROM_def,
    coe_stiefelMulOrthogonal]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S_m.1 S_m.1ᵀ, hS_mul, Matrix.one_mul]

/-- Under an exact rank-$r$ SVD `IsExactRankRSVD Y₁ V_m.1 Sigma Z`, Procrustes alignment of
`dmdReducedOp V_m.1 Y₂ Z Sigma` equals the Galerkin projection on `stiefelMulOrthogonal V_m S_m`
of the Frobenius least-squares DMD operator `Y₂ * Y₁.pinv` (and of `K` when `Y₂ = K * Y₁`). -/
theorem IsExactRankRSVD.procrustesTransformROM_dmdReducedOp_eq_reducedKoopmanOp
    {N nSnap r : ℕ} {Y₁ : Matrix (Fin N) (Fin nSnap) ℝ}
    {V_m : StiefelManifold r N} {Sigma : Matrix (Fin r) (Fin r) ℝ}
    {Z : Matrix (Fin nSnap) (Fin r) ℝ} (hSVD : IsExactRankRSVD Y₁ V_m.1 Sigma Z)
    (Y₂ : Matrix (Fin N) (Fin nSnap) ℝ) (S_m : Matrix.orthogonalGroup (Fin r) ℝ) :
    procrustesTransformROM S_m (dmdReducedOp V_m.1 Y₂ Z Sigma) =
      reducedKoopmanOp (Papers.arxiv_2306_15618.stiefelMulOrthogonal V_m S_m).1
        (Y₂ * Y₁.pinv) := by
  rw [← IsExactRankRSVD.reducedKoopmanOp_mul_pinv_eq_dmdReducedOp Y₂ hSVD,
    procrustesTransformROM_reducedKoopmanOp]

/-- Exact Koopman Galerkin recovery under Procrustes alignment when `Y₂ = K * Y₁` and
`IsExactRankRSVD Y₁ V_m.1 Sigma Z`. -/
theorem IsExactRankRSVD.procrustesTransformROM_dmdReducedOp_eq_reducedKoopmanOp_of_mul_eq
    {N nSnap r : ℕ} {Y₁ Y₂ : Matrix (Fin N) (Fin nSnap) ℝ}
    {V_m : StiefelManifold r N} {Sigma : Matrix (Fin r) (Fin r) ℝ}
    {Z : Matrix (Fin nSnap) (Fin r) ℝ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hSVD : IsExactRankRSVD Y₁ V_m.1 Sigma Z) (hY₂ : Y₂ = K * Y₁)
    (S_m : Matrix.orthogonalGroup (Fin r) ℝ) :
    procrustesTransformROM S_m (dmdReducedOp V_m.1 Y₂ Z Sigma) =
      reducedKoopmanOp (Papers.arxiv_2306_15618.stiefelMulOrthogonal V_m S_m).1 K := by
  rw [hSVD.dmdReducedOp_eq_reducedKoopmanOp hY₂, procrustesTransformROM_reducedKoopmanOp]

end CrossGramianAndProcrustesBridges

/-! ### 3. End-to-End Exact Reconstruction Theorems -/

section ExactReconstruction

/-- **End-to-end exact observable reconstruction on the modified-system grid.**
If $\tilde{\mathbf{S}}$ solves the modified system driven by `globalParamInput dt b p` with
$\Delta t > 0$, `g` admits exact step Koopman matrices `K k` for `localParamFlow ... · (p k)`,
the initial reduced vector lifts exactly ($\mathbf{V}_0 \mathbf{y}_{r, 0} =
\mathbf{g}(\mathbf{S}_0)$), and the online PROM operators satisfy cross-step compatibility along
the rollout, then `onlineObservablePred V K_r y_r0 m` reproduces
`evalObservables g (S_tilde (timeGrid dt m))` at every grid point $m \le N_T$. -/
theorem onlineObservablePred_eq_evalObservables_modified_grid {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde)
    (g : Fin N → E → ℝ) (K : Fin nT → Matrix (Fin N) (Fin N) ℝ)
    (hK : ∀ k : Fin nT, ∀ x : E,
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt.le x (p k)) =
        K k *ᵥ evalObservables g x)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (hV0 : V 0 *ᵥ y_r0 = evalObservables g S₀)
    (hstep : ∀ k : Fin nT,
      V (k.val + 1) *ᵥ (K_r k.val *ᵥ onlineReducedRollout K_r y_r0 k.val) =
        K k *ᵥ (V k.val *ᵥ onlineReducedRollout K_r y_r0 k.val))
    (m : ℕ) (hm : m ≤ nT) :
    onlineObservablePred V K_r y_r0 m = evalObservables g (S_tilde (timeGrid dt m)) := by
  induction m with
  | zero => rw [onlineObservablePred_zero, timeGrid_zero, hS.initial, hV0]
  | succ m ih =>
      have hm_lt : m < nT := Nat.lt_of_succ_le hm
      let k : Fin nT := ⟨m, hm_lt⟩
      rw [onlineObservablePred_succ, hstep k, ← onlineObservablePred_def, ih hm_lt.le,
        ← hK k (S_tilde (timeGrid dt m)),
        modified_solution_step_eq_localParamFlow Φ dt b hΦ hL_S hb hdt hS k]

/-- **End-to-end exact state reconstruction on the modified-system grid.**
Under the hypotheses of `onlineObservablePred_eq_evalObservables_modified_grid` together with a
left inverse `g_inv` of `evalObservables g`, `onlineStatePred g_inv V K_r y_r0 m` agrees
identically with $\tilde{\mathbf{S}}(t_m)$ for every $m \le N_T$. -/
theorem onlineStatePred_eq_modified_solution_grid {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x)
    (K : Fin nT → Matrix (Fin N) (Fin N) ℝ)
    (hK : ∀ k : Fin nT, ∀ x : E,
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt.le x (p k)) =
        K k *ᵥ evalObservables g x)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (hV0 : V 0 *ᵥ y_r0 = evalObservables g S₀)
    (hstep : ∀ k : Fin nT,
      V (k.val + 1) *ᵥ (K_r k.val *ᵥ onlineReducedRollout K_r y_r0 k.val) =
        K k *ᵥ (V k.val *ᵥ onlineReducedRollout K_r y_r0 k.val))
    (m : ℕ) (hm : m ≤ nT) :
    onlineStatePred g_inv V K_r y_r0 m = S_tilde (timeGrid dt m) := by
  rw [onlineStatePred_def,
    onlineObservablePred_eq_evalObservables_modified_grid Φ dt b hΦ hL_S hb hdt hS g K hK V K_r
      y_r0 hV0 hstep m hm,
    hg_inv]

/-- Specialization of `onlineStatePred_eq_modified_solution_grid` to Galerkin-projected
invariant reduced-order bases: when `(V k)ᵀ * V k = 1`, `(1 - V k * (V k)ᵀ) * K k * V k = 0`,
`K_r k = reducedKoopmanOp (V k) (K k)`, `V (k + 1) = V k` on `k : Fin nT`, and
`y_r0 = (V 0)ᵀ *ᵥ evalObservables g S₀` with `evalObservables g S₀ ∈ range (V 0)`, the online
state rollout recovers $\tilde{\mathbf{S}}(t_m)$ exactly for all $m \le N_T$. -/
theorem onlineStatePred_eq_modified_solution_grid_of_invariant {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x)
    (K : Fin nT → Matrix (Fin N) (Fin N) ℝ)
    (hK : ∀ k : Fin nT, ∀ x : E,
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt.le x (p k)) =
        K k *ᵥ evalObservables g x)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (hy0 : y_r0 = (V 0)ᵀ *ᵥ evalObservables g S₀)
    (hrange : evalObservables g S₀ ∈ LinearMap.range (V 0).mulVecLin)
    (hV_orth : ∀ k : Fin nT, (V k.val)ᵀ * V k.val = 1)
    (hV0_orth : (V 0)ᵀ * V 0 = 1)
    (hV_inv : ∀ k : Fin nT, (1 - V k.val * (V k.val)ᵀ) * K k * V k.val = 0)
    (hKr : ∀ k : Fin nT, K_r k.val = reducedKoopmanOp (V k.val) (K k))
    (hV_step : ∀ k : Fin nT, V (k.val + 1) = V k.val)
    (m : ℕ) (hm : m ≤ nT) :
    onlineStatePred g_inv V K_r y_r0 m = S_tilde (timeGrid dt m) := by
  have hV0 : V 0 *ᵥ y_r0 = evalObservables g S₀ := by
    rw [hy0]; exact mulVec_transpose_mulVec_eq_of_mem_range hV0_orth hrange
  have hstep : ∀ k : Fin nT,
      V (k.val + 1) *ᵥ (K_r k.val *ᵥ onlineReducedRollout K_r y_r0 k.val) =
        K k *ᵥ (V k.val *ᵥ onlineReducedRollout K_r y_r0 k.val) := by
    intro k
    have hV_star : (V k.val)ᴴ * V k.val = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_orth k
    have hproj : (1 - V k.val * (V k.val)ᴴ) * K k * V k.val = 0 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_inv k
    have hinv := (invariant_range_iff_orthProj_mul_eq_zero hV_star).mpr hproj
    rw [hV_step k, hKr k]
    exact (reducedKoopmanOp_lift_of_invariant hV_star hinv
      (onlineReducedRollout K_r y_r0 k.val)).symm
  exact onlineStatePred_eq_modified_solution_grid Φ dt b hΦ hL_S hb hdt hS g g_inv hg_inv K hK
    V K_r y_r0 hV0 hstep m hm

/-- **Full offline-to-online nodal DMD/PROM exactness theorem.**
Connects offline exact rank-$r$ DMD (`IsExactRankRSVD`), Step A Procrustes alignment
(`procrustesTransformROM`), and Step B nodal PROM interpolation (`promInterp_nodal_exact`)
to `onlineStatePred_eq_modified_solution_grid_of_invariant`: when the online parameter at each
step $k < N_T$ hits a training parameter node $\mathbf{p}^{(m_k)}$, each aligned reduced operator
reduces to `reducedKoopmanOp` on the aligned ROB `stiefelMulOrthogonal (V_train m_k) (S_align m_k)`,
and if the online ROB uses this aligned invariant frame, `onlineStatePred` reproduces the
modified trajectory $\tilde{\mathbf{S}}(t_m)$ exactly for all $m \le N_T$. -/
theorem onlineStatePred_eq_modified_solution_nodal_dmd {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nMC nSnap nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p_train : Fin nMC → Fin nPar → ℝ} {p : Fin nT → Fin nPar → ℝ}
    {S₀ : E} {S_tilde : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x)
    (K_train : Fin nMC → Matrix (Fin N) (Fin N) ℝ)
    (hK_train : ∀ m : Fin nMC, ∀ x : E,
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt.le x (p_train m)) =
        K_train m *ᵥ evalObservables g x)
    (Y₁ Y₂ : Fin nMC → Matrix (Fin N) (Fin nSnap) ℝ)
    (V_train : Fin nMC → StiefelManifold r N)
    (Sigma : Fin nMC → Matrix (Fin r) (Fin r) ℝ)
    (Z : Fin nMC → Matrix (Fin nSnap) (Fin r) ℝ)
    (hSVD : ∀ m : Fin nMC, IsExactRankRSVD (Y₁ m) (V_train m).1 (Sigma m) (Z m))
    (hY₂ : ∀ m : Fin nMC, Y₂ m = K_train m * Y₁ m)
    (S_align : Fin nMC → Matrix.orthogonalGroup (Fin r) ℝ)
    (m₀ : Fin nMC)
    (hB₀ : IsUnit
      (procrustesTransformROM (S_align m₀)
        (dmdReducedOp (V_train m₀).1 (Y₂ m₀) (Z m₀) (Sigma m₀))))
    (node : Fin nT → Fin nMC)
    (hp_node : ∀ k : Fin nT, p k = p_train (node k))
    (w : Fin nT → Fin nMC → ℝ)
    (hw_self : ∀ k : Fin nT, w k (node k) = 1)
    (hw_ne : ∀ k : Fin nT, ∀ m, m ≠ node k → w k m = 0)
    (hexp_log : ∀ k : Fin nT,
      let B := fun m ↦ procrustesTransformROM (S_align m)
        (dmdReducedOp (V_train m).1 (Y₂ m) (Z m) (Sigma m))
      NormedSpace.exp (NormedSpace.log (B (node k) * (B m₀)⁻¹)) = B (node k) * (B m₀)⁻¹)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (hy0 : y_r0 = (V 0)ᵀ *ᵥ evalObservables g S₀)
    (hrange : evalObservables g S₀ ∈ LinearMap.range (V 0).mulVecLin)
    (hV0_orth : (V 0)ᵀ * V 0 = 1)
    (hV_eq : ∀ k : Fin nT,
      V k.val = (stiefelMulOrthogonal (V_train (node k)) (S_align (node k))).1)
    (hV_step : ∀ k : Fin nT, V (k.val + 1) = V k.val)
    (hV_inv : ∀ k : Fin nT, (1 - V k.val * (V k.val)ᵀ) * K_train (node k) * V k.val = 0)
    (hKr : ∀ k : Fin nT,
      let B := fun m ↦ procrustesTransformROM (S_align m)
        (dmdReducedOp (V_train m).1 (Y₂ m) (Z m) (Sigma m))
      K_r k.val = promExp (B m₀) (entrywiseMatrixInterp (w k) (fun m ↦ promLog (B m₀) (B m))))
    (m : ℕ) (hm : m ≤ nT) :
    onlineStatePred g_inv V K_r y_r0 m = S_tilde (timeGrid dt m) := by
  let K : Fin nT → Matrix (Fin N) (Fin N) ℝ := fun k ↦ K_train (node k)
  have hK : ∀ k : Fin nT, ∀ x : E,
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt.le x (p k)) =
        K k *ᵥ evalObservables g x := by
    intro k x; rw [hp_node k]; exact hK_train (node k) x
  have hV_orth : ∀ k : Fin nT, (V k.val)ᵀ * V k.val = 1 := fun k ↦ by
    rw [hV_eq k]; exact stiefelManifold_transpose_mul_self _
  have hKr_red : ∀ k : Fin nT, K_r k.val = reducedKoopmanOp (V k.val) (K k) := fun k ↦ by
    rw [hKr k, promInterp_nodal_exact hB₀ _ (hw_self k) (hw_ne k) (hexp_log k)]
    rw [(hSVD (node k)).procrustesTransformROM_dmdReducedOp_eq_reducedKoopmanOp_of_mul_eq
      (hY₂ (node k)) (S_align (node k)), hV_eq k]
  exact onlineStatePred_eq_modified_solution_grid_of_invariant Φ dt b hΦ hL_S hb hdt hS g g_inv
    hg_inv K hK V K_r y_r0 hy0 hrange hV_orth hV0_orth hV_inv hKr_red hV_step m hm

/-- **Full true-system exactness corollary.**
When the global parameterized input `globalParamInput dt b p` agrees almost everywhere on
$[0, t_{N_T}]$ with the true external input $\Gamma$ and $\mathbf{S}$ solves the true system with
$\mathbf{S}(0) = \mathbf{S}_0$, `onlineStatePred g_inv V K_r y_r0 m` reproduces the true state
$\mathbf{S}(t_m)$ exactly at every grid point $m \le N_T$. -/
theorem onlineStatePred_eq_true_solution_grid {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {Γ : ℝ → U} {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S : ℝ → E}
    (hΓ_ae : globalParamInput dt b p =ᵐ[volume.restrict (Icc 0 (timeGrid dt nT))] Γ)
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x)
    (K : Fin nT → Matrix (Fin N) (Fin N) ℝ)
    (hK : ∀ k : Fin nT, ∀ x : E,
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt.le x (p k)) =
        K k *ᵥ evalObservables g x)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (hV0 : V 0 *ᵥ y_r0 = evalObservables g S₀)
    (hstep : ∀ k : Fin nT,
      V (k.val + 1) *ᵥ (K_r k.val *ᵥ onlineReducedRollout K_r y_r0 k.val) =
        K k *ᵥ (V k.val *ᵥ onlineReducedRollout K_r y_r0 k.val))
    (m : ℕ) (hm : m ≤ nT) :
    onlineStatePred g_inv V K_r y_r0 m = S (timeGrid dt m) := by
  have hS_mod :
      IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S :=
    (isNonautonomousODESolution_congr_ae hΓ_ae).mpr hS
  exact onlineStatePred_eq_modified_solution_grid Φ dt b hΦ hL_S hb hdt hS_mod g g_inv hg_inv K hK
    V K_r y_r0 hV0 hstep m hm

end ExactReconstruction

/-! ### 4. Two-Source Global Prediction Error Decomposition -/

section TwoSourceErrorDecomposition

/-- **Source 1 error bound (input parameterization error).**
Any true-system solution $\mathbf{S}$ driven by $\Gamma$ and any modified-system solution
$\tilde{\mathbf{S}}$ driven by `globalParamInput dt b p` with identical initial condition
$\mathbf{S}_0$ satisfy the Grönwall parameterization error bound on $[0, t_{N_T}]$. -/
theorem norm_true_sub_modified_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S L_Γ : ℝ≥0}
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt)
    {Γ : ℝ → U} {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S S_tilde : ℝ → E}
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid dt nT))))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 (timeGrid dt nT), ‖Γ t‖ ≤ M)
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S)
    (hS_tilde : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀
      (timeGrid dt nT) S_tilde)
    (m : ℕ) (hm : m ≤ nT) :
    ‖S (timeGrid dt m) - S_tilde (timeGrid dt m)‖ ≤
      Real.exp (L_S * timeGrid dt m) *
        (L_Γ * ∫ τ in (0 : ℝ)..timeGrid dt m, ‖Γ τ - globalParamInput dt b p τ‖) :=
  norm_sub_of_isNonautonomousODESolution_same_init_le hL_S hL_Γ hΓ_meas
    (aestronglyMeasurable_globalParamInput hdt hb p _) hΓ_bdd
    (exists_norm_globalParamInput_le hdt hb p) hS hS_tilde (timeGrid_mem_Icc hdt hm)

/-- **Source 2 discrete telescoping bound (surrogate vs. modified system).**
For any modified-system trajectory $\tilde{\mathbf{S}}$ on $[0, t_{N_T}]$ ($\Delta t > 0$) and
any discrete predictor sequence $\hat{\mathbf{S}} : \mathbb{N} \to E$, the error at every grid
point $m \le N_T$ is bounded by the exponentially propagated initial discrepancy plus the
exponentially weighted sum of one-step local-flow defects. -/
theorem norm_modified_sub_predictor_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS_tilde : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀
      (timeGrid dt nT) S_tilde)
    (S_hat : ℕ → E) (m : ℕ) (hm : m ≤ nT) :
    ‖S_tilde (timeGrid dt m) - S_hat m‖ ≤
      Real.exp (L_S * timeGrid dt m) * ‖S₀ - S_hat 0‖ +
        ∑ j : Fin m,
          Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt) *
            ‖localParamFlow Φ dt b hΦ hL_S hb hdt.le (S_hat j.val) (p (Fin.castLE hm j)) -
              S_hat (j.val + 1)‖ := by
  induction m with
  | zero =>
      rw [timeGrid_zero, hS_tilde.initial, mul_zero, Real.exp_zero, one_mul, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero]
  | succ m ih =>
      have hm_lt : m < nT := Nat.lt_of_succ_le hm
      let k : Fin nT := ⟨m, hm_lt⟩
      let Φ_loc : E → (Fin nPar → ℝ) → E := localParamFlow Φ dt b hΦ hL_S hb hdt.le
      have hstep_sol : S_tilde (timeGrid dt (m + 1)) = Φ_loc (S_tilde (timeGrid dt m)) (p k) :=
        modified_solution_step_eq_localParamFlow Φ dt b hΦ hL_S hb hdt hS_tilde k
      have hlip :
          ‖Φ_loc (S_tilde (timeGrid dt m)) (p k) - Φ_loc (S_hat m) (p k)‖ ≤
            Real.exp (L_S * dt) * ‖S_tilde (timeGrid dt m) - S_hat m‖ := by
        have hL := (lipschitzWith_localParamFlow Φ dt b hΦ hL_S hb hdt.le (p k)).dist_le_mul
          (S_tilde (timeGrid dt m)) (S_hat m)
        simpa only [dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)] using hL
      have htri :
          ‖S_tilde (timeGrid dt (m + 1)) - S_hat (m + 1)‖ ≤
            Real.exp (L_S * dt) * ‖S_tilde (timeGrid dt m) - S_hat m‖ +
              ‖Φ_loc (S_hat m) (p k) - S_hat (m + 1)‖ := by
        rw [hstep_sol]
        calc
          ‖Φ_loc (S_tilde (timeGrid dt m)) (p k) - S_hat (m + 1)‖
              = ‖(Φ_loc (S_tilde (timeGrid dt m)) (p k) - Φ_loc (S_hat m) (p k)) +
                  (Φ_loc (S_hat m) (p k) - S_hat (m + 1))‖ := by abel_nf
          _ ≤ ‖Φ_loc (S_tilde (timeGrid dt m)) (p k) - Φ_loc (S_hat m) (p k)‖ +
                ‖Φ_loc (S_hat m) (p k) - S_hat (m + 1)‖ := norm_add_le _ _
          _ ≤ Real.exp (L_S * dt) * ‖S_tilde (timeGrid dt m) - S_hat m‖ +
                ‖Φ_loc (S_hat m) (p k) - S_hat (m + 1)‖ := add_le_add hlip le_rfl
      have himul := mul_le_mul_of_nonneg_left (ih hm_lt.le) (Real.exp_nonneg ((L_S : ℝ) * dt))
      have hinit_exp :
          Real.exp ((L_S : ℝ) * dt) * (Real.exp ((L_S : ℝ) * timeGrid dt m) * ‖S₀ - S_hat 0‖) =
            Real.exp ((L_S : ℝ) * timeGrid dt (m + 1)) * ‖S₀ - S_hat 0‖ := by
        rw [← mul_assoc, ← Real.exp_add, timeGrid_succ]
        congr 2
        ring
      have hsum_exp :
          Real.exp ((L_S : ℝ) * dt) *
              (∑ j : Fin m,
                Real.exp ((L_S : ℝ) * ((m - 1 - j.val : ℕ) : ℝ) * dt) *
                  ‖Φ_loc (S_hat j.val) (p (Fin.castLE hm_lt.le j)) - S_hat (j.val + 1)‖) =
            ∑ j : Fin m,
              Real.exp ((L_S : ℝ) * (((m + 1) - 1 - j.val : ℕ) : ℝ) * dt) *
                ‖Φ_loc (S_hat j.val) (p (Fin.castLE hm (Fin.castSucc j))) -
                  S_hat (j.val + 1)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnat : (m + 1) - 1 - j.val = (m - 1 - j.val) + 1 := by omega
        have hcast :
            (((m + 1) - 1 - j.val : ℕ) : ℝ) = ((m - 1 - j.val : ℕ) : ℝ) + 1 := by
          rw [hnat, Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, ← Real.exp_add, hcast]
        congr 2
        ring
      have hsplit :
          (∑ j : Fin (m + 1),
            Real.exp ((L_S : ℝ) * (((m + 1) - 1 - j.val : ℕ) : ℝ) * dt) *
              ‖Φ_loc (S_hat j.val) (p (Fin.castLE hm j)) - S_hat (j.val + 1)‖) =
            (∑ j : Fin m,
              Real.exp ((L_S : ℝ) * (((m + 1) - 1 - j.val : ℕ) : ℝ) * dt) *
                ‖Φ_loc (S_hat j.val) (p (Fin.castLE hm (Fin.castSucc j))) -
                  S_hat (j.val + 1)‖) +
              ‖Φ_loc (S_hat m) (p k) - S_hat (m + 1)‖ := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, mul_zero,
          zero_mul, Real.exp_zero, one_mul]
        rfl
      rw [mul_add, hinit_exp, hsum_exp] at himul
      have hcomb := htri.trans (add_le_add himul le_rfl)
      rw [add_assoc, ← hsplit] at hcomb
      exact hcomb

/-- Auxiliary exponential geometric-sum identity for uniform step defects. -/
private theorem sum_exp_rev_eq_geom_sum (L_S dt : ℝ) (m : ℕ) :
    (∑ j : Fin m, Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt)) =
      ∑ i ∈ Finset.range m, (Real.exp (L_S * dt)) ^ i := by
  let e : Fin m ≃ Fin m := Fin.revPerm
  have h1 :
      (∑ j : Fin m, Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt)) =
        ∑ j : Fin m, Real.exp (L_S * dt) ^ j.val := by
    refine Fintype.sum_equiv e _ (fun j ↦ Real.exp (L_S * dt) ^ j.val) fun j ↦ ?_
    change Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt) =
      Real.exp (L_S * dt) ^ (m - (j.val + 1))
    rw [← Real.exp_nat_mul]
    have hnat : m - 1 - j.val = m - (j.val + 1) := by omega
    rw [hnat]
    congr 1
    ring
  rw [h1, Fin.sum_univ_eq_sum_range]

/-- **Uniform one-step defect bound for Source 2.**
If every one-step local-flow defect of `S_hat` is bounded by `δ ≥ 0`, then the Source 2 error
at step $m \le N_T$ is bounded using the finite geometric sum
$\sum_{i=0}^{m-1} \mathrm{e}^{i L_S \Delta t}$. -/
theorem norm_modified_sub_predictor_uniform_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS_tilde : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀
      (timeGrid dt nT) S_tilde)
    (S_hat : ℕ → E) (m : ℕ) (hm : m ≤ nT) {δ : ℝ}
    (hδ : ∀ j : Fin m,
      ‖localParamFlow Φ dt b hΦ hL_S hb hdt.le (S_hat j.val) (p (Fin.castLE hm j)) -
        S_hat (j.val + 1)‖ ≤ δ) :
    ‖S_tilde (timeGrid dt m) - S_hat m‖ ≤
      Real.exp (L_S * timeGrid dt m) * ‖S₀ - S_hat 0‖ +
        (∑ i ∈ Finset.range m, (Real.exp (L_S * dt)) ^ i) * δ := by
  refine (norm_modified_sub_predictor_le Φ dt b hΦ hL_S hb hdt hS_tilde S_hat m hm).trans ?_
  gcongr 1
  rw [← sum_exp_rev_eq_geom_sum (L_S : ℝ) dt m, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hδ j) (Real.exp_nonneg _)

/-- Closed-form geometric-series Source 2 bound when $L_S > 0$ and $\Delta t > 0$:
the geometric factor equals $(\mathrm{e}^{L_S t_m} - 1) / (\mathrm{e}^{L_S \Delta t} - 1)$. -/
theorem norm_modified_sub_predictor_geom_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hL_pos : 0 < L_S) (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS_tilde : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀
      (timeGrid dt nT) S_tilde)
    (S_hat : ℕ → E) (m : ℕ) (hm : m ≤ nT) {δ : ℝ}
    (hδ : ∀ j : Fin m,
      ‖localParamFlow Φ dt b hΦ hL_S hb hdt.le (S_hat j.val) (p (Fin.castLE hm j)) -
        S_hat (j.val + 1)‖ ≤ δ) :
    ‖S_tilde (timeGrid dt m) - S_hat m‖ ≤
      Real.exp (L_S * timeGrid dt m) * ‖S₀ - S_hat 0‖ +
        (Real.exp (L_S * timeGrid dt m) - 1) / (Real.exp (L_S * dt) - 1) * δ := by
  have hx_gt_one : 1 < Real.exp ((L_S : ℝ) * dt) :=
    Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hL_pos) hdt)
  have hne : Real.exp ((L_S : ℝ) * dt) - 1 ≠ 0 := sub_ne_zero.mpr hx_gt_one.ne'
  have hgeom :
      (∑ i ∈ Finset.range m, (Real.exp ((L_S : ℝ) * dt)) ^ i) =
        (Real.exp ((L_S : ℝ) * timeGrid dt m) - 1) / (Real.exp ((L_S : ℝ) * dt) - 1) := by
    rw [eq_div_iff hne, geom_sum_mul, ← Real.exp_nat_mul, timeGrid_def]
    congr 2
    ring
  rw [← hgeom]
  exact norm_modified_sub_predictor_uniform_le Φ dt b hΦ hL_S hb hdt hS_tilde S_hat m hm hδ

/-- **Combined Two-Source Global Prediction Error Bound Theorem.**
Combines Source 1 (parameterization approximation error between the true solution $\mathbf{S}$
driven by $\Gamma$ and the modified-system trajectory $\tilde{\mathbf{S}}$ driven by
`globalParamInput dt b p`) and Source 2 (discrete telescoping DMD surrogate error between
$\tilde{\mathbf{S}}$ and `onlineStatePred g_inv V K_r y_r0`) via the triangle inequality for
all $m \le N_T$. -/
theorem norm_true_sub_onlineStatePred_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S L_Γ : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {Γ : ℝ → U} {S₀ : E} {S : ℝ → E}
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid dt nT))))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 (timeGrid dt nT), ‖Γ t‖ ≤ M)
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S)
    (p : Fin nT → Fin nPar → ℝ)
    (g_inv : (Fin N → ℝ) → E) (V : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ) (y_r0 : Fin r → ℝ) (m : ℕ) (hm : m ≤ nT) :
    ‖S (timeGrid dt m) - onlineStatePred g_inv V K_r y_r0 m‖ ≤
      Real.exp (L_S * timeGrid dt m) *
          (L_Γ * ∫ τ in (0 : ℝ)..timeGrid dt m, ‖Γ τ - globalParamInput dt b p τ‖) +
        (Real.exp (L_S * timeGrid dt m) * ‖S₀ - onlineStatePred g_inv V K_r y_r0 0‖ +
          ∑ j : Fin m,
            Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt) *
              ‖localParamFlow Φ dt b hΦ hL_S hb hdt.le
                  (onlineStatePred g_inv V K_r y_r0 j.val) (p (Fin.castLE hm j)) -
                onlineStatePred g_inv V K_r y_r0 (j.val + 1)‖) := by
  obtain ⟨S_tilde, hS_tilde⟩ :=
    exists_modified_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt.le S₀ p
  have h1 := norm_true_sub_modified_le Φ dt b hL_S hL_Γ hb hdt.le hΓ_meas hΓ_bdd hS hS_tilde m hm
  have h2 := norm_modified_sub_predictor_le Φ dt b hΦ hL_S hb hdt hS_tilde
    (onlineStatePred g_inv V K_r y_r0) m hm
  calc
    ‖S (timeGrid dt m) - onlineStatePred g_inv V K_r y_r0 m‖
        = ‖(S (timeGrid dt m) - S_tilde (timeGrid dt m)) +
            (S_tilde (timeGrid dt m) - onlineStatePred g_inv V K_r y_r0 m)‖ := by abel_nf
    _ ≤ ‖S (timeGrid dt m) - S_tilde (timeGrid dt m)‖ +
          ‖S_tilde (timeGrid dt m) - onlineStatePred g_inv V K_r y_r0 m‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- Specialization of `norm_true_sub_onlineStatePred_le` when initial state reconstruction is
exact (`onlineStatePred_zero_eq`), eliminating the initial-condition error term. -/
theorem norm_true_sub_onlineStatePred_le_of_init {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U) {L_S L_Γ : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {Γ : ℝ → U} {S₀ : E} {S : ℝ → E}
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid dt nT))))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 (timeGrid dt nT), ‖Γ t‖ ≤ M)
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S)
    (p : Fin nT → Fin nPar → ℝ)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (hy0 : y_r0 = (V 0)ᵀ *ᵥ evalObservables g S₀)
    (hrange : evalObservables g S₀ ∈ LinearMap.range (V 0).mulVecLin)
    (hV₀ : (V 0)ᵀ * V 0 = 1) (m : ℕ) (hm : m ≤ nT) :
    ‖S (timeGrid dt m) - onlineStatePred g_inv V K_r y_r0 m‖ ≤
      Real.exp (L_S * timeGrid dt m) *
          (L_Γ * ∫ τ in (0 : ℝ)..timeGrid dt m, ‖Γ τ - globalParamInput dt b p τ‖) +
        ∑ j : Fin m,
          Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt) *
            ‖localParamFlow Φ dt b hΦ hL_S hb hdt.le
                (onlineStatePred g_inv V K_r y_r0 j.val) (p (Fin.castLE hm j)) -
              onlineStatePred g_inv V K_r y_r0 (j.val + 1)‖ := by
  have h0 : onlineStatePred g_inv V K_r y_r0 0 = S₀ :=
    onlineStatePred_zero_eq g g_inv hg_inv S₀ V K_r hy0 hrange hV₀
  have h := norm_true_sub_onlineStatePred_le Φ dt b hΦ hL_S hL_Γ hb hdt hΓ_meas hΓ_bdd hS p
    g_inv V K_r y_r0 m hm
  rwa [h0, sub_self, norm_zero, mul_zero, zero_add] at h

/-- **Observable-space decoder stability lemma.**
When $\mathbf{g}^{-1}$ is a $L_{\mathrm{inv}}$-Lipschitz left inverse of `evalObservables g`,
state discrepancies against $\mathbf{g}^{-1}(\mathbf{y})$ are bounded by $L_{\mathrm{inv}}$
times the observable-space norm discrepancy. -/
theorem norm_sub_g_inv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {L_inv : ℝ≥0} (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x) (hg_lip : LipschitzWith L_inv g_inv)
    (x : E) (y : Fin N → ℝ) :
    ‖x - g_inv y‖ ≤ L_inv * ‖evalObservables g x - y‖ := by
  have h := hg_lip.dist_le_mul (evalObservables g x) y
  simpa only [hg_inv x, dist_eq_norm] using h

/-- **Observable-space one-step defect lemma.**
For a $L_{\mathrm{inv}}$-Lipschitz left inverse $\mathbf{g}^{-1}$ of `evalObservables g`, the
one-step state surrogate defect is bounded by $L_{\mathrm{inv}}$ times the observable-space
discrepancy between `evalObservables g (localParamFlow ... x p_k)` and
`onlineObservablePred V K_r y_r0 (j + 1)`. -/
theorem norm_localParamFlow_sub_onlineStatePred_step_le {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nPar N r : ℕ} {L_S L_inv : ℝ≥0} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U)
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x) (hg_lip : LipschitzWith L_inv g_inv)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (x : E) (p_k : Fin nPar → ℝ) (j : ℕ) :
    ‖localParamFlow Φ dt b hΦ hL_S hb hdt x p_k - onlineStatePred g_inv V K_r y_r0 (j + 1)‖ ≤
      L_inv *
        ‖evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt x p_k) -
          onlineObservablePred V K_r y_r0 (j + 1)‖ := by
  rw [onlineStatePred_def]
  exact norm_sub_g_inv_le_of_lipschitzWith g g_inv hg_inv hg_lip _ _

/-- Three-way splitting of the observable-space one-step defect through any finite-dimensional
Koopman matrix $\mathbf{K}_j$ into Koopman closure residual, decoder right-inverse residual,
and reduced-order Galerkin projection/interpolation residual. -/
theorem norm_observable_step_defect_decomp {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nPar N r : ℕ} {L_S : ℝ≥0} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U)
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (K_j : Matrix (Fin N) (Fin N) ℝ) (p_k : Fin nPar → ℝ) (j : ℕ) :
    let S_hat := onlineStatePred g_inv V K_r y_r0
    let y_hat := onlineObservablePred V K_r y_r0
    let y_r := onlineReducedRollout K_r y_r0
    ‖evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt (S_hat j) p_k) -
        y_hat (j + 1)‖ ≤
      ‖evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt (S_hat j) p_k) -
          K_j *ᵥ evalObservables g (S_hat j)‖ +
        ‖K_j *ᵥ (evalObservables g (S_hat j) - y_hat j)‖ +
        ‖K_j *ᵥ (V j *ᵥ y_r j) - V (j + 1) *ᵥ (K_r j *ᵥ y_r j)‖ := by
  intro S_hat y_hat y_r
  have hsplit :
      evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt (S_hat j) p_k) - y_hat (j + 1) =
        (evalObservables g (localParamFlow Φ dt b hΦ hL_S hb hdt (S_hat j) p_k) -
            K_j *ᵥ evalObservables g (S_hat j)) +
          K_j *ᵥ (evalObservables g (S_hat j) - y_hat j) +
          (K_j *ᵥ (V j *ᵥ y_r j) - V (j + 1) *ᵥ (K_r j *ᵥ y_r j)) := by
    rw [Matrix.mulVec_sub]
    change _ = _ + (K_j *ᵥ evalObservables g (S_hat j) - K_j *ᵥ (V j *ᵥ y_r j)) +
      (K_j *ᵥ (V j *ᵥ y_r j) - y_hat (j + 1))
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- **Two-source global error bound in terms of observable-space one-step defects.**
Substitutes `norm_localParamFlow_sub_onlineStatePred_step_le` into
`norm_true_sub_onlineStatePred_le` when $\mathbf{g}^{-1}$ is an $L_{\mathrm{inv}}$-Lipschitz
left inverse of `evalObservables g`. -/
theorem norm_true_sub_onlineStatePred_le_observable_defect {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {nT nPar N r : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U)
    {L_S L_Γ L_inv : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 < dt)
    {Γ : ℝ → U} {S₀ : E} {S : ℝ → E}
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid dt nT))))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 (timeGrid dt nT), ‖Γ t‖ ≤ M)
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S)
    (p : Fin nT → Fin nPar → ℝ)
    (g : Fin N → E → ℝ) (g_inv : (Fin N → ℝ) → E)
    (hg_inv : ∀ x, g_inv (evalObservables g x) = x) (hg_lip : LipschitzWith L_inv g_inv)
    (V : ℕ → Matrix (Fin N) (Fin r) ℝ) (K_r : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (y_r0 : Fin r → ℝ) (m : ℕ) (hm : m ≤ nT) :
    ‖S (timeGrid dt m) - onlineStatePred g_inv V K_r y_r0 m‖ ≤
      Real.exp (L_S * timeGrid dt m) *
          (L_Γ * ∫ τ in (0 : ℝ)..timeGrid dt m, ‖Γ τ - globalParamInput dt b p τ‖) +
        (Real.exp (L_S * timeGrid dt m) * ‖S₀ - onlineStatePred g_inv V K_r y_r0 0‖ +
          ∑ j : Fin m,
            Real.exp (L_S * ((m - 1 - j.val : ℕ) : ℝ) * dt) *
              (L_inv *
                ‖evalObservables g
                    (localParamFlow Φ dt b hΦ hL_S hb hdt.le
                      (onlineStatePred g_inv V K_r y_r0 j.val) (p (Fin.castLE hm j))) -
                  onlineObservablePred V K_r y_r0 (j.val + 1)‖)) := by
  refine (norm_true_sub_onlineStatePred_le Φ dt b hΦ hL_S hL_Γ hb hdt hΓ_meas hΓ_bdd hS p
    g_inv V K_r y_r0 m hm).trans ?_
  gcongr with j
  exact norm_localParamFlow_sub_onlineStatePred_step_le Φ dt b hΦ hL_S hb hdt.le g g_inv hg_inv
    hg_lip V K_r y_r0 (onlineStatePred g_inv V K_r y_r0 _) (p (Fin.castLE hm _)) _

end TwoSourceErrorDecomposition

/-! ### 5. Intended-Domain Nonautonomous 3 x 2 Benchmark Instantiation -/

section BenchmarkInstantiation

/-- Benchmark nonautonomous vector field $\mathbf{S}' = -\mathbf{S} + u [1, 1]^\top$ on
`StateSpace 2`. -/
noncomputable def benchPhi (x : StateSpace 2) (u : ℝ) : StateSpace 2 :=
  -x + u • WithLp.toLp 2 ![1, 1]

/-- Three-observable lifting dictionary $[S_0, S_1, 1]^\top$ on `StateSpace 2`. -/
noncomputable def benchDict : Fin 3 → StateSpace 2 → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun _ ↦ 1]

/-- Left-inverse observable state decoder mapping $[y_0, y_1, y_2]^\top$ to $[y_0, y_1]^\top$ in
`StateSpace 2`. -/
noncomputable def benchGInv (y : Fin 3 → ℝ) : StateSpace 2 :=
  WithLp.toLp 2 ![y 0, y 1]

/-- Orthonormal $3 \times 2$ Koopman-invariant reduced-order basis for the symmetric
diagonal subspace of `benchPhi`. -/
noncomputable def benchROB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1 / √2, 0], ![1 / √2, 0], ![0, 1]]

private noncomputable def benchKoopman (dt c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.exp (-dt), 0, c], ![0, Real.exp (-dt), c], ![0, 0, 1]]

private theorem bench_localParamFlow_eq {nPar : ℕ} (b : Fin nPar → ℝ → ℝ)
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 (1 / 2)))
    (hb_cont : ∀ j, Continuous (b j))
    (hΦ : Continuous (uncurry benchPhi))
    (hL_S : ∀ u, LipschitzWith 1 (fun x ↦ benchPhi x u))
    (x₀ : StateSpace 2) (p_k : Fin nPar → ℝ) :
    localParamFlow benchPhi (1 / 2) b hΦ hL_S hb (by norm_num) x₀ p_k =
      Real.exp (-(1 / 2 : ℝ)) • x₀ +
        (Real.exp (-(1 / 2 : ℝ)) *
          ∫ τ in (0 : ℝ)..(1 / 2), Real.exp τ * localParamInput b p_k τ) •
            WithLp.toLp 2 ![1, 1] := by
  let v₀ : StateSpace 2 := WithLp.toLp 2 ![1, 1]
  let f : ℝ → ℝ := localParamInput b p_k
  let I : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp τ * f τ
  let c : ℝ → ℝ := fun t ↦ Real.exp (-t) * I t
  let sol : ℝ → StateSpace 2 := fun t ↦ Real.exp (-t) • x₀ + c t • v₀
  have hf_cont : Continuous f := continuous_localParamInput hb_cont p_k
  have hint_cont : Continuous (fun τ ↦ Real.exp τ * f τ) := Real.continuous_exp.mul hf_cont
  have hI_cont : Continuous I := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hderiv : HasDerivAt I (Real.exp t * f t) t :=
      (intervalIntegral.integral_hasStrictDerivAt_right (hint_cont.intervalIntegrable 0 t)
        (hint_cont.stronglyMeasurableAtFilter volume (nhds t)) hint_cont.continuousAt).hasDerivAt
    exact hderiv.continuousAt
  have hsol_cont : Continuous sol :=
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const).add
      (((Real.continuous_exp.comp continuous_neg).mul hI_cont).smul continuous_const)
  have hΦ_cont : ContinuousOn (fun τ ↦ benchPhi (sol τ) (f τ)) (Icc 0 (1 / 2)) :=
    (hΦ.comp (hsol_cont.prodMk hf_cont)).continuousOn
  have hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt sol (benchPhi (sol t) (f t)) t := by
    intro t _
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hI_deriv : HasDerivAt I (Real.exp t * f t) t :=
      (intervalIntegral.integral_hasStrictDerivAt_right (hint_cont.intervalIntegrable 0 t)
        (hint_cont.stronglyMeasurableAtFilter volume (nhds t)) hint_cont.continuousAt).hasDerivAt
    have hc_deriv : HasDerivAt c (-c t + f t) t := by
      have hm := hexp_neg.mul hI_deriv
      convert hm using 1
      have h1 : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp only [c]
      linear_combination (f t) * h1.symm
    have hs := (hexp_neg.smul_const x₀).add (hc_deriv.smul_const v₀)
    convert hs using 1
    simp only [benchPhi, sol, v₀]
    rw [neg_add, add_smul, neg_smul (Real.exp (-t)), neg_smul (c t), add_assoc]
  have hsol_zero : sol 0 = x₀ := by simp [sol, c, I]
  have hODE : IsNonautonomousODESolution benchPhi f x₀ (1 / 2) sol :=
    isNonautonomousODESolution_of_hasDerivAt hsol_zero hΦ_cont hderiv
  exact localParamFlow_eq_of_isNonautonomousODESolution benchPhi (1 / 2) b hΦ hL_S hb
    (by norm_num) hODE

/-- **Non-degenerate intended-domain benchmark on `StateSpace 2`.**
Instantiates `benchPhi` ($\mathbf{S}' = -\mathbf{S} + \Gamma(t)[1,1]^\top$) with quadratic
external input $\Gamma(t) = t^2$, step size $\Delta t = 1/2$, horizon $N_T = 2$, two-node
Lagrange local basis on $[0, 1/2]$, $3$-observable dictionary $\mathbf{g}(\mathbf{S}) =
[S_0, S_1, 1]^\top$, $3 \times 2$ Koopman-invariant Stiefel ROB $\mathbf{V} \in
\mathcal{ST}(2, 3)$, exact rank-$2$ snapshot SVD (`IsExactRankRSVD`), exact DMD recovery of
`reducedKoopmanOp`, exact modified-grid state reconstruction
`onlineStatePred_eq_modified_solution_grid_of_invariant`, and the two-source global error
inequality `norm_true_sub_onlineStatePred_le`. -/
theorem exists_online_nonautonomous_three_by_two_benchmark :
    let nodes : Fin 2 → ℝ := ![0, 1 / 2]
    let b : Fin 2 → ℝ → ℝ := lagrangeLocalBasis nodes
    let Γ : ℝ → ℝ := fun t ↦ t ^ 2
    let p : Fin 2 → Fin 2 → ℝ := fun k j ↦ Γ (timeGrid (1 / 2) k.val + nodes j)
    let S₀ : StateSpace 2 := WithLp.toLp 2 ![1, 1]
    let y_r0 : Fin 2 → ℝ := benchROBᵀ *ᵥ evalObservables benchDict S₀
    let snaps : Fin 2 → StateSpace 2 := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, -1]]
    let Y₁ : Matrix (Fin 3) (Fin 2) ℝ := dmdSnapshotMatrix benchDict snaps
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, √2]]
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1 / √2, 1 / √2], ![-1 / √2, 1 / √2]]
    ∃ (hΦ : Continuous (uncurry benchPhi))
      (hL_S : ∀ u, LipschitzWith 1 (fun x ↦ benchPhi x u))
      (hb : ∀ j, ContinuousOn (b j) (Icc 0 (1 / 2)))
      (S S_tilde : ℝ → StateSpace 2)
      (K : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (K_r : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      IsNonautonomousODESolution benchPhi Γ S₀ (timeGrid (1 / 2) 2) S ∧
      IsNonautonomousODESolution benchPhi (globalParamInput (1 / 2) b p) S₀
        (timeGrid (1 / 2) 2) S_tilde ∧
      (∀ k : Fin 2, ∀ x : StateSpace 2,
        evalObservables benchDict
            (localParamFlow benchPhi (1 / 2) b hΦ hL_S hb (by norm_num) x (p k)) =
          K k *ᵥ evalObservables benchDict x) ∧
      IsExactRankRSVD Y₁ benchROB Sigma Z ∧
      (∀ k : Fin 2,
        dmdReducedOp benchROB (K k * Y₁) Z Sigma = reducedKoopmanOp benchROB (K k)) ∧
      (∀ m ≤ 2,
        onlineStatePred benchGInv (fun _ ↦ benchROB) K_r y_r0 m =
          S_tilde (timeGrid (1 / 2) m)) ∧
      (∀ m ≤ 2,
        ‖S (timeGrid (1 / 2) m) - onlineStatePred benchGInv (fun _ ↦ benchROB) K_r y_r0 m‖ ≤
          Real.exp (1 * timeGrid (1 / 2) m) *
            ((√2).toNNReal *
              ∫ τ in (0 : ℝ)..timeGrid (1 / 2) m, ‖Γ τ - globalParamInput (1 / 2) b p τ‖)) := by
  intro nodes b Γ p S₀ y_r0 snaps Y₁ Sigma Z
  have hdt : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by field_simp [h2]; exact hsq2.symm
  have hΦ : Continuous (uncurry benchPhi) := by
    change Continuous fun q : StateSpace 2 × ℝ ↦ -q.1 + q.2 • WithLp.toLp 2 ![1, 1]
    fun_prop
  have hL_S : ∀ u, LipschitzWith 1 (fun x ↦ benchPhi x u) := fun u ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simp only [benchPhi, NNReal.coe_one, one_mul, dist_eq_norm]
      rw [show -x₁ + u • WithLp.toLp 2 ![1, 1] - (-x₂ + u • WithLp.toLp 2 ![1, 1]) =
          -(x₁ - x₂) by abel, norm_neg]
  have hv_norm : ‖(WithLp.toLp 2 ![1, 1] : StateSpace 2)‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]; norm_num
  have hL_Γ : ∀ x, LipschitzWith (√2).toNNReal (fun u ↦ benchPhi x u) := fun x ↦
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      simp only [benchPhi, Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm]
      rw [show -x + u₁ • WithLp.toLp 2 ![1, 1] - (-x + u₂ • WithLp.toLp 2 ![1, 1]) =
          (u₁ - u₂) • WithLp.toLp 2 ![1, 1] by rw [sub_smul]; abel,
        norm_smul, hv_norm, Real.norm_eq_abs, mul_comm]
  have hb_cont : ∀ j, Continuous (b j) := continuous_lagrangeLocalBasis nodes
  have hb : ∀ j, ContinuousOn (b j) (Icc 0 (1 / 2)) :=
    continuousOn_lagrangeLocalBasis nodes (1 / 2)
  have hΓ_cont : Continuous Γ := by dsimp only [Γ]; fun_prop
  have hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid (1 / 2) 2))) :=
    hΓ_cont.aestronglyMeasurable
  have hΓ_bdd := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (timeGrid (1 / 2) 2)) hΓ_cont.continuousOn
  obtain ⟨S, hS⟩ := exists_isNonautonomousODESolution (timeGrid_nonneg hdt.le 2) hΦ hL_S
    hΓ_meas hΓ_bdd S₀
  obtain ⟨S_tilde, hS_tilde⟩ := exists_modified_isNonautonomousODESolution benchPhi (1 / 2) b
    hΦ hL_S hb hdt.le S₀ p
  let c : Fin 2 → ℝ := fun k ↦
    Real.exp (-(1 / 2 : ℝ)) *
      ∫ τ in (0 : ℝ)..(1 / 2), Real.exp τ * localParamInput b (p k) τ
  let K : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦ benchKoopman (1 / 2) (c k)
  let K_r : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
    if h : j < 2 then reducedKoopmanOp benchROB (K ⟨j, h⟩) else 0
  have hK : ∀ k : Fin 2, ∀ x : StateSpace 2,
      evalObservables benchDict
          (localParamFlow benchPhi (1 / 2) b hΦ hL_S hb hdt.le x (p k)) =
        K k *ᵥ evalObservables benchDict x := by
    intro k x
    rw [bench_localParamFlow_eq b hb hb_cont hΦ hL_S x (p k)]
    ext i
    fin_cases i <;>
      simp [benchDict, K, benchKoopman, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hV_orth : benchROBᵀ * benchROB = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchROB, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [h2]
    linarith [hsq2]
  have hZ_orth : Zᵀ * Z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
    all_goals rw [inv_pow, hsq2]; norm_num
  have hSVD : IsExactRankRSVD Y₁ benchROB Sigma Z := by
    rw [isExactRankRSVD_iff]
    refine ⟨by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_orth,
      by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hZ_orth, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : Sigma.det = 2 * √2 := by simp [Sigma, Matrix.det_fin_two]
      rw [hdet, isUnit_iff_ne_zero]
      exact mul_ne_zero two_ne_zero h2
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Y₁, benchDict, snaps, benchROB, Sigma, Z, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [h2]
      all_goals linarith [hsq2]
  have hdmd : ∀ k : Fin 2,
      dmdReducedOp benchROB (K k * Y₁) Z Sigma = reducedKoopmanOp benchROB (K k) :=
    fun k ↦ hSVD.dmdReducedOp_eq_reducedKoopmanOp rfl
  have hg_inv : ∀ x, benchGInv (evalObservables benchDict x) = x := by
    intro x
    ext i
    fin_cases i <;> simp [benchGInv, benchDict]
  have hrange : evalObservables benchDict S₀ ∈ LinearMap.range benchROB.mulVecLin := by
    refine ⟨![√2, 1], ?_⟩
    ext i
    fin_cases i <;> simp [benchROB, benchDict, S₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hP : benchROB * benchROBᵀ =
      Matrix.of ![![1 / 2, 1 / 2, 0], ![1 / 2, 1 / 2, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (first
        | (simp [benchROB, Matrix.mul_apply, Fin.sum_univ_two]; done)
        | simp [benchROB, Matrix.mul_apply, Fin.sum_univ_two, hinv2])
  have hV_inv : ∀ k : Fin 2, (1 - benchROB * benchROBᵀ) * K k * benchROB = 0 := by
    intro k
    rw [hP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchROB, K, benchKoopman, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hKr : ∀ k : Fin 2, K_r k.val = reducedKoopmanOp benchROB (K k) := by
    intro k
    dsimp only [K_r]
    split_ifs with h
    · rfl
    · exact absurd k.isLt h
  have hexact : ∀ m ≤ 2,
      onlineStatePred benchGInv (fun _ ↦ benchROB) K_r y_r0 m =
        S_tilde (timeGrid (1 / 2) m) :=
    fun m hm ↦ onlineStatePred_eq_modified_solution_grid_of_invariant benchPhi (1 / 2) b hΦ hL_S
      hb hdt hS_tilde benchDict benchGInv hg_inv K hK (fun _ ↦ benchROB) K_r y_r0 rfl hrange
      (fun _ ↦ hV_orth) hV_orth hV_inv hKr (fun _ ↦ rfl) m hm
  refine ⟨hΦ, hL_S, hb, S, S_tilde, K, K_r, hS, hS_tilde, hK, hSVD, hdmd, hexact, ?_⟩
  intro m hm
  have h_err := norm_true_sub_onlineStatePred_le benchPhi (1 / 2) b hΦ hL_S hL_Γ hb hdt
    hΓ_meas hΓ_bdd hS p benchGInv (fun _ ↦ benchROB) K_r y_r0 m hm
  have h0 : onlineStatePred benchGInv (fun _ ↦ benchROB) K_r y_r0 0 = S₀ := by
    rw [hexact 0 (Nat.zero_le 2), timeGrid_zero, hS_tilde.initial]
  have hsum0 :
      (∑ j : Fin m,
        Real.exp ((1 : ℝ≥0) * ((m - 1 - j.val : ℕ) : ℝ) * (1 / 2)) *
          ‖localParamFlow benchPhi (1 / 2) b hΦ hL_S hb hdt.le
              (onlineStatePred benchGInv (fun _ ↦ benchROB) K_r y_r0 j.val)
              (p (Fin.castLE hm j)) -
            onlineStatePred benchGInv (fun _ ↦ benchROB) K_r y_r0 (j.val + 1)‖) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_le : j.val ≤ 2 := (Nat.lt_of_lt_of_le j.isLt hm).le
    have hj1_le : j.val + 1 ≤ 2 := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le j.isLt hm)
    rw [hexact j.val hj_le, hexact (j.val + 1) hj1_le]
    have hstep := modified_solution_step_eq_localParamFlow benchPhi (1 / 2) b hΦ hL_S hb hdt
      hS_tilde (Fin.castLE hm j)
    change S_tilde (timeGrid (1 / 2) (j.val + 1)) =
      localParamFlow benchPhi (1 / 2) b hΦ hL_S hb hdt.le (S_tilde (timeGrid (1 / 2) j.val))
        (p (Fin.castLE hm j)) at hstep
    rw [← hstep, sub_self, norm_zero, mul_zero]
  rw [h0, sub_self, norm_zero, mul_zero, zero_add, hsum0, add_zero] at h_err
  simpa only [NNReal.coe_one] using h_err

end BenchmarkInstantiation

end Papers.arxiv_2306_15618
