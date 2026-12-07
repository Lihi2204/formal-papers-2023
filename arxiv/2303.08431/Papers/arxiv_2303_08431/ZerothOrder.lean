module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.BellmanDefs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Zeroth-Order Policy Gradient Estimator and Update Iterations

This module formalizes the model-free zeroth-order policy gradient estimator (Algorithm 1),
uniform sphere perturbation measure primitives, and policy-gradient update iterations from
`arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.policyDim`, `finrank_policyMatrix`,
  `nontrivial_policyMatrix_of_pos`: policy parameter dimension `D̂ = p * (n + d)`.
* `Papers.arxiv_2303_08431.sphereMeasure`, `isProbabilityMeasure_sphereMeasure`,
  `ae_norm_eq_of_sphereMeasure`: uniform sphere perturbation measure `Sphere(r)`.
* `Papers.arxiv_2303_08431.pertPolicy`, `truncRolloutCost`, `truncExpectedCost`, `zoGradEst`,
  `pgStep`, `pgIter`, `zoPgIter`: Algorithm 1 rollout estimator and policy-gradient iterates.

## Source correspondence

* `arxiv.tex`, Algorithm 1
  (`\label{alg:policy gradient estimation}`, lines 224--264) and Section 6.7
  (`arxiv.tex:1241--1314`), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2303_08431

/-! ### 1. Algorithm 1 Primitives and Policy-Gradient Update Rule -/

/-- Policy parameter dimension `D̂ = p * (n + d)` (`arxiv.tex:237, 1248`). -/
def policyDim (p n d : ℕ) : ℕ :=
  p * (n + d)

theorem policyDim_def (p n d : ℕ) : policyDim p n d = p * (n + d) := by
  rfl

/-- Real vector-space dimension of the combined policy space `ℝ^{p × (n + d)}`. -/
@[simp]
theorem finrank_policyMatrix (p n d : ℕ) :
    Module.finrank ℝ (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) = policyDim p n d := by
  rw [policyDim_def, Module.finrank_matrix, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one]

/-- When `1 ≤ policyDim p n d`, the policy matrix space is nontrivial. -/
theorem nontrivial_policyMatrix_of_pos {p n d : ℕ} (hD : 1 ≤ policyDim p n d) :
    Nontrivial (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) := by
  have hpos : 0 < Module.finrank ℝ (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) := by
    rw [finrank_policyMatrix]
    omega
  exact (Module.finrank_pos_iff (R := ℝ) (M := Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)).mp hpos

/-- Uniform probability distribution `Sphere(r)` on the sphere of radius `r` centered at `0` in a
finite-dimensional real inner product space `E`, obtained as the pushforward of
`TauCeti.Probability.uniformSphereMeasure E` under `s ↦ r • (s : E)` (`arxiv.tex:229, 1260`). -/
def sphereMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (r : ℝ) : Measure E :=
  (TauCeti.Probability.uniformSphereMeasure E).map fun s : Metric.sphere (0 : E) 1 ↦ r • (s : E)

theorem sphereMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (r : ℝ) :
    sphereMeasure E r =
      (TauCeti.Probability.uniformSphereMeasure E).map
        fun s : Metric.sphere (0 : E) 1 ↦ r • (s : E) := by
  rfl

theorem isProbabilityMeasure_sphereMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (r : ℝ) :
    IsProbabilityMeasure (sphereMeasure E r) :=
  ⟨by
    have hm : Measurable fun s : Metric.sphere (0 : E) 1 ↦ r • (s : E) :=
      (continuous_const.smul continuous_subtype_val).measurable
    rw [sphereMeasure_def, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

theorem ae_norm_eq_of_sphereMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ u ∂sphereMeasure E r, ‖u‖ = r := by
  rw [sphereMeasure_def]
  have hm : AEMeasurable (fun s : Metric.sphere (0 : E) 1 ↦ r • (s : E))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (continuous_const.smul continuous_subtype_val).measurable.aemeasurable
  have hset : MeasurableSet {u : E | ‖u‖ = r} :=
    measurableSet_eq_fun continuous_norm.measurable measurable_const
  rw [ae_map_iff hm hset]
  exact Filter.Eventually.of_forall fun s ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr]

/-- Perturbed policy `K̂ = K + U` in Algorithm 1 (`\label{line: perturb}`, `arxiv.tex:229`). -/
def pertPolicy {p n d : ℕ} (K U : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  K + U

theorem pertPolicy_def {p n d : ℕ} (K U : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    pertPolicy K U = K + U := by
  rfl

@[simp]
theorem pertPolicy_zero {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    pertPolicy K 0 = K :=
  add_zero K

/-- Truncated `(T + 1)`-step episode rollout cost `Ĉ_j = ∑_{t=0}^T c_t` (`arxiv.tex:235`). -/
def truncRolloutCost {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1),
    stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t))

theorem truncRolloutCost_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    truncRolloutCost A B C Q R φ K x₀ T =
      ∑ t ∈ Finset.range (T + 1),
        stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t)) := by
  rfl

/-- Expected truncated rollout cost `C̃(K) = 𝔼_{x₀ ∼ μ₀}[∑_{t=0}^T c_t]` (`arxiv.tex:1287`). -/
def truncExpectedCost {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (T : ℕ) : ℝ :=
  ∫ x₀, truncRolloutCost A B C Q R φ K x₀ T ∂μ₀

theorem truncExpectedCost_def {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (T : ℕ) :
    truncExpectedCost μ₀ A B C Q R φ K T = ∫ x₀, truncRolloutCost A B C Q R φ K x₀ T ∂μ₀ := by
  rfl

/-- Algorithm 1 zeroth-order policy gradient estimator `(1 / J) ∑_{j=1}^J (D̂ / r^2) Ĉ_j U^j`
(`\label{line: gradient estimation}`, `arxiv.tex:237, 1265`). -/
def zoGradEst {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (r : ℝ) (T : ℕ)
    (U : Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : Fin J → EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  (J : ℝ)⁻¹ • ∑ j : Fin J,
    (((policyDim p n d : ℝ) / r ^ 2) *
      truncRolloutCost A B C Q R φ (K + U j) (x₀ j) T) • U j

theorem zoGradEst_def {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (r : ℝ) (T : ℕ)
    (U : Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : Fin J → EuclideanSpace ℝ (Fin n)) :
    zoGradEst A B C Q R φ K r T U x₀ =
      (J : ℝ)⁻¹ • ∑ j : Fin J,
        (((policyDim p n d : ℝ) / r ^ 2) *
          truncRolloutCost A B C Q R φ (K + U j) (x₀ j) T) • U j := by
  rfl

/-- Single policy-gradient update step `K - η • gHat` (`\label{eq:algo}`, `arxiv.tex:250`). -/
def pgStep {p n d : ℕ} (η : ℝ) (K gHat : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  K - η • gHat

theorem pgStep_def {p n d : ℕ} (η : ℝ) (K gHat : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    pgStep η K gHat = K - η • gHat := by
  rfl

/-- Policy-gradient iterate sequence `K^{(m+1)} = K^{(m)} - η gHat^{(m)}` initialized at
`K^{(0)} = Klin` (`\label{eq:algo}`, `arxiv.tex:250`). -/
def pgIter {p n d : ℕ} (η : ℝ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (gHatSeq : ℕ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ℕ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ
  | 0 => Klin
  | m + 1 => pgStep η (pgIter η Klin gHatSeq m) (gHatSeq m)

theorem pgIter_def {p n d : ℕ} (η : ℝ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (gHatSeq : ℕ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    pgIter η Klin gHatSeq = Nat.rec Klin (fun m Km ↦ pgStep η Km (gHatSeq m)) := by
  funext m; induction m with
  | zero => rfl
  | succ m ih => simp only [pgIter, ih]

@[simp]
theorem pgIter_zero {p n d : ℕ} (η : ℝ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (gHatSeq : ℕ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    pgIter η Klin gHatSeq 0 = Klin := by
  rfl

@[simp]
theorem pgIter_succ {p n d : ℕ} (η : ℝ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (gHatSeq : ℕ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (m : ℕ) :
    pgIter η Klin gHatSeq (m + 1) = pgStep η (pgIter η Klin gHatSeq m) (gHatSeq m) := by
  rfl

/-- Closed-loop zeroth-order policy-gradient iterate sequence `K^{(m)}` driven directly by
per-iteration sample batches `(U m, x₀ m)` (`\label{eq:algo}`, `arxiv.tex:250`). -/
def zoPgIter {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (η r : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (U : ℕ → Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : ℕ → Fin J → EuclideanSpace ℝ (Fin n)) :
    ℕ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ
  | 0 => Klin
  | m + 1 =>
    let Km := zoPgIter A B C Q R φ η r T Klin U x₀ m
    pgStep η Km (zoGradEst A B C Q R φ Km r T (U m) (x₀ m))

@[simp]
theorem zoPgIter_zero {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (η r : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (U : ℕ → Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : ℕ → Fin J → EuclideanSpace ℝ (Fin n)) :
    zoPgIter A B C Q R φ η r T Klin U x₀ 0 = Klin := by
  rfl

@[simp]
theorem zoPgIter_succ {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (η r : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (U : ℕ → Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : ℕ → Fin J → EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    zoPgIter A B C Q R φ η r T Klin U x₀ (m + 1) =
      pgStep η (zoPgIter A B C Q R φ η r T Klin U x₀ m)
        (zoGradEst A B C Q R φ (zoPgIter A B C Q R φ η r T Klin U x₀ m) r T (U m) (x₀ m)) := by
  rfl

end Papers.arxiv_2303_08431

end
end
