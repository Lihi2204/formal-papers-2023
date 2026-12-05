module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco García-Archilla, Volker John, Julia
   Novo, "Second order error bounds for POD-ROM methods based on first order divided
   differences", arXiv:2306.03550, https://arxiv.org/abs/2306.03550v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Papers.arxiv_2306_03550.DifferenceOperators
public import Papers.arxiv_2306_03550.PodSobolev

/-!
# Difference-Quotient POD Basis, Orthogonal Projection, and Pointwise Error Bound

Formalization of the difference-quotient snapshot ensemble, Sirovich POD correlation matrix,
orthonormal POD modes and orthogonal projection, the exact POD tail identity,
and the pointwise-in-time POD projection error bound from
García-Archilla, John, and Novo (`arXiv:2306.03550`).

## Main declarations

- `Papers.arxiv_2306_03550.PodInnerSpace`, `Papers.arxiv_2306_03550.podInner`,
  `Papers.arxiv_2306_03550.podNorm`, `Papers.arxiv_2306_03550.cSpace`:
  unified interface for the POD ambient Hilbert space $X \in \{L^2(\Omega), H_0^1(\Omega)\}$.
- `Papers.arxiv_2306_03550.diffQuotSnapshots`, `Papers.arxiv_2306_03550.podCorrelationMatrix`,
  `Papers.arxiv_2306_03550.IsPodEigenSystem`, `Papers.arxiv_2306_03550.podMode`,
  `Papers.arxiv_2306_03550.podBasis`, `Papers.arxiv_2306_03550.podSubspace`,
  `Papers.arxiv_2306_03550.podProj`:
  difference-quotient snapshot ensemble, Sirovich correlation matrix $K$, POD modes $\varphi_k$,
  reduced space $\mathbf{U}^r$, and $X$-orthogonal projection $P^r$.
- `Papers.arxiv_2306_03550.pod_projection_residual_sum_eq`:
  exact POD projection residual identity.
- `Papers.arxiv_2306_03550.max_l2Norm_sub_podProj_sq_le`:
  pointwise-in-time POD projection error estimate.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 2: `diffQuotSnapshots`, `podCorrelationMatrix`,
    `IsPodEigenSystem`, `podMode`, `podBasis`, `podSubspace`, `podProj`,
    `pod_projection_residual_sum_eq`.
  - Section 3: `max_l2Norm_sub_podProj_sq_le`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_03550

section PodSpaces

variable {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Choice of Hilbert space $X \in \{L^2(\Omega), H_0^1(\Omega)\}$ used to form the POD
correlation matrix and orthogonal projection. -/
inductive PodInnerSpace where
  /-- $X = L^2(\Omega)$ with inner product $(u, v)_0$. -/
  | L2
  /-- $X = H_0^1(\Omega)$ with gradient inner product $(\nabla u, \nabla v)_0$. -/
  | H10
  deriving DecidableEq, Repr

/-- Ambient POD inner product $(u, v)_X$. -/
@[expose] noncomputable def podInner (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) (u v : V) : ℝ :=
  match space with
  | .L2 => l2Inner valMap u v
  | .H10 => h10Inner gradMap u v

/-- Ambient POD norm $\|u\|_X$. -/
@[expose] noncomputable def podNorm (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) (u : V) : ℝ :=
  match space with
  | .L2 => l2Norm valMap u
  | .H10 => gradNorm gradMap u

/-- Space constant $C_X$ equal to $1$ when $X = L^2(\Omega)$ and $C_p^2$ when
$X = H_0^1(\Omega)$. -/
@[expose] def cSpace (space : PodInnerSpace) (C_p : ℝ) : ℝ :=
  match space with
  | .L2 => 1
  | .H10 => C_p ^ 2

@[simp] lemma podInner_L2 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (u v : V) :
    podInner valMap gradMap .L2 u v = l2Inner valMap u v := rfl

@[simp] lemma podInner_H10 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (u v : V) :
    podInner valMap gradMap .H10 u v = h10Inner gradMap u v := rfl

@[simp] lemma podNorm_L2 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (u : V) :
    podNorm valMap gradMap .L2 u = l2Norm valMap u := rfl

@[simp] lemma podNorm_H10 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (u : V) :
    podNorm valMap gradMap .H10 u = gradNorm gradMap u := rfl

@[simp] lemma cSpace_L2 (C_p : ℝ) : cSpace .L2 C_p = 1 := rfl

@[simp] lemma cSpace_H10 (C_p : ℝ) : cSpace .H10 C_p = C_p ^ 2 := rfl

/-- Self inner product identity for `podInner`. -/
lemma podInner_self_eq_sq (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) (u : V) :
    podInner valMap gradMap space u u = podNorm valMap gradMap space u ^ 2 := by
  cases space <;> [exact l2Inner_self_eq_sq valMap u; exact h10Inner_self_eq_sq gradMap u]

/-- Nonnegativity of `podNorm`. -/
lemma podNorm_nonneg (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) (u : V) :
    0 ≤ podNorm valMap gradMap space u := by
  cases space <;> [exact l2Norm_nonneg valMap u; exact gradNorm_nonneg gradMap u]

/-- Homogeneity of `podNorm`. -/
lemma podNorm_smul (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) (c : ℝ) (u : V) :
    podNorm valMap gradMap space (c • u) = |c| * podNorm valMap gradMap space u := by
  cases space <;> [exact l2Norm_smul valMap c u; exact gradNorm_smul gradMap c u]

/-- Poincaré bridge: $\|v\|_0^2 \le C_X \|v\|_X^2$. -/
theorem l2Norm_sq_le_cSpace_mul_podNorm_sq (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {C_p : ℝ} (hCp : IsPoincareConst valMap gradMap C_p) (v : V) :
    l2Norm valMap v ^ 2 ≤ cSpace space C_p * podNorm valMap gradMap space v ^ 2 := by
  cases space with
  | L2 => simp only [cSpace_L2, podNorm_L2, one_mul, le_refl]
  | H10 =>
    have hv := hCp v
    have h0 := l2Norm_nonneg valMap v
    have hsq : l2Norm valMap v ^ 2 ≤ (C_p * gradNorm gradMap v) ^ 2 := by gcongr
    simpa only [cSpace_H10, podNorm_H10, mul_pow] using hsq

/-- Difference-quotient snapshot family $\{y_h^0, \dots, y_h^M\}$ of cardinality $N = M + 1$:
$y_h^0 = \sqrt{N} w_0$ and $y_h^{k+1} = \tau D^1 u_h^{k+1}$ for $0 \le k < M$. -/
@[expose] noncomputable def diffQuotSnapshots (opt : InitialSnapshotOption) (T τ : ℝ) (M : ℕ)
    (u_h : ℕ → V) : Fin (M + 1) → V :=
  fun j ↦ match j with
  | ⟨0, _⟩ => Real.sqrt ((M + 1 : ℕ) : ℝ) • initialSnapshot opt M u_h
  | ⟨k + 1, _⟩ => τ • backwardDiff1 (T / (M : ℝ)) u_h (k + 1)

@[simp] lemma diffQuotSnapshots_zero (opt : InitialSnapshotOption) (T τ : ℝ) (M : ℕ)
    (u_h : ℕ → V) :
    diffQuotSnapshots opt T τ M u_h 0 =
      Real.sqrt ((M + 1 : ℕ) : ℝ) • initialSnapshot opt M u_h := rfl

@[simp] lemma diffQuotSnapshots_succ (opt : InitialSnapshotOption) (T τ : ℝ) (M : ℕ)
    (u_h : ℕ → V) (k : Fin M) :
    diffQuotSnapshots opt T τ M u_h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ =
      τ • backwardDiff1 (T / (M : ℝ)) u_h (k.val + 1) := rfl

/-- Sirovich snapshot correlation matrix $K \in \mathbb{R}^{N \times N}$ with entries
$K_{i,j} = \frac{1}{N} (y_h^i, y_h^j)_X$. -/
@[expose] noncomputable def podCorrelationMatrix (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (N : ℝ)⁻¹ * podInner valMap gradMap space (y i) (y j)

/-- Definitional unfolding of `podCorrelationMatrix`. -/
lemma podCorrelationMatrix_def (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) :
    podCorrelationMatrix valMap gradMap space y =
      Matrix.of fun i j ↦ (N : ℝ)⁻¹ * podInner valMap gradMap space (y i) (y j) := rfl

/-- Entry evaluation for `podCorrelationMatrix`. -/
@[simp] lemma podCorrelationMatrix_apply (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (i j : Fin N) :
    podCorrelationMatrix valMap gradMap space y i j =
      (N : ℝ)⁻¹ * podInner valMap gradMap space (y i) (y j) := rfl

/-- Sorted orthonormal eigensystem $(\lambda, v)$ of `podCorrelationMatrix`. -/
@[expose] def IsPodEigenSystem (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) : Prop :=
  Antitone lam ∧ (∀ k : Fin N, 0 ≤ lam k) ∧
    (∀ i j : Fin N, ∑ m : Fin N, v i m * v j m = if i = j then 1 else 0) ∧
    (∀ k : Fin N, podCorrelationMatrix valMap gradMap space y *ᵥ v k = lam k • v k)

/-- Unfolding equivalence for `IsPodEigenSystem`. -/
@[simp] lemma isPodEigenSystem_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) :
    IsPodEigenSystem valMap gradMap space y lam v ↔
      Antitone lam ∧ (∀ k : Fin N, 0 ≤ lam k) ∧
        (∀ i j : Fin N, ∑ m : Fin N, v i m * v j m = if i = j then 1 else 0) ∧
        (∀ k : Fin N, podCorrelationMatrix valMap gradMap space y *ᵥ v k = lam k • v k) := Iff.rfl

/-- Equivalence between `IsPodEigenSystem` for $X = L^2(\Omega)$ and `IsCorrelationEigenSystem`
on the value-mapped snapshots. -/
lemma isCorrelationEigenSystem_value_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) :
    ReducedOrder.IsCorrelationEigenSystem (fun m ↦ valMap (y m)) lam v ↔
      IsPodEigenSystem valMap gradMap .L2 y lam v := by
  have hmat :
      ReducedOrder.snapshotCorrelationMatrix (fun m ↦ valMap (y m)) =
        podCorrelationMatrix valMap gradMap .L2 y := by
    rw [ReducedOrder.snapshotCorrelationMatrix_def, podCorrelationMatrix_def]
    ext i j
    rfl
  simp only [ReducedOrder.isCorrelationEigenSystem_def, isPodEigenSystem_iff, hmat]

private lemma isCorrelationEigenSystem_gradient_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) :
    ReducedOrder.IsCorrelationEigenSystem (fun m ↦ gradMap (y m)) lam v ↔
      IsPodEigenSystem valMap gradMap .H10 y lam v := by
  have hmat :
      ReducedOrder.snapshotCorrelationMatrix (fun m ↦ gradMap (y m)) =
        podCorrelationMatrix valMap gradMap .H10 y := by
    rw [ReducedOrder.snapshotCorrelationMatrix_def, podCorrelationMatrix_def]
    ext i j
    rfl
  simp only [ReducedOrder.isCorrelationEigenSystem_def, isPodEigenSystem_iff, hmat]

/-- Unconditional existence of a sorted orthonormal POD eigensystem for any snapshot family. -/
theorem exists_isPodEigenSystem (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) :
    ∃ (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ),
      IsPodEigenSystem valMap gradMap space y lam v := by
  cases space with
  | L2 =>
    obtain ⟨lam, v, h⟩ := ReducedOrder.exists_isCorrelationEigenSystem (fun m ↦ valMap (y m))
    exact ⟨lam, v, (isCorrelationEigenSystem_value_iff valMap gradMap y lam v).mp h⟩
  | H10 =>
    obtain ⟨lam, v, h⟩ := ReducedOrder.exists_isCorrelationEigenSystem (fun m ↦ gradMap (y m))
    exact ⟨lam, v, (isCorrelationEigenSystem_gradient_iff valMap gradMap y lam v).mp h⟩

/-- The $k$-th POD basis mode
$\varphi_k = (N \lambda_k)^{-1/2} \sum_{j=0}^{N-1} v_k^j y_h^j \in V$. -/
@[expose] noncomputable def podMode {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (k : Fin N) : V :=
  (Real.sqrt ((N : ℝ) * lam k))⁻¹ • ∑ j : Fin N, v k j • y j

/-- Definitional unfolding of `podMode`. -/
lemma podMode_def {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (k : Fin N) :
    podMode y lam v k =
      (Real.sqrt ((N : ℝ) * lam k))⁻¹ • ∑ j : Fin N, v k j • y j := rfl

/-- The $r$-mode POD basis $\{\varphi_0, \dots, \varphi_{r-1}\}$ for $r \le N$. -/
@[expose] noncomputable def podBasis {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) : Fin r → V :=
  fun i ↦ podMode y lam v (Fin.castLE hr i)

/-- Evaluation of `podBasis` at index `i : Fin r`. -/
@[simp] lemma podBasis_apply {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (i : Fin r) :
    podBasis y lam v r hr i = podMode y lam v (Fin.castLE hr i) := rfl

/-- The reduced POD subspace $\mathbf{U}^r = \mathrm{span}\{\varphi_1, \dots, \varphi_r\}$. -/
@[expose] noncomputable def podSubspace {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (podBasis y lam v r hr))

/-- Definitional unfolding of `podSubspace`. -/
lemma podSubspace_def {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) :
    podSubspace y lam v r hr = Submodule.span ℝ (Set.range (podBasis y lam v r hr)) := rfl

/-- The $X$-orthogonal POD projection $P^r u = \sum_{i=0}^{r-1} (u, \varphi_i)_X \varphi_i$. -/
@[expose] noncomputable def podProj (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (u : V) : V :=
  ∑ i : Fin r, podInner valMap gradMap space u (podBasis y lam v r hr i) • podBasis y lam v r hr i

/-- Definitional unfolding of `podProj`. -/
lemma podProj_def (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (u : V) :
    podProj valMap gradMap space y lam v r hr u =
      ∑ i : Fin r,
        podInner valMap gradMap space u (podBasis y lam v r hr i) • podBasis y lam v r hr i := rfl

/-- Every projected element `podProj valMap gradMap space y lam v r hr u` lies in
`podSubspace y lam v r hr`. -/
theorem podProj_mem_podSubspace (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (u : V) :
    podProj valMap gradMap space y lam v r hr u ∈ podSubspace y lam v r hr :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `podProj` maps `0` to `0`. -/
@[simp] lemma podProj_zero (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) :
    podProj valMap gradMap space y lam v r hr 0 = 0 := by
  cases space <;>
    simp only [podProj_def, podInner_L2, podInner_H10, l2Inner_zero_left, h10Inner_zero_left,
      zero_smul, Finset.sum_const_zero]

/-- `podProj` is additive. -/
lemma podProj_add (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (u w : V) :
    podProj valMap gradMap space y lam v r hr (u + w) =
      podProj valMap gradMap space y lam v r hr u +
        podProj valMap gradMap space y lam v r hr w := by
  cases space <;>
    simp only [podProj_def, podInner_L2, podInner_H10, l2Inner_add_left, h10Inner_add_left,
      add_smul, Finset.sum_add_distrib]

/-- `podProj` preserves subtraction. -/
lemma podProj_sub (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (u w : V) :
    podProj valMap gradMap space y lam v r hr (u - w) =
      podProj valMap gradMap space y lam v r hr u -
        podProj valMap gradMap space y lam v r hr w := by
  cases space <;>
    simp only [podProj_def, podInner_L2, podInner_H10, l2Inner_sub_left, h10Inner_sub_left,
      sub_smul, Finset.sum_sub_distrib]

/-- `podProj` preserves scalar multiplication. -/
lemma podProj_smul (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) (c : ℝ) (u : V) :
    podProj valMap gradMap space y lam v r hr (c • u) =
      c • podProj valMap gradMap space y lam v r hr u := by
  cases space <;>
    simp only [podProj_def, podInner_L2, podInner_H10, l2Inner_smul_left, h10Inner_smul_left,
      mul_smul, Finset.smul_sum]

private lemma map_podMode (f : V →ₗ[ℝ] H₀) {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (k : Fin N) :
    f (podMode y lam v k) = ReducedOrder.snapshotPodMode (fun m ↦ f (y m)) lam v k := by
  simp only [podMode_def, ReducedOrder.snapshotPodMode_def, map_smul, map_sum]

private lemma map_podProj_L2 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ)
    (r : ℕ) (hr : r ≤ N) (u : V) :
    valMap (podProj valMap gradMap .L2 y lam v r hr u) =
      ReducedOrder.podProject
        (ReducedOrder.snapshotPodBasis (fun m ↦ valMap (y m)) lam v r hr) (valMap u) := by
  simp only [podProj_def, ReducedOrder.podProject_def, podInner_L2, l2Inner_def,
    podBasis_apply, ReducedOrder.snapshotPodBasis_def, map_sum, map_smul, map_podMode]

private lemma map_podProj_H10 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ)
    (r : ℕ) (hr : r ≤ N) (u : V) :
    gradMap (podProj valMap gradMap .H10 y lam v r hr u) =
      ReducedOrder.podProject
        (ReducedOrder.snapshotPodBasis (fun m ↦ gradMap (y m)) lam v r hr) (gradMap u) := by
  simp only [podProj_def, ReducedOrder.podProject_def, podInner_H10, h10Inner_def,
    podBasis_apply, ReducedOrder.snapshotPodBasis_def, map_sum, map_smul, map_podMode]

/-- $X$-orthogonality of the POD projection residual $u - P^r u$ to every element of $\mathbf{U}^r$
when the leading $r$ eigenvalues are positive. -/
theorem podInner_sub_podProj_eq_zero (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (hN : 0 < N) {y : Fin N → V} {lam : Fin N → ℝ}
    {v : Fin N → Fin N → ℝ} (heig : IsPodEigenSystem valMap gradMap space y lam v)
    {r : ℕ} (hr : r ≤ N) (hpos : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (u : V) {w : V} (hw : w ∈ podSubspace y lam v r hr) :
    podInner valMap gradMap space (u - podProj valMap gradMap space y lam v r hr u) w = 0 := by
  rw [podSubspace_def] at hw
  refine Submodule.span_induction (fun z hz ↦ ?_) ?_ (fun a b _ _ ha hb ↦ ?_)
    (fun c a _ ha ↦ ?_) hw
  · obtain ⟨k, rfl⟩ := hz
    cases space with
    | L2 =>
      have horth := ReducedOrder.orthonormal_snapshotPodBasis
        ((isCorrelationEigenSystem_value_iff valMap gradMap y lam v).mpr heig) hN hr hpos
      simp only [podInner_L2, l2Inner_def, map_sub, map_podProj_L2, podBasis_apply, map_podMode]
      simpa only [ReducedOrder.snapshotPodBasis_def] using
        ReducedOrder.inner_sub_podProject_basis horth (valMap u) k
    | H10 =>
      have horth := ReducedOrder.orthonormal_snapshotPodBasis
        ((isCorrelationEigenSystem_gradient_iff valMap gradMap y lam v).mpr heig) hN hr hpos
      simp only [podInner_H10, h10Inner_def, map_sub, map_podProj_H10, podBasis_apply, map_podMode]
      simpa only [ReducedOrder.snapshotPodBasis_def] using
        ReducedOrder.inner_sub_podProject_basis horth (gradMap u) k
  · cases space with
    | L2 => exact l2Inner_zero_right valMap _
    | H10 => exact h10Inner_zero_right gradMap _
  · cases space with
    | L2 =>
      simp only [podInner_L2, l2Inner_add_right]; rw [podInner_L2] at ha hb; linarith
    | H10 =>
      simp only [podInner_H10, h10Inner_add_right]; rw [podInner_H10] at ha hb; linarith
  · cases space with
    | L2 =>
      simp only [podInner_L2, l2Inner_smul_right]; rw [podInner_L2] at ha; rw [ha, mul_zero]
    | H10 =>
      simp only [podInner_H10, h10Inner_smul_right]; rw [podInner_H10] at ha; rw [ha, mul_zero]

/-- Exact POD snapshot projection residual identity:
$\frac{1}{N} \sum_{j=0}^{N-1} \|y_h^j - P^r y_h^j\|_X^2 = \sum_{k \ge r} \lambda_k$. -/
theorem pod_projection_residual_sum_eq (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} {y : Fin N → V} {lam : Fin N → ℝ} {v : Fin N → Fin N → ℝ}
    (heig : IsPodEigenSystem valMap gradMap space y lam v) {r : ℕ} (hr : r ≤ N) :
    ((N : ℝ))⁻¹ *
        ∑ j : Fin N, podNorm valMap gradMap space
          (y j - podProj valMap gradMap space y lam v r hr (y j)) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ r ≤ k.val), lam k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      Finset.filter_empty]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    cases space with
    | L2 =>
      have hsum := ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq
        ((isCorrelationEigenSystem_value_iff valMap gradMap y lam v).mpr heig) hr
      simp only [podNorm_L2, l2Norm_def, map_sub, map_podProj_L2]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    | H10 =>
      have hsum := ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq
        ((isCorrelationEigenSystem_gradient_iff valMap gradMap y lam v).mpr heig) hr
      simp only [podNorm_H10, gradNorm_def, map_sub, map_podProj_H10]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- Pointwise-in-time POD projection error bound:
$\max_{0 \le k \le M} \|u_h^k - P^r u_h^k\|_0^2 \le (2 + 4 \tilde{C} \frac{T^2}{\tau^2}) C_X
\sum_{j \ge r} \lambda_j$. -/
theorem max_l2Norm_sub_podProj_sq_le (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) (opt : InitialSnapshotOption)
    {T τ C_p : ℝ} (hT : 0 < T) (hτ : 0 < τ) {M r : ℕ} (hM : 0 < M) (hr : r ≤ M + 1)
    (u_h : ℕ → V) {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap space (diffQuotSnapshots opt T τ M u_h) lam v)
    (hCp : IsPoincareConst valMap gradMap C_p) :
    ∀ k ≤ M,
      l2Norm valMap
        (u_h k - podProj valMap gradMap space (diffQuotSnapshots opt T τ M u_h) lam v r hr
          (u_h k)) ^ 2 ≤
        (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * cSpace space C_p *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ r ≤ j.val), lam j := by
  intro k hk
  let y := diffQuotSnapshots opt T τ M u_h
  let P := podProj valMap gradMap space y lam v r hr
  let z : ℕ → V := fun m ↦ u_h m - P (u_h m)
  let Λ := ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ r ≤ j.val), lam j
  have hN_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hN_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
  have hres := pod_projection_residual_sum_eq valMap gradMap space heig hr
  have hres_mul : ∑ j : Fin (M + 1), podNorm valMap gradMap space (y j - P (y j)) ^ 2 =
      ((M + 1 : ℕ) : ℝ) * Λ := by
    calc
      ∑ j : Fin (M + 1), podNorm valMap gradMap space (y j - P (y j)) ^ 2
        = ((M + 1 : ℕ) : ℝ) *
            (((M + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (M + 1), podNorm valMap gradMap space (y j - P (y j)) ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
      _ = ((M + 1 : ℕ) : ℝ) * Λ := by rw [hres]
  have hsplit : ∑ j : Fin (M + 1), podNorm valMap gradMap space (y j - P (y j)) ^ 2 =
      podNorm valMap gradMap space (y ⟨0, Nat.succ_pos M⟩ - P (y ⟨0, Nat.succ_pos M⟩)) ^ 2 +
        ∑ m : Fin M,
          podNorm valMap gradMap space (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ -
            P (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩)) ^ 2 :=
    Fin.sum_univ_succ _
  have hP_init : P (initialSnapshot opt M u_h) = initialSnapshot opt M (fun m ↦ P (u_h m)) := by
    cases opt with
    | initValue => rfl
    | meanValue =>
      simp only [initialSnapshot_meanValue, snapshotMean_def]
      dsimp only [P]
      rw [podProj_smul]
      congr 1
      have hsum_proj : ∀ K : ℕ,
          podProj valMap gradMap space y lam v r hr (∑ j ∈ Finset.range K, u_h j) =
            ∑ j ∈ Finset.range K, podProj valMap gradMap space y lam v r hr (u_h j) := by
        intro K
        induction K with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, podProj_zero]
        | succ K ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, podProj_add, ih]
      exact hsum_proj (M + 1)
  have hz0_eq : y ⟨0, Nat.succ_pos M⟩ - P (y ⟨0, Nat.succ_pos M⟩) =
      Real.sqrt ((M + 1 : ℕ) : ℝ) • initialSnapshot opt M z := by
    simp only [y, Fin.zero_eta, diffQuotSnapshots_zero]
    dsimp only [P]
    rw [podProj_smul, ← smul_sub]
    congr 1
    dsimp only [P] at hP_init
    rw [hP_init]
    cases opt with
    | initValue => rfl
    | meanValue =>
      simp only [initialSnapshot_meanValue, snapshotMean_def, ← smul_sub, ← Finset.sum_sub_distrib]
      rfl
  have hz0_norm :
      podNorm valMap gradMap space (y ⟨0, Nat.succ_pos M⟩ - P (y ⟨0, Nat.succ_pos M⟩)) ^ 2 =
        ((M + 1 : ℕ) : ℝ) * podNorm valMap gradMap space (initialSnapshot opt M z) ^ 2 := by
    rw [hz0_eq, podNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hN_pos.le]
  have hzm_eq : ∀ m : Fin M,
      y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ - P (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩) =
        τ • backwardDiff1 (T / (M : ℝ)) z (m.val + 1) := by
    intro m
    simp only [y, diffQuotSnapshots_succ]
    dsimp only [P]
    rw [podProj_smul, ← smul_sub]
    congr 1
    simp only [backwardDiff1_succ]
    rw [podProj_smul, podProj_sub]
    module
  have hzm_norm : ∀ m : Fin M,
      podNorm valMap gradMap space (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ -
          P (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩)) ^ 2 =
        τ ^ 2 * podNorm valMap gradMap space (backwardDiff1 (T / (M : ℝ)) z (m.val + 1)) ^ 2 := by
    intro m
    rw [hzm_eq m, podNorm_smul, abs_of_nonneg hτ.le, mul_pow]
  have hsum_Icc :
      ∑ m : Fin M,
          podNorm valMap gradMap space (backwardDiff1 (T / (M : ℝ)) z (m.val + 1)) ^ 2 =
        ∑ m ∈ Finset.Icc 1 M,
          podNorm valMap gradMap space (backwardDiff1 (T / (M : ℝ)) z m) ^ 2 := by
    refine Finset.sum_bij (fun m _ ↦ m.val + 1)
      (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  have htot : ((M + 1 : ℕ) : ℝ) * podNorm valMap gradMap space (initialSnapshot opt M z) ^ 2 +
      τ ^ 2 * ∑ m ∈ Finset.Icc 1 M,
        podNorm valMap gradMap space (backwardDiff1 (T / (M : ℝ)) z m) ^ 2 =
      ((M + 1 : ℕ) : ℝ) * Λ := by
    rw [← hres_mul, hsplit, hz0_norm, ← hsum_Icc, Finset.mul_sum]
    simp_rw [hzm_norm]
  have hinit_le : podNorm valMap gradMap space (initialSnapshot opt M z) ^ 2 ≤ Λ := by
    have hnonneg : 0 ≤ τ ^ 2 * ∑ m ∈ Finset.Icc 1 M,
        podNorm valMap gradMap space (backwardDiff1 (T / (M : ℝ)) z m) ^ 2 :=
      mul_nonneg (sq_nonneg τ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  have hdiff_le :
      ∑ m ∈ Finset.Icc 1 M,
        podNorm valMap gradMap space (backwardDiff1 (T / (M : ℝ)) z m) ^ 2 ≤
        (((M + 1 : ℕ) : ℝ) / τ ^ 2) * Λ := by
    have hnonneg :
        0 ≤ ((M + 1 : ℕ) : ℝ) * podNorm valMap gradMap space (initialSnapshot opt M z) ^ 2 :=
      mul_nonneg hN_pos.le (sq_nonneg _)
    have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ2]
    nlinarith
  have hNM : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
    exact_mod_cast (show M + 1 ≤ 2 * M by omega)
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun j _ ↦ heig.2.1 j
  have hlem1 : podNorm valMap gradMap space (z k) ^ 2 ≤
      (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * Λ := by
    cases space with
    | L2 =>
      have h1 := norm_sq_le_initialSnapshot_add_sum_backwardDiff1 opt hT hM
        (fun m ↦ valMap (z m)) k hk
      have hval_init : ‖initialSnapshot opt M (fun m ↦ valMap (z m))‖ =
          l2Norm valMap (initialSnapshot opt M z) := by
        cases opt <;>
          simp only [l2Norm_def, initialSnapshot_initValue, initialSnapshot_meanValue,
            snapshotMean_def, map_smul, map_sum]
      have hval_diff : ∀ m, ‖backwardDiff1 (T / (M : ℝ)) (fun j ↦ valMap (z j)) m‖ =
          l2Norm valMap (backwardDiff1 (T / (M : ℝ)) z m) := fun m ↦ by
        simp only [l2Norm_def, backwardDiff1_def, map_smul, map_sub]
      rw [hval_init] at h1
      simp_rw [hval_diff] at h1
      simp only [← l2Norm_def] at h1
      simp only [podNorm_L2] at hinit_le hdiff_le ⊢
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have htilde_nn : 0 ≤ tildeC opt := (tildeC_pos opt).le
      have hsecond : (2 * tildeC opt * T ^ 2 / (M : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, l2Norm valMap (backwardDiff1 (T / (M : ℝ)) z m) ^ 2 ≤
          4 * tildeC opt * (T ^ 2 / τ ^ 2) * Λ := by
        calc
          (2 * tildeC opt * T ^ 2 / (M : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, l2Norm valMap (backwardDiff1 (T / (M : ℝ)) z m) ^ 2
            ≤ (2 * tildeC opt * T ^ 2 / (M : ℝ)) * ((((M + 1 : ℕ) : ℝ) / τ ^ 2) * Λ) := by
              gcongr
          _ ≤ (2 * tildeC opt * T ^ 2 / (M : ℝ)) * ((2 * (M : ℝ) / τ ^ 2) * Λ) := by
              gcongr
          _ = 4 * tildeC opt * (T ^ 2 / τ ^ 2) * Λ := by
              field_simp [hM_pos.ne', hτ.ne']; ring
      linarith
    | H10 =>
      have h1 := norm_sq_le_initialSnapshot_add_sum_backwardDiff1 opt hT hM
        (fun m ↦ gradMap (z m)) k hk
      have hval_init : ‖initialSnapshot opt M (fun m ↦ gradMap (z m))‖ =
          gradNorm gradMap (initialSnapshot opt M z) := by
        cases opt <;>
          simp only [gradNorm_def, initialSnapshot_initValue, initialSnapshot_meanValue,
            snapshotMean_def, map_smul, map_sum]
      have hval_diff : ∀ m, ‖backwardDiff1 (T / (M : ℝ)) (fun j ↦ gradMap (z j)) m‖ =
          gradNorm gradMap (backwardDiff1 (T / (M : ℝ)) z m) := fun m ↦ by
        simp only [gradNorm_def, backwardDiff1_def, map_smul, map_sub]
      rw [hval_init] at h1
      simp_rw [hval_diff] at h1
      simp only [← gradNorm_def] at h1
      simp only [podNorm_H10] at hinit_le hdiff_le ⊢
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have htilde_nn : 0 ≤ tildeC opt := (tildeC_pos opt).le
      have hsecond : (2 * tildeC opt * T ^ 2 / (M : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, gradNorm gradMap (backwardDiff1 (T / (M : ℝ)) z m) ^ 2 ≤
          4 * tildeC opt * (T ^ 2 / τ ^ 2) * Λ := by
        calc
          (2 * tildeC opt * T ^ 2 / (M : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, gradNorm gradMap (backwardDiff1 (T / (M : ℝ)) z m) ^ 2
            ≤ (2 * tildeC opt * T ^ 2 / (M : ℝ)) * ((((M + 1 : ℕ) : ℝ) / τ ^ 2) * Λ) := by
              gcongr
          _ ≤ (2 * tildeC opt * T ^ 2 / (M : ℝ)) * ((2 * (M : ℝ) / τ ^ 2) * Λ) := by
              gcongr
          _ = 4 * tildeC opt * (T ^ 2 / τ ^ 2) * Λ := by
              field_simp [hM_pos.ne', hτ.ne']; ring
      linarith
  calc
    l2Norm valMap (z k) ^ 2 ≤ cSpace space C_p * podNorm valMap gradMap space (z k) ^ 2 :=
      l2Norm_sq_le_cSpace_mul_podNorm_sq valMap gradMap space hCp (z k)
    _ ≤ cSpace space C_p * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * Λ) := by
      have hc_nn : 0 ≤ cSpace space C_p := by
        cases space <;> [exact zero_le_one; exact sq_nonneg C_p]
      gcongr
    _ = (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * cSpace space C_p * Λ := by ring

end PodSpaces

end Papers.arxiv_2306_03550
