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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2306_03550.PodProjection

/-!
# POD Stiffness Matrix, Inverse Inequality, and Gradient Projection Residual Bound

Formalization of the POD stiffness matrix $S$, the Kunisch–Volkwein inverse inequality, span
reconstruction from difference-quotient snapshots, and the $H_0^1(\Omega)$
POD projection residual bound from García-Archilla, John, and Novo
(`arXiv:2306.03550`).

## Main declarations

- `Papers.arxiv_2306_03550.podStiffnessMatrix`:
  stiffness matrix $S_{i,j} = (\nabla \varphi_i, \nabla \varphi_j)_0$ of a POD basis.
- `Papers.arxiv_2306_03550.gradNorm_linearComb_le_sqrt_opNorm_stiffness`,
  `Papers.arxiv_2306_03550.gradNorm_le_sqrt_opNorm_stiffness`:
  Kunisch–Volkwein inverse inequality $\|\nabla v\|_0 \le \sqrt{\|S\|_2} \|v\|_0$.
- `Papers.arxiv_2306_03550.u_h_mem_span_diffQuotSnapshots`,
  `Papers.arxiv_2306_03550.podBasis_l2_orthonormal`,
  `Papers.arxiv_2306_03550.span_le_podSubspace_of_tail_zero`:
  snapshot span reconstruction and $L^2$-orthonormality of active POD modes.
- `Papers.arxiv_2306_03550.nu_sum_dt_gradNorm_eta_sq_le`:
  gradient POD projection residual bound.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 2: `podStiffnessMatrix`,
    `gradNorm_linearComb_le_sqrt_opNorm_stiffness`, `gradNorm_le_sqrt_opNorm_stiffness`.
  - Section 3: `nu_sum_dt_gradNorm_eta_sq_le`.

## Formalization Notes

- In `temporal_POD_arxiv.tex` line 223, the stiffness matrix entries of the POD basis are written
  $s_{i,j} = (\nabla \varphi_i, \nabla \varphi_j)_X$ even though the inverse inequality
  `\eqref{inv_POD}` is stated for $X = L^2(\Omega)$ (`\cite[Lemma~2]{Ku-Vol}`), where the entries
  are the $L^2(\Omega)$ gradient inner products $(\nabla \varphi_i, \nabla \varphi_j)_0$.
  `podStiffnessMatrix` uses the $L^2(\Omega)$ gradient inner product `h10Inner`.
-/

public section

open PaperLib
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_03550

section StiffnessInverse

variable {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Stiffness matrix $S \in \mathbb{R}^{d \times d}$ of a POD basis
$\varphi : \mathrm{Fin}\,d \to V$ with entries
$S_{i,j} = (\nabla \varphi_i, \nabla \varphi_j)_0$. -/
@[expose] noncomputable def podStiffnessMatrix (gradMap : V →ₗ[ℝ] H₁) {d : ℕ} (φ : Fin d → V) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ h10Inner gradMap (φ i) (φ j)

/-- Definitional unfolding of `podStiffnessMatrix`. -/
lemma podStiffnessMatrix_def (gradMap : V →ₗ[ℝ] H₁) {d : ℕ} (φ : Fin d → V) :
    podStiffnessMatrix gradMap φ = Matrix.of fun i j ↦ h10Inner gradMap (φ i) (φ j) := rfl

/-- Entry evaluation for `podStiffnessMatrix`. -/
@[simp] lemma podStiffnessMatrix_apply (gradMap : V →ₗ[ℝ] H₁) {d : ℕ} (φ : Fin d → V)
    (i j : Fin d) :
    podStiffnessMatrix gradMap φ i j = h10Inner gradMap (φ i) (φ j) := rfl

/-- Kunisch–Volkwein inverse inequality on the span of an $L^2$-orthonormal
POD basis $\varphi_1, \dots, \varphi_d$: $\|\nabla v\|_0 \le \sqrt{\|S\|_2} \|v\|_0$. -/
theorem gradNorm_linearComb_le_sqrt_opNorm_stiffness (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {d : ℕ} {φ : Fin d → V}
    (horth : ∀ i j : Fin d, l2Inner valMap (φ i) (φ j) = if i = j then 1 else 0)
    (c : Fin d → ℝ) :
    gradNorm gradMap (∑ i : Fin d, c i • φ i) ≤
      Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ *
        l2Norm valMap (∑ i : Fin d, c i • φ i) := by
  let v := ∑ i : Fin d, c i • φ i
  have hl2_sq : l2Norm valMap v ^ 2 = ∑ i : Fin d, c i ^ 2 := by
    rw [← l2Inner_self_eq_sq]
    dsimp [v]
    rw [l2Inner_def, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hi := horth i i
      simp only [↓reduceIte, l2Inner_def] at hi
      rw [hi, mul_one, sq]
    · intro j _ hji
      rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
      have hij := horth i j
      simp only [hji.symm, ↓reduceIte, l2Inner_def] at hij
      rw [hij, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hh1_sq : gradNorm gradMap v ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, c i * (podStiffnessMatrix gradMap φ i j * c j) := by
    rw [← h10Inner_self_eq_sq]
    dsimp [v]
    rw [h10Inner_def, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, h10Inner_def]
    ring
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
  have hx_norm_sq : ‖x‖ ^ 2 = l2Norm valMap v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hl2_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (c i) ▸ sq_abs (c i)
  have hquad : gradNorm gradMap v ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ * l2Norm valMap v ^ 2 := by
    have hinner : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ) x⟫_ℝ =
        gradNorm gradMap v ^ 2 := by
      rw [Matrix.inner_toEuclideanCLM, hh1_sq]
      simp only [x, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hcs : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ) x⟫_ℝ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ * ‖x‖ ^ 2 := by
      calc
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ) x⟫_ℝ
          ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ) x‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ * ‖x‖) := by
            gcongr
            exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)).le_opNorm x
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ * ‖x‖ ^ 2 := by ring
    rwa [hinner, hx_norm_sq] at hcs
  calc
    gradNorm gradMap v = Real.sqrt (gradNorm gradMap v ^ 2) :=
      (Real.sqrt_sq (gradNorm_nonneg gradMap v)).symm
    _ ≤ Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ *
          l2Norm valMap v ^ 2) :=
        Real.sqrt_le_sqrt hquad
    _ = Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ *
          Real.sqrt (l2Norm valMap v ^ 2) :=
        Real.sqrt_mul (norm_nonneg _) _
    _ = Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (podStiffnessMatrix gradMap φ)‖ *
          l2Norm valMap v := by
        rw [Real.sqrt_sq (l2Norm_nonneg valMap v)]

/-- Every POD mode `podMode y lam v k` belongs to `Submodule.span ℝ (Set.range y)`. -/
theorem podMode_mem_span {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (k : Fin N) :
    podMode y lam v k ∈ Submodule.span ℝ (Set.range y) := by
  rw [podMode_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- Every reduced POD subspace `podSubspace y lam v r hr` is contained in
`Submodule.span ℝ (Set.range y)`. -/
theorem podSubspace_le_span {N : ℕ} (y : Fin N → V)
    (lam : Fin N → ℝ) (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) :
    podSubspace y lam v r hr ≤ Submodule.span ℝ (Set.range y) := by
  rw [podSubspace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact podMode_mem_span y lam v (Fin.castLE hr i)

/-- Every FOM snapshot $u_h^k$ ($k \le M$) lies in the span of the difference-quotient snapshot
ensemble `diffQuotSnapshots opt T τ M u_h` whenever $T > 0$, $\tau \ne 0$, and $M > 0$. -/
theorem u_h_mem_span_diffQuotSnapshots (opt : InitialSnapshotOption)
    {T τ : ℝ} (hT : 0 < T) (hτ : τ ≠ 0) {M : ℕ} (hM : 0 < M)
    (u_h : ℕ → V) {k : ℕ} (hk : k ≤ M) :
    u_h k ∈ Submodule.span ℝ (Set.range (diffQuotSnapshots opt T τ M u_h)) := by
  let y := diffQuotSnapshots opt T τ M u_h
  have hΔt : 0 < T / (M : ℝ) := div_pos hT (Nat.cast_pos.mpr hM)
  have hdiff_mem : ∀ m ∈ Finset.Icc 1 M,
      backwardDiff1 (T / (M : ℝ)) u_h m ∈ Submodule.span ℝ (Set.range y) := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hm_sub : m - 1 < M := by omega
    have hy_eq : y ⟨(m - 1) + 1, Nat.succ_lt_succ hm_sub⟩ =
        τ • backwardDiff1 (T / (M : ℝ)) u_h m := by
      have hidx : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      simpa only [y, hidx] using diffQuotSnapshots_succ opt T τ M u_h ⟨m - 1, hm_sub⟩
    have hmem : τ • backwardDiff1 (T / (M : ℝ)) u_h m ∈ Submodule.span ℝ (Set.range y) := by
      rw [← hy_eq]
      exact Submodule.subset_span ⟨⟨(m - 1) + 1, Nat.succ_lt_succ hm_sub⟩, rfl⟩
    have hsmul := Submodule.smul_mem (Submodule.span ℝ (Set.range y)) τ⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hτ, one_smul] at hsmul
  have hstep_mem : ∀ j ≤ M, u_h j - u_h 0 ∈ Submodule.span ℝ (Set.range y) := by
    intro j hj
    induction j with
    | zero =>
      rw [sub_self]
      exact Submodule.zero_mem _
    | succ j ih =>
      have hsucc : u_h (j + 1) - u_h 0 =
          (u_h j - u_h 0) + (T / (M : ℝ)) • backwardDiff1 (T / (M : ℝ)) u_h (j + 1) := by
        simp only [backwardDiff1_succ, smul_smul, mul_inv_cancel₀ hΔt.ne', one_smul]
        abel
      rw [hsucc]
      exact Submodule.add_mem _ (ih (Nat.le_of_succ_le hj))
        (Submodule.smul_mem _ _ (hdiff_mem (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩)))
  have hN_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_ne : Real.sqrt ((M + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hinit_mem : initialSnapshot opt M u_h ∈ Submodule.span ℝ (Set.range y) := by
    have hy0 : y ⟨0, Nat.succ_pos M⟩ =
        Real.sqrt ((M + 1 : ℕ) : ℝ) • initialSnapshot opt M u_h :=
      diffQuotSnapshots_zero opt T τ M u_h
    have hmem : Real.sqrt ((M + 1 : ℕ) : ℝ) • initialSnapshot opt M u_h ∈
        Submodule.span ℝ (Set.range y) := by
      rw [← hy0]
      exact Submodule.subset_span ⟨⟨0, Nat.succ_pos M⟩, rfl⟩
    have hsmul := Submodule.smul_mem (Submodule.span ℝ (Set.range y))
      (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul] at hsmul
  have hu0_mem : u_h 0 ∈ Submodule.span ℝ (Set.range y) := by
    cases opt with
    | initValue => simpa only [initialSnapshot_initValue] using hinit_mem
    | meanValue =>
      have hN_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
      have hdiff_mean : snapshotMean M u_h - u_h 0 =
          ((M + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (M + 1), (u_h j - u_h 0) := by
        rw [snapshotMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
      have hmean_sub_mem : snapshotMean M u_h - u_h 0 ∈ Submodule.span ℝ (Set.range y) := by
        rw [hdiff_mean]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦
          hstep_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      have hu0_eq : u_h 0 = snapshotMean M u_h - (snapshotMean M u_h - u_h 0) := by abel
      rw [hu0_eq]
      exact Submodule.sub_mem _ hinit_mem hmean_sub_mem
  have huk_eq : u_h k = u_h 0 + (u_h k - u_h 0) := by abel
  rw [huk_eq]
  exact Submodule.add_mem _ hu0_mem (hstep_mem k hk)

/-- $L^2(\Omega)$-orthonormality of the leading $d$ POD modes when $X = L^2(\Omega)$, $0 < N$,
and the first $d$ correlation eigenvalues are strictly positive. -/
theorem podBasis_l2_orthonormal (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {N d : ℕ} (hN : 0 < N) {y : Fin N → V} {lam : Fin N → ℝ} {v : Fin N → Fin N → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .L2 y lam v) (hd : d ≤ N)
    (hpos : ∀ i : Fin d, 0 < lam (Fin.castLE hd i)) :
    ∀ i j : Fin d,
      l2Inner valMap (podBasis y lam v d hd i) (podBasis y lam v d hd j) =
        if i = j then 1 else 0 := by
  have horth := ReducedOrder.orthonormal_snapshotPodBasis
    ((isCorrelationEigenSystem_value_iff valMap gradMap y lam v).mpr heig) hN hd hpos
  rw [orthonormal_iff_ite] at horth
  intro i j
  simpa only [l2Inner_def, podBasis_apply, ReducedOrder.snapshotPodBasis_def,
    podMode_def, ReducedOrder.snapshotPodMode_def, map_smul, map_sum] using horth i j

/-- When $X = L^2(\Omega)$, `valMap` is injective, and the correlation eigenvalues vanish from
index $d$ onward, every vector in `Submodule.span ℝ (Set.range y)` belongs to
`podSubspace y lam v d hd`. -/
theorem span_le_podSubspace_of_tail_zero (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (hinj : Function.Injective valMap) {N d : ℕ} (hN : 0 < N) {y : Fin N → V}
    {lam : Fin N → ℝ} {v : Fin N → Fin N → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .L2 y lam v) (hd : d ≤ N)
    (htail : ∀ k : Fin N, d ≤ k.val → lam k = 0) :
    Submodule.span ℝ (Set.range y) ≤ podSubspace y lam v d hd := by
  rw [Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have hval_rec := ReducedOrder.snapshot_eq_sum_snapshotPodMode
    ((isCorrelationEigenSystem_value_iff valMap gradMap y lam v).mpr heig) hN m
  have heq : y m = ∑ i : Fin d,
      l2Inner valMap (y m) (podBasis y lam v d hd i) • podBasis y lam v d hd i := by
    apply hinj
    rw [map_sum, hval_rec]
    have hsplit : ∑ k : Fin N,
        ⟪valMap (y m), ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k⟫_ℝ •
          ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k =
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < d),
          ⟪valMap (y m), ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k⟫_ℝ •
            ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ d ≤ k.val),
          ⟪valMap (y m), ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k⟫_ℝ •
            ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k) := by
      simpa only [not_lt] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k.val < d)
          (fun k ↦ ⟪valMap (y m),
            ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k⟫_ℝ •
            ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k)).symm
    rw [hsplit]
    have htail_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ d ≤ k.val),
        ⟪valMap (y m), ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k⟫_ℝ •
          ReducedOrder.snapshotPodMode (fun j ↦ valMap (y j)) lam v k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hheig := (isCorrelationEigenSystem_value_iff valMap gradMap y lam v).mpr heig
      rw [ReducedOrder.snapshotPodMode_def,
        ReducedOrder.sum_smul_eq_zero_of_eigenvalue_eq_zero hheig
          (htail k (Finset.mem_filter.mp hk).2),
        smul_zero, smul_zero]
    rw [htail_zero, add_zero]
    exact (Finset.sum_bij (M := H₀) (s := (Finset.univ : Finset (Fin d)))
      (t := Finset.univ.filter (fun k : Fin N ↦ k.val < d))
      (fun (i : Fin d) (_ : i ∈ Finset.univ) ↦ Fin.castLE hd i)
      (fun (i : Fin d) _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castLE hd i), i.isLt⟩)
      (fun (a : Fin d) _ (b : Fin d) _ h ↦ Fin.castLE_injective hd h)
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun (i : Fin d) _ ↦ by
        simp only [map_smul, l2Inner_def, podBasis_apply, podMode_def,
          ReducedOrder.snapshotPodMode_def, map_sum])).symm
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Kunisch–Volkwein inverse inequality for all $w \in \mathbf{U} =
\mathrm{span}\{y_h^0, \dots, y_h^{N-1}\}$ when $X = L^2(\Omega)$ and $\lambda_1 \ge \dots \ge
\lambda_d > 0 = \lambda_{d+1} = \dots = \lambda_N$:
$\|\nabla w\|_0 \le \sqrt{\|S\|_2} \|w\|_0$. -/
theorem gradNorm_le_sqrt_opNorm_stiffness (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (hinj : Function.Injective valMap) {N d : ℕ} (hN : 0 < N) {y : Fin N → V}
    {lam : Fin N → ℝ} {v : Fin N → Fin N → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .L2 y lam v) (hd : d ≤ N)
    (hpos : ∀ i : Fin d, 0 < lam (Fin.castLE hd i))
    (htail : ∀ k : Fin N, d ≤ k.val → lam k = 0)
    {w : V} (hw : w ∈ Submodule.span ℝ (Set.range y)) :
    gradNorm gradMap w ≤
      Real.sqrt ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (podStiffnessMatrix gradMap (podBasis y lam v d hd))‖ *
        l2Norm valMap w := by
  have hw_sub : w ∈ podSubspace y lam v d hd :=
    span_le_podSubspace_of_tail_zero valMap gradMap hinj hN heig hd htail hw
  rw [podSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw_sub
  obtain ⟨c, rfl⟩ := hw_sub
  exact gradNorm_linearComb_le_sqrt_opNorm_stiffness valMap gradMap
    (podBasis_l2_orthonormal valMap gradMap hN heig hd hpos) c

/-- Gradient POD projection residual bound for $X = L^2(\Omega)$:
$\nu \sum_{j=1}^n \Delta t \|\nabla \eta_h^j\|_0^2 \le \nu T \|S\|_2
(2 + 4 \tilde{C} \frac{T^2}{\tau^2}) \sum_{k \ge r} \lambda_k$. -/
theorem nu_sum_dt_gradNorm_eta_sq_le (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (hinj : Function.Injective valMap) (opt : InitialSnapshotOption)
    {ν T τ C_p : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ) {M n r d : ℕ}
    (hM : 0 < M) (hn : n ≤ M) (hr : r ≤ M + 1) (hd : d ≤ M + 1)
    (u_h : ℕ → V) {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .L2 (diffQuotSnapshots opt T τ M u_h) lam v)
    (hpos : ∀ i : Fin d, 0 < lam (Fin.castLE hd i))
    (htail : ∀ k : Fin (M + 1), d ≤ k.val → lam k = 0)
    (hCp : IsPoincareConst valMap gradMap C_p) :
    let y := diffQuotSnapshots opt T τ M u_h
    let P := podProj valMap gradMap .L2 y lam v r hr
    let S := podStiffnessMatrix gradMap (podBasis y lam v d hd)
    ν * ∑ j ∈ Finset.Icc 1 n, (T / (M : ℝ)) * gradNorm gradMap (P (u_h j) - u_h j) ^ 2 ≤
      ν * T * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
        (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k := by
  intro y P S
  let sNorm := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖
  let tailSum := ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k
  have hsNorm_nn : 0 ≤ sNorm := norm_nonneg _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdt_nn : 0 ≤ T / (M : ℝ) := by positivity
  have htail_nn : 0 ≤ tailSum := Finset.sum_nonneg fun k _ ↦ heig.2.1 k
  have hmax := max_l2Norm_sub_podProj_sq_le valMap gradMap .L2 opt hT hτ hM hr u_h heig hCp
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (T / (M : ℝ)) * gradNorm gradMap (P (u_h j) - u_h j) ^ 2 ≤
        (T / (M : ℝ)) * (sNorm * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum)) := by
    intro j hj
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2.trans hn
    have huj_mem : u_h j ∈ Submodule.span ℝ (Set.range y) :=
      u_h_mem_span_diffQuotSnapshots opt hT hτ.ne' hM u_h hjM
    have hPuj_mem : P (u_h j) ∈ Submodule.span ℝ (Set.range y) :=
      podSubspace_le_span y lam v r hr
        (podProj_mem_podSubspace valMap gradMap .L2 y lam v r hr (u_h j))
    have heta_mem : P (u_h j) - u_h j ∈ Submodule.span ℝ (Set.range y) :=
      Submodule.sub_mem _ hPuj_mem huj_mem
    have hgrad_le : gradNorm gradMap (P (u_h j) - u_h j) ≤
        Real.sqrt sNorm * l2Norm valMap (P (u_h j) - u_h j) :=
      gradNorm_le_sqrt_opNorm_stiffness valMap gradMap hinj (Nat.succ_pos M) heig hd hpos htail
        heta_mem
    have hgrad_nonneg : 0 ≤ gradNorm gradMap (P (u_h j) - u_h j) :=
      gradNorm_nonneg gradMap _
    have hgrad_sq : gradNorm gradMap (P (u_h j) - u_h j) ^ 2 ≤
        sNorm * l2Norm valMap (P (u_h j) - u_h j) ^ 2 := by
      have hsq : gradNorm gradMap (P (u_h j) - u_h j) ^ 2 ≤
          (Real.sqrt sNorm * l2Norm valMap (P (u_h j) - u_h j)) ^ 2 := by gcongr
      rw [mul_pow, Real.sq_sqrt hsNorm_nn] at hsq
      exact hsq
    have hl2_rev : l2Norm valMap (P (u_h j) - u_h j) = l2Norm valMap (u_h j - P (u_h j)) := by
      simp only [l2Norm_def, map_sub]
      exact norm_sub_rev _ _
    have hmax_j : l2Norm valMap (u_h j - P (u_h j)) ^ 2 ≤
        (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum := by
      simpa only [cSpace_L2, mul_one] using hmax j hjM
    calc
      (T / (M : ℝ)) * gradNorm gradMap (P (u_h j) - u_h j) ^ 2
        ≤ (T / (M : ℝ)) * (sNorm * l2Norm valMap (P (u_h j) - u_h j) ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad_sq hdt_nn
      _ = (T / (M : ℝ)) * (sNorm * l2Norm valMap (u_h j - P (u_h j)) ^ 2) := by
          rw [hl2_rev]
      _ ≤ (T / (M : ℝ)) * (sNorm * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_j hsNorm_nn) hdt_nn
  have hsum : ∑ j ∈ Finset.Icc 1 n, (T / (M : ℝ)) * gradNorm gradMap (P (u_h j) - u_h j) ^ 2 ≤
      T * sNorm * (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum := by
    have hcoeff_nn : 0 ≤ 2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2) := by
      have := tildeC_pos opt
      positivity
    have hpos_rhs : 0 ≤ (T / (M : ℝ)) *
        (sNorm * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum)) :=
      mul_nonneg hdt_nn (mul_nonneg hsNorm_nn (mul_nonneg hcoeff_nn htail_nn))
    calc
      ∑ j ∈ Finset.Icc 1 n, (T / (M : ℝ)) * gradNorm gradMap (P (u_h j) - u_h j) ^ 2
        ≤ ∑ _j ∈ Finset.Icc 1 n,
            (T / (M : ℝ)) * (sNorm * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum)) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * ((T / (M : ℝ)) *
            (sNorm * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((T / (M : ℝ)) *
            (sNorm * ((2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum))) := by
          have hnM : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn
          gcongr
      _ = T * sNorm * (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum := by
          field_simp [hM_pos.ne']
  calc
    ν * ∑ j ∈ Finset.Icc 1 n, (T / (M : ℝ)) * gradNorm gradMap (P (u_h j) - u_h j) ^ 2
      ≤ ν * (T * sNorm * (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum) := by gcongr
    _ = ν * T * sNorm * (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) * tailSum := by ring

end StiffnessInverse

end Papers.arxiv_2306_03550
