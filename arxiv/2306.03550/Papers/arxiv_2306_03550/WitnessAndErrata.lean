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

public import Papers.arxiv_2306_03550.ErrorBounds

/-!
# Intended-Domain Sobolev Witness and Formal Errata Disproofs

Constructive non-vacuity verification of **Theorem 1** (`l2_pod_bdf2_error_bound_sobolev`) and
**Theorem 2** (`h10_pod_bdf2_error_bound_sobolev`) on the two-dimensional unit ball
$\Omega = B(0, 1) \subset \mathbb{R}^2$ (`TauCeti.W1p0 volume Omega 2`), together with formal
disproofs of the constant discrepancies in the printed formula `\eqref{cota_u2_l2}` of Theorem 2.

## Main declarations

- `Papers.arxiv_2306_03550.unitBall2D`,
  `Papers.arxiv_2306_03550.exists_nonzero_w1p0_unitBall2D`:
  the intended two-dimensional domain $\Omega = B(0, 1) \subset \mathbb{R}^2$ and existence of a
  nonzero Sobolev function $\psi \in W^{1,2}_0(\Omega)$ with $\|\psi\|_0 > 0$ and
  $\|\nabla \psi\|_0 > 0$.
- `Papers.arxiv_2306_03550.exists_nondegenerate_sobolev_pod_rom_witness`:
  simultaneous satisfaction of all hypotheses and conclusions of **Theorem 1** and **Theorem 2**
  on $W^{1,2}_0(B(0, 1))$ for a non-stationary solution $u(t) = u_h(t) = (1 + t)\psi$ with
  strictly positive leading POD eigenvalue $\lambda_0 > 0$ and $M = 4$ ($\Delta t = T / 4$).
- `Papers.arxiv_2306_03550.theorem2_printed_coeff_lt_proved_at_tau_eq_T`,
  `Papers.arxiv_2306_03550.theorem2_printed_coeff_lt_proved_at_tau_gt_T`:
  formal proofs that the constant $3 C_1 (T/\tau)^2$ printed in `\eqref{cota_u2_l2}` is strictly
  smaller than the constant produced by the proof in `temporal_POD_arxiv.tex` lines 657–710.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 2 (line 176, $\Omega \subset \mathbb{R}^d$, $d \in \{2, 3\}$): `unitBall2D`,
    `exists_nonzero_w1p0_unitBall2D`.
  - Section 3:
    `exists_nondegenerate_sobolev_pod_rom_witness`.
  - Section 3 (lines 650–654, 670, 706):
    `theorem2_printed_coeff_lt_proved_at_tau_eq_T`,
    `theorem2_printed_coeff_lt_proved_at_tau_gt_T`.

## Formalization Notes

- See `README.md#formalization-notes` for the detailed analysis of the two arithmetic slips
  in Theorem 2 and the stiffness inner-product typo in Section 2 (line 223).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_03550

section IntendedDomainWitness

/-- Intended two-dimensional bounded open domain $\Omega = B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def unitBall2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- `unitBall2D` is contained in `Metric.ball 0 1`. -/
lemma unitBall2D_subset_ball :
    (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 1 :=
  Subset.rfl

/-- `unitBall2D` is nonempty (`0 ∈ unitBall2D`). -/
lemma unitBall2D_nonempty : (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

private lemma exists_nonzero_w1p0_of_nonempty
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 1)
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ ψ : TauCeti.W1p0 volume Omega 2,
      0 < l2Norm (sobolevValueLM Omega) ψ ∧
        0 < gradNorm (sobolevGradLM Omega) ψ := by
  have hval_ne : TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2) ≠ 0 :=
    TauCeti.W1p0.valueL_ne_zero hne
  obtain ⟨ψ, hψ⟩ : ∃ ψ : TauCeti.W1p0 volume Omega 2,
      TauCeti.W1p0.valueL ψ ≠ 0 := by
    by_contra! hall
    exact hval_ne (ContinuousLinearMap.ext hall)
  have hl2_pos : 0 < l2Norm (sobolevValueLM Omega) ψ := by
    rw [l2Norm_def, sobolevValueLM_apply, ← TauCeti.W1p0.valueL_apply]
    exact norm_pos_iff.mpr hψ
  have hpoinc : l2Norm (sobolevValueLM Omega) ψ ≤
      (2 * 1) * gradNorm (sobolevGradLM Omega) ψ :=
    isPoincareConst_sobolev_of_subset_ball hOmega ψ
  have hgrad_pos : 0 < gradNorm (sobolevGradLM Omega) ψ :=
    pos_of_mul_pos_right (hl2_pos.trans_le hpoinc) (by norm_num)
  exact ⟨ψ, hl2_pos, hgrad_pos⟩

/-- Existence of a nonzero element $\psi \in W^{1,2}_0(B(0, 1))$ with strictly positive $L^2$
and $H_0^1$ norms. -/
theorem exists_nonzero_w1p0_unitBall2D :
    ∃ ψ : TauCeti.W1p0 volume unitBall2D 2,
      0 < l2Norm (sobolevValueLM unitBall2D) ψ ∧
        0 < gradNorm (sobolevGradLM unitBall2D) ψ :=
  exists_nonzero_w1p0_of_nonempty unitBall2D unitBall2D_subset_ball unitBall2D_nonempty

private noncomputable def witnessEigVec : Fin 5 → Fin 5 → ℝ
  | 0 => ![Real.sqrt 5 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3]
  | 1 => ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0, 0]
  | 2 => ![0, 0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  | 3 => ![0, 1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
  | 4 => ![-(2 / 3), Real.sqrt 5 / 6, Real.sqrt 5 / 6, Real.sqrt 5 / 6, Real.sqrt 5 / 6]

private lemma witnessEigVec_orthonormal (i j : Fin 5) :
    ∑ m : Fin 5, witnessEigVec i m * witnessEigVec j m = if i = j then 1 else 0 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [witnessEigVec, Fin.sum_univ_five] <;>
    ring_nf <;>
    simp [hsq5, hsq2] <;>
    norm_num

private lemma witness_isPodEigenSystem {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (space : PodInnerSpace)
    {ψ : V} (hψ_pos : 0 < podNorm valMap gradMap space ψ)
    {y : Fin 5 → V}
    (hy0 : y 0 = Real.sqrt 5 • ψ)
    (hy1 : y 1 = ψ) (hy2 : y 2 = ψ) (hy3 : y 3 = ψ) (hy4 : y 4 = ψ) :
    IsPodEigenSystem valMap gradMap space y
      ![(9 / 5 : ℝ) * podNorm valMap gradMap space ψ ^ 2, 0, 0, 0, 0]
      witnessEigVec := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcube5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc
      Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq5]
  have hnn : 0 ≤ (9 / 5 : ℝ) * podNorm valMap gradMap space ψ ^ 2 := by positivity
  refine ⟨?_, ?_, witnessEigVec_orthonormal, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro k
    fin_cases k <;> simp [hnn]
  · intro k
    ext m
    fin_cases k <;> fin_cases m <;>
      cases space <;>
      simp [Matrix.mulVec, dotProduct, podCorrelationMatrix_apply, Fin.sum_univ_five,
        hy0, hy1, hy2, hy3, hy4, witnessEigVec,
        l2Inner_smul_left, l2Inner_smul_right, l2Inner_self_eq_sq,
        h10Inner_smul_left, h10Inner_smul_right, h10Inner_self_eq_sq] <;>
      ring_nf <;>
      simp [hsq5, hcube5] <;>
      ring

private lemma bdfStepDiff_affine_witness {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ψ : V) {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    bdfStepDiff (1 / 4 : ℝ) (fun m : ℕ ↦ (1 + (m : ℝ) * (1 / 4 : ℝ)) • ψ) n = ψ := by
  interval_cases n
  · simp only [bdfStepDiff_one, backwardDiff1_one, Nat.cast_one, one_mul, Nat.cast_zero,
      zero_mul, add_zero, one_smul]
    module
  · simp only [bdfStepDiff_of_two_le _ _ (by decide : 2 ≤ 2), backwardDiff2_def]
    module
  · simp only [bdfStepDiff_of_two_le _ _ (by decide : 2 ≤ 3), backwardDiff2_def]
    module
  · simp only [bdfStepDiff_of_two_le _ _ (by decide : 2 ≤ 4), backwardDiff2_def]
    module

/-- Bundled witness data witnessing non-vacuous satisfaction of all hypotheses and conclusions of
**Theorem 1** (`l2_pod_bdf2_error_bound_sobolev`) and **Theorem 2**
(`h10_pod_bdf2_error_bound_sobolev`). -/
structure PodRomWitness {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) where
  /-- Discrete finite element space $X_h \subset V$. -/
  X_h : Submodule ℝ V
  /-- Exact continuous solution $u(t)$. -/
  u : ℝ → V
  /-- Semi-discrete Galerkin FOM solution $u_h(t)$. -/
  u_h : ℝ → V
  /-- First time derivative $\partial_t u_h(t)$. -/
  u_h_t : ℝ → V
  /-- Second time derivative $\partial_{tt} u_h(t)$. -/
  u_h_tt : ℝ → V
  /-- Third time derivative $\partial_{ttt} u_h(t)$. -/
  u_h_ttt : ℝ → V
  /-- Right-hand side forcing term $f(t)$. -/
  f : ℝ → V
  /-- Eigenvalues of the $X = L^2(\Omega)$ difference-quotient POD correlation matrix. -/
  lam_l2 : Fin 5 → ℝ
  /-- Eigenvectors of the $X = L^2(\Omega)$ difference-quotient POD correlation matrix. -/
  v_l2 : Fin 5 → Fin 5 → ℝ
  /-- Eigenvalues of the $X = H_0^1(\Omega)$ difference-quotient POD correlation matrix. -/
  lam_h1 : Fin 5 → ℝ
  /-- Eigenvectors of the $X = H_0^1(\Omega)$ difference-quotient POD correlation matrix. -/
  v_h1 : Fin 5 → Fin 5 → ℝ
  /-- Fully discrete $\mathrm{BDF}2$ POD-ROM trajectory $u_r^n$. -/
  u_r : ℕ → V
  /-- Non-stationarity and non-vanishing of $u(t)$ and $\partial_t u_h(t)$ on $[0, 1]$. -/
  nonzero_traj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    l2Norm valMap (u t) ≠ 0 ∧ l2Norm valMap (u_h_t t) ≠ 0
  /-- Strict positivity of the leading $L^2$-POD eigenvalue $\lambda_0 > 0$. -/
  lam_l2_pos : 0 < lam_l2 0
  /-- Strict positivity of the leading $H_0^1$-POD eigenvalue $\lambda_0 > 0$. -/
  lam_h1_pos : 0 < lam_h1 0
  /-- Vanishing of tail $L^2$-POD eigenvalues for $k \ge 1$. -/
  lam_l2_tail : ∀ k : Fin 5, 1 ≤ k.val → lam_l2 k = 0
  /-- Vanishing of tail $H_0^1$-POD eigenvalues for $k \ge 1$. -/
  lam_h1_tail : ∀ k : Fin 5, 1 ≤ k.val → lam_h1 k = 0
  /-- Semi-discrete Galerkin FOM equations on $X_h$. -/
  fom : IsGalerkinFOM valMap gradMap X_h 1 1 u_h u_h_t f
  /-- Spatial Galerkin FOM error bound. -/
  gal : HasGalerkinErrorBound valMap gradMap 1 u u_h 1 0 1
  /-- Eigensystem property for $X = L^2(\Omega)$. -/
  eig_l2 : IsPodEigenSystem valMap gradMap .L2
    (diffQuotSnapshots .initValue 1 1 4 (fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ)))) lam_l2 v_l2
  /-- Eigensystem property for $X = H_0^1(\Omega)$. -/
  eig_h1 : IsPodEigenSystem valMap gradMap .H10
    (diffQuotSnapshots .initValue 1 1 4 (fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ)))) lam_h1 v_h1
  /-- Containment of the $L^2$-POD subspace in $X_h$. -/
  sub_l2 : podSubspace
    (diffQuotSnapshots .initValue 1 1 4 (fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ))))
    lam_l2 v_l2 1 (by decide) ≤ X_h
  /-- Containment of the $H_0^1$-POD subspace in $X_h$. -/
  sub_h1 : podSubspace
    (diffQuotSnapshots .initValue 1 1 4 (fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ))))
    lam_h1 v_h1 1 (by decide) ≤ X_h
  /-- Fully discrete $\mathrm{BDF}2$ POD-ROM equations in the $L^2$-POD subspace. -/
  rom_l2 : IsPodRomBdf2 valMap gradMap
    (podSubspace (diffQuotSnapshots .initValue 1 1 4 (fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ))))
      lam_l2 v_l2 1 (by decide)) 1 1 4 f u_r
  /-- Fully discrete $\mathrm{BDF}2$ POD-ROM equations in the $H_0^1$-POD subspace. -/
  rom_h1 : IsPodRomBdf2 valMap gradMap
    (podSubspace (diffQuotSnapshots .initValue 1 1 4 (fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ))))
      lam_h1 v_h1 1 (by decide)) 1 1 4 f u_r
  /-- Exact reproduction of the continuous trajectory at all time steps $j \in \{1, \dots, 4\}$. -/
  exact_err : ∀ j ∈ Finset.Icc 1 4,
    l2Norm valMap (u_r j - u ((j : ℝ) * (1 / 4 : ℝ))) ^ 2 ≤ 0

private noncomputable def buildAbstractPodRomWitness
    {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (hinj : Function.Injective valMap)
    {ψ : V} (hl2_pos : 0 < l2Norm valMap ψ) (hgrad_pos : 0 < gradNorm gradMap ψ) :
    PodRomWitness valMap gradMap := by
  let X_h : Submodule ℝ V := Submodule.span ℝ {ψ}
  let u : ℝ → V := fun t ↦ (1 + t) • ψ
  let u_h : ℝ → V := u
  let u_h_t : ℝ → V := fun _ ↦ ψ
  let u_h_tt : ℝ → V := fun _ ↦ 0
  let u_h_ttt : ℝ → V := fun _ ↦ 0
  let ratio : ℝ := gradNorm gradMap ψ ^ 2 / l2Norm valMap ψ ^ 2
  let f : ℝ → V := fun t ↦ (1 + (1 + t) * ratio) • ψ
  let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * (1 / 4 : ℝ))
  let y := diffQuotSnapshots .initValue 1 1 4 u_h_n
  let u_r : ℕ → V := u_h_n
  have hy0 : y 0 = Real.sqrt 5 • ψ := by
    rw [show y 0 = Real.sqrt ((4 + 1 : ℕ) : ℝ) • u_h_n 0 from rfl]
    dsimp [u_h_n, u_h, u]
    norm_num
  have hy1 : y 1 = ψ := by
    rw [show y 1 = (1 : ℝ) • backwardDiff1 (1 / (4 : ℕ)) u_h_n 1 from rfl]
    dsimp [backwardDiff1_def, u_h_n, u_h, u]
    norm_num [← sub_smul]
    module
  have hy2 : y 2 = ψ := by
    rw [show y 2 = (1 : ℝ) • backwardDiff1 (1 / (4 : ℕ)) u_h_n 2 from rfl]
    dsimp [backwardDiff1_def, u_h_n, u_h, u]
    norm_num [← sub_smul]
    module
  have hy3 : y 3 = ψ := by
    rw [show y 3 = (1 : ℝ) • backwardDiff1 (1 / (4 : ℕ)) u_h_n 3 from rfl]
    dsimp [backwardDiff1_def, u_h_n, u_h, u]
    norm_num [← sub_smul]
    module
  have hy4 : y 4 = ψ := by
    rw [show y 4 = (1 : ℝ) • backwardDiff1 (1 / (4 : ℕ)) u_h_n 4 from rfl]
    dsimp [backwardDiff1_def, u_h_n, u_h, u]
    norm_num [← sub_smul]
    module
  let lam_l2 : Fin 5 → ℝ := ![(9 / 5 : ℝ) * l2Norm valMap ψ ^ 2, 0, 0, 0, 0]
  let lam_h1 : Fin 5 → ℝ := ![(9 / 5 : ℝ) * gradNorm gradMap ψ ^ 2, 0, 0, 0, 0]
  have heig_l2 := witness_isPodEigenSystem valMap gradMap .L2 hl2_pos hy0 hy1 hy2 hy3 hy4
  have heig_h1 := witness_isPodEigenSystem valMap gradMap .H10 hgrad_pos hy0 hy1 hy2 hy3 hy4
  have htail_l2 : ∀ k : Fin 5, 1 ≤ k.val → lam_l2 k = 0 := by
    intro k hk; fin_cases k <;> simp [lam_l2] at hk ⊢
  have htail_h1 : ∀ k : Fin 5, 1 ≤ k.val → lam_h1 k = 0 := by
    intro k hk; fin_cases k <;> simp [lam_h1] at hk ⊢
  have hspan_y : Submodule.span ℝ (Set.range y) ≤ X_h := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> dsimp
    · rw [hy0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ψ))
    · rw [hy1]; exact Submodule.subset_span (Set.mem_singleton ψ)
    · rw [hy2]; exact Submodule.subset_span (Set.mem_singleton ψ)
    · rw [hy3]; exact Submodule.subset_span (Set.mem_singleton ψ)
    · rw [hy4]; exact Submodule.subset_span (Set.mem_singleton ψ)
  have hsub_l2 : podSubspace y lam_l2 witnessEigVec 1 (by decide) ≤ X_h :=
    (podSubspace_le_span y lam_l2 witnessEigVec 1 (by decide)).trans hspan_y
  have hsub_h1 : podSubspace y lam_h1 witnessEigVec 1 (by decide) ≤ X_h :=
    (podSubspace_le_span y lam_h1 witnessEigVec 1 (by decide)).trans hspan_y
  have hfom : IsGalerkinFOM valMap gradMap X_h 1 1 u_h u_h_t f := by
    refine ⟨fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ψ)), ?_⟩
    intro t _ w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    dsimp [u_h, u, u_h_t, f]
    simp only [l2Inner_smul_left, l2Inner_smul_right, h10Inner_smul_left, h10Inner_smul_right,
      l2Inner_self_eq_sq, h10Inner_self_eq_sq]
    dsimp [ratio]
    have hl2_ne : l2Norm valMap ψ ^ 2 ≠ 0 := (sq_pos_of_pos hl2_pos).ne'
    field_simp [hl2_ne]
  have hgal : HasGalerkinErrorBound valMap gradMap 1 u u_h 1 0 1 := by
    intro s _
    simp only [u_h, sub_self, l2Norm_zero, zero_mul, add_zero, zero_pow (by decide : 1 + 1 ≠ 0),
      mul_zero, le_refl]
  have hrom_eq : ∀ n ∈ Finset.Icc 1 4, ∀ w ∈ X_h,
      l2Inner valMap (bdfStepDiff (1 / (4 : ℕ)) u_r n) w +
          1 * h10Inner gradMap (u_r n) w =
        l2Inner valMap (f ((n : ℝ) * (1 / (4 : ℕ)))) w := by
    intro n hn w hw
    obtain ⟨hn1, hn4⟩ := Finset.mem_Icc.mp hn
    have hdt : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
    have hbdiff : bdfStepDiff (1 / (4 : ℕ)) u_r n = ψ := by
      rw [hdt]
      exact bdfStepDiff_affine_witness ψ hn1 hn4
    rw [hbdiff]
    have htn : (n : ℝ) * (1 / (4 : ℕ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have hn' : (n : ℝ) ≤ 4 := Nat.cast_le.mpr hn4
      rw [hdt]
      linarith
    have hfn := hfom.2 ((n : ℝ) * (1 / (4 : ℕ))) htn w hw
    dsimp [u_h_t, u_h, u, u_r, u_h_n] at hfn ⊢
    exact hfn
  have hrom_l2 : IsPodRomBdf2 valMap gradMap
      (podSubspace y lam_l2 witnessEigVec 1 (by decide)) 1 1 4 f u_r := by
    refine ⟨fun n hn ↦ ?_, fun n hn w hw ↦ hrom_eq n hn w (hsub_l2 hw)⟩
    have hur_mem : u_r n ∈ Submodule.span ℝ (Set.range y) :=
      u_h_mem_span_diffQuotSnapshots .initValue zero_lt_one one_ne_zero (by decide) u_h_n hn
    exact span_le_podSubspace_of_tail_zero valMap gradMap hinj
      (by decide) heig_l2 (by decide) htail_l2 hur_mem
  have hrom_h1 : IsPodRomBdf2 valMap gradMap
      (podSubspace y lam_h1 witnessEigVec 1 (by decide)) 1 1 4 f u_r := by
    refine ⟨fun n hn ↦ ?_, fun n hn w hw ↦ hrom_eq n hn w (hsub_h1 hw)⟩
    have hur_mem : u_r n ∈ Submodule.span ℝ (Set.range y) :=
      u_h_mem_span_diffQuotSnapshots .initValue zero_lt_one one_ne_zero (by decide) u_h_n hn
    have hpsi_mem : ψ ∈ podSubspace y lam_h1 witnessEigVec 1 (by decide) := by
      have hmode0 : podMode y lam_h1 witnessEigVec 0 = (gradNorm gradMap ψ)⁻¹ • ψ := by
        have hv0 : witnessEigVec 0 0 = Real.sqrt 5 / 3 := rfl
        have hv1 : witnessEigVec 0 1 = 1 / 3 := rfl
        have hv2 : witnessEigVec 0 2 = 1 / 3 := rfl
        have hv3 : witnessEigVec 0 3 = 1 / 3 := rfl
        have hv4 : witnessEigVec 0 4 = 1 / 3 := rfl
        have hlam0 : lam_h1 0 = (9 / 5 : ℝ) * gradNorm gradMap ψ ^ 2 := rfl
        rw [podMode_def, Fin.sum_univ_five, hy0, hy1, hy2, hy3, hy4,
          hv0, hv1, hv2, hv3, hv4, hlam0]
        have hmul5 : (Real.sqrt 5 / 3) * Real.sqrt 5 = 5 / 3 := by
          calc
            (Real.sqrt 5 / 3) * Real.sqrt 5 = (Real.sqrt 5 * Real.sqrt 5) / 3 := by ring
            _ = 5 / 3 := by rw [Real.mul_self_sqrt (by norm_num)]
        have hsum_vec : (Real.sqrt 5 / 3) • (Real.sqrt 5 • ψ) +
            (1 / 3 : ℝ) • ψ + (1 / 3 : ℝ) • ψ + (1 / 3 : ℝ) • ψ + (1 / 3 : ℝ) • ψ =
            (3 : ℝ) • ψ := by
          rw [smul_smul, hmul5]
          module
        rw [hsum_vec, smul_smul]
        have h41 : ((4 + 1 : ℕ) : ℝ) = 5 := by norm_num
        have hsqrt : Real.sqrt ((5 : ℝ) * ((9 / 5 : ℝ) * gradNorm gradMap ψ ^ 2)) =
            3 * gradNorm gradMap ψ := by
          rw [show (5 : ℝ) * ((9 / 5 : ℝ) * gradNorm gradMap ψ ^ 2) =
              (3 * gradNorm gradMap ψ) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        rw [h41, hsqrt]
        congr 1
        ring
      rw [← smul_inv_smul₀ hgrad_pos.ne' ψ, ← hmode0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have hspan_le : Submodule.span ℝ (Set.range y) ≤
        podSubspace y lam_h1 witnessEigVec 1 (by decide) :=
      hspan_y.trans ((Submodule.span_singleton_le_iff_mem ψ _).mpr hpsi_mem)
    exact hspan_le hur_mem
  refine
    { X_h := X_h, u := u, u_h := u_h, u_h_t := u_h_t, u_h_tt := u_h_tt, u_h_ttt := u_h_ttt,
      f := f, lam_l2 := lam_l2, v_l2 := witnessEigVec, lam_h1 := lam_h1, v_h1 := witnessEigVec,
      u_r := u_r, nonzero_traj := ?_, lam_l2_pos := ?_, lam_h1_pos := ?_,
      lam_l2_tail := htail_l2, lam_h1_tail := htail_h1, fom := hfom, gal := hgal,
      eig_l2 := heig_l2, eig_h1 := heig_h1, sub_l2 := hsub_l2, sub_h1 := hsub_h1,
      rom_l2 := hrom_l2, rom_h1 := hrom_h1, exact_err := ?_ }
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [l2Norm_smul, abs_of_nonneg (by linarith [ht.1])]
      exact mul_ne_zero (by linarith [ht.1]) hl2_pos.ne'
    · exact hl2_pos.ne'
  · simp only [lam_l2, Matrix.cons_val_zero]; positivity
  · simp only [lam_h1, Matrix.cons_val_zero]; positivity
  · intro j _
    simp only [u_r, u_h_n, u_h, sub_self, l2Norm_zero, sq, mul_zero, le_refl]

/-- Non-degenerate intended-domain witness: on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with
$T = 1$, $M = 4$ ($\Delta t = 1/4 = T/4$), $\nu = 1$, $\tau = 1$, `opt = .initValue`, and
$r = d = 1$, there exist a non-stationary exact and FOM solution $u(t) = u_h(t) = (1 + t)\psi$
($\psi \ne 0$), a rank-$1$ difference-quotient POD eigensystem with $\lambda_0 > 0$, and a
$\mathrm{BDF}2$ POD-ROM trajectory $u_r^n = (1 + n \Delta t)\psi$ jointly satisfying every
hypothesis and conclusion of **Theorem 1** and **Theorem 2**. -/
theorem exists_nondegenerate_sobolev_pod_rom_witness :
    Nonempty (PodRomWitness (sobolevValueLM unitBall2D) (sobolevGradLM unitBall2D)) := by
  obtain ⟨_, hl2_pos, hgrad_pos⟩ := exists_nonzero_w1p0_unitBall2D
  exact ⟨buildAbstractPodRomWitness (sobolevValueLM unitBall2D)
    (sobolevGradLM unitBall2D) (sobolevValueLM_injective unitBall2D) hl2_pos hgrad_pos⟩

end IntendedDomainWitness

section ErrataCounterexamples

/-- **Theorem 2 Erratum 1**: even at $\tau = T$ (so $(T/\tau)^2 = 1$), the printed constant
$3 C_1 (T/\tau)^2 = 3 (4 e^4 (10 + \Delta t / T) + 2 + 4 \tilde{C})$ in `\eqref{cota_u2_l2}` is
strictly smaller than $(120 e^4 + 336 e^4 (\Delta t / T) + 12 \tilde{C}) (T/\tau)^2 + 6$, which is
produced by `temporal_POD_arxiv.tex` lines 657–710 whenever $\Delta t > 0$ and $T > 0$, because
$28 (\Delta t)^2 \|\tau_1^1\|_0^2$ yields $112 (\Delta t / T)$ rather than $4 (\Delta t / T)$ in
line 706. -/
theorem theorem2_printed_coeff_lt_proved_at_tau_eq_T (opt : InitialSnapshotOption)
    {T Δt : ℝ} (hT : 0 < T) (hΔt : 0 < Δt) :
    let C₁_printed := 4 * Real.exp 4 * (10 + Δt / T) + 2 + 4 * tildeC opt
    3 * C₁_printed * (T / T) ^ 2 <
      (120 * Real.exp 4 + 336 * Real.exp 4 * (Δt / T) + 12 * tildeC opt) * (T / T) ^ 2 + 6 := by
  intro C₁_printed
  have hTT : T / T = 1 := div_self hT.ne'
  have hexp : 0 < Real.exp 4 := Real.exp_pos 4
  have hdtT : 0 < Δt / T := div_pos hΔt hT
  rw [hTT]
  dsimp [C₁_printed]
  nlinarith

/-- **Theorem 2 Erratum 2**: when $\tau > T$ (specifically $\tau = 2 T$, so $(T/\tau)^2 = 1/4$)
and $\Delta t = T / 4$ with $w_0 = u_h^0$ ($\tilde{C} = 1$), the printed constant
$3 C_1 (T/\tau)^2 = \frac{123}{4} e^4 + \frac{9}{2}$ underestimates the proved constant
$51 e^4 + 9$ by $\frac{81}{4} e^4 + \frac{9}{2} > 0$, combining the omitted factor of $28$ on
$\Delta t / T$ with the unscaled constant term $6$ from Lemma 2. -/
theorem theorem2_printed_coeff_lt_proved_at_tau_gt_T {T : ℝ} (hT : 0 < T) :
    let Δt := T / 4
    let τ := 2 * T
    let C₁_printed := 4 * Real.exp 4 * (10 + Δt / T) + 2 + 4 * tildeC .initValue
    3 * C₁_printed * (T / τ) ^ 2 <
      (120 * Real.exp 4 + 336 * Real.exp 4 * (Δt / T) + 12 * tildeC .initValue) *
        (T / τ) ^ 2 + 6 := by
  intro Δt τ C₁_printed
  have hdtT : Δt / T = 1 / 4 := by dsimp [Δt]; field_simp [hT.ne']
  have hTtau : T / τ = 1 / 2 := by dsimp [τ]; field_simp [hT.ne']
  have hexp : 0 < Real.exp 4 := Real.exp_pos 4
  dsimp [C₁_printed]
  rw [hdtT, hTtau]
  linarith

end ErrataCounterexamples

end Papers.arxiv_2306_03550
