module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall Bootland, Victorita Dolean, Frédéric
   Nataf, Pierre-Henri Tournier, "A Robust and Adaptive GenEO-Type Domain Decomposition
   Preconditioner for $$\textbf{H}(\textbf{curl})$$ Problems in Three-Dimensional General
   Topologies", arXiv:2311.18783v3, https://arxiv.org/abs/2311.18783, DOI:
   https://doi.org/10.1007/s10915-025-03061-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18783.SplitNearKernelAS

/-!
# GenEO Coarse Space Enrichment and Robust Two-Level Convergence

Formalization of Section 3.2 of Bootland–Dolean–Nataf–Tournier (`arXiv:2311.18783v3`), introducing
the local generalized eigenvalue problem (`\label{gevp:tauthresholdAS}`, `\eqref{eq:eigAtildeBAS}`),
the GenEO coarse space `V_{\mathrm{GenEO}}^\tau`, the spectral threshold projection `\pi_j`, the
local GEVP lower bound (`\label{lem:GEVPbound}`,
`\eqref{eq:gevpLowerBoundAS}`), the combined coarse space `V_0 = V_G + V_{\mathrm{GenEO}}^\tau`
(`\eqref{eq:V0GenEOAS}`), the stable decomposition with `c_T = (1 + k_1 \tau)^{-1}`
(`\label{lem:stable2}`, `\eqref{eq:c_T-GenEO}`), the main condition number theorem
`\kappa(M_{\mathrm{AS},2}^{-1} A) \le (1 + k_1 \tau) k_0` (Theorem 3.7), and a non-degenerate
overlapping two-subdomain witness jointly satisfying all theorem hypotheses.

## Main declarations

- **GenEO GEVP and coarse space (`\label{gevp:tauthresholdAS}`, `\eqref{eq:eigAtildeBAS}`)**:
  `IsLocalGenEOEigenpair`, `localGenEOCoarseSubspace`, `genEOCoarseSpace`.
- **Spectral threshold projection `\pi_j` and GEVP bound
  (`\label{lem:GEVPbound}`, `\eqref{eq:gevpLowerBoundAS}`)**:
  `localGenEOProj`, `transpose_mul_diag_mul_one_sub_orthProj_genEOProj_mem`,
  `localGenEO_gevp_bound`.
- **Combined SNK–GenEO coarse space (`\eqref{eq:V0GenEOAS}`), stable decomposition
  (`\label{lem:stable2}`, `\eqref{eq:c_T-GenEO}`), and Theorem 3.7**:
  `snkGenEOCoarseSpace`, `asSNKGenEO_stable_decomposition`, `asSNKGenEO_eigenvalue_mem_Icc`,
  `asSNKGenEO_condition_number_bound`.
- **Joint-satisfiability witness**: `exists_asSNKGenEO_joint_witness`.

## Source correspondence

- `paper_rerevised_arxiv.tex` (`arXiv:2311.18783v3`):
  - Section 3.2 (`\label{gevp:tauthresholdAS}`, `\eqref{eq:eigAtildeBAS}`, lines 429–440):
    `IsLocalGenEOEigenpair`, `localGenEOCoarseSubspace`, `genEOCoarseSpace`.
  - Section 3.2 (`\label{def:proj_pi}`, lines 444–450): `localGenEOProj`,
    `transpose_mul_diag_mul_one_sub_orthProj_genEOProj_mem`.
  - Section 3.2 (`\label{lem:GEVPbound}`, `\eqref{eq:gevpLowerBoundAS}`, lines 452–459):
    `localGenEO_gevp_bound`.
  - Section 3.2 (`\eqref{eq:V0GenEOAS}`, `\eqref{eq:c_T-GenEO}`,
    lines 461–493): `snkGenEOCoarseSpace`, `asSNKGenEO_stable_decomposition`.
  - Section 3.2 (Theorem 3.7, lines 502–507): `asSNKGenEO_eigenvalue_mem_Icc`,
    `asSNKGenEO_condition_number_bound`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2311_18783

/-! ### 1. Local GenEO Generalised Eigenvalue Problem -/

section GenEODefinitions

/-- **GenEO generalised eigenpair (`\label{gevp:tauthresholdAS}`, `\eqref{eq:eigAtildeBAS}`)**:
`(V, λ)` with `V ≠ 0` satisfying
`(I - ξ_{0j}ᵀ) D_j (R_j A R_jᵀ) D_j (I - ξ_{0j}) V = λ A_j^{\mathrm{Neu}} V`. -/
def IsLocalGenEOEigenpair {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (j : ι) (lam : ℝ) (V : m j → ℝ) : Prop :=
  PaperLib.Matrix.IsPencilEigenpair (snkLocalOp hB R D G A j) (ANeu j) lam V

theorem isLocalGenEOEigenpair_iff {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (j : ι) (lam : ℝ) (V : m j → ℝ) :
    IsLocalGenEOEigenpair hB R D G A ANeu j lam V ↔
      V ≠ 0 ∧ snkLocalOp hB R D G A j *ᵥ V = lam • (ANeu j *ᵥ V) :=
  PaperLib.Matrix.isPencilEigenpair_iff

/-- The local GenEO coarse subspace `V_{j,\mathrm{GenEO}}^\tau ⊂ ℝ^n`, defined as the image
under `R_jᵀ D_j (I - ξ_{0j})` of the
local upper pencil eigenspace
`V_{j,\tau} = \mathrm{span}\{V_{jk} \mid \lambda_{jk} > \tau\}`. -/
noncomputable def localGenEOCoarseSubspace {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) (j : ι) : Submodule ℝ (n → ℝ) :=
  (Matrix.pencilUpperSubspace (snkLocalOp hB R D G A j) (ANeu j) τ).map
    (((R j)ᵀ * D j * (1 - localOrthProj hB R G j)).mulVecLin)

theorem localGenEOCoarseSubspace_def {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) (j : ι) :
    localGenEOCoarseSubspace hB R D G A ANeu τ j =
      (Matrix.pencilUpperSubspace (snkLocalOp hB R D G A j) (ANeu j) τ).map
        (((R j)ᵀ * D j * (1 - localOrthProj hB R G j)).mulVecLin) := by
  rfl

/-- The global GenEO coarse space `V_{\mathrm{GenEO}}^\tau := \sum_j V_{j,\mathrm{GenEO}}^\tau`. -/
noncomputable def genEOCoarseSpace {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) : Submodule ℝ (n → ℝ) :=
  ⨆ j : ι, localGenEOCoarseSubspace hB R D G A ANeu τ j

theorem genEOCoarseSpace_def {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) :
    genEOCoarseSpace hB R D G A ANeu τ =
      ⨆ j : ι, localGenEOCoarseSubspace hB R D G A ANeu τ j := by
  rfl

/-- Every local GenEO coarse subspace is contained in `genEOCoarseSpace`. -/
theorem localGenEOCoarseSubspace_le {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) (j : ι) :
    localGenEOCoarseSubspace hB R D G A ANeu τ j ≤
      genEOCoarseSpace hB R D G A ANeu τ :=
  le_iSup (localGenEOCoarseSubspace hB R D G A ANeu τ) j

/-- The spectral threshold projection `\pi_j` from `ℝ^{n_j}` onto
`V_{j,\tau} = \mathrm{span}\{V_{jk} \mid \lambda_{jk} > \tau\}` parallel to
`\mathrm{span}\{V_{jk} \mid \lambda_{jk} \le \tau\}`. -/
noncomputable def localGenEOProj {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    (hANeu : ∀ i, (ANeu i).PosDef) (τ : ℝ) (j : ι) : Matrix (m j) (m j) ℝ :=
  Matrix.pencilThresholdProj (hANeu j) (isSymm_snkLocalOp hB hA.isHermitian.isSymm R hD G j) τ

theorem localGenEOProj_def {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    (hANeu : ∀ i, (ANeu i).PosDef) (τ : ℝ) (j : ι) :
    localGenEOProj hB hA R hD G hANeu τ j =
      Matrix.pencilThresholdProj (hANeu j)
        (isSymm_snkLocalOp hB hA.isHermitian.isSymm R hD G j) τ := by
  rfl

/-- For every `v : m j → ℝ`, the lifted GenEO mode
`R_jᵀ D_j (I - ξ_{0j}) \pi_j v` lies in `genEOCoarseSpace` (`\eqref{eq:V0GenEOAS}`). -/
theorem transpose_mul_diag_mul_one_sub_orthProj_genEOProj_mem {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    (hANeu : ∀ i, (ANeu i).PosDef) (τ : ℝ) (j : ι) (v : m j → ℝ) :
    (R j)ᵀ *ᵥ (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ
        (localGenEOProj hB hA R hD G hANeu τ j *ᵥ v))) ∈
      genEOCoarseSpace hB R D G A ANeu τ := by
  apply localGenEOCoarseSubspace_le hB R D G A ANeu τ j
  rw [localGenEOCoarseSubspace_def]
  refine ⟨localGenEOProj hB hA R hD G hANeu τ j *ᵥ v, ?_, ?_⟩
  · rw [localGenEOProj_def]
    exact Matrix.pencilThresholdProj_mulVec_mem (hANeu j)
      (isSymm_snkLocalOp hB hA.isHermitian.isSymm R hD G j) τ v
  · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

end GenEODefinitions

/-! ### 2. Local GEVP Lower Bound,
Stable Decomposition, and Main GenEO Theorem -/

section GenEOConvergence

private lemma dotProduct_mulVec_adj_genEO {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (x : q → ℝ) (y : p → ℝ) :
    y ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ y) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_comm (β := ℝ)).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Lemma (`\label{lem:GEVPbound}`, `\eqref{eq:gevpLowerBoundAS}`)**: for every threshold
`0 ≤ τ` (in particular `τ > 0`) and every local vector `U_j : m j → ℝ`,
`(R_j A R_jᵀ D_j (I - ξ_{0j}) (I - \pi_j) U_j) \cdot (D_j (I - ξ_{0j}) (I - \pi_j) U_j)`
`≤ τ (A_j^{\mathrm{Neu}} U_j \cdot U_j)`. -/
theorem localGenEO_gevp_bound {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (R : ∀ i, Matrix (m i) n ℝ)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i a b, a ≠ b → D i a b = 0)
    (G : Submodule ℝ (n → ℝ)) {ANeu : ∀ i, Matrix (m i) (m i) ℝ}
    (hANeu : ∀ i, (ANeu i).PosDef) {τ : ℝ} (hτ : 0 ≤ τ) (j : ι) (U_j : m j → ℝ) :
    (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ
        ((1 - localGenEOProj hB hA R hD G hANeu τ j) *ᵥ U_j))) ⬝ᵥ
      (localDirichletMatrix A R j *ᵥ
        (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ
          ((1 - localGenEOProj hB hA R hD G hANeu τ j) *ᵥ U_j)))) ≤
      τ * (U_j ⬝ᵥ (ANeu j *ᵥ U_j)) := by
  have hDj : (D j)ᵀ = D j := by
    ext a b
    by_cases hab : a = b
    · subst hab; rfl
    · simp [Matrix.transpose_apply, hD j a b hab, hD j b a (Ne.symm hab)]
  set w : m j → ℝ := (1 - localGenEOProj hB hA R hD G hANeu τ j) *ᵥ U_j
  have hrew :
      (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ w)) ⬝ᵥ
          (localDirichletMatrix A R j *ᵥ (D j *ᵥ ((1 - localOrthProj hB R G j) *ᵥ w))) =
        w ⬝ᵥ (snkLocalOp hB R D G A j *ᵥ w) := by
    rw [snkLocalOp_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_adj_genEO (1 - localOrthProj hB R G j)ᵀ, Matrix.transpose_transpose,
      dotProduct_mulVec_adj_genEO (D j), hDj]
  rw [hrew]
  exact Matrix.dotProduct_one_sub_pencilThresholdProj_mulVec_le (hANeu j)
    (isSymm_snkLocalOp hB hA.isHermitian.isSymm R hD G j) hτ U_j

/-- The combined SNK + GenEO coarse space `V_0 := V_G + V_{\mathrm{GenEO}}^\tau`
(`\eqref{eq:V0GenEOAS}`). -/
noncomputable def snkGenEOCoarseSpace {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) : Submodule ℝ (n → ℝ) :=
  splitNearKernelSpace R D G ⊔ genEOCoarseSpace hB R D G A ANeu τ

theorem snkGenEOCoarseSpace_def {ι n : Type*} {m : ι → Type*}
    [Fintype n] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {B : ∀ i, Matrix (m i) (m i) ℝ} (hB : ∀ i, (B i).PosDef)
    (R : ∀ i, Matrix (m i) n ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (G : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (ANeu : ∀ i, Matrix (m i) (m i) ℝ)
    (τ : ℝ) :
    snkGenEOCoarseSpace hB R D G A ANeu τ =
      splitNearKernelSpace R D G ⊔ genEOCoarseSpace hB R D G A ANeu τ := by
  rfl

/-- **Lemma (`\label{lem:stable2}`, `\eqref{eq:c_T-GenEO}`)**: stable decomposition for
`\mathcal{R}_{AS,2}` whenever `V_G + V_{\mathrm{GenEO}}^\tau ≤ V_0`, with constant
`c_T = (1 + k_1 \tau)^{-1}`. -/
theorem asSNKGenEO_stable_decomposition {ι n n₀ Elem : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    [Fintype Elem] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : ∀ i, Matrix (m i) (m i) ℝ}
    (hB : ∀ i, (B i).PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {ANeu : ∀ i, Matrix (m i) (m i) ℝ} (hANeu : ∀ i, (ANeu i).PosDef)
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K)
    (G : Submodule ℝ (n → ℝ)) {τ : ℝ} (hτ : 0 ≤ τ)
    {V₀ : Submodule ℝ (n → ℝ)} {Z : Matrix n n₀ ℝ}
    (hZ_inj : Function.Injective Z.mulVecLin) (hZ_range : LinearMap.range Z.mulVecLin = V₀)
    (hV₀_le : snkGenEOCoarseSpace hB R D G A ANeu τ ≤ V₀) (u : n → ℝ) :
    ∃ U_D : (n₀ ⊕ Σ i : ι, m i) → ℝ,
      asTransferMatrix A R Z *ᵥ U_D = u ∧
        snkStabilityConst (subdomainIntersectionMultiplicity subElems) τ *
          (U_D ⬝ᵥ (fictitiousBlockMatrix A R Z *ᵥ U_D)) ≤ u ⬝ᵥ (A *ᵥ u) := by
  have hP0_mem : coarseOrthProj A Z *ᵥ u ∈ V₀ :=
    coarseOrthProj_mulVec_mem hA hZ_inj hZ_range u
  rw [← hZ_range] at hP0_mem
  obtain ⟨U₀, hU₀⟩ := hP0_mem
  change Z *ᵥ U₀ = coarseOrthProj A Z *ᵥ u at hU₀
  let U : ∀ i, m i → ℝ := fun i ↦
    D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ
      ((1 - localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i) *ᵥ (R i *ᵥ u)))
  refine ⟨fictitiousVec U₀ U, ?_, ?_⟩
  · rw [asTransferMatrix_mulVec]
    have hsplit_sum :
        (∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u))) =
          (∑ i, (R i)ᵀ *ᵥ U i) +
            ((∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u)))) +
              ∑ i, (R i)ᵀ *ᵥ (D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ
                (localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i *ᵥ (R i *ᵥ u))))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv1 :
          (1 - localOrthProj hB R G i) *ᵥ
              ((1 - localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i) *ᵥ (R i *ᵥ u)) +
            (1 - localOrthProj hB R G i) *ᵥ
              (localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i *ᵥ (R i *ᵥ u)) =
            (1 - localOrthProj hB R G i) *ᵥ (R i *ᵥ u) := by
        rw [← Matrix.mulVec_add, ← Matrix.add_mulVec, sub_add_cancel, Matrix.one_mulVec]
      have hv2 :
          (1 - localOrthProj hB R G i) *ᵥ (R i *ᵥ u) +
            localOrthProj hB R G i *ᵥ (R i *ᵥ u) = R i *ᵥ u := by
        rw [← Matrix.add_mulVec, sub_add_cancel, Matrix.one_mulVec]
      calc
        (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u))
          = (R i)ᵀ *ᵥ (D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ (R i *ᵥ u) +
              localOrthProj hB R G i *ᵥ (R i *ᵥ u))) := by rw [hv2]
        _ = (R i)ᵀ *ᵥ (D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ (R i *ᵥ u))) +
              (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u))) := by
            simp only [Matrix.mulVec_add]
        _ = (R i)ᵀ *ᵥ U i +
              ((R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u))) +
              (R i)ᵀ *ᵥ (D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ
                (localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i *ᵥ (R i *ᵥ u))))) := by
            rw [← hv1]
            simp only [Matrix.mulVec_add]
            dsimp only [U]
            ext r; simp only [Pi.add_apply]; ring
    have hVG_mem :
        (∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u)))) ∈ V₀ := by
      refine hV₀_le (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ ↦ ?_))
      apply transpose_mul_diag_mul_mem_splitNearKernelSpace
      exact Matrix.bilinOrthProj_mulVec_mem (hB i) (localNearKernel R G i) (R i *ᵥ u)
    have hVGenEO_mem :
        (∑ i, (R i)ᵀ *ᵥ (D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ
          (localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i *ᵥ (R i *ᵥ u))))) ∈ V₀ := by
      refine hV₀_le (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦ ?_))
      exact transpose_mul_diag_mul_one_sub_orthProj_genEOProj_mem hB hA.posSemidef R hpou.1 G
        hANeu τ i (R i *ᵥ u)
    have hkill :
        (1 - coarseOrthProj A Z) *ᵥ
            ((∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (localOrthProj hB R G i *ᵥ (R i *ᵥ u)))) +
              ∑ i, (R i)ᵀ *ᵥ (D i *ᵥ ((1 - localOrthProj hB R G i) *ᵥ
                (localGenEOProj hB hA.posSemidef R hpou.1 G hANeu τ i *ᵥ (R i *ᵥ u))))) = 0 := by
      rw [Matrix.mulVec_add, one_sub_coarseOrthProj_mulVec_of_mem hA hZ_inj hZ_range hVG_mem,
        one_sub_coarseOrthProj_mulVec_of_mem hA hZ_inj hZ_range hVGenEO_mem, add_zero]
    have hu_pou := sum_transpose_mul_diag_mul_mulVec hpou u
    rw [hsplit_sum] at hu_pou
    have hproj_pou := congrArg (fun x ↦ (1 - coarseOrthProj A Z) *ᵥ x) hu_pou
    rw [Matrix.mulVec_add, hkill, add_zero] at hproj_pou
    calc
      Z *ᵥ U₀ + (1 - coarseOrthProj A Z) *ᵥ ∑ i, (R i)ᵀ *ᵥ U i
        = coarseOrthProj A Z *ᵥ u + (1 - coarseOrthProj A Z) *ᵥ u := by rw [hU₀, hproj_pou]
      _ = u := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  · rw [fictitiousBlockMatrix_quadForm]
    set k₁ := subdomainIntersectionMultiplicity subElems
    have hcoarse :
        U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) ≤ u ⬝ᵥ (A *ᵥ u) := by
      have heq :
          U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) =
            (coarseOrthProj A Z *ᵥ u) ⬝ᵥ (A *ᵥ (coarseOrthProj A Z *ᵥ u)) := by
        rw [← hU₀, coarseGalerkinMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, dotProduct_mulVec_adj_genEO Zᵀ, Matrix.transpose_transpose]
      rw [heq]
      exact coarseOrthProj_energy_le hA hZ_inj hZ_range u
    have hlocal :
        ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i) ≤
          (k₁ : ℝ) * τ * (u ⬝ᵥ (A *ᵥ u)) := by
      calc
        ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i)
          ≤ ∑ i, τ * ((R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u))) :=
            Finset.sum_le_sum fun i _ ↦
              localGenEO_gevp_bound hB hA.posSemidef R hpou.1 G hANeu hτ i (R i *ᵥ u)
        _ = τ * ∑ i, (R i *ᵥ u) ⬝ᵥ (ANeu i *ᵥ (R i *ᵥ u)) := by rw [← Finset.mul_sum]
        _ ≤ τ * ((k₁ : ℝ) * (u ⬝ᵥ (A *ᵥ u))) :=
            mul_le_mul_of_nonneg_left
              (lemma_k1_neumann_sum_bound helem hA_asm subElems hANeu_asm u) hτ
        _ = (k₁ : ℝ) * τ * (u ⬝ᵥ (A *ᵥ u)) := by ring
    have hsum_le :
        U₀ ⬝ᵥ (coarseGalerkinMatrix A Z *ᵥ U₀) +
            ∑ i, U i ⬝ᵥ (localDirichletMatrix A R i *ᵥ U i) ≤
          (1 + (k₁ : ℝ) * τ) * (u ⬝ᵥ (A *ᵥ u)) := by
      linarith
    rw [snkStabilityConst_def]
    have hpos : 0 < 1 + (k₁ : ℝ) * τ := by positivity
    rw [inv_mul_le_iff₀ hpos]
    exact hsum_le

/-- **Theorem 3.7 (Section 3.2, eigenvalue containment for AS-SNK-GenEO)**: for any threshold
`0 < τ` and coarse space `V₀ = V_G + V_{\mathrm{GenEO}}^\tau`, every real eigenvalue `μ` of
`M_{\mathrm{AS},2}^{-1} A` lies in `[(1 + k_1 \tau)^{-1}, k_0]`. -/
theorem asSNKGenEO_eigenvalue_mem_Icc {ι n n₀ Elem : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype n₀] [DecidableEq n₀] [Fintype Elem] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : ∀ i, Matrix (m i) (m i) ℝ}
    (hB : ∀ i, (B i).PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {ANeu : ∀ i, Matrix (m i) (m i) ℝ} (hANeu : ∀ i, (ANeu i).PosDef)
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K)
    (G : Submodule ℝ (n → ℝ)) {τ : ℝ} (hτ : 0 < τ)
    {Z : Matrix n n₀ ℝ} (hZ_inj : Function.Injective Z.mulVecLin)
    (hZ_range : LinearMap.range Z.mulVecLin = snkGenEOCoarseSpace hB R D G A ANeu τ)
    {μ : ℝ} {u : n → ℝ} (hu : u ≠ 0)
    (heig : (twoLevelASInv A R Z * A) *ᵥ u = μ • u) :
    μ ∈ Set.Icc
      (snkStabilityConst (subdomainIntersectionMultiplicity subElems) τ)
      (ddInteractionMultiplicity A R : ℝ) := by
  classical
  have hBD := posDef_fictitiousBlockMatrix hA hR hZ_inj
  rw [← asPrecondInv_eq_twoLevelASInv hA hR hZ_inj] at heig
  exact fsl_matrix_eigenvalue_mem_Icc hA hBD
    (snkStabilityConst_pos _ hτ.le).le
    (Nat.cast_nonneg _)
    (asTransfer_continuity_bound hA hpou hZ_inj hZ_range)
    (asSNKGenEO_stable_decomposition hA hB hpou hANeu helem hA_asm subElems hANeu_asm G hτ.le
      hZ_inj hZ_range le_rfl)
    hu heig

/-- **Theorem 3.7 (Section 3.2, condition number estimate for AS-SNK-GenEO)**: for a given
user-defined threshold `τ > 0` and coarse space `V_0 = V_G + V_{\mathrm{GenEO}}^\tau`,
`\kappa(M_{\mathrm{AS},2}^{-1} A) \le (1 + k_1 \tau) k_0`. -/
theorem asSNKGenEO_condition_number_bound {ι n n₀ Elem : Type*} {m : ι → Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype n₀] [DecidableEq n₀] [Fintype Elem] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : ∀ i, Matrix (m i) (m i) ℝ}
    (hB : ∀ i, (B i).PosDef) {R : ∀ i, Matrix (m i) n ℝ}
    (hR : ∀ i, Function.Surjective (R i).mulVecLin)
    {D : ∀ i, Matrix (m i) (m i) ℝ} (hpou : IsAlgebraicPartitionOfUnity R D)
    {ANeu : ∀ i, Matrix (m i) (m i) ℝ} (hANeu : ∀ i, (ANeu i).PosDef)
    {elemMat : Elem → Matrix n n ℝ} (helem : ∀ K, (elemMat K).PosSemidef)
    (hA_asm : A = ∑ K : Elem, elemMat K) (subElems : ι → Finset Elem)
    (hANeu_asm : ∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K)
    (G : Submodule ℝ (n → ℝ)) {τ : ℝ} (hτ : 0 < τ)
    {Z : Matrix n n₀ ℝ} (hZ_inj : Function.Injective Z.mulVecLin)
    (hZ_range : LinearMap.range Z.mulVecLin = snkGenEOCoarseSpace hB R D G A ANeu τ) :
    let k₁ := subdomainIntersectionMultiplicity subElems
    let k₀ := ddInteractionMultiplicity A R
    sSup (spectrum ℝ (twoLevelASInv A R Z * A)) /
        sInf (spectrum ℝ (twoLevelASInv A R Z * A)) ≤
      (1 + (k₁ : ℝ) * τ) * (k₀ : ℝ) := by
  classical
  intro k₁ k₀
  have hBD := posDef_fictitiousBlockMatrix hA hR hZ_inj
  have hcT_pos := snkStabilityConst_pos k₁ hτ.le
  have hcond := (fsl_matrix_spectralCond_le hA hBD hcT_pos (Nat.cast_nonneg k₀)
    (asTransfer_continuity_bound hA hpou hZ_inj hZ_range)
    (asSNKGenEO_stable_decomposition hA hB hpou hANeu helem hA_asm subElems hANeu_asm G hτ.le
      hZ_inj hZ_range le_rfl)).1
  rw [asPrecondInv_eq_twoLevelASInv hA hR hZ_inj, snkStabilityConst_def, inv_inv] at hcond
  exact hcond

end GenEOConvergence

/-! ### 3. Non-Degenerate Overlapping Subdomain Joint-Satisfiability Witness -/

section JointWitness

private def witnessElemMat : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![2, -1, 0; -1, 1, 0; 0, 0, 0]
  | 1 => !![0, 0, 0; 0, 1, -1; 0, -1, 2]

private def witnessA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -1, 0; -1, 2, -1; 0, -1, 2]

private def witnessR : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 1, 0]
  | 1 => !![0, 1, 0; 0, 0, 1]

private noncomputable def witnessD : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, (1 / 2 : ℝ)]
  | 1 => !![(1 / 2 : ℝ), 0; 0, 1]

private def witnessANeu : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![2, -1; -1, 1]
  | 1 => !![1, -1; -1, 2]

private noncomputable def witnessZ : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; (1 / 2 : ℝ), (1 / 2 : ℝ); 0, 1]

private lemma witnessElemMat_posSemidef (K : Fin 2) : (witnessElemMat K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases K <;> fin_cases i <;> fin_cases j <;> simp [witnessElemMat]
  · simp only [star_trivial]
    fin_cases K
    · simp only [witnessElemMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]
    · simp only [witnessElemMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 1 - x 2)]

private lemma witnessA_posDef : witnessA.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA]
  · simp only [star_trivial, witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (by ext i; fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2])
    rcases hne with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]

private lemma witnessANeu_posDef (i : Fin 2) : (witnessANeu i).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [witnessANeu]
  · simp only [star_trivial]
    have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hy (by ext a; fin_cases a <;> simp [hall.1, hall.2])
    fin_cases i
    · simp only [witnessANeu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hne with h0 | h1
      · have : 0 < y 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (y 0 - y 1)]
      · have : 0 < y 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 0 - y 1)]
    · simp only [witnessANeu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hne with h0 | h1
      · have : 0 < y 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 1)]
      · have : 0 < y 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (y 0 - y 1)]

/-- **Non-degenerate joint-satisfiability witness** for Theorems 3.3 and 3.7
(`asSNK_condition_number_bound` and `asSNKGenEO_condition_number_bound`): on `ℝ³` decomposed into
two overlapping 2-DOF subdomains `{0, 1}` and `{1, 2}` sharing overlap degree of freedom `1`, with
nontrivial near-kernel `G = span {![1, 1, 1]}` (`G ≠ ⊥`) and threshold `τ = 1`, all hypotheses hold
simultaneously and yield the explicit condition number bound `sSup / sInf ≤ (1 + k₁ τ) k₀ = 4`. -/
theorem exists_asSNKGenEO_joint_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
    let R : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ := fun i ↦
      if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1]
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
      if i = 0 then !![1, 0; 0, (1 / 2 : ℝ)] else !![(1 / 2 : ℝ), 0; 0, 1]
    let ANeu : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
      if i = 0 then !![2, -1; -1, 1] else !![1, -1; -1, 2]
    let elemMat : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun K ↦
      if K = 0 then !![2, -1, 0; -1, 1, 0; 0, 0, 0] else !![0, 0, 0; 0, 1, -1; 0, -1, 2]
    let Z : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; (1 / 2 : ℝ), (1 / 2 : ℝ); 0, 1]
    let G : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![1, 1, 1]}
    let subElems : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
    A.PosDef ∧ ∃ (hB : ∀ i, (ANeu i).PosDef),
      (∀ i, Function.Surjective (R i).mulVecLin) ∧
      IsAlgebraicPartitionOfUnity R D ∧
      (∀ K, (elemMat K).PosSemidef) ∧
      (A = ∑ K : Fin 2, elemMat K) ∧
      (∀ i, (R i)ᵀ * ANeu i * R i = ∑ K ∈ subElems i, elemMat K) ∧
      Function.Injective Z.mulVecLin ∧
      LinearMap.range Z.mulVecLin =
        snkGenEOCoarseSpace hB R D G A ANeu 1 ∧
      G ≠ ⊥ ∧
      ddInteractionMultiplicity A R = 2 ∧
      subdomainIntersectionMultiplicity subElems = 1 ∧
      sSup (spectrum ℝ (twoLevelASInv A R Z * A)) /
          sInf (spectrum ℝ (twoLevelASInv A R Z * A)) ≤ 4 := by
  dsimp only
  have hR_eq : (fun i : Fin 2 ↦
      if i = 0 then (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)
      else !![0, 1, 0; 0, 0, 1]) = witnessR := by
    ext i a b; fin_cases i <;> rfl
  have hD_eq : (fun i : Fin 2 ↦
      if i = 0 then (!![1, 0; 0, (1 / 2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)
      else !![(1 / 2 : ℝ), 0; 0, 1]) = witnessD := by
    ext i a b; fin_cases i <;> rfl
  have hANeu_eq : (fun i : Fin 2 ↦
      if i = 0 then (!![2, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      else !![1, -1; -1, 2]) = witnessANeu := by
    ext i a b; fin_cases i <;> rfl
  have helem_eq : (fun K : Fin 2 ↦
      if K = 0 then (!![2, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      else !![0, 0, 0; 0, 1, -1; 0, -1, 2]) = witnessElemMat := by
    ext K a b; fin_cases K <;> rfl
  let G : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![1, 1, 1]}
  let subElems : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
  have hA : witnessA.PosDef := witnessA_posDef
  have hB : ∀ i, (witnessANeu i).PosDef := witnessANeu_posDef
  have hR : ∀ i, Function.Surjective (witnessR i).mulVecLin := by
    intro i y
    fin_cases i
    · refine ⟨![y 0, y 1, 0], ?_⟩
      ext a; fin_cases a <;>
        simp [witnessR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine ⟨![0, y 0, y 1], ?_⟩
      ext a; fin_cases a <;>
        simp [witnessR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hpou : IsAlgebraicPartitionOfUnity witnessR witnessD := by
    refine ⟨?_, ?_⟩
    · intro i a b hab
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        first | exact (hab rfl).elim | simp [witnessD]
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Fin.sum_univ_two, witnessR, witnessD, Matrix.mul_apply];
        norm_num
  have hA_asm : witnessA = ∑ K : Fin 2, witnessElemMat K := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_two, witnessA, witnessElemMat]; norm_num
  have hANeu_asm : ∀ i, (witnessR i)ᵀ * witnessANeu i * witnessR i =
      ∑ K ∈ subElems i, witnessElemMat K := by
    intro i
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [subElems, witnessR, witnessANeu, witnessElemMat, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hZ_inj : Function.Injective witnessZ.mulVecLin := by
    intro u v huv
    have h0 := congr_fun huv 0
    have h2 := congr_fun huv 2
    simp [witnessZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
    ext k; fin_cases k <;> simp [h0, h2]
  have hG_ne : G ≠ ⊥ := by
    intro hbot
    have hmem : (![1, 1, 1] : Fin 3 → ℝ) ∈ G := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0
    norm_num at h0
  have hk0 : ddInteractionMultiplicity witnessA witnessR = 2 := by
    rw [ddInteractionMultiplicity_def, Matrix.interactionMultiplicity_def]
    simp only [Matrix.transpose_transpose]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ ↦ ?_
      exact (Finset.card_le_univ _).trans (by simp)
    · have h0 : Finset.card (Finset.univ.filter fun j : Fin 2 ↦
          witnessR j * witnessA * (witnessR 0)ᵀ ≠ 0) = 2 := by
        have hflt : (Finset.univ.filter fun j : Fin 2 ↦
            witnessR j * witnessA * (witnessR 0)ᵀ ≠ 0) = Finset.univ := by
          ext j; fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          · intro h0
            have h00 := congr_fun (congr_fun h0 0) 0
            simp [witnessR, witnessA, Matrix.mul_apply, Fin.sum_univ_three] at h00
          · intro h0
            have h01 := congr_fun (congr_fun h0 0) 1
            simp [witnessR, witnessA, Matrix.mul_apply, Fin.sum_univ_three] at h01
        rw [hflt, Finset.card_fin]
      calc (2 : ℕ) = Finset.card (Finset.univ.filter fun j : Fin 2 ↦
            witnessR j * witnessA * (witnessR 0)ᵀ ≠ 0) := h0.symm
        _ ≤ _ := Finset.le_sup
          (f := fun i : Fin 2 ↦ Finset.card
            (Finset.univ.filter fun j : Fin 2 ↦ witnessR j * witnessA * (witnessR i)ᵀ ≠ 0))
          (Finset.mem_univ (0 : Fin 2))
  have hk1 : subdomainIntersectionMultiplicity subElems = 1 := by
    rw [subdomainIntersectionMultiplicity_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun K _ ↦ ?_
      revert K
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · intro _
        refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subElems,
          Finset.mem_singleton] at ha hb
        exact ha.symm.trans hb
      · intro _
        refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subElems,
          Finset.mem_singleton] at ha hb
        exact ha.symm.trans hb
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
      rw [Finset.one_le_card]
      refine ⟨(0 : Fin 2), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, subElems,
        Finset.mem_singleton]
  have hgenEO_bot : genEOCoarseSpace hB witnessR witnessD G witnessA witnessANeu 1 = ⊥ := by
    rw [genEOCoarseSpace_def, iSup_eq_bot]
    intro j
    rw [localGenEOCoarseSubspace_def, Matrix.pencilUpperSubspace_def, Submodule.eq_bot_iff]
    rintro x ⟨v, hv, rfl⟩
    suffices v = 0 by simp [this]
    refine Submodule.span_induction (fun w ⟨lam, hlam, hp⟩ ↦ ?_) rfl
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hv
    exfalso
    have hray := hp.eq_rayleigh_div_of_posDef (hB j)
    have hpos : 0 < w ⬝ᵥ (witnessANeu j *ᵥ w) := by
      simpa only [star_trivial] using (hB j).dotProduct_mulVec_pos hp.ne_zero
    have hnum_le : w ⬝ᵥ (snkLocalOp hB witnessR witnessD G witnessA j *ᵥ w) ≤
        w ⬝ᵥ (witnessANeu j *ᵥ w) := by
      have horth_w : ((1 - localOrthProj hB witnessR G j) *ᵥ w) ⬝ᵥ
          (witnessANeu j *ᵥ ((1 - localOrthProj hB witnessR G j) *ᵥ w)) ≤
          w ⬝ᵥ (witnessANeu j *ᵥ w) :=
        Matrix.one_sub_bilinOrthProj_energy_le (hB j) (localNearKernel witnessR G j) w
      set u := (1 - localOrthProj hB witnessR G j) *ᵥ w
      have hu_orth : (witnessR j *ᵥ (![1, 1, 1] : Fin 3 → ℝ)) ⬝ᵥ (witnessANeu j *ᵥ u) = 0 := by
        have hmem := Matrix.mem_bilinOrthogonal_iff.mp
          (Matrix.one_sub_bilinOrthProj_mulVec_mem (hB j) (localNearKernel witnessR G j) w)
          (witnessR j *ᵥ (![1, 1, 1] : Fin 3 → ℝ))
          ⟨![1, 1, 1], Submodule.subset_span rfl, rfl⟩
        have hBj : (witnessANeu j)ᵀ = witnessANeu j := by
          ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [witnessANeu]
        rw [dotProduct_mulVec_adj_genEO (witnessANeu j), hBj, dotProduct_comm] at hmem
        simpa only [u, localOrthProj_def] using hmem
      have hDj : (witnessD j)ᵀ = witnessD j := by
        ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [witnessD]
      have hrew : w ⬝ᵥ (snkLocalOp hB witnessR witnessD G witnessA j *ᵥ w) =
          (witnessD j *ᵥ u) ⬝ᵥ (localDirichletMatrix witnessA witnessR j *ᵥ (witnessD j *ᵥ u)) := by
        rw [snkLocalOp_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_adj_genEO (1 - localOrthProj hB witnessR G j)ᵀ,
          Matrix.transpose_transpose, dotProduct_mulVec_adj_genEO (witnessD j), hDj]
      rw [hrew]
      fin_cases j
      · simp only [localDirichletMatrix_def, witnessD, witnessA, witnessR, witnessANeu,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply] at horth_w hu_orth ⊢
        ring_nf at horth_w hu_orth ⊢
        rw [hu_orth] at horth_w ⊢
        ring_nf at horth_w ⊢
        linarith [sq_nonneg (u 1)]
      · simp only [localDirichletMatrix_def, witnessD, witnessA, witnessR, witnessANeu,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply] at horth_w hu_orth ⊢
        ring_nf at horth_w hu_orth ⊢
        rw [hu_orth] at horth_w ⊢
        ring_nf at horth_w ⊢
        linarith [sq_nonneg (u 0)]
    have hle1 : lam ≤ 1 := by
      rw [hray, div_le_one hpos]
      exact hnum_le
    linarith
  have hZ_range : LinearMap.range witnessZ.mulVecLin =
      snkGenEOCoarseSpace hB witnessR witnessD G witnessA witnessANeu 1 := by
    rw [snkGenEOCoarseSpace_def, hgenEO_bot, sup_bot_eq, splitNearKernelSpace_def]
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, localNearKernel_def, G]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      have hdecomp : witnessZ *ᵥ c =
          ((witnessR 0)ᵀ * witnessD 0 * witnessR 0) *ᵥ (c 0 • (![1, 1, 1] : Fin 3 → ℝ)) +
          ((witnessR 1)ᵀ * witnessD 1 * witnessR 1) *ᵥ (c 1 • (![1, 1, 1] : Fin 3 → ℝ)) := by
        ext r; fin_cases r <;>
          simp [witnessZ, witnessR, witnessD, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Fin.sum_univ_two, Fin.sum_univ_three]
      rw [hdecomp]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.mem_iSup_of_mem 0 ⟨witnessR 0 *ᵥ (c 0 • (![1, 1, 1] : Fin 3 → ℝ)),
          ⟨c 0 • (![1, 1, 1] : Fin 3 → ℝ), Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩, rfl⟩, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      · refine Submodule.mem_iSup_of_mem 1 ⟨witnessR 1 *ᵥ (c 1 • (![1, 1, 1] : Fin 3 → ℝ)),
          ⟨c 1 • (![1, 1, 1] : Fin 3 → ℝ), Submodule.mem_span_singleton.mpr ⟨c 1, rfl⟩, rfl⟩, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    · intro hx
      refine Submodule.iSup_induction _
        (motive := fun y ↦ ∃ c : Fin 2 → ℝ, witnessZ *ᵥ c = y) hx ?_ ⟨0, by simp⟩
        (fun _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [Matrix.mulVec_add, hc₁, hc₂]⟩)
      rintro i _ ⟨v, ⟨_, hv_mem, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
      fin_cases i
      · refine ⟨![a, 0], ?_⟩
        ext r; fin_cases r <;>
          simp [witnessZ, witnessR, witnessD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine ⟨![0, a], ?_⟩
        ext r; fin_cases r <;>
          simp [witnessZ, witnessR, witnessD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcond := asSNKGenEO_condition_number_bound hA hB hR hpou hB witnessElemMat_posSemidef
    hA_asm subElems hANeu_asm G zero_lt_one hZ_inj hZ_range
  dsimp only at hcond
  rw [hk0, hk1] at hcond
  norm_num at hcond
  have hB' : ∀ i : Fin 2, (if i = 0 then (!![2, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      else !![1, -1; -1, 2]).PosDef := fun i ↦ by
    have := hB i; fin_cases i <;> exact this
  have hR' : ∀ i : Fin 2, Function.Surjective
      (if i = 0 then (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)
        else !![0, 1, 0; 0, 0, 1]).mulVecLin := fun i ↦ by
    have := hR i; fin_cases i <;> exact this
  have hpou' : IsAlgebraicPartitionOfUnity
      (fun i : Fin 2 ↦ if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1])
      (fun i : Fin 2 ↦ if i = 0 then !![1, 0; 0, (1 / 2 : ℝ)] else !![(1 / 2 : ℝ), 0; 0, 1]) := by
    rw [hR_eq, hD_eq]; exact hpou
  have helem' : ∀ K : Fin 2,
      (if K = 0 then (!![2, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
        else !![0, 0, 0; 0, 1, -1; 0, -1, 2]).PosSemidef := fun K ↦ by
    have := witnessElemMat_posSemidef K; fin_cases K <;> exact this
  have hA_asm' : witnessA = ∑ K : Fin 2,
      if K = 0 then !![2, -1, 0; -1, 1, 0; 0, 0, 0] else !![0, 0, 0; 0, 1, -1; 0, -1, 2] := by
    rw [helem_eq]; exact hA_asm
  have hANeu_asm' : ∀ i : Fin 2,
      ((if i = 0 then (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)
          else !![0, 1, 0; 0, 0, 1])ᵀ *
        (if i = 0 then (!![2, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)
          else !![1, -1; -1, 2]) *
        (if i = 0 then (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)
          else !![0, 1, 0; 0, 0, 1])) =
      ∑ K ∈ subElems i,
        if K = 0 then !![2, -1, 0; -1, 1, 0; 0, 0, 0] else !![0, 0, 0; 0, 1, -1; 0, -1, 2] := by
    intro i; have := hANeu_asm i; fin_cases i <;> exact this
  have hZ_range' : LinearMap.range witnessZ.mulVecLin =
      snkGenEOCoarseSpace hB'
        (fun i : Fin 2 ↦ if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1])
        (fun i : Fin 2 ↦ if i = 0 then !![1, 0; 0, (1 / 2 : ℝ)] else !![(1 / 2 : ℝ), 0; 0, 1])
        G witnessA
        (fun i : Fin 2 ↦ if i = 0 then !![2, -1; -1, 1] else !![1, -1; -1, 2]) 1 := by
    have h1 : (fun i : Fin 2 ↦ if i = 0 then (!![2, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)
        else !![1, -1; -1, 2]) = witnessANeu := hANeu_eq
    have h2 : (fun i : Fin 2 ↦ if i = 0 then (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)
        else !![0, 1, 0; 0, 0, 1]) = witnessR := hR_eq
    have h3 : (fun i : Fin 2 ↦ if i = 0 then (!![1, 0; 0, (1 / 2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)
        else !![(1 / 2 : ℝ), 0; 0, 1]) = witnessD := hD_eq
    simp only [h1, h2, h3]
    exact hZ_range
  have hk0' : ddInteractionMultiplicity witnessA
      (fun i : Fin 2 ↦ if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1]) = 2 := by
    rw [hR_eq]; exact hk0
  have hcond' :
      sSup (spectrum ℝ (twoLevelASInv witnessA
        (fun i : Fin 2 ↦ if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1])
        witnessZ * witnessA)) /
      sInf (spectrum ℝ (twoLevelASInv witnessA
        (fun i : Fin 2 ↦ if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1])
        witnessZ * witnessA)) ≤ 4 := by
    rw [hR_eq]; exact hcond
  exact ⟨hA, hB', hR', hpou', helem', hA_asm', hANeu_asm', hZ_inj, hZ_range',
    hG_ne, hk0', hk1, hcond'⟩

end JointWitness

end Papers.arxiv_2311_18783
