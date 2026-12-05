module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Yumeng Zhang, Bruno Clerckx,
   "Channel Estimation for Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Group-Connected Architectures", arXiv:2307.06129 (v1), https://arxiv.org/abs/2307.06129v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Group-Connected BD-RIS System Model and Channel Vectorization

Formalization of Section II (System Model, equations `(1)`–`(2)`, and Remark 1) and the pilot
pattern / block-extraction primitives of Section III (`arXiv:2307.06129v1`).

## Main declarations

- `vecFin`, `unvecFin`: column-stacking vectorization
  `Matrix (Fin m) (Fin n) ℂ ↔ (Fin (n * m) → ℂ)` and inverse reshaping `\overline{\mathsf{vec}}`.
- `groupBlockDiag`, `IsGroupUnitary`: group-connected BD-RIS block-diagonal scattering matrix
  $\mathbf{\Phi} = \mathsf{blkdiag}(\mathbf{\Phi}_1, \dots, \mathbf{\Phi}_G)$ and groupwise
  unitarity $\mathbf{\Phi}_g^H \mathbf{\Phi}_g = \mathbf{I}_{\bar{M}}$.
- `bsRisChannelBlock`, `userRisChannelBlock`, `cascadedChannelBlock`, `cascadedChannel`,
  `stackedRisVector`, `uplinkChannel`: group channel slices $\mathbf{G}_g$, $\mathbf{h}_g$,
  Kronecker cascaded block $\mathbf{Q}_g = \mathbf{h}_g^T \otimes \mathbf{G}_g$, full cascaded
  channel $\mathbf{Q}$, and uplink channel $\mathbf{h}_u = \mathbf{G}\mathbf{\Phi}\mathbf{h}$.
- `uplinkChannel_eq_sum_blocks`, `uplinkChannel_eq_sum_cascaded`,
  `uplinkChannel_eq_cascadedChannel_mulVec`: equation `(1)` vectorization chain.
- `downlinkChannel`, `downlinkPowerObjective`, `downlinkChannel_eq_cascadedChannel_reciprocity`,
  `norm_sq_downlinkChannel_dotProduct_eq_phaseTwoObjective`: TDD reciprocity (Remark 1) and the
  downlink received power objective `(2)`.
- `extractTimeGroupBlock`, `assembleTrainingPattern`, `IsGroupUnitaryCols`,
  `conjTranspose_mul_col_diag_of_isGroupUnitaryCols`: training pattern assembly and column
  diagonal energy under groupwise unitarity.

## Source correspondence

- `V5.tex`, Section II (`sec:syst_mod`, `V5.tex:113-159`) and
  Section III (`sec:CE`, `V5.tex:174-212`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06129

open scoped Matrix Kronecker Matrix.Norms.Frobenius

/-! ### Column Vectorization and Inverse Reshaping on `Fin` -/

section Vectorization

/-- Column-stacking vectorization `\mathsf{vec}` mapping `Matrix (Fin m) (Fin n) ℂ` to
`Fin (n * m) → ℂ` via `finProdFinEquiv`. -/
def vecFin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Fin (n * m) → ℂ :=
  fun k ↦ A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1

/-- Definitional unfolding of `vecFin`. -/
theorem vecFin_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    vecFin A = fun k ↦ A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  rfl

@[simp]
theorem vecFin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (k : Fin (n * m)) :
    vecFin A k = A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  rfl

theorem vecFin_finProdFinEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (j : Fin n) (i : Fin m) :
    vecFin A (finProdFinEquiv (j, i)) = A i j := by
  simp [vecFin]

/-- Inverse reshaping `\overline{\mathsf{vec}}` mapping `Fin (n * m) → ℂ` back to
`Matrix (Fin m) (Fin n) ℂ`. -/
def unvecFin {m n : ℕ} (v : Fin (n * m) → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

/-- Definitional unfolding of `unvecFin`. -/
theorem unvecFin_def {m n : ℕ} (v : Fin (n * m) → ℂ) :
    unvecFin v = Matrix.of fun i j ↦ v (finProdFinEquiv (j, i)) := by
  rfl

@[simp]
theorem unvecFin_apply {m n : ℕ} (v : Fin (n * m) → ℂ) (i : Fin m) (j : Fin n) :
    unvecFin v i j = v (finProdFinEquiv (j, i)) := by
  rfl

@[simp]
theorem unvecFin_vecFin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    unvecFin (vecFin A) = A := by
  ext i j
  simp

@[simp]
theorem vecFin_unvecFin {m n : ℕ} (v : Fin (n * m) → ℂ) :
    vecFin (unvecFin v) = v := by
  ext k
  rw [vecFin_apply, unvecFin_apply]
  exact congrArg v (finProdFinEquiv.apply_symm_apply k)

@[simp]
theorem vecFin_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    vecFin (A + B) = vecFin A + vecFin B := by
  rfl

@[simp]
theorem vecFin_smul {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    vecFin (c • A) = c • vecFin A := by
  rfl

@[simp]
theorem unvecFin_add {m n : ℕ} (u v : Fin (n * m) → ℂ) :
    unvecFin (u + v) = unvecFin u + unvecFin v := by
  rfl

@[simp]
theorem unvecFin_smul {m n : ℕ} (c : ℂ) (v : Fin (n * m) → ℂ) :
    unvecFin (c • v) = c • unvecFin v := by
  rfl

/-- Bridge connecting `vecFin` with Mathlib's `Matrix.vec`. -/
theorem vecFin_eq_vec_comp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    vecFin A = A.vec ∘ finProdFinEquiv.symm := by
  rfl

/-- Bridge connecting `unvecFin` with `Matrix.vecLinearEquiv`. -/
theorem unvecFin_eq_vecLinearEquiv_symm {m n : ℕ} (v : Fin (n * m) → ℂ) :
    unvecFin v = (Matrix.vecLinearEquiv ℂ (Fin m) (Fin n)).symm (v ∘ finProdFinEquiv) := by
  ext i j
  rw [unvecFin_apply, Matrix.vecLinearEquiv_symm_apply]
  rfl

/-- Conjugated inner product of vectorized matrices equals `(Aᴴ * B).trace`. -/
theorem star_vecFin_dotProduct_vecFin {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    star (vecFin A) ⬝ᵥ vecFin B = (Aᴴ * B).trace := by
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Pi.star_apply, vecFin_eq_vec_comp, Function.comp_apply, Equiv.symm_apply_apply]
  exact Matrix.star_vec_dotProduct_vec A B

/-- Unconjugated dot product of vectorized matrices equals `(Aᵀ * B).trace`. -/
theorem dotProduct_vecFin_vecFin {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    vecFin A ⬝ᵥ vecFin B = (Aᵀ * B).trace := by
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [vecFin_eq_vec_comp, Function.comp_apply, Equiv.symm_apply_apply]
  exact Matrix.vec_dotProduct_vec A B

/-- Squared Frobenius norm of `A` equals the real part of `(Aᴴ * A).trace`. -/
theorem frobenius_norm_sq_eq_re_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

end Vectorization

/-! ### Group-Connected Block-Diagonal BD-RIS Scattering Matrix -/

section GroupConnectedRIS

/-- Group-connected BD-RIS scattering matrix
`\mathsf{blkdiag}(\mathbf{\Phi}_1, ..., \mathbf{\Phi}_G)` indexed on `Fin (G * Mbar)` via
Mathlib's `Matrix.blockDiagonal` and `finProdFinEquiv`. -/
def groupBlockDiag {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ :=
  (Matrix.blockDiagonal Φ).reindex
    ((Equiv.prodComm (Fin Mbar) (Fin G)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin Mbar) (Fin G)).trans finProdFinEquiv)

/-- Definitional unfolding of `groupBlockDiag`. -/
theorem groupBlockDiag_def {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    groupBlockDiag Φ = (Matrix.blockDiagonal Φ).reindex
      ((Equiv.prodComm (Fin Mbar) (Fin G)).trans finProdFinEquiv)
      ((Equiv.prodComm (Fin Mbar) (Fin G)).trans finProdFinEquiv) := by
  rfl

@[simp]
theorem groupBlockDiag_apply_finProdFinEquiv {G Mbar : ℕ}
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (g₁ g₂ : Fin G) (m₁ m₂ : Fin Mbar) :
    groupBlockDiag Φ (finProdFinEquiv (g₁, m₁)) (finProdFinEquiv (g₂, m₂)) =
      if g₁ = g₂ then Φ g₁ m₁ m₂ else 0 := by
  simp [groupBlockDiag, Matrix.blockDiagonal_apply]

@[simp]
theorem groupBlockDiag_conjTranspose {G Mbar : ℕ}
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    (groupBlockDiag Φ)ᴴ = groupBlockDiag fun g ↦ (Φ g)ᴴ := by
  ext i j
  obtain ⟨⟨g₁, m₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨g₂, m₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases hg : g₁ = g₂ <;> simp [hg, eq_comm]

@[simp]
theorem groupBlockDiag_transpose {G Mbar : ℕ}
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    (groupBlockDiag Φ)ᵀ = groupBlockDiag fun g ↦ (Φ g)ᵀ := by
  ext i j
  obtain ⟨⟨g₁, m₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨g₂, m₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases hg : g₁ = g₂ <;> simp [hg, eq_comm]

@[simp]
theorem groupBlockDiag_mul {G Mbar : ℕ}
    (Φ Ψ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    groupBlockDiag Φ * groupBlockDiag Ψ = groupBlockDiag fun g ↦ Φ g * Ψ g := by
  ext i j
  obtain ⟨⟨g₁, m₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨g₂, m₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [groupBlockDiag_apply_finProdFinEquiv, ite_mul, zero_mul]
  rw [Finset.sum_eq_single g₁]
  · by_cases hg : g₁ = g₂ <;> simp [hg, Matrix.mul_apply]
  · intro g _ hg
    simp [Ne.symm hg]
  · intro hm
    exact False.elim (hm (Finset.mem_univ g₁))

@[simp]
theorem groupBlockDiag_one {G Mbar : ℕ} :
    groupBlockDiag (fun _ : Fin G ↦ (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ)) = 1 := by
  ext i j
  obtain ⟨⟨g₁, m₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨g₂, m₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases hg : g₁ = g₂ <;> simp [hg, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
    Prod.ext_iff]

/-- Group-connected BD-RIS unitarity constraint: `\mathbf{\Phi}_g^H \mathbf{\Phi}_g = \mathbf{I}`
for every group `g : Fin G`. -/
def IsGroupUnitary {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) : Prop :=
  ∀ g : Fin G, (Φ g)ᴴ * Φ g = 1

@[simp]
theorem isGroupUnitary_iff {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    IsGroupUnitary Φ ↔ ∀ g : Fin G, (Φ g)ᴴ * Φ g = 1 := by
  rfl

/-- Groupwise unitarity is equivalent to unitarity of the full block-diagonal matrix
`groupBlockDiag Φ`. -/
theorem isGroupUnitary_iff_groupBlockDiag_unitary {G Mbar : ℕ}
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    IsGroupUnitary Φ ↔ (groupBlockDiag Φ)ᴴ * groupBlockDiag Φ = 1 := by
  rw [groupBlockDiag_conjTranspose, groupBlockDiag_mul,
    ← groupBlockDiag_one (G := G) (Mbar := Mbar)]
  refine ⟨fun h ↦ congrArg groupBlockDiag (funext h), fun h g ↦ ?_⟩
  ext m₁ m₂
  have hij := congrArg
    (fun A : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ ↦
      A (finProdFinEquiv (g, m₁)) (finProdFinEquiv (g, m₂))) h
  simpa using hij

/-- A group-connected scattering tuple is group-unitary iff its transpose tuple is group-unitary. -/
theorem isGroupUnitary_transpose_iff {G Mbar : ℕ}
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    IsGroupUnitary (fun g ↦ (Φ g)ᵀ) ↔ IsGroupUnitary Φ := by
  simp only [isGroupUnitary_iff, ← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
  exact forall_congr' fun _ ↦ Matrix.transpose_mem_unitaryGroup_iff

end GroupConnectedRIS

/-! ### Channel Partitioning, Cascaded Channel, and Equation (1) -/

section CascadedChannel

/-- Group slice `\mathbf{G}_g = [\mathbf{G}]_{:, (g-1)\bar{M}+1 : g\bar{M}}` of the
BD-RIS-to-BS channel `Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ`. -/
def bsRisChannelBlock {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ) (g : Fin G) :
    Matrix (Fin N) (Fin Mbar) ℂ :=
  Matrix.of fun i m ↦ Gmat i (finProdFinEquiv (g, m))

theorem bsRisChannelBlock_def {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (g : Fin G) :
    bsRisChannelBlock Gmat g = Matrix.of fun i m ↦ Gmat i (finProdFinEquiv (g, m)) := by
  rfl

@[simp]
theorem bsRisChannelBlock_apply {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (g : Fin G) (i : Fin N) (m : Fin Mbar) :
    bsRisChannelBlock Gmat g i m = Gmat i (finProdFinEquiv (g, m)) := by
  rfl

/-- Group slice `\mathbf{h}_g = [\mathbf{h}]_{(g-1)\bar{M}+1 : g\bar{M}}` of the user-to-BD-RIS
channel `h : Fin (G * Mbar) → ℂ`. -/
def userRisChannelBlock {G Mbar : ℕ} (h : Fin (G * Mbar) → ℂ) (g : Fin G) : Fin Mbar → ℂ :=
  fun m ↦ h (finProdFinEquiv (g, m))

theorem userRisChannelBlock_def {G Mbar : ℕ} (h : Fin (G * Mbar) → ℂ) (g : Fin G) :
    userRisChannelBlock h g = fun m ↦ h (finProdFinEquiv (g, m)) := by
  rfl

@[simp]
theorem userRisChannelBlock_apply {G Mbar : ℕ} (h : Fin (G * Mbar) → ℂ) (g : Fin G)
    (m : Fin Mbar) :
    userRisChannelBlock h g m = h (finProdFinEquiv (g, m)) := by
  rfl

/-- Group cascaded channel block `\mathbf{Q}_g = \mathbf{h}_g^T \otimes \mathbf{G}_g` of size
`N × \bar{M}^2`, constructed from `Matrix.kronecker` and `Matrix.replicateRow`. -/
def cascadedChannelBlock {N Mbar : ℕ} (Gg : Matrix (Fin N) (Fin Mbar) ℂ) (hg : Fin Mbar → ℂ) :
    Matrix (Fin N) (Fin (Mbar * Mbar)) ℂ :=
  ((Matrix.replicateRow (Fin 1) hg) ⊗ₖ Gg).submatrix (fun i ↦ (0, i)) finProdFinEquiv.symm

theorem cascadedChannelBlock_def {N Mbar : ℕ} (Gg : Matrix (Fin N) (Fin Mbar) ℂ)
    (hg : Fin Mbar → ℂ) :
    cascadedChannelBlock Gg hg =
      ((Matrix.replicateRow (Fin 1) hg) ⊗ₖ Gg).submatrix
        (fun i ↦ (0, i)) finProdFinEquiv.symm := by
  rfl

@[simp]
theorem cascadedChannelBlock_apply {N Mbar : ℕ} (Gg : Matrix (Fin N) (Fin Mbar) ℂ)
    (hg : Fin Mbar → ℂ) (i : Fin N) (p : Fin (Mbar * Mbar)) :
    cascadedChannelBlock Gg hg i p =
      hg (finProdFinEquiv.symm p).1 * Gg i (finProdFinEquiv.symm p).2 := by
  rfl

theorem cascadedChannelBlock_finProdFinEquiv {N Mbar : ℕ} (Gg : Matrix (Fin N) (Fin Mbar) ℂ)
    (hg : Fin Mbar → ℂ) (i : Fin N) (j k : Fin Mbar) :
    cascadedChannelBlock Gg hg i (finProdFinEquiv (j, k)) = hg j * Gg i k := by
  simp [cascadedChannelBlock_apply]

/-- Block vectorization identity `\mathbf{Q}_g \mathsf{vec}(\mathbf{\Phi}_g) =
\mathbf{G}_g \mathbf{\Phi}_g \mathbf{h}_g` via `Matrix.kronecker_mulVec_vec`. -/
theorem cascadedChannelBlock_mulVec_vecFin {N Mbar : ℕ} (Gg : Matrix (Fin N) (Fin Mbar) ℂ)
    (hg : Fin Mbar → ℂ) (Φg : Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    cascadedChannelBlock Gg hg *ᵥ vecFin Φg = Gg *ᵥ (Φg *ᵥ hg) := by
  have hk := Matrix.kronecker_mulVec_vec Gg Φg (Matrix.replicateRow (Fin 1) hg)
  have hcol : (Matrix.replicateRow (Fin 1) hg)ᵀ = Matrix.replicateCol (Fin 1) hg := by
    ext i j; simp
  ext i
  have hi : (((Matrix.replicateRow (Fin 1) hg) ⊗ₖ Gg) *ᵥ Φg.vec) (0, i) =
      Matrix.vec (Gg * Φg * (Matrix.replicateRow (Fin 1) hg)ᵀ) (0, i) :=
    congrFun hk (0, i)
  rw [vecFin_eq_vec_comp]
  calc
    (cascadedChannelBlock Gg hg *ᵥ (Φg.vec ∘ finProdFinEquiv.symm)) i
      = (((Matrix.replicateRow (Fin 1) hg) ⊗ₖ Gg) *ᵥ Φg.vec) (0, i) := by
          simp only [cascadedChannelBlock_def, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
            Function.comp_apply]
          exact Equiv.sum_comp finProdFinEquiv.symm
            fun p ↦ (Matrix.replicateRow (Fin 1) hg ⊗ₖ Gg) (0, i) p * Φg.vec p
    _ = Matrix.vec (Gg * Φg * (Matrix.replicateRow (Fin 1) hg)ᵀ) (0, i) := hi
    _ = (Gg * (Φg * Matrix.replicateCol (Fin 1) hg)) i 0 := by
          rw [hcol, Matrix.mul_assoc]
          rfl
    _ = (Gg *ᵥ (Φg *ᵥ hg)) i := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.replicateCol_apply]

/-- Full cascaded user-RIS-BS channel `\mathbf{Q} = [\mathbf{Q}_1, ..., \mathbf{Q}_G]` of size
`N × (G \bar{M}^2)`. -/
def cascadedChannel {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (h : Fin (G * Mbar) → ℂ) : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ :=
  Matrix.of fun i gp ↦
    let p := finProdFinEquiv.symm gp
    cascadedChannelBlock (bsRisChannelBlock Gmat p.1) (userRisChannelBlock h p.1) i p.2

theorem cascadedChannel_def {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (h : Fin (G * Mbar) → ℂ) :
    cascadedChannel Gmat h = Matrix.of fun i gp ↦
      let p := finProdFinEquiv.symm gp
      cascadedChannelBlock (bsRisChannelBlock Gmat p.1) (userRisChannelBlock h p.1) i p.2 := by
  rfl

@[simp]
theorem cascadedChannel_apply {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (h : Fin (G * Mbar) → ℂ) (i : Fin N) (gp : Fin (G * (Mbar * Mbar))) :
    cascadedChannel Gmat h i gp =
      cascadedChannelBlock (bsRisChannelBlock Gmat (finProdFinEquiv.symm gp).1)
        (userRisChannelBlock h (finProdFinEquiv.symm gp).1) i (finProdFinEquiv.symm gp).2 := by
  rfl

/-- Extract the `g`-th `N × \bar{M}^2` block `\mathbf{Q}_g` from a cascaded channel matrix
`Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ`. -/
def cascadedBlockOf {N G Mbar : ℕ} (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ) (g : Fin G) :
    Matrix (Fin N) (Fin (Mbar * Mbar)) ℂ :=
  Matrix.of fun i p ↦ Q i (finProdFinEquiv (g, p))

theorem cascadedBlockOf_def {N G Mbar : ℕ} (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    (g : Fin G) :
    cascadedBlockOf Q g = Matrix.of fun i p ↦ Q i (finProdFinEquiv (g, p)) := by
  rfl

@[simp]
theorem cascadedBlockOf_apply {N G Mbar : ℕ} (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    (g : Fin G) (i : Fin N) (p : Fin (Mbar * Mbar)) :
    cascadedBlockOf Q g i p = Q i (finProdFinEquiv (g, p)) := by
  rfl

@[simp]
theorem cascadedBlockOf_cascadedChannel {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ) (h : Fin (G * Mbar) → ℂ) (g : Fin G) :
    cascadedBlockOf (cascadedChannel Gmat h) g =
      cascadedChannelBlock (bsRisChannelBlock Gmat g) (userRisChannelBlock h g) := by
  ext i p
  simp

/-- Stacked vectorized BD-RIS response vector
`\widehat{\bm{\phi}} = [\mathsf{vec}^T(\mathbf{\Phi}_1), ..., \mathsf{vec}^T(\mathbf{\Phi}_G)]^T`.
-/
def stackedRisVector {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    Fin (G * (Mbar * Mbar)) → ℂ :=
  fun gp ↦ vecFin (Φ (finProdFinEquiv.symm gp).1) (finProdFinEquiv.symm gp).2

theorem stackedRisVector_def {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    stackedRisVector Φ =
      fun gp ↦ vecFin (Φ (finProdFinEquiv.symm gp).1) (finProdFinEquiv.symm gp).2 := by
  rfl

@[simp]
theorem stackedRisVector_apply {G Mbar : ℕ} (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (gp : Fin (G * (Mbar * Mbar))) :
    stackedRisVector Φ gp =
      vecFin (Φ (finProdFinEquiv.symm gp).1) (finProdFinEquiv.symm gp).2 := by
  rfl

theorem stackedRisVector_finProdFinEquiv {G Mbar : ℕ}
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (g : Fin G) (p : Fin (Mbar * Mbar)) :
    stackedRisVector Φ (finProdFinEquiv (g, p)) = vecFin (Φ g) p := by
  simp

/-- Cascaded uplink user-RIS-BS channel `\mathbf{h}_u = \mathbf{G} \mathbf{\Phi} \mathbf{h}`. -/
def uplinkChannel {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) : Fin N → ℂ :=
  Gmat *ᵥ (groupBlockDiag Φ *ᵥ h)

theorem uplinkChannel_def {N G Mbar : ℕ} (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) :
    uplinkChannel Gmat Φ h = Gmat *ᵥ (groupBlockDiag Φ *ᵥ h) := by
  rfl

/-- First identity in equation `(1)`: `\mathbf{G} \mathbf{\Phi} \mathbf{h} =
\sum_{g \in \mathcal{G}} \mathbf{G}_g \mathbf{\Phi}_g \mathbf{h}_g`. -/
theorem uplinkChannel_eq_sum_blocks {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) :
    uplinkChannel Gmat Φ h =
      ∑ g : Fin G, bsRisChannelBlock Gmat g *ᵥ (Φ g *ᵥ userRisChannelBlock h g) := by
  ext i
  rw [uplinkChannel_def, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  calc
    ∑ m₁ : Fin Mbar, Gmat i (finProdFinEquiv (g₁, m₁)) *
        ∑ j : Fin (G * Mbar), groupBlockDiag Φ (finProdFinEquiv (g₁, m₁)) j * h j
      = ∑ m₁ : Fin Mbar, bsRisChannelBlock Gmat g₁ i m₁ *
          ∑ p : Fin G × Fin Mbar,
            groupBlockDiag Φ (finProdFinEquiv (g₁, m₁)) (finProdFinEquiv p) *
              h (finProdFinEquiv p) := by
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          congr 1
          exact (Equiv.sum_comp finProdFinEquiv _).symm
    _ = ∑ m₁ : Fin Mbar, bsRisChannelBlock Gmat g₁ i m₁ *
          ∑ m₂ : Fin Mbar, Φ g₁ m₁ m₂ * userRisChannelBlock h g₁ m₂ := by
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          congr 1
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single g₁]
          · simp
          · intro g₂ _ hg₂
            simp [Ne.symm hg₂]
          · intro hm
            exact False.elim (hm (Finset.mem_univ g₁))
    _ = (bsRisChannelBlock Gmat g₁ *ᵥ (Φ g₁ *ᵥ userRisChannelBlock h g₁)) i := by
          simp [Matrix.mulVec, dotProduct]

/-- Second identity in equation `(1)`: `\mathbf{h}_u =
\sum_{g \in \mathcal{G}} \mathbf{Q}_g \mathsf{vec}(\mathbf{\Phi}_g)`. -/
theorem uplinkChannel_eq_sum_cascaded {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) :
    uplinkChannel Gmat Φ h =
      ∑ g : Fin G,
        cascadedChannelBlock (bsRisChannelBlock Gmat g) (userRisChannelBlock h g) *ᵥ
          vecFin (Φ g) := by
  rw [uplinkChannel_eq_sum_blocks]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact (cascadedChannelBlock_mulVec_vecFin _ _ _).symm

/-- Third identity in equation `(1)`: `\mathbf{h}_u = \mathbf{Q} \widehat{\bm{\phi}}`. -/
theorem uplinkChannel_eq_cascadedChannel_mulVec {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) :
    uplinkChannel Gmat Φ h = cascadedChannel Gmat h *ᵥ stackedRisVector Φ := by
  rw [uplinkChannel_eq_sum_cascaded]
  ext i
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

end CascadedChannel

/-! ### Phase 2 Downlink Beamforming Objective (2) and Remark 1 (TDD Reciprocity) -/

section Phase2Reciprocity

/-- Downlink channel row vector `\mathbf{h}_d = \mathbf{h}' \mathbf{\Phi}' \mathbf{G}'`. -/
def downlinkChannel {N G Mbar : ℕ} (h' : Fin (G * Mbar) → ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (G' : Matrix (Fin (G * Mbar)) (Fin N) ℂ) :
    Fin N → ℂ :=
  h' ᵥ* (groupBlockDiag Φ' * G')

theorem downlinkChannel_def {N G Mbar : ℕ} (h' : Fin (G * Mbar) → ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (G' : Matrix (Fin (G * Mbar)) (Fin N) ℂ) :
    downlinkChannel h' Φ' G' = h' ᵥ* (groupBlockDiag Φ' * G') := by
  rfl

/-- Phase 2 downlink received power objective
`\lvert \sum_{g \in \mathcal{G}} \mathsf{vec}^T(\mathbf{\Phi}_g'^T) \mathbf{Q}_g^T \mathbf{w}
\rvert^2` from equation `(2)`. -/
noncomputable def downlinkPowerObjective {N G Mbar : ℕ}
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (w : Fin N → ℂ) : ℝ :=
  ‖∑ g : Fin G, vecFin (Φ' g)ᵀ ⬝ᵥ ((cascadedBlockOf Q g)ᵀ *ᵥ w)‖ ^ 2

theorem downlinkPowerObjective_def {N G Mbar : ℕ}
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (w : Fin N → ℂ) :
    downlinkPowerObjective Q Φ' w =
      ‖∑ g : Fin G, vecFin (Φ' g)ᵀ ⬝ᵥ ((cascadedBlockOf Q g)ᵀ *ᵥ w)‖ ^ 2 := by
  rfl

/-- Block decomposition of the downlink channel under TDD reciprocity `h' = h` and
`G' = Gmatᵀ`. -/
theorem downlinkChannel_eq_sum_blocks {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) :
    downlinkChannel h Φ' Gmatᵀ =
      ∑ g : Fin G, (userRisChannelBlock h g) ᵥ* (Φ' g * (bsRisChannelBlock Gmat g)ᵀ) := by
  have h1 : downlinkChannel h Φ' Gmatᵀ = uplinkChannel Gmat (fun g ↦ (Φ' g)ᵀ) h := by
    rw [downlinkChannel_def, uplinkChannel_def, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, groupBlockDiag_transpose, Matrix.mulVec_mulVec]
  rw [h1, uplinkChannel_eq_sum_blocks]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec]

/-- Remark 1 (TDD reciprocity): `\mathbf{h}_d = \sum_g \mathsf{vec}^T(\mathbf{\Phi}'^T_g)
\mathbf{Q}_g^T` when `\mathbf{h}' = \mathbf{h}^T` and `\mathbf{G}' = \mathbf{G}^T`. -/
theorem downlinkChannel_eq_cascadedChannel_reciprocity {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ) :
    downlinkChannel h Φ' Gmatᵀ =
      ∑ g : Fin G,
        vecFin (Φ' g)ᵀ ᵥ*
          (cascadedChannelBlock (bsRisChannelBlock Gmat g) (userRisChannelBlock h g))ᵀ := by
  have h1 : downlinkChannel h Φ' Gmatᵀ = uplinkChannel Gmat (fun g ↦ (Φ' g)ᵀ) h := by
    rw [downlinkChannel_def, uplinkChannel_def, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, groupBlockDiag_transpose, Matrix.mulVec_mulVec]
  rw [h1, uplinkChannel_eq_sum_cascaded]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Equivalence between downlink received power `\lVert \mathbf{h}_d \mathbf{w} \rVert^2` and
the Phase 2 optimization objective `(2)` under TDD reciprocity. -/
theorem norm_sq_downlinkChannel_dotProduct_eq_phaseTwoObjective {N G Mbar : ℕ}
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (h : Fin (G * Mbar) → ℂ)
    (w : Fin N → ℂ) :
    ‖downlinkChannel h Φ' Gmatᵀ ⬝ᵥ w‖ ^ 2 =
      downlinkPowerObjective (cascadedChannel Gmat h) Φ' w := by
  rw [downlinkChannel_eq_cascadedChannel_reciprocity, sum_dotProduct, downlinkPowerObjective_def]
  congr 1
  refine congrArg (‖·‖) (Finset.sum_congr rfl fun g _ ↦ ?_)
  rw [cascadedBlockOf_cascadedChannel, Matrix.dotProduct_mulVec]

end Phase2Reciprocity

/-! ### Training Pattern Assembly, Block Extraction, and Column Energy -/

section TrainingPatternBlocks

/-- Extract the `\bar{M} \times \bar{M}` scattering block `\mathbf{\Phi}_{t, g}` from time slot
`t` (column `t`) and group `g` of the training matrix `\widehat{\mathbf{\Phi}}`. -/
def extractTimeGroupBlock {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) (t : Fin T) (g : Fin G) :
    Matrix (Fin Mbar) (Fin Mbar) ℂ :=
  unvecFin fun p ↦ Φhat (finProdFinEquiv (g, p)) t

theorem extractTimeGroupBlock_def {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) (t : Fin T) (g : Fin G) :
    extractTimeGroupBlock Φhat t g = unvecFin fun p ↦ Φhat (finProdFinEquiv (g, p)) t := by
  rfl

@[simp]
theorem extractTimeGroupBlock_apply {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) (t : Fin T) (g : Fin G)
    (i j : Fin Mbar) :
    extractTimeGroupBlock Φhat t g i j =
      Φhat (finProdFinEquiv (g, finProdFinEquiv (j, i))) t := by
  rfl

theorem vecFin_extractTimeGroupBlock {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) (t : Fin T) (g : Fin G)
    (p : Fin (Mbar * Mbar)) :
    vecFin (extractTimeGroupBlock Φhat t g) p = Φhat (finProdFinEquiv (g, p)) t := by
  rw [extractTimeGroupBlock_def, vecFin_unvecFin]

/-- Assemble the training matrix `\widehat{\mathbf{\Phi}} \in \mathbb{C}^{G\bar{M}^2 \times T}`
whose `t`-th column is `x t • stackedRisVector (Φseq t)`. -/
def assembleTrainingPattern {G Mbar T : ℕ}
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (x : Fin T → ℂ) :
    Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ :=
  Matrix.of fun gp t ↦ x t * stackedRisVector (Φseq t) gp

theorem assembleTrainingPattern_def {G Mbar T : ℕ}
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (x : Fin T → ℂ) :
    assembleTrainingPattern Φseq x =
      Matrix.of fun gp t ↦ x t * stackedRisVector (Φseq t) gp := by
  rfl

@[simp]
theorem assembleTrainingPattern_apply {G Mbar T : ℕ}
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (x : Fin T → ℂ)
    (gp : Fin (G * (Mbar * Mbar))) (t : Fin T) :
    assembleTrainingPattern Φseq x gp t = x t * stackedRisVector (Φseq t) gp := by
  rfl

@[simp]
theorem extractTimeGroupBlock_assembleTrainingPattern {G Mbar T : ℕ}
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (x : Fin T → ℂ)
    (t : Fin T) (g : Fin G) :
    extractTimeGroupBlock (assembleTrainingPattern Φseq x) t g = x t • Φseq t g := by
  ext i j
  simp

/-- Group-connected unitary constraint `(6b)` on a training matrix `\widehat{\mathbf{\Phi}}`:
every extracted time-group block satisfies `\mathbf{\Phi}_{t,g}^H \mathbf{\Phi}_{t,g} = I`. -/
def IsGroupUnitaryCols {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) : Prop :=
  ∀ (t : Fin T) (g : Fin G),
    (extractTimeGroupBlock Φhat t g)ᴴ * extractTimeGroupBlock Φhat t g = 1

@[simp]
theorem isGroupUnitaryCols_iff {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) :
    IsGroupUnitaryCols Φhat ↔
      ∀ (t : Fin T) (g : Fin G),
        (extractTimeGroupBlock Φhat t g)ᴴ * extractTimeGroupBlock Φhat t g = 1 := by
  rfl

/-- An assembled training pattern satisfies `IsGroupUnitaryCols` whenever every BD-RIS pattern
is group-unitary and every pilot symbol has unit modulus (`‖x t‖ = 1`). -/
theorem isGroupUnitaryCols_assembleTrainingPattern {G Mbar T : ℕ}
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (x : Fin T → ℂ)
    (hΦ : ∀ t, IsGroupUnitary (Φseq t)) (hx : ∀ t, ‖x t‖ = 1) :
    IsGroupUnitaryCols (assembleTrainingPattern Φseq x) := by
  intro t g
  rw [extractTimeGroupBlock_assembleTrainingPattern, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hx t, one_pow, Complex.ofReal_one, one_smul, hΦ t g]

/-- Under group-unitary columns `(6b)`, every column of `\widehat{\mathbf{\Phi}}` has squared
norm `G * \bar{M}`, i.e. `(\widehat{\mathbf{\Phi}}^H \widehat{\mathbf{\Phi}})_{t,t} = M`. -/
theorem conjTranspose_mul_col_diag_of_isGroupUnitaryCols {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hU : IsGroupUnitaryCols Φhat) (t : Fin T) :
    (Φhatᴴ * Φhat) t t = ((G * Mbar : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  calc
    ∑ g : Fin G, ∑ p : Fin (Mbar * Mbar),
        Φhatᴴ t (finProdFinEquiv (g, p)) * Φhat (finProdFinEquiv (g, p)) t
      = ∑ g : Fin G,
          (star (vecFin (extractTimeGroupBlock Φhat t g)) ⬝ᵥ
            vecFin (extractTimeGroupBlock Φhat t g)) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [dotProduct]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Pi.star_apply, Matrix.conjTranspose_apply, vecFin_extractTimeGroupBlock]
    _ = ∑ g : Fin G,
          ((extractTimeGroupBlock Φhat t g)ᴴ * extractTimeGroupBlock Φhat t g).trace := by
          refine Finset.sum_congr rfl fun g _ ↦ star_vecFin_dotProduct_vecFin _ _
    _ = ∑ _g : Fin G, (Mbar : ℂ) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hU t g, Matrix.trace_one, Fintype.card_fin]
    _ = ((G * Mbar : ℕ) : ℂ) := by
          simp [Nat.cast_mul]

end TrainingPatternBlocks

end Papers.arxiv_2307_06129
