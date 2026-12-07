module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v3),
   https://arxiv.org/abs/2310.02708v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Core Definitions for Mutual-Coupling-Aware BD-RIS Modeling and Optimization

Defines the canonical multiport network carriers, group-connected BD-RIS impedance and scattering
constraints, SISO optimization surrogate quantities, binary duplication matrix, optimal
phase-aligned increment, and iterative update sequences for `arXiv:2310.02708v3`.

## Main declarations

- `Papers.arxiv_2310_02708.portEquiv`, `Papers.arxiv_2310_02708.groupEquiv`: canonical index
  equivalences for 3-block `(N + M + K)` port networks and `G × Mbar` BD-RIS partitions.
- `Papers.arxiv_2310_02708.reflectionCoeff`, `Papers.arxiv_2310_02708.bdRisImpedance`,
  `Papers.arxiv_2310_02708.IsSymmPureImag`, `Papers.arxiv_2310_02708.IsGroupBDRISImpedance`,
  `Papers.arxiv_2310_02708.generalChannel`,
  `Papers.arxiv_2310_02708.unilateralScatteringChannel`,
  `Papers.arxiv_2310_02708.unilateralImpedanceChannel`.
- `Papers.arxiv_2310_02708.IsGroupSymmetricBlock`,
  `Papers.arxiv_2310_02708.IsConstModulusBlocks`, `Papers.arxiv_2310_02708.bdRisUpdate`,
  `Papers.arxiv_2310_02708.symTriIndex`, `Papers.arxiv_2310_02708.duplicationMatrix`,
  `Papers.arxiv_2310_02708.optOmegaVec`, `Papers.arxiv_2310_02708.reconstructSymmBlock`,
  `Papers.arxiv_2310_02708.iterCoeffA`, `Papers.arxiv_2310_02708.iterVecB`,
  `Papers.arxiv_2310_02708.iterVecC`, `Papers.arxiv_2310_02708.iterVecE`,
  `Papers.arxiv_2310_02708.surrogateGain`, `Papers.arxiv_2310_02708.bdRisIterSeq`.
- `Papers.arxiv_2310_02708.fig1SingleBlock4`, `Papers.arxiv_2310_02708.fig1GroupBlock4`,
  `Papers.arxiv_2310_02708.fig1FullBlock4`: joint non-vacuity witnesses for `M = 4`
  single-, group-, and fully-connected BD-RIS circuit topologies (`fig:architecture`).

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v3`): Sections II.A–II.B (`eq:z_blkdiag`..`eq:channel1`)
  and Sections III.A–III.C (`eq:p0`..`eq:update_Z`, `eq:p`..`eq:omega`, Algorithm S1–S6).

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for Section III.C.3.
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix

/-! ### 1. Port and Group Index Equivalences -/

section IndexEquivs

/-- Equivalence partitioning a `(N + M + K)`-port network into transmitter (`Fin N`),
BD-RIS (`Fin M`), and receiver (`Fin K`) ports. -/
def portEquiv (N M K : ℕ) : (Fin N ⊕ Fin M) ⊕ Fin K ≃ Fin (N + M + K) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin K))).trans finSumFinEquiv

theorem portEquiv_def (N M K : ℕ) :
    portEquiv N M K = (finSumFinEquiv.sumCongr (Equiv.refl (Fin K))).trans finSumFinEquiv := by
  rfl

@[simp]
theorem portEquiv_inl_inl (N M K : ℕ) (i : Fin N) :
    portEquiv N M K (Sum.inl (Sum.inl i)) = Fin.castAdd K (Fin.castAdd M i) := by rfl

@[simp]
theorem portEquiv_inl_inr (N M K : ℕ) (j : Fin M) :
    portEquiv N M K (Sum.inl (Sum.inr j)) = Fin.castAdd K (Fin.natAdd N j) := by rfl

@[simp]
theorem portEquiv_inr (N M K : ℕ) (k : Fin K) :
    portEquiv N M K (Sum.inr k) = Fin.natAdd (N + M) k := by rfl

/-- Equivalence identifying `(i, g) : Fin Mbar × Fin G` with flattened group-ordered port index
`g * Mbar + i : Fin (G * Mbar)`. -/
def groupEquiv (G Mbar : ℕ) : Fin Mbar × Fin G ≃ Fin (G * Mbar) :=
  (Equiv.prodComm (Fin Mbar) (Fin G)).trans finProdFinEquiv

theorem groupEquiv_def (G Mbar : ℕ) :
    groupEquiv G Mbar = (Equiv.prodComm (Fin Mbar) (Fin G)).trans finProdFinEquiv := by rfl

@[simp]
theorem groupEquiv_val (G Mbar : ℕ) (i : Fin Mbar) (g : Fin G) :
    (groupEquiv G Mbar (i, g) : ℕ) = i.val + Mbar * g.val := by rfl

@[simp]
theorem groupEquiv_symm_fst_val (G Mbar : ℕ) (r : Fin (G * Mbar)) :
    ((groupEquiv G Mbar).symm r).1.val = r.val % Mbar := by rfl

@[simp]
theorem groupEquiv_symm_snd_val (G Mbar : ℕ) (r : Fin (G * Mbar)) :
    ((groupEquiv G Mbar).symm r).2.val = r.val / Mbar := by rfl

end IndexEquivs

/-! ### 2. Multiport Impedance, Scattering, and Channel Models (Section II) -/

section NetworkModel

/-- Reference-impedance scattering/reflection transform
`(Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)` for a square complex impedance matrix `Z`. -/
noncomputable def reflectionCoeff {n : Type*} [Fintype n] [DecidableEq n]
    (Z₀ : ℂ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)

theorem reflectionCoeff_def {n : Type*} [Fintype n] [DecidableEq n]
    (Z₀ : ℂ) (Z : Matrix n n ℂ) :
    reflectionCoeff Z₀ Z = (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1) := by rfl

/-- Block-diagonal BD-RIS matrix `blkdiag(B₁, ..., B_G)` on `Fin (G * Mbar)` from
group blocks `blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ` (`eq:z_blkdiag`). -/
def bdRisImpedance {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ :=
  (Matrix.blockDiagonal blocks).reindex (groupEquiv G Mbar) (groupEquiv G Mbar)

theorem bdRisImpedance_def {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    bdRisImpedance blocks =
      (Matrix.blockDiagonal blocks).reindex (groupEquiv G Mbar) (groupEquiv G Mbar) := by rfl

@[simp]
theorem bdRisImpedance_apply {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (r c : Fin (G * Mbar)) :
    bdRisImpedance blocks r c =
      if ((groupEquiv G Mbar).symm r).2 = ((groupEquiv G Mbar).symm c).2
      then blocks ((groupEquiv G Mbar).symm r).2 ((groupEquiv G Mbar).symm r).1
        ((groupEquiv G Mbar).symm c).1
      else 0 := by
  simp only [bdRisImpedance_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply]

theorem bdRisImpedance_apply_groupEquiv {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (i j : Fin Mbar) (g h : Fin G) :
    bdRisImpedance blocks (groupEquiv G Mbar (i, g)) (groupEquiv G Mbar (j, h)) =
      if g = h then blocks g i j else 0 := by
  simp only [bdRisImpedance_apply, Equiv.symm_apply_apply]

@[simp]
theorem bdRisImpedance_zero (G Mbar : ℕ) :
    bdRisImpedance (0 : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) = 0 := by
  ext r c
  simp

@[simp]
theorem bdRisImpedance_add {G Mbar : ℕ}
    (A B : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    bdRisImpedance (A + B) = bdRisImpedance A + bdRisImpedance B := by
  ext r c
  simp only [bdRisImpedance_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

@[simp]
theorem bdRisImpedance_smul {G Mbar : ℕ} (s : ℂ)
    (A : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    bdRisImpedance (s • A) = s • bdRisImpedance A := by
  ext r c
  simp only [bdRisImpedance_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem bdRisImpedance_transpose {G Mbar : ℕ}
    (A : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    (bdRisImpedance A)ᵀ = bdRisImpedance (fun g ↦ (A g)ᵀ) := by
  ext r c
  simp only [Matrix.transpose_apply, bdRisImpedance_apply]
  by_cases h : ((groupEquiv G Mbar).symm c).2 = ((groupEquiv G Mbar).symm r).2
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem bdRisImpedance_map {G Mbar : ℕ} {β : Type*} [Zero β] (f : ℂ → β) (hf : f 0 = 0)
    (A : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    (bdRisImpedance A).map f =
      (Matrix.blockDiagonal (fun g ↦ (A g).map f)).reindex
        (groupEquiv G Mbar) (groupEquiv G Mbar) := by
  ext r c
  simp only [Matrix.map_apply, bdRisImpedance_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · exact hf

/-- Reciprocal and lossless matrix constraint `A = Aᵀ` and `Re{A} = 0` (`eq:z_cons`). -/
def IsSymmPureImag {n : Type*} (A : Matrix n n ℂ) : Prop :=
  Aᵀ = A ∧ A.map Complex.re = 0

theorem isSymmPureImag_def {n : Type*} (A : Matrix n n ℂ) :
    IsSymmPureImag A ↔ Aᵀ = A ∧ A.map Complex.re = 0 := by rfl

@[simp]
theorem isSymmPureImag_iff {n : Type*} {A : Matrix n n ℂ} :
    IsSymmPureImag A ↔ Aᵀ = A ∧ A.map Complex.re = 0 := by rfl

theorem IsSymmPureImag.transpose_eq {n : Type*} {A : Matrix n n ℂ}
    (hA : IsSymmPureImag A) : Aᵀ = A := hA.1

theorem IsSymmPureImag.re_eq_zero {n : Type*} {A : Matrix n n ℂ}
    (hA : IsSymmPureImag A) : A.map Complex.re = 0 := hA.2

theorem IsSymmPureImag.conjTranspose_eq_neg {n : Type*} {A : Matrix n n ℂ}
    (hA : IsSymmPureImag A) : Aᴴ = -A := by
  ext i j
  have hre : (A i j).re = 0 := congrFun₂ hA.2 i j
  have hsym : A j i = A i j := congrFun₂ hA.1 i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, hsym]
  exact Complex.ext (by simp [hre]) (by simp)

theorem IsSymmPureImag.eq_I_smul_ofReal {n : Type*} {A : Matrix n n ℂ}
    (hA : IsSymmPureImag A) :
    A = Complex.I • (A.map Complex.im).map ((↑) : ℝ → ℂ) := by
  ext i j
  have hre : (A i j).re = 0 := congrFun₂ hA.2 i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact Complex.ext (by simp [hre]) (by simp)

/-- Group-connected lossless reciprocal BD-RIS impedance constraint (`eq:z_blkdiag`, `eq:z_cons`):
`Z_I = blkdiag(Z_{I,1}, ..., Z_{I,G})` where each `Z_{I,g}` is symmetric and purely imaginary. -/
def IsGroupBDRISImpedance {G Mbar : ℕ}
    (Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) : Prop :=
  ∃ blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
    Z_I = bdRisImpedance blocks ∧ ∀ g, IsSymmPureImag (blocks g)

theorem isGroupBDRISImpedance_def {G Mbar : ℕ}
    (Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) :
    IsGroupBDRISImpedance Z_I ↔
      ∃ blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
        Z_I = bdRisImpedance blocks ∧ ∀ g, IsSymmPureImag (blocks g) := by rfl

@[simp]
theorem isGroupBDRISImpedance_iff {G Mbar : ℕ}
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} :
    IsGroupBDRISImpedance Z_I ↔
      ∃ blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
        Z_I = bdRisImpedance blocks ∧ ∀ g, IsSymmPureImag (blocks g) := by rfl

theorem IsGroupBDRISImpedance.transpose_eq {G Mbar : ℕ}
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hZ : IsGroupBDRISImpedance Z_I) : Z_Iᵀ = Z_I := by
  rcases hZ with ⟨blocks, rfl, hblk⟩
  rw [bdRisImpedance_transpose]
  congr 1
  funext g
  exact (hblk g).transpose_eq

theorem IsGroupBDRISImpedance.re_eq_zero {G Mbar : ℕ}
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hZ : IsGroupBDRISImpedance Z_I) : Z_I.map Complex.re = 0 := by
  rcases hZ with ⟨blocks, rfl, hblk⟩
  ext r c
  simp only [Matrix.map_apply, bdRisImpedance_apply, Matrix.zero_apply]
  split_ifs with h
  · exact congrFun₂ (hblk _).re_eq_zero _ _
  · rfl

theorem IsGroupBDRISImpedance.conjTranspose_eq_neg {G Mbar : ℕ}
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hZ : IsGroupBDRISImpedance Z_I) : Z_Iᴴ = -Z_I := by
  have hsym := hZ.transpose_eq
  have hre := hZ.re_eq_zero
  ext i j
  have h1 : (Z_I i j).re = 0 := congrFun₂ hre i j
  have h2 : Z_I j i = Z_I i j := congrFun₂ hsym i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, h2]
  exact Complex.ext (by simp [h1]) (by simp)

/-- Scattering transfer matrix `T = S * (1 - Γ * S)⁻¹` appearing in `eq:general_channel`. -/
noncomputable def scatteringTransfer {L : Type*} [Fintype L] [DecidableEq L]
    (S Γ : Matrix L L ℂ) : Matrix L L ℂ :=
  S * (1 - Γ * S)⁻¹

theorem scatteringTransfer_def {L : Type*} [Fintype L] [DecidableEq L]
    (S Γ : Matrix L L ℂ) :
    scatteringTransfer S Γ = S * (1 - Γ * S)⁻¹ := by rfl

/-- Exact general multiport channel model `eq:general_channel`:
`H = (Γ_R + I_K)⁻¹ T_{RT} (I_N + Γ_T T_{TT} + T_{TT})⁻¹`, where
`T = S (I_L - Γ S)⁻¹` and `Γ = blkdiag(Γ_T, Θ, Γ_R)`. -/
noncomputable def generalChannel {N M K : ℕ}
    (Γ_T : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (Γ_R : Matrix (Fin K) (Fin K) ℂ)
    (S : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin K) (Fin N) ℂ :=
  let Γ : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ :=
    (Matrix.fromBlocks3 Γ_T 0 0 0 Θ 0 0 0 Γ_R).reindex (portEquiv N M K) (portEquiv N M K)
  let T := scatteringTransfer S Γ
  let Tblk := T.reindex (portEquiv N M K).symm (portEquiv N M K).symm
  let T_TT : Matrix (Fin N) (Fin N) ℂ := fun i j ↦ Tblk (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
  let T_RT : Matrix (Fin K) (Fin N) ℂ := fun k i ↦ Tblk (Sum.inr k) (Sum.inl (Sum.inl i))
  (Γ_R + 1)⁻¹ * T_RT * (1 + Γ_T * T_TT + T_TT)⁻¹

theorem generalChannel_def {N M K : ℕ}
    (Γ_T : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (Γ_R : Matrix (Fin K) (Fin K) ℂ)
    (S : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    generalChannel Γ_T Θ Γ_R S =
      let Γ := (Matrix.fromBlocks3 Γ_T 0 0 0 Θ 0 0 0 Γ_R).reindex
        (portEquiv N M K) (portEquiv N M K)
      let T := scatteringTransfer S Γ
      let Tblk := T.reindex (portEquiv N M K).symm (portEquiv N M K).symm
      let T_TT : Matrix (Fin N) (Fin N) ℂ :=
        fun i j ↦ Tblk (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
      let T_RT : Matrix (Fin K) (Fin N) ℂ :=
        fun k i ↦ Tblk (Sum.inr k) (Sum.inl (Sum.inl i))
      (Γ_R + 1)⁻¹ * T_RT * (1 + Γ_T * T_TT + T_TT)⁻¹ := by rfl

/-- Scattering-parameter unilateral channel `S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT`
(`eq:channel`). -/
noncomputable def unilateralScatteringChannel {N M K : ℕ}
    (S_RT : Matrix (Fin K) (Fin N) ℂ) (S_RI : Matrix (Fin K) (Fin M) ℂ)
    (S_II : Matrix (Fin M) (Fin M) ℂ) (S_IT : Matrix (Fin M) (Fin N) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin K) (Fin N) ℂ :=
  S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT

theorem unilateralScatteringChannel_def {N M K : ℕ}
    (S_RT : Matrix (Fin K) (Fin N) ℂ) (S_RI : Matrix (Fin K) (Fin M) ℂ)
    (S_II : Matrix (Fin M) (Fin M) ℂ) (S_IT : Matrix (Fin M) (Fin N) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    unilateralScatteringChannel S_RT S_RI S_II S_IT Θ =
      S_RT + S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT := by rfl

/-- Impedance-parameter unilateral channel `(2 * Z₀)⁻¹ • (Z_RT - Z_RI * (Z_II + Z_I)⁻¹ * Z_IT)`
(`eq:channel1`). -/
noncomputable def unilateralImpedanceChannel {N M K : ℕ} (Z₀ : ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (Z_II : Matrix (Fin M) (Fin M) ℂ) (Z_IT : Matrix (Fin M) (Fin N) ℂ)
    (Z_I : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin K) (Fin N) ℂ :=
  (2 * Z₀)⁻¹ • (Z_RT - Z_RI * (Z_II + Z_I)⁻¹ * Z_IT)

theorem unilateralImpedanceChannel_def {N M K : ℕ} (Z₀ : ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (Z_II : Matrix (Fin M) (Fin M) ℂ) (Z_IT : Matrix (Fin M) (Fin N) ℂ)
    (Z_I : Matrix (Fin M) (Fin M) ℂ) :
    unilateralImpedanceChannel Z₀ Z_RT Z_RI Z_II Z_IT Z_I =
      (2 * Z₀)⁻¹ • (Z_RT - Z_RI * (Z_II + Z_I)⁻¹ * Z_IT) := by rfl

end NetworkModel

/-! ### 3. SISO Optimization, Duplication Matrix, and Algorithm Sequences (Section III) -/

section OptimizationDefs

/-- Group-symmetric block matrix constraint (`eq:omega_blkdiag`):
`Ω = blkdiag(Ω₁, ..., Ω_G)` with `Ω_g = Ω_gᵀ`. -/
def IsGroupSymmetricBlock {G Mbar : ℕ}
    (Ω : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) : Prop :=
  ∃ blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
    Ω = bdRisImpedance blocks ∧ ∀ g, (blocks g)ᵀ = blocks g

theorem isGroupSymmetricBlock_def {G Mbar : ℕ}
    (Ω : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ) :
    IsGroupSymmetricBlock Ω ↔
      ∃ blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
        Ω = bdRisImpedance blocks ∧ ∀ g, (blocks g)ᵀ = blocks g := by rfl

@[simp]
theorem isGroupSymmetricBlock_iff {G Mbar : ℕ}
    {Ω : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} :
    IsGroupSymmetricBlock Ω ↔
      ∃ blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
        Ω = bdRisImpedance blocks ∧ ∀ g, (blocks g)ᵀ = blocks g := by rfl

/-- Constant-modulus block entry constraint `‖Ω_g m n‖ = δ` (`eq:omega_cons`). -/
def IsConstModulusBlocks {G Mbar : ℕ} (δ : ℝ)
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) : Prop :=
  ∀ g m n, ‖blocks g m n‖ = δ

theorem isConstModulusBlocks_def {G Mbar : ℕ} (δ : ℝ)
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    IsConstModulusBlocks δ blocks ↔ ∀ g m n, ‖blocks g m n‖ = δ := by rfl

@[simp]
theorem isConstModulusBlocks_iff {G Mbar : ℕ} (δ : ℝ)
    {blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ} :
    IsConstModulusBlocks δ blocks ↔ ∀ g m n, ‖blocks g m n‖ = δ := by rfl

/-- Impedance update rule `Z_I^{l+1} = Z_I^l + j Im{Ω}` preserving pure-imaginary symmetry
(`eq:update_Z`). -/
def bdRisUpdate {M : ℕ} (Z_I Ω : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Z_I + Complex.I • Ω.map (fun z ↦ (z.im : ℂ))

theorem bdRisUpdate_def {M : ℕ} (Z_I Ω : Matrix (Fin M) (Fin M) ℂ) :
    bdRisUpdate Z_I Ω = Z_I + Complex.I • Ω.map (fun z ↦ (z.im : ℂ)) := by rfl

@[simp]
theorem bdRisUpdate_apply {M : ℕ} (Z_I Ω : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
    bdRisUpdate Z_I Ω i j = Z_I i j + Complex.I * (Ω i j).im := by rfl

/-- SISO complex channel term `a^l = z_RT - z_RI (Z_II + Z_I)⁻¹ z_IT` (Section III.B). -/
noncomputable def iterCoeffA {M : ℕ} (z_RT : ℂ) (z_RI : Fin M → ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (z_IT : Fin M → ℂ) : ℂ :=
  z_RT - z_RI ⬝ᵥ ((Z_II + Z_I)⁻¹ *ᵥ z_IT)

theorem iterCoeffA_def {M : ℕ} (z_RT : ℂ) (z_RI : Fin M → ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (z_IT : Fin M → ℂ) :
    iterCoeffA z_RT z_RI Z_II Z_I z_IT = z_RT - z_RI ⬝ᵥ ((Z_II + Z_I)⁻¹ *ᵥ z_IT) := by rfl

/-- SISO row vector `b^l = z_RI (Z_II + Z_I)⁻¹` (Section III.B). -/
noncomputable def iterVecB {M : ℕ} (z_RI : Fin M → ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) : Fin M → ℂ :=
  z_RI ᵥ* (Z_II + Z_I)⁻¹

theorem iterVecB_def {M : ℕ} (z_RI : Fin M → ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) :
    iterVecB z_RI Z_II Z_I = z_RI ᵥ* (Z_II + Z_I)⁻¹ := by rfl

/-- SISO column vector `c^l = (Z_II + Z_I)⁻¹ z_IT` (Section III.B). -/
noncomputable def iterVecC {M : ℕ} (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ)
    (z_IT : Fin M → ℂ) : Fin M → ℂ :=
  (Z_II + Z_I)⁻¹ *ᵥ z_IT

theorem iterVecC_def {M : ℕ} (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ)
    (z_IT : Fin M → ℂ) :
    iterVecC Z_II Z_I z_IT = (Z_II + Z_I)⁻¹ *ᵥ z_IT := by rfl

/-- Slice `v_g = [v]_{(g-1)Mbar+1 : g Mbar}` of a BD-RIS port vector onto group `g`. -/
def groupSlice {G Mbar : ℕ} (v : Fin (G * Mbar) → ℂ) (g : Fin G) (i : Fin Mbar) : ℂ :=
  v (groupEquiv G Mbar (i, g))

theorem groupSlice_def {G Mbar : ℕ} (v : Fin (G * Mbar) → ℂ) (g : Fin G) :
    groupSlice v g = fun i ↦ v (groupEquiv G Mbar (i, g)) := by rfl

@[simp]
theorem groupSlice_apply {G Mbar : ℕ} (v : Fin (G * Mbar) → ℂ) (g : Fin G) (i : Fin Mbar) :
    groupSlice v g i = v (groupEquiv G Mbar (i, g)) := by rfl

/-- Kronecker row vector `e_g = (c_g)^T ⊗ b_g` indexed on `Fin Mbar × Fin Mbar`
(Section III.B). -/
def iterVecE {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G) :
    Fin Mbar × Fin Mbar → ℂ :=
  fun ij ↦ groupSlice c g ij.1 * groupSlice b g ij.2

theorem iterVecE_def {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G) :
    iterVecE b c g = fun ij ↦ groupSlice c g ij.1 * groupSlice b g ij.2 := by rfl

@[simp]
theorem iterVecE_apply {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G)
    (ij : Fin Mbar × Fin Mbar) :
    iterVecE b c g ij = groupSlice c g ij.1 * groupSlice b g ij.2 := by rfl

/-- Flattened Kronecker row vector `e_g ∘ finProdFinEquiv.symm : Fin (Mbar * Mbar) → ℂ`. -/
def iterVecEFlat {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G) :
    Fin (Mbar * Mbar) → ℂ :=
  iterVecE b c g ∘ finProdFinEquiv.symm

theorem iterVecEFlat_def {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G) :
    iterVecEFlat b c g = iterVecE b c g ∘ finProdFinEquiv.symm := by rfl

@[simp]
theorem iterVecEFlat_apply {G Mbar : ℕ} (b c : Fin (G * Mbar) → ℂ) (g : Fin G)
    (r : Fin (Mbar * Mbar)) :
    iterVecEFlat b c g r =
      groupSlice c g (finProdFinEquiv.symm r).1 *
        groupSlice b g (finProdFinEquiv.symm r).2 := by rfl

/-- Zero-indexed symmetric triangular coordinate map for `eq:p`:
`m * (m + 1) / 2 + n` when `n ≤ m`, and `n * (n + 1) / 2 + m` when `m < n`. -/
def symTriIndex (m n : ℕ) : ℕ :=
  if n ≤ m then m * (m + 1) / 2 + n else n * (n + 1) / 2 + m

theorem symTriIndex_def (m n : ℕ) :
    symTriIndex m n = if n ≤ m then m * (m + 1) / 2 + n else n * (n + 1) / 2 + m := by rfl

theorem symTriIndex_symm (m n : ℕ) : symTriIndex m n = symTriIndex n m := by
  rw [symTriIndex_def, symTriIndex_def]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simp [hlt.not_ge, hlt.le]
  · simp
  · simp [hgt.not_ge, hgt.le]

theorem symTriIndex_le {Mbar : ℕ} (m n : ℕ) (hm : m < Mbar) (hn : n < Mbar) :
    symTriIndex m n < Mbar * (Mbar + 1) / 2 := by
  have helper : ∀ a b M : ℕ, b ≤ a → a < M → a * (a + 1) / 2 + b < M * (M + 1) / 2 := by
    intro a b M hba haM
    have heven : 2 ∣ a * (a + 1) := by
      rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have hmul : (a * (a + 1) / 2 + b + 1) * 2 ≤ (a + 1) * (a + 2) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.div_mul_cancel heven]
      nlinarith
    have hstep : (a + 1) * (a + 2) ≤ M * (M + 1) :=
      Nat.mul_le_mul haM (Nat.succ_le_succ haM)
    have hle2 : (a * (a + 1) / 2 + b + 1) * 2 ≤ M * (M + 1) := hmul.trans hstep
    have hle : a * (a + 1) / 2 + b + 1 ≤ M * (M + 1) / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr hle2
    omega
  rw [symTriIndex_def]
  split_ifs with h
  · exact helper m n Mbar h hm
  · exact helper n m Mbar (le_of_not_ge h) hn

/-- Binary symmetric duplication matrix `P ∈ {0, 1}^{Mbar² × (Mbar(Mbar+1)/2)}` (`eq:p`). -/
def duplicationMatrix (Mbar : ℕ) :
    Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * (Mbar + 1) / 2)) ℂ :=
  Matrix.of fun r k ↦
    let p := finProdFinEquiv.symm r
    if k.val = symTriIndex p.1.val p.2.val then 1 else 0

theorem duplicationMatrix_def (Mbar : ℕ) :
    duplicationMatrix Mbar = Matrix.of (fun r k ↦
      let p := finProdFinEquiv.symm r
      if k.val = symTriIndex p.1.val p.2.val then 1 else 0) := by rfl

@[simp]
theorem duplicationMatrix_apply (Mbar : ℕ)
    (r : Fin (Mbar * Mbar)) (k : Fin (Mbar * (Mbar + 1) / 2)) :
    duplicationMatrix Mbar r k =
      if k.val = symTriIndex (finProdFinEquiv.symm r).1.val (finProdFinEquiv.symm r).2.val
      then 1 else 0 := by rfl

/-- Optimal phase-aligned parameter vector `ω_g` from `eq:omega`:
`[ω_g]_i = δ * exp(j * (arg a - arg eP_i))`. -/
noncomputable def optOmegaVec {K : Type*} (δ : ℝ) (a : ℂ) (eP : K → ℂ) : K → ℂ :=
  fun i ↦ (δ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a - Complex.arg (eP i)))

theorem optOmegaVec_def {K : Type*} (δ : ℝ) (a : ℂ) (eP : K → ℂ) :
    optOmegaVec δ a eP =
      fun i ↦ (δ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a - Complex.arg (eP i))) := by
  rfl

@[simp]
theorem optOmegaVec_apply {K : Type*} (δ : ℝ) (a : ℂ) (eP : K → ℂ) (i : K) :
    optOmegaVec δ a eP i =
      (δ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a - Complex.arg (eP i))) := by rfl

/-- Inverse vectorization `\overline{\mathsf{vec}}` reshaping `Fin (n * m) → α`
to `Matrix (Fin m) (Fin n) α`. -/
def unvecFin {m n : ℕ} {α : Type*} (v : Fin (n * m) → α) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

theorem unvecFin_def {m n : ℕ} {α : Type*} (v : Fin (n * m) → α) :
    unvecFin v = Matrix.of fun i j ↦ v (finProdFinEquiv (j, i)) := by rfl

@[simp]
theorem unvecFin_apply {m n : ℕ} {α : Type*} (v : Fin (n * m) → α) (i : Fin m) (j : Fin n) :
    unvecFin v i j = v (finProdFinEquiv (j, i)) := by rfl

/-- Reconstruction `\overline{\mathsf{vec}}(P *ᵥ ω_g)` of a symmetric `Mbar × Mbar` block
from its `Mbar * (Mbar + 1) / 2` independent entries. -/
def reconstructSymmBlock (Mbar : ℕ) (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    Matrix (Fin Mbar) (Fin Mbar) ℂ :=
  unvecFin (duplicationMatrix Mbar *ᵥ ω)

theorem reconstructSymmBlock_def (Mbar : ℕ) (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    reconstructSymmBlock Mbar ω = unvecFin (duplicationMatrix Mbar *ᵥ ω) := by rfl

@[simp]
theorem reconstructSymmBlock_apply (Mbar : ℕ) (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ)
    (m n : Fin Mbar) :
    reconstructSymmBlock Mbar ω m n =
      ω ⟨symTriIndex m.val n.val, symTriIndex_le m.val n.val m.isLt n.isLt⟩ := by
  rw [reconstructSymmBlock_def, unvecFin_apply, Matrix.mulVec, dotProduct]
  have hlt : symTriIndex n.val m.val < Mbar * (Mbar + 1) / 2 :=
    symTriIndex_le n.val m.val n.isLt m.isLt
  let k₀ : Fin (Mbar * (Mbar + 1) / 2) := ⟨symTriIndex n.val m.val, hlt⟩
  have hsum : (∑ k : Fin (Mbar * (Mbar + 1) / 2),
      duplicationMatrix Mbar (finProdFinEquiv (n, m)) k * ω k) =
      duplicationMatrix Mbar (finProdFinEquiv (n, m)) k₀ * ω k₀ := by
    refine Finset.sum_eq_single k₀ ?_ ?_
    · intro k _ hk
      have hne : k.val ≠ symTriIndex n.val m.val := fun hval ↦ hk (Fin.ext hval)
      simp [duplicationMatrix_apply, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsum]
  simp only [k₀, duplicationMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
  congr 1
  exact Fin.ext (symTriIndex_symm n.val m.val)

/-- Reduced row vector `e_g P = (c_g^T ⊗ b_g) P` for group `g`. -/
noncomputable def iterEP {G Mbar : ℕ} (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (g : Fin G) :
    Fin (Mbar * (Mbar + 1) / 2) → ℂ :=
  iterVecEFlat (iterVecB z_RI Z_II Z_I) (iterVecC Z_II Z_I z_IT) g ᵥ* duplicationMatrix Mbar

theorem iterEP_def {G Mbar : ℕ} (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (g : Fin G) :
    iterEP z_RI Z_II Z_I z_IT g =
      iterVecEFlat (iterVecB z_RI Z_II Z_I) (iterVecC Z_II Z_I z_IT) g ᵥ*
        duplicationMatrix Mbar := by rfl

/-- Optimal incremental matrix `Ω(Z_I)` produced in Step 1 (`eq:omega` and reconstruction). -/
noncomputable def optOmegaMatrix (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ :=
  let a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
  bdRisImpedance fun g ↦
    reconstructSymmBlock Mbar (optOmegaVec δ a (iterEP z_RI Z_II Z_I z_IT g))

theorem optOmegaMatrix_def (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ =
      bdRisImpedance fun g ↦ reconstructSymmBlock Mbar
        (optOmegaVec δ (iterCoeffA z_RT z_RI Z_II Z_I z_IT)
          (iterEP z_RI Z_II Z_I z_IT g)) := by rfl

/-- Surrogate objective value `C = |a + b (j Im{Ω}) c|²` (Algorithm Step S5). -/
noncomputable def surrogateGain (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) : ℝ :=
  let a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
  let b := iterVecB z_RI Z_II Z_I
  let c := iterVecC Z_II Z_I z_IT
  let Ω := optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ
  ‖a + b ⬝ᵥ ((Complex.I • Ω.map (fun z ↦ (z.im : ℂ))) *ᵥ c)‖ ^ 2

theorem surrogateGain_def (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ =
      ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
        iterVecB z_RI Z_II Z_I ⬝ᵥ
          ((Complex.I • (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ).map
            (fun z ↦ (z.im : ℂ))) *ᵥ iterVecC Z_II Z_I z_IT)‖ ^ 2 := by rfl

/-- Iterative impedance trajectory `l ↦ Z_I^l` under `Z_I^{l+1} = Z_I^l + j Im{Ω^l}`
(`eq:update_Z`, Steps S2–S6). -/
noncomputable def bdRisIterSeq (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    ℕ → Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ
  | 0 => Z_I0
  | l + 1 =>
    let Z_cur := bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l
    bdRisUpdate Z_cur (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_cur z_IT δ)

@[simp]
theorem bdRisIterSeq_zero (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ 0 = Z_I0 := by rfl

@[simp]
theorem bdRisIterSeq_succ (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (l : ℕ) :
    bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1) =
      bdRisUpdate (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l)
        (optOmegaMatrix G Mbar z_RT z_RI Z_II
          (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l) z_IT δ) := by rfl

end OptimizationDefs

/-! ### 4. Joint Non-Vacuity Witnesses from Figure 1 (`M = 4`) -/

section Fig1Witnesses

/-- Concrete `M = 4` single-connected BD-RIS blocks (`G = 4`, `Mbar = 1`) representing
Figure 1(a) with reactances `x₀, x₁, x₂, x₃ : ℝ`. -/
def fig1SingleBlock4 (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun g ↦ Matrix.of fun _ _ ↦ Complex.I * (x g)

/-- Concrete `M = 4` 2-group BD-RIS blocks (`G = 2`, `Mbar = 2`) representing Figure 1(b)
with mutual reactances connecting ports `(1, 2)` and `(3, 4)`. -/
def fig1GroupBlock4 (x₁ x₂ x₁₂ x₃ x₄ x₃₄ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Complex.I * x₁  | 0, 1 => Complex.I * x₁₂
      | 1, 0 => Complex.I * x₁₂ | 1, 1 => Complex.I * x₂
  | 1 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Complex.I * x₃  | 0, 1 => Complex.I * x₃₄
      | 1, 0 => Complex.I * x₃₄ | 1, 1 => Complex.I * x₄

/-- Concrete `M = 4` fully-connected BD-RIS single block (`G = 1`, `Mbar = 4`) representing
Figure 1(c) from a real symmetric reactance matrix `X`. -/
def fig1FullBlock4 (X : Matrix (Fin 4) (Fin 4) ℝ) : Fin 1 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun _ ↦ Complex.I • X.map ((↑) : ℝ → ℂ)

/-- Non-vacuity witness: Figure 1(a) (`G = 4, Mbar = 1`) realizes `IsGroupBDRISImpedance`. -/
theorem isGroupBDRISImpedance_fig1Single (x : Fin 4 → ℝ) :
    IsGroupBDRISImpedance (bdRisImpedance (fig1SingleBlock4 x)) := by
  refine ⟨fig1SingleBlock4 x, rfl, fun g ↦ ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · ext i j; fin_cases i; fin_cases j; simp [fig1SingleBlock4]

/-- Non-vacuity witness: Figure 1(b) (`G = 2, Mbar = 2`) realizes `IsGroupBDRISImpedance`. -/
theorem isGroupBDRISImpedance_fig1Group (x₁ x₂ x₁₂ x₃ x₄ x₃₄ : ℝ) :
    IsGroupBDRISImpedance (bdRisImpedance (fig1GroupBlock4 x₁ x₂ x₁₂ x₃ x₄ x₃₄)) := by
  refine ⟨fig1GroupBlock4 x₁ x₂ x₁₂ x₃ x₄ x₃₄, rfl, fun g ↦ ⟨?_, ?_⟩⟩
  · ext i j
    fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases g <;> fin_cases i <;> fin_cases j <;> simp [fig1GroupBlock4]

/-- Non-vacuity witness: Figure 1(c) (`G = 1, Mbar = 4`) realizes `IsGroupBDRISImpedance`
for every real symmetric matrix `X`. -/
theorem isGroupBDRISImpedance_fig1Full {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : Xᵀ = X) :
    IsGroupBDRISImpedance (bdRisImpedance (fig1FullBlock4 X)) := by
  refine ⟨fig1FullBlock4 X, rfl, fun g ↦ ⟨?_, ?_⟩⟩
  · ext i j
    have hij : X j i = X i j := congrFun₂ hX i j
    simp [fig1FullBlock4, hij]
  · ext i j
    simp [fig1FullBlock4]

end Fig1Witnesses

end Papers.arxiv_2310_02708
