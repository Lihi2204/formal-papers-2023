module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Yackushenoks, Fedor Ivanov,
   "Cryptoanalysis McEliece-type cryptosystem based on correction of errors and erasures",
   arXiv:2312.15912, https://arxiv.org/abs/2312.15912. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core definitions for the Krouk–Tavernier–Kabatiansky error-and-erasure McEliece cryptosystem

This module defines the key components, encryption map, public and attack parity-check matrices,
and basic Hamming-weight and rank properties for the McEliece-type cryptosystem based on
correction of errors and erasures studied in Section 2 (`main.tex:74-133`) of Yackushenoks and
Ivanov (`arXiv:2312.15912`).

## Main definitions

* `Papers.arxiv_2312_15912.erasureDiag`: the diagonal matrix `D` with `1`s on a prescribed finite
  index set `S` and `0`s elsewhere.
* `Papers.arxiv_2312_15912.KTKSystem`: the secret and public parameters `(G, M, W, D, P₁, P₂, U)`
  of the cryptosystem (`main.tex:75-83`, `main.tex:102`).
* `Papers.arxiv_2312_15912.KTKSystem.pubGen`, `KTKSystem.pubErr`, `KTKSystem.encrypt`: the
  public generator matrix `G_pub = G * M`, error-erasure matrix `E_pub = (W D (U G + P₁) + P₂) M`,
  and encryption map `y = m G_pub + e E_pub`.
* `Papers.arxiv_2312_15912.KTKSystem.pubParityCheck`, `KTKSystem.attackParityCheck`,
  `KTKSystem.attackCode`: the public parity-check matrix `H_pub`, attack parity-check matrix
  `H_*` (`H_*ᵀ = (W D P₁ + P₂) Hᵀ`), and attack linear code `C'`.

## Main results

* `Papers.arxiv_2312_15912.rank_erasureDiag`: the rank of `erasureDiag S` equals `S.card`.
* `Papers.arxiv_2312_15912.hammingNorm_vecMul_erasureDiag_le`: right-multiplying by
  `erasureDiag S` produces a vector of Hamming weight at most `S.card`.
* `Papers.arxiv_2312_15912.hammingNorm_vecMul_permMatrix` and `permMatrix_mul_permMatrix`:
  right-multiplying by a permutation matrix preserves Hamming weight and composes permutations.
-/

public section

noncomputable section

open Matrix TauCeti

namespace Papers.arxiv_2312_15912

section MatrixBasics

variable {F ι : Type*} [Field F] [DecidableEq ι]

/-- The `ι × ι` diagonal matrix with `1` on the main-diagonal entries in `S` and `0` elsewhere,
modeling the erasure-selection matrix `D` with `r(D) = S.card` ones (`main.tex:78`). -/
def erasureDiag (S : Finset ι) : Matrix ι ι F :=
  Matrix.diagonal fun i ↦ if i ∈ S then (1 : F) else 0

/-- Entries of `erasureDiag S` are `1` on diagonal indices in `S` and `0` elsewhere. -/
@[simp]
theorem erasureDiag_apply (S : Finset ι) (i j : ι) :
    erasureDiag (F := F) S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp only [erasureDiag, Matrix.diagonal_apply]

/-- The transpose of `erasureDiag S` is itself. -/
@[simp]
theorem transpose_erasureDiag (S : Finset ι) :
    (erasureDiag (F := F) S)ᵀ = erasureDiag S := by
  simp only [erasureDiag, Matrix.diagonal_transpose]

variable [Fintype ι]

/-- Right-multiplying a row vector by `erasureDiag S` restricts it to `S`. -/
@[simp]
theorem vecMul_erasureDiag_apply (v : ι → F) (S : Finset ι) (j : ι) :
    (v ᵥ* erasureDiag S) j = if j ∈ S then v j else 0 := by
  simp only [erasureDiag, Matrix.vecMul_diagonal, mul_ite, mul_one, mul_zero]

/-- Left-multiplying a column vector by `erasureDiag S` restricts it to `S`. -/
@[simp]
theorem erasureDiag_mulVec_apply (S : Finset ι) (v : ι → F) (i : ι) :
    (erasureDiag S *ᵥ v) i = if i ∈ S then v i else 0 := by
  simp only [erasureDiag, Matrix.mulVec_diagonal, ite_mul, one_mul, zero_mul]

/-- The rank of `erasureDiag S` equals the cardinality `S.card` (`r(D)` in `main.tex:78`). -/
@[simp]
theorem rank_erasureDiag (S : Finset ι) :
    (erasureDiag (F := F) S).rank = S.card := by
  classical
  have hrange : LinearMap.range (erasureDiag (F := F) S).mulVecLin =
      Submodule.pi (S : Set ι)ᶜ (fun _ ↦ (⊥ : Submodule F F)) := by
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_pi, Set.mem_compl_iff,
      Finset.mem_coe, Submodule.mem_bot]
    constructor
    · rintro ⟨v, rfl⟩ i hi
      rw [erasureDiag_mulVec_apply]
      simp only [hi, ↓reduceIte]
    · intro hx
      refine ⟨x, funext fun i ↦ ?_⟩
      rw [erasureDiag_mulVec_apply]
      split_ifs with hi
      · rfl
      · exact (hx i hi).symm
  rw [Matrix.rank, hrange]
  let e : (Submodule.pi (S : Set ι)ᶜ (fun _ ↦ (⊥ : Submodule F F))) ≃ₗ[F] (S → F) :=
    { toFun := fun x i ↦ x.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦
        ⟨fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else 0, by
          intro i hi
          simp only [Set.mem_compl_iff, Finset.mem_coe] at hi
          simp only [hi, ↓reduceDIte]
          exact Submodule.zero_mem _⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
        · simp only [hi, ↓reduceDIte]
          have hxi : x i ∈ (⊥ : Submodule F F) :=
            hx i (by simpa only [Set.mem_compl_iff, Finset.mem_coe] using hi)
          exact ((Submodule.mem_bot F).mp hxi).symm
      right_inv := fun y ↦ by
        ext ⟨i, hi⟩
        simp only [hi, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Right-multiplying a row vector by `erasureDiag S` yields Hamming weight at most `S.card`. -/
theorem hammingNorm_vecMul_erasureDiag_le [DecidableEq F] (v : ι → F) (S : Finset ι) :
    hammingNorm (v ᵥ* erasureDiag S) ≤ S.card := by
  unfold hammingNorm
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecMul_erasureDiag_apply] at hj
  by_contra hnot
  simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hj

/-- Product of two permutation matrices `σ.toPEquiv.toMatrix * τ.toPEquiv.toMatrix` equals
`(τ * σ).toPEquiv.toMatrix`. -/
theorem permMatrix_mul_permMatrix (σ τ : Equiv.Perm ι) :
    (σ.toPEquiv.toMatrix : Matrix ι ι F) * τ.toPEquiv.toMatrix =
      (τ * σ).toPEquiv.toMatrix := by
  rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.Perm.mul_def]

/-- A permutation matrix `σ.toPEquiv.toMatrix` is invertible over any field. -/
theorem isUnit_permMatrix (σ : Equiv.Perm ι) :
    IsUnit (σ.toPEquiv.toMatrix : Matrix ι ι F) := by
  refine ⟨⟨σ.toPEquiv.toMatrix, σ⁻¹.toPEquiv.toMatrix, ?_, ?_⟩, rfl⟩
  · rw [permMatrix_mul_permMatrix, inv_mul_cancel]
    exact PEquiv.toMatrix_refl
  · rw [permMatrix_mul_permMatrix, mul_inv_cancel]
    exact PEquiv.toMatrix_refl

/-- The inverse of `σ.toPEquiv.toMatrix` is `σ⁻¹.toPEquiv.toMatrix`. -/
@[simp]
theorem permMatrix_inv (σ : Equiv.Perm ι) :
    (σ.toPEquiv.toMatrix : Matrix ι ι F)⁻¹ = σ⁻¹.toPEquiv.toMatrix := by
  apply Matrix.inv_eq_right_inv
  rw [permMatrix_mul_permMatrix, inv_mul_cancel]
  exact PEquiv.toMatrix_refl

/-- Right-multiplying a row vector by a permutation matrix preserves Hamming weight. -/
@[simp]
theorem hammingNorm_vecMul_permMatrix [DecidableEq F] (v : ι → F) (σ : Equiv.Perm ι) :
    hammingNorm (v ᵥ* (σ.toPEquiv.toMatrix : Matrix ι ι F)) = hammingNorm v := by
  rw [PEquiv.vecMul_toMatrix_toPEquiv]
  unfold hammingNorm
  refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.symm.injective h
  · intro j hj
    refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.symm_apply_apply] at hj ⊢
    exact hj

/-- Support of `v ᵥ* σ.toPEquiv.toMatrix` is the image of the support of `v` under `σ`. -/
theorem support_vecMul_permMatrix [DecidableEq F] (v : ι → F) (σ : Equiv.Perm ι) :
    Finset.univ.filter (fun j ↦ (v ᵥ* (σ.toPEquiv.toMatrix : Matrix ι ι F)) j ≠ 0) =
      (Finset.univ.filter (fun i ↦ v i ≠ 0)).map σ.toEmbedding := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEquiv.vecMul_toMatrix_toPEquiv,
    Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hj
    exact ⟨σ.symm j, hj, σ.apply_symm_apply j⟩
  · rintro ⟨i, hi, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hi

/-- The right-multiplication map by a nonsingular matrix is injective. -/
theorem vecMul_injective_of_isUnit {A : Matrix ι ι F} (hA : IsUnit A) :
    Function.Injective (fun v : ι → F ↦ v ᵥ* A) := by
  intro v₁ v₂ h
  dsimp only at h
  have hinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  calc v₁ = v₁ ᵥ* (1 : Matrix ι ι F) := (Matrix.vecMul_one v₁).symm
    _ = v₁ ᵥ* (A * A⁻¹) := by rw [hinv]
    _ = (v₁ ᵥ* A) ᵥ* A⁻¹ := (Matrix.vecMul_vecMul v₁ A A⁻¹).symm
    _ = (v₂ ᵥ* A) ᵥ* A⁻¹ := by rw [h]
    _ = v₂ ᵥ* (A * A⁻¹) := Matrix.vecMul_vecMul v₂ A A⁻¹
    _ = v₂ ᵥ* (1 : Matrix ι ι F) := by rw [hinv]
    _ = v₂ := Matrix.vecMul_one v₂

/-- For a nonsingular matrix `A`, `v ᵥ* A = 0` implies `v = 0`. -/
theorem vecMul_ne_zero_of_isUnit {A : Matrix ι ι F} (hA : IsUnit A) {v : ι → F} (hv : v ≠ 0) :
    v ᵥ* A ≠ 0 := by
  intro h
  apply hv
  exact vecMul_injective_of_isUnit hA (h.trans (Matrix.zero_vecMul A).symm)

end MatrixBasics

section HammingHelpers

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- Negation preserves Hamming weight. -/
theorem hammingNorm_neg_eq (x : ι → F) :
    hammingNorm (-x) = hammingNorm x :=
  hammingNorm_comp (fun _ a ↦ -a) (fun _ ↦ neg_injective) (fun _ ↦ neg_zero)

/-- Triangle inequality for Hamming weight under addition. -/
theorem hammingNorm_add_le_add (x y : ι → F) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have h : hammingNorm (x + y) = hammingDist (-x) y := by
    rw [hammingDist_eq_hammingNorm, neg_neg]
  rw [h]
  calc hammingDist (-x) y ≤ hammingDist (-x) 0 + hammingDist 0 y := hammingDist_triangle _ _ _
    _ = hammingNorm (-x) + hammingNorm y := by
        rw [hammingDist_zero_right, hammingDist_zero_left]
    _ = hammingNorm x + hammingNorm y := by rw [hammingNorm_neg_eq]

/-- Triangle inequality for Hamming weight under subtraction. -/
theorem hammingNorm_sub_le_add (x y : ι → F) :
    hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y := by
  rw [sub_eq_add_neg]
  exact (hammingNorm_add_le_add x (-y)).trans_eq (by rw [hammingNorm_neg_eq])

end HammingHelpers

section Cryptosystem

variable (F ι κ : Type*) [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Parameters of the Krouk–Tavernier–Kabatiansky McEliece-type cryptosystem based on correction
of errors and erasures (`main.tex:75-83`, `main.tex:102`).

Every field corresponds directly to Section 2 of the paper:
- `G`: full-row-rank `κ × ι` generator matrix of the secret linear code `C = G.generatedBy` with
  minimum distance `d = C.hammingMinDist` (`main.tex:76`).
- `M`, `W`: nonsingular `ι × ι` matrices (`main.tex:77`).
- `erasureIdx`: index set of the `r(D)` ones on the main diagonal of the diagonal matrix `D`,
  satisfying `r(D) < d` (`main.tex:78`).
- `π₁`, `π₂`: coordinate permutations giving permutation matrices `P₁`, `P₂` (`main.tex:79`).
- `U`: `ι × κ` matrix mixing error vectors into codewords (`main.tex:80`).
- `hWDP`: nonsingularity of `W D P₁ + P₂` (`main.tex:102`, `main.tex:194`). -/
@[ext]
structure KTKSystem where
  /-- Generator matrix `G` of the underlying linear code `C`. -/
  G : Matrix κ ι F
  /-- Full row rank of `G`, making `C` an `[n, k]`-code with injective encoding `m ↦ m ᵥ* G`. -/
  hG : LinearIndependent F G.row
  /-- Nonsingular `n × n` masking matrix `M`. -/
  M : Matrix ι ι F
  /-- Nonsingularity of `M`. -/
  hM : IsUnit M
  /-- Nonsingular `n × n` erasure-mixing matrix `W`. -/
  W : Matrix ι ι F
  /-- Nonsingularity of `W`. -/
  hW : IsUnit W
  /-- Indices of the `r(D)` ones on the main diagonal of `D`. -/
  erasureIdx : Finset ι
  /-- Erasure-count bound `r(D) < d(C)` (`main.tex:78`). -/
  hrD : erasureIdx.card < (G.generatedBy : Set (ι → F)).hammingMinDist
  /-- First permutation giving `P₁`. -/
  π₁ : Equiv.Perm ι
  /-- Second permutation giving `P₂`. -/
  π₂ : Equiv.Perm ι
  /-- `n × k` matrix `U` contributing a codeword `e W D U G`. -/
  U : Matrix ι κ F
  /-- Nonsingularity of `W D P₁ + P₂` (`main.tex:102`, `main.tex:194`). -/
  hWDP : IsUnit (W * erasureDiag erasureIdx * π₁.toPEquiv.toMatrix + π₂.toPEquiv.toMatrix)

end Cryptosystem

namespace KTKSystem

variable {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (sys : KTKSystem F ι κ)

/-- The underlying secret linear code `C = G.generatedBy` (`main.tex:76`). -/
def code : LinearCode F ι :=
  sys.G.generatedBy

/-- The minimum Hamming distance `d = d(C)` of the secret code (`main.tex:76`). -/
def minDist : ℕ :=
  (sys.code : Set (ι → F)).hammingMinDist

/-- The diagonal erasure matrix `D` with `1`s on `sys.erasureIdx` (`main.tex:78`). -/
def diagMat : Matrix ι ι F :=
  erasureDiag sys.erasureIdx

/-- The erasure rank `r(D)` (number of ones on the main diagonal of `D`, `main.tex:78`). -/
def erasureRank : ℕ :=
  sys.diagMat.rank

/-- First permutation matrix `P₁` (`main.tex:79`). -/
def permMat₁ : Matrix ι ι F :=
  sys.π₁.toPEquiv.toMatrix

/-- Second permutation matrix `P₂` (`main.tex:79`). -/
def permMat₂ : Matrix ι ι F :=
  sys.π₂.toPEquiv.toMatrix

/-- Known set of erasure coordinates `π₁(supp(D))` after multiplying by `P₁` (`main.tex:107`). -/
def erasureSupport : Finset ι :=
  sys.erasureIdx.map sys.π₁.toEmbedding

/-- The non-erased coordinate set `erasureSupportᶜ` retained when nullifying erasures. -/
def retainedCoords : Set ι :=
  (sys.erasureSupport : Set ι)ᶜ

/-- The nonsingular error-and-erasure matrix `W D P₁ + P₂` (`main.tex:102`, `main.tex:125`). -/
def errorErasureMat : Matrix ι ι F :=
  sys.W * sys.diagMat * sys.permMat₁ + sys.permMat₂

/-- The public generator matrix `G_pub = G M` (`main.tex:81`). -/
def pubGen : Matrix κ ι F :=
  sys.G * sys.M

/-- The public linear code `C_pub = G_pub.generatedBy` (`main.tex:81`, `main.tex:114`). -/
def pubCode : LinearCode F ι :=
  sys.pubGen.generatedBy

/-- The public error-erasure matrix `E_pub = (W D (U G + P₁) + P₂) M` (`main.tex:82`). -/
def pubErr : Matrix ι ι F :=
  (sys.W * sys.diagMat * (sys.U * sys.G + sys.permMat₁) + sys.permMat₂) * sys.M

/-- Encryption map `y = m G_pub + e E_pub` (`main.tex:85`). -/
def encrypt (m : κ → F) (e : ι → F) : ι → F :=
  m ᵥ* sys.pubGen + e ᵥ* sys.pubErr

/-- Given a parity-check matrix `H` for `C`, the public parity-check matrix
`H_pub = H (M⁻¹)ᵀ`, so that `H_pubᵀ = M⁻¹ Hᵀ` (`main.tex:116`). -/
def pubParityCheck {ρ : Type*} (H : Matrix ρ ι F) : Matrix ρ ι F :=
  H * sys.M⁻¹ᵀ

/-- Given a parity-check matrix `H` for `C`, the attack parity-check matrix
`H_* = H (W D P₁ + P₂)ᵀ`, so that `H_*ᵀ = (W D P₁ + P₂) Hᵀ` (`main.tex:124-126`). -/
def attackParityCheck {ρ : Type*} (H : Matrix ρ ι F) : Matrix ρ ι F :=
  H * sys.errorErasureMatᵀ

/-- The attack linear code `C'` checked by `H_*` (`main.tex:127`, `main.tex:194`). -/
def attackCode {ρ : Type*} (H : Matrix ρ ι F) : LinearCode F ι :=
  (sys.attackParityCheck H).checkedBy

/-- The syndrome `y ᵥ* H_pubᵀ` of a received word `y` (`main.tex:118`). -/
def syndrome {ρ : Type*} (H : Matrix ρ ι F) (y : ι → F) : ρ → F :=
  y ᵥ* (sys.pubParityCheck H)ᵀ

/-- The secret code is the row space of `G`. -/
theorem code_eq_generatedBy : sys.code = sys.G.generatedBy := by rfl

/-- Membership in `sys.code` is exact representation as `m ᵥ* G`. -/
theorem mem_code_iff {c : ι → F} : c ∈ sys.code ↔ ∃ m : κ → F, m ᵥ* sys.G = c :=
  Matrix.mem_generatedBy_iff

/-- Every encoded message `m ᵥ* G` belongs to `sys.code`. -/
theorem vecMul_G_mem_code (m : κ → F) : m ᵥ* sys.G ∈ sys.code :=
  sys.mem_code_iff.mpr ⟨m, rfl⟩

/-- The minimum distance of `sys.code` is `Set.hammingMinDist`. -/
theorem minDist_eq_hammingMinDist :
    sys.minDist = (sys.code : Set (ι → F)).hammingMinDist := by rfl

/-- The diagonal matrix `D` is `erasureDiag sys.erasureIdx`. -/
theorem diagMat_eq_erasureDiag : sys.diagMat = erasureDiag sys.erasureIdx := by rfl

/-- The first permutation matrix is `sys.π₁.toPEquiv.toMatrix`. -/
theorem permMat₁_eq : sys.permMat₁ = sys.π₁.toPEquiv.toMatrix := by rfl

/-- The second permutation matrix is `sys.π₂.toPEquiv.toMatrix`. -/
theorem permMat₂_eq : sys.permMat₂ = sys.π₂.toPEquiv.toMatrix := by rfl

/-- The erasure rank `r(D)` equals the cardinality of `sys.erasureIdx`. -/
theorem erasureRank_eq_card : sys.erasureRank = sys.erasureIdx.card :=
  rank_erasureDiag sys.erasureIdx

/-- The erasure rank is strictly smaller than the minimum distance (`r(D) < d`, `main.tex:78`). -/
theorem erasureRank_lt_minDist : sys.erasureRank < sys.minDist := by
  rw [erasureRank_eq_card]
  exact sys.hrD

/-- The secret code has strictly positive minimum distance (`0 < d`). -/
theorem minDist_pos : 0 < sys.minDist :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) sys.erasureRank_lt_minDist

/-- The secret code is nontrivial (contains a nonzero codeword). -/
theorem code_nontrivial : (sys.code : Set (ι → F)).Nontrivial :=
  Set.hammingMinDist_pos_iff.mp sys.minDist_pos

/-- The dimension of the secret code equals the number of rows `|κ|` of `G`. -/
theorem finrank_code : Module.finrank F sys.code = Fintype.card κ := by
  rw [code, Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card sys.hG]

/-- The erasure support `π₁(supp(D))` has cardinality `r(D)`. -/
theorem erasureSupport_card : sys.erasureSupport.card = sys.erasureRank := by
  rw [erasureSupport, Finset.card_map, erasureRank_eq_card]

/-- Membership characterization for the retained (non-erased) coordinate set. -/
theorem mem_retainedCoords_iff {j : ι} :
    j ∈ sys.retainedCoords ↔ j ∉ sys.erasureSupport := by rfl

/-- Decidable membership instance on `sys.retainedCoords`. -/
instance instDecidablePredMemRetainedCoords : DecidablePred (· ∈ sys.retainedCoords) :=
  fun j ↦ inferInstanceAs (Decidable (j ∉ sys.erasureSupport))

/-- The complement of `sys.retainedCoords` has cardinality `r(D)`. -/
theorem card_retainedCoords_compl :
    Fintype.card ↥(sys.retainedCoords)ᶜ = sys.erasureRank := by
  have heq : (sys.retainedCoords)ᶜ = (sys.erasureSupport : Set ι) :=
    compl_compl (sys.erasureSupport : Set ι)
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by rw [heq, Finset.mem_coe]),
    Fintype.card_coe, erasureSupport_card]

/-- `errorErasureMat` equals `W * D * P₁ + P₂`. -/
theorem errorErasureMat_eq :
    sys.errorErasureMat = sys.W * sys.diagMat * sys.permMat₁ + sys.permMat₂ := by rfl

/-- `errorErasureMat = W D P₁ + P₂` is invertible (`main.tex:102`, `main.tex:194`). -/
theorem isUnit_errorErasureMat : IsUnit sys.errorErasureMat :=
  sys.hWDP

/-- `pubGen` equals `G * M`. -/
theorem pubGen_eq : sys.pubGen = sys.G * sys.M := by rfl

/-- `pubCode` is generated by `G_pub`. -/
theorem pubCode_eq_generatedBy : sys.pubCode = sys.pubGen.generatedBy := by rfl

/-- Membership in `pubCode` is exact representation as `m ᵥ* G_pub`. -/
theorem mem_pubCode_iff {c : ι → F} : c ∈ sys.pubCode ↔ ∃ m : κ → F, m ᵥ* sys.pubGen = c :=
  Matrix.mem_generatedBy_iff

/-- `M * M⁻¹ = 1`. -/
theorem mul_inv_M : sys.M * sys.M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv sys.M ((Matrix.isUnit_iff_isUnit_det sys.M).mp sys.hM)

/-- `M⁻¹ * M = 1`. -/
theorem inv_mul_M : sys.M⁻¹ * sys.M = 1 :=
  Matrix.nonsing_inv_mul sys.M ((Matrix.isUnit_iff_isUnit_det sys.M).mp sys.hM)

/-- `W * W⁻¹ = 1`. -/
theorem mul_inv_W : sys.W * sys.W⁻¹ = 1 :=
  Matrix.mul_nonsing_inv sys.W ((Matrix.isUnit_iff_isUnit_det sys.W).mp sys.hW)

/-- `W⁻¹ * W = 1`. -/
theorem inv_mul_W : sys.W⁻¹ * sys.W = 1 :=
  Matrix.nonsing_inv_mul sys.W ((Matrix.isUnit_iff_isUnit_det sys.W).mp sys.hW)

/-- `(W D P₁ + P₂) * (W D P₁ + P₂)⁻¹ = 1`. -/
theorem mul_inv_errorErasureMat : sys.errorErasureMat * sys.errorErasureMat⁻¹ = 1 :=
  Matrix.mul_nonsing_inv sys.errorErasureMat
    ((Matrix.isUnit_iff_isUnit_det sys.errorErasureMat).mp sys.hWDP)

/-- `(W D P₁ + P₂)⁻¹ * (W D P₁ + P₂) = 1`. -/
theorem inv_mul_errorErasureMat : sys.errorErasureMat⁻¹ * sys.errorErasureMat = 1 :=
  Matrix.nonsing_inv_mul sys.errorErasureMat
    ((Matrix.isUnit_iff_isUnit_det sys.errorErasureMat).mp sys.hWDP)

/-- `H_pubᵀ = M⁻¹ Hᵀ` (`main.tex:116`). -/
theorem pubParityCheck_transpose {ρ : Type*} (H : Matrix ρ ι F) :
    (sys.pubParityCheck H)ᵀ = sys.M⁻¹ * Hᵀ := by
  simp only [pubParityCheck, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `H_*ᵀ = (W D P₁ + P₂) Hᵀ` (`main.tex:125`). -/
theorem attackParityCheck_transpose {ρ : Type*} (H : Matrix ρ ι F) :
    (sys.attackParityCheck H)ᵀ = sys.errorErasureMat * Hᵀ := by
  simp only [attackParityCheck, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Expanded form `E_pub = (W D U G + (W D P₁ + P₂)) M` (`main.tex:82`). -/
theorem pubErr_eq :
    sys.pubErr = (sys.W * sys.diagMat * sys.U * sys.G + sys.errorErasureMat) * sys.M := by
  simp only [pubErr, errorErasureMat, Matrix.mul_add, Matrix.mul_assoc, add_assoc]

/-- Encryption equals `m G_pub + e E_pub` (`main.tex:85`). -/
theorem encrypt_eq (m : κ → F) (e : ι → F) :
    sys.encrypt m e = m ᵥ* sys.pubGen + e ᵥ* sys.pubErr := by
  rfl

/-- The syndrome equals `y ᵥ* H_pubᵀ` (`main.tex:118`). -/
theorem syndrome_eq {ρ : Type*} (H : Matrix ρ ι F) (y : ι → F) :
    sys.syndrome H y = y ᵥ* (sys.pubParityCheck H)ᵀ := by
  rfl

/-- The syndrome in column-vector form `H_pub *ᵥ y`. -/
theorem syndrome_eq_mulVec {ρ : Type*} (H : Matrix ρ ι F) (y : ι → F) :
    sys.syndrome H y = sys.pubParityCheck H *ᵥ y := by
  rw [syndrome, Matrix.vecMul_transpose]

/-- Membership in `attackCode H` is equivalent to `e (W D P₁ + P₂) ∈ C` (`main.tex:203`). -/
theorem mem_attackCode_iff {ρ : Type*} (H : Matrix ρ ι F) (hH : sys.code.IsParityCheckMatrix H)
    {e : ι → F} :
    e ∈ sys.attackCode H ↔ e ᵥ* sys.errorErasureMat ∈ sys.code := by
  rw [attackCode, Matrix.mem_checkedBy_iff, attackParityCheck,
    ← Matrix.vecMul_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  exact (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH (e ᵥ* sys.errorErasureMat)).symm

/-- Membership in `attackCode H` is equivalent to vanishing attack syndrome `e ᵥ* H_*ᵀ = 0`. -/
theorem mem_attackCode_iff_vecMul_zero {ρ : Type*} (H : Matrix ρ ι F) {e : ι → F} :
    e ∈ sys.attackCode H ↔ e ᵥ* (sys.attackParityCheck H)ᵀ = 0 := by
  rw [attackCode, Matrix.mem_checkedBy_iff, Matrix.vecMul_transpose]

/-- Encoding with the public generator matrix `m ↦ m ᵥ* G_pub` is injective. -/
theorem vecMul_pubGen_injective :
    Function.Injective (fun m : κ → F ↦ m ᵥ* sys.pubGen) := by
  intro m₁ m₂ hm
  have h1 : (m₁ ᵥ* sys.G) ᵥ* sys.M = (m₂ ᵥ* sys.G) ᵥ* sys.M := by
    simpa only [pubGen, Matrix.vecMul_vecMul] using hm
  have h2 : m₁ ᵥ* sys.G = m₂ ᵥ* sys.G := vecMul_injective_of_isUnit sys.hM h1
  have h3 : LinearMap.ker sys.G.vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [Matrix.vecMulLinear_apply] at hv
    have hlin : ∑ i : κ, v i • sys.G.row i = 0 := by
      ext j
      simpa only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply, Pi.zero_apply] using congrFun hv j
    exact funext fun i ↦ Fintype.linearIndependent_iff.mp sys.hG v hlin i
  have hsub : (m₁ - m₂) ∈ LinearMap.ker sys.G.vecMulLinear := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.sub_vecMul, sub_eq_zero]
    exact h2
  rw [h3, Submodule.mem_bot, sub_eq_zero] at hsub
  exact hsub

/-- The erasure vector `e W D P₁` has Hamming weight at most `r(D)`. -/
theorem hammingNorm_vecMul_erasureTerm_le (e : ι → F) :
    hammingNorm (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) ≤ sys.erasureRank := by
  rw [← Matrix.vecMul_vecMul, permMat₁, hammingNorm_vecMul_permMatrix,
    ← Matrix.vecMul_vecMul, erasureRank_eq_card]
  exact hammingNorm_vecMul_erasureDiag_le (e ᵥ* sys.W) sys.erasureIdx

/-- The erasure vector `e W D P₁` vanishes outside `sys.erasureSupport` (`main.tex:107`). -/
theorem erasureTerm_eq_zero_of_notMem_erasureSupport (e : ι → F) {j : ι}
    (hj : j ∉ sys.erasureSupport) :
    (e ᵥ* (sys.W * sys.diagMat * sys.permMat₁)) j = 0 := by
  rw [← Matrix.vecMul_vecMul, permMat₁, PEquiv.vecMul_toMatrix_toPEquiv, Function.comp_apply,
    ← Matrix.vecMul_vecMul, diagMat, vecMul_erasureDiag_apply]
  have hnot : sys.π₁.symm j ∉ sys.erasureIdx := by
    intro hmem
    apply hj
    rw [erasureSupport, Finset.mem_map]
    exact ⟨sys.π₁.symm j, hmem, sys.π₁.apply_symm_apply j⟩
  simp only [hnot, ↓reduceIte]

end KTKSystem

end Papers.arxiv_2312_15912
