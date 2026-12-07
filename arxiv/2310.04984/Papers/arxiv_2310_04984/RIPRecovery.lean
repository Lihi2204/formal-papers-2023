module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v2), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2310_04984.CoherenceSampling
public import Papers.arxiv_2310_04984.GenerativeNetworkConeCover

/-!
# Restricted Isometry Property and Preconditioned Subsampled Recovery

Formalizes complex matrix-vector action on Euclidean spaces, the diagonal preconditioner $D$, the
Moore--Penrose pseudoinverse $S^+$ of a row-selection matrix $S$ (together with Remark 1 when
sampled rows are distinct, the entrywise preconditioner formula, and the unconditional commutation
identity $\tilde{D} S = S D$), the Restricted Isometry Property (RIP) on cones, and the
deterministic recovery error guarantee under the RIP.

## Main declarations

- `Papers.arxiv_2310_04984.realMatToComplex` and
  `Papers.arxiv_2310_04984.complexMulVec`: embedding of real matrices into complex matrices and
  complex matrix-vector multiplication on `EuclideanSpace`.
- `Papers.arxiv_2310_04984.precondDiag` and
  `Papers.arxiv_2310_04984.moorePenroseRowSelection`: diagonal preconditioner $D$ and
  Moore--Penrose pseudoinverse $S^+$ of `rowSelectionMatrix ω`, with Moore--Penrose identities,
  `Papers.arxiv_2310_04984.rowSelectionMatrix_mul_diagonal_mul_moorePenrose_apply`,
  `Papers.arxiv_2310_04984.rowSelectionMatrix_mul_diagonal_mul_moorePenrose_mul_self`, and
  `Papers.arxiv_2310_04984.diag_subsampled_preconditioner_of_injective`.
- `Papers.arxiv_2310_04984.HasRIPOn` and `Papers.arxiv_2310_04984.HasRIPOn.norm_bounds`:
  Restricted Isometry Property on cones and homogeneous two-sided norm bounds.
- `Papers.arxiv_2310_04984.rip_yields_recovery` and
  `Papers.arxiv_2310_04984.rip_yields_recovery_of_sInf`: recovery error guarantee from the RIP
  of $\frac{1}{\sqrt{m}} S D F$ on $\mathcal{V} - \mathcal{V}$.

## Source correspondence

- `ms.tex`: Remark 1 (`ms.tex:140-143`) and Statement 2.1 (`ms.tex:131-138`).
- `supp.tex`: Definition D.1 (`supp.tex:50-54`) and Lemma 1 (`supp.tex:59-66`).

## Formalization Notes

- In `ms.tex`, the recovery optimization and orthogonal projection
  are written with $\mathcal{T} := \mathrm{range}(G) - \mathrm{range}(G)$ instead of the prior
  set $\mathcal{V} := \mathrm{range}(G)$ (as used in the proof in `supp.tex`, where
  $\hat{\boldsymbol{x}}, \Pi_{\mathcal{V}} \boldsymbol{x}_0 \in \mathcal{V}$ gives
  $\hat{\boldsymbol{x}} - \Pi_{\mathcal{V}} \boldsymbol{x}_0 \in \mathcal{V} - \mathcal{V}$),
  and $\hat{\boldsymbol{x}} \in \mathcal{V}$ is left implicit in `ms.tex` while explicitly invoked
  in `supp.tex`.
- Remark 1 (`ms.tex:140-143`) states
  $\mathrm{Diag}(\tilde{D}) = S\,\mathrm{Diag}(D)$ for $\tilde{D} = S D S^+$, which holds when $S$
  has distinct rows (`Function.Injective ω`), whereas sampling with replacement can repeat rows
  and scale the corresponding diagonal entries by the inverse row multiplicity while still
  preserving $\tilde{D} S = S D$.
-/

public section

open scoped Pointwise Matrix

namespace Papers.arxiv_2310_04984

/-! ### 1. Complex matrix-vector multiplication and subsampling identities -/

section ComplexAction

/-- Embeds a real $m \times n$ matrix into $\mathbb{C}^{m \times n}$ entrywise. -/
def realMatToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofReal

/-- Definitional unfolding of `realMatToComplex`. -/
theorem realMatToComplex_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    realMatToComplex A = A.map Complex.ofReal := by rfl

/-- Entry evaluation of `realMatToComplex`. -/
@[simp, grind =]
theorem realMatToComplex_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    realMatToComplex A i j = (A i j : ℂ) := by rfl

/-- `realMatToComplex` preserves matrix multiplication. -/
@[simp]
theorem realMatToComplex_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    realMatToComplex (A * B) = realMatToComplex A * realMatToComplex B := by
  ext i j
  simp [Matrix.mul_apply]

/-- Matrix-vector multiplication by $A \in \mathbb{C}^{m \times n}$ on `EuclideanSpace ℂ`. -/
def complexMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

/-- Definitional unfolding of `complexMulVec`. -/
theorem complexMulVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    complexMulVec A x = WithLp.toLp 2 (A.mulVec x.ofLp) := by rfl

/-- Coordinate evaluation of `complexMulVec`. -/
@[simp, grind =]
theorem complexMulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    complexMulVec A x i = ∑ j : Fin n, A i j * x j := by rfl

/-- `complexMulVec A 0 = 0`. -/
@[simp]
theorem complexMulVec_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    complexMulVec A 0 = 0 := by
  ext i
  simp

/-- `complexMulVec A` preserves addition. -/
@[simp]
theorem complexMulVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    complexMulVec A (x + y) = complexMulVec A x + complexMulVec A y := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

/-- `complexMulVec A` preserves subtraction. -/
@[simp]
theorem complexMulVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    complexMulVec A (x - y) = complexMulVec A x - complexMulVec A y := by
  ext i
  simp [mul_sub, Finset.sum_sub_distrib]

/-- `complexMulVec A` commutes with complex scalar multiplication. -/
@[simp]
theorem complexMulVec_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    complexMulVec A (c • x) = c • complexMulVec A x := by
  ext i
  simp [Finset.mul_sum, mul_left_comm]

/-- `complexMulVec (c • A) x = c • complexMulVec A x`. -/
@[simp]
theorem smul_complexMulVec {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    complexMulVec (c • A) x = c • complexMulVec A x := by
  ext i
  simp [Finset.mul_sum, mul_assoc]

/-- Associativity of `complexMulVec` with matrix multiplication. -/
theorem complexMulVec_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    complexMulVec (A * B) x = complexMulVec A (complexMulVec B x) := by
  apply WithLp.ofLp_injective 2
  ext i
  change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Applying `rowSelectionMatrix ω` extracts the $\omega(i)$-th coordinate. -/
theorem complexMulVec_rowSelectionMatrix {m n : ℕ} (ω : Fin m → Fin n)
    (y : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    complexMulVec (realMatToComplex (rowSelectionMatrix ω)) y i = y (ω i) := by
  rw [complexMulVec_apply, Finset.sum_eq_single (ω i)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ (ω i)) hmem

/-- Squared Euclidean norm of `rowSelectionMatrix ω` applied to `y`. -/
theorem norm_sq_complexMulVec_rowSelectionMatrix {m n : ℕ} (ω : Fin m → Fin n)
    (y : EuclideanSpace ℂ (Fin n)) :
    ‖complexMulVec (realMatToComplex (rowSelectionMatrix ω)) y‖ ^ 2 =
      ∑ i : Fin m, ‖y (ω i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexMulVec_rowSelectionMatrix]

/-- Applying a real diagonal matrix multiplies coordinates entrywise. -/
theorem complexMulVec_diagonal_ofReal {n : ℕ} (d : Fin n → ℝ)
    (y : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexMulVec (realMatToComplex (Matrix.diagonal d)) y j = (d j : ℂ) * y j := by
  rw [complexMulVec_apply, Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    simp [Matrix.diagonal_apply_ne d hr.symm]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Inner product representation `(F * ofRealVec x) j = inner ℂ (unitaryRow F j) (ofRealVec x)`. -/
theorem complexMulVec_ofRealVec_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    complexMulVec F (ofRealVec x) j = inner ℂ (unitaryRow F j) (ofRealVec x) := by
  simp [complexMulVec_apply, inner_unitaryRow_ofRealVec, ofRealVec_apply]

end ComplexAction

/-! ### 2. Diagonal preconditioner and Moore--Penrose pseudoinverse of `rowSelectionMatrix` -/

section Preconditioner

/-- Diagonal preconditioning matrix $D \in \mathbb{R}^{n \times n}$ with entries
$D_{j,j} = 1 / \sqrt{p_j}$ when $p_j > 0$ and $0$ otherwise. -/
noncomputable def precondDiag {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ if 0 < p j then 1 / Real.sqrt (p j) else 0

/-- Definitional unfolding of `precondDiag`. -/
theorem precondDiag_def {n : ℕ} (p : Fin n → ℝ) :
    precondDiag p = Matrix.diagonal fun j ↦ if 0 < p j then 1 / Real.sqrt (p j) else 0 := by rfl

/-- Diagonal entry of `precondDiag p` when `0 < p j`. -/
theorem precondDiag_apply_of_pos {n : ℕ} {p : Fin n → ℝ} {j : Fin n} (hj : 0 < p j) :
    precondDiag p j j = 1 / Real.sqrt (p j) := by
  simp [precondDiag, hj]

/-- Diagonal entry of `precondDiag p` when `p j ≤ 0`. -/
theorem precondDiag_apply_of_nonpos {n : ℕ} {p : Fin n → ℝ} {j : Fin n} (hj : p j ≤ 0) :
    precondDiag p j j = 0 := by
  simp [precondDiag, not_lt.mpr hj]

/-- Diagonal entries of `precondDiag p` are nonnegative. -/
theorem precondDiag_nonneg {n : ℕ} (p : Fin n → ℝ) (j : Fin n) :
    0 ≤ precondDiag p j j := by
  simp only [precondDiag, Matrix.diagonal_apply_eq]
  split_ifs
  · positivity
  · exact le_rfl

/-- Number of times index $j \in [n]$ is selected among the rows of `ω : Fin m → Fin n`. -/
def rowMultiplicity {m n : ℕ} (ω : Fin m → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ ω i = j).card

/-- Definitional unfolding of `rowMultiplicity`. -/
theorem rowMultiplicity_def {m n : ℕ} (ω : Fin m → Fin n) (j : Fin n) :
    rowMultiplicity ω j = (Finset.univ.filter fun i : Fin m ↦ ω i = j).card := by rfl

/-- Moore--Penrose pseudoinverse $S^+ \in \mathbb{R}^{n \times m}$ of `rowSelectionMatrix ω`. -/
noncomputable def moorePenroseRowSelection {m n : ℕ} (ω : Fin m → Fin n) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ if j = ω i then ((rowMultiplicity ω j : ℝ))⁻¹ else 0

/-- Definitional unfolding of `moorePenroseRowSelection`. -/
theorem moorePenroseRowSelection_def {m n : ℕ} (ω : Fin m → Fin n) :
    moorePenroseRowSelection ω =
      Matrix.of fun j i ↦ if j = ω i then ((rowMultiplicity ω j : ℝ))⁻¹ else 0 := by rfl

/-- Entry evaluation of `moorePenroseRowSelection`. -/
@[simp, grind =]
theorem moorePenroseRowSelection_apply {m n : ℕ} (ω : Fin m → Fin n) (j : Fin n) (i : Fin m) :
    moorePenroseRowSelection ω j i =
      if j = ω i then ((rowMultiplicity ω j : ℝ))⁻¹ else 0 := by rfl

private lemma rowMultiplicity_pos_of_eq {m n : ℕ} (ω : Fin m → Fin n) (i : Fin m) :
    0 < rowMultiplicity ω (ω i) :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

private lemma rowSelectionMatrix_mul_moorePenrose_apply {m n : ℕ} (ω : Fin m → Fin n)
    (i₁ i₂ : Fin m) :
    (rowSelectionMatrix ω * moorePenroseRowSelection ω) i₁ i₂ =
      if ω i₁ = ω i₂ then ((rowMultiplicity ω (ω i₁) : ℝ))⁻¹ else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ω i₁)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ (ω i₁)) hmem

private lemma moorePenrose_mul_rowSelectionMatrix_apply {m n : ℕ} (ω : Fin m → Fin n)
    (j₁ j₂ : Fin n) :
    (moorePenroseRowSelection ω * rowSelectionMatrix ω) j₁ j₂ =
      if j₁ = j₂ ∧ 0 < rowMultiplicity ω j₁ then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    have hsum :
        (∑ i : Fin m, moorePenroseRowSelection ω j₁ i * rowSelectionMatrix ω i j₁) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ω i = j₁),
          ((rowMultiplicity ω j₁ : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hω : ω i = j₁
      · simp [hω]
      · have hne : j₁ ≠ ω i := Ne.symm hω
        simp [hω, hne]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    change (rowMultiplicity ω j₁ : ℝ) * ((rowMultiplicity ω j₁ : ℝ))⁻¹ = _
    rcases Nat.eq_zero_or_pos (rowMultiplicity ω j₁) with h0 | hpos
    · simp [h0]
    · have hne : (rowMultiplicity ω j₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      simp [hpos, mul_inv_cancel₀ hne]
  · have hzero :
        (∑ i : Fin m, moorePenroseRowSelection ω j₁ i * rowSelectionMatrix ω i j₂) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : j₁ = ω i
      · have h2 : j₂ ≠ ω i := fun h ↦ hj (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
    rw [hzero, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj]

/-- First Moore--Penrose identity: $S S^+ S = S$. -/
theorem rowSelectionMatrix_mul_moorePenrose_mul_self {m n : ℕ} (ω : Fin m → Fin n) :
    rowSelectionMatrix ω * moorePenroseRowSelection ω * rowSelectionMatrix ω =
      rowSelectionMatrix ω := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (ω i)]
  · rw [moorePenrose_mul_rowSelectionMatrix_apply]
    have hpos := rowMultiplicity_pos_of_eq ω i
    by_cases hji : j = ω i
    · subst hji
      simp [hpos]
    · simp [Ne.symm hji, hji]
  · intro r _ hr
    simp [hr]
  · intro hmem
    exact absurd (Finset.mem_univ (ω i)) hmem

/-- Second Moore--Penrose identity: $S^+ S S^+ = S^+$. -/
theorem moorePenrose_mul_rowSelectionMatrix_mul_self {m n : ℕ} (ω : Fin m → Fin n) :
    moorePenroseRowSelection ω * rowSelectionMatrix ω * moorePenroseRowSelection ω =
      moorePenroseRowSelection ω := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (ω i)]
  · rw [moorePenrose_mul_rowSelectionMatrix_apply]
    have hpos := rowMultiplicity_pos_of_eq ω i
    by_cases hji : j = ω i
    · subst hji
      simp [hpos]
    · simp [hji]
  · intro r _ hr
    simp [hr]
  · intro hmem
    exact absurd (Finset.mem_univ (ω i)) hmem

/-- Third Moore--Penrose symmetry identity: $(S S^+)^T = S S^+$. -/
theorem transpose_rowSelectionMatrix_mul_moorePenrose {m n : ℕ} (ω : Fin m → Fin n) :
    (rowSelectionMatrix ω * moorePenroseRowSelection ω)ᵀ =
      rowSelectionMatrix ω * moorePenroseRowSelection ω := by
  ext i₁ i₂
  rw [Matrix.transpose_apply, rowSelectionMatrix_mul_moorePenrose_apply,
    rowSelectionMatrix_mul_moorePenrose_apply]
  by_cases h : ω i₁ = ω i₂
  · simp [h]
  · simp [h, Ne.symm h]

/-- Fourth Moore--Penrose symmetry identity: $(S^+ S)^T = S^+ S$. -/
theorem transpose_moorePenrose_mul_rowSelectionMatrix {m n : ℕ} (ω : Fin m → Fin n) :
    (moorePenroseRowSelection ω * rowSelectionMatrix ω)ᵀ =
      moorePenroseRowSelection ω * rowSelectionMatrix ω := by
  ext j₁ j₂
  rw [Matrix.transpose_apply, moorePenrose_mul_rowSelectionMatrix_apply,
    moorePenrose_mul_rowSelectionMatrix_apply]
  by_cases h : j₁ = j₂
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Entrywise formula for the subsampled preconditioner $\tilde{D} = S D S^+$ when
$D = \mathrm{diag}(d)$: $\tilde{D}_{i_1, i_2} = \mathbf{1}_{\omega(i_1) = \omega(i_2)}
d(\omega(i_1)) / c_{\omega(i_1)}$, showing that repeated rows divide diagonal entries by row
multiplicity $c_{\omega(i_1)}$. -/
theorem rowSelectionMatrix_mul_diagonal_mul_moorePenrose_apply {m n : ℕ}
    (ω : Fin m → Fin n) (d : Fin n → ℝ) (i₁ i₂ : Fin m) :
    (rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω) i₁ i₂ =
      if ω i₁ = ω i₂ then d (ω i₁) / (rowMultiplicity ω (ω i₁) : ℝ) else 0 := by
  have hSD (r : Fin n) :
      (rowSelectionMatrix ω * Matrix.diagonal d) i₁ r =
        if r = ω i₁ then d (ω i₁) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (ω i₁)]
    · by_cases hr : r = ω i₁
      · subst hr; simp
      · simp [Matrix.diagonal_apply_ne d (Ne.symm hr), hr]
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ (ω i₁)) hmem
  rw [Matrix.mul_apply, Finset.sum_eq_single (ω i₁)]
  · rw [hSD]
    simp [div_eq_mul_inv]
  · intro r _ hr
    simp [hSD r, hr]
  · intro hmem
    exact absurd (Finset.mem_univ (ω i₁)) hmem

/-- Unconditional preconditioner commutation $\tilde{D} S = S D$ for $\tilde{D} = S D S^+$ and
any diagonal matrix $D = \mathrm{diag}(d)$, whether or not `ω` repeats rows. -/
theorem rowSelectionMatrix_mul_diagonal_mul_moorePenrose_mul_self {m n : ℕ}
    (ω : Fin m → Fin n) (d : Fin n → ℝ) :
    (rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω) *
      rowSelectionMatrix ω =
    rowSelectionMatrix ω * Matrix.diagonal d := by
  rw [Matrix.mul_assoc (rowSelectionMatrix ω * Matrix.diagonal d), Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (ω i)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (ω i)]
    · rw [moorePenrose_mul_rowSelectionMatrix_apply]
      have hpos := rowMultiplicity_pos_of_eq ω i
      by_cases hji : j = ω i
      · subst hji
        simp [hpos]
      · simp [Ne.symm hji, hji]
    · intro r _ hr
      simp [Matrix.diagonal_apply_ne d hr.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (ω i)) hmem
  · intro r _ hr
    simp [hr]
  · intro hmem
    exact absurd (Finset.mem_univ (ω i)) hmem

/-- When `ω` has no repeated rows (`Function.Injective ω`), `moorePenroseRowSelection ω = Sᵀ`. -/
theorem moorePenroseRowSelection_eq_transpose_of_injective {m n : ℕ} {ω : Fin m → Fin n}
    (hω : Function.Injective ω) :
    moorePenroseRowSelection ω = (rowSelectionMatrix ω)ᵀ := by
  ext j i
  rw [moorePenroseRowSelection_apply, Matrix.transpose_apply, rowSelectionMatrix_apply]
  by_cases h : j = ω i
  · subst h
    have hcard : rowMultiplicity ω (ω i) = 1 := by
      rw [rowMultiplicity_def, Finset.card_eq_one]
      refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun i' hi' ↦ ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      · exact hω (Finset.mem_filter.mp hi').2
    simp [hcard]
  · simp [h]

/-- **Remark 1 (`ms.tex:140-143`)**: when $S$ has distinct
rows (`Function.Injective ω`), $\tilde{D} = S D S^+$ is diagonal with
$\mathrm{Diag}(\tilde{D}) = S\,\mathrm{Diag}(D)$. -/
theorem diag_subsampled_preconditioner_of_injective {m n : ℕ} {ω : Fin m → Fin n}
    (hω : Function.Injective ω) (d : Fin n → ℝ) :
    rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω =
      Matrix.diagonal ((rowSelectionMatrix ω).mulVec d) ∧
    Matrix.diag (rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω) =
      (rowSelectionMatrix ω).mulVec d := by
  have hmat :
      rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω =
        Matrix.diagonal ((rowSelectionMatrix ω).mulVec d) := by
    rw [moorePenroseRowSelection_eq_transpose_of_injective hω]
    ext i₁ i₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (ω i₁)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (ω i₁)]
      · by_cases hi : i₁ = i₂
        · subst hi
          have hmul : (rowSelectionMatrix ω).mulVec d i₁ = d (ω i₁) := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (ω i₁)]
            · simp
            · intro j _ hj
              simp [hj]
            · intro hmem
              exact absurd (Finset.mem_univ (ω i₁)) hmem
          simp [hmul]
        · have hne : ω i₁ ≠ ω i₂ := fun h ↦ hi (hω h)
          simp [hi, hne]
      · intro r _ hr
        simp [Matrix.diagonal_apply_ne d hr]
      · intro hmem
        exact absurd (Finset.mem_univ (ω i₁)) hmem
    · intro r _ hr
      simp [hr]
    · intro hmem
      exact absurd (Finset.mem_univ (ω i₁)) hmem
  refine ⟨hmat, ?_⟩
  ext i
  rw [hmat, Matrix.diag_apply, Matrix.diagonal_apply_eq]

/-- Alias for the canonical upstream Moore--Penrose `{1,2,3,4}`-inverse predicate
`Matrix.IsMoorePenroseInverse` from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`. -/
abbrev IsMoorePenrose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Matrix.IsMoorePenroseInverse A B

/-- Alias for the canonical upstream Moore--Penrose pseudoinverse `Matrix.pinv` from
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`. -/
noncomputable abbrev moorePenrose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.pinv A

/-- `moorePenrose A` satisfies the four Moore--Penrose equations. -/
theorem isMoorePenrose_moorePenrose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsMoorePenrose A (moorePenrose A) :=
  Matrix.isMoorePenroseInverse_pinv A

/-- Characterization of `moorePenrose` on row-selection matrices:
`(rowSelectionMatrix ω)⁺ = moorePenroseRowSelection ω`. -/
theorem moorePenrose_rowSelectionMatrix {m n : ℕ} (ω : Fin m → Fin n) :
    moorePenrose (rowSelectionMatrix ω) = moorePenroseRowSelection ω := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨rowSelectionMatrix_mul_moorePenrose_mul_self ω,
     moorePenrose_mul_rowSelectionMatrix_mul_self ω, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_rowSelectionMatrix_mul_moorePenrose ω
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_moorePenrose_mul_rowSelectionMatrix ω

end Preconditioner

/-! ### 3. Restricted Isometry Property (RIP) and deterministic recovery guarantee -/

section RIP

/-- A complex $m \times n$ matrix $A$ satisfies the Restricted Isometry Property (RIP) with
constant $\delta$ on $\mathcal{T} \subseteq \mathbb{R}^n$ if $|\|A \boldsymbol{u}\|_2 - 1| \le
\delta$ for every unit vector $\boldsymbol{u} \in \mathcal{T} \cap \mathbb{S}^{n-1}$. -/
def HasRIPOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (T : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : Prop :=
  ∀ u ∈ T, ‖u‖ = 1 → |‖complexMulVec A (ofRealVec u)‖ - 1| ≤ δ

/-- Definitional unfolding of `HasRIPOn`. -/
theorem hasRIPOn_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (T : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    HasRIPOn A T δ ↔ ∀ u ∈ T, ‖u‖ = 1 → |‖complexMulVec A (ofRealVec u)‖ - 1| ≤ δ := by rfl

/-- `HasRIPOn` is antimonotone in the set `T`. -/
theorem HasRIPOn.mono {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {T₁ T₂ : Set (EuclideanSpace ℝ (Fin n))} (hT : T₁ ⊆ T₂) {δ : ℝ}
    (hRIP : HasRIPOn A T₂ δ) : HasRIPOn A T₁ δ :=
  fun u hu hu1 ↦ hRIP u (hT hu) hu1

/-- When $\mathcal{T} \cap \mathbb{S}^{n-1}$ is nonempty, `HasRIPOn A T δ` is equivalent to the
supremum formulation $\sup_{\boldsymbol{u} \in \mathcal{T} \cap \mathbb{S}^{n-1}}
|\|A\boldsymbol{u}\|_2 - 1| \le \delta$. -/
theorem hasRIPOn_iff_sSup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hne : ∃ u ∈ T, ‖u‖ = 1) (δ : ℝ) :
    HasRIPOn A T δ ↔
      sSup {r : ℝ | ∃ u ∈ T, ‖u‖ = 1 ∧ r = |‖complexMulVec A (ofRealVec u)‖ - 1|} ≤ δ := by
  let S : Set ℝ := {r : ℝ | ∃ u ∈ T, ‖u‖ = 1 ∧ r = |‖complexMulVec A (ofRealVec u)‖ - 1|}
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, hu1⟩ := hne
    exact ⟨|‖complexMulVec A (ofRealVec u)‖ - 1|, u, hu, hu1, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(∑ i : Fin m, ∑ j : Fin n, ‖A i j‖) + 1, ?_⟩
    rintro r ⟨u, _, hu1, rfl⟩
    have hnorm : ‖complexMulVec A (ofRealVec u)‖ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ := by
      have hsq : ‖complexMulVec A (ofRealVec u)‖ ^ 2 ≤
          (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖complexMulVec A (ofRealVec u) i‖ ^ 2
          _ ≤ (∑ i : Fin m, ‖complexMulVec A (ofRealVec u) i‖) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
          _ ≤ (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖) ^ 2 := by
              refine pow_le_pow_left₀
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_ 2
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [complexMulVec_apply]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_mul, ofRealVec_apply, Complex.norm_real]
              have hxj : ‖u j‖ ≤ 1 := by
                have h1 := PiLp.norm_apply_le u j
                linarith
              calc ‖A i j‖ * ‖u j‖
                _ ≤ ‖A i j‖ * 1 := mul_le_mul_of_nonneg_left hxj (norm_nonneg _)
                _ = ‖A i j‖ := mul_one _
      have hsum0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (complexMulVec A (ofRealVec u))]
    have h0 : 0 ≤ ‖complexMulVec A (ofRealVec u)‖ := norm_nonneg _
    have hsum0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [abs_le]
    constructor <;> linarith
  constructor
  · intro hRIP
    refine csSup_le hSne ?_
    rintro r ⟨u, hu, hu1, rfl⟩
    exact hRIP u hu hu1
  · intro hsup u hu hu1
    exact (le_csSup hSbdd ⟨u, hu, hu1, rfl⟩).trans hsup

/-- Homogeneous two-sided norm bounds $(1 - \delta) \|\boldsymbol{u}\|_2 \le \|A\boldsymbol{u}\|_2
\le (1 + \delta) \|\boldsymbol{u}\|_2$ for all $\boldsymbol{u} \in \mathcal{T}$ when
$\mathcal{T}$ is closed under nonnegative scalar multiplication. -/
theorem HasRIPOn.norm_bounds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} (hRIP : HasRIPOn A T δ)
    (hcone : ∀ x ∈ T, ∀ c : ℝ, 0 ≤ c → c • x ∈ T) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ T) :
    (1 - δ) * ‖u‖ ≤ ‖complexMulVec A (ofRealVec u)‖ ∧
    ‖complexMulVec A (ofRealVec u)‖ ≤ (1 + δ) * ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have hv : v ∈ T := hcone u hu ‖u‖⁻¹ (inv_nonneg.mpr hpos.le)
    have hv1 : ‖v‖ = 1 := norm_smul_inv_norm hu0
    have habs := abs_le.mp (hRIP v hv hv1)
    have hscale : complexMulVec A (ofRealVec u) = (‖u‖ : ℂ) • complexMulVec A (ofRealVec v) := by
      have hvec : ofRealVec u = (‖u‖ : ℂ) • ofRealVec v := by
        rw [← ofRealVec_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hvec, complexMulVec_smul]
    have hnorm_eq : ‖complexMulVec A (ofRealVec u)‖ = ‖u‖ * ‖complexMulVec A (ofRealVec v)‖ := by
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm_eq]
    constructor
    · nlinarith [habs.1]
    · nlinarith [habs.2]

/-- Preconditioned subsampled measurement residual norm
$\left\|\frac{1}{\sqrt{m}} S D F \boldsymbol{x} - \tilde{D} \boldsymbol{b}\right\|_2$
for $\boldsymbol{b} = \frac{1}{\sqrt{m}} S F \boldsymbol{x}_0 + \boldsymbol{\eta}$. -/
noncomputable def precondMeasurementResidual {m n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (ω : Fin m → Fin n) (d : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let c : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℂ)
  let S := rowSelectionMatrix ω
  let D := Matrix.diagonal d
  let Dtilde := S * D * moorePenroseRowSelection ω
  let SDF := realMatToComplex S * realMatToComplex D * F
  let b := c • complexMulVec (realMatToComplex S * F) (ofRealVec x₀) + η
  ‖c • complexMulVec SDF (ofRealVec x) - complexMulVec (realMatToComplex Dtilde) b‖

/-- Definitional unfolding of `precondMeasurementResidual`. -/
theorem precondMeasurementResidual_def {m n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (ω : Fin m → Fin n) (d : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    precondMeasurementResidual F ω d x₀ η x =
      ‖((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          complexMulVec
            (realMatToComplex (rowSelectionMatrix ω) * realMatToComplex (Matrix.diagonal d) * F)
            (ofRealVec x) -
        complexMulVec
          (realMatToComplex (rowSelectionMatrix ω * Matrix.diagonal d *
            moorePenroseRowSelection ω))
          (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
            complexMulVec (realMatToComplex (rowSelectionMatrix ω) * F) (ofRealVec x₀) + η)‖ := by
  rfl

/-- **Lemma 1 (`supp.tex:59-66`)**: if
$\frac{1}{\sqrt{m}} S D F$ satisfies the RIP with constant $1/3$ on $\mathcal{V} - \mathcal{V}$,
then any $\hat{\varepsilon}$-approximate minimizer $\hat{\boldsymbol{x}} \in \mathcal{V}$ satisfies
$$\|\hat{\boldsymbol{x}} - \boldsymbol{x}_0\|_2 \le \|\boldsymbol{x}^\perp\|_2 +
\frac{3}{\sqrt{m}} \|S D F \boldsymbol{x}^\perp\|_2 + 3 \|\tilde{D} \boldsymbol{\eta}\|_2 +
\frac{3}{2} \hat{\varepsilon}.$$ -/
theorem rip_yields_recovery {m n : ℕ} (hm : 1 ≤ m)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_cone : ∀ x ∈ V, ∀ c : ℝ, 0 ≤ c → c • x ∈ V)
    (F : Matrix (Fin n) (Fin n) ℂ) (ω : Fin m → Fin n) (d : Fin n → ℝ)
    (hRIP : HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
      (realMatToComplex (rowSelectionMatrix ω) * realMatToComplex (Matrix.diagonal d) * F))
      (V - V) (1 / 3))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    {xProj : EuclideanSpace ℝ (Fin n)} (hxProj : xProj ∈ V)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ V)
    {εHat : ℝ}
    (hopt : precondMeasurementResidual F ω d x₀ η xHat ≤
      precondMeasurementResidual F ω d x₀ η xProj + εHat) :
    let S := rowSelectionMatrix ω
    let D := Matrix.diagonal d
    let Dtilde := S * D * moorePenroseRowSelection ω
    let xPerp := x₀ - xProj
    ‖xHat - x₀‖ ≤
      ‖xPerp‖ +
        (3 / Real.sqrt (m : ℝ)) *
          ‖complexMulVec (realMatToComplex S * realMatToComplex D * F) (ofRealVec xPerp)‖ +
        3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
        (3 / 2) * εHat := by
  intro S D Dtilde xPerp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let c : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℂ)
  let SDF : Matrix (Fin m) (Fin n) ℂ :=
    realMatToComplex S * realMatToComplex D * F
  let b : EuclideanSpace ℂ (Fin m) :=
    c • complexMulVec (realMatToComplex S * F) (ofRealVec x₀) + η
  let bTilde : EuclideanSpace ℂ (Fin m) :=
    complexMulVec (realMatToComplex Dtilde) b
  let ηTilde : EuclideanSpace ℂ (Fin m) :=
    complexMulVec (realMatToComplex Dtilde) η
  have hbTilde : bTilde = c • complexMulVec SDF (ofRealVec x₀) + ηTilde := by
    have hcomm : realMatToComplex Dtilde * (realMatToComplex S * F) = SDF := by
      have hcommR : Dtilde * S = S * D :=
        rowSelectionMatrix_mul_diagonal_mul_moorePenrose_mul_self ω d
      calc realMatToComplex Dtilde * (realMatToComplex S * F)
        _ = (realMatToComplex Dtilde * realMatToComplex S) * F := (Matrix.mul_assoc _ _ _).symm
        _ = realMatToComplex (Dtilde * S) * F := by rw [← realMatToComplex_mul]
        _ = realMatToComplex (S * D) * F := by rw [hcommR]
        _ = SDF := by rw [realMatToComplex_mul]
    dsimp only [bTilde, b, ηTilde]
    rw [complexMulVec_add, complexMulVec_smul, ← complexMulVec_mul, hcomm]
  have hproj_res :
      c • complexMulVec SDF (ofRealVec xProj) - bTilde =
        -(c • complexMulVec SDF (ofRealVec xPerp)) - ηTilde := by
    have hxPerp_vec : ofRealVec xPerp = ofRealVec x₀ - ofRealVec xProj := by
      ext j
      simp [xPerp]
    rw [hbTilde, hxPerp_vec, complexMulVec_sub, smul_sub]
    abel
  have hproj_norm :
      ‖c • complexMulVec SDF (ofRealVec xProj) - bTilde‖ ≤
        (1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖ + ‖ηTilde‖ := by
    rw [hproj_res, sub_eq_add_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_neg, norm_smul]
    have hc_norm : ‖c‖ = 1 / Real.sqrt (m : ℝ) := by
      dsimp only [c]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, one_div]
    rw [hc_norm]
  have hopt' :
      ‖c • complexMulVec SDF (ofRealVec xHat) - bTilde‖ ≤
        ‖c • complexMulVec SDF (ofRealVec xProj) - bTilde‖ + εHat :=
    hopt
  have hopt_bound :
      ‖c • complexMulVec SDF (ofRealVec xHat) - bTilde‖ ≤
        (1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖ + ‖ηTilde‖ + εHat := by
    linarith
  have hdiff_id :
      c • complexMulVec SDF (ofRealVec (xHat - xProj)) =
        (c • complexMulVec SDF (ofRealVec xHat) - bTilde) +
          c • complexMulVec SDF (ofRealVec xPerp) + ηTilde := by
    have h1 : ofRealVec (xHat - xProj) = ofRealVec xHat - ofRealVec xProj := by
      ext j
      simp
    rw [h1, complexMulVec_sub, smul_sub]
    have hproj_eq : c • complexMulVec SDF (ofRealVec xProj) =
        bTilde - c • complexMulVec SDF (ofRealVec xPerp) - ηTilde := by
      have hsplit : c • complexMulVec SDF (ofRealVec xProj) =
          (c • complexMulVec SDF (ofRealVec xProj) - bTilde) + bTilde := by abel
      rw [hsplit, hproj_res]
      abel
    rw [hproj_eq]
    abel
  have hupper :
      ‖c • complexMulVec SDF (ofRealVec (xHat - xProj))‖ ≤
        2 * ((1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖) +
          2 * ‖ηTilde‖ + εHat := by
    rw [hdiff_id]
    have htri1 :
        ‖(c • complexMulVec SDF (ofRealVec xHat) - bTilde) +
            c • complexMulVec SDF (ofRealVec xPerp) + ηTilde‖ ≤
          ‖c • complexMulVec SDF (ofRealVec xHat) - bTilde‖ +
            ‖c • complexMulVec SDF (ofRealVec xPerp)‖ + ‖ηTilde‖ := by
      have h1 := norm_add_le
        ((c • complexMulVec SDF (ofRealVec xHat) - bTilde) +
          c • complexMulVec SDF (ofRealVec xPerp)) ηTilde
      have h2 := norm_add_le (c • complexMulVec SDF (ofRealVec xHat) - bTilde)
        (c • complexMulVec SDF (ofRealVec xPerp))
      linarith
    have hnorm_perp :
        ‖c • complexMulVec SDF (ofRealVec xPerp)‖ =
          (1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖ := by
      rw [norm_smul]
      have hc_norm : ‖c‖ = 1 / Real.sqrt (m : ℝ) := by
        dsimp only [c]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, one_div]
      rw [hc_norm]
    linarith
  have hdiff_cone : ∀ x ∈ V - V, ∀ r : ℝ, 0 ≤ r → r • x ∈ V - V := by
    rintro _ ⟨u, hu, v, hv, rfl⟩ r hr
    exact ⟨r • u, hV_cone u hu r hr, r • v, hV_cone v hv r hr, (smul_sub r u v).symm⟩
  have hdiff_mem : xHat - xProj ∈ V - V := ⟨xHat, hxHat, xProj, hxProj, rfl⟩
  have hlow := (hRIP.norm_bounds hdiff_cone hdiff_mem).1
  have hlow' :
      (2 / 3 : ℝ) * ‖xHat - xProj‖ ≤ ‖c • complexMulVec SDF (ofRealVec (xHat - xProj))‖ := by
    have hsmul_eq :
        complexMulVec (c • SDF) (ofRealVec (xHat - xProj)) =
          c • complexMulVec SDF (ofRealVec (xHat - xProj)) :=
      smul_complexMulVec c SDF (ofRealVec (xHat - xProj))
    rw [← hsmul_eq]
    linarith
  have hxHat_xProj :
      ‖xHat - xProj‖ ≤
        (3 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖ +
          3 * ‖ηTilde‖ + (3 / 2) * εHat := by
    have h1 : (2 / 3 : ℝ) * ‖xHat - xProj‖ ≤
        2 * ((1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖) +
          2 * ‖ηTilde‖ + εHat := hlow'.trans hupper
    have h2 :
        ‖xHat - xProj‖ ≤
          3 * ((1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖) +
            3 * ‖ηTilde‖ + (3 / 2) * εHat := by
      linarith
    have h3 :
        3 * ((1 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖) =
          (3 / Real.sqrt (m : ℝ)) * ‖complexMulVec SDF (ofRealVec xPerp)‖ := by ring
    linarith
  have htri_final : ‖xHat - x₀‖ ≤ ‖xPerp‖ + ‖xHat - xProj‖ := by
    have hx_eq : xHat - x₀ = (xHat - xProj) - xPerp := by
      dsimp only [xPerp]
      abel
    rw [hx_eq, add_comm]
    exact norm_sub_le (xHat - xProj) xPerp
  linarith

/-- Infimum-objective corollary of `rip_yields_recovery`: if $\hat{\boldsymbol{x}} \in \mathcal{V}$
achieves the infimum objective over $\mathcal{V}$ up to $\hat{\varepsilon} \ge 0$, the same error
bound holds. -/
theorem rip_yields_recovery_of_sInf {m n : ℕ} (hm : 1 ≤ m)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_cone : ∀ x ∈ V, ∀ c : ℝ, 0 ≤ c → c • x ∈ V)
    (F : Matrix (Fin n) (Fin n) ℂ) (ω : Fin m → Fin n) (d : Fin n → ℝ)
    (hRIP : HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
      (realMatToComplex (rowSelectionMatrix ω) * realMatToComplex (Matrix.diagonal d) * F))
      (V - V) (1 / 3))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    {xProj : EuclideanSpace ℝ (Fin n)} (hxProj : xProj ∈ V)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ V)
    {εHat : ℝ}
    (hopt : precondMeasurementResidual F ω d x₀ η xHat ≤
      sInf (precondMeasurementResidual F ω d x₀ η '' V) + εHat) :
    let S := rowSelectionMatrix ω
    let D := Matrix.diagonal d
    let Dtilde := S * D * moorePenroseRowSelection ω
    let xPerp := x₀ - xProj
    ‖xHat - x₀‖ ≤
      ‖xPerp‖ +
        (3 / Real.sqrt (m : ℝ)) *
          ‖complexMulVec (realMatToComplex S * realMatToComplex D * F) (ofRealVec xPerp)‖ +
        3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
        (3 / 2) * εHat := by
  have hsInf_le :
      sInf (precondMeasurementResidual F ω d x₀ η '' V) ≤
        precondMeasurementResidual F ω d x₀ η xProj := by
    refine csInf_le ⟨0, ?_⟩ ⟨xProj, hxProj, rfl⟩
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg _
  have hopt' : precondMeasurementResidual F ω d x₀ η xHat ≤
      precondMeasurementResidual F ω d x₀ η xProj + εHat :=
    hopt.trans (add_le_add_left hsInf_le εHat)
  exact rip_yields_recovery hm hV_cone F ω d hRIP x₀ η hxProj hxHat hopt'

/-- Preconditioned subsampled measurement residual norm
$\left\|\frac{1}{\sqrt{m}} S D F \boldsymbol{x} - \tilde{D} \boldsymbol{b}\right\|_2$
for an arbitrary matrix $S \in \mathbb{R}^{m \times n}$, where $\tilde{D} = S D S^+$ and
$\boldsymbol{b} = \frac{1}{\sqrt{m}} S F \boldsymbol{x}_0 + \boldsymbol{\eta}$. -/
noncomputable def precondResidual {m n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (S : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let c : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℂ)
  let D := Matrix.diagonal d
  let Dtilde := S * D * moorePenrose S
  let SDF := realMatToComplex S * realMatToComplex D * F
  let b := c • complexMulVec (realMatToComplex S * F) (ofRealVec x₀) + η
  ‖c • complexMulVec SDF (ofRealVec x) - complexMulVec (realMatToComplex Dtilde) b‖

/-- Definitional unfolding of `precondResidual`. -/
theorem precondResidual_def {m n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (S : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    precondResidual F S d x₀ η x =
      ‖((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          complexMulVec
            (realMatToComplex S * realMatToComplex (Matrix.diagonal d) * F)
            (ofRealVec x) -
        complexMulVec
          (realMatToComplex (S * Matrix.diagonal d * moorePenrose S))
          (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
            complexMulVec (realMatToComplex S * F) (ofRealVec x₀) + η)‖ := by
  rfl

/-- Agreement of `precondResidual` with `precondMeasurementResidual` on row-selection
matrices. -/
theorem precondResidual_rowSelectionMatrix {m n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℂ) (ω : Fin m → Fin n) (d : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    precondResidual F (rowSelectionMatrix ω) d x₀ η x =
      precondMeasurementResidual F ω d x₀ η x := by
  simp only [precondResidual_def, precondMeasurementResidual_def, moorePenrose_rowSelectionMatrix]

end RIP

end Papers.arxiv_2310_04984
