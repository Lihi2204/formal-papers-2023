module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naqi Fan, Lijun Zhang, "Realization of the
   transient dynamics of dimension-varying control systems", arXiv:2303.00432,
   https://arxiv.org/abs/2303.00432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.CrossDimensionalSpace
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic

/-!
# Quotient Vector and Matrix Spaces and the Second Semi-Tensor Product

Formalizes Section 2.1, Part 1 (notations and Definitions 1–4) of Naqi Fan and Lijun Zhang,
*Realization of the transient dynamics of dimension-varying control systems* (`arXiv:2303.00432`),
on top of `CrossDimensional.CrossDimVec` and `CrossDimensional.CrossDimQuotient` from
`PaperLib.Analysis.LocallyConvex.CrossDimensionalSpace`.

## Main declarations

* `Papers.«arxiv-2303.00432».onesVec`, `Papers.«arxiv-2303.00432».avgMatrix`: constant-one vector
  $\mathbf{1}_n$ and $k \times k$ averaging matrix
  $\mathbf{J}_k = \frac{1}{k}\mathbf{1}_{k\times k}$.
* Definition 1 (`\label{vector-equiv}`, `Manuscript.tex:134-149`):
  `Papers.«arxiv-2303.00432».liftVecOnes`, `Papers.«arxiv-2303.00432».equivClassVec`,
  `Papers.«arxiv-2303.00432».IsIrreducibleVec`,
  `Papers.«arxiv-2303.00432».isIrreducibleVec_minimalRep`,
  `Papers.«arxiv-2303.00432».mem_equivClassVec_iff_exists_liftVecOnes`,
  `Papers.«arxiv-2303.00432».existsUnique_irreducible_in_equivClassVec`.
* Definition 2 (`\label{def1}`, `Manuscript.tex:151-166`):
  `Papers.«arxiv-2303.00432».embedLinearMap`, `Papers.«arxiv-2303.00432».omegaSubmodule`,
  `Papers.«arxiv-2303.00432».embedLinearEquiv`.
* Definition 3 (`\label{D2}`, `Manuscript.tex:170-184`):
  `Papers.«arxiv-2303.00432».CrossDimMat`, `Papers.«arxiv-2303.00432».liftMatJ`,
  `Papers.«arxiv-2303.00432».MatrixJEquiv`, `Papers.«arxiv-2303.00432».matrixJSetoid`,
  `Papers.«arxiv-2303.00432».hatClass`, `Papers.«arxiv-2303.00432».MatrixQuotient`.
* Definition 4 (`\label{secondSTP}`, `Manuscript.tex:186-196`):
  `Papers.«arxiv-2303.00432».secondSemiTensor`, `Papers.«arxiv-2303.00432».crossDimMatCircle`,
  `Papers.«arxiv-2303.00432».matrixQuotientCircle`,
  `Papers.«arxiv-2303.00432».matrixQuotientPowAt`.
-/

public section

namespace Papers.arxiv_2303_00432

open Matrix CrossDimensional

/-! ### 1. Constant-one vectors $\mathbf{1}_n$ and averaging matrices $\mathbf{J}_k$ -/

/-- Constant-one vector $\mathbf{1}_n = [1, \dots, 1]^T \in \mathbb{R}^n$
(`Manuscript.tex:127`). -/
@[expose]
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ : Fin n ↦ (1 : ℝ) := by rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- Kronecker product of constant-one vectors satisfies
$\mathbf{1}_a \otimes \mathbf{1}_b = \mathbf{1}_{a b}$. -/
@[simp, grind =]
theorem vecKronecker_onesVec (a b : ℕ) :
    vecKronecker (onesVec a) (onesVec b) = onesVec (a * b) := by
  ext i; simp [onesVec]

/-- The $k \times k$ averaging matrix $\mathbf{J}_k$ with all entries equal to $\frac{1}{k}$
(`Manuscript.tex:128`). -/
@[expose]
noncomputable def avgMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / k

/-- Definitional expansion of `avgMatrix`. -/
theorem avgMatrix_def (k : ℕ) :
    avgMatrix k = Matrix.of fun _ _ : Fin k ↦ (1 : ℝ) / k := by rfl

/-- Entry evaluation of `avgMatrix`. -/
@[simp, grind =]
theorem avgMatrix_apply (k : ℕ) (i j : Fin k) :
    avgMatrix k i j = (1 : ℝ) / k := by rfl

/-- The $1 \times 1$ averaging matrix $\mathbf{J}_1$ is the identity matrix $I_1$. -/
@[simp]
theorem avgMatrix_one : avgMatrix 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [avgMatrix]

/-- Idempotence of the averaging matrix: $\mathbf{J}_k \mathbf{J}_k = \mathbf{J}_k$ for $k > 0$. -/
theorem avgMatrix_mul_avgMatrix {k : ℕ} (hk : 0 < k) :
    avgMatrix k * avgMatrix k = avgMatrix k := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext i j
  simp only [Matrix.mul_apply, avgMatrix_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The constant-one vector $\mathbf{1}_k$ is fixed by $\mathbf{J}_k$:
$\mathbf{J}_k \mathbf{1}_k = \mathbf{1}_k$ for $k > 0$. -/
theorem avgMatrix_mulVec_onesVec {k : ℕ} (hk : 0 < k) :
    avgMatrix k *ᵥ onesVec k = onesVec k := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext i
  simp only [mulVec, dotProduct, avgMatrix_apply, onesVec_apply, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hkR

/-- Non-zero powers of $\mathbf{J}_k$ equal $\mathbf{J}_k$ for $k > 0$. -/
theorem avgMatrix_pow {k : ℕ} (hk : 0 < k) {m : ℕ} (hm : 0 < m) :
    avgMatrix k ^ m = avgMatrix k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [pow_succ, ih hn, avgMatrix_mul_avgMatrix hk]

/-- Lexicographic Kronecker product $A \otimes B \in R^{(mp) \times (nq)}$ reindexed onto
`Fin (m * p) × Fin (n * q)` via `finProdFinEquiv.symm`. -/
@[expose]
def kroneckerReindex {m n p q : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (m * p)) (Fin (n * q)) R :=
  Matrix.of fun i j ↦
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- Entrywise evaluation of `kroneckerReindex`. -/
theorem kroneckerReindex_apply {m n p q : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i : Fin (m * p)) (j : Fin (n * q)) :
    kroneckerReindex A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Mixed-product identity for `kroneckerReindex`:
$(A B) \otimes (C D) = (A \otimes C)(B \otimes D)$. -/
theorem kroneckerReindex_mul {m n k p q r : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R)
    (C : Matrix (Fin p) (Fin q) R) (D : Matrix (Fin q) (Fin r) R) :
    kroneckerReindex (A * B) (C * D) = kroneckerReindex A C * kroneckerReindex B D := by
  ext i j
  simp only [kroneckerReindex_apply, Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun ab ↦ ?_
  simp only [Equiv.symm_apply_apply]
  exact mul_mul_mul_comm _ _ _ _

/-- Action of `kroneckerReindex A B` on `vecKronecker x y`:
$(A \otimes B)(x \otimes y) = (A x) \otimes (B y)$. -/
theorem kroneckerReindex_mulVec_vecKronecker {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin n → ℝ) (y : Fin q → ℝ) :
    kroneckerReindex A B *ᵥ vecKronecker x y = vecKronecker (A *ᵥ x) (B *ᵥ y) := by
  ext i
  rw [vecKronecker_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Matrix.mulVec,
    dotProduct]
  symm
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun ab ↦ ?_
  simp only [kroneckerReindex_apply, vecKronecker_apply, Equiv.symm_apply_apply]
  exact mul_mul_mul_comm _ _ _ _

private lemma kroneckerReindex_one_one (m p : ℕ) :
    kroneckerReindex (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  ext i j
  rw [kroneckerReindex_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      fun heq ↦ h (finProdFinEquiv.symm.injective heq)
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
        fun h2 ↦ hne (Prod.ext h1 h2)
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- The Kronecker product of two invertible matrices is invertible. -/
theorem isUnit_kroneckerReindex {m p : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (kroneckerReindex A B) := by
  rcases isUnit_iff_exists.mp hA with ⟨A', hAA', hA'A⟩
  rcases isUnit_iff_exists.mp hB with ⟨B', hBB', hB'B⟩
  refine isUnit_iff_exists.mpr ⟨kroneckerReindex A' B', ?_, ?_⟩
  · rw [← kroneckerReindex_mul, hAA', hBB', kroneckerReindex_one_one]
  · rw [← kroneckerReindex_mul, hA'A, hB'B, kroneckerReindex_one_one]

/-- Lexicographic Kronecker product of averaging matrices:
$\mathbf{J}_a \otimes \mathbf{J}_b = \mathbf{J}_{a b}$. -/
theorem kroneckerReindex_avgMatrix (a b : ℕ) :
    kroneckerReindex (avgMatrix a) (avgMatrix b) = avgMatrix (a * b) := by
  ext i j
  rw [kroneckerReindex_apply, avgMatrix_apply, avgMatrix_apply, avgMatrix_apply,
    Nat.cast_mul, one_div_mul_one_div]

/-- Action of $A \otimes \mathbf{J}_k$ on $x \otimes \mathbf{1}_k$ equals
$(A x) \otimes \mathbf{1}_k$ for $k > 0$. -/
theorem kroneckerReindex_avgMatrix_mulVec_vecKronecker_onesVec {m n k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    kroneckerReindex A (avgMatrix k) *ᵥ vecKronecker x (onesVec k) =
      vecKronecker (A *ᵥ x) (onesVec k) := by
  rw [kroneckerReindex_mulVec_vecKronecker, avgMatrix_mulVec_onesVec hk]

/-! ### 2. Definition 1: Vector equivalence, irreducibility, and quotient space $\Omega$ -/

theorem crossDimVec_eq {x y : CrossDimVec} (hd : x.dim = y.dim)
    (hv : ∀ i : Fin x.dim, x.vec i = y.vec (Fin.cast (congrArg PNat.val hd) i)) : x = y := by
  rcases x with ⟨dx, vx⟩
  rcases y with ⟨dy, vy⟩
  dsimp at hd hv
  subst hd
  congr
  ext i
  exact hv i

theorem crossDimVec_vec_apply_of_eq {x y : CrossDimVec} (h : x = y)
    (hd : (x.dim : ℕ) = (y.dim : ℕ)) (i : Fin x.dim) :
    x.vec i = y.vec (Fin.cast hd i) := by
  subst h; rfl

/-- Right Kronecker lifting $x \otimes \mathbf{1}_\alpha \in \mathcal{V}_{m \alpha}$ of a
mixed-dimensional vector $x \in \mathcal{V}_m$ (`Manuscript.tex:135-137`). -/
@[expose]
def liftVecOnes (x : CrossDimVec) (α : ℕ+) : CrossDimVec where
  dim := x.dim * α
  vec := vecKronecker x.vec (onesVec α)

/-- Definitional expansion of `liftVecOnes`. -/
theorem liftVecOnes_def (x : CrossDimVec) (α : ℕ+) :
    liftVecOnes x α = ⟨x.dim * α, vecKronecker x.vec (onesVec α)⟩ := by rfl

/-- Dimension of `liftVecOnes x α`. -/
@[simp, grind =]
theorem liftVecOnes_dim (x : CrossDimVec) (α : ℕ+) :
    (liftVecOnes x α).dim = x.dim * α := by rfl

/-- Coordinate evaluation of `liftVecOnes x α`. -/
@[simp, grind =]
theorem liftVecOnes_vec_apply (x : CrossDimVec) (α : ℕ+) (i : Fin (liftVecOnes x α).dim) :
    (liftVecOnes x α).vec i =
      x.vec ⟨(i : ℕ) / α, (Nat.div_lt_iff_lt_mul α.pos).mpr i.isLt⟩ := by
  have h := vecKronecker_apply x.vec (onesVec α) ⟨i, i.isLt⟩
  rw [onesVec_apply, mul_one] at h
  exact h

/-- Lifting by $\mathbf{1}_1$ is the identity on `CrossDimVec`. -/
@[simp]
theorem liftVecOnes_one (x : CrossDimVec) : liftVecOnes x 1 = x := by
  refine crossDimVec_eq (mul_one x.dim) fun i ↦ ?_
  rw [liftVecOnes_vec_apply]
  congr 1; ext
  exact Nat.div_one (i : ℕ)

/-- Iterated lifting satisfies $(x \otimes \mathbf{1}_\alpha) \otimes \mathbf{1}_\beta =
x \otimes \mathbf{1}_{\alpha \beta}$. -/
theorem liftVecOnes_liftVecOnes (x : CrossDimVec) (α β : ℕ+) :
    liftVecOnes (liftVecOnes x α) β = liftVecOnes x (α * β) := by
  refine crossDimVec_eq (mul_assoc x.dim α β) fun i ↦ ?_
  rw [liftVecOnes_vec_apply, liftVecOnes_vec_apply, liftVecOnes_vec_apply]
  congr 1; ext
  change (i : ℕ) / (β : ℕ) / (α : ℕ) = (i : ℕ) / ((α : ℕ) * (β : ℕ))
  rw [Nat.div_div_eq_div_mul, mul_comm (β : ℕ) (α : ℕ)]

/-- Every vector $x \in \mathcal{V}$ is equivalent to $x \otimes \mathbf{1}_\alpha$
(`Manuscript.tex:135-143`). -/
theorem crossDimEquiv_liftVecOnes (x : CrossDimVec) (α : ℕ+) :
    CrossDimEquiv x (liftVecOnes x α) := by
  rw [crossDimEquiv_iff_exists_onesCol]
  have hdim : (x.dim : ℕ) * α = ((liftVecOnes x α).dim : ℕ) * (1 : ℕ+) :=
    (Nat.mul_one ((x.dim : ℕ) * α)).symm
  refine ⟨α, 1, hdim, ?_⟩
  ext i
  rw [vecKronecker_apply, vecKronecker_apply]
  simp only [mul_one]
  rw [liftVecOnes_vec_apply]
  congr 1; ext
  change (i : ℕ) / (α : ℕ) = (i : ℕ) / 1 / (α : ℕ)
  rw [Nat.div_one]

/-- In the quotient space $\Omega$, $\overline{x \otimes \mathbf{1}_\alpha} = \bar{x}$. -/
@[simp]
theorem mk_liftVecOnes (x : CrossDimVec) (α : ℕ+) :
    CrossDimQuotient.mk (liftVecOnes x α) = CrossDimQuotient.mk x :=
  CrossDimQuotient.mk_eq_mk.mpr (crossDimEquiv_symm (crossDimEquiv_liftVecOnes x α))

/-- **Definition 1(1)** (`\label{vector-equiv}`, `Manuscript.tex:134-138`):
$x \leftrightarrow y$ if and only if there exist $\alpha, \beta \in \mathbb{N}^+$ such that
$x \otimes \mathbf{1}_\alpha = y \otimes \mathbf{1}_\beta$. -/
theorem crossDimEquiv_iff_exists_liftVecOnes (x y : CrossDimVec) :
    CrossDimEquiv x y ↔ ∃ α β : ℕ+, liftVecOnes x α = liftVecOnes y β := by
  rw [crossDimEquiv_iff_exists_onesCol]
  constructor
  · rintro ⟨p, q, hdim, hvec⟩
    refine ⟨p, q, crossDimVec_eq (PNat.eq hdim) fun i ↦ ?_⟩
    have hi := congr_fun hvec (Fin.cast hdim i)
    rw [vecKronecker_apply, vecKronecker_apply] at hi
    simp only [mul_one] at hi
    rw [liftVecOnes_vec_apply, liftVecOnes_vec_apply]
    exact (congrArg x.vec (Fin.ext rfl)).trans hi
  · rintro ⟨p, q, heq⟩
    have hdim : (x.dim : ℕ) * p = (y.dim : ℕ) * q :=
      congrArg (fun z : CrossDimVec ↦ (z.dim : ℕ)) heq
    refine ⟨p, q, hdim, ?_⟩
    ext i
    have hi := crossDimVec_vec_apply_of_eq heq hdim (Fin.cast hdim.symm i)
    rw [liftVecOnes_vec_apply, liftVecOnes_vec_apply] at hi
    rw [vecKronecker_apply, vecKronecker_apply]
    simp only [mul_one]
    exact hi.trans (congrArg y.vec (Fin.ext rfl))

/-- **Definition 1(2)** (`\label{vector-equiv}`, `Manuscript.tex:139-140`):
The equivalence class $\bar{x} = \{y \in \mathcal{V} \mid y \leftrightarrow x\}$. -/
def equivClassVec (x : CrossDimVec) : Set CrossDimVec :=
  {y : CrossDimVec | CrossDimEquiv y x}

/-- Membership in `equivClassVec x`. -/
@[simp, grind =]
theorem mem_equivClassVec_iff (x y : CrossDimVec) :
    y ∈ equivClassVec x ↔ CrossDimEquiv y x := Iff.rfl

/-- **Definition 1(3)** (`\label{vector-equiv}`, `Manuscript.tex:142-144`):
A vector $x_1 \in \mathcal{V}$ is irreducible if there do not exist $y \in \mathcal{V}$ and
$s \in \mathbb{N}^+$ with $s > 1$ such that $x_1 = y \otimes \mathbf{1}_s$. -/
def IsIrreducibleVec (x₁ : CrossDimVec) : Prop :=
  ¬ ∃ (y : CrossDimVec) (s : ℕ+), 1 < (s : ℕ) ∧ x₁ = liftVecOnes y s

/-- Unfolding lemma for `IsIrreducibleVec`. -/
theorem isIrreducibleVec_iff (x₁ : CrossDimVec) :
    IsIrreducibleVec x₁ ↔
      ∀ (y : CrossDimVec) (s : ℕ+), 1 < (s : ℕ) → x₁ ≠ liftVecOnes y s := by
  simp [IsIrreducibleVec]

/-- Every vector $x \in \mathcal{V}$ is an integer-multiple lift of its minimal representative:
$x = x_1 \otimes \mathbf{1}_i$ where $x_1 = \mathrm{minimalRep}(x)$ and
$i = \mathrm{dim}(x) / \mathrm{dim}(x_1)$. -/
theorem eq_liftVecOnes_minimalRep (x : CrossDimVec) :
    ∃ i : ℕ+, x = liftVecOnes (minimalRep x) i := by
  have hdvd : (minDim x : ℕ) ∣ x.dim := minDim_dvd_dim x
  have hq_pos : 0 < (x.dim : ℕ) / minDim x :=
    Nat.div_pos (Nat.le_of_dvd x.dim.pos hdvd) (minDim x).pos
  let i : ℕ+ := ⟨(x.dim : ℕ) / minDim x, hq_pos⟩
  refine ⟨i, ?_⟩
  have hmul : (minDim x : ℕ) * i = x.dim := Nat.mul_div_cancel' hdvd
  have heq : CrossDimEquiv x (liftVecOnes (minimalRep x) i) :=
    crossDimEquiv_trans (crossDimEquiv_minimalRep x) (crossDimEquiv_liftVecOnes (minimalRep x) i)
  have hdim : x.dim = (liftVecOnes (minimalRep x) i).dim := PNat.eq hmul.symm
  rcases x with ⟨dx, vx⟩
  rcases hL : liftVecOnes (minimalRep ⟨dx, vx⟩) i with ⟨dL, vL⟩
  have hd : dx = dL := hdim.trans (congrArg CrossDimVec.dim hL)
  subst hd
  congr 1
  have heq' : CrossDimEquiv ⟨dx, vx⟩ ⟨dx, vL⟩ := hL ▸ heq
  apply embed_injective dx
  rw [embed_def, embed_def]
  exact CrossDimQuotient.mk_eq_mk.mpr heq'

/-- Characterization of irreducibility via minimal dimension: $x$ is irreducible if and only if
$\mathrm{minDim}(x) = \mathrm{dim}(x)$. -/
theorem isIrreducibleVec_iff_minDim_eq_dim (x : CrossDimVec) :
    IsIrreducibleVec x ↔ minDim x = x.dim := by
  constructor
  · intro hirr
    obtain ⟨i, hi⟩ := eq_liftVecOnes_minimalRep x
    by_contra hne
    have h1 : (i : ℕ) ≠ 1 := by
      intro hi1
      apply hne
      have hdim : (x.dim : ℕ) = (minDim x : ℕ) * i :=
        congrArg (fun z : CrossDimVec ↦ (z.dim : ℕ)) hi
      rw [hi1, mul_one] at hdim
      exact PNat.eq hdim.symm
    have hgt : 1 < (i : ℕ) := by
      have hipos := i.pos
      omega
    exact hirr ⟨minimalRep x, i, hgt, hi⟩
  · intro hmin ⟨y, s, hs, hxs⟩
    have hdvd : (minDim x : ℕ) ∣ y.dim :=
      minDim_dvd_of_crossDimEquiv
        (hxs ▸ crossDimEquiv_symm (crossDimEquiv_liftVecOnes y s))
    have hle : (x.dim : ℕ) ≤ y.dim := by
      rw [← congrArg PNat.val hmin]
      exact Nat.le_of_dvd y.dim.pos hdvd
    have hdim : (x.dim : ℕ) = (y.dim : ℕ) * s :=
      congrArg (fun z : CrossDimVec ↦ (z.dim : ℕ)) hxs
    have hypos : 0 < (y.dim : ℕ) := y.dim.pos
    nlinarith

/-- The canonical minimal representative `minimalRep x` is irreducible. -/
theorem isIrreducibleVec_minimalRep (x : CrossDimVec) :
    IsIrreducibleVec (minimalRep x) := by
  rw [isIrreducibleVec_iff_minDim_eq_dim]
  have hcongr : minimalRep (minimalRep x) = minimalRep x :=
    minimalRep_congr (crossDimEquiv_symm (crossDimEquiv_minimalRep x))
  exact congrArg CrossDimVec.dim hcongr

/-- **Definition 1(3) generation theorem** (`Manuscript.tex:143-144`):
All elements in $\bar{x}$ can be expressed as
$x_i = x_1 \otimes \mathbf{1}_i$ ($i \in \mathbb{N}^+$)
where $x_1 = \mathrm{minimalRep}(x)$ is the irreducible representative of $\bar{x}$. -/
theorem mem_equivClassVec_iff_exists_liftVecOnes (x y : CrossDimVec) :
    y ∈ equivClassVec x ↔ ∃ i : ℕ+, y = liftVecOnes (minimalRep x) i := by
  rw [mem_equivClassVec_iff]
  constructor
  · intro hyx
    obtain ⟨i, hi⟩ := eq_liftVecOnes_minimalRep y
    rw [minimalRep_congr hyx] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact crossDimEquiv_trans
      (crossDimEquiv_symm (crossDimEquiv_liftVecOnes (minimalRep x) i))
      (crossDimEquiv_symm (crossDimEquiv_minimalRep x))

/-- **Definition 1(3) uniqueness theorem** (`Manuscript.tex:143-144`):
Every equivalence class $\bar{x}$ contains a unique irreducible element $x_1 \in \bar{x}$. -/
theorem existsUnique_irreducible_in_equivClassVec (x : CrossDimVec) :
    ∃! x₁ : CrossDimVec, x₁ ∈ equivClassVec x ∧ IsIrreducibleVec x₁ := by
  refine ⟨minimalRep x, ⟨crossDimEquiv_symm (crossDimEquiv_minimalRep x),
    isIrreducibleVec_minimalRep x⟩, ?_⟩
  rintro y ⟨hy_mem, hy_irr⟩
  obtain ⟨i, rfl⟩ := (mem_equivClassVec_iff_exists_liftVecOnes x y).mp hy_mem
  have hi1 : i = 1 := by
    by_contra hne
    have hgt : 1 < (i : ℕ) := by
      have hipos := i.pos
      have hne' : (i : ℕ) ≠ 1 := fun h ↦ hne (PNat.eq h)
      omega
    exact hy_irr ⟨minimalRep x, i, hgt, rfl⟩
  rw [hi1, liftVecOnes_one]

/-! ### 3. Definition 2: Vector space structure on $\Omega$ and subspaces $\bar{\mathbb{R}}^n$ -/

private theorem crossDimAdd_same_dim_eq (n : ℕ+) (u v : Fin n → ℝ) :
    ((crossDimAdd ⟨n, u⟩ ⟨n, v⟩).dim : ℕ) * (1 : ℕ+) = (n : ℕ) * (1 : ℕ+) := by
  change Nat.lcm (n : ℕ) (n : ℕ) * 1 = (n : ℕ) * 1
  rw [Nat.lcm_self]

/-- Addition of vectors of identical dimension $n$ in $\mathcal{V}$ agrees up to equivalence with
ordinary coordinatewise vector addition on $\mathbb{R}^n$. -/
theorem crossDimEquiv_add_same_dim (n : ℕ+) (u v : Fin n → ℝ) :
    CrossDimEquiv (crossDimAdd ⟨n, u⟩ ⟨n, v⟩) ⟨n, u + v⟩ := by
  rw [crossDimEquiv_iff_exists_onesCol]
  have hlcm : Nat.lcm (n : ℕ) (n : ℕ) = n := Nat.lcm_self n
  have hdiv : Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) = 1 := by
    rw [hlcm, Nat.div_self n.pos]
  refine ⟨1, 1, crossDimAdd_same_dim_eq n u v, ?_⟩
  ext i
  have hi : (i : ℕ) < n := by
    have hlt : (i : ℕ) < (n : ℕ) * 1 := i.isLt
    omega
  rw [vecKronecker_apply, vecKronecker_apply]
  simp only [mul_one]
  have hcast :
      (crossDimAdd ⟨n, u⟩ ⟨n, v⟩).vec
        (Fin.cast (crossDimAdd_dim ⟨n, u⟩ ⟨n, v⟩).symm ⟨i, by rw [hlcm]; exact hi⟩) =
      u ⟨i, hi⟩ + v ⟨i, hi⟩ := by
    rw [crossDimAdd_vec_apply, vecKronecker_apply, vecKronecker_apply]
    simp only [mul_one]
    have hidx :
        (finProdFinEquiv.symm
          (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (n : ℕ) (n : ℕ))).symm
            ⟨i, by rw [hlcm]; exact hi⟩)).1 = ⟨i, hi⟩ := by
      ext; change (i : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = i
      rw [hdiv, Nat.div_one]
    exact congrArg₂ (· + ·) (congrArg u hidx) (congrArg v hidx)
  have h1 :
      (crossDimAdd ⟨n, u⟩ ⟨n, v⟩).vec
        (finProdFinEquiv.symm (Fin.cast (crossDimAdd_same_dim_eq n u v).symm i)).1 =
      (crossDimAdd ⟨n, u⟩ ⟨n, v⟩).vec
        (Fin.cast (crossDimAdd_dim ⟨n, u⟩ ⟨n, v⟩).symm ⟨i, by rw [hlcm]; exact hi⟩) :=
    congrArg (crossDimAdd ⟨n, u⟩ ⟨n, v⟩).vec (Fin.ext (by
      change (i : ℕ) / 1 = (i : ℕ); rw [Nat.div_one]))
  have h2 : u ⟨i, hi⟩ + v ⟨i, hi⟩ = (u + v) (finProdFinEquiv.symm i).1 :=
    congrArg (u + v) (Fin.ext (by
      change (i : ℕ) = (i : ℕ) / 1; exact (Nat.div_one (i : ℕ)).symm))
  exact h1.trans (hcast.trans h2)

/-- The canonical embedding `embed n : (Fin n → ℝ) → CrossDimQuotient` preserves addition. -/
@[simp]
theorem embed_add (n : ℕ+) (u v : Fin n → ℝ) :
    embed n (u + v) = embed n u + embed n v := by
  rw [embed_def, embed_def, embed_def]
  exact (CrossDimQuotient.mk_eq_mk.mpr (crossDimEquiv_add_same_dim n u v)).symm

/-- The canonical embedding `embed n : (Fin n → ℝ) → CrossDimQuotient` preserves scalar
multiplication. -/
@[simp]
theorem embed_smul (n : ℕ+) (c : ℝ) (u : Fin n → ℝ) :
    embed n (c • u) = c • embed n u := by
  rw [embed_def, embed_def]
  rfl

/-- The canonical embedding `embed n : (Fin n → ℝ) → CrossDimQuotient` maps `0` to `0`. -/
@[simp]
theorem embed_zero (n : ℕ+) : embed n 0 = 0 := by
  have h := embed_smul n 0 (0 : Fin n → ℝ)
  simpa using h

/-- The canonical embedding `embed n : (Fin n → ℝ) → CrossDimQuotient` preserves negation. -/
@[simp]
theorem embed_neg (n : ℕ+) (u : Fin n → ℝ) : embed n (-u) = -embed n u := by
  have h := embed_smul n (-1) u
  simpa using h

/-- The canonical embedding `embed n : (Fin n → ℝ) → CrossDimQuotient` preserves subtraction. -/
@[simp]
theorem embed_sub (n : ℕ+) (u v : Fin n → ℝ) :
    embed n (u - v) = embed n u - embed n v := by
  rw [sub_eq_add_neg, embed_add, embed_neg, sub_eq_add_neg]

/-- Canonical $\mathbb{R}$-linear embedding $\iota_n : \mathbb{R}^n \toₗ[\mathbb{R}] \Omega$
sending $x \in \mathbb{R}^n$ to its equivalence class $\bar{x} \in \Omega$
(`Manuscript.tex:156-166`). -/
@[expose]
noncomputable def embedLinearMap (n : ℕ+) : (Fin n → ℝ) →ₗ[ℝ] CrossDimQuotient where
  toFun := embed n
  map_add' := embed_add n
  map_smul' := embed_smul n

/-- Evaluation of `embedLinearMap n` is `embed n`. -/
@[simp, grind =]
theorem embedLinearMap_apply (n : ℕ+) (x : Fin n → ℝ) :
    embedLinearMap n x = embed n x := by rfl

/-- Injectivity of `embedLinearMap n`. -/
theorem embedLinearMap_injective (n : ℕ+) : Function.Injective (embedLinearMap n) :=
  embed_injective n

/-- The $n$-dimensional projected subspace
$\bar{\mathbb{R}}^n = \{\bar{x} \mid x \in \mathbb{R}^n\}$
as an $\mathbb{R}$-submodule of $\Omega$ (`Manuscript.tex:260, 437`). -/
noncomputable def omegaSubmodule (n : ℕ+) : Submodule ℝ CrossDimQuotient :=
  LinearMap.range (embedLinearMap n)

/-- Membership in `omegaSubmodule n`. -/
@[simp, grind =]
theorem mem_omegaSubmodule_iff (n : ℕ+) (z : CrossDimQuotient) :
    z ∈ omegaSubmodule n ↔ ∃ x : Fin n → ℝ, embed n x = z := Iff.rfl

/-- Canonical $\mathbb{R}$-linear equivalence between $\mathbb{R}^n$ and
$\bar{\mathbb{R}}^n \le \Omega$. -/
noncomputable def embedLinearEquiv (n : ℕ+) : (Fin n → ℝ) ≃ₗ[ℝ] omegaSubmodule n :=
  LinearEquiv.ofInjective (embedLinearMap n) (embedLinearMap_injective n)

/-- Underlying value in $\Omega$ of `embedLinearEquiv n x` is `embed n x`. -/
@[simp, grind =]
theorem embedLinearEquiv_apply_val (n : ℕ+) (x : Fin n → ℝ) :
    ((embedLinearEquiv n x : omegaSubmodule n) : CrossDimQuotient) = embed n x :=
  LinearEquiv.ofInjective_apply (f := embedLinearMap n) (h := embedLinearMap_injective n) x

/-- Embedding a Kronecker lift $x \otimes \mathbf{1}_k$ into $\Omega$ recovers $\bar{x}$. -/
@[simp]
theorem embed_vecKronecker_onesVec (n k : ℕ+) (x : Fin n → ℝ) :
    embed (n * k) (vecKronecker x (onesVec k)) = embed n x := by
  have h1 := embed_def (n * k) (vecKronecker x (onesVec k))
  have h2 := embed_def n x
  rw [h1, h2]
  exact mk_liftVecOnes ⟨n, x⟩ k

/-! ### 4. Definition 3: Matrix equivalence $\approx$ and quotient space $\Xi$ -/

/-- Mixed-dimensional real matrix
$A \in \mathcal{M} = \bigcup_{m,n=1}^\infty \mathcal{M}_{m \times n}$
(`Manuscript.tex:130-131`). -/
@[ext]
structure CrossDimMat where
  /-- Positive row dimension $m \in \mathbb{N}^+$. -/
  rows : ℕ+
  /-- Positive column dimension $n \in \mathbb{N}^+$. -/
  cols : ℕ+
  /-- Underlying $m \times n$ real matrix. -/
  mat : Matrix (Fin rows) (Fin cols) ℝ

theorem crossDimMat_eq {A B : CrossDimMat} (hr : A.rows = B.rows)
    (hc : A.cols = B.cols)
    (hm : ∀ (i : Fin A.rows) (j : Fin A.cols),
      A.mat i j = B.mat (Fin.cast (congrArg PNat.val hr) i)
        (Fin.cast (congrArg PNat.val hc) j)) : A = B := by
  rcases A with ⟨rA, cA, mA⟩
  rcases B with ⟨rB, cB, mB⟩
  dsimp at hr hc hm
  subst hr hc
  congr
  ext i j
  exact hm i j

theorem crossDimMat_mat_apply_of_eq {A B : CrossDimMat} (h : A = B)
    (hr : (A.rows : ℕ) = (B.rows : ℕ)) (hc : (A.cols : ℕ) = (B.cols : ℕ))
    (i : Fin A.rows) (j : Fin A.cols) :
    A.mat i j = B.mat (Fin.cast hr i) (Fin.cast hc j) := by
  subst h; rfl

/-- Right Kronecker lifting
$A \otimes \mathbf{J}_\alpha \in \mathcal{M}_{(m\alpha) \times (n\alpha)}$
of a mixed-dimensional matrix $A \in \mathcal{M}_{m \times n}$ (`Manuscript.tex:171-175`). -/
@[expose]
noncomputable def liftMatJ (A : CrossDimMat) (α : ℕ+) : CrossDimMat where
  rows := A.rows * α
  cols := A.cols * α
  mat := kroneckerReindex A.mat (avgMatrix α)

/-- Row dimension of `liftMatJ A α`. -/
@[simp, grind =]
theorem liftMatJ_rows (A : CrossDimMat) (α : ℕ+) :
    (liftMatJ A α).rows = A.rows * α := by rfl

/-- Column dimension of `liftMatJ A α`. -/
@[simp, grind =]
theorem liftMatJ_cols (A : CrossDimMat) (α : ℕ+) :
    (liftMatJ A α).cols = A.cols * α := by rfl

/-- Entry evaluation of `liftMatJ A α`. -/
@[simp, grind =]
theorem liftMatJ_mat_apply (A : CrossDimMat) (α : ℕ+) (i : Fin (liftMatJ A α).rows)
    (j : Fin (liftMatJ A α).cols) :
    (liftMatJ A α).mat i j =
      A.mat ⟨(i : ℕ) / α, (Nat.div_lt_iff_lt_mul α.pos).mpr i.isLt⟩
        ⟨(j : ℕ) / α, (Nat.div_lt_iff_lt_mul α.pos).mpr j.isLt⟩ * ((1 : ℝ) / α) := by
  have h := kroneckerReindex_apply A.mat (avgMatrix α) ⟨i, i.isLt⟩ ⟨j, j.isLt⟩
  rw [avgMatrix_apply] at h
  exact h

/-- Lifting $A$ by $\mathbf{J}_1$ is the identity on `CrossDimMat`. -/
@[simp]
theorem liftMatJ_one (A : CrossDimMat) : liftMatJ A 1 = A := by
  refine crossDimMat_eq (mul_one A.rows) (mul_one A.cols) fun i j ↦ ?_
  rw [liftMatJ_mat_apply]
  have h1 : ((1 : ℝ) / ((1 : ℕ+) : ℕ)) = 1 := by simp
  rw [h1, mul_one]
  congr 1 <;> ext <;> exact Nat.div_one _

/-- Iterated $\mathbf{J}$-lifting satisfies
$(A \otimes \mathbf{J}_\alpha) \otimes \mathbf{J}_\beta = A \otimes \mathbf{J}_{\alpha \beta}$. -/
theorem liftMatJ_liftMatJ (A : CrossDimMat) (α β : ℕ+) :
    liftMatJ (liftMatJ A α) β = liftMatJ A (α * β) := by
  refine crossDimMat_eq (mul_assoc A.rows α β) (mul_assoc A.cols α β) fun i j ↦ ?_
  rw [liftMatJ_mat_apply, liftMatJ_mat_apply, liftMatJ_mat_apply]
  have hcast : ((α * β : ℕ+) : ℝ) = (α : ℝ) * (β : ℝ) := by
    exact_mod_cast PNat.mul_coe α β
  have hdiv : ((1 : ℝ) / (α : ℕ)) * ((1 : ℝ) / (β : ℕ)) = (1 : ℝ) / ((α * β : ℕ+) : ℕ) := by
    rw [one_div_mul_one_div, ← hcast]
  rw [mul_assoc, hdiv]
  congr 1
  congr 1 <;> ext
  · change (i : ℕ) / (β : ℕ) / (α : ℕ) = (i : ℕ) / ((α : ℕ) * (β : ℕ))
    rw [Nat.div_div_eq_div_mul, mul_comm (β : ℕ) (α : ℕ)]
  · change (j : ℕ) / (β : ℕ) / (α : ℕ) = (j : ℕ) / ((α : ℕ) * (β : ℕ))
    rw [Nat.div_div_eq_div_mul, mul_comm (β : ℕ) (α : ℕ)]

/-- **Definition 3** (`\label{D2}`, `Manuscript.tex:170-184`):
Two matrices $A, B \in \mathcal{M}$ are equivalent ($A \approx B$) if there exist
$\alpha, \beta \in \mathbb{N}^+$ such that
$A \otimes \mathbf{J}_\alpha = B \otimes \mathbf{J}_\beta$. -/
def MatrixJEquiv (A B : CrossDimMat) : Prop :=
  ∃ α β : ℕ+, liftMatJ A α = liftMatJ B β

/-- Unfolding lemma for `MatrixJEquiv`. -/
theorem matrixJEquiv_def (A B : CrossDimMat) :
    MatrixJEquiv A B = (∃ α β : ℕ+, liftMatJ A α = liftMatJ B β) := by rfl

/-- Reflexivity of `MatrixJEquiv`. -/
theorem matrixJEquiv_refl (A : CrossDimMat) : MatrixJEquiv A A :=
  ⟨1, 1, rfl⟩

/-- Symmetry of `MatrixJEquiv`. -/
theorem matrixJEquiv_symm {A B : CrossDimMat} (h : MatrixJEquiv A B) :
    MatrixJEquiv B A := by
  rcases h with ⟨α, β, hAB⟩
  exact ⟨β, α, hAB.symm⟩

/-- Transitivity of `MatrixJEquiv`. -/
theorem matrixJEquiv_trans {A B C : CrossDimMat} (hAB : MatrixJEquiv A B)
    (hBC : MatrixJEquiv B C) : MatrixJEquiv A C := by
  rcases hAB with ⟨α, β, h1⟩
  rcases hBC with ⟨γ, δ, h2⟩
  refine ⟨α * γ, δ * β, ?_⟩
  rw [← liftMatJ_liftMatJ, h1, liftMatJ_liftMatJ, mul_comm β γ, ← liftMatJ_liftMatJ, h2,
    liftMatJ_liftMatJ]

/-- Every matrix $A \in \mathcal{M}$ is $\approx$-equivalent to $A \otimes \mathbf{J}_\alpha$. -/
theorem matrixJEquiv_liftMatJ (A : CrossDimMat) (α : ℕ+) :
    MatrixJEquiv A (liftMatJ A α) :=
  ⟨α, 1, (liftMatJ_one (liftMatJ A α)).symm⟩

/-- Setoid on `CrossDimMat` induced by `MatrixJEquiv` (`Manuscript.tex:180-183`). -/
@[expose]
def matrixJSetoid : Setoid CrossDimMat where
  r := MatrixJEquiv
  iseqv := ⟨matrixJEquiv_refl, matrixJEquiv_symm, matrixJEquiv_trans⟩

/-- Equivalence class $\hat{A} = \{B \in \mathcal{M} \mid B \approx A\}$
(`Manuscript.tex:176-179`). -/
def hatClass (A : CrossDimMat) : Set CrossDimMat :=
  {B : CrossDimMat | MatrixJEquiv B A}

/-- Membership in `hatClass A`. -/
@[simp, grind =]
theorem mem_hatClass_iff (A B : CrossDimMat) :
    B ∈ hatClass A ↔ MatrixJEquiv B A := Iff.rfl

/-- Matrix quotient space $\Xi := \mathcal{M} / {\approx}$ (`Manuscript.tex:180-183`). -/
@[expose]
def MatrixQuotient : Type := Quotient matrixJSetoid

/-- Canonical projection $A \mapsto \hat{A}$ from $\mathcal{M}$ to
$\Xi = \mathcal{M} / {\approx}$. -/
@[expose]
def MatrixQuotient.mk (A : CrossDimMat) : MatrixQuotient :=
  Quotient.mk matrixJSetoid A

/-- Equality in `MatrixQuotient` characterizes `MatrixJEquiv`. -/
@[simp, grind =]
theorem MatrixQuotient.mk_eq_mk {A B : CrossDimMat} :
    MatrixQuotient.mk A = MatrixQuotient.mk B ↔ MatrixJEquiv A B := Quotient.eq'

/-- In $\Xi$, $\widehat{A \otimes \mathbf{J}_\alpha} = \hat{A}$. -/
@[simp]
theorem MatrixQuotient.mk_liftMatJ (A : CrossDimMat) (α : ℕ+) :
    MatrixQuotient.mk (liftMatJ A α) = MatrixQuotient.mk A :=
  MatrixQuotient.mk_eq_mk.mpr (matrixJEquiv_symm (matrixJEquiv_liftMatJ A α))

/-- Embedding of an $m \times n$ matrix into $\Xi$. -/
@[expose]
def embedMat (m n : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ) : MatrixQuotient :=
  MatrixQuotient.mk ⟨m, n, A⟩

/-! ### 5. Definition 4: Second semi-tensor product $A \circ B$ and product on $\Xi$ -/

/-- Positive least common multiple of two positive naturals $m, n \in \mathbb{N}^+$. -/
@[expose]
def pnatLcm (m n : ℕ+) : ℕ+ :=
  ⟨Nat.lcm m n, Nat.lcm_pos m.pos n.pos⟩

/-- Left multiplier $\mathrm{lcm}(m, n) / m \in \mathbb{N}^+$. -/
@[expose]
def pnatLcmDivLeft (m n : ℕ+) : ℕ+ :=
  ⟨Nat.lcm m n / m,
    Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos m.pos n.pos) (Nat.dvd_lcm_left m n)) m.pos⟩

/-- Right multiplier $\mathrm{lcm}(m, n) / n \in \mathbb{N}^+$. -/
@[expose]
def pnatLcmDivRight (m n : ℕ+) : ℕ+ :=
  ⟨Nat.lcm m n / n,
    Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos m.pos n.pos) (Nat.dvd_lcm_right m n)) n.pos⟩

@[simp]
theorem pnat_mul_lcmDivLeft (m n : ℕ+) :
    (m : ℕ) * (pnatLcmDivLeft m n : ℕ) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_left m n)

@[simp]
theorem pnat_mul_lcmDivRight (m n : ℕ+) :
    (n : ℕ) * (pnatLcmDivRight m n : ℕ) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_right m n)

/-- **Definition 4(1)** (`\label{secondSTP}`, `Manuscript.tex:186-191`):
Second semi-tensor product $A \circ B := (A \otimes \mathbf{J}_{t/n})(B \otimes \mathbf{J}_{t/p})$
for $A \in \mathcal{M}_{m \times n}$ and $B \in \mathcal{M}_{p \times q}$ with
$t = \mathrm{lcm}(n, p)$. -/
@[expose]
noncomputable def secondSemiTensor {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (m * (Nat.lcm n p / n))) (Fin (q * (Nat.lcm n p / p))) ℝ :=
  kroneckerReindex A (avgMatrix (Nat.lcm n p / n)) *
    (kroneckerReindex B (avgMatrix (Nat.lcm n p / p))).submatrix
      (finCongr (by
        by_cases hn : n = 0; · subst hn; simp
        by_cases hp : p = 0; · subst hp; simp
        rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n p),
          Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)]))
      id

/-- Definitional expansion of `secondSemiTensor`. -/
theorem secondSemiTensor_def {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) :
    secondSemiTensor A B =
      kroneckerReindex A (avgMatrix (Nat.lcm n p / n)) *
        (kroneckerReindex B (avgMatrix (Nat.lcm n p / p))).submatrix
          (finCongr (by
            by_cases hn : n = 0; · subst hn; simp
            by_cases hp : p = 0; · subst hp; simp
            rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left n p),
              Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)]))
          id := by rfl

/-- Second semi-tensor product $A \circ B$ packaged on `CrossDimMat`. -/
@[expose]
noncomputable def crossDimMatCircle (A B : CrossDimMat) : CrossDimMat where
  rows := A.rows * pnatLcmDivLeft A.cols B.rows
  cols := B.cols * pnatLcmDivRight A.cols B.rows
  mat := secondSemiTensor A.mat B.mat

/-- When $A$ has column dimension equal to the row dimension of $B$, $A \circ B$ reduces to the
ordinary matrix product $A B$. -/
theorem crossDimMatCircle_same_dim (m n q : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    crossDimMatCircle ⟨m, n, A⟩ ⟨n, q, B⟩ = ⟨m, q, A * B⟩ := by
  have hd : Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) = 1 := by
    rw [Nat.lcm_self, Nat.div_self n.pos]
  have hr : m * pnatLcmDivLeft n n = m := PNat.eq (by
    change (m : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = m
    rw [hd, mul_one])
  have hc : q * pnatLcmDivRight n n = q := PNat.eq (by
    change (q : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = q
    rw [hd, mul_one])
  refine crossDimMat_eq hr hc fun i j ↦ ?_
  have hs := congrFun (congrFun (secondSemiTensor_def A B) ⟨i, i.isLt⟩) ⟨j, j.isLt⟩
  change secondSemiTensor A B ⟨i, i.isLt⟩ ⟨j, j.isLt⟩ =
    (A * B) (Fin.cast (congrArg PNat.val hr) i) (Fin.cast (congrArg PNat.val hc) j)
  rw [hs, Matrix.mul_apply, Matrix.mul_apply]
  have hkn : (n : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = n := by
    rw [hd, mul_one]
  refine Fintype.sum_equiv (finCongr hkn) _ _ fun k ↦ ?_
  have h1 : (1 : ℝ) / ((Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) : ℕ) : ℝ) = 1 := by
    rw [hd, Nat.cast_one, div_one]
  rw [submatrix_apply, id_eq, kroneckerReindex_apply, kroneckerReindex_apply,
    avgMatrix_apply, avgMatrix_apply, h1, mul_one, mul_one]
  congr 1
  · congr 1
    · ext; change (i : ℕ) / _ = (i : ℕ); rw [hd, Nat.div_one]
    · ext; change (k : ℕ) / _ = (k : ℕ); generalize (k : ℕ) = kv; rw [hd, Nat.div_one]
  · congr 1
    · ext; change (k : ℕ) / _ = (k : ℕ); generalize (k : ℕ) = kv; rw [hd, Nat.div_one]
    · ext; change (j : ℕ) / _ = (j : ℕ); rw [hd, Nat.div_one]

/-- Product of two $\mathbf{J}$-lifted matrices of matching inner dimension satisfies
$(A \otimes \mathbf{J}_k)(B \otimes \mathbf{J}_k) = (A B) \otimes \mathbf{J}_k$. -/
theorem liftMatJ_mul_same_dim (m n q k : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    crossDimMatCircle (liftMatJ ⟨m, n, A⟩ k) (liftMatJ ⟨n, q, B⟩ k) =
      liftMatJ ⟨m, q, A * B⟩ k := by
  have h := crossDimMatCircle_same_dim (m * k) (n * k) (q * k)
    (kroneckerReindex A (avgMatrix k)) (kroneckerReindex B (avgMatrix k))
  refine h.trans ?_
  refine crossDimMat_eq rfl rfl fun i j ↦ ?_
  have hmul : kroneckerReindex A (avgMatrix k) * kroneckerReindex B (avgMatrix k) =
      kroneckerReindex (A * B) (avgMatrix k) := by
    rw [← kroneckerReindex_mul, avgMatrix_mul_avgMatrix k.pos]
  exact congrFun (congrFun hmul i) j

/-- For any common multiple $n \alpha = p \beta$ of $A.\mathrm{cols}$ and $B.\mathrm{rows}$, the
matrix product of `liftMatJ A α` and `liftMatJ B β` is a $\mathbf{J}$-lift of
`crossDimMatCircle A B`. -/
theorem crossDimMatCircle_liftMatJ_of_mul_eq (A B : CrossDimMat) (α β : ℕ+)
    (h : (A.cols : ℕ) * α = (B.rows : ℕ) * β) :
    ∃ k : ℕ+,
      crossDimMatCircle (liftMatJ A α) (liftMatJ B β) =
        liftMatJ (crossDimMatCircle A B) k := by
  let t : ℕ := Nat.lcm A.cols B.rows
  have ht_pos : 0 < t := Nat.lcm_pos A.cols.pos B.rows.pos
  let T : ℕ := (A.cols : ℕ) * α
  have hT_pos : 0 < T := Nat.mul_pos A.cols.pos α.pos
  have hdvdA : (A.cols : ℕ) ∣ T := dvd_mul_right _ _
  have hdvdB : (B.rows : ℕ) ∣ T := ⟨β, h⟩
  have htdvd : t ∣ T := Nat.lcm_dvd hdvdA hdvdB
  let k : ℕ+ := ⟨T / t, Nat.div_pos (Nat.le_of_dvd hT_pos htdvd) ht_pos⟩
  have htk : t * k = T := Nat.mul_div_cancel' htdvd
  have hα : pnatLcmDivLeft A.cols B.rows * k = α := PNat.eq <|
    Nat.eq_of_mul_eq_mul_left A.cols.pos <| by
      change (A.cols : ℕ) * ((t / A.cols) * (k : ℕ)) = (A.cols : ℕ) * α
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left A.cols B.rows), htk]
  have hβ : pnatLcmDivRight A.cols B.rows * k = β := PNat.eq <|
    Nat.eq_of_mul_eq_mul_left B.rows.pos <| by
      change (B.rows : ℕ) * ((t / B.rows) * (k : ℕ)) = (B.rows : ℕ) * β
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_right A.cols B.rows), htk, ← h]
  refine ⟨k, ?_⟩
  rw [← hα, ← hβ, ← liftMatJ_liftMatJ, ← liftMatJ_liftMatJ]
  set A₀ := liftMatJ A (pnatLcmDivLeft A.cols B.rows)
  set B₀ := liftMatJ B (pnatLcmDivRight A.cols B.rows)
  have hcols : A₀.cols = B₀.rows := PNat.eq <| by
    change (A.cols : ℕ) * (pnatLcmDivLeft A.cols B.rows : ℕ) =
      (B.rows : ℕ) * (pnatLcmDivRight A.cols B.rows : ℕ)
    rw [pnat_mul_lcmDivLeft, pnat_mul_lcmDivRight]
  have hAB : crossDimMatCircle A B = ⟨A₀.rows, B₀.cols,
      A₀.mat * B₀.mat.submatrix (finCongr (congrArg PNat.val hcols)) id⟩ := rfl
  rw [hAB]
  rcases A₀ with ⟨rA, cA, mA⟩
  rcases B₀ with ⟨rB, cB, mB⟩
  dsimp at hcols ⊢
  subst hcols
  exact liftMatJ_mul_same_dim rA cA cB k mA mB

/-- Left and right invariance of `crossDimMatCircle` up to `MatrixJEquiv` under `liftMatJ`. -/
theorem matrixJEquiv_crossDimMatCircle_liftMatJ (A B : CrossDimMat) (α β : ℕ+) :
    MatrixJEquiv (crossDimMatCircle (liftMatJ A α) (liftMatJ B β))
      (crossDimMatCircle A B) := by
  let a := pnatLcmDivLeft (liftMatJ A α).cols (liftMatJ B β).rows
  let b := pnatLcmDivRight (liftMatJ A α).cols (liftMatJ B β).rows
  have hmul : (A.cols : ℕ) * (α * a : ℕ+) = (B.rows : ℕ) * (β * b : ℕ+) := by
    change (A.cols : ℕ) * ((α : ℕ) * (a : ℕ)) = (B.rows : ℕ) * ((β : ℕ) * (b : ℕ))
    rw [← mul_assoc, ← mul_assoc]
    exact (pnat_mul_lcmDivLeft (liftMatJ A α).cols (liftMatJ B β).rows).trans
      (pnat_mul_lcmDivRight (liftMatJ A α).cols (liftMatJ B β).rows).symm
  obtain ⟨k₁, hk₁⟩ := crossDimMatCircle_liftMatJ_of_mul_eq (liftMatJ A α) (liftMatJ B β) a b
    ((pnat_mul_lcmDivLeft (liftMatJ A α).cols (liftMatJ B β).rows).trans
      (pnat_mul_lcmDivRight (liftMatJ A α).cols (liftMatJ B β).rows).symm)
  obtain ⟨k₂, hk₂⟩ := crossDimMatCircle_liftMatJ_of_mul_eq A B (α * a) (β * b) hmul
  rw [← liftMatJ_liftMatJ, ← liftMatJ_liftMatJ] at hk₂
  exact ⟨k₁, k₂, hk₁.symm.trans hk₂⟩

/-- Congruence of `crossDimMatCircle` under `MatrixJEquiv`. -/
theorem matrixJEquiv_crossDimMatCircle_congr {A₁ A₂ B₁ B₂ : CrossDimMat}
    (hA : MatrixJEquiv A₁ A₂) (hB : MatrixJEquiv B₁ B₂) :
    MatrixJEquiv (crossDimMatCircle A₁ B₁) (crossDimMatCircle A₂ B₂) := by
  rcases hA with ⟨α₁, α₂, hAeq⟩
  rcases hB with ⟨β₁, β₂, hBeq⟩
  have h1 := matrixJEquiv_symm (matrixJEquiv_crossDimMatCircle_liftMatJ A₁ B₁ α₁ β₁)
  have h2 := matrixJEquiv_crossDimMatCircle_liftMatJ A₂ B₂ α₂ β₂
  rw [← hAeq, ← hBeq] at h2
  exact matrixJEquiv_trans h1 h2

/-- **Definition 4(2)** (`\label{secondSTP}`, `Manuscript.tex:192-195`):
Product $\hat{A} \circ \hat{B} := \widehat{A \circ B}$ on the quotient space $\Xi$. -/
@[expose]
noncomputable def matrixQuotientCircle : MatrixQuotient → MatrixQuotient → MatrixQuotient :=
  Quotient.lift₂ (fun A B ↦ MatrixQuotient.mk (crossDimMatCircle A B))
    fun _ _ _ _ hA hB ↦ MatrixQuotient.mk_eq_mk.mpr (matrixJEquiv_crossDimMatCircle_congr hA hB)

/-- Evaluation of `matrixQuotientCircle` on representatives. -/
@[simp, grind =]
theorem matrixQuotientCircle_mk (A B : CrossDimMat) :
    matrixQuotientCircle (MatrixQuotient.mk A) (MatrixQuotient.mk B) =
      MatrixQuotient.mk (crossDimMatCircle A B) := by rfl

/-- On matching inner dimensions, `matrixQuotientCircle` agrees with ordinary matrix
multiplication: $\hat{A} \circ \hat{B} = \widehat{A B}$. -/
@[simp]
theorem matrixQuotientCircle_embedMat_same_dim (m n q : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    matrixQuotientCircle (embedMat m n A) (embedMat n q B) = embedMat m q (A * B) := by
  dsimp [embedMat]
  rw [matrixQuotientCircle_mk, crossDimMatCircle_same_dim]

/-- Iterated product $\hat{A}^j$ anchored at $\widehat{I_r}$ for $A \in \mathbb{R}^{r \times r}$
satisfies $\hat{A}^j = \widehat{A^j}$ for all $j \in \mathbb{N}$ (`Manuscript.tex:305, 320`). -/
@[expose]
noncomputable def matrixQuotientPowAt (r : ℕ+) (Ahat : MatrixQuotient) : ℕ → MatrixQuotient
  | 0 => embedMat r r 1
  | j + 1 => matrixQuotientCircle (matrixQuotientPowAt r Ahat j) Ahat

/-- **Lemma 1 power identity** (`Manuscript.tex:320`):
For $A \in \mathbb{R}^{r \times r}$, $\hat{A}^j = \widehat{A^j}$ in $\Xi$ for all
$j \in \mathbb{N}$. -/
@[simp]
theorem matrixQuotientPowAt_embedMat (r : ℕ+) (A : Matrix (Fin r) (Fin r) ℝ) (j : ℕ) :
    matrixQuotientPowAt r (embedMat r r A) j = embedMat r r (A ^ j) := by
  induction j with
  | zero => simp [matrixQuotientPowAt]
  | succ j ih =>
    rw [matrixQuotientPowAt, ih, matrixQuotientCircle_embedMat_same_dim, pow_succ]

end Papers.arxiv_2303_00432
