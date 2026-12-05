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

public import Papers.arxiv_2303_00432.QuotientSpaces
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quotient Matrix-Vector Actions, Projecting Systems, and Transient Realization

Formalizes Section 2.1, Part 2 (Definitions 5–8) and Section 2.2 (Definition 9) of Naqi Fan and
Lijun Zhang, *Realization of the transient dynamics of dimension-varying control systems*
(`arXiv:2303.00432`).

## Main declarations

* Definition 5 (`\label{defi-mvec-equi}`, `Manuscript.tex:199-208`):
  `Papers.«arxiv-2303.00432».liftMatOnes`, `Papers.«arxiv-2303.00432».MatrixVecEquiv`,
  `Papers.«arxiv-2303.00432».matrixVecSetoid`, `Papers.«arxiv-2303.00432».barClassMat`,
  `Papers.«arxiv-2303.00432».MatrixVecQuotient`, `Papers.«arxiv-2303.00432».embedMatVec`.
* Definition 6 (`Manuscript.tex:209-215`):
  `Papers.«arxiv-2303.00432».crossDimActVec`, `Papers.«arxiv-2303.00432».matrixQuotientAct`,
  `Papers.«arxiv-2303.00432».matrixQuotientAct_embedMat_embed`.
* Definition 7 (`\label{ABcolum}`, `Manuscript.tex:218-224`):
  `Papers.«arxiv-2303.00432».crossDimActMat`, `Papers.«arxiv-2303.00432».matrixQuotientActMat`,
  `Papers.«arxiv-2303.00432».matrixQuotientActMat_powAt_embedMatVec`.
* Definition 8 (`\label{D1}`, `Manuscript.tex:227-249`):
  `Papers.«arxiv-2303.00432».embedCLM`, `Papers.«arxiv-2303.00432».embedSubCLM`,
  `Papers.«arxiv-2303.00432».sysTrajectory`, `Papers.«arxiv-2303.00432».projectingTrajectory`,
  `Papers.«arxiv-2303.00432».hasDerivAt_sysTrajectory`,
  `Papers.«arxiv-2303.00432».hasDerivAt_projectingTrajectory`,
  `Papers.«arxiv-2303.00432».IsLiftingOf`, `Papers.«arxiv-2303.00432».LiftingEquiv`,
  `Papers.«arxiv-2303.00432».projectingTrajectory_eq_of_liftingEquiv`.
* Definition 9 (`\label{defin-realization-cite}`, `Manuscript.tex:262-264`):
  `Papers.«arxiv-2303.00432».IsQuotientSteerable`,
  `Papers.«arxiv-2303.00432».IsTransientRealizableOnQuotient`.
-/

public section

namespace Papers.arxiv_2303_00432

open Matrix CrossDimensional MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Definition 5: Matrix vector-equivalence $\leftrightarrow$ and $\bar{B}$ -/

/-- Typed $\mathbf{J}$-lift $A \otimes \mathbf{J}_k \in \mathbb{R}^{(mk) \times (nk)}$ indexed
by `Fin (m * k : ℕ+)`. -/
@[expose]
noncomputable def matLiftJ {m n : ℕ+} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ+) :
    Matrix (Fin (m * k : ℕ+)) (Fin (n * k : ℕ+)) ℝ :=
  kroneckerReindex A (avgMatrix k)

/-- Typed $\mathbf{1}$-lift $B \otimes \mathbf{1}_k \in \mathbb{R}^{(rk) \times s}$ indexed
by `Fin (r * k : ℕ+)`. -/
@[expose]
def matLiftOnes {r s : ℕ+} (B : Matrix (Fin r) (Fin s) ℝ) (k : ℕ+) :
    Matrix (Fin (r * k : ℕ+)) (Fin s) ℝ :=
  Matrix.of fun i j ↦ B ⟨(i : ℕ) / k, (Nat.div_lt_iff_lt_mul k.pos).mpr i.isLt⟩ j

/-- Typed $\mathbf{1}$-lift $x \otimes \mathbf{1}_k \in \mathbb{R}^{rk}$ indexed
by `Fin (r * k : ℕ+)`. -/
@[expose]
def vecLiftOnes {r : ℕ+} (x : Fin r → ℝ) (k : ℕ+) : Fin (r * k : ℕ+) → ℝ :=
  vecKronecker x (onesVec k)

/-- Row-wise Kronecker lifting $B \otimes \mathbf{1}_\alpha \in \mathcal{M}_{(r\alpha) \times s}$
of a mixed-dimensional matrix $B \in \mathcal{M}_{r \times s}$ (`Manuscript.tex:199-203`). -/
@[expose]
def liftMatOnes (B : CrossDimMat) (α : ℕ+) : CrossDimMat where
  rows := B.rows * α
  cols := B.cols
  mat := matLiftOnes B.mat α

/-- Row dimension of `liftMatOnes B α`. -/
@[simp, grind =]
theorem liftMatOnes_rows (B : CrossDimMat) (α : ℕ+) :
    (liftMatOnes B α).rows = B.rows * α := by rfl

/-- Column dimension of `liftMatOnes B α`. -/
@[simp, grind =]
theorem liftMatOnes_cols (B : CrossDimMat) (α : ℕ+) :
    (liftMatOnes B α).cols = B.cols := by rfl

/-- Entry evaluation of `liftMatOnes B α`. -/
@[simp, grind =]
theorem liftMatOnes_mat_apply (B : CrossDimMat) (α : ℕ+)
    (i : Fin (liftMatOnes B α).rows) (j : Fin (liftMatOnes B α).cols) :
    (liftMatOnes B α).mat i j =
      B.mat ⟨(i : ℕ) / α, (Nat.div_lt_iff_lt_mul α.pos).mpr i.isLt⟩ j := by rfl

/-- Each column of $B \otimes \mathbf{1}_\alpha$ is the $\mathbf{1}_\alpha$-lift of the
corresponding column of $B$. -/
theorem liftMatOnes_col_eq_vecKronecker (B : CrossDimMat) (α : ℕ+) (j : Fin B.cols) :
    (fun i : Fin ((B.rows : ℕ) * α) ↦ (liftMatOnes B α).mat i j) =
      vecKronecker (fun i : Fin B.rows ↦ B.mat i j) (onesVec α) := by
  ext i
  rw [vecKronecker_apply, onesVec_apply, mul_one]
  rfl

/-- Multiplication of $B \otimes \mathbf{1}_\alpha$ by an input vector $u \in \mathbb{R}^s$
commutes with $\mathbf{1}_\alpha$-lifting: $(B \otimes \mathbf{1}_\alpha) u = (B u) \otimes
\mathbf{1}_\alpha$. -/
theorem matLiftOnes_mulVec {r s : ℕ+} (B : Matrix (Fin r) (Fin s) ℝ) (α : ℕ+)
    (u : Fin s → ℝ) :
    matLiftOnes B α *ᵥ u = vecLiftOnes (B *ᵥ u) α := by
  ext i
  change ∑ j : Fin s,
      B ⟨(i : ℕ) / α, (Nat.div_lt_iff_lt_mul α.pos).mpr i.isLt⟩ j * u j =
    vecKronecker (B *ᵥ u) (onesVec α) ⟨i, i.isLt⟩
  rw [vecKronecker_apply, onesVec_apply, mul_one]
  rfl

/-- Lifting a matrix $B$ by $\mathbf{1}_1$ is the identity on `CrossDimMat`. -/
@[simp]
theorem liftMatOnes_one (B : CrossDimMat) : liftMatOnes B 1 = B := by
  refine crossDimMat_eq (mul_one B.rows) rfl fun i j ↦ ?_
  rw [liftMatOnes_mat_apply]
  congr 1; ext
  exact Nat.div_one (i : ℕ)

/-- Iterated $\mathbf{1}$-lifting satisfies
$(B \otimes \mathbf{1}_\alpha) \otimes \mathbf{1}_\beta = B \otimes \mathbf{1}_{\alpha \beta}$. -/
theorem liftMatOnes_liftMatOnes (B : CrossDimMat) (α β : ℕ+) :
    liftMatOnes (liftMatOnes B α) β = liftMatOnes B (α * β) := by
  refine crossDimMat_eq (mul_assoc B.rows α β) rfl fun i j ↦ ?_
  change B.mat ⟨(i : ℕ) / (β : ℕ) / (α : ℕ), _⟩ j =
    B.mat ⟨(i : ℕ) / ((α * β : ℕ+) : ℕ), _⟩ j
  congr 1; ext
  change (i : ℕ) / (β : ℕ) / (α : ℕ) = (i : ℕ) / ((α : ℕ) * (β : ℕ))
  rw [Nat.div_div_eq_div_mul, mul_comm (β : ℕ) (α : ℕ)]

/-- Action of $A \otimes \mathbf{J}_k$ on $B \otimes \mathbf{1}_k$ equals
$(A B) \otimes \mathbf{1}_k$ for matching inner dimension $n$ and $k \in \mathbb{N}^+$. -/
theorem matLiftJ_mul_matLiftOnes {m n s : ℕ+} (k : ℕ+)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin s) ℝ) :
    matLiftJ A k * matLiftOnes B k = matLiftOnes (A * B) k := by
  ext i j
  have hcol : (matLiftJ A k * matLiftOnes B k) i j =
      (kroneckerReindex A (avgMatrix k) *ᵥ
        vecKronecker (fun p : Fin n ↦ B p j) (onesVec k)) ⟨i, i.isLt⟩ := by
    change ∑ p : Fin (n * k : ℕ+), matLiftJ A k i p * matLiftOnes B k p j =
      ∑ p : Fin ((n : ℕ) * k), kroneckerReindex A (avgMatrix k) ⟨i, i.isLt⟩ p *
        vecKronecker (fun q : Fin n ↦ B q j) (onesVec k) p
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hv := vecKronecker_apply (fun q : Fin n ↦ B q j) (onesVec k) ⟨p, p.isLt⟩
    rw [onesVec_apply, mul_one] at hv
    congr 1
    exact hv.symm
  rw [hcol, kroneckerReindex_avgMatrix_mulVec_vecKronecker_onesVec k.pos,
    vecKronecker_apply, onesVec_apply, mul_one]
  rfl

/-- **Definition 5** (`\label{defi-mvec-equi}`, `Manuscript.tex:199-208`):
Two matrices $B, D \in \mathcal{M}$ are vector-equivalent ($B \leftrightarrow D$) if there exist
$\alpha, \beta \in \mathbb{N}^+$ such that $B \otimes \mathbf{1}_\alpha = D \otimes
\mathbf{1}_\beta$. -/
def MatrixVecEquiv (B D : CrossDimMat) : Prop :=
  ∃ α β : ℕ+, liftMatOnes B α = liftMatOnes D β

/-- Unfolding lemma for `MatrixVecEquiv`. -/
theorem matrixVecEquiv_def (B D : CrossDimMat) :
    MatrixVecEquiv B D = (∃ α β : ℕ+, liftMatOnes B α = liftMatOnes D β) := by rfl

/-- Vector-equivalent matrices have the same number of columns. -/
theorem matrixVecEquiv_cols_eq {B D : CrossDimMat} (h : MatrixVecEquiv B D) :
    B.cols = D.cols := by
  rcases h with ⟨α, β, hBD⟩
  have hc := congrArg CrossDimMat.cols hBD
  simpa using hc

/-- Reflexivity of `MatrixVecEquiv`. -/
theorem matrixVecEquiv_refl (B : CrossDimMat) : MatrixVecEquiv B B :=
  ⟨1, 1, rfl⟩

/-- Symmetry of `MatrixVecEquiv`. -/
theorem matrixVecEquiv_symm {B D : CrossDimMat} (h : MatrixVecEquiv B D) :
    MatrixVecEquiv D B := by
  rcases h with ⟨α, β, hBD⟩
  exact ⟨β, α, hBD.symm⟩

/-- Transitivity of `MatrixVecEquiv`. -/
theorem matrixVecEquiv_trans {B C D : CrossDimMat} (hBC : MatrixVecEquiv B C)
    (hCD : MatrixVecEquiv C D) : MatrixVecEquiv B D := by
  rcases hBC with ⟨α, β, h1⟩
  rcases hCD with ⟨γ, δ, h2⟩
  refine ⟨α * γ, δ * β, ?_⟩
  rw [← liftMatOnes_liftMatOnes, h1, liftMatOnes_liftMatOnes, mul_comm β γ,
    ← liftMatOnes_liftMatOnes, h2, liftMatOnes_liftMatOnes]

/-- Every matrix $B \in \mathcal{M}$ is vector-equivalent to $B \otimes \mathbf{1}_\alpha$. -/
theorem matrixVecEquiv_liftMatOnes (B : CrossDimMat) (α : ℕ+) :
    MatrixVecEquiv B (liftMatOnes B α) :=
  ⟨α, 1, (liftMatOnes_one (liftMatOnes B α)).symm⟩

/-- Setoid on `CrossDimMat` induced by `MatrixVecEquiv`. -/
@[expose]
def matrixVecSetoid : Setoid CrossDimMat where
  r := MatrixVecEquiv
  iseqv := ⟨matrixVecEquiv_refl, matrixVecEquiv_symm, matrixVecEquiv_trans⟩

/-- Vector-equivalence class $\bar{B} = \{D \in \mathcal{M} \mid D \leftrightarrow B\}$
(`Manuscript.tex:204-207`). -/
def barClassMat (B : CrossDimMat) : Set CrossDimMat :=
  {D : CrossDimMat | MatrixVecEquiv D B}

/-- Membership in `barClassMat B`. -/
@[simp, grind =]
theorem mem_barClassMat_iff (B D : CrossDimMat) :
    D ∈ barClassMat B ↔ MatrixVecEquiv D B := Iff.rfl

/-- Quotient space of matrices under vector equivalence $\mathcal{M} / {\leftrightarrow}$. -/
@[expose]
def MatrixVecQuotient : Type := Quotient matrixVecSetoid

/-- Canonical projection $B \mapsto \bar{B}$ from $\mathcal{M}$ to `MatrixVecQuotient`. -/
@[expose]
def MatrixVecQuotient.mk (B : CrossDimMat) : MatrixVecQuotient :=
  Quotient.mk matrixVecSetoid B

/-- Equality in `MatrixVecQuotient` characterizes `MatrixVecEquiv`. -/
@[simp, grind =]
theorem MatrixVecQuotient.mk_eq_mk {B D : CrossDimMat} :
    MatrixVecQuotient.mk B = MatrixVecQuotient.mk D ↔ MatrixVecEquiv B D := Quotient.eq'

/-- In `MatrixVecQuotient`, $\overline{B \otimes \mathbf{1}_\alpha} = \bar{B}$. -/
@[simp]
theorem MatrixVecQuotient.mk_liftMatOnes (B : CrossDimMat) (α : ℕ+) :
    MatrixVecQuotient.mk (liftMatOnes B α) = MatrixVecQuotient.mk B :=
  MatrixVecQuotient.mk_eq_mk.mpr (matrixVecEquiv_symm (matrixVecEquiv_liftMatOnes B α))

/-- Embedding of an $r \times s$ matrix into `MatrixVecQuotient`. -/
@[expose]
def embedMatVec (r s : ℕ+) (B : Matrix (Fin r) (Fin s) ℝ) : MatrixVecQuotient :=
  MatrixVecQuotient.mk ⟨r, s, B⟩

/-- Column count of a vector-equivalence class $\bar{B} \in \mathcal{M}/{\leftrightarrow}$. -/
def MatrixVecQuotient.cols : MatrixVecQuotient → ℕ+ :=
  Quotient.lift CrossDimMat.cols fun _ _ h ↦ matrixVecEquiv_cols_eq h

@[simp]
theorem MatrixVecQuotient.cols_mk (B : CrossDimMat) :
    (MatrixVecQuotient.mk B).cols = B.cols := by rfl

/-- Vector-equivalent matrices produce the same embedded vector $\overline{B u} \in \Omega$
for every input vector $u$. -/
theorem embed_mulVec_of_matrixVecEquiv {r₁ r₂ s : ℕ+}
    {B₁ : Matrix (Fin r₁) (Fin s) ℝ} {B₂ : Matrix (Fin r₂) (Fin s) ℝ}
    (h : MatrixVecEquiv ⟨r₁, s, B₁⟩ ⟨r₂, s, B₂⟩) (u : Fin s → ℝ) :
    embed r₁ (B₁ *ᵥ u) = embed r₂ (B₂ *ᵥ u) := by
  rcases h with ⟨α, β, hBD⟩
  have hdim : (r₁ : ℕ) * α = (r₂ : ℕ) * β :=
    congrArg (fun M : CrossDimMat ↦ (M.rows : ℕ)) hBD
  rw [embed_def, embed_def, ← mk_liftVecOnes ⟨r₁, B₁ *ᵥ u⟩ α,
    ← mk_liftVecOnes ⟨r₂, B₂ *ᵥ u⟩ β]
  congr 1
  refine crossDimVec_eq (PNat.eq hdim) fun i ↦ ?_
  have hv1 := congrFun (matLiftOnes_mulVec B₁ α u) i
  have hv2 := congrFun (matLiftOnes_mulVec B₂ β u) (Fin.cast hdim i)
  change vecLiftOnes (B₁ *ᵥ u) α i = vecLiftOnes (B₂ *ᵥ u) β (Fin.cast hdim i)
  rw [← hv1, ← hv2]
  change ∑ j : Fin s, (liftMatOnes ⟨r₁, s, B₁⟩ α).mat i j * u j =
    ∑ j : Fin s, (liftMatOnes ⟨r₂, s, B₂⟩ β).mat (Fin.cast hdim i) j * u j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := crossDimMat_mat_apply_of_eq hBD hdim rfl i j
  exact congrArg (· * u j) hij

/-! ### 2. Definition 6: Action $A \vec{\circ} x$ and $\hat{A} \vec{\circ} \bar{x}$ -/

/-- **Definition 6(1)** (`Manuscript.tex:209-213`):
Matrix-vector product $A \vec{\circ} x := (A \otimes \mathbf{J}_{t/n})(x \otimes \mathbf{1}_{t/r})$
for $A \in \mathcal{M}_{m \times n}$ and $x \in \mathcal{V}_r$ with $t = \mathrm{lcm}(n, r)$. -/
@[expose]
noncomputable def crossDimActVec (A : CrossDimMat) (x : CrossDimVec) : CrossDimVec where
  dim := A.rows * pnatLcmDivLeft A.cols x.dim
  vec :=
    (liftMatJ A (pnatLcmDivLeft A.cols x.dim)).mat *ᵥ
      (fun k ↦ (liftVecOnes x (pnatLcmDivRight A.cols x.dim)).vec
        (Fin.cast (by
          change (A.cols : ℕ) * (pnatLcmDivLeft A.cols x.dim : ℕ) =
            (x.dim : ℕ) * (pnatLcmDivRight A.cols x.dim : ℕ)
          rw [pnat_mul_lcmDivLeft, pnat_mul_lcmDivRight]) k))

/-- When $A.\mathrm{cols} = x.\mathrm{dim}$, $A \vec{\circ} x$ reduces to the ordinary
matrix-vector product $A x$. -/
theorem crossDimActVec_same_dim (m n : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    crossDimActVec ⟨m, n, A⟩ ⟨n, x⟩ = ⟨m, A *ᵥ x⟩ := by
  have hd : Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) = 1 := by
    rw [Nat.lcm_self, Nat.div_self n.pos]
  have hr : m * pnatLcmDivLeft n n = m := PNat.eq (by
    change (m : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = m
    rw [hd, mul_one])
  have hkn : (n : ℕ) * (pnatLcmDivLeft n n : ℕ) = n := by
    change (n : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = n
    rw [hd, mul_one]
  refine crossDimVec_eq hr fun i ↦ ?_
  change ∑ k : Fin (n * pnatLcmDivLeft n n),
      (liftMatJ ⟨m, n, A⟩ (pnatLcmDivLeft n n)).mat i k *
        (liftVecOnes ⟨n, x⟩ (pnatLcmDivRight n n)).vec _ =
    ∑ k : Fin n, A (Fin.cast (congrArg PNat.val hr) i) k * x k
  refine Fintype.sum_equiv (finCongr hkn) _ _ fun k ↦ ?_
  have hA := liftMatJ_mat_apply ⟨m, n, A⟩ (pnatLcmDivLeft n n) ⟨i, i.isLt⟩ ⟨k, k.isLt⟩
  have hx := liftVecOnes_vec_apply ⟨n, x⟩ (pnatLcmDivRight n n) ⟨k, by
    change (k : ℕ) < (n : ℕ) * (pnatLcmDivRight n n : ℕ)
    rw [pnat_mul_lcmDivRight, ← pnat_mul_lcmDivLeft n n]; exact k.isLt⟩
  change (liftMatJ ⟨m, n, A⟩ (pnatLcmDivLeft n n)).mat ⟨i, i.isLt⟩ ⟨k, k.isLt⟩ *
      (liftVecOnes ⟨n, x⟩ (pnatLcmDivRight n n)).vec ⟨k, _⟩ = _
  rw [hA, hx]
  have h1 : (1 : ℝ) / ((pnatLcmDivLeft n n : ℕ+) : ℕ) = 1 := by
    change (1 : ℝ) / ((Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) : ℕ) : ℝ) = 1
    rw [hd, Nat.cast_one, div_one]
  rw [h1, mul_one]
  congr 1
  · congr 1
    · ext; change (i : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = (i : ℕ); rw [hd, Nat.div_one]
    · ext; change (k : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = (k : ℕ)
      generalize (k : ℕ) = kv; rw [hd, Nat.div_one]
  · congr 1; ext
    change (k : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = (k : ℕ)
    generalize (k : ℕ) = kv; rw [hd, Nat.div_one]

/-- On matching inner dimensions, $(A \otimes \mathbf{J}_k) \vec{\circ} (x \otimes \mathbf{1}_k) =
(A x) \otimes \mathbf{1}_k$. -/
theorem crossDimActVec_lift_same_dim (m n k : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    crossDimActVec (liftMatJ ⟨m, n, A⟩ k) (liftVecOnes ⟨n, x⟩ k) =
      liftVecOnes ⟨m, A *ᵥ x⟩ k := by
  have h := crossDimActVec_same_dim (m * k) (n * k)
    (kroneckerReindex A (avgMatrix k)) (vecKronecker x (onesVec k))
  refine h.trans ?_
  refine crossDimVec_eq rfl fun i ↦ ?_
  have hv := kroneckerReindex_avgMatrix_mulVec_vecKronecker_onesVec k.pos A x
  exact congrFun hv i

/-- For any common multiple $n \alpha = r \beta$ of $A.\mathrm{cols}$ and $x.\mathrm{dim}$,
`(liftMatJ A α) ⬝ (liftVecOnes x β)` is a $\mathbf{1}$-lift of `crossDimActVec A x`. -/
theorem crossDimActVec_lift_of_mul_eq (A : CrossDimMat) (x : CrossDimVec) (α β : ℕ+)
    (h : (A.cols : ℕ) * α = (x.dim : ℕ) * β) :
    ∃ k : ℕ+,
      crossDimActVec (liftMatJ A α) (liftVecOnes x β) =
        liftVecOnes (crossDimActVec A x) k := by
  let t : ℕ := Nat.lcm A.cols x.dim
  have ht_pos : 0 < t := Nat.lcm_pos A.cols.pos x.dim.pos
  let T : ℕ := (A.cols : ℕ) * α
  have hT_pos : 0 < T := Nat.mul_pos A.cols.pos α.pos
  have htdvd : t ∣ T := Nat.lcm_dvd (dvd_mul_right _ _) ⟨β, h⟩
  let k : ℕ+ := ⟨T / t, Nat.div_pos (Nat.le_of_dvd hT_pos htdvd) ht_pos⟩
  have htk : t * k = T := Nat.mul_div_cancel' htdvd
  have hα : pnatLcmDivLeft A.cols x.dim * k = α := PNat.eq <|
    Nat.eq_of_mul_eq_mul_left A.cols.pos <| by
      change (A.cols : ℕ) * ((t / A.cols) * (k : ℕ)) = (A.cols : ℕ) * α
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left A.cols x.dim), htk]
  have hβ : pnatLcmDivRight A.cols x.dim * k = β := PNat.eq <|
    Nat.eq_of_mul_eq_mul_left x.dim.pos <| by
      change (x.dim : ℕ) * ((t / x.dim) * (k : ℕ)) = (x.dim : ℕ) * β
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_right A.cols x.dim), htk, ← h]
  refine ⟨k, ?_⟩
  rw [← hα, ← hβ, ← liftMatJ_liftMatJ, ← liftVecOnes_liftVecOnes]
  set A₀ := liftMatJ A (pnatLcmDivLeft A.cols x.dim)
  set x₀ := liftVecOnes x (pnatLcmDivRight A.cols x.dim)
  have hcols : A₀.cols = x₀.dim := PNat.eq <| by
    change (A.cols : ℕ) * (pnatLcmDivLeft A.cols x.dim : ℕ) =
      (x.dim : ℕ) * (pnatLcmDivRight A.cols x.dim : ℕ)
    rw [pnat_mul_lcmDivLeft, pnat_mul_lcmDivRight]
  have hAx : crossDimActVec A x =
      ⟨A₀.rows, A₀.mat *ᵥ fun j ↦ x₀.vec (Fin.cast (congrArg PNat.val hcols) j)⟩ := rfl
  rw [hAx]
  rcases A₀ with ⟨rA, cA, mA⟩
  rcases x₀ with ⟨dx, vx⟩
  dsimp at hcols ⊢
  subst hcols
  exact crossDimActVec_lift_same_dim rA cA k mA vx

/-- Lift invariance of `crossDimActVec` up to `CrossDimEquiv`. -/
theorem crossDimEquiv_crossDimActVec_lift (A : CrossDimMat) (x : CrossDimVec) (α β : ℕ+) :
    CrossDimEquiv (crossDimActVec (liftMatJ A α) (liftVecOnes x β))
      (crossDimActVec A x) := by
  let a := pnatLcmDivLeft (liftMatJ A α).cols (liftVecOnes x β).dim
  let b := pnatLcmDivRight (liftMatJ A α).cols (liftVecOnes x β).dim
  have hab : ((liftMatJ A α).cols : ℕ) * a = ((liftVecOnes x β).dim : ℕ) * b :=
    (pnat_mul_lcmDivLeft _ _).trans (pnat_mul_lcmDivRight _ _).symm
  have hmul : (A.cols : ℕ) * (α * a : ℕ+) = (x.dim : ℕ) * (β * b : ℕ+) := by
    change (A.cols : ℕ) * ((α : ℕ) * (a : ℕ)) = (x.dim : ℕ) * ((β : ℕ) * (b : ℕ))
    rw [← mul_assoc, ← mul_assoc]
    exact hab
  obtain ⟨k₁, hk₁⟩ := crossDimActVec_lift_of_mul_eq (liftMatJ A α) (liftVecOnes x β) a b hab
  obtain ⟨k₂, hk₂⟩ := crossDimActVec_lift_of_mul_eq A x (α * a) (β * b) hmul
  rw [← liftMatJ_liftMatJ, ← liftVecOnes_liftVecOnes] at hk₂
  exact (crossDimEquiv_iff_exists_liftVecOnes _ _).mpr ⟨k₁, k₂, hk₁.symm.trans hk₂⟩

/-- Congruence of `crossDimActVec` under `MatrixJEquiv` and `CrossDimEquiv`. -/
theorem crossDimEquiv_crossDimActVec_congr {A₁ A₂ : CrossDimMat} {x₁ x₂ : CrossDimVec}
    (hA : MatrixJEquiv A₁ A₂) (hx : CrossDimEquiv x₁ x₂) :
    CrossDimEquiv (crossDimActVec A₁ x₁) (crossDimActVec A₂ x₂) := by
  rw [matrixJEquiv_def] at hA
  rcases hA with ⟨α₁, α₂, hAeq⟩
  obtain ⟨β₁, β₂, hxeq⟩ := (crossDimEquiv_iff_exists_liftVecOnes x₁ x₂).mp hx
  have h1 := crossDimEquiv_symm (crossDimEquiv_crossDimActVec_lift A₁ x₁ α₁ β₁)
  have h2 := crossDimEquiv_crossDimActVec_lift A₂ x₂ α₂ β₂
  rw [← hAeq, ← hxeq] at h2
  exact crossDimEquiv_trans h1 h2

/-- **Definition 6(2)** (`Manuscript.tex:214`):
Quotient action $\hat{A} \vec{\circ} \bar{x} := \overline{A \vec{\circ} x}$ of $\Xi$ on
$\Omega$. -/
noncomputable def matrixQuotientAct : MatrixQuotient → CrossDimQuotient → CrossDimQuotient :=
  Quotient.lift₂ (fun A x ↦ CrossDimQuotient.mk (crossDimActVec A x))
    fun _ _ _ _ hA hx ↦ CrossDimQuotient.mk_eq_mk.mpr (crossDimEquiv_crossDimActVec_congr hA hx)

/-- Evaluation of `matrixQuotientAct` on representatives. -/
@[simp, grind =]
theorem matrixQuotientAct_mk (A : CrossDimMat) (x : CrossDimVec) :
    matrixQuotientAct (MatrixQuotient.mk A) (CrossDimQuotient.mk x) =
      CrossDimQuotient.mk (crossDimActVec A x) := by rfl

/-- On matching dimensions, $\hat{A} \vec{\circ} \bar{x} = \overline{A x}$. -/
@[simp]
theorem matrixQuotientAct_embedMat_embed (m n : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    matrixQuotientAct (embedMat m n A) (embed n x) = embed m (A *ᵥ x) := by
  rw [embed_def, embed_def]
  change matrixQuotientAct (MatrixQuotient.mk ⟨m, n, A⟩) (CrossDimQuotient.mk ⟨n, x⟩) =
    CrossDimQuotient.mk ⟨m, A *ᵥ x⟩
  rw [matrixQuotientAct_mk, crossDimActVec_same_dim]

/-- Associativity of the quotient action with the second semi-tensor product on matching
dimensions. -/
theorem matrixQuotientAct_circle_embed (m n q : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (x : Fin q → ℝ) :
    matrixQuotientAct (matrixQuotientCircle (embedMat m n A) (embedMat n q B)) (embed q x) =
      matrixQuotientAct (embedMat m n A) (matrixQuotientAct (embedMat n q B) (embed q x)) := by
  rw [matrixQuotientCircle_embedMat_same_dim, matrixQuotientAct_embedMat_embed,
    matrixQuotientAct_embedMat_embed, matrixQuotientAct_embedMat_embed, mulVec_mulVec]

/-! ### 3. Definition 7: Matrix-matrix action $A \vec{\circ} B$ and $\hat{A} \vec{\circ} \bar{B}$ -/

/-- **Definition 7(1)** (`\label{ABcolum}`, `Manuscript.tex:218-222`):
Product $A \vec{\circ} B := (A \otimes \mathbf{J}_{t/n})(B \otimes \mathbf{1}_{t/r})$
for $A \in \mathcal{M}_{m \times n}$ and $B \in \mathcal{M}_{r \times s}$ with
$t = \mathrm{lcm}(n, r)$. -/
@[expose]
noncomputable def crossDimActMat (A B : CrossDimMat) : CrossDimMat where
  rows := A.rows * pnatLcmDivLeft A.cols B.rows
  cols := B.cols
  mat :=
    (liftMatJ A (pnatLcmDivLeft A.cols B.rows)).mat *
      (liftMatOnes B (pnatLcmDivRight A.cols B.rows)).mat.submatrix
        (finCongr (by
          change (A.cols : ℕ) * (pnatLcmDivLeft A.cols B.rows : ℕ) =
            (B.rows : ℕ) * (pnatLcmDivRight A.cols B.rows : ℕ)
          rw [pnat_mul_lcmDivLeft, pnat_mul_lcmDivRight]))
        id

/-- On matching inner dimensions, $A \vec{\circ} B$ reduces to ordinary matrix multiplication
$A B$ (`Manuscript.tex:322-323`). -/
theorem crossDimActMat_same_dim (m n s : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) :
    crossDimActMat ⟨m, n, A⟩ ⟨n, s, B⟩ = ⟨m, s, A * B⟩ := by
  have hd : Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) = 1 := by
    rw [Nat.lcm_self, Nat.div_self n.pos]
  have hr : m * pnatLcmDivLeft n n = m := PNat.eq (by
    change (m : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = m
    rw [hd, mul_one])
  have hkn : (n : ℕ) * (pnatLcmDivLeft n n : ℕ) = n := by
    change (n : ℕ) * (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = n
    rw [hd, mul_one]
  refine crossDimMat_eq hr rfl fun i j ↦ ?_
  change ∑ k : Fin (n * pnatLcmDivLeft n n),
      (liftMatJ ⟨m, n, A⟩ (pnatLcmDivLeft n n)).mat i k *
        (liftMatOnes ⟨n, s, B⟩ (pnatLcmDivRight n n)).mat _ j =
    ∑ k : Fin n, A (Fin.cast (congrArg PNat.val hr) i) k * B k j
  refine Fintype.sum_equiv (finCongr hkn) _ _ fun k ↦ ?_
  have hA := liftMatJ_mat_apply ⟨m, n, A⟩ (pnatLcmDivLeft n n) ⟨i, i.isLt⟩ ⟨k, k.isLt⟩
  have hB := liftMatOnes_mat_apply ⟨n, s, B⟩ (pnatLcmDivRight n n) ⟨k, by
    change (k : ℕ) < (n : ℕ) * (pnatLcmDivRight n n : ℕ)
    rw [pnat_mul_lcmDivRight, ← pnat_mul_lcmDivLeft n n]; exact k.isLt⟩ j
  change (liftMatJ ⟨m, n, A⟩ (pnatLcmDivLeft n n)).mat ⟨i, i.isLt⟩ ⟨k, k.isLt⟩ *
      (liftMatOnes ⟨n, s, B⟩ (pnatLcmDivRight n n)).mat ⟨k, _⟩ j = _
  rw [hA, hB]
  have h1 : (1 : ℝ) / ((pnatLcmDivLeft n n : ℕ+) : ℕ) = 1 := by
    change (1 : ℝ) / ((Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ) : ℕ) : ℝ) = 1
    rw [hd, Nat.cast_one, div_one]
  rw [h1, mul_one]
  congr 1
  · congr 1
    · ext; change (i : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = (i : ℕ); rw [hd, Nat.div_one]
    · ext; change (k : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = (k : ℕ)
      generalize (k : ℕ) = kv; rw [hd, Nat.div_one]
  · congr 1; ext
    change (k : ℕ) / (Nat.lcm (n : ℕ) (n : ℕ) / (n : ℕ)) = (k : ℕ)
    generalize (k : ℕ) = kv; rw [hd, Nat.div_one]

/-- On matching inner dimensions, $(A \otimes \mathbf{J}_k) \vec{\circ} (B \otimes \mathbf{1}_k)
= (A B) \otimes \mathbf{1}_k$. -/
theorem crossDimActMat_lift_same_dim (m n s k : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) :
    crossDimActMat (liftMatJ ⟨m, n, A⟩ k) (liftMatOnes ⟨n, s, B⟩ k) =
      liftMatOnes ⟨m, s, A * B⟩ k := by
  have h := crossDimActMat_same_dim (m * k) (n * k) s (matLiftJ A k) (matLiftOnes B k)
  refine h.trans ?_
  refine crossDimMat_eq rfl rfl fun i j ↦ ?_
  exact congrFun (congrFun (matLiftJ_mul_matLiftOnes k A B) i) j

/-- For any common multiple $n \alpha = r \beta$ of $A.\mathrm{cols}$ and $B.\mathrm{rows}$,
`crossDimActMat (liftMatJ A α) (liftMatOnes B β)` is a $\mathbf{1}$-lift of
`crossDimActMat A B`. -/
theorem crossDimActMat_lift_of_mul_eq (A B : CrossDimMat) (α β : ℕ+)
    (h : (A.cols : ℕ) * α = (B.rows : ℕ) * β) :
    ∃ k : ℕ+,
      crossDimActMat (liftMatJ A α) (liftMatOnes B β) =
        liftMatOnes (crossDimActMat A B) k := by
  let t : ℕ := Nat.lcm A.cols B.rows
  have ht_pos : 0 < t := Nat.lcm_pos A.cols.pos B.rows.pos
  let T : ℕ := (A.cols : ℕ) * α
  have hT_pos : 0 < T := Nat.mul_pos A.cols.pos α.pos
  have htdvd : t ∣ T := Nat.lcm_dvd (dvd_mul_right _ _) ⟨β, h⟩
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
  rw [← hα, ← hβ, ← liftMatJ_liftMatJ, ← liftMatOnes_liftMatOnes]
  set A₀ := liftMatJ A (pnatLcmDivLeft A.cols B.rows)
  set B₀ := liftMatOnes B (pnatLcmDivRight A.cols B.rows)
  have hcols : A₀.cols = B₀.rows := PNat.eq <| by
    change (A.cols : ℕ) * (pnatLcmDivLeft A.cols B.rows : ℕ) =
      (B.rows : ℕ) * (pnatLcmDivRight A.cols B.rows : ℕ)
    rw [pnat_mul_lcmDivLeft, pnat_mul_lcmDivRight]
  have hAB : crossDimActMat A B = ⟨A₀.rows, B₀.cols,
      A₀.mat * B₀.mat.submatrix (finCongr (congrArg PNat.val hcols)) id⟩ := rfl
  rw [hAB]
  rcases A₀ with ⟨rA, cA, mA⟩
  rcases B₀ with ⟨rB, cB, mB⟩
  dsimp at hcols ⊢
  subst hcols
  exact crossDimActMat_lift_same_dim rA cA cB k mA mB

/-- Lift invariance of `crossDimActMat` up to `MatrixVecEquiv`. -/
theorem matrixVecEquiv_crossDimActMat_lift (A B : CrossDimMat) (α β : ℕ+) :
    MatrixVecEquiv (crossDimActMat (liftMatJ A α) (liftMatOnes B β))
      (crossDimActMat A B) := by
  let a := pnatLcmDivLeft (liftMatJ A α).cols (liftMatOnes B β).rows
  let b := pnatLcmDivRight (liftMatJ A α).cols (liftMatOnes B β).rows
  have hab : ((liftMatJ A α).cols : ℕ) * a = ((liftMatOnes B β).rows : ℕ) * b :=
    (pnat_mul_lcmDivLeft _ _).trans (pnat_mul_lcmDivRight _ _).symm
  have hmul : (A.cols : ℕ) * (α * a : ℕ+) = (B.rows : ℕ) * (β * b : ℕ+) := by
    change (A.cols : ℕ) * ((α : ℕ) * (a : ℕ)) = (B.rows : ℕ) * ((β : ℕ) * (b : ℕ))
    rw [← mul_assoc, ← mul_assoc]
    exact hab
  obtain ⟨k₁, hk₁⟩ := crossDimActMat_lift_of_mul_eq (liftMatJ A α) (liftMatOnes B β) a b hab
  obtain ⟨k₂, hk₂⟩ := crossDimActMat_lift_of_mul_eq A B (α * a) (β * b) hmul
  rw [← liftMatJ_liftMatJ, ← liftMatOnes_liftMatOnes] at hk₂
  exact ⟨k₁, k₂, hk₁.symm.trans hk₂⟩

/-- Congruence of `crossDimActMat` under `MatrixJEquiv` and `MatrixVecEquiv`. -/
theorem matrixVecEquiv_crossDimActMat_congr {A₁ A₂ B₁ B₂ : CrossDimMat}
    (hA : MatrixJEquiv A₁ A₂) (hB : MatrixVecEquiv B₁ B₂) :
    MatrixVecEquiv (crossDimActMat A₁ B₁) (crossDimActMat A₂ B₂) := by
  rw [matrixJEquiv_def] at hA
  rcases hA with ⟨α₁, α₂, hAeq⟩
  rcases hB with ⟨β₁, β₂, hBeq⟩
  have h1 := matrixVecEquiv_symm (matrixVecEquiv_crossDimActMat_lift A₁ B₁ α₁ β₁)
  have h2 := matrixVecEquiv_crossDimActMat_lift A₂ B₂ α₂ β₂
  rw [← hAeq, ← hBeq] at h2
  exact matrixVecEquiv_trans h1 h2

/-- **Definition 7(2)** (`\label{ABcolum}`, `Manuscript.tex:223`):
Action $\hat{A} \vec{\circ} \bar{B} := \overline{A \vec{\circ} B}$ on `MatrixVecQuotient`. -/
noncomputable def matrixQuotientActMat :
    MatrixQuotient → MatrixVecQuotient → MatrixVecQuotient :=
  Quotient.lift₂ (fun A B ↦ MatrixVecQuotient.mk (crossDimActMat A B))
    fun _ _ _ _ hA hB ↦
      MatrixVecQuotient.mk_eq_mk.mpr (matrixVecEquiv_crossDimActMat_congr hA hB)

/-- Evaluation of `matrixQuotientActMat` on representatives. -/
@[simp, grind =]
theorem matrixQuotientActMat_mk (A B : CrossDimMat) :
    matrixQuotientActMat (MatrixQuotient.mk A) (MatrixVecQuotient.mk B) =
      MatrixVecQuotient.mk (crossDimActMat A B) := by rfl

/-- On matching inner dimensions, $\hat{A} \vec{\circ} \bar{B} = \overline{A B}$. -/
@[simp]
theorem matrixQuotientActMat_embedMat_embedMatVec (m n s : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin s) ℝ) :
    matrixQuotientActMat (embedMat m n A) (embedMatVec n s B) = embedMatVec m s (A * B) := by
  change matrixQuotientActMat (MatrixQuotient.mk ⟨m, n, A⟩) (MatrixVecQuotient.mk ⟨n, s, B⟩) =
    MatrixVecQuotient.mk ⟨m, s, A * B⟩
  rw [matrixQuotientActMat_mk, crossDimActMat_same_dim]

/-- **Lemma 1 matrix-action identity** (`Manuscript.tex:321-323`):
For $A \in \mathbb{R}^{r \times r}$ and $B \in \mathbb{R}^{r \times s}$,
$\hat{A}^j \vec{\circ} \bar{B} = \overline{A^j B}$ for all $j \in \mathbb{N}$. -/
theorem matrixQuotientActMat_powAt_embedMatVec (r s : ℕ+) (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) (j : ℕ) :
    matrixQuotientActMat (matrixQuotientPowAt r (embedMat r r A) j) (embedMatVec r s B) =
      embedMatVec r s (A ^ j * B) := by
  rw [matrixQuotientPowAt_embedMat, matrixQuotientActMat_embedMat_embedMatVec]

/-! ### 4. Definition 8: Linear systems, projecting systems, and lifting equivalence -/

/-- Continuous linear map $\iota_n : \mathbb{R}^n \to_L \Omega$ induced by `embedLinearMap n`. -/
noncomputable def embedCLM (n : ℕ+) : (Fin n → ℝ) →L[ℝ] CrossDimQuotient :=
  LinearMap.toContinuousLinearMap (embedLinearMap n)

/-- Evaluation of `embedCLM n` agrees with `embed n`. -/
@[simp, grind =]
theorem embedCLM_apply (n : ℕ+) (x : Fin n → ℝ) : embedCLM n x = embed n x := by rfl

/-- Continuous linear map $\mathbb{R}^n \to_L \bar{\mathbb{R}}^n$ into the finite-dimensional
(hence complete) projected subspace `omegaSubmodule n`. -/
noncomputable def embedSubCLM (n : ℕ+) : (Fin n → ℝ) →L[ℝ] omegaSubmodule n :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.codRestrict (omegaSubmodule n) (embedLinearMap n)
      fun x ↦ (mem_omegaSubmodule_iff n _).mpr ⟨x, rfl⟩

/-- Underlying element of `embedSubCLM n x` in $\Omega$ is `embed n x`. -/
@[simp, grind =]
theorem embedSubCLM_val (n : ℕ+) (x : Fin n → ℝ) :
    ((embedSubCLM n x : omegaSubmodule n) : CrossDimQuotient) = embed n x := by rfl

/-- `omegaSubmodule n` is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_omegaSubmodule (n : ℕ+) :
    FiniteDimensional ℝ (omegaSubmodule n) :=
  (embedLinearEquiv n).finiteDimensional

/-- Continuous-time trajectory of the lifting linear control system
$\dot{x}(t) = A x(t) + B u(t)$ (`\eqref{lifting}`, `Manuscript.tex:229-233`)
with initial state $x(t_0) = x_0$ and control $u$. -/
noncomputable def sysTrajectory {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin r → ℝ :=
  linearVariationOfConstants A (fun s ↦ B *ᵥ u s) t₀ x₀ t

/-- Definitional expansion of `sysTrajectory`. -/
theorem sysTrajectory_def {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) :
    sysTrajectory A B t₀ x₀ u t =
      NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
        ∫ s in t₀..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s) :=
  linearVariationOfConstants_def A (fun s ↦ B *ᵥ u s) t₀ x₀ t

/-- At $t = t_0$, `sysTrajectory` equals the initial state $x_0$. -/
@[simp]
theorem sysTrajectory_self {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ) (u : ℝ → Fin m → ℝ) :
    sysTrajectory A B t₀ x₀ u t₀ = x₀ :=
  linearVariationOfConstants_self A (fun s ↦ B *ᵥ u s) t₀ x₀

/-- Projected trajectory $\bar{x}(t) \in \Omega$ of the projecting system
$\dot{\bar{x}}(t) = \hat{A} \vec{\circ} \bar{x}(t) + \bar{B} u(t)$
(`\eqref{projecting}`, `Manuscript.tex:236-240`). -/
noncomputable def projectingTrajectory {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) : CrossDimQuotient :=
  embed r (sysTrajectory A B t₀ x₀ u t)

/-- Definitional expansion of `projectingTrajectory`. -/
theorem projectingTrajectory_def {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) :
    projectingTrajectory A B t₀ x₀ u t = embed r (sysTrajectory A B t₀ x₀ u t) := by rfl

/-- Projected trajectory valued inside the finite-dimensional subspace $\bar{\mathbb{R}}^r$. -/
noncomputable def projectingTrajectorySub {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) : omegaSubmodule r :=
  embedSubCLM r (sysTrajectory A B t₀ x₀ u t)

/-- Definitional expansion of `projectingTrajectorySub`. -/
theorem projectingTrajectorySub_def {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) :
    projectingTrajectorySub A B t₀ x₀ u t =
      embedSubCLM r (sysTrajectory A B t₀ x₀ u t) := by rfl

/-- At $t = t_0$, `projectingTrajectory` equals $\bar{x}_0$. -/
@[simp]
theorem projectingTrajectory_self {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ) (u : ℝ → Fin m → ℝ) :
    projectingTrajectory A B t₀ x₀ u t₀ = embed r x₀ := by
  simp [projectingTrajectory]

private theorem continuous_exp_smul_mat {r : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private theorem continuous_exp_sub_mulVec {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) := by
  have hExp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
    (continuous_exp_smul_mat A).comp (continuous_const.sub continuous_id)
  have hBu : Continuous (fun s : ℝ ↦ B *ᵥ u s) :=
    (B.mulVecLin.continuous_of_finiteDimensional).comp hu
  refine continuous_pi fun i ↦ ?_
  change Continuous fun s : ℝ ↦ ∑ j : Fin r, NormedSpace.exp ((t - s) • A) i j * (B *ᵥ u s) j
  fun_prop

/-- Quotient variation-of-constants formula (`\eqref{a0}`, `Manuscript.tex:293-296`) in the
complete finite-dimensional projected subspace $\bar{\mathbb{R}}^r \le \Omega$. -/
theorem projectingTrajectory_eq_integral_sub {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    let _ : FiniteDimensional ℝ (omegaSubmodule r) := finiteDimensional_omegaSubmodule r
    projectingTrajectorySub A B t₀ x₀ u t =
      embedSubCLM r (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀) +
        ∫ s in t₀..t,
          embedSubCLM r (NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) := by
  let _ : FiniteDimensional ℝ (omegaSubmodule r) := finiteDimensional_omegaSubmodule r
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) volume t₀ t :=
    (continuous_exp_sub_mulVec A B hu t).intervalIntegrable t₀ t
  rw [projectingTrajectorySub, sysTrajectory_def, map_add,
    (embedSubCLM r).intervalIntegral_comp_comm hint]

/-- **Definition 8 differential equation on $\mathbb{R}^r$** (`\eqref{lifting}`,
`Manuscript.tex:229-233`): for any continuous control $u$, `sysTrajectory A B t₀ x₀ u` is
differentiable everywhere with derivative $A x(t) + B u(t)$. -/
theorem hasDerivAt_sysTrajectory {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (sysTrajectory A B t₀ x₀ u)
      (A *ᵥ sysTrajectory A B t₀ x₀ u t + B *ᵥ u t) t := by
  have hBu : Continuous (fun s : ℝ ↦ B *ᵥ u s) :=
    (B.mulVecLin.continuous_of_finiteDimensional).comp hu
  have hshift_all : ∀ a τ, sysTrajectory A B t₀ x₀ u τ =
      linearVariationOfConstants A (fun σ ↦ B *ᵥ u σ) a (sysTrajectory A B t₀ x₀ u a) τ := by
    intro a τ
    rw [sysTrajectory_def, linearVariationOfConstants_def, sysTrajectory_def]
    have hexp1 : NormedSpace.exp ((τ - a) • A) * NormedSpace.exp ((a - t₀) • A) =
        NormedSpace.exp ((τ - t₀) • A) := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul, sub_add_sub_cancel]
    have hint1 : IntervalIntegrable
        (fun σ ↦ NormedSpace.exp ((a - σ) • A) *ᵥ (B *ᵥ u σ)) volume t₀ a :=
      (continuous_exp_sub_mulVec A B hu a).intervalIntegrable t₀ a
    have hint2 : IntervalIntegrable
        (fun σ ↦ NormedSpace.exp ((τ - σ) • A) *ᵥ (B *ᵥ u σ)) volume t₀ a :=
      (continuous_exp_sub_mulVec A B hu τ).intervalIntegrable t₀ a
    have hint3 : IntervalIntegrable
        (fun σ ↦ NormedSpace.exp ((τ - σ) • A) *ᵥ (B *ᵥ u σ)) volume a τ :=
      (continuous_exp_sub_mulVec A B hu τ).intervalIntegrable a τ
    rw [mulVec_add, mulVec_mulVec, hexp1, add_assoc]
    congr 1
    let Eclm := (NormedSpace.exp ((τ - a) • A)).mulVecLin.toContinuousLinearMap
    have hlin : NormedSpace.exp ((τ - a) • A) *ᵥ
          (∫ σ in t₀..a, NormedSpace.exp ((a - σ) • A) *ᵥ (B *ᵥ u σ)) =
        ∫ σ in t₀..a, NormedSpace.exp ((τ - σ) • A) *ᵥ (B *ᵥ u σ) := by
      rw [show NormedSpace.exp ((τ - a) • A) *ᵥ
          (∫ σ in t₀..a, NormedSpace.exp ((a - σ) • A) *ᵥ (B *ᵥ u σ)) =
          Eclm (∫ σ in t₀..a, NormedSpace.exp ((a - σ) • A) *ᵥ (B *ᵥ u σ)) from rfl,
        ← Eclm.intervalIntegral_comp_comm hint1]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      change NormedSpace.exp ((τ - a) • A) *ᵥ (NormedSpace.exp ((a - σ) • A) *ᵥ (B *ᵥ u σ)) = _
      rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl A).smul_left _).smul_right _), ← add_smul, sub_add_sub_cancel]
    rw [hlin, intervalIntegral.integral_add_adjacent_intervals hint2 hint3]
  have hx_cont : Continuous (sysTrajectory A B t₀ x₀ u) := by
    rw [continuous_iff_continuousAt]
    intro s
    let a : ℝ := min t₀ s - 1
    let b : ℝ := max t₀ s + 1
    have hab : a ≤ b := by
      have h1 : min t₀ s ≤ max t₀ s := le_trans (min_le_left _ _) (le_max_left _ _)
      linarith
    have hcont_Icc : ContinuousOn (fun τ ↦ linearVariationOfConstants A (fun σ ↦ B *ᵥ u σ) a
        (sysTrajectory A B t₀ x₀ u a) τ) (Set.Icc a b) :=
      continuousOn_linearVariationOfConstants A _ hab (hBu.intervalIntegrable a b)
    have hmem : s ∈ Set.Ioo a b := by
      refine ⟨?_, ?_⟩
      · have : min t₀ s ≤ s := min_le_right t₀ s; linarith
      · have : s ≤ max t₀ s := le_max_right t₀ s; linarith
    have hcAt : ContinuousAt (fun τ ↦ linearVariationOfConstants A (fun σ ↦ B *ᵥ u σ) a
        (sysTrajectory A B t₀ x₀ u a) τ) s := hcont_Icc.continuousAt (Icc_mem_nhds hmem.1 hmem.2)
    exact hcAt.congr (Filter.Eventually.of_forall fun τ ↦ (hshift_all a τ).symm)
  let a : ℝ := min t₀ t - 1
  let b : ℝ := max t₀ t + 1
  have hab : a ≤ b := by
    have h1 : min t₀ t ≤ max t₀ t := le_trans (min_le_left _ _) (le_max_left _ _)
    linarith
  have hintEq := integralEq_linearVariationOfConstants A (sysTrajectory A B t₀ x₀ u a) hab
    (hBu.intervalIntegrable a b)
  let F : ℝ → Fin r → ℝ := fun s ↦ A *ᵥ sysTrajectory A B t₀ x₀ u s + B *ᵥ u s
  have hF_cont : Continuous F :=
    ((A.mulVecLin.continuous_of_finiteDimensional).comp hx_cont).add hBu
  have hftc : HasDerivAt (fun s ↦ sysTrajectory A B t₀ x₀ u a + ∫ σ in a..s, F σ) (F t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable a t)
      (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
    exact h1.const_add (sysTrajectory A B t₀ x₀ u a)
  have ht_mem : t ∈ Set.Ioo a b := by
    refine ⟨?_, ?_⟩
    · have : min t₀ t ≤ t := min_le_right t₀ t; linarith
    · have : t ≤ max t₀ t := le_max_right t₀ t; linarith
  have hev : (fun s ↦ sysTrajectory A B t₀ x₀ u a + ∫ σ in a..s, F σ) =ᶠ[nhds t]
      sysTrajectory A B t₀ x₀ u := by
    filter_upwards [Icc_mem_nhds ht_mem.1 ht_mem.2] with s hs
    have hI := hintEq s hs
    have hcongr : (∫ σ in a..s, F σ) = ∫ σ in a..s,
        (A *ᵥ linearVariationOfConstants A (fun σ ↦ B *ᵥ u σ) a
          (sysTrajectory A B t₀ x₀ u a) σ + B *ᵥ u σ) :=
      intervalIntegral.integral_congr fun σ _ ↦ by dsimp only [F]; rw [hshift_all a σ]
    rw [hcongr, ← hI, ← hshift_all a s]
  exact hftc.congr_of_eventuallyEq hev.symm

/-- **Definition 8 differential equation on $\bar{\mathbb{R}}^r \le \Omega$**
(`\eqref{projecting}`, `Manuscript.tex:236-240`): for any continuous control $u$, the projected
trajectory satisfies $\dot{\bar{x}}(t) = \hat{A} \vec{\circ} \bar{x}(t) + \overline{B u(t)}$. -/
theorem hasDerivAt_projectingTrajectory {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (projectingTrajectorySub A B t₀ x₀ u)
      (embedSubCLM r (A *ᵥ sysTrajectory A B t₀ x₀ u t + B *ᵥ u t)) t := by
  have hsys := hasDerivAt_sysTrajectory A B t₀ x₀ hu t
  exact (embedSubCLM r).hasFDerivAt.comp_hasDerivAt t hsys

/-- Underlying value in $\Omega$ of the time derivative of `projectingTrajectorySub` equals
$\hat{A} \vec{\circ} \bar{x}(t) + \overline{B u(t)}$. -/
theorem val_deriv_projectingTrajectory {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin r → ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) :
    ((embedSubCLM r (A *ᵥ sysTrajectory A B t₀ x₀ u t + B *ᵥ u t) : omegaSubmodule r) :
      CrossDimQuotient) =
      matrixQuotientAct (embedMat r r A) (projectingTrajectory A B t₀ x₀ u t) +
        embed r (B *ᵥ u t) := by
  rw [embedSubCLM_val, embed_add, projectingTrajectory, matrixQuotientAct_embedMat_embed]

/-- **Definition 8(1)** (`\label{D1}`, `Manuscript.tex:241-243`):
System `(A, B)` on $\mathbb{R}^r$ is a lifting system of the projecting system $(\hat{A}, \bar{B})$
if $A \in \hat{A}$ and $B \in \bar{B}$. -/
def IsLiftingOf {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
    (Ahat : MatrixQuotient) (Bbar : MatrixVecQuotient) : Prop :=
  embedMat r r A = Ahat ∧ embedMatVec r m B = Bbar

/-- **Definition 8(2)** (`\label{D1}`, `Manuscript.tex:244-247`):
Two lifting systems $(A_1, B_1)$ on $\mathbb{R}^{r_1}$ and $(A_2, B_2)$ on $\mathbb{R}^{r_2}$
are equivalent if they share the same projecting system $(\hat{A}, \bar{B})$ on $\Omega$. -/
def LiftingEquiv {r₁ r₂ m : ℕ+} (A₁ : Matrix (Fin r₁) (Fin r₁) ℝ)
    (B₁ : Matrix (Fin r₁) (Fin m) ℝ) (A₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (B₂ : Matrix (Fin r₂) (Fin m) ℝ) : Prop :=
  embedMat r₁ r₁ A₁ = embedMat r₂ r₂ A₂ ∧ embedMatVec r₁ m B₁ = embedMatVec r₂ m B₂

/-- Action of $\exp(s (A \otimes \mathbf{J}_k))$ on $x \otimes \mathbf{1}_k$ equals
$(\exp(s A) x) \otimes \mathbf{1}_k$ for every $k \in \mathbb{N}^+$. -/
theorem exp_smul_matLiftJ_mulVec {r : ℕ+} (k : ℕ+)
    (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) (s : ℝ) :
    NormedSpace.exp (s • matLiftJ A k) *ᵥ vecLiftOnes x k =
      vecLiftOnes (NormedSpace.exp (s • A) *ᵥ x) k := by
  let y : ℝ → Fin (r * k : ℕ+) → ℝ := fun t ↦ vecLiftOnes (NormedSpace.exp (t • A) *ᵥ x) k
  let L : (Fin r → ℝ) →L[ℝ] (Fin (r * k : ℕ+) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ vecLiftOnes v k
        map_add' := fun u v ↦ vecKronecker_add_left u v (onesVec k)
        map_smul' := fun c u ↦ vecKronecker_smul_left c u (onesVec k) }
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (matLiftJ A k *ᵥ y t) t := fun t ↦ by
    have h1 := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_mulVec A x t)
    have hrhs : matLiftJ A k *ᵥ y t = vecLiftOnes ((A * NormedSpace.exp (t • A)) *ᵥ x) k := by
      ext i
      have hkv := kroneckerReindex_avgMatrix_mulVec_vecKronecker_onesVec k.pos A
        (NormedSpace.exp (t • A) *ᵥ x)
      have hi := congrFun hkv ⟨i, i.isLt⟩
      rw [mulVec_mulVec] at hi
      exact hi
    rw [hrhs]
    exact h1
  have hy0 : y 0 = vecLiftOnes x k := by
    dsimp only [y]
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec]
  rcases le_total 0 s with hs | hs
  · have hsol := eq_exp_smul_mulVec_of_hasDerivAt_zero hs
      (fun t _ ↦ (hy_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hy_deriv t) s ⟨hs, le_refl s⟩
    simpa [hy0, sub_zero] using hsol.symm
  · have hneg : ∀ t : ℝ, HasDerivAt (fun τ ↦ y (-τ)) ((-matLiftJ A k) *ᵥ y (-t)) t := fun t ↦ by
      have h1 := (hy_deriv (-t)).scomp t (hasDerivAt_neg t)
      have hneg_eq : (-1 : ℝ) • (matLiftJ A k *ᵥ y (-t)) = (-matLiftJ A k) *ᵥ y (-t) := by
        rw [neg_one_smul, neg_mulVec]
      rw [← hneg_eq]
      exact h1
    have hsol := eq_exp_smul_mulVec_of_hasDerivAt_zero (a := 0) (b := -s) (by linarith)
      (fun t _ ↦ (hneg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hneg t) (-s) ⟨by linarith, le_refl _⟩
    have hsmul : ((-s) - 0) • (-matLiftJ A k) = s • matLiftJ A k := by
      rw [sub_zero, smul_neg, neg_smul, neg_neg]
    rw [neg_zero, hy0, neg_neg, hsmul] at hsol
    exact hsol.symm

/-- Equivalent lifting systems generate identical projected trajectories on $\Omega$ whenever
started from equivalent initial states with the same continuous control. -/
theorem projectingTrajectory_eq_of_liftingEquiv {r₁ r₂ m : ℕ+}
    {A₁ : Matrix (Fin r₁) (Fin r₁) ℝ} {B₁ : Matrix (Fin r₁) (Fin m) ℝ}
    {A₂ : Matrix (Fin r₂) (Fin r₂) ℝ} {B₂ : Matrix (Fin r₂) (Fin m) ℝ}
    (hL : LiftingEquiv A₁ B₁ A₂ B₂) {x₁ : Fin r₁ → ℝ} {x₂ : Fin r₂ → ℝ}
    (hx : embed r₁ x₁ = embed r₂ x₂) (t₀ : ℝ) {u : ℝ → Fin m → ℝ} (hu : Continuous u) (t : ℝ) :
    projectingTrajectory A₁ B₁ t₀ x₁ u t = projectingTrajectory A₂ B₂ t₀ x₂ u t := by
  have hA : MatrixJEquiv ⟨r₁, r₁, A₁⟩ ⟨r₂, r₂, A₂⟩ := MatrixQuotient.mk_eq_mk.mp hL.1
  have hB : MatrixVecEquiv ⟨r₁, m, B₁⟩ ⟨r₂, m, B₂⟩ := MatrixVecQuotient.mk_eq_mk.mp hL.2
  rw [matrixJEquiv_def] at hA
  rcases hA with ⟨α, β, hAeq⟩
  have hx' : CrossDimEquiv ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ := by
    rw [embed_def, embed_def, CrossDimQuotient.mk_eq_mk] at hx
    exact hx
  obtain ⟨γ, δ, hxeq⟩ := (crossDimEquiv_iff_exists_liftVecOnes _ _).mp hx'
  rcases hB with ⟨ε, ζ, hBeq⟩
  let k₁ : ℕ+ := α * (γ * ε)
  let k₂ : ℕ+ := β * (γ * ε)
  have hA_mul : liftMatJ ⟨r₁, r₁, A₁⟩ k₁ = liftMatJ ⟨r₂, r₂, A₂⟩ k₂ := by
    dsimp only [k₁, k₂]
    rw [← liftMatJ_liftMatJ, hAeq, liftMatJ_liftMatJ]
  have hdimN : (r₁ : ℕ) * k₁ = (r₂ : ℕ) * k₂ :=
    congrArg (fun M : CrossDimMat ↦ (M.rows : ℕ)) hA_mul
  have hN_eq : r₁ * k₁ = r₂ * k₂ := PNat.eq hdimN
  have hk2_γ : δ * (α * ε) = k₂ := PNat.eq <| Nat.eq_of_mul_eq_mul_left r₂.pos <| by
    have h1 : (r₁ : ℕ) * (γ : ℕ) = (r₂ : ℕ) * (δ : ℕ) :=
      congrArg (fun v : CrossDimVec ↦ (v.dim : ℕ)) hxeq
    have h2 : (r₂ : ℕ) * (k₂ : ℕ) = (r₁ : ℕ) * (k₁ : ℕ) := hdimN.symm
    change (r₂ : ℕ) * ((δ : ℕ) * ((α : ℕ) * (ε : ℕ))) = (r₂ : ℕ) * (k₂ : ℕ)
    rw [← mul_assoc, ← h1, h2]
    change (r₁ : ℕ) * (γ : ℕ) * ((α : ℕ) * (ε : ℕ)) =
      (r₁ : ℕ) * ((α : ℕ) * ((γ : ℕ) * (ε : ℕ)))
    ring
  have hk2_ε : ζ * (α * γ) = k₂ := PNat.eq <| Nat.eq_of_mul_eq_mul_left r₂.pos <| by
    have h1 : (r₁ : ℕ) * (ε : ℕ) = (r₂ : ℕ) * (ζ : ℕ) :=
      congrArg (fun M : CrossDimMat ↦ (M.rows : ℕ)) hBeq
    have h2 : (r₂ : ℕ) * (k₂ : ℕ) = (r₁ : ℕ) * (k₁ : ℕ) := hdimN.symm
    change (r₂ : ℕ) * ((ζ : ℕ) * ((α : ℕ) * (γ : ℕ))) = (r₂ : ℕ) * (k₂ : ℕ)
    rw [← mul_assoc, ← h1, h2]
    change (r₁ : ℕ) * (ε : ℕ) * ((α : ℕ) * (γ : ℕ)) =
      (r₁ : ℕ) * ((α : ℕ) * ((γ : ℕ) * (ε : ℕ)))
    ring
  have hx_mul : liftVecOnes ⟨r₁, x₁⟩ k₁ = liftVecOnes ⟨r₂, x₂⟩ k₂ := by
    have h1 : k₁ = γ * (α * ε) := PNat.eq (by simp only [k₁, PNat.mul_coe]; ring)
    rw [h1, ← hk2_γ, ← liftVecOnes_liftVecOnes, hxeq, liftVecOnes_liftVecOnes]
  have hB_mul : liftMatOnes ⟨r₁, m, B₁⟩ k₁ = liftMatOnes ⟨r₂, m, B₂⟩ k₂ := by
    have h1 : k₁ = ε * (α * γ) := PNat.eq (by simp only [k₁, PNat.mul_coe]; ring)
    rw [h1, ← hk2_ε, ← liftMatOnes_liftMatOnes, hBeq, liftMatOnes_liftMatOnes]
  have htraj_lift : ∀ {r : ℕ+} (k : ℕ+) (A : Matrix (Fin r) (Fin r) ℝ)
      (B : Matrix (Fin r) (Fin m) ℝ) (x : Fin r → ℝ),
      vecLiftOnes (sysTrajectory A B t₀ x u t) k =
        sysTrajectory (matLiftJ A k) (matLiftOnes B k) t₀ (vecLiftOnes x k) u t := by
    intro r k A B x
    let L : (Fin r → ℝ) →L[ℝ] (Fin (r * k : ℕ+) → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ vecLiftOnes v k
          map_add' := fun v₁ v₂ ↦ vecKronecker_add_left v₁ v₂ (onesVec k)
          map_smul' := fun c v ↦ vecKronecker_smul_left c v (onesVec k) }
    rw [sysTrajectory_def, sysTrajectory_def]
    have hint : IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) volume t₀ t :=
      (continuous_exp_sub_mulVec A B hu t).intervalIntegrable t₀ t
    have hadd : vecLiftOnes (NormedSpace.exp ((t - t₀) • A) *ᵥ x +
          ∫ s in t₀..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) k =
        L (NormedSpace.exp ((t - t₀) • A) *ᵥ x) +
          L (∫ s in t₀..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) :=
      L.map_add _ _
    rw [hadd]
    congr 1
    · exact (exp_smul_matLiftJ_mulVec k A x (t - t₀)).symm
    · rw [← L.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change vecLiftOnes (NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s)) k = _
      rw [← exp_smul_matLiftJ_mulVec k A (B *ᵥ u s) (t - s), ← matLiftOnes_mulVec]
  rw [projectingTrajectory, projectingTrajectory, embed_def, embed_def,
    ← mk_liftVecOnes ⟨r₁, sysTrajectory A₁ B₁ t₀ x₁ u t⟩ k₁,
    ← mk_liftVecOnes ⟨r₂, sysTrajectory A₂ B₂ t₀ x₂ u t⟩ k₂]
  congr 1
  have h1 : liftVecOnes ⟨r₁, sysTrajectory A₁ B₁ t₀ x₁ u t⟩ k₁ =
      ⟨r₁ * k₁, sysTrajectory (matLiftJ A₁ k₁) (matLiftOnes B₁ k₁) t₀
        (vecLiftOnes x₁ k₁) u t⟩ :=
    crossDimVec_eq rfl fun i ↦ congrFun (htraj_lift k₁ A₁ B₁ x₁) i
  have h2 : liftVecOnes ⟨r₂, sysTrajectory A₂ B₂ t₀ x₂ u t⟩ k₂ =
      ⟨r₂ * k₂, sysTrajectory (matLiftJ A₂ k₂) (matLiftOnes B₂ k₂) t₀
        (vecLiftOnes x₂ k₂) u t⟩ :=
    crossDimVec_eq rfl fun i ↦ congrFun (htraj_lift k₂ A₂ B₂ x₂) i
  rw [h1, h2]
  have hEq : ∀ {d₁ d₂ : ℕ+} (hd : d₁ = d₂)
      (A₁' : Matrix (Fin d₁) (Fin d₁) ℝ) (A₂' : Matrix (Fin d₂) (Fin d₂) ℝ)
      (B₁' : Matrix (Fin d₁) (Fin m) ℝ) (B₂' : Matrix (Fin d₂) (Fin m) ℝ)
      (x₁' : Fin d₁ → ℝ) (x₂' : Fin d₂ → ℝ),
      (⟨d₁, d₁, A₁'⟩ : CrossDimMat) = ⟨d₂, d₂, A₂'⟩ →
      (⟨d₁, m, B₁'⟩ : CrossDimMat) = ⟨d₂, m, B₂'⟩ →
      (⟨d₁, x₁'⟩ : CrossDimVec) = ⟨d₂, x₂'⟩ →
      (⟨d₁, sysTrajectory A₁' B₁' t₀ x₁' u t⟩ : CrossDimVec) =
        ⟨d₂, sysTrajectory A₂' B₂' t₀ x₂' u t⟩ := by
    intro d₁ d₂ hd; subst hd
    intro A₁' A₂' B₁' B₂' x₁' x₂' hA' hB' hx'
    cases hA'; cases hB'; cases hx'; rfl
  exact hEq hN_eq (matLiftJ A₁ k₁) (matLiftJ A₂ k₂) (matLiftOnes B₁ k₁) (matLiftOnes B₂ k₂)
    (vecLiftOnes x₁ k₁) (vecLiftOnes x₂ k₂) hA_mul hB_mul hx_mul

/-! ### 5. Definition 9: Quotient steerability and transient realization -/

/-- A state $\bar{x}_0 \in \bar{\mathbb{R}}^r$ is steerable to $\bar{x}_e \in \bar{\mathbb{R}}^r$
on $[t_0, t_e]$ under the projecting system $\dot{\bar{x}} = \hat{A} \vec{\circ} \bar{x} +
\bar{B} u$ if there exists a continuous control $u : \mathbb{R} \to \mathbb{R}^m$ whose projected
trajectory satisfies $\bar{x}(t_e) = \bar{x}_e$. -/
def IsQuotientSteerable {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ tₑ : ℝ) (x₀ xₑ : Fin r → ℝ) : Prop :=
  ∃ u : ℝ → Fin m → ℝ, Continuous u ∧
    projectingTrajectory A B t₀ x₀ u tₑ = embed r xₑ

/-- Characterization of `IsQuotientSteerable`. -/
theorem isQuotientSteerable_iff_exists {r m : ℕ+} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin m) ℝ) (t₀ tₑ : ℝ) (x₀ xₑ : Fin r → ℝ) :
    IsQuotientSteerable A B t₀ tₑ x₀ xₑ ↔
      ∃ u : ℝ → Fin m → ℝ, Continuous u ∧
        projectingTrajectory A B t₀ x₀ u tₑ = embed r xₑ := Iff.rfl

/-- **Definition 9** (`\label{defin-realization-cite}`, `Manuscript.tex:262-264`, together with
the padded representation `\eqref{pie}`–`\eqref{qsystem1}`, `Manuscript.tex:441-459`):
Transient dynamics from a starting state $\bar{w}_0 \in \bar{\mathbb{R}}^q$ of the first
projecting subsystem `(A₃, B₃)` to a destination state $\bar{y}_e \in \bar{\mathbb{R}}^q$ of the
second projecting subsystem `(A₂, B₂)` is properly realized on $[t_0, t_e]$ if there exist an
intermediate handoff instant $t_s \in (t_0, t_e)$, an intermediate state $w^* \in \mathbb{R}^q$,
and continuous controls $u_1, u_2$ steering the first projecting system from $\bar{w}_0$ to
$\bar{w}^*$ on $[t_0, t_s]$ and the second projecting system from $\bar{w}^*$ to $\bar{y}_e$ on
$[t_s, t_e]$. -/
def IsTransientRealizableOnQuotient {q r s : ℕ+}
    (A₃ : Matrix (Fin q) (Fin q) ℝ) (B₃ : Matrix (Fin q) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (t₀ tₑ : ℝ) (w₀ yₑ : Fin q → ℝ) : Prop :=
  ∃ (tₛ : ℝ) (wStar : Fin q → ℝ),
    t₀ < tₛ ∧ tₛ < tₑ ∧
    IsQuotientSteerable A₃ B₃ t₀ tₛ w₀ wStar ∧
    IsQuotientSteerable A₂ B₂ tₛ tₑ wStar yₑ

/-- Characterization of `IsTransientRealizableOnQuotient`. -/
theorem isTransientRealizableOnQuotient_iff_exists {q r s : ℕ+}
    (A₃ : Matrix (Fin q) (Fin q) ℝ) (B₃ : Matrix (Fin q) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (t₀ tₑ : ℝ) (w₀ yₑ : Fin q → ℝ) :
    IsTransientRealizableOnQuotient A₃ B₃ A₂ B₂ t₀ tₑ w₀ yₑ ↔
      ∃ (tₛ : ℝ) (wStar : Fin q → ℝ),
        t₀ < tₛ ∧ tₛ < tₑ ∧
        IsQuotientSteerable A₃ B₃ t₀ tₛ w₀ wStar ∧
        IsQuotientSteerable A₂ B₂ tₛ tₑ wStar yₑ := Iff.rfl

end Papers.arxiv_2303_00432
