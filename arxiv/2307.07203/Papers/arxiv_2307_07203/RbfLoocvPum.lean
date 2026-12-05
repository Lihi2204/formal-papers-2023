module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_07203.RbfProfiles

/-!
# Adaptive LOOCV Radial Basis Function Interpolation and BLOOCV RBF-PUM

This module formalizes Subsections 2.2 and 2.3 (together with the direct RBF cubature baseline of
Section 3) of R. Cavoretto, F. Dell'Accio, A. De Rossi, F. Di Tommaso, N. Siar, A. Sommariva, and
M. Vianello, *Numerical cubature on scattered data by adaptive interpolation*
(`arXiv:2307.07203v1`), building on `Papers.arxiv_2307_07203.RbfProfiles`:

1. **Symmetric saddle-point RBF interpolation and direct RBF cubature**:
   `ScpdPolyIndex`, `scpdKernelMatrix`, `scpdPolyMatrix`, `scpdSaddleMatrix`, symmetry, SPD
   reduction at $m = 0$, invertibility under $\mathbb{P}_{m-1}$-unisolvency, nodal interpolation,
   polynomial reproduction, and polynomial exactness of `directRbfCubature`.
2. **Rippa's leave-one-out cross-validation (LOOCV) identity and cost function**:
   `partialScpdInterpolant`, `loocvError`, sharp diagonal nonvanishing of $\mathcal{M}^{-1}$,
   unconditional diagonal nonvanishing for SPD and $\mathrm{SCPD}_1$ profiles, Rippa's identity
   $e_k = c_k / \mathcal{M}^{-1}_{kk}$, and `loocvCost`.
3. **Block LOOCV radial basis function partition of unity (BLOOCV RBF-PUM)**:
   `IsRbfPartitionOfUnity`, local SPD RBF interpolants `pumLocalInterpolant`, global blend
   `rbfPumInterpolant`, global nodal interpolation, global-from-local pointwise error bounds,
   continuity inheritance, and the local BLOOCV Rippa identity.

## Main declarations

* `Papers.arxiv_2307_07203.ScpdPolyIndex`, `Papers.arxiv_2307_07203.scpdKernelMatrix`,
  `Papers.arxiv_2307_07203.scpdPolyMatrix`, `Papers.arxiv_2307_07203.scpdSaddleMatrix`,
  `Papers.arxiv_2307_07203.isUnit_scpdSaddleMatrix`, `Papers.arxiv_2307_07203.scpdCoeffs`,
  `Papers.arxiv_2307_07203.scpdInterpolant`, `Papers.arxiv_2307_07203.directRbfCubature`.
* `Papers.arxiv_2307_07203.partialScpdInterpolant`, `Papers.arxiv_2307_07203.loocvError`,
  `Papers.arxiv_2307_07203.isUnit_partialSaddleMatrix_iff_inv_diag_ne_zero`,
  `Papers.arxiv_2307_07203.pos_inv_diag_scpdSaddleMatrix_zero`,
  `Papers.arxiv_2307_07203.inv_diag_ne_zero_scpdSaddleMatrix_one`,
  `Papers.arxiv_2307_07203.loocvError_eq_coeff_div_inv_diag`,
  `Papers.arxiv_2307_07203.loocvCost`.
* `Papers.arxiv_2307_07203.IsRbfPartitionOfUnity`,
  `Papers.arxiv_2307_07203.pumLocalInterpolant`, `Papers.arxiv_2307_07203.rbfPumInterpolant`,
  `Papers.arxiv_2307_07203.rbfPumInterpolant_node`,
  `Papers.arxiv_2307_07203.abs_sub_rbfPumInterpolant_le`,
  `Papers.arxiv_2307_07203.bloocvLocalError`, `Papers.arxiv_2307_07203.bloocvLocalCost`.

## Source correspondence

* Subsection 2.2, eq. and eq.:
  `ScpdPolyIndex`, `scpdSaddleMatrix`, `isUnit_scpdSaddleMatrix`, `scpdCoeffs`, `scpdInterpolant`,
  `directRbfCubature`.
* Subsection 2.2, eq. and eq.:
  `partialScpdInterpolant`, `loocvError`, `loocvError_eq_coeff_div_inv_diag`, `loocvCost`.
* Subsection 2.3, eq. and eq.:
  `IsRbfPartitionOfUnity`, `pumLocalInterpolant`, `rbfPumInterpolant`,
  `bloocvLocalError_eq_coeff_div_inv_diag`, `bloocvLocalCost_eq_sup_abs_bloocvLocalError`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07203

open MeasureTheory Set Filter Function Matrix RadialBasis
open scoped InnerProductSpace Topology ContDiff FourierTransform Matrix

/-! ### 3. Symmetric Saddle-Point RBF Interpolation and Direct RBF Cubature -/

/-- Polynomial basis index type for $\mathrm{SCPD}_m$ interpolation in $\mathbb{R}^s$: empty when
$m = 0$ (SPD case) and `MvPolynomial.PrincipalLattice s (m - 1)` when $m \ge 1$. -/
def ScpdPolyIndex (s : ℕ) : ℕ → Type
  | 0 => Empty
  | k + 1 => MvPolynomial.PrincipalLattice s k

instance instFintypeScpdPolyIndex (s : ℕ) : (m : ℕ) → Fintype (ScpdPolyIndex s m)
  | 0 => inferInstanceAs (Fintype Empty)
  | k + 1 => inferInstanceAs (Fintype (MvPolynomial.PrincipalLattice s k))

instance instDecidableEqScpdPolyIndex (s : ℕ) : (m : ℕ) → DecidableEq (ScpdPolyIndex s m)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | k + 1 => inferInstanceAs (DecidableEq (MvPolynomial.PrincipalLattice s k))

/-- Evaluating the polynomial basis function indexed by `ScpdPolyIndex s m` at a point $x$. -/
def scpdPolyEval (s : ℕ) : ∀ m : ℕ, ScpdPolyIndex s m → EuclideanSpace ℝ (Fin s) → ℝ
  | 0, α, _ => Empty.elim α
  | _ + 1, α, x => euclideanMonomial s α.1 x

theorem scpdPolyEval_zero (s : ℕ) (α : ScpdPolyIndex s 0) (x : EuclideanSpace ℝ (Fin s)) :
    scpdPolyEval s 0 α x = 0 := Empty.elim α

@[simp, grind =]
theorem scpdPolyEval_succ (s k : ℕ) (α : MvPolynomial.PrincipalLattice s k)
    (x : EuclideanSpace ℝ (Fin s)) :
    scpdPolyEval s (k + 1) α x = euclideanMonomial s α.1 x := rfl

/-- Cardinality of `ScpdPolyIndex s m`: $0$ for $m = 0$ and $\binom{s + m - 1}{m - 1}$ for
$m \ge 1$. -/
theorem card_scpdPolyIndex (s m : ℕ) :
    Fintype.card (ScpdPolyIndex s m) = if m = 0 then 0 else (s + (m - 1)).choose (m - 1) := by
  cases m with
  | zero => exact @Fintype.card_eq_zero (ScpdPolyIndex s 0) _ Empty.instIsEmpty
  | succ k => exact (MvPolynomial.card_principalLattice s k).trans (by simp)

/-- The radial kernel Gram matrix $A_{ij} = \phi(\|P_i - P_j\|_2)$. -/
noncomputable def scpdKernelMatrix {s : ℕ} (φ : ℝ → ℝ) {ι : Type*}
    (P : ι → EuclideanSpace ℝ (Fin s)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ φ ‖P i - P j‖

theorem scpdKernelMatrix_def {s : ℕ} (φ : ℝ → ℝ) {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin s)) :
    scpdKernelMatrix φ P = Matrix.of fun i j ↦ φ ‖P i - P j‖ := rfl

@[simp, grind =]
theorem scpdKernelMatrix_apply {s : ℕ} (φ : ℝ → ℝ) {ι : Type*}
    (P : ι → EuclideanSpace ℝ (Fin s)) (i j : ι) :
    scpdKernelMatrix φ P i j = φ ‖P i - P j‖ := rfl

/-- The polynomial evaluation block $B_{i\alpha} = \pi_\alpha(P_i)$ in the $\mathrm{SCPD}_m$
saddle-point system. -/
noncomputable def scpdPolyMatrix (s m : ℕ) {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin s)) :
    Matrix ι (ScpdPolyIndex s m) ℝ :=
  Matrix.of fun i α ↦ scpdPolyEval s m α (P i)

theorem scpdPolyMatrix_def (s m : ℕ) {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin s)) :
    scpdPolyMatrix s m P = Matrix.of fun i α ↦ scpdPolyEval s m α (P i) := rfl

@[simp, grind =]
theorem scpdPolyMatrix_apply (s m : ℕ) {ι : Type*} (P : ι → EuclideanSpace ℝ (Fin s))
    (i : ι) (α : ScpdPolyIndex s m) :
    scpdPolyMatrix s m P i α = scpdPolyEval s m α (P i) := rfl

/-- The symmetric $\mathrm{SCPD}_m$ saddle-point interpolation matrix
$\mathcal{M} = \begin{bmatrix} A & B \\ B^T & 0 \end{bmatrix}$. -/
noncomputable def scpdSaddleMatrix (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*}
    (P : ι → EuclideanSpace ℝ (Fin s)) :
    Matrix (ι ⊕ ScpdPolyIndex s m) (ι ⊕ ScpdPolyIndex s m) ℝ :=
  Matrix.fromBlocks (scpdKernelMatrix φ P) (scpdPolyMatrix s m P) (scpdPolyMatrix s m P)ᵀ 0

theorem scpdSaddleMatrix_def (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*}
    (P : ι → EuclideanSpace ℝ (Fin s)) :
    scpdSaddleMatrix s m φ P =
      Matrix.fromBlocks (scpdKernelMatrix φ P) (scpdPolyMatrix s m P)
        (scpdPolyMatrix s m P)ᵀ 0 := rfl

/-- Symmetry of `scpdKernelMatrix`. -/
theorem isSymm_scpdKernelMatrix {s : ℕ} (φ : ℝ → ℝ) {ι : Type*}
    (P : ι → EuclideanSpace ℝ (Fin s)) : (scpdKernelMatrix φ P).IsSymm := by
  ext i j; simp [norm_sub_rev]

/-- Symmetry of the saddle-point interpolation matrix `scpdSaddleMatrix`. -/
theorem isSymm_scpdSaddleMatrix (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*}
    (P : ι → EuclideanSpace ℝ (Fin s)) : (scpdSaddleMatrix s m φ P).IsSymm :=
  Matrix.IsSymm.fromBlocks (isSymm_scpdKernelMatrix φ P) rfl Matrix.isSymm_zero

/-- Block-system equivalence for `scpdSaddleMatrix s m φ P *ᵥ Sum.elim c d = Sum.elim r₁ r₂`. -/
theorem scpdSaddleMatrix_mulVec_iff {s m : ℕ} {φ : ℝ → ℝ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanSpace ℝ (Fin s)} {c r₁ : ι → ℝ} {d r₂ : ScpdPolyIndex s m → ℝ} :
    scpdSaddleMatrix s m φ P *ᵥ Sum.elim c d = Sum.elim r₁ r₂ ↔
      (∀ i, ∑ j, c j * φ ‖P i - P j‖ + ∑ α, d α * scpdPolyEval s m α (P i) = r₁ i) ∧
        (∀ α, ∑ j, c j * scpdPolyEval s m α (P j) = r₂ α) := by
  rw [scpdSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have hL : (Sum.elim c d) ∘ Sum.inl = c := funext fun _ ↦ rfl
  have hR : (Sum.elim c d) ∘ Sum.inr = d := funext fun _ ↦ rfl
  rw [hL, hR]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun α ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hi := congrFun h (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, scpdKernelMatrix_apply,
      scpdPolyMatrix_apply] at hi
    simpa only [mul_comm] using hi
  · have hα := congrFun h (Sum.inr α)
    simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      scpdPolyMatrix_apply] at hα
    simpa only [mul_comm] using hα
  · ext k; cases k with
    | inl i =>
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, scpdKernelMatrix_apply,
        scpdPolyMatrix_apply]
      simpa only [mul_comm] using h1 i
    | inr α =>
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        scpdPolyMatrix_apply]
      simpa only [mul_comm] using h2 α

/-- Reduction of `scpdSaddleMatrix` at $m = 0$ (SPD case): `scpdSaddleMatrix s 0 φ P` is
conjugate by the canonical sum equivalence to `scpdKernelMatrix φ P`. -/
theorem isUnit_scpdSaddleMatrix_zero_iff {s : ℕ} {φ : ℝ → ℝ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : ι → EuclideanSpace ℝ (Fin s)} :
    IsUnit (scpdSaddleMatrix s 0 φ P) ↔ IsUnit (scpdKernelMatrix φ P) := by
  let e : ι ⊕ ScpdPolyIndex s 0 ≃ ι := Equiv.sumEmpty ι Empty
  have hsub : (scpdSaddleMatrix s 0 φ P).submatrix e.symm e.symm = scpdKernelMatrix φ P := by
    ext i j
    change scpdSaddleMatrix s 0 φ P (Sum.inl i) (Sum.inl j) = scpdKernelMatrix φ P i j
    rfl
  rw [← hsub, Matrix.isUnit_submatrix_equiv]

/-- **Invertibility of the $\mathrm{SCPD}_m$ saddle-point matrix**: if $\phi$ is $\mathrm{SCPD}_m$
on $\mathbb{R}^s$, $P$ is injective, and (for $m \ge 1$) $P$ is $\mathbb{P}_{m-1}^s$-unisolvent,
then `scpdSaddleMatrix s m φ P` is invertible. -/
theorem isUnit_scpdSaddleMatrix {s m : ℕ} {φ : ℝ → ℝ} (hφ : IsSCPDOfOrder s m φ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → EuclideanSpace ℝ (Fin s)}
    (hP : Function.Injective P) (huni : 1 ≤ m → IsPolyUnisolventOn s (m - 1) P) :
    IsUnit (scpdSaddleMatrix s m φ P) := by
  cases m with
  | zero =>
    rw [isUnit_scpdSaddleMatrix_zero_iff]
    exact (((isSCPDOfOrder_zero s φ).mp hφ).posDef_gram hP).isUnit
  | succ k =>
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    have hv0 : scpdSaddleMatrix s (k + 1) φ P *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    suffices hdiff : v₁ - v₂ = 0 from sub_eq_zero.mp hdiff
    let v := v₁ - v₂
    let c : ι → ℝ := fun i ↦ v (Sum.inl i)
    let d : ScpdPolyIndex s (k + 1) → ℝ := fun α ↦ v (Sum.inr α)
    have hv_elim : v = Sum.elim c d := by ext q; cases q <;> rfl
    change scpdSaddleMatrix s (k + 1) φ P *ᵥ v = 0 at hv0
    rw [hv_elim, show (0 : ι ⊕ ScpdPolyIndex s (k + 1) → ℝ) = Sum.elim (0 : ι → ℝ) 0 from
      by ext q; cases q <;> rfl, scpdSaddleMatrix_mulVec_iff] at hv0
    obtain ⟨h1, h2⟩ := hv0
    let sgn : ℝ := (-1 : ℝ) ^ (k + 1)
    have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; rw [← mul_pow]; norm_num
    have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsgn_sq; exact zero_ne_one hsgn_sq
    let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let eQ : Fin (Fintype.card (MvPolynomial.PrincipalLattice s k)) ≃
        MvPolynomial.PrincipalLattice s k := (Fintype.equivFin _).symm
    let bFin : Module.Basis (Fin (Fintype.card (MvPolynomial.PrincipalLattice s k))) ℝ
        (euclideanPolySubspace s k) := (euclideanPolyBasis s k).reindex eQ.symm
    have huni' : ∀ p ∈ euclideanPolySubspace s k, (∀ j, p ((P ∘ eι) j) = 0) → p = 0 :=
      (isPolyUnisolventOn_congr_equiv eι).mpr (huni (Nat.succ_pos k))
    have huniq := Matrix.existsUnique_cpdSaddlePoint
      ((isSCPDOfOrder_succ s k φ).mp hφ) bFin (hP.comp eι.injective) huni' 0
    have hsol : (∀ i, ∑ j, (sgn * c (eι j)) * ((-1 : ℝ) ^ (k + 1) * φ ‖P (eι i) - P (eι j)‖) +
          ∑ l, d (eQ l) * (bFin l : EuclideanSpace ℝ (Fin s) → ℝ) (P (eι i)) = 0) ∧
        (∀ l, ∑ j, (sgn * c (eι j)) * (bFin l : EuclideanSpace ℝ (Fin s) → ℝ) (P (eι j)) = 0) :=
      ⟨fun i ↦ by
        have hs1 : ∑ j, (sgn * c (eι j)) * ((-1 : ℝ) ^ (k + 1) * φ ‖P (eι i) - P (eι j)‖) =
            ∑ j : ι, c j * φ ‖P (eι i) - P j‖ := by
          rw [Fintype.sum_equiv eι _ (fun j ↦ c j * φ ‖P (eι i) - P j‖)]
          intro j; calc
            (sgn * c (eι j)) * ((-1 : ℝ) ^ (k + 1) * φ ‖P (eι i) - P (eι j)‖)
                = (sgn * sgn) * (c (eι j) * φ ‖P (eι i) - P (eι j)‖) := by dsimp [sgn]; ring
            _ = c (eι j) * φ ‖P (eι i) - P (eι j)‖ := by rw [hsgn_sq, one_mul]
        have hs2 : ∑ l, d (eQ l) * (bFin l : EuclideanSpace ℝ (Fin s) → ℝ) (P (eι i)) =
            ∑ α : ScpdPolyIndex s (k + 1), d α * scpdPolyEval s (k + 1) α (P (eι i)) := by
          change ∑ l, d (eQ l) * (bFin l : EuclideanSpace ℝ (Fin s) → ℝ) (P (eι i)) =
            ∑ α : MvPolynomial.PrincipalLattice s k, d α * euclideanMonomial s α.1 (P (eι i))
          rw [Fintype.sum_equiv eQ _ (fun α ↦ d α * euclideanMonomial s α.1 (P (eι i)))]
          intro l; simp [bFin, Module.Basis.reindex_apply, coe_euclideanPolyBasis]
        rw [hs1, hs2]; exact h1 (eι i),
      fun l ↦ by
        have hs : ∑ j, (sgn * c (eι j)) * (bFin l : EuclideanSpace ℝ (Fin s) → ℝ) (P (eι j)) =
            sgn * ∑ j : ι, c j * scpdPolyEval s (k + 1) (eQ l) (P j) := by
          rw [Finset.mul_sum, Fintype.sum_equiv eι _
            (fun j ↦ sgn * (c j * scpdPolyEval s (k + 1) (eQ l) (P j)))]
          intro j
          simp [bFin, Module.Basis.reindex_apply, coe_euclideanPolyBasis, scpdPolyEval_succ]
          ring
        rw [hs, h2 (eQ l)]
        change sgn * (0 : ℝ) = 0
        rw [mul_zero]⟩
    have heq : ((fun j ↦ sgn * c (eι j)), fun l ↦ d (eQ l)) = (0, 0) :=
      huniq.unique hsol ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
    have hc0 : ∀ i : ι, c i = 0 := fun i ↦ (mul_eq_zero.mp (by
      simpa using congrFun (congrArg Prod.fst heq) (eι.symm i))).resolve_left hsgn_ne
    have hd0 : ∀ α : MvPolynomial.PrincipalLattice s k, d α = 0 := fun α ↦ by
      simpa using congrFun (congrArg Prod.snd heq) (eQ.symm α)
    change v = 0; rw [hv_elim]; ext q; cases q with
    | inl i => exact hc0 i
    | inr α => exact hd0 α

/-- The coefficient vector $\mathbf{c} = \mathcal{M}^{-1} [\mathbf{f}; \mathbf{0}]$ solving
the $\mathrm{SCPD}_m$ saddle-point interpolation system. -/
noncomputable def scpdCoeffs (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) : ι ⊕ ScpdPolyIndex s m → ℝ :=
  (scpdSaddleMatrix s m φ P)⁻¹ *ᵥ Sum.elim f 0

theorem scpdCoeffs_def (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) :
    scpdCoeffs s m φ P f = (scpdSaddleMatrix s m φ P)⁻¹ *ᵥ Sum.elim f 0 := rfl

/-- The $\mathrm{SCPD}_m$ radial basis function interpolant
$\Psi(z) = \sum_{i} c_i \phi(\|z - P_i\|_2) + \sum_{\alpha} d_\alpha \pi_\alpha(z)$. -/
noncomputable def scpdInterpolant (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) (z : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ i, scpdCoeffs s m φ P f (Sum.inl i) * φ ‖z - P i‖ +
    ∑ α, scpdCoeffs s m φ P f (Sum.inr α) * scpdPolyEval s m α z

theorem scpdInterpolant_def (s m : ℕ) (φ : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) (z : EuclideanSpace ℝ (Fin s)) :
    scpdInterpolant s m φ P f z =
      ∑ i, scpdCoeffs s m φ P f (Sum.inl i) * φ ‖z - P i‖ +
        ∑ α, scpdCoeffs s m φ P f (Sum.inr α) * scpdPolyEval s m α z := rfl

/-- When `scpdSaddleMatrix s m φ P` is invertible, `scpdCoeffs s m φ P f` uniquely solves
$\mathcal{M}\mathbf{c} = [\mathbf{f}; \mathbf{0}]$. -/
theorem scpdSaddleMatrix_mulVec_scpdCoeffs {s m : ℕ} {φ : ℝ → ℝ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : ι → EuclideanSpace ℝ (Fin s)}
    (hunit : IsUnit (scpdSaddleMatrix s m φ P)) (f : ι → ℝ) :
    scpdSaddleMatrix s m φ P *ᵥ scpdCoeffs s m φ P f = Sum.elim f 0 := by
  rw [scpdCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

theorem scpdCoeffs_eq_of_mulVec_eq {s m : ℕ} {φ : ℝ → ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → EuclideanSpace ℝ (Fin s)} (hunit : IsUnit (scpdSaddleMatrix s m φ P))
    {f : ι → ℝ} {v : ι ⊕ ScpdPolyIndex s m → ℝ}
    (hv : scpdSaddleMatrix s m φ P *ᵥ v = Sum.elim f 0) :
    v = scpdCoeffs s m φ P f :=
  Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (hv.trans (scpdSaddleMatrix_mulVec_scpdCoeffs hunit f).symm)

/-- **Nodal interpolation property**: `scpdInterpolant` satisfies $\Psi(P_i) = f_i$ at every
node $P_i$ whenever `scpdSaddleMatrix s m φ P` is invertible. -/
theorem scpdInterpolant_node {s m : ℕ} {φ : ℝ → ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → EuclideanSpace ℝ (Fin s)} (hunit : IsUnit (scpdSaddleMatrix s m φ P))
    (f : ι → ℝ) (i : ι) :
    scpdInterpolant s m φ P f (P i) = f i := by
  have h := scpdSaddleMatrix_mulVec_scpdCoeffs hunit f
  have helim : scpdCoeffs s m φ P f =
      Sum.elim (fun j ↦ scpdCoeffs s m φ P f (Sum.inl j))
        (fun α ↦ scpdCoeffs s m φ P f (Sum.inr α)) := by ext q; cases q <;> rfl
  rw [helim, scpdSaddleMatrix_mulVec_iff] at h; exact h.1 i

/-- **Exact polynomial reproduction**: for $m \ge 1$ and invertible `scpdSaddleMatrix s m φ P`,
`scpdInterpolant` reproduces every polynomial $p \in \mathbb{P}_{m-1}^s$ identically. -/
theorem scpdInterpolant_eq_of_mem_euclideanPolySubspace {s m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → EuclideanSpace ℝ (Fin s)}
    (hunit : IsUnit (scpdSaddleMatrix s m φ P)) {p : EuclideanSpace ℝ (Fin s) → ℝ}
    (hp : p ∈ euclideanPolySubspace s (m - 1)) (z : EuclideanSpace ℝ (Fin s)) :
    scpdInterpolant s m φ P (fun i ↦ p (P i)) z = p z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  let d : ScpdPolyIndex s (k + 1) → ℝ := (euclideanPolyBasis s k).repr ⟨p, hp⟩
  have hrepr : ∀ w, ∑ α : ScpdPolyIndex s (k + 1), d α * scpdPolyEval s (k + 1) α w = p w :=
    fun w ↦ by
      have hfun : (∑ α : MvPolynomial.PrincipalLattice s k, d α • euclideanMonomial s α.1) = p := by
        simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis] using
          congrArg (Submodule.subtype (euclideanPolySubspace s k))
            ((euclideanPolyBasis s k).sum_repr ⟨p, hp⟩)
      change ∑ α : MvPolynomial.PrincipalLattice s k, d α * euclideanMonomial s α.1 w = p w
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hfun w
  have hsol : scpdSaddleMatrix s (k + 1) φ P *ᵥ Sum.elim (0 : ι → ℝ) d =
      Sum.elim (fun i ↦ p (P i)) 0 := by
    rw [scpdSaddleMatrix_mulVec_iff]
    exact ⟨fun i ↦ by simpa using hrepr (P i), fun _ ↦ by simp⟩
  rw [scpdInterpolant_def, ← scpdCoeffs_eq_of_mulVec_eq hunit hsol]
  simp [hrepr z]

/-- Global continuity of `scpdInterpolant` whenever $\phi$ is continuous. -/
theorem continuous_scpdInterpolant {s m : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) :
    Continuous (scpdInterpolant s m φ P f) := by
  unfold scpdInterpolant
  refine (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
    (hφ.comp (continuous_id.sub continuous_const).norm)).add
    (continuous_finsetSum Finset.univ fun α _ ↦ continuous_const.mul ?_)
  cases m with
  | zero => exact Empty.elim α
  | succ k => exact (contDiff_euclideanMonomial s α.1 0).continuous

/-- Direct meshless RBF cubature rule ($\mathrm{RBFCUB}$ baseline): integrating the
$\mathrm{SCPD}_m$ RBF interpolant against weight function $w$ over domain $\Omega$. -/
noncomputable def directRbfCubature {s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (w : EuclideanSpace ℝ (Fin s) → ℝ) (m : ℕ) (φ : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) : ℝ :=
  ∫ x in Ω, scpdInterpolant s m φ P f x * w x

theorem directRbfCubature_def {s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (w : EuclideanSpace ℝ (Fin s) → ℝ) (m : ℕ) (φ : ℝ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → EuclideanSpace ℝ (Fin s)) (f : ι → ℝ) :
    directRbfCubature Ω w m φ P f = ∫ x in Ω, scpdInterpolant s m φ P f x * w x := rfl

/-- **Polynomial exactness of direct RBF cubature**: when $m \ge 1$ and `scpdSaddleMatrix` is
invertible, `directRbfCubature` integrates every $p \in \mathbb{P}_{m-1}^s$ against $w$ on
$\Omega$ identically to $\int_\Omega p(x) w(x)\,dx$. -/
theorem directRbfCubature_eq_of_mem_euclideanPolySubspace {s m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (w : EuclideanSpace ℝ (Fin s) → ℝ) {P : ι → EuclideanSpace ℝ (Fin s)}
    (hunit : IsUnit (scpdSaddleMatrix s m φ P)) {p : EuclideanSpace ℝ (Fin s) → ℝ}
    (hp : p ∈ euclideanPolySubspace s (m - 1)) :
    directRbfCubature Ω w m φ P (fun i ↦ p (P i)) = ∫ x in Ω, p x * w x := by
  rw [directRbfCubature_def, show (fun x ↦ scpdInterpolant s m φ P (fun i ↦ p (P i)) x * w x) =
    fun x ↦ p x * w x from funext fun x ↦ by
      rw [scpdInterpolant_eq_of_mem_euclideanPolySubspace hm hunit hp x]]

/-! ### 4. Rippa's Leave-One-Out Cross-Validation (LOOCV) Identity and Cost Function -/

/-- The partial $\mathrm{SCPD}_m$ RBF interpolant $\Psi^{[k]}$ fitted on the $n$ nodes
`P ∘ k.succAbove` with the $k$-th data pair $(P_k, f_k)$ removed. -/
noncomputable def partialScpdInterpolant {s n : ℕ} (m : ℕ) (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin s)) : ℝ :=
  scpdInterpolant s m φ (P ∘ k.succAbove) (f ∘ k.succAbove) z

theorem partialScpdInterpolant_def {s n : ℕ} (m : ℕ) (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin s)) :
    partialScpdInterpolant m φ P f k z =
      scpdInterpolant s m φ (P ∘ k.succAbove) (f ∘ k.succAbove) z := rfl

/-- The leave-one-out interpolation error $e_k = f_k - \Psi^{[k]}(P_k)$ at the removed node
$P_k$. -/
noncomputable def loocvError {s n : ℕ} (m : ℕ) (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  f k - partialScpdInterpolant m φ P f k (P k)

theorem loocvError_def {s n : ℕ} (m : ℕ) (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    loocvError m φ P f k = f k - partialScpdInterpolant m φ P f k (P k) := rfl

private lemma scpdSaddleMatrix_mulVec_insertNth {s m n : ℕ} (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (k : Fin (n + 1))
    (c : Fin n → ℝ) (d : ScpdPolyIndex s m → ℝ) :
    (∀ i : Fin n, (scpdSaddleMatrix s m φ P *ᵥ Sum.elim (Fin.insertNth k 0 c) d)
        (Sum.inl (k.succAbove i)) =
        (scpdSaddleMatrix s m φ (P ∘ k.succAbove) *ᵥ Sum.elim c d) (Sum.inl i)) ∧
      (∀ α : ScpdPolyIndex s m,
        (scpdSaddleMatrix s m φ P *ᵥ Sum.elim (Fin.insertNth k 0 c) d) (Sum.inr α) =
          (scpdSaddleMatrix s m φ (P ∘ k.succAbove) *ᵥ Sum.elim c d) (Sum.inr α)) := by
  have hM := scpdSaddleMatrix_mulVec_iff (s := s) (m := m) (φ := φ) (P := P)
    (c := Fin.insertNth k 0 c) (d := d)
    (r₁ := fun r ↦ (scpdSaddleMatrix s m φ P *ᵥ Sum.elim (Fin.insertNth k 0 c) d) (Sum.inl r))
    (r₂ := fun α ↦ (scpdSaddleMatrix s m φ P *ᵥ Sum.elim (Fin.insertNth k 0 c) d) (Sum.inr α))
    |>.mp (by ext q; cases q <;> rfl)
  have hMk := scpdSaddleMatrix_mulVec_iff (s := s) (m := m) (φ := φ) (P := P ∘ k.succAbove)
    (c := c) (d := d)
    (r₁ := fun i ↦ (scpdSaddleMatrix s m φ (P ∘ k.succAbove) *ᵥ Sum.elim c d) (Sum.inl i))
    (r₂ := fun α ↦ (scpdSaddleMatrix s m φ (P ∘ k.succAbove) *ᵥ Sum.elim c d) (Sum.inr α))
    |>.mp (by ext q; cases q <;> rfl)
  refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
  · rw [← hM.1 (k.succAbove i), ← hMk.1 i, Fin.sum_univ_succAbove _ k]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  · rw [← hM.2 α, ← hMk.2 α, Fin.sum_univ_succAbove _ k]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma inv_mulVec_single_diag {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (k : α) :
    (M⁻¹ *ᵥ Pi.single k (1 : ℝ)) k = M⁻¹ k k := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Sharp diagonal nonvanishing for the inverse saddle-point matrix**: when
$\mathcal{M} = \mathrm{scpdSaddleMatrix}\,s\,m\,\phi\,P$ is invertible, the $(k, k)$ diagonal entry
of $\mathcal{M}^{-1}$ is nonzero if and only if the reduced matrix $\mathcal{M}^{[k]}$ on
`P ∘ k.succAbove` is invertible. -/
theorem isUnit_partialSaddleMatrix_iff_inv_diag_ne_zero {s m n : ℕ} {φ : ℝ → ℝ}
    {P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)} (hunit : IsUnit (scpdSaddleMatrix s m φ P))
    (k : Fin (n + 1)) :
    IsUnit (scpdSaddleMatrix s m φ (P ∘ k.succAbove)) ↔
      (scpdSaddleMatrix s m φ P)⁻¹ (Sum.inl k) (Sum.inl k) ≠ 0 := by
  let M := scpdSaddleMatrix s m φ P
  let Mk := scpdSaddleMatrix s m φ (P ∘ k.succAbove)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  let e_k : Fin (n + 1) ⊕ ScpdPolyIndex s m → ℝ := Pi.single (Sum.inl k) 1
  let w : Fin (n + 1) ⊕ ScpdPolyIndex s m → ℝ := M⁻¹ *ᵥ e_k
  have hMw : M *ᵥ w = e_k := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hw_diag : w (Sum.inl k) = M⁻¹ (Sum.inl k) (Sum.inl k) := inv_mulVec_single_diag M (Sum.inl k)
  constructor
  · intro hMk hzero
    let c : Fin n → ℝ := fun j ↦ w (Sum.inl (k.succAbove j))
    let d : ScpdPolyIndex s m → ℝ := fun α ↦ w (Sum.inr α)
    have hw_ins : w = Sum.elim (Fin.insertNth k 0 c) d := by
      ext q; cases q with
      | inl r =>
        refine Fin.succAboveCases k (by simp [hw_diag.trans hzero]) (fun j ↦ by simp [c]) r
      | inr α => rfl
    have hins := scpdSaddleMatrix_mulVec_insertNth φ P k c d
    have hMk0 : Mk *ᵥ Sum.elim c d = 0 := by
      ext q; cases q with
      | inl i =>
        rw [← hins.1 i, ← hw_ins, hMw]; simp [e_k, Fin.succAbove_ne]
      | inr α =>
        rw [← hins.2 α, ← hw_ins, hMw]; simp [e_k]
    have hcd0 : Sum.elim c d = 0 :=
      Matrix.mulVec_injective_iff_isUnit.mpr hMk (hMk0.trans (Matrix.mulVec_zero Mk).symm)
    have hw0 : w = 0 := by
      rw [hw_ins]; ext q; cases q with
      | inl r =>
        refine Fin.succAboveCases k (by simp) (fun j ↦ ?_) r
        simpa using congrFun hcd0 (Sum.inl j)
      | inr α => simpa using congrFun hcd0 (Sum.inr α)
    have hk0 : (M *ᵥ w) (Sum.inl k) = e_k (Sum.inl k) := congrFun hMw (Sum.inl k)
    rw [hw0, Matrix.mulVec_zero] at hk0
    simp [e_k] at hk0
  · intro hne
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    have hv0 : Mk *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    suffices hdiff : v₁ - v₂ = 0 from sub_eq_zero.mp hdiff
    let v := v₁ - v₂
    let c : Fin n → ℝ := fun j ↦ v (Sum.inl j)
    let d : ScpdPolyIndex s m → ℝ := fun α ↦ v (Sum.inr α)
    have hv_elim : v = Sum.elim c d := by ext q; cases q <;> rfl
    change Mk *ᵥ v = 0 at hv0
    let u : Fin (n + 1) ⊕ ScpdPolyIndex s m → ℝ := Sum.elim (Fin.insertNth k 0 c) d
    let s0 : ℝ := (M *ᵥ u) (Sum.inl k)
    have hins := scpdSaddleMatrix_mulVec_insertNth φ P k c d
    have hMu : M *ᵥ u = s0 • e_k := by
      ext q; cases q with
      | inl r =>
        refine Fin.succAboveCases k (by simp [s0, e_k]) (fun i ↦ ?_) r
        have h1 := congrFun hv0 (Sum.inl i)
        rw [hv_elim, ← hins.1 i] at h1
        simpa [u, e_k, Fin.succAbove_ne] using h1
      | inr α =>
        have h2 := congrFun hv0 (Sum.inr α)
        rw [hv_elim, ← hins.2 α] at h2
        simpa [u, e_k] using h2
    have hu_eq : u = s0 • w :=
      Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hMu, Matrix.mulVec_smul, hMw])
    have hs0 : s0 = 0 := by
      have huk := congrFun hu_eq (Sum.inl k)
      have h0 : u (Sum.inl k) = 0 := by simp [u]
      rw [h0, Pi.smul_apply, smul_eq_mul, hw_diag] at huk
      exact (mul_eq_zero.mp huk.symm).resolve_right hne
    have hu0 : u = 0 := by rw [hu_eq, hs0, zero_smul]
    change v = 0; rw [hv_elim]; ext q; cases q with
    | inl j => simpa [u] using congrFun hu0 (Sum.inl (k.succAbove j))
    | inr α => simpa [u] using congrFun hu0 (Sum.inr α)

/-- In the SPD case ($m = 0$), every diagonal entry of the inverse Gram matrix is strictly
positive. -/
theorem pos_inv_diag_scpdSaddleMatrix_zero {s n : ℕ} {φ : ℝ → ℝ} (hφ : IsSPDProfile s φ)
    {P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)} (hP : Function.Injective P) (k : Fin (n + 1)) :
    0 < (scpdSaddleMatrix s 0 φ P)⁻¹ (Sum.inl k) (Sum.inl k) := by
  let M := scpdSaddleMatrix s 0 φ P
  have hunit : IsUnit M := isUnit_scpdSaddleMatrix ((isSCPDOfOrder_zero s φ).mpr hφ) hP
    (fun h ↦ (Nat.not_succ_le_zero 0 h).elim)
  let e_k : Fin (n + 1) ⊕ ScpdPolyIndex s 0 → ℝ := Pi.single (Sum.inl k) 1
  let w : Fin (n + 1) ⊕ ScpdPolyIndex s 0 → ℝ := M⁻¹ *ᵥ e_k
  have hMw : M *ᵥ w = e_k := by
    dsimp [w]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hunit), Matrix.one_mulVec]
  have hw_ne : (fun i ↦ w (Sum.inl i)) ≠ 0 := fun hc0 ↦ by
    have hw0 : w = 0 := by
      ext q; cases q with | inl i => exact congrFun hc0 i | inr α => exact Empty.elim α
    have hk0 : (M *ᵥ w) (Sum.inl k) = e_k (Sum.inl k) := congrFun hMw (Sum.inl k)
    rw [hw0, Matrix.mulVec_zero] at hk0
    simp [e_k] at hk0
  have hpos := (hφ.posDef_gram hP).dotProduct_mulVec_pos hw_ne
  have hquad : ((fun i ↦ w (Sum.inl i)) ⬝ᵥ
      ((scpdKernelMatrix φ P) *ᵥ fun i ↦ w (Sum.inl i))) = M⁻¹ (Sum.inl k) (Sum.inl k) := by
    have hmul : (scpdKernelMatrix φ P) *ᵥ (fun i ↦ w (Sum.inl i)) =
        fun i ↦ (M *ᵥ w) (Sum.inl i) := by
      ext i
      have hw_elim : w = Sum.elim (fun j ↦ w (Sum.inl j)) (fun α ↦ w (Sum.inr α)) := by
        ext q; cases q <;> rfl
      have h1 := ((scpdSaddleMatrix_mulVec_iff (s := s) (m := 0) (φ := φ) (P := P)
        (c := fun j ↦ w (Sum.inl j)) (d := fun α ↦ w (Sum.inr α))
        (r₁ := fun r ↦ (M *ᵥ w) (Sum.inl r)) (r₂ := fun α ↦ (M *ᵥ w) (Sum.inr α))).mp
        (by rw [← hw_elim]; ext q; cases q <;> rfl)).1 i
      simp only [scpdPolyEval_zero, mul_zero, Finset.sum_const_zero, add_zero] at h1
      change ∑ j : Fin (n + 1), φ ‖P i - P j‖ * w (Sum.inl j) = (M *ᵥ w) (Sum.inl i)
      rw [← h1]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hmul]
    simp only [dotProduct, hMw, e_k]
    have hsum : (∑ x : Fin (n + 1), w (Sum.inl x) *
        (Pi.single (Sum.inl k) (1 : ℝ) : Fin (n + 1) ⊕ ScpdPolyIndex s 0 → ℝ) (Sum.inl x)) =
        w (Sum.inl k) := by
      simp [Pi.single_apply]
    rw [hsum]; exact inv_mulVec_single_diag M (Sum.inl k)
  exact hquad ▸ hpos

private lemma isPolyUnisolventOn_zero_nonempty {s m : ℕ}
    (Q : Fin (m + 1) → EuclideanSpace ℝ (Fin s)) : IsPolyUnisolventOn s 0 Q := by
  intro p hp hvan
  have hrepr : ∀ z, ∑ α : MvPolynomial.PrincipalLattice s 0,
      (euclideanPolyBasis s 0).repr ⟨p, hp⟩ α * euclideanMonomial s α.1 z = p z := fun z ↦ by
    have hfun : (∑ α : MvPolynomial.PrincipalLattice s 0,
        (euclideanPolyBasis s 0).repr ⟨p, hp⟩ α • euclideanMonomial s α.1) = p := by
      simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis] using
        congrArg (Submodule.subtype (euclideanPolySubspace s 0))
          ((euclideanPolyBasis s 0).sum_repr ⟨p, hp⟩)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hfun z
  have h0 := hrepr (Q 0)
  rw [hvan 0] at h0
  have hα0 : ∀ α : MvPolynomial.PrincipalLattice s 0, α.1 = 0 := fun α ↦
    funext fun j ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans α.2)
  ext z
  rw [← hrepr z]
  simpa [hα0] using h0

/-- For $\mathrm{SCPD}_1$ profiles (such as MultiQuadrics) on at least $n + 2 \ge 2$ distinct nodes,
every leave-one-out submatrix is invertible and every diagonal entry of $\mathcal{M}^{-1}$ is
nonzero unconditionally. -/
theorem inv_diag_ne_zero_scpdSaddleMatrix_one {s n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSCPDOfOrder s 1 φ) {P : Fin (n + 2) → EuclideanSpace ℝ (Fin s)}
    (hP : Function.Injective P) (k : Fin (n + 2)) :
    IsUnit (scpdSaddleMatrix s 1 φ (P ∘ k.succAbove)) ∧
      (scpdSaddleMatrix s 1 φ P)⁻¹ (Sum.inl k) (Sum.inl k) ≠ 0 := by
  have hunitFull : IsUnit (scpdSaddleMatrix s 1 φ P) :=
    isUnit_scpdSaddleMatrix hφ hP fun _ ↦ isPolyUnisolventOn_zero_nonempty P
  have hunitPartial : IsUnit (scpdSaddleMatrix s 1 φ (P ∘ k.succAbove)) :=
    isUnit_scpdSaddleMatrix hφ (hP.comp (Fin.succAbove_right_injective))
      fun _ ↦ isPolyUnisolventOn_zero_nonempty (P ∘ k.succAbove)
  exact ⟨hunitPartial,
    (isUnit_partialSaddleMatrix_iff_inv_diag_ne_zero hunitFull k).mp hunitPartial⟩

/-- **Rippa's LOOCV Formula**: whenever $\phi$ is $\mathrm{SCPD}_m$, $P$ is injective, and
$P^{[k]} = P \circ k.\mathrm{succAbove}$ is $\mathbb{P}_{m-1}^s$-unisolvent (when $m \ge 1$), the
leave-one-out error equals $e_k = c_k / \mathcal{M}^{-1}_{kk}$. -/
theorem loocvError_eq_coeff_div_inv_diag {s m n : ℕ} {φ : ℝ → ℝ} (hφ : IsSCPDOfOrder s m φ)
    {P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)} (hP : Function.Injective P)
    (f : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (huni : 1 ≤ m → IsPolyUnisolventOn s (m - 1) (P ∘ k.succAbove)) :
    loocvError m φ P f k =
      scpdCoeffs s m φ P f (Sum.inl k) /
        (scpdSaddleMatrix s m φ P)⁻¹ (Sum.inl k) (Sum.inl k) := by
  let M := scpdSaddleMatrix s m φ P
  let Mk := scpdSaddleMatrix s m φ (P ∘ k.succAbove)
  have huniFull : 1 ≤ m → IsPolyUnisolventOn s (m - 1) P := fun hm p hp hvan ↦
    huni hm p hp fun j ↦ hvan (k.succAbove j)
  have hunitFull : IsUnit M := isUnit_scpdSaddleMatrix hφ hP huniFull
  have hunitPartial : IsUnit Mk :=
    isUnit_scpdSaddleMatrix hφ (hP.comp Fin.succAbove_right_injective) huni
  have hdiag_ne : M⁻¹ (Sum.inl k) (Sum.inl k) ≠ 0 :=
    (isUnit_partialSaddleMatrix_iff_inv_diag_ne_zero hunitFull k).mp hunitPartial
  let cFull := scpdCoeffs s m φ P f
  let cPart := scpdCoeffs s m φ (P ∘ k.succAbove) (f ∘ k.succAbove)
  let e_k : Fin (n + 1) ⊕ ScpdPolyIndex s m → ℝ := Pi.single (Sum.inl k) 1
  let w : Fin (n + 1) ⊕ ScpdPolyIndex s m → ℝ := M⁻¹ *ᵥ e_k
  have hMw : M *ᵥ w = e_k := by
    dsimp [w]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hunitFull), Matrix.one_mulVec]
  have hw_diag : w (Sum.inl k) = M⁻¹ (Sum.inl k) (Sum.inl k) := inv_mulVec_single_diag M (Sum.inl k)
  have hMcFull : M *ᵥ cFull = Sum.elim f 0 := scpdSaddleMatrix_mulVec_scpdCoeffs hunitFull f
  let ekVal := f k - partialScpdInterpolant m φ P f k (P k)
  let cAug : Fin (n + 1) ⊕ ScpdPolyIndex s m → ℝ :=
    Sum.elim (Fin.insertNth k 0 fun j ↦ cPart (Sum.inl j)) (fun α ↦ cPart (Sum.inr α))
  have hMcPart : M *ᵥ cAug =
      Sum.elim (Function.update f k (partialScpdInterpolant m φ P f k (P k))) 0 := by
    have hsys := scpdSaddleMatrix_mulVec_scpdCoeffs hunitPartial (f ∘ k.succAbove)
    have hins := scpdSaddleMatrix_mulVec_insertNth φ P k
      (fun j ↦ cPart (Sum.inl j)) (fun α ↦ cPart (Sum.inr α))
    have hcPart_elim : Sum.elim (fun j ↦ cPart (Sum.inl j)) (fun α ↦ cPart (Sum.inr α)) =
        cPart := by ext q; cases q <;> rfl
    ext q; cases q with
    | inl i =>
      refine Fin.succAboveCases k ?_ (fun j ↦ ?_) i
      · simp only [Function.update_self, Sum.elim_inl, partialScpdInterpolant_def,
          scpdInterpolant_def]
        have hm := (scpdSaddleMatrix_mulVec_iff (s := s) (m := m) (φ := φ) (P := P)
          (c := Fin.insertNth k 0 fun j ↦ cPart (Sum.inl j)) (d := fun α ↦ cPart (Sum.inr α))
          (r₁ := fun r ↦ (M *ᵥ cAug) (Sum.inl r))
          (r₂ := fun α ↦ (M *ᵥ cAug) (Sum.inr α))).mp (by ext q; cases q <;> rfl)
        rw [← hm.1 k, Fin.sum_univ_succAbove _ k]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; rfl
      · rw [Sum.elim_inl, Function.update_of_ne (Fin.succAbove_ne k j)]
        have hj := congrFun hsys (Sum.inl j)
        change (M *ᵥ cAug) (Sum.inl (k.succAbove j)) = (f ∘ k.succAbove) j
        change (M *ᵥ Sum.elim (Fin.insertNth k 0 fun j ↦ cPart (Sum.inl j))
          (fun α ↦ cPart (Sum.inr α))) (Sum.inl (k.succAbove j)) = (f ∘ k.succAbove) j
        rw [hins.1 j, hcPart_elim]
        exact hj
    | inr α =>
      have hα := congrFun hsys (Sum.inr α)
      change (M *ᵥ cAug) (Sum.inr α) = 0
      change (M *ᵥ Sum.elim (Fin.insertNth k 0 fun j ↦ cPart (Sum.inl j))
        (fun α ↦ cPart (Sum.inr α))) (Sum.inr α) = 0
      rw [hins.2 α, hcPart_elim]
      exact hα
  have hdiff : M *ᵥ (cFull - cAug) = ekVal • e_k := by
    rw [Matrix.mulVec_sub, hMcFull, hMcPart]
    ext q; cases q with
    | inl i =>
      rcases eq_or_ne i k with rfl | hik
      · simp only [Pi.sub_apply, Sum.elim_inl, Function.update_self, ekVal, e_k,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      · simp only [Pi.sub_apply, Sum.elim_inl, Function.update_of_ne hik, sub_self, e_k,
          Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Sum.inl_injective.ne hik), mul_zero]
    | inr α =>
      simp only [Pi.sub_apply, Sum.elim_inr, Pi.zero_apply, sub_self, e_k, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_of_ne Sum.inr_ne_inl, mul_zero]
  have hvec_eq : cFull - cAug = ekVal • w :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunitFull (by rw [hdiff, Matrix.mulVec_smul, hMw])
  have hk_entry := congrFun hvec_eq (Sum.inl k)
  have hcAug_k : cAug (Sum.inl k) = 0 := by simp [cAug]
  rw [Pi.sub_apply, hcAug_k, sub_zero, Pi.smul_apply, smul_eq_mul, hw_diag] at hk_entry
  rw [loocvError_def]
  exact eq_div_of_mul_eq hdiag_ne hk_entry.symm

/-- The $\ell^\infty$ LOOCV cost function
$\mathrm{LOOCV} = \max_{k=1,\dots,n+1} |c_k / \mathcal{M}^{-1}_{kk}|$ minimized to select the
shape parameter $\varepsilon$. -/
noncomputable def loocvCost {s n : ℕ} (m : ℕ) (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
    |scpdCoeffs s m φ P f (Sum.inl k) / (scpdSaddleMatrix s m φ P)⁻¹ (Sum.inl k) (Sum.inl k)|

theorem loocvCost_def {s n : ℕ} (m : ℕ) (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ) :
    loocvCost m φ P f = Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
      |scpdCoeffs s m φ P f (Sum.inl k) /
        (scpdSaddleMatrix s m φ P)⁻¹ (Sum.inl k) (Sum.inl k)| := rfl

/-- Exact equivalence between Rippa's fast algebraic cost `loocvCost` and the maximum actual
leave-one-out error `max_k |f_k - Ψ^{[k]}(P_k)|`. -/
theorem loocvCost_eq_sup_abs_loocvError {s m n : ℕ} {φ : ℝ → ℝ} (hφ : IsSCPDOfOrder s m φ)
    {P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)} (hP : Function.Injective P)
    (f : Fin (n + 1) → ℝ)
    (huni : 1 ≤ m → ∀ k : Fin (n + 1), IsPolyUnisolventOn s (m - 1) (P ∘ k.succAbove)) :
    loocvCost m φ P f = Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
      |loocvError m φ P f k| := by
  rw [loocvCost_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  rw [loocvError_eq_coeff_div_inv_diag hφ hP f k (fun hm ↦ huni hm k)]

/-! ### 5. BLOOCV Radial Basis Function Partition of Unity Method (RBF-PUM) -/

/-- A partition of unity $\{w_j\}_{j=1}^p$ subordinate to an open cover $\{\Omega_j\}_{j=1}^p$
of $\Omega \subset \mathbb{R}^s$: each $\Omega_j$ is open, $\Omega \subseteq \bigcup_j \Omega_j$,
each $w_j$ is continuous and nonnegative with $\mathrm{supp}(w_j) \subseteq \Omega_j$, and
$\sum_j w_j(P) = 1$ for every $P \in \Omega$. -/
def IsRbfPartitionOfUnity {s p : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s)))
    (w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ) : Prop :=
  (∀ j, IsOpen (Subdomain j)) ∧ Ω ⊆ ⋃ j, Subdomain j ∧ (∀ j, Continuous (w j)) ∧
    (∀ j P, 0 ≤ w j P) ∧ (∀ j, Function.support (w j) ⊆ Subdomain j) ∧
    (∀ P ∈ Ω, ∑ j, w j P = 1)

theorem isRbfPartitionOfUnity_def {s p : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s)))
    (w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ) :
    IsRbfPartitionOfUnity Ω Subdomain w =
      ((∀ j, IsOpen (Subdomain j)) ∧ Ω ⊆ ⋃ j, Subdomain j ∧ (∀ j, Continuous (w j)) ∧
        (∀ j P, 0 ≤ w j P) ∧ (∀ j, Function.support (w j) ⊆ Subdomain j) ∧
        (∀ P ∈ Ω, ∑ j, w j P = 1)) := rfl

/-- Local scattered point set $X_j = X \cap \Omega_j$ in the $j$-th PUM subdomain. -/
noncomputable def pumLocalNodes {s : ℕ} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (Subdomain : Set (EuclideanSpace ℝ (Fin s))) : Finset (EuclideanSpace ℝ (Fin s)) := by
  classical exact X.filter (· ∈ Subdomain)

theorem pumLocalNodes_mem_iff {s : ℕ} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (Subdomain : Set (EuclideanSpace ℝ (Fin s))) (q : EuclideanSpace ℝ (Fin s)) :
    q ∈ pumLocalNodes X Subdomain ↔ q ∈ X ∧ q ∈ Subdomain := by
  classical simp [pumLocalNodes]

/-- Local SPD RBF interpolant $\Psi_j$ on subdomain $\Omega_j$ fitted to $(X_j, f|_{X_j})$
with local SPD radial profile $\phi_j$. -/
noncomputable def pumLocalInterpolant {s p : ℕ}
    (Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s)))
    (φ : Fin p → ℝ → ℝ) (X : Finset (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (j : Fin p) (P : EuclideanSpace ℝ (Fin s)) : ℝ :=
  scpdInterpolant s 0 (φ j) (fun q : pumLocalNodes X (Subdomain j) ↦ q.1)
    (fun q : pumLocalNodes X (Subdomain j) ↦ f q.1) P

theorem pumLocalInterpolant_def {s p : ℕ}
    (Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s)))
    (φ : Fin p → ℝ → ℝ) (X : Finset (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (j : Fin p) (P : EuclideanSpace ℝ (Fin s)) :
    pumLocalInterpolant Subdomain φ X f j P =
      scpdInterpolant s 0 (φ j) (fun q : pumLocalNodes X (Subdomain j) ↦ q.1)
        (fun q : pumLocalNodes X (Subdomain j) ↦ f q.1) P := rfl

/-- Global RBF-PUM interpolant $\Psi(P) = \sum_{j=1}^p \Psi_j(P) w_j(P)$ gluing local SPD RBF
interpolants via a partition of unity $\{w_j\}$. -/
noncomputable def rbfPumInterpolant {s p : ℕ}
    (Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s)))
    (w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ) (φ : Fin p → ℝ → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin s))) (f : EuclideanSpace ℝ (Fin s) → ℝ)
    (P : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ j : Fin p, pumLocalInterpolant Subdomain φ X f j P * w j P

theorem rbfPumInterpolant_def {s p : ℕ}
    (Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s)))
    (w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ) (φ : Fin p → ℝ → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin s))) (f : EuclideanSpace ℝ (Fin s) → ℝ)
    (P : EuclideanSpace ℝ (Fin s)) :
    rbfPumInterpolant Subdomain w φ X f P =
      ∑ j : Fin p, pumLocalInterpolant Subdomain φ X f j P * w j P := rfl

/-- **Global nodal interpolation for RBF-PUM**: if $X \subseteq \Omega$, $\{w_j\}$ is a partition
of unity on $\Omega$, and each $\phi_j$ is SPD on $\mathbb{R}^s$, then $\Psi(P_0) = f(P_0)$ for
every $P_0 \in X$. -/
theorem rbfPumInterpolant_node {s p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin s))}
    {Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s))}
    {w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ} (hw : IsRbfPartitionOfUnity Ω Subdomain w)
    {φ : Fin p → ℝ → ℝ} (hφ : ∀ j, IsSPDProfile s (φ j))
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : (X : Set _) ⊆ Ω)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) {P₀ : EuclideanSpace ℝ (Fin s)} (hP₀ : P₀ ∈ X) :
    rbfPumInterpolant Subdomain w φ X f P₀ = f P₀ := by
  rw [rbfPumInterpolant_def]
  have hterm : ∀ j : Fin p, pumLocalInterpolant Subdomain φ X f j P₀ * w j P₀ = f P₀ * w j P₀ :=
    fun j ↦ by
      by_cases hj : P₀ ∈ Subdomain j
      · have hmem : P₀ ∈ pumLocalNodes X (Subdomain j) :=
          (pumLocalNodes_mem_iff X (Subdomain j) P₀).mpr ⟨hP₀, hj⟩
        have hunit : IsUnit (scpdSaddleMatrix s 0 (φ j)
            (fun q : pumLocalNodes X (Subdomain j) ↦ q.1)) :=
          isUnit_scpdSaddleMatrix ((isSCPDOfOrder_zero s (φ j)).mpr (hφ j)) Subtype.coe_injective
            fun h ↦ (Nat.not_succ_le_zero 0 h).elim
        have hnode := scpdInterpolant_node hunit (fun q : pumLocalNodes X (Subdomain j) ↦ f q.1)
          ⟨P₀, hmem⟩
        rw [pumLocalInterpolant_def, hnode]
      · have hw0 : w j P₀ = 0 := by by_contra hne; exact hj (hw.2.2.2.2.1 j hne)
        simp [hw0]
  simp_rw [hterm, ← Finset.mul_sum, hw.2.2.2.2.2 P₀ (hX hP₀), mul_one]

/-- **Global-from-local pointwise error bound for RBF-PUM**: for any $P \in \Omega$, if every
active subdomain $j$ (with $P \in \Omega_j$) satisfies $|f(P) - \Psi_j(P)| \le E$, then
$|f(P) - \Psi(P)| \le E$. -/
theorem abs_sub_rbfPumInterpolant_le {s p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin s))}
    {Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s))}
    {w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ} (hw : IsRbfPartitionOfUnity Ω Subdomain w)
    (φ : Fin p → ℝ → ℝ) (X : Finset (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → ℝ) {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) {E : ℝ}
    (hlocal : ∀ j, P ∈ Subdomain j → |f P - pumLocalInterpolant Subdomain φ X f j P| ≤ E) :
    |f P - rbfPumInterpolant Subdomain w φ X f P| ≤ E := by
  have hsum_eq : f P - rbfPumInterpolant Subdomain w φ X f P =
      ∑ j : Fin p, (f P - pumLocalInterpolant Subdomain φ X f j P) * w j P := by
    rw [rbfPumInterpolant_def]
    have h1 : f P = ∑ j : Fin p, f P * w j P := by
      rw [← Finset.mul_sum, hw.2.2.2.2.2 P hP, mul_one]
    conv_lhs => arg 1; rw [h1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  calc
    |∑ j : Fin p, (f P - pumLocalInterpolant Subdomain φ X f j P) * w j P|
        ≤ ∑ j : Fin p, |(f P - pumLocalInterpolant Subdomain φ X f j P) * w j P| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin p, |f P - pumLocalInterpolant Subdomain φ X f j P| * w j P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw.2.2.2.1 j P)]
    _ ≤ ∑ j : Fin p, E * w j P := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : P ∈ Subdomain j
          · exact mul_le_mul_of_nonneg_right (hlocal j hj) (hw.2.2.2.1 j P)
          · have hw0 : w j P = 0 := by by_contra hne; exact hj (hw.2.2.2.2.1 j hne)
            simp [hw0]
    _ = E := by rw [← Finset.mul_sum, hw.2.2.2.2.2 P hP, mul_one]

/-- Continuity inheritance for `rbfPumInterpolant`: when the partition of unity weights $w_j$ and
local SPD radial profiles $\phi_j$ are continuous, the global RBF-PUM interpolant is continuous. -/
theorem continuous_rbfPumInterpolant {s p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin s))}
    {Subdomain : Fin p → Set (EuclideanSpace ℝ (Fin s))}
    {w : Fin p → EuclideanSpace ℝ (Fin s) → ℝ} (hw : IsRbfPartitionOfUnity Ω Subdomain w)
    {φ : Fin p → ℝ → ℝ} (hφ : ∀ j, Continuous (φ j))
    (X : Finset (EuclideanSpace ℝ (Fin s))) (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    Continuous (rbfPumInterpolant Subdomain w φ X f) := by
  unfold rbfPumInterpolant
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_scpdInterpolant (hφ j) _ _).mul (hw.2.2.1 j)

/-- Ordered nodal indexing for local subdomain $X_j = X \cap \Omega_j$ of cardinality
$N_j = |X_j|$. -/
noncomputable def pumLocalNodeVec {s : ℕ} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (Subdomain : Set (EuclideanSpace ℝ (Fin s))) :
    Fin (pumLocalNodes X Subdomain).card → EuclideanSpace ℝ (Fin s) :=
  fun i ↦ ((pumLocalNodes X Subdomain).equivFin.symm i).1

theorem pumLocalNodeVec_injective {s : ℕ} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (Subdomain : Set (EuclideanSpace ℝ (Fin s))) :
    Function.Injective (pumLocalNodeVec X Subdomain) :=
  Subtype.coe_injective.comp (pumLocalNodes X Subdomain).equivFin.symm.injective

/-- Local BLOOCV leave-one-out error $e_k^j$ on subdomain $\Omega_j$ when $|X_j| = n + 1$. -/
noncomputable def bloocvLocalError {s n : ℕ} (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  loocvError 0 φ P f k

/-- **Local BLOOCV Rippa identity**: for any SPD profile $\phi_j$ and injective subdomain nodes
$P^j : \mathrm{Fin}\,(n + 1) \to \mathbb{R}^s$,
$e_k^j = c_k^j / (A_j^{-1})_{kk}$. -/
theorem bloocvLocalError_eq_coeff_div_inv_diag {s n : ℕ} {φ : ℝ → ℝ} (hφ : IsSPDProfile s φ)
    {P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)} (hP : Function.Injective P)
    (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    bloocvLocalError φ P f k =
      scpdCoeffs s 0 φ P f (Sum.inl k) /
        (scpdSaddleMatrix s 0 φ P)⁻¹ (Sum.inl k) (Sum.inl k) :=
  loocvError_eq_coeff_div_inv_diag ((isSCPDOfOrder_zero s φ).mpr hφ) hP f k
    fun h ↦ (Nat.not_succ_le_zero 0 h).elim

/-- Local BLOOCV cost function
$\mathrm{LOOCV}_j(\varepsilon, \delta) = \max_{k=1,\dots,N_j} |c_k^j / (A_j^{-1})_{kk}|$. -/
noncomputable def bloocvLocalCost {s n : ℕ} (φ : ℝ → ℝ)
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)) (f : Fin (n + 1) → ℝ) : ℝ :=
  loocvCost 0 φ P f

/-- Exact equivalence between `bloocvLocalCost` and the maximum local BLOOCV leave-one-out
error $\max_k |e_k^j|$. -/
theorem bloocvLocalCost_eq_sup_abs_bloocvLocalError {s n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsSPDProfile s φ) {P : Fin (n + 1) → EuclideanSpace ℝ (Fin s)}
    (hP : Function.Injective P) (f : Fin (n + 1) → ℝ) :
    bloocvLocalCost φ P f = Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
      |bloocvLocalError φ P f k| :=
  loocvCost_eq_sup_abs_loocvError ((isSCPDOfOrder_zero s φ).mpr hφ) hP f
    fun h ↦ (Nat.not_succ_le_zero 0 h).elim

end Papers.arxiv_2307_07203

end


