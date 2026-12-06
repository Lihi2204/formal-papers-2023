module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235v2, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Papers.arxiv_2304_09235.Defs

/-!
# Affine ParaOpt Setting, Kronecker System Matrices, and Error Dynamics (`arXiv:2304.09235v2`)

Formalizes Assumption 3.1 and its implications from Section 3.1 (together with the space–time
Kronecker representation from Section 4.2) of Bouillon, Samaey, and Meerbergen,
*Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt*
(`arXiv:2304.09235v2`), under standard Lean axioms.

## Main declarations

- `IsAffineForwardPropagator`, `IsAffineAdjointPropagator`: Assumption 3.1 (Equations (3.1a–d)).
- `subdiagNeg`, `lastDiagUnit`, `affineSystemMatrix`, `trackingSystemMatrix`,
  `terminalSystemMatrix`, `affineRhsVec`: space–time Kronecker matrices `B`, `E`, and `A`
  (Equations (3.3) and (4.2)) and affine right-hand side vector `b`.
- `affineSystemMatrix_eq_paraOptJacobianMatrix`,
  `paraOptMatchingResidual_eq_affineSystemMatrix_mulVec_sub`,
  `paraOptMatchingResidual_eq_zero_iff`: equivalence between the partitioned constant-coefficient
  Jacobian and the Kronecker matrix `A`, and reduction `f(x) = A x - b`.
- `paraOptIterMatrix`, `paraOptLinearStep`, `paraOpt_inexact_newton_iff_linear_step`,
  `paraOpt_error_step`, `paraOpt_error_pow`: ParaOpt iteration matrix `S = I - Ã⁻¹ A`, linear
  fixed-point iteration `x^k = S x^{k-1} + Ã⁻¹ b` (Equations (3.4)–(3.5)), and exact error
  propagation `e^k = S e^{k-1} = S^k e^0` (Equation (3.6)).

## Source correspondence

- `src/conv/setting.tex`.
- `src/diag/linear.tex`.
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix Kronecker

/-! ### Section 3.1: Assumption 3.1 (affine propagators), Kronecker matrices, and error dynamics -/

/-- Forward propagator affinity `P(y, λ̂) = Φ_P y - Ψ_P λ̂ + b_P` (Assumption 3.1, Eq. (3.1a,c)). -/
def IsAffineForwardPropagator {M : ℕ} (ΦP ΨP : Matrix (Fin M) (Fin M) ℝ) (bP : Fin M → ℝ)
    (P : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) : Prop :=
  ∀ y lam : Fin M → ℝ, P y lam = ΦP *ᵥ y - ΨP *ᵥ lam + bP

@[simp] theorem isAffineForwardPropagator_iff {M : ℕ} (ΦP ΨP : Matrix (Fin M) (Fin M) ℝ)
    (bP : Fin M → ℝ) (P : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) :
    IsAffineForwardPropagator ΦP ΨP bP P ↔
      ∀ y lam : Fin M → ℝ, P y lam = ΦP *ᵥ y - ΨP *ᵥ lam + bP := by rfl

/-- Backward adjoint propagator affinity `Q(y, λ̂) = Ψ_Q y + Φ_Q λ̂ + b_Q`
(Assumption 3.1, Eq. (3.1b,d)). -/
def IsAffineAdjointPropagator {M : ℕ} (ΦQ ΨQ : Matrix (Fin M) (Fin M) ℝ) (bQ : Fin M → ℝ)
    (Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) : Prop :=
  ∀ y lam : Fin M → ℝ, Q y lam = ΨQ *ᵥ y + ΦQ *ᵥ lam + bQ

@[simp] theorem isAffineAdjointPropagator_iff {M : ℕ} (ΦQ ΨQ : Matrix (Fin M) (Fin M) ℝ)
    (bQ : Fin M → ℝ) (Q : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) :
    IsAffineAdjointPropagator ΦQ ΨQ bQ Q ↔
      ∀ y lam : Fin M → ℝ, Q y lam = ΨQ *ᵥ y + ΦQ *ᵥ lam + bQ := by rfl

/-- Negated first-subdiagonal shift matrix `B = -L_{L̂}` having `-1` on its first subdiagonal
(`src/diag/linear.tex:16`). -/
def subdiagNeg (Lhat : ℕ) {R : Type*} [Ring R] : Matrix (Fin Lhat) (Fin Lhat) R :=
  -Matrix.subdiagShift Lhat

theorem subdiagNeg_def (Lhat : ℕ) {R : Type*} [Ring R] :
    (subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) R) = -Matrix.subdiagShift Lhat := by rfl

@[simp] theorem subdiagNeg_apply (Lhat : ℕ) {R : Type*} [Ring R] (i j : Fin Lhat) :
    (subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) R) i j =
      if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  rw [subdiagNeg_def, Matrix.neg_apply, Matrix.subdiagShift_apply]
  split_ifs <;> simp

/-- Bottom-right corner matrix unit `E = E_{L̂-1, L̂-1}` (`src/diag/linear.tex:16`, Eq. (6.1)). -/
def lastDiagUnit (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Zero R] [One R] :
    Matrix (Fin Lhat) (Fin Lhat) R :=
  Matrix.single (lastTimeIdx Lhat) (lastTimeIdx Lhat) 1

theorem lastDiagUnit_def (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Zero R] [One R] :
    (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) R) =
      Matrix.single (lastTimeIdx Lhat) (lastTimeIdx Lhat) 1 := by rfl

@[simp] theorem lastDiagUnit_apply (Lhat : ℕ) [NeZero Lhat] {R : Type*} [Zero R] [One R]
    (i j : Fin Lhat) :
    (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) R) i j =
      if i = lastTimeIdx Lhat ∧ j = lastTimeIdx Lhat then 1 else 0 := by
  rw [lastDiagUnit_def, Matrix.single_apply]
  by_cases h : lastTimeIdx Lhat = i ∧ lastTimeIdx Lhat = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (i = lastTimeIdx Lhat ∧ j = lastTimeIdx Lhat) :=
      fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- Space–time Kronecker system matrix (Equations (3.3) & (4.2)):
`[[I ⊗ I + B ⊗ Φ_P, I ⊗ Ψ_P], [-I ⊗ Ψ_Q + E ⊗ (Ψ_Q - dQhat), I ⊗ I + Bᵀ ⊗ Φ_Q]]`. -/
def affineSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ dQhat : Matrix (Fin M) (Fin M) ℝ) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ :=
  Matrix.fromBlocks
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
      subdiagNeg Lhat ⊗ₖ ΦP)
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ ΨP)
    (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ ΨQ) +
      lastDiagUnit Lhat ⊗ₖ (ΨQ - dQhat))
    ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
      (subdiagNeg Lhat)ᵀ ⊗ₖ ΦQ)

theorem affineSystemMatrix_def (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ dQhat : Matrix (Fin M) (Fin M) ℝ) :
    affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat =
      Matrix.fromBlocks
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
          subdiagNeg Lhat ⊗ₖ ΦP)
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ ΨP)
        (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ ΨQ) +
          lastDiagUnit Lhat ⊗ₖ (ΨQ - dQhat))
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
          (subdiagNeg Lhat)ᵀ ⊗ₖ ΦQ) := by rfl

/-- Tracking affine system matrix (`dQhat = Ψ_Q`, so the `E ⊗ (Ψ_Q - dQhat)` perturbation
vanishes identically). -/
def trackingSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ : Matrix (Fin M) (Fin M) ℝ) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ :=
  affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ ΨQ

theorem trackingSystemMatrix_def (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ : Matrix (Fin M) (Fin M) ℝ) :
    trackingSystemMatrix Lhat ΦP ΦQ ΨP ΨQ = affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ ΨQ := by rfl

theorem trackingSystemMatrix_eq_fromBlocks (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ : Matrix (Fin M) (Fin M) ℝ) :
    trackingSystemMatrix Lhat ΦP ΦQ ΨP ΨQ =
      Matrix.fromBlocks
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
          subdiagNeg Lhat ⊗ₖ ΦP)
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ ΨP)
        (-((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ ΨQ))
        ((1 : Matrix (Fin Lhat) (Fin Lhat) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) +
          (subdiagNeg Lhat)ᵀ ⊗ₖ ΦQ) := by
  rw [trackingSystemMatrix_def, affineSystemMatrix_def, sub_self, Matrix.kronecker_zero, add_zero]

/-- Terminal-cost affine system matrix (`dQhat = I_M`). -/
def terminalSystemMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ : Matrix (Fin M) (Fin M) ℝ) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ :=
  affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ 1

theorem terminalSystemMatrix_def (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ : Matrix (Fin M) (Fin M) ℝ) :
    terminalSystemMatrix Lhat ΦP ΦQ ΨP ΨQ = affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ 1 := by rfl

/-- Exact equality between the Kronecker matrix `affineSystemMatrix` (Eq. (4.2)) and the
constant-coefficient Jacobian `paraOptJacobianMatrix` (Eqs. (2.5) & (3.3)). -/
theorem affineSystemMatrix_eq_paraOptJacobianMatrix (Lhat : ℕ) [NeZero Lhat] {M : ℕ}
    (ΦP ΦQ ΨP ΨQ dQhat : Matrix (Fin M) (Fin M) ℝ) :
    affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat =
      paraOptJacobianMatrix (fun _ ↦ ΦP) (fun _ ↦ -ΨP) (fun _ ↦ ΨQ) (fun _ ↦ ΦQ) dQhat := by
  ext (⟨l, m⟩ | ⟨l, m⟩) (⟨l', m'⟩ | ⟨l', m'⟩)
  · simp only [affineSystemMatrix_def, paraOptJacobianMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, subdiagNeg_apply,
      Matrix.of_apply, Prod.mk.injEq]
    by_cases hl : l = l'
    · subst hl
      by_cases hm : m = m' <;> simp [hm]
    · by_cases hsub : (l : ℕ) = (l' : ℕ) + 1 <;> simp [hl, hsub]
  · simp only [affineSystemMatrix_def, paraOptJacobianMatrix_def, Matrix.fromBlocks_apply₁₂,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.neg_apply, Matrix.of_apply, neg_neg]
    by_cases hl : l = l' <;> simp [hl]
  · simp only [affineSystemMatrix_def, paraOptJacobianMatrix_def, Matrix.fromBlocks_apply₂₁,
      Matrix.add_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      lastDiagUnit_apply, Matrix.sub_apply, Matrix.of_apply]
    by_cases hl : l = l'
    · subst hl
      by_cases hlt : (l : ℕ) + 1 < Lhat
      · have hlast : l ≠ lastTimeIdx Lhat := by
          intro h
          have hv := congrArg Fin.val h
          rw [val_lastTimeIdx] at hv
          omega
        simp [hlt, hlast]
      · have hlast : l = lastTimeIdx Lhat := by
          apply Fin.ext
          rw [val_lastTimeIdx]
          have := l.isLt
          omega
        simp only [hlt, ↓reduceIte]
        simp only [hlast, and_self, ↓reduceIte]
        ring
    · have hne_last : ¬ (l = lastTimeIdx Lhat ∧ l' = lastTimeIdx Lhat) := by
        rintro ⟨rfl, rfl⟩; exact hl rfl
      simp [hl, hne_last]
  · simp only [affineSystemMatrix_def, paraOptJacobianMatrix_def, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
      subdiagNeg_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases hl : l = l'
    · subst hl
      by_cases hm : m = m' <;> simp [hm]
    · by_cases hsup : (l' : ℕ) = (l : ℕ) + 1 <;> simp [hl, hsup]

/-- Right-hand side vector `b` in `f([y; λ̂]) = A [y; λ̂] - b` under Assumption 3.1. -/
def affineRhsVec {Lhat M : ℕ} (yInit : Fin M → ℝ)
    (ΦP : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin Lhat → Fin M → ℝ) (bQhat : Fin M → ℝ) :
    (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ
  | Sum.inl (l, m) =>
      if (l : ℕ) = 0 then (ΦP *ᵥ yInit) m + bP l m else bP l m
  | Sum.inr (l, m) =>
      if (l : ℕ) + 1 < Lhat then bQ l m else bQhat m

@[simp] theorem affineRhsVec_inl {Lhat M : ℕ} (yInit : Fin M → ℝ)
    (ΦP : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin Lhat → Fin M → ℝ) (bQhat : Fin M → ℝ)
    (l : Fin Lhat) (m : Fin M) :
    affineRhsVec yInit ΦP bP bQ bQhat (Sum.inl (l, m)) =
      if (l : ℕ) = 0 then (ΦP *ᵥ yInit) m + bP l m else bP l m := by rfl

@[simp] theorem affineRhsVec_inr {Lhat M : ℕ} (yInit : Fin M → ℝ)
    (ΦP : Matrix (Fin M) (Fin M) ℝ) (bP bQ : Fin Lhat → Fin M → ℝ) (bQhat : Fin M → ℝ)
    (l : Fin Lhat) (m : Fin M) :
    affineRhsVec yInit ΦP bP bQ bQhat (Sum.inr (l, m)) =
      if (l : ℕ) + 1 < Lhat then bQ l m else bQhat m := by rfl

/-- **Implications of Assumption 3.1 (part 1)**: when the propagators and terminal map are affine,
the nonlinear ParaOpt matching residual satisfies `f(x) = A x - b` for all `x`. -/
theorem paraOptMatchingResidual_eq_affineSystemMatrix_mulVec_sub {Lhat M : ℕ} [NeZero Lhat]
    (yInit : Fin M → ℝ) (ΦP ΦQ ΨP ΨQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (bP bQ : Fin Lhat → Fin M → ℝ) (bQhat : Fin M → ℝ)
    (P Q : Fin Lhat → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (Qhat : (Fin M → ℝ) → (Fin M → ℝ))
    (hP : ∀ l : Fin Lhat, IsAffineForwardPropagator ΦP ΨP (bP l) (P l))
    (hQ : ∀ l : Fin Lhat, (l : ℕ) + 1 < Lhat → IsAffineAdjointPropagator ΦQ ΨQ (bQ l) (Q l))
    (hQhat : ∀ yLast : Fin M → ℝ, Qhat yLast = dQhat *ᵥ yLast + bQhat)
    (x : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) :
    paraOptMatchingResidual yInit P Q Qhat x =
      affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat *ᵥ x - affineRhsVec yInit ΦP bP bQ bQhat := by
  rw [affineSystemMatrix_eq_paraOptJacobianMatrix]
  ext (⟨l, m⟩ | ⟨l, m⟩)
  · rw [Pi.sub_apply, paraOptMatchingResidual_inl, affineRhsVec_inl, paraOptJacobianMatrix_def,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.neg_apply, neg_neg]
    have hlam : (∑ q : Fin Lhat × Fin M,
        (if l = q.1 then ΨP m q.2 else 0) * x (Sum.inr q)) =
        (ΨP *ᵥ timeSlice (x ∘ Sum.inr) l) m := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single l]
      · simp [Matrix.mulVec, dotProduct]
      · intro l' _ hl'; simp [Ne.symm hl']
      · exact fun h ↦ absurd (Finset.mem_univ l) h
    have hid : (∑ q : Fin Lhat × Fin M, (if (l, m) = q then (1 : ℝ) else 0) * x (Sum.inl q)) =
        x (Sum.inl (l, m)) := by
      rw [Finset.sum_eq_single (l, m)]
      · simp
      · intro q _ hq; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hq, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ (l, m)) h
    have hsplit : (∑ q : Fin Lhat × Fin M,
        ((if (l, m) = q then (1 : ℝ) else 0) -
          if (l : ℕ) = (q.1 : ℕ) + 1 then ΦP m q.2 else 0) * x (Sum.inl q)) =
        x (Sum.inl (l, m)) - ∑ q : Fin Lhat × Fin M,
          (if (l : ℕ) = (q.1 : ℕ) + 1 then ΦP m q.2 else 0) * x (Sum.inl q) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hid]
    rw [hsplit, hlam]
    have hPl := (isAffineForwardPropagator_iff ΦP ΨP (bP l) (P l)).mp (hP l)
    by_cases hl0 : (l : ℕ) = 0
    · have hzero : (∑ q : Fin Lhat × Fin M,
          (if (l : ℕ) = (q.1 : ℕ) + 1 then ΦP m q.2 else 0) * x (Sum.inl q)) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [hl0]; simp
      rw [hzero]
      simp only [hl0, ↓reduceDIte, ↓reduceIte, hPl, Pi.add_apply, Pi.sub_apply]
      ring
    · let lprev : Fin Lhat := ⟨(l : ℕ) - 1, by omega⟩
      have hprev : (∑ q : Fin Lhat × Fin M,
          (if (l : ℕ) = (q.1 : ℕ) + 1 then ΦP m q.2 else 0) * x (Sum.inl q)) =
          (ΦP *ᵥ timeSlice (x ∘ Sum.inl) lprev) m := by
        rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single lprev]
        · have heq : (l : ℕ) = (lprev : ℕ) + 1 := by dsimp [lprev]; omega
          simp [heq, Matrix.mulVec, dotProduct]
        · intro l' _ hl'
          have hne : (l : ℕ) ≠ (l' : ℕ) + 1 := fun h ↦ hl' (Fin.ext (by dsimp [lprev]; omega))
          simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ lprev) h
      rw [hprev]
      simp only [hl0, ↓reduceDIte, ↓reduceIte, hPl, Pi.add_apply, Pi.sub_apply]
      ring
  · rw [Pi.sub_apply, paraOptMatchingResidual_inr, affineRhsVec_inr, paraOptJacobianMatrix_def,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    have hid : (∑ q : Fin Lhat × Fin M, (if (l, m) = q then (1 : ℝ) else 0) * x (Sum.inr q)) =
        x (Sum.inr (l, m)) := by
      rw [Finset.sum_eq_single (l, m)]
      · simp
      · intro q _ hq; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hq, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ (l, m)) h
    have hsplit : (∑ q : Fin Lhat × Fin M,
        ((if (l, m) = q then (1 : ℝ) else 0) -
          if (q.1 : ℕ) = (l : ℕ) + 1 then ΦQ m q.2 else 0) * x (Sum.inr q)) =
        x (Sum.inr (l, m)) - ∑ q : Fin Lhat × Fin M,
          (if (q.1 : ℕ) = (l : ℕ) + 1 then ΦQ m q.2 else 0) * x (Sum.inr q) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hid]
    rw [hsplit]
    by_cases hlt : (l : ℕ) + 1 < Lhat
    · have hQl := (isAffineAdjointPropagator_iff ΦQ ΨQ (bQ l) (Q l)).mp (hQ l hlt)
      let lnext : Fin Lhat := ⟨(l : ℕ) + 1, hlt⟩
      have hy : (∑ q : Fin Lhat × Fin M,
          (if l = q.1 then if (l : ℕ) + 1 < Lhat then -ΨQ m q.2 else -dQhat m q.2 else 0) *
            x (Sum.inl q)) = -(ΨQ *ᵥ timeSlice (x ∘ Sum.inl) l) m := by
        rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single l]
        · simp [hlt, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        · intro l' _ hl'; simp [Ne.symm hl']
        · exact fun h ↦ absurd (Finset.mem_univ l) h
      have hnext : (∑ q : Fin Lhat × Fin M,
          (if (q.1 : ℕ) = (l : ℕ) + 1 then ΦQ m q.2 else 0) * x (Sum.inr q)) =
          (ΦQ *ᵥ timeSlice (x ∘ Sum.inr) lnext) m := by
        rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single lnext]
        · simp [lnext, Matrix.mulVec, dotProduct]
        · intro l' _ hl'
          have hne : (l' : ℕ) ≠ (l : ℕ) + 1 := fun h ↦ hl' (Fin.ext h)
          simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ lnext) h
      rw [hy, hnext]
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hQl, Pi.add_apply]
      ring
    · have hy : (∑ q : Fin Lhat × Fin M,
          (if l = q.1 then if (l : ℕ) + 1 < Lhat then -ΨQ m q.2 else -dQhat m q.2 else 0) *
            x (Sum.inl q)) = -(dQhat *ᵥ timeSlice (x ∘ Sum.inl) l) m := by
        rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single l]
        · simp [hlt, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        · intro l' _ hl'; simp [Ne.symm hl']
        · exact fun h ↦ absurd (Finset.mem_univ l) h
      have hzero : (∑ q : Fin Lhat × Fin M,
          (if (q.1 : ℕ) = (l : ℕ) + 1 then ΦQ m q.2 else 0) * x (Sum.inr q)) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hne : (q.1 : ℕ) ≠ (l : ℕ) + 1 := by have := q.1.isLt; omega
        simp [hne]
      rw [hy, hzero]
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hQhat, Pi.add_apply]
      ring

/-- Under Assumption 3.1, the matching condition `f(x) = 0` is equivalent to `A x = b`. -/
theorem paraOptMatchingResidual_eq_zero_iff {Lhat M : ℕ} [NeZero Lhat]
    (yInit : Fin M → ℝ) (ΦP ΦQ ΨP ΨQ dQhat : Matrix (Fin M) (Fin M) ℝ)
    (bP bQ : Fin Lhat → Fin M → ℝ) (bQhat : Fin M → ℝ)
    (P Q : Fin Lhat → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (Qhat : (Fin M → ℝ) → (Fin M → ℝ))
    (hP : ∀ l : Fin Lhat, IsAffineForwardPropagator ΦP ΨP (bP l) (P l))
    (hQ : ∀ l : Fin Lhat, (l : ℕ) + 1 < Lhat → IsAffineAdjointPropagator ΦQ ΨQ (bQ l) (Q l))
    (hQhat : ∀ yLast : Fin M → ℝ, Qhat yLast = dQhat *ᵥ yLast + bQhat)
    (x : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) :
    paraOptMatchingResidual yInit P Q Qhat x = 0 ↔
      affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ dQhat *ᵥ x = affineRhsVec yInit ΦP bP bQ bQhat := by
  rw [paraOptMatchingResidual_eq_affineSystemMatrix_mulVec_sub yInit ΦP ΦQ ΨP ΨQ dQhat bP bQ
      bQhat P Q Qhat hP hQ hQhat, sub_eq_zero]

/-- ParaOpt iteration matrix `S := I - Ã⁻¹ A` (`src/conv/setting.tex:52`). -/
noncomputable def paraOptIterMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Atilde A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - Atilde⁻¹ * A

theorem paraOptIterMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Atilde A : Matrix ι ι ℝ) : paraOptIterMatrix Atilde A = 1 - Atilde⁻¹ * A := by rfl

/-- Linear ParaOpt fixed-point map `x ↦ (I - Ã⁻¹ A) x + Ã⁻¹ b` (Equation (3.5)). -/
noncomputable def paraOptLinearStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Atilde A : Matrix ι ι ℝ) (b xPrev : ι → ℝ) : ι → ℝ :=
  paraOptIterMatrix Atilde A *ᵥ xPrev + Atilde⁻¹ *ᵥ b

theorem paraOptLinearStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Atilde A : Matrix ι ι ℝ) (b xPrev : ι → ℝ) :
    paraOptLinearStep Atilde A b xPrev =
      paraOptIterMatrix Atilde A *ᵥ xPrev + Atilde⁻¹ *ᵥ b := by rfl

/-- **Implications of Assumption 3.1 (part 2)**: for invertible `Ã`, the ParaOpt inexact-Newton
equation `Ã (x^k - x^{k-1}) = -A x^{k-1} + b` (Eq. (3.4)) is equivalent to
`x^k = (I - Ã⁻¹ A) x^{k-1} + Ã⁻¹ b` (Eq. (3.5)). -/
theorem paraOpt_inexact_newton_iff_linear_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Atilde A : Matrix ι ι ℝ} (hAtilde : IsUnit Atilde) (b xPrev xNext : ι → ℝ) :
    Atilde *ᵥ (xNext - xPrev) = -(A *ᵥ xPrev) + b ↔
      xNext = paraOptLinearStep Atilde A b xPrev := by
  have hdet : IsUnit Atilde.det := (Atilde.isUnit_iff_isUnit_det).mp hAtilde
  constructor
  · intro h
    have hinv := congrArg (Atilde⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_iff_eq_add] at hinv
    rw [hinv, paraOptLinearStep_def, paraOptIterMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · rintro rfl
    rw [paraOptLinearStep_def, paraOptIterMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hsub : xPrev - (Atilde⁻¹ * A) *ᵥ xPrev + Atilde⁻¹ *ᵥ b - xPrev =
        Atilde⁻¹ *ᵥ (-(A *ᵥ xPrev) + b) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      abel
    rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Implications of Assumption 3.1 (part 3)**: single-step error identity `e^k = S e^{k-1}`
for `e^k = x^k - A⁻¹ b` (Equation (3.6)). -/
theorem paraOpt_error_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Atilde A : Matrix ι ι ℝ} (hA : IsUnit A) (b xPrev : ι → ℝ) :
    paraOptLinearStep Atilde A b xPrev - A⁻¹ *ᵥ b =
      paraOptIterMatrix Atilde A *ᵥ (xPrev - A⁻¹ *ᵥ b) := by
  have hdet : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp hA
  rw [paraOptLinearStep_def, paraOptIterMatrix_def, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  abel

/-- Iterated error recurrence `x^k - A⁻¹ b = S^k (x^0 - A⁻¹ b)` across `k` ParaOpt steps. -/
theorem paraOpt_error_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Atilde A : Matrix ι ι ℝ} (hA : IsUnit A) (b : ι → ℝ) (x : ℕ → ι → ℝ)
    (hstep : ∀ k, x (k + 1) = paraOptLinearStep Atilde A b (x k)) (k : ℕ) :
    x k - A⁻¹ *ᵥ b = (paraOptIterMatrix Atilde A) ^ k *ᵥ (x 0 - A⁻¹ *ᵥ b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k, paraOpt_error_step hA, ih, Matrix.mulVec_mulVec, ← pow_succ']

end Papers.arxiv_2304_09235
