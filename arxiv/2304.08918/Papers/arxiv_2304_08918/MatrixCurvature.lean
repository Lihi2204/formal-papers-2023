module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2304_08918.Curvature

import Mathlib.Data.Fin.VecNotation

/-!
# Matrix $(\sigma,\mathrm{id})$-connections, curvature, and twisted linearity

This file formalizes the Section 5 matrix worked example (`symmetricsigmatau.tex`,
lines 1466–1567) of Kwalombota Ilwale, *Symmetric $(\sigma,\tau)$-algebras and
$(\sigma,\tau)$-Hochschild cohomology* (arXiv:2304.08918).

## Main declarations

* `matrixLieAlgebra`, `matrixLieAlgebra_bracket_eq_zero`, `matrixExampleAlgebra_sigma_comm`,
  `matrixExampleAlgebra_sigma_der_comm`: $(\sigma,\mathrm{id})$-Lie algebra structure on
  `matrixExampleAlgebra U`, vanishing bracket, and twist-commutation relations.
* `matrixSelfConn_apply_of_one`: connection formula on the free $\Sigma$-module `Mat_ι(K)` from
  $\nabla_{X_a}(\mathds{1}) = \tilde{\Gamma}_a$ and $\Gamma_a = \mathds{1} - \tilde{\Gamma}_a$.
* `matrixConnLeftSigmaModule`, `matrixConnOp`, `matrixSymmConnection`,
  `matrixSymmConnectionOfLinearIndependent`, `isSymmetric_matrixSymmConnection`,
  `isSymmetric_matrixSymmConnectionOfLinearIndependent`: left $\Sigma$-module
  $(\mathrm{Mat}_\iota(K), \{(\hat{\sigma}_a, \mathrm{id})\})$ and symmetric left
  $(\sigma,\mathrm{id})$-connection $\nabla_{X_a}(A) = A - U_a A U_a^{-1} \Gamma_a$.
* `matrixConn_curvature_apply`, `matrixConn_curvature_twistedLinear`,
  `matrixComplexConn_curvature_apply`, `matrixComplexConn_curvature_twistedLinear`: explicit
  commutator curvature $U_a U_b A [U_b^{-1}\Gamma_b, U_a^{-1}\Gamma_a]$, twisted linearity via
  Corollary 5.4, and specialization to `Mat_N(ℂ)`.
* `matrixCurvature_concrete_witness`: concrete non-degenerate `3 × 3` complex witness with
  commuting diagonal `U_0, U_1`, `ℂ`-linearly independent `{X_0, X_1}`, non-commuting
  `Γ_0, Γ_1`, symmetric connection, twisted-linear curvature, and nonzero curvature.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

open scoped TensorProduct

/-! ### Matrix $(\sigma,\mathrm{id})$-Lie algebra and twist commutation relations -/

section MatrixLieAlgebra
variable {K ι I : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- The $(\sigma,\mathrm{id})$-Lie algebra structure $(T\Sigma, R)$ on `matrixExampleAlgebra U`
given by the tensor flip $R(X \otimes Y) = Y \otimes X$ when `U_a` pairwise commute. -/
def matrixLieAlgebra (U : I → (Matrix ι ι K)ˣ)
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K)) :
    SigmaTauLieAlgebra (matrixExampleAlgebra U) :=
  SigmaTauLieAlgebra.ofComm (matrixExampleAlgebra U) (matrixExampleAlgebra_der_comm hcomm)

/-- Definitional characterization of `matrixLieAlgebra`. -/
theorem matrixLieAlgebra_def (U : I → (Matrix ι ι K)ˣ)
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K)) :
    matrixLieAlgebra U hcomm = SigmaTauLieAlgebra.ofComm
      (matrixExampleAlgebra U) (matrixExampleAlgebra_der_comm hcomm) := by rfl

/-- The involution `R` of `matrixLieAlgebra U hcomm` is the tensor flip on `TΣ ⊗_K TΣ`. -/
@[simp] theorem matrixLieAlgebra_R (U : I → (Matrix ι ι K)ˣ)
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K)) :
    (matrixLieAlgebra U hcomm).R = SigmaTauLieAlgebra.tensorFlip (matrixExampleAlgebra U) := by
  rw [matrixLieAlgebra_def, SigmaTauLieAlgebra.ofComm_R]

/-- Evaluating `(matrixLieAlgebra U hcomm).R` on a pure tensor swaps the factors. -/
theorem matrixLieAlgebra_R_tmul (U : I → (Matrix ι ι K)ˣ)
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K))
    (X Y : (matrixExampleAlgebra U).tangentSpace) :
    (matrixLieAlgebra U hcomm).R (X ⊗ₜ[K] Y) = Y ⊗ₜ[K] X := by
  rw [matrixLieAlgebra_R, SigmaTauLieAlgebra.tensorFlip_tmul]

/-- The $(\sigma,\mathrm{id})$-Lie bracket of `matrixLieAlgebra U hcomm` vanishes identically
(`symmetricsigmatau.tex`, L1486–1493). -/
@[simp] theorem matrixLieAlgebra_bracket_eq_zero (U : I → (Matrix ι ι K)ˣ)
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K))
    (X Y : (matrixExampleAlgebra U).tangentSpace) :
    (matrixLieAlgebra U hcomm).bracket X Y = 0 := by
  rw [matrixLieAlgebra_def, SigmaTauLieAlgebra.ofComm_bracket_eq_zero]

/-- When `[U_a, U_b] = 0`, the conjugation twists $\sigma_a$ and $\sigma_b$ commute:
$[\sigma_a, \sigma_b] = 0$ (`symmetricsigmatau.tex`, L1548–1550). -/
theorem matrixExampleAlgebra_sigma_comm {U : I → (Matrix ι ι K)ˣ}
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K))
    (a b : I) (A : Matrix ι ι K) :
    (matrixExampleAlgebra U).sigma a ((matrixExampleAlgebra U).sigma b A) =
      (matrixExampleAlgebra U).sigma b ((matrixExampleAlgebra U).sigma a A) := by
  rw [matrixExampleAlgebra_sigma, matrixExampleAlgebra_sigma]
  exact matrixConjAlgHom_comm (hcomm a b) A

/-- When `[U_a, U_b] = 0`, each twist $\sigma_a$ commutes with each derivation $X_b$:
$[\sigma_a, X_b] = 0$ (`symmetricsigmatau.tex`, L1552–1556). -/
theorem matrixExampleAlgebra_sigma_der_comm {U : I → (Matrix ι ι K)ˣ}
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K))
    (a b : I) (A : Matrix ι ι K) :
    (matrixExampleAlgebra U).sigma a ((matrixExampleAlgebra U).der b A) =
      (matrixExampleAlgebra U).der b ((matrixExampleAlgebra U).sigma a A) := by
  rw [matrixExampleAlgebra_sigma, matrixExampleAlgebra_der_apply, map_sub,
    matrixExampleAlgebra_der_apply]
  simp only [← matrixConjAlgHom_apply]
  rw [matrixConjAlgHom_comm (hcomm a b) A]

end MatrixLieAlgebra

/-! ### Left $\Sigma$-module $(\mathrm{Mat}_\iota(K), \{(\hat{\sigma}_a, \mathrm{id})\})$ and
symmetric left connections -/

section MatrixConnModule
variable {K ι I : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- On the free left $\Sigma$-module `selfLeftSigmaModule (matrixExampleAlgebra U)`, any left
$(\sigma,\mathrm{id})$-connection satisfies
$\nabla_{X_a}(A) = A - U_a A U_a^{-1} (\mathds{1} - \nabla_{X_a}(\mathds{1}))$
(`symmetricsigmatau.tex`, L1495–1505). -/
theorem matrixSelfConn_apply_of_one {U : I → (Matrix ι ι K)ˣ}
    (conn : LeftConnection (matrixExampleAlgebra U)
      (selfLeftSigmaModule (matrixExampleAlgebra U))) (a : I) (A : Matrix ι ι K) :
    conn ((matrixExampleAlgebra U).tangentVec a) A = A - (U a : Matrix ι ι K) * A *
      (↑(U a)⁻¹ : Matrix ι ι K) * (1 - conn ((matrixExampleAlgebra U).tangentVec a) 1) := by
  calc conn ((matrixExampleAlgebra U).tangentVec a) A
      = conn ((matrixExampleAlgebra U).tangentVec a) (A • (1 : Matrix ι ι K)) := by
        rw [smul_eq_mul, mul_one]
    _ = (matrixExampleAlgebra U).sigma a A • conn ((matrixExampleAlgebra U).tangentVec a) 1 +
          (matrixExampleAlgebra U).der a A •
            (selfLeftSigmaModule (matrixExampleAlgebra U)).tauHat a 1 := conn.leibniz a A 1
    _ = (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) *
          conn ((matrixExampleAlgebra U).tangentVec a) 1 +
          (A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K)) := by
        rw [smul_eq_mul, smul_eq_mul, selfLeftSigmaModule_tauHat_apply,
          matrixExampleAlgebra_der_apply, matrixExampleAlgebra_tau, AlgHom.coe_id, id_eq,
          mul_one, matrixExampleAlgebra_sigma, matrixConjAlgHom_apply]
    _ = _ := by rw [mul_sub, mul_one]; abel

/-- The left $\Sigma$-module structure on `Matrix ι ι K` over `matrixExampleAlgebra U` with
$\hat{\sigma}_a(A) = U_a A U_a^{-1} \Gamma_a$ and $\hat{\tau}_a = \mathrm{id}$
(`symmetricsigmatau.tex`, L1508–1515). -/
def matrixConnLeftSigmaModule (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K) :
    LeftSigmaModule (matrixExampleAlgebra U) (Matrix ι ι K) where
  sigmaHat a :=
    { toFun := fun A ↦ (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a
      map_add' := fun A B ↦ by simp only [add_mul, mul_add]
      map_smul' := fun r A ↦ by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply] }
  tauHat _ := LinearMap.id
  sigmaHat_smul a f A := by
    simp only [smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, matrixExampleAlgebra_sigma,
      matrixConjAlgHom_apply, mul_assoc, Units.inv_mul_cancel_left]
  tauHat_smul _ _ _ := by
    simp only [LinearMap.id_apply, smul_eq_mul, matrixExampleAlgebra_tau, AlgHom.coe_id, id_eq]

/-- Definitional formula for `(matrixConnLeftSigmaModule U Γ).sigmaHat a`. -/
theorem matrixConnLeftSigmaModule_sigmaHat_def (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (a : I) : ((matrixConnLeftSigmaModule U Γ).sigmaHat a : Matrix ι ι K → Matrix ι ι K) =
      fun A ↦ (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a := by rfl

/-- Evaluating `(matrixConnLeftSigmaModule U Γ).sigmaHat a` at `A`. -/
@[simp] theorem matrixConnLeftSigmaModule_sigmaHat_apply (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (a : I) (A : Matrix ι ι K) :
    (matrixConnLeftSigmaModule U Γ).sigmaHat a A =
      (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a := by rfl

/-- The operator `(matrixConnLeftSigmaModule U Γ).tauHat a` is the identity linear map. -/
theorem matrixConnLeftSigmaModule_tauHat (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (a : I) : (matrixConnLeftSigmaModule U Γ).tauHat a = LinearMap.id := by rfl

/-- Evaluating `(matrixConnLeftSigmaModule U Γ).tauHat a` at `A` yields `A`. -/
@[simp] theorem matrixConnLeftSigmaModule_tauHat_apply (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (a : I) (A : Matrix ι ι K) :
    (matrixConnLeftSigmaModule U Γ).tauHat a A = A := by rfl

/-- Evaluating `(matrixConnLeftSigmaModule U Γ).deltaHat a` at `A`. -/
theorem matrixConnLeftSigmaModule_deltaHat_apply (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (a : I) (A : Matrix ι ι K) :
    (matrixConnLeftSigmaModule U Γ).deltaHat a A =
      A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a := by
  rw [LeftSigmaModule.deltaHat_apply, matrixConnLeftSigmaModule_tauHat_apply,
    matrixConnLeftSigmaModule_sigmaHat_apply]

/-- Pointwise matrix connection operator $A \mapsto A - U_a A U_a^{-1} \Gamma_a$, realized via
`symmInnerConnOp` with unit coefficients `fun _ ↦ 1` (`symmetricsigmatau.tex`, L1503–1505). -/
def matrixConnOp (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K) (a : I) :
    Matrix ι ι K →ₗ[K] Matrix ι ι K :=
  symmInnerConnOp (fun _ : I ↦ (1 : Matrix ι ι K)) (matrixConnLeftSigmaModule U Γ) a

/-- Definitional characterization of `matrixConnOp`. -/
theorem matrixConnOp_def (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K) (a : I) :
    matrixConnOp U Γ a = symmInnerConnOp
      (fun _ : I ↦ (1 : Matrix ι ι K)) (matrixConnLeftSigmaModule U Γ) a := by rfl

/-- Evaluating `matrixConnOp U Γ a` at `A` yields `A - U a * A * (U a)⁻¹ * Γ a`. -/
@[simp] theorem matrixConnOp_apply (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (a : I) (A : Matrix ι ι K) :
    matrixConnOp U Γ a A = A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a := by
  rw [matrixConnOp_def, symmInnerConnOp_apply, one_smul, matrixConnLeftSigmaModule_deltaHat_apply]

/-- `matrixConnOp U Γ a` agrees pointwise with `(matrixConnLeftSigmaModule U Γ).deltaHat a`. -/
theorem matrixConnOp_eq_deltaHat (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (a : I) (A : Matrix ι ι K) :
    matrixConnOp U Γ a A = (matrixConnLeftSigmaModule U Γ).deltaHat a A := by
  rw [matrixConnOp_apply, matrixConnLeftSigmaModule_deltaHat_apply]

private theorem matrixExampleAlgebra_der_eq_one_mul_delta (U : I → (Matrix ι ι K)ˣ)
    (a : I) (A : Matrix ι ι K) :
    (matrixExampleAlgebra U).der a A = (1 : Matrix ι ι K) *
      ((matrixExampleAlgebra U).tau a A - (matrixExampleAlgebra U).sigma a A) := by
  rw [one_mul, matrixExampleAlgebra_der_apply, matrixExampleAlgebra_tau,
    matrixExampleAlgebra_sigma, AlgHom.coe_id, id_eq, matrixConjAlgHom_apply]

/-- `matrixConnOp U Γ a` satisfies the left $(\sigma_a, \mathrm{id})$-twisted Leibniz rule on
`matrixConnLeftSigmaModule U Γ`. -/
theorem matrixConnOp_leibniz (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (a : I) (A B : Matrix ι ι K) :
    matrixConnOp U Γ a (A * B) =
      (matrixExampleAlgebra U).sigma a A * matrixConnOp U Γ a B +
        (matrixExampleAlgebra U).der a A * (matrixConnLeftSigmaModule U Γ).tauHat a B := by
  rw [matrixConnOp_def]
  simpa only [smul_eq_mul] using symmInnerConnOp_leibniz (matrixConnLeftSigmaModule U Γ)
    (matrixExampleAlgebra_der_eq_one_mul_delta U a) (fun _ ↦ Commute.one_left _) A B

/-- `matrixConnOp U Γ a` satisfies the symmetric $(\mathrm{id}, \hat{\sigma}_a)$-twisted Leibniz
rule $\nabla_{X_a}(AB) = A \nabla_{X_a}(B) + X_a(A)\hat{\sigma}_a(B)$ (`symmetricsigmatau.tex`,
L1520–1526). -/
theorem matrixConnOp_symmLeibniz (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (a : I) (A B : Matrix ι ι K) :
    matrixConnOp U Γ a (A * B) = A * matrixConnOp U Γ a B +
      (matrixExampleAlgebra U).der a A * (matrixConnLeftSigmaModule U Γ).sigmaHat a B := by
  rw [matrixConnOp_def]
  simpa only [smul_eq_mul, matrixExampleAlgebra_tau, AlgHom.coe_id, id_eq] using
    symmInnerConnOp_isSymmetric (matrixConnLeftSigmaModule U Γ)
      (matrixExampleAlgebra_der_eq_one_mul_delta U a) (fun _ ↦ Commute.one_left _) A B

/-- Symmetric left $(\sigma,\mathrm{id})$-connection on `matrixConnLeftSigmaModule U Γ` induced by
`matrixConnOp U Γ` whenever `matrixConnOp U Γ` respects all $K$-linear relations among the
tangent generators `{X_a}` (`symmetricsigmatau.tex`, L1503–1527). -/
noncomputable def matrixSymmConnection (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K (matrixExampleAlgebra U).tangentVec c = 0 →
        c.sum (fun a r ↦ r • matrixConnOp U Γ a) = 0) :
    LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ) where
  toLinearMap := linearMapOfGens (matrixExampleAlgebra U) (matrixConnOp U Γ) hcompat
  leibniz' a A B := by rw [linearMapOfGens_tangentVec]; exact matrixConnOp_leibniz U Γ a A B

/-- Definitional characterization of `matrixSymmConnection`. -/
theorem matrixSymmConnection_def (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K (matrixExampleAlgebra U).tangentVec c = 0 →
        c.sum (fun a r ↦ r • matrixConnOp U Γ a) = 0) :
    (matrixSymmConnection U Γ hcompat).toLinearMap =
      linearMapOfGens (matrixExampleAlgebra U) (matrixConnOp U Γ) hcompat := by rfl

/-- Evaluating `matrixSymmConnection` on `(matrixExampleAlgebra U).tangentVec a`. -/
@[simp] theorem matrixSymmConnection_tangentVec (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K (matrixExampleAlgebra U).tangentVec c = 0 →
        c.sum (fun a r ↦ r • matrixConnOp U Γ a) = 0) (a : I) :
    matrixSymmConnection U Γ hcompat ((matrixExampleAlgebra U).tangentVec a) =
      matrixConnOp U Γ a := by
  rw [← LeftConnection.toLinearMap_apply, matrixSymmConnection_def, linearMapOfGens_tangentVec]

/-- Explicit formula $\nabla_{X_a}(A) = A - U_a A U_a^{-1} \Gamma_a$ for
`matrixSymmConnection`. -/
theorem matrixSymmConnection_apply (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K (matrixExampleAlgebra U).tangentVec c = 0 →
        c.sum (fun a r ↦ r • matrixConnOp U Γ a) = 0) (a : I) (A : Matrix ι ι K) :
    matrixSymmConnection U Γ hcompat ((matrixExampleAlgebra U).tangentVec a) A =
      A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a := by
  rw [matrixSymmConnection_tangentVec, matrixConnOp_apply]

/-- `matrixSymmConnection U Γ hcompat` is a symmetric left $(\sigma,\mathrm{id})$-connection
(`symmetricsigmatau.tex`, L1506–1527). -/
theorem isSymmetric_matrixSymmConnection (U : I → (Matrix ι ι K)ˣ) (Γ : I → Matrix ι ι K)
    (hcompat : ∀ c : I →₀ K,
      Finsupp.linearCombination K (matrixExampleAlgebra U).tangentVec c = 0 →
        c.sum (fun a r ↦ r • matrixConnOp U Γ a) = 0) :
    (matrixSymmConnection U Γ hcompat).IsSymmetric := by
  rw [LeftConnection.isSymmetric_iff]; intro a A B
  rw [matrixSymmConnection_tangentVec, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [matrixExampleAlgebra_tau, AlgHom.coe_id, id_eq]
  exact matrixConnOp_symmLeibniz U Γ a A B

/-- Symmetric left $(\sigma,\mathrm{id})$-connection on `matrixConnLeftSigmaModule U Γ` when the
derivations `{X_a}_{a ∈ I}` are $K$-linearly independent. -/
noncomputable def matrixSymmConnectionOfLinearIndependent (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (hli : LinearIndependent K
      (fun a : I ↦ ((matrixExampleAlgebra U).der a : Matrix ι ι K →ₗ[K] Matrix ι ι K))) :
    LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ) where
  toLinearMap :=
    linearMapOfGensOfLinearIndependent (matrixExampleAlgebra U) hli (matrixConnOp U Γ)
  leibniz' a A B := by
    rw [linearMapOfGensOfLinearIndependent_tangentVec]; exact matrixConnOp_leibniz U Γ a A B

/-- Definitional characterization of `matrixSymmConnectionOfLinearIndependent`. -/
theorem matrixSymmConnectionOfLinearIndependent_def (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (hli : LinearIndependent K
      (fun a : I ↦ ((matrixExampleAlgebra U).der a : Matrix ι ι K →ₗ[K] Matrix ι ι K))) :
    (matrixSymmConnectionOfLinearIndependent U Γ hli).toLinearMap =
      linearMapOfGensOfLinearIndependent (matrixExampleAlgebra U) hli (matrixConnOp U Γ) := by
  rfl

/-- Evaluating `matrixSymmConnectionOfLinearIndependent` on
`(matrixExampleAlgebra U).tangentVec a`. -/
@[simp] theorem matrixSymmConnectionOfLinearIndependent_tangentVec (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (hli : LinearIndependent K
      (fun a : I ↦ ((matrixExampleAlgebra U).der a : Matrix ι ι K →ₗ[K] Matrix ι ι K)))
    (a : I) : matrixSymmConnectionOfLinearIndependent U Γ hli
      ((matrixExampleAlgebra U).tangentVec a) = matrixConnOp U Γ a := by
  rw [← LeftConnection.toLinearMap_apply, matrixSymmConnectionOfLinearIndependent_def,
    linearMapOfGensOfLinearIndependent_tangentVec]

/-- Explicit formula $\nabla_{X_a}(A) = A - U_a A U_a^{-1} \Gamma_a$ for
`matrixSymmConnectionOfLinearIndependent`. -/
theorem matrixSymmConnectionOfLinearIndependent_apply (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (hli : LinearIndependent K
      (fun a : I ↦ ((matrixExampleAlgebra U).der a : Matrix ι ι K →ₗ[K] Matrix ι ι K)))
    (a : I) (A : Matrix ι ι K) :
    matrixSymmConnectionOfLinearIndependent U Γ hli ((matrixExampleAlgebra U).tangentVec a) A =
      A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a := by
  rw [matrixSymmConnectionOfLinearIndependent_tangentVec, matrixConnOp_apply]

/-- `matrixSymmConnectionOfLinearIndependent U Γ hli` is a symmetric left
$(\sigma,\mathrm{id})$-connection (`symmetricsigmatau.tex`, L1506–1527). -/
theorem isSymmetric_matrixSymmConnectionOfLinearIndependent (U : I → (Matrix ι ι K)ˣ)
    (Γ : I → Matrix ι ι K) (hli : LinearIndependent K
      (fun a : I ↦ ((matrixExampleAlgebra U).der a : Matrix ι ι K →ₗ[K] Matrix ι ι K))) :
    (matrixSymmConnectionOfLinearIndependent U Γ hli).IsSymmetric := by
  rw [LeftConnection.isSymmetric_iff]; intro a A B
  rw [matrixSymmConnectionOfLinearIndependent_tangentVec, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [matrixExampleAlgebra_tau, AlgHom.coe_id, id_eq]
  exact matrixConnOp_symmLeibniz U Γ a A B

end MatrixConnModule

/-! ### Explicit matrix curvature and twisted linearity -/

section MatrixCurvature
variable {K ι I : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Explicit curvature formula for any matrix connection satisfying
$\nabla_{X_a}(A) = A - U_a A U_a^{-1} \Gamma_a$:
$\mathrm{Curv}(X_a, X_b)(A) = U_a U_b A [U_b^{-1} \Gamma_b, U_a^{-1} \Gamma_a]$
(`symmetricsigmatau.tex`, L1539). -/
theorem matrixConn_curvature_apply {U : I → (Matrix ι ι K)ˣ}
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K)) {Γ : I → Matrix ι ι K}
    (conn : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ))
    (hconn : ∀ (a : I) (A : Matrix ι ι K), conn ((matrixExampleAlgebra U).tangentVec a) A =
      A - (U a : Matrix ι ι K) * A * (↑(U a)⁻¹ : Matrix ι ι K) * Γ a)
    (a b : I) (A : Matrix ι ι K) :
    conn.curvature (matrixLieAlgebra U hcomm)
        ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b) A =
      (U a : Matrix ι ι K) * (U b : Matrix ι ι K) * A *
        ((↑(U b)⁻¹ : Matrix ι ι K) * Γ b * ((↑(U a)⁻¹ : Matrix ι ι K) * Γ a) -
          (↑(U a)⁻¹ : Matrix ι ι K) * Γ a * ((↑(U b)⁻¹ : Matrix ι ι K) * Γ b)) := by
  rw [LeftConnection.curvature_of_R_eq_flip_of_bracket_eq_zero_apply (matrixLieAlgebra U hcomm)
      conn (matrixLieAlgebra_R_tmul U hcomm _ _) (matrixLieAlgebra_bracket_eq_zero U hcomm _ _) A,
    hconn b A, hconn a _, hconn a A, hconn b _]
  have hmul' (X : Matrix ι ι K) : (U b : Matrix ι ι K) * ((U a : Matrix ι ι K) * X) =
      (U a : Matrix ι ι K) * ((U b : Matrix ι ι K) * X) := by
    rw [← mul_assoc, (hcomm b a).eq, mul_assoc]
  simp only [mul_sub, sub_mul, mul_assoc]; rw [hmul']; abel

/-- Twisted linearity of curvature for any left $(\sigma,\mathrm{id})$-connection on
`matrixConnLeftSigmaModule U Γ` via Corollary 5.4 (`symmetricsigmatau.tex`, L1557–1566). -/
theorem matrixConn_curvature_twistedLinear {U : I → (Matrix ι ι K)ˣ}
    (hcomm : ∀ a b : I, Commute (U a : Matrix ι ι K) (U b : Matrix ι ι K)) {Γ : I → Matrix ι ι K}
    (conn : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ))
    (a b : I) (F A : Matrix ι ι K) :
    conn.curvature (matrixLieAlgebra U hcomm)
        ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b)
        (F * A) =
      matrixConjAlgHom (U a) (matrixConjAlgHom (U b) F) *
        conn.curvature (matrixLieAlgebra U hcomm)
          ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b) A := by
  simpa only [smul_eq_mul, matrixExampleAlgebra_sigma] using
    conn.curvature_twistedLinear_of_tauHat_eq_id (matrixLieAlgebra U hcomm)
      (matrixConnLeftSigmaModule_tauHat U Γ)
      (fun x y ↦ matrixLieAlgebra_R_tmul U hcomm _ _)
      (fun x y ↦ matrixLieAlgebra_bracket_eq_zero U hcomm _ _)
      (matrixExampleAlgebra_sigma_comm hcomm) (matrixExampleAlgebra_sigma_der_comm hcomm)
      a b F A

end MatrixCurvature

/-! ### Complex matrix specialization $\mathrm{Mat}_N(\mathbb{C})$ -/

section ComplexMatrixCurvature
variable {N : ℕ} {I : Type*}

/-- Complex specialization (`K = ℂ`, `ι = Fin N`) of the explicit matrix curvature formula
(`symmetricsigmatau.tex`, L1539). -/
theorem matrixComplexConn_curvature_apply {U : I → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hcomm : ∀ a b : I,
      Commute (U a : Matrix (Fin N) (Fin N) ℂ) (U b : Matrix (Fin N) (Fin N) ℂ))
    {Γ : I → Matrix (Fin N) (Fin N) ℂ}
    (conn : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ))
    (hconn : ∀ (a : I) (A : Matrix (Fin N) (Fin N) ℂ),
      conn ((matrixExampleAlgebra U).tangentVec a) A = A - (U a : Matrix (Fin N) (Fin N) ℂ) * A *
        (↑(U a)⁻¹ : Matrix (Fin N) (Fin N) ℂ) * Γ a) (a b : I) (A : Matrix (Fin N) (Fin N) ℂ) :
    conn.curvature (matrixLieAlgebra U hcomm)
        ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b) A =
      (U a : Matrix (Fin N) (Fin N) ℂ) * (U b : Matrix (Fin N) (Fin N) ℂ) * A *
        ((↑(U b)⁻¹ : Matrix (Fin N) (Fin N) ℂ) * Γ b *
            ((↑(U a)⁻¹ : Matrix (Fin N) (Fin N) ℂ) * Γ a) -
          (↑(U a)⁻¹ : Matrix (Fin N) (Fin N) ℂ) * Γ a *
            ((↑(U b)⁻¹ : Matrix (Fin N) (Fin N) ℂ) * Γ b)) :=
  matrixConn_curvature_apply hcomm conn hconn a b A

/-- Complex specialization (`K = ℂ`, `ι = Fin N`) of twisted linearity of matrix curvature
(`symmetricsigmatau.tex`, L1560–1566). -/
theorem matrixComplexConn_curvature_twistedLinear {U : I → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hcomm : ∀ a b : I,
      Commute (U a : Matrix (Fin N) (Fin N) ℂ) (U b : Matrix (Fin N) (Fin N) ℂ))
    {Γ : I → Matrix (Fin N) (Fin N) ℂ}
    (conn : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ))
    (a b : I) (F A : Matrix (Fin N) (Fin N) ℂ) :
    conn.curvature (matrixLieAlgebra U hcomm)
        ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b)
        (F * A) =
      matrixConjAlgHom (U a) (matrixConjAlgHom (U b) F) *
        conn.curvature (matrixLieAlgebra U hcomm)
          ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b) A :=
  matrixConn_curvature_twistedLinear hcomm conn a b F A

end ComplexMatrixCurvature

/-! ### Concrete non-degenerate `3 × 3` complex witness -/

section ConcreteWitness

private noncomputable def witnessDiagUnit (d : Fin 3 → ℂ) (hd : ∀ i : Fin 3, d i ≠ 0) :
    (Matrix (Fin 3) (Fin 3) ℂ)ˣ where
  val := Matrix.diagonal d
  inv := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact mul_inv_cancel₀ (hd _)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact inv_mul_cancel₀ (hd _)

private def witnessDiagVec : Fin 2 → Fin 3 → ℂ
  | ⟨0, _⟩ => ![1, 2, 3]
  | ⟨1, _⟩ => ![1, 4, 2]

private theorem witnessDiagVec_ne_zero (a : Fin 2) (i : Fin 3) : witnessDiagVec a i ≠ 0 := by
  fin_cases a <;> fin_cases i <;> simp [witnessDiagVec]

private noncomputable def witnessU : Fin 2 → (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  fun a ↦ witnessDiagUnit (witnessDiagVec a) (witnessDiagVec_ne_zero a)

private theorem witnessU_isDiag (a : Fin 2) : (witnessU a : Matrix (Fin 3) (Fin 3) ℂ).IsDiag :=
  Matrix.isDiag_diagonal (witnessDiagVec a)

private theorem witnessU_comm (a b : Fin 2) :
    Commute (witnessU a : Matrix (Fin 3) (Fin 3) ℂ) (witnessU b : Matrix (Fin 3) (Fin 3) ℂ) := by
  change Matrix.diagonal (witnessDiagVec a) * Matrix.diagonal (witnessDiagVec b) =
    Matrix.diagonal (witnessDiagVec b) * Matrix.diagonal (witnessDiagVec a)
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

private theorem isStronglyRegularPair_diag3 (d : Fin 3 → ℂ) (hd : ∀ i : Fin 3, d i ≠ 0)
    (h01 : 1 - d 0 * (d 1)⁻¹ ≠ 0) (h12 : 1 - d 1 * (d 2)⁻¹ ≠ 0)
    (h20 : 1 - d 2 * (d 0)⁻¹ ≠ 0) :
    IsStronglyRegularPair (matrixConjAlgHom (witnessDiagUnit d hd))
      (AlgHom.id ℂ (Matrix (Fin 3) (Fin 3) ℂ)) := by
  rw [isStronglyRegularPair_iff]
  let g₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  let x := g₀ - matrixConjAlgHom (witnessDiagUnit d hd) g₀
  let y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![0, 0, (1 - d 2 * (d 0)⁻¹)⁻¹], ![(1 - d 0 * (d 1)⁻¹)⁻¹, 0, 0],
      ![0, (1 - d 1 * (d 2)⁻¹)⁻¹, 0]]
  have hxy : x * y = 1 := by
    suffices (1 - d 0 * (d 1)⁻¹) * (1 - d 0 * (d 1)⁻¹)⁻¹ = 1 ∧
        (1 - d 1 * (d 2)⁻¹) * (1 - d 1 * (d 2)⁻¹)⁻¹ = 1 ∧
        (1 - d 2 * (d 0)⁻¹) * (1 - d 2 * (d 0)⁻¹)⁻¹ = 1 by
      apply Matrix.ext; simpa [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three,
        x, y, witnessDiagUnit, g₀] using this
    exact ⟨mul_inv_cancel₀ h01, mul_inv_cancel₀ h12, mul_inv_cancel₀ h20⟩
  have hyx : y * x = 1 := by
    suffices (1 - d 2 * (d 0)⁻¹)⁻¹ * (1 - d 2 * (d 0)⁻¹) = 1 ∧
        (1 - d 0 * (d 1)⁻¹)⁻¹ * (1 - d 0 * (d 1)⁻¹) = 1 ∧
        (1 - d 1 * (d 2)⁻¹)⁻¹ * (1 - d 1 * (d 2)⁻¹) = 1 by
      apply Matrix.ext; simpa [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three,
        x, y, witnessDiagUnit, g₀] using this
    exact ⟨inv_mul_cancel₀ h20, inv_mul_cancel₀ h01, inv_mul_cancel₀ h12⟩
  exact ⟨g₀, ⟨x, y, hxy, hyx⟩, rfl⟩

private theorem witnessU_stronglyRegular : (matrixExampleAlgebra witnessU).IsStronglyRegular := by
  rw [SigmaTauAlgebra.isStronglyRegular_iff]; intro a
  rw [matrixExampleAlgebra_sigma, matrixExampleAlgebra_tau]
  fin_cases a
  · exact isStronglyRegularPair_diag3 _ (witnessDiagVec_ne_zero 0)
      (by norm_num [witnessDiagVec]) (by norm_num [witnessDiagVec]) (by norm_num [witnessDiagVec])
  · exact isStronglyRegularPair_diag3 _ (witnessDiagVec_ne_zero 1)
      (by norm_num [witnessDiagVec]) (by norm_num [witnessDiagVec]) (by norm_num [witnessDiagVec])

private theorem witnessU_der_linearIndependent :
    LinearIndependent ℂ (fun a : Fin 2 ↦ ((matrixExampleAlgebra witnessU).der a :
      Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let e01 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  let e02 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
  have h1 := congrArg (fun (φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ) ↦
    φ e01 0 1) hc
  have h2 := congrArg (fun (φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ) ↦
    φ e02 0 2) hc
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, SigmaTauDerivation.toLinearMap_apply,
    matrixExampleAlgebra_der_apply, LinearMap.zero_apply, Matrix.zero_apply, witnessU,
    witnessDiagUnit, Units.inv_mk, Matrix.mul_diagonal, Matrix.diagonal_mul, witnessDiagVec, e01,
    e02, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h1 h2
  norm_num at h1 h2
  have hc0_eq : (2 : ℂ) * (c 0 * (1 / 2) + c 1 * (3 / 4)) -
      3 * (c 0 * (2 / 3) + c 1 * (1 / 2)) = -c 0 := by ring
  have hc1_eq : (8 : ℂ) * (c 0 * (1 / 2) + c 1 * (3 / 4)) -
      6 * (c 0 * (2 / 3) + c 1 * (1 / 2)) = 3 * c 1 := by ring
  rw [h1, h2] at hc0_eq hc1_eq; norm_num at hc0_eq hc1_eq
  rw [Fin.forall_fin_two]; exact ⟨hc0_eq, hc1_eq⟩

private def witnessGamma : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]

private theorem witnessGamma_not_comm : ¬ Commute (witnessGamma 0) (witnessGamma 1) := by
  intro hcomm
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hcomm.eq
  simp [witnessGamma, Matrix.mul_apply, Fin.sum_univ_three] at h11

/-- Concrete non-degenerate `3 × 3` complex witness for the Section 5 matrix curvature
construction: commuting diagonal `U_0, U_1` yield a strongly regular symmetric
$(\sigma,\mathrm{id})$-algebra with `ℂ`-linearly independent derivations `{X_0, X_1}`,
non-commuting `Γ_0, Γ_1`, a unique symmetric left connection `conn`, twisted-linear curvature, and
non-vanishing curvature `Curv(X_0, X_1) ≠ 0`. -/
theorem matrixCurvature_concrete_witness :
    ∃ (U : Fin 2 → (Matrix (Fin 3) (Fin 3) ℂ)ˣ) (Γ : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
      (L : SigmaTauLieAlgebra (matrixExampleAlgebra U))
      (conn : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ)),
      (∀ a : Fin 2, (U a : Matrix (Fin 3) (Fin 3) ℂ).IsDiag) ∧
      (∀ a b : Fin 2,
        Commute (U a : Matrix (Fin 3) (Fin 3) ℂ) (U b : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (matrixExampleAlgebra U).IsStronglyRegular ∧ (matrixExampleAlgebra U).IsSymmetric ∧
      LinearIndependent ℂ (fun a : Fin 2 ↦ ((matrixExampleAlgebra U).der a :
        Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)) ∧ ¬ Commute (Γ 0) (Γ 1) ∧
      (∀ a b : Fin 2,
        L.R ((matrixExampleAlgebra U).tangentVec a ⊗ₜ[ℂ] (matrixExampleAlgebra U).tangentVec b) =
          (matrixExampleAlgebra U).tangentVec b ⊗ₜ[ℂ] (matrixExampleAlgebra U).tangentVec a) ∧
      (∀ a b : Fin 2, L.bracket ((matrixExampleAlgebra U).tangentVec a)
        ((matrixExampleAlgebra U).tangentVec b) = 0) ∧ conn.IsSymmetric ∧
      (∀ conn' : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ),
        conn'.IsSymmetric → conn' = conn) ∧
      (∀ (a : Fin 2) (A : Matrix (Fin 3) (Fin 3) ℂ),
        conn ((matrixExampleAlgebra U).tangentVec a) A = A - (U a : Matrix (Fin 3) (Fin 3) ℂ) *
          A * (↑(U a)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) * Γ a) ∧
      (∀ (a b : Fin 2) (F A : Matrix (Fin 3) (Fin 3) ℂ),
        conn.curvature L ((matrixExampleAlgebra U).tangentVec a)
            ((matrixExampleAlgebra U).tangentVec b) (F * A) =
          matrixConjAlgHom (U a) (matrixConjAlgHom (U b) F) * conn.curvature L
            ((matrixExampleAlgebra U).tangentVec a) ((matrixExampleAlgebra U).tangentVec b) A) ∧
      conn.curvature L ((matrixExampleAlgebra U).tangentVec 0)
        ((matrixExampleAlgebra U).tangentVec 1) ≠ 0 := by
  let L := matrixLieAlgebra witnessU witnessU_comm
  let conn :=
    matrixSymmConnectionOfLinearIndependent witnessU witnessGamma witnessU_der_linearIndependent
  have hSsymm := isSymmetric_matrixExampleAlgebra witnessU
  have hsymm := isSymmetric_matrixSymmConnectionOfLinearIndependent witnessU witnessGamma
    witnessU_der_linearIndependent
  refine ⟨witnessU, witnessGamma, L, conn, witnessU_isDiag, witnessU_comm,
    witnessU_stronglyRegular, hSsymm, witnessU_der_linearIndependent, witnessGamma_not_comm,
    fun a b ↦ matrixLieAlgebra_R_tmul witnessU witnessU_comm _ _,
    fun a b ↦ matrixLieAlgebra_bracket_eq_zero witnessU witnessU_comm _ _, hsymm,
    fun conn' hconn' ↦
      LeftConnection.subsingleton_isSymmetric witnessU_stronglyRegular hSsymm hconn' hsymm,
    matrixSymmConnectionOfLinearIndependent_apply witnessU witnessGamma
      witnessU_der_linearIndependent,
    fun a b F A ↦ matrixComplexConn_curvature_twistedLinear witnessU_comm conn a b F A, ?_⟩
  intro hzero
  have h0 : conn.curvature L ((matrixExampleAlgebra witnessU).tangentVec 0)
      ((matrixExampleAlgebra witnessU).tangentVec 1) (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 = 0 := by
    rw [hzero, LinearMap.zero_apply, Matrix.zero_apply]
  rw [matrixComplexConn_curvature_apply witnessU_comm conn
    (matrixSymmConnectionOfLinearIndependent_apply witnessU witnessGamma
      witnessU_der_linearIndependent) 0 1 1] at h0
  simp [witnessU, witnessDiagUnit, witnessDiagVec, witnessGamma, Matrix.mul_apply,
    Fin.sum_univ_three] at h0

private noncomputable def ceMatDiag : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := Matrix.diagonal ![1, 2]
  inv := Matrix.diagonal ![1, (2⁻¹ : ℚ)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num

private noncomputable def ceMatU : Fin 2 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ := fun _ ↦ ceMatDiag

private def ceMatGamma : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

/-- Counterexample showing Section 5 Example 2 (`symmetricsigmatau.tex`, eq. 5.5, L1503–1527)
requires linear-relation compatibility (`hcompat`) or linear independence (`hli`): on `M_2(ℚ)`
with commuting `U_0 = U_1 = diag(1, 2)`, `Γ_0 = 0`, `Γ_1 = 1`, we have `X_0 = X_1` in `TΣ`, yet
no left connection satisfies `∇_{X_a}(A) = A - U_a A U_a⁻¹ Γ_a`. -/
theorem matrixSymmConnection_counterexample :
    ∃ (U : Fin 2 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ),
      (∀ a b : Fin 2, Commute (U a : Matrix (Fin 2) (Fin 2) ℚ) (U b : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (matrixExampleAlgebra U).tangentVec 0 = (matrixExampleAlgebra U).tangentVec 1 ∧
      ¬ ∃ conn : LeftConnection (matrixExampleAlgebra U) (matrixConnLeftSigmaModule U Γ),
        ∀ (a : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℚ),
          conn ((matrixExampleAlgebra U).tangentVec a) A = A -
            (U a : Matrix (Fin 2) (Fin 2) ℚ) * A * (↑(U a)⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) * Γ a := by
  have htan : (matrixExampleAlgebra ceMatU).tangentVec 0 =
      (matrixExampleAlgebra ceMatU).tangentVec 1 := by
    apply Subtype.ext; ext A
    simp [matrixExampleAlgebra_der_apply, ceMatU]
  refine ⟨ceMatU, ceMatGamma, fun _ _ ↦ Commute.refl _, htan, ?_⟩
  rintro ⟨conn, hconn⟩
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
  have h0 := hconn 0 A
  have h1 := hconn 1 A
  rw [htan, h1] at h0
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h0
  simp [ceMatU, ceMatDiag, ceMatGamma, A, Matrix.mul_apply, Fin.sum_univ_two] at h01

end ConcreteWitness

end Papers.arxiv_2304_08918
