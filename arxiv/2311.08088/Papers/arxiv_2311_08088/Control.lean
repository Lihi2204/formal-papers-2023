module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Ahmed Aboudonia, John
   Lygeros, "Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time", arXiv:2311.08088
   (v3), https://arxiv.org/abs/2311.08088. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2311_08088.Dissipativity

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_2311_08088.MatrixGraph

/-!
# Dissipative Control for Linear Discrete-Time Systems

Formalization in Lean 4 under standard Lean axioms of Section III of
*Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time* (`arXiv:2311.08088v3`,
`Interconnection_DT_Dissipative_Sys_v3.tex`).

## Main declarations

* **Closed-loop system**: `closedLoopDynamics`, `closedLoopOutput`, `isAdmissibleDTSys_closedLoop`,
  `HasPDQuadraticQSRStorage.isQSRDissipative_closedLoop`.
* **Primal LMI**: `primalControlLMI`, `primalControlLMI_isSymm`,
  `hasPDQuadraticQSRStorage_and_neg_posDef_iff_primalControlLMI`,
  `exists_hasPDQuadraticQSRStorage_and_neg_posDef_iff_primalControlLMI`,
  `primalControlLMI_soundness`, `isQSRDissipative_not_hasPDQuadraticQSRStorage_witness`.
* **Dual LMI**: `dualControlLMI`, `dualControlLMI_isSymm`,
  `hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI`,
  `exists_hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI`, `dualControlLMI_soundness`,
  `literalDualControlLMI`, `literalDualControlLMI_counterexample`.
* **Stabilizability & detectability**: `isSchurStable_of_posDef_primalControlLMI`,
  `isStabilizable_of_posDef_primalControlLMI`,
  `isSchurStable_of_posSemidef_primalControlLMI_of_isDetectable`,
  `isStabilizable_of_posSemidef_primalControlLMI_of_isDetectable`,
  `isSchurStable_of_posDef_dualControlLMI`, `isStabilizable_of_posDef_dualControlLMI`,
  `isDetectable_of_posDef_dualControlLMI`, and sharpness/counterexample witnesses.
* **Zero-input stability & witness**: `isDiscreteLyapunovStable_zeroInput_of_posDefFun`,
  `isDiscreteLyapunovStable_of_hasPDQuadraticQSRStorage`,
  `isSchurStable_of_hasPDQuadraticQSRStorage_of_neg_posDef_of_isDetectable`,
  `isDiscreteGloballyAsymptoticallyStableIn_of_hasPDQuadraticQSRStorage`, and
  `unstable_openLoop_stabilized_primal_dual_witness`.

## Source correspondence

* Equations `(7a)–(7b)` (`\label{closed-loop}`): `closedLoopDynamics`, `closedLoopOutput`,
  `isAdmissibleDTSys_closedLoop`.
* Lemma 2 (`\label{lem:primalLMI}`, Eq. `(8)` `\label{LMIprimal}`): `primalControlLMI` and its
  fixed-gain/synthesis equivalences and soundness theorem.
* Lemma 3 (`\label{lem:dissipativecontroldual}`, Eq. `(9)` `\label{LMIdual}`, repaired `(2, 3)`
  block `G * 𝒮ᵀ`): `dualControlLMI` and its equivalences, soundness theorem, and counterexample.
* Remark 1: `isSchurStable_of_posDef_primalControlLMI`,
  `isSchurStable_of_posSemidef_primalControlLMI_of_isDetectable`,
  `isSchurStable_of_posDef_dualControlLMI`, `isDetectable_of_posDef_dualControlLMI`, and
  the `1 × 1` witnesses.
* End of Section III (`Q ≺ 0` zero-input stability):
  `isDiscreteLyapunovStable_zeroInput_of_posDefFun` and its linear/global asymptotic stability
  corollaries.

## Formalization notes

* **Lemma 3 (`\label{lem:dissipativecontroldual}`, Eq. `(9)` `\label{LMIdual}`)**: the `(2, 3)`
  block is written `G * 𝒮`, which is dimensionally ill-formed when `m ≠ p` and misses a transpose
  on `𝒮` even when `m = p` (`literalDualControlLMI_counterexample` exhibits a `Fin 2` plant
  satisfying `(9)` literally with `A` Schur stable, `(A, B)` stabilizable, `(A, C)` detectable,
  `Q ≺ 0`, and `R ≻ 0`, yet violating `(Q, S, R)`-dissipativity for every storage `V`). Replacing
  `G * 𝒮` by `G * 𝒮ᵀ` yields the exact equivalence in `dualControlLMI`.
* **Remark 1 (line 495 of `arXiv:2311.08088v3`)**: open-loop `(C, A)` detectability is not
  necessary for strict or non-strict dual `(9)` (`(A, B, G, C) = (2, 1, 1, 0)` with `K = -2`).
  Moreover, non-strict `(8)` requires closed-loop `(A + B * K, C)` detectability alongside `Q ≺ 0`
  to yield closed-loop Schur stability and `(A, B)` stabilizability
  (`nonstrictPrimal_without_isStabilizable_witness`).
-/

@[expose] public section

open Matrix Set Filter
open scoped Topology

namespace Papers.arxiv_2311_08088

/-! ### 1. Closed-Loop Linear Discrete-Time System -/

section ClosedLoop
variable {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]

/-- State-feedback closed-loop dynamics `x⁺ = (A + B * K) *ᵥ x + G *ᵥ u` for the linear
discrete-time system `x⁺ = A *ᵥ x + B *ᵥ v + G *ᵥ u` with state feedback `v = K *ᵥ x`. -/
def closedLoopDynamics (A : Matrix n n ℝ) (B : Matrix n r ℝ) (K : Matrix r n ℝ)
    (G : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  (A + B * K) *ᵥ x + G *ᵥ u

theorem closedLoopDynamics_def (A : Matrix n n ℝ) (B : Matrix n r ℝ) (K : Matrix r n ℝ)
    (G : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    closedLoopDynamics A B K G x u = (A + B * K) *ᵥ x + G *ᵥ u := rfl

@[simp, grind =]
theorem closedLoopDynamics_apply (A : Matrix n n ℝ) (B : Matrix n r ℝ) (K : Matrix r n ℝ)
    (G : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    closedLoopDynamics A B K G x u = (A + B * K) *ᵥ x + G *ᵥ u := rfl

/-- Closed-loop output map `y = C *ᵥ x`. -/
def closedLoopOutput (C : Matrix p n ℝ) (x : n → ℝ) : p → ℝ := C *ᵥ x

theorem closedLoopOutput_def (C : Matrix p n ℝ) (x : n → ℝ) :
    closedLoopOutput C x = C *ᵥ x := rfl

@[simp, grind =]
theorem closedLoopOutput_apply (C : Matrix p n ℝ) (x : n → ℝ) :
    closedLoopOutput C x = C *ᵥ x := rfl

/-- The closed-loop linear system is admissible. -/
theorem isAdmissibleDTSys_closedLoop (A : Matrix n n ℝ) (B : Matrix n r ℝ) (K : Matrix r n ℝ)
    (G : Matrix n m ℝ) (C : Matrix p n ℝ) :
    IsAdmissibleDTSys (closedLoopDynamics A B K G) (closedLoopOutput C) :=
  isAdmissibleDTSys_linear (A + B * K) G C

/-- Positive definite quadratic KYP feasibility certifies global `(Q, S, R)`-dissipativity of
the closed-loop system `(closedLoopDynamics A B K G, closedLoopOutput C)`. -/
theorem HasPDQuadraticQSRStorage.isQSRDissipative_closedLoop [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {K : Matrix r n ℝ} {G : Matrix n m ℝ}
    {C : Matrix p n ℝ} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (h : HasPDQuadraticQSRStorage (A + B * K) G C Q S R) :
    IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R :=
  h.isQSRDissipative

end ClosedLoop

/-! ### 2. Matrix Inversion, Congruence, and Spectral Helpers -/

section Helpers
variable {α β : Type*}

private lemma posSemidef_submatrix_equiv_iff (e : α ≃ β)
    (M : Matrix β β ℝ) : (M.submatrix e e).PosSemidef ↔ M.PosSemidef :=
  ⟨fun h ↦ by convert h.submatrix e.symm using 1; ext i j; simp, fun h ↦ h.submatrix e⟩

private lemma posDef_submatrix_equiv_iff (e : α ≃ β)
    (M : Matrix β β ℝ) : (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by convert h.submatrix e.symm.injective using 1; ext i j; simp,
   fun h ↦ h.submatrix e.injective⟩

private lemma conj_inv_eq [Fintype α] [DecidableEq α] {M T : Matrix α α ℝ} (hT : IsUnit T) :
    M = (T⁻¹)ᵀ * (Tᵀ * M * T) * T⁻¹ := by
  have hTTinv : T * T⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hT)
  rw [Matrix.mul_assoc _ _ T⁻¹, Matrix.mul_assoc (Tᵀ * M) T T⁻¹, hTTinv, Matrix.mul_one,
    ← Matrix.mul_assoc (T⁻¹)ᵀ Tᵀ M, ← transpose_mul, hTTinv, transpose_one, Matrix.one_mul]

private lemma posSemidef_congr_iff [Fintype α] [DecidableEq α] {M T : Matrix α α ℝ}
    (hT : IsUnit T) : (Tᵀ * M * T).PosSemidef ↔ M.PosSemidef :=
  ⟨fun h ↦ by rw [conj_inv_eq (M := M) hT]; exact posSemidef_transpose_mul_mul h T⁻¹,
   fun h ↦ posSemidef_transpose_mul_mul h T⟩

private lemma mulVec_injective_of_isUnit [Fintype α] [DecidableEq α] {T : Matrix α α ℝ}
    (hT : IsUnit T) : Function.Injective T.mulVec := fun x y hxy ↦ by
  have hTinvT : T⁻¹ * T = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hT)
  calc x = (T⁻¹ * T) *ᵥ x := by rw [hTinvT, one_mulVec]
    _ = T⁻¹ *ᵥ (T *ᵥ x) := (mulVec_mulVec _ _ _).symm
    _ = T⁻¹ *ᵥ (T *ᵥ y) := by rw [hxy]
    _ = (T⁻¹ * T) *ᵥ y := mulVec_mulVec _ _ _
    _ = y := by rw [hTinvT, one_mulVec]

private lemma posDef_congr_iff [Fintype α] [DecidableEq α] {M T : Matrix α α ℝ}
    (hT : IsUnit T) : (Tᵀ * M * T).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by
    rw [conj_inv_eq (M := M) hT]
    exact (posDef_transpose_mul_mul_iff_injective h T⁻¹).mpr
      (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr hT)),
   fun h ↦ (posDef_transpose_mul_mul_iff_injective h T).mpr (mulVec_injective_of_isUnit hT)⟩

private lemma isUnit_of_inv_isUnit {p : Type*} [Fintype p] [DecidableEq p] {Q : Matrix p p ℝ}
    (hinv : IsUnit Q⁻¹) : IsUnit Q := by
  by_cases hne : Nonempty p
  · by_contra hnu
    have hdet0 : Q.det = 0 := by
      by_contra h0; exact hnu ((isUnit_iff_isUnit_det Q).mpr (IsUnit.mk0 Q.det h0))
    have hq0 : Q⁻¹ = 0 := by rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
    rw [hq0] at hinv
    have hdet1 : IsUnit (0 : Matrix p p ℝ).det := (isUnit_iff_isUnit_det _).mp hinv
    simp at hdet1
  · have : IsEmpty p := not_nonempty_iff.mp hne
    rw [isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one

private lemma neg_posDef_inv_iff {p : Type*} [Fintype p] [DecidableEq p] {Q : Matrix p p ℝ} :
    (-Q⁻¹).PosDef ↔ (-Q).PosDef := by
  refine ⟨fun h ↦ ?_, neg_posDef_inv⟩
  have hQ_u : IsUnit Q := isUnit_of_inv_isUnit (isUnit_of_neg_posDef h)
  have hinv2 := neg_posDef_inv h
  rwa [nonsing_inv_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ_u)] at hinv2

private lemma exists_pos_posSemidef_sub_smul_one {p : Type*} [Finite p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (M - μ • (1 : Matrix p p ℝ)).PosSemidef := by
  have := Fintype.ofFinite p
  by_cases hne : Nonempty p
  · let hH := hM.isHermitian
    have hμpos : 0 < minEigenvalue hH := by
      rw [minEigenvalue_def, ascEigenvalues_def]
      let k : Fin (Fintype.card p) := (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card p)).rev
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
      have heig : hH.eigenvalues₀ k = hH.eigenvalues (e k) := by simp [IsHermitian.eigenvalues, e]
      rw [heig]; exact hM.eigenvalues_pos (e k)
    exact ⟨minEigenvalue hH, hμpos, (smul_one_le_and_le_smul_one_of_isHermitian hH).1⟩
  · have : IsEmpty p := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, posSemidef_iff_isSymm_real.mpr ⟨?_, fun x ↦ ?_⟩⟩
    · ext i; exact isEmptyElim i
    · have hx : x = 0 := funext isEmptyElim; simp [hx]

private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  have hAs : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hDs : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  refine posSemidef_iff_isSymm_real.mpr ⟨by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, hAs.eq, hDs.eq], fun z ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr z, fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg
    (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (by simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

private lemma fromBlocks_symm_inv_blocks {p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq p] [DecidableEq m] {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hQs : Q.IsSymm) (hRs : R.IsSymm) (hMu : IsUnit (fromBlocks Q S Sᵀ R)) :
    let M := (fromBlocks Q S Sᵀ R)⁻¹
    M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ ∧
      fromBlocks Q S Sᵀ R *
        fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ = 1 := by
  intro M
  have hMs : M.IsSymm :=
    (by ext (i | i) (j | j) <;> simp [hQs.apply, hRs.apply] : (fromBlocks Q S Sᵀ R).IsSymm).inv
  have hS21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    ext i j; exact hMs.apply (Sum.inl j) (Sum.inr i)
  have hMblk : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ := by
    rw [← hS21, fromBlocks_toBlocks]
  exact ⟨hMblk, by rw [← hMblk]; exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hMu)⟩

private lemma isSchurStable_of_hasPDQuadraticQSRStorage_aux {n m p : Type*}
    [Fintype n] [Fintype p] [DecidableEq n]
    {A_cl : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hPD : HasPDQuadraticQSRStorage A_cl G C Q S R) (hQ : (-Q).PosDef)
    (hdet : Matrix.IsDetectable A_cl C) :
    A_cl.IsSchurStable := by
  classical
  obtain ⟨_, _, P, hP, hkyp⟩ := hPD
  have h11 : (Matrix.steinLinearMap A_cl P - Cᵀ * (-Q) * C).PosSemidef := by
    have hsub := hkyp.submatrix (Sum.inl : n → n ⊕ m)
    convert hsub using 1
    have hCQ : Cᵀ * (-Q) * C = -(Cᵀ * Q * C) := by simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [Matrix.steinLinearMap_apply, hCQ, sub_neg_eq_add]
    ext i j
    simp [linearQSRKYP_def, sub_eq_add_neg]; abel
  obtain ⟨μ, hμ_pos, hQ_μ⟩ := exists_pos_posSemidef_sub_smul_one hQ
  have hC_μ : (Cᵀ * (-Q - μ • 1) * C).PosSemidef := posSemidef_transpose_mul_mul hQ_μ C
  have hcomb : (Matrix.steinLinearMap A_cl (μ⁻¹ • P) - Cᵀ * C).PosSemidef := by
    have hsum := (h11.add hC_μ).smul (inv_nonneg.mpr hμ_pos.le)
    convert hsum using 1
    have hCt : Cᵀ * (-Q - μ • (1 : Matrix p p ℝ)) * C = Cᵀ * (-Q) * C - μ • (Cᵀ * C) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hCt, sub_add_sub_cancel, smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hμ_pos.ne',
      one_smul]
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    (hP.posSemidef.smul (inv_nonneg.mpr hμ_pos.le)) hcomb hdet

private lemma not_isSchurStable_of_one_le_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (i : n) (hpow : ∀ k : ℕ, 1 ≤ (A ^ k) i i) : ¬ A.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  intro hA
  have h00 : Tendsto (fun k : ℕ ↦ (A ^ k) i i) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) i
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' h00 hpow
  norm_num at hle

end Helpers

/-! ### 3. Primal Dissipative Control LMI -/

section PrimalLMI
variable {n r m p : Type*} [Fintype n] [Fintype r] [Fintype p]

/-- Symmetric `4 × 4` block LMI matrix for primal `(Q, S, R)`-dissipative state-feedback
control synthesis, indexed on `(n ⊕ n) ⊕ (m ⊕ p)`. -/
def primalControlLMI (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) (Qinv : Matrix p p ℝ)
    (P : Matrix n n ℝ) (Z : Matrix r n ℝ) :
    Matrix ((n ⊕ n) ⊕ (m ⊕ p)) ((n ⊕ n) ⊕ (m ⊕ p)) ℝ :=
  fromBlocks
    (fromBlocks P (A * P + B * Z) (A * P + B * Z)ᵀ P)
    (fromBlocks G 0 (P * Cᵀ * S) (P * Cᵀ))
    (fromBlocks Gᵀ (Sᵀ * C * P) 0 (C * P))
    (fromBlocks R 0 0 (-Qinv))

theorem primalControlLMI_def (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) (Qinv : Matrix p p ℝ)
    (P : Matrix n n ℝ) (Z : Matrix r n ℝ) :
    primalControlLMI A B G C S R Qinv P Z =
      fromBlocks
        (fromBlocks P (A * P + B * Z) (A * P + B * Z)ᵀ P)
        (fromBlocks G 0 (P * Cᵀ * S) (P * Cᵀ))
        (fromBlocks Gᵀ (Sᵀ * C * P) 0 (C * P))
        (fromBlocks R 0 0 (-Qinv)) := rfl

/-- `primalControlLMI` is symmetric whenever `P`, `R`, and `Qinv` are symmetric. -/
theorem primalControlLMI_isSymm (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (S : Matrix p m ℝ) {R : Matrix m m ℝ} {Qinv : Matrix p p ℝ}
    {P : Matrix n n ℝ} (Z : Matrix r n ℝ) (hP : P.IsSymm) (hR : R.IsSymm)
    (hQinv : Qinv.IsSymm) :
    (primalControlLMI A B G C S R Qinv P Z).IsSymm := by
  rw [primalControlLMI_def, IsSymm, fromBlocks_transpose, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fromBlocks_transpose, hP.eq, hR.eq, hQinv.eq, Matrix.mul_assoc]

private lemma primalControlLMI_posSemidef_iff_neg_linearQSRKYP [Finite m]
    [DecidableEq n] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix r n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    {P : Matrix n n ℝ} (hP : P.PosDef) (hQ : (-Q).PosDef) :
    (primalControlLMI A B G C S R Q⁻¹ P (K * P)).PosSemidef ↔
      (-linearQSRKYP (A + B * K) G C Q S R P⁻¹).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPu : IsUnit P := hP.isUnit
  have hQinv : (-Q⁻¹).PosDef := neg_posDef_inv hQ
  have hQu : IsUnit Q := isUnit_of_neg_posDef hQ
  have hQinv_u : IsUnit Q⁻¹ := isUnit_of_neg_posDef hQinv
  let A_K := A + B * K
  have hAKP : A * P + B * (K * P) = A_K * P := by simp only [A_K, Matrix.add_mul, Matrix.mul_assoc]
  let e₁ : ((n ⊕ n) ⊕ m) ⊕ p ≃ (n ⊕ n) ⊕ (m ⊕ p) := Equiv.sumAssoc (n ⊕ n) m p
  let M₃ : Matrix ((n ⊕ n) ⊕ m) ((n ⊕ n) ⊕ m) ℝ :=
    fromBlocks (fromBlocks P (A_K * P) (A_K * P)ᵀ P) (fromRows G (P * Cᵀ * S))
      (fromCols Gᵀ (Sᵀ * C * P)) R
  let col : Matrix ((n ⊕ n) ⊕ m) p ℝ := fromRows (fromRows 0 (P * Cᵀ)) 0
  have hre₁ : (primalControlLMI A B G C S R Q⁻¹ P (K * P)).submatrix e₁ e₁ =
      fromBlocks M₃ col colᵀ (-Q⁻¹) := by
    rw [primalControlLMI_def, hAKP]
    ext (((i | i) | i) | i) (((j | j) | j) | j) <;>
      simp [e₁, M₃, col, transpose_fromRows, hPs.eq, Matrix.mul_assoc]
  have h1 : (primalControlLMI A B G C S R Q⁻¹ P (K * P)).PosSemidef ↔
      (M₃ - col * (-Q⁻¹)⁻¹ * colᵀ).PosSemidef := by
    rw [← posSemidef_submatrix_equiv_iff e₁, hre₁, posSemidef_fromBlocks₂₂_iff hQinv]
  have hnegQ : -(-Q⁻¹)⁻¹ = Q := by
    have hinv_neg : (-Q⁻¹)⁻¹ = -(Q⁻¹)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQinv_u)]
    rw [hinv_neg, neg_neg, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQu)]
  have hschur₃ : M₃ - col * (-Q⁻¹)⁻¹ * colᵀ =
      fromBlocks (fromBlocks P (A_K * P) (A_K * P)ᵀ (P + P * Cᵀ * Q * C * P))
        (fromRows G (P * Cᵀ * S)) (fromCols Gᵀ (Sᵀ * C * P)) R := by
    have hneg_col : -(col * (-Q⁻¹)⁻¹ * colᵀ) =
        fromBlocks (fromBlocks 0 0 0 (P * Cᵀ * Q * C * P)) 0 0 0 := by
      rw [show -(col * (-Q⁻¹)⁻¹ * colᵀ) = col * (-(-Q⁻¹)⁻¹) * colᵀ by
        simp [Matrix.mul_neg, Matrix.neg_mul], hnegQ]
      ext ((i | i) | i) ((j | j) | j) <;>
        simp [col, transpose_fromRows, Matrix.mul_assoc, hPs.eq]
    rw [show col * (-Q⁻¹)⁻¹ * colᵀ = -(-(col * (-Q⁻¹)⁻¹ * colᵀ)) from (neg_neg _).symm, hneg_col]
    ext ((i | i) | i) ((j | j) | j) <;> simp [M₃, sub_eq_add_neg]
  let e₂ : n ⊕ (n ⊕ m) ≃ (n ⊕ n) ⊕ m := (Equiv.sumAssoc n n m).symm
  let B₂ := fromCols (A_K * P) G
  let D₂ := fromBlocks (P + P * Cᵀ * Q * C * P) (P * Cᵀ * S) (Sᵀ * C * P) R
  have hre₂ : (M₃ - col * (-Q⁻¹)⁻¹ * colᵀ).submatrix e₂ e₂ = fromBlocks P B₂ B₂ᵀ D₂ := by
    rw [hschur₃]; ext (i | (i | i)) (j | (j | j)) <;> simp [e₂, B₂, D₂, transpose_fromCols]
  have h2 : (M₃ - col * (-Q⁻¹)⁻¹ * colᵀ).PosSemidef ↔ (D₂ - B₂ᵀ * P⁻¹ * B₂).PosSemidef := by
    rw [← posSemidef_submatrix_equiv_iff e₂, hre₂, posSemidef_fromBlocks₁₁_iff hP]
  let T : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks P⁻¹ 0 0 1
  have hTu : IsUnit T := by
    rw [isUnit_iff_isUnit_det]; simp only [T, det_fromBlocks_zero₁₂, det_one, mul_one]
    exact (isUnit_iff_isUnit_det _).mp hP.inv.isUnit
  have hTs : Tᵀ = T := by simp [T, fromBlocks_transpose, hPs.inv.eq]
  have hcon : Tᵀ * (D₂ - B₂ᵀ * P⁻¹ * B₂) * T = -linearQSRKYP A_K G C Q S R P⁻¹ := by
    have hPPinv : P⁻¹ * P = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hPu)
    have hPinvP : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hPu)
    have hB2t : B₂ᵀ * P⁻¹ * B₂ = fromBlocks (P * A_Kᵀ * P⁻¹ * A_K * P) (P * A_Kᵀ * P⁻¹ * G)
        (Gᵀ * P⁻¹ * A_K * P) (Gᵀ * P⁻¹ * G) := by
      rw [show B₂ᵀ = fromRows (P * A_Kᵀ) Gᵀ by
        rw [show B₂ = fromCols (A_K * P) G from rfl, transpose_fromCols, transpose_mul, hPs.eq]]
      ext (i | i) (j | j) <;> simp [B₂, Matrix.mul_assoc]
    have hmid : D₂ - B₂ᵀ * P⁻¹ * B₂ =
        fromBlocks (P + P * Cᵀ * Q * C * P - P * A_Kᵀ * P⁻¹ * A_K * P)
          (P * Cᵀ * S - P * A_Kᵀ * P⁻¹ * G) (Sᵀ * C * P - Gᵀ * P⁻¹ * A_K * P)
          (R - Gᵀ * P⁻¹ * G) := by ext (i | i) (j | j) <;> simp [D₂, hB2t]
    rw [hTs, hmid]
    simp only [T, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.one_mul, Matrix.mul_one, linearQSRKYP_def, fromBlocks_neg]
    congr 1
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc, hPinvP, Matrix.mul_one]
      have h1' : P⁻¹ * (P * Cᵀ * Q * C * P) * P⁻¹ = Cᵀ * Q * C := by
        simp only [Matrix.mul_assoc]
        rw [hPinvP, Matrix.mul_one, ← Matrix.mul_assoc P⁻¹ P, hPPinv, Matrix.one_mul]
      have h2' : P⁻¹ * (P * A_Kᵀ * P⁻¹ * A_K * P) * P⁻¹ = A_Kᵀ * P⁻¹ * A_K := by
        simp only [Matrix.mul_assoc]
        rw [hPinvP, Matrix.mul_one, ← Matrix.mul_assoc P⁻¹ P, hPPinv, Matrix.one_mul]
      rw [h1', h2']; abel
    · rw [Matrix.mul_sub, show P⁻¹ * (P * Cᵀ * S) = Cᵀ * S by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P⁻¹ P, hPPinv, Matrix.one_mul],
        show P⁻¹ * (P * A_Kᵀ * P⁻¹ * G) = A_Kᵀ * P⁻¹ * G by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P⁻¹ P, hPPinv, Matrix.one_mul],
        neg_sub]
    · rw [Matrix.sub_mul, show Sᵀ * C * P * P⁻¹ = Sᵀ * C by
          simp only [Matrix.mul_assoc, hPinvP, Matrix.mul_one],
        show Gᵀ * P⁻¹ * A_K * P * P⁻¹ = Gᵀ * P⁻¹ * A_K by
          simp only [Matrix.mul_assoc, hPinvP, Matrix.mul_one], neg_sub]
    · rw [neg_sub]
  refine h1.trans (h2.trans ?_); rw [← posSemidef_congr_iff hTu, hcon]

/-- **Primal dissipative control LMI equivalence (fixed gain `K`)**: `A + B * K` admits a
positive definite quadratic `(Q, S, R)` storage with `Q ≺ 0` iff `R` is symmetric, `-Q⁻¹ ≻ 0`,
and `primalControlLMI A B G C S R Q⁻¹ P (K * P) ⪰ 0` holds for some `P ≻ 0`. -/
theorem hasPDQuadraticQSRStorage_and_neg_posDef_iff_primalControlLMI [Finite m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (K : Matrix r n ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    (HasPDQuadraticQSRStorage (A + B * K) G C Q S R ∧ (-Q).PosDef) ↔
      (R.IsSymm ∧ (-Q⁻¹).PosDef ∧ ∃ P : Matrix n n ℝ, P.PosDef ∧
        (primalControlLMI A B G C S R Q⁻¹ P (K * P)).PosSemidef) := by
  classical
  constructor
  · rintro ⟨⟨_, hR, P0, hP0, hkyp⟩, hQ⟩
    refine ⟨hR, neg_posDef_inv hQ, P0⁻¹, hP0.inv, ?_⟩
    rw [primalControlLMI_posSemidef_iff_neg_linearQSRKYP A B G C K Q S R hP0.inv hQ]
    simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP0.isUnit)] using hkyp
  · rintro ⟨hR, hQinv, P, hP, hlmi⟩
    have hQ : (-Q).PosDef := neg_posDef_inv_iff.mp hQinv
    have hQs : Q.IsSymm := by
      have := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
      simpa [IsSymm, transpose_neg] using this
    refine ⟨⟨hQs, hR, P⁻¹, hP.inv, ?_⟩, hQ⟩
    exact (primalControlLMI_posSemidef_iff_neg_linearQSRKYP A B G C K Q S R hP hQ).mp hlmi

/-- **Primal dissipative control LMI synthesis equivalence**: there exists a feedback gain `K`
yielding a positive definite quadratic `(Q, S, R)` storage with `Q ≺ 0` iff `R` is symmetric,
`-Q⁻¹ ≻ 0`, and `primalControlLMI A B G C S R Q⁻¹ P Z ⪰ 0` holds for some `P ≻ 0` and `Z`. -/
theorem exists_hasPDQuadraticQSRStorage_and_neg_posDef_iff_primalControlLMI [Finite m]
    [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    ((∃ K : Matrix r n ℝ, HasPDQuadraticQSRStorage (A + B * K) G C Q S R) ∧ (-Q).PosDef) ↔
      (R.IsSymm ∧ (-Q⁻¹).PosDef ∧ ∃ (P : Matrix n n ℝ) (Z : Matrix r n ℝ), P.PosDef ∧
        (primalControlLMI A B G C S R Q⁻¹ P Z).PosSemidef) := by
  classical
  constructor
  · rintro ⟨⟨K, hK⟩, hQ⟩
    obtain ⟨hR, hQinv, P, hP, hlmi⟩ :=
      (hasPDQuadraticQSRStorage_and_neg_posDef_iff_primalControlLMI A B K G C Q S R).mp ⟨hK, hQ⟩
    exact ⟨hR, hQinv, P, K * P, hP, hlmi⟩
  · rintro ⟨hR, hQinv, P, Z, hP, hlmi⟩
    have hKZ : (Z * P⁻¹) * P = Z := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit),
        Matrix.mul_one]
    obtain ⟨hK, hQ⟩ := (hasPDQuadraticQSRStorage_and_neg_posDef_iff_primalControlLMI
      A B (Z * P⁻¹) G C Q S R).mpr ⟨hR, hQinv, P, hP, by rwa [hKZ]⟩
    exact ⟨⟨Z * P⁻¹, hK⟩, hQ⟩

/-- **Primal control soundness recovery**: feasible `(P, Z, Qinv)` with `P ≻ 0` and `-Qinv ≻ 0`
yields the dissipative feedback gain `K = Z * P⁻¹` and explicit quadratic storage
`V x = x ⬝ᵥ (P⁻¹ *ᵥ x)` certifying `(Qinv⁻¹, S, R)`-dissipativity of the closed-loop system. -/
theorem primalControlLMI_soundness [Fintype m] [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {Qinv : Matrix p p ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hP : P.PosDef) (hQinv : (-Qinv).PosDef)
    (hlmi : (primalControlLMI A B G C S R Qinv P Z).PosSemidef) :
    let K := Z * P⁻¹
    let Q := Qinv⁻¹
    (-Q).PosDef ∧ HasPDQuadraticQSRStorage (A + B * K) G C Q S R ∧
      IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R ∧
      HasLocalStorage (closedLoopDynamics A B K G) (closedLoopOutput C) Set.univ
        (qsrSupply Q S R) (fun x ↦ x ⬝ᵥ (P⁻¹ *ᵥ x)) := by
  intro K Q
  have hQ : (-Q).PosDef := neg_posDef_inv hQinv
  have hQs : Q.IsSymm := by
    have := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
    simpa [IsSymm, transpose_neg] using this
  have hlmi_symm : (primalControlLMI A B G C S R Qinv P Z).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hlmi.isHermitian
  have hR : R.IsSymm := by
    ext i j; exact hlmi_symm.apply (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
  have hQinv_eq : Q⁻¹ = Qinv :=
    nonsing_inv_nonsing_inv Qinv ((isUnit_iff_isUnit_det _).mp (isUnit_of_neg_posDef hQinv))
  have hKZ : K * P = Z := by
    simp only [K, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit),
      Matrix.mul_one]
  have hkyp : (-linearQSRKYP (A + B * K) G C Q S R P⁻¹).PosSemidef := by
    refine (primalControlLMI_posSemidef_iff_neg_linearQSRKYP A B G C K Q S R hP hQ).mp ?_
    rwa [hQinv_eq, hKZ]
  have hPD : HasPDQuadraticQSRStorage (A + B * K) G C Q S R := ⟨hQs, hR, P⁻¹, hP.inv, hkyp⟩
  have hPs_inv : P⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.inv.isHermitian
  have hle := (quadratic_qsr_iff_posSemidef_neg_linearQSRKYP (A + B * K) G C S hPs_inv hQs hR).mpr
    hkyp
  refine ⟨hQ, hPD, hPD.isQSRDissipative_closedLoop,
    (posDef_isPosDefFun_quad hP.inv).isPosSemidefFun, fun x _ u ↦ hle x u⟩

/-- **Separation between general `(Q, S, R)`-dissipativity and PD quadratic storage**: the `1 × 1`
system `A = 0, B = 0, G = 1, C = 0` with `Q = -1, S = 0, R = 0` is globally `(Q, S, R)`-dissipative
(with `V ≡ 0`) yet admits no positive definite quadratic storage for any feedback gain `K`. -/
theorem isQSRDissipative_not_hasPDQuadraticQSRStorage_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1; let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 0
    ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
      IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R ∧
        ¬ HasPDQuadraticQSRStorage (A + B * K) G C Q S R := by
  intro A B G C Q S R K
  refine ⟨⟨by simp [Q, IsSymm], by simp [R, IsSymm], fun _ ↦ 0,
      ⟨mem_univ 0, rfl, fun _ _ ↦ le_rfl⟩, fun x _ u ↦ ?_⟩, fun hPD ↦ ?_⟩
  · simp [closedLoopOutput_apply, C, Q, S, R]
  · obtain ⟨_, _, P, hP, hkyp⟩ := hPD
    have hsub := posSemidef_R_sub_of_neg_linearQSRKYP hkyp
    simp only [R, G, transpose_one, Matrix.mul_one, Matrix.one_mul, zero_sub] at hsub
    have hP00_pos : 0 < P 0 0 := hP.diag_pos (i := 0)
    have hneg00 : 0 ≤ (-P) 0 0 := hsub.diag_nonneg (i := 0)
    simp only [Matrix.neg_apply] at hneg00; linarith

end PrimalLMI

/-! ### 4. Dual Dissipative Control LMI -/

section DualLMI
variable {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]

/-- Symmetric `3 × 3` block LMI matrix for dual `(𝒬, 𝒮, ℛ)`-dissipative state-feedback control
synthesis on `n ⊕ (n ⊕ p)`, with the repaired `(2, 3)` block `G * 𝒮ᵀ` (`n × p`). -/
def dualControlLMI (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (𝒬 : Matrix p p ℝ) (𝒮 : Matrix p m ℝ) (ℛ : Matrix m m ℝ)
    (P : Matrix n n ℝ) (Z : Matrix r n ℝ) :
    Matrix (n ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ :=
  fromBlocks P (fromCols (A * P + B * Z)ᵀ (P * Cᵀ))
    (fromRows (A * P + B * Z) (C * P))
    (fromBlocks (P - G * ℛ * Gᵀ) (G * 𝒮ᵀ) (𝒮 * Gᵀ) (-𝒬))

theorem dualControlLMI_def (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (𝒬 : Matrix p p ℝ) (𝒮 : Matrix p m ℝ) (ℛ : Matrix m m ℝ)
    (P : Matrix n n ℝ) (Z : Matrix r n ℝ) :
    dualControlLMI A B G C 𝒬 𝒮 ℛ P Z =
      fromBlocks P (fromCols (A * P + B * Z)ᵀ (P * Cᵀ))
        (fromRows (A * P + B * Z) (C * P))
        (fromBlocks (P - G * ℛ * Gᵀ) (G * 𝒮ᵀ) (𝒮 * Gᵀ) (-𝒬)) := rfl

/-- `dualControlLMI` is symmetric whenever `P`, `𝒬`, and `ℛ` are symmetric. -/
theorem dualControlLMI_isSymm (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) {𝒬 : Matrix p p ℝ} (𝒮 : Matrix p m ℝ) {ℛ : Matrix m m ℝ}
    {P : Matrix n n ℝ} (Z : Matrix r n ℝ) (hP : P.IsSymm) (h𝒬 : 𝒬.IsSymm) (hℛ : ℛ.IsSymm) :
    (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).IsSymm := by
  rw [dualControlLMI_def, IsSymm, fromBlocks_transpose, fromBlocks_inj]
  refine ⟨hP.eq, ?_, ?_, ?_⟩ <;>
    simp [transpose_fromRows, transpose_fromCols, fromBlocks_transpose, hP.eq, hℛ.eq, h𝒬.eq,
      Matrix.mul_assoc]

private lemma linearQSRKYP_eq_dualization_lhs [Fintype p] [DecidableEq n] [DecidableEq m]
    (A_K : Matrix n n ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) (P0 : Matrix n n ℝ) :
    let 𝒜 : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks (-P0) 0 0 (-R)
    let ℬ : Matrix (n ⊕ m) (n ⊕ p) ℝ := fromBlocks 0 0 0 (-Sᵀ)
    let 𝒞 : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks P0 0 0 (-Q)
    let M : Matrix (n ⊕ p) (n ⊕ m) ℝ := fromBlocks A_K G C 0
    linearQSRKYP A_K G C Q S R P0 =
      (fromRows (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) M)ᵀ * fromBlocks 𝒜 ℬ ℬᵀ 𝒞 *
        fromRows (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) M := by
  intro 𝒜 ℬ 𝒞 M
  rw [fromRows_one_transpose_mul_fromBlocks]
  have hBt : ℬᵀ = fromBlocks 0 0 0 (-S) := by simp [ℬ, fromBlocks_transpose]
  have hMt : Mᵀ = fromBlocks A_Kᵀ Cᵀ Gᵀ 0 := by simp [M, fromBlocks_transpose]
  rw [hBt, hMt]
  simp only [𝒜, ℬ, 𝒞, M, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg, linearQSRKYP_def]
  ext (i | i) (j | j) <;> (simp [sub_eq_add_neg]; abel)

private lemma dualization_inv_eq [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    {𝒬 : Matrix p p ℝ} {𝒮 : Matrix p m ℝ} {ℛ : Matrix m m ℝ}
    {P P0 : Matrix n n ℝ} (hP : P0 * P = 1)
    (hMQ : fromBlocks Q S Sᵀ R * fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ = 1) :
    let Ψ : Matrix ((n ⊕ m) ⊕ (n ⊕ p)) ((n ⊕ m) ⊕ (n ⊕ p)) ℝ :=
      fromBlocks (fromBlocks (-P0) 0 0 (-R)) (fromBlocks 0 0 0 (-Sᵀ))
        (fromBlocks 0 0 0 (-Sᵀ))ᵀ (fromBlocks P0 0 0 (-Q))
    let Ψinv : Matrix ((n ⊕ m) ⊕ (n ⊕ p)) ((n ⊕ m) ⊕ (n ⊕ p)) ℝ :=
      fromBlocks (fromBlocks (-P) 0 0 (-ℛ)) (fromBlocks 0 0 0 (-𝒮ᵀ))
        (fromBlocks 0 0 0 (-𝒮)) (fromBlocks P 0 0 (-𝒬))
    IsUnit Ψ ∧ Ψ⁻¹ = Ψinv := by
  intro Ψ Ψinv
  have hMQ' := hMQ; rw [← fromBlocks_one] at hMQ'
  have h11 : Q * 𝒬 + S * 𝒮ᵀ = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ hMQ'; rw [toBlocks_fromBlocks₁₁] at h
    simpa [fromBlocks_multiply] using h
  have h12 : Q * 𝒮 + S * ℛ = 0 := by
    have h := congrArg Matrix.toBlocks₁₂ hMQ'; rw [toBlocks_fromBlocks₁₂] at h
    simpa [fromBlocks_multiply] using h
  have h21 : Sᵀ * 𝒬 + R * 𝒮ᵀ = 0 := by
    have h := congrArg Matrix.toBlocks₂₁ hMQ'; rw [toBlocks_fromBlocks₂₁] at h
    simpa [fromBlocks_multiply] using h
  have h22 : Sᵀ * 𝒮 + R * ℛ = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ hMQ'; rw [toBlocks_fromBlocks₂₂] at h
    simpa [fromBlocks_multiply] using h
  have hmul : Ψ * Ψinv = 1 := by
    have hBt : (fromBlocks (0 : Matrix n n ℝ) 0 0 (-Sᵀ))ᵀ = fromBlocks 0 0 0 (-S) := by
      simp [fromBlocks_transpose]
    simp only [Ψ, Ψinv, hBt, fromBlocks_multiply, fromBlocks_add, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_zero, neg_neg, hP]
    rw [← fromBlocks_one]
    congr 1
    · rw [add_comm (R * ℛ) (Sᵀ * 𝒮), h22, fromBlocks_one]
    · rw [add_comm (R * 𝒮ᵀ) (Sᵀ * 𝒬), h21, fromBlocks_zero]
    · rw [add_comm (S * ℛ) (Q * 𝒮), h12, fromBlocks_zero]
    · rw [add_comm (S * 𝒮ᵀ) (Q * 𝒬), h11, fromBlocks_one]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨Ψinv, hmul⟩, inv_eq_right_inv hmul⟩

private lemma dualControlLMI_posSemidef_iff_neg_linearQSRKYP [Fintype p] [DecidableEq n]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix r n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ)
    (𝒬 : Matrix p p ℝ) (𝒮 : Matrix p m ℝ) (ℛ : Matrix m m ℝ)
    {P : Matrix n n ℝ} (hP : P.PosDef) (hQ : (-Q).PosDef) (hR : R.PosDef)
    (hMQ : fromBlocks Q S Sᵀ R * fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ = 1) :
    (dualControlLMI A B G C 𝒬 𝒮 ℛ P (K * P)).PosSemidef ↔
      (-linearQSRKYP (A + B * K) G C Q S R P⁻¹).PosSemidef := by
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPinvs : P⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.inv.isHermitian
  have hQs : Q.IsSymm := by
    have := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
    simpa [IsSymm, transpose_neg] using this
  have hRs : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hinv_u : IsUnit (fromBlocks Q S Sᵀ R) := isUnit_fromBlocks_of_neg_posDef_of_posDef hQ hR
  have hMeq : (fromBlocks Q S Sᵀ R)⁻¹ = fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ := inv_eq_right_inv hMQ
  have hℛpos : ℛ.PosDef := by
    simpa [hMeq] using ((neg_posDef_and_posDef_inv_iff hQs hRs hinv_u).mp ⟨hQ, hR⟩).2
  have hPPinv : P⁻¹ * P = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  let A_K := A + B * K
  let M : Matrix (n ⊕ p) (n ⊕ m) ℝ := fromBlocks A_K G C 0
  let 𝒜 : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks (-P⁻¹) 0 0 (-R)
  let ℬ : Matrix (n ⊕ m) (n ⊕ p) ℝ := fromBlocks 0 0 0 (-Sᵀ)
  let 𝒞 : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks P⁻¹ 0 0 (-Q)
  have h𝒜s : 𝒜.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, transpose_neg, hPinvs.eq,
      transpose_neg, hRs.eq]
  have h𝒞s : 𝒞.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, hPinvs.eq, transpose_neg,
      hQs.eq]
  have h𝒞psd : 𝒞.PosSemidef := posSemidef_fromBlocks_diag hP.inv.posSemidef hQ.posSemidef
  obtain ⟨hΨu, hΨinv⟩ := dualization_inv_eq hPPinv hMQ
  have hdual := dualization_nonstrict_iff h𝒜s h𝒞s hΨu M
  have hKYP : linearQSRKYP A_K G C Q S R P⁻¹ =
      (fromRows (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) M)ᵀ * fromBlocks 𝒜 ℬ ℬᵀ 𝒞 *
        fromRows (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) M :=
    linearQSRKYP_eq_dualization_lhs A_K G C Q S R P⁻¹
  have htop_le : (-(fromBlocks 𝒜 ℬ ℬᵀ 𝒞)⁻¹.toBlocks₁₁).PosSemidef := by
    rw [hΨinv, toBlocks_fromBlocks₁₁]
    have hneg : -(fromBlocks (-P) 0 0 (-ℛ)) = fromBlocks P 0 0 ℛ := by
      ext (i | i) (j | j) <;> simp
    rw [hneg]; exact posSemidef_fromBlocks_diag hP.posSemidef hℛpos.posSemidef
  have hRHS_eq :
      (fromRows (-Mᵀ) (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ))ᵀ * (fromBlocks 𝒜 ℬ ℬᵀ 𝒞)⁻¹ *
        fromRows (-Mᵀ) (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) =
      fromBlocks (P - G * ℛ * Gᵀ) (G * 𝒮ᵀ) (𝒮 * Gᵀ) (-𝒬) -
        (fromRows A_K C) * P * (fromRows A_K C)ᵀ := by
    have hBt : (fromBlocks (0 : Matrix n n ℝ) 0 0 (-𝒮ᵀ))ᵀ = fromBlocks 0 0 0 (-𝒮) := by
      simp [fromBlocks_transpose]
    rw [hΨinv, ← hBt, fromRows_neg_transpose_one_mul_fromBlocks, hBt]
    have hMt : Mᵀ = fromBlocks A_Kᵀ Cᵀ Gᵀ 0 := by simp [M, fromBlocks_transpose]
    have hmid : fromRows A_K C * P * (fromRows A_K C)ᵀ =
        fromBlocks (A_K * P * A_Kᵀ) (A_K * P * Cᵀ) (C * P * A_Kᵀ) (C * P * Cᵀ) := by
      rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
    rw [hmid]
    ext (i | i) (j | j) <;>
      (simp [M, hMt, fromBlocks_multiply, Matrix.mul_assoc, sub_eq_add_neg]; abel)
  have hschur : (dualControlLMI A B G C 𝒬 𝒮 ℛ P (K * P)).PosSemidef ↔
      (fromBlocks (P - G * ℛ * Gᵀ) (G * 𝒮ᵀ) (𝒮 * Gᵀ) (-𝒬) -
        (fromRows A_K C) * P * (fromRows A_K C)ᵀ).PosSemidef := by
    have hPinvP : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
    have hAKP : A * P + B * (K * P) = A_K * P := by
      simp only [A_K, Matrix.add_mul, Matrix.mul_assoc]
    have hrow : (fromRows (A_K * P) (C * P)) = (fromRows A_K C) * P := by simp [fromRows_mul]
    have hcol : (fromCols (A_K * P)ᵀ (P * Cᵀ)) = P * (fromRows A_K C)ᵀ := by
      rw [transpose_fromRows]; ext i (j | j) <;> simp [hPs.eq]
    have hre_blk : dualControlLMI A B G C 𝒬 𝒮 ℛ P (K * P) =
        fromBlocks P (P * (fromRows A_K C)ᵀ) ((P * (fromRows A_K C)ᵀ)ᵀ)
          (fromBlocks (P - G * ℛ * Gᵀ) (G * 𝒮ᵀ) (𝒮 * Gᵀ) (-𝒬)) := by
      rw [dualControlLMI_def, hAKP, hcol, hrow, transpose_mul, transpose_transpose, hPs.eq]
    rw [hre_blk, posSemidef_fromBlocks₁₁_iff hP]
    have hmul : (P * (fromRows A_K C)ᵀ)ᵀ * P⁻¹ * (P * (fromRows A_K C)ᵀ) =
        fromRows A_K C * P * (fromRows A_K C)ᵀ := by
      rw [transpose_mul, transpose_transpose, hPs.eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, hPinvP, Matrix.one_mul]
    rw [hmul]
  rw [hschur, ← hRHS_eq]
  refine ⟨fun hR ↦ ?_, fun hL ↦ (hdual.mp ⟨by rwa [← hKYP], h𝒞psd⟩).1⟩
  have hres := hdual.mpr ⟨hR, htop_le⟩
  rw [← hKYP] at hres
  exact hres.1

/-- **Dual dissipative control LMI equivalence (fixed gain `K`)**: `A + B * K` admits a
positive definite quadratic `(Q, S, R)` storage with `Q ≺ 0` and `R ≻ 0` iff `Q` and `R` are
symmetric, the dual blocks satisfy `-𝒬 ≻ 0` and `ℛ ≻ 0`, and
`dualControlLMI A B G C 𝒬 𝒮 ℛ P (K * P) ⪰ 0` holds for some `P ≻ 0`. -/
theorem hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (K : Matrix r n ℝ) (G : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    (HasPDQuadraticQSRStorage (A + B * K) G C Q S R ∧ (-Q).PosDef ∧ R.PosDef) ↔
      (Q.IsSymm ∧ R.IsSymm ∧
        let M := (fromBlocks Q S Sᵀ R)⁻¹
        (-M.toBlocks₁₁).PosDef ∧ M.toBlocks₂₂.PosDef ∧
          ∃ P : Matrix n n ℝ, P.PosDef ∧
            (dualControlLMI A B G C M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ P
              (K * P)).PosSemidef) := by
  classical
  constructor
  · rintro ⟨⟨hQs, hRsymm, P0, hP0, hkyp⟩, hQ, hR⟩
    have hMu : IsUnit (fromBlocks Q S Sᵀ R) := isUnit_fromBlocks_of_neg_posDef_of_posDef hQ hR
    obtain ⟨_, hMQ⟩ := fromBlocks_symm_inv_blocks hQs hRsymm hMu
    obtain ⟨h𝒬, hℛ⟩ := (neg_posDef_and_posDef_inv_iff hQs hRsymm hMu).mp ⟨hQ, hR⟩
    refine ⟨hQs, hRsymm, h𝒬, hℛ, P0⁻¹, hP0.inv, ?_⟩
    rw [dualControlLMI_posSemidef_iff_neg_linearQSRKYP A B G C K Q S R _ _ _ hP0.inv hQ hR hMQ]
    simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP0.isUnit)] using hkyp
  · rintro ⟨hQs, hRsymm, h𝒬, hℛ, P, hP, hlmi⟩
    set M := (fromBlocks Q S Sᵀ R)⁻¹
    have hMu : IsUnit (fromBlocks Q S Sᵀ R) := by
      by_contra hnu
      have hdet0 : (fromBlocks Q S Sᵀ R).det = 0 := by
        by_contra h0; exact hnu ((isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ h0))
      have hM0 : M = 0 := by
        rw [show M = (fromBlocks Q S Sᵀ R)⁻¹ from rfl, Matrix.inv_def, hdet0, Ring.inverse_zero,
          zero_smul]
      by_cases hp : Nonempty p
      · obtain ⟨i⟩ := hp; have hpos := h𝒬.diag_pos (i := i); simp [hM0, Matrix.toBlocks₁₁] at hpos
      · by_cases hm : Nonempty m
        · obtain ⟨j⟩ := hm; have hpos := hℛ.diag_pos (i := j); simp [hM0, Matrix.toBlocks₂₂] at hpos
        · have : IsEmpty p := not_nonempty_iff.mp hp; have : IsEmpty m := not_nonempty_iff.mp hm
          exact hnu (by rw [isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one)
    obtain ⟨_, hMQ⟩ := fromBlocks_symm_inv_blocks hQs hRsymm hMu
    obtain ⟨hQ, hR⟩ := (neg_posDef_and_posDef_inv_iff hQs hRsymm hMu).mpr ⟨h𝒬, hℛ⟩
    refine ⟨⟨hQs, hRsymm, P⁻¹, hP.inv, ?_⟩, hQ, hR⟩
    exact (dualControlLMI_posSemidef_iff_neg_linearQSRKYP A B G C K Q S R _ _ _ hP hQ hR hMQ).mp
      hlmi

/-- **Dual dissipative control LMI synthesis equivalence**: there exists a feedback gain `K`
yielding a positive definite quadratic `(Q, S, R)` storage with `Q ≺ 0` and `R ≻ 0` iff `Q, R`
are symmetric, the dual blocks satisfy `-𝒬 ≻ 0` and `ℛ ≻ 0`, and
`dualControlLMI A B G C 𝒬 𝒮 ℛ P Z ⪰ 0` holds for some `P ≻ 0` and `Z`. -/
theorem exists_hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix p p ℝ) (S : Matrix p m ℝ) (R : Matrix m m ℝ) :
    ((∃ K : Matrix r n ℝ, HasPDQuadraticQSRStorage (A + B * K) G C Q S R) ∧
        (-Q).PosDef ∧ R.PosDef) ↔
      (Q.IsSymm ∧ R.IsSymm ∧
        let M := (fromBlocks Q S Sᵀ R)⁻¹
        (-M.toBlocks₁₁).PosDef ∧ M.toBlocks₂₂.PosDef ∧
          ∃ (P : Matrix n n ℝ) (Z : Matrix r n ℝ), P.PosDef ∧
            (dualControlLMI A B G C M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ P Z).PosSemidef) := by
  classical
  constructor
  · rintro ⟨⟨K, hK⟩, hQ, hR⟩
    obtain ⟨hQs, hRsymm, h𝒬, hℛ, P, hP, hlmi⟩ :=
      (hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI A B K G C Q S R).mp ⟨hK, hQ, hR⟩
    exact ⟨hQs, hRsymm, h𝒬, hℛ, P, K * P, hP, hlmi⟩
  · rintro ⟨hQs, hRsymm, h𝒬, hℛ, P, Z, hP, hlmi⟩
    have hKZ : (Z * P⁻¹) * P = Z := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit),
        Matrix.mul_one]
    obtain ⟨hK, hQ, hR⟩ := (hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI
      A B (Z * P⁻¹) G C Q S R).mpr ⟨hQs, hRsymm, h𝒬, hℛ, P, hP, by rwa [hKZ]⟩
    exact ⟨⟨Z * P⁻¹, hK⟩, hQ, hR⟩

/-- **Dual control soundness recovery**: feasible `(P, Z, 𝒬, 𝒮, ℛ)` with `P ≻ 0`, `-𝒬 ≻ 0`,
`ℛ ≻ 0`, and `dualControlLMI A B G C 𝒬 𝒮 ℛ P Z ⪰ 0` recovers the primal supply rate
`[[Q, S], [Sᵀ, R]] = [[𝒬, 𝒮], [𝒮ᵀ, ℛ]]⁻¹` with `Q ≺ 0` and `R ≻ 0`, the feedback gain
`K = Z * P⁻¹`, and quadratic storage `V x = x ⬝ᵥ (P⁻¹ *ᵥ x)`. -/
theorem dualControlLMI_soundness [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {𝒬 : Matrix p p ℝ} {𝒮 : Matrix p m ℝ} {ℛ : Matrix m m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (h𝒬 : (-𝒬).PosDef) (hℛ : ℛ.PosDef) (hP : P.PosDef)
    (hlmi : (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosSemidef) :
    let M := (fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ)⁻¹
    let Q := M.toBlocks₁₁; let S := M.toBlocks₁₂; let R := M.toBlocks₂₂; let K := Z * P⁻¹
    IsUnit (fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ) ∧ (-Q).PosDef ∧ R.PosDef ∧
      HasPDQuadraticQSRStorage (A + B * K) G C Q S R ∧
      IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R ∧
      HasLocalStorage (closedLoopDynamics A B K G) (closedLoopOutput C) Set.univ
        (qsrSupply Q S R) (fun x ↦ x ⬝ᵥ (P⁻¹ *ᵥ x)) := by
  intro M Q S R K
  have h𝒬s : 𝒬.IsSymm := by
    have := Matrix.isHermitian_iff_isSymm.mp h𝒬.isHermitian
    simpa [IsSymm, transpose_neg] using this
  have hℛs : ℛ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hℛ.isHermitian
  have hDu : IsUnit (fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ) := isUnit_fromBlocks_of_neg_posDef_of_posDef h𝒬 hℛ
  obtain ⟨hMblk, _⟩ := fromBlocks_symm_inv_blocks h𝒬s hℛs hDu
  obtain ⟨hQ, hR⟩ := (neg_posDef_and_posDef_inv_iff h𝒬s hℛs hDu).mp ⟨h𝒬, hℛ⟩
  have hQs : Q.IsSymm := by
    have := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
    simpa [IsSymm, transpose_neg] using this
  have hRs : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hMQ : fromBlocks Q S Sᵀ R * fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ = 1 := by
    rw [← hMblk]; exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hDu)
  have hKZ : K * P = Z := by
    simp only [K, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit),
      Matrix.mul_one]
  have hkyp : (-linearQSRKYP (A + B * K) G C Q S R P⁻¹).PosSemidef := by
    refine (dualControlLMI_posSemidef_iff_neg_linearQSRKYP A B G C K Q S R 𝒬 𝒮 ℛ
      hP hQ hR hMQ).mp ?_
    rwa [hKZ]
  have hPD : HasPDQuadraticQSRStorage (A + B * K) G C Q S R := ⟨hQs, hRs, P⁻¹, hP.inv, hkyp⟩
  have hPs_inv : P⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.inv.isHermitian
  have hle := (quadratic_qsr_iff_posSemidef_neg_linearQSRKYP (A + B * K) G C S
    hPs_inv hQs hRs).mpr hkyp
  refine ⟨hDu, hQ, hR, hPD, hPD.isQSRDissipative_closedLoop,
    (posDef_isPosDefFun_quad hP.inv).isPosSemidefFun, fun x _ u ↦ hle x u⟩

/-- Literal dual LMI block matrix with untransposed `(2, 3)` block `G * 𝒮` when `m = p`. -/
def literalDualControlLMI
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (G : Matrix n m ℝ) (C : Matrix m n ℝ)
    (𝒬 𝒮 ℛ : Matrix m m ℝ) (P : Matrix n n ℝ) (Z : Matrix r n ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  fromBlocks P (fromCols (A * P + B * Z)ᵀ (P * Cᵀ))
    (fromRows (A * P + B * Z) (C * P))
    (fromBlocks (P - G * ℛ * Gᵀ) (G * 𝒮) (𝒮ᵀ * Gᵀ) (-𝒬))

/-- **Counterexample to the literal `(2, 3)` block `G * 𝒮` in the dual control LMI**: for the
`Fin 2` Schur-stable, stabilizable, and detectable plant `A = (1/2) I`, `B = I`, `C = (1/2) I`,
`G = -S` (`S = [[0, 1], [-1, 0]]`) with `Q = -I`, `R = I`, `P = I`, and `Z = 0`, the literal
LMI `literalDualControlLMI` is positive semidefinite while the closed-loop system fails
`(Q, S, R)`-dissipativity for every storage function `V`. -/
theorem literalDualControlLMI_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := -S
    let Q : Matrix (Fin 2) (Fin 2) ℝ := -1; let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    let M := (fromBlocks Q S Sᵀ R)⁻¹
    let 𝒬 := M.toBlocks₁₁; let 𝒮 := M.toBlocks₁₂; let ℛ := M.toBlocks₂₂
    A.IsSchurStable ∧ Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A C ∧
      (-Q).PosDef ∧ R.PosDef ∧ IsUnit (fromBlocks Q S Sᵀ R) ∧
      (literalDualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosSemidef ∧
      ¬ IsQSRDissipative (closedLoopDynamics A B 0 G) (closedLoopOutput C) Q S R := by
  intro A B C S G Q R P Z M 𝒬 𝒮 ℛ
  have hA : A.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hS_skew : Sᵀ = -S := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [S]
  have hSS : S * S = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSSt : S * Sᵀ = 1 := by rw [hS_skew, Matrix.mul_neg, hSS, neg_neg]
  let Minv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fromBlocks (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • S) ((1 / 2 : ℝ) • S)ᵀ ((1 / 2 : ℝ) • 1)
  have hmul : fromBlocks Q S Sᵀ R * Minv = 1 := by
    rw [← fromBlocks_one]
    simp only [Minv, Q, R, fromBlocks_multiply, transpose_smul, hS_skew, smul_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, hSS, neg_neg]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num [S]
  have hM_unit : IsUnit (fromBlocks Q S Sᵀ R) := isUnit_iff_exists_inv.mpr ⟨Minv, hmul⟩
  have hM_eq : M = Minv := inv_eq_right_inv hmul
  have h𝒬_eq : 𝒬 = -(1 / 2 : ℝ) • 1 := by simp [𝒬, hM_eq, Minv]
  have h𝒮_eq : 𝒮 = (1 / 2 : ℝ) • S := by simp [𝒮, hM_eq, Minv]
  have hℛ_eq : ℛ = (1 / 2 : ℝ) • 1 := by simp [ℛ, hM_eq, Minv]
  have hlmi_eq : literalDualControlLMI A B G C 𝒬 𝒮 ℛ P Z =
      fromBlocks 1 (fromCols ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
        (fromRows ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
        (fromBlocks ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
          ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)) := by
    rw [literalDualControlLMI, h𝒬_eq, h𝒮_eq, hℛ_eq]
    have hGℛGt : P - G * ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Gᵀ =
        (1 / 2 : ℝ) • 1 := by
      have hGGt : G * Gᵀ = 1 := by simp [G, hSSt]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hGGt]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
    have hG𝒮 : G * ((1 / 2 : ℝ) • S) = (1 / 2 : ℝ) • 1 := by
      simp only [G, Matrix.neg_mul, Matrix.mul_smul, hSS, neg_neg]
    have h𝒮tGt : ((1 / 2 : ℝ) • S)ᵀ * Gᵀ = (1 / 2 : ℝ) • 1 := by
      have ht := congrArg Matrix.transpose hG𝒮; simpa [transpose_mul] using ht
    rw [hGℛGt, hG𝒮, h𝒮tGt]; simp [A, B, C, P, Z]
  have hlmi_psd : (literalDualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosSemidef := by
    rw [hlmi_eq]
    refine posSemidef_iff_isSymm_real.mpr ⟨?_, fun z ↦ ?_⟩
    · rw [IsSymm, fromBlocks_transpose, transpose_one, fromBlocks_inj]
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
    · let x₁ := fun i : Fin 2 ↦ z (Sum.inl i)
      let x₂ := fun i : Fin 2 ↦ z (Sum.inr (Sum.inl i))
      let y := fun i : Fin 2 ↦ z (Sum.inr (Sum.inr i))
      have hquad : z ⬝ᵥ (fromBlocks 1 (fromCols ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
          (fromRows ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1))
          (fromBlocks ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
            ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)) *ᵥ z) =
          ∑ i : Fin 2, ((1 / 2 : ℝ) * (x₁ i) ^ 2 + (1 / 2 : ℝ) * (x₁ i + x₂ i + y i) ^ 2) := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, x₁, x₂, y]; ring
      rw [hquad]; exact Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨hA, hA.isStabilizable B, hA.isDetectable C, by simp [Q, PosDef.one],
    PosDef.one, hM_unit, hlmi_psd, fun hDiss ↦ ?_⟩
  obtain ⟨_, _, V, _, hle⟩ := hDiss
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let u : Fin 2 → ℝ := fun i ↦ if i = 1 then -1 / 2 else 0
  have hstep : closedLoopDynamics A B 0 G x u = x := by
    ext i; fin_cases i <;>
      simp [closedLoopDynamics_apply, A, B, G, S, x, u, Matrix.mulVec, dotProduct]
    norm_num
  have hsup : qsrSupply Q S R (closedLoopOutput C x) u = -1 / 2 := by
    simp [closedLoopOutput_apply, Q, S, R, C, x, u, Matrix.mulVec, dotProduct]
    norm_num
  have hineq := hle x (mem_univ x) u
  rw [hstep, hsup, sub_self] at hineq; norm_num at hineq

end DualLMI

/-! ### 5. Stabilizability, Detectability, and Strict vs Non-Strict LMIs -/

section Remark1
variable {n r m p : Type*} [Fintype n] [Fintype r]

/-- Strict feasibility of the primal control LMI (`primalControlLMI ... ≻ 0`) implies closed-loop
Schur stability `(A + B * (Z * P⁻¹)).IsSchurStable`. -/
theorem isSchurStable_of_posDef_primalControlLMI [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {Qinv : Matrix p p ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hlmi : (primalControlLMI A B G C S R Qinv P Z).PosDef) :
    (A + B * (Z * P⁻¹)).IsSchurStable := by
  have h12 : (fromBlocks P (A * P + B * Z) (A * P + B * Z)ᵀ P).PosDef := by
    have hsub := hlmi.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : n ⊕ n → _))
    convert hsub using 1; ext (i | i) (j | j) <;> rfl
  obtain ⟨hP, hschur⟩ := posDef_fromBlocks₁₁_iff.mp h12
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPPinv : P⁻¹ * P = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hPinvP : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  let K := Z * P⁻¹; let A_K := A + B * K
  have hAKP : A * P + B * Z = A_K * P := by
    simp only [A_K, K, Matrix.add_mul, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  rw [hAKP] at hschur
  have hstein : (Matrix.steinLinearMap A_K P⁻¹).PosDef := by
    have hcon := (posDef_congr_iff hP.inv.isUnit).mpr hschur
    have heq : (P⁻¹)ᵀ * (P - (A_K * P)ᵀ * P⁻¹ * (A_K * P)) * P⁻¹ =
        Matrix.steinLinearMap A_K P⁻¹ := by
      rw [hPs.inv.eq, transpose_mul, hPs.eq, Matrix.steinLinearMap_apply, Matrix.mul_sub,
        Matrix.sub_mul, show P⁻¹ * P * P⁻¹ = P⁻¹ by rw [hPPinv, Matrix.one_mul]]
      have h2 : P⁻¹ * (P * A_Kᵀ * P⁻¹ * (A_K * P)) * P⁻¹ = A_Kᵀ * P⁻¹ * A_K := by
        simp only [Matrix.mul_assoc]
        rw [hPinvP, Matrix.mul_one, ← Matrix.mul_assoc P⁻¹ P, hPPinv, Matrix.one_mul]
      rw [h2]
    rwa [heq] at hcon
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨P⁻¹, Matrix.steinLinearMap A_K P⁻¹, hP.inv, hstein, rfl⟩

/-- Strict feasibility of the primal control LMI implies stabilizability of `(A, B)`. -/
theorem isStabilizable_of_posDef_primalControlLMI [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {Qinv : Matrix p p ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hlmi : (primalControlLMI A B G C S R Qinv P Z).PosDef) :
    Matrix.IsStabilizable A B :=
  ⟨-(Z * P⁻¹), by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using isSchurStable_of_posDef_primalControlLMI hlmi⟩

/-- Non-strict feasibility of the primal control LMI together with closed-loop detectability of
`(A + B * (Z * P⁻¹), C)` implies closed-loop Schur stability. -/
theorem isSchurStable_of_posSemidef_primalControlLMI_of_isDetectable [Finite m] [Fintype p]
    [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {Qinv : Matrix p p ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hP : P.PosDef) (hQinv : (-Qinv).PosDef)
    (hlmi : (primalControlLMI A B G C S R Qinv P Z).PosSemidef)
    (hdet : Matrix.IsDetectable (A + B * (Z * P⁻¹)) C) :
    (A + B * (Z * P⁻¹)).IsSchurStable := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨hQ, hPD, -⟩ := primalControlLMI_soundness hP hQinv hlmi
  exact isSchurStable_of_hasPDQuadraticQSRStorage_aux hPD hQ hdet

/-- Non-strict feasibility of the primal control LMI together with closed-loop detectability of
`(A + B * (Z * P⁻¹), C)` implies `(A, B)` is stabilizable. -/
theorem isStabilizable_of_posSemidef_primalControlLMI_of_isDetectable [Finite m] [Fintype p]
    [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {S : Matrix p m ℝ} {R : Matrix m m ℝ} {Qinv : Matrix p p ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hP : P.PosDef) (hQinv : (-Qinv).PosDef)
    (hlmi : (primalControlLMI A B G C S R Qinv P Z).PosSemidef)
    (hdet : Matrix.IsDetectable (A + B * (Z * P⁻¹)) C) :
    Matrix.IsStabilizable A B :=
  ⟨-(Z * P⁻¹), by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using
      isSchurStable_of_posSemidef_primalControlLMI_of_isDetectable hP hQinv hlmi hdet⟩

/-- Strict feasibility of the dual control LMI (`dualControlLMI ... ≻ 0` with `ℛ ⪰ 0`) implies
closed-loop Schur stability `(A + B * (Z * P⁻¹)).IsSchurStable`. -/
theorem isSchurStable_of_posDef_dualControlLMI [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {𝒬 : Matrix p p ℝ} {𝒮 : Matrix p m ℝ} {ℛ : Matrix m m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hℛ : ℛ.PosSemidef) (hlmi : (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosDef) :
    (A + B * (Z * P⁻¹)).IsSchurStable := by
  let e : n ⊕ n → n ⊕ (n ⊕ p) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have he_inj : Function.Injective e := fun x y hxy ↦ by
    rcases x with x | x <;> rcases y with y | y <;> cases hxy <;> rfl
  have h12 : (fromBlocks P (A * P + B * Z)ᵀ (A * P + B * Z) (P - G * ℛ * Gᵀ)).PosDef := by
    have hsub := hlmi.submatrix he_inj
    convert hsub using 1; ext (i | i) (j | j) <;> rfl
  have hsum : (fromBlocks P (A * P + B * Z)ᵀ (A * P + B * Z) P).PosDef := by
    have hadd := h12.add_posSemidef
      (posSemidef_fromBlocks_diag PosSemidef.zero (posSemidef_mul_mul_transpose hℛ G))
    convert hadd using 1; ext (i | i) (j | j) <;> simp
  have h12' : (fromBlocks P (A * P + B * Z)ᵀ ((A * P + B * Z)ᵀ)ᵀ P).PosDef := by
    rwa [transpose_transpose]
  obtain ⟨hP, hschur⟩ := posDef_fromBlocks₁₁_iff.mp h12'
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPPinv : P⁻¹ * P = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hPinvP : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  let K := Z * P⁻¹; let A_K := A + B * K
  have hAKP : A * P + B * Z = A_K * P := by
    simp only [A_K, K, Matrix.add_mul, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  have hstein : (Matrix.steinLinearMap A_Kᵀ P).PosDef := by
    rw [hAKP, transpose_transpose] at hschur
    have heq : P - (A_K * P) * P⁻¹ * (A_K * P)ᵀ = Matrix.steinLinearMap A_Kᵀ P := by
      rw [Matrix.steinLinearMap_apply, transpose_transpose, transpose_mul, hPs.eq]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, hPinvP, Matrix.one_mul]
    rwa [heq] at hschur
  have hAt : A_Kᵀ.IsSchurStable := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨P, Matrix.steinLinearMap A_Kᵀ P, hP, hstein, rfl⟩
  exact Matrix.isSchurStable_transpose_iff.mp hAt

/-- Strict feasibility of the dual control LMI (with `ℛ ⪰ 0`) implies stabilizability of
`(A, B)`. -/
theorem isStabilizable_of_posDef_dualControlLMI [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {𝒬 : Matrix p p ℝ} {𝒮 : Matrix p m ℝ} {ℛ : Matrix m m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hℛ : ℛ.PosSemidef) (hlmi : (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosDef) :
    Matrix.IsStabilizable A B :=
  ⟨-(Z * P⁻¹), by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using isSchurStable_of_posDef_dualControlLMI hℛ hlmi⟩

/-- Strict feasibility of the dual control LMI (with `ℛ ⪰ 0`) implies closed-loop detectability
of `(A + B * (Z * P⁻¹), C)`. -/
theorem isDetectable_of_posDef_dualControlLMI [Fintype m] [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {𝒬 : Matrix p p ℝ} {𝒮 : Matrix p m ℝ} {ℛ : Matrix m m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (hℛ : ℛ.PosSemidef) (hlmi : (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosDef) :
    Matrix.IsDetectable (A + B * (Z * P⁻¹)) C :=
  (isSchurStable_of_posDef_dualControlLMI hℛ hlmi).isDetectable C

/-- `1 × 1` counterexample (`A = 2, B = 1, G = 1, C = 0, Q = -1, S = 0, R = 1, P = 1, Z = -2`)
showing non-strict primal and dual LMI feasibility hold while open-loop `(A, C)` is undetectable. -/
theorem nonstrictPrimalAndDual_without_openLoop_isDetectable_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1; let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1; let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
    (primalControlLMI A B G C S R Q⁻¹ P Z).PosSemidef ∧
      (dualControlLMI A B G C Q S R P Z).PosSemidef ∧ ¬ Matrix.IsDetectable A C := by
  intro A B G C Q S R P Z
  have hAPBZ : A * P + B * Z = 0 := by ext i j; fin_cases i; fin_cases j; simp [A, B, P, Z]
  have hQinv : Q⁻¹ = -1 := by refine inv_eq_right_inv ?_; simp [Q]
  refine ⟨?_, ?_, ?_⟩
  · refine posSemidef_iff_isSymm_real.mpr ⟨?_, fun z ↦ ?_⟩
    · exact primalControlLMI_isSymm A B G C S Z isSymm_one isSymm_one (by simp [hQinv, IsSymm])
    · have hquad : z ⬝ᵥ (primalControlLMI A B G C S R Q⁻¹ P Z *ᵥ z) =
          (z (Sum.inl (Sum.inl 0)) + z (Sum.inr (Sum.inl 0))) ^ 2 +
            (z (Sum.inl (Sum.inr 0))) ^ 2 + (z (Sum.inr (Sum.inr 0))) ^ 2 := by
        rw [primalControlLMI_def, hAPBZ, hQinv]
        simp [P, G, C, S, R, dotProduct, mulVec, Fintype.sum_sum_type]; ring
      rw [hquad]; positivity
  · have hdu : dualControlLMI A B G C Q S R P Z =
        fromBlocks 1 0 0 (fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1) := by
      rw [dualControlLMI_def, hAPBZ]; ext (i | (i | i)) (j | (j | j)) <;> simp [P, G, C, Q, S, R]
    rw [hdu]; exact posSemidef_fromBlocks_diag PosSemidef.one
      (posSemidef_fromBlocks_diag PosSemidef.zero PosSemidef.one)
  · rintro ⟨L, hL⟩
    have hALC : A - L * C = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [A, C]
    rw [hALC] at hL
    exact not_isSchurStable_of_one_le_diag (0 : Fin 1)
      (fun k ↦ by simp [smul_pow, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]) hL

/-- `1 × 1` counterexample (`A = 2, B = 1, G = 1, C = 0, Q = -1, S = 0, R = 1, P = 2, Z = -4`)
showing BOTH strict primal and strict dual control LMIs hold (`PosDef`) while open-loop `(A, C)`
is not detectable. -/
theorem strictPrimalAndDual_without_openLoop_isDetectable_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1; let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1; let P : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := (-4 : ℝ) • 1
    (-Q).PosDef ∧ R.PosDef ∧ P.PosDef ∧
      (primalControlLMI A B G C S R Q⁻¹ P Z).PosDef ∧
      (dualControlLMI A B G C Q S R P Z).PosDef ∧ ¬ Matrix.IsDetectable A C := by
  intro A B G C Q S R P Z
  have hAPBZ : A * P + B * Z = 0 := by ext i j; fin_cases i; fin_cases j; norm_num [A, B, P, Z]
  have hQinv : Q⁻¹ = -1 := by refine inv_eq_right_inv ?_; simp [Q]
  have hPpos : P.PosDef := PosDef.one.smul (by norm_num)
  refine ⟨by simp [Q, PosDef.one], PosDef.one, hPpos, ?_, ?_,
    nonstrictPrimalAndDual_without_openLoop_isDetectable_witness.2.2⟩
  · have hpr : primalControlLMI A B G C S R Q⁻¹ P Z =
        fromBlocks (fromBlocks P 0 0 P) (fromBlocks G 0 0 0)
          (fromBlocks G 0 0 0)ᵀ (fromBlocks 1 0 0 1) := by
      rw [primalControlLMI_def, hAPBZ, hQinv]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
        (fin_cases i; fin_cases j; simp [P, G, C, S, R, fromBlocks_transpose])
    rw [hpr]; refine posDef_fromBlocks₁₁_iff.mpr ⟨posDef_fromBlocks₁₁_iff.mpr ⟨hPpos, ?_⟩, ?_⟩
    · simpa using hPpos
    · have hPinv : (fromBlocks P 0 0 P)⁻¹ = fromBlocks ((1 / 2 : ℝ) • 1) 0 0 ((1 / 2 : ℝ) • 1) := by
        refine inv_eq_right_inv ?_
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [P, fromBlocks_multiply]
      have hS : fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 -
          (fromBlocks G 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
            (fromBlocks P 0 0 P)⁻¹ * fromBlocks G 0 0 0 =
          fromBlocks ((1 / 2 : ℝ) • 1) 0 0 1 := by
        rw [hPinv, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [G]
        norm_num
      rw [hS]
      exact posDef_fromBlocks₁₁_iff.mpr ⟨PosDef.one.smul (by norm_num), by simp [PosDef.one]⟩
  · have hdu : dualControlLMI A B G C Q S R P Z =
        fromBlocks P 0 0 (fromBlocks 1 0 0 1) := by
      rw [dualControlLMI_def, hAPBZ]
      ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;> simp [P, G, C, Q, S, R]
      norm_num
    rw [hdu]; exact posDef_fromBlocks₁₁_iff.mpr
      ⟨hPpos, by simpa using (PosDef.one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).PosDef)⟩

/-- `1 × 1` witness (`A = 1, B = 0, G = 0, C = 0, Q = -1, S = 0, R = 1, P = 1, Z = 0`) showing
non-strict primal control LMI feasibility can hold with `P ≻ 0` and `-Q⁻¹ ≻ 0` even when `(A, B)`
is not stabilizable (because closed-loop `(A + B * K, C)` is undetectable). -/
theorem nonstrictPrimal_without_isStabilizable_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0; let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1; let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1; let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    P.PosDef ∧ (-Q⁻¹).PosDef ∧
      (primalControlLMI A B G C S R Q⁻¹ P Z).PosSemidef ∧ ¬ Matrix.IsStabilizable A B := by
  intro A B G C Q S R P Z
  have hQinv : Q⁻¹ = -1 := by refine inv_eq_right_inv ?_; simp [Q]
  refine ⟨PosDef.one, by simp [hQinv, PosDef.one], ?_, ?_⟩
  · refine posSemidef_iff_isSymm_real.mpr ⟨?_, fun z ↦ ?_⟩
    · exact primalControlLMI_isSymm A B G C S Z isSymm_one isSymm_one (by simp [hQinv, IsSymm])
    · have hquad : z ⬝ᵥ (primalControlLMI A B G C S R Q⁻¹ P Z *ᵥ z) =
          (z (Sum.inl (Sum.inl 0)) + z (Sum.inl (Sum.inr 0))) ^ 2 +
            (z (Sum.inr (Sum.inl 0))) ^ 2 + (z (Sum.inr (Sum.inr 0))) ^ 2 := by
        simp [primalControlLMI_def, A, B, G, C, S, R, hQinv, P, Z, dotProduct, mulVec,
          Fintype.sum_sum_type]; ring
      rw [hquad]; positivity
  · rintro ⟨K, hK⟩; rw [Matrix.zero_mul, sub_zero] at hK
    exact not_isSchurStable_of_one_le_diag (0 : Fin 1) (fun k ↦ by simp [A]) hK

end Remark1

/-! ### 6. Zero-Input Stability (`Q ⪯ 0` and `Q ≺ 0` with Detectability) -/

section ZeroInputStability

private lemma norm_single_eq_abs {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) (c : ℝ) :
    ‖(Pi.single i₀ c : n → ℝ)‖ = |c| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun i ↦ by
    by_cases hi : i = i₀ <;> simp [hi, Real.norm_eq_abs])
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Pi.single i₀ c : n → ℝ) i₀)

/-- **General nonlinear zero-input stability (`Q ⪯ 0`)**: for any admissible discrete-time
system `(f, h)` admitting a local `(Q, S, R)` storage function `V` that is positive definite and
continuous on a neighborhood `𝒳 ∈ 𝓝 0` with `(-Q).PosSemidef`, the origin is discrete-time
Lyapunov stable for the zero-input dynamics `x⁺ = f x 0`. -/
theorem isDiscreteLyapunovStable_zeroInput_of_posDefFun {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {h : (n → ℝ) → (p → ℝ)}
    {𝒳 : Set (n → ℝ)} {V : (n → ℝ) → ℝ} {Q : Matrix p p ℝ} {S : Matrix p m ℝ}
    {R : Matrix m m ℝ}
    (hSys : IsAdmissibleDTSys f h) (h𝒳 : 𝒳 ∈ 𝓝 (0 : n → ℝ))
    (hV_pd : IsPosDefFun 𝒳 V) (hV_cont : ContinuousOn V 𝒳)
    (hStorage : HasLocalStorage f h 𝒳 (qsrSupply Q S R) V) (hQ : (-Q).PosSemidef) :
    Dynamics.IsDiscreteLyapunovStable (fun x ↦ f x 0) 0 := by
  classical
  let g : (n → ℝ) → (n → ℝ) := fun x ↦ f x 0
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
  intro ε hε
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp h𝒳
    let r : ℝ := min (ε / 2) (r₀ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hr₀_pos)
    have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hball_r : Metric.closedBall (0 : n → ℝ) r ⊆ 𝒳 := fun z hz ↦ hr₀_sub (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos))))
    have hg_cont : Continuous g :=
      hSys.1.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    obtain ⟨r₁_raw, hr₁_raw_pos, hr₁_raw_map⟩ :=
      Metric.continuousAt_iff.mp hg_cont.continuousAt r hr_pos
    let r₁ : ℝ := min (r₁_raw / 2) r
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₁_raw_pos) hr_pos
    have hr₁_le_r : r₁ ≤ r := min_le_right _ _
    have hg_step : ∀ z : n → ℝ, ‖z‖ ≤ r₁ → ‖g z‖ ≤ r := fun z hz ↦ by
      have hz_raw : dist z 0 < r₁_raw := by
        rw [dist_zero_right]
        exact hz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_raw_pos))
      have hgz := hr₁_raw_map hz_raw
      rw [show g 0 = 0 from hSys.f_zero, dist_zero_right] at hgz; exact hgz.le
    let K : Set (n → ℝ) := Metric.closedBall 0 r \ Metric.ball 0 r₁
    have hK_sub : K ⊆ 𝒳 := fun z hz ↦ hball_r hz.1
    let e : n → ℝ := Pi.single i₀ r₁
    have he_norm : ‖e‖ = r₁ := by rw [norm_single_eq_abs, abs_of_pos hr₁_pos]
    have he_mem : e ∈ K :=
      ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right, he_norm]; exact hr₁_le_r),
       fun hb ↦ by rw [Metric.mem_ball, dist_zero_right, he_norm] at hb; exact hb.false⟩
    have hK_cmp : IsCompact K :=
      (isCompact_closedBall (0 : n → ℝ) r).inter_right Metric.isOpen_ball.isClosed_compl
    obtain ⟨x₀, hx₀_K, hx₀_min⟩ := hK_cmp.exists_isMinOn ⟨e, he_mem⟩ (hV_cont.mono hK_sub)
    let m : ℝ := V x₀
    have hm_pos : 0 < m := hV_pd.pos (hK_sub hx₀_K) fun h0 ↦
      hx₀_K.2 (by rw [h0]; exact Metric.mem_ball_self hr₁_pos)
    obtain ⟨δ_raw, hδ_raw_pos, hδ_raw_map⟩ :=
      Metric.continuousAt_iff.mp (hV_cont.continuousAt h𝒳) m hm_pos
    refine ⟨min δ_raw r₁, lt_min hδ_raw_pos hr₁_pos, fun x hx k ↦ ?_⟩
    rw [sub_zero] at hx ⊢
    have hV_x : V x < m := by
      have hx_raw := hδ_raw_map (by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _))
      rw [hV_pd.map_zero, Real.dist_eq, sub_zero] at hx_raw; exact (le_abs_self _).trans_lt hx_raw
    have h_inv : ∀ j : ℕ, ‖g^[j] x‖ ≤ r₁ ∧ V (g^[j] x) < m := fun j ↦ by
      induction j with
      | zero => exact ⟨(hx.trans_le (min_le_right _ _)).le, hV_x⟩
      | succ j ih =>
        obtain ⟨hz_norm, hVz⟩ := ih; let z := g^[j] x
        have hz_𝒳 : z ∈ 𝒳 := hball_r (Metric.mem_closedBall.mpr
          (by rw [dist_zero_right]; exact hz_norm.trans hr₁_le_r))
        have hgz_r : ‖g z‖ ≤ r := hg_step z hz_norm
        have hdec : V (g z) ≤ V z := by
          have hst := hStorage.2 z hz_𝒳 0; rw [qsrSupply_zero_right] at hst
          have hQnn : 0 ≤ (h z) ⬝ᵥ ((-Q) *ᵥ (h z)) := by
            simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (h z)
          rw [neg_mulVec, dotProduct_neg, neg_nonneg] at hQnn; linarith
        have hVgz_lt : V (g z) < m := hdec.trans_lt hVz
        have hgz_r₁ : ‖g z‖ ≤ r₁ := by
          by_contra hgt; push Not at hgt
          exact hVgz_lt.not_ge (hx₀_min ⟨Metric.mem_closedBall.mpr
            (by rw [dist_zero_right]; exact hgz_r), fun hb ↦
              hgt.not_ge (by rw [Metric.mem_ball, dist_zero_right] at hb; exact hb.le)⟩)
        simpa [Function.iterate_succ_apply', z] using And.intro hgz_r₁ hVgz_lt
    exact ((h_inv k).1.trans hr₁_le_r).trans_lt hr_lt_ε
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, fun x _ k ↦ ?_⟩
    have h0 : g^[k] x = 0 := Subsingleton.elim _ _
    simpa [g, h0, sub_zero, norm_zero] using hε

/-- Zero-input Lyapunov stability (`x⁺ = A_cl *ᵥ x`) for a linear system with positive definite
quadratic `(Q, S, R)` storage and `Q ⪯ 0`. -/
theorem isDiscreteLyapunovStable_of_hasPDQuadraticQSRStorage {n m p : Type*} [Fintype n]
    [Finite m] [Fintype p] {A_cl : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hPD : HasPDQuadraticQSRStorage A_cl G C Q S R) (hQ : (-Q).PosSemidef) :
    Dynamics.IsDiscreteLyapunovStable (fun x ↦ A_cl *ᵥ x) 0 := by
  have := Fintype.ofFinite m
  obtain ⟨hQs, hRs, P, hP, hkyp⟩ := hPD
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hle := (quadratic_qsr_iff_posSemidef_neg_linearQSRKYP A_cl G C S hPs hQs hRs).mpr hkyp
  have hV_cont : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) := by fun_prop
  have hstab := isDiscreteLyapunovStable_zeroInput_of_posDefFun
    (isAdmissibleDTSys_linear A_cl G C) univ_mem (posDef_isPosDefFun_quad hP)
    hV_cont.continuousOn ⟨(posDef_isPosDefFun_quad hP).isPosSemidefFun, fun x _ u ↦ hle x u⟩ hQ
  simpa only [mulVec_zero, add_zero] using hstab

/-- Zero-input closed-loop Lyapunov stability under `HasPDQuadraticQSRStorage` and `Q ⪯ 0`. -/
theorem isDiscreteLyapunovStable_closedLoop_of_hasPDQuadraticQSRStorage {n r m p : Type*}
    [Fintype n] [Fintype r] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {K : Matrix r n ℝ} {G : Matrix n m ℝ}
    {C : Matrix p n ℝ} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hPD : HasPDQuadraticQSRStorage (A + B * K) G C Q S R) (hQ : (-Q).PosSemidef) :
    Dynamics.IsDiscreteLyapunovStable (fun x ↦ closedLoopDynamics A B K G x 0) 0 := by
  simpa only [closedLoopDynamics_apply, mulVec_zero, add_zero] using
    isDiscreteLyapunovStable_of_hasPDQuadraticQSRStorage hPD hQ

/-- Under `HasPDQuadraticQSRStorage A_cl G C Q S R`, strict `Q ≺ 0` and detectability of
`(A_cl, C)` imply Schur stability of `A_cl`. -/
theorem isSchurStable_of_hasPDQuadraticQSRStorage_of_neg_posDef_of_isDetectable {n m p : Type*}
    [Fintype n] [Fintype p] [DecidableEq n]
    {A_cl : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hPD : HasPDQuadraticQSRStorage A_cl G C Q S R) (hQ : (-Q).PosDef)
    (hdet : Matrix.IsDetectable A_cl C) :
    A_cl.IsSchurStable :=
  isSchurStable_of_hasPDQuadraticQSRStorage_aux hPD hQ hdet

/-- **Global asymptotic stability of zero-input linear dynamics (`Q ≺ 0` and detectability)**:
any linear system admitting positive definite quadratic `(Q, S, R)` storage with `Q ≺ 0` and
detectable `(A_cl, C)` is globally asymptotically stable at the origin under `x⁺ = A_cl *ᵥ x`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_hasPDQuadraticQSRStorage {n m p : Type*}
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n]
    {A_cl : Matrix n n ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hPD : HasPDQuadraticQSRStorage A_cl G C Q S R) (hQ : (-Q).PosDef)
    (hdet : Matrix.IsDetectable A_cl C) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (fun x ↦ A_cl *ᵥ x) Set.univ 0 := by
  have hschur : A_cl.IsSchurStable :=
    isSchurStable_of_hasPDQuadraticQSRStorage_of_neg_posDef_of_isDetectable hPD hQ hdet
  refine ⟨isDiscreteLyapunovStable_of_hasPDQuadraticQSRStorage hPD hQ.posSemidef, fun x _ ↦ ?_⟩
  have hiter : ∀ k : ℕ, (fun z ↦ A_cl *ᵥ z)^[k] x = (A_cl ^ k) *ᵥ x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ x) := by fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ (A_cl ^ k) *ᵥ x) atTop (𝓝 ((0 : Matrix n n ℝ) *ᵥ x)) :=
    (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hschur)
  rw [zero_mulVec] at hlim
  exact hlim.congr fun k ↦ (hiter k).symm

/-- Closed-loop zero-input global asymptotic stability under `HasPDQuadraticQSRStorage`, `Q ≺ 0`,
and detectability of `(A + B * K, C)`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_closedLoop_of_hasPDQuadraticQSRStorage
    {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m] [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {K : Matrix r n ℝ} {G : Matrix n m ℝ}
    {C : Matrix p n ℝ} {Q : Matrix p p ℝ} {S : Matrix p m ℝ} {R : Matrix m m ℝ}
    (hPD : HasPDQuadraticQSRStorage (A + B * K) G C Q S R) (hQ : (-Q).PosDef)
    (hdet : Matrix.IsDetectable (A + B * K) C) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (fun x ↦ closedLoopDynamics A B K G x 0) Set.univ 0 := by
  simpa only [closedLoopDynamics_apply, mulVec_zero, add_zero] using
    isDiscreteGloballyAsymptoticallyStableIn_of_hasPDQuadraticQSRStorage hPD hQ hdet

/-- Strict dual LMI synthesis (`dualControlLMI ... ≻ 0`, `-𝒬 ≻ 0`, `ℛ ≻ 0`) automatically yields
both closed-loop `(Q, S, R)`-dissipativity and global asymptotic stability of the zero-input
closed-loop system without separately assuming detectability. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_closedLoop_of_posDef_dualControlLMI
    {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {G : Matrix n m ℝ} {C : Matrix p n ℝ}
    {𝒬 : Matrix p p ℝ} {𝒮 : Matrix p m ℝ} {ℛ : Matrix m m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix r n ℝ}
    (h𝒬 : (-𝒬).PosDef) (hℛ : ℛ.PosDef) (hlmi : (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosDef) :
    let M := (fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ)⁻¹; let K := Z * P⁻¹
    IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C)
        M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (fun x ↦ closedLoopDynamics A B K G x 0) Set.univ 0 := by
  intro M K
  have hP : P.PosDef := by
    have hsub := hlmi.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : n → n ⊕ (n ⊕ p)))
    convert hsub using 1; ext i j; rfl
  obtain ⟨_, hQ, _, hPD, hDiss, _⟩ := dualControlLMI_soundness h𝒬 hℛ hP hlmi.posSemidef
  have hdet := isDetectable_of_posDef_dualControlLMI hℛ.posSemidef hlmi
  exact ⟨hDiss, isDiscreteGloballyAsymptoticallyStableIn_closedLoop_of_hasPDQuadraticQSRStorage
    hPD hQ hdet⟩

end ZeroInputStability

/-! ### 7. Non-Vacuity Witness: Stabilizing an Unstable Open-Loop Plant -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness: the open-loop unstable plant `A = diag(2, 1/2)` with
`B = G = C = I` is stabilized by `K = diag(-3/2, 0)` (yielding `A + B * K = (1/2) I`), satisfying
strictly BOTH the primal control LMI (`primalControlLMI ... ≻ 0`) and the repaired dual control
LMI (`dualControlLMI ... ≻ 0`) with `Q = -(1/8) I ≺ 0`, `S = (1/2) I`, `R = 2 I ≻ 0`, and global
zero-input asymptotic stability. -/
theorem unstable_openLoop_stabilized_primal_dual_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1; let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3 / 2, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := -(1 / 8 : ℝ) • 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let Z : Matrix (Fin 2) (Fin 2) ℝ := K
    let M := (fromBlocks Q S Sᵀ R)⁻¹
    let 𝒬 := M.toBlocks₁₁; let 𝒮 := M.toBlocks₁₂; let ℛ := M.toBlocks₂₂
    ¬ A.IsSchurStable ∧ (A + B * K).IsSchurStable ∧
      (-Q).PosDef ∧ R.PosDef ∧ (-𝒬).PosDef ∧ ℛ.PosDef ∧
      (primalControlLMI A B G C S R Q⁻¹ P Z).PosDef ∧
      (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosDef ∧
      IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (fun x ↦ closedLoopDynamics A B K G x 0) Set.univ 0 := by
  intro A B G C K Q S R P Z M 𝒬 𝒮 ℛ
  have hA_unstab : ¬ A.IsSchurStable := not_isSchurStable_of_one_le_diag (0 : Fin 2) fun k ↦ by
    simp [A, diagonal_pow, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
  have hAcl : A + B * K = (1 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, K, Matrix.mul_apply, Fin.sum_univ_two]
  have hAKZ : A * P + B * Z = (1 / 2 : ℝ) • 1 := by simpa [P, Z, Matrix.mul_one] using hAcl
  have hQpos : (-Q).PosDef := by
    simpa [Q] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
      (by norm_num : (0 : ℝ) < 1 / 8)
  have hRpos : R.PosDef := (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
    (by norm_num : (0 : ℝ) < 2)
  have hQinv : Q⁻¹ = -(8 : ℝ) • 1 := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
  let Minv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fromBlocks (-(4 : ℝ) • 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ((1 / 4 : ℝ) • 1)
  have hmul : fromBlocks Q S Sᵀ R * Minv = 1 := by
    rw [← fromBlocks_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q, S, R, Minv, fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]
  have hMeq : M = Minv := inv_eq_right_inv hmul
  have h𝒬_eq : 𝒬 = -(4 : ℝ) • 1 := by simp [𝒬, hMeq, Minv]
  have h𝒮_eq : 𝒮 = 1 := by simp [𝒮, hMeq, Minv]
  have hℛ_eq : ℛ = (1 / 4 : ℝ) • 1 := by simp [ℛ, hMeq, Minv]
  have h𝒬pos : (-𝒬).PosDef := by
    simpa [h𝒬_eq] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
      (by norm_num : (0 : ℝ) < 4)
  have hℛpos : ℛ.PosDef := by
    simpa [hℛ_eq] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
      (by norm_num : (0 : ℝ) < 1 / 4)
  have hpr_pd : (primalControlLMI A B G C S R Q⁻¹ P Z).PosDef := by
    let e₁ : ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2 ≃ (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) :=
      Equiv.sumAssoc (Fin 2 ⊕ Fin 2) (Fin 2) (Fin 2)
    rw [← posDef_submatrix_equiv_iff e₁]
    let M₃ := fromBlocks (fromBlocks P ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) P)
      (fromRows G ((1 / 2 : ℝ) • 1)) (fromCols Gᵀ ((1 / 2 : ℝ) • 1)) R
    let col : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) (Fin 2) ℝ := fromRows (fromRows 0 C) 0
    have hre₁ : (primalControlLMI A B G C S R Q⁻¹ P Z).submatrix e₁ e₁ =
        fromBlocks M₃ col colᵀ ((8 : ℝ) • 1) := by
      rw [primalControlLMI_def, hAKZ, hQinv]
      ext (((i₁ | i₂) | i₃) | i₄) (((j₁ | j₂) | j₃) | j₄) <;>
        simp [e₁, M₃, col, P, G, C, S, R, transpose_fromRows]
    rw [hre₁, posDef_fromBlocks₂₂_iff]
    refine ⟨PosDef.one.smul (by norm_num), ?_⟩
    have h8inv : ((8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 8 : ℝ) • 1 := by
      refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    let e₂ : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin 2 :=
      (Equiv.sumAssoc (Fin 2) (Fin 2) (Fin 2)).symm
    rw [← posDef_submatrix_equiv_iff e₂, h8inv]
    have hre₂ : (M₃ - col * ((1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * colᵀ).submatrix e₂ e₂ =
        fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (fromCols ((1 / 2 : ℝ) • 1) 1)
          (fromCols ((1 / 2 : ℝ) • 1) 1)ᵀ
          (fromBlocks ((7 / 8 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) R) := by
      ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
        simp [e₂, M₃, col, P, G, C, R, transpose_fromCols]
      all_goals norm_num
    rw [hre₂, posDef_fromBlocks₁₁_iff]
    refine ⟨PosDef.one, ?_⟩
    have hschur : fromBlocks ((7 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((1 / 2 : ℝ) • 1)
          ((1 / 2 : ℝ) • 1) R -
        (fromCols ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
          fromCols ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
        fromBlocks ((5 / 8 : ℝ) • 1) 0 0 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [R]
      all_goals norm_num
    rw [hschur]
    exact posDef_fromBlocks₁₁_iff.mpr ⟨PosDef.one.smul (by norm_num), by simp [PosDef.one]⟩
  have hdu_pd : (dualControlLMI A B G C 𝒬 𝒮 ℛ P Z).PosDef := by
    rw [dualControlLMI_def, hAKZ, h𝒬_eq, h𝒮_eq, hℛ_eq]
    rw [show fromRows ((1 / 2 : ℝ) • 1) (C * P) =
        (fromCols ((1 / 2 : ℝ) • 1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ (P * Cᵀ))ᵀ by
      ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [P, C],
      posDef_fromBlocks₁₁_iff]
    refine ⟨PosDef.one, ?_⟩
    have hS1 : fromBlocks (P - G * ((1 / 4 : ℝ) • 1) * Gᵀ) (G * 1ᵀ) (1 * Gᵀ) (-(-(4 : ℝ) • 1)) -
        (fromCols ((1 / 2 : ℝ) • 1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ (P * Cᵀ))ᵀ * P⁻¹ *
          fromCols ((1 / 2 : ℝ) • 1)ᵀ (P * Cᵀ) =
        fromBlocks ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)ᵀ ((3 : ℝ) • 1) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [P, G, C]
      all_goals norm_num
    rw [hS1, posDef_fromBlocks₁₁_iff]
    refine ⟨PosDef.one.smul (by norm_num), ?_⟩
    have hhalf_inv : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ) • 1 := by
      refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hhalf_inv]
    have hS2 : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((1 / 2 : ℝ) • 1)ᵀ * ((2 : ℝ) • 1) * ((1 / 2 : ℝ) • 1) = (5 / 2 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hS2]; exact PosDef.one.smul (by norm_num)
  obtain ⟨hDiss, hGAS⟩ :=
    isDiscreteGloballyAsymptoticallyStableIn_closedLoop_of_posDef_dualControlLMI h𝒬pos hℛpos hdu_pd
  have hMinv : (fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ)⁻¹ = fromBlocks Q S Sᵀ R := by
    have hMinv_eq : Minv = fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ := by
      ext (i | i) (j | j) <;> simp [Minv, h𝒬_eq, h𝒮_eq, hℛ_eq]
    rw [hMinv_eq] at hmul; exact inv_eq_left_inv hmul
  have hKeq : Z * P⁻¹ = K := by simp [Z, P]
  rw [hMinv, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at hDiss
  rw [hKeq] at hDiss hGAS
  exact ⟨hA_unstab, by rw [hAcl]; exact isSchurStable_smul_one (by norm_num),
    hQpos, hRpos, h𝒬pos, hℛpos, hpr_pd, hdu_pd, hDiss, hGAS⟩

end Witness

end Papers.arxiv_2311_08088
