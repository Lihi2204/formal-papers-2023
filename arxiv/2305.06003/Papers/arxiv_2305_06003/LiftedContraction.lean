module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On Riccati
   contraction in time-varying linear-quadratic control", arXiv:2305.06003 (v1),
   https://arxiv.org/abs/2305.06003. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06003.LiftedSystem
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Strict Contraction of the Lifted Riccati Operator

This module formalizes the second half of Section 3 (`\label{sec:lifting}`, from
`\label{asm:uni_ctr_obs}` through `\label{prop:composition}`) of `arXiv:2305.06003v1`:

- Uniform $d$-step controllability and observability Assumption 2
  (`IsUniformlyControllableObservable`).
- Lemma 5 (`posDef_liftedQ`): positive definiteness $\tilde{Q}_t \in \mathbb{S}_{++}^n$ via the
  Woodbury identity (`\eqref{eq:proof_pd_step}`).
- Lemma 6 (`isUnit_liftedA`): non-singularity of the lifted state matrix $\tilde{A}_t$ via Schur
  complements and block upper-triangularity (`\eqref{eq:schur}`, `\eqref{eq:schur_psd}`).
- Theorem 1 (`liftedRiccatiOp_strict_contraction`): strict contraction of the lifted Riccati
  operator $\tilde{\mathcal{R}}_t$ in the Riemannian metric `riemannianDist` with explicit rate
  $\tilde{\rho}_t = \tilde{\zeta}_t / (\tilde{\zeta}_t + \tilde{\epsilon}_t) < 1$.
- Proposition 3 (`liftedRiccatiOp_eq_comp`): equivalence of $\tilde{\mathcal{R}}_t(P)$ to the
  $d$-fold backward composition $\mathcal{R}_{dt} \circ \mathcal{R}_{dt+1} \circ \cdots \circ
  \mathcal{R}_{d(t+1)-1}(P)$ for all $P \in \mathbb{S}_{++}^n$ and $t \in \mathbb{N}_0$.

## Main declarations

- `IsUniformlyControllableObservable`, `isUniformlyControllableObservable_def`,
  `isUniformlyControllableObservable_iff`, `isUniformlyControllableObservable_iff_rank`.
- `posDef_liftedQ`, `isUnit_liftedA`.
- `liftedRiccatiOp`, `liftedRiccatiOp_def`, `liftedRiccatiZeta`, `liftedRiccatiZeta_def`,
  `liftedRiccatiZeta_eq`, `liftedRiccatiEps`, `liftedRiccatiEps_def`, `liftedRiccatiEps_eq`,
  `liftedRiccatiRate`, `liftedRiccatiRate_def`, `liftedRiccatiOp_strict_contraction`.
- `liftedRiccatiOp_eq_comp`, `riccatiCompose_strict_contraction`.

## Source correspondence

- `root.tex`, Section 3 (`\label{sec:lifting}`):
  - Assumption 2 (`\label{asm:uni_ctr_obs}`): `IsUniformlyControllableObservable`.
  - Lemma 5 (`\label{lemma:q_tilde_pd}`): `posDef_liftedQ`.
  - Lemma 6 (`\label{lemma:tilde_a_nonsingular}`): `isUnit_liftedA`.
  - Theorem 1 (`\label{theorem:contraction_lifted}`): `liftedRiccatiOp_strict_contraction`.
  - Proposition 3 (`\label{prop:composition}`): `liftedRiccatiOp_eq_comp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06003

open Finset Set
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Private Schur-Complement, Block-Triangular, and Dynamic-Programming Helpers -/

section Helpers

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Schur-complement invertibility bridge: if `A` and `D` are invertible square matrices, then
`IsUnit (A - B * D⁻¹ * C)` iff `IsUnit (D - C * A⁻¹ * B)`. -/
private lemma isUnit_schur_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (A - B * D⁻¹ * C) ↔ IsUnit (D - C * A⁻¹ * B) := by
  have hA_inv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hA_inv' : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hD_inv : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD)
  have hD_inv' : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD)
  constructor
  · intro hS1
    let S1 := A - B * D⁻¹ * C
    have hS1_inv : S1 * S1⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S1 ((Matrix.isUnit_iff_isUnit_det S1).mp hS1)
    let X : Matrix m m ℝ := D⁻¹ + D⁻¹ * C * S1⁻¹ * B * D⁻¹
    have hprod : (D - C * A⁻¹ * B) * X = 1 := by
      have h1 : (D - C * A⁻¹ * B) * (D⁻¹ * C) = C * A⁻¹ * S1 := by
        dsimp [S1]
        calc (D - C * A⁻¹ * B) * (D⁻¹ * C)
            = (D * D⁻¹) * C - C * A⁻¹ * (B * D⁻¹ * C) := by
                rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
          _ = C * (A⁻¹ * A) - C * A⁻¹ * (B * D⁻¹ * C) := by
                rw [hD_inv', Matrix.one_mul, hA_inv, Matrix.mul_one]
          _ = C * A⁻¹ * (A - B * D⁻¹ * C) := by
                rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      calc (D - C * A⁻¹ * B) * X
          = (D - C * A⁻¹ * B) * D⁻¹ + ((D - C * A⁻¹ * B) * (D⁻¹ * C)) * S1⁻¹ * B * D⁻¹ := by
              dsimp [X]; rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = (D * D⁻¹ - C * A⁻¹ * B * D⁻¹) +
              (C * A⁻¹ * (S1 * S1⁻¹)) * B * D⁻¹ := by
              rw [Matrix.sub_mul, h1]; simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [hD_inv', hS1_inv, Matrix.mul_one, sub_add_cancel]
    have hdet : IsUnit (D - C * A⁻¹ * B).det := by
      have h2 := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_one] at h2
      exact IsUnit.of_mul_eq_one _ h2
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  · intro hS2
    let S2 := D - C * A⁻¹ * B
    have hS2_inv : S2 * S2⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S2 ((Matrix.isUnit_iff_isUnit_det S2).mp hS2)
    let Y : Matrix n n ℝ := A⁻¹ + A⁻¹ * B * S2⁻¹ * C * A⁻¹
    have hprod : (A - B * D⁻¹ * C) * Y = 1 := by
      have h1 : (A - B * D⁻¹ * C) * (A⁻¹ * B) = B * D⁻¹ * S2 := by
        dsimp [S2]
        calc (A - B * D⁻¹ * C) * (A⁻¹ * B)
            = (A * A⁻¹) * B - B * D⁻¹ * (C * A⁻¹ * B) := by
                rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
          _ = B * (D⁻¹ * D) - B * D⁻¹ * (C * A⁻¹ * B) := by
                rw [hA_inv', Matrix.one_mul, hD_inv, Matrix.mul_one]
          _ = B * D⁻¹ * (D - C * A⁻¹ * B) := by
                rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      calc (A - B * D⁻¹ * C) * Y
          = (A - B * D⁻¹ * C) * A⁻¹ + ((A - B * D⁻¹ * C) * (A⁻¹ * B)) * S2⁻¹ * C * A⁻¹ := by
              dsimp [Y]; rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = (A * A⁻¹ - B * D⁻¹ * C * A⁻¹) +
              (B * D⁻¹ * (S2 * S2⁻¹)) * C * A⁻¹ := by
              rw [Matrix.sub_mul, h1]; simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [hA_inv', hS2_inv, Matrix.mul_one, sub_add_cancel]
    have hdet : IsUnit (A - B * D⁻¹ * C).det := by
      have h2 := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_one] at h2
      exact IsUnit.of_mul_eq_one _ h2
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

/-- A block upper triangular matrix on `Fin d × m` with invertible diagonal blocks is invertible. -/
private lemma isUnit_of_blockUpperTriangular {d : ℕ}
    (M : Matrix (Fin d × m) (Fin d × m) ℝ)
    (hupper : ∀ (i j : Fin d) (r c : m), j < i → M (i, r) (j, c) = 0)
    (hdiag : ∀ i : Fin d, IsUnit (Matrix.of fun r c : m ↦ M (i, r) (i, c))) :
    IsUnit M := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hback : ∀ k : ℕ, k ≤ d → ∀ i : Fin d, d - k ≤ i.val → ∀ r : m, v (i, r) = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ i hi
        omega
      | succ k ih =>
        intro hk i hi r
        by_cases hi_eq : i.val = d - k - 1
        · let Di : Matrix m m ℝ := Matrix.of fun a b : m ↦ M (i, a) (i, b)
          have hDi_zero : Di.mulVec (fun b ↦ v (i, b)) = 0 := by
            ext a
            have hrow := congrFun hv (i, a)
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
            rw [Fintype.sum_prod_type] at hrow
            rw [← hrow]
            refine (Finset.sum_eq_single (s := (Finset.univ : Finset (Fin d)))
              (f := fun j : Fin d ↦ ∑ b : m, M (i, a) (j, b) * v (j, b)) i ?_ ?_).symm
            · intro j _ hji
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · refine Finset.sum_eq_zero fun b _ ↦ ?_
                rw [hupper i j a b hlt, zero_mul]
              · refine Finset.sum_eq_zero fun b _ ↦ ?_
                have hj_ge : d - k ≤ j.val := by
                  have : i.val < j.val := hgt
                  omega
                rw [ih (by omega) j hj_ge b, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hvi : (fun b ↦ v (i, b)) = 0 :=
            Matrix.mulVec_injective_of_isUnit (hdiag i)
              (hDi_zero.trans (Matrix.mulVec_zero Di).symm)
          exact congrFun hvi r
        · exact ih (by omega) i (by omega) r
    ext ⟨i, r⟩
    exact hback d le_rfl i (by omega) r
  let e : (Fin d × m → ℝ) ≃ₗ[ℝ] (Fin d × m → ℝ) :=
    LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Minv : Matrix (Fin d × m) (Fin d × m) ℝ :=
    Matrix.of fun p q ↦ e.symm (Pi.single q 1) p
  have hmul : M * Minv = 1 := by
    ext p q
    have hcol := congrFun (e.apply_symm_apply (Pi.single q 1)) p
    change ∑ j, M p j * Minv j q = (Pi.single q (1 : ℝ) : Fin d × m → ℝ) p at hcol
    rw [Matrix.mul_apply, Matrix.one_apply, hcol, Pi.single_apply, eq_comm]
  have hdet : IsUnit M.det := by
    have h2 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  exact (Matrix.isUnit_iff_isUnit_det M).mpr hdet

private lemma eq_of_isSymm_of_forall_dotProduct_mulVec_eq {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : α → ℝ, x ⬝ᵥ A.mulVec x = x ⬝ᵥ B.mulVec x) : A = B := by
  have hbil : ∀ x y : α → ℝ, x ⬝ᵥ A.mulVec y = x ⬝ᵥ B.mulVec y := by
    intro x y
    have hsym_bil : ∀ (M : Matrix α α ℝ) (hM : M.IsSymm),
        4 * (x ⬝ᵥ M.mulVec y) = (x + y) ⬝ᵥ M.mulVec (x + y) - (x - y) ⬝ᵥ M.mulVec (x - y) := by
      intro M hM
      have hxy : y ⬝ᵥ M.mulVec x = x ⬝ᵥ M.mulVec y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_sub, hxy]
      ring
    have h1 := hsym_bil A hA
    have h2 := hsym_bil B hB
    rw [h (x + y), h (x - y)] at h1
    linarith
  classical
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hij

end Helpers

/-! ### Uniform Controllability/Observability, Positive Definiteness, and Invertibility -/

section LiftedRegularity

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Assumption 2 (`\label{asm:uni_ctr_obs}`): for all $t \in \mathbb{N}_0$, the $d$-step
controllability matrix $\Gamma_t$ has full row rank (`Surjective mulVec`) and the $d$-step
observability matrix $\Xi_t$ has full column rank (`Injective mulVec`). -/
def IsUniformlyControllableObservable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (d : ℕ) : Prop :=
  ∀ t : ℕ, Function.Surjective (liftedGamma A B d t).mulVec ∧
    Function.Injective (liftedXi A Q d t).mulVec

omit [DecidableEq m] in
/-- Definitional unfolding of `IsUniformlyControllableObservable`. -/
theorem isUniformlyControllableObservable_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (d : ℕ) :
    IsUniformlyControllableObservable A B Q d =
      (∀ t : ℕ, Function.Surjective (liftedGamma A B d t).mulVec ∧
        Function.Injective (liftedXi A Q d t).mulVec) := by rfl

omit [DecidableEq m] in
/-- Characterization of `IsUniformlyControllableObservable`. -/
@[simp, grind =]
lemma isUniformlyControllableObservable_iff {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {d : ℕ} :
    IsUniformlyControllableObservable A B Q d ↔
      ∀ t : ℕ, Function.Surjective (liftedGamma A B d t).mulVec ∧
        Function.Injective (liftedXi A Q d t).mulVec := by exact Iff.rfl

omit [DecidableEq m] in
/-- Matrix-rank characterization of uniform controllability and observability:
`IsUniformlyControllableObservable A B Q d` holds if and only if for every $t \in \mathbb{N}_0$,
both $\Gamma_t$ and $\Xi_t$ have rank equal to `Fintype.card n`. -/
theorem isUniformlyControllableObservable_iff_rank (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (d : ℕ) :
    IsUniformlyControllableObservable A B Q d ↔
      ∀ t : ℕ, (liftedGamma A B d t).rank = Fintype.card n ∧
        (liftedXi A Q d t).rank = Fintype.card n := by
  simp only [isUniformlyControllableObservable_iff,
    rank_eq_card_iff_surjective_mulVec, rank_eq_card_iff_injective_mulVec]

/-- **Lemma 5 (`\label{lemma:q_tilde_pd}`)**: under Assumption 2 (`\Xi_t` full column rank) and
$R_k \succ 0$, the lifted state cost matrix $\tilde{Q}_t$ (`\eqref{eq:tilde_q}`) is positive
definite for every $t \in \mathbb{N}_0$. -/
theorem posDef_liftedQ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (hR : ∀ k, (R k).PosDef)
    (d t : ℕ) (hXi : Function.Injective (liftedXi A Q d t).mulVec) :
    (liftedQ A B Q R d t).PosDef := by
  let Xi := liftedXi A Q d t
  let Delta := liftedDelta A B Q d t
  let Rhat := liftedControlCost R d t
  have hRhat : Rhat.PosDef := posDef_liftedControlCost R hR d t
  have hRhat_inv_inv : (Rhat⁻¹)⁻¹ = Rhat :=
    Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul Rhat ((Matrix.isUnit_iff_isUnit_det Rhat).mp hRhat.isUnit))
  have hwood := Matrix.PosDef.woodbury_inv_eq_sub'
    (Matrix.PosDef.one : (1 : Matrix (Fin d × n) (Fin d × n) ℝ).PosDef) hRhat.inv Delta
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, inv_one, Matrix.one_mul,
    Matrix.mul_one, hRhat_inv_inv] at hwood
  let W : Matrix (Fin d × n) (Fin d × n) ℝ := 1 + Delta * Rhat⁻¹ * Deltaᵀ
  have hW_pd : W.PosDef := by
    have hconj : (Delta * Rhat⁻¹ * Deltaᵀ).PosSemidef := by
      have heq : Delta * Rhat⁻¹ * Deltaᵀ = Delta * Rhat⁻¹ * Deltaᴴ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [heq]
      exact hRhat.inv.posSemidef.mul_mul_conjTranspose_same Delta
    exact Matrix.PosDef.one.add_posSemidef hconj
  have hQ_eq : liftedQ A B Q R d t = Xiᵀ * W⁻¹ * Xi := by
    rw [liftedQ_def, liftedR_def]
    change Xiᵀ * Xi - Xiᵀ * Delta * (Rhat + Deltaᵀ * Delta)⁻¹ * Deltaᵀ * Xi = Xiᵀ * W⁻¹ * Xi
    dsimp [W]
    rw [hwood]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hQ_eq]
  have heq : Xiᵀ * W⁻¹ * Xi = Xiᴴ * W⁻¹ * Xi := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [heq]
  exact hW_pd.inv.conjTranspose_mul_mul_same hXi

/-- **Lemma 6 (`\label{lemma:tilde_a_nonsingular}`)**: under Assumption 1 ($A_k$ non-singular for
all $k \in \mathbb{N}_0$) and $R_k \succ 0$, the lifted state transition matrix $\tilde{A}_t$
(`\eqref{eq:tilde_a}`) is non-singular for every $t \in \mathbb{N}_0$. -/
theorem isUnit_liftedA (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hA : IsStateMatrixInvertible A) (hR : ∀ k, (R k).PosDef) (d t : ℕ) :
    IsUnit (liftedA A B Q R d t) := by
  let Phi := liftedPhi A d t
  let Gamma := liftedGamma A B d t
  let Xi := liftedXi A Q d t
  let Delta := liftedDelta A B Q d t
  let Rt := liftedR A B Q R d t
  have hPhi_eq : Phi = Matrix.ltvStateTransition A (d * (t + 1)) (d * t) :=
    liftedPhi_eq_ltvStateTransition A d t
  have hPhi_unit : IsUnit Phi := by
    rw [hPhi_eq]; exact isUnit_ltvStateTransition A (isStateMatrixInvertible_iff.mp hA) _ _
  have hRt_unit : IsUnit Rt := (posDef_liftedR A B Q R hR d t).isUnit
  rw [liftedA_def]
  change IsUnit (Phi - Gamma * Rt⁻¹ * Deltaᵀ * Xi)
  rw [Matrix.mul_assoc (Gamma * Rt⁻¹) Deltaᵀ Xi, isUnit_schur_iff hPhi_unit hRt_unit]
  -- Show `D := Delta - Xi * Phi⁻¹ * Gamma` vanishes on `j < k` (block upper triangular)
  let D : Matrix (Fin d × n) (Fin d × m) ℝ := Delta - Xi * Phi⁻¹ * Gamma
  have hD_upper : ∀ (k j : Fin d) (r : n) (c : m), j < k → D (k, r) (j, c) = 0 := by
    intro k j r c hjk
    dsimp [D]
    rw [sub_eq_zero]
    dsimp [Delta]
    rw [liftedDelta_apply]
    simp only [hjk, ↓reduceIte]
    have hdt : d * (t + 1) = d * t + d := Nat.mul_add_one d t
    have hPhi_split : Phi =
        Matrix.ltvStateTransition A (d * (t + 1)) (d * t + k.val) *
          Matrix.ltvStateTransition A (d * t + k.val) (d * t) := by
      rw [hPhi_eq]
      exact (Matrix.ltvStateTransition_mul_ltvStateTransition A (by omega) (by omega)).symm
    let P1 := Matrix.ltvStateTransition A (d * (t + 1)) (d * t + k.val)
    let P2 := Matrix.ltvStateTransition A (d * t + k.val) (d * t)
    have hP1_unit : IsUnit P1 :=
      isUnit_ltvStateTransition A (isStateMatrixInvertible_iff.mp hA) _ _
    have hP2_unit : IsUnit P2 :=
      isUnit_ltvStateTransition A (isStateMatrixInvertible_iff.mp hA) _ _
    have hPhi_inv : Phi⁻¹ = P2⁻¹ * P1⁻¹ := by
      rw [hPhi_split, Matrix.mul_inv_rev]
    have hP1_split : P1 * Matrix.ltvStateTransition A (d * t + k.val) (d * t + j.val + 1) =
        Matrix.ltvStateTransition A (d * (t + 1)) (d * t + j.val + 1) := by
      dsimp [P1]
      exact Matrix.ltvStateTransition_mul_ltvStateTransition A (by omega) (by omega)
    have hP1_inv_mul : P1⁻¹ * Matrix.ltvStateTransition A (d * (t + 1)) (d * t + j.val + 1) =
        Matrix.ltvStateTransition A (d * t + k.val) (d * t + j.val + 1) := by
      rw [← hP1_split, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul P1 ((Matrix.isUnit_iff_isUnit_det P1).mp hP1_unit), Matrix.one_mul]
    have hXi_row : ∀ x : n, Xi (k, r) x = (CFC.sqrt (Q (d * t + k.val)) * P2) r x := fun x ↦ by
      dsimp [Xi]; rw [liftedXi_apply]
    have hGamma_col : ∀ y : n, Gamma y (j, c) =
        (Matrix.ltvStateTransition A (d * (t + 1)) (d * t + j.val + 1) *
          B (d * t + j.val)) y c :=
      fun y ↦ liftedGamma_apply A B d t y (j, c)
    have hprod_entry : (Xi * Phi⁻¹ * Gamma) (k, r) (j, c) =
        (CFC.sqrt (Q (d * t + k.val)) * P2 * Phi⁻¹ *
          (Matrix.ltvStateTransition A (d * (t + 1)) (d * t + j.val + 1) *
            B (d * t + j.val))) r c := by
      simp only [Matrix.mul_apply, hXi_row, hGamma_col, Finset.sum_mul, Finset.mul_sum]
    rw [hprod_entry, hPhi_inv]
    refine (calc (CFC.sqrt (Q (d * t + k.val)) * P2 * (P2⁻¹ * P1⁻¹) *
            (Matrix.ltvStateTransition A (d * (t + 1)) (d * t + j.val + 1) *
              B (d * t + j.val))) r c
        = (CFC.sqrt (Q (d * t + k.val)) * (P2 * P2⁻¹) *
            (P1⁻¹ * Matrix.ltvStateTransition A (d * (t + 1)) (d * t + j.val + 1)) *
            B (d * t + j.val)) r c := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt (Q (d * t + k.val)) *
            Matrix.ltvStateTransition A (d * t + k.val) (d * t + j.val + 1) *
            B (d * t + j.val)) r c := by
          rw [Matrix.mul_nonsing_inv P2 ((Matrix.isUnit_iff_isUnit_det P2).mp hP2_unit),
            Matrix.mul_one, hP1_inv_mul]).symm
  -- Rewrite Schur complement `Rt - Deltaᵀ * Xi * Phi⁻¹ * Gamma = Rhat + Deltaᵀ * D`
  have hS_eq : Rt - Deltaᵀ * Xi * Phi⁻¹ * Gamma = liftedControlCost R d t + Deltaᵀ * D := by
    dsimp [Rt, D]
    rw [liftedR_def, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rw [hS_eq]
  refine isUnit_of_blockUpperTriangular (liftedControlCost R d t + Deltaᵀ * D) ?_ ?_
  · intro i j r c hji
    rw [liftedControlCost_def]
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hij_ne : i ≠ j := ne_of_gt hji
    rw [ite_eq_right hij_ne, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hik : i < k
    · rw [hD_upper k j x c (hji.trans hik), mul_zero]
    · dsimp [Delta]
      rw [liftedDelta_apply, ite_eq_right hik, zero_mul]
  · intro i
    have hblock_eq : (Matrix.of fun r c : m ↦
        (liftedControlCost R d t + Deltaᵀ * D) (i, r) (i, c)) = R (d * t + i.val) := by
      ext r c
      rw [liftedControlCost_def]
      simp only [Matrix.of_apply, Matrix.add_apply, ↓reduceIte,
        Matrix.mul_apply, Matrix.transpose_apply]
      have hzero : (∑ p : Fin d × n, Delta p (i, r) * D p (i, c)) = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hik : i < k
        · rw [hD_upper k i x c hik, mul_zero]
        · dsimp [Delta]
          rw [liftedDelta_apply, ite_eq_right hik, zero_mul]
      rw [hzero, add_zero]
    rw [hblock_eq]
    exact (hR (d * t + i.val)).isUnit

end LiftedRegularity

/-! ### Theorem 1 (Lifted Strict Contraction) and Proposition 3 (Composition) -/

section LiftedContractionAndComposition

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The lifted discrete-time Riccati operator $\tilde{\mathcal{R}}_t(P)$
(`\eqref{eq:operator_lifted}`). -/
def liftedRiccatiOp (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) (P : Matrix n n ℝ) :
    Matrix n n ℝ :=
  riccatiOp (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d) (liftedR A B Q R d) t P

/-- Definitional unfolding of `liftedRiccatiOp`. -/
theorem liftedRiccatiOp_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) (P : Matrix n n ℝ) :
    liftedRiccatiOp A B Q R d t P =
      riccatiOp (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
        (liftedR A B Q R d) t P := by rfl

/-- Lifted strict contraction parameter $\tilde{\zeta}_t$ in Theorem 1. -/
def liftedRiccatiZeta (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) : ℝ :=
  riccatiContractionZeta (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
    (liftedR A B Q R d) t

/-- Definitional unfolding of `liftedRiccatiZeta`. -/
theorem liftedRiccatiZeta_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedRiccatiZeta A B Q R d t =
      riccatiContractionZeta (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
        (liftedR A B Q R d) t := by rfl

/-- Lifted strict contraction parameter $\tilde{\epsilon}_t$ in Theorem 1. -/
def liftedRiccatiEps (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) : ℝ :=
  riccatiContractionEps (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
    (liftedR A B Q R d) t

/-- Definitional unfolding of `liftedRiccatiEps`. -/
theorem liftedRiccatiEps_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedRiccatiEps A B Q R d t =
      riccatiContractionEps (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
        (liftedR A B Q R d) t := by rfl

/-- Lifted strict contraction rate
$\tilde{\rho}_t = \tilde{\zeta}_t / (\tilde{\zeta}_t + \tilde{\epsilon}_t)$ in Theorem 1. -/
def liftedRiccatiRate (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) : ℝ :=
  riccatiContractionRate (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
    (liftedR A B Q R d) t

/-- Definitional unfolding of `liftedRiccatiRate`. -/
theorem liftedRiccatiRate_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedRiccatiRate A B Q R d t =
      riccatiContractionRate (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
        (liftedR A B Q R d) t := by rfl

/-- Explicit Woodbury formula for the lifted strict contraction parameter $\tilde{\zeta}_t$. -/
theorem liftedRiccatiZeta_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hA : IsStateMatrixInvertible A) (hR : ∀ k, (R k).PosDef)
    {d : ℕ} (hCtrObs : IsUniformlyControllableObservable A B Q d) (t : ℕ) :
    liftedRiccatiZeta A B Q R d t =
      ‖(liftedQ A B Q R d t +
        liftedQ A B Q R d t * (liftedA A B Q R d t)⁻¹ * liftedB A B d t *
          (liftedR A B Q R d t)⁻¹ * (liftedB A B d t)ᵀ *
          ((liftedA A B Q R d t)ᵀ)⁻¹ * liftedQ A B Q R d t)⁻¹‖ := by
  rw [liftedRiccatiZeta_def]
  exact riccatiContractionZeta_eq (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
    (liftedR A B Q R d) t
    (isUnit_liftedA A B Q R hA hR d t)
    (posDef_liftedQ A B Q R hR d t (hCtrObs t).2).isHermitian.isSymm
    (posDef_liftedR A B Q R hR d t).isHermitian.isSymm

/-- Explicit Woodbury formula for the lifted strict contraction parameter $\tilde{\epsilon}_t$. -/
theorem liftedRiccatiEps_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hA : IsStateMatrixInvertible A) (hR : ∀ k, (R k).PosDef)
    {d : ℕ} (hCtrObs : IsUniformlyControllableObservable A B Q d) (t : ℕ) :
    liftedRiccatiEps A B Q R d t =
      Matrix.minEig ((liftedA A B Q R d t)⁻¹ * liftedB A B d t *
        (liftedR A B Q R d t +
          (liftedB A B d t)ᵀ * ((liftedA A B Q R d t)ᵀ)⁻¹ *
            liftedQ A B Q R d t * (liftedA A B Q R d t)⁻¹ * liftedB A B d t)⁻¹ *
          (liftedB A B d t)ᵀ * ((liftedA A B Q R d t)ᵀ)⁻¹) := by
  rw [liftedRiccatiEps_def]
  exact riccatiContractionEps_eq (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d)
    (liftedR A B Q R d) t
    (isUnit_liftedA A B Q R hA hR d t)
    (posDef_liftedQ A B Q R hR d t (hCtrObs t).2).posSemidef
    (posDef_liftedR A B Q R hR d t)

/-- **Theorem 1 (`\label{theorem:contraction_lifted}`)**: under Assumption 1 ($A_k$ non-singular),
Assumption 2 (uniform $d$-step controllability and observability), and $R_k \succ 0$,
the lifted Riccati operator $\tilde{\mathcal{R}}_t$ is a strict contraction on $\mathbb{S}_{++}^n$:
$\delta(\tilde{\mathcal{R}}_t(X), \tilde{\mathcal{R}}_t(Y)) \le \tilde{\rho}_t \cdot \delta(X, Y)$
with $\tilde{\rho}_t = \tilde{\zeta}_t / (\tilde{\zeta}_t + \tilde{\epsilon}_t) < 1$ for all
$X, Y \in \mathbb{S}_{++}^n$ and $t \in \mathbb{N}_0$. -/
theorem liftedRiccatiOp_strict_contraction [Nonempty n]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hA : IsStateMatrixInvertible A) (hR : ∀ k, (R k).PosDef)
    {d : ℕ} (hCtrObs : IsUniformlyControllableObservable A B Q d)
    (t : ℕ) {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (liftedRiccatiOp A B Q R d t X) (liftedRiccatiOp A B Q R d t Y) ≤
      liftedRiccatiRate A B Q R d t * riemannianDist X Y ∧
        liftedRiccatiRate A B Q R d t < 1 := by
  obtain ⟨hGamma, hXi⟩ := hCtrObs t
  rw [liftedRiccatiOp_def, liftedRiccatiOp_def, liftedRiccatiRate_def]
  exact riccatiOp_strict_contraction_of_posDef_surjective
    (liftedA A B Q R d) (liftedB A B d) (liftedQ A B Q R d) (liftedR A B Q R d) t
    (isUnit_liftedA A B Q R hA hR d t)
    (posDef_liftedQ A B Q R hR d t hXi)
    (posDef_liftedR A B Q R hR d t)
    (by simpa only [liftedB_def] using hGamma) hX hY

/-- **Proposition 3 (`\label{prop:composition}`)**: for all $d \in \mathbb{N}$,
$t \in \mathbb{N}_0$, $Q_k \succeq 0$, $R_k \succ 0$, and $P \in \mathbb{S}_{++}^n$, the lifted
Riccati operator equals the $d$-fold backward composition of the original Riccati operators:
$\tilde{\mathcal{R}}_t(P) = (\mathcal{R}_{dt} \circ \mathcal{R}_{dt+1} \circ \cdots \circ
\mathcal{R}_{d(t+1)-1})(P)$. -/
theorem liftedRiccatiOp_eq_comp (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (d t : ℕ) {P : Matrix n n ℝ} (hP : P.PosDef) :
    liftedRiccatiOp A B Q R d t P = riccatiCompose A B Q R (d * t) d P := by
  -- Shift sequences by `a := d * t` so stage `t` becomes stage `0`
  let a := d * t
  let A' : ℕ → Matrix n n ℝ := fun k ↦ A (a + k)
  let B' : ℕ → Matrix n m ℝ := fun k ↦ B (a + k)
  let Q' : ℕ → Matrix n n ℝ := fun k ↦ Q (a + k)
  let R' : ℕ → Matrix m m ℝ := fun k ↦ R (a + k)
  have hQ' : ∀ k, (Q' k).PosSemidef := fun k ↦ hQ (a + k)
  have hR' : ∀ k, (R' k).PosDef := fun k ↦ hR (a + k)
  have hP_psd : P.PosSemidef := hP.posSemidef
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  -- Match shifted `d`-step lifted matrices at `0` with unshifted at `t`
  have hAhat_eq : liftedStateBlockMat A' d 0 = liftedStateBlockMat A d t := by
    rw [liftedStateBlockMat_def, liftedStateBlockMat_def]
    ext p q; simp [A', a]
  have hBhat_eq : liftedInputBlockMat B' d 0 = liftedInputBlockMat B d t := by
    rw [liftedInputBlockMat_def, liftedInputBlockMat_def]
    ext p q; simp [B', a]
  have hChat_eq : liftedOutputBlockMat Q' d 0 = liftedOutputBlockMat Q d t := by
    rw [liftedOutputBlockMat_def, liftedOutputBlockMat_def]
    ext p q; simp [Q', a]
  have hRhat_eq : liftedControlCost R' d 0 = liftedControlCost R d t := by
    rw [liftedControlCost_def, liftedControlCost_def]
    ext p q; simp [R', a]
  have hPhi_eq : liftedPhi A' d 0 = liftedPhi A d t := by
    simp only [liftedPhi_def, hAhat_eq]
  have hGamma_eq : liftedGamma A' B' d 0 = liftedGamma A B d t := by
    simp only [liftedGamma_def, hAhat_eq, hBhat_eq]
  have hXi_eq : liftedXi A' Q' d 0 = liftedXi A Q d t := by
    simp only [liftedXi_def, hChat_eq, hAhat_eq]
  have hDelta_eq : liftedDelta A' B' Q' d 0 = liftedDelta A B Q d t := by
    simp only [liftedDelta_def, hChat_eq, hAhat_eq, hBhat_eq]
  have hRt_eq : liftedR A' B' Q' R' d 0 = liftedR A B Q R d t := by
    simp only [liftedR_def, hRhat_eq, hDelta_eq]
  have hQt_eq : liftedQ A' B' Q' R' d 0 = liftedQ A B Q R d t := by
    simp only [liftedQ_def, hXi_eq, hDelta_eq, hRt_eq]
  have hAt_eq : liftedA A' B' Q' R' d 0 = liftedA A B Q R d t := by
    simp only [liftedA_def, hPhi_eq, hGamma_eq, hRt_eq, hXi_eq, hDelta_eq]
  have hBt_eq : liftedB A' B' d 0 = liftedB A B d t := by
    rw [liftedB_def, liftedB_def]; exact hGamma_eq
  -- Show both sides are symmetric
  have hLHS_symm : (liftedRiccatiOp A B Q R d t P).IsSymm := by
    rw [liftedRiccatiOp_def, riccatiOp_def]
    refine Matrix.isSymm_riccatiStep _ _ ?_
      (posDef_liftedR A B Q R hR d t).isHermitian.isSymm hP_symm
    rw [liftedQ_def]
    have h1 : ((liftedXi A Q d t)ᵀ * liftedXi A Q d t).IsSymm := by
      rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isHermitian_conjTranspose_mul_self _
    have h2 : ((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t)ᵀ *
        (liftedR A B Q R d t)⁻¹ * ((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t) =
        ((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t)ᴴ *
        (liftedR A B Q R d t)⁻¹ * ((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have h3 : (((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t)ᵀ *
        (liftedR A B Q R d t)⁻¹ * ((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t)).IsSymm := by
      rw [← Matrix.isHermitian_iff_isSymm, h2]
      exact Matrix.isHermitian_conjTranspose_mul_mul _
        (posDef_liftedR A B Q R hR d t).inv.isHermitian
    simp only [← Matrix.mul_assoc] at h3
    have h4 : (liftedXi A Q d t)ᵀ * liftedDelta A B Q d t =
        ((liftedDelta A B Q d t)ᵀ * liftedXi A Q d t)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [h4]
    exact h1.sub h3
  have hRHS_symm : (riccatiCompose A B Q R a d P).IsSymm :=
    (riccatiCompose_posSemidef A B Q R hQ hR a d hP_psd).isHermitian.isSymm
  have hcomp_shift : ∀ (k b : ℕ),
      riccatiCompose A' B' Q' R' b k P = riccatiCompose A B Q R (a + b) k P := by
    intro k
    induction k with
    | zero => intro b; simp only [riccatiCompose_zero]
    | succ k ih =>
      intro b
      simp only [riccatiCompose_succ, riccatiOp_def, ih (b + 1), Nat.add_assoc]
      rfl
  have hcomp_eq : Matrix.ltvRiccatiValue A' B' Q' R' P d 0 = riccatiCompose A B Q R a d P := by
    simpa [riccatiCompose_def] using hcomp_shift d 0
  -- Compare quadratic forms `ξ ⬝ᵥ M.mulVec ξ` for all `ξ : n → ℝ`
  refine eq_of_isSymm_of_forall_dotProduct_mulVec_eq hLHS_symm hRHS_symm fun ξ ↦ ?_
  -- Dynamic programming value for `Matrix.ltvLqrCost A' B' Q' R' P d ξ u` via `TimeVaryingLQR`
  let u_opt : ℕ → m → ℝ := Matrix.ltvLqrOptimalControl A' B' Q' R' P d ξ
  have hdp_opt_d :
      Matrix.ltvLqrCost A' B' Q' R' P d ξ u_opt =
        ξ ⬝ᵥ (Matrix.ltvRiccatiValue A' B' Q' R' P d 0).mulVec ξ :=
    Matrix.ltvLqrCost_ltvLqrOptimalControl A' B'
      (fun k _ ↦ hQ' k) (fun k _ ↦ hR' k) hP_psd ξ
  have hdp_lower_d : ∀ u : ℕ → m → ℝ,
      ξ ⬝ᵥ (Matrix.ltvRiccatiValue A' B' Q' R' P d 0).mulVec ξ ≤
        Matrix.ltvLqrCost A' B' Q' R' P d ξ u := fun u ↦ by
    rw [← hdp_opt_d]
    exact Matrix.ltvLqrCost_ltvLqrOptimalControl_le A' B'
      (fun k _ ↦ hQ' k) (fun k _ ↦ hR' k) hP_psd ξ u
  -- Bridge via `lqrTimeVaryingFiniteCost_mul_eq_lifted` at `T = 1`
  have hbridge : ∀ u : ℕ → m → ℝ,
      Matrix.ltvLqrCost A' B' Q' R' P d ξ u =
        ξ ⬝ᵥ (liftedQ A B Q R d t).mulVec ξ +
          liftedInputTransform A B Q R d t ξ (liftedInput u d 0) ⬝ᵥ
            (liftedR A B Q R d t).mulVec
              (liftedInputTransform A B Q R d t ξ (liftedInput u d 0)) +
          ((liftedA A B Q R d t).mulVec ξ +
              (liftedB A B d t).mulVec
                (liftedInputTransform A B Q R d t ξ (liftedInput u d 0))) ⬝ᵥ
            P.mulVec ((liftedA A B Q R d t).mulVec ξ +
              (liftedB A B d t).mulVec
                (liftedInputTransform A B Q R d t ξ (liftedInput u d 0))) := by
    intro u
    have h1 := lqrTimeVaryingFiniteCost_mul_eq_lifted A' B' Q' R' hQ' hR' P d 1 ξ u
    dsimp only at h1
    rw [mul_one, Matrix.ltvLqrCost_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Matrix.ltvTrajectory_succ, Matrix.ltvTrajectory_zero] at h1
    have hut : liftedInputTransform A' B' Q' R' d 0
        (liftedState (Matrix.ltvTrajectory A' B' ξ u) d 0) (liftedInput u d 0) =
        liftedInputTransform A B Q R d t ξ (liftedInput u d 0) := by
      simp only [liftedInputTransform_def, liftedState_def, hRt_eq, hDelta_eq, hXi_eq,
        mul_zero, Matrix.ltvTrajectory_zero]
    rw [hut, hQt_eq, hRt_eq, hAt_eq, hBt_eq] at h1
    exact h1
  -- Lower bound: `ξ ⬝ᵥ (liftedRiccatiOp ...).mulVec ξ ≤ ξ ⬝ᵥ (riccatiCompose ...).mulVec ξ`
  have hle1 : ξ ⬝ᵥ (liftedRiccatiOp A B Q R d t P).mulVec ξ ≤
      ξ ⬝ᵥ (riccatiCompose A B Q R a d P).mulVec ξ := by
    have hopt := hbridge u_opt
    rw [hdp_opt_d, hcomp_eq] at hopt
    have hstep1 := Matrix.le_lqr_step_cost (liftedA A B Q R d t) (liftedB A B d t)
      (liftedQ A B Q R d t) (posDef_liftedR A B Q R hR d t) hP_psd ξ
      (liftedInputTransform A B Q R d t ξ (liftedInput u_opt d 0))
    rw [liftedRiccatiOp_def, riccatiOp_def]
    change ξ ⬝ᵥ (Matrix.riccatiStep (liftedA A B Q R d t) (liftedB A B d t)
      (liftedQ A B Q R d t) (liftedR A B Q R d t) P).mulVec ξ ≤ _
    linarith
  -- Upper bound: construct `u_lift` realizing `utilde_0 = -lqrGain ... *ᵥ ξ`
  let utilde_opt : Fin d × m → ℝ :=
    -(Matrix.lqrGain (liftedA A B Q R d t) (liftedB A B d t) (liftedR A B Q R d t) P).mulVec ξ
  let uhat_opt : Fin d × m → ℝ := liftedInputTransformInv A B Q R d t ξ utilde_opt
  let u_lift : ℕ → m → ℝ := fun k i ↦
    if hk : k < d then uhat_opt (⟨k, hk⟩, i) else 0
  have huhat_match : liftedInput u_lift d 0 = uhat_opt := by
    ext ⟨j, i⟩
    simp [liftedInput_def, u_lift, j.isLt]
  have hutilde_match :
      liftedInputTransform A B Q R d t ξ (liftedInput u_lift d 0) = utilde_opt := by
    rw [huhat_match]
    dsimp [uhat_opt]
    rw [liftedInputTransform_def, liftedInputTransformInv_def]
    abel
  have hge1 : ξ ⬝ᵥ (riccatiCompose A B Q R a d P).mulVec ξ ≤
      ξ ⬝ᵥ (liftedRiccatiOp A B Q R d t P).mulVec ξ := by
    have hlow := hdp_lower_d u_lift
    rw [hbridge u_lift, hutilde_match, hcomp_eq] at hlow
    have hcompl := Matrix.lqr_step_completion_of_squares (liftedA A B Q R d t) (liftedB A B d t)
      (liftedQ A B Q R d t) (posDef_liftedR A B Q R hR d t) hP_psd ξ utilde_opt
    have hzero : utilde_opt +
        (Matrix.lqrGain (liftedA A B Q R d t) (liftedB A B d t)
          (liftedR A B Q R d t) P).mulVec ξ = 0 := by
      dsimp [utilde_opt]; exact neg_add_cancel _
    rw [hzero, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hcompl
    rw [liftedRiccatiOp_def, riccatiOp_def]
    change _ ≤ ξ ⬝ᵥ (Matrix.riccatiStep (liftedA A B Q R d t) (liftedB A B d t)
      (liftedQ A B Q R d t) (liftedR A B Q R d t) P).mulVec ξ
    linarith
  exact le_antisymm hle1 hge1

/-- Strict contraction of the $d$-fold backward composition of original Riccati operators
$\mathcal{R}_{dt} \circ \cdots \circ \mathcal{R}_{d(t+1)-1}$ in the Riemannian metric, obtained
by combining lifted strict contraction with composition equivalence. -/
theorem riccatiCompose_strict_contraction [Nonempty n]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hA : IsStateMatrixInvertible A)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    {d : ℕ} (hCtrObs : IsUniformlyControllableObservable A B Q d)
    (t : ℕ) {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (riccatiCompose A B Q R (d * t) d X)
        (riccatiCompose A B Q R (d * t) d Y) ≤
      liftedRiccatiRate A B Q R d t * riemannianDist X Y ∧
        liftedRiccatiRate A B Q R d t < 1 := by
  rw [← liftedRiccatiOp_eq_comp A B Q R hQ hR d t hX,
    ← liftedRiccatiOp_eq_comp A B Q R hQ hR d t hY]
  exact liftedRiccatiOp_strict_contraction A B Q R hA hR hCtrObs t hX hY

end LiftedContractionAndComposition

end Papers.arxiv_2305_06003
