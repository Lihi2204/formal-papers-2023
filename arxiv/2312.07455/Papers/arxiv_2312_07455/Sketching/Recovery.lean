module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Sketching.LinearSystems

/-!
# Gauge-Consistent Moore–Penrose Pseudoinverse Recovery for Sketched Hierarchical Tensors

Formalization of Algorithm 1 and the gauge-invariant exact recovery theorem from Section 2.3 of
Xun Tang and Lexing Ying, *Solving high-dimensional Fokker-Planck equation with functional
hierarchical tensor* (`arXiv:2312.07455v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07455.solveSketchedHTN`:
  Moore–Penrose pseudoinverse core solver reconstructing all cores from candidate bond factors
  `(Ubond, Vbond)` and sketched right-hand sides `(Bleaf, Bint, Broot)`.
* `Papers.arxiv_2312_07455.existsUnique_gauge_of_full_col_rank_mul`,
  `Papers.arxiv_2312_07455.existsUnique_gauge_of_crossSketch_factorization`:
  unique invertible bond-gauge matrix for exact rank-`r` cross-sketch factorizations.
* `Papers.arxiv_2312_07455.solveSketchedHTN_cores_eq_gauge`:
  exact core-by-core gauge transformation formulas for `solveSketchedHTN`.
* `Papers.arxiv_2312_07455.contractTensor_solveSketchedHTN`,
  `Papers.arxiv_2312_07455.evalFHT_solveSketchedHTN`:
  exact coefficient-tensor and functional density recovery theorems.
* `Papers.arxiv_2312_07455.algOneSwappedRootData`,
  `Papers.arxiv_2312_07455.algOneSwap_witness`:
  concrete `L = 1, n = 2` probability-density witness for the transposed leaf/root headers in
  Algorithm 1.

## Source correspondence

* Section 2.3, `\label{alg:1}` (`main.tex` lines 282–293, 319–356):
  `solveSketchedHTN`, `existsUnique_gauge_of_crossSketch_factorization`,
  `solveSketchedHTN_cores_eq_gauge`, `contractTensor_solveSketchedHTN`,
  `evalFHT_solveSketchedHTN`, `algOneSwappedRootData`, `algOneSwap_witness`.

## Formalization Notes

* In `arXiv:2312.07455v1` Algorithm 1 (`main.tex` lines 339–348), the conditional headers
  `if q is leaf node` (lines 339–343, using `(A_a ⊗ A_b) G_q = B_q`) and `elsif q is root node`
  (lines 344–347, using `(A_f) G_q = B_q` with `B_q(j, ζ) = (1/N) ∑_i ψ_j(y_k^{(i)}) s_f(...)`)
  are transposed relative to the main-text derivation (`main.tex` line 292) and lines 328–338 of
  Algorithm 1 (where `(a, b)` and `A_a, A_b` are computed only when `q` is not a leaf, and `f` and
  `A_f` only when `q` is not the root). `solveSketchedHTN` formalizes the un-swapped root and leaf
  linear systems of line 292, and `algOneSwap_witness` demonstrates on `L = 1, n = 2` that the
  literal root formula in line 346 cannot distinguish two normalized rank-1 product densities that
  differ on the second coordinate while `solveSketchedHTN` recovers both identically.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2312_07455

section PseudoinverseRecovery

/-- Pseudoinverse core solver reconstructing a `HierarchicalTensorNetwork` from candidate bond
factorizations `(Ubond, Vbond)` of `Z_{e; eᶜ}` and sketched right-hand sides `(Bleaf, Bint, Broot)`
via Moore–Penrose pseudoinverses `Matrix.pinv`. -/
noncomputable def solveSketchedHTN {L n : ℕ} (hL : 0 < L)
    {r rSketchSub rSketchEnv : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (Ubond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vbond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (Bleaf : (k : Fin (2 ^ L)) →
      Matrix (Fin n)
        (Fin (rSketchEnv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel hL]) k))) ℝ)
    (Bint : (l : Fin (L - 1)) → (k : Fin (2 ^ (l.1 + 1))) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (leftChild k)) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (rightChild k)) →
      Fin (rSketchEnv ⟨l.1, by omega⟩ k) → ℝ)
    (Broot : Matrix (Fin (rSketchSub ⟨0, hL⟩ 0)) (Fin (rSketchSub ⟨0, hL⟩ 1)) ℝ) :
    HierarchicalTensorNetwork L n r where
  hL := hL
  leafCore k i θ :=
    (Bleaf k *
      (Vbond ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
        (finCongr (by rw [Nat.sub_add_cancel hL]) k)).pinv) i θ
  internalCore l k α β θ :=
    ∑ μ : Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (leftChild k)),
    ∑ ν : Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (rightChild k)),
    ∑ ζ : Fin (rSketchEnv ⟨l.1, by omega⟩ k),
      (Ubond ⟨l.1 + 1, by omega⟩ (leftChild k)).pinv α μ *
      (Ubond ⟨l.1 + 1, by omega⟩ (rightChild k)).pinv β ν *
      ((Vbond ⟨l.1, by omega⟩ k)ᵀ).pinv θ ζ *
      Bint l k μ ν ζ
  rootCore α β :=
    ((Ubond ⟨0, hL⟩ 0).pinv * Broot * ((Ubond ⟨0, hL⟩ 1).pinv)ᵀ) α β

/-- Definitional formula for `solveSketchedHTN`. -/
theorem solveSketchedHTN_def {L n : ℕ} (hL : 0 < L)
    {r rSketchSub rSketchEnv : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (Ubond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vbond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (Bleaf : (k : Fin (2 ^ L)) →
      Matrix (Fin n)
        (Fin (rSketchEnv ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel hL]) k))) ℝ)
    (Bint : (l : Fin (L - 1)) → (k : Fin (2 ^ (l.1 + 1))) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (leftChild k)) →
      Fin (rSketchSub ⟨l.1 + 1, by omega⟩ (rightChild k)) →
      Fin (rSketchEnv ⟨l.1, by omega⟩ k) → ℝ)
    (Broot : Matrix (Fin (rSketchSub ⟨0, hL⟩ 0)) (Fin (rSketchSub ⟨0, hL⟩ 1)) ℝ) :
    (solveSketchedHTN hL Ubond Vbond Bleaf Bint Broot).rootCore =
      fun α β ↦ ((Ubond ⟨0, hL⟩ 0).pinv * Broot * ((Ubond ⟨0, hL⟩ 1).pinv)ᵀ) α β := rfl

private lemma pinv_mul_self_of_mulVec_injective {m q : Type*} [Fintype m] [Fintype q]
    [DecidableEq q] {A : Matrix m q ℝ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, (Aᴴ * A).nonsing_inv_mul hdet]

private lemma mulVec_injective_mul_of_isUnit {m q : Type*} [Fintype q]
    [DecidableEq q] {A : Matrix m q ℝ} {P : Matrix q q ℝ}
    (hA : Function.Injective A.mulVec) (hP : IsUnit P) :
    Function.Injective (A * P).mulVec := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  intro x y hxy
  have hPx : P *ᵥ x = P *ᵥ y := hA (by simpa only [Matrix.mulVec_mulVec] using hxy)
  have hx := congrArg (P⁻¹ *ᵥ ·) hPx
  simpa only [Matrix.mulVec_mulVec, P.nonsing_inv_mul hdet, Matrix.one_mulVec] using hx

private lemma pinv_mul_right_of_eq_mul_isUnit {m q : Type*} [Fintype m] [Fintype q]
    [DecidableEq q] {A U : Matrix m q ℝ} {P : Matrix q q ℝ}
    (hA : Function.Injective A.mulVec) (hP : IsUnit P) (hU : U = A * P) :
    U.pinv * A = P⁻¹ := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hU_inj : Function.Injective U.mulVec := hU ▸ mulVec_injective_mul_of_isUnit hA hP
  have hUU : U.pinv * U = 1 := pinv_mul_self_of_mulVec_injective hU_inj
  calc U.pinv * A
      = U.pinv * (A * (P * P⁻¹)) := by rw [P.mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (U.pinv * U) * P⁻¹ := by rw [hU]; simp only [Matrix.mul_assoc]
    _ = P⁻¹ := by rw [hUU, Matrix.one_mul]

/-- Any exact rank-`r₀` factorization `U * V = A * Eᵀ` where `A` and `E` have full column rank
admits a unique invertible gauge matrix `P` such that `U = A * P` and `V = P⁻¹ * Eᵀ`. -/
theorem existsUnique_gauge_of_full_col_rank_mul {m₁ m₂ q : Type*}
    [Finite m₁] [Finite m₂] [Fintype q] [DecidableEq q]
    {A : Matrix m₁ q ℝ} {E : Matrix m₂ q ℝ}
    {U : Matrix m₁ q ℝ} {V : Matrix q m₂ ℝ}
    (hA : Function.Injective A.mulVec) (hE : Function.Injective E.mulVec)
    (hUV : U * V = A * Eᵀ) :
    ∃! P : Matrix q q ℝ, IsUnit P ∧ U = A * P ∧ V = P⁻¹ * Eᵀ := by
  let _ := Fintype.ofFinite m₁
  let _ := Fintype.ofFinite m₂
  have hAA : A.pinv * A = 1 := pinv_mul_self_of_mulVec_injective hA
  have hEE : E.pinv * E = 1 := pinv_mul_self_of_mulVec_injective hE
  have hEEt : Eᵀ * (E.pinv)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hEE, Matrix.transpose_one]
  let P : Matrix q q ℝ := A.pinv * U
  let Q : Matrix q q ℝ := V * (E.pinv)ᵀ
  have hUQ : U * Q = A := by
    calc U * (V * (E.pinv)ᵀ) = (U * V) * (E.pinv)ᵀ := (Matrix.mul_assoc U V _).symm
      _ = A * (Eᵀ * (E.pinv)ᵀ) := by rw [hUV, Matrix.mul_assoc]
      _ = A := by rw [hEEt, Matrix.mul_one]
  have hPV : P * V = Eᵀ := by
    calc (A.pinv * U) * V = A.pinv * (U * V) := Matrix.mul_assoc _ U V
      _ = (A.pinv * A) * Eᵀ := by rw [hUV, ← Matrix.mul_assoc]
      _ = Eᵀ := by rw [hAA, Matrix.one_mul]
  have hPQ : P * Q = 1 := by
    calc P * Q = A.pinv * (U * Q) := Matrix.mul_assoc A.pinv U Q
      _ = A.pinv * A := by rw [hUQ]
      _ = 1 := hAA
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have hUnitP : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hQ_eq : P⁻¹ = Q := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hUnitP
    calc P⁻¹ = P⁻¹ * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = (P⁻¹ * P) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = Q := by rw [P.nonsing_inv_mul hdet, Matrix.one_mul]
  refine ⟨P, ⟨hUnitP, ?_, ?_⟩, ?_⟩
  · calc U = U * (Q * P) := by rw [hQP, Matrix.mul_one]
      _ = (U * Q) * P := (Matrix.mul_assoc U Q P).symm
      _ = A * P := by rw [hUQ]
  · rw [hQ_eq]
    calc V = (Q * P) * V := by rw [hQP, Matrix.one_mul]
      _ = Q * (P * V) := Matrix.mul_assoc Q P V
      _ = Q * Eᵀ := by rw [hPV]
  · rintro P' ⟨_, hUP', _⟩
    calc P' = 1 * P' := (Matrix.one_mul P').symm
      _ = (A.pinv * A) * P' := by rw [hAA]
      _ = A.pinv * (A * P') := Matrix.mul_assoc _ _ _
      _ = P := by rw [← hUP']

/-- Bond-level unique invertible gauge theorem for any exact rank-`r l k` factorization of
`crossSketchMat` under full-column-rank sketched factors. -/
theorem existsUnique_gauge_of_crossSketch_factorization {L n rSketchSub rSketchEnv : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Ssub : Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin rSketchSub) ℝ)
    (Senv : Matrix
      (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchEnv) ℝ)
    (U : Matrix (Fin rSketchSub) (Fin (r l k)) ℝ)
    (V : Matrix (Fin (r l k)) (Fin rSketchEnv) ℝ)
    (hSub : Function.Injective (sketchedSubtreeMat htn l k Ssub).mulVec)
    (hEnv : Function.Injective (sketchedEnvMat htn l k Senv).mulVec)
    (hFac : U * V = crossSketchMat (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor Ssub Senv) :
    ∃! P : Matrix (Fin (r l k)) (Fin (r l k)) ℝ,
      IsUnit P ∧
        U = sketchedSubtreeMat htn l k Ssub * P ∧
        V = P⁻¹ * (sketchedEnvMat htn l k Senv)ᵀ :=
  existsUnique_gauge_of_full_col_rank_mul hSub hEnv
    (hFac.trans (crossSketchMat_contractTensor_eq_mul htn l k Ssub Senv))

/-- Every core produced by `solveSketchedHTN` from exact cross-sketch factorizations
`(Ubond, Vbond)` equals the corresponding core of `htn` transformed by the unique bond gauge
matrices `P l k`. -/
theorem solveSketchedHTN_cores_eq_gauge {L n : ℕ}
    {r rSketchSub rSketchEnv : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (Ssub : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin (rSketchSub l k)) ℝ)
    (Senv : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix
        (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
        (Fin (rSketchEnv l k)) ℝ)
    (Ubond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vbond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (hSub : ∀ l k, Function.Injective (sketchedSubtreeMat htn l k (Ssub l k)).mulVec)
    (hEnv : ∀ l k, Function.Injective (sketchedEnvMat htn l k (Senv l k)).mulVec)
    (hFac : ∀ l k,
      Ubond l k * Vbond l k =
        crossSketchMat (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor (Ssub l k) (Senv l k)) :
    ∃ P : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin (r l k)) (Fin (r l k)) ℝ,
      (∀ l k, IsUnit (P l k) ∧
        Ubond l k = sketchedSubtreeMat htn l k (Ssub l k) * P l k ∧
        Vbond l k = (P l k)⁻¹ * (sketchedEnvMat htn l k (Senv l k))ᵀ) ∧
      let htnRec := solveSketchedHTN htn.hL Ubond Vbond
        (fun k ↦ sketchedLeafRHS htn.hL htn.contractTensor k
          (Senv ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
            (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k)))
        (fun l k ↦ sketchedInternalRHS htn.contractTensor l k
          (Ssub ⟨l.1 + 1, by omega⟩ (leftChild k))
          (Ssub ⟨l.1 + 1, by omega⟩ (rightChild k))
          (Senv ⟨l.1, by omega⟩ k))
        (sketchedRootRHS htn.hL htn.contractTensor (Ssub ⟨0, htn.hL⟩ 0) (Ssub ⟨0, htn.hL⟩ 1))
      (∀ (k : Fin (2 ^ L)) (i : Fin n) (θ : Fin (leafRank htn.hL r k)),
        htnRec.leafCore k i θ =
          (Matrix.of (htn.leafCore k) *
            P ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
              (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k)) i θ) ∧
      (∀ (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
          (α' : Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)))
          (β' : Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)))
          (θ' : Fin (r ⟨l.1, by omega⟩ k)),
        htnRec.internalCore l k α' β' θ' =
          ∑ α : Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)),
          ∑ β : Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)),
          ∑ θ : Fin (r ⟨l.1, by omega⟩ k),
            (P ⟨l.1 + 1, by omega⟩ (leftChild k))⁻¹ α' α *
            (P ⟨l.1 + 1, by omega⟩ (rightChild k))⁻¹ β' β *
            P ⟨l.1, by omega⟩ k θ θ' *
            htn.internalCore l k α β θ) ∧
      (∀ (α' : Fin (r ⟨0, htn.hL⟩ 0)) (β' : Fin (r ⟨0, htn.hL⟩ 1)),
        htnRec.rootCore α' β' =
          ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β') := by
  let P : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin (r l k)) (Fin (r l k)) ℝ :=
    fun l k ↦ (sketchedSubtreeMat htn l k (Ssub l k)).pinv * Ubond l k
  have hP (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      IsUnit (P l k) ∧
        Ubond l k = sketchedSubtreeMat htn l k (Ssub l k) * P l k ∧
        Vbond l k = (P l k)⁻¹ * (sketchedEnvMat htn l k (Senv l k))ᵀ := by
    obtain ⟨P₀, hP₀, _⟩ := existsUnique_gauge_of_crossSketch_factorization htn l k
      (Ssub l k) (Senv l k) (Ubond l k) (Vbond l k) (hSub l k) (hEnv l k) (hFac l k)
    have hP_eq : P l k = P₀ := by
      have hAA := pinv_mul_self_of_mulVec_injective (hSub l k)
      calc P l k = (sketchedSubtreeMat htn l k (Ssub l k)).pinv *
            (sketchedSubtreeMat htn l k (Ssub l k) * P₀) := by rw [← hP₀.2.1]
        _ = ((sketchedSubtreeMat htn l k (Ssub l k)).pinv *
              sketchedSubtreeMat htn l k (Ssub l k)) * P₀ := (Matrix.mul_assoc _ _ _).symm
        _ = P₀ := by rw [hAA, Matrix.one_mul]
    rwa [hP_eq]
  have hUpinv (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      (Ubond l k).pinv * sketchedSubtreeMat htn l k (Ssub l k) = (P l k)⁻¹ :=
    pinv_mul_right_of_eq_mul_isUnit (hSub l k) (hP l k).1 (hP l k).2.1
  have hVtpinv (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      ((Vbond l k)ᵀ).pinv * sketchedEnvMat htn l k (Senv l k) = (P l k)ᵀ := by
    have hdet : IsUnit (P l k).det := (Matrix.isUnit_iff_isUnit_det _).mp (hP l k).1
    have hPinvUnit : IsUnit ((P l k)⁻¹)ᵀ := by
      refine ⟨⟨((P l k)⁻¹)ᵀ, (P l k)ᵀ, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.transpose_mul, (P l k).mul_nonsing_inv hdet, Matrix.transpose_one]
      · rw [← Matrix.transpose_mul, (P l k).nonsing_inv_mul hdet, Matrix.transpose_one]
    have hVt : (Vbond l k)ᵀ = sketchedEnvMat htn l k (Senv l k) * ((P l k)⁻¹)ᵀ := by
      rw [(hP l k).2.2, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hpinv := pinv_mul_right_of_eq_mul_isUnit (hEnv l k) hPinvUnit hVt
    have hinv_inv : (((P l k)⁻¹)ᵀ)⁻¹ = (P l k)ᵀ := by
      have hdet' : IsUnit (((P l k)⁻¹)ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPinvUnit
      calc (((P l k)⁻¹)ᵀ)⁻¹
          = (((P l k)⁻¹)ᵀ)⁻¹ * (((P l k)⁻¹)ᵀ * (P l k)ᵀ) := by
            rw [← Matrix.transpose_mul, (P l k).mul_nonsing_inv hdet, Matrix.transpose_one,
              Matrix.mul_one]
        _ = ((((P l k)⁻¹)ᵀ)⁻¹ * ((P l k)⁻¹)ᵀ) * (P l k)ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = (P l k)ᵀ := by rw [(((P l k)⁻¹)ᵀ).nonsing_inv_mul hdet', Matrix.one_mul]
    exact hpinv.trans hinv_inv
  have hEvpinv (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      (sketchedEnvMat htn l k (Senv l k))ᵀ * (Vbond l k).pinv = P l k := by
    have ht := congrArg Matrix.transpose (hVtpinv l k)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    have hconj : (((Vbond l k)ᵀ).pinv)ᵀ = (Vbond l k).pinv := by
      have hc := congrArg Matrix.transpose (Matrix.pinv_conjTranspose (Vbond l k))
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hc
    rwa [hconj] at ht
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro k i θ
    let l_leaf : Fin L := ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
    have hl_eq : l_leaf.1 + 1 = L := by dsimp [l_leaf]; exact Nat.sub_add_cancel htn.hL
    let k_leaf : Fin (2 ^ (l_leaf.1 + 1)) := finCongr (by rw [hl_eq]) k
    change (sketchedLeafRHS htn.hL htn.contractTensor k (Senv l_leaf k_leaf) *
      (Vbond l_leaf k_leaf).pinv) i θ = _
    have hleaf := sketchedLeafRHS_eq_mul htn k (Senv l_leaf k_leaf)
    have hev := hEvpinv l_leaf k_leaf
    change sketchedLeafRHS htn.hL htn.contractTensor k (Senv l_leaf k_leaf) =
      Matrix.of (htn.leafCore k) * (sketchedEnvMat htn l_leaf k_leaf (Senv l_leaf k_leaf))ᵀ
      at hleaf
    rw [hleaf, Matrix.mul_assoc, hev]
  · intro l k α' β' θ'
    let la : Fin L := ⟨l.1 + 1, by omega⟩
    let lp : Fin L := ⟨l.1, by omega⟩
    let Ua := (Ubond la (leftChild k)).pinv
    let Ub := (Ubond la (rightChild k)).pinv
    let Vf := ((Vbond lp k)ᵀ).pinv
    let Aa := sketchedSubtreeMat htn la (leftChild k) (Ssub la (leftChild k))
    let Ab := sketchedSubtreeMat htn la (rightChild k) (Ssub la (rightChild k))
    let Ef := sketchedEnvMat htn lp k (Senv lp k)
    change ∑ μ, ∑ ν, ∑ ζ, Ua α' μ * Ub β' ν * Vf θ' ζ *
      sketchedInternalRHS htn.contractTensor l k
        (Ssub la (leftChild k)) (Ssub la (rightChild k)) (Senv lp k) μ ν ζ = _
    simp_rw [sketchedInternalRHS_eq_sum, Finset.mul_sum]
    have hstep1 :
        (∑ μ, ∑ ν, ∑ ζ, ∑ α, ∑ β, ∑ θ,
          Ua α' μ * Ub β' ν * Vf θ' ζ *
            (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ)) =
        ∑ α, ∑ β, ∑ θ,
          (∑ μ, Ua α' μ * Aa μ α) * (∑ ν, Ub β' ν * Ab ν β) * (∑ ζ, Vf θ' ζ * Ef ζ θ) *
            htn.internalCore l k α β θ := by
      have hfactor : ∀ α β θ,
          (∑ μ, ∑ ν, ∑ ζ,
            Ua α' μ * Ub β' ν * Vf θ' ζ *
              (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ)) =
          (∑ μ, Ua α' μ * Aa μ α) * (∑ ν, Ub β' ν * Ab ν β) *
            (∑ ζ, Vf θ' ζ * Ef ζ θ) * htn.internalCore l k α β θ := by
        intro α β θ
        calc
          _ = ∑ μ, ∑ ν, ∑ ζ,
                ((Ua α' μ * Aa μ α) * (Ub β' ν * Ab ν β) * (Vf θ' ζ * Ef ζ θ)) *
                  htn.internalCore l k α β θ := by
              refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
                Finset.sum_congr rfl fun ζ _ ↦ by ring
          _ = (∑ μ, ∑ ν, ∑ ζ,
                (Ua α' μ * Aa μ α) * (Ub β' ν * Ab ν β) * (Vf θ' ζ * Ef ζ θ)) *
                htn.internalCore l k α β θ := by
              simp_rw [← Finset.sum_mul]
          _ = (∑ μ, ∑ ν, ((Ua α' μ * Aa μ α) * (Ub β' ν * Ab ν β)) *
                (∑ ζ, Vf θ' ζ * Ef ζ θ)) * htn.internalCore l k α β θ := by
              congr 1
              refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
              rw [← Finset.mul_sum]
          _ = ((∑ μ, ∑ ν, (Ua α' μ * Aa μ α) * (Ub β' ν * Ab ν β)) *
                (∑ ζ, Vf θ' ζ * Ef ζ θ)) * htn.internalCore l k α β θ := by
              congr 1
              simp_rw [← Finset.sum_mul]
          _ = _ := by
              rw [← Finset.sum_mul_sum]
      simp_rw [← hfactor]
      calc
        (∑ μ, ∑ ν, ∑ ζ, ∑ α, ∑ β, ∑ θ,
            Ua α' μ * Ub β' ν * Vf θ' ζ *
              (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ))
          = ∑ μ, ∑ ν, ∑ α, ∑ ζ, ∑ β, ∑ θ,
              Ua α' μ * Ub β' ν * Vf θ' ζ *
                (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ) := by
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
            exact Finset.sum_comm
        _ = ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ ζ, ∑ θ,
              Ua α' μ * Ub β' ν * Vf θ' ζ *
                (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ) := by
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
              Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
        _ = ∑ μ, ∑ ν, ∑ α, ∑ β, ∑ θ, ∑ ζ,
              Ua α' μ * Ub β' ν * Vf θ' ζ *
                (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ) := by
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
              Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
        _ = ∑ μ, ∑ α, ∑ β, ∑ θ, ∑ ν, ∑ ζ,
              Ua α' μ * Ub β' ν * Vf θ' ζ *
                (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ) := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            calc
              (∑ ν, ∑ α, ∑ β, ∑ θ, ∑ ζ, _) = ∑ α, ∑ ν, ∑ β, ∑ θ, ∑ ζ, _ := Finset.sum_comm
              _ = ∑ α, ∑ β, ∑ ν, ∑ θ, ∑ ζ, _ :=
                  Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
              _ = _ :=
                  Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ θ, ∑ μ, ∑ ν, ∑ ζ,
              Ua α' μ * Ub β' ν * Vf θ' ζ *
                (Aa μ α * Ab ν β * Ef ζ θ * htn.internalCore l k α β θ) := by
            calc
              (∑ μ, ∑ α, ∑ β, ∑ θ, ∑ ν, ∑ ζ, _) = ∑ α, ∑ μ, ∑ β, ∑ θ, ∑ ν, ∑ ζ, _ :=
                  Finset.sum_comm
              _ = ∑ α, ∑ β, ∑ μ, ∑ θ, ∑ ν, ∑ ζ, _ :=
                  Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
              _ = _ :=
                  Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
        _ = _ := rfl
    rw [hstep1]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun θ _ ↦ ?_
    have h1 := congrFun (congrFun (hUpinv la (leftChild k)) α') α
    have h2 := congrFun (congrFun (hUpinv la (rightChild k)) β') β
    have h3 := congrFun (congrFun (hVtpinv lp k) θ') θ
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2 h3
    change (∑ μ, Ua α' μ * Aa μ α) * (∑ ν, Ub β' ν * Ab ν β) *
        (∑ ζ, Vf θ' ζ * Ef ζ θ) * htn.internalCore l k α β θ = _
    rw [h1, h2, h3]
  · intro α' β'
    change ((Ubond ⟨0, htn.hL⟩ 0).pinv *
      sketchedRootRHS htn.hL htn.contractTensor (Ssub ⟨0, htn.hL⟩ 0) (Ssub ⟨0, htn.hL⟩ 1) *
      ((Ubond ⟨0, htn.hL⟩ 1).pinv)ᵀ) α' β' = _
    rw [sketchedRootRHS_eq_mul]
    have h0 := hUpinv ⟨0, htn.hL⟩ 0
    have h1 := congrArg Matrix.transpose (hUpinv ⟨0, htn.hL⟩ 1)
    rw [Matrix.transpose_mul] at h1
    calc ((Ubond ⟨0, htn.hL⟩ 0).pinv *
          (sketchedSubtreeMat htn ⟨0, htn.hL⟩ 0 (Ssub ⟨0, htn.hL⟩ 0) *
            Matrix.of htn.rootCore *
            (sketchedSubtreeMat htn ⟨0, htn.hL⟩ 1 (Ssub ⟨0, htn.hL⟩ 1))ᵀ) *
          ((Ubond ⟨0, htn.hL⟩ 1).pinv)ᵀ) α' β'
        = (((Ubond ⟨0, htn.hL⟩ 0).pinv *
            sketchedSubtreeMat htn ⟨0, htn.hL⟩ 0 (Ssub ⟨0, htn.hL⟩ 0)) *
            Matrix.of htn.rootCore *
            ((sketchedSubtreeMat htn ⟨0, htn.hL⟩ 1 (Ssub ⟨0, htn.hL⟩ 1))ᵀ *
              ((Ubond ⟨0, htn.hL⟩ 1).pinv)ᵀ)) α' β' := by
          simp only [Matrix.mul_assoc]
      _ = ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β' := by
          rw [h0, h1]

private lemma sum_swap_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private lemma internal_gauge_cancel_step {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (P : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin (r l k)) (Fin (r l k)) ℝ)
    (hP : ∀ l k, IsUnit (P l k))
    {l : Fin L} (hlt : l.1 + 1 < L) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) (θ' : Fin (r l k)) :
    (∑ α' : Fin (r ⟨l.1 + 1, hlt⟩ (leftChild k)),
      ∑ β' : Fin (r ⟨l.1 + 1, hlt⟩ (rightChild k)),
        (∑ α₀, htn.subtreeVec ⟨l.1 + 1, hlt⟩ (leftChild k) I α₀ *
          P ⟨l.1 + 1, hlt⟩ (leftChild k) α₀ α') *
        (∑ β₀, htn.subtreeVec ⟨l.1 + 1, hlt⟩ (rightChild k) I β₀ *
          P ⟨l.1 + 1, hlt⟩ (rightChild k) β₀ β') *
        ∑ α, ∑ β, ∑ θ,
          (P ⟨l.1 + 1, hlt⟩ (leftChild k))⁻¹ α' α *
          (P ⟨l.1 + 1, hlt⟩ (rightChild k))⁻¹ β' β *
          P l k θ θ' * htn.internalCore ⟨l.1, by omega⟩ k α β θ) =
      ∑ θ : Fin (r l k), htn.subtreeVec l k I θ * P l k θ θ' := by
  let l' : Fin L := ⟨l.1 + 1, hlt⟩
  let l_int : Fin (L - 1) := ⟨l.1, by omega⟩
  let PA := P l' (leftChild k)
  let PB := P l' (rightChild k)
  let uA := htn.subtreeVec l' (leftChild k) I
  let uB := htn.subtreeVec l' (rightChild k) I
  have hPA : PA * PA⁻¹ = 1 := PA.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp (hP l' _))
  have hPB : PB * PB⁻¹ = 1 := PB.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp (hP l' _))
  let R : Fin (r l' (leftChild k)) → Fin (r l' (rightChild k)) → ℝ := fun α β ↦
    ∑ θ, P l k θ θ' * htn.internalCore l_int k α β θ
  have hsum_R (α' : Fin (r l' (leftChild k))) (β' : Fin (r l' (rightChild k))) :
      (∑ α, ∑ β, ∑ θ, PA⁻¹ α' α * PB⁻¹ β' β * P l k θ θ' * htn.internalCore l_int k α β θ) =
        ∑ α, ∑ β, (PA⁻¹ α' α * PB⁻¹ β' β) * R α β := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp [R]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ ↦ by ring
  have hL_vec (α : Fin (r l' (leftChild k))) :
      (∑ α', (∑ α₀, uA α₀ * PA α₀ α') * PA⁻¹ α' α) = uA α := by
    calc (∑ α', (∑ α₀, uA α₀ * PA α₀ α') * PA⁻¹ α' α)
        = ∑ α', ∑ α₀, uA α₀ * (PA α₀ α' * PA⁻¹ α' α) := by
          refine Finset.sum_congr rfl fun α' _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun α₀ _ ↦ mul_assoc _ _ _
      _ = ∑ α₀, uA α₀ * (PA * PA⁻¹) α₀ α := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α₀ _ ↦ by rw [← Finset.mul_sum, Matrix.mul_apply]
      _ = uA α := by simp [hPA, Matrix.one_apply]
  have hR_vec (β : Fin (r l' (rightChild k))) :
      (∑ β', (∑ β₀, uB β₀ * PB β₀ β') * PB⁻¹ β' β) = uB β := by
    calc (∑ β', (∑ β₀, uB β₀ * PB β₀ β') * PB⁻¹ β' β)
        = ∑ β', ∑ β₀, uB β₀ * (PB β₀ β' * PB⁻¹ β' β) := by
          refine Finset.sum_congr rfl fun β' _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun β₀ _ ↦ mul_assoc _ _ _
      _ = ∑ β₀, uB β₀ * (PB * PB⁻¹) β₀ β := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun β₀ _ ↦ by rw [← Finset.mul_sum, Matrix.mul_apply]
      _ = uB β := by simp [hPB, Matrix.one_apply]
  let fL : Fin (r l' (leftChild k)) → Fin (r l' (leftChild k)) → ℝ := fun α' α ↦
    (∑ α₀, uA α₀ * PA α₀ α') * PA⁻¹ α' α
  let fR : Fin (r l' (rightChild k)) → Fin (r l' (rightChild k)) → ℝ := fun β' β ↦
    (∑ β₀, uB β₀ * PB β₀ β') * PB⁻¹ β' β
  calc
    (∑ α', ∑ β', (∑ α₀, uA α₀ * PA α₀ α') * (∑ β₀, uB β₀ * PB β₀ β') *
        ∑ α, ∑ β, ∑ θ, PA⁻¹ α' α * PB⁻¹ β' β * P l k θ θ' * htn.internalCore l_int k α β θ)
      = ∑ α', ∑ β', ∑ α, ∑ β, fL α' α * fR β' β * R α β := by
        refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [hsum_R α' β', Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by dsimp [fL, fR]; ring
    _ = ∑ α, ∑ α', ∑ β', ∑ β, fL α' α * fR β' β * R α β := by
        rw [sum_swap_three]
    _ = ∑ α, ∑ β, (∑ α', fL α' α) * (∑ β', fR β' β) * R α β := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        calc
          (∑ α', ∑ β', ∑ β, fL α' α * fR β' β * R α β)
            = ∑ α', ∑ β, ∑ β', fL α' α * fR β' β * R α β :=
              Finset.sum_congr rfl fun α' _ ↦ Finset.sum_comm
          _ = ∑ β, ∑ α', ∑ β', fL α' α * fR β' β * R α β := Finset.sum_comm
          _ = ∑ β, ∑ α', (fL α' α * ∑ β', fR β' β) * R α β := by
              refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
              rw [← Finset.sum_mul]
              congr 1
              rw [← Finset.mul_sum]
          _ = _ := by
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = ∑ α, ∑ β, uA α * uB β * R α β := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hL_vec α, hR_vec β]
    _ = ∑ θ, (∑ α, ∑ β, uA α * uB β * htn.internalCore l_int k α β θ) * P l k θ θ' := by
        have hstep : (∑ α, ∑ β, uA α * uB β * R α β) =
            ∑ α, ∑ β, ∑ θ, uA α * uB β * htn.internalCore l_int k α β θ * P l k θ θ' := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          dsimp [R]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun θ _ ↦ by ring
        rw [hstep, sum_swap_three]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        simp_rw [Finset.sum_mul]
    _ = ∑ θ, htn.subtreeVec l k I θ * P l k θ θ' := by
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [htn.subtreeVec_step hlt k I θ]

/-- **Gauge-Invariant Exact Recovery Theorem (Coefficient Tensor)**: for any hierarchical tensor
network `htn`, if the sketched subtree and environment factor matrices have full column rank on
every non-root bond and `(Ubond l k, Vbond l k)` is any exact rank-`r l k` factorization of the
cross-sketch matrix `Z_{e; eᶜ}`, all bond gauge matrices cancel identically across the binary tree
and `solveSketchedHTN` recovers `htn.contractTensor` exactly. -/
theorem contractTensor_solveSketchedHTN {L n : ℕ}
    {r rSketchSub rSketchEnv : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (Ssub : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin (rSketchSub l k)) ℝ)
    (Senv : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix
        (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
        (Fin (rSketchEnv l k)) ℝ)
    (Ubond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vbond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (hSub : ∀ l k, Function.Injective (sketchedSubtreeMat htn l k (Ssub l k)).mulVec)
    (hEnv : ∀ l k, Function.Injective (sketchedEnvMat htn l k (Senv l k)).mulVec)
    (hFac : ∀ l k,
      Ubond l k * Vbond l k =
        crossSketchMat (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor (Ssub l k) (Senv l k)) :
    (solveSketchedHTN htn.hL Ubond Vbond
      (fun k ↦ sketchedLeafRHS htn.hL htn.contractTensor k
        (Senv ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k)))
      (fun l k ↦ sketchedInternalRHS htn.contractTensor l k
        (Ssub ⟨l.1 + 1, by omega⟩ (leftChild k))
        (Ssub ⟨l.1 + 1, by omega⟩ (rightChild k))
        (Senv ⟨l.1, by omega⟩ k))
      (sketchedRootRHS htn.hL htn.contractTensor
        (Ssub ⟨0, htn.hL⟩ 0) (Ssub ⟨0, htn.hL⟩ 1))).contractTensor =
      htn.contractTensor := by
  obtain ⟨P, hP, hLeaf, hInt, hRoot⟩ :=
    solveSketchedHTN_cores_eq_gauge htn Ssub Senv Ubond Vbond hSub hEnv hFac
  let htnRec := solveSketchedHTN htn.hL Ubond Vbond
    (fun k ↦ sketchedLeafRHS htn.hL htn.contractTensor k
      (Senv ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
        (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k)))
    (fun l k ↦ sketchedInternalRHS htn.contractTensor l k
      (Ssub ⟨l.1 + 1, by omega⟩ (leftChild k))
      (Ssub ⟨l.1 + 1, by omega⟩ (rightChild k))
      (Senv ⟨l.1, by omega⟩ k))
    (sketchedRootRHS htn.hL htn.contractTensor (Ssub ⟨0, htn.hL⟩ 0) (Ssub ⟨0, htn.hL⟩ 1))
  have hSubtree :
      ∀ (m : ℕ) (l : Fin L), L - 1 - l.1 = m →
        ∀ (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n) (θ' : Fin (r l k)),
          htnRec.subtreeVec l k I θ' =
            ∑ θ : Fin (r l k), htn.subtreeVec l k I θ * P l k θ θ' := by
    intro m
    induction m with
    | zero =>
      intro l hm k I θ'
      have hl_eq : l = ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ :=
        Fin.ext (by have := l.2; have := htn.hL; dsimp; omega)
      subst hl_eq
      let l_leaf : Fin L := ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
      have hl1 : l_leaf.1 + 1 = L := by dsimp [l_leaf]; exact Nat.sub_add_cancel htn.hL
      let k' : Fin (2 ^ L) := finCongr (congrArg (2 ^ ·) hl1) k
      have hk_eq : k = finCongr (congrArg (2 ^ ·) hl1).symm k' := by ext; simp [k']
      let eR : Fin (r l_leaf k) ≃ Fin (leafRank htn.hL r k') :=
        finCongr (rank_congr r rfl (by simp [k']))
      have hrec_cast : htnRec.subtreeVec l_leaf k I θ' =
          htnRec.subtreeVec l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k') I (eR θ') := by
        cases hk_eq; rfl
      have hcast := hLeaf k' (I k') (eR θ')
      change htnRec.leafCore k' (I k') (eR θ') =
        (Matrix.of (htn.leafCore k') *
          P l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k')) (I k') (eR θ') at hcast
      rw [hrec_cast, htnRec.subtreeVec_leaf k' I (eR θ'), hcast, Matrix.mul_apply]
      rw [← Equiv.sum_comp eR]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      have hsub_cast : htn.subtreeVec l_leaf k I θ =
          htn.subtreeVec l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k') I (eR θ) := by
        cases hk_eq; rfl
      have hP_cast :
          P l_leaf (finCongr (congrArg (2 ^ ·) hl1).symm k') (eR θ) (eR θ') =
            P l_leaf k θ θ' := by
        cases hk_eq; rfl
      rw [Matrix.of_apply, ← htn.subtreeVec_leaf k' I (eR θ), ← hsub_cast, hP_cast]
    | succ m ih =>
      intro l hm k I θ'
      have hlt : l.1 + 1 < L := by have := l.2; omega
      let l' : Fin L := ⟨l.1 + 1, hlt⟩
      let l_int : Fin (L - 1) := ⟨l.1, by omega⟩
      rw [htnRec.subtreeVec_step hlt k I θ']
      have ihL : ∀ α', htnRec.subtreeVec l' (leftChild k) I α' =
          ∑ α₀, htn.subtreeVec l' (leftChild k) I α₀ * P l' (leftChild k) α₀ α' :=
        ih l' (by dsimp [l']; omega) (leftChild k) I
      have ihR : ∀ β', htnRec.subtreeVec l' (rightChild k) I β' =
          ∑ β₀, htn.subtreeVec l' (rightChild k) I β₀ * P l' (rightChild k) β₀ β' :=
        ih l' (by dsimp [l']; omega) (rightChild k) I
      have hInt_eq : ∀ α' β', htnRec.internalCore l_int k α' β' θ' =
          ∑ α, ∑ β, ∑ θ,
            (P ⟨l_int.1 + 1, by omega⟩ (leftChild k))⁻¹ α' α *
            (P ⟨l_int.1 + 1, by omega⟩ (rightChild k))⁻¹ β' β *
            P ⟨l_int.1, by omega⟩ k θ θ' * htn.internalCore l_int k α β θ :=
        fun α' β' ↦ hInt l_int k α' β' θ'
      have hsum_step :
          (∑ α', ∑ β',
            htnRec.subtreeVec l' (leftChild k) I α' *
            htnRec.subtreeVec l' (rightChild k) I β' *
            htnRec.internalCore l_int k α' β' θ') =
          ∑ α', ∑ β',
            (∑ α₀, htn.subtreeVec l' (leftChild k) I α₀ * P l' (leftChild k) α₀ α') *
            (∑ β₀, htn.subtreeVec l' (rightChild k) I β₀ * P l' (rightChild k) β₀ β') *
            ∑ α, ∑ β, ∑ θ,
              (P l' (leftChild k))⁻¹ α' α * (P l' (rightChild k))⁻¹ β' β *
              P l k θ θ' * htn.internalCore l_int k α β θ := by
        refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [ihL α', ihR β', hInt_eq α' β']
      rw [hsum_step]
      exact internal_gauge_cancel_step htn P (fun l k ↦ (hP l k).1) hlt k I θ'
  ext I
  rw [htnRec.contractTensor_def, htn.contractTensor_def]
  have hP0 : P ⟨0, htn.hL⟩ 0 * (P ⟨0, htn.hL⟩ 0)⁻¹ = 1 :=
    (P ⟨0, htn.hL⟩ 0).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp (hP ⟨0, htn.hL⟩ 0).1)
  have hP1 : P ⟨0, htn.hL⟩ 1 * (P ⟨0, htn.hL⟩ 1)⁻¹ = 1 :=
    (P ⟨0, htn.hL⟩ 1).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp (hP ⟨0, htn.hL⟩ 1).1)
  have hSub0 : ∀ α', htnRec.subtreeVec ⟨0, htn.hL⟩ 0 I α' =
      ∑ α, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * P ⟨0, htn.hL⟩ 0 α α' :=
    fun α' ↦ hSubtree (L - 1) ⟨0, htn.hL⟩ rfl 0 I α'
  have hSub1 : ∀ β', htnRec.subtreeVec ⟨0, htn.hL⟩ 1 I β' =
      ∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * P ⟨0, htn.hL⟩ 1 β β' :=
    fun β' ↦ hSubtree (L - 1) ⟨0, htn.hL⟩ rfl 1 I β'
  have hRoot_eq : ∀ α' β', htnRec.rootCore α' β' =
      ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β' := hRoot
  simp_rw [hSub0, hSub1, hRoot_eq]
  let u₀ : Matrix Unit (Fin (r ⟨0, htn.hL⟩ 0)) ℝ :=
    Matrix.of fun _ α ↦ htn.subtreeVec ⟨0, htn.hL⟩ 0 I α
  let u₁ : Matrix Unit (Fin (r ⟨0, htn.hL⟩ 1)) ℝ :=
    Matrix.of fun _ β ↦ htn.subtreeVec ⟨0, htn.hL⟩ 1 I β
  have hlhs :
      (∑ α', ∑ β',
        (∑ α, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * P ⟨0, htn.hL⟩ 0 α α') *
        (∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * P ⟨0, htn.hL⟩ 1 β β') *
        ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β') =
      ((u₀ * P ⟨0, htn.hL⟩ 0) *
        ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) *
        (u₁ * P ⟨0, htn.hL⟩ 1)ᵀ) () () := by
    calc
      (∑ α', ∑ β',
          (∑ α, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * P ⟨0, htn.hL⟩ 0 α α') *
          (∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * P ⟨0, htn.hL⟩ 1 β β') *
          ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β')
        = ∑ β', ∑ α',
            (∑ α, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * P ⟨0, htn.hL⟩ 0 α α') *
            ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β' *
            (∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * P ⟨0, htn.hL⟩ 1 β β') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun α' _ ↦ by ring
      _ = ∑ β',
            (∑ α', (∑ α, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * P ⟨0, htn.hL⟩ 0 α α') *
              ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) α' β') *
            (∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 1 I β * P ⟨0, htn.hL⟩ 1 β β') := by
          refine Finset.sum_congr rfl fun β' _ ↦ ?_
          rw [← Finset.sum_mul]
      _ = _ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, u₀, u₁, Matrix.of_apply]
  have hrhs :
      (∑ α, ∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * htn.subtreeVec ⟨0, htn.hL⟩ 1 I β *
        htn.rootCore α β) =
      (u₀ * Matrix.of htn.rootCore * u₁ᵀ) () () := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, u₀, u₁, Matrix.of_apply]
    calc
      (∑ α, ∑ β, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * htn.subtreeVec ⟨0, htn.hL⟩ 1 I β *
          htn.rootCore α β)
        = ∑ β, ∑ α, htn.subtreeVec ⟨0, htn.hL⟩ 0 I α * htn.rootCore α β *
            htn.subtreeVec ⟨0, htn.hL⟩ 1 I β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [← Finset.sum_mul]
  rw [hlhs, hrhs]
  have hmat :
      (u₀ * P ⟨0, htn.hL⟩ 0) *
        ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) *
        (u₁ * P ⟨0, htn.hL⟩ 1)ᵀ =
      u₀ * Matrix.of htn.rootCore * u₁ᵀ := by
    rw [Matrix.transpose_mul]
    calc
      (u₀ * P ⟨0, htn.hL⟩ 0) *
          ((P ⟨0, htn.hL⟩ 0)⁻¹ * Matrix.of htn.rootCore * ((P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ) *
          ((P ⟨0, htn.hL⟩ 1)ᵀ * u₁ᵀ)
        = u₀ * (P ⟨0, htn.hL⟩ 0 * (P ⟨0, htn.hL⟩ 0)⁻¹) * Matrix.of htn.rootCore *
            (((P ⟨0, htn.hL⟩ 1) * (P ⟨0, htn.hL⟩ 1)⁻¹)ᵀ * u₁ᵀ) := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = u₀ * Matrix.of htn.rootCore * u₁ᵀ := by
          rw [hP0, hP1, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul]
  rw [hmat]

/-- **Gauge-Invariant Exact Recovery Theorem (Functional Density)**: under full-column-rank
sketched factors and exact bond factorizations, `solveSketchedHTN` recovers the functional
hierarchical tensor `htn.evalFHT ψ` identically for every univariate basis `ψ`. -/
theorem evalFHT_solveSketchedHTN {L n : ℕ}
    {r rSketchSub rSketchEnv : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (ψ : Fin n → ℝ → ℝ) (htn : HierarchicalTensorNetwork L n r)
    (Ssub : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin (rSketchSub l k)) ℝ)
    (Senv : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix
        (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
        (Fin (rSketchEnv l k)) ℝ)
    (Ubond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (rSketchSub l k)) (Fin (r l k)) ℝ)
    (Vbond : (l : Fin L) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (Fin (r l k)) (Fin (rSketchEnv l k)) ℝ)
    (hSub : ∀ l k, Function.Injective (sketchedSubtreeMat htn l k (Ssub l k)).mulVec)
    (hEnv : ∀ l k, Function.Injective (sketchedEnvMat htn l k (Senv l k)).mulVec)
    (hFac : ∀ l k,
      Ubond l k * Vbond l k =
        crossSketchMat (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor (Ssub l k) (Senv l k)) :
    (solveSketchedHTN htn.hL Ubond Vbond
      (fun k ↦ sketchedLeafRHS htn.hL htn.contractTensor k
        (Senv ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k)))
      (fun l k ↦ sketchedInternalRHS htn.contractTensor l k
        (Ssub ⟨l.1 + 1, by omega⟩ (leftChild k))
        (Ssub ⟨l.1 + 1, by omega⟩ (rightChild k))
        (Senv ⟨l.1, by omega⟩ k))
      (sketchedRootRHS htn.hL htn.contractTensor
        (Ssub ⟨0, htn.hL⟩ 0) (Ssub ⟨0, htn.hL⟩ 1))).evalFHT ψ =
      htn.evalFHT ψ := by
  ext x
  rw [HierarchicalTensorNetwork.evalFHT_def, HierarchicalTensorNetwork.evalFHT_def,
    contractTensor_solveSketchedHTN htn Ssub Senv Ubond Vbond hSub hEnv hFac]

section Algorithm1Witness

/-- Canonical rank-1 depth-1 (`L = 1`, `n = 2`) product-density hierarchical tensor network
with `leafCore 0 = ![c₀, c₁]`, `leafCore 1 = ![d₀, d₁]`, and `rootCore = !![1]`. -/
def algOneProductHTN (c₀ c₁ d₀ d₁ : ℝ) :
    HierarchicalTensorNetwork 1 2 (fun _ _ ↦ 1) where
  hL := Nat.one_pos
  leafCore k i _ := if k = 0 then if i = 0 then c₀ else c₁ else if i = 0 then d₀ else d₁
  internalCore l := Fin.elim0 (α := _) l
  rootCore _ _ := 1

/-- Two distinct normalized rank-1 product densities on `L = 1, n = 2` sharing identical first
coordinate `leafCore 0 = ![1, 0]` (`ψ₀(x) = 1`, `ψ₁(x) = x`) while differing on coordinate 1
(`![1, 0]` vs `![0, 1]`), together with invertible rank-1 bond sketches. -/
noncomputable def algOneSwappedRootData :
    HierarchicalTensorNetwork 1 2 (fun _ _ ↦ 1) ×
      HierarchicalTensorNetwork 1 2 (fun _ _ ↦ 1) :=
  (algOneProductHTN 1 0 1 0, algOneProductHTN 1 0 0 1)

private lemma injective_oneByOne_mulVec {m : Type*} {A : Matrix m (Fin 1) ℝ}
    (i₀ : m) (hi₀ : A i₀ 0 ≠ 0) : Function.Injective A.mulVec := by
  intro x y hxy
  ext j
  fin_cases j
  have hrow := congrFun hxy i₀
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hrow
  exact mul_left_cancel₀ hi₀ hrow

private lemma sum_finTwo_map_eq {α : Type*} [Fintype α] (e : α ≃ Fin 2)
    (c₀ c₁ : ℝ) :
    (∑ a : α, if e a = 0 then c₀ else c₁) = c₀ + c₁ := by
  rw [← Equiv.sum_comp e.symm]
  simp [Fin.sum_univ_two]

private lemma algOneProductHTN_contractTensor (c₀ c₁ d₀ d₁ : ℝ) (I : Fin 2 → Fin 2) :
    (algOneProductHTN c₀ c₁ d₀ d₁).contractTensor I =
      (if I 0 = 0 then c₀ else c₁) * (if I 1 = 0 then d₀ else d₁) := by
  rw [HierarchicalTensorNetwork.contractTensor_def, Fin.sum_univ_one, Fin.sum_univ_one]
  have h0 : (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec ⟨0, Nat.one_pos⟩ 0 I 0 =
      if I 0 = 0 then c₀ else c₁ := by
    change (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec ⟨0, Nat.one_pos⟩ (finCongr rfl 0) I 0 = _
    exact (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec_leaf 0 I 0
  have h1 : (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec ⟨0, Nat.one_pos⟩ 1 I 0 =
      if I 1 = 0 then d₀ else d₁ := by
    change (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec ⟨0, Nat.one_pos⟩ (finCongr rfl 1) I 0 = _
    exact (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec_leaf 1 I 0
  change (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec ⟨0, Nat.one_pos⟩ 0 I 0 *
      (algOneProductHTN c₀ c₁ d₀ d₁).subtreeVec ⟨0, Nat.one_pos⟩ 1 I 0 *
      (algOneProductHTN c₀ c₁ d₀ d₁).rootCore 0 0 = _
  rw [h0, h1]
  simp [algOneProductHTN]

private lemma algOneProductHTN_sketchedSubtree_inj (c₀ c₁ d₀ d₁ : ℝ)
    (hc : c₀ + c₁ ≠ 0) (hd : d₀ + d₁ ≠ 0) :
    let p := algOneProductHTN c₀ c₁ d₀ d₁
    let Ssub : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) →
        Matrix (dyadicBlock 1 (l.1 + 1) l.2 k → Fin 2) (Fin 1) ℝ :=
      fun _ _ _ _ ↦ 1
    ∀ l k, Function.Injective (sketchedSubtreeMat p l k (Ssub l k)).mulVec := by
  intro p Ssub l k
  fin_cases l; fin_cases k
  · refine injective_oneByOne_mulVec 0 ?_
    have hblk : dyadicBlock 1 1 Nat.one_pos 0 = {0} := by
      ext j; rw [mem_dyadicBlock_iff_div]; fin_cases j <;> decide
    have h0mem : (0 : Fin 2) ∈ dyadicBlock 1 1 Nat.one_pos 0 := by rw [hblk]; simp
    let e : (dyadicBlock 1 1 Nat.one_pos 0 → Fin 2) ≃ Fin 2 :=
      { toFun := fun u ↦ u ⟨0, h0mem⟩
        invFun := fun a _ ↦ a
        left_inv := fun u ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj0 : j = 0 := Finset.mem_singleton.mp (hblk ▸ hj)
          subst hj0; rfl
        right_inv := fun _ ↦ rfl }
    have hval (u : dyadicBlock 1 1 Nat.one_pos 0 → Fin 2) :
        subtreeFactorMat p ⟨0, Nat.one_pos⟩ 0 u 0 = if e u = 0 then c₀ else c₁ := by
      have hsub := subtreeFactorMat_subvec p ⟨0, Nat.one_pos⟩ 0
        (glueSubvec (dyadicBlock 1 1 Nat.one_pos 0) u (fun _ ↦ 0)) 0
      rw [subvec_glueSubvec] at hsub
      rw [hsub]
      change p.subtreeVec ⟨0, Nat.one_pos⟩ (finCongr rfl 0) _ 0 = _
      rw [p.subtreeVec_leaf 0 _ 0]
      simp [p, algOneProductHTN, e]
    change sketchedSubtreeMat p ⟨0, Nat.one_pos⟩ 0 (Ssub ⟨0, Nat.one_pos⟩ 0) 0 0 ≠ 0
    rw [sketchedSubtreeMat_apply]
    simp only [Ssub, one_mul]
    simp_rw [hval]
    rwa [sum_finTwo_map_eq e c₀ c₁]
  · refine injective_oneByOne_mulVec 0 ?_
    have hblk : dyadicBlock 1 1 Nat.one_pos 1 = {1} := by
      ext j; rw [mem_dyadicBlock_iff_div]; fin_cases j <;> decide
    have h1mem : (1 : Fin 2) ∈ dyadicBlock 1 1 Nat.one_pos 1 := by rw [hblk]; simp
    let e : (dyadicBlock 1 1 Nat.one_pos 1 → Fin 2) ≃ Fin 2 :=
      { toFun := fun u ↦ u ⟨1, h1mem⟩
        invFun := fun a _ ↦ a
        left_inv := fun u ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj1 : j = 1 := Finset.mem_singleton.mp (hblk ▸ hj)
          subst hj1; rfl
        right_inv := fun _ ↦ rfl }
    have hval (u : dyadicBlock 1 1 Nat.one_pos 1 → Fin 2) :
        subtreeFactorMat p ⟨0, Nat.one_pos⟩ 1 u 0 = if e u = 0 then d₀ else d₁ := by
      have hsub := subtreeFactorMat_subvec p ⟨0, Nat.one_pos⟩ 1
        (glueSubvec (dyadicBlock 1 1 Nat.one_pos 1) u (fun _ ↦ 0)) 0
      rw [subvec_glueSubvec] at hsub
      rw [hsub]
      change p.subtreeVec ⟨0, Nat.one_pos⟩ (finCongr rfl 1) _ 0 = _
      rw [p.subtreeVec_leaf 1 _ 0]
      simp [p, algOneProductHTN, e]
    change sketchedSubtreeMat p ⟨0, Nat.one_pos⟩ 1 (Ssub ⟨0, Nat.one_pos⟩ 1) 0 0 ≠ 0
    rw [sketchedSubtreeMat_apply]
    simp only [Ssub, one_mul]
    simp_rw [hval]
    rwa [sum_finTwo_map_eq e d₀ d₁]

private lemma algOneProductHTN_envFactor_zero (c₀ c₁ d₀ d₁ : ℝ)
    (v : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2)
    (h1mem : (1 : Fin 2) ∈ ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2))) :
    envFactorMat (algOneProductHTN c₀ c₁ d₀ d₁) ⟨0, Nat.one_pos⟩ 0 0 v =
      if v ⟨1, h1mem⟩ = 0 then d₀ else d₁ := by
  let p := algOneProductHTN c₀ c₁ d₀ d₁
  have henv := envFactorMat_subvec p ⟨0, Nat.one_pos⟩ 0
    (glueSubvec (dyadicBlock 1 1 Nat.one_pos 0) (fun _ ↦ 0) v) 0
  rw [subvec_compl_glueSubvec] at henv
  rw [henv, p.envVec_zero_left, Fin.sum_univ_one]
  have hsub1 : p.subtreeVec ⟨0, Nat.one_pos⟩ 1
      (glueSubvec (dyadicBlock 1 1 Nat.one_pos 0) (fun _ ↦ 0) v) 0 =
      if v ⟨1, h1mem⟩ = 0 then d₀ else d₁ := by
    change p.subtreeVec ⟨0, Nat.one_pos⟩ (finCongr rfl 1) _ 0 = _
    rw [p.subtreeVec_leaf 1 _ 0]
    simp [p, algOneProductHTN]
  rw [hsub1]
  simp [p, algOneProductHTN]

private lemma algOneProductHTN_envFactor_one (c₀ c₁ d₀ d₁ : ℝ)
    (v : ((dyadicBlock 1 1 Nat.one_pos 1)ᶜ : Finset (Fin 2)) → Fin 2)
    (h0mem : (0 : Fin 2) ∈ ((dyadicBlock 1 1 Nat.one_pos 1)ᶜ : Finset (Fin 2))) :
    envFactorMat (algOneProductHTN c₀ c₁ d₀ d₁) ⟨0, Nat.one_pos⟩ 1 0 v =
      if v ⟨0, h0mem⟩ = 0 then c₀ else c₁ := by
  let p := algOneProductHTN c₀ c₁ d₀ d₁
  have henv := envFactorMat_subvec p ⟨0, Nat.one_pos⟩ 1
    (glueSubvec (dyadicBlock 1 1 Nat.one_pos 1) (fun _ ↦ 0) v) 0
  rw [subvec_compl_glueSubvec] at henv
  rw [henv, p.envVec_zero_right, Fin.sum_univ_one]
  have hsub0 : p.subtreeVec ⟨0, Nat.one_pos⟩ 0
      (glueSubvec (dyadicBlock 1 1 Nat.one_pos 1) (fun _ ↦ 0) v) 0 =
      if v ⟨0, h0mem⟩ = 0 then c₀ else c₁ := by
    change p.subtreeVec ⟨0, Nat.one_pos⟩ (finCongr rfl 0) _ 0 = _
    rw [p.subtreeVec_leaf 0 _ 0]
    simp [p, algOneProductHTN]
  rw [hsub0]
  simp [p, algOneProductHTN]

private lemma algOneProductHTN_sketchedEnv_inj (c₀ c₁ d₀ d₁ : ℝ)
    (hc : c₀ + c₁ ≠ 0) (hd : d₀ + d₁ ≠ 0) :
    let p := algOneProductHTN c₀ c₁ d₀ d₁
    let Senv : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) →
        Matrix (((dyadicBlock 1 (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ 1))) → Fin 2)
          (Fin 1) ℝ :=
      fun _ _ _ _ ↦ 1
    ∀ l k, Function.Injective (sketchedEnvMat p l k (Senv l k)).mulVec := by
  intro p Senv l k
  fin_cases l; fin_cases k
  · refine injective_oneByOne_mulVec 0 ?_
    have hblk : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) = {1} := by
      ext j; simp only [Finset.mem_compl, Finset.mem_singleton]
      fin_cases j <;> decide
    have h1mem : (1 : Fin 2) ∈ ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) := by
      rw [hblk]; simp
    let e : (((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2) ≃ Fin 2 :=
      { toFun := fun v ↦ v ⟨1, h1mem⟩
        invFun := fun a _ ↦ a
        left_inv := fun v ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj1 : j = 1 := Finset.mem_singleton.mp (hblk ▸ hj)
          subst hj1; rfl
        right_inv := fun _ ↦ rfl }
    change sketchedEnvMat p ⟨0, Nat.one_pos⟩ 0 (Senv ⟨0, Nat.one_pos⟩ 0) 0 0 ≠ 0
    rw [sketchedEnvMat_apply]
    simp only [Senv, one_mul]
    have hsum :
        (∑ v : ((dyadicBlock 1 (0 + 1) Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
          envFactorMat p ⟨0, Nat.one_pos⟩ 0 0 v) =
        ∑ v : ((dyadicBlock 1 (0 + 1) Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
          if v ⟨1, h1mem⟩ = 0 then d₀ else d₁ := by
      refine Finset.sum_congr rfl fun v _ ↦ algOneProductHTN_envFactor_zero c₀ c₁ d₀ d₁ v h1mem
    change (∑ v : ((dyadicBlock 1 (0 + 1) Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
      envFactorMat p ⟨0, Nat.one_pos⟩ 0 0 v) ≠ 0
    rw [hsum]
    change (∑ v, if e v = 0 then d₀ else d₁) ≠ 0
    rwa [sum_finTwo_map_eq e d₀ d₁]
  · refine injective_oneByOne_mulVec 0 ?_
    have hblk : ((dyadicBlock 1 1 Nat.one_pos 1)ᶜ : Finset (Fin 2)) = {0} := by
      ext j; simp only [Finset.mem_compl, Finset.mem_singleton]
      fin_cases j <;> decide
    have h0mem : (0 : Fin 2) ∈ ((dyadicBlock 1 1 Nat.one_pos 1)ᶜ : Finset (Fin 2)) := by
      rw [hblk]; simp
    let e : (((dyadicBlock 1 1 Nat.one_pos 1)ᶜ : Finset (Fin 2)) → Fin 2) ≃ Fin 2 :=
      { toFun := fun v ↦ v ⟨0, h0mem⟩
        invFun := fun a _ ↦ a
        left_inv := fun v ↦ funext fun ⟨j, hj⟩ ↦ by
          have hj0 : j = 0 := Finset.mem_singleton.mp (hblk ▸ hj)
          subst hj0; rfl
        right_inv := fun _ ↦ rfl }
    change sketchedEnvMat p ⟨0, Nat.one_pos⟩ 1 (Senv ⟨0, Nat.one_pos⟩ 1) 0 0 ≠ 0
    rw [sketchedEnvMat_apply]
    simp only [Senv, one_mul]
    have hsum :
        (∑ v : ((dyadicBlock 1 (0 + 1) Nat.one_pos 1)ᶜ : Finset (Fin 2)) → Fin 2,
          envFactorMat p ⟨0, Nat.one_pos⟩ 1 0 v) =
        ∑ v : ((dyadicBlock 1 (0 + 1) Nat.one_pos 1)ᶜ : Finset (Fin 2)) → Fin 2,
          if v ⟨0, h0mem⟩ = 0 then c₀ else c₁ := by
      refine Finset.sum_congr rfl fun v _ ↦ algOneProductHTN_envFactor_one c₀ c₁ d₀ d₁ v h0mem
    change (∑ v : ((dyadicBlock 1 (0 + 1) Nat.one_pos 1)ᶜ : Finset (Fin 2)) → Fin 2,
      envFactorMat p ⟨0, Nat.one_pos⟩ 1 0 v) ≠ 0
    rw [hsum]
    change (∑ v, if e v = 0 then c₀ else c₁) ≠ 0
    rwa [sum_finTwo_map_eq e c₀ c₁]

/-- Concrete non-vacuity and Algorithm 1 erratum witness: on `L = 1, n = 2`, the two normalized
rank-1 product densities `(p₁, p₂) = algOneSwappedRootData` satisfy every hypothesis of
`contractTensor_solveSketchedHTN` (full column rank sketched subtree and environment matrices,
exact rank-1 cross-sketch factorizations `U * V = Z_{e; eᶜ}`), `solveSketchedHTN` recovers both
distinct densities identically, whereas the literal transposed root RHS formula
`B_root^{lit}(j, ζ) = ⟨p, (x_0 ↦ ψ_j(x_0)) · s_{e_0}(x_0)⟩` in Algorithm 1 line 346 assigns
the exact same matrix to both `p₁` and `p₂` and cannot distinguish `p₁` from `p₂`. -/
theorem algOneSwap_witness :
    let p₁ := algOneSwappedRootData.1
    let p₂ := algOneSwappedRootData.2
    let Ssub : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) →
        Matrix (dyadicBlock 1 (l.1 + 1) l.2 k → Fin 2) (Fin 1) ℝ :=
      fun _ _ _ _ ↦ 1
    let Senv : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) →
        Matrix (((dyadicBlock 1 (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ 1))) → Fin 2)
          (Fin 1) ℝ :=
      fun _ _ _ _ ↦ 1
    let U₁ : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun l k ↦ sketchedSubtreeMat p₁ l k (Ssub l k)
    let V₁ : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun l k ↦ (sketchedEnvMat p₁ l k (Senv l k))ᵀ
    let U₂ : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun l k ↦ sketchedSubtreeMat p₂ l k (Ssub l k)
    let V₂ : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun l k ↦ (sketchedEnvMat p₂ l k (Senv l k))ᵀ
    (∀ l k, Function.Injective (sketchedSubtreeMat p₁ l k (Ssub l k)).mulVec) ∧
    (∀ l k, Function.Injective (sketchedEnvMat p₁ l k (Senv l k)).mulVec) ∧
    (∀ l k, Function.Injective (sketchedSubtreeMat p₂ l k (Ssub l k)).mulVec) ∧
    (∀ l k, Function.Injective (sketchedEnvMat p₂ l k (Senv l k)).mulVec) ∧
    (solveSketchedHTN p₁.hL U₁ V₁
      (fun k ↦ sketchedLeafRHS p₁.hL p₁.contractTensor k
        (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl k)))
      (fun l ↦ Fin.elim0 l)
      (sketchedRootRHS p₁.hL p₁.contractTensor (Ssub ⟨0, Nat.one_pos⟩ 0)
        (Ssub ⟨0, Nat.one_pos⟩ 1))).contractTensor = p₁.contractTensor ∧
    (solveSketchedHTN p₂.hL U₂ V₂
      (fun k ↦ sketchedLeafRHS p₂.hL p₂.contractTensor k
        (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl k)))
      (fun l ↦ Fin.elim0 l)
      (sketchedRootRHS p₂.hL p₂.contractTensor (Ssub ⟨0, Nat.one_pos⟩ 0)
        (Ssub ⟨0, Nat.one_pos⟩ 1))).contractTensor = p₂.contractTensor ∧
    p₁.contractTensor ≠ p₂.contractTensor ∧
    sketchedLeafRHS p₁.hL p₁.contractTensor 0 (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl 0)) =
      sketchedLeafRHS p₂.hL p₂.contractTensor 0 (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl 0)) := by
  dsimp only [algOneSwappedRootData]
  set p₁ := algOneProductHTN 1 0 1 0
  set p₂ := algOneProductHTN 1 0 0 1
  let Ssub : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (dyadicBlock 1 (l.1 + 1) l.2 k → Fin 2) (Fin 1) ℝ :=
    fun _ _ _ _ ↦ 1
  let Senv : (l : Fin 1) → (k : Fin (2 ^ (l.1 + 1))) →
      Matrix (((dyadicBlock 1 (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ 1))) → Fin 2)
        (Fin 1) ℝ :=
    fun _ _ _ _ ↦ 1
  have hSub₁ := algOneProductHTN_sketchedSubtree_inj 1 0 1 0 (by norm_num) (by norm_num)
  have hEnv₁ := algOneProductHTN_sketchedEnv_inj 1 0 1 0 (by norm_num) (by norm_num)
  have hSub₂ := algOneProductHTN_sketchedSubtree_inj 1 0 0 1 (by norm_num) (by norm_num)
  have hEnv₂ := algOneProductHTN_sketchedEnv_inj 1 0 0 1 (by norm_num) (by norm_num)
  have hFac₁ : ∀ l k,
      sketchedSubtreeMat p₁ l k (Ssub l k) * (sketchedEnvMat p₁ l k (Senv l k))ᵀ =
        crossSketchMat (dyadicBlock 1 (l.1 + 1) l.2 k) p₁.contractTensor (Ssub l k) (Senv l k) :=
    fun l k ↦ (crossSketchMat_contractTensor_eq_mul p₁ l k (Ssub l k) (Senv l k)).symm
  have hFac₂ : ∀ l k,
      sketchedSubtreeMat p₂ l k (Ssub l k) * (sketchedEnvMat p₂ l k (Senv l k))ᵀ =
        crossSketchMat (dyadicBlock 1 (l.1 + 1) l.2 k) p₂.contractTensor (Ssub l k) (Senv l k) :=
    fun l k ↦ (crossSketchMat_contractTensor_eq_mul p₂ l k (Ssub l k) (Senv l k)).symm
  have hRec₁ := contractTensor_solveSketchedHTN p₁ Ssub Senv
    (fun l k ↦ sketchedSubtreeMat p₁ l k (Ssub l k))
    (fun l k ↦ (sketchedEnvMat p₁ l k (Senv l k))ᵀ) hSub₁ hEnv₁ hFac₁
  have hRec₂ := contractTensor_solveSketchedHTN p₂ Ssub Senv
    (fun l k ↦ sketchedSubtreeMat p₂ l k (Ssub l k))
    (fun l k ↦ (sketchedEnvMat p₂ l k (Senv l k))ᵀ) hSub₂ hEnv₂ hFac₂
  have hNe : p₁.contractTensor ≠ p₂.contractTensor := by
    intro h
    have hv := congrFun h (fun _ ↦ 0)
    rw [algOneProductHTN_contractTensor, algOneProductHTN_contractTensor] at hv
    norm_num at hv
  have hLeafSame :
      sketchedLeafRHS p₁.hL p₁.contractTensor 0 (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl 0)) =
        sketchedLeafRHS p₂.hL p₂.contractTensor 0 (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl 0)) := by
    ext j ζ
    rw [sketchedLeafRHS_eq_mul, sketchedLeafRHS_eq_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
    have hleafEq : p₁.leafCore 0 j 0 = p₂.leafCore 0 j 0 := by simp [p₁, p₂, algOneProductHTN]
    have henvEq :
        sketchedEnvMat p₁ ⟨0, Nat.one_pos⟩ (finCongr rfl 0)
          (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl 0)) ζ 0 =
        sketchedEnvMat p₂ ⟨0, Nat.one_pos⟩ (finCongr rfl 0)
          (Senv ⟨0, Nat.one_pos⟩ (finCongr rfl 0)) ζ 0 := by
      have hblk : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) = {1} := by
        ext m; simp only [Finset.mem_compl, Finset.mem_singleton]
        fin_cases m <;> decide
      have h1mem : (1 : Fin 2) ∈ ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) := by
        rw [hblk]; simp
      let e : (((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2) ≃ Fin 2 :=
        { toFun := fun v ↦ v ⟨1, h1mem⟩
          invFun := fun a _ ↦ a
          left_inv := fun v ↦ funext fun ⟨m, hm⟩ ↦ by
            have hm1 : m = 1 := Finset.mem_singleton.mp (hblk ▸ hm)
            subst hm1; rfl
          right_inv := fun _ ↦ rfl }
      rw [sketchedEnvMat_apply, sketchedEnvMat_apply]
      simp only [Senv, one_mul]
      have hs1 : (∑ v : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
          envFactorMat p₁ ⟨0, Nat.one_pos⟩ 0 0 v) = 1 := by
        have hsum : (∑ v : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
            envFactorMat p₁ ⟨0, Nat.one_pos⟩ 0 0 v) = ∑ v, if e v = 0 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun v _ ↦ algOneProductHTN_envFactor_zero 1 0 1 0 v h1mem
        rw [hsum, sum_finTwo_map_eq e 1 0]; norm_num
      have hs2 : (∑ v : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
          envFactorMat p₂ ⟨0, Nat.one_pos⟩ 0 0 v) = 1 := by
        have hsum : (∑ v : ((dyadicBlock 1 1 Nat.one_pos 0)ᶜ : Finset (Fin 2)) → Fin 2,
            envFactorMat p₂ ⟨0, Nat.one_pos⟩ 0 0 v) = ∑ v, if e v = 0 then (0 : ℝ) else 1 :=
          Finset.sum_congr rfl fun v _ ↦ algOneProductHTN_envFactor_zero 1 0 0 1 v h1mem
        rw [hsum, sum_finTwo_map_eq e 0 1]; norm_num
      exact hs1.trans hs2.symm
    rw [hleafEq, henvEq]
  refine ⟨hSub₁, hEnv₁, hSub₂, hEnv₂, ?_, ?_, hNe, hLeafSame⟩
  · have hfun :
        (fun l : Fin (1 - 1) ↦ Fin.elim0 l) =
        fun l : Fin (1 - 1) ↦ fun k ↦
          sketchedInternalRHS p₁.contractTensor l k
            (Ssub ⟨l.1 + 1, by omega⟩ (leftChild k))
            (Ssub ⟨l.1 + 1, by omega⟩ (rightChild k))
            (Senv ⟨l.1, by omega⟩ k) := funext fun l ↦ Fin.elim0 l
    simpa only [hfun] using hRec₁
  · have hfun :
        (fun l : Fin (1 - 1) ↦ Fin.elim0 l) =
        fun l : Fin (1 - 1) ↦ fun k ↦
          sketchedInternalRHS p₂.contractTensor l k
            (Ssub ⟨l.1 + 1, by omega⟩ (leftChild k))
            (Ssub ⟨l.1 + 1, by omega⟩ (rightChild k))
            (Senv ⟨l.1, by omega⟩ k) := funext fun l ↦ Fin.elim0 l
    simpa only [hfun] using hRec₂

end Algorithm1Witness

end PseudoinverseRecovery

end Papers.arxiv_2312_07455
