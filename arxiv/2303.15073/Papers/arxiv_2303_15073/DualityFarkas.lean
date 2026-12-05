module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2303_15073.RLTFeasible

/-!
# Affine Farkas Certificate for RLT Lower Bounds

This module constructs the block-structured linear inequality system representing the
Reformulation-Linearization Technique `(RLT)` feasible set and applies affine Farkas duality to
produce dual multipliers `(u, w, R, S)` certifying any finite lower bound on `rltObj` over
`rltFeasible`.

## Main declarations

- `Papers.arxiv_2303_15073.farkas_dual_of_rlt_lower_bound`: affine Farkas dual certificate
  producing multipliers `(u, w, R, S)` from any uniform lower bound `δ ≤ rltObj Q c z` on
  `rltFeasible G g H h` when `qpFeasible G g H h` is nonempty.

## Source correspondence

Formalizes the affine Farkas strong-duality step in Section 4 of
`arXiv:2303.15073`:
- `farkas_dual_of_rlt_lower_bound` bridges primal RLT lower bounds to `(RLT-D)` dual feasibility
  and objective bounds in `Papers.arxiv_2303_15073.Duality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Block-matrix Farkas formulation of `(RLT)` -/

section Helpers

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (u : m → ℝ) (x : n → ℝ) : (A *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (Aᵀ *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sumElim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u₁ : α → ℝ) (u₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private def rltFarkasA11 {n m p : Type*} (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    Matrix (m ⊕ (p ⊕ p)) n ℝ := Matrix.fromRows Gᵀ (Matrix.fromRows Hᵀ (-Hᵀ))

private def rltFarkasA21 {n m p : Type*} [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ) :
    Matrix (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n))) n ℝ :=
  Matrix.fromRows
    (Matrix.fromRows
      (Matrix.of fun (kb : p × n) a ↦ if a = kb.2 then -h kb.1 else 0)
      (Matrix.of fun (kb : p × n) a ↦ if a = kb.2 then h kb.1 else 0))
    (Matrix.fromRows (Matrix.of fun (ij : m × m) a ↦ G a ij.1 * g ij.2 + g ij.1 * G a ij.2) 0)

private def rltFarkasA22 {n m p : Type*} [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    Matrix (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n))) (n × n) ℝ :=
  Matrix.fromRows
    (Matrix.fromRows
      (Matrix.of fun (kb : p × n) (ab : n × n) ↦ if ab.2 = kb.2 then H ab.1 kb.1 else 0)
      (Matrix.of fun (kb : p × n) (ab : n × n) ↦ if ab.2 = kb.2 then -H ab.1 kb.1 else 0))
    (Matrix.fromRows (Matrix.of fun (ij : m × m) (ab : n × n) ↦ -(G ab.1 ij.1 * G ab.2 ij.2))
      (Matrix.of fun (a₀b₀ : n × n) (ab : n × n) ↦
        (if ab = a₀b₀ then (1 : ℝ) else 0) - (if ab = (a₀b₀.2, a₀b₀.1) then 1 else 0)))

private def rltFarkasMatrix {n m p : Type*} [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    Matrix ((m ⊕ (p ⊕ p)) ⊕ (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n)))) (n ⊕ (n × n)) ℝ :=
  Matrix.fromRows (Matrix.fromCols (rltFarkasA11 G H) 0)
    (Matrix.fromCols (rltFarkasA21 G g h) (rltFarkasA22 G H))

private def rltFarkasRhs {n m p : Type*} (g : m → ℝ) (h : p → ℝ) :
    (m ⊕ (p ⊕ p)) ⊕ (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n))) → ℝ :=
  Sum.elim (Sum.elim g (Sum.elim h (-h)))
    (Sum.elim (0 : (p × n) ⊕ (p × n) → ℝ)
      (Sum.elim (fun ij ↦ g ij.1 * g ij.2) (0 : n × n → ℝ)))

private noncomputable def rltFarkasObj {n : Type*} (Q : Matrix.SymmFrobenius n) (c : n → ℝ) :
    n ⊕ (n × n) → ℝ := Sum.elim (-c) (fun ab ↦ -((1 / 2 : ℝ) * Q.toMatrix ab.1 ab.2))

private lemma rltFarkasMatrix_mulVec_sumElim {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ)
    (y₁ : n → ℝ) (y₂ : n × n → ℝ) :
    rltFarkasMatrix G g H h *ᵥ Sum.elim y₁ y₂ =
      Sum.elim (rltFarkasA11 G H *ᵥ y₁) (rltFarkasA21 G g h *ᵥ y₁ + rltFarkasA22 G H *ᵥ y₂) := by
  unfold rltFarkasMatrix
  rw [Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, add_zero]

private lemma rltFarkasA11_mulVec {n m p : Type*} [Fintype n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (x : n → ℝ) :
    rltFarkasA11 G H *ᵥ x = Sum.elim (Gᵀ *ᵥ x) (Sum.elim (Hᵀ *ᵥ x) (-(Hᵀ *ᵥ x))) := by
  unfold rltFarkasA11; rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.neg_mulVec]

private lemma rltFarkasA21_pos {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ) (x : n → ℝ) (kb : p × n) :
    (rltFarkasA21 G g h *ᵥ x) (Sum.inl (Sum.inl kb)) = -h kb.1 * x kb.2 := by
  simp [rltFarkasA21, Matrix.mulVec, dotProduct]

private lemma rltFarkasA21_neg {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ) (x : n → ℝ) (kb : p × n) :
    (rltFarkasA21 G g h *ᵥ x) (Sum.inl (Sum.inr kb)) = h kb.1 * x kb.2 := by
  simp [rltFarkasA21, Matrix.mulVec, dotProduct]

private lemma rltFarkasA21_quad {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ) (x : n → ℝ) (ij : m × m) :
    (rltFarkasA21 G g h *ᵥ x) (Sum.inr (Sum.inl ij)) =
      (Gᵀ *ᵥ x) ij.1 * g ij.2 + g ij.1 * (Gᵀ *ᵥ x) ij.2 := by
  have h1 : (rltFarkasA21 G g h *ᵥ x) (Sum.inr (Sum.inl ij)) =
      ∑ a : n, (G a ij.1 * g ij.2 + g ij.1 * G a ij.2) * x a := by
    simp [rltFarkasA21, Matrix.mulVec, dotProduct]
  rw [h1]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma rltFarkasA21_symm {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (g : m → ℝ) (h : p → ℝ) (x : n → ℝ) (ab : n × n) :
    (rltFarkasA21 G g h *ᵥ x) (Sum.inr (Sum.inr ab)) = 0 := by
  simp [rltFarkasA21, Matrix.mulVec, dotProduct]

private lemma rltFarkasA22_pos {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (kb : p × n) :
    (rltFarkasA22 G H *ᵥ Y) (Sum.inl (Sum.inl kb)) = ∑ a : n, H a kb.1 * Y (a, kb.2) := by
  simp [rltFarkasA22, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private lemma rltFarkasA22_neg {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (kb : p × n) :
    (rltFarkasA22 G H *ᵥ Y) (Sum.inl (Sum.inr kb)) = -(∑ a : n, H a kb.1 * Y (a, kb.2)) := by
  simp [rltFarkasA22, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_neg_distrib]

private lemma rltFarkasA22_quad {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (ij : m × m) :
    (rltFarkasA22 G H *ᵥ Y) (Sum.inr (Sum.inl ij)) =
      -(∑ a : n, ∑ b : n, G a ij.1 * G b ij.2 * Y (a, b)) := by
  simp [rltFarkasA22, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_neg_distrib]

private lemma rltFarkasA22_symm {n m p : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n m ℝ) (H : Matrix n p ℝ) (Y : n × n → ℝ) (ab : n × n) :
    (rltFarkasA22 G H *ᵥ Y) (Sum.inr (Sum.inr ab)) = Y ab - Y (ab.2, ab.1) := by
  have h1 : (rltFarkasA22 G H *ᵥ Y) (Sum.inr (Sum.inr ab)) = ∑ xy : n × n,
      ((if xy = ab then (1 : ℝ) else 0) - (if xy = (ab.2, ab.1) then 1 else 0)) * Y xy := by
    simp [rltFarkasA22, Matrix.mulVec, dotProduct]
  rw [h1]; simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma rltFarkas_primal_equiv {n m p : Type*} [Fintype n]
    [DecidableEq n] {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) {δ : ℝ}
    (hδ : ∀ z ∈ rltFeasible G g H h, δ ≤ rltObj Q c z) :
    (∃ y, rltFarkasMatrix G g H h *ᵥ y ≤ rltFarkasRhs g h) ∧
      ∀ y, rltFarkasMatrix G g H h *ᵥ y ≤ rltFarkasRhs g h → rltFarkasObj Q c ⬝ᵥ y ≤ -δ := by
  have hGYG_sum (Ymat : Matrix n n ℝ) (i j : m) :
      (Gᵀ * Ymat * G) i j = ∑ a : n, ∑ b : n, G a i * G b j * Ymat a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  constructor
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hGx₀, hHx₀, hHX₀, hQ₀⟩ := mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hx₀)
    refine ⟨Sum.elim x₀ (fun ab ↦ (symmOuter x₀).toMatrix ab.1 ab.2), ?_⟩
    rw [rltFarkasMatrix_mulVec_sumElim, rltFarkasA11_mulVec]
    rintro ((i | (k | k)) | ((kb | kb) | (ij | ab)))
    · exact hGx₀ i
    · exact (congrFun hHx₀ k).le
    · exact neg_le_neg (congrFun hHx₀ k).ge
    · change (rltFarkasA21 G g h *ᵥ x₀) (Sum.inl (Sum.inl kb)) +
          (rltFarkasA22 G H *ᵥ fun ab ↦ (symmOuter x₀).toMatrix ab.1 ab.2)
            (Sum.inl (Sum.inl kb)) ≤ 0
      rw [rltFarkasA21_pos, rltFarkasA22_pos]
      have hkb := congrFun (congrFun hHX₀ kb.1) kb.2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply] at hkb
      linarith
    · change (rltFarkasA21 G g h *ᵥ x₀) (Sum.inl (Sum.inr kb)) +
          (rltFarkasA22 G H *ᵥ fun ab ↦ (symmOuter x₀).toMatrix ab.1 ab.2)
            (Sum.inl (Sum.inr kb)) ≤ 0
      rw [rltFarkasA21_neg, rltFarkasA22_neg]
      have hkb := congrFun (congrFun hHX₀ kb.1) kb.2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply] at hkb
      linarith
    · change (rltFarkasA21 G g h *ᵥ x₀) (Sum.inr (Sum.inl ij)) +
          (rltFarkasA22 G H *ᵥ fun ab ↦ (symmOuter x₀).toMatrix ab.1 ab.2)
            (Sum.inr (Sum.inl ij)) ≤ g ij.1 * g ij.2
      rw [rltFarkasA21_quad, rltFarkasA22_quad]
      have hq := hQ₀ ij.1 ij.2; rw [rltQuadMat_apply, hGYG_sum] at hq; linarith
    · change (rltFarkasA21 G g h *ᵥ x₀) (Sum.inr (Sum.inr ab)) +
          (rltFarkasA22 G H *ᵥ fun xy ↦ (symmOuter x₀).toMatrix xy.1 xy.2)
            (Sum.inr (Sum.inr ab)) ≤ 0
      rw [rltFarkasA21_symm, zero_add, rltFarkasA22_symm,
        (symmOuter x₀).toMatrix_apply_comm ab.1 ab.2, sub_self]
  · intro y hy
    let x : n → ℝ := y ∘ Sum.inl; let y₂ : n × n → ℝ := y ∘ Sum.inr
    have hy_eq : y = Sum.elim x y₂ := (Sum.elim_comp_inl_inr y).symm
    rw [hy_eq, rltFarkasMatrix_mulVec_sumElim, rltFarkasA11_mulVec] at hy
    let Ymat : Matrix n n ℝ := Matrix.of fun a b ↦ y₂ (a, b)
    have hYsymm : Ymat.IsSymm := by
      ext a b
      have h1 : (rltFarkasA21 G g h *ᵥ x) (Sum.inr (Sum.inr (a, b))) +
          (rltFarkasA22 G H *ᵥ y₂) (Sum.inr (Sum.inr (a, b))) ≤ 0 :=
        hy (Sum.inr (Sum.inr (Sum.inr (a, b))))
      have h2 : (rltFarkasA21 G g h *ᵥ x) (Sum.inr (Sum.inr (b, a))) +
          (rltFarkasA22 G H *ᵥ y₂) (Sum.inr (Sum.inr (b, a))) ≤ 0 :=
        hy (Sum.inr (Sum.inr (Sum.inr (b, a))))
      rw [rltFarkasA21_symm, zero_add, rltFarkasA22_symm] at h1 h2
      simp only [Matrix.transpose_apply, Ymat, Matrix.of_apply]; linarith
    let X : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm Ymat hYsymm
    have hmem : (x, X) ∈ rltFeasible G g H h := by
      rw [mem_rltFeasible_iff]
      refine ⟨fun i ↦ hy (Sum.inl (Sum.inl i)), ?_, ?_, fun i j ↦ ?_⟩
      · ext k
        have h1 : (Hᵀ *ᵥ x) k ≤ h k := hy (Sum.inl (Sum.inr (Sum.inl k)))
        have h2 : -(Hᵀ *ᵥ x) k ≤ -h k := hy (Sum.inl (Sum.inr (Sum.inr k)))
        linarith
      · ext k b
        have h1 : (rltFarkasA21 G g h *ᵥ x) (Sum.inl (Sum.inl (k, b))) +
            (rltFarkasA22 G H *ᵥ y₂) (Sum.inl (Sum.inl (k, b))) ≤ 0 :=
          hy (Sum.inr (Sum.inl (Sum.inl (k, b))))
        have h2 : (rltFarkasA21 G g h *ᵥ x) (Sum.inl (Sum.inr (k, b))) +
            (rltFarkasA22 G H *ᵥ y₂) (Sum.inl (Sum.inr (k, b))) ≤ 0 :=
          hy (Sum.inr (Sum.inl (Sum.inr (k, b))))
        rw [rltFarkasA21_pos, rltFarkasA22_pos] at h1
        rw [rltFarkasA21_neg, rltFarkasA22_neg] at h2
        simp only [X, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Ymat, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.vecMulVec_apply]; linarith
      · have hq : (rltFarkasA21 G g h *ᵥ x) (Sum.inr (Sum.inl (i, j))) +
            (rltFarkasA22 G H *ᵥ y₂) (Sum.inr (Sum.inl (i, j))) ≤ g i * g j :=
          hy (Sum.inr (Sum.inr (Sum.inl (i, j))))
        rw [rltFarkasA21_quad, rltFarkasA22_quad] at hq; rw [rltQuadMat_apply, hGYG_sum]
        have hsum_eq : (∑ a : n, ∑ b : n, G a i * G b j * X.toMatrix a b) =
            ∑ a : n, ∑ b : n, G a i * G b j * y₂ (a, b) := rfl
        rw [hsum_eq]; linarith
    have hobj := hδ (x, X) hmem; rw [rltObj_def, Matrix.SymmFrobenius.inner_eq_sum] at hobj
    have hdot : rltFarkasObj Q c ⬝ᵥ y =
        -((1 / 2 : ℝ) * ∑ a : n, ∑ b : n, Q.toMatrix a b * X.toMatrix a b + c ⬝ᵥ x) := by
      have hsplit : rltFarkasObj Q c ⬝ᵥ y = (-c) ⬝ᵥ x +
          (fun ab : n × n ↦ -((1 / 2 : ℝ) * Q.toMatrix ab.1 ab.2)) ⬝ᵥ y₂ := by
        rw [hy_eq]; exact sumElim_dotProduct _ _ x y₂
      have hd1 : (-c) ⬝ᵥ x = -(c ⬝ᵥ x) := neg_dotProduct c x
      have hd2 : (fun ab : n × n ↦ -((1 / 2 : ℝ) * Q.toMatrix ab.1 ab.2)) ⬝ᵥ y₂ =
          -(1 / 2 : ℝ) * ∑ a : n, ∑ b : n, Q.toMatrix a b * y₂ (a, b) := by
        simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hX_sum : (∑ a : n, ∑ b : n, Q.toMatrix a b * X.toMatrix a b) =
          ∑ a : n, ∑ b : n, Q.toMatrix a b * y₂ (a, b) := rfl
      rw [hsplit, hd1, hd2, hX_sum]; ring
    linarith

private lemma rltFarkas_dual_c {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {ξ : (m ⊕ (p ⊕ p)) ⊕ (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n))) → ℝ}
    (hAξ : (rltFarkasMatrix G g H h)ᵀ *ᵥ ξ = rltFarkasObj Q c) :
    let u : m → ℝ := fun i ↦ ξ (Sum.inl (Sum.inl i))
    let w : p → ℝ := fun k ↦
      ξ (Sum.inl (Sum.inr (Sum.inr k))) - ξ (Sum.inl (Sum.inr (Sum.inl k)))
    let R : Matrix p n ℝ := Matrix.of fun k b ↦
      ξ (Sum.inr (Sum.inl (Sum.inr (k, b)))) - ξ (Sum.inr (Sum.inl (Sum.inl (k, b))))
    let Smat : Matrix m m ℝ := Matrix.of fun i j ↦
      ξ (Sum.inr (Sum.inr (Sum.inl (i, j)))) + ξ (Sum.inr (Sum.inr (Sum.inl (j, i))));
    -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (Smat *ᵥ g) = c := by
  intro u w R Smat; ext a
  let ξ₁ := ξ ∘ Sum.inl; let ξ₂ := ξ ∘ Sum.inr
  let w₁ : p → ℝ := fun k ↦ ξ₁ (Sum.inr (Sum.inl k))
  let w₂ : p → ℝ := fun k ↦ ξ₁ (Sum.inr (Sum.inr k))
  let R₁ : p × n → ℝ := fun kb ↦ ξ₂ (Sum.inl (Sum.inl kb))
  let R₂ : p × n → ℝ := fun kb ↦ ξ₂ (Sum.inl (Sum.inr kb))
  let ξ₄ : m × m → ℝ := fun ij ↦ ξ₂ (Sum.inr (Sum.inl ij))
  let ξ₅ : n × n → ℝ := fun ab ↦ ξ₂ (Sum.inr (Sum.inr ab))
  have hξ_eq : ξ = Sum.elim ξ₁ ξ₂ := (Sum.elim_comp_inl_inr ξ).symm
  have hξ₁_sub : ξ₁ = Sum.elim u (Sum.elim w₁ w₂) := by ext (i | (k | k)) <;> rfl
  have hξ₂_sub : ξ₂ = Sum.elim (Sum.elim R₁ R₂) (Sum.elim ξ₄ ξ₅) := by
    ext ((kb | kb) | (ij | ab)) <;> rfl
  have hpair : rltFarkasObj Q c ⬝ᵥ Sum.elim (Pi.single a (1 : ℝ)) (0 : n × n → ℝ) = -c a := by
    unfold rltFarkasObj; rw [sumElim_dotProduct]; simp
  rw [← hAξ, mulVec_dotProduct_eq, Matrix.transpose_transpose, rltFarkasMatrix_mulVec_sumElim,
    rltFarkasA11_mulVec, Matrix.mulVec_zero, add_zero, hξ_eq, sumElim_dotProduct] at hpair
  have hp1 : ξ₁ ⬝ᵥ Sum.elim (Gᵀ *ᵥ Pi.single a (1 : ℝ))
        (Sum.elim (Hᵀ *ᵥ Pi.single a (1 : ℝ)) (-(Hᵀ *ᵥ Pi.single a (1 : ℝ)))) =
      (G *ᵥ u) a - (H *ᵥ w) a := by
    rw [hξ₁_sub, sumElim_dotProduct, sumElim_dotProduct]
    have hu_t : u ⬝ᵥ (Gᵀ *ᵥ Pi.single a (1 : ℝ)) = (G *ᵥ u) a := by
      rw [← mulVec_dotProduct_eq]; simp
    have hw₁_t : w₁ ⬝ᵥ (Hᵀ *ᵥ Pi.single a (1 : ℝ)) = (H *ᵥ w₁) a := by
      rw [← mulVec_dotProduct_eq]; simp
    have hw₂_t : w₂ ⬝ᵥ -(Hᵀ *ᵥ Pi.single a (1 : ℝ)) = -(H *ᵥ w₂) a := by
      rw [dotProduct_neg, ← mulVec_dotProduct_eq]; simp
    have hw_d : (H *ᵥ w) a = (H *ᵥ w₂) a - (H *ᵥ w₁) a := by
      change (H *ᵥ (w₂ - w₁)) a = _; rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith
  have hp2 : ξ₂ ⬝ᵥ (rltFarkasA21 G g h *ᵥ Pi.single a (1 : ℝ)) =
      (Rᵀ *ᵥ h) a + (G *ᵥ (Smat *ᵥ g)) a := by
    let vA := rltFarkasA21 G g h *ᵥ Pi.single a (1 : ℝ)
    have hvA : vA = Sum.elim (Sum.elim (vA ∘ Sum.inl ∘ Sum.inl) (vA ∘ Sum.inl ∘ Sum.inr))
        (Sum.elim (vA ∘ Sum.inr ∘ Sum.inl) (vA ∘ Sum.inr ∘ Sum.inr)) := by
      ext ((kb | kb) | (ij | ab)) <;> rfl
    change ξ₂ ⬝ᵥ vA = _
    rw [hξ₂_sub, hvA, sumElim_dotProduct, sumElim_dotProduct, sumElim_dotProduct]
    have hsymm_t : ξ₅ ⬝ᵥ (vA ∘ Sum.inr ∘ Sum.inr) = 0 := Finset.sum_eq_zero fun ab _ ↦ by
      change ξ₅ ab * (rltFarkasA21 G g h *ᵥ Pi.single a (1 : ℝ)) (Sum.inr (Sum.inr ab)) = 0
      rw [rltFarkasA21_symm, mul_zero]
    have hR_term : R₁ ⬝ᵥ (vA ∘ Sum.inl ∘ Sum.inl) + R₂ ⬝ᵥ (vA ∘ Sum.inl ∘ Sum.inr) =
        (Rᵀ *ᵥ h) a := by
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
      have hstep (k : p) (b : n) :
          R₁ (k, b) * (vA ∘ Sum.inl ∘ Sum.inl) (k, b) +
            R₂ (k, b) * (vA ∘ Sum.inl ∘ Sum.inr) (k, b) =
            if b = a then (R₂ (k, a) - R₁ (k, a)) * h k else 0 := by
        change R₁ (k, b) *
            (rltFarkasA21 G g h *ᵥ Pi.single a (1 : ℝ)) (Sum.inl (Sum.inl (k, b))) +
          R₂ (k, b) *
            (rltFarkasA21 G g h *ᵥ Pi.single a (1 : ℝ)) (Sum.inl (Sum.inr (k, b))) = _
        rw [rltFarkasA21_pos, rltFarkasA21_neg]
        by_cases hba : b = a
        · subst hba; simp; ring
        · simp [hba]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    have hQ_term : ξ₄ ⬝ᵥ (vA ∘ Sum.inr ∘ Sum.inl) = (G *ᵥ (Smat *ᵥ g)) a := by
      have hGa (j : m) : (Gᵀ *ᵥ Pi.single a (1 : ℝ)) j = G a j := by simp [Matrix.mulVec_single]
      have hlhs : ξ₄ ⬝ᵥ (vA ∘ Sum.inr ∘ Sum.inl) =
          ∑ i : m, ∑ j : m, ξ₄ (i, j) * (G a i * g j + g i * G a j) := by
        simp only [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        change ξ₄ (i, j) *
          (rltFarkasA21 G g h *ᵥ Pi.single a (1 : ℝ)) (Sum.inr (Sum.inl (i, j))) = _
        rw [rltFarkasA21_quad, hGa, hGa]
      have hrhs : (G *ᵥ (Smat *ᵥ g)) a =
          ∑ i : m, ∑ j : m, ξ₄ (i, j) * (G a i * g j + g i * G a j) := by
        have hmul_expand : (G *ᵥ (Smat *ᵥ g)) a =
            ∑ i : m, ∑ j : m, G a i * (ξ₄ (i, j) + ξ₄ (j, i)) * g j := by
          simp only [Smat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
            ξ₄, ξ₂, Function.comp_apply]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hmul_expand]; simp only [mul_add, add_mul, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlhs, hrhs]
    rw [hR_term, hQ_term, hsymm_t, add_zero]
  rw [hp1, hp2] at hpair
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply]; linarith

private lemma rltFarkas_dual_Q {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {ξ : (m ⊕ (p ⊕ p)) ⊕ (((p × n) ⊕ (p × n)) ⊕ ((m × m) ⊕ (n × n))) → ℝ}
    (hAξ : (rltFarkasMatrix G g H h)ᵀ *ᵥ ξ = rltFarkasObj Q c) :
    let R : Matrix p n ℝ := Matrix.of fun k b ↦
      ξ (Sum.inr (Sum.inl (Sum.inr (k, b)))) - ξ (Sum.inr (Sum.inl (Sum.inl (k, b))))
    let Smat : Matrix m m ℝ := Matrix.of fun i j ↦
      ξ (Sum.inr (Sum.inr (Sum.inl (i, j)))) + ξ (Sum.inr (Sum.inr (Sum.inl (j, i))));
    Rᵀ * Hᵀ + H * R + G * Smat * Gᵀ = Q.toMatrix := by
  intro R Smat; ext a b
  let ξ₁ := ξ ∘ Sum.inl; let ξ₂ := ξ ∘ Sum.inr
  let R₁ : p × n → ℝ := fun kb ↦ ξ₂ (Sum.inl (Sum.inl kb))
  let R₂ : p × n → ℝ := fun kb ↦ ξ₂ (Sum.inl (Sum.inr kb))
  let ξ₄ : m × m → ℝ := fun ij ↦ ξ₂ (Sum.inr (Sum.inl ij))
  let ξ₅ : n × n → ℝ := fun ab ↦ ξ₂ (Sum.inr (Sum.inr ab))
  have hξ_eq : ξ = Sum.elim ξ₁ ξ₂ := (Sum.elim_comp_inl_inr ξ).symm
  have hξ₂_sub : ξ₂ = Sum.elim (Sum.elim R₁ R₂) (Sum.elim ξ₄ ξ₅) := by
    ext ((kb | kb) | (ij | ab)) <;> rfl
  have hentry (x y : n) :
      -(∑ k : p, H x k * R k y) - (∑ i : m, ∑ j : m, ξ₄ (i, j) * (G x i * G y j)) +
        (ξ₅ (x, y) - ξ₅ (y, x)) = -((1 / 2 : ℝ) * Q.toMatrix x y) := by
    let exy : n × n → ℝ := Pi.single (x, y) 1
    have hpair : rltFarkasObj Q c ⬝ᵥ Sum.elim (0 : n → ℝ) exy =
        -((1 / 2 : ℝ) * Q.toMatrix x y) := by
      unfold rltFarkasObj; rw [sumElim_dotProduct]; simp [exy]
    rw [← hAξ, mulVec_dotProduct_eq, Matrix.transpose_transpose, rltFarkasMatrix_mulVec_sumElim,
      Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add,
      hξ_eq, sumElim_dotProduct, dotProduct_zero, zero_add] at hpair
    let vB := rltFarkasA22 G H *ᵥ exy
    have hvB : vB = Sum.elim (Sum.elim (vB ∘ Sum.inl ∘ Sum.inl) (vB ∘ Sum.inl ∘ Sum.inr))
        (Sum.elim (vB ∘ Sum.inr ∘ Sum.inl) (vB ∘ Sum.inr ∘ Sum.inr)) := by
      ext ((kb | kb) | (ij | ab)) <;> rfl
    change ξ₂ ⬝ᵥ vB = _ at hpair
    rw [hξ₂_sub, hvB, sumElim_dotProduct, sumElim_dotProduct, sumElim_dotProduct] at hpair
    have hR_xy : R₁ ⬝ᵥ (vB ∘ Sum.inl ∘ Sum.inl) + R₂ ⬝ᵥ (vB ∘ Sum.inl ∘ Sum.inr) =
        -(∑ k : p, H x k * R k y) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
      have hstep (k : p) (b₀ : n) :
          R₁ (k, b₀) * (vB ∘ Sum.inl ∘ Sum.inl) (k, b₀) +
            R₂ (k, b₀) * (vB ∘ Sum.inl ∘ Sum.inr) (k, b₀) =
            if b₀ = y then -(H x k * R k y) else 0 := by
        change R₁ (k, b₀) * (rltFarkasA22 G H *ᵥ exy) (Sum.inl (Sum.inl (k, b₀))) +
          R₂ (k, b₀) * (rltFarkasA22 G H *ᵥ exy) (Sum.inl (Sum.inr (k, b₀))) = _
        rw [rltFarkasA22_pos, rltFarkasA22_neg]
        by_cases hby : b₀ = y
        · subst hby
          have hsum_s : (∑ a₀ : n, H a₀ k * exy (a₀, b₀)) = H x k := by
            rw [Finset.sum_eq_single x]; · simp [exy]
            · intro a₀ _ ha₀; simp [exy, Pi.single_eq_of_ne (fun heq ↦ ha₀ (Prod.mk.inj heq).1)]
            · intro hm; exact False.elim (hm (Finset.mem_univ x))
          rw [hsum_s]
          simp only [↓reduceIte, R, Matrix.of_apply, R₁, R₂, ξ₂, Function.comp_apply]; ring
        · have hsum_z : (∑ a₀ : n, H a₀ k * exy (a₀, b₀)) = 0 := Finset.sum_eq_zero fun a₀ _ ↦ by
            simp [exy, Pi.single_eq_of_ne (fun heq ↦ hby (Prod.mk.inj heq).2)]
          rw [hsum_z]; simp [hby]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
    have hQ_xy : ξ₄ ⬝ᵥ (vB ∘ Sum.inr ∘ Sum.inl) =
        -(∑ i : m, ∑ j : m, ξ₄ (i, j) * (G x i * G y j)) := by
      simp only [dotProduct, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change ξ₄ (i, j) * (rltFarkasA22 G H *ᵥ exy) (Sum.inr (Sum.inl (i, j))) = _
      rw [rltFarkasA22_quad]
      have hinner : (∑ a₀ : n, ∑ b₀ : n, G a₀ i * G b₀ j * exy (a₀, b₀)) = G x i * G y j := by
        rw [← Fintype.sum_prod_type', Finset.sum_eq_single (x, y)]; · simp [exy]
        · intro ab _ hab; simp [exy, Pi.single_eq_of_ne hab]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hinner]; ring
    have hS_xy : ξ₅ ⬝ᵥ (vB ∘ Sum.inr ∘ Sum.inr) = ξ₅ (x, y) - ξ₅ (y, x) := by
      have hval : (vB ∘ Sum.inr ∘ Sum.inr) = exy - fun ab : n × n ↦ exy (ab.2, ab.1) := by
        ext ab; exact rltFarkasA22_symm G H exy ab
      rw [hval, dotProduct_sub]
      have h1 : ξ₅ ⬝ᵥ exy = ξ₅ (x, y) := by simp [exy]
      have h2 : (ξ₅ ⬝ᵥ fun ab : n × n ↦ exy (ab.2, ab.1)) = ξ₅ (y, x) := by
        simp only [dotProduct]; rw [Finset.sum_eq_single (y, x)]; · simp [exy]
        · intro ab _ hab
          simp [exy, Pi.single_eq_of_ne (fun heq ↦
            hab (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1))]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [h1, h2]
    linarith [hpair, hR_xy, hQ_xy, hS_xy]
  have hab := hentry a b; have hba := hentry b a; rw [Q.toMatrix_apply_comm b a] at hba
  have hGSG_ab : (G * Smat * Gᵀ) a b =
      (∑ i : m, ∑ j : m, ξ₄ (i, j) * (G a i * G b j)) +
        (∑ i : m, ∑ j : m, ξ₄ (i, j) * (G b i * G a j)) := by
    have h1 : (G * Smat * Gᵀ) a b = ∑ i : m, ∑ j : m, G a i * Smat i j * G b j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [h1]; simp only [Smat, Matrix.of_apply, ξ₄, ξ₂, Function.comp_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hRH_ab : (Rᵀ * Hᵀ + H * R) a b =
      (∑ k : p, H b k * R k a) + (∑ k : p, H a k * R k b) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _) rfl
  simp only [Matrix.add_apply] at hRH_ab ⊢; linarith

/-- Affine Farkas certificate for `(RLT)`: whenever `qpFeasible G g H h` is nonempty and
`δ ≤ rltObj Q c z` holds for every `z ∈ rltFeasible G g H h`, there exist dual multipliers
`(u, w, R, S)` with `0 ≤ u`, `S` entrywise nonnegative,
`-G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S *ᵥ g) = c`, `Rᵀ * Hᵀ + H * R + G * S * Gᵀ = Q`, and
`δ ≤ -(u ⬝ᵥ g) + w ⬝ᵥ h - (1 / 2) * (g ⬝ᵥ (S *ᵥ g))`. -/
theorem farkas_dual_of_rlt_lower_bound
    {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) {δ : ℝ}
    (hδ : ∀ z ∈ rltFeasible G g H h, δ ≤ rltObj Q c z) :
    ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
      0 ≤ u ∧ (∀ i j, 0 ≤ S.toMatrix i j) ∧
        -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g) = c ∧
        Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix ∧
        δ ≤ -(u ⬝ᵥ g) + w ⬝ᵥ h - (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g)) := by
  classical
  obtain ⟨hfeas, hvalid⟩ := rltFarkas_primal_equiv hne hδ
  obtain ⟨ξ, hξ_nonneg, hAξ, hξ_rhs⟩ :=
    ((rltFarkasMatrix G g H h).farkas_affine hfeas (rltFarkasObj Q c) (-δ)).mp hvalid
  let ξ₁ := ξ ∘ Sum.inl; let ξ₂ := ξ ∘ Sum.inr
  let u : m → ℝ := fun i ↦ ξ₁ (Sum.inl i)
  let w₁ : p → ℝ := fun k ↦ ξ₁ (Sum.inr (Sum.inl k))
  let w₂ : p → ℝ := fun k ↦ ξ₁ (Sum.inr (Sum.inr k))
  let w : p → ℝ := w₂ - w₁
  let R₁ : p × n → ℝ := fun kb ↦ ξ₂ (Sum.inl (Sum.inl kb))
  let R₂ : p × n → ℝ := fun kb ↦ ξ₂ (Sum.inl (Sum.inr kb))
  let R : Matrix p n ℝ := Matrix.of fun k b ↦ R₂ (k, b) - R₁ (k, b)
  let ξ₄ : m × m → ℝ := fun ij ↦ ξ₂ (Sum.inr (Sum.inl ij))
  let ξ₅ : n × n → ℝ := fun ab ↦ ξ₂ (Sum.inr (Sum.inr ab))
  let Smat : Matrix m m ℝ := Matrix.of fun i j ↦ ξ₄ (i, j) + ξ₄ (j, i)
  have hSmat_symm : Smat.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Smat, Matrix.of_apply]; ring
  let S : Matrix.SymmFrobenius m := Matrix.SymmFrobenius.ofIsSymm Smat hSmat_symm
  refine ⟨u, w, R, S, fun i ↦ hξ_nonneg _,
    fun i j ↦ add_nonneg (hξ_nonneg _) (hξ_nonneg _),
    rltFarkas_dual_c hAξ, rltFarkas_dual_Q hAξ, ?_⟩
  have hξ_eq : ξ = Sum.elim ξ₁ ξ₂ := (Sum.elim_comp_inl_inr ξ).symm
  have hξ₁_sub : ξ₁ = Sum.elim u (Sum.elim w₁ w₂) := by ext (i | (k | k)) <;> rfl
  have hξ₂_sub : ξ₂ = Sum.elim (Sum.elim R₁ R₂) (Sum.elim ξ₄ ξ₅) := by
    ext ((kb | kb) | (ij | ab)) <;> rfl
  unfold rltFarkasRhs at hξ_rhs; rw [hξ_eq, sumElim_dotProduct] at hξ_rhs
  have hrhs₁ : ξ₁ ⬝ᵥ Sum.elim g (Sum.elim h (-h)) = u ⬝ᵥ g - w ⬝ᵥ h := by
    rw [hξ₁_sub, sumElim_dotProduct, sumElim_dotProduct]
    simp only [dotProduct_neg, w, sub_dotProduct]; ring
  have hrhs₂ : ξ₂ ⬝ᵥ Sum.elim (0 : (p × n) ⊕ (p × n) → ℝ)
        (Sum.elim (fun ij ↦ g ij.1 * g ij.2) (0 : n × n → ℝ)) =
      ∑ i : m, ∑ j : m, ξ₄ (i, j) * (g i * g j) := by
    rw [hξ₂_sub, sumElim_dotProduct, sumElim_dotProduct, dotProduct_zero, dotProduct_zero,
      zero_add, add_zero]
    simp only [dotProduct, Fintype.sum_prod_type]
  have hgSg : (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g)) =
      ∑ i : m, ∑ j : m, ξ₄ (i, j) * (g i * g j) := by
    have hquad_g : g ⬝ᵥ (S.toMatrix *ᵥ g) =
        (∑ i : m, ∑ j : m, ξ₄ (i, j) * (g i * g j)) +
          (∑ i : m, ∑ j : m, ξ₄ (j, i) * (g i * g j)) := by
      simp only [S, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Smat, dotProduct, Matrix.mulVec,
        Matrix.of_apply, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    have hswap : (∑ i : m, ∑ j : m, ξ₄ (j, i) * (g i * g j)) =
        ∑ i : m, ∑ j : m, ξ₄ (i, j) * (g i * g j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad_g, hswap]; ring
  linarith

end Helpers

end Papers.arxiv_2303_15073
