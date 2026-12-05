

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Hiroto Sekido, Kiyoto Yoshino,
   "Regular graphs to induce even periodic Grover walks", arXiv:2307.13227,
   https://arxiv.org/abs/2307.13227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13227.Preliminaries
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Section 5 Kronecker Blow-Ups and 4s-Periodic Regular Families (arXiv:2307.13227)

Formalizes the Section 5 Kronecker all-ones blow-up construction
`G ⊗ J_t = G.comap (Prod.fst : V × Fin t → V)` from Kubota, Sekido, and Yoshino
(*Regular graphs to induce even periodic Grover walks*, arXiv:2307.13227,
`main.tex`, lines 836–840):

1. **Adjacency, degree, regularity, and connectedness of blow-ups**:
   - `SimpleGraph.adjMatrix_comap_fst_eq_kronecker_allOnes`:
     `(G.comap (Prod.fst : V × Fin t → V)).adjMatrix R = (G.adjMatrix R) ⊗ₖ J_t`.
   - `SimpleGraph.degree_comap_fst`, `SimpleGraph.isRegularOfDegree_comap_fst`,
     `SimpleGraph.Connected.comap_fst`.
2. **Periodicity preservation under `4 * s` (`1 ≤ s`, `1 ≤ t`) and `t = 0` sharpness**:
   - `SimpleGraph.IsGroverPeriodicWith.comap_fst_four_mul`
   - `SimpleGraph.not_isGroverPeriodicWith_four_mul_comap_fst_zero` (`t = 0` gives empty dart
     set and minimal period `1 ≠ 4 * s`, proving `1 ≤ t` is essential).
3. **`4 * s`-periodic regular non-cycle family**:
   - `SimpleGraph.isGroverPeriodicWith_cycleGraph_four_mul_comap_fst` ($C_{4s} \otimes J_t$)
   - `SimpleGraph.cycleGraph_eight_comap_fst_two_witness` ($C_8 \otimes J_2$)

## Main declarations

- `SimpleGraph.adjMatrix_comap_fst_eq_kronecker_allOnes`, `SimpleGraph.degree_comap_fst`,
  `SimpleGraph.isRegularOfDegree_comap_fst`, `SimpleGraph.Connected.comap_fst`
- `SimpleGraph.IsGroverPeriodicWith.comap_fst_four_mul`,
  `SimpleGraph.not_isGroverPeriodicWith_four_mul_comap_fst_zero`
- `SimpleGraph.isGroverPeriodicWith_cycleGraph_four_mul_comap_fst`,
  `SimpleGraph.cycleGraph_eight_comap_fst_two_witness`

## Source correspondence

Corresponds to Section 5 (`main.tex` lines 836–840):
`SimpleGraph.adjMatrix_comap_fst_eq_kronecker_allOnes`,
`SimpleGraph.IsGroverPeriodicWith.comap_fst_four_mul`,
`SimpleGraph.isGroverPeriodicWith_cycleGraph_four_mul_comap_fst`,
`SimpleGraph.cycleGraph_eight_comap_fst_two_witness`, and
`SimpleGraph.not_isGroverPeriodicWith_four_mul_comap_fst_zero`.

## Formalization notes

At `t = 0`, `G ⊗ J_0 = G.comap (Prod.fst : V × Fin 0 → V)` has minimal period `1 ≠ 4 * s`
(`not_isGroverPeriodicWith_four_mul_comap_fst_zero`); see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Finset Matrix Kronecker Polynomial
open Matrix Polynomial

namespace Papers.arxiv_2307_13227

namespace SimpleGraph

open _root_.SimpleGraph

private lemma exp_I_mul_arccos_zero' :
    Complex.exp (Complex.I * Real.arccos (0 : ℝ)) = Complex.I := by
  rw [Real.arccos_zero,
    show Complex.I * ↑(Real.pi / 2) = (↑(Real.pi / 2) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exp_neg_I_mul_arccos_zero' :
    Complex.exp (-Complex.I * Real.arccos (0 : ℝ)) = -Complex.I := by
  rw [Real.arccos_zero,
    show -Complex.I * ↑(Real.pi / 2) = (↑(-(Real.pi / 2)) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

section KroneckerBlowUp

/-- The adjacency matrix of the blow-up `G.comap (Prod.fst : V × Fin t → V)` equals the
Kronecker product `(G.adjMatrix R) ⊗ₖ J_t` of `G.adjMatrix R` with the `t × t` all-ones matrix
`J_t`. -/
theorem adjMatrix_comap_fst_eq_kronecker_allOnes {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (R : Type*) [Semiring R] :
    (G.comap (Prod.fst : V × Fin t → V)).adjMatrix R =
      (G.adjMatrix R) ⊗ₖ Matrix.of (fun _ _ : Fin t ↦ (1 : R)) := by
  ext ⟨u, i⟩ ⟨v, j⟩
  by_cases huv : G.Adj u v <;> simp [adjMatrix_apply, huv]

/-- Every vertex `(v, i)` in `G.comap (Prod.fst : V × Fin t → V)` has degree
`t * G.degree v`. -/
theorem degree_comap_fst {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : V × Fin t) :
    (G.comap (Prod.fst : V × Fin t → V)).degree x = t * G.degree x.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hcard :
      ((G.comap (Prod.fst : V × Fin t → V)).neighborFinset x).card =
        ((G.neighborFinset x.1) ×ˢ (Finset.univ : Finset (Fin t))).card := by
    refine Finset.card_bij (fun y _ ↦ (y.1, y.2)) (fun y hy ↦ ?_)
      (fun y₁ y₂ _ _ h ↦ Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun p hp ↦ ⟨(p.1, p.2), ?_, rfl⟩)
    · rw [mem_neighborFinset] at hy
      exact Finset.mem_product.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, Finset.mem_univ y.2⟩
    · rw [Finset.mem_product, G.mem_neighborFinset] at hp
      exact (mem_neighborFinset _ _ _).mpr hp.1
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- If `G` is `k`-regular, then `G.comap (Prod.fst : V × Fin t → V)` is `(t * k)`-regular. -/
theorem isRegularOfDegree_comap_fst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (t : ℕ) :
    (G.comap (Prod.fst : V × Fin t → V)).IsRegularOfDegree (t * k) := fun x ↦ by
  rw [degree_comap_fst, hreg.degree_eq x.1]

/-- If `G` is connected on at least `2` vertices and `0 < t`, then
`G.comap (Prod.fst : V × Fin t → V)` is connected. -/
theorem Connected.comap_fst {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {t : ℕ} (ht : 0 < t) :
    (G.comap (Prod.fst : V × Fin t → V)).Connected := by
  classical
  let H := G.comap (Prod.fst : V × Fin t → V)
  obtain ⟨v₀⟩ := hconn.nonempty
  refine { preconnected := fun ⟨u, i⟩ ⟨v, j⟩ ↦ ?_, nonempty := ⟨(v₀, ⟨0, ht⟩)⟩ }
  obtain ⟨p⟩ := hconn u v
  induction p generalizing i j with
  | nil =>
    rename_i a
    have hdeg := hconn.degree_pos_of_two_le_card h2 a
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
    obtain ⟨w, hw⟩ := hdeg
    have hadj : G.Adj a w := (G.mem_neighborFinset a w).mp hw
    exact (Adj.reachable (by simp [H, hadj] : H.Adj (a, i) (w, ⟨0, ht⟩))).trans
      (Adj.reachable (by simp [H, hadj.symm] : H.Adj (w, ⟨0, ht⟩) (a, j)))
  | @cons a b c hab _ ih =>
    exact (Adj.reachable (by simp [H, hab] : H.Adj (a, i) (b, ⟨0, ht⟩))).trans (ih ⟨0, ht⟩ j)

private lemma charpoly_kronecker_of_isHermitian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly =
      ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)) := by
  let U₁ : Matrix m m ℝ := ↑hA.eigenvectorUnitary
  let U₂ : Matrix n n ℝ := ↑hB.eigenvectorUnitary
  have hU₁_mul' : star U₁ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hU₂_mul' : star U₂ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hA_eq : A = U₁ * Matrix.diagonal hA.eigenvalues * star U₁ := by
    simpa [U₁, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hB_eq : B = U₂ * Matrix.diagonal hB.eigenvalues * star U₂ := by
    simpa [U₂, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hstar_U : star (U₁ ⊗ₖ U₂) = star U₁ ⊗ₖ star U₂ := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  have hAB : A ⊗ₖ B =
      (U₁ ⊗ₖ U₂) * Matrix.diagonal (fun p : m × n ↦ hA.eigenvalues p.1 * hB.eigenvalues p.2) *
        star (U₁ ⊗ₖ U₂) := by
    calc A ⊗ₖ B
        = (U₁ * Matrix.diagonal hA.eigenvalues * star U₁) ⊗ₖ
            (U₂ * Matrix.diagonal hB.eigenvalues * star U₂) := by rw [← hA_eq, ← hB_eq]
      _ = ((U₁ * Matrix.diagonal hA.eigenvalues) ⊗ₖ (U₂ * Matrix.diagonal hB.eigenvalues)) *
            (star U₁ ⊗ₖ star U₂) := Matrix.mul_kronecker_mul _ _ _ _
      _ = ((U₁ ⊗ₖ U₂) * (Matrix.diagonal hA.eigenvalues ⊗ₖ Matrix.diagonal hB.eigenvalues)) *
            star (U₁ ⊗ₖ U₂) := by rw [Matrix.mul_kronecker_mul, hstar_U]
      _ = (U₁ ⊗ₖ U₂) * Matrix.diagonal (fun p : m × n ↦ hA.eigenvalues p.1 * hB.eigenvalues p.2) *
            star (U₁ ⊗ₖ U₂) := by rw [Matrix.diagonal_kronecker_diagonal]
  have hUU' : star (U₁ ⊗ₖ U₂) * (U₁ ⊗ₖ U₂) = 1 := by
    rw [hstar_U, ← Matrix.mul_kronecker_mul, hU₁_mul', hU₂_mul', Matrix.one_kronecker_one]
  rw [hAB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul,
    Matrix.charpoly_diagonal]

private lemma groverMatrix_induce_posDegree_reindex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v : {v : V // v ∈ {u : V | 0 < G.degree u}},
      0 < (G.induce {u : V | 0 < G.degree u}).degree v) ∧
      ∃ e : G.Dart ≃ (G.induce {u : V | 0 < G.degree u}).Dart,
        G.groverMatrix.reindex e e =
          (G.induce {u : V | 0 < G.degree u}).groverMatrix := by
  classical
  let S : Set V := {u : V | 0 < G.degree u}
  let GPos := G.induce S
  have hadj_mem : ∀ {u v : V}, G.Adj u v → 0 < G.degree u ∧ 0 < G.degree v := by
    intro u v huv
    refine ⟨?_, ?_⟩
    · rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    · rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  have hdeg_eq : ∀ v : S, GPos.degree v = G.degree v.1 := by
    intro v
    rw [← GPos.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    · rw [mem_neighborFinset] at hw ⊢; exact hw
    · rw [mem_neighborFinset] at hw
      exact ⟨⟨w, (hadj_mem hw).2⟩, (GPos.mem_neighborFinset v _).mpr hw, rfl⟩
  let e : G.Dart ≃ GPos.Dart :=
    { toFun := fun d ↦
        ⟨(⟨d.fst, (hadj_mem d.adj).1⟩, ⟨d.snd, (hadj_mem d.adj).2⟩), d.adj⟩
      invFun := fun d ↦ ⟨(d.fst.1, d.snd.1), d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ rfl
      right_inv := fun d ↦ Dart.ext _ _ rfl }
  refine ⟨fun v ↦ by rw [hdeg_eq]; exact v.2, e, ?_⟩
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, groverMatrix_apply, groverMatrix_apply,
    groverRealMatrix_apply, groverRealMatrix_apply]
  have hsymm : e.symm a = (e.symm b).symm ↔ a = b.symm := by
    constructor <;> intro h
    · exact Dart.ext _ _ (Prod.ext
        (Subtype.ext (congrArg (fun x : G.Dart ↦ x.fst) h))
        (Subtype.ext (congrArg (fun x : G.Dart ↦ x.snd) h)))
    · exact Dart.ext _ _ (Prod.ext
        (congrArg (fun x : GPos.Dart ↦ x.fst.1) h)
        (congrArg (fun x : GPos.Dart ↦ x.snd.1) h))
  have hsnd : (e.symm b).snd = (e.symm a).fst ↔ b.snd = a.fst :=
    ⟨Subtype.ext, congrArg Subtype.val⟩
  have hdeg_b : ∀ inst₁ inst₂,
      @SimpleGraph.degree V G (e.symm b).snd inst₁ =
        @SimpleGraph.degree {u : V | 0 < G.degree u} (G.induce {u : V | 0 < G.degree u})
          b.snd inst₂ := fun inst₁ inst₂ ↦ by
    dsimp [e]
    rw [Subsingleton.elim inst₁ _, Subsingleton.elim inst₂ _]
    exact (hdeg_eq b.snd).symm
  simp only [hsymm, hsnd, hdeg_b _ _]

private lemma isGroverPeriodicWith_of_dartEquiv_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G.Dart ≃ H.Dart)
    (hre : G.groverMatrix.reindex e e = H.groverMatrix) (τ : ℕ) :
    G.IsGroverPeriodicWith τ ↔ H.IsGroverPeriodicWith τ := by
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hpow (t : ℕ) : G.groverMatrix ^ t = 1 ↔ H.groverMatrix ^ t = 1 := by
    have h1 : Φ (G.groverMatrix ^ t) = H.groverMatrix ^ t := by
      rw [map_pow]; exact congrArg (· ^ t) hre
    rw [← Φ.injective.eq_iff, h1, map_one]
  simp only [isGroverPeriodicWith_iff, hpow]

private lemma allOnesDiv_isHermitian_eigenvector_cases {t : ℕ} (ht : 1 ≤ t)
    {P : Matrix (Fin t) (Fin t) ℝ} (hP_def : P = Matrix.of fun _ _ ↦ (t : ℝ)⁻¹)
    (hP : P.IsHermitian) :
    (∀ j : Fin t, hP.eigenvalues j = 0 ∨ hP.eigenvalues j = 1) ∧
      ∃ j₀ : Fin t, hP.eigenvalues j₀ = 1 := by
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_sq : P * P = P := by
    ext i j
    simp [hP_def, Matrix.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, htR]
  have hP_tr : P.trace = 1 := by
    simp [hP_def, Matrix.trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      htR]
  have hP_eig_cases : ∀ j : Fin t, hP.eigenvalues j = 0 ∨ hP.eigenvalues j = 1 := by
    intro j
    have hv := hP.mulVec_eigenvectorBasis j
    have hv2 : (P * P) *ᵥ ⇑(hP.eigenvectorBasis j) =
        (hP.eigenvalues j * hP.eigenvalues j) • ⇑(hP.eigenvectorBasis j) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [hP_sq, hv] at hv2
    have hne0 : ⇑(hP.eigenvectorBasis j) ≠ (0 : Fin t → ℝ) := fun h0 ↦
      hP.eigenvectorBasis.orthonormal.ne_zero j (PiLp.ext fun i ↦ congrFun h0 i)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne0
    have hcoord := congrFun hv2 i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have heq : hP.eigenvalues j * (hP.eigenvalues j - 1) = 0 := by
      linear_combination (mul_right_cancel₀ hi₀ hcoord).symm
    rcases mul_eq_zero.mp heq with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  refine ⟨hP_eig_cases, ?_⟩
  have hsum : ∑ j : Fin t, hP.eigenvalues j = 1 := by
    let U : Matrix (Fin t) (Fin t) ℝ := ↑hP.eigenvectorUnitary
    have hP_eq : P = U * Matrix.diagonal hP.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hP.spectral_theorem
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.eigenvectorUnitary.2
    calc ∑ j : Fin t, hP.eigenvalues j
        = (Matrix.diagonal hP.eigenvalues).trace := (Matrix.trace_diagonal _).symm
      _ = (star U * U * Matrix.diagonal hP.eigenvalues).trace := by rw [hUU, Matrix.one_mul]
      _ = (U * Matrix.diagonal hP.eigenvalues * star U).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = P.trace := by rw [← hP_eq]
      _ = 1 := hP_tr
  by_contra hnone
  push Not at hnone
  have hall0 : ∀ j : Fin t, hP.eigenvalues j = 0 := fun j ↦
    (hP_eig_cases j).resolve_right (hnone j)
  rw [Finset.sum_eq_zero fun j _ ↦ hall0 j] at hsum
  norm_num at hsum

private lemma symNormAdjMatrix_comap_fst_eq_kronecker {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {t : ℕ} (ht : 1 ≤ t) :
    let P : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun _ _ ↦ (t : ℝ)⁻¹
    (G.comap (Prod.fst : V × Fin t → V)).symNormAdjMatrix = G.symNormAdjMatrix ⊗ₖ P := by
  classical
  intro P
  let H := G.comap (Prod.fst : V × Fin t → V)
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg_comap : ∀ (v : V) (i : Fin t), H.degree (v, i) = t * G.degree v := fun v i ↦ by
    dsimp only [H]
    convert degree_comap_fst G t (v, i)
  ext ⟨u, i⟩ ⟨v, j⟩
  rw [symNormAdjMatrix_apply, Matrix.kronecker_apply, symNormAdjMatrix_apply]
  by_cases huv : G.Adj u v
  · have hu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
    have hv_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
    simp only [SimpleGraph.comap_adj, huv, ↓reduceIte, P, Matrix.of_apply]
    rw [hdeg_comap u i, hdeg_comap v j, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_mul (Nat.cast_nonneg t)]
    have hsqt : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg t)
    have hsu : Real.sqrt (G.degree u : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hu_pos
    have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hv_pos
    calc (Real.sqrt t * Real.sqrt (G.degree u) *
            (Real.sqrt t * Real.sqrt (G.degree v)))⁻¹
        = ((Real.sqrt t * Real.sqrt t) *
            (Real.sqrt (G.degree u) * Real.sqrt (G.degree v)))⁻¹ := by ring_nf
      _ = (t * (Real.sqrt (G.degree u) * Real.sqrt (G.degree v)))⁻¹ := by rw [hsqt]
      _ = (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ * (t : ℝ)⁻¹ := by
            field_simp [htR, hsu, hsv]
  · simp [SimpleGraph.comap_adj, huv]

private lemma edge_sub_card_le_comap_fst {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) {t : ℕ} (ht : 1 ≤ t) :
    (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) ≤
      ((G.comap (Prod.fst : V × Fin t → V)).edgeFinset.card : ℤ) -
        (Fintype.card (V × Fin t) : ℤ) := by
  classical
  let H := G.comap (Prod.fst : V × Fin t → V)
  have hdeg_comap : ∀ (v : V) (i : Fin t), H.degree (v, i) = t * G.degree v := fun v i ↦ by
    dsimp only [H]
    convert degree_comap_fst G t (v, i)
  have hedg_H : H.edgeFinset.card = t ^ 2 * G.edgeFinset.card := by
    have hsumH := H.sum_degrees_eq_twice_card_edges
    have hsumG := G.sum_degrees_eq_twice_card_edges
    have hdeg_sum : ∑ x : V × Fin t, H.degree x = t ^ 2 * ∑ v : V, G.degree v := by
      rw [Fintype.sum_prod_type]
      simp_rw [hdeg_comap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hsumH, hsumG] at hdeg_sum
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)
  have hcard_le_edges : Fintype.card V ≤ 2 * G.edgeFinset.card := by
    have hsumG := G.sum_degrees_eq_twice_card_edges
    have h1 : Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc Fintype.card V = ∑ _v : V, (1 : ℕ) := by simp
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
    omega
  rw [hedg_H, Fintype.card_prod, Fintype.card_fin]
  have hdiff : ((t ^ 2 * G.edgeFinset.card : ℕ) : ℤ) - ((Fintype.card V * t : ℕ) : ℤ) -
      ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) =
      ((t : ℤ) - 1) * (((t : ℤ) + 1) * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) := by
    push_cast; ring
  have hfac1 : (0 : ℤ) ≤ (t : ℤ) - 1 := by omega
  have hfac2 :
      (0 : ℤ) ≤ ((t : ℤ) + 1) * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
    have ht2 : (2 : ℤ) ≤ (t : ℤ) + 1 := by omega
    have hedg_nn : (0 : ℤ) ≤ (G.edgeFinset.card : ℤ) := Int.natCast_nonneg _
    nlinarith
  linarith [mul_nonneg hfac1 hfac2]

private lemma isGroverPeriodicWith_comap_fst_of_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdegG : ∀ v : V, 0 < G.degree v)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hperG : G.IsGroverPeriodicWith (4 * s)) :
    (G.comap (Prod.fst : V × Fin t → V)).IsGroverPeriodicWith (4 * s) := by
  classical
  let H := G.comap (Prod.fst : V × Fin t → V)
  have hdegH : ∀ x : V × Fin t, 0 < H.degree x := fun x ↦ by
    rw [degree_comap_fst G t x]
    exact mul_pos ht (hdegG x.1)
  let P : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun _ _ ↦ (t : ℝ)⁻¹
  have hP_herm : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by ext i j; rfl)
  obtain ⟨hP_eig_cases, j₀, hj₀⟩ := allOnesDiv_isHermitian_eigenvector_cases ht rfl hP_herm
  have hT_H : H.symNormAdjMatrix = G.symNormAdjMatrix ⊗ₖ P :=
    symNormAdjMatrix_comap_fst_eq_kronecker G hdegG ht
  have hchar : H.symNormAdjMatrix.charpoly =
      ∏ p : V × Fin t,
        (Polynomial.X -
          Polynomial.C (G.isHermitian_symNormAdjMatrix.eigenvalues p.1 *
            hP_herm.eigenvalues p.2)) := by
    rw [hT_H, charpoly_kronecker_of_isHermitian G.isHermitian_symNormAdjMatrix hP_herm]
  have hT_H_roots : H.symNormAdjMatrix.charpoly.roots =
      Multiset.map
        (fun p : V × Fin t ↦
          G.isHermitian_symNormAdjMatrix.eigenvalues p.1 * hP_herm.eigenvalues p.2)
        Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hT_G_roots : G.symNormAdjMatrix.charpoly.roots =
      Multiset.map G.isHermitian_symNormAdjMatrix.eigenvalues Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      G.isHermitian_symNormAdjMatrix.roots_charpoly_eq_eigenvalues
  have hpow_4s : H.groverMatrix ^ (4 * s) = 1 := by
    rw [H.groverMatrix_pow_eq_one_iff_forall_roots (4 * s)]
    intro z hz
    rw [roots_charpoly_groverMatrix_of_degree_pos hdegH, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_bind] at hz
    rcases hz with (⟨x, hx, hzx⟩ | hz1) | hzn1
    · rw [hT_H_roots, Multiset.mem_map] at hx
      obtain ⟨⟨v, j⟩, _, rfl⟩ := hx
      rcases hP_eig_cases j with hj | hj
      · rw [hj, mul_zero, mem_groverOrbitMultiset_iff, exp_I_mul_arccos_zero',
          exp_neg_I_mul_arccos_zero'] at hzx
        rcases hzx with rfl | rfl
        · rw [pow_mul, Complex.I_pow_four, one_pow]
        · rw [pow_mul, show (-Complex.I) ^ 4 = (1 : ℂ) by norm_num [pow_succ], one_pow]
      · rw [hj, mul_one] at hzx
        have hv_mem : G.isHermitian_symNormAdjMatrix.eigenvalues v ∈
            G.symNormAdjMatrix.charpoly.roots := by
          rw [hT_G_roots]; exact Multiset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
        have hz_mem :=
          groverOrbitMultiset_subset_roots_charpoly_groverMatrix_of_degree_pos hdegG hv_mem hzx
        exact (G.groverMatrix_pow_eq_one_iff_forall_roots (4 * s)).mp hperG.pow_eq_one z hz_mem
    · rw [(Multiset.mem_replicate.mp hz1).2, one_pow]
    · rw [(Multiset.mem_replicate.mp hzn1).2, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow]
  have hcount_le : ∀ r : ℝ,
      G.symNormAdjMatrix.charpoly.roots.count r ≤ H.symNormAdjMatrix.charpoly.roots.count r :=
    fun r ↦ by
      rw [hT_G_roots, hT_H_roots, Multiset.count_map, Multiset.count_map]
      simp only [← Finset.filter_val, ← Finset.card_def]
      refine Finset.card_le_card_of_injOn (fun v ↦ (v, j₀)) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hj₀, mul_one]; exact hv
  have hsub_le : (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) ≤
      (H.edgeFinset.card : ℤ) - (Fintype.card (V × Fin t) : ℤ) :=
    edge_sub_card_le_comap_fst G hdegG ht
  have hroots_sub : ∀ z ∈ G.groverMatrix.charpoly.roots, z ∈ H.groverMatrix.charpoly.roots := by
    intro z hz
    rw [roots_charpoly_groverMatrix_of_degree_pos hdegG, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_bind] at hz
    rw [roots_charpoly_groverMatrix_of_degree_pos hdegH, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_bind]
    rcases hz with (⟨r, hr, hzr⟩ | hz1) | hzn1
    · left; left
      exact ⟨r, Multiset.count_pos.mp ((Multiset.count_pos.mpr hr).trans_le (hcount_le r)), hzr⟩
    · left; right
      obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hz1
      refine Multiset.mem_replicate.mpr ⟨?_, rfl⟩
      have hc := hcount_le 1; omega
    · right
      obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hzn1
      refine Multiset.mem_replicate.mpr ⟨?_, rfl⟩
      have hc := hcount_le (-1); omega
  refine ⟨by omega, hpow_4s, fun m hm hpowm ↦ ?_⟩
  have hG_powm : G.groverMatrix ^ m = 1 := by
    rw [G.groverMatrix_pow_eq_one_iff_forall_roots m]
    exact fun z hz ↦ (H.groverMatrix_pow_eq_one_iff_forall_roots m).mp hpowm z (hroots_sub z hz)
  exact hperG.le_of_pow_eq_one hm hG_powm

/-- If `G` is a finite `4 * s`-periodic graph (`1 ≤ s`) and `1 ≤ t`, then the Kronecker blow-up
`G.comap (Prod.fst : V × Fin t → V)` (whose adjacency matrix is `A(G) ⊗ₖ J_t`) is also
`4 * s`-periodic. -/
theorem IsGroverPeriodicWith.comap_fst_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hper : G.IsGroverPeriodicWith (4 * s)) :
    (G.comap (Prod.fst : V × Fin t → V)).IsGroverPeriodicWith (4 * s) := by
  classical
  let VPos := {u : V | 0 < G.degree u}
  let GPos := G.induce VPos
  obtain ⟨hdegGPos, eG, hreG⟩ := groverMatrix_induce_posDegree_reindex G
  have hperGPos : GPos.IsGroverPeriodicWith (4 * s) :=
    (isGroverPeriodicWith_of_dartEquiv_reindex eG hreG (4 * s)).mp hper
  let H := G.comap (Prod.fst : V × Fin t → V)
  let HPos := GPos.comap (Prod.fst : VPos × Fin t → VPos)
  have hisoH : H.induce {x : V × Fin t | 0 < H.degree x} ≃g HPos := by
    have hiff : ∀ x : V × Fin t, 0 < H.degree x ↔ 0 < G.degree x.1 := fun x ↦ by
      rw [show H.degree x = t * G.degree x.1 from degree_comap_fst G t x]
      exact ⟨fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h, fun h ↦ mul_pos ht h⟩
    exact
      { toEquiv :=
          { toFun := fun x ↦ (⟨x.1.1, (hiff x.1).mp x.2⟩, x.1.2)
            invFun := fun y ↦ ⟨(y.1.1, y.2), (hiff (y.1.1, y.2)).mpr y.1.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  obtain ⟨-, eH, hreH⟩ := groverMatrix_induce_posDegree_reindex H
  have hHPos := isGroverPeriodicWith_comap_fst_of_degree_pos hdegGPos hs ht hperGPos
  exact (isGroverPeriodicWith_of_dartEquiv_reindex eH hreH (4 * s)).mpr
    ((hisoH.isGroverPeriodicWith_iff (4 * s)).mpr hHPos)

/-- Sharpness witness for `1 ≤ t` in Kronecker blow-ups `G ⊗ J_t`: at `t = 0`, the empty blow-up
`G.comap (Prod.fst : V × Fin 0 → V)` has minimal period `1`, hence is never `(4 * s)`-periodic
for any `s : ℕ`. -/
theorem not_isGroverPeriodicWith_four_mul_comap_fst_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    (G.comap (Prod.fst : V × Fin 0 → V)).IsGroverPeriodicWith 1 ∧
      ¬ (G.comap (Prod.fst : V × Fin 0 → V)).IsGroverPeriodicWith (4 * s) := by
  have hper1 : (G.comap (Prod.fst : V × Fin 0 → V)).IsGroverPeriodicWith 1 := by
    refine ⟨one_pos, ?_, fun _ ht _ ↦ ht⟩
    ext a _; exact Fin.elim0 a.fst.2
  exact ⟨hper1, fun h4s ↦ absurd (hper1.unique h4s) (by omega)⟩

/-- `4 * s`-periodic regular family: for every `1 ≤ s` and `1 ≤ t`, the Kronecker blow-up
`(cycleGraph (4 * s)).comap (Prod.fst : Fin (4 * s) × Fin t → Fin (4 * s))` (whose adjacency
matrix is `A(C_{4s}) ⊗ₖ J_t`) is connected, `(2 * t)`-regular, and has minimal Grover period
`4 * s`. -/
theorem isGroverPeriodicWith_cycleGraph_four_mul_comap_fst {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ((cycleGraph (4 * s)).comap (Prod.fst : Fin (4 * s) × Fin t → Fin (4 * s))).Connected ∧
      ((cycleGraph (4 * s)).comap
        (Prod.fst : Fin (4 * s) × Fin t → Fin (4 * s))).IsRegularOfDegree (2 * t) ∧
      ((cycleGraph (4 * s)).comap
        (Prod.fst : Fin (4 * s) × Fin t → Fin (4 * s))).IsGroverPeriodicWith (4 * s) := by
  obtain ⟨m, hm⟩ : ∃ m, 4 * s = m + 3 := ⟨4 * s - 3, by omega⟩
  have hconn_cyc : (cycleGraph (4 * s)).Connected := by
    rw [hm]; exact connected_cycleGraph_add_one
  have hreg_cyc : (cycleGraph (4 * s)).IsRegularOfDegree 2 := by
    rw [hm]; exact fun _ ↦ cycleGraph_degree_three_le
  have hper_cyc : (cycleGraph (4 * s)).IsGroverPeriodicWith (4 * s) :=
    isGroverPeriodicWith_cycleGraph (by omega)
  refine ⟨Connected.comap_fst hconn_cyc (by simp; omega) ht, ?_,
    IsGroverPeriodicWith.comap_fst_four_mul hs ht hper_cyc⟩
  simpa [mul_comm] using isRegularOfDegree_comap_fst hreg_cyc t

/-- Concrete `4s`-periodic regular non-cycle witness (`s = 2`, `t = 2`): `C₈ ⊗ J₂` is connected,
`4`-regular, and `8`-periodic (`2 * 4`), yet not isomorphic to `cycleGraph 8`. -/
theorem cycleGraph_eight_comap_fst_two_witness :
    ((cycleGraph 8).comap (Prod.fst : Fin 8 × Fin 2 → Fin 8)).Connected ∧
      ((cycleGraph 8).comap (Prod.fst : Fin 8 × Fin 2 → Fin 8)).IsRegularOfDegree 4 ∧
      ((cycleGraph 8).comap (Prod.fst : Fin 8 × Fin 2 → Fin 8)).IsGroverPeriodicWith (2 * 4) ∧
      ¬ Nonempty (((cycleGraph 8).comap (Prod.fst : Fin 8 × Fin 2 → Fin 8)) ≃g cycleGraph 8) := by
  obtain ⟨hconn, hreg, hper⟩ :=
    isGroverPeriodicWith_cycleGraph_four_mul_comap_fst (s := 2) (t := 2) (by decide) (by decide)
  refine ⟨hconn, hreg, hper, ?_⟩
  rintro ⟨e⟩; have hcard := Fintype.card_congr e.toEquiv; simp at hcard

end KroneckerBlowUp

end SimpleGraph

end Papers.arxiv_2307_13227
