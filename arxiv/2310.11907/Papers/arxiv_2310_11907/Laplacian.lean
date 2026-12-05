/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed
Graphs
Authors: Satyam Guragain, Ravi Srivastava
Source: arXiv:2310.11907 (2023-10-18), https://arxiv.org/abs/2310.11907
Copyright: Copyright (c) 2023 Satyam Guragain, Ravi Srivastava
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2310_11907.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Signed Graph Laplacian Interlacing Properties

This module formalizes the signed graph Laplacian spectral interlacing theorems for vertex
deletion, universal-vertex deletion, edge deletion, signed cycles, pendant-vertex deletion, signed
paths, and signed stars, together with counterexamples and a sharp repair for the bounded-extremum
extension lemma in Section 2 of Guragain and Srivastava (`arXiv:2310.11907`).

## Main declarations

- **Vertex and edge deletion interlacing (`Papers.arxiv_2310_11907.SignedSimpleGraph`)**:
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_deleteVertex`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_deleteVertex_of_isUniversal`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.dotProduct_lapMatrix_deleteEdge`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_deleteEdge`.
- **Signed cycle interlacing and path switching (`Papers.arxiv_2310_11907.SignedSimpleGraph`)**:
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_cycleGraph`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.pathToPosSwitch`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.pathToPosSwitch_succ`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.sign_switch_pathToPosSwitch`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_cycleGraph_arbitrary`.
- **Bounded-extremum extension counterexamples and sharp repair**:
  `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sSup_ne_extended_fixed`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sInf_ne_extended_fixed`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sSup_ne_extended_varying`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sInf_ne_extended_varying`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.sSup_and_sInf_extended_eq_of_zero_mem`.
- **Pendant-vertex, path, and star interlacing (`Papers.arxiv_2310_11907.SignedSimpleGraph`)**:
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_deleteVertex_degree_one`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_pathGraph`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.laplacian_interlacing_starGraph`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2310.11907` (`main.tex`,
lines 86–266):
- `\label{Theorem 2.1}`: `laplacian_interlacing_deleteVertex`.
- Corollary 2.2 (lines 131–135): `laplacian_interlacing_deleteVertex_of_isUniversal`.
- `\label{lemma 2.3}`: `laplacian_interlacing_deleteEdge`.
- `\label{Theorem 2.4}`: `laplacian_interlacing_cycleGraph`.
- Corollary 2.5 (line 176): `laplacian_interlacing_cycleGraph_arbitrary`.
- `\label{lemma 2.6}`: disproved by `exists_bounded_sSup_ne_extended_fixed`,
  `exists_bounded_sInf_ne_extended_fixed`, `exists_bounded_sSup_ne_extended_varying`, and
  `exists_bounded_sInf_ne_extended_varying`; repaired under a zero-value enclosure hypothesis by
  `sSup_and_sInf_extended_eq_of_zero_mem`.
- Theorem 2.7 (lines 216–220): `laplacian_interlacing_deleteVertex_degree_one`.
- Corollary 2.8 (lines 256–260): `laplacian_interlacing_pathGraph`.
- Corollary 2.9 (lines 261–265): `laplacian_interlacing_starGraph`.

## Formalization Notes

- **Statement discrepancy in `\label{lemma 2.6}`**: the source lemma omits the vector `γ = 0` on
  the left-hand side (`γ ≠ 0`) while admitting it on the right-hand side (`γ̂ ≠ 0` with
  `γ_{m+1} ≠ 0`), and does not require `f` to attain extrema or include `f 0` between the nonzero
  infimum and supremum. This module formalizes explicit bounded counterexamples for both fixed and
  varying `(m + 1)`-st coordinates (`exists_bounded_sSup_ne_extended_fixed`,
  `exists_bounded_sInf_ne_extended_fixed`, `exists_bounded_sSup_ne_extended_varying`,
  `exists_bounded_sInf_ne_extended_varying`), proves the sharp repair
  `sSup_and_sInf_extended_eq_of_zero_mem`, and proves
  `laplacian_interlacing_deleteVertex_degree_one` directly via variational Rayleigh-quotient
  sandwiching (`Matrix.Interlaces.of_rayleighQuotient_bounds`) without invoking Lemma 2.6.
- **Typographical note**: the order-`m` cycle hypothesis in `\label{Theorem 2.4}` and Corollary 2.5
  requires `3 ≤ m` so that `C_m` is a simple cycle with a non-path wrap-around edge `v_1 v_m`.
- **Typographical note**: Corollary 2.5 cites "Theorem 2.5" in the source text while referring to
  `\label{Theorem 2.4}`, and Corollaries 2.8–2.9 write `p = 1, ..., n` in place of `p = 1, ..., m`.
- **Formalization note**: the source states Corollary 2.9 on `K_{1,m}` and `K_{1,m-1}`, assuming
  `1 ≤ m` so that removing a leaf of `K_{1,m}` yields `K_{1,m-1}`.
- **Formalization note**: in `\label{lemma 2.3}`, the source writes `(α_1, ..., α_{m+1})` and
  `k = 1, ..., m` for a graph of order `m` and eigenvalue index `p = 1, ..., m`.
- **Formalization note**: in Theorem 2.7, the source text calls `Σ'` a "signed path" although it is
  an arbitrary signed graph with a degree-one vertex removed; the theorem holds in full generality.
- **Formalization note**: in `\label{Theorem 2.1}` through Theorem 2.7, the source uses `1`-based
  eigenvalue indexing while Lean uses `0`-based `Fin` indexing.
- **Formalization note**: in Corollary 2.5 and Corollaries 2.8–2.9, switching every edge of a
  spanning path or star to `.pos` gives a constructive alternative to balanced/unbalanced cycle
  case analysis.
-/

@[expose] public section

namespace Papers.arxiv_2310_11907

open Finset Matrix SimpleGraph

namespace SignedSimpleGraph

/-! ### 1. Vertex-Deletion and Edge-Deletion Laplacian Interlacing -/

section DeletionInterlacing

private def optionSubtypeNeEquiv {V : Type*} [DecidableEq V] (v : V) :
    Option {w : V // w ≠ v} ≃ V where
  toFun
    | none => v
    | some w => w.1
  invFun u := if h : u = v then none else some ⟨u, h⟩
  left_inv x := by cases x with | none => simp | some w => simp [w.2]
  right_inv u := by by_cases h : u = v <;> simp [h]

private lemma card_subtype_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
  simpa only [Fintype.card_option] using Fintype.card_congr (optionSubtypeNeEquiv v)

private lemma sum_ne_add_self {V : Type*} [Fintype V] [DecidableEq V] (v : V) (f : V → ℝ) :
    ∑ u : V, f u = f v + ∑ w : {w : V // w ≠ v}, f w.1 := by
  rw [← Equiv.sum_comp (optionSubtypeNeEquiv v) f, Fintype.sum_option]
  rfl

private def zeroExtend {V : Type*} (v : V) [DecidableEq V] :
    ({w : V // w ≠ v} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x u := if h : u = v then 0 else x ⟨u, h⟩
  map_add' x y := by ext u; by_cases h : u = v <;> simp [h]
  map_smul' c x := by ext u; by_cases h : u = v <;> simp [h]

private lemma zeroExtend_apply_self {V : Type*} [DecidableEq V] (v : V)
    (x : {w : V // w ≠ v} → ℝ) : zeroExtend v x v = 0 := by simp [zeroExtend]

private lemma zeroExtend_apply_subtype {V : Type*} [DecidableEq V] (v : V)
    (x : {w : V // w ≠ v} → ℝ) (w : {w : V // w ≠ v}) : zeroExtend v x w.1 = x w := by
  simp [zeroExtend, w.2]

private lemma zeroExtend_injective {V : Type*} [DecidableEq V] (v : V) :
    Function.Injective (zeroExtend v) := fun _ _ hxy ↦ by
  ext w; simpa only [zeroExtend_apply_subtype] using congrFun hxy w.1

private lemma dotProduct_zeroExtend {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (x y : {w : V // w ≠ v} → ℝ) :
    zeroExtend v x ⬝ᵥ zeroExtend v y = x ⬝ᵥ y := by
  simp only [dotProduct]; rw [sum_ne_add_self v]
  simp [zeroExtend_apply_self, zeroExtend_apply_subtype]

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun h ↦
    hx (funext fun i ↦ mul_self_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h.symm i
    (Finset.mem_univ i)

private lemma dotProduct_lapMatrix_zeroExtend {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    (x : {w : V // w ≠ v} → ℝ) :
    zeroExtend v x ⬝ᵥ Γ.lapMatrix *ᵥ zeroExtend v x =
      x ⬝ᵥ (Γ.deleteVertex v).lapMatrix *ᵥ x +
        ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) := by
  rw [Γ.dotProduct_lapMatrix_mulVec_eq_half_sum,
    (Γ.deleteVertex v).dotProduct_lapMatrix_mulVec_eq_half_sum]
  simp_rw [sum_ne_add_self v (fun a ↦ ∑ b : V, _), sum_ne_add_self v (fun b ↦ _)]
  simp only [zeroExtend_apply_self, zeroExtend_apply_subtype, Γ.graph.loopless.irrefl v,
    ↓reduceIte, zero_sub, neg_sq, mul_zero, sub_zero, deleteVertex_adj, deleteVertex_sign]
  have hrow :
      ∑ w : {w : V // w ≠ v},
          (if Γ.graph.Adj v w.1 then (Sign.toReal (Γ.sign s(v, w.1)) * x w) ^ 2 else 0) =
        ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : Γ.graph.Adj v w.1
    · simp only [hadj, ↓reduceIte, mul_pow, Sign.toReal_sq, one_mul]
    · simp only [hadj, ↓reduceIte]
  have hcol :
      ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj w.1 v then x w ^ 2 else 0) =
        ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : Γ.graph.Adj v w.1
    · simp only [hadj, hadj.symm, ↓reduceIte]
    · have hadj' : ¬Γ.graph.Adj w.1 v := fun h ↦ hadj h.symm
      simp only [hadj, hadj', ↓reduceIte]
  rw [zero_add, hrow, Finset.sum_add_distrib, hcol]
  ring

private lemma rayleighQuotient_deleteVertex_le_zeroExtend {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    {x : {w : V // w ≠ v} → ℝ} (hx0 : x ≠ 0) :
    rayleighQuotient (Γ.deleteVertex v).lapMatrix x ≤
      rayleighQuotient Γ.lapMatrix (zeroExtend v x) := by
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx0
  rw [rayleighQuotient_def, rayleighQuotient_def, dotProduct_zeroExtend,
    div_le_div_iff_of_pos_right hpos, dotProduct_lapMatrix_zeroExtend]
  have hnonneg : 0 ≤ ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) :=
    Finset.sum_nonneg fun w _ ↦ by split_ifs <;> positivity
  linarith

/-- Vertex-deletion Laplacian eigenvalue interlacing: for any vertex `v` of a finite signed
simple graph `Γ` with `hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V`, the ordered
Laplacian eigenvalues `β` of `Γ - v` satisfy `α_p ≤ β_p + 1 ≤ α_{p+1} + 1`. -/
theorem laplacian_interlacing_deleteVertex {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (v : V)
    (hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ v})) :
    Γ.isHermitian_lapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) ≤
        (Γ.deleteVertex v).isHermitian_lapMatrix.eigenvaluesInc p + 1 ∧
      (Γ.deleteVertex v).isHermitian_lapMatrix.eigenvaluesInc p + 1 ≤
        Γ.isHermitian_lapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) + 1 := by
  let Γ' := Γ.deleteVertex v
  let hA := Γ.isHermitian_lapMatrix
  let hB := Γ'.isHermitian_lapMatrix
  let hB1 := hB.add (Matrix.isHermitian_diagonal (fun _ : {w : V // w ≠ v} ↦ (1 : ℝ)))
  have hup_ray : ∀ x : {w : V // w ≠ v} → ℝ, x ≠ 0 →
      rayleighQuotient Γ.lapMatrix (zeroExtend v x) ≤
        rayleighQuotient (Γ'.lapMatrix + Matrix.diagonal (fun _ ↦ 1)) x := by
    intro x hx0
    have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx0
    rw [rayleighQuotient_def, rayleighQuotient_def, dotProduct_zeroExtend,
      div_le_div_iff_of_pos_right hpos, dotProduct_lapMatrix_zeroExtend]
    have hdiag : x ⬝ᵥ (Matrix.diagonal fun _ : {w : V // w ≠ v} ↦ (1 : ℝ)) *ᵥ x = x ⬝ᵥ x := by
      simp only [dotProduct, mulVec_diagonal, one_mul]
    have hle : ∑ w : {w : V // w ≠ v}, (if Γ.graph.Adj v w.1 then x w ^ 2 else 0) ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs <;> nlinarith [sq_nonneg (x w)]
    rw [Matrix.add_mulVec, dotProduct_add, hdiag]
    linarith
  have hup := eigenvaluesInc_le_of_rayleigh_le hB1 hA (zeroExtend_injective v) hup_ray p
  rw [eigenvaluesInc_add_diagonal_const hB 1 p] at hup
  have hup' : hA.eigenvaluesInc (Fin.cast hcard p.castSucc) ≤ hB.eigenvaluesInc p + 1 :=
    le_trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))) hup
  have hlo := le_eigenvaluesInc_of_le_rayleigh hB hA (zeroExtend_injective v)
    (fun _ hx0 ↦ rayleighQuotient_deleteVertex_le_zeroExtend Γ v hx0) p
  have hlo' : hB.eigenvaluesInc p ≤ hA.eigenvaluesInc (Fin.cast hcard p.succ) :=
    hlo.trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by
      simp only [Fin.val_cast, Fin.val_succ]; omega))))
  exact ⟨hup', by linarith⟩

/-- Universal-vertex deletion Laplacian interlacing: if `u` is adjacent to every other vertex of
`Γ` and `hcard : Fintype.card {w : V // w ≠ u} + 1 = Fintype.card V`, then the shifted Laplacian
eigenvalues `β_p + 1` of `Γ - u` interlace `α` via `α_p ≤ β_p + 1 ≤ α_{p+1}`. -/
theorem laplacian_interlacing_deleteVertex_of_isUniversal {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u : V} (hu : Γ.graph.IsUniversal u)
    (hcard : Fintype.card {w : V // w ≠ u} + 1 = Fintype.card V)
    (p : Fin (Fintype.card {w : V // w ≠ u})) :
    Γ.isHermitian_lapMatrix.eigenvaluesInc (Fin.cast hcard p.castSucc) ≤
        (Γ.deleteVertex u).isHermitian_lapMatrix.eigenvaluesInc p + 1 ∧
      (Γ.deleteVertex u).isHermitian_lapMatrix.eigenvaluesInc p + 1 ≤
        Γ.isHermitian_lapMatrix.eigenvaluesInc (Fin.cast hcard p.succ) := by
  let Γ' := Γ.deleteVertex u
  let hA := Γ.isHermitian_lapMatrix
  let hB := Γ'.isHermitian_lapMatrix
  let hB1 := hB.add (Matrix.isHermitian_diagonal (fun _ : {w : V // w ≠ u} ↦ (1 : ℝ)))
  have hray_eq : ∀ x : {w : V // w ≠ u} → ℝ, x ≠ 0 →
      rayleighQuotient Γ.lapMatrix (zeroExtend u x) =
        rayleighQuotient (Γ'.lapMatrix + Matrix.diagonal (fun _ ↦ 1)) x := by
    intro x _
    rw [rayleighQuotient_def, rayleighQuotient_def, dotProduct_zeroExtend,
      dotProduct_lapMatrix_zeroExtend]
    have hsum : ∑ w : {w : V // w ≠ u}, (if Γ.graph.Adj u w.1 then x w ^ 2 else 0) = x ⬝ᵥ x := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [hu w.2.symm, ↓reduceIte, sq]
    have hdiag : x ⬝ᵥ (Matrix.diagonal fun _ : {w : V // w ≠ u} ↦ (1 : ℝ)) *ᵥ x = x ⬝ᵥ x := by
      simp only [dotProduct, mulVec_diagonal, one_mul]
    rw [hsum, Matrix.add_mulVec, dotProduct_add, hdiag]
  have hup := eigenvaluesInc_le_of_rayleigh_le hB1 hA (zeroExtend_injective u)
    (fun x hx ↦ (hray_eq x hx).le) p
  rw [eigenvaluesInc_add_diagonal_const hB 1 p] at hup
  have hlo := le_eigenvaluesInc_of_le_rayleigh hB1 hA (zeroExtend_injective u)
    (fun x hx ↦ (hray_eq x hx).symm.le) p
  rw [eigenvaluesInc_add_diagonal_const hB 1 p] at hlo
  refine ⟨le_trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))) hup,
    hlo.trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext ?_)))⟩
  simp only [Fin.val_cast, Fin.val_succ]
  omega

private lemma sum_ite_eq_and {V : Type*} [Fintype V] [DecidableEq V] (p q : V) (c : ℝ) :
    ∑ a : V, ∑ b : V, (if a = p ∧ b = q then c else 0) = c := by
  have hinner : ∀ a : V,
      (∑ b : V, if a = p ∧ b = q then c else 0) = if a = p then c else 0 := fun a ↦ by
    by_cases ha : a = p
    · subst ha; simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Quadratic-form identity for deleting an adjacent pair `Γ.graph.Adj u v`:
`x ⬝ᵥ L(Γ) *ᵥ x = x ⬝ᵥ L(Γ - uv) *ᵥ x + (x_u - σ(uv) x_v)^2`. -/
theorem dotProduct_lapMatrix_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V} (huv : Γ.graph.Adj u v)
    (x : V → ℝ) :
    x ⬝ᵥ Γ.lapMatrix *ᵥ x =
      x ⬝ᵥ (Γ.deleteEdge u v).lapMatrix *ᵥ x +
        (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 := by
  have hne : u ≠ v := huv.ne
  rw [Γ.dotProduct_lapMatrix_mulVec_eq_half_sum,
    (Γ.deleteEdge u v).dotProduct_lapMatrix_mulVec_eq_half_sum]
  have hvu_sq : (x v - Sign.toReal (Γ.sign s(v, u)) * x u) ^ 2 =
      (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 := by
    rw [Sym2.eq_swap]
    cases Γ.sign s(u, v) <;> simp <;> ring
  have hsplit : ∀ a b : V,
      (if Γ.graph.Adj a b then (x a - Sign.toReal (Γ.sign s(a, b)) * x b) ^ 2 else 0) =
        (if (Γ.deleteEdge u v).graph.Adj a b then
          (x a - Sign.toReal ((Γ.deleteEdge u v).sign s(a, b)) * x b) ^ 2 else 0) +
          (if a = u ∧ b = v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) +
          (if a = v ∧ b = u then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0) := by
    intro a b
    simp only [deleteEdge_adj]
    by_cases hab : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [huv, hne]
      · simp [huv.symm, hne.symm, hvu_sq]
    · simp only [hab, ne_eq, not_false_eq_true, and_true, deleteEdge_sign]
      have h1 : ¬(a = u ∧ b = v) := fun ⟨ha, hb⟩ ↦ hab (by rw [ha, hb])
      have h2 : ¬(a = v ∧ b = u) := fun ⟨ha, hb⟩ ↦ hab (by rw [ha, hb, Sym2.eq_swap])
      simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_ite_eq_and u v _, sum_ite_eq_and v u _]
  ring

/-- Edge-deletion Laplacian eigenvalue interlacing: deleting an adjacent pair `Γ.graph.Adj u v`
from `Γ` satisfies `β_p ≤ α_p ≤ β_p + 2` for every ascending eigenvalue index `p`. -/
theorem laplacian_interlacing_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u v : V} (huv : Γ.graph.Adj u v)
    (p : Fin (Fintype.card V)) :
    (Γ.deleteEdge u v).isHermitian_lapMatrix.eigenvaluesInc p ≤
        Γ.isHermitian_lapMatrix.eigenvaluesInc p ∧
      Γ.isHermitian_lapMatrix.eigenvaluesInc p ≤
        (Γ.deleteEdge u v).isHermitian_lapMatrix.eigenvaluesInc p + 2 := by
  let Γ' := Γ.deleteEdge u v
  let hA := Γ.isHermitian_lapMatrix
  let hB := Γ'.isHermitian_lapMatrix
  let hB2 := hB.add (Matrix.isHermitian_diagonal (fun _ : V ↦ (2 : ℝ)))
  have hlo_ray : ∀ x : V → ℝ, x ≠ 0 →
      rayleighQuotient Γ'.lapMatrix x ≤ rayleighQuotient Γ.lapMatrix x := by
    intro x hx0
    have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx0
    rw [rayleighQuotient_def, rayleighQuotient_def, div_le_div_iff_of_pos_right hpos,
      dotProduct_lapMatrix_deleteEdge Γ huv x]
    linarith [sq_nonneg (x u - Sign.toReal (Γ.sign s(u, v)) * x v)]
  have hup_ray : ∀ x : V → ℝ, x ≠ 0 →
      rayleighQuotient Γ.lapMatrix x ≤
        rayleighQuotient (Γ'.lapMatrix + Matrix.diagonal (fun _ ↦ 2)) x := by
    intro x hx0
    have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx0
    rw [rayleighQuotient_def, rayleighQuotient_def, div_le_div_iff_of_pos_right hpos,
      dotProduct_lapMatrix_deleteEdge Γ huv x]
    have hsq : (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 ≤ 2 * (x u ^ 2 + x v ^ 2) := by
      have hpos2 : 0 ≤ (x u + Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 := sq_nonneg _
      have hs : Sign.toReal (Γ.sign s(u, v)) ^ 2 = 1 := Sign.toReal_sq _
      nlinarith
    have hpair : x u ^ 2 + x v ^ 2 ≤ x ⬝ᵥ x := by
      have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ mul_self_nonneg (x w)
      rw [Finset.sum_pair huv.ne] at hle
      simpa only [dotProduct, sq] using hle
    have hdiag : x ⬝ᵥ (Matrix.diagonal fun _ : V ↦ (2 : ℝ)) *ᵥ x = 2 * (x ⬝ᵥ x) := by
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [Matrix.add_mulVec, dotProduct_add, hdiag]
    linarith
  have hlo := eigenvaluesInc_le_of_rayleigh_le hA hB (e := LinearMap.id) Function.injective_id
    (fun x hx ↦ by simpa only [LinearMap.id_apply] using hlo_ray x hx) p
  have hup := eigenvaluesInc_le_of_rayleigh_le hB2 hA (e := LinearMap.id) Function.injective_id
    (fun x hx ↦ by simpa only [LinearMap.id_apply] using hup_ray x hx) p
  rw [eigenvaluesInc_add_diagonal_const hB 2 p] at hup
  exact ⟨le_trans (le_of_eq (congrArg hB.eigenvaluesInc (Fin.ext rfl))) hlo,
    le_trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))) hup⟩

end DeletionInterlacing

/-! ### 2. Signed Cycle Interlacing and Path Switching -/

section CycleInterlacing

private lemma pathGraph_adj_castSucc_iff {m : ℕ} {i j : Fin m} :
    (pathGraph (m + 1)).Adj i.castSucc j.castSucc ↔ (pathGraph m).Adj i j := by
  simp [pathGraph_adj]

private lemma fin_sub_val_eq_ite {n : ℕ} (a b : Fin n) :
    (a - b).1 = if b ≤ a then a.1 - b.1 else n + a.1 - b.1 := by
  by_cases h : b ≤ a
  · simp [h, Fin.sub_val_of_le h]
  · simp [h, Fin.coe_sub_iff_lt.mpr (not_le.mp h)]

private lemma cycleGraph_adj_castSucc_iff {m : ℕ} {i j : Fin m} :
    (cycleGraph (m + 1)).Adj i.castSucc j.castSucc ↔ (pathGraph m).Adj i j := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    rw [cycleGraph_adj', pathGraph_adj]
    have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
    have hj : j.1 ≤ k := Nat.le_of_lt_succ j.2
    simp only [fin_sub_val_eq_ite, Fin.le_def, Fin.val_castSucc]
    constructor
    · rintro (hv | hv) <;> split_ifs at hv <;> omega
    · rintro (h | h)
      · right; split_ifs <;> omega
      · left; split_ifs <;> omega

private lemma cycleGraph_adj_zero_last {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  rw [cycleGraph_adj']
  left
  rw [fin_sub_val_eq_ite]
  have hle : ¬ (⟨m - 1, by omega⟩ : Fin m) ≤ ⟨0, by omega⟩ := by simp only [Fin.le_def]; omega
  simp only [hle, ↓reduceIte]
  omega

private lemma cycleGraph_deleteEdge_adj_iff_pathGraph {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ∧ s(i, j) ≠ s(⟨0, by omega⟩, ⟨m - 1, by omega⟩) ↔
      (pathGraph m).Adj i j := by
  rw [cycleGraph_adj', pathGraph_adj]
  have hi : i.1 ≤ m - 1 := by have := i.2; omega
  have hj : j.1 ≤ m - 1 := by have := j.2; omega
  simp only [fin_sub_val_eq_ite, Fin.le_def]
  constructor
  · rintro ⟨hv | hv, hne⟩
    · split_ifs at hv
      · right; omega
      · exact absurd (congr_arg₂ (fun a b ↦ s(a, b))
          (Fin.ext (by dsimp; omega) : i = ⟨0, by omega⟩)
          (Fin.ext (by dsimp; omega) : j = ⟨m - 1, by omega⟩)) hne
    · split_ifs at hv
      · left; omega
      · exact absurd ((Sym2.eq_swap).trans (congr_arg₂ (fun a b ↦ s(a, b))
          (Fin.ext (by dsimp; omega) : j = ⟨0, by omega⟩)
          (Fin.ext (by dsimp; omega) : i = ⟨m - 1, by omega⟩))) hne
  · intro hp
    refine ⟨?_, fun heq ↦ ?_⟩
    · rcases hp with h | h
      · right; split_ifs <;> omega
      · left; split_ifs <;> omega
    · rcases Sym2.eq_iff.mp heq with ⟨hi0, hjlast⟩ | ⟨hilast, hj0⟩
      · have h1 := congrArg Fin.val hi0; have h2 := congrArg Fin.val hjlast; simp at h1 h2; omega
      · have h1 := congrArg Fin.val hilast; have h2 := congrArg Fin.val hj0; simp at h1 h2; omega

private def finCastSuccSubtypeEquiv (m : ℕ) :
    Fin m ≃ {w : Fin (m + 1) // w ≠ Fin.last m} where
  toFun i := ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  invFun w := w.1.castPred w.2
  left_inv i := by ext; simp
  right_inv w := Subtype.ext (Fin.castSucc_castPred w.1 w.2)

/-- For `3 ≤ m`, Laplacian eigenvalue interlacing between a signed cycle `cycleGraph (m + 1)`
and a signed cycle `cycleGraph m` whose edge signs agree on `pathGraph m`:
`α_p - 1 ≤ β_p ≤ α_{p+1} + 2`. -/
theorem laplacian_interlacing_cycleGraph {m : ℕ} (hm : 3 ≤ m)
    (σ₁ : Sym2 (Fin (m + 1)) → Graph.Sign) (σ₂ : Sym2 (Fin m) → Graph.Sign)
    (hσ : ∀ i j : Fin m, (pathGraph m).Adj i j → σ₂ s(i, j) = σ₁ s(i.castSucc, j.castSucc))
    (p : Fin m) :
    (⟨cycleGraph (m + 1), σ₁⟩ :
          SignedSimpleGraph (Fin (m + 1))).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p.castSucc) - 1 ≤
        (⟨cycleGraph m, σ₂⟩ : SignedSimpleGraph (Fin m)).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p) ∧
      (⟨cycleGraph m, σ₂⟩ : SignedSimpleGraph (Fin m)).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p) ≤
        (⟨cycleGraph (m + 1), σ₁⟩ :
            SignedSimpleGraph (Fin (m + 1))).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p.succ) + 2 := by
  let Γ₁ : SignedSimpleGraph (Fin (m + 1)) := ⟨cycleGraph (m + 1), σ₁⟩
  let Γ₂ : SignedSimpleGraph (Fin m) := ⟨cycleGraph m, σ₂⟩
  let H : SignedSimpleGraph (Fin m) := ⟨pathGraph m, fun e ↦ σ₁ (e.map Fin.castSucc)⟩
  let e₁ : H.Iso (Γ₁.deleteVertex (Fin.last m)) :=
    { toEquiv := finCastSuccSubtypeEquiv m
      map_rel_iff' := fun {a b} ↦ by
        simp only [finCastSuccSubtypeEquiv, Equiv.coe_fn_mk, deleteVertex_adj]
        exact cycleGraph_adj_castSucc_iff
      map_sign' := fun {a b} _ ↦ by
        simp only [finCastSuccSubtypeEquiv, Equiv.coe_fn_mk, deleteVertex_sign, H]
        rfl }
  let e₂ : (Γ₂.deleteEdge ⟨0, by omega⟩ ⟨m - 1, by omega⟩).Iso H :=
    { toEquiv := Equiv.refl (Fin m)
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.refl_apply, deleteEdge_adj]
        exact (cycleGraph_deleteEdge_adj_iff_pathGraph hm a b).symm
      map_sign' := fun {a b} hab ↦ by
        simp only [Equiv.refl_apply, deleteEdge_adj, deleteEdge_sign] at hab ⊢
        have hp : (pathGraph m).Adj a b :=
          (cycleGraph_deleteEdge_adj_iff_pathGraph hm a b).mp hab
        exact (hσ a b hp).symm }
  have hcard₁ : Fintype.card {w : Fin (m + 1) // w ≠ Fin.last m} + 1 = Fintype.card (Fin (m + 1)) :=
    card_subtype_ne_add_one (Fin.last m)
  let p₁ : Fin (Fintype.card {w : Fin (m + 1) // w ≠ Fin.last m}) :=
    Fin.cast (Fintype.card_congr e₁.toEquiv) (Fin.cast (Fintype.card_fin m).symm p)
  have hdel₁ := laplacian_interlacing_deleteVertex Γ₁ (Fin.last m) hcard₁ p₁
  have hiso₁ := e₁.eigenvaluesInc_lapMatrix_eq p₁
  have hdel₂ := laplacian_interlacing_deleteEdge Γ₂ (cycleGraph_adj_zero_last hm)
    (Fin.cast (Fintype.card_fin m).symm p)
  have hiso₂ := e₂.eigenvaluesInc_lapMatrix_eq (Fin.cast (Fintype.card_fin m).symm p)
  rw [show Fin.cast (Fintype.card_congr e₁.toEquiv).symm p₁ =
      Fin.cast (Fintype.card_fin m).symm p from Fin.ext rfl] at hiso₁
  rw [show Fin.cast (Fintype.card_congr e₂.toEquiv).symm
      (Fin.cast (Fintype.card_fin m).symm p) =
      Fin.cast (Fintype.card_fin m).symm p from Fin.ext rfl] at hiso₂
  rw [show Fin.cast hcard₁ p₁.castSucc =
      Fin.cast (Fintype.card_fin _).symm p.castSucc from Fin.ext rfl,
    show Fin.cast hcard₁ p₁.succ =
      Fin.cast (Fintype.card_fin _).symm p.succ from Fin.ext rfl] at hdel₁
  exact ⟨by linarith [hdel₁.1, hiso₁, hiso₂, hdel₂.1],
    by linarith [hdel₁.2, hiso₁, hiso₂, hdel₂.2]⟩

/-- Recursive vertex-switching assignment on `Fin n` that makes every edge of `pathGraph n`
positive. -/
def pathToPosSwitch (n : ℕ) (σ : Sym2 (Fin n) → Graph.Sign) (i : Fin n) : Graph.Sign :=
  Nat.rec (motive := fun _ ↦ Graph.Sign) .pos
    (fun k acc ↦ if h : k + 1 < n then
      Sign.mul acc (σ s(⟨k, Nat.lt_of_succ_lt h⟩, ⟨k + 1, h⟩))
    else .pos) i.1

/-- Recurrence relation for `pathToPosSwitch` along adjacent path indices `k` and `k + 1`. -/
theorem pathToPosSwitch_succ {n : ℕ} (σ : Sym2 (Fin n) → Graph.Sign) {k : ℕ} (hk : k + 1 < n) :
    pathToPosSwitch n σ ⟨k + 1, hk⟩ =
      Sign.mul (pathToPosSwitch n σ ⟨k, Nat.lt_of_succ_lt hk⟩)
        (σ s(⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩)) := by
  simp [pathToPosSwitch, hk]

private lemma pathToPosSwitch_step {n : ℕ} (σ : Sym2 (Fin n) → Graph.Sign) {i j : Fin n}
    (hij : i.1 + 1 = j.1) :
    pathToPosSwitch n σ j = Sign.mul (pathToPosSwitch n σ i) (σ s(i, j)) := by
  have hlt : i.1 + 1 < n := hij ▸ j.2
  have hj : j = ⟨i.1 + 1, hlt⟩ := Fin.ext hij.symm
  have hsucc := pathToPosSwitch_succ σ hlt
  have hi : (⟨i.1, Nat.lt_of_succ_lt hlt⟩ : Fin n) = i := Fin.ext rfl
  rwa [← hj, hi] at hsucc

/-- Switching any signed graph on `Fin n` by `pathToPosSwitch` assigns `.pos` to every edge of
`pathGraph n`. -/
theorem sign_switch_pathToPosSwitch {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Sym2 (Fin n) → Graph.Sign) {i j : Fin n} (hadj : (pathGraph n).Adj i j) :
    ((⟨G, σ⟩ : SignedSimpleGraph (Fin n)).switch (pathToPosSwitch n σ)).sign s(i, j) = .pos := by
  rw [sign_switch_apply]
  change Sign.mul (pathToPosSwitch n σ i) (Sign.mul (σ s(i, j)) (pathToPosSwitch n σ j)) = .pos
  rcases pathGraph_adj.mp hadj with h | h
  · rw [pathToPosSwitch_step σ h]
    cases pathToPosSwitch n σ i <;> cases σ s(i, j) <;> rfl
  · rw [pathToPosSwitch_step σ h, Sym2.eq_swap (a := i) (b := j)]
    cases pathToPosSwitch n σ j <;> cases σ s(j, i) <;> rfl

/-- Arbitrary-signature Laplacian eigenvalue interlacing for signed cycles: for any `3 ≤ m` and
any signatures `σ₁, σ₂` on `cycleGraph (m + 1)` and `cycleGraph m`,
`α_p - 1 ≤ β_p ≤ α_{p+1} + 2`. -/
theorem laplacian_interlacing_cycleGraph_arbitrary {m : ℕ} (hm : 3 ≤ m)
    (σ₁ : Sym2 (Fin (m + 1)) → Graph.Sign) (σ₂ : Sym2 (Fin m) → Graph.Sign) (p : Fin m) :
    (⟨cycleGraph (m + 1), σ₁⟩ :
          SignedSimpleGraph (Fin (m + 1))).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p.castSucc) - 1 ≤
        (⟨cycleGraph m, σ₂⟩ : SignedSimpleGraph (Fin m)).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p) ∧
      (⟨cycleGraph m, σ₂⟩ : SignedSimpleGraph (Fin m)).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p) ≤
        (⟨cycleGraph (m + 1), σ₁⟩ :
            SignedSimpleGraph (Fin (m + 1))).isHermitian_lapMatrix.eigenvaluesInc
          (Fin.cast (Fintype.card_fin _).symm p.succ) + 2 := by
  let Γ₁ : SignedSimpleGraph (Fin (m + 1)) := ⟨cycleGraph (m + 1), σ₁⟩
  let Γ₂ : SignedSimpleGraph (Fin m) := ⟨cycleGraph m, σ₂⟩
  let α₁ := pathToPosSwitch (m + 1) σ₁
  let α₂ := pathToPosSwitch m σ₂
  let Γ₁' := Γ₁.switch α₁
  let Γ₂' := Γ₂.switch α₂
  have hσ : ∀ i j : Fin m, (pathGraph m).Adj i j →
      Γ₂'.sign s(i, j) = Γ₁'.sign s(i.castSucc, j.castSucc) := fun i j hij ↦ by
    rw [sign_switch_pathToPosSwitch (cycleGraph m) σ₂ hij,
      sign_switch_pathToPosSwitch (cycleGraph (m + 1)) σ₁ (pathGraph_adj_castSucc_iff.mpr hij)]
  have hthm := laplacian_interlacing_cycleGraph hm Γ₁'.sign Γ₂'.sign hσ p
  rw [Matrix.IsHermitian.eigenvaluesInc_congr (A := (⟨cycleGraph (m + 1), Γ₁'.sign⟩ :
      SignedSimpleGraph (Fin (m + 1))).lapMatrix) (B := Γ₁'.lapMatrix) rfl
      _ Γ₁'.isHermitian_lapMatrix,
    Matrix.IsHermitian.eigenvaluesInc_congr (A := (⟨cycleGraph m, Γ₂'.sign⟩ :
      SignedSimpleGraph (Fin m)).lapMatrix) (B := Γ₂'.lapMatrix) rfl
      _ Γ₂'.isHermitian_lapMatrix] at hthm
  have hsw₁ := Γ₁.eigenvaluesInc_lapMatrix_switch α₁
  have hsw₂ := Γ₂.eigenvaluesInc_lapMatrix_switch α₂
  refine ⟨?_, ?_⟩
  · linarith [hthm.1, hsw₁ (Fin.cast (Fintype.card_fin _).symm p.castSucc),
      hsw₂ (Fin.cast (Fintype.card_fin _).symm p)]
  · linarith [hthm.2, hsw₁ (Fin.cast (Fintype.card_fin _).symm p.succ),
      hsw₂ (Fin.cast (Fintype.card_fin _).symm p)]

end CycleInterlacing

/-! ### 3. Bounded-Extremum Extension Counterexamples and Sharp Repair -/

section BoundedExtremumErratum

private lemma indicator_zero_image_eq (c : ℝ) :
    {(if γ = (0 : Fin 1 → ℝ) then c else 0) | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = {0} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  exact ⟨fun ⟨γ, hγ, hr⟩ ↦ by simpa [hγ] using hr.symm,
    fun hr ↦ ⟨fun _ ↦ 1, hne, by simp [hne, hr]⟩⟩

private lemma indicator_zero_varying_witness (c : ℝ) :
    let f : (Fin 1 → ℝ) → ℝ := fun γ ↦ if γ = 0 then c else 0
    ∃ v₀ : Fin 2 → ℝ, v₀ ≠ 0 ∧ f (fun i ↦ v₀ i.castSucc) = c := by
  intro f
  let v₀ : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hv₀ : v₀ ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [v₀] at h1
  have hproj : (fun i : Fin 1 ↦ v₀ i.castSucc) = 0 := by ext i; fin_cases i; simp [v₀]
  exact ⟨v₀, hv₀, by rw [hproj]; simp [f]⟩

/-- Counterexample showing that for a bounded function `f : (Fin 1 → ℝ) → ℝ` and fixed `a ≠ 0`,
`sSup {f γ | γ ≠ 0}` need not equal `sSup {f γ | γ ≠ 0 ∨ a ≠ 0}` because `γ = 0` is excluded on
the left-hand side and admitted on the right-hand side. -/
theorem exists_bounded_sSup_ne_extended_fixed :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (a : ℝ), (∃ C : ℝ, ∀ γ, |f γ| ≤ C) ∧
      sSup {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} ≠
        sSup {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0 ∨ a ≠ 0)} := by
  let f : (Fin 1 → ℝ) → ℝ := fun γ ↦ if γ = 0 then 1 else 0
  refine ⟨f, 1, ⟨1, fun γ ↦ by by_cases h : γ = 0 <;> simp [f, h]⟩, ?_⟩
  have h0 : sSup {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = 0 := by
    rw [show {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = {0} from indicator_zero_image_eq 1,
      csSup_singleton]
  have hbdd : BddAbove {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0 ∨ (1 : ℝ) ≠ 0)} :=
    ⟨1, fun r ⟨γ, _, hr⟩ ↦ hr ▸ by by_cases h : γ = 0 <;> simp [f, h]⟩
  have h1 : 1 ≤ sSup {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0 ∨ (1 : ℝ) ≠ 0)} :=
    le_csSup hbdd ⟨0, Or.inr one_ne_zero, by simp [f]⟩
  rw [h0]; linarith

/-- Counterexample showing that for a bounded function `f : (Fin 1 → ℝ) → ℝ` and fixed `a ≠ 0`,
`sInf {f γ | γ ≠ 0}` need not equal `sInf {f γ | γ ≠ 0 ∨ a ≠ 0}`. -/
theorem exists_bounded_sInf_ne_extended_fixed :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (a : ℝ), (∃ C : ℝ, ∀ γ, |f γ| ≤ C) ∧
      sInf {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} ≠
        sInf {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0 ∨ a ≠ 0)} := by
  let f : (Fin 1 → ℝ) → ℝ := fun γ ↦ if γ = 0 then -1 else 0
  refine ⟨f, 1, ⟨1, fun γ ↦ by by_cases h : γ = 0 <;> simp [f, h]⟩, ?_⟩
  have h0 : sInf {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = 0 := by
    rw [show {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = {0} from indicator_zero_image_eq (-1),
      csInf_singleton]
  have hbdd : BddBelow {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0 ∨ (1 : ℝ) ≠ 0)} :=
    ⟨-1, fun r ⟨γ, _, hr⟩ ↦ hr ▸ by by_cases h : γ = 0 <;> simp [f, h]⟩
  have h1 : sInf {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0 ∨ (1 : ℝ) ≠ 0)} ≤ -1 :=
    csInf_le hbdd ⟨0, Or.inr one_ne_zero, by simp [f]⟩
  rw [h0]; linarith

/-- Counterexample showing that for a bounded function `f : (Fin 1 → ℝ) → ℝ`, `sSup {f γ | γ ≠ 0}`
need not equal the supremum over nonzero `v : Fin 2 → ℝ` restricting to `Fin 1`. -/
theorem exists_bounded_sSup_ne_extended_varying :
    ∃ f : (Fin 1 → ℝ) → ℝ, (∃ C : ℝ, ∀ γ, |f γ| ≤ C) ∧
      sSup {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} ≠
        sSup {f (fun i ↦ v i.castSucc) | (v : Fin 2 → ℝ) (_ : v ≠ 0)} := by
  let f : (Fin 1 → ℝ) → ℝ := fun γ ↦ if γ = 0 then 1 else 0
  refine ⟨f, ⟨1, fun γ ↦ by by_cases h : γ = 0 <;> simp [f, h]⟩, ?_⟩
  have h0 : sSup {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = 0 := by
    rw [show {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = {0} from indicator_zero_image_eq 1,
      csSup_singleton]
  have hbdd : BddAbove {f (fun i ↦ v i.castSucc) | (v : Fin 2 → ℝ) (_ : v ≠ 0)} :=
    ⟨1, fun r ⟨v, _, hr⟩ ↦ hr ▸ by by_cases h : (fun i : Fin 1 ↦ v i.castSucc) = 0 <;> simp [f, h]⟩
  obtain ⟨v₀, hv₀, hv₀eq⟩ := indicator_zero_varying_witness 1
  have h1 : 1 ≤ sSup {f (fun i ↦ v i.castSucc) | (v : Fin 2 → ℝ) (_ : v ≠ 0)} :=
    le_csSup hbdd ⟨v₀, hv₀, hv₀eq⟩
  rw [h0]; linarith

/-- Counterexample showing that for a bounded function `f : (Fin 1 → ℝ) → ℝ`, `sInf {f γ | γ ≠ 0}`
need not equal the infimum over nonzero `v : Fin 2 → ℝ` restricting to `Fin 1`. -/
theorem exists_bounded_sInf_ne_extended_varying :
    ∃ f : (Fin 1 → ℝ) → ℝ, (∃ C : ℝ, ∀ γ, |f γ| ≤ C) ∧
      sInf {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} ≠
        sInf {f (fun i ↦ v i.castSucc) | (v : Fin 2 → ℝ) (_ : v ≠ 0)} := by
  let f : (Fin 1 → ℝ) → ℝ := fun γ ↦ if γ = 0 then -1 else 0
  refine ⟨f, ⟨1, fun γ ↦ by by_cases h : γ = 0 <;> simp [f, h]⟩, ?_⟩
  have h0 : sInf {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = 0 := by
    rw [show {f γ | (γ : Fin 1 → ℝ) (_ : γ ≠ 0)} = {0} from indicator_zero_image_eq (-1),
      csInf_singleton]
  have hbdd : BddBelow {f (fun i ↦ v i.castSucc) | (v : Fin 2 → ℝ) (_ : v ≠ 0)} :=
    ⟨-1, fun r ⟨v, _, hr⟩ ↦ hr ▸ by by_cases h : (fun i : Fin 1 ↦ v i.castSucc) = 0 <;> simp [f, h]⟩
  obtain ⟨v₀, hv₀, hv₀eq⟩ := indicator_zero_varying_witness (-1)
  have h1 : sInf {f (fun i ↦ v i.castSucc) | (v : Fin 2 → ℝ) (_ : v ≠ 0)} ≤ -1 :=
    csInf_le hbdd ⟨v₀, hv₀, hv₀eq⟩
  rw [h0]; linarith

private lemma sSup_sInf_eq_of_subset_insert_zero {S₀ S : Set ℝ} {z : ℝ}
    (hne : S₀.Nonempty) (hup : BddAbove (insert z S₀)) (hlo : BddBelow (insert z S₀))
    (h0 : sInf S₀ ≤ z ∧ z ≤ sSup S₀) (hsub₁ : S₀ ⊆ S) (hsub₂ : S ⊆ insert z S₀) :
    sSup S₀ = sSup S ∧ sInf S₀ = sInf S := by
  have hSne : S.Nonempty := hne.mono hsub₁
  have hSup : BddAbove S := hup.mono hsub₂
  have hSlo : BddBelow S := hlo.mono hsub₂
  have hS₀up : BddAbove S₀ := hup.mono (Set.subset_insert z S₀)
  have hS₀lo : BddBelow S₀ := hlo.mono (Set.subset_insert z S₀)
  refine ⟨le_antisymm (csSup_le_csSup hSup hne hsub₁) (csSup_le hSne fun r hr ↦ ?_),
    le_antisymm (le_csInf hSne fun r hr ↦ ?_) (csInf_le_csInf hSlo hne hsub₁)⟩
  · rcases hsub₂ hr with rfl | hr₀
    · exact h0.2
    · exact le_csSup hS₀up hr₀
  · rcases hsub₂ hr with rfl | hr₀
    · exact h0.1
    · exact csInf_le hS₀lo hr₀

/-- Sharp repair for the bounded-extremum extension lemma: for `0 < m`, any bounded function
`f : (Fin m → ℝ) → ℝ` satisfying `sInf {f γ | γ ≠ 0} ≤ f 0 ≤ sSup {f γ | γ ≠ 0}` has identical
suprema and infima over `{γ | γ ≠ 0}`, `{γ | γ ≠ 0 ∨ a ≠ 0}` (for every fixed `a`), and the
projections of `{v : Fin (m + 1) → ℝ | v ≠ 0}`. -/
theorem sSup_and_sInf_extended_eq_of_zero_mem {m : ℕ} (hm : 0 < m)
    {f : (Fin m → ℝ) → ℝ} (hup : BddAbove (Set.range f)) (hlo : BddBelow (Set.range f))
    (h0 : sInf {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)} ≤ f 0 ∧
      f 0 ≤ sSup {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)}) :
    (∀ a : ℝ,
      sSup {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)} =
        sSup {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0 ∨ a ≠ 0)} ∧
      sInf {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)} =
        sInf {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0 ∨ a ≠ 0)}) ∧
    sSup {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)} =
      sSup {f (fun i ↦ v i.castSucc) | (v : Fin (m + 1) → ℝ) (_ : v ≠ 0)} ∧
    sInf {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)} =
      sInf {f (fun i ↦ v i.castSucc) | (v : Fin (m + 1) → ℝ) (_ : v ≠ 0)} := by
  let S₀ : Set ℝ := {f γ | (γ : Fin m → ℝ) (_ : γ ≠ 0)}
  have hne : S₀.Nonempty := by
    let γ₀ : Fin m → ℝ := fun _ ↦ 1
    exact ⟨f γ₀, γ₀, fun h ↦ by have hval := congrFun h ⟨0, hm⟩; simp [γ₀] at hval, rfl⟩
  have hsubR : insert (f 0) S₀ ⊆ Set.range f :=
    Set.insert_subset (Set.mem_range_self 0) fun _ ⟨γ, _, hr⟩ ↦ ⟨γ, hr⟩
  refine ⟨fun a ↦ sSup_sInf_eq_of_subset_insert_zero hne (hup.mono hsubR) (hlo.mono hsubR) h0
    (fun _ ⟨γ, hγ, hr⟩ ↦ ⟨γ, Or.inl hγ, hr⟩) (fun _ ⟨γ, _, hr⟩ ↦ by
      by_cases hγ : γ = 0
      · exact Or.inl (by rw [← hr, hγ])
      · exact Or.inr ⟨γ, hγ, hr⟩), ?_⟩
  refine sSup_sInf_eq_of_subset_insert_zero hne (hup.mono hsubR) (hlo.mono hsubR) h0 ?_ ?_
  · rintro _ ⟨γ, hγ, hr⟩
    let v : Fin (m + 1) → ℝ := fun j ↦ if h : j.1 < m then γ ⟨j.1, h⟩ else 0
    have hv : v ≠ 0 := fun hv0 ↦ hγ (funext fun i ↦ by
      have hi := congrFun hv0 i.castSucc; simpa [v, i.2] using hi)
    exact ⟨v, hv, by rwa [show (fun i : Fin m ↦ v i.castSucc) = γ from
      funext fun i ↦ by simp [v, i.2]]⟩
  · rintro _ ⟨v, _, hr⟩
    by_cases hγ : (fun i : Fin m ↦ v i.castSucc) = 0
    · exact Or.inl (by rw [← hr, hγ])
    · exact Or.inr ⟨fun i ↦ v i.castSucc, hγ, hr⟩

end BoundedExtremumErratum

/-! ### 4. Pendant-Vertex, Path, and Star Interlacing -/

section PendantPathStar

private def pendantExtend {V : Type*} [DecidableEq V] (u : V) (v : {w : V // w ≠ u}) (s : ℝ) :
    ({w : V // w ≠ u} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x w := if h : w = u then s * x v else x ⟨w, h⟩
  map_add' x y := by ext w; by_cases h : w = u <;> simp [h, mul_add]
  map_smul' c x := by ext w; by_cases h : w = u <;> simp [h]; ring

private lemma pendantExtend_apply_self {V : Type*} [DecidableEq V] (u : V)
    (v : {w : V // w ≠ u}) (s : ℝ) (x : {w : V // w ≠ u} → ℝ) :
    pendantExtend u v s x u = s * x v := by simp [pendantExtend]

private lemma pendantExtend_apply_subtype {V : Type*} [DecidableEq V] (u : V)
    (v : {w : V // w ≠ u}) (s : ℝ) (x : {w : V // w ≠ u} → ℝ) (w : {w : V // w ≠ u}) :
    pendantExtend u v s x w.1 = x w := by simp [pendantExtend, w.2]

private lemma pendantExtend_injective {V : Type*} [DecidableEq V] (u : V)
    (v : {w : V // w ≠ u}) (s : ℝ) : Function.Injective (pendantExtend u v s) := fun _ _ hxy ↦ by
  ext w; simpa only [pendantExtend_apply_subtype] using congrFun hxy w.1

private lemma dotProduct_pendantExtend_ge {V : Type*} [Fintype V] [DecidableEq V] (u : V)
    (v : {w : V // w ≠ u}) (s : ℝ) (x : {w : V // w ≠ u} → ℝ) :
    x ⬝ᵥ x ≤ pendantExtend u v s x ⬝ᵥ pendantExtend u v s x := by
  simp only [dotProduct]; rw [sum_ne_add_self u]
  simp only [pendantExtend_apply_self, pendantExtend_apply_subtype]
  linarith [mul_self_nonneg (s * x v)]

private lemma dotProduct_lapMatrix_pendantExtend {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u : V} (v : {w : V // w ≠ u})
    (hnb : ∀ w : V, Γ.graph.Adj u w ↔ w = v.1) (x : {w : V // w ≠ u} → ℝ) :
    pendantExtend u v (Sign.toReal (Γ.sign s(u, v.1))) x ⬝ᵥ Γ.lapMatrix *ᵥ
        pendantExtend u v (Sign.toReal (Γ.sign s(u, v.1))) x =
      x ⬝ᵥ (Γ.deleteVertex u).lapMatrix *ᵥ x := by
  let s := Sign.toReal (Γ.sign s(u, v.1))
  rw [Γ.dotProduct_lapMatrix_mulVec_eq_half_sum,
    (Γ.deleteVertex u).dotProduct_lapMatrix_mulVec_eq_half_sum]
  simp_rw [sum_ne_add_self u (fun a ↦ ∑ b : V, _), sum_ne_add_self u (fun b ↦ _)]
  simp only [pendantExtend_apply_self, pendantExtend_apply_subtype, Γ.graph.loopless.irrefl u,
    ↓reduceIte, deleteVertex_adj, deleteVertex_sign]
  have hrow :
      ∑ w : {w : V // w ≠ u},
          (if Γ.graph.Adj u w.1 then (s * x v - Sign.toReal (Γ.sign s(u, w.1)) * x w) ^ 2 else 0) =
        0 := Finset.sum_eq_zero fun w _ ↦ by
    by_cases hadj : Γ.graph.Adj u w.1
    · have hw : w = v := Subtype.ext ((hnb w.1).mp hadj)
      rw [hw]
      simp [s]
    · simp only [hadj, ↓reduceIte]
  have hzero :
      ∑ w : {w : V // w ≠ u},
          (if Γ.graph.Adj w.1 u then
            (x w - Sign.toReal (Γ.sign s(w.1, u)) * (s * x v)) ^ 2
          else 0) = 0 := Finset.sum_eq_zero fun w _ ↦ by
    by_cases hadj : Γ.graph.Adj w.1 u
    · have hw : w = v := Subtype.ext ((hnb w.1).mp hadj.symm)
      have hadj' : Γ.graph.Adj v.1 u := hw ▸ hadj
      rw [hw]
      have hsq : Sign.toReal (Γ.sign s(v.1, u)) * s = 1 := by
        rw [Sym2.eq_swap]; exact Sign.toReal_mul_self _
      simp only [hadj', ↓reduceIte]
      rw [← mul_assoc, hsq, one_mul, sub_self, zero_pow two_ne_zero]
    · simp only [hadj, ↓reduceIte]
  rw [zero_add, hrow, zero_add, Finset.sum_add_distrib, hzero, zero_add]

/-- Pendant-vertex deletion Laplacian interlacing: if `u` has degree `1` in `Γ`, then the ordered
Laplacian eigenvalues of `Γ - u` single-step interlace those of `Γ`. -/
theorem laplacian_interlacing_deleteVertex_degree_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] {u : V} (hdeg : Γ.graph.degree u = 1) :
    Matrix.StepInterlaces (Γ.deleteVertex u).isHermitian_lapMatrix Γ.isHermitian_lapMatrix := by
  obtain ⟨v₀, hv₀, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hnb : ∀ w : V, Γ.graph.Adj u w ↔ w = v₀ := fun w ↦
    ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv₀⟩
  have huv₀ : Γ.graph.Adj u v₀ := (hnb v₀).mpr rfl
  let v : {w : V // w ≠ u} := ⟨v₀, huv₀.ne.symm⟩
  let s : ℝ := Sign.toReal (Γ.sign s(u, v.1))
  let e₁ := pendantExtend u v s
  have hlow : ∀ x : {w : V // w ≠ u} → ℝ, x ≠ 0 →
      rayleighQuotient Γ.lapMatrix (e₁ x) ≤
        rayleighQuotient (Γ.deleteVertex u).lapMatrix x := by
    intro x hx0
    have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx0
    have hnum_nonneg : 0 ≤ x ⬝ᵥ (Γ.deleteVertex u).lapMatrix *ᵥ x := by
      simpa only [star_trivial] using
        (Γ.deleteVertex u).posSemidef_lapMatrix.dotProduct_mulVec_nonneg x
    rw [rayleighQuotient_def, rayleighQuotient_def,
      dotProduct_lapMatrix_pendantExtend Γ v hnb x]
    exact div_le_div_of_nonneg_left hnum_nonneg hpos (dotProduct_pendantExtend_ge u v s x)
  have hinter := Matrix.Interlaces.of_rayleighQuotient_bounds
    (Γ.deleteVertex u).isHermitian_lapMatrix Γ.isHermitian_lapMatrix
    (pendantExtend_injective u v s) (zeroExtend_injective u) hlow
    (fun _ hx0 ↦ rayleighQuotient_deleteVertex_le_zeroExtend Γ u hx0)
  exact (Matrix.stepInterlaces_iff_card_succ_eq_and_interlaces
    (Γ.deleteVertex u).isHermitian_lapMatrix Γ.isHermitian_lapMatrix).mpr
    ⟨card_subtype_ne_add_one u, hinter⟩

private lemma stepInterlaces_of_switch_iso {V W U : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    {Γ₁ : SignedSimpleGraph V} {Γ₂ : SignedSimpleGraph W} {Γ₀ : SignedSimpleGraph U}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj] [DecidableRel Γ₀.graph.Adj]
    (α₁ : V → Graph.Sign) (α₂ : W → Graph.Sign)
    (e : Γ₀.Iso (Γ₂.switch α₂))
    (hstep : Matrix.StepInterlaces Γ₀.isHermitian_lapMatrix (Γ₁.switch α₁).isHermitian_lapMatrix) :
    Matrix.StepInterlaces Γ₂.isHermitian_lapMatrix Γ₁.isHermitian_lapMatrix := by
  rw [Matrix.stepInterlaces_iff]
  have hcard : Fintype.card W + 1 = Fintype.card V := by
    have h1 := hstep.card_succ_eq; have h2 := Fintype.card_congr e.toEquiv; omega
  refine ⟨hcard, fun i ↦ ?_⟩
  have hsw₁ := Γ₁.eigenvaluesInc_lapMatrix_switch α₁
  have hsw₂ := Γ₂.eigenvaluesInc_lapMatrix_switch α₂
  have hiso := e.eigenvaluesInc_lapMatrix_eq i
  have hj := hstep.2 (Fin.cast (Fintype.card_congr e.toEquiv).symm i)
  rw [← hsw₂ i, hiso, ← hsw₁, ← hsw₁]
  exact ⟨(le_of_eq (congrArg _ (Fin.ext rfl))).trans hj.1,
    hj.2.trans (le_of_eq (congrArg _ (Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]))))⟩

/-- Signed path Laplacian interlacing: for any `m` and arbitrary edge signatures `σ₁` and `σ₂`,
the Laplacian eigenvalues of `(pathGraph m, σ₂)` single-step interlace those of
`(pathGraph (m + 1), σ₁)`. -/
theorem laplacian_interlacing_pathGraph (m : ℕ)
    (σ₁ : Sym2 (Fin (m + 1)) → Graph.Sign) (σ₂ : Sym2 (Fin m) → Graph.Sign) :
    Matrix.StepInterlaces
      (⟨pathGraph m, σ₂⟩ : SignedSimpleGraph (Fin m)).isHermitian_lapMatrix
      (⟨pathGraph (m + 1), σ₁⟩ : SignedSimpleGraph (Fin (m + 1))).isHermitian_lapMatrix := by
  cases m with
  | zero => exact ⟨by simp, fun i ↦ i.elim0⟩
  | succ k =>
    let Γ₁ : SignedSimpleGraph (Fin (k + 2)) := ⟨pathGraph (k + 2), σ₁⟩
    let Γ₂ : SignedSimpleGraph (Fin (k + 1)) := ⟨pathGraph (k + 1), σ₂⟩
    let α₁ := pathToPosSwitch (k + 2) σ₁
    let α₂ := pathToPosSwitch (k + 1) σ₂
    have hdeg : (Γ₁.switch α₁).graph.degree (Fin.last (k + 1)) = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      refine ⟨⟨k, by omega⟩, by dsimp only; rw [graph_switch, pathGraph_adj]; right; simp,
        fun w hw ↦ ?_⟩
      rw [graph_switch, pathGraph_adj] at hw
      ext; dsimp
      rcases hw with h | h <;> simp only [Fin.val_last] at h <;> omega
    have hstep := laplacian_interlacing_deleteVertex_degree_one (Γ₁.switch α₁) hdeg
    let e : ((Γ₁.switch α₁).deleteVertex (Fin.last (k + 1))).Iso (Γ₂.switch α₂) :=
      { toEquiv := (finCastSuccSubtypeEquiv (k + 1)).symm
        map_rel_iff' := fun {a b} ↦ by
          obtain ⟨i, rfl⟩ := (finCastSuccSubtypeEquiv (k + 1)).surjective a
          obtain ⟨j, rfl⟩ := (finCastSuccSubtypeEquiv (k + 1)).surjective b
          change (pathGraph (k + 1)).Adj i j ↔ (pathGraph (k + 2)).Adj i.castSucc j.castSucc
          exact pathGraph_adj_castSucc_iff.symm
        map_sign' := fun {a b} hab ↦ by
          obtain ⟨i, rfl⟩ := (finCastSuccSubtypeEquiv (k + 1)).surjective a
          obtain ⟨j, rfl⟩ := (finCastSuccSubtypeEquiv (k + 1)).surjective b
          change (pathGraph (k + 2)).Adj i.castSucc j.castSucc at hab
          change (Γ₂.switch α₂).sign s(i, j) = (Γ₁.switch α₁).sign s(i.castSucc, j.castSucc)
          have hij : (pathGraph (k + 1)).Adj i j := pathGraph_adj_castSucc_iff.mp hab
          rw [sign_switch_pathToPosSwitch (pathGraph (k + 1)) σ₂ hij,
            sign_switch_pathToPosSwitch (pathGraph (k + 2)) σ₁ hab] }
    exact stepInterlaces_of_switch_iso α₁ α₂ e hstep

/-- Decidable adjacency relation for `completeBipartiteGraph V W`. -/
local instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private def starToPosSwitch {k : ℕ} (σ : Sym2 (Fin 1 ⊕ Fin k) → Graph.Sign) :
    Fin 1 ⊕ Fin k → Graph.Sign
  | Sum.inl _ => .pos
  | Sum.inr j => σ s(Sum.inl 0, Sum.inr j)

private lemma sign_switch_starToPosSwitch {k : ℕ} (σ : Sym2 (Fin 1 ⊕ Fin k) → Graph.Sign)
    {a b : Fin 1 ⊕ Fin k} (hab : (completeBipartiteGraph (Fin 1) (Fin k)).Adj a b) :
    ((⟨completeBipartiteGraph (Fin 1) (Fin k), σ⟩ :
        SignedSimpleGraph (Fin 1 ⊕ Fin k)).switch (starToPosSwitch σ)).sign s(a, b) = .pos := by
  rw [sign_switch_apply]
  rcases a with x | i <;> rcases b with y | j
  · simp at hab
  · have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    change Sign.mul (starToPosSwitch σ (Sum.inl 0))
      (Sign.mul (σ s(Sum.inl 0, Sum.inr j)) (starToPosSwitch σ (Sum.inr j))) = .pos
    simp only [starToPosSwitch]
    cases σ s(Sum.inl 0, Sum.inr j) <;> rfl
  · have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    rw [Sym2.eq_swap (a := Sum.inr i) (b := Sum.inl 0)]
    change Sign.mul (starToPosSwitch σ (Sum.inr i))
      (Sign.mul (σ s(Sum.inl 0, Sum.inr i)) (starToPosSwitch σ (Sum.inl 0))) = .pos
    simp only [starToPosSwitch]
    cases σ s(Sum.inl 0, Sum.inr i) <;> rfl
  · simp at hab

private def starDeleteEquiv {m : ℕ} (hm : 1 ≤ m) :
    {w : Fin 1 ⊕ Fin m // w ≠ Sum.inr ⟨m - 1, by omega⟩} ≃ Fin 1 ⊕ Fin (m - 1) where
  toFun
    | ⟨Sum.inl x, _⟩ => Sum.inl x
    | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j.1, by
      have hne : j.1 ≠ m - 1 := fun heq ↦ hj (congrArg Sum.inr (Fin.ext heq))
      have hjlt := j.2; omega⟩
  invFun
    | Sum.inl x => ⟨Sum.inl x, by simp⟩
    | Sum.inr j => ⟨Sum.inr ⟨j.1, by have hjlt := j.2; omega⟩, fun h ↦ by
      have hval := congrArg Fin.val (Sum.inr.inj h); simp only at hval
      have hjlt := j.2; omega⟩
  left_inv w := by rcases w with ⟨x | j, hw⟩ <;> simp
  right_inv y := by rcases y with x | j <;> simp

/-- Signed star Laplacian interlacing: for `1 ≤ m` and arbitrary edge signatures `σ₁` and `σ₂`,
the Laplacian eigenvalues of `(completeBipartiteGraph (Fin 1) (Fin (m - 1)), σ₂)` single-step
interlace those of `(completeBipartiteGraph (Fin 1) (Fin m), σ₁)`. -/
theorem laplacian_interlacing_starGraph {m : ℕ} (hm : 1 ≤ m)
    (σ₁ : Sym2 (Fin 1 ⊕ Fin m) → Graph.Sign)
    (σ₂ : Sym2 (Fin 1 ⊕ Fin (m - 1)) → Graph.Sign) :
    Matrix.StepInterlaces
      (⟨completeBipartiteGraph (Fin 1) (Fin (m - 1)), σ₂⟩ :
        SignedSimpleGraph (Fin 1 ⊕ Fin (m - 1))).isHermitian_lapMatrix
      (⟨completeBipartiteGraph (Fin 1) (Fin m), σ₁⟩ :
        SignedSimpleGraph (Fin 1 ⊕ Fin m)).isHermitian_lapMatrix := by
  let Γ₁ : SignedSimpleGraph (Fin 1 ⊕ Fin m) := ⟨completeBipartiteGraph (Fin 1) (Fin m), σ₁⟩
  let Γ₂ : SignedSimpleGraph (Fin 1 ⊕ Fin (m - 1)) :=
    ⟨completeBipartiteGraph (Fin 1) (Fin (m - 1)), σ₂⟩
  let α₁ := starToPosSwitch σ₁
  let α₂ := starToPosSwitch σ₂
  let u : Fin 1 ⊕ Fin m := Sum.inr ⟨m - 1, by omega⟩
  have hdeg : (Γ₁.switch α₁).graph.degree u = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨Sum.inl 0, by simp [Γ₁, u], fun w hw ↦ ?_⟩
    rcases w with x | j
    · exact congrArg Sum.inl (Subsingleton.elim x 0)
    · simp [Γ₁, u] at hw
  have hstep := laplacian_interlacing_deleteVertex_degree_one (Γ₁.switch α₁) hdeg
  let e : ((Γ₁.switch α₁).deleteVertex u).Iso (Γ₂.switch α₂) :=
    { toEquiv := starDeleteEquiv hm
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩ <;>
          simp [starDeleteEquiv, Γ₁, Γ₂]
      map_sign' := fun {a b} hab ↦ by
        have hab₁ : (completeBipartiteGraph (Fin 1) (Fin m)).Adj a.1 b.1 := hab
        have hab₂ : (completeBipartiteGraph (Fin 1) (Fin (m - 1))).Adj
            (starDeleteEquiv hm a) (starDeleteEquiv hm b) := by
          rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩ <;>
            simp_all [starDeleteEquiv, Γ₁]
        simp only [deleteVertex_sign]
        rw [sign_switch_starToPosSwitch σ₁ hab₁, sign_switch_starToPosSwitch σ₂ hab₂] }
  exact stepInterlaces_of_switch_iso α₁ α₂ e hstep

end PendantPathStar

end SignedSimpleGraph

end Papers.arxiv_2310_11907
