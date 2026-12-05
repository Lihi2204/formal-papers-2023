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

public import Papers.arxiv_2303_15073.SimplexSlice

/-!
# Simplex-Slice Reformulation `(QPA)` and RLT Relaxation Tightness

This module formalizes the simplex-slice reformulation `(QPA)` and its RLT relaxation `(RLTA)`
obtained from a Minkowski–Weyl decomposition $F = \mathrm{conv}\{v^1, \dots, v^s\} +
\mathrm{cone}\{d^1, \dots, d^t\}$ into minimal-face representatives and recession generators.
We prove the chain of optimal-value bounds $\ell_R^* \le \ell_{RA}^* \le \ell^*$
(Proposition 3.4), construct the two-dimensional unit-square example demonstrating the strict
tightening $\ell_R^* = -\frac{3}{2} < -1 = \ell_{RA}^* = \ell^*$ (Example 3.2), and deduce the
general upper bound on $\ell_R^*$ from minimal-face representatives (Corollary 3.4).

## Main declarations

- `Papers.arxiv_2303_15073.reformulatedQ`, `Papers.arxiv_2303_15073.reformulatedC`,
  `Papers.arxiv_2303_15073.reformulatedA`, `Papers.arxiv_2303_15073.reformulatedLift`:
  block-matrix objective $(Q_A, c_A)$, simplex-slice normal $a_A = [e; 0]$, and feasible-set lift
  $(x_A, X_A) \mapsto ([M \; P] x_A, [M \; P] X_A [M \; P]^\top)$ from `(RLTA)` to `(RLT)`.
- `Papers.arxiv_2303_15073.rltObj_reformulatedLift`,
  `Papers.arxiv_2303_15073.reformulatedLift_mem_rltFeasible`: objective invariance and RLT
  feasibility preservation under the Minkowski–Weyl block lift.
- `Papers.arxiv_2303_15073.rltOptVal_le_reformulatedRLTOptVal`,
  `Papers.arxiv_2303_15073.reformulatedRLTOptVal_le_qpOptVal`,
  `Papers.arxiv_2303_15073.exists_reformulation_rltOptVal_bounds`: relaxation hierarchy
  $\ell_R^* \le \ell_{RA}^* \le \ell^*$ (Proposition 3.4).
- `Papers.arxiv_2303_15073.example2Q`, `Papers.arxiv_2303_15073.example2C`,
  `Papers.arxiv_2303_15073.example2Verts`, `Papers.arxiv_2303_15073.example2_rltOptVal_eq`,
  `Papers.arxiv_2303_15073.example2_reformulatedRLTOptVal_eq`,
  `Papers.arxiv_2303_15073.example2_qpOptVal_eq`,
  `Papers.arxiv_2303_15073.example2_strict_gap`:
  two-dimensional box instance with strict gap $\ell_R^* = -\frac{3}{2} < -1 = \ell_{RA}^* =
  \ell^*$ (Example 3.2).
- `Papers.arxiv_2303_15073.rltOptVal_le_of_minimalFace_reps`: upper bound on $\ell_R^*$ from
  minimal-face representatives (Corollary 3.4).

## Source correspondence

Formalizes Section 3.3.2 (`\eqref{decomp_polyhedra_2}`–`\eqref{def_cFA}`) of `arXiv:2303.15073`:
- `\eqref{decomp_polyhedra_2}`, `\eqref{matrix_defs}`, `\eqref{tildedef0}`–`\eqref{def_cFA}`,
  `\eqref{corr_feas_soln}`: `reformulatedQ`, `reformulatedC`, `reformulatedA`, `reformulatedLift`,
  `rltObj_reformulatedLift`, `reformulatedLift_mem_rltFeasible`.
- `\label{RLT_comp1}` (Proposition 3.4): `rltOptVal_le_reformulatedRLTOptVal`,
  `reformulatedRLTOptVal_le_qpOptVal`, `exists_reformulation_rltOptVal_bounds`.
- `\label{Example2}` (Example 3.2): `example2Q`, `example2C`, `example2Verts`,
  `example2_rltOptVal_eq`, `example2_reformulatedRLTOptVal_eq`, `example2_qpOptVal_eq`,
  `example2_strict_gap`.
- `\label{RLT_upper_bound}` (Corollary 3.4): `rltOptVal_le_of_minimalFace_reps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix
open scoped Pointwise

/-! ### Column-block matrix helpers -/

section ColBlockHelpers

/-- Horizontal block matrix $[M \; P] \in \mathbb{R}^{n \times (s \oplus t)}$ whose left columns
are `v : s → n → ℝ` and right columns are `d : t → n → ℝ`. -/
def colBlock {n s t : Type*} (v : s → n → ℝ) (d : t → n → ℝ) : Matrix n (s ⊕ t) ℝ :=
  qpConstraintBlock (Matrix.of fun i k ↦ v k i) (Matrix.of fun i j ↦ d j i)

@[simp] lemma colBlock_apply_inl {n s t : Type*} (v : s → n → ℝ) (d : t → n → ℝ)
    (i : n) (k : s) : colBlock v d i (Sum.inl k) = v k i := rfl

@[simp] lemma colBlock_apply_inr {n s t : Type*} (v : s → n → ℝ) (d : t → n → ℝ)
    (i : n) (j : t) : colBlock v d i (Sum.inr j) = d j i := rfl

private lemma colBlock_mulVec {n s t : Type*} [Fintype s] [Fintype t]
    (v : s → n → ℝ) (d : t → n → ℝ) (xA : s ⊕ t → ℝ) (i : n) :
    (colBlock v d *ᵥ xA) i =
      (∑ k : s, xA (Sum.inl k) * v k i) + ∑ j : t, xA (Sum.inr j) * d j i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, colBlock_apply_inl,
    colBlock_apply_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_single_inl {s t : Type*} [Fintype s] [DecidableEq s] [DecidableEq t] (k : s) :
    ∑ a : s, (Pi.single (Sum.inl k) (1 : ℝ) : s ⊕ t → ℝ) (Sum.inl a) = 1 := by
  simp only [Pi.single_apply, Sum.inl.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum4_rot2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d)
      = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, f a b c d := Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ d : δ, ∑ b : β, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end ColBlockHelpers

/-! ### Simplex-slice reformulation `(QPA)` / `(RLTA)` on `s ⊕ t` -/

section ReformulationDefs

/-- Reformulated symmetric quadratic matrix
$Q_A = [M \; P]^\top Q [M \; P] \in \mathbb{S}^{s \oplus t}$ from minimal-face representatives
`v : s → n → ℝ` and recession generators `d : t → n → ℝ`. -/
noncomputable def reformulatedQ {n s t : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (v : s → n → ℝ) (d : t → n → ℝ) :
    Matrix.SymmFrobenius (s ⊕ t) :=
  Matrix.SymmFrobenius.ofIsSymm ((colBlock v d)ᵀ * Q.toMatrix * colBlock v d) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Q.transpose_toMatrix, Matrix.mul_assoc])

lemma reformulatedQ_def {n s t : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (v : s → n → ℝ) (d : t → n → ℝ) :
    (reformulatedQ Q v d).toMatrix = (colBlock v d)ᵀ * Q.toMatrix * colBlock v d := rfl

@[simp, grind =] lemma toMatrix_reformulatedQ_inl_inl {n s t : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (v : s → n → ℝ) (d : t → n → ℝ) (k₁ k₂ : s) :
    (reformulatedQ Q v d).toMatrix (Sum.inl k₁) (Sum.inl k₂) =
      v k₁ ⬝ᵥ (Q.toMatrix *ᵥ v k₂) := by
  simp only [reformulatedQ_def, Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply_inl,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma toMatrix_reformulatedQ_inl_inr {n s t : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (v : s → n → ℝ) (d : t → n → ℝ) (k : s) (j : t) :
    (reformulatedQ Q v d).toMatrix (Sum.inl k) (Sum.inr j) =
      v k ⬝ᵥ (Q.toMatrix *ᵥ d j) := by
  simp only [reformulatedQ_def, Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply_inl,
    colBlock_apply_inr, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma toMatrix_reformulatedQ_inr_inl {n s t : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (v : s → n → ℝ) (d : t → n → ℝ) (j : t) (k : s) :
    (reformulatedQ Q v d).toMatrix (Sum.inr j) (Sum.inl k) =
      d j ⬝ᵥ (Q.toMatrix *ᵥ v k) := by
  simp only [reformulatedQ_def, Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply_inl,
    colBlock_apply_inr, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma toMatrix_reformulatedQ_inr_inr {n s t : Type*} [Fintype n]
    (Q : Matrix.SymmFrobenius n) (v : s → n → ℝ) (d : t → n → ℝ) (j₁ j₂ : t) :
    (reformulatedQ Q v d).toMatrix (Sum.inr j₁) (Sum.inr j₂) =
      d j₁ ⬝ᵥ (Q.toMatrix *ᵥ d j₂) := by
  simp only [reformulatedQ_def, Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply_inr,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reformulated linear objective vector $c_A = [M^\top c;\; P^\top c] \in \mathbb{R}^{s \oplus t}$
from minimal-face representatives `v : s → n → ℝ` and recession generators `d : t → n → ℝ`. -/
def reformulatedC {n s t : Type*} [Fintype n]
    (c : n → ℝ) (v : s → n → ℝ) (d : t → n → ℝ) : s ⊕ t → ℝ :=
  Sum.elim (fun k ↦ v k ⬝ᵥ c) (fun j ↦ d j ⬝ᵥ c)

lemma reformulatedC_def {n s t : Type*} [Fintype n]
    (c : n → ℝ) (v : s → n → ℝ) (d : t → n → ℝ) :
    reformulatedC c v d = Sum.elim (fun k ↦ v k ⬝ᵥ c) (fun j ↦ d j ⬝ᵥ c) := rfl

@[simp, grind =] lemma reformulatedC_inl {n s t : Type*} [Fintype n]
    (c : n → ℝ) (v : s → n → ℝ) (d : t → n → ℝ) (k : s) :
    reformulatedC c v d (Sum.inl k) = v k ⬝ᵥ c := rfl

@[simp, grind =] lemma reformulatedC_inr {n s t : Type*} [Fintype n]
    (c : n → ℝ) (v : s → n → ℝ) (d : t → n → ℝ) (j : t) :
    reformulatedC c v d (Sum.inr j) = d j ⬝ᵥ c := rfl

/-- Simplex-slice normal vector $a_A = [e;\; 0] \in \mathbb{R}^{s \oplus t}$ for `(QPA)` and
`(RLTA)`. -/
def reformulatedA (s t : Type*) : s ⊕ t → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

lemma reformulatedA_def (s t : Type*) :
    reformulatedA s t = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := rfl

@[simp, grind =] lemma reformulatedA_inl (s t : Type*) (k : s) :
    reformulatedA s t (Sum.inl k) = 1 := rfl

@[simp, grind =] lemma reformulatedA_inr (s t : Type*) (j : t) :
    reformulatedA s t (Sum.inr j) = 0 := rfl

lemma reformulatedA_nonneg (s t : Type*) : 0 ≤ reformulatedA s t := by
  rintro (k | j) <;> simp

lemma reformulatedA_ne_zero (s t : Type*) [Nonempty s] : reformulatedA s t ≠ 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty s›
  intro h0
  have := congrFun h0 (Sum.inl k₀)
  simp at this

/-- Linear lift $(x_A, X_A) \mapsto ([M \; P] x_A,\; [M \; P] X_A [M \; P]^\top)$ mapping `(RLTA)`
points to `(RLT)` points. -/
noncomputable def reformulatedLift {n s t : Type*} [Fintype s] [Fintype t]
    (v : s → n → ℝ) (d : t → n → ℝ)
    (zA : ((s ⊕ t) → ℝ) × Matrix.SymmFrobenius (s ⊕ t)) :
    (n → ℝ) × Matrix.SymmFrobenius n :=
  (colBlock v d *ᵥ zA.1,
    Matrix.SymmFrobenius.ofIsSymm (colBlock v d * zA.2.toMatrix * (colBlock v d)ᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        zA.2.transpose_toMatrix, Matrix.mul_assoc]))

lemma reformulatedLift_fst {n s t : Type*} [Fintype s] [Fintype t]
    (v : s → n → ℝ) (d : t → n → ℝ)
    (zA : ((s ⊕ t) → ℝ) × Matrix.SymmFrobenius (s ⊕ t)) :
    (reformulatedLift v d zA).1 = colBlock v d *ᵥ zA.1 := rfl

lemma toMatrix_reformulatedLift_snd {n s t : Type*} [Fintype s] [Fintype t]
    (v : s → n → ℝ) (d : t → n → ℝ)
    (zA : ((s ⊕ t) → ℝ) × Matrix.SymmFrobenius (s ⊕ t)) :
    (reformulatedLift v d zA).2.toMatrix =
      colBlock v d * zA.2.toMatrix * (colBlock v d)ᵀ := rfl

/-- Evaluating the original RLT objective on `reformulatedLift v d zA` equals evaluating the
reformulated RLT objective on `zA`. -/
theorem rltObj_reformulatedLift {n s t : Type*} [Fintype n] [Fintype s] [Fintype t]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ) (v : s → n → ℝ) (d : t → n → ℝ)
    (zA : ((s ⊕ t) → ℝ) × Matrix.SymmFrobenius (s ⊕ t)) :
    rltObj Q c (reformulatedLift v d zA) =
      rltObj (reformulatedQ Q v d) (reformulatedC c v d) zA := by
  simp only [rltObj_def, Matrix.SymmFrobenius.inner_eq_sum, toMatrix_reformulatedLift_snd,
    reformulatedQ_def, reformulatedLift_fst]
  have hlin : c ⬝ᵥ (colBlock v d *ᵥ zA.1) = reformulatedC c v d ⬝ᵥ zA.1 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, colBlock_apply_inl,
      colBlock_apply_inr, reformulatedC_inl, reformulatedC_inr, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad :
      (∑ i : n, ∑ j : n,
        Q.toMatrix i j * (colBlock v d * zA.2.toMatrix * (colBlock v d)ᵀ) i j) =
      ∑ a : s ⊕ t, ∑ b : s ⊕ t,
        ((colBlock v d)ᵀ * Q.toMatrix * colBlock v d) a b * zA.2.toMatrix a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum4_rot2]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, hquad]

/-- If `v` are QP-feasible points and `d` are QP recession directions, then `reformulatedLift v d`
maps every `(RLTA)`-feasible pair `zA` into the original RLT feasible set `rltFeasible G g H h`. -/
theorem reformulatedLift_mem_rltFeasible {n m p s t : Type*}
    [Fintype n] [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : s → n → ℝ} (hv : ∀ k : s, v k ∈ qpFeasible G g H h)
    {d : t → n → ℝ} (hd : ∀ j : t, d j ∈ qpRecession G H)
    {zA : ((s ⊕ t) → ℝ) × Matrix.SymmFrobenius (s ⊕ t)}
    (hzA : zA ∈ rltFeasible (simplexSliceG (s ⊕ t)) (simplexSliceRhs (s ⊕ t))
      (simplexSliceH (reformulatedA s t)) simplexSliceRhsH) :
    reformulatedLift v d zA ∈ rltFeasible G g H h := by
  rw [mem_rltSimplexSliceFeasible_iff] at hzA
  obtain ⟨hXa, hax, hxA0, hXA0⟩ := hzA
  have hsum_xA : (∑ k : s, zA.1 (Sum.inl k)) = 1 := by
    simpa [dotProduct, Fintype.sum_sum_type] using hax
  have hGx_le : Gᵀ *ᵥ (colBlock v d *ᵥ zA.1) ≤ g := by
    intro i
    have hmul : (Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) i =
        (∑ k : s, zA.1 (Sum.inl k) * (Gᵀ *ᵥ v k) i) +
          ∑ j : t, zA.1 (Sum.inr j) * (Gᵀ *ᵥ d j) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        colBlock_apply_inl, colBlock_apply_inr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    have h1 : (∑ k : s, zA.1 (Sum.inl k) * (Gᵀ *ᵥ v k) i) ≤ ∑ k : s, zA.1 (Sum.inl k) * g i :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ((hv k).1 i) (hxA0 (Sum.inl k))
    have h2 : (∑ j : t, zA.1 (Sum.inr j) * (Gᵀ *ᵥ d j) i) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hxA0 (Sum.inr j)) ((hd j).1 i)
    rw [← Finset.sum_mul, hsum_xA, one_mul] at h1
    linarith
  have hHx_eq : Hᵀ *ᵥ (colBlock v d *ᵥ zA.1) = h := by
    ext r
    have hmul : (Hᵀ *ᵥ (colBlock v d *ᵥ zA.1)) r =
        (∑ k : s, zA.1 (Sum.inl k) * (Hᵀ *ᵥ v k) r) +
          ∑ j : t, zA.1 (Sum.inr j) * (Hᵀ *ᵥ d j) r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        colBlock_apply_inl, colBlock_apply_inr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    have h1 : (∑ k : s, zA.1 (Sum.inl k) * (Hᵀ *ᵥ v k) r) = h r := by
      simp_rw [congrFun (hv _).2 r, ← Finset.sum_mul, hsum_xA, one_mul]
    have h2 : (∑ j : t, zA.1 (Sum.inr j) * (Hᵀ *ᵥ d j) r) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [congrFun (hd j).2 r, Pi.zero_apply, mul_zero]
    rw [h1, h2, add_zero]
  have hHMP : Hᵀ * colBlock v d = Matrix.vecMulVec h (reformulatedA s t) := by
    ext r a
    rcases a with k | j
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct] using congrFun (hv k).2 r
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct] using congrFun (hd j).2 r
  have hHX_eq : Hᵀ * (reformulatedLift v d zA).2.toMatrix =
      Matrix.vecMulVec h (reformulatedLift v d zA).1 := by
    rw [toMatrix_reformulatedLift_snd, reformulatedLift_fst, ← Matrix.mul_assoc Hᵀ,
      ← Matrix.mul_assoc Hᵀ (colBlock v d) zA.2.toMatrix, hHMP]
    ext r l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
      dotProduct] at hXa ⊢
    have hinner : (∑ a : s ⊕ t,
        (∑ b : s ⊕ t, h r * reformulatedA s t b * zA.2.toMatrix b a) * colBlock v d l a) =
        h r * ∑ a : s ⊕ t, (∑ b : s ⊕ t, zA.2.toMatrix a b * reformulatedA s t b) *
          colBlock v d l a := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [zA.2.toMatrix_apply_comm b a]
      ring
    rw [hinner]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hXa_a : (∑ b : s ⊕ t, zA.2.toMatrix a b * reformulatedA s t b) = zA.1 a := congrFun hXa a
    rw [hXa_a, mul_comm]
  have hQ_nn : ∀ i j : m,
      0 ≤ rltQuadMat G g (reformulatedLift v d zA).1 (reformulatedLift v d zA).2 i j := by
    intro i j
    let B : Matrix m (s ⊕ t) ℝ :=
      Gᵀ * colBlock v d - Matrix.vecMulVec g (reformulatedA s t)
    have hB_nonpos : ∀ r : m, ∀ a : s ⊕ t, B r a ≤ 0 := by
      intro r a
      rcases a with k | j₀
      · have hvk := (hv k).1 r
        simpa [B, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] using sub_nonpos.mpr hvk
      · have hdj := (hd j₀).1 r
        simpa [B, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] using hdj
    have hquad_eq :
        rltQuadMat G g (reformulatedLift v d zA).1 (reformulatedLift v d zA).2 i j =
          (B * zA.2.toMatrix * Bᵀ) i j := by
      have h1 : B * zA.2.toMatrix * Bᵀ =
          Gᵀ * (colBlock v d * zA.2.toMatrix * (colBlock v d)ᵀ) * G -
            Matrix.vecMulVec (Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) g -
            Matrix.vecMulVec g (Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) +
            Matrix.vecMulVec g g := by
        ext r c
        have hXr : (zA.2.toMatrix *ᵥ reformulatedA s t) = zA.1 := hXa
        have hXr_apply (a : s ⊕ t) :
            (∑ b : s ⊕ t, zA.2.toMatrix a b * reformulatedA s t b) = zA.1 a := congrFun hXr a
        have hax_val : (∑ a : s ⊕ t, reformulatedA s t a * zA.1 a) = 1 := hax
        have hrow (u : m) :
            (∑ a : s ⊕ t, B u a * ∑ b : s ⊕ t, zA.2.toMatrix a b * reformulatedA s t b) =
              (Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) u - g u := by
          simp_rw [hXr_apply]
          simp only [B, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.vecMulVec_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
          have ht1 : (∑ a : s ⊕ t, (∑ l : n, G l u * colBlock v d l a) * zA.1 a) =
              ∑ l : n, G l u * ∑ a : s ⊕ t, colBlock v d l a * zA.1 a := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have ht2 : (∑ a : s ⊕ t, g u * reformulatedA s t a * zA.1 a) = g u := by
            have : (∑ a : s ⊕ t, g u * reformulatedA s t a * zA.1 a) =
                g u * ∑ a : s ⊕ t, reformulatedA s t a * zA.1 a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [this, hax_val, mul_one]
          rw [ht1, ht2]
        have hcol (u : m) :
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, reformulatedA s t b * zA.2.toMatrix b a) * B u a) =
              (Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) u - g u := by
          have hsym : ∀ a : s ⊕ t,
              (∑ b : s ⊕ t, reformulatedA s t b * zA.2.toMatrix b a) = zA.1 a := by
            intro a
            rw [← congrFun hXr a]
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [zA.2.toMatrix_apply_comm b a, mul_comm]
          simp_rw [hsym]
          simp only [B, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.vecMulVec_apply, mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
          have ht1 : (∑ a : s ⊕ t, zA.1 a * ∑ l : n, G l u * colBlock v d l a) =
              ∑ l : n, G l u * ∑ a : s ⊕ t, colBlock v d l a * zA.1 a := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          have ht2 : (∑ a : s ⊕ t, zA.1 a * (g u * reformulatedA s t a)) = g u := by
            have : (∑ a : s ⊕ t, zA.1 a * (g u * reformulatedA s t a)) =
                g u * ∑ a : s ⊕ t, reformulatedA s t a * zA.1 a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [this, hax_val, mul_one]
          rw [ht1, ht2]
        have hquad_term :
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, (Gᵀ * colBlock v d) r b * zA.2.toMatrix b a) *
              (Gᵀ * colBlock v d) c a) =
              (Gᵀ * (colBlock v d * zA.2.toMatrix * (colBlock v d)ᵀ) * G) r c := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [sum4_rot2]
          symm
          rw [sum4_rot2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset n))
            (t := (Finset.univ : Finset (s ⊕ t)))]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset n))]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hconst_term :
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
              (g c * reformulatedA s t a)) = g r * g c := by
          have hsym : ∀ a : s ⊕ t,
              (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) = g r * zA.1 a := by
            intro a
            rw [← congrFun hXr a]
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [zA.2.toMatrix_apply_comm b a]
            ring
          simp_rw [hsym]
          have : (∑ a : s ⊕ t, g r * zA.1 a * (g c * reformulatedA s t a)) =
              g r * g c * ∑ a : s ⊕ t, reformulatedA s t a * zA.1 a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hax_val, mul_one]
        have hexpand : (B * zA.2.toMatrix * Bᵀ) r c =
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, (Gᵀ * colBlock v d) r b * zA.2.toMatrix b a) *
              (Gᵀ * colBlock v d) c a) -
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, (Gᵀ * colBlock v d) r b * zA.2.toMatrix b a) *
              (g c * reformulatedA s t a)) -
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
              (Gᵀ * colBlock v d) c a) +
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
              (g c * reformulatedA s t a)) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.sub_apply,
            Matrix.vecMulVec_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
          ring
        have hcross1 :
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, (Gᵀ * colBlock v d) r b * zA.2.toMatrix b a) *
              (g c * reformulatedA s t a)) =
              ((Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) r - g r) * g c + g r * g c := by
          rw [← hrow r]
          have : (∑ a : s ⊕ t, (∑ b : s ⊕ t, (Gᵀ * colBlock v d) r b * zA.2.toMatrix b a) *
              (g c * reformulatedA s t a)) =
              (∑ a : s ⊕ t, (∑ b : s ⊕ t, B r b * zA.2.toMatrix b a) *
                (g c * reformulatedA s t a)) +
              (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
                (g c * reformulatedA s t a)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← add_mul, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [B, Matrix.sub_apply, Matrix.vecMulVec_apply]
            ring
          rw [this, hconst_term]
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        have hcross2 :
            (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
              (Gᵀ * colBlock v d) c a) =
              g r * ((Gᵀ *ᵥ (colBlock v d *ᵥ zA.1)) c - g c) + g r * g c := by
          rw [← hcol c]
          have : (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
              (Gᵀ * colBlock v d) c a) =
              (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) * B c a) +
              (∑ a : s ⊕ t, (∑ b : s ⊕ t, g r * reformulatedA s t b * zA.2.toMatrix b a) *
                (g c * reformulatedA s t a)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← mul_add]
            congr 1
            simp [B, Matrix.sub_apply, Matrix.vecMulVec_apply]
          rw [this, hconst_term]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hexpand, hquad_term, hcross1, hcross2, hconst_term]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
        ring
      rw [rltQuadMat_apply, toMatrix_reformulatedLift_snd, reformulatedLift_fst, h1]
      simp [Matrix.vecMulVec_apply]
    rw [hquad_eq, Matrix.mul_apply]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_nonneg fun b _ ↦ ?_
    rw [Matrix.transpose_apply]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (hB_nonpos i b) (hXA0 b a)) (hB_nonpos j a)
  exact ⟨hGx_le, hHx_eq, hHX_eq, hQ_nn⟩

end ReformulationDefs

/-! ### Comparison of RLT bounds, Example 3.2, and minimal-face upper bound -/

section ReformulationResults

/-- First inequality of Proposition 3.4: $\ell_R^* \le \ell_{RA}^*$ whenever `v` are QP-feasible
points and `d` are QP recession directions. -/
theorem rltOptVal_le_reformulatedRLTOptVal {n m p s t : Type*}
    [Fintype n] [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : s → n → ℝ} (hv : ∀ k : s, v k ∈ qpFeasible G g H h)
    {d : t → n → ℝ} (hd : ∀ j : t, d j ∈ qpRecession G H) :
    rltOptVal Q c G g H h ≤
      rltOptVal (reformulatedQ Q v d) (reformulatedC c v d)
        (simplexSliceG (s ⊕ t)) (simplexSliceRhs (s ⊕ t))
        (simplexSliceH (reformulatedA s t)) simplexSliceRhsH := by
  refine sInf_le_sInf ?_
  rintro _ ⟨zA, hzA, rfl⟩
  exact ⟨reformulatedLift v d zA, reformulatedLift_mem_rltFeasible hv hd hzA,
    EReal.coe_eq_coe_iff.mpr (rltObj_reformulatedLift Q c v d zA)⟩

/-- Second inequality of Proposition 3.4: $\ell_{RA}^* \le \ell^*$ whenever `qpFeasible G g H h` is
covered by $\mathrm{conv}(\mathrm{range}\; v) + \mathrm{cone}(\mathrm{range}\; d)$. -/
theorem reformulatedRLTOptVal_le_qpOptVal {n m p s t : Type*}
    [Fintype n] [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : s → n → ℝ} {d : t → n → ℝ}
    (hdecomp : qpFeasible G g H h ⊆
      convexHull ℝ (Set.range v) +
        {x | ∃ lam : t → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j • d j = x}) :
    rltOptVal (reformulatedQ Q v d) (reformulatedC c v d)
      (simplexSliceG (s ⊕ t)) (simplexSliceRhs (s ⊕ t))
      (simplexSliceH (reformulatedA s t)) simplexSliceRhsH ≤
      qpOptVal Q c G g H h := by
  refine sInf_le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, r, ⟨z, hz0, rfl⟩, rfl⟩ := hdecomp hx
  obtain ⟨ι, _, lam, u_pt, hlam0, hlam1, hu_mem, rfl⟩ :=
    mem_convexHull_iff_exists_fintype.mp hu
  classical
  choose idx hidx using hu_mem
  let y : s → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), lam i
  have hy0 : ∀ k : s, 0 ≤ y k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hlam0 i
  have hy1 : ∑ k : s, y k = 1 := by
    dsimp only [y]
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (idx i)) lam]
    exact hlam1
  let xA : s ⊕ t → ℝ := Sum.elim y z
  have hxA_feas : xA ∈ qpFeasible (simplexSliceG (s ⊕ t)) (simplexSliceRhs (s ⊕ t))
      (simplexSliceH (reformulatedA s t)) simplexSliceRhsH := by
    rw [mem_simplexSliceFeasible_iff]
    refine ⟨?_, ?_⟩
    · simp only [dotProduct, Fintype.sum_sum_type, reformulatedA_inl, reformulatedA_inr, xA,
        Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      exact hy1
    · rintro (k | j)
      · exact hy0 k
      · exact hz0 j
  let x_sol : n → ℝ := (∑ i : ι, lam i • u_pt i) + ∑ j : t, z j • d j
  have hx_eq : colBlock v d *ᵥ xA = x_sol := by
    ext l
    rw [colBlock_mulVec]
    simp only [x_sol, xA, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    calc ∑ k : s, y k * v k l
        = ∑ k : s, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), lam i * v k l := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
      _ = ∑ k : s, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), lam i * u_pt i l := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : idx i = k := (Finset.mem_filter.mp hi).2
            rw [← hik, hidx i]
      _ = ∑ i : ι, lam i * u_pt i l :=
            Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (idx i))
              (fun i ↦ lam i * u_pt i l)
  refine ⟨(xA, symmOuter xA), symmOuter_mem_rltFeasible hxA_feas, ?_⟩
  have hlift_eq : reformulatedLift v d (xA, symmOuter xA) = (x_sol, symmOuter x_sol) := by
    ext i j
    · exact congrFun hx_eq i
    · simp only [toMatrix_reformulatedLift_snd, toMatrix_symmOuter_apply, ← hx_eq,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine EReal.coe_eq_coe_iff.mpr ?_
  rw [← rltObj_reformulatedLift Q c v d (xA, symmOuter xA), hlift_eq, rltObj_symmOuter]

/-- Combined Proposition 3.4: every nonempty QP feasible polyhedron admits a finite simplex-slice
reformulation `(QPA)` satisfying $\ell_R^* \le \ell_{RA}^* \le \ell^*$. -/
theorem exists_reformulation_rltOptVal_bounds {n m p : Type*}
    [Fintype n] [Finite m] [Finite p]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) :
    ∃ (s t : ℕ) (v : Fin s → n → ℝ) (d : Fin t → n → ℝ),
      rltOptVal Q c G g H h ≤
        rltOptVal (reformulatedQ Q v d) (reformulatedC c v d)
          (simplexSliceG (Fin s ⊕ Fin t)) (simplexSliceRhs (Fin s ⊕ Fin t))
          (simplexSliceH (reformulatedA (Fin s) (Fin t))) simplexSliceRhsH ∧
      rltOptVal (reformulatedQ Q v d) (reformulatedC c v d)
        (simplexSliceG (Fin s ⊕ Fin t)) (simplexSliceRhs (Fin s ⊕ Fin t))
        (simplexSliceH (reformulatedA (Fin s) (Fin t))) simplexSliceRhsH ≤
        qpOptVal Q c G g H h := by
  obtain ⟨s, F_fam, v, _, _, hmin, _, hv_mem, hdecompF⟩ :=
    exists_minimalFace_reps_qpFeasible_decomp hne
  obtain ⟨t, d, hd_rec, hdecompRec⟩ := exists_fin_generators_qpRecession G H
  have hv_feas : ∀ k : Fin s, v k ∈ qpFeasible G g H h :=
    fun k ↦ (hmin k).isFace.subset (hv_mem k)
  refine ⟨s, t, v, d, rltOptVal_le_reformulatedRLTOptVal Q c hv_feas hd_rec, ?_⟩
  refine reformulatedRLTOptVal_le_qpOptVal Q c ?_
  rw [hdecompF, hdecompRec]

/-- Quadratic objective matrix $Q = \begin{bmatrix} -2 & 2 \\ 2 & 2 \end{bmatrix}$ of
Example 3.2. -/
noncomputable def example2Q : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
      | 0, 0 => -2
      | 1, 1 => 2
      | _, _ => 2)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl)

@[simp] private lemma toMatrix_example2Q_apply (i j : Fin 2) :
    example2Q.toMatrix i j = match i.1, j.1 with
      | 0, 0 => -2
      | 1, 1 => 2
      | _, _ => 2 := rfl

/-- Linear objective vector $c = \begin{bmatrix} 0 \\ -2 \end{bmatrix}$ of Example 3.2. -/
def example2C : Fin 2 → ℝ := ![0, -2]

@[simp] private lemma example2C_zero : example2C 0 = 0 := rfl
@[simp] private lemma example2C_one : example2C 1 = -2 := rfl

/-- The four extreme points $(0,0), (0,1), (1,0), (1,1)$ of $[0, 1]^2$ in Example 3.2. -/
def example2Verts : Fin 4 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![0, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 0]
  | ⟨3, _⟩ => ![1, 1]

private lemma unitBoxG_quad_entry (X : Matrix.SymmFrobenius (Fin 2)) (c₁ c₂ : Fin 2 ⊕ Fin 2) :
    (unitBoxGᵀ * X.toMatrix * unitBoxG) c₁ c₂ =
      match c₁, c₂ with
      | Sum.inl i, Sum.inl j => X.toMatrix i j
      | Sum.inl i, Sum.inr j => -X.toMatrix i j
      | Sum.inr i, Sum.inl j => -X.toMatrix i j
      | Sum.inr i, Sum.inr j => X.toMatrix i j := by
  have hcol (c : Fin 2 ⊕ Fin 2) (r : Fin 2) :
      (X.toMatrix * unitBoxG) r c =
        match c with
        | Sum.inl j => X.toMatrix r j
        | Sum.inr j => -X.toMatrix r j := by
    cases c with
    | inl j => rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases j <;> simp [unitBoxG_def]
    | inr j => rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases j <;> simp [unitBoxG_def]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hcol, hcol]
  rcases c₁ with i | i <;> rcases c₂ with j | j <;> fin_cases i <;> simp [unitBoxG_def]

/-- Original RLT optimal value $\ell_R^* = -\frac{3}{2}$ in Example 3.2, attained at
$(\hat x, \hat X) = ((1/2, 1/2), \mathrm{diag}(1/2, 0))$. -/
theorem example2_rltOptVal_eq :
    rltOptVal example2Q example2C unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs =
      ((-3 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have hmem := example1_mem_extremePoints_rltFeasible.1
    have hle := rltOptVal_le_of_mem (Q := example2Q) (c := example2C) hmem
    have hval : rltObj example2Q example2C (example1Vec, example1Mat) = (-3 / 2 : ℝ) := by
      simp only [rltObj_def, Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, example1Mat_def,
        map_smul, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
        smul_eq_mul, dotProduct, example1Vec_apply, toMatrix_example2Q_apply,
        example2C_zero, example2C_one]
      norm_num
    rwa [hval] at hle
  · rw [le_rltOptVal_iff]
    rintro ⟨x, X⟩ hz
    rw [mem_rltFeasible_iff] at hz
    obtain ⟨_, _, _, hQ⟩ := hz
    have h00 : 0 ≤ rltQuadMat unitBoxG unitBoxRhs x X (Sum.inl 0) (Sum.inr 0) :=
      hQ (Sum.inl 0) (Sum.inr 0)
    have h01_pos : 0 ≤ rltQuadMat unitBoxG unitBoxRhs x X (Sum.inr 0) (Sum.inr 1) :=
      hQ (Sum.inr 0) (Sum.inr 1)
    have h01_top : 0 ≤ rltQuadMat unitBoxG unitBoxRhs x X (Sum.inl 0) (Sum.inl 1) :=
      hQ (Sum.inl 0) (Sum.inl 1)
    have h11_pos : 0 ≤ rltQuadMat unitBoxG unitBoxRhs x X (Sum.inr 1) (Sum.inr 1) :=
      hQ (Sum.inr 1) (Sum.inr 1)
    have h11_top : 0 ≤ rltQuadMat unitBoxG unitBoxRhs x X (Sum.inl 1) (Sum.inl 1) :=
      hQ (Sum.inl 1) (Sum.inl 1)
    simp only [rltQuadMat_apply, unitBoxG_quad_entry, unitBoxG_transpose_mulVec_inl,
      unitBoxG_transpose_mulVec_inr, unitBoxRhs_inl, unitBoxRhs_inr]
      at h00 h01_pos h01_top h11_pos h11_top
    have hobj : rltObj example2Q example2C (x, X) =
        -X.toMatrix 0 0 + 2 * X.toMatrix 0 1 + X.toMatrix 1 1 - 2 * x 1 := by
      simp only [rltObj_def, Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two,
        toMatrix_example2Q_apply, Fin.val_zero, Fin.val_one, dotProduct,
        example2C_zero, example2C_one]
      have hsym : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
      linarith
    linarith

/-- Reformulated RLT optimal value $\ell_{RA}^* = -1$ in Example 3.2. -/
theorem example2_reformulatedRLTOptVal_eq :
    rltOptVal (reformulatedQ example2Q example2Verts (Empty.elim : Empty → Fin 2 → ℝ))
      (reformulatedC example2C example2Verts (Empty.elim : Empty → Fin 2 → ℝ))
      (simplexSliceG (Fin 4 ⊕ Empty)) (simplexSliceRhs (Fin 4 ⊕ Empty))
      (simplexSliceH (reformulatedA (Fin 4) Empty)) simplexSliceRhsH =
      ((-1 : ℝ) : EReal) := by
  let QA := reformulatedQ example2Q example2Verts (Empty.elim : Empty → Fin 2 → ℝ)
  let cA := reformulatedC example2C example2Verts (Empty.elim : Empty → Fin 2 → ℝ)
  have ha_one : reformulatedA (Fin 4) Empty = fun _ ↦ 1 := by
    ext (k | j)
    · rfl
    · exact j.elim
  refine le_antisymm ?_ ?_
  · let e₁ : Fin 4 ⊕ Empty → ℝ := Pi.single (Sum.inl 1) 1
    have he₁_feas : e₁ ∈ qpFeasible (simplexSliceG (Fin 4 ⊕ Empty))
        (simplexSliceRhs (Fin 4 ⊕ Empty))
        (simplexSliceH (reformulatedA (Fin 4) Empty)) simplexSliceRhsH := by
      rw [mem_simplexSliceFeasible_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · simp only [e₁, dotProduct, Fintype.sum_sum_type, reformulatedA_inl, reformulatedA_inr,
          one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        exact sum_single_inl 1
      · rcases eq_or_ne idx (Sum.inl 1) with rfl | hne
        · simp [e₁]
        · simp [e₁, Pi.single_eq_of_ne hne]
    have hle := rltOptVal_le_of_mem (Q := QA) (c := cA) (symmOuter_mem_rltFeasible he₁_feas)
    have hval : rltObj QA cA (e₁, symmOuter e₁) = -1 := by
      rw [rltObj_symmOuter]
      simp only [e₁, qpObj_def, dotProduct, Matrix.mulVec, Pi.single_apply,
        mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        QA, cA, toMatrix_reformulatedQ_inl_inl, reformulatedC_inl, example2Verts,
        Fin.sum_univ_two, toMatrix_example2Q_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        example2C_zero, example2C_one]
      norm_num
    rwa [hval] at hle
  · rw [ha_one, rltOptVal_standardQP_eq QA cA]
    refine le_inf (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨(k | j), _, rfl⟩
      · fin_cases k <;>
        · simp only [EReal.coe_le_coe_iff, QA, cA, toMatrix_reformulatedQ_inl_inl,
            reformulatedC_inl, example2Verts, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
            toMatrix_example2Q_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            example2C_zero, example2C_one]
          norm_num
      · exact j.elim
    · rintro _ ⟨⟨k₁ | j₁, k₂ | j₂⟩, hne, rfl⟩
      · fin_cases k₁ <;> fin_cases k₂
        all_goals first
          | exact absurd rfl hne
          | (simp only [EReal.coe_le_coe_iff, QA, cA, toMatrix_reformulatedQ_inl_inl,
              reformulatedC_inl, example2Verts, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
              toMatrix_example2Q_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              example2C_zero, example2C_one]
             norm_num)
      · exact j₂.elim
      · exact j₁.elim
      · exact j₁.elim

/-- Exact QP optimal value $\ell^* = -1$ in Example 3.2, attained at $x^* = (1, 0)$. -/
theorem example2_qpOptVal_eq :
    qpOptVal example2Q example2C unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs =
      ((-1 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have hx_mem : (![1, 0] : Fin 2 → ℝ) ∈
        qpFeasible unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs := by
      rw [mem_qpFeasible_unitBox_iff]
      intro i; fin_cases i <;> norm_num
    have hle := qpOptVal_le_of_mem (Q := example2Q) (c := example2C) hx_mem
    have hval : qpObj example2Q example2C (![1, 0] : Fin 2 → ℝ) = -1 := by
      simp only [qpObj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, toMatrix_example2Q_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, example2C_zero, example2C_one]
      norm_num
    rwa [hval] at hle
  · rw [le_qpOptVal_iff]
    intro x hx
    rw [mem_qpFeasible_unitBox_iff] at hx
    obtain ⟨hx0_lo, hx0_hi⟩ := hx 0
    obtain ⟨hx1_lo, hx1_hi⟩ := hx 1
    have hobj : qpObj example2Q example2C x =
        -(x 0) ^ 2 + 2 * x 0 * x 1 + (x 1) ^ 2 - 2 * x 1 := by
      simp only [qpObj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, toMatrix_example2Q_apply,
        Fin.val_zero, Fin.val_one, example2C_zero, example2C_one]
      ring
    rw [hobj]
    by_cases hline : 2 * x 1 ≤ 1 + x 0
    · nlinarith [sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (1 - x 1)]

/-- Strict relaxation gap $\ell_R^* < \ell_{RA}^*$ in Example 3.2 ($-\frac{3}{2} < -1$). -/
theorem example2_strict_gap :
    rltOptVal example2Q example2C unitBoxG unitBoxRhs unitBoxH unitBoxEqRhs <
      rltOptVal (reformulatedQ example2Q example2Verts (Empty.elim : Empty → Fin 2 → ℝ))
        (reformulatedC example2C example2Verts (Empty.elim : Empty → Fin 2 → ℝ))
        (simplexSliceG (Fin 4 ⊕ Empty)) (simplexSliceRhs (Fin 4 ⊕ Empty))
        (simplexSliceH (reformulatedA (Fin 4) Empty)) simplexSliceRhsH := by
  rw [example2_rltOptVal_eq, example2_reformulatedRLTOptVal_eq, EReal.coe_lt_coe_iff]
  norm_num

/-- Upper bound on $\ell_R^*$ from minimal-face representatives $v^1, \dots, v^s$ of $F$
(Corollary 3.4). -/
theorem rltOptVal_le_of_minimalFace_reps {n m p s : Type*}
    [Fintype n] [Finite m] [Finite p] [Finite s]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {F_fam : s → Set (n → ℝ)} {v : s → n → ℝ}
    (hmin : ∀ k : s, IsMinimalFace (qpFeasible G g H h) (F_fam k))
    (hv : ∀ k : s, v k ∈ F_fam k) :
    rltOptVal Q c G g H h ≤
      sInf ((fun k : s ↦ (qpObj Q c (v k) : EReal)) '' Set.univ) ⊓
        sInf ((fun p : s × s ↦
          (((1 / 2 : ℝ) * (v p.1 ⬝ᵥ (Q.toMatrix *ᵥ v p.2) + c ⬝ᵥ (v p.1 + v p.2))) : EReal)) ''
            {p : s × s | p.1 ≠ p.2}) := by
  classical
  let _ := Fintype.ofFinite s
  obtain ⟨t, d, hd_rec, _⟩ := exists_fin_generators_qpRecession G H
  have hv_feas : ∀ k : s, v k ∈ qpFeasible G g H h := fun k ↦ (hmin k).isFace.subset (hv k)
  have hcomp := rltOptVal_le_reformulatedRLTOptVal Q c hv_feas hd_rec
  refine hcomp.trans (le_inf (le_sInf ?_) (le_sInf ?_))
  · rintro _ ⟨k, _, rfl⟩
    let ek : s ⊕ Fin t → ℝ := Pi.single (Sum.inl k) 1
    have hek_feas : ek ∈ qpFeasible (simplexSliceG (s ⊕ Fin t)) (simplexSliceRhs (s ⊕ Fin t))
        (simplexSliceH (reformulatedA s (Fin t))) simplexSliceRhsH := by
      rw [mem_simplexSliceFeasible_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · simp only [ek, dotProduct, Fintype.sum_sum_type, reformulatedA_inl, reformulatedA_inr,
          one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        exact sum_single_inl k
      · rcases eq_or_ne idx (Sum.inl k) with rfl | hne
        · simp [ek]
        · simp [ek, Pi.single_eq_of_ne hne]
    have hle := rltOptVal_le_of_mem
      (Q := reformulatedQ Q v d) (c := reformulatedC c v d)
      (symmOuter_mem_rltFeasible hek_feas)
    have hobj : rltObj (reformulatedQ Q v d) (reformulatedC c v d) (ek, symmOuter ek) =
        qpObj Q c (v k) := by
      rw [rltObj_symmOuter]
      simp only [ek, qpObj_def, dotProduct, Matrix.mulVec, Pi.single_apply,
        mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        toMatrix_reformulatedQ_inl_inl, reformulatedC_inl]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rwa [hobj] at hle
  · rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    let ei : s ⊕ Fin t → ℝ := Pi.single (Sum.inl i) 1
    let ej : s ⊕ Fin t → ℝ := Pi.single (Sum.inl j) 1
    have hei_feas : ei ∈ qpFeasible (simplexSliceG (s ⊕ Fin t)) (simplexSliceRhs (s ⊕ Fin t))
        (simplexSliceH (reformulatedA s (Fin t))) simplexSliceRhsH := by
      rw [mem_simplexSliceFeasible_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · simp only [ei, dotProduct, Fintype.sum_sum_type, reformulatedA_inl, reformulatedA_inr,
          one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        exact sum_single_inl i
      · rcases eq_or_ne idx (Sum.inl i) with rfl | hne
        · simp [ei]
        · simp [ei, Pi.single_eq_of_ne hne]
    have hej_feas : ej ∈ qpFeasible (simplexSliceG (s ⊕ Fin t)) (simplexSliceRhs (s ⊕ Fin t))
        (simplexSliceH (reformulatedA s (Fin t))) simplexSliceRhsH := by
      rw [mem_simplexSliceFeasible_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · simp only [ej, dotProduct, Fintype.sum_sum_type, reformulatedA_inl, reformulatedA_inr,
          one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        exact sum_single_inl j
      · rcases eq_or_ne idx (Sum.inl j) with rfl | hne
        · simp [ej]
        · simp [ej, Pi.single_eq_of_ne hne]
    have hle := rltOptVal_le_of_mem
      (Q := reformulatedQ Q v d) (c := reformulatedC c v d)
      (symmCross_mem_rltFeasible hei_feas hej_feas)
    have hobj : rltObj (reformulatedQ Q v d) (reformulatedC c v d)
        ((1 / 2 : ℝ) • (ei + ej), symmCross ei ej) =
        (1 / 2 : ℝ) * (v i ⬝ᵥ (Q.toMatrix *ᵥ v j) + c ⬝ᵥ (v i + v j)) := by
      rw [rltObj_symmCross]
      simp only [ei, ej, dotProduct, Matrix.mulVec, Pi.add_apply,
        Pi.single_apply, mul_add, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        toMatrix_reformulatedQ_inl_inl, reformulatedC_inl]
      congr 1
      have hc1 : (∑ x : n, v i x * c x) = ∑ x : n, c x * v i x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hc2 : (∑ x : n, v j x * c x) = ∑ x : n, c x * v j x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hc1, hc2]
    rwa [hobj] at hle

end ReformulationResults

end Papers.arxiv_2303_15073
