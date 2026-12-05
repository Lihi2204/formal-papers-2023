module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2303_04565.LukasiewiczTriangle

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Simplex Witness and Bounded-Denominator LP Engine

This module provides the Carathéodory / Fagin–Halpern–Megiddo simplex sparsity theorem, exact
scaled integer evaluation for compact `Ł_△` formulas, and small-denominator rational vertex
extraction for `Ł_△`-satisfiability over `{0, 1}`-weighted distributions in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2303.04565».exists_sparse_simplex_weights`: Carathéodory simplex sparsity theorem
  reducing an arbitrary finite probability distribution matching `m` real-valued expectations to a
  convex combination of at most `m + 1` support points.
- `Papers.«arxiv-2303.04565».LukTriForm.evalScaledNat`,
  `Papers.«arxiv-2303.04565».LukTriForm.evalScaledNat_le`,
  `Papers.«arxiv-2303.04565».LukTriForm.evalScaledNat_div_eq_eval`,
  `Papers.«arxiv-2303.04565».LukTriForm.eval_div_eq_one_iff_evalScaledNat_eq`: exact integer
  scaling semantics for compact `Ł_△` formulas at positive denominator `q`.
- `Papers.«arxiv-2303.04565».exists_bounded_nat_weights_of_lukTri_eval_eq_one`,
  `Papers.«arxiv-2303.04565».exists_bounded_rat_weights_of_lukTri_eval_eq_one`: small-denominator
  rational vertex theorems bounding the required integer denominator by `(M + φ.size + 1)!` and
  `2 ^ ((M + φ.size + 1) ^ 2)` via AST-node linear programming, Minkowski–Carathéodory extreme
  points, and Cramer's rule.

## Source correspondence

Formalizes the mathematical sparsity and small-denominator linear-programming engines underlying
Section 5 (`\label{sec:complexity}`, `\label{theorem:npcompleteness}`) of
`main.tex`:

- Carathéodory / Fagin–Halpern–Megiddo simplex sparsity (`main.tex` line 508):
  `exists_sparse_simplex_weights`.
- Scaled integer `Ł_△` evaluation and small-denominator vertex witness (`main.tex` lines 423,
  501–509): `LukTriForm.evalScaledNat`, `LukTriForm.evalScaledNat_le`,
  `LukTriForm.evalScaledNat_div_eq_eval`, `LukTriForm.eval_div_eq_one_iff_evalScaledNat_eq`,
  `exists_bounded_nat_weights_of_lukTri_eval_eq_one`,
  `exists_bounded_rat_weights_of_lukTri_eval_eq_one`.

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

/-! ### 1. Carathéodory / Fagin–Halpern–Megiddo Simplex Sparsity -/

/-- Any probability distribution `u` on a finite space `Ω` matching `m` real-valued expectations
`a i` admits a convex combination supported on at most `m + 1` points `ws : Fin (m + 1) → Ω` with
nonnegative weights `w` summing to `1` and identical expectations. -/
theorem exists_sparse_simplex_weights {Ω : Type*} [Fintype Ω] {u : Ω → ℝ}
    (hu_nonneg : ∀ ω, 0 ≤ u ω) (hu_sum : ∑ ω, u ω = 1) {m : ℕ} (a : Fin m → Ω → ℝ) :
    ∃ (ws : Fin (m + 1) → Ω) (w : Fin (m + 1) → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      ∀ i : Fin m, ∑ k : Fin (m + 1), w k * a i (ws k) = ∑ ω : Ω, u ω * a i ω := by
  classical
  have hΩ_ne : Nonempty Ω := by
    by_contra hne; rw [not_nonempty_iff] at hne; simp at hu_sum
  obtain ⟨ω₀⟩ := hΩ_ne
  let g : Ω → (Fin m → ℝ) := fun ω i ↦ a i ω
  let z : Fin m → ℝ := fun i ↦ ∑ ω : Ω, u ω * a i ω
  have hz_eq : Finset.univ.centerMass u g = z := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hu_sum]; ext i; simp [g, z]
  have hz_mem : z ∈ convexHull ℝ (Set.range g) := by
    rw [← hz_eq]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun ω _ ↦ hu_nonneg ω)
      (by rw [hu_sum]; exact zero_lt_one) (fun ω _ ↦ Set.mem_range_self ω)
  obtain ⟨ι, hι_fin, y, c, hy_sub, hy_aff, hc_pos, hc_sum, hc_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz_mem
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range y)) + 1 :=
      hy_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range y)) ≤ Module.finrank ℝ (Fin m → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_fin] at h2
    exact h1.trans (Nat.add_le_add_right h2 1)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  choose ω_of hω_of using fun j : ι ↦ hy_sub (Set.mem_range_self j)
  let ws : Fin (m + 1) → Ω := fun k ↦
    if hk : (k : ℕ) < Fintype.card ι then ω_of (e.symm ⟨k, hk⟩) else ω₀
  let w : Fin (m + 1) → ℝ := fun k ↦
    if hk : (k : ℕ) < Fintype.card ι then c (e.symm ⟨k, hk⟩) else 0
  let emb : Fin (Fintype.card ι) ↪ Fin (m + 1) :=
    ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
  let S : Finset (Fin (m + 1)) := Finset.univ.map emb
  have hmem_S (k : Fin (m + 1)) : k ∈ S ↔ (k : ℕ) < Fintype.card ι := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hk ↦ ⟨⟨k, hk⟩, Fin.ext rfl⟩⟩
  refine ⟨ws, w, fun k ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [w]; split_ifs with hk
    · exact (hc_pos _).le
    · exact le_rfl
  · calc ∑ k : Fin (m + 1), w k
        = ∑ k ∈ S, w k := (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
            have hnot : ¬ (k : ℕ) < Fintype.card ι := (hmem_S k).not.mp hkS
            simp [w, hnot]).symm
      _ = ∑ t : Fin (Fintype.card ι), w (emb t) := Finset.sum_map _ emb w
      _ = ∑ t : Fin (Fintype.card ι), c (e.symm t) := Finset.sum_congr rfl fun t _ ↦ by
            simp [w, emb, Fin.eta]
      _ = ∑ j : ι, c j := Fintype.sum_equiv e.symm (fun t ↦ c (e.symm t)) c fun _ ↦ rfl
      _ = 1 := hc_sum
  · calc ∑ k : Fin (m + 1), w k * a i (ws k)
        = ∑ k ∈ S, w k * a i (ws k) := (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
            have hnot : ¬ (k : ℕ) < Fintype.card ι := (hmem_S k).not.mp hkS
            simp [w, hnot]).symm
      _ = ∑ t : Fin (Fintype.card ι), w (emb t) * a i (ws (emb t)) :=
            Finset.sum_map _ emb (fun k ↦ w k * a i (ws k))
      _ = ∑ t : Fin (Fintype.card ι), c (e.symm t) * y (e.symm t) i :=
            Finset.sum_congr rfl fun t _ ↦ by
              have hgt : a i (ω_of (e.symm t)) = y (e.symm t) i := congrFun (hω_of (e.symm t)) i
              simp [w, ws, emb, Fin.eta, hgt]
      _ = ∑ j : ι, c j * y j i :=
            Fintype.sum_equiv e.symm (fun t ↦ c (e.symm t) * y (e.symm t) i)
              (fun j ↦ c j * y j i) fun _ ↦ rfl
      _ = (∑ j : ι, c j • y j) i := by simp [Finset.sum_apply, smul_eq_mul]
      _ = z i := congrFun hc_eq i
      _ = ∑ ω : Ω, u ω * a i ω := rfl

/-! ### 2. Exact Scaled Integer Evaluation of `LukTriForm` -/

namespace LukTriForm

/-- Scaled natural-number evaluation of a compact `Ł_△` formula at denominator `q : ℕ`, computing
`q * φ.eval (num / q)` exactly on integers in `{0, ..., q}`. -/
def evalScaledNat {V : Type*} (q : ℕ) (num : V → ℕ) : LukTriForm V → ℕ
  | .var p => num p
  | .sim φ => q - φ.evalScaledNat q num
  | .tri φ => if φ.evalScaledNat q num = q then q else 0
  | .imp φ ψ => min q (q + ψ.evalScaledNat q num - φ.evalScaledNat q num)

section EvalScaledSimp

variable {V : Type*} (q : ℕ) (num : V → ℕ) (p : V) (φ ψ : LukTriForm V)

@[simp, grind =] theorem evalScaledNat_var : (var p).evalScaledNat q num = num p := rfl
@[simp, grind =] theorem evalScaledNat_sim :
    (sim φ).evalScaledNat q num = q - φ.evalScaledNat q num := rfl
@[simp, grind =] theorem evalScaledNat_tri :
    (tri φ).evalScaledNat q num = if φ.evalScaledNat q num = q then q else 0 := rfl
@[simp, grind =] theorem evalScaledNat_imp :
    (imp φ ψ).evalScaledNat q num =
      min q (q + ψ.evalScaledNat q num - φ.evalScaledNat q num) := rfl

end EvalScaledSimp

/-- When every variable numerator is bounded by `q`, `evalScaledNat q num φ ≤ q`. -/
theorem evalScaledNat_le {V : Type*} {q : ℕ} {num : V → ℕ} (hnum : ∀ p, num p ≤ q) :
    ∀ φ : LukTriForm V, φ.evalScaledNat q num ≤ q
  | .var p => hnum p
  | .sim φ => Nat.sub_le q (φ.evalScaledNat q num)
  | .tri φ => by rw [evalScaledNat_tri]; split_ifs <;> simp
  | .imp φ ψ => min_le_left q _

/-- Exact correspondence between `evalScaledNat q num φ / q` and real `LukTriForm.eval` at the
rational valuation `p ↦ (num p : ℝ) / (q : ℝ)`. -/
theorem evalScaledNat_div_eq_eval {V : Type*} {q : ℕ} (hq : 0 < q) {num : V → ℕ}
    (hnum : ∀ p, num p ≤ q) :
    ∀ φ : LukTriForm V,
      ((φ.evalScaledNat q num : ℝ) / (q : ℝ)) = φ.eval (fun p ↦ (num p : ℝ) / (q : ℝ))
  | .var _ => rfl
  | .sim φ => by
    have ih := evalScaledNat_div_eq_eval hq hnum φ
    have hle : φ.evalScaledNat q num ≤ q := evalScaledNat_le hnum φ
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [evalScaledNat_sim, eval_sim, lukSim_def, ← ih, Nat.cast_sub hle]
    field_simp
  | .tri φ => by
    have ih := evalScaledNat_div_eq_eval hq hnum φ
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [evalScaledNat_tri, eval_tri, ← ih]
    by_cases h : φ.evalScaledNat q num = q
    · simp only [h, ↓reduceIte, div_self hq0, lukTri_one]
    · have hne : (φ.evalScaledNat q num : ℝ) / (q : ℝ) ≠ 1 := by
        rw [ne_eq, div_eq_one_iff_eq hq0, Nat.cast_inj]; exact h
      simp only [h, ↓reduceIte, Nat.cast_zero, zero_div, lukTri_of_ne_one hne]
  | .imp φ ψ => by
    have ihφ := evalScaledNat_div_eq_eval hq hnum φ
    have ihψ := evalScaledNat_div_eq_eval hq hnum ψ
    have hleφ : φ.evalScaledNat q num ≤ q := evalScaledNat_le hnum φ
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [evalScaledNat_imp, eval_imp, lukImp_def, ← ihφ, ← ihψ]
    rcases le_total q (q + ψ.evalScaledNat q num - φ.evalScaledNat q num) with hmin | hmin
    · have hreal : (φ.evalScaledNat q num : ℝ) ≤ (ψ.evalScaledNat q num : ℝ) := by
        exact_mod_cast (by omega : φ.evalScaledNat q num ≤ ψ.evalScaledNat q num)
      have hdiv : (φ.evalScaledNat q num : ℝ) / q ≤ (ψ.evalScaledNat q num : ℝ) / q :=
        div_le_div_of_nonneg_right hreal hq_pos.le
      rw [min_eq_left hmin, div_self hq0, min_eq_left (by linarith)]
    · have hreal : (ψ.evalScaledNat q num : ℝ) ≤ (φ.evalScaledNat q num : ℝ) := by
        exact_mod_cast (by omega : ψ.evalScaledNat q num ≤ φ.evalScaledNat q num)
      have hdiv : (ψ.evalScaledNat q num : ℝ) / q ≤ (φ.evalScaledNat q num : ℝ) / q :=
        div_le_div_of_nonneg_right hreal hq_pos.le
      rw [min_eq_right hmin, min_eq_right (by linarith), Nat.cast_sub (by omega), Nat.cast_add]
      field_simp; ring

/-- Characterization of truth value `1` under rational valuation `num / q` via `evalScaledNat`. -/
theorem eval_div_eq_one_iff_evalScaledNat_eq {V : Type*} {q : ℕ} (hq : 0 < q) {num : V → ℕ}
    (hnum : ∀ p, num p ≤ q) (φ : LukTriForm V) :
    φ.eval (fun p ↦ (num p : ℝ) / (q : ℝ)) = 1 ↔ φ.evalScaledNat q num = q := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← evalScaledNat_div_eq_eval hq hnum φ, div_eq_one_iff_eq hq0, Nat.cast_inj]

end LukTriForm

/-! ### 3. Small-Denominator Rational Vertex Theorem for `LukTriForm` -/

section SmallDenominatorLP

private lemma lukTriForm_size_pos {V : Type*} : ∀ φ : LukTriForm V, 1 ≤ φ.size
  | .var _ => le_rfl
  | .sim φ | .tri φ => Nat.le_add_left 1 φ.size
  | .imp φ ψ => Nat.le_add_left 1 (φ.size + ψ.size)

private noncomputable def minTriGap {V : Type*} (v : V → ℝ) : LukTriForm V → ℝ
  | .var _ => 1
  | .sim ψ => minTriGap v ψ
  | .imp ψ₁ ψ₂ => min (minTriGap v ψ₁) (minTriGap v ψ₂)
  | .tri ψ =>
    have := Classical.propDecidable (ψ.eval v = 1)
    if ψ.eval v = 1 then minTriGap v ψ else min (1 - ψ.eval v) (minTriGap v ψ)

private lemma minTriGap_pos_and_le_one {V : Type*} {v : V → ℝ}
    (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ψ : LukTriForm V, 0 < minTriGap v ψ ∧ minTriGap v ψ ≤ 1
  | .var _ => ⟨zero_lt_one, le_rfl⟩
  | .sim ψ => minTriGap_pos_and_le_one hv ψ
  | .imp ψ₁ ψ₂ => by
    obtain ⟨h1p, h1l⟩ := minTriGap_pos_and_le_one hv ψ₁
    obtain ⟨h2p, _⟩ := minTriGap_pos_and_le_one hv ψ₂
    exact ⟨lt_min h1p h2p, min_le_of_left_le h1l⟩
  | .tri ψ => by
    classical
    obtain ⟨hp, hl⟩ := minTriGap_pos_and_le_one hv ψ
    have hmem := LukTriForm.eval_mem_Icc hv ψ
    rw [minTriGap]; split_ifs with h
    · exact ⟨hp, hl⟩
    · exact ⟨lt_min (sub_pos.mpr (lt_of_le_of_ne hmem.2 h)) hp, min_le_of_right_le hl⟩

private noncomputable def astEval {V : Type*} (v : V → ℝ) : LukTriForm V → ℕ → ℝ
  | ψ@(.var _), 0 => ψ.eval v
  | .var _, _ + 1 => 0
  | ψ@(.sim _), 0 => ψ.eval v
  | .sim ψ₁, k + 1 => astEval v ψ₁ k
  | ψ@(.tri _), 0 => ψ.eval v
  | .tri ψ₁, k + 1 => astEval v ψ₁ k
  | ψ@(.imp _ _), 0 => ψ.eval v
  | .imp ψ₁ ψ₂, k + 1 =>
    if k < ψ₁.size then astEval v ψ₁ k else astEval v ψ₂ (k - ψ₁.size)

private lemma astEval_zero {V : Type*} (v : V → ℝ) :
    ∀ ψ : LukTriForm V, astEval v ψ 0 = ψ.eval v
  | .var _ | .sim _ | .tri _ | .imp _ _ => rfl

private lemma astEval_mem_Icc {V : Type*} {v : V → ℝ}
    (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (ψ : LukTriForm V) (k : ℕ), astEval v ψ k ∈ Set.Icc (0 : ℝ) 1
  | .var _, 0 => LukTriForm.eval_mem_Icc hv _
  | .var _, _ + 1 => ⟨le_rfl, zero_le_one⟩
  | .sim ψ₁, 0 => LukTriForm.eval_mem_Icc hv (.sim ψ₁)
  | .sim ψ₁, k + 1 => astEval_mem_Icc hv ψ₁ k
  | .tri ψ₁, 0 => LukTriForm.eval_mem_Icc hv (.tri ψ₁)
  | .tri ψ₁, k + 1 => astEval_mem_Icc hv ψ₁ k
  | .imp ψ₁ ψ₂, 0 => LukTriForm.eval_mem_Icc hv (.imp ψ₁ ψ₂)
  | .imp ψ₁ ψ₂, k + 1 => by
    rw [astEval]; split_ifs
    · exact astEval_mem_Icc hv ψ₁ k
    · exact astEval_mem_Icc hv ψ₂ (k - ψ₁.size)

private structure LPConstraint (N : ℕ) where
  row : Fin N → ℤ
  rhs : ℤ

private def LPConstraint.sat {N : ℕ} (c : LPConstraint N) (y : Fin N → ℝ) : Prop :=
  (fun j ↦ (c.row j : ℝ)) ⬝ᵥ y ≤ (c.rhs : ℝ)

private def LPConstraint.bounded {N : ℕ} (c : LPConstraint N) : Prop :=
  ∀ j : Fin N, |c.row j| ≤ 1

private def eqConstraints {N : ℕ} (row : Fin N → ℤ) (rhs : ℤ) : List (LPConstraint N) :=
  [⟨row, rhs⟩, ⟨-row, -rhs⟩]

private lemma sat_eqConstraints_iff {N : ℕ} (row : Fin N → ℤ) (rhs : ℤ) (y : Fin N → ℝ) :
    (∀ c ∈ eqConstraints row rhs, c.sat y) ↔ (fun j ↦ (row j : ℝ)) ⬝ᵥ y = (rhs : ℝ) := by
  simp only [eqConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, LPConstraint.sat, Pi.neg_apply, Int.cast_neg]
  have hneg : (fun j ↦ -(row j : ℝ)) ⬝ᵥ y = -((fun j ↦ (row j : ℝ)) ⬝ᵥ y) :=
    neg_dotProduct (fun j ↦ (row j : ℝ)) y
  rw [hneg, neg_le_neg_iff]
  exact le_antisymm_iff.symm

private lemma bounded_eqConstraints {N : ℕ} {row : Fin N → ℤ} (hrow : ∀ j, |row j| ≤ 1)
    (rhs : ℤ) : ∀ c ∈ eqConstraints row rhs, c.bounded := by
  intro c hc j
  simp only [eqConstraints, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hrow j
  · simp [hrow j]

private def singleRow {N : ℕ} (i : Fin N) (a : ℤ) : Fin N → ℤ := Pi.single i a
private def twoPosRow {N : ℕ} (i₁ i₂ : Fin N) : Fin N → ℤ :=
  fun j ↦ if j = i₁ ∨ j = i₂ then 1 else 0
private def subRow {N : ℕ} (i₁ i₂ : Fin N) : Fin N → ℤ :=
  fun j ↦ if j = i₁ then 1 else if j = i₂ then -1 else 0
private def impRow {N : ℕ} (i₀ i₁ i₂ : Fin N) : Fin N → ℤ :=
  fun j ↦ if j = i₀ ∨ j = i₁ then 1 else if j = i₂ then -1 else 0
private def uVec {M : ℕ} (N : ℕ) (c : Fin M → ℤ) : Fin N → ℤ :=
  fun j ↦ if hj : (j : ℕ) < M then c ⟨j, hj⟩ else 0
private def varRow {M : ℕ} (N : ℕ) (r₀ : Fin N) (c : Fin M → ℤ) : Fin N → ℤ :=
  singleRow r₀ 1 - uVec N c

private lemma singleRow_dot {N : ℕ} (i : Fin N) (a : ℤ) (y : Fin N → ℝ) :
    (fun j ↦ (singleRow i a j : ℝ)) ⬝ᵥ y = (a : ℝ) * y i := by
  simp [singleRow, dotProduct, Pi.single_apply, apply_ite]

private lemma singleRow_bounded {N : ℕ} (i : Fin N) {a : ℤ} (ha : |a| ≤ 1) :
    ∀ j : Fin N, |singleRow i a j| ≤ 1 := fun j ↦ by
  dsimp only [singleRow]
  by_cases hj : j = i
  · subst hj; simp [ha]
  · simp [Pi.single_eq_of_ne hj]

private lemma twoPosRow_dot {N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (y : Fin N → ℝ) :
    (fun j ↦ (twoPosRow i₁ i₂ j : ℝ)) ⬝ᵥ y = y i₁ + y i₂ := by
  have hvec : (fun j ↦ (twoPosRow i₁ i₂ j : ℝ)) =
      (fun j ↦ (singleRow i₁ 1 j : ℝ)) + (fun j ↦ (singleRow i₂ 1 j : ℝ)) := by
    ext j; by_cases h1 : j = i₁ <;> by_cases h2 : j = i₂ <;>
      simp [twoPosRow, singleRow, Pi.single_apply, h1, h2, hne, hne.symm]
  rw [hvec, add_dotProduct, singleRow_dot, singleRow_dot]
  simp only [Int.cast_one, one_mul]

private lemma twoPosRow_bounded {N : ℕ} (i₁ i₂ : Fin N) :
    ∀ j : Fin N, |twoPosRow i₁ i₂ j| ≤ 1 := fun j ↦ by
  dsimp only [twoPosRow]; split_ifs <;> norm_num

private lemma subRow_dot {N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (y : Fin N → ℝ) :
    (fun j ↦ (subRow i₁ i₂ j : ℝ)) ⬝ᵥ y = y i₁ - y i₂ := by
  have hvec : (fun j ↦ (subRow i₁ i₂ j : ℝ)) =
      (fun j ↦ (singleRow i₁ 1 j : ℝ)) - (fun j ↦ (singleRow i₂ 1 j : ℝ)) := by
    ext j; by_cases h1 : j = i₁ <;> by_cases h2 : j = i₂ <;>
      simp [subRow, singleRow, Pi.single_apply, h1, h2, hne, hne.symm]
  rw [hvec, sub_dotProduct, singleRow_dot, singleRow_dot]
  simp only [Int.cast_one, one_mul]

private lemma subRow_bounded {N : ℕ} (i₁ i₂ : Fin N) :
    ∀ j : Fin N, |subRow i₁ i₂ j| ≤ 1 := fun j ↦ by
  dsimp only [subRow]; split_ifs <;> norm_num

private lemma impRow_dot {N : ℕ} {i₀ i₁ i₂ : Fin N} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (y : Fin N → ℝ) :
    (fun j ↦ (impRow i₀ i₁ i₂ j : ℝ)) ⬝ᵥ y = y i₀ + y i₁ - y i₂ := by
  have hvec : (fun j ↦ (impRow i₀ i₁ i₂ j : ℝ)) =
      (fun j ↦ (singleRow i₀ 1 j : ℝ)) + (fun j ↦ (singleRow i₁ 1 j : ℝ)) -
        (fun j ↦ (singleRow i₂ 1 j : ℝ)) := by
    ext j; by_cases h0 : j = i₀ <;> by_cases h1 : j = i₁ <;> by_cases h2 : j = i₂ <;>
      simp [impRow, singleRow, Pi.single_apply, h0, h1, h2, h01, h01.symm, h02, h02.symm,
        h12, h12.symm]
  rw [hvec, sub_dotProduct, add_dotProduct, singleRow_dot, singleRow_dot, singleRow_dot]
  simp only [Int.cast_one, one_mul]

private lemma impRow_bounded {N : ℕ} (i₀ i₁ i₂ : Fin N) :
    ∀ j : Fin N, |impRow i₀ i₁ i₂ j| ≤ 1 := fun j ↦ by
  dsimp only [impRow]; split_ifs <;> norm_num

private lemma uVec_dot {M N : ℕ} (hMN : M ≤ N) (c : Fin M → ℤ) (y : Fin N → ℝ) :
    (fun j ↦ (uVec N c j : ℝ)) ⬝ᵥ y =
      ∑ k : Fin M, (c k : ℝ) * y ⟨k, Nat.lt_of_lt_of_le k.2 hMN⟩ := by
  let e : Fin (M + (N - M)) ≃ Fin N := finCongr (Nat.add_sub_of_le hMN)
  calc (fun j ↦ (uVec N c j : ℝ)) ⬝ᵥ y
      = ∑ j : Fin N, (uVec N c j : ℝ) * y j := rfl
    _ = ∑ t : Fin (M + (N - M)), (uVec N c (e t) : ℝ) * y (e t) :=
          (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ k : Fin M, (uVec N c (e (Fin.castAdd (N - M) k)) : ℝ) *
            y (e (Fin.castAdd (N - M) k)) +
          ∑ t : Fin (N - M), (uVec N c (e (Fin.natAdd M t)) : ℝ) *
            y (e (Fin.natAdd M t)) := by rw [Fin.sum_univ_add]
    _ = ∑ k : Fin M, (c k : ℝ) * y ⟨k, Nat.lt_of_lt_of_le k.2 hMN⟩ + 0 := by
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk : ((e (Fin.castAdd (N - M) k) : Fin N) : ℕ) < M := by simp [e]
            have hy_eq : y (e (Fin.castAdd (N - M) k)) = y ⟨k, Nat.lt_of_lt_of_le k.2 hMN⟩ :=
              congrArg y (Fin.ext (by simp [e]))
            dsimp only [uVec]; simp only [hk, ↓reduceDIte, hy_eq]; congr 2
          · refine Finset.sum_eq_zero fun t _ ↦ ?_
            have ht : ¬ ((e (Fin.natAdd M t) : Fin N) : ℕ) < M := by simp [e]
            simp [uVec, ht]
    _ = ∑ k : Fin M, (c k : ℝ) * y ⟨k, Nat.lt_of_lt_of_le k.2 hMN⟩ := add_zero _

private lemma uVec_bounded {M N : ℕ} {c : Fin M → ℤ} (hc : ∀ k, |c k| ≤ 1) :
    ∀ j : Fin N, |uVec N c j| ≤ 1 := fun j ↦ by
  dsimp only [uVec]; split_ifs with hj
  · exact hc ⟨j, hj⟩
  · norm_num

private lemma varRow_dot {M N : ℕ} (hMN : M ≤ N) (r₀ : Fin N) (c : Fin M → ℤ) (y : Fin N → ℝ) :
    (fun j ↦ (varRow N r₀ c j : ℝ)) ⬝ᵥ y =
      y r₀ - ∑ k : Fin M, (c k : ℝ) * y ⟨k, Nat.lt_of_lt_of_le k.2 hMN⟩ := by
  have hvec : (fun j ↦ (varRow N r₀ c j : ℝ)) =
      (fun j ↦ (singleRow r₀ 1 j : ℝ)) - (fun j ↦ (uVec N c j : ℝ)) := by
    ext j; simp [varRow]
  rw [hvec, sub_dotProduct, singleRow_dot, Int.cast_one, one_mul, uVec_dot hMN c y]

private lemma varRow_bounded {M N : ℕ} {r₀ : Fin N} (hr₀ : M ≤ (r₀ : ℕ))
    {c : Fin M → ℤ} (hc : ∀ k, |c k| ≤ 1) :
    ∀ j : Fin N, |varRow N r₀ c j| ≤ 1 := fun j ↦ by
  dsimp only [varRow, Pi.sub_apply, singleRow, uVec]
  by_cases hjr : j = r₀
  · subst hjr; have hnot : ¬ (j : ℕ) < M := Nat.not_lt.mpr hr₀; simp [hnot]
  · simp only [Pi.single_eq_of_ne hjr, zero_sub, abs_neg]; split_ifs with hj
    · exact hc ⟨j, hj⟩
    · norm_num

private noncomputable def astRows {V : Type*} (M s : ℕ) (inc : V → Fin M → Bool) (v : V → ℝ) :
    (ψ : LukTriForm V) → (off : ℕ) → (off + ψ.size ≤ s) → List (LPConstraint (M + s + 1))
  | .var p, off, hoff =>
    eqConstraints (varRow (M + s + 1) ⟨M + off, by omega⟩ fun k ↦ if inc p k then 1 else 0) 0
  | .sim ψ₁, off, hoff =>
    have h1 := lukTriForm_size_pos ψ₁
    have hoff1 : off + 1 + ψ₁.size ≤ s := by simp only [LukTriForm.size_sim] at hoff; omega
    eqConstraints (twoPosRow ⟨M + off, by omega⟩ ⟨M + off + 1, by omega⟩) 1 ++
      astRows M s inc v ψ₁ (off + 1) hoff1
  | .imp ψ₁ ψ₂, off, hoff =>
    have h1 := lukTriForm_size_pos ψ₁; have h2 := lukTriForm_size_pos ψ₂
    have hoff1 : off + 1 + ψ₁.size ≤ s := by simp only [LukTriForm.size_imp] at hoff; omega
    have hoff2 : off + 1 + ψ₁.size + ψ₂.size ≤ s := by
      simp only [LukTriForm.size_imp] at hoff; omega
    let r₀ : Fin (M + s + 1) := ⟨M + off, by omega⟩
    let r₁ : Fin (M + s + 1) := ⟨M + off + 1, by omega⟩
    let r₂ : Fin (M + s + 1) := ⟨M + off + 1 + ψ₁.size, by omega⟩
    let localRows : List (LPConstraint (M + s + 1)) :=
      have := Classical.propDecidable (ψ₁.eval v ≤ ψ₂.eval v)
      if ψ₁.eval v ≤ ψ₂.eval v then [⟨subRow r₁ r₂, 0⟩, ⟨singleRow r₀ (-1), -1⟩]
      else ⟨subRow r₂ r₁, 0⟩ :: eqConstraints (impRow r₀ r₁ r₂) 1
    localRows ++ astRows M s inc v ψ₁ (off + 1) hoff1 ++
      astRows M s inc v ψ₂ (off + 1 + ψ₁.size) hoff2
  | .tri ψ₁, off, hoff =>
    have h1 := lukTriForm_size_pos ψ₁
    have hoff1 : off + 1 + ψ₁.size ≤ s := by simp only [LukTriForm.size_tri] at hoff; omega
    let r₀ : Fin (M + s + 1) := ⟨M + off, by omega⟩
    let r₁ : Fin (M + s + 1) := ⟨M + off + 1, by omega⟩
    let rEps : Fin (M + s + 1) := ⟨M + s, by omega⟩
    let localRows : List (LPConstraint (M + s + 1)) :=
      have := Classical.propDecidable (ψ₁.eval v = 1)
      if ψ₁.eval v = 1 then [⟨singleRow r₁ (-1), -1⟩, ⟨singleRow r₀ (-1), -1⟩]
      else [⟨twoPosRow r₁ rEps, 1⟩, ⟨singleRow r₀ 1, 0⟩]
    localRows ++ astRows M s inc v ψ₁ (off + 1) hoff1

private lemma astRows_bounded {V : Type*} (M s : ℕ) (inc : V → Fin M → Bool) (v : V → ℝ) :
    ∀ (ψ : LukTriForm V) (off : ℕ) (hoff : off + ψ.size ≤ s) (c : LPConstraint (M + s + 1)),
      c ∈ astRows M s inc v ψ off hoff → c.bounded
  | .var _, _, _, c, hc => by
    rw [astRows] at hc
    exact bounded_eqConstraints (varRow_bounded (by simp) fun _ ↦ by split_ifs <;> norm_num)
      0 c hc
  | .sim ψ₁, off, hoff, c, hc => by
    rw [astRows, List.mem_append] at hc
    rcases hc with hc | hc
    · exact bounded_eqConstraints (twoPosRow_bounded _ _) 1 c hc
    · exact astRows_bounded M s inc v ψ₁ (off + 1) _ c hc
  | .imp ψ₁ ψ₂, off, hoff, c, hc => by
    classical
    rw [astRows, List.mem_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · dsimp only at hc; split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact subRow_bounded _ _
        · exact singleRow_bounded _ (by norm_num)
      · rw [List.mem_cons] at hc; rcases hc with rfl | hc
        · exact subRow_bounded _ _
        · exact bounded_eqConstraints (impRow_bounded _ _ _) 1 c hc
    · exact astRows_bounded M s inc v ψ₁ (off + 1) _ c hc
    · exact astRows_bounded M s inc v ψ₂ (off + 1 + ψ₁.size) _ c hc
  | .tri ψ₁, off, hoff, c, hc => by
    classical
    rw [astRows, List.mem_append] at hc
    rcases hc with hc | hc
    · dsimp only at hc
      split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
        rcases hc with rfl | rfl
      · exact singleRow_bounded _ (by norm_num)
      · exact singleRow_bounded _ (by norm_num)
      · exact twoPosRow_bounded _ _
      · exact singleRow_bounded _ (by norm_num)
    · exact astRows_bounded M s inc v ψ₁ (off + 1) _ c hc

private lemma astRows_sat_witness {V : Type*} (M s : ℕ) (inc : V → Fin M → Bool)
    {v : V → ℝ} (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) (y : Fin (M + s + 1) → ℝ)
    (hy_u : ∀ p, ∑ k : Fin M, (if inc p k then (1 : ℝ) else 0) * y ⟨k, by omega⟩ = v p)
    (hy_eps : 0 ≤ y ⟨M + s, by omega⟩) :
    ∀ (ψ : LukTriForm V) (off : ℕ) (hoff : off + ψ.size ≤ s),
      y ⟨M + s, by omega⟩ ≤ minTriGap v ψ →
      (∀ k (hk : k < ψ.size), y ⟨M + off + k, by omega⟩ = astEval v ψ k) →
      ∀ c ∈ astRows M s inc v ψ off hoff, c.sat y
  | .var p, off, hoff, _, hy_node, c, hc => by
    rw [astRows] at hc
    refine (sat_eqConstraints_iff _ 0 y).mpr ?_ c hc
    rw [varRow_dot (by omega)]
    have h0 : y ⟨M + off, by omega⟩ = v p := by
      simpa [astEval_zero] using hy_node 0 (lukTriForm_size_pos (.var p))
    have hsum : ∑ k : Fin M, ((if inc p k then (1 : ℤ) else 0 : ℤ) : ℝ) *
        y ⟨k, by omega⟩ = v p := by
      convert hy_u p using 2 with k; split_ifs <;> simp
    rw [h0, hsum, sub_self, Int.cast_zero]
  | .sim ψ₁, off, hoff, hgap, hy_node, c, hc => by
    have h1 := lukTriForm_size_pos ψ₁
    have hlt1 : M + off + 1 < M + s + 1 := by simp only [LukTriForm.size_sim] at hoff; omega
    rw [astRows, List.mem_append] at hc
    have hr0 : y ⟨M + off, by omega⟩ = 1 - ψ₁.eval v := by
      simpa [astEval_zero, LukTriForm.eval_sim, lukSim_def] using
        hy_node 0 (lukTriForm_size_pos (.sim ψ₁))
    have hy1 : ∀ k (hk : k < ψ₁.size),
        y ⟨M + (off + 1) + k, by simp only [LukTriForm.size_sim] at hoff; omega⟩ =
          astEval v ψ₁ k := fun k hk ↦ by
      have h' := hy_node (k + 1) (by simp only [LukTriForm.size_sim]; omega)
      simpa [astEval, show M + (off + 1) + k = M + off + (k + 1) by omega] using h'
    rcases hc with hc | hc
    · refine (sat_eqConstraints_iff _ 1 y).mpr ?_ c hc
      have hne : (⟨M + off, by omega⟩ : Fin (M + s + 1)) ≠ ⟨M + off + 1, hlt1⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [twoPosRow_dot hne]
      have hr1 : y ⟨M + off + 1, hlt1⟩ = ψ₁.eval v := by
        have heq := hy1 0 h1
        simpa [astEval_zero, show M + (off + 1) + 0 = M + off + 1 by omega] using heq
      rw [hr0, hr1]; ring
    · exact astRows_sat_witness M s inc hv y hy_u hy_eps ψ₁ (off + 1) _
        (by simpa [minTriGap] using hgap) hy1 c hc
  | .imp ψ₁ ψ₂, off, hoff, hgap, hy_node, c, hc => by
    classical
    have h1 := lukTriForm_size_pos ψ₁; have h2 := lukTriForm_size_pos ψ₂
    have hlt1 : M + off + 1 < M + s + 1 := by simp only [LukTriForm.size_imp] at hoff; omega
    have hlt2 : M + off + 1 + ψ₁.size < M + s + 1 := by
      simp only [LukTriForm.size_imp] at hoff; omega
    rw [astRows, List.mem_append, List.mem_append] at hc
    have hgap1 : y ⟨M + s, by omega⟩ ≤ minTriGap v ψ₁ := hgap.trans (min_le_left _ _)
    have hgap2 : y ⟨M + s, by omega⟩ ≤ minTriGap v ψ₂ := hgap.trans (min_le_right _ _)
    have hy1 : ∀ k (hk : k < ψ₁.size),
        y ⟨M + (off + 1) + k, by simp only [LukTriForm.size_imp] at hoff; omega⟩ =
          astEval v ψ₁ k := fun k hk ↦ by
      have h' := hy_node (k + 1) (by simp only [LukTriForm.size_imp]; omega)
      have hev : astEval v (.imp ψ₁ ψ₂) (k + 1) = astEval v ψ₁ k := by simp [astEval, hk]
      simpa [hev, show M + (off + 1) + k = M + off + (k + 1) by omega] using h'
    have hy2 : ∀ k (hk : k < ψ₂.size),
        y ⟨M + (off + 1 + ψ₁.size) + k, by simp only [LukTriForm.size_imp] at hoff; omega⟩ =
          astEval v ψ₂ k := fun k hk ↦ by
      have h' := hy_node (ψ₁.size + k + 1) (by simp only [LukTriForm.size_imp]; omega)
      have hev : astEval v (.imp ψ₁ ψ₂) (ψ₁.size + k + 1) = astEval v ψ₂ k := by
        simp [astEval, show ¬ (ψ₁.size + k < ψ₁.size) by omega]
      simpa [hev, show M + (off + 1 + ψ₁.size) + k = M + off + (ψ₁.size + k + 1) by omega]
        using h'
    rcases hc with (hc | hc) | hc
    · have hr0 : y ⟨M + off, by omega⟩ = lukImp (ψ₁.eval v) (ψ₂.eval v) := by
        simpa [astEval_zero, LukTriForm.eval_imp] using
          hy_node 0 (lukTriForm_size_pos (.imp ψ₁ ψ₂))
      have hr1 : y ⟨M + off + 1, hlt1⟩ = ψ₁.eval v := by
        simpa [astEval_zero, show M + (off + 1) + 0 = M + off + 1 by omega] using hy1 0 h1
      have hr2 : y ⟨M + off + 1 + ψ₁.size, hlt2⟩ = ψ₂.eval v := by
        simpa [astEval_zero, show M + (off + 1 + ψ₁.size) + 0 = M + off + 1 + ψ₁.size by omega]
          using hy2 0 h2
      have h01 : (⟨M + off, by omega⟩ : Fin (M + s + 1)) ≠ ⟨M + off + 1, hlt1⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h02 : (⟨M + off, by omega⟩ : Fin (M + s + 1)) ≠ ⟨M + off + 1 + ψ₁.size, hlt2⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h12 : (⟨M + off + 1, hlt1⟩ : Fin (M + s + 1)) ≠ ⟨M + off + 1 + ψ₁.size, hlt2⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      dsimp only at hc; split_ifs at hc with hle
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> dsimp only [LPConstraint.sat]
        · rw [subRow_dot h12, hr1, hr2, Int.cast_zero]; linarith
        · rw [singleRow_dot, hr0, lukImp_eq_one_iff.mpr hle]; norm_num
      · have hgt : ψ₂.eval v < ψ₁.eval v := not_le.mp hle
        rw [List.mem_cons] at hc; rcases hc with rfl | hc
        · dsimp only [LPConstraint.sat]; rw [subRow_dot h12.symm, hr1, hr2, Int.cast_zero]; linarith
        · refine (sat_eqConstraints_iff _ 1 y).mpr ?_ c hc
          rw [impRow_dot h01 h02 h12, hr0, hr1, hr2, lukImp_def, min_eq_right (by linarith)]
          norm_num; ring
    · exact astRows_sat_witness M s inc hv y hy_u hy_eps ψ₁ (off + 1) _ hgap1 hy1 c hc
    · exact astRows_sat_witness M s inc hv y hy_u hy_eps ψ₂ (off + 1 + ψ₁.size) _ hgap2 hy2 c hc
  | .tri ψ₁, off, hoff, hgap, hy_node, c, hc => by
    classical
    have h1 := lukTriForm_size_pos ψ₁
    have hlt1 : M + off + 1 < M + s + 1 := by simp only [LukTriForm.size_tri] at hoff; omega
    rw [astRows, List.mem_append] at hc
    have hy1 : ∀ k (hk : k < ψ₁.size),
        y ⟨M + (off + 1) + k, by simp only [LukTriForm.size_tri] at hoff; omega⟩ =
          astEval v ψ₁ k := fun k hk ↦ by
      have h' := hy_node (k + 1) (by simp only [LukTriForm.size_tri]; omega)
      simpa [astEval, show M + (off + 1) + k = M + off + (k + 1) by omega] using h'
    have hr0 : y ⟨M + off, by omega⟩ = lukTri (ψ₁.eval v) := by
      simpa [astEval_zero, LukTriForm.eval_tri] using hy_node 0 (lukTriForm_size_pos (.tri ψ₁))
    have hr1 : y ⟨M + off + 1, hlt1⟩ = ψ₁.eval v := by
      simpa [astEval_zero, show M + (off + 1) + 0 = M + off + 1 by omega] using hy1 0 h1
    rcases hc with hc | hc
    · dsimp only at hc; split_ifs at hc with heq1 <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
        rcases hc with rfl | rfl <;> dsimp only [LPConstraint.sat]
      · rw [singleRow_dot, hr1, heq1]; norm_num
      · rw [singleRow_dot, hr0, heq1, lukTri_one]; norm_num
      · have hgap1 : y ⟨M + s, by omega⟩ ≤ 1 - ψ₁.eval v := by
          have hg := hgap; simp only [minTriGap, heq1, ↓reduceIte] at hg
          exact hg.trans (min_le_left _ _)
        have hne : (⟨M + off + 1, hlt1⟩ : Fin (M + s + 1)) ≠ ⟨M + s, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this
          simp only [LukTriForm.size_tri] at hoff; omega
        rw [twoPosRow_dot hne, hr1, Int.cast_one]; linarith
      · rw [singleRow_dot, hr0, lukTri_of_ne_one heq1]; norm_num
    · have hgap1 : y ⟨M + s, by omega⟩ ≤ minTriGap v ψ₁ := by
        dsimp only [minTriGap] at hgap; split_ifs at hgap
        · exact hgap
        · exact hgap.trans (min_le_right _ _)
      exact astRows_sat_witness M s inc hv y hy_u hy_eps ψ₁ (off + 1) _ hgap1 hy1 c hc

private lemma astRows_sound_eval {V : Type*} (M s : ℕ) (inc : V → Fin M → Bool) (v : V → ℝ)
    (y : Fin (M + s + 1) → ℝ)
    (hy_box : ∀ j : Fin (M + s + 1), 0 ≤ y j ∧ y j ≤ 1)
    (hy_eps : 0 < y ⟨M + s, by omega⟩) :
    ∀ (ψ : LukTriForm V) (off : ℕ) (hoff : off + ψ.size ≤ s),
      (∀ c ∈ astRows M s inc v ψ off hoff, c.sat y) →
      y ⟨M + off, by omega⟩ =
        ψ.eval (fun p ↦ ∑ k : Fin M, if inc p k then y ⟨k, by omega⟩ else 0)
  | .var p, off, hoff, hsat => by
    rw [astRows, sat_eqConstraints_iff, varRow_dot (by omega)] at hsat
    have hsum : ∑ k : Fin M, ((if inc p k then (1 : ℤ) else 0 : ℤ) : ℝ) *
        y ⟨k, by omega⟩ = ∑ k : Fin M, if inc p k then y ⟨k, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
    rw [hsum, Int.cast_zero, sub_eq_zero] at hsat
    simpa [LukTriForm.eval_var] using hsat
  | .sim ψ₁, off, hoff, hsat => by
    have h1 := lukTriForm_size_pos ψ₁
    have hlt1 : M + off + 1 < M + s + 1 := by simp only [LukTriForm.size_sim] at hoff; omega
    rw [astRows] at hsat
    have hroot := (sat_eqConstraints_iff _ 1 y).mp fun c hc ↦ hsat c (List.mem_append_left _ hc)
    have hne : (⟨M + off, by omega⟩ : Fin (M + s + 1)) ≠ ⟨M + off + 1, hlt1⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    rw [twoPosRow_dot hne, Int.cast_one] at hroot
    have ih := astRows_sound_eval M s inc v y hy_box hy_eps ψ₁ (off + 1) _
      fun c hc ↦ hsat c (List.mem_append_right _ hc)
    have hy1_eq : y ⟨M + off + 1, hlt1⟩ =
        y ⟨M + (off + 1), by simp only [LukTriForm.size_sim] at hoff; omega⟩ :=
      congrArg y (Fin.ext (by simp only; omega))
    rw [LukTriForm.eval_sim, lukSim_def, ← ih, ← hy1_eq]; linarith
  | .imp ψ₁ ψ₂, off, hoff, hsat => by
    classical
    have h1 := lukTriForm_size_pos ψ₁; have h2 := lukTriForm_size_pos ψ₂
    have hlt1 : M + off + 1 < M + s + 1 := by simp only [LukTriForm.size_imp] at hoff; omega
    have hlt2 : M + off + 1 + ψ₁.size < M + s + 1 := by
      simp only [LukTriForm.size_imp] at hoff; omega
    rw [astRows] at hsat
    have ih1 := astRows_sound_eval M s inc v y hy_box hy_eps ψ₁ (off + 1) _
      fun c hc ↦ hsat c (List.mem_append_left _ (List.mem_append_right _ hc))
    have ih2 := astRows_sound_eval M s inc v y hy_box hy_eps ψ₂ (off + 1 + ψ₁.size) _
      fun c hc ↦ hsat c (List.mem_append_right _ hc)
    have hy1_eq : y ⟨M + off + 1, hlt1⟩ =
        y ⟨M + (off + 1), by simp only [LukTriForm.size_imp] at hoff; omega⟩ :=
      congrArg y (Fin.ext (by simp only; omega))
    have hy2_eq : y ⟨M + off + 1 + ψ₁.size, hlt2⟩ =
        y ⟨M + (off + 1 + ψ₁.size), by simp only [LukTriForm.size_imp] at hoff; omega⟩ :=
      congrArg y (Fin.ext (by simp only; omega))
    let r₀ : Fin (M + s + 1) := ⟨M + off, by omega⟩
    let r₁ : Fin (M + s + 1) := ⟨M + off + 1, hlt1⟩
    let r₂ : Fin (M + s + 1) := ⟨M + off + 1 + ψ₁.size, hlt2⟩
    have hlocal : ∀ c ∈ (if ψ₁.eval v ≤ ψ₂.eval v
        then [⟨subRow r₁ r₂, 0⟩, ⟨singleRow r₀ (-1), -1⟩]
        else ⟨subRow r₂ r₁, 0⟩ :: eqConstraints (impRow r₀ r₁ r₂) 1), LPConstraint.sat c y :=
      fun c hc ↦ hsat c (List.mem_append_left _ (List.mem_append_left _ hc))
    have h01 : r₀ ≠ r₁ := by
      intro heq; have := congrArg Fin.val heq; dsimp only [r₀, r₁] at this; omega
    have h02 : r₀ ≠ r₂ := by
      intro heq; have := congrArg Fin.val heq; dsimp only [r₀, r₂] at this; omega
    have h12 : r₁ ≠ r₂ := by
      intro heq; have := congrArg Fin.val heq; dsimp only [r₁, r₂] at this; omega
    rw [LukTriForm.eval_imp, ← ih1, ← ih2, ← hy1_eq, ← hy2_eq]
    by_cases hle : ψ₁.eval v ≤ ψ₂.eval v <;> simp only [hle, ↓reduceIte] at hlocal
    · have hs1 := hlocal _ (List.mem_cons_self ..)
      have hs2 := hlocal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only [LPConstraint.sat] at hs1 hs2
      rw [subRow_dot h12, Int.cast_zero] at hs1
      rw [singleRow_dot] at hs2; norm_num at hs2
      have hy0_eq1 : y r₀ = 1 := le_antisymm (hy_box r₀).2 (by linarith)
      rw [hy0_eq1]; symm; rw [lukImp_eq_one_iff]; linarith
    · have hs1 := hlocal _ (List.mem_cons_self ..)
      have hs2 : ∀ c ∈ eqConstraints (impRow r₀ r₁ r₂) 1, c.sat y :=
        fun c hc ↦ hlocal c (List.mem_cons_of_mem _ hc)
      dsimp only [LPConstraint.sat] at hs1
      rw [subRow_dot h12.symm, Int.cast_zero] at hs1
      rw [sat_eqConstraints_iff, impRow_dot h01 h02 h12, Int.cast_one] at hs2
      rw [lukImp_def, min_eq_right (by linarith)]; linarith
  | .tri ψ₁, off, hoff, hsat => by
    classical
    have h1 := lukTriForm_size_pos ψ₁
    have hlt1 : M + off + 1 < M + s + 1 := by simp only [LukTriForm.size_tri] at hoff; omega
    rw [astRows] at hsat
    have ih := astRows_sound_eval M s inc v y hy_box hy_eps ψ₁ (off + 1) _
      fun c hc ↦ hsat c (List.mem_append_right _ hc)
    have hy1_eq : y ⟨M + off + 1, hlt1⟩ =
        y ⟨M + (off + 1), by simp only [LukTriForm.size_tri] at hoff; omega⟩ :=
      congrArg y (Fin.ext (by simp only; omega))
    let r₀ : Fin (M + s + 1) := ⟨M + off, by omega⟩
    let r₁ : Fin (M + s + 1) := ⟨M + off + 1, hlt1⟩
    let rEps : Fin (M + s + 1) := ⟨M + s, by omega⟩
    have hlocal : ∀ c ∈ (if ψ₁.eval v = 1
        then [⟨singleRow r₁ (-1), -1⟩, ⟨singleRow r₀ (-1), -1⟩]
        else [⟨twoPosRow r₁ rEps, 1⟩, ⟨singleRow r₀ 1, 0⟩]), LPConstraint.sat c y :=
      fun c hc ↦ hsat c (List.mem_append_left _ hc)
    rw [LukTriForm.eval_tri, ← ih, ← hy1_eq]
    by_cases heq1 : ψ₁.eval v = 1 <;> simp only [heq1, ↓reduceIte] at hlocal
    · have hs1 := hlocal _ (List.mem_cons_self ..)
      have hs2 := hlocal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only [LPConstraint.sat] at hs1 hs2
      rw [singleRow_dot] at hs1 hs2; norm_num at hs1 hs2
      have h1_eq1 : y r₁ = 1 := le_antisymm (hy_box r₁).2 (by linarith)
      have h0_eq1 : y r₀ = 1 := le_antisymm (hy_box r₀).2 (by linarith)
      rw [h1_eq1, h0_eq1, lukTri_one]
    · have hs1 := hlocal _ (List.mem_cons_self ..)
      have hs2 := hlocal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only [LPConstraint.sat] at hs1 hs2
      have hne : r₁ ≠ rEps := by
        intro heq; have := congrArg Fin.val heq; dsimp only [r₁, rEps] at this
        simp only [LukTriForm.size_tri] at hoff; omega
      rw [twoPosRow_dot hne, Int.cast_one] at hs1
      rw [singleRow_dot, Int.cast_zero, Int.cast_one, one_mul] at hs2
      have h0_eq0 : y r₀ = 0 := le_antisymm hs2 (hy_box r₀).1
      have h1_ne1 : y r₁ ≠ 1 := by linarith
      rw [h0_eq0, lukTri_of_ne_one h1_ne1]

private lemma factorial_le_two_pow_sq : ∀ N : ℕ, N.factorial ≤ 2 ^ (N ^ 2)
  | 0 => by norm_num
  | N + 1 => by
    have ih := factorial_le_two_pow_sq N
    have hstep : N + 1 ≤ 2 ^ (N + 1) := (Nat.lt_two_pow_self (n := N + 1)).le
    calc (N + 1).factorial = (N + 1) * N.factorial := Nat.factorial_succ N
      _ ≤ 2 ^ (N + 1) * 2 ^ (N ^ 2) := Nat.mul_le_mul hstep ih
      _ = 2 ^ (N ^ 2 + (N + 1)) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ ((N + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by rw [add_sq]; nlinarith)

private lemma exists_active_det_ne_zero {ι : Type*} [Finite ι] {N : ℕ}
    (A : Matrix ι (Fin N) ℝ) (hker : ∀ w : Fin N → ℝ, (∀ i : ι, A.mulVec w i = 0) → w = 0) :
    ∃ idx : Fin N → ι, (Matrix.of fun r j ↦ A (idx r) j).det ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let rowVec : ι → (Fin N → ℝ) := fun i ↦ A i
  let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range rowVec)
  have hW_top : W = ⊤ := by
    by_contra hne
    have hlt : Module.finrank ℝ W < Module.finrank ℝ (Fin N → ℝ) := Submodule.finrank_lt hne
    let Φ : (Fin N → ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
      { toFun := fun w ↦
          { toFun := fun u ↦ u.1 ⬝ᵥ w
            map_add' := fun u₁ u₂ ↦ add_dotProduct u₁.1 u₂.1 w
            map_smul' := fun c u ↦ by simp [smul_dotProduct] }
        map_add' := fun w₁ w₂ ↦ by ext u; simp [dotProduct_add]
        map_smul' := fun c w ↦ by ext u; simp [dotProduct_smul] }
    have hnot_inj : ¬ Function.Injective Φ := by
      intro hinj
      have hdim_range : Module.finrank ℝ (LinearMap.range Φ) = Module.finrank ℝ (Fin N → ℝ) :=
        Φ.finrank_range_of_inj hinj
      have hdim_le : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (W →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      rw [Module.finrank_linearMap_self] at hdim_le
      omega
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨w₁, w₂, hΦ, hne_w⟩ := hnot_inj
    have hw_ann : ∀ i : ι, A.mulVec (w₁ - w₂) i = 0 := fun i ↦ by
      change A i ⬝ᵥ (w₁ - w₂) = 0
      have hu : rowVec i ∈ W := Submodule.subset_span (Set.mem_range_self i)
      have heq := congrArg (fun f : W →ₗ[ℝ] ℝ ↦ f ⟨rowVec i, hu⟩) hΦ
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at heq
      rw [dotProduct_sub, sub_eq_zero]; exact heq
    exact sub_ne_zero.mpr hne_w (hker (w₁ - w₂) hw_ann)
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent ℝ (Set.range rowVec)
  have hs_fin : s.Finite := (Set.finite_range rowVec).subset hs_sub
  let _ : Finite s := hs_fin; let _ : Fintype s := Fintype.ofFinite s
  have hspan_top : Submodule.span ℝ s = ⊤ := hs_span.trans hW_top
  let b : Module.Basis s ℝ (Fin N → ℝ) :=
    Module.Basis.mk hs_lin (by rw [Subtype.range_coe]; exact hspan_top.ge)
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let e : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose idx hidx using fun r : Fin N ↦ hs_sub (e r).2
  refine ⟨idx, ?_⟩
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r j ↦ A (idx r) j
  have hB_span : Submodule.span ℝ (Set.range (fun r ↦ B r)) = ⊤ := by
    have hrange : Set.range (fun r ↦ B r) = s := by
      ext x; simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩; have hx : B r = (e r).1 := hidx r; rw [hx]; exact (e r).2
      · intro hxs; refine ⟨e.symm ⟨x, hxs⟩, ?_⟩
        have hx : B (e.symm ⟨x, hxs⟩) = (e (e.symm ⟨x, hxs⟩)).1 := hidx _; simpa using hx
    rw [hrange]; exact hspan_top
  intro hdet
  obtain ⟨w, hw_ne, hBw⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hall_dot : ∀ x ∈ Submodule.span ℝ (Set.range (fun r ↦ B r)), x ⬝ᵥ w = 0 := fun x hx ↦
    Submodule.span_induction (fun y hy ↦ by obtain ⟨r, rfl⟩ := hy; exact congr_fun hBw r)
      (zero_dotProduct w) (fun _ _ _ _ h1 h2 ↦ by rw [add_dotProduct, h1, h2, add_zero])
      (fun a _ _ h1 ↦ by rw [smul_dotProduct, h1, smul_zero]) hx
  apply hw_ne; ext j
  have hj_mem : Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (Set.range (fun r ↦ B r)) := by
    rw [hB_span]; trivial
  simpa [dotProduct, Pi.single_apply, apply_ite] using hall_dot (Pi.single j 1) hj_mem

end SmallDenominatorLP

/-- **Small-Denominator Rational Vertex Theorem (`ℕ` form)**: whenever a compact `Ł_△` formula `φ`
evaluates to `1` at a probability mixture `u` of `M` Boolean indicator profiles `inc`, there exists
an integer denominator `q` with `1 ≤ q ≤ (M + φ.size + 1)!` and `q ≤ 2 ^ ((M + φ.size + 1) ^ 2)`
and integer weights `wt : Fin M → ℕ` summing to `q` such that `φ.evalScaledNat q` achieves `q`. -/
theorem exists_bounded_nat_weights_of_lukTri_eval_eq_one {V : Type*} {M : ℕ}
    (inc : V → Fin M → Bool) (φ : LukTriForm V)
    (h : ∃ u : Fin M → ℝ, (∀ k, 0 ≤ u k) ∧ (∑ k : Fin M, u k = 1) ∧
      φ.eval (fun p ↦ ∑ k : Fin M, if inc p k then u k else 0) = 1) :
    ∃ (q : ℕ) (wt : Fin M → ℕ),
      0 < q ∧
      q ≤ (M + φ.size + 1).factorial ∧
      q ≤ 2 ^ ((M + φ.size + 1) ^ 2) ∧
      (∑ k : Fin M, wt k = q) ∧
      φ.evalScaledNat q (fun p ↦ ∑ k : Fin M, if inc p k then wt k else 0) = q := by
  classical
  obtain ⟨u, hu_nn, hu_sum, hφ_eval⟩ := h
  let N := M + φ.size + 1
  let v : V → ℝ := fun p ↦ ∑ k : Fin M, if inc p k then u k else 0
  have hv_Icc : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    refine ⟨Finset.sum_nonneg fun k _ ↦ by split_ifs <;> linarith [hu_nn k], ?_⟩
    calc v p ≤ ∑ k : Fin M, u k := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> linarith [hu_nn k]
      _ = 1 := hu_sum
  have hgap := minTriGap_pos_and_le_one hv_Icc φ
  let ε₀ : ℝ := minTriGap v φ
  let boxRows : List (LPConstraint N) :=
    (List.finRange N).flatMap fun j ↦ [⟨singleRow j (-1), 0⟩, ⟨singleRow j 1, 1⟩]
  let sumRows : List (LPConstraint N) := eqConstraints (uVec N (fun _ : Fin M ↦ 1)) 1
  let rootRow : LPConstraint N := ⟨singleRow ⟨M, by omega⟩ (-1), -1⟩
  let treeRows : List (LPConstraint N) := astRows M φ.size inc v φ 0 (by omega)
  let rows : List (LPConstraint N) := boxRows ++ sumRows ++ [rootRow] ++ treeRows
  have hrows_bounded : ∀ c ∈ rows, c.bounded := by
    intro c hc
    simp only [rows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((hc | hc) | rfl) | hc
    · rw [List.mem_flatMap] at hc; rcases hc with ⟨j, _, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact singleRow_bounded j (by norm_num)
    · exact bounded_eqConstraints (uVec_bounded fun _ ↦ by norm_num) 1 c hc
    · exact singleRow_bounded _ (by norm_num)
    · exact astRows_bounded M φ.size inc v φ 0 (by omega) c hc
  let ι := Fin rows.length
  let A : Matrix ι (Fin N) ℤ := Matrix.of fun i j ↦ (rows[i]).row j
  let b : ι → ℤ := fun i ↦ (rows[i]).rhs
  let A_real : Matrix ι (Fin N) ℝ := A.map (Int.cast : ℤ → ℝ)
  let b_real : ι → ℝ := fun i ↦ (b i : ℝ)
  let P : Set (Fin N → ℝ) := A_real.halfspacePolyhedron b_real
  have hP_iff (y : Fin N → ℝ) : y ∈ P ↔ ∀ c ∈ rows, c.sat y := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro hy c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact hy ⟨i, hi⟩
    · intro hy i; exact hy rows[i] (List.getElem_mem _)
  let rEps : Fin N := ⟨M + φ.size, by omega⟩
  let y0 : Fin N → ℝ := fun j ↦
    if h1 : (j : ℕ) < M then u ⟨j, h1⟩
    else if h2 : (j : ℕ) < M + φ.size then astEval v φ ((j : ℕ) - M)
    else ε₀
  have hy0_u (k : Fin M) : y0 ⟨k, by omega⟩ = u k := by simp [y0, k.2]
  have hy0_eps : y0 rEps = ε₀ := by
    have h1 : ¬ (rEps : ℕ) < M := by simp [rEps]
    have h2 : ¬ (rEps : ℕ) < M + φ.size := by simp [rEps]
    simp [y0, h1, h2]
  have hy0_Icc : ∀ j : Fin N, y0 j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    dsimp only [y0]; split_ifs with h1 h2
    · exact ⟨hu_nn ⟨j, h1⟩, (Finset.single_le_sum (fun k _ ↦ hu_nn k) (Finset.mem_univ _)).trans_eq
        hu_sum⟩
    · exact astEval_mem_Icc hv_Icc φ ((j : ℕ) - M)
    · exact ⟨hgap.1.le, hgap.2⟩
  have hy0_P : y0 ∈ P := by
    rw [hP_iff]; intro c hc
    simp only [rows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((hc | hc) | rfl) | hc
    · rw [List.mem_flatMap] at hc; rcases hc with ⟨j, _, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> dsimp only [LPConstraint.sat] <;> rw [singleRow_dot]
      · norm_num; exact (hy0_Icc j).1
      · norm_num; exact (hy0_Icc j).2
    · refine (sat_eqConstraints_iff _ 1 y0).mpr ?_ c hc
      rw [uVec_dot (by omega)]; simpa [hy0_u] using hu_sum
    · dsimp only [LPConstraint.sat, rootRow]; rw [singleRow_dot]
      have hroot0 : y0 ⟨M, by omega⟩ = 1 := by
        have hnot : ¬ (M : ℕ) < M := lt_irrefl M
        have hlt : M < M + φ.size := Nat.lt_add_of_pos_right (lukTriForm_size_pos φ)
        simpa [y0, hnot, hlt, astEval_zero] using hφ_eval
      rw [hroot0]; norm_num
    · refine astRows_sat_witness M φ.size inc hv_Icc y0 (fun p ↦ ?_) (hy0_eps ▸ hgap.1.le)
        φ 0 (by omega) (hy0_eps ▸ le_rfl) (fun k hk ↦ ?_) c hc
      · simp only [hy0_u]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
      · have hnot : ¬ M + 0 + k < M := by omega
        have hlt : M + 0 + k < M + φ.size := by omega
        dsimp only [y0]; split_ifs
        exact congrArg (astEval v φ) (by omega)
  have hP_box : P ⊆ Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) := by
    intro y hy j _
    have hsat := (hP_iff y).mp hy
    have h1 : LPConstraint.sat ⟨singleRow j (-1), 0⟩ y := hsat _ <| by
      simp only [rows, boxRows, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl (Or.inl (Or.inl ⟨j, Or.inl rfl⟩))
    have h2 : LPConstraint.sat ⟨singleRow j 1, 1⟩ y := hsat _ <| by
      simp only [rows, boxRows, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl (Or.inl (Or.inl ⟨j, Or.inr rfl⟩))
    dsimp only [LPConstraint.sat] at h1 h2; rw [singleRow_dot] at h1 h2; norm_num at h1 h2
    exact ⟨h1, h2⟩
  have hP_comp : IsCompact P :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      (A_real.isClosed_halfspacePolyhedron b_real) hP_box
  have hP_conv : Convex ℝ P := A_real.convex_halfspacePolyhedron b_real
  have hy0_conv : y0 ∈ convexHull ℝ (P.extremePoints ℝ) := by
    rw [hP_comp.convexHull_extremePoints hP_conv]; exact hy0_P
  obtain ⟨y, hy_ext, hy_eps⟩ : ∃ y ∈ P.extremePoints ℝ, 0 < y rEps := by
    by_contra hno; push Not at hno
    have hconv_half : Convex ℝ {y : Fin N → ℝ | y rEps ≤ 0} :=
      (convex_Iic (0 : ℝ)).linear_preimage (LinearMap.proj rEps : (Fin N → ℝ) →ₗ[ℝ] ℝ)
    have hy0_le : y0 rEps ≤ 0 := convexHull_min (fun z hz ↦ hno z hz) hconv_half hy0_conv
    linarith [hy0_eps, hgap.1]
  obtain ⟨hy_P, hy_ker⟩ := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hy_ext
  let I := {i : ι // A_real.mulVec y i = b_real i}
  let A_act : Matrix I (Fin N) ℝ := Matrix.of fun i j ↦ A_real i.1 j
  have hA_act_ker : ∀ w : Fin N → ℝ, (∀ i : I, A_act.mulVec w i = 0) → w = 0 := fun w hw ↦
    hy_ker w fun i hi ↦ hw ⟨i, hi⟩
  obtain ⟨idx, hB_real_det⟩ := exists_active_det_ne_zero A_act hA_act_ker
  let B : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun r j ↦ A (idx r).1 j
  have hB_map : B.map (Int.cast : ℤ → ℝ) = Matrix.of fun r j ↦ A_act (idx r) j := rfl
  have hdet_cast : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det B).symm
  have hB_det_real : (B.det : ℝ) ≠ 0 := by rw [← hdet_cast, hB_map]; exact hB_real_det
  have hB_det : B.det ≠ 0 := fun h0 ↦ hB_det_real (by simp [h0])
  let b_sub : Fin N → ℤ := fun r ↦ b (idx r).1
  let y_num : Fin N → ℤ := B.cramer b_sub
  have hcramer : B.mulVec y_num = B.det • b_sub := Matrix.mulVec_cramer B b_sub
  have hcramer_real : (B.map (Int.cast : ℤ → ℝ)).mulVec (fun j ↦ (y_num j : ℝ)) =
      (B.map (Int.cast : ℤ → ℝ)).mulVec ((B.det : ℝ) • y) := by
    have hleft : (B.map (Int.cast : ℤ → ℝ)).mulVec (fun j ↦ (y_num j : ℝ)) =
        fun r ↦ ((B.mulVec y_num) r : ℝ) := by ext r; simp [Matrix.mulVec, dotProduct]
    have hBy : (B.map (Int.cast : ℤ → ℝ)).mulVec y = fun r ↦ (b_sub r : ℝ) := by
      ext r; exact (idx r).2
    rw [hleft, hcramer, Matrix.mulVec_smul, hBy]; ext r; simp
  have hmul_adj : ((B.map (Int.cast : ℤ → ℝ)).adjugate * (B.map (Int.cast : ℤ → ℝ))).mulVec
      ((B.det : ℝ) • y - fun j ↦ (y_num j : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hcramer_real, sub_self, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, hdet_cast, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul_adj
  have hy_det : (B.det : ℝ) • y = fun j ↦ (y_num j : ℝ) := by
    ext j; have hj := congrFun hmul_adj j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, mul_eq_zero] at hj
    exact eq_of_sub_eq_zero (hj.resolve_left hB_det_real)
  let q : ℕ := B.det.natAbs
  have hq_pos : 0 < q := Int.natAbs_pos.mpr hB_det
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  let n_vec : Fin N → ℤ := if 0 ≤ B.det then y_num else -y_num
  have hq_eq : ∀ j : Fin N, (q : ℝ) * y j = (n_vec j : ℝ) := fun j ↦ by
    have hj := congrFun hy_det j; simp only [Pi.smul_apply, smul_eq_mul] at hj
    by_cases hsign : 0 ≤ B.det
    · have hqd : (q : ℤ) = B.det := Int.natAbs_of_nonneg hsign
      have hqr : (q : ℝ) = (B.det : ℝ) := by rw [← Int.cast_natCast, hqd]
      simp [n_vec, hsign, hqr, hj]
    · have hqd : (q : ℤ) = -B.det := Int.ofNat_natAbs_of_nonpos (not_le.mp hsign).le
      have hqr : (q : ℝ) = -(B.det : ℝ) := by rw [← Int.cast_natCast, hqd, Int.cast_neg]
      simp [n_vec, hsign, hqr, ← hj]
  have hy_box : ∀ j : Fin N, 0 ≤ y j ∧ y j ≤ 1 := fun j ↦ hP_box hy_P j (Set.mem_univ j)
  have hn_nn : ∀ j : Fin N, 0 ≤ n_vec j := fun j ↦ by
    have hr : (0 : ℝ) ≤ (n_vec j : ℝ) := by rw [← hq_eq j]; exact mul_nonneg hq_real.le (hy_box j).1
    exact_mod_cast hr
  let nat_y : Fin N → ℕ := fun j ↦ (n_vec j).toNat
  have hnat_y_eq : ∀ j : Fin N, (nat_y j : ℝ) = (q : ℝ) * y j := fun j ↦ by
    have hto : ((n_vec j).toNat : ℤ) = n_vec j := Int.toNat_of_nonneg (hn_nn j)
    calc (nat_y j : ℝ) = (((n_vec j).toNat : ℤ) : ℝ) := by norm_cast
      _ = (n_vec j : ℝ) := by rw [hto]
      _ = (q : ℝ) * y j := (hq_eq j).symm
  let wt : Fin M → ℕ := fun k ↦ nat_y ⟨k, by omega⟩
  have hq_fac : q ≤ N.factorial := by
    have hB_bounded : ∀ i j : Fin N, |B i j| ≤ 1 := fun i j ↦
      hrows_bounded rows[(idx i).1] (List.getElem_mem _) j
    have hdet_abs : |B.det| ≤ (N.factorial : ℤ) := by
      rw [Matrix.det_apply]
      calc |∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, B (σ i) i|
          ≤ ∑ σ : Equiv.Perm (Fin N), |Equiv.Perm.sign σ • ∏ i : Fin N, B (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin N), (1 : ℤ) := Finset.sum_le_sum fun σ _ ↦ by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · rw [Units.smul_def, hs]; simp only [Units.val_one, one_smul, Finset.abs_prod]
              exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hB_bounded (σ i) i
            · rw [Units.smul_def, hs]
              simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, abs_neg,
                Finset.abs_prod]
              exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hB_bounded (σ i) i
        _ = (N.factorial : ℤ) := by simp [Finset.sum_const, Fintype.card_perm]
    exact_mod_cast (by simpa [q, Int.natCast_natAbs] using hdet_abs : (q : ℤ) ≤ (N.factorial : ℤ))
  have hy_sat : ∀ c ∈ rows, c.sat y := (hP_iff y).mp hy_P
  have hwt_sum : ∑ k : Fin M, wt k = q := by
    have hy_sum1 : ∑ k : Fin M, y ⟨k, by omega⟩ = 1 := by
      have hs := (sat_eqConstraints_iff _ 1 y).mp fun c hc ↦
        hy_sat c (by simp only [rows, List.mem_append]; exact Or.inl (Or.inl (Or.inr hc)))
      rw [uVec_dot (by omega)] at hs; simpa using hs
    have hreal_sum : ((∑ k : Fin M, wt k : ℕ) : ℝ) = (q : ℝ) := by
      calc ((∑ k : Fin M, wt k : ℕ) : ℝ)
          = ∑ k : Fin M, (nat_y ⟨k, by omega⟩ : ℝ) := by push_cast; rfl
        _ = ∑ k : Fin M, (q : ℝ) * y ⟨k, by omega⟩ :=
            Finset.sum_congr rfl fun k _ ↦ hnat_y_eq ⟨k, by omega⟩
        _ = (q : ℝ) * ∑ k : Fin M, y ⟨k, by omega⟩ := (Finset.mul_sum ..).symm
        _ = (q : ℝ) := by rw [hy_sum1, mul_one]
    exact_mod_cast hreal_sum
  have hy_root1 : y ⟨M, by omega⟩ = 1 := by
    have hs : rootRow.sat y := hy_sat rootRow (by simp [rows])
    dsimp only [LPConstraint.sat, rootRow] at hs; rw [singleRow_dot] at hs; norm_num at hs
    exact le_antisymm (hy_box ⟨M, by omega⟩).2 hs
  have hy_tree : φ.eval (fun p ↦ ∑ k : Fin M, if inc p k then y ⟨k, by omega⟩ else 0) = 1 := by
    have hsat_tree : ∀ c ∈ treeRows, c.sat y := fun c hc ↦ hy_sat c (by simp [rows, hc])
    rw [← astRows_sound_eval M φ.size inc v y hy_box hy_eps φ 0 (by omega) hsat_tree]
    exact hy_root1
  let num : V → ℕ := fun p ↦ ∑ k : Fin M, if inc p k then wt k else 0
  have hnum_le : ∀ p, num p ≤ q := fun p ↦
    (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans_eq
      hwt_sum
  have hnum_div : (fun p ↦ (num p : ℝ) / (q : ℝ)) =
      fun p ↦ ∑ k : Fin M, if inc p k then y ⟨k, by omega⟩ else 0 := by
    ext p
    have hcast : (num p : ℝ) = (q : ℝ) * ∑ k : Fin M, if inc p k then y ⟨k, by omega⟩ else 0 := by
      calc (num p : ℝ)
          = ∑ k : Fin M, if inc p k then (nat_y ⟨k, by omega⟩ : ℝ) else 0 := by
            dsimp only [num, wt]; push_cast
            refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
        _ = ∑ k : Fin M, if inc p k then (q : ℝ) * y ⟨k, by omega⟩ else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> [exact hnat_y_eq ⟨k, by omega⟩; rfl]
        _ = (q : ℝ) * ∑ k : Fin M, if inc p k then y ⟨k, by omega⟩ else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
    rw [hcast, mul_div_cancel_left₀ _ hq_real.ne']
  refine ⟨q, wt, hq_pos, hq_fac, hq_fac.trans (factorial_le_two_pow_sq N), hwt_sum, ?_⟩
  rw [← LukTriForm.eval_div_eq_one_iff_evalScaledNat_eq hq_pos hnum_le φ, hnum_div]
  exact hy_tree

/-- **Small-Denominator Rational Vertex Theorem (`ℝ` form)**: real-valued consequence of
`exists_bounded_nat_weights_of_lukTri_eval_eq_one` expressing the witness directly via
`LukTriForm.eval` on the rational weights `(wt k : ℝ) / (q : ℝ)`. -/
theorem exists_bounded_rat_weights_of_lukTri_eval_eq_one {V : Type*} {M : ℕ}
    (inc : V → Fin M → Bool) (φ : LukTriForm V)
    (h : ∃ u : Fin M → ℝ, (∀ k, 0 ≤ u k) ∧ (∑ k : Fin M, u k = 1) ∧
      φ.eval (fun p ↦ ∑ k : Fin M, if inc p k then u k else 0) = 1) :
    ∃ (q : ℕ) (wt : Fin M → ℕ),
      0 < q ∧
      q ≤ (M + φ.size + 1).factorial ∧
      q ≤ 2 ^ ((M + φ.size + 1) ^ 2) ∧
      (∑ k : Fin M, wt k = q) ∧
      φ.eval (fun p ↦ (∑ k : Fin M, if inc p k then (wt k : ℝ) else 0) / (q : ℝ)) = 1 := by
  obtain ⟨q, wt, hq_pos, hq_fac, hq_pow, hwt_sum, heval⟩ :=
    exists_bounded_nat_weights_of_lukTri_eval_eq_one inc φ h
  let num : V → ℕ := fun p ↦ ∑ k : Fin M, if inc p k then wt k else 0
  have hnum_le : ∀ p, num p ≤ q := fun p ↦
    (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans_eq
      hwt_sum
  have hcast : (fun p ↦ (∑ k : Fin M, if inc p k then (wt k : ℝ) else 0) / (q : ℝ)) =
      fun p ↦ (num p : ℝ) / (q : ℝ) := by
    ext p; congr 1; dsimp only [num]; push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  refine ⟨q, wt, hq_pos, hq_fac, hq_pow, hwt_sum, ?_⟩
  rw [hcast, LukTriForm.eval_div_eq_one_iff_evalScaledNat_eq hq_pos hnum_le φ]
  exact heval

end Papers.arxiv_2303_04565
