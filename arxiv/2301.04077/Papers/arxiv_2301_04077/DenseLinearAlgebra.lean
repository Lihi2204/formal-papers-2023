module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Computable Field Linear Algebra for Minimization and Learning

This module provides computable row-echelon basis selection and Gauss-Jordan matrix inversion over
any field `K` with decidable equality (`[Field K] [DecidableEq K]`), used by the executable
Sakarovitch minimization and Beimel et al. learning algorithms in `MinimizationAndLearning`
(`main.tex:42,221-225`).

## Main definitions

* `firstNonzero?`, `denseReduce`, `denseInsertPivot`, `selectIndependentIndices`: computable
  row-echelon reduction and maximal linearly independent subset selection.
* `gaussJordanInv`: computable Gauss-Jordan matrix inversion on `Matrix (Fin r) (Fin r) K`.

## Main results

* `selectIndependentIndices_spec`: the selected rows form a linearly independent basis with the
  same linear span as the full list of rows.
* `gaussJordanInv_mul`, `mul_gaussJordanInv`: whenever `IsUnit M`, `gaussJordanInv M` is the
  exact two-sided inverse of `M`.
-/

public section

namespace Papers.arxiv_2301_04077

open Matrix

/-! ### Computable Row-Echelon Reduction and Basis Selection -/

section DenseEchelon

variable {K : Type*} [Field K]

/-- Return the first coordinate index `i : Fin m` where `v i ≠ 0`, or `none` if `v = 0`. -/
def firstNonzero? [DecidableEq K] {m : ℕ} (v : Fin m → K) : Option (Fin m) :=
  (List.finRange m).find? fun i => decide (v i ≠ 0)

theorem firstNonzero?_eq_none_iff [DecidableEq K] {m : ℕ} (v : Fin m → K) :
    firstNonzero? v = none ↔ v = 0 := by
  rw [firstNonzero?, List.find?_eq_none]
  constructor
  · intro h
    ext i
    have hi := h i (List.mem_finRange i)
    simpa using hi
  · rintro rfl i _
    simp

theorem firstNonzero?_eq_some [DecidableEq K] {m : ℕ} {v : Fin m → K} {p : Fin m}
    (h : firstNonzero? v = some p) : v p ≠ 0 ∧ ∀ q < p, v q = 0 := by
  rw [firstNonzero?, List.find?_eq_some_iff_append] at h
  obtain ⟨hp, as, bs, hrange, hnot⟩ := h
  refine ⟨by simpa using hp, fun q hqp => ?_⟩
  have hmem : q ∈ as ++ p :: bs := by rw [← hrange]; exact List.mem_finRange q
  rcases List.mem_append.mp hmem with hqa | hqpb
  · have hq := hnot q hqa
    simpa using hq
  · rcases List.mem_cons.mp hqpb with rfl | hqb
    · exact absurd hqp (lt_irrefl _)
    · exfalso
      have hpair : List.Pairwise (· < ·) (as ++ p :: bs) := by
        rw [← hrange, List.pairwise_iff_get]
        intro i j hij; simpa using hij
      have hps := (List.pairwise_append.mp hpair).2.1
      exact Nat.not_lt.mpr (le_of_lt ((List.pairwise_cons.mp hps).1 q hqb)) hqp

/-- Reduce `v : Fin m → K` against an ascending pivot-echelon basis `basis`. -/
def denseReduce [DecidableEq K] {m : ℕ} (basis : List (Fin m × (Fin m → K)))
    (v : Fin m → K) : Fin m → K :=
  basis.foldl (fun acc pb => if acc pb.1 = 0 then acc else acc - acc pb.1 • pb.2) v

/-- Insert a normalized pivot pair `(p, b)` into an ascending pivot list. -/
def denseInsertPivot {m : ℕ} (pb : Fin m × (Fin m → K)) :
    List (Fin m × (Fin m → K)) → List (Fin m × (Fin m → K))
  | [] => [pb]
  | x :: xs => if pb.1 < x.1 then pb :: x :: xs else x :: denseInsertPivot pb xs

private def DenseEchelon {m : ℕ} (basis : List (Fin m × (Fin m → K))) : Prop :=
  basis.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ pb ∈ basis, pb.2 pb.1 = 1 ∧ ∀ q < pb.1, pb.2 q = 0

private def denseSpan {m : ℕ} (basis : List (Fin m × (Fin m → K))) :
    Submodule K (Fin m → K) :=
  Submodule.span K (Set.range fun i : Fin basis.length => basis[i].2)

private theorem denseBasis_mem_span {m : ℕ} {basis : List (Fin m × (Fin m → K))}
    {pb : Fin m × (Fin m → K)} (h : pb ∈ basis) : pb.2 ∈ denseSpan basis := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

private theorem denseReduce_sub_mem_span [DecidableEq K] {m : ℕ}
    (basis : List (Fin m × (Fin m → K))) (v : Fin m → K) :
    denseReduce basis v - v ∈ denseSpan basis := by
  have hgen : ∀ (rest : List (Fin m × (Fin m → K))) (acc : Fin m → K),
      (∀ pb ∈ rest, pb.2 ∈ denseSpan basis) →
      rest.foldl (fun a pb => if a pb.1 = 0 then a else a - a pb.1 • pb.2) acc - acc ∈
        denseSpan basis := by
    intro rest
    induction rest with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hrest
      simp only [List.foldl_cons]
      have hx : x.2 ∈ denseSpan basis := hrest x (by simp)
      have hxs : ∀ pb ∈ xs, pb.2 ∈ denseSpan basis := fun pb hpb => hrest pb (by simp [hpb])
      split_ifs with h
      · exact ih acc hxs
      · have ih' := ih (acc - acc x.1 • x.2) hxs
        have heq : xs.foldl (fun a pb => if a pb.1 = 0 then a else a - a pb.1 • pb.2)
            (acc - acc x.1 • x.2) - acc =
            (xs.foldl (fun a pb => if a pb.1 = 0 then a else a - a pb.1 • pb.2)
              (acc - acc x.1 • x.2) - (acc - acc x.1 • x.2)) - acc x.1 • x.2 := by
          abel
        rw [heq]
        exact Submodule.sub_mem _ ih' (Submodule.smul_mem _ _ hx)
  exact hgen basis v (fun pb hpb => denseBasis_mem_span hpb)

private theorem denseReduce_pivot_zero [DecidableEq K] {m : ℕ}
    {basis : List (Fin m × (Fin m → K))} (hech : DenseEchelon basis) (v : Fin m → K) :
    ∀ pb ∈ basis, denseReduce basis v pb.1 = 0 := by
  have hgen : ∀ (rest : List (Fin m × (Fin m → K))) (acc : Fin m → K),
      DenseEchelon rest →
      ∀ pb ∈ rest,
        (rest.foldl (fun a x => if a x.1 = 0 then a else a - a x.1 • x.2) acc) pb.1 = 0 := by
    intro rest
    induction rest with
    | nil => intro _ _ _ hmem; simp at hmem
    | cons x xs ih =>
      intro acc hrest pb hpb
      have hpair : (∀ y ∈ xs, x.1 < y.1) ∧ xs.Pairwise (fun a b => a.1 < b.1) := by
        simpa [DenseEchelon] using hrest.1
      have hx_prop : x.2 x.1 = 1 ∧ ∀ q < x.1, x.2 q = 0 := hrest.2 x (by simp)
      have hxs_ech : DenseEchelon xs := ⟨hpair.2, fun z hz => hrest.2 z (by simp [hz])⟩
      let acc' := if acc x.1 = 0 then acc else acc - acc x.1 • x.2
      have hx_zero : acc' x.1 = 0 := by
        dsimp [acc']
        split_ifs with hx
        · exact hx
        · simp [hx_prop.1]
      have h_keep_zero : ∀ (ys : List (Fin m × (Fin m → K))) (a : Fin m → K),
          (∀ y ∈ ys, x.1 < y.1) →
          (∀ y ∈ ys, y.2 y.1 = 1 ∧ ∀ q < y.1, y.2 q = 0) →
          a x.1 = 0 →
          (ys.foldl (fun u y => if u y.1 = 0 then u else u - u y.1 • y.2) a) x.1 = 0 := by
        intro ys
        induction ys with
        | nil => intro a _ _ ha; exact ha
        | cons y ys' ihy =>
          intro a hlt hyprop ha
          simp only [List.foldl_cons]
          refine ihy _ (fun z hz => hlt z (by simp [hz]))
            (fun z hz => hyprop z (by simp [hz])) ?_
          split_ifs with hy
          · exact ha
          · have hxy : x.1 < y.1 := hlt y (by simp)
            have hyx : y.2 x.1 = 0 := (hyprop y (by simp)).2 x.1 hxy
            simp [ha, hyx]
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hpb with rfl | hmem
      · exact h_keep_zero xs acc' hpair.1 (fun z hz => hrest.2 z (by simp [hz])) hx_zero
      · exact ih acc' hxs_ech pb hmem
  exact hgen basis v hech

private theorem denseEchelon_linear_combo_zero {m : ℕ} {basis : List (Fin m × (Fin m → K))}
    (hech : DenseEchelon basis) (c : Fin basis.length → K)
    (hzero : ∀ pb ∈ basis, (∑ i : Fin basis.length, c i • basis[i].2) pb.1 = 0) :
    c = 0 := by
  classical
  by_contra hc
  have hex : ∃ i : Fin basis.length, c i ≠ 0 := by
    by_contra hnone
    apply hc
    ext i
    by_contra hci
    exact hnone ⟨i, hci⟩
  let S : Finset (Fin basis.length) := Finset.univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hp₀_one : basis[i₀].2 basis[i₀].1 = 1 :=
    (hech.2 basis[i₀] (List.getElem_mem _)).1
  have hsum0 : (∑ i : Fin basis.length, c i • basis[i].2) basis[i₀].1 = 0 :=
    hzero basis[i₀] (List.getElem_mem _)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum0
  have hterm : ∀ i : Fin basis.length,
      c i * basis[i].2 basis[i₀].1 = if i = i₀ then c i₀ else 0 := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · have hnotS : i ∉ S := fun hm => Nat.not_le.mpr hlt (Finset.min'_le S i hm)
      have hci : c i = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hci, ne_of_lt hlt]
    · simp only [↓reduceIte]
      rw [hp₀_one, mul_one]
    · have hp_lt : basis[i₀].1 < basis[i].1 :=
        (List.pairwise_iff_get.mp hech.1) i₀ i hgt
      have hzero_i : basis[i].2 basis[i₀].1 = 0 :=
        (hech.2 basis[i] (List.getElem_mem _)).2 basis[i₀].1 hp_lt
      simp only [ne_of_gt hgt, ↓reduceIte]
      rw [hzero_i, mul_zero]
  simp_rw [hterm] at hsum0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
  exact hci₀ hsum0

private theorem denseReduce_eq_zero_iff [DecidableEq K] {m : ℕ}
    {basis : List (Fin m × (Fin m → K))} (hech : DenseEchelon basis) (v : Fin m → K) :
    denseReduce basis v = 0 ↔ v ∈ denseSpan basis := by
  have hdiff := denseReduce_sub_mem_span basis v
  constructor
  · intro he
    rw [he, zero_sub] at hdiff
    exact neg_mem_iff.mp hdiff
  · intro hv
    have hr_mem : denseReduce basis v ∈ denseSpan basis := by
      have heq : denseReduce basis v = (denseReduce basis v - v) + v := by abel
      rw [heq]
      exact Submodule.add_mem _ hdiff hv
    rw [denseSpan, Submodule.mem_span_range_iff_exists_fun] at hr_mem
    obtain ⟨c, hc⟩ := hr_mem
    have hzero : ∀ pb ∈ basis, (∑ i : Fin basis.length, c i • basis[i].2) pb.1 = 0 := by
      intro pb hpb
      rw [hc]
      exact denseReduce_pivot_zero hech v pb hpb
    have hc0 := denseEchelon_linear_combo_zero hech c hzero
    rw [hc0] at hc
    simpa using hc.symm

private theorem denseEchelon_linearIndependent {m : ℕ} {basis : List (Fin m × (Fin m → K))}
    (hech : DenseEchelon basis) :
    LinearIndependent K (fun i : Fin basis.length => basis[i].2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero : ∀ pb ∈ basis, (∑ j : Fin basis.length, c j • basis[j].2) pb.1 = 0 := by
    intro pb _
    rw [hc, Pi.zero_apply]
  exact congrFun (denseEchelon_linear_combo_zero hech c hzero) i

omit [Field K] in
private theorem denseInsertPivot_mem_iff {m : ℕ} (pb : Fin m × (Fin m → K))
    (basis : List (Fin m × (Fin m → K))) (x : Fin m × (Fin m → K)) :
    x ∈ denseInsertPivot pb basis ↔ x = pb ∨ x ∈ basis := by
  induction basis with
  | nil => simp [denseInsertPivot]
  | cons y ys ih =>
    simp only [denseInsertPivot]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

omit [Field K] in
private theorem denseInsertPivot_pairwise {m : ℕ} {pb : Fin m × (Fin m → K)}
    {basis : List (Fin m × (Fin m → K))}
    (hp : basis.Pairwise (fun x y => x.1 < y.1))
    (hne : ∀ x ∈ basis, pb.1 ≠ x.1) :
    (denseInsertPivot pb basis).Pairwise (fun x y => x.1 < y.1) := by
  induction basis with
  | nil => simp [denseInsertPivot]
  | cons y ys ih =>
    simp only [denseInsertPivot]
    have hpy : pb.1 ≠ y.1 := hne y (by simp)
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hlt
      · exact lt_trans hlt ((List.pairwise_cons.mp hp).1 z hmem)
    · have hgt : y.1 < pb.1 := lt_of_le_of_ne (not_lt.mp hlt) hpy.symm
      refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hp).2
        (fun z hz => hne z (by simp [hz]))⟩
      intro z hz
      rw [denseInsertPivot_mem_iff] at hz
      rcases hz with rfl | hmem
      · exact hgt
      · exact (List.pairwise_cons.mp hp).1 z hmem

private theorem denseSpan_insertPivot {m : ℕ} (pb : Fin m × (Fin m → K))
    (basis : List (Fin m × (Fin m → K))) :
    denseSpan (denseInsertPivot pb basis) =
      Submodule.span K (insert pb.2 (Set.range fun i : Fin basis.length => basis[i].2)) := by
  have set_eq : (Set.range fun i : Fin (denseInsertPivot pb basis).length =>
      (denseInsertPivot pb basis)[i].2) =
      insert pb.2 (Set.range fun i : Fin basis.length => basis[i].2) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : (denseInsertPivot pb basis)[i] ∈ denseInsertPivot pb basis :=
        List.getElem_mem _
      rw [denseInsertPivot_mem_iff] at hmem
      rcases hmem with heq | hmem
      · left; rw [heq]
      · right
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        exact ⟨⟨j, hj⟩, congrArg Prod.snd hjeq⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · have hmem : pb ∈ denseInsertPivot pb basis :=
          (denseInsertPivot_mem_iff pb basis pb).mpr (Or.inl rfl)
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi, hieq⟩ := hmem
        exact ⟨⟨i, hi⟩, congrArg Prod.snd hieq⟩
      · have hmem : basis[j] ∈ denseInsertPivot pb basis :=
          (denseInsertPivot_mem_iff pb basis basis[j]).mpr (Or.inr (List.getElem_mem _))
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi, hieq⟩ := hmem
        exact ⟨⟨i, hi⟩, congrArg Prod.snd hieq⟩
  rw [denseSpan, set_eq]

private theorem denseSpan_add_eq [DecidableEq K] {m : ℕ} (basis : List (Fin m × (Fin m → K)))
    (v : Fin m → K) {p : Fin m} (hp : firstNonzero? (denseReduce basis v) = some p) :
    denseSpan (denseInsertPivot (p, (denseReduce basis v p)⁻¹ • denseReduce basis v) basis) =
      Submodule.span K (insert v (Set.range fun i : Fin basis.length => basis[i].2)) := by
  set r := denseReduce basis v
  have hrp : r p ≠ 0 := (firstNonzero?_eq_some hp).1
  rw [denseSpan_insertPivot]
  have hdiff : r - v ∈ denseSpan basis := denseReduce_sub_mem_span basis v
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro u (rfl | ⟨i, rfl⟩)
    · have hr : r = (r - v) + v := by abel
      refine Submodule.smul_mem _ (r p)⁻¹ ?_
      rw [hr]
      exact Submodule.add_mem _ (Submodule.span_mono (Set.subset_insert _ _) hdiff)
        (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro w (hw | ⟨i, rfl⟩)
    · rw [hw]
      have hv : v = r p • ((r p)⁻¹ • r) - (r - v) := by
        rw [smul_smul, mul_inv_cancel₀ hrp, one_smul]
        abel
      rw [hv]
      refine Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.span_mono (Set.subset_insert _ _) hdiff)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- Select indices of a maximal linearly independent subset of `rows : Fin k → (Fin m → K)`
in order, together with the corresponding reduced echelon basis. -/
def selectIndependentIndicesAux [DecidableEq K] {k m : ℕ} (rows : Fin k → (Fin m → K)) :
    List (Fin k) → List (Fin m × (Fin m → K)) × List (Fin k) →
      List (Fin m × (Fin m → K)) × List (Fin k)
  | [], acc => acc
  | i :: is, (basis, chosen) =>
    let r := denseReduce basis (rows i)
    match firstNonzero? r with
    | none => selectIndependentIndicesAux rows is (basis, chosen)
    | some p =>
      let basis' := denseInsertPivot (p, (r p)⁻¹ • r) basis
      selectIndependentIndicesAux rows is (basis', chosen ++ [i])

/-- Select a maximal linearly independent sublist of indices from `rows : Fin k → (Fin m → K)`. -/
def selectIndependentIndices [DecidableEq K] {k m : ℕ} (rows : Fin k → (Fin m → K)) :
    List (Fin k) :=
  (selectIndependentIndicesAux rows (List.finRange k) ([], [])).2

private theorem selectIndependentIndicesAux_cons_none [DecidableEq K] {k m : ℕ}
    (rows : Fin k → (Fin m → K)) (i : Fin k) (is : List (Fin k))
    (basis : List (Fin m × (Fin m → K))) (chosen : List (Fin k))
    (hp : firstNonzero? (denseReduce basis (rows i)) = none) :
    selectIndependentIndicesAux rows (i :: is) (basis, chosen) =
      selectIndependentIndicesAux rows is (basis, chosen) := by
  simp [selectIndependentIndicesAux, hp]

private theorem selectIndependentIndicesAux_cons_some [DecidableEq K] {k m : ℕ}
    (rows : Fin k → (Fin m → K)) (i : Fin k) (is : List (Fin k))
    (basis : List (Fin m × (Fin m → K))) (chosen : List (Fin k)) {p : Fin m}
    (hp : firstNonzero? (denseReduce basis (rows i)) = some p) :
    selectIndependentIndicesAux rows (i :: is) (basis, chosen) =
      selectIndependentIndicesAux rows is
        (denseInsertPivot (p, (denseReduce basis (rows i) p)⁻¹ • denseReduce basis (rows i))
          basis, chosen ++ [i]) := by
  simp [selectIndependentIndicesAux, hp]

private def SelectInv {k m : ℕ} (rows : Fin k → (Fin m → K))
    (chosen todo : List (Fin k)) (res : List (Fin m × (Fin m → K)) × List (Fin k)) : Prop :=
  DenseEchelon res.1 ∧
    LinearIndependent K (fun a : Fin res.2.length => rows res.2[a]) ∧
    Submodule.span K (Set.range fun a : Fin res.2.length => rows res.2[a]) =
      Submodule.span K
        ((Set.range fun a : Fin chosen.length => rows chosen[a]) ∪
          { v | ∃ i ∈ todo, v = rows i })

private theorem selectIndependentIndicesAux_spec [DecidableEq K] {k m : ℕ}
    (rows : Fin k → (Fin m → K))
    (todo : List (Fin k)) (basis : List (Fin m × (Fin m → K))) (chosen : List (Fin k))
    (hech : DenseEchelon basis)
    (hchosen_li : LinearIndependent K (fun a : Fin chosen.length => rows chosen[a]))
    (hchosen_span : Submodule.span K (Set.range fun a : Fin chosen.length => rows chosen[a]) =
      denseSpan basis) :
    let res := selectIndependentIndicesAux rows todo (basis, chosen)
    DenseEchelon res.1 ∧
      LinearIndependent K (fun a : Fin res.2.length => rows res.2[a]) ∧
      Submodule.span K (Set.range fun a : Fin res.2.length => rows res.2[a]) =
        Submodule.span K
          ((Set.range fun a : Fin chosen.length => rows chosen[a]) ∪
            { v | ∃ i ∈ todo, v = rows i }) := by
  induction todo generalizing basis chosen with
  | nil =>
    simp only [selectIndependentIndicesAux, List.not_mem_nil, false_and, exists_false,
      Set.ofPred_false, Set.union_empty]
    exact ⟨hech, hchosen_li, trivial⟩
  | cons i is ih =>
    by_cases hr0 : denseReduce basis (rows i) = 0
    · have hp : firstNonzero? (denseReduce basis (rows i)) = none :=
        (firstNonzero?_eq_none_iff _).mpr hr0
      change SelectInv rows chosen (i :: is)
        (selectIndependentIndicesAux rows (i :: is) (basis, chosen))
      rw [selectIndependentIndicesAux_cons_none rows i is basis chosen hp]
      dsimp only [SelectInv]
      have himem : rows i ∈ denseSpan basis := (denseReduce_eq_zero_iff hech (rows i)).mp hr0
      rw [← hchosen_span] at himem
      have ih' := ih basis chosen hech hchosen_li hchosen_span
      refine ⟨ih'.1, ih'.2.1, ?_⟩
      rw [ih'.2.2]
      refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
      · rintro v (hv | ⟨j, hj, rfl⟩)
        · left; exact hv
        · right; exact ⟨j, by simp [hj], rfl⟩
      · rintro v (hv | ⟨j, hj, rfl⟩)
        · exact Submodule.subset_span (Or.inl hv)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact Submodule.span_mono Set.subset_union_left himem
          · exact Submodule.subset_span (Or.inr ⟨j, hj', rfl⟩)
    · have hne : (firstNonzero? (denseReduce basis (rows i))).isSome := by
        rcases hopt : firstNonzero? (denseReduce basis (rows i)) with _ | p
        · exact absurd ((firstNonzero?_eq_none_iff _).mp hopt) hr0
        · rfl
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hne
      change SelectInv rows chosen (i :: is)
        (selectIndependentIndicesAux rows (i :: is) (basis, chosen))
      rw [selectIndependentIndicesAux_cons_some rows i is basis chosen hp]
      dsimp only [SelectInv]
      let r := denseReduce basis (rows i)
      have hp' : firstNonzero? r = some p := hp
      have hp_spec := firstNonzero?_eq_some hp'
      have hnot_mem : ∀ x ∈ basis, p ≠ x.1 := by
        intro x hx heq
        have hz := denseReduce_pivot_zero hech (rows i) x hx
        rw [← heq] at hz
        exact hp_spec.1 hz
      let basis' := denseInsertPivot (p, (r p)⁻¹ • r) basis
      have hech' : DenseEchelon basis' := by
        refine ⟨denseInsertPivot_pairwise hech.1 hnot_mem, ?_⟩
        intro pb hpb
        rw [denseInsertPivot_mem_iff] at hpb
        rcases hpb with rfl | hmem
        · refine ⟨inv_mul_cancel₀ hp_spec.1, fun q hq => ?_⟩
          simp [hp_spec.2 q hq]
        · exact hech.2 pb hmem
      have hi_not_span : rows i ∉
          Submodule.span K (Set.range fun a : Fin chosen.length => rows chosen[a]) := by
        rw [hchosen_span, ← denseReduce_eq_zero_iff hech]
        intro h0
        have := congrFun h0 p
        exact hp_spec.1 this
      have hchosen_li' :
          LinearIndependent K (fun a : Fin (chosen ++ [i]).length => rows (chosen ++ [i])[a]) := by
        let e : Fin (chosen ++ [i]).length ≃ Fin chosen.length ⊕ Unit :=
          { toFun := fun a =>
              if h : (a : ℕ) < chosen.length then Sum.inl ⟨a, h⟩ else Sum.inr ()
            invFun := fun x => match x with
              | Sum.inl a => ⟨a, by simp⟩
              | Sum.inr () => ⟨chosen.length, by simp⟩
            left_inv := fun a => by
              ext
              by_cases h : (a : ℕ) < chosen.length
              · simp [h]
              · have ha := a.2
                simp only [List.length_append, List.length_singleton] at ha
                simp only [h, ↓reduceDIte]
                omega
            right_inv := fun x => by
              rcases x with a | ⟨⟩
              · simp [a.2]
              · simp }
        rw [← linearIndependent_equiv e.symm]
        have hfun : (fun a : Fin (chosen ++ [i]).length => rows (chosen ++ [i])[a]) ∘ e.symm =
            Sum.elim (fun a : Fin chosen.length => rows chosen[a]) (fun _ : Unit => rows i) := by
          ext x
          rcases x with a | ⟨⟩
          · simp [e, List.getElem_append_left a.2]
          · simp [e]
        rw [hfun]
        have hsum_iff : LinearIndependent K
            (Sum.elim (fun a : Fin chosen.length => rows chosen[a]) (fun _ : Unit => rows i)) ↔
            LinearIndependent K (fun a : Fin chosen.length => rows chosen[a]) ∧
              LinearIndependent K (fun _ : Unit => rows i) ∧
              Disjoint
                (Submodule.span K (Set.range fun a : Fin chosen.length => rows chosen[a]))
                (Submodule.span K (Set.range fun _ : Unit => rows i)) := by
          rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff,
            Fintype.linearIndependent_iff]
          constructor
          · intro hsum
            refine ⟨fun c hc a => hsum (Sum.elim c 0) (by simpa using hc) (Sum.inl a),
              fun c hc b => hsum (Sum.elim 0 c) (by simpa using hc) (Sum.inr b), ?_⟩
            rw [disjoint_iff]
            apply le_antisymm _ bot_le
            rintro x ⟨hx1, hx2⟩
            rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
            obtain ⟨c1, hc1⟩ := hx1
            obtain ⟨c2, hc2⟩ := hx2
            have h0 : ∑ z : Fin chosen.length ⊕ Unit,
                Sum.elim c1 (-c2) z •
                  Sum.elim (fun a : Fin chosen.length => rows chosen[a])
                    (fun _ : Unit => rows i) z = 0 := by
              simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
                neg_smul, Finset.sum_neg_distrib, hc1, hc2, add_neg_cancel]
            have hc0 := hsum (Sum.elim c1 (-c2)) h0
            have hc1z : ∀ a, c1 a = 0 := fun a => hc0 (Sum.inl a)
            simp [← hc1, hc1z]
          · rintro ⟨hg, hh, hdisj⟩ c hc
            have hsplit : ∑ a : Fin chosen.length, c (Sum.inl a) • rows chosen[a] =
                ∑ b : Unit, (-c (Sum.inr b)) • rows i := by
              simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
              simp only [neg_smul, Finset.sum_neg_distrib]
              exact eq_neg_of_add_eq_zero_left hc
            have hmem1 : (∑ a : Fin chosen.length, c (Sum.inl a) • rows chosen[a]) ∈
                Submodule.span K (Set.range fun a : Fin chosen.length => rows chosen[a]) :=
              Submodule.sum_mem _ fun a _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
            have hmem2 : (∑ a : Fin chosen.length, c (Sum.inl a) • rows chosen[a]) ∈
                Submodule.span K (Set.range fun _ : Unit => rows i) := by
              rw [hsplit]
              exact Submodule.sum_mem _ fun b _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
            have h0 : ∑ a : Fin chosen.length, c (Sum.inl a) • rows chosen[a] = 0 :=
              hdisj.le_bot ⟨hmem1, hmem2⟩
            have h0' : ∑ b : Unit, c (Sum.inr b) • rows i = 0 := by
              have : ∑ a : Fin chosen.length, c (Sum.inl a) • rows chosen[a] +
                  ∑ b : Unit, c (Sum.inr b) • rows i = 0 := by
                simpa [Fintype.sum_sum_type] using hc
              rwa [h0, zero_add] at this
            rintro (a | b)
            · exact hg (fun a => c (Sum.inl a)) h0 a
            · exact hh (fun b => c (Sum.inr b)) h0' b
        rw [hsum_iff]
        refine ⟨hchosen_li, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc _
          have hc0 : c () • rows i = 0 := by simpa using hc
          have hne0 : rows i ≠ 0 := fun h0 => hi_not_span (h0 ▸ Submodule.zero_mem _)
          exact (smul_eq_zero.mp hc0).resolve_right hne0
        · rw [disjoint_iff]
          apply le_antisymm _ bot_le
          rintro v ⟨hv1, hv2⟩
          rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hv2
          obtain ⟨c, rfl⟩ := hv2
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hv1 ⊢
          by_cases hc : c () = 0
          · simp [hc]
          · exfalso
            have hv' : rows i ∈
                Submodule.span K (Set.range fun a : Fin chosen.length => rows chosen[a]) := by
              have heq : rows i = (c ())⁻¹ • (c () • rows i) := by
                rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
              rw [heq]
              exact Submodule.smul_mem _ _ hv1
            exact hi_not_span hv'
      have hspan_chosen' :
          Submodule.span K
              (Set.range fun a : Fin (chosen ++ [i]).length => rows (chosen ++ [i])[a]) =
            denseSpan basis' := by
        have hset : (Set.range fun a : Fin (chosen ++ [i]).length => rows (chosen ++ [i])[a]) =
            insert (rows i) (Set.range fun a : Fin chosen.length => rows chosen[a]) := by
          ext v
          simp only [Set.mem_range, Set.mem_insert_iff]
          constructor
          · rintro ⟨a, rfl⟩
            by_cases ha : (a : ℕ) < chosen.length
            · right; exact ⟨⟨a, ha⟩, by simp [List.getElem_append_left ha]⟩
            · left
              have ha' := a.2
              simp only [List.length_append, List.length_singleton] at ha'
              have heq : (a : ℕ) = chosen.length := by omega
              simp [heq]
          · rintro (rfl | ⟨a, rfl⟩)
            · exact ⟨⟨chosen.length, by simp⟩, by simp⟩
            · exact ⟨⟨a, by simp⟩, by simp [List.getElem_append_left a.2]⟩
        rw [hset, Submodule.span_insert, hchosen_span]
        have hd : denseSpan basis =
            Submodule.span K (Set.range fun i : Fin basis.length => basis[i].2) := rfl
        rw [hd, ← Submodule.span_insert]
        exact (denseSpan_add_eq basis (rows i) hp).symm
      have ih' := ih basis' (chosen ++ [i]) hech' hchosen_li' hspan_chosen'
      refine ⟨ih'.1, ih'.2.1, ?_⟩
      rw [ih'.2.2]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro v (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
        · by_cases ha : (a : ℕ) < chosen.length
          · exact Submodule.subset_span (Or.inl ⟨⟨a, ha⟩, by simp [List.getElem_append_left ha]⟩)
          · have ha' := a.2
            simp only [List.length_append, List.length_singleton] at ha'
            have heq : (a : ℕ) = chosen.length := by omega
            have hget : (chosen ++ [i])[a] = i := by simp [heq]
            exact Submodule.subset_span (Or.inr ⟨i, by simp, congrArg rows hget⟩)
        · exact Submodule.subset_span (Or.inr ⟨j, by simp [hj], rfl⟩)
      · rintro v (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Submodule.subset_span (Or.inl ⟨⟨a, by simp⟩,
            by simp [List.getElem_append_left a.2]⟩)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact Submodule.subset_span (Or.inl ⟨⟨chosen.length, by simp⟩, by simp⟩)
          · exact Submodule.subset_span (Or.inr ⟨j, hj', rfl⟩)

/-- **Correctness of computable maximal-independent subset selection**:
the indices selected by `selectIndependentIndices rows` index linearly independent rows with the
same linear span as all rows of `rows`. -/
theorem selectIndependentIndices_spec [DecidableEq K] {k m : ℕ} (rows : Fin k → (Fin m → K)) :
    let idx := selectIndependentIndices rows
    LinearIndependent K (fun a : Fin idx.length => rows idx[a]) ∧
      Submodule.span K (Set.range fun a : Fin idx.length => rows idx[a]) =
        Submodule.span K (Set.range rows) := by
  have hech : DenseEchelon ([] : List (Fin m × (Fin m → K))) := by simp [DenseEchelon]
  have : IsEmpty (Fin ([] : List (Fin k)).length) := ⟨fun i => Fin.elim0 i⟩
  have hli : LinearIndependent K
      (fun a : Fin ([] : List (Fin k)).length => rows ([] : List _)[a]) :=
    linearIndependent_empty_type
  have hspan : Submodule.span K (Set.range fun a : Fin ([] : List (Fin k)).length =>
      rows ([] : List _)[a]) = denseSpan ([] : List (Fin m × (Fin m → K))) := by
    simp [denseSpan, Set.range_eq_empty]
  have h := selectIndependentIndicesAux_spec rows (List.finRange k) [] [] hech hli hspan
  refine ⟨h.2.1, ?_⟩
  change Submodule.span K (Set.range fun a :
      Fin (selectIndependentIndicesAux rows (List.finRange k) ([], [])).2.length =>
      rows (selectIndependentIndicesAux rows (List.finRange k) ([], [])).2[a]) =
    Submodule.span K (Set.range rows)
  rw [h.2.2]
  congr 1
  ext v
  simp [Set.range_eq_empty, eq_comm]

end DenseEchelon

/-! ### Computable Gauss-Jordan Matrix Inversion -/

section GaussJordan

variable {K : Type*} [Field K]

/-- Swap rows `p` and `q` of a matrix `A`. -/
def rowSwap {r : ℕ} (p q : Fin r) (A : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => A (Equiv.swap p q i) j

/-- Scale row `c` of `A` by `α`. -/
def rowScale {r : ℕ} (c : Fin r) (α : K) (A : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if i = c then α * A i j else A i j

/-- Subtract `coeff i` times row `c` from every row `i ≠ c` of `A`. -/
def rowElim {r : ℕ} (c : Fin r) (coeff : Fin r → K) (A : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if i = c then A i j else A i j - coeff i * A c j

private theorem rowSwap_mul {r : ℕ} (p q : Fin r) (N M : Matrix (Fin r) (Fin r) K) :
    rowSwap p q (N * M) = rowSwap p q N * M := by
  ext i j
  simp [rowSwap, Matrix.mul_apply]

private theorem rowScale_mul {r : ℕ} (c : Fin r) (α : K) (N M : Matrix (Fin r) (Fin r) K) :
    rowScale c α (N * M) = rowScale c α N * M := by
  ext i j
  simp only [rowScale, Matrix.of_apply, Matrix.mul_apply]
  split_ifs <;> simp [Finset.mul_sum, mul_assoc]

private theorem rowElim_mul {r : ℕ} (c : Fin r) (coeff : Fin r → K)
    (N M : Matrix (Fin r) (Fin r) K) :
    rowElim c coeff (N * M) = rowElim c coeff N * M := by
  ext i j
  simp only [rowElim, Matrix.of_apply, Matrix.mul_apply]
  split_ifs
  · rfl
  · simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

private theorem rowSwap_isUnit {r : ℕ} (p q : Fin r) {N : Matrix (Fin r) (Fin r) K}
    (hN : IsUnit N) : IsUnit (rowSwap p q N) := by
  classical
  have h1 : rowSwap p q (rowSwap p q (1 : Matrix (Fin r) (Fin r) K)) = 1 := by
    ext i j
    simp [rowSwap, Matrix.one_apply]
  have hmul : rowSwap p q (1 : Matrix (Fin r) (Fin r) K) *
      rowSwap p q (1 : Matrix (Fin r) (Fin r) K) = 1 := by
    rw [← rowSwap_mul, Matrix.one_mul, h1]
  have hE : IsUnit (rowSwap p q (1 : Matrix (Fin r) (Fin r) K)) :=
    ⟨⟨rowSwap p q 1, rowSwap p q 1, hmul, hmul⟩, rfl⟩
  have heq : rowSwap p q N = rowSwap p q (1 : Matrix (Fin r) (Fin r) K) * N := by
    rw [← rowSwap_mul, Matrix.one_mul]
  rw [heq]
  exact hE.mul hN

private theorem rowScale_isUnit {r : ℕ} (c : Fin r) {α : K} (hα : α ≠ 0)
    {N : Matrix (Fin r) (Fin r) K} (hN : IsUnit N) : IsUnit (rowScale c α N) := by
  classical
  have hL : rowScale c α (1 : Matrix (Fin r) (Fin r) K) * rowScale c α⁻¹ 1 = 1 := by
    rw [← rowScale_mul, Matrix.one_mul]
    ext i j
    simp only [rowScale, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h1
    · subst h1; simp [mul_inv_cancel₀ hα]
    · simp
    · rfl
    · rfl
  have hR : rowScale c α⁻¹ (1 : Matrix (Fin r) (Fin r) K) * rowScale c α 1 = 1 := by
    rw [← rowScale_mul, Matrix.one_mul]
    ext i j
    simp only [rowScale, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h1
    · subst h1; simp [inv_mul_cancel₀ hα]
    · simp
    · rfl
    · rfl
  have hE : IsUnit (rowScale c α (1 : Matrix (Fin r) (Fin r) K)) :=
    ⟨⟨rowScale c α 1, rowScale c α⁻¹ 1, hL, hR⟩, rfl⟩
  have heq : rowScale c α N = rowScale c α (1 : Matrix (Fin r) (Fin r) K) * N := by
    rw [← rowScale_mul, Matrix.one_mul]
  rw [heq]
  exact hE.mul hN

private theorem rowElim_isUnit {r : ℕ} (c : Fin r) (coeff : Fin r → K)
    {N : Matrix (Fin r) (Fin r) K} (hN : IsUnit N) : IsUnit (rowElim c coeff N) := by
  classical
  have hL : rowElim c coeff (1 : Matrix (Fin r) (Fin r) K) * rowElim c (-coeff) 1 = 1 := by
    rw [← rowElim_mul, Matrix.one_mul]
    ext i j
    by_cases hi : i = c <;> by_cases hj : i = j <;> by_cases hcj : c = j <;>
      simp [rowElim, Matrix.one_apply, hi, hj, hcj]
  have hR : rowElim c (-coeff) (1 : Matrix (Fin r) (Fin r) K) * rowElim c coeff 1 = 1 := by
    rw [← rowElim_mul, Matrix.one_mul]
    ext i j
    by_cases hi : i = c <;> by_cases hj : i = j <;> by_cases hcj : c = j <;>
      simp [rowElim, Matrix.one_apply, hi, hj, hcj]
  have hE : IsUnit (rowElim c coeff (1 : Matrix (Fin r) (Fin r) K)) :=
    ⟨⟨rowElim c coeff 1, rowElim c (-coeff) 1, hL, hR⟩, rfl⟩
  have heq : rowElim c coeff N = rowElim c coeff (1 : Matrix (Fin r) (Fin r) K) * N := by
    rw [← rowElim_mul, Matrix.one_mul]
  rw [heq]
  exact hE.mul hN

/-- One pivot elimination step at column `c` for Gauss-Jordan inversion on `(A, B)`. -/
def gaussJordanStep [DecidableEq K] {r : ℕ} (c : Fin r)
    (AB : Matrix (Fin r) (Fin r) K × Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K × Matrix (Fin r) (Fin r) K :=
  match (List.finRange r).find? (fun p => decide (c ≤ p ∧ AB.1 p c ≠ 0)) with
  | none => AB
  | some p =>
    let A1 := rowSwap c p AB.1
    let B1 := rowSwap c p AB.2
    let inv := (A1 c c)⁻¹
    let A2 := rowScale c inv A1
    let B2 := rowScale c inv B1
    let k := fun i => A2 i c
    (rowElim c k A2, rowElim c k B2)

/-- Computable Gauss-Jordan inverse of an `r × r` matrix over `[Field K] [DecidableEq K]`. -/
def gaussJordanInv [DecidableEq K] {r : ℕ} (M : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  ((List.finRange r).foldl (fun AB c => gaussJordanStep c AB) (M, 1)).2

private theorem gaussJordanStep_spec [DecidableEq K] {r : ℕ} (c : Fin r)
    {M A B : Matrix (Fin r) (Fin r) K} (hM : IsUnit M)
    (hAM : A = B * M) (hB : IsUnit B)
    (hcols : ∀ i : Fin r, ∀ j : Fin r, j < c → A i j = if i = j then 1 else 0) :
    let AB' := gaussJordanStep c (A, B)
    AB'.1 = AB'.2 * M ∧ IsUnit AB'.2 ∧
      (∀ i : Fin r, ∀ j : Fin r, j ≤ c → AB'.1 i j = if i = j then 1 else 0) := by
  have hAunit : IsUnit A := hAM ▸ hB.mul hM
  have hex_pivot : ∃ p : Fin r, c ≤ p ∧ A p c ≠ 0 := by
    by_contra hnone
    have hzero : ∀ p : Fin r, c ≤ p → A p c = 0 := by
      intro p hp
      by_contra hne
      exact hnone ⟨p, hp, hne⟩
    let x : Fin r → K := fun j =>
      if j = c then 1 else if j < c then -A j c else 0
    have hAx : A *ᵥ x = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsplit : ∑ j : Fin r, A i j * x j =
          A i c * x c + ∑ j ∈ Finset.univ.filter (· < c), A i j * x j := by
        have hsub : ∀ j : Fin r, j ≠ c → ¬ j < c → A i j * x j = 0 := by
          intro j h1 h2; simp [x, h1, h2]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = c)]
        have h1 : ∑ j ∈ Finset.univ.filter (· = c), A i j * x j = A i c * x c := by
          simp [Finset.filter_eq']
        rw [h1]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ c)) (· < c)]
        have h2 : Finset.filter (· < c) (Finset.filter (· ≠ c) Finset.univ) =
            Finset.univ.filter (· < c) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
        rw [h2]
        have h3 : ∑ j ∈ Finset.filter (fun x => ¬ x < c) (Finset.filter (· ≠ c) Finset.univ),
            A i j * x j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hsub j hj.1 hj.2
        rw [h3, add_zero]
      rw [hsplit]
      have hxc : x c = 1 := by simp [x]
      rw [hxc, mul_one]
      have hcol_sum : ∑ j ∈ Finset.univ.filter (· < c), A i j * x j =
          ∑ j ∈ Finset.univ.filter (· < c), if i = j then -A j c else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjc : j < c := (Finset.mem_filter.mp hj).2
        have hij := hcols i j hjc
        have hxj : x j = -A j c := by simp [x, ne_of_lt hjc, hjc]
        rw [hij, hxj]
        split_ifs <;> simp
      rw [hcol_sum]
      by_cases hic : i < c
      · have hmem : i ∈ Finset.univ.filter (· < c) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hic⟩
        have hite : ∑ j ∈ Finset.univ.filter (· < c), (if i = j then -A j c else 0) = -A i c := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hni; exact absurd hmem hni
        rw [hite, add_neg_cancel]
      · have hle : c ≤ i := not_lt.mp hic
        have hAi : A i c = 0 := hzero i hle
        have hite : ∑ j ∈ Finset.univ.filter (· < c), (if i = j then -A j c else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjc : j < c := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := ne_of_gt (lt_of_lt_of_le hjc hle)
          simp [hne]
        rw [hAi, hite, add_zero]
    have hx0 : x = 0 := by
      obtain ⟨uA, huA⟩ := hAunit
      have hmul := congrArg (fun v => uA.inv *ᵥ v) hAx
      rw [Matrix.mulVec_mulVec, ← huA, uA.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have h1 := congrFun hx0 c
    simp [x] at h1
  have hfind : ∃ p, (List.finRange r).find? (fun p => decide (c ≤ p ∧ A p c ≠ 0)) = some p := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    obtain ⟨p, hp1, hp2⟩ := hex_pivot
    exact ⟨p, List.mem_finRange p, by simp [hp1, hp2]⟩
  obtain ⟨p, hp⟩ := hfind
  have hp_prop : c ≤ p ∧ A p c ≠ 0 := by
    have := List.find?_some hp
    simpa using this
  simp only [gaussJordanStep, hp]
  set A1 := rowSwap c p A
  set B1 := rowSwap c p B
  set inv := (A1 c c)⁻¹
  set A2 := rowScale c inv A1
  set B2 := rowScale c inv B1
  set k := fun i => A2 i c
  set A3 := rowElim c k A2
  set B3 := rowElim c k B2
  have hA1_eq : A1 = B1 * M := by dsimp only [A1, B1]; rw [hAM, rowSwap_mul]
  have hB1_unit : IsUnit B1 := rowSwap_isUnit c p hB
  have hA1cc : A1 c c = A p c := by simp [A1, rowSwap]
  have hA1cc_ne : A1 c c ≠ 0 := hA1cc ▸ hp_prop.2
  have hinv_ne : inv ≠ 0 := inv_ne_zero hA1cc_ne
  have hA2_eq : A2 = B2 * M := by dsimp only [A2, B2]; rw [hA1_eq, rowScale_mul]
  have hB2_unit : IsUnit B2 := rowScale_isUnit c hinv_ne hB1_unit
  have hA3_eq : A3 = B3 * M := by dsimp only [A3, B3]; rw [hA2_eq, rowElim_mul]
  have hB3_unit : IsUnit B3 := rowElim_isUnit c k hB2_unit
  refine ⟨hA3_eq, hB3_unit, ?_⟩
  have hA1_cols : ∀ i : Fin r, ∀ j : Fin r, j < c → A1 i j = if i = j then 1 else 0 := by
    intro i j hj
    dsimp [A1, rowSwap]
    have hsw : ∀ q : Fin r, (Equiv.swap c p q = j) ↔ q = j := by
      intro q
      have hne_c : c ≠ j := ne_of_gt hj
      have hne_p : p ≠ j := ne_of_gt (lt_of_lt_of_le hj hp_prop.1)
      constructor
      · intro h
        by_cases hqc : q = c
        · subst hqc; simp only [Equiv.swap_apply_left] at h; exact absurd h hne_p
        · by_cases hqp : q = p
          · subst hqp; simp only [Equiv.swap_apply_right] at h; exact absurd h hne_c
          · rwa [Equiv.swap_apply_of_ne_of_ne hqc hqp] at h
      · rintro rfl
        exact Equiv.swap_apply_of_ne_of_ne hne_c.symm hne_p.symm
    simp only [hcols (Equiv.swap c p i) j hj, hsw i]
  have hA2_cols : ∀ i : Fin r, ∀ j : Fin r, j < c → A2 i j = if i = j then 1 else 0 := by
    intro i j hj
    by_cases hic : i = c
    · rw [hic]
      simp [A2, rowScale, hA1_cols c j hj, ne_of_gt hj]
    · simp [A2, rowScale, hic, hA1_cols i j hj]
  have hA2cc : A2 c c = 1 := by
    dsimp [A2, rowScale, inv]
    simp [inv_mul_cancel₀ hA1cc_ne]
  intro i j hj
  rcases lt_or_eq_of_le hj with hlt | rfl
  · by_cases hic : i = c
    · rw [hic]
      simp only [A3, rowElim, Matrix.of_apply, ↓reduceIte]
      exact hA2_cols c j hlt
    · simp [A3, rowElim, hic, hA2_cols i j hlt, hA2_cols c j hlt, ne_of_gt hlt]
  · by_cases hij : i = j
    · rw [hij]
      simp only [A3, rowElim, Matrix.of_apply, ↓reduceIte]
      exact hA2cc
    · simp [A3, rowElim, hij, k, hA2cc]

/-- **Left inverse correctness of `gaussJordanInv`**: whenever `IsUnit M`,
`gaussJordanInv M * M = 1`. -/
theorem gaussJordanInv_mul [DecidableEq K] {r : ℕ} {M : Matrix (Fin r) (Fin r) K}
    (hM : IsUnit M) : gaussJordanInv M * M = 1 := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ r)
      (AB : Matrix (Fin r) (Fin r) K × Matrix (Fin r) (Fin r) K),
      AB.1 = AB.2 * M → IsUnit AB.2 →
      (∀ i : Fin r, ∀ j : Fin r, (j : ℕ) < k → AB.1 i j = if i = j then 1 else 0) →
      let AB' := ((List.finRange r).drop k).foldl (fun acc c => gaussJordanStep c acc) AB
      AB'.1 = AB'.2 * M ∧ IsUnit AB'.2 ∧
        (∀ i j : Fin r, AB'.1 i j = if i = j then 1 else 0) := by
    intro k
    have hdrop : ∀ n : ℕ, n ≤ r → ∀ (AB : Matrix (Fin r) (Fin r) K × Matrix (Fin r) (Fin r) K),
        AB.1 = AB.2 * M → IsUnit AB.2 →
        (∀ i j : Fin r, (j : ℕ) < r - n → AB.1 i j = if i = j then 1 else 0) →
        let AB' := ((List.finRange r).drop (r - n)).foldl (fun acc c => gaussJordanStep c acc) AB
        AB'.1 = AB'.2 * M ∧ IsUnit AB'.2 ∧
          (∀ i j : Fin r, AB'.1 i j = if i = j then 1 else 0) := by
      intro n
      induction n with
      | zero =>
        intro _ AB hAM hB hcols
        have hnil : (List.finRange r).drop (r - 0) = [] := by
          rw [List.drop_eq_nil_iff]
          simp
        rw [hnil, List.foldl_nil]
        exact ⟨hAM, hB, fun i j => hcols i j (by simp)⟩
      | succ n ih =>
        intro hn AB hAM hB hcols
        have hlt : r - (n + 1) < r := by omega
        let c : Fin r := ⟨r - (n + 1), hlt⟩
        have hdrop_eq : (List.finRange r).drop (r - (n + 1)) =
            c :: (List.finRange r).drop (r - n) := by
          have heq : r - (n + 1) + 1 = r - n := by omega
          have hget := List.getElem_cons_drop (as := List.finRange r) (i := r - (n + 1))
            (by simpa using hlt)
          rw [← hget]
          congr 1
          · simp [c]
          · rw [heq]
        rw [hdrop_eq, List.foldl_cons]
        have hstep := gaussJordanStep_spec c hM hAM hB (fun i j hj => hcols i j hj)
        refine ih (by omega) _ hstep.1 hstep.2.1 (fun i j hj => hstep.2.2 i j ?_)
        change (j : ℕ) ≤ r - (n + 1)
        omega
    intro hk AB hAM hB hcols
    have := hdrop (r - k) (Nat.sub_le r k) AB hAM hB (by simpa [Nat.sub_sub_self hk] using hcols)
    simpa [Nat.sub_sub_self hk] using this
  have h0 := hgen 0 (Nat.zero_le r) (M, 1) (by simp) isUnit_one
    (fun i j hj => absurd hj (Nat.not_lt_zero _))
  simp only [List.drop_zero] at h0
  have h1 : ((List.finRange r).foldl (fun acc c => gaussJordanStep c acc) (M, 1)).1 = 1 := by
    ext i j
    rw [h0.2.2 i j, Matrix.one_apply]
  have heq := h0.1
  rw [h1] at heq
  exact heq.symm

/-- **Right inverse correctness of `gaussJordanInv`**: whenever `IsUnit M`,
`M * gaussJordanInv M = 1`. -/
theorem mul_gaussJordanInv [DecidableEq K] {r : ℕ} {M : Matrix (Fin r) (Fin r) K}
    (hM : IsUnit M) : M * gaussJordanInv M = 1 := by
  obtain ⟨u, hu⟩ := hM
  have hL : gaussJordanInv M * M = 1 := gaussJordanInv_mul ⟨u, hu⟩
  calc
    M * gaussJordanInv M
      = (M * gaussJordanInv M) * (u.val * u.inv) := by rw [u.val_inv, Matrix.mul_one]
    _ = M * (gaussJordanInv M * M) * u.inv := by rw [← hu]; simp only [Matrix.mul_assoc]
    _ = M * 1 * u.inv := by rw [hL]
    _ = 1 := by rw [Matrix.mul_one, ← hu, u.val_inv]

end GaussJordan

attribute [nolint defsWithUnderscore]
  firstNonzero? denseReduce denseInsertPivot selectIndependentIndicesAux selectIndependentIndices
  rowSwap rowScale rowElim gaussJordanStep gaussJordanInv

end Papers.arxiv_2301_04077
