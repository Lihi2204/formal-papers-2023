module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.FregeFrobeniusSteps
public import Papers.arxiv_2301_10617.FregeTranslation

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2a): Formula Polynomial Encoding and Stratified Extension Hierarchy

This module formalizes the polynomial translation of bounded-depth $F_\ell(\mathrm{MOD}_p)$
formulas into the stratified extension-variable hierarchy of Theorem 5.2
(`(BIKPRS, Thm. 6.7(1))`) from Section 5 of Jan Krajíček,
*"Extended Nullstellensatz proof systems"* (`arXiv:2301.10617v3`). Connective-flattening lemmas
(`inNSIdeal_formulaPoly_or_sub`, `inNSIdeal_formulaPoly_and_sub`) live in
`FregeConnectiveFlattening.lean`, and Lemma 5.1 (`php_frege_equivalence`) lives in
`FregeSimulation.lean`.

## Main declarations

- `Papers.arxiv_2301_10617.formulaPoly`: inductive translation of $\mathrm{MOD}_p$-formulas
  using stratified companion disjunction gadgets for unbounded fan-in $\bigvee$ and $\bigwedge$.
- `Papers.arxiv_2301_10617.blockOf`, `Papers.arxiv_2301_10617.levelsOfSubList`:
  $(\ell + 1)$-level stratified hierarchy of companion extension blocks indexed by alternation
  depth (`levelsOfSubList_stratified`, `levelsOfSubList_extCard_le`).
- `Papers.arxiv_2301_10617.transDegBound`,
  `Papers.arxiv_2301_10617.formulaPoly_totalDegree_le`,
  `Papers.arxiv_2301_10617.levelsOfSubList_poly_deg_le`,
  `Papers.arxiv_2301_10617.inNSIdeal_formulaPoly_bool`: inductive degree bounds and Boolean
  ideal invariants modulo `InNSIdeal`.

## Source correspondence

- `main.tex` (Section 5, Theorem 5.2, lines 852–885):
  stratified extension hierarchy and inductive polynomial translation of $\mathrm{MOD}_p$ formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section FormulaEncoding

private lemma totalDegree_finset_prod_le'' {R : Type*} [CommRing R] {σ : Type*}
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree :=
  MvPolynomial.totalDegree_finsetProd s f

private lemma totalDegree_X_le_one'' {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma totalDegree_pow_le'' {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (k : ℕ) :
    (f ^ k).totalDegree ≤ k * f.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih le_rfl)

private lemma companionFactor_totalDegree_le' {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (u : Fin h) :
    (companionFactor g r u).totalDegree ≤ 1 + Finset.univ.sup fun j ↦ (g j).totalDegree := by
  classical
  rw [companionFactor_def]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  have hsum : ∀ s : Finset (Fin m),
      (∑ j ∈ s, MvPolynomial.X (Sum.inr (r u j)) * g j).totalDegree ≤
        1 + Finset.univ.sup fun j ↦ (g j).totalDegree := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 :
          (MvPolynomial.X (Sum.inr (r u a)) : MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree ≤ 1 :=
        totalDegree_X_le_one'' _
      have h2 : (g a).totalDegree ≤ Finset.univ.sup fun k ↦ (g k).totalDegree :=
        Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ a)
      omega
  exact hsum Finset.univ

private lemma mem_vars_sub {R : Type*} [CommRing R] {σ : Type*}
    {p q : MvPolynomial σ R} {x : σ} (hx : x ∈ (p - q).vars) :
    x ∈ p.vars ∨ x ∈ q.vars := by
  classical
  exact Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := p) (q := q) hx)

private lemma vars_pow_subset' {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (k : ℕ) : (f ^ k).vars ⊆ f.vars := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (MvPolynomial.vars_mul (f ^ k) f).trans (Finset.union_subset ih Finset.Subset.rfl)

private lemma mem_vars_list_sum {R : Type*} [CommRing R] {σ : Type*}
    {l : List (MvPolynomial σ R)} {x : σ} (hx : x ∈ l.sum.vars) :
    ∃ f ∈ l, x ∈ f.vars := by
  classical
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.sum_cons] at hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset a l.sum hx) with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨f, hf, hxf⟩ := ih hl
      exact ⟨f, List.mem_cons_of_mem _ hf, hxf⟩

private lemma mem_vars_finset_prod {R : Type*} [CommRing R] {σ ι : Type*}
    {s : Finset ι} {f : ι → MvPolynomial σ R} {v : σ} (hv : v ∈ (∏ i ∈ s, f i).vars) :
    ∃ i ∈ s, v ∈ (f i).vars := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hv
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul (f a) (∏ x ∈ s, f x) hv) with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, his, hxi⟩ := ih hfs
      exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩

private lemma mem_vars_disjPoly {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (z : Fin h → Fin m → τ) {v : σ ⊕ τ}
    (hv : v ∈ (disjPoly g z).vars) :
    (∃ j : Fin m, v ∈ (g j).vars) ∨ (∃ (u : Fin h) (j : Fin m), v = Sum.inr (z u j)) := by
  classical
  rw [disjPoly_def] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hv) with h1 | hprod
  · simp at h1
  · obtain ⟨u, _, hu⟩ := mem_vars_finset_prod hprod
    rw [companionFactor_def] at hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hu) with h1' | hsum
    · simp at h1'
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset Finset.univ _ hsum)
      rcases Finset.mem_union.mp
          (MvPolynomial.vars_mul (MvPolynomial.X (Sum.inr (z u j))) (g j) hj) with hx | hgj
      · rw [MvPolynomial.vars_X] at hx
        exact Or.inr ⟨u, j, Finset.mem_singleton.mp hx⟩
      · exact Or.inl ⟨j, hgj⟩

private lemma orArgs_or_eq {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    orArgs (.or a b) = orArgs a ++ orArgs b := rfl
private lemma andArgs_and_eq {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    andArgs (.and a b) = andArgs a ++ andArgs b := rfl
private lemma subformulas_or_eq {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    subformulas (.or a b) = (.or a b) :: (subformulas a ++ subformulas b) := rfl
private lemma subformulas_and_eq {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    subformulas (.and a b) = (.and a b) :: (subformulas a ++ subformulas b) := rfl
private lemma subformulas_mod_eq {p : ℕ} {σ : Type*} (i : ZMod p) (l : List (ModPFormula p σ)) :
    subformulas (.mod i l) = (.mod i l) :: subformulasList l := rfl

private lemma size_mem_orArgs_le_left {p : ℕ} {σ : Type*} {a χ : ModPFormula p σ}
    (hχ : χ ∈ orArgs a) : χ.size ≤ a.size := by
  cases a with
  | const _ | var _ | neg _ | and _ _ | mod _ _ =>
    obtain rfl := List.mem_singleton.mp hχ; exact le_rfl
  | or a₁ a₂ =>
    simp only [orArgs_or_eq, List.mem_append, ModPFormula.size_or] at hχ ⊢
    rcases hχ with h1 | h2
    · exact le_trans (size_mem_orArgs_le_left h1) (by omega)
    · exact le_trans (size_mem_orArgs_le_left h2) (by omega)

private lemma size_mem_andArgs_le_left {p : ℕ} {σ : Type*} {a χ : ModPFormula p σ}
    (hχ : χ ∈ andArgs a) : χ.size ≤ a.size := by
  cases a with
  | const _ | var _ | neg _ | or _ _ | mod _ _ =>
    obtain rfl := List.mem_singleton.mp hχ; exact le_rfl
  | and a₁ a₂ =>
    simp only [andArgs_and_eq, List.mem_append, ModPFormula.size_and] at hχ ⊢
    rcases hχ with h1 | h2
    · exact le_trans (size_mem_andArgs_le_left h1) (by omega)
    · exact le_trans (size_mem_andArgs_le_left h2) (by omega)

/-- Inductive polynomial encoding of a $\mathrm{MOD}_p$-formula using stratified companion
disjunction gadgets (`disjPoly`) for flattened $\bigvee$ and $\bigwedge$ gates. -/
@[expose, simp, nolint defsWithUnderscore]
noncomputable def formulaPoly {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) :
    ModPFormula p σ → MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)
  | .const false => 0
  | .const true => 1
  | .var x => if x ∈ F_vars then MvPolynomial.X (Sum.inl x) else 0
  | .neg ψ => 1 - formulaPoly F_vars idxOf ψ
  | .or a b =>
    let args := orArgs (.or a b)
    if hm : args.length < N then
      disjPoly (fun j : Fin args.length ↦ formulaPoly F_vars idxOf args[j])
        (fun u j ↦ (idxOf (.or a b), u, ⟨j.1, lt_trans j.isLt hm⟩))
    else 0
  | .and a b =>
    let args := andArgs (.and a b)
    if hm : args.length < N then
      1 - disjPoly (fun j : Fin args.length ↦ 1 - formulaPoly F_vars idxOf args[j])
        (fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩))
    else 0
  | .mod i l => 1 - ((l.map (formulaPoly F_vars idxOf)).sum - MvPolynomial.C i) ^ (p - 1)
termination_by φ => φ.size
decreasing_by
  · simp [ModPFormula.size_neg]
  · have hmem : (orArgs (.or a b))[j] ∈ orArgs a ++ orArgs b := List.getElem_mem j.isLt
    simp only [orArgs_or_eq, ModPFormula.size_or] at hmem ⊢
    rcases List.mem_append.mp hmem with ha | hb
    · have := size_mem_orArgs_le_left ha; omega
    · have := size_mem_orArgs_le_left hb; omega
  · have hmem : (andArgs (.and a b))[j] ∈ andArgs a ++ andArgs b := List.getElem_mem j.isLt
    simp only [andArgs_and_eq, ModPFormula.size_and] at hmem ⊢
    rcases List.mem_append.mp hmem with ha | hb
    · have := size_mem_andArgs_le_left ha; omega
    · have := size_mem_andArgs_le_left hb; omega
  · have := ModPFormula.mem_size_le_sizeList ‹_›; simp [ModPFormula.size_mod]; omega

/-- Equation lemma unfolding `formulaPoly` on a disjunction `a.or b`. -/
lemma formulaPoly_or_eq {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) (a b : ModPFormula p σ) :
    formulaPoly (h := h) F_vars idxOf (.or a b) =
      let args := orArgs (.or a b)
      if hm : args.length < N then
        disjPoly (fun j : Fin args.length ↦ formulaPoly F_vars idxOf args[j])
          (fun u j ↦ (idxOf (.or a b), u, ⟨j.1, lt_trans j.isLt hm⟩))
      else 0 := by
  rw [formulaPoly.eq_def]

/-- Equation lemma unfolding `formulaPoly` on a conjunction `a.and b`. -/
lemma formulaPoly_and_eq {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) (a b : ModPFormula p σ) :
    formulaPoly (h := h) F_vars idxOf (.and a b) =
      let args := andArgs (.and a b)
      if hm : args.length < N then
        1 - disjPoly (fun j : Fin args.length ↦ 1 - formulaPoly F_vars idxOf args[j])
          (fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩))
      else 0 := by
  rw [formulaPoly.eq_def]

/-- Companion extension block attached to a subformula $\varphi$ of alternation depth $t$
when $\varphi$ is an $\vee$- or $\wedge$-formula with strictly fewer than $N$ flattened children. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockOf {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) (φ : ModPFormula p σ) :
    Option (ExtensionBlock p σ (Fin N × Fin h × Fin N) h) :=
  match φ with
  | .or a b =>
    let args := orArgs (.or a b)
    if hm : args.length < N then
      some
        { arity := args.length
          g := fun j ↦ formulaPoly F_vars idxOf args[j]
          extVar := fun u j ↦ (idxOf (.or a b), u, ⟨j.1, lt_trans j.isLt hm⟩)
          extVar_injective := fun u₁ j₁ u₂ j₂ heq ↦ by
            have h1 := Prod.mk.inj heq
            have h2 := Prod.mk.inj h1.2
            exact ⟨h2.1, Fin.ext (Fin.mk.inj h2.2)⟩ }
    else none
  | .and a b =>
    let args := andArgs (.and a b)
    if hm : args.length < N then
      some
        { arity := args.length
          g := fun j ↦ 1 - formulaPoly F_vars idxOf args[j]
          extVar := fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩)
          extVar_injective := fun u₁ j₁ u₂ j₂ heq ↦ by
            have h1 := Prod.mk.inj heq
            have h2 := Prod.mk.inj h1.2
            exact ⟨h2.1, Fin.ext (Fin.mk.inj h2.2)⟩ }
    else none
  | _ => none

/-- The $(\ell + 1)$-level list of companion extension blocks constructed from a deduplicated
subformula list `SubList`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def levelsOfSubList {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N) :
    List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h)) :=
  (List.finRange (ℓ + 1)).map fun t : Fin (ℓ + 1) ↦
    (SubList.filter fun φ ↦ φ.depth == t.1).filterMap (blockOf F_vars idxOf)

/-- Number of alternation-depth levels produced by `levelsOfSubList` (`ℓ + 1`). -/
lemma levelsOfSubList_length {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N) :
    (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf).length = ℓ + 1 := by
  simp [levelsOfSubList]

/-- Level `t` of `levelsOfSubList` consists of `blockOf` blocks for subformulas of depth `t`. -/
lemma levelsOfSubList_getElem {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (t : ℕ) (ht : t < ℓ + 1) :
    (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf)[t]'(by
      rw [levelsOfSubList_length]; exact ht) =
      (SubList.filter fun φ ↦ φ.depth == t).filterMap (blockOf F_vars idxOf) := by
  simp [levelsOfSubList]

/-- Any companion block attached to `φ` has arity bounded by `φ.size`. -/
lemma blockOf_arity_le_size {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    {F_vars : Finset σ} {idxOf : ModPFormula p σ → Fin N} {φ : ModPFormula p σ}
    {B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h}
    (hB : blockOf F_vars idxOf φ = some B_blk) :
    B_blk.arity ≤ φ.size := by
  cases φ with
  | const _ | var _ | neg _ | mod _ _ => simp [blockOf] at hB
  | or a b =>
    dsimp only [blockOf] at hB; split_ifs at hB; cases hB
    exact length_orArgs_le_size _
  | and a b =>
    dsimp only [blockOf] at hB; split_ifs at hB; cases hB
    exact length_andArgs_le_size _

/-- Every extension variable used in `blockOf F_vars idxOf φ` carries first index `idxOf φ`. -/
lemma blockOf_fst {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    {F_vars : Finset σ} {idxOf : ModPFormula p σ → Fin N} {φ : ModPFormula p σ}
    {B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h}
    (hB : blockOf F_vars idxOf φ = some B_blk)
    {r : Fin N × Fin h × Fin N} (hr : r ∈ B_blk.usedExtVars) :
    r.1 = idxOf φ := by
  cases φ with
  | const _ | var _ | neg _ | mod _ _ => simp [blockOf] at hB
  | or a b =>
    dsimp only [blockOf] at hB; split_ifs at hB with hm; cases hB
    rcases ExtensionBlock.mem_usedExtVars_iff.mp hr with ⟨u, j, rfl⟩; rfl
  | and a b =>
    dsimp only [blockOf] at hB; split_ifs at hB with hm; cases hB
    rcases ExtensionBlock.mem_usedExtVars_iff.mp hr with ⟨u, j, rfl⟩; rfl

/-- Characterization of flattened blocks appearing across all `ℓ + 1` levels of `levelsOfSubList`.
-/
lemma mem_levelsOfSubList_iff {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    {F_vars : Finset σ} {SubList : List (ModPFormula p σ)} {idxOf : ModPFormula p σ → Fin N}
    (B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h) :
    B_blk ∈ (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf).flatten ↔
      ∃ φ ∈ SubList, φ.depth ≤ ℓ ∧ blockOf F_vars idxOf φ = some B_blk := by
  simp only [levelsOfSubList, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, hB⟩
    obtain ⟨φ, hφ_f, hB_eq⟩ := List.mem_filterMap.mp hB
    obtain ⟨hφ_sub, hd⟩ := List.mem_filter.mp hφ_f
    rw [beq_iff_eq] at hd
    exact ⟨φ, hφ_sub, hd ▸ Nat.le_of_lt_succ t.isLt, hB_eq⟩
  · rintro ⟨φ, hφ_sub, hd, hB_eq⟩
    refine ⟨_, ⟨⟨φ.depth, Nat.lt_succ_of_le hd⟩, rfl⟩, ?_⟩
    exact List.mem_filterMap.mpr ⟨φ, List.mem_filter.mpr ⟨hφ_sub, beq_iff_eq.mpr rfl⟩, hB_eq⟩

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {x : α} {L : List (Finset α)} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Every companion extension polynomial of a block in `levelsOfSubList.flatten` lies in
`levelsPolys`. -/
lemma mem_levelsPolys_of_mem_flatten {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    {F_vars : Finset σ} {SubList : List (ModPFormula p σ)} {idxOf : ModPFormula p σ → Fin N}
    {B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h}
    (hB_mem : B_blk ∈ (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf).flatten)
    (j : Fin B_blk.arity) :
    companionExtPoly B_blk.g B_blk.extVar j ∈
      levelsPolys (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf) := by
  have hlp : levelsPolys (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf) =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))
      ((levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf).flatten.map
        ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl
  rw [hlp]
  convert mem_foldr_union_iff.mpr
    ⟨B_blk.polys, List.mem_map_of_mem hB_mem, ExtensionBlock.mem_polys_iff.mpr ⟨j, rfl⟩⟩

private lemma mem_orArgs_sub {p : ℕ} {σ : Type*} {ψ χ : ModPFormula p σ}
    (hχ : χ ∈ orArgs ψ) : χ ∈ subformulas ψ := by
  cases ψ with
  | or a b =>
    simp only [orArgs_or_eq, List.mem_append, subformulas_or_eq, List.mem_cons] at hχ ⊢
    rcases hχ with ha | hb
    · exact Or.inr (Or.inl (mem_orArgs_sub ha))
    · exact Or.inr (Or.inr (mem_orArgs_sub hb))
  | const _ | var _ | neg _ | and _ _ | mod _ _ =>
    obtain rfl := List.mem_singleton.mp hχ; exact mem_subformulas_self _

private lemma mem_andArgs_sub {p : ℕ} {σ : Type*} {ψ χ : ModPFormula p σ}
    (hχ : χ ∈ andArgs ψ) : χ ∈ subformulas ψ := by
  cases ψ with
  | and a b =>
    simp only [andArgs_and_eq, List.mem_append, subformulas_and_eq, List.mem_cons] at hχ ⊢
    rcases hχ with ha | hb
    · exact Or.inr (Or.inl (mem_andArgs_sub ha))
    · exact Or.inr (Or.inr (mem_andArgs_sub hb))
  | const _ | var _ | neg _ | or _ _ | mod _ _ =>
    obtain rfl := List.mem_singleton.mp hχ; exact mem_subformulas_self _

/-- Every extension variable occurring in `formulaPoly F_vars idxOf ψ` belongs to a companion
extension block of some subformula $\chi \in \mathrm{SubList}$ of depth $\le \mathrm{depth}(\psi)$.
-/
lemma formulaPoly_inr_vars {p h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (sz : ℕ) (ψ : ModPFormula p σ) (hsz : ψ.size ≤ sz) (hψ : ψ ∈ SubList)
    (r : Fin N × Fin h × Fin N) (hr : Sum.inr r ∈ (formulaPoly F_vars idxOf ψ).vars) :
    ∃ χ ∈ SubList, χ.depth ≤ ψ.depth ∧
      ∃ B_blk, blockOf F_vars idxOf χ = some B_blk ∧ r ∈ B_blk.usedExtVars := by
  induction sz generalizing ψ with
  | zero => have := ψ.size_pos; omega
  | succ sz ih =>
    cases ψ with
    | const b => rw [formulaPoly.eq_def] at hr; dsimp only at hr; cases b <;> simp at hr
    | var x => rw [formulaPoly.eq_def] at hr; dsimp only at hr; split_ifs at hr <;> simp at hr
    | neg ψ' =>
      rw [formulaPoly.eq_def] at hr; dsimp only at hr
      rcases mem_vars_sub hr with h1 | hr'
      · simp at h1
      · obtain ⟨χ, h1, h2, h3⟩ := ih ψ' (by simp [ModPFormula.size_neg] at hsz; omega)
          (hsub_closed hψ (List.mem_cons.mpr (Or.inr (mem_subformulas_self ψ')))) hr'
        exact ⟨χ, h1, le_trans h2 (Nat.le_succ _), h3⟩
    | or a b =>
      rw [formulaPoly.eq_def] at hr; dsimp only at hr
      split_ifs at hr with hm
      · rcases mem_vars_disjPoly _ _ hr with ⟨j, hrj⟩ | ⟨u, j, heq⟩
        · have hmem_arg : (orArgs (.or a b))[j] ∈ orArgs (.or a b) := List.getElem_mem _
          have hsz_arg : (orArgs (.or a b))[j].size ≤ sz := by
            simp only [orArgs_or_eq, List.mem_append, ModPFormula.size_or] at hmem_arg hsz ⊢
            rcases hmem_arg with ha | hb
            · have := size_mem_orArgs_le_left ha; omega
            · have := size_mem_orArgs_le_left hb; omega
          obtain ⟨χ, h1, h2, h3⟩ := ih _ hsz_arg (hsub_closed hψ (mem_orArgs_sub hmem_arg)) hrj
          exact ⟨χ, h1, le_trans h2 ((mem_orArgs_depth_le hmem_arg).trans
            (ModPFormula.orSubdepth_le_depth _)), h3⟩
        · have hr_eq : r = (idxOf (.or a b), u, ⟨j.1, lt_trans j.isLt hm⟩) :=
            Sum.inr.inj heq
          let B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h :=
            { arity := (orArgs (.or a b)).length
              g := fun k ↦ formulaPoly F_vars idxOf (orArgs (.or a b))[k]
              extVar := fun u' k ↦ (idxOf (.or a b), u', ⟨k.1, lt_trans k.isLt hm⟩)
              extVar_injective := fun u₁ j₁ u₂ j₂ heq' ↦ by
                have h1 := Prod.mk.inj heq'
                have h2 := Prod.mk.inj h1.2
                exact ⟨h2.1, Fin.ext (Fin.mk.inj h2.2)⟩ }
          refine ⟨.or a b, hψ, le_rfl, B_blk, dite_eq_left hm, ?_⟩
          rw [hr_eq]
          exact ExtensionBlock.mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩
      · simp at hr
    | and a b =>
      rw [formulaPoly.eq_def] at hr; dsimp only at hr
      split_ifs at hr with hm
      · rcases mem_vars_sub hr with h1 | hr'
        · simp at h1
        · rcases mem_vars_disjPoly _ _ hr' with ⟨j, hrj⟩ | ⟨u, j, heq⟩
          · rcases mem_vars_sub hrj with h1' | hrj'
            · simp at h1'
            · have hmem_arg : (andArgs (.and a b))[j] ∈ andArgs (.and a b) := List.getElem_mem _
              have hsz_arg : (andArgs (.and a b))[j].size ≤ sz := by
                simp only [andArgs_and_eq, List.mem_append, ModPFormula.size_and] at hmem_arg hsz ⊢
                rcases hmem_arg with ha | hb
                · have := size_mem_andArgs_le_left ha; omega
                · have := size_mem_andArgs_le_left hb; omega
              obtain ⟨χ, h1, h2, h3⟩ :=
                ih _ hsz_arg (hsub_closed hψ (mem_andArgs_sub hmem_arg)) hrj'
              exact ⟨χ, h1, le_trans h2 ((mem_andArgs_depth_le hmem_arg).trans
                (ModPFormula.andSubdepth_le_depth _)), h3⟩
          · have hr_eq : r = (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩) :=
              Sum.inr.inj heq
            let B_blk : ExtensionBlock p σ (Fin N × Fin h × Fin N) h :=
              { arity := (andArgs (.and a b)).length
                g := fun k ↦ 1 - formulaPoly F_vars idxOf (andArgs (.and a b))[k]
                extVar := fun u' k ↦ (idxOf (.and a b), u', ⟨k.1, lt_trans k.isLt hm⟩)
                extVar_injective := fun u₁ j₁ u₂ j₂ heq' ↦ by
                  have h1 := Prod.mk.inj heq'
                  have h2 := Prod.mk.inj h1.2
                  exact ⟨h2.1, Fin.ext (Fin.mk.inj h2.2)⟩ }
            refine ⟨.and a b, hψ, le_rfl, B_blk, dite_eq_left hm, ?_⟩
            rw [hr_eq]
            exact ExtensionBlock.mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩
      · simp at hr
    | mod i l =>
      rw [formulaPoly.eq_def] at hr; dsimp only at hr
      rcases mem_vars_sub hr with h1 | hr'
      · simp at h1
      · have hr'' := vars_pow_subset' _ _ hr'
        rcases mem_vars_sub hr'' with hs | hc
        · obtain ⟨f, hf, hrf⟩ := mem_vars_list_sum hs
          obtain ⟨ψ', hψ'_l, rfl⟩ := List.mem_map.mp hf
          have hsz_ψ' : ψ'.size ≤ sz := by
            simp only [ModPFormula.size_mod] at hsz
            have := ModPFormula.mem_size_le_sizeList hψ'_l; omega
          have hsub_ψ' : ψ' ∈ SubList := hsub_closed hψ (by
            simp only [subformulas_mod_eq, List.mem_cons]
            exact Or.inr (mem_subformulasList_of_mem hψ'_l ψ' (mem_subformulas_self ψ')))
          have hd_ψ' : ψ'.depth ≤ (ModPFormula.mod i l).depth := by
            have := ModPFormula.depthList_le_iff.mp le_rfl ψ' hψ'_l
            rw [ModPFormula.depth_mod]; omega
          obtain ⟨χ, h1, h2, h3⟩ := ih ψ' hsz_ψ' hsub_ψ' hrf
          exact ⟨χ, h1, le_trans h2 hd_ψ', h3⟩
        · simp at hc

/-- Stratification of `levelsOfSubList` across all $\ell + 1$ alternation-depth levels. -/
lemma levelsOfSubList_stratified {p ℓ h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hSub_nodup : SubList.Nodup)
    (hidx_inj : ∀ {φ₁ φ₂ : ModPFormula p σ},
      φ₁ ∈ SubList → φ₂ ∈ SubList → idxOf φ₁ = idxOf φ₂ → φ₁ = φ₂)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList) :
    AreLevelsStratified (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf) := by
  let levels := levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf
  have hlevels_len : levels.length = ℓ + 1 := levelsOfSubList_length F_vars SubList idxOf
  refine ⟨?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ i₁ hi₁ i₂ hi₂ hne
    rw [hlevels_len] at ht₁ ht₂
    have hget₁ : levels[t₁] =
        (SubList.filter fun φ ↦ φ.depth == t₁).filterMap (blockOf F_vars idxOf) :=
      levelsOfSubList_getElem F_vars SubList idxOf t₁ ht₁
    have hget₂ : levels[t₂] =
        (SubList.filter fun φ ↦ φ.depth == t₂).filterMap (blockOf F_vars idxOf) :=
      levelsOfSubList_getElem F_vars SubList idxOf t₂ ht₂
    have hm₁ : (levels[t₁])[i₁] ∈
        (SubList.filter fun φ ↦ φ.depth == t₁).filterMap (blockOf F_vars idxOf) := by
      rw [← hget₁]; exact List.getElem_mem _
    have hm₂ : (levels[t₂])[i₂] ∈
        (SubList.filter fun φ ↦ φ.depth == t₂).filterMap (blockOf F_vars idxOf) := by
      rw [← hget₂]; exact List.getElem_mem _
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      have hne_i : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext rfl h)
      have hpw_aux : ∀ (L : List (ModPFormula p σ)), L.Nodup → (∀ φ ∈ L, φ ∈ SubList) →
          (L.filterMap (blockOf (h := h) F_vars idxOf)).Pairwise
            (fun B₁ B₂ ↦ Disjoint B₁.usedExtVars B₂.usedExtVars) := by
        intro L; induction L with
        | nil => intro _ _; simp
        | cons φ L' ih =>
          intro hnd hsubL
          simp only [List.nodup_cons] at hnd
          dsimp only [List.filterMap]
          cases hB : blockOf F_vars idxOf φ with
          | none => exact ih hnd.2 fun x hx ↦ hsubL x (List.mem_cons_of_mem _ hx)
          | some B₁ =>
            rw [List.pairwise_cons]
            refine ⟨?_, ih hnd.2 fun x hx ↦ hsubL x (List.mem_cons_of_mem _ hx)⟩
            intro B₂ hB₂
            obtain ⟨φ₂, hφ₂_L', hB₂_eq⟩ := List.mem_filterMap.mp hB₂
            rw [Finset.disjoint_left]
            intro r hr₁ hr₂
            have hne_φ : φ ≠ φ₂ := fun heq ↦ hnd.1 (heq ▸ hφ₂_L')
            have heq_idx : idxOf φ = idxOf φ₂ :=
              (blockOf_fst hB hr₁).symm.trans (blockOf_fst hB₂_eq hr₂)
            exact hne_φ (hidx_inj (hsubL φ List.mem_cons_self)
              (hsubL φ₂ (List.mem_cons_of_mem _ hφ₂_L')) heq_idx)
      have hpw : (levels[t₁]).Pairwise (fun B₁ B₂ ↦ Disjoint B₁.usedExtVars B₂.usedExtVars) := by
        rw [hget₁]
        exact hpw_aux _ (hSub_nodup.filter _) fun x hx ↦ (List.mem_filter.mp hx).1
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hpw) i₁ i₂ hi₁ hi₂ hlt
      · exact ((List.pairwise_iff_getElem.mp hpw) i₂ i₁ hi₂ hi₁ hgt).symm
    · obtain ⟨φ₁, hφ₁_f, hB₁⟩ := List.mem_filterMap.mp hm₁
      obtain ⟨φ₂, hφ₂_f, hB₂⟩ := List.mem_filterMap.mp hm₂
      obtain ⟨hφ₁_sub, hd₁⟩ := List.mem_filter.mp hφ₁_f
      obtain ⟨hφ₂_sub, hd₂⟩ := List.mem_filter.mp hφ₂_f
      rw [beq_iff_eq] at hd₁ hd₂
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have heq_idx : idxOf φ₁ = idxOf φ₂ :=
        (blockOf_fst hB₁ hr₁).symm.trans (blockOf_fst hB₂ hr₂)
      have heq_φ := hidx_inj hφ₁_sub hφ₂_sub heq_idx
      subst heq_φ
      exact ht_eq (hd₁.symm.trans hd₂)
  · intro t ht i hi j r hr
    rw [hlevels_len] at ht
    have hget : levels[t] =
        (SubList.filter fun φ ↦ φ.depth == t).filterMap (blockOf F_vars idxOf) :=
      levelsOfSubList_getElem F_vars SubList idxOf t ht
    have hm : (levels[t])[i] ∈
        (SubList.filter fun φ ↦ φ.depth == t).filterMap (blockOf F_vars idxOf) := by
      rw [← hget]; exact List.getElem_mem _
    obtain ⟨φ, hφ_f, hB⟩ := List.mem_filterMap.mp hm
    obtain ⟨hφ_sub, hd⟩ := List.mem_filter.mp hφ_f
    rw [beq_iff_eq] at hd
    cases φ with
    | const _ | var _ | neg _ | mod _ _ => simp [blockOf] at hB
    | or a b =>
      dsimp only [blockOf] at hB; split_ifs at hB with hm_or
      injection hB with hB_eq
      generalize hB_rhs : (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf)[t][i] = B_rhs
        at hB_eq j hr
      subst hB_eq
      have hmem_arg : (orArgs (.or a b))[j] ∈ orArgs (.or a b) := List.getElem_mem _
      have hsub_arg : (orArgs (.or a b))[j] ∈ SubList :=
        hsub_closed hφ_sub (mem_orArgs_sub hmem_arg)
      obtain ⟨χ, hχ_sub, hχ_d, B₂, hB₂, hrB₂⟩ :=
        formulaPoly_inr_vars F_vars SubList idxOf (@hsub_closed) _ (orArgs (.or a b))[j] le_rfl
          hsub_arg r hr
      have hχ_lt : χ.depth < t := by
        have h1 := mem_orArgs_depth_le hmem_arg
        have h2 : (ModPFormula.or a b).depth = (ModPFormula.or a b).orSubdepth + 1 := rfl
        omega
      have hχ_le : χ.depth < ℓ + 1 := lt_trans hχ_lt ht
      have hB₂_mem : B₂ ∈ levels[χ.depth]'(by rw [hlevels_len]; exact hχ_le) := by
        rw [levelsOfSubList_getElem F_vars SubList idxOf χ.depth hχ_le]
        exact List.mem_filterMap.mpr
          ⟨χ, List.mem_filter.mpr ⟨hχ_sub, beq_iff_eq.mpr rfl⟩, hB₂⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB₂_mem
      exact ⟨χ.depth, hχ_lt, k, hk, hrB₂⟩
    | and a b =>
      dsimp only [blockOf] at hB; split_ifs at hB with hm_and
      injection hB with hB_eq
      generalize hB_rhs : (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf)[t][i] = B_rhs
        at hB_eq j hr
      subst hB_eq
      rcases mem_vars_sub hr with h1 | hr''
      · simp at h1
      · have hmem_arg : (andArgs (.and a b))[j] ∈ andArgs (.and a b) := List.getElem_mem _
        have hsub_arg : (andArgs (.and a b))[j] ∈ SubList :=
          hsub_closed hφ_sub (mem_andArgs_sub hmem_arg)
        obtain ⟨χ, hχ_sub, hχ_d, B₂, hB₂, hrB₂⟩ :=
          formulaPoly_inr_vars F_vars SubList idxOf (@hsub_closed) _ (andArgs (.and a b))[j] le_rfl
            hsub_arg r hr''
        have hχ_lt : χ.depth < t := by
          have h1 := mem_andArgs_depth_le hmem_arg
          have h2 : (ModPFormula.and a b).depth = (ModPFormula.and a b).andSubdepth + 1 := rfl
          omega
        have hχ_le : χ.depth < ℓ + 1 := lt_trans hχ_lt ht
        have hB₂_mem : B₂ ∈ levels[χ.depth]'(by rw [hlevels_len]; exact hχ_le) := by
          rw [levelsOfSubList_getElem F_vars SubList idxOf χ.depth hχ_le]
          exact List.mem_filterMap.mpr
            ⟨χ, List.mem_filter.mpr ⟨hχ_sub, beq_iff_eq.mpr rfl⟩, hB₂⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB₂_mem
        exact ⟨χ.depth, hχ_lt, k, hk, hrB₂⟩

/-- Upper bound on the total number of companion extension polynomials in `levelsOfSubList`. -/
lemma levelsOfSubList_extCard_le {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hidx_get : ∀ {φ : ModPFormula p σ}, φ ∈ SubList →
      ∃ hlt : (idxOf φ).1 < SubList.length, SubList[(idxOf φ).1] = φ)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N) :
    (levelsPolys (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf)).card ≤ N ^ 2 := by
  let levels := levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf
  let decode (pair : Fin N × Fin N) :
      MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p) :=
    if h1 : pair.1.1 < SubList.length then
      match blockOf F_vars idxOf SubList[pair.1.1] with
      | some B_blk =>
        if h2 : pair.2.1 < B_blk.arity then
          companionExtPoly B_blk.g B_blk.extVar ⟨pair.2.1, h2⟩
        else 0
      | none => 0
    else 0
  have hsub_img : levelsPolys levels ⊆ (Finset.univ : Finset (Fin N × Fin N)).image decode := by
    intro E hE
    have hlp : levelsPolys levels =
        let _ := Classical.decEq (MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))
        (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl
    rw [hlp] at hE
    obtain ⟨s, hs, hEs⟩ :=
      (@mem_foldr_union_iff _
        (Classical.decEq (MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))) _ _).mp hE
    obtain ⟨B_blk, hB_mem, rfl⟩ := List.mem_map.mp hs
    obtain ⟨j, rfl⟩ := ExtensionBlock.mem_polys_iff.mp hEs
    obtain ⟨φ, hφ_sub, _, hB_eq⟩ := (mem_levelsOfSubList_iff B_blk).mp hB_mem
    have hB_arity : B_blk.arity < N :=
      lt_of_le_of_lt (blockOf_arity_le_size hB_eq) (hsub_size φ hφ_sub)
    refine Finset.mem_image.mpr ⟨(idxOf φ, ⟨j.1, lt_trans j.isLt hB_arity⟩), Finset.mem_univ _, ?_⟩
    obtain ⟨hlt1, hget1⟩ := hidx_get hφ_sub
    dsimp only [decode]
    rw [dite_eq_left hlt1]
    simp only [hget1, hB_eq, dite_eq_left j.isLt, Fin.eta]
  calc (levelsPolys levels).card
      ≤ ((Finset.univ : Finset (Fin N × Fin N)).image decode).card := Finset.card_le_card hsub_img
    _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_image_le
    _ = N * N := by simp [Fintype.card_prod]
    _ = N ^ 2 := by ring

/-- Inductive degree bound $((p + 1)(h + 1))^t$ for translating alternation-depth-$t$
$\mathrm{MOD}_p$-formulas into Stratified Extended Nullstellensatz. -/
@[expose, nolint defsWithUnderscore] def transDegBound (p h t : ℕ) : ℕ :=
  ((p + 1) * (h + 1)) ^ t

/-- Inductive recurrence for `transDegBound` at `t + 1`. -/
lemma transDegBound_succ (p h t : ℕ) :
    transDegBound p h (t + 1) = (p + 1) * (h + 1) * transDegBound p h t := by
  simp [transDegBound, pow_succ]; ring

/-- Positivity of `transDegBound p h t` (`1 ≤ transDegBound p h t`). -/
lemma transDegBound_pos (p h t : ℕ) : 1 ≤ transDegBound p h t :=
  Nat.one_le_pow t _ (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos h))

/-- Monotonicity of `transDegBound p h` in the alternation depth argument. -/
lemma transDegBound_mono {p h t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    transDegBound p h t₁ ≤ transDegBound p h t₂ :=
  Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos h)) ht

/-- Companion-disjunction step bound `h * (1 + transDegBound p h t) ≤ transDegBound p h (t + 1)`.
-/
lemma disj_step_le_transDegBound (p h t : ℕ) [Fact p.Prime] :
    h * (1 + transDegBound p h t) ≤ transDegBound p h (t + 1) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 : 1 ≤ transDegBound p h t := transDegBound_pos p h t
  rw [transDegBound_succ]
  calc h * (1 + transDegBound p h t)
      ≤ (h + 1) * (2 * transDegBound p h t) :=
        Nat.mul_le_mul (Nat.le_succ h) (by omega)
    _ = 2 * (h + 1) * transDegBound p h t := by ring
    _ ≤ (p + 1) * (h + 1) * transDegBound p h t :=
        Nat.mul_le_mul_right _ (by nlinarith)

/-- Modular-gate step bound `(p - 1) * transDegBound p h t ≤ transDegBound p h (t + 1)`. -/
lemma mod_step_le_transDegBound (p h t : ℕ) :
    (p - 1) * transDegBound p h t ≤ transDegBound p h (t + 1) := by
  rw [transDegBound_succ]
  exact Nat.mul_le_mul_right _ (by have := Nat.sub_le p 1; nlinarith)

/-- Degree bound for `formulaPoly` in terms of `transDegBound p h ψ.depth`. -/
lemma formulaPoly_totalDegree_le {p h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N)
    (sz : ℕ) (ψ : ModPFormula p σ) (hsz : ψ.size ≤ sz) (hψ : ψ ∈ SubList) :
    (formulaPoly (h := h) F_vars idxOf ψ).totalDegree ≤ transDegBound p h ψ.depth := by
  induction sz generalizing ψ with
  | zero => have := ψ.size_pos; omega
  | succ sz ih =>
    have h1t : 1 ≤ transDegBound p h ψ.depth := transDegBound_pos p h ψ.depth
    cases ψ with
    | const b => rw [formulaPoly.eq_def]; dsimp only; cases b <;> simp
    | var x =>
      rw [formulaPoly.eq_def]; dsimp only; split_ifs
      · exact (totalDegree_X_le_one'' _).trans h1t
      · simp
    | neg ψ' =>
      rw [formulaPoly.eq_def]; dsimp only
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      have h1 := ih ψ' (by simp [ModPFormula.size_neg] at hsz; omega)
        (hsub_closed hψ (List.mem_cons.mpr (Or.inr (mem_subformulas_self ψ'))))
      exact h1.trans (transDegBound_mono (Nat.le_succ _))
    | or a b =>
      rw [formulaPoly.eq_def (h := h) F_vars idxOf (.or a b)]; dsimp only
      have hm : (orArgs (.or a b)).length < N :=
        lt_of_le_of_lt (length_orArgs_le_size _) (hsub_size _ hψ)
      rw [dite_eq_left hm]
      refine (totalDegree_disjPoly_le _ _).trans ?_
      have hΔ : (Finset.univ.sup fun j : Fin (orArgs (.or a b)).length ↦
          (formulaPoly (h := h) F_vars idxOf (orArgs (.or a b))[j]).totalDegree) ≤
          transDegBound p h (ModPFormula.or a b).orSubdepth := by
        refine Finset.sup_le fun j _ ↦ ?_
        have hmem_arg : (orArgs (.or a b))[j] ∈ orArgs (.or a b) := List.getElem_mem _
        have hsz_arg : (orArgs (.or a b))[j].size ≤ sz := by
          simp only [orArgs_or_eq, List.mem_append, ModPFormula.size_or] at hmem_arg hsz ⊢
          rcases hmem_arg with ha | hb
          · have := size_mem_orArgs_le_left (a := a) ha; omega
          · have := size_mem_orArgs_le_left (a := b) hb; omega
        exact (ih _ hsz_arg (hsub_closed hψ (mem_orArgs_sub hmem_arg))).trans
          (transDegBound_mono (mem_orArgs_depth_le hmem_arg))
      calc h * (1 + Finset.univ.sup fun j ↦
              (formulaPoly (h := h) F_vars idxOf (orArgs (.or a b))[j]).totalDegree)
          ≤ h * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) :=
            Nat.mul_le_mul_left h (Nat.add_le_add_left hΔ 1)
        _ ≤ transDegBound p h ((ModPFormula.or a b).orSubdepth + 1) :=
            disj_step_le_transDegBound p h _
    | and a b =>
      rw [formulaPoly.eq_def (h := h) F_vars idxOf (.and a b)]; dsimp only
      have hm : (andArgs (.and a b)).length < N :=
        lt_of_le_of_lt (length_andArgs_le_size _) (hsub_size _ hψ)
      rw [dite_eq_left hm]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_disjPoly_le _ _).trans ?_
      have hΔ : (Finset.univ.sup fun j : Fin (andArgs (.and a b)).length ↦
          (1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j]).totalDegree) ≤
          transDegBound p h (ModPFormula.and a b).andSubdepth := by
        refine Finset.sup_le fun j _ ↦ ?_
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        have hmem_arg : (andArgs (.and a b))[j] ∈ andArgs (.and a b) := List.getElem_mem _
        have hsz_arg : (andArgs (.and a b))[j].size ≤ sz := by
          simp only [andArgs_and_eq, List.mem_append, ModPFormula.size_and] at hmem_arg hsz ⊢
          rcases hmem_arg with ha | hb
          · have := size_mem_andArgs_le_left (a := a) ha; omega
          · have := size_mem_andArgs_le_left (a := b) hb; omega
        exact (ih _ hsz_arg (hsub_closed hψ (mem_andArgs_sub hmem_arg))).trans
          (transDegBound_mono (mem_andArgs_depth_le hmem_arg))
      exact le_trans (Nat.mul_le_mul_left h (Nat.add_le_add_left hΔ 1))
        (disj_step_le_transDegBound p h _)
    | mod i l =>
      rw [formulaPoly.eq_def (h := h) F_vars idxOf (.mod i l)]; dsimp only
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_pow_le'' _ _).trans ?_
      have hsum_deg :
          ((l.map (formulaPoly (h := h) F_vars idxOf)).sum - MvPolynomial.C i).totalDegree ≤
          transDegBound p h (ModPFormula.depthList l) := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
        have hlist : ∀ l' : List (ModPFormula p σ),
            (∀ ψ' ∈ l', ψ'.size ≤ sz ∧ ψ' ∈ SubList ∧ ψ'.depth ≤ ModPFormula.depthList l) →
            (l'.map (formulaPoly (h := h) F_vars idxOf)).sum.totalDegree ≤
              transDegBound p h (ModPFormula.depthList l) := by
          intro l' hl'
          induction l' with
          | nil => simp
          | cons c cs ihcs =>
            simp only [List.map_cons, List.sum_cons]
            obtain ⟨hcsz, hcsub, hcd⟩ := hl' c List.mem_cons_self
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le
              ((ih c hcsz hcsub).trans (transDegBound_mono hcd))
              (ihcs fun x hx ↦ hl' x (List.mem_cons_of_mem _ hx)))
        refine hlist l fun ψ' hψ'_l ↦ ⟨?_, ?_, ModPFormula.depthList_le_iff.mp le_rfl ψ' hψ'_l⟩
        · simp only [ModPFormula.size_mod] at hsz
          have := ModPFormula.mem_size_le_sizeList hψ'_l; omega
        · exact hsub_closed hψ (by
            simp only [subformulas_mod_eq, List.mem_cons]
            exact Or.inr (mem_subformulasList_of_mem hψ'_l ψ' (mem_subformulas_self ψ')))
      calc (p - 1) * ((l.map (formulaPoly F_vars idxOf)).sum - MvPolynomial.C i).totalDegree
          ≤ (p - 1) * transDegBound p h (ModPFormula.depthList l) :=
            Nat.mul_le_mul_left _ hsum_deg
        _ ≤ transDegBound p h (ModPFormula.depthList l + 1) :=
            mod_step_le_transDegBound p h _

/-- Degree bound for every companion extension polynomial in `levelsOfSubList`. -/
lemma levelsOfSubList_poly_deg_le {p ℓ h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N)
    {E : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)}
    (hE : E ∈ levelsPolys (levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf)) :
    E.totalDegree ≤ transDegBound p h ℓ := by
  let levels := levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf
  let B := transDegBound p h ℓ
  have hlp : levelsPolys levels =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))
      (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl
  rw [hlp] at hE
  have hmem_f : ∃ s ∈ levels.flatten.map ExtensionBlock.polys, E ∈ s := by
    let _ := Classical.decEq (MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))
    have hE' : E ∈ (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := hE
    generalize levels.flatten.map ExtensionBlock.polys = L at hE'
    induction L with
    | nil => simp at hE'
    | cons s ss ihs =>
      simp only [List.foldr_cons, Finset.mem_union] at hE'
      rcases hE' with h1 | h2
      · exact ⟨s, List.mem_cons_self, h1⟩
      · obtain ⟨s', hs', hEs'⟩ := ihs h2; exact ⟨s', List.mem_cons_of_mem _ hs', hEs'⟩
  obtain ⟨s, hs, hEs⟩ := hmem_f
  obtain ⟨B_blk, hB_mem, rfl⟩ := List.mem_map.mp hs
  obtain ⟨j, rfl⟩ := B_blk.mem_polys_iff.mp hEs
  obtain ⟨φ, hφ_sub, hφ_d, hB_eq⟩ := (mem_levelsOfSubList_iff B_blk).mp hB_mem
  cases φ with
  | const _ | var _ | neg _ | mod _ _ => simp [blockOf] at hB_eq
  | or a b =>
    dsimp only [blockOf] at hB_eq; split_ifs at hB_eq with hm; cases hB_eq
    rw [companionExtPoly_def]
    have hΔ : ∀ k : Fin (orArgs (.or a b)).length,
        (formulaPoly F_vars idxOf (orArgs (.or a b))[k]).totalDegree ≤
          transDegBound p h (ModPFormula.or a b).orSubdepth := fun k ↦
      (formulaPoly_totalDegree_le F_vars SubList idxOf (@hsub_closed) hsub_size _
        (orArgs (.or a b))[k] le_rfl
        (hsub_closed hφ_sub (mem_orArgs_sub (List.getElem_mem _)))).trans
        (transDegBound_mono (mem_orArgs_depth_le (List.getElem_mem _)))
    have hprod : (∏ u : Fin h, companionFactor
        (fun k : Fin (orArgs (.or a b)).length ↦ formulaPoly F_vars idxOf (orArgs (.or a b))[k])
        (fun u k ↦ (idxOf (.or a b), u, ⟨k.1, lt_trans k.isLt hm⟩)) u).totalDegree ≤
        h * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) := by
      refine (totalDegree_finset_prod_le'' _ _).trans ?_
      calc ∑ u : Fin h, (companionFactor _ _ u).totalDegree
          ≤ ∑ _u : Fin h, (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) := by
            refine Finset.sum_le_sum fun u _ ↦ (companionFactor_totalDegree_le' _ _ u).trans ?_
            exact Nat.add_le_add_left (Finset.sup_le fun k _ ↦ hΔ k) 1
        _ = h * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) := by simp
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (formulaPoly (h := h) F_vars idxOf (orArgs (.or a b))[j]).totalDegree +
        h * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) ≤
        (h + 1) * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) := by
      have := hΔ j; nlinarith
    calc (formulaPoly (h := h) F_vars idxOf (orArgs (.or a b))[j]).totalDegree + _
        ≤ (h + 1) * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth) :=
          le_trans (Nat.add_le_add_left hprod _) h1
      _ ≤ transDegBound p h ((ModPFormula.or a b).orSubdepth + 1) := by
          have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
          have h1t := transDegBound_pos p h (ModPFormula.or a b).orSubdepth
          rw [transDegBound_succ, mul_assoc, mul_left_comm (p + 1)]
          exact Nat.mul_le_mul_left (h + 1) (by nlinarith)
      _ ≤ B := transDegBound_mono hφ_d
  | and a b =>
    dsimp only [blockOf] at hB_eq; split_ifs at hB_eq with hm; cases hB_eq
    rw [companionExtPoly_def]
    have hΔ : ∀ k : Fin (andArgs (.and a b)).length,
        (1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[k]).totalDegree ≤
          transDegBound p h (ModPFormula.and a b).andSubdepth := fun k ↦
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((formulaPoly_totalDegree_le F_vars SubList idxOf (@hsub_closed) hsub_size _
          (andArgs (.and a b))[k] le_rfl
          (hsub_closed hφ_sub (mem_andArgs_sub (List.getElem_mem _)))).trans
          (transDegBound_mono (mem_andArgs_depth_le (List.getElem_mem _)))))
    have hprod : (∏ u : Fin h, companionFactor
        (fun k : Fin (andArgs (.and a b)).length ↦
          1 - formulaPoly F_vars idxOf (andArgs (.and a b))[k])
        (fun u k ↦ (idxOf (.and a b), u, ⟨k.1, lt_trans k.isLt hm⟩)) u).totalDegree ≤
        h * (1 + transDegBound p h (ModPFormula.and a b).andSubdepth) := by
      refine (totalDegree_finset_prod_le'' _ _).trans ?_
      calc ∑ u : Fin h, (companionFactor _ _ u).totalDegree
          ≤ ∑ _u : Fin h, (1 + transDegBound p h (ModPFormula.and a b).andSubdepth) := by
            refine Finset.sum_le_sum fun u _ ↦ (companionFactor_totalDegree_le' _ _ u).trans ?_
            exact Nat.add_le_add_left (Finset.sup_le fun k _ ↦ hΔ k) 1
        _ = h * (1 + transDegBound p h (ModPFormula.and a b).andSubdepth) := by simp
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j]).totalDegree +
        h * (1 + transDegBound p h (ModPFormula.and a b).andSubdepth) ≤
        (h + 1) * (1 + transDegBound p h (ModPFormula.and a b).andSubdepth) := by
      have := hΔ j; nlinarith
    calc (1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j]).totalDegree + _
        ≤ (h + 1) * (1 + transDegBound p h (ModPFormula.and a b).andSubdepth) :=
          le_trans (Nat.add_le_add_left hprod _) h1
      _ ≤ transDegBound p h ((ModPFormula.and a b).andSubdepth + 1) := by
          have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
          have h1t := transDegBound_pos p h (ModPFormula.and a b).andSubdepth
          rw [transDegBound_succ, mul_assoc, mul_left_comm (p + 1)]
          exact Nat.mul_le_mul_left (h + 1) (by nlinarith)
      _ ≤ B := transDegBound_mono hφ_d

/-- Every subformula polynomial is Boolean ($P^2 - P \in \mathrm{InNSIdeal}$) at its own depth
bound $2 \cdot \mathrm{transDegBound}(p, h, \psi.\mathrm{depth})$. -/
private lemma inNSIdeal_formulaPoly_bool_depth {p ℓ h N : ℕ} [Fact p.Prime] {σ : Type*}
    [DecidableEq σ] (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N)
    (sz : ℕ) (ψ : ModPFormula p σ) (hsz : ψ.size ≤ sz) (hψ : ψ ∈ SubList) (hd : ψ.depth ≤ ℓ) :
    InNSIdeal F (levelsOfSubList (ℓ := ℓ) (h := h) (F.biUnion MvPolynomial.vars) SubList idxOf)
      (2 * transDegBound p h ψ.depth)
      ((formulaPoly (F.biUnion MvPolynomial.vars) idxOf ψ) ^ 2 -
        formulaPoly (F.biUnion MvPolynomial.vars) idxOf ψ) := by
  let F_vars := F.biUnion MvPolynomial.vars
  let levels := levelsOfSubList (ℓ := ℓ) (h := h) F_vars SubList idxOf
  have hdeg_fp := formulaPoly_totalDegree_le (h := h) F_vars SubList idxOf (@hsub_closed) hsub_size
  induction sz generalizing ψ with
  | zero => have := ψ.size_pos; omega
  | succ sz ih =>
    cases ψ with
    | const b => rw [formulaPoly.eq_def]; dsimp only; cases b <;> simp [InNSIdeal.zero]
    | var x =>
      rw [formulaPoly.eq_def]; dsimp only; split_ifs with hx
      · obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.mp hx
        have hbx : booleanAxiom x ∈ F := hF_bool f hf x hxf
        have hren : (MvPolynomial.X (Sum.inl x) :
            MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)) ^ 2 -
            MvPolynomial.X (Sum.inl x) = MvPolynomial.rename Sum.inl (booleanAxiom x) := by
          simp [booleanAxiom_def]
        rw [hren]
        refine (InNSIdeal.of_mem_F (levels := levels) hbx).mono ?_
        have hdeg_b : (booleanAxiom (R := ZMod p) x).totalDegree ≤ 2 := by
          rw [booleanAxiom_def]
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_pow _ 2).trans (by
              have := totalDegree_X_le_one'' (R := ZMod p) x; omega)
          · exact (totalDegree_X_le_one'' (R := ZMod p) x).trans (by omega)
        have h1d : 1 ≤ transDegBound p h (ModPFormula.var (p := p) x).depth :=
          transDegBound_pos p h _
        omega
      · simp [InNSIdeal.zero]
    | neg ψ' =>
      have hid : (formulaPoly (h := h) F_vars idxOf ψ'.neg) ^ 2 -
          formulaPoly (h := h) F_vars idxOf ψ'.neg =
          (formulaPoly (h := h) F_vars idxOf ψ') ^ 2 - formulaPoly (h := h) F_vars idxOf ψ' := by
        rw [formulaPoly.eq_def (h := h) F_vars idxOf ψ'.neg]; dsimp only; ring
      rw [hid]
      exact (ih ψ' (by simp [ModPFormula.size_neg] at hsz; omega)
        (hsub_closed hψ (List.mem_cons.mpr (Or.inr (mem_subformulas_self ψ'))))
        (le_trans (Nat.le_succ _) hd)).mono
        (Nat.mul_le_mul_left 2 (transDegBound_mono (Nat.le_succ _)))
    | or a b =>
      rw [formulaPoly.eq_def]; dsimp only
      have hm : (orArgs (.or a b)).length < N :=
        lt_of_le_of_lt (length_orArgs_le_size _) (hsub_size _ hψ)
      rw [dite_eq_left hm]
      obtain ⟨B_blk, hB_eq⟩ : ∃ B_blk, blockOf F_vars idxOf (.or a b) = some B_blk :=
        ⟨_, dite_eq_left hm⟩
      have hB_mem : B_blk ∈ levels.flatten :=
        (mem_levelsOfSubList_iff B_blk).mpr ⟨.or a b, hψ, hd, hB_eq⟩
      refine (inNSIdeal_disjPoly_bool (F := F) (levels := levels) _ _ fun j ↦ ?_).mono ?_
      · injection (dite_eq_left hm).symm.trans hB_eq with hBeq
        cases hBeq
        exact mem_levelsPolys_of_mem_flatten hB_mem j
      · have hΔ : (Finset.univ.sup fun j : Fin (orArgs (.or a b)).length ↦
            (formulaPoly F_vars idxOf (orArgs (.or a b))[j]).totalDegree) ≤
            transDegBound p h (ModPFormula.or a b).orSubdepth :=
          Finset.sup_le fun j _ ↦
            (hdeg_fp _ _ le_rfl (hsub_closed hψ (mem_orArgs_sub (List.getElem_mem _)))).trans
              (transDegBound_mono (mem_orArgs_depth_le (List.getElem_mem _)))
        calc 2 * h * (1 + Finset.univ.sup fun j ↦
                (formulaPoly F_vars idxOf (orArgs (.or a b))[j]).totalDegree)
            = 2 * (h * (1 + Finset.univ.sup fun j ↦
                (formulaPoly F_vars idxOf (orArgs (.or a b))[j]).totalDegree)) := by ring
          _ ≤ 2 * (h * (1 + transDegBound p h (ModPFormula.or a b).orSubdepth)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.add_le_add_left hΔ 1))
          _ ≤ 2 * transDegBound p h ((ModPFormula.or a b).orSubdepth + 1) :=
              Nat.mul_le_mul_left 2 (disj_step_le_transDegBound p h _)
    | and a b =>
      rw [formulaPoly.eq_def]
      dsimp only
      have hm : (andArgs (.and a b)).length < N :=
        lt_of_le_of_lt (length_andArgs_le_size _) (hsub_size _ hψ)
      rw [dite_eq_left hm]
      have hid : (1 - disjPoly
          (fun j : Fin (andArgs (.and a b)).length ↦
            1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j])
          (fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩))) ^ 2 -
          (1 - disjPoly
            (fun j : Fin (andArgs (.and a b)).length ↦
              1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j])
            (fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩))) =
          (disjPoly
            (fun j : Fin (andArgs (.and a b)).length ↦
              1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j])
            (fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩))) ^ 2 -
          disjPoly
            (fun j : Fin (andArgs (.and a b)).length ↦
              1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j])
            (fun u j ↦ (idxOf (.and a b), u, ⟨j.1, lt_trans j.isLt hm⟩)) := by ring
      rw [hid]
      obtain ⟨B_blk, hB_eq⟩ : ∃ B_blk, blockOf F_vars idxOf (.and a b) = some B_blk :=
        ⟨_, dite_eq_left hm⟩
      have hB_mem : B_blk ∈ levels.flatten :=
        (mem_levelsOfSubList_iff B_blk).mpr ⟨.and a b, hψ, hd, hB_eq⟩
      refine (inNSIdeal_disjPoly_bool (F := F) (levels := levels) _ _ fun j ↦ ?_).mono ?_
      · injection (dite_eq_left hm).symm.trans hB_eq with hBeq
        cases hBeq
        exact mem_levelsPolys_of_mem_flatten hB_mem j
      · have hΔ : (Finset.univ.sup fun j : Fin (andArgs (.and a b)).length ↦
            (1 - formulaPoly (h := h) F_vars idxOf (andArgs (.and a b))[j]).totalDegree) ≤
            transDegBound p h (ModPFormula.and a b).andSubdepth :=
          Finset.sup_le fun j _ ↦
            (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
              ((hdeg_fp _ _ le_rfl (hsub_closed hψ (mem_andArgs_sub (List.getElem_mem _)))).trans
                (transDegBound_mono (mem_andArgs_depth_le (List.getElem_mem _)))))
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2
          (le_trans (Nat.mul_le_mul_left h (Nat.add_le_add_left hΔ 1))
            (disj_step_le_transDegBound p h _))
    | mod i l =>
      rw [formulaPoly.eq_def]; dsimp only
      let S := (l.map (formulaPoly (h := h) F_vars idxOf)).sum
      let B' := transDegBound p h (ModPFormula.depthList l)
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hid : (1 - (S - MvPolynomial.C i) ^ (p - 1)) ^ 2 -
          (1 - (S - MvPolynomial.C i) ^ (p - 1)) =
          (S - MvPolynomial.C i) ^ (p - 2) *
            ((S - MvPolynomial.C i) ^ p - (S - MvPolynomial.C i)) := by
        have hexp : 2 * (p - 1) = p + (p - 2) := by omega
        calc (1 - (S - MvPolynomial.C i) ^ (p - 1)) ^ 2 -
                (1 - (S - MvPolynomial.C i) ^ (p - 1))
            = (S - MvPolynomial.C i) ^ (2 * (p - 1)) - (S - MvPolynomial.C i) ^ (p - 1) := by
                rw [two_mul, pow_add]; ring
          _ = (S - MvPolynomial.C i) ^ (p - 2) *
                ((S - MvPolynomial.C i) ^ p - (S - MvPolynomial.C i)) := by
                rw [hexp, pow_add, show p - 1 = (p - 2) + 1 by omega, pow_succ]; ring
      rw [hid]
      have hfrob := inNSIdeal_frob_of_bool_sum (F := F) (levels := levels) (d_u := B')
        (l.map (formulaPoly (h := h) F_vars idxOf))
        (fun u hu ↦ by
          obtain ⟨ψ', hψ'_l, rfl⟩ := List.mem_map.mp hu
          have hsub_ψ' : ψ' ∈ SubList := hsub_closed hψ (by
            simp only [subformulas_mod_eq, List.mem_cons]
            exact Or.inr (mem_subformulasList_of_mem hψ'_l ψ' (mem_subformulas_self ψ')))
          have hd_ψ' : ψ'.depth ≤ ModPFormula.depthList l :=
            ModPFormula.depthList_le_iff.mp le_rfl ψ' hψ'_l
          exact (hdeg_fp _ ψ' le_rfl hsub_ψ').trans (transDegBound_mono hd_ψ'))
        (fun u hu ↦ by
          obtain ⟨ψ', hψ'_l, rfl⟩ := List.mem_map.mp hu
          have hsz_ψ' : ψ'.size ≤ sz := by
            simp only [ModPFormula.size_mod] at hsz
            have := ModPFormula.mem_size_le_sizeList hψ'_l; omega
          have hsub_ψ' : ψ' ∈ SubList := hsub_closed hψ (by
            simp only [subformulas_mod_eq, List.mem_cons]
            exact Or.inr (mem_subformulasList_of_mem hψ'_l ψ' (mem_subformulas_self ψ')))
          have hd_ψ' : ψ'.depth ≤ ModPFormula.depthList l :=
            ModPFormula.depthList_le_iff.mp le_rfl ψ' hψ'_l
          have hd_le : ψ'.depth ≤ ℓ :=
            hd_ψ'.trans (by rw [ModPFormula.depth_mod] at hd; omega)
          exact (ih ψ' hsz_ψ' hsub_ψ' hd_le).mono
            (Nat.mul_le_mul_left 2 (transDegBound_mono hd_ψ'))) i
      rw [Nat.max_eq_right (transDegBound_pos p h _)] at hfrob
      have hS_deg : S.totalDegree ≤ B' := by
        have hlist : ∀ l' : List (ModPFormula p σ),
            (∀ ψ' ∈ l', ψ' ∈ SubList ∧ ψ'.depth ≤ ModPFormula.depthList l) →
            (l'.map (formulaPoly (h := h) F_vars idxOf)).sum.totalDegree ≤ B' := by
          intro l' hl'
          induction l' with
          | nil => simp
          | cons c cs ihcs =>
            simp only [List.map_cons, List.sum_cons]
            obtain ⟨hc_sub, hc_d⟩ := hl' c List.mem_cons_self
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le
              ((hdeg_fp _ c le_rfl hc_sub).trans (transDegBound_mono hc_d))
              (ihcs fun x hx ↦ hl' x (List.mem_cons_of_mem _ hx)))
        refine hlist l fun ψ' hψ'_l ↦ ⟨hsub_closed hψ (by
          simp only [subformulas_mod_eq, List.mem_cons]
          exact Or.inr (mem_subformulasList_of_mem hψ'_l ψ' (mem_subformulas_self ψ'))),
          ModPFormula.depthList_le_iff.mp le_rfl ψ' hψ'_l⟩
      refine (InNSIdeal.mul_left _ hfrob).mono ?_
      have hq : ((S - MvPolynomial.C i) ^ (p - 2)).totalDegree ≤ (p - 2) * B' :=
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
          ((MvPolynomial.totalDegree_sub _ _).trans (max_le hS_deg (by simp))))
      have hstep : transDegBound p h (ModPFormula.depthList l + 1) =
          (p + 1) * (h + 1) * B' := transDegBound_succ p h _
      calc ((S - MvPolynomial.C i) ^ (p - 2)).totalDegree + p * B'
          ≤ (p - 2) * B' + p * B' := Nat.add_le_add_right hq _
        _ = (p - 2 + p) * B' := by rw [Nat.add_mul]
        _ = (2 * p - 2) * B' := by congr 1; omega
        _ ≤ (2 * ((p + 1) * (h + 1))) * B' := by
            refine Nat.mul_le_mul_right B' ?_
            have h1 : 2 * p - 2 ≤ 2 * (p + 1) := by omega
            have h2 : 2 * (p + 1) ≤ 2 * ((p + 1) * (h + 1)) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right (p + 1) (Nat.succ_pos h))
            exact le_trans h1 h2
        _ = 2 * ((p + 1) * (h + 1) * B') := by ring
        _ = 2 * transDegBound p h (ModPFormula.mod i l).depth := by
            rw [ModPFormula.depth_mod, hstep]

/-- Every subformula polynomial is Boolean ($P^2 - P \in \mathrm{InNSIdeal}$) at degree
$2 \cdot \mathrm{transDegBound}(p, h, \ell)$. -/
lemma inNSIdeal_formulaPoly_bool {p ℓ h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hsub_size : ∀ φ ∈ SubList, φ.size < N)
    (sz : ℕ) (ψ : ModPFormula p σ) (hsz : ψ.size ≤ sz) (hψ : ψ ∈ SubList) (hd : ψ.depth ≤ ℓ) :
    InNSIdeal F (levelsOfSubList (ℓ := ℓ) (h := h) (F.biUnion MvPolynomial.vars) SubList idxOf)
      (2 * transDegBound p h ℓ)
      ((formulaPoly (F.biUnion MvPolynomial.vars) idxOf ψ) ^ 2 -
        formulaPoly (F.biUnion MvPolynomial.vars) idxOf ψ) :=
  (inNSIdeal_formulaPoly_bool_depth F hF_bool SubList idxOf (@hsub_closed) hsub_size
    sz ψ hsz hψ hd).mono (Nat.mul_le_mul_left 2 (transDegBound_mono hd))

end FormulaEncoding

end Papers.arxiv_2301_10617
