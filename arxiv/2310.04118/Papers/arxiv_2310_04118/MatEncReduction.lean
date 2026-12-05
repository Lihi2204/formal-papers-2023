module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.FreeConnexMatlangUpper
public import Papers.arxiv_2310_04118.SumToCQ

import Mathlib.Tactic.Linarith

/-!
# Free-Connex Matrix Query Conditional Lower Bound (`theo:lower-bound-free-connex-matrix`)

Proves the conditional `CDoLin` lower bound for `conj-MATLANG` queries with guarded dimensions and
no repeated matrix symbols over any nontrivial commutative semiring with a zero-sum-free prime
subsemiring (`theo:lower-bound-free-connex-matrix`, `cor:lower-bound-free-connex-matrix`):

1. **Enumeration-suited encoding** (`esArity`, `esVoc`, `esEncBase`, `esEncExt`, `esLayout`):
   maps scalar input matrices to arity `0`, non-scalar vector input matrices to arity `1`,
   non-vector input matrices to arity `2`, and the head matrix symbol `mQ.head` to arity `2`.
2. **Covered domain-bound completion** (`cq_domIneq_completion`): appends covered inequalities
   `x ≤ constOf (σ x)` for every covered variable of the CQ `Q` from
   `prop_conj_matlang_noRepeat_to_cq`, yielding `Q'` that is binary, self-join-free,
   constant-disjoint, preserves both `IsFreeConnex` and `IsQHierarchical`, and satisfies
   `Q'.toFOQuery.evalHead db = Q.toFOQuery.evalHead (encBase.toDatabase (encBase.toMatInstance db))`
   on *every* arbitrary database `db`.
3. **Linear-time `URAM` database-to-matrix filter** (`dbToMatProg`): converts an arbitrary sparse
   `Database K (esVoc Sch mQ.head)` into the sparse `MatInstance K Sch` encoding of
   `encBase.toMatInstance db` in `O(db.size + 1)` time.
4. **`theo_lower_bound_free_connex_matrix`** and **`cor_lower_bound_free_connex_matrix`**.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Enumeration-Suited Schema Encoding and Layout -/

section EnumSuited

variable {M S : Type*} [DecidableEq M] [DecidableEq S]

/-- Enumeration-suited relation arity for a matrix schema `Sch` and fresh head symbol `H`:
`2` for `H`, `0` for scalar matrices, `1` for non-scalar vectors, `2` for general matrices. -/
@[expose] public def esArity (Sch : MatSchema M S) (H : M) (A : M) : ℕ :=
  if A = H then 2
  else if (Sch.typeOf A).1 = .one ∧ (Sch.typeOf A).2 = .one then 0
  else if (Sch.typeOf A).1 = .one ∨ (Sch.typeOf A).2 = .one then 1
  else 2

/-- Enumeration-suited relational vocabulary for `Sch` and head symbol `H`. -/
@[expose] public def esVoc (Sch : MatSchema M S) (H : M) : Vocab (esArity Sch H) S where
  rels := Sch.mats
  consts := Sch.sizes.image SizeSym.toConstSym
  one_mem := Finset.mem_image.mpr ⟨.one, Sch.one_mem, rfl⟩

/-- Base `SchemaEncoding` from `Sch` to `esVoc Sch H` (when `H ∉ Sch.mats`). -/
@[expose] public def esEncBase (Sch : MatSchema M S) {H : M} (hH : H ∉ Sch.mats) :
    SchemaEncoding Sch (esVoc Sch H) where
  relOf := id
  matOf := id
  constOf := SizeSym.toConstSym
  sizeOf := ConstSym.toSizeSym
  relOf_mem := fun h => h
  matOf_mem := fun h => h
  matOf_relOf := fun _ => rfl
  relOf_matOf := fun _ => rfl
  constOf_mem := fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩
  sizeOf_mem := fun h => by
    rcases Finset.mem_image.mp h with ⟨α, hα, rfl⟩; rwa [sizeToConst_leftInv]
  sizeOf_constOf := fun _ => sizeToConst_leftInv _
  constOf_sizeOf := fun _ => constToSize_leftInv _
  constOf_one := rfl
  sizeOf_one := rfl
  arity_le_two := fun {r} _ => by dsimp only [esArity]; split_ifs <;> omega
  unary_isVector := fun {r} hr h1 => by
    have hne : r ≠ H := fun heq => hH (heq ▸ hr)
    simp only [esArity, hne, ↓reduceIte] at h1
    by_cases hS : (Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one
    · simp only [hS.1, hS.2, and_self, ↓reduceIte] at h1; omega
    · simp only [hS, ↓reduceIte] at h1
      by_cases hV : (Sch.typeOf r).1 = .one ∨ (Sch.typeOf r).2 = .one
      · exact hV
      · simp only [hV, ↓reduceIte] at h1; omega
  nullary_isScalar := fun {r} hr h0 => by
    have hne : r ≠ H := fun heq => hH (heq ▸ hr)
    simp only [esArity, hne, ↓reduceIte] at h0
    by_cases hS : (Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one
    · exact Prod.ext hS.1 hS.2
    · simp only [hS, ↓reduceIte] at h0
      by_cases hV : (Sch.typeOf r).1 = .one ∨ (Sch.typeOf r).2 = .one
      · simp only [hV, ↓reduceIte] at h0; omega
      · simp only [hV, ↓reduceIte] at h0; omega

/-- Extended `SchemaEncoding` from `mQ.extSchema` to `(esVoc Sch mQ.head).extend mQ.head`. -/
@[expose] public def esEncExt {Sch : MatSchema M S} (mQ : SumMatlangQuery M S Sch) :
    SchemaEncoding mQ.extSchema ((esVoc Sch mQ.head).extend mQ.head) where
  relOf := id
  matOf := id
  constOf := SizeSym.toConstSym
  sizeOf := ConstSym.toSizeSym
  relOf_mem := fun h => h
  matOf_mem := fun h => h
  matOf_relOf := fun _ => rfl
  relOf_matOf := fun _ => rfl
  constOf_mem := fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩
  sizeOf_mem := fun h => by
    rcases Finset.mem_image.mp h with ⟨α, hα, rfl⟩; rwa [sizeToConst_leftInv]
  sizeOf_constOf := fun _ => sizeToConst_leftInv _
  constOf_sizeOf := fun _ => constToSize_leftInv _
  constOf_one := rfl
  sizeOf_one := rfl
  arity_le_two := fun {r} _ => by dsimp only [esArity]; split_ifs <;> omega
  unary_isVector := fun {r} _ h1 => by
    by_cases hE : r = mQ.head
    · simp only [esArity, hE, ↓reduceIte] at h1; omega
    · simp only [esArity, hE, ↓reduceIte] at h1
      by_cases hS : (Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one
      · simp only [hS.1, hS.2, and_self, ↓reduceIte] at h1; omega
      · simp only [hS, ↓reduceIte] at h1
        by_cases hV : (Sch.typeOf r).1 = .one ∨ (Sch.typeOf r).2 = .one
        · simp only [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, id, hE,
          ↓reduceIte]; exact hV
        · simp only [hV, ↓reduceIte] at h1; omega
  nullary_isScalar := fun {r} _ h0 => by
    by_cases hE : r = mQ.head
    · simp only [esArity, hE, ↓reduceIte] at h0; omega
    · simp only [esArity, hE, ↓reduceIte] at h0
      by_cases hS : (Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one
      · simp only [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, id, hE, ↓reduceIte]
        exact Prod.ext hS.1 hS.2
      · simp only [hS, ↓reduceIte] at h0
        by_cases hV : (Sch.typeOf r).1 = .one ∨ (Sch.typeOf r).2 = .one
        · simp only [hV, ↓reduceIte] at h0; omega
        · simp only [hV, ↓reduceIte] at h0; omega

public theorem esEncExt_isEnumSuited {Sch : MatSchema M S} (mQ : SumMatlangQuery M S Sch) :
    (esEncExt mQ).IsEnumerationSuited mQ (esEncBase Sch mQ.head_not_mem) where
  scalar_nullary A hA hsc := by
    have hne : A ≠ mQ.head := fun h => mQ.head_not_mem (h ▸ hA)
    have h1 : (Sch.typeOf A).1 = .one := congrArg Prod.fst hsc
    have h2 : (Sch.typeOf A).2 = .one := congrArg Prod.snd hsc
    change esArity Sch mQ.head A = 0
    simp only [esArity, hne, h1, h2, and_self, ↓reduceIte]
  vector_unary A hA hnsc hvec := by
    have hne : A ≠ mQ.head := fun h => mQ.head_not_mem (h ▸ hA)
    have hnsc' : ¬ ((Sch.typeOf A).1 = .one ∧ (Sch.typeOf A).2 = .one) :=
      fun h => hnsc (Prod.ext h.1 h.2)
    have hvec' : (Sch.typeOf A).1 = .one ∨ (Sch.typeOf A).2 = .one := hvec
    change esArity Sch mQ.head A = 1
    simp only [esArity, hne, hnsc', hvec', ↓reduceIte]
  head_binary := by dsimp only [esArity]; simp

/-- Enumeration-suited `VocLayout` whose relation and constant orderings mirror `LM`. -/
@[expose] public def esLayout {Sch : MatSchema M S} (LM : MatSchemaLayout Sch) (H : M) :
    VocLayout (esVoc Sch H) where
  rels := LM.mats
  rels_nodup := LM.mats_nodup
  rels_mem := LM.mats_mem
  consts := LM.sizes.map SizeSym.toConstSym
  consts_nodup := LM.sizes_nodup.map fun _ _ h => by
    have := congrArg ConstSym.toSizeSym h
    rwa [sizeToConst_leftInv, sizeToConst_leftInv] at this
  consts_mem c := by
    simp only [esVoc, List.mem_map, Finset.mem_image, LM.sizes_mem]

public theorem esArity_eq (Sch : MatSchema M S) (H A : M) :
    esArity Sch H A =
      if A = H then 2
      else if (Sch.typeOf A).1 = .one ∧ (Sch.typeOf A).2 = .one then 0
      else if (Sch.typeOf A).1 = .one ∨ (Sch.typeOf A).2 = .one then 1
      else 2 := rfl
public theorem esVoc_rels (Sch : MatSchema M S) (H : M) : (esVoc Sch H).rels = Sch.mats := rfl
public theorem esVoc_consts (Sch : MatSchema M S) (H : M) :
    (esVoc Sch H).consts = Sch.sizes.image SizeSym.toConstSym := rfl
public theorem esEncBase_relOf (Sch : MatSchema M S) {H : M} (hH : H ∉ Sch.mats) :
    (esEncBase Sch hH).relOf = id := rfl
public theorem esEncBase_matOf (Sch : MatSchema M S) {H : M} (hH : H ∉ Sch.mats) :
    (esEncBase Sch hH).matOf = id := rfl
public theorem esEncBase_constOf (Sch : MatSchema M S) {H : M} (hH : H ∉ Sch.mats) :
    (esEncBase Sch hH).constOf = SizeSym.toConstSym := rfl
public theorem esEncBase_sizeOf (Sch : MatSchema M S) {H : M} (hH : H ∉ Sch.mats) :
    (esEncBase Sch hH).sizeOf = ConstSym.toSizeSym := rfl
public theorem esEncExt_relOf {Sch : MatSchema M S} (mQ : SumMatlangQuery M S Sch) :
    (esEncExt mQ).relOf = id := rfl
public theorem esEncExt_matOf {Sch : MatSchema M S} (mQ : SumMatlangQuery M S Sch) :
    (esEncExt mQ).matOf = id := rfl
public theorem esLayout_rels {Sch : MatSchema M S} (LM : MatSchemaLayout Sch) (H : M) :
    (esLayout LM H).rels = LM.mats := rfl
public theorem esLayout_consts {Sch : MatSchema M S} (LM : MatSchemaLayout Sch) (H : M) :
    (esLayout LM H).consts = LM.sizes.map SizeSym.toConstSym := rfl

end EnumSuited

/-! ## 2. Covered Domain-Bound Completion `Q'` -/

section DomIneqs

variable {M S : Type*} [DecidableEq M] [DecidableEq S]

private theorem exList_eval_congr_db {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (vs : List Var) (db₁ db₂ : Database K Voc) (φ₁ φ₂ : FOFormula arity C)
    (hfv : φ₁.freeVars = φ₂.freeVars)
    (h : ∀ ν, φ₁.eval db₁ ν = φ₂.eval db₂ ν) :
    ∀ ν, (FOFormula.exList vs φ₁).eval db₁ ν = (FOFormula.exList vs φ₂).eval db₂ ν := by
  induction vs with
  | nil => exact h
  | cons v rest ih =>
    intro ν
    simp only [FOFormula.exList_cons,
      FOFormula.eval_ex]
    have hfv' : (FOFormula.exList rest φ₁).freeVars = (FOFormula.exList rest φ₂).freeVars := by
      rw [FOFormula.exList_freeVars, FOFormula.exList_freeVars, hfv]
    have hfun : (fun a => (FOFormula.exList rest φ₁).eval db₁ (Function.update ν v a)) =
        (fun a => (FOFormula.exList rest φ₂).eval db₂ (Function.update ν v a)) :=
      funext fun a => ih (Function.update ν v a)
    rw [hfv', hfun, ih ν]

private theorem wellTypedFormula_exList_extract' {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Sch : MatSchema M S} {Voc : Vocab arity C}
    {enc : SchemaEncoding Sch Voc} (vs : List Var) {φ : FOFormula arity C} {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc (FOFormula.exList vs φ) τ) :
    ∃ σ, WellTypedFormula enc φ σ := by
  induction vs generalizing τ with
  | nil => exact ⟨τ, hwt⟩
  | cons _ rest ih =>
    cases hwt with
    | ex hbody _ => exact ih hbody

private theorem wellTypedAtoms_of_atomsFormula' {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Sch : MatSchema M S} {Voc : Vocab arity C}
    {enc : SchemaEncoding Sch Voc} {as : List (CQAtom arity C)} (hne : as ≠ [])
    {σ : Var → SizeSym S} (hwt : WellTypedFormula enc (CQ.atomsFormula as) σ) :
    ∀ a ∈ as, WellTypedFormula enc a.toFormula σ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro b hb; rw [List.mem_singleton.mp hb]; exact hwt
    | cons b bs =>
      cases hwt with
      | and ha hrest =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcr
        · exact ha
        · exact ih (List.cons_ne_nil _ _) hrest c hcr

private theorem atomsFormula_eval_eq_prod {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (as : List (CQAtom arity C)) (hne : as ≠ []) (db : Database K Voc) (ν : Var → ℕ+) :
    (CQ.atomsFormula as).eval db ν = (as.map fun a => a.toFormula.eval db ν).prod := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [CQ.atomsFormula_cons_cons, FOFormula.eval_and, ih (List.cons_ne_nil _ _)]
      simp only [List.map_cons, List.prod_cons]

/-- Given `mQ` and the CQ `Q` from `prop_conj_matlang_noRepeat_to_cq` over `esVoc Sch mQ.head`,
construct `Q'` by appending covered domain inequalities `x ≤ constOf (σ x)` for every covered
variable occurrence. Then `Q'` is binary, self-join-free, constant-disjoint, preserves
`IsFreeConnex` and `IsQHierarchical`, and satisfies `Q'.evalHead db = Q.evalHead (Rel(Mat(db)))`
on every arbitrary database `db`. -/
private theorem cq_domIneq_completion_full {Sch : MatSchema M S} (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat) :
    ∃ (Q Q' : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (hHq : Q.head = mQ.head)
      (hHq' : Q'.head = Q.head) (τ : Var → SizeSym S),
      Q.IsBinary ∧
      WellTypedQuery (Q := Q.toFOQuery)
        ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
        (esEncBase Sch mQ.head_not_mem)
        (SchemaEncoding.castVoc_hres _ ⟨rfl, rfl, rfl, rfl⟩) τ ∧
      Q'.IsBinary ∧ Q'.IsSelfJoinFree ∧ Q'.IsConstantDisjoint ∧
      (Q'.IsFreeConnex ↔ Q.IsFreeConnex) ∧
      (Q'.IsQHierarchical ↔ Q.IsQHierarchical) ∧
      (Q'.IsCoveredQHierarchical ↔ Q.IsCoveredQHierarchical) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.toFOQuery.SimulatesMat K mQ
          ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
          (esEncBase Sch mQ.head_not_mem)) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K (esVoc Sch mQ.head))
        (d : Fin (esArity Sch mQ.head Q'.head) → ℕ+),
        Q'.toFOQuery.evalHead db d =
          Q.toFOQuery.evalHead ((esEncBase Sch mQ.head_not_mem).toDatabase
            ((esEncBase Sch mQ.head_not_mem).toMatInstance db))
            (cast (by simp [CQ.toFOQuery, hHq']) d)) := by
  classical
  let encBase := esEncBase Sch mQ.head_not_mem
  let encExt := esEncExt mQ
  have hH : mQ.head ∉ (esVoc Sch mQ.head).rels := mQ.head_not_mem
  rcases prop_conj_matlang_noRepeat_to_cq mQ hconj hguard hnr hH encExt encBase
      ⟨rfl, rfl, rfl, rfl⟩ rfl (esEncExt_isEnumSuited mQ) with
    ⟨Q, hHq, τ, hbin, hsjf, hwtQ, hcov1, huncov, hsim⟩
  obtain ⟨σ, hwtBody⟩ := wellTypedFormula_exList_extract' Q.boundVars hwtQ.body_wt
  have hwtAtoms := wellTypedAtoms_of_atomsFormula' Q.atoms_nonempty hwtBody
  -- For each relational atom `R(args)` of `Q`, emit `args j ≤ constOf (σ (args j))`
  let domIneqs : CQAtom (esArity Sch mQ.head) S → List (CQAtom (esArity Sch mQ.head) S) :=
    fun a => match a with
      | .rel r args =>
        (List.finRange (esArity Sch mQ.head r)).map fun j =>
          CQAtom.le (args j) (encBase.constOf (σ (args j)))
      | .le _ _ => []
  let extraAtoms := Q.atoms.flatMap domIneqs
  -- Properties of every added inequality atom
  have hextra_prop : ∀ a ∈ extraAtoms,
      ∃ (r : M) (args : Fin (esArity Sch mQ.head r) → Var) (j : Fin (esArity Sch mQ.head r)),
        CQAtom.rel r args ∈ Q.atoms ∧
        a = CQAtom.le (args j) (encBase.constOf (σ (args j))) ∧
        σ (args j) ∈ Sch.sizes ∧ σ (args j) ≠ .one := by
    intro a ha
    rcases List.mem_flatMap.mp ha with ⟨b, hb, hab⟩
    cases b with
    | le _ _ => simp [domIneqs] at hab
    | rel r args =>
      rcases List.mem_map.mp hab with ⟨j, _, rfl⟩
      have hr : r ∈ Sch.mats := Q.atoms_overVoc _ hb
      have hneH : r ≠ mQ.head := fun h => mQ.head_not_mem (h ▸ hr)
      have hjlt := j.isLt
      cases hwtAtoms _ hb with
      | rel0 _ h0 _ _ _ => omega
      | rel1 _ h1 _ α _ hty h0 =>
        dsimp only [encBase, esEncBase, id] at hty
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hns : ¬ ((Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one) := by
          simp only [esArity, hneH, ↓reduceIte] at h1
          intro hS; simp only [hS.1, hS.2, and_self, ↓reduceIte] at h1; omega
        have hα_ne : α ≠ .one := by
          intro hα1; apply hns
          rcases hty with h | h <;> rw [h, hα1] <;> exact ⟨rfl, rfl⟩
        have hα_mem : α ∈ Sch.sizes := by
          have htm := Sch.type_mem r hr
          rcases hty with h | h
          · rw [h] at htm; exact htm.1
          · rw [h] at htm; exact htm.2
        refine ⟨r, args, j, hb, rfl, ?_, ?_⟩
        · rw [hj0, h0]; exact hα_mem
        · rw [hj0, h0]; exact hα_ne
      | rel2 _ h2 _ _ h0 h1 =>
        dsimp only [encBase, esEncBase, id] at h0 h1
        have htm := Sch.type_mem r hr
        have hnv : ¬ ((Sch.typeOf r).1 = .one ∨ (Sch.typeOf r).2 = .one) := by
          simp only [esArity, hneH, ↓reduceIte] at h2
          intro hV
          by_cases hS : (Sch.typeOf r).1 = .one ∧ (Sch.typeOf r).2 = .one
          · simp only [hS.1, hS.2, and_self, ↓reduceIte] at h2; omega
          · simp only [hS, hV, ↓reduceIte] at h2; omega
        have hne1 : (Sch.typeOf r).1 ≠ .one := fun h => hnv (Or.inl h)
        have hne2 : (Sch.typeOf r).2 ≠ .one := fun h => hnv (Or.inr h)
        have hj2 : j.val < 2 := h2 ▸ j.isLt
        refine ⟨r, args, j, hb, rfl, ?_, ?_⟩
        · by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, by rw [h2]; decide⟩ := Fin.ext hj
            rw [hj0, h0]; exact htm.1
          · have hj1 : j = ⟨1, by rw [h2]; decide⟩ := Fin.ext (by change j.val = 1; omega)
            rw [hj1, h1]; exact htm.2
        · by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, by rw [h2]; decide⟩ := Fin.ext hj
            rw [hj0, h0]; exact hne1
          · have hj1 : j = ⟨1, by rw [h2]; decide⟩ := Fin.ext (by change j.val = 1; omega)
            rw [hj1, h1]; exact hne2
  have hQ'_ne : Q.atoms ++ extraAtoms ≠ [] := List.append_ne_nil_of_left_ne_nil Q.atoms_nonempty _
  have hQ'_over : ∀ a ∈ Q.atoms ++ extraAtoms, a.OverVoc (esVoc Sch mQ.head) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact Q.atoms_overVoc a h
    · rcases hextra_prop a h with ⟨_, _, _, _, rfl, hsz, _⟩
      exact encBase.constOf_mem hsz
  have hQ'_vars_eq : atomsVars (Q.atoms ++ extraAtoms) = atomsVars Q.atoms := by
    ext v; simp only [mem_atomsVars_iff]
    constructor
    · rintro ⟨a, ha, hva⟩
      rcases List.mem_append.mp ha with h | h
      · exact ⟨a, h, hva⟩
      · rcases hextra_prop a h with ⟨r, args, j, hrel, rfl, _, _⟩
        have hv_eq : v = args j := Finset.mem_singleton.mp hva
        exact ⟨.rel r args, hrel, hv_eq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    · rintro ⟨a, ha, hva⟩
      exact ⟨a, List.mem_append_left _ ha, hva⟩
  let Q' : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head) :=
    { head := Q.head
      head_not_mem := Q.head_not_mem
      headVars := Q.headVars
      boundVars := Q.boundVars
      atoms := Q.atoms ++ extraAtoms
      atoms_nonempty := hQ'_ne
      atoms_overVoc := hQ'_over
      headVars_eq_free := by
        change Finset.univ.image Q.headVars =
          atomsVars (Q.atoms ++ extraAtoms) \ Q.boundVars.toFinset
        rw [hQ'_vars_eq]
        exact Q.headVars_eq_free }
  have hQ'_fv_eq : Q'.freeVars = Q.freeVars := rfl
  have hQ'_cov_iff : ∀ x, Q'.IsCoveredVar x ↔ Q.IsCoveredVar x := fun x => by
    constructor
    · rintro ⟨a, ha, hrel, hxa⟩
      rcases List.mem_append.mp ha with h | h
      · exact ⟨a, h, hrel, hxa⟩
      · rcases hextra_prop a h with ⟨_, _, _, _, rfl, _, _⟩
        simp [CQAtom.isRel_eq] at hrel
    · rintro ⟨a, ha, hrel, hxa⟩
      exact ⟨a, List.mem_append_left _ ha, hrel, hxa⟩
  have hQ'_relSyms : Q'.relSymbols = Q.relSymbols := by
    dsimp only [CQ.relSymbols_eq, Q']
    rw [List.filterMap_append]
    refine (congrArg (List.filterMap _ Q.atoms ++ ·) ?_).trans (List.append_nil _)
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    rcases hextra_prop a ha with ⟨_, _, _, _, rfl, _, _⟩
    rfl
  have hQ'_sjf : Q'.IsSelfJoinFree := by
    dsimp only [CQ.IsSelfJoinFree_eq]; rw [hQ'_relSyms]; exact hsjf
  have hQ'_cd : Q'.IsConstantDisjoint := by
    refine ⟨?_, ?_⟩
    · intro x c hxc hcov
      have hcovQ := (hQ'_cov_iff x).mp hcov
      rcases List.mem_append.mp hxc with h | h
      · intro hc1; subst hc1; exact hcov1 x h hcovQ
      · rcases hextra_prop _ h with ⟨_, _, _, _, heq, _, hne1⟩
        cases heq
        intro hc1
        have := congrArg ConstSym.toSizeSym hc1
        dsimp only [encBase, esEncBase] at this
        rw [sizeToConst_leftInv] at this
        exact hne1 this
    · intro x c y d hxc hcovx hyd hncovy hcd
      have hcovQ := (hQ'_cov_iff x).mp hcovx
      have hncovQ : ¬ Q.IsCoveredVar y := fun h => hncovy ((hQ'_cov_iff y).mpr h)
      have hc_ne1 : c ≠ .one := by
        rcases List.mem_append.mp hxc with h | h
        · intro hc1; subst hc1; exact hcov1 x h hcovQ
        · rcases hextra_prop _ h with ⟨_, _, _, _, heq, _, hne1⟩
          cases heq
          intro hc1
          have := congrArg ConstSym.toSizeSym hc1
          dsimp only [encBase, esEncBase] at this
          rw [sizeToConst_leftInv] at this
          exact hne1 this
      have hydQ : CQAtom.le y d ∈ Q.atoms := by
        rcases List.mem_append.mp hyd with h | h
        · exact h
        · rcases hextra_prop _ h with ⟨r, args, j, hrel, heq, _, _⟩
          cases heq
          exact absurd ⟨.rel r args, hrel, rfl, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
            hncovQ
      exact huncov y d hydQ hncovQ (hcd ▸ hc_ne1)
  -- Same relational part → identical `IsFreeConnex` and `IsQHierarchical`
  have hrel_filter : Q'.atoms.filter CQAtom.isRel = Q.atoms.filter CQAtom.isRel := by
    dsimp only [Q']; rw [List.filter_append]
    have hnil : extraAtoms.filter CQAtom.isRel = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rcases hextra_prop a ha with ⟨_, _, _, _, rfl, _, _⟩
      simp [CQAtom.isRel_eq]
    rw [hnil, List.append_nil]
  have hfc_iff : Q'.IsFreeConnex ↔ Q.IsFreeConnex := by
    by_cases hrel_ne : Q.atoms.filter CQAtom.isRel = []
    · have hex_nil : extraAtoms = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha
        rcases hextra_prop a ha with ⟨r, args, _, hrel, _, _, _⟩
        have hmem : CQAtom.rel r args ∈ Q.atoms.filter CQAtom.isRel :=
          List.mem_filter.mpr ⟨hrel, rfl⟩
        rw [hrel_ne] at hmem; exact List.not_mem_nil hmem
      have hQ'_eq : Q' = Q := by
        cases Q; dsimp only [Q']; congr 1; rw [hex_nil, List.append_nil]
      rw [hQ'_eq]
    · have hlift_iff : ∀ (Q0 : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (nR : ℕ),
          (Q0.liftSplitHead nR 0).IsFreeConnex ↔ Q0.IsFreeConnex := by
        intro Q0 nR
        refine ⟨fun h => ?_, fun h => Q0.liftSplitHead_isFreeConnex nR 0 h⟩
        have hlen : (Q0.liftSplitHead nR 0).atoms.length = Q0.atoms.length := List.length_map ..
        let e : Fin (Q0.liftSplitHead nR 0).atoms.length ≃ Fin Q0.atoms.length := finCongr hlen
        let e1 : Fin ((Q0.liftSplitHead nR 0).atoms.length + 1) ≃ Fin (Q0.atoms.length + 1) :=
          finCongr (by omega)
        have hbags : ∀ i : Fin (Q0.liftSplitHead nR 0).atoms.length,
            ((Q0.liftSplitHead nR 0).atoms[i]).vars = (Q0.atoms[e i]).vars := fun i => by
          have hlt : i.val < Q0.atoms.length := hlen ▸ i.isLt
          have hget : (Q0.liftSplitHead nR 0).atoms[i] =
              (Q0.atoms[i.val]'hlt).liftSplitHead nR 0 := List.getElem_map ..
          have he_val : (e i).val = i.val := rfl
          rw [hget]
          change ((Q0.atoms[i.val]'hlt).liftSplitHead nR 0).vars = (Q0.atoms[(e i).val]).vars
          simp only [he_val]
          cases Q0.atoms[i.val]'hlt <;> rfl
        have hhe : ∀ i : Fin ((Q0.liftSplitHead nR 0).atoms.length + 1),
            (Q0.liftSplitHead nR 0).headExtBags i = Q0.headExtBags (e1 i) := fun i => by
          have he1_val : (e1 i).val = i.val := rfl
          dsimp only [CQ.headExtBags_eq, Fin.snoc, cast_eq]
          split_ifs with h1 h2 h2
          · exact hbags ⟨i.val, h1⟩
          · exfalso; omega
          · exfalso; omega
          · rfl
        rcases h with ⟨⟨T, hT⟩, ⟨T', hT'⟩⟩
        refine ⟨⟨T.map e.toEmbedding, ?_⟩, ⟨T'.map e1.toEmbedding, ?_⟩⟩
        · rw [← isJoinTreeOn_iff_cq]
          have h := (isJoinTreeOn_iff_cq.mpr hT).mapEquiv e
          convert h using 1; funext j; exact (hbags (e.symm j)).symm.trans (by simp)
        · rw [← isJoinTreeOn_iff_cq]
          have h := (isJoinTreeOn_iff_cq.mpr hT').mapEquiv e1
          convert h using 1; funext j; exact (hhe (e1.symm j)).symm.trans (by simp)
      let relAtoms := Q.atoms.filter CQAtom.isRel
      let fvRel : Finset Var := Q.freeVars.filter Q.IsCoveredVar
      let nR : ℕ := fvRel.card
      let relAtomsL := relAtoms.map (CQAtom.liftSplitHead nR 0)
      have hrelL_ne : relAtomsL ≠ [] := by simp [relAtomsL, relAtoms, hrel_ne]
      have hvars_rel : ∀ v, v ∈ atomsVars relAtomsL ↔ ∃ a ∈ relAtoms, v ∈ a.vars := by
        intro v; rw [mem_atomsVars_iff]
        constructor
        · rintro ⟨a, ha, hva⟩
          rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
          refine ⟨b, hb, ?_⟩; cases b <;> exact hva
        · rintro ⟨b, hb, hvb⟩
          refine ⟨b.liftSplitHead nR 0, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
          cases b <;> exact hvb
      let bodyV := atomsVars relAtomsL
      have hfv_sub : fvRel ⊆ bodyV := fun x hx => by
        rcases (Finset.mem_filter.mp hx).2 with ⟨a, ha, hrel, hxa⟩
        exact (hvars_rel x).mpr ⟨a, List.mem_filter.mpr ⟨ha, hrel⟩, hxa⟩
      let headV : Fin nR → Var := fun i => (fvRel.equivFin.symm i).1
      let bvs : List Var := (bodyV \ fvRel).toList
      have himg_headV : Finset.univ.image headV = fvRel := by
        ext z; rw [Finset.mem_image]
        exact ⟨fun ⟨i, _, hi⟩ => hi ▸ (fvRel.equivFin.symm i).2,
          fun hz => ⟨fvRel.equivFin ⟨z, hz⟩, Finset.mem_univ _, by simp [headV]⟩⟩
      let Qrel : CQ (splitHeadArity (esArity Sch mQ.head) nR 0) S
          ((esVoc Sch mQ.head).liftSplitHead nR 0) :=
        { head := .relHead
          head_not_mem := by simp [Vocab.liftSplitHead_rels]
          headVars := headV
          boundVars := bvs
          atoms := relAtomsL
          atoms_nonempty := hrelL_ne
          atoms_overVoc := fun a ha => by
            rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
            have hbQ := Q.atoms_overVoc b (List.mem_filter.mp hb).1
            cases b with
            | rel r args => exact Finset.mem_image.mpr ⟨r, hbQ, rfl⟩
            | le x c => exact hbQ
          headVars_eq_free := by
            change Finset.univ.image headV = bodyV \ bvs.toFinset
            rw [himg_headV]
            ext z
            simp only [Finset.mem_sdiff, bvs, List.mem_toFinset, Finset.mem_toList]
            exact ⟨fun hz => ⟨hfv_sub hz, fun h => h.2 hz⟩,
              fun ⟨hzb, hnot⟩ => by by_contra h; exact hnot ⟨hzb, h⟩⟩ }
      have hQrel_fv : Qrel.freeVars = fvRel := himg_headV
      have hcov_lift : ∀ (Q0 : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (x : Var),
          (Q0.liftSplitHead nR 0).IsCoveredVar x ↔ Q0.IsCoveredVar x := fun Q0 x => by
        constructor
        · rintro ⟨a, ha, hrel, hxa⟩
          rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
          cases b with
          | rel r args => exact ⟨.rel r args, hb, rfl, hxa⟩
          | le _ _ => simp [CQAtom.liftSplitHead_le,
            CQAtom.isRel_eq] at hrel
        · rintro ⟨a, ha, hrel, hxa⟩
          cases a with
          | rel r args =>
            exact ⟨(CQAtom.rel r args).liftSplitHead nR 0, List.mem_map.mpr ⟨_, ha, rfl⟩, rfl, hxa⟩
          | le _ _ => simp [CQAtom.isRel_eq] at hrel
      have hfilt_lift : ∀ (Q0 : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)),
          (Q0.liftSplitHead nR 0).atoms.filter CQAtom.isRel =
            (Q0.atoms.filter CQAtom.isRel).map (CQAtom.liftSplitHead nR 0) := fun Q0 => by
        change (Q0.atoms.map (CQAtom.liftSplitHead nR 0)).filter CQAtom.isRel = _
        rw [List.filter_map]
        exact congrArg (List.map (CQAtom.liftSplitHead nR 0))
          (congrArg (fun p => Q0.atoms.filter p) (funext fun a => by cases a <;> rfl))
      have hpartQ : IsRelPart (Q.liftSplitHead nR 0) Qrel :=
        ⟨by rw [hfilt_lift], fun x => by
          rw [hQrel_fv]; simp only [fvRel, Finset.mem_filter, hcov_lift]; exact Iff.rfl⟩
      have hpartQ' : IsRelPart (Q'.liftSplitHead nR 0) Qrel :=
        ⟨by rw [hfilt_lift, hrel_filter], fun x => by
          rw [hQrel_fv]
          simp only [fvRel, Finset.mem_filter, hcov_lift, hQ'_cov_iff]; exact Iff.rfl⟩
      exact (hlift_iff Q' nR).symm.trans <|
        (prop_free_connex_equivalence _ Qrel hpartQ').trans <|
          (prop_free_connex_equivalence _ Qrel hpartQ).symm.trans (hlift_iff Q nR)
  have hqh_both : (Q'.IsQHierarchical ↔ Q.IsQHierarchical) ∧
      (Q'.IsCoveredQHierarchical ↔ Q.IsCoveredQHierarchical) := by
    let idxEmb : Fin Q.atoms.length ↪ Fin Q'.atoms.length :=
      ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp [Q'])⟩,
       fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hidx : ∀ x, Q'.relAtomIndices x = (Q.relAtomIndices x).map idxEmb := by
      intro x; ext i
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        idxEmb]
      constructor
      · intro ⟨hrel, hxi⟩
        have hi_lt : i.val < Q.atoms.length := by
          by_contra hge; push Not at hge
          have hmem : Q'.atoms[i] ∈ extraAtoms := by
            have hget : Q'.atoms[i] = extraAtoms[i.val - Q.atoms.length]'(by
              have := i.isLt; simp [Q'] at this; omega) := by
              dsimp only [Q']; exact List.getElem_append_right hge
            rw [hget]; exact List.getElem_mem _
          rcases hextra_prop _ hmem with ⟨_, _, _, _, heq, _, _⟩
          rw [heq] at hrel; simp [CQAtom.isRel_eq] at hrel
        refine ⟨⟨i.val, hi_lt⟩, ?_, Fin.ext rfl⟩
        have hget : Q'.atoms[i] = Q.atoms[i.val]'hi_lt := by
          dsimp only [Q']; exact List.getElem_append_left hi_lt
        rw [hget] at hrel hxi; exact ⟨hrel, hxi⟩
      · rintro ⟨j, ⟨hrel, hxj⟩, rfl⟩
        have hget : Q'.atoms[j.val]'(Nat.lt_of_lt_of_le j.isLt (by simp [Q'])) = Q.atoms[j] := by
          dsimp only [Q']; exact List.getElem_append_left j.isLt
        refine ⟨?_, ?_⟩
        · change (Q'.atoms[j.val]'(Nat.lt_of_lt_of_le j.isLt (by simp [Q']))).isRel = true
          rw [hget]; exact hrel
        · change x ∈ (Q'.atoms[j.val]'(Nat.lt_of_lt_of_le j.isLt (by simp [Q']))).vars
          rw [hget]; exact hxj
    have hsub_iff : ∀ x y, Q'.relAtomIndices x ⊆ Q'.relAtomIndices y ↔
        Q.relAtomIndices x ⊆ Q.relAtomIndices y := fun x y => by
      rw [hidx x, hidx y, Finset.map_subset_map]
    have hssub_iff : ∀ x y, Q'.relAtomIndices x ⊂ Q'.relAtomIndices y ↔
        Q.relAtomIndices x ⊂ Q.relAtomIndices y := fun x y => by
      rw [hidx x, hidx y, Finset.map_ssubset_map]
    have hdisj_iff : ∀ x y, Disjoint (Q'.relAtomIndices x) (Q'.relAtomIndices y) ↔
        Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y) := fun x y => by
      rw [hidx x, hidx y, Finset.disjoint_map]
    have hne_iff : ∀ x, (Q'.relAtomIndices x).Nonempty ↔ (Q.relAtomIndices x).Nonempty :=
      fun x => by rw [hidx x, Finset.map_nonempty]
    exact ⟨by simp only [CQ.IsQHierarchical_eq, hsub_iff, hssub_iff, hdisj_iff, hQ'_fv_eq],
      ⟨fun h => ⟨fun x y => by simp only [← hsub_iff, ← hdisj_iff]; exact h.1 x y,
        fun x y hx hne hss => by
          simp only [← hQ'_fv_eq, ← hne_iff, ← hssub_iff] at hx hne hss ⊢
          exact h.2 x y hx hne hss⟩,
       fun h => ⟨fun x y => by simp only [hsub_iff, hdisj_iff]; exact h.1 x y,
        fun x y hx hne hss => by
          simp only [hQ'_fv_eq, hne_iff, hssub_iff] at hx hne hss ⊢
          exact h.2 x y hx hne hss⟩⟩⟩
  -- Semantic equality on EVERY arbitrary database `db`
  have heval_eq : ∀ (K : Type) [CommSemiring K] (db : Database K (esVoc Sch mQ.head))
      (d : Fin (esArity Sch mQ.head Q'.head) → ℕ+),
      Q'.toFOQuery.evalHead db d =
        Q.toFOQuery.evalHead (encBase.toDatabase (encBase.toMatInstance db))
          (cast (by simp [CQ.toFOQuery_eq, Q']) d) := by
    intro K _ db d
    let db_c := encBase.toDatabase (encBase.toMatInstance db)
    have hcons : encBase.IsConsistent db_c := encBase.toDatabase_isConsistent _
    have hconst_eq : ∀ c hc, db_c.constVal c hc = db.constVal c hc := fun c hc => by
      simp only [db_c, SchemaEncoding.toDatabase_constVal,
        SchemaEncoding.toMatInstance_sizeVal,
        MatInstance.dim_eq]
      congr 1; exact encBase.constOf_sizeOf hc
    have h1 := FOQuery.evalHead_apply Q'.toFOQuery db d
    have h2 := FOQuery.evalHead_apply Q.toFOQuery db_c (cast (by simp [CQ.toFOQuery_eq, Q']) d)
    change Q'.toFOQuery.evalHead db d =
      Q.toFOQuery.evalHead db_c (cast (by simp [CQ.toFOQuery_eq, Q']) d)
    rw [h1, h2]
    dsimp only [CQ.toFOQuery_eq, Q', cast_eq]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    · apply exList_eval_congr_db Q.boundVars db db_c
      · rw [CQ.atomsFormula_freeVars hQ'_ne, CQ.atomsFormula_freeVars Q.atoms_nonempty]
        exact hQ'_vars_eq
      intro ν
      rw [atomsFormula_eval_eq_prod _ hQ'_ne db ν,
        atomsFormula_eval_eq_prod _ Q.atoms_nonempty db_c ν]
      by_cases hok : ∀ (r : M) (args : Fin (esArity Sch mQ.head r) → Var)
          (hrel : CQAtom.rel r args ∈ Q.atoms) (j : Fin (esArity Sch mQ.head r)),
          ν (args j) ≤ db.constVal (encBase.constOf (σ (args j)))
            (encBase.constOf_mem (by
              have hmem := hextra_prop (.le (args j) (encBase.constOf (σ (args j))))
                (List.mem_flatMap.mpr ⟨.rel r args, hrel,
                  List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩)
              rcases hmem with ⟨_, _, _, _, heq, hsz, _⟩
              rw [(CQAtom.le.inj heq).1]; exact hsz))
      · -- All covered variables are within bounds: extra atoms = 1 and `db` agrees with `db_c`
        rw [List.map_append, List.prod_append]
        have hextra_one : (extraAtoms.map fun a => a.toFormula.eval db ν).prod = 1 := by
          apply List.prod_eq_one
          intro x hx
          rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases hextra_prop a ha with ⟨r, args, j, hrel, rfl, hsz, _⟩
          have hc : encBase.constOf (σ (args j)) ∈ (esVoc Sch mQ.head).consts :=
            encBase.constOf_mem hsz
          simp only [CQAtom.toFormula_eq, FOFormula.eval_le,
            hc, ↓reduceDIte]
          have hle := hok r args hrel j
          simp [hle]
        rw [hextra_one, mul_one]
        congr 1
        refine List.map_congr_left fun a ha => ?_
        cases a with
        | le x c =>
          have hc : c ∈ (esVoc Sch mQ.head).consts := Q.atoms_overVoc _ ha
          simp only [CQAtom.toFormula_eq, FOFormula.eval_le,
            hc, ↓reduceDIte, hconst_eq]
        | rel r args =>
          have hr : r ∈ (esVoc Sch mQ.head).rels := Q.atoms_overVoc _ ha
          simp only [CQAtom.toFormula_eq, FOFormula.eval_rel,
            hr, ↓reduceDIte]
          rw [encBase.toDatabase_relVal_apply (encBase.toMatInstance db) hr]
          simp only [MatInstance.entry_eq, SchemaEncoding.toMatInstance_sizeVal,
            SchemaEncoding.toMatInstance_matVal,
            MatInstance.dim_eq]
          have hbounds :
              (encBase.tupleToCoords r (ν ∘ args)).1.val - 1 <
                (db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).1)
                  (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) : ℕ) ∧
              (encBase.tupleToCoords r (ν ∘ args)).2.val - 1 <
                (db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).2)
                  (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) : ℕ) := by
            cases hwtAtoms _ ha with
            | rel0 _ h0 _ _ hsc =>
              rw [encBase.tupleToCoords_zero h0]
              exact ⟨by simp [(db.constVal _ _).pos], by simp [(db.constVal _ _).pos]⟩
            | rel1 _ h1 _ α _ hty h0 =>
              rw [encBase.tupleToCoords_one h1]
              have hle := hok r args ha ⟨0, by omega⟩
              split_ifs with h2
              · have h1eq : (Sch.typeOf (encBase.matOf r)).1 = α := by
                  rcases hty with h | h
                  · rw [h]
                  · rw [h] at h2 ⊢; exact h2.symm
                refine ⟨?_, by simp [(db.constVal _ _).pos]⟩
                have hsub : db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).1)
                    (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) =
                    db.constVal (encBase.constOf (σ (args ⟨0, by omega⟩)))
                      (by
                        rw [h0, ← h1eq]
                        exact encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) := by
                  congr 1; exact congrArg encBase.constOf (h1eq.trans h0.symm)
                have hle' : (ν (args ⟨0, by omega⟩)).val ≤
                    (db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).1)
                      (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) : ℕ) := by
                  rw [hsub]; exact hle
                have := (ν (args ⟨0, by omega⟩)).pos; dsimp only [Function.comp_apply]; omega
              · have h2eq : (Sch.typeOf (encBase.matOf r)).2 = α := by
                  rcases hty with h | h
                  · rw [h] at h2; exact absurd rfl h2
                  · rw [h]
                refine ⟨by simp [(db.constVal _ _).pos], ?_⟩
                have hsub : db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).2)
                    (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) =
                    db.constVal (encBase.constOf (σ (args ⟨0, by omega⟩)))
                      (by
                        rw [h0, ← h2eq]
                        exact encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) := by
                  congr 1; exact congrArg encBase.constOf (h2eq.trans h0.symm)
                have hle' : (ν (args ⟨0, by omega⟩)).val ≤
                    (db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).2)
                      (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) : ℕ) := by
                  rw [hsub]; exact hle
                have := (ν (args ⟨0, by omega⟩)).pos; dsimp only [Function.comp_apply]; omega
            | rel2 _ h2 _ _ h0 h1 =>
              rw [encBase.tupleToCoords_two h2]
              have hle0 := hok r args ha ⟨0, by omega⟩
              have hle1 := hok r args ha ⟨1, by omega⟩
              have hle0' : (ν (args ⟨0, by omega⟩)).val ≤
                  (db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).1)
                    (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) : ℕ) := by
                have hsub : db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).1)
                    (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) =
                    db.constVal (encBase.constOf (σ (args ⟨0, by omega⟩)))
                      (by
                        rw [h0]
                        exact encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).1) := by
                  congr 1; exact congrArg encBase.constOf h0.symm
                rw [hsub]; exact hle0
              have hle1' : (ν (args ⟨1, by omega⟩)).val ≤
                  (db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).2)
                    (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) : ℕ) := by
                have hsub : db.constVal (encBase.constOf (Sch.typeOf (encBase.matOf r)).2)
                    (encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) =
                    db.constVal (encBase.constOf (σ (args ⟨1, by omega⟩)))
                      (by
                        rw [h1]
                        exact encBase.constOf_mem (Sch.type_mem _ (encBase.matOf_mem hr)).2) := by
                  congr 1; exact congrArg encBase.constOf h1.symm
                rw [hsub]; exact hle1
              have := (ν (args ⟨0, by omega⟩)).pos
              have := (ν (args ⟨1, by omega⟩)).pos
              dsimp only [Function.comp_apply]
              exact ⟨by omega, by omega⟩
          simp only [hbounds.1, hbounds.2, ↓reduceDIte, succPNat_pred]
          have hct : encBase.coordsToTuple r
              (encBase.tupleToCoords r (ν ∘ args)).1
              (encBase.tupleToCoords r (ν ∘ args)).2 = ν ∘ args := by
            cases hwtAtoms _ ha with
            | rel0 _ h0 _ _ _ =>
              funext j; exact absurd j.isLt (by omega)
            | rel1 _ h1 _ _ _ _ _ =>
              rw [encBase.tupleToCoords_one h1]
              funext j
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
              rw [hj0]
              simp only [SchemaEncoding.coordsToTuple_eq, h1, ↓reduceIte]
              split_ifs <;> rfl
            | rel2 _ h2 _ _ _ _ =>
              rw [encBase.tupleToCoords_two h2]
              funext j
              simp only [SchemaEncoding.coordsToTuple_eq, h2]
              by_cases hj : j.val = 0
              · simp only [hj, ↓reduceIte]
                exact congrArg (ν ∘ args) (Fin.ext (by change 0 = j.val; omega))
              · simp only [hj, ↓reduceIte]
                exact congrArg (ν ∘ args) (Fin.ext (by change 1 = j.val; have := j.isLt; omega))
          change db.relVal r hr (ν ∘ args) =
            db.relVal r hr (encBase.coordsToTuple r
              (encBase.tupleToCoords r (ν ∘ args)).1
              (encBase.tupleToCoords r (ν ∘ args)).2)
          rw [hct]
      · -- Some covered variable exceeds its bound: both sides are `0`
        push Not at hok
        rcases hok with ⟨r, args, hrel, j, hgt⟩
        have ha_ex : CQAtom.le (args j) (encBase.constOf (σ (args j))) ∈ extraAtoms :=
          List.mem_flatMap.mpr ⟨.rel r args, hrel, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩
        rcases hextra_prop _ ha_ex with ⟨_, _, _, _, heq, hsz, _⟩
        have hsz' : σ (args j) ∈ Sch.sizes := by rw [(CQAtom.le.inj heq).1]; exact hsz
        have hc : encBase.constOf (σ (args j)) ∈ (esVoc Sch mQ.head).consts :=
          encBase.constOf_mem hsz'
        have hlhs0 : ((Q.atoms ++ extraAtoms).map fun a => a.toFormula.eval db ν).prod = 0 := by
          apply List.prod_eq_zero
          refine List.mem_map.mpr ⟨.le (args j) (encBase.constOf (σ (args j))),
            List.mem_append_right _ ha_ex, ?_⟩
          simp only [CQAtom.toFormula_eq, FOFormula.eval_le,
            hc, ↓reduceDIte]
          have hnot : ¬ ν (args j) ≤ db.constVal (encBase.constOf (σ (args j))) hc :=
            not_le.mpr hgt
          simp [hnot]
        have hrhs0 : (Q.atoms.map fun a => a.toFormula.eval db_c ν).prod = 0 := by
          apply List.prod_eq_zero
          refine List.mem_map.mpr ⟨.rel r args, hrel, ?_⟩
          have hfv : args j ∈ (CQAtom.rel (C := S) r args).toFormula.freeVars := by
            simp only [CQAtom.toFormula_eq, FOFormula.freeVars_rel]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          have hgt_c : db_c.constVal (encBase.constOf (σ (args j))) hc < ν (args j) := by
            rwa [hconst_eq]
          exact (hwtAtoms _ hrel).eval_eq_zero_of_gt_type
            (by simp [CQAtom.toFormula_eq]) hcons hfv hgt_c
        rw [hlhs0, hrhs0]
  have hQ'_bin : Q'.IsBinary := by
    refine ⟨hbin.1, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with h | h
    · exact hbin.2 a h
    · rcases hextra_prop a h with ⟨_, _, _, _, rfl, _, _⟩
      trivial
  refine ⟨Q, Q', hHq, rfl, τ, hbin, hwtQ, hQ'_bin, hQ'_sjf, hQ'_cd,
    hfc_iff, hqh_both.1, hqh_both.2, hsim, heval_eq⟩

/-- Given `mQ` and the CQ `Q` from `prop_conj_matlang_noRepeat_to_cq` over `esVoc Sch mQ.head`,
construct `Q'` by appending covered domain inequalities `x ≤ constOf (σ x)` for every covered
variable occurrence. Then `Q'` is binary, self-join-free, constant-disjoint, preserves
`IsFreeConnex` and `IsQHierarchical`, and satisfies `Q'.evalHead db = Q.evalHead (Rel(Mat(db)))`
on every arbitrary database `db`. -/
public theorem cq_domIneq_completion {Sch : MatSchema M S} (mQ : SumMatlangQuery M S Sch)
    (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims) (hnr : mQ.NoRepeatMat) :
    ∃ (Q Q' : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (hHq : Q.head = mQ.head)
      (hHq' : Q'.head = Q.head) (τ : Var → SizeSym S),
      Q.IsBinary ∧
      WellTypedQuery (Q := Q.toFOQuery)
        ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
        (esEncBase Sch mQ.head_not_mem)
        (SchemaEncoding.castVoc_hres _ ⟨rfl, rfl, rfl, rfl⟩) τ ∧
      Q'.IsBinary ∧ Q'.IsSelfJoinFree ∧ Q'.IsConstantDisjoint ∧
      (Q'.IsFreeConnex ↔ Q.IsFreeConnex) ∧
      (Q'.IsQHierarchical ↔ Q.IsQHierarchical) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.toFOQuery.SimulatesMat K mQ
          ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
          (esEncBase Sch mQ.head_not_mem)) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K (esVoc Sch mQ.head))
        (d : Fin (esArity Sch mQ.head Q'.head) → ℕ+),
        Q'.toFOQuery.evalHead db d =
          Q.toFOQuery.evalHead ((esEncBase Sch mQ.head_not_mem).toDatabase
            ((esEncBase Sch mQ.head_not_mem).toMatInstance db))
            (cast (by simp [CQ.toFOQuery, hHq']) d)) := by
  rcases cq_domIneq_completion_full mQ hconj hguard hnr with
    ⟨Q, Q', hHq, hHq', τ, hbin, hwtQ, hQ'_bin, hQ'_sjf, hQ'_cd,
      hfc, hqh, _, hsim, heval⟩
  exact ⟨Q, Q', hHq, hHq', τ, hbin, hwtQ, hQ'_bin, hQ'_sjf, hQ'_cd, hfc, hqh, hsim, heval⟩

/-- Companion to `cq_domIneq_completion` also exposing `IsCoveredQHierarchical` preservation for
the q-hierarchical matrix-query lower bound (`theo:lower-bound-q-hierarchical-matrix`). -/
public theorem cq_domIneq_completion_coveredQH {Sch : MatSchema M S}
    (mQ : SumMatlangQuery M S Sch) (hconj : mQ.IsConj) (hguard : mQ.HasGuardedDims)
    (hnr : mQ.NoRepeatMat) :
    ∃ (Q Q' : CQ (esArity Sch mQ.head) S (esVoc Sch mQ.head)) (hHq : Q.head = mQ.head)
      (hHq' : Q'.head = Q.head) (τ : Var → SizeSym S),
      Q.IsBinary ∧
      WellTypedQuery (Q := Q.toFOQuery)
        ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
        (esEncBase Sch mQ.head_not_mem)
        (SchemaEncoding.castVoc_hres _ ⟨rfl, rfl, rfl, rfl⟩) τ ∧
      Q'.IsBinary ∧ Q'.IsSelfJoinFree ∧ Q'.IsConstantDisjoint ∧
      (Q'.IsCoveredQHierarchical ↔ Q.IsCoveredQHierarchical) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.toFOQuery.SimulatesMat K mQ
          ((esEncExt mQ).castVoc (congrArg (Vocab.extend (esVoc Sch mQ.head)) hHq.symm))
          (esEncBase Sch mQ.head_not_mem)) ∧
      (∀ (K : Type) [CommSemiring K] (db : Database K (esVoc Sch mQ.head))
        (d : Fin (esArity Sch mQ.head Q'.head) → ℕ+),
        Q'.toFOQuery.evalHead db d =
          Q.toFOQuery.evalHead ((esEncBase Sch mQ.head_not_mem).toDatabase
            ((esEncBase Sch mQ.head_not_mem).toMatInstance db))
            (cast (by simp [CQ.toFOQuery, hHq']) d)) := by
  rcases cq_domIneq_completion_full mQ hconj hguard hnr with
    ⟨Q, Q', hHq, hHq', τ, hbin, hwtQ, hQ'_bin, hQ'_sjf, hQ'_cd,
      _, _, hcovqh, hsim, heval⟩
  exact ⟨Q, Q', hHq, hHq', τ, hbin, hwtQ, hQ'_bin, hQ'_sjf, hQ'_cd, hcovqh, hsim, heval⟩

end DomIneqs

end

end Papers.arxiv_2310_04118
