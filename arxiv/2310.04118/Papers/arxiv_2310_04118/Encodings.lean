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

public import Papers.arxiv_2310_04118.FirstOrder
public import Papers.arxiv_2310_04118.Matlang

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Schema Encodings, Consistency, and Well-Typedness (`sections-fo-matlang.tex`)

This module formalizes the schema and instance encodings between matrices and relations,
well-typedness of `FO⁺` and `FO⁺_=` formulas and queries, and consistency preservation from
Section 3 of `arXiv:2310.04118`.

## Main definitions
- `SchemaEncoding`, `SchemaEncoding.toDatabase`, `SchemaEncoding.IsConsistent`,
  `SchemaEncoding.toMatInstance`, `SchemaEncoding.restrict`
- `WellTypedFormula`, `WellTypedEqFormula`, `WellTypedQuery`

## Main results
- `SchemaEncoding.toDatabase_isConsistent`, `SchemaEncoding.toMatInstance_toDatabase`,
  `SchemaEncoding.toDatabase_toMatInstance`, `SchemaEncoding.size_toDatabase` (`prop:encodings`)
- `WellTypedFormula.unique`, `WellTypedFormula.type_mem`,
  `WellTypedFormula.eval_eq_zero_of_gt_type`
- `prop_welltype_consistent` (`prop:welltype-consistent`)
-/

namespace Papers.arxiv_2310_04118

public section

/-- A bijective schema encoding between a matrix schema `Sch` and a binary relational vocabulary
`Voc`, representing both `Rel : Sch → Voc` and its inverse `Mat = Rel⁻¹ : Voc → Sch`
(`sections-fo-matlang.tex`). -/
public structure SchemaEncoding {M S R C : Type*} {arity : R → ℕ}
    [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
    (Sch : MatSchema M S) (Voc : Vocab arity C) where
  /-- Matrix symbol to relation symbol (`Rel`). -/
  relOf : M → R
  /-- Relation symbol to matrix symbol (`Mat = Rel⁻¹`). -/
  matOf : R → M
  /-- Size symbol to constant symbol (`Rel`). -/
  constOf : SizeSym S → ConstSym C
  /-- Constant symbol to size symbol (`Mat = Rel⁻¹`). -/
  sizeOf : ConstSym C → SizeSym S
  /-- `Rel` maps schema matrix symbols into vocabulary relation symbols. -/
  relOf_mem : ∀ {A}, A ∈ Sch.mats → relOf A ∈ Voc.rels
  /-- `Mat` maps vocabulary relation symbols into schema matrix symbols. -/
  matOf_mem : ∀ {r}, r ∈ Voc.rels → matOf r ∈ Sch.mats
  /-- `Mat ∘ Rel = id` on `Sch.mats`. -/
  matOf_relOf : ∀ {A}, A ∈ Sch.mats → matOf (relOf A) = A
  /-- `Rel ∘ Mat = id` on `Voc.rels`. -/
  relOf_matOf : ∀ {r}, r ∈ Voc.rels → relOf (matOf r) = r
  /-- `Rel` maps schema size symbols into vocabulary constant symbols. -/
  constOf_mem : ∀ {α}, α ∈ Sch.sizes → constOf α ∈ Voc.consts
  /-- `Mat` maps vocabulary constant symbols into schema size symbols. -/
  sizeOf_mem : ∀ {c}, c ∈ Voc.consts → sizeOf c ∈ Sch.sizes
  /-- `Mat ∘ Rel = id` on `Sch.sizes`. -/
  sizeOf_constOf : ∀ {α}, α ∈ Sch.sizes → sizeOf (constOf α) = α
  /-- `Rel ∘ Mat = id` on `Voc.consts`. -/
  constOf_sizeOf : ∀ {c}, c ∈ Voc.consts → constOf (sizeOf c) = c
  /-- `Rel(1) = 1`. -/
  constOf_one : constOf .one = .one
  /-- `Mat(1) = 1`. -/
  sizeOf_one : sizeOf .one = .one
  /-- Every encoded relation has arity at most 2. -/
  arity_le_two : ∀ {r}, r ∈ Voc.rels → arity r ≤ 2
  /-- Unary relations encode vectors. -/
  unary_isVector : ∀ {r}, r ∈ Voc.rels → arity r = 1 → (Sch.typeOf (matOf r)).IsVector
  /-- Nullary relations encode scalars. -/
  nullary_isScalar : ∀ {r}, r ∈ Voc.rels → arity r = 0 → (Sch.typeOf (matOf r)).IsScalar

namespace SchemaEncoding

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Convert a relation tuple `t : Fin (arity r) → ℕ+` into the corresponding 1-indexed matrix
coordinates `(i, j)` according to the matrix type `(α, β)` of `Mat(r)`. -/
@[expose] public def tupleToCoords (enc : SchemaEncoding Sch Voc) (r : R)
    (t : Fin (arity r) → ℕ+) : ℕ+ × ℕ+ :=
  if h0 : arity r = 0 then (1, 1)
  else if h1 : arity r = 1 then
    let v := t ⟨0, by omega⟩
    if (Sch.typeOf (enc.matOf r)).2 = .one then (v, 1) else (1, v)
  else if h2 : arity r = 2 then
    (t ⟨0, by omega⟩, t ⟨1, by omega⟩)
  else (1, 1)

public theorem tupleToCoords_zero (enc : SchemaEncoding Sch Voc) {r : R} (h0 : arity r = 0)
    (t : Fin (arity r) → ℕ+) : enc.tupleToCoords r t = (1, 1) := by
  simp [tupleToCoords, h0]

public theorem tupleToCoords_one (enc : SchemaEncoding Sch Voc) {r : R} (h1 : arity r = 1)
    (t : Fin (arity r) → ℕ+) :
    enc.tupleToCoords r t =
      if (Sch.typeOf (enc.matOf r)).2 = .one then (t ⟨0, by omega⟩, 1)
      else (1, t ⟨0, by omega⟩) := by
  simp [tupleToCoords, h1]

public theorem tupleToCoords_two (enc : SchemaEncoding Sch Voc) {r : R} (h2 : arity r = 2)
    (t : Fin (arity r) → ℕ+) :
    enc.tupleToCoords r t = (t ⟨0, by omega⟩, t ⟨1, by omega⟩) := by
  simp [tupleToCoords, h2]

/-- Convert 1-indexed matrix coordinates `(i, j)` into the corresponding relation tuple
`Fin (arity r) → ℕ+` according to the matrix type of `Mat(r)`. -/
@[expose] public def coordsToTuple (enc : SchemaEncoding Sch Voc) (r : R) (i j : ℕ+) :
    Fin (arity r) → ℕ+ :=
  fun k =>
    if arity r = 1 then
      if (Sch.typeOf (enc.matOf r)).2 = .one then i else j
    else if k.val = 0 then i else j

/-- A relation value `rel : (Fin (arity r) → ℕ+) →₀ K` is consistent with dimensions `m × n`
under `enc` if every nonzero tuple lies inside the encoded coordinates of `m × n`
(`sections-fo-matlang.tex`). -/
@[expose] public def RelConsistentWith {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (r : R) (m n : ℕ+) (rel : (Fin (arity r) → ℕ+) →₀ K) : Prop :=
  ∀ t : Fin (arity r) → ℕ+, rel t ≠ 0 →
    (enc.tupleToCoords r t).1 ≤ m ∧ (enc.tupleToCoords r t).2 ≤ n

/-- A database `db` over `Voc` is *consistent with* `enc` (`Mat`) if every relation `r^db` is
consistent with the dimensions `(Mat(r).1)^db × (Mat(r).2)^db`. -/
@[expose] public def IsConsistent {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (db : Database K Voc) : Prop :=
  ∀ (r : R) (hr : r ∈ Voc.rels),
    enc.RelConsistentWith r
      (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
        (enc.constOf_mem (Sch.type_mem (enc.matOf r) (enc.matOf_mem hr)).1))
      (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
        (enc.constOf_mem (Sch.type_mem (enc.matOf r) (enc.matOf_mem hr)).2))
      (db.relVal r hr)

private theorem pnat_le_of_pred_lt {a b : ℕ+} (h : a.val - 1 < b.val) : a ≤ b := by
  have ha := a.pos
  change a.val ≤ b.val
  omega

private theorem pnat_pred_lt_of_le {a b : ℕ+} (h : a ≤ b) : a.val - 1 < b.val := by
  have ha := a.pos
  have hle : a.val ≤ b.val := h
  omega

/-- Relational encoding `Rel(I)` of a matrix instance `I` over `Sch`. -/
@[expose] public noncomputable def toDatabase {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) : Database K Voc where
  constVal c hc := I.dim (enc.sizeOf c) (enc.sizeOf_mem hc)
  constVal_one := by
    change I.sizeVal (enc.sizeOf .one) (enc.sizeOf_mem Voc.one_mem) = 1
    have h1 := enc.sizeOf_one
    have : I.sizeVal (enc.sizeOf .one) (enc.sizeOf_mem Voc.one_mem) =
        I.sizeVal .one Sch.one_mem := by congr 1
    rw [this, I.sizeVal_one]
  relVal r hr := by
    classical
    let A := enc.matOf r
    let hA := enc.matOf_mem hr
    let m := I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1
    let n := I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2
    let dom := (Finset.univ : Finset (Fin (max m n))).image (fun k => succPNat k.val)
    exact Finsupp.onFinset (Fintype.piFinset fun _ : Fin (arity r) => dom)
      (fun t => let p := enc.tupleToCoords r t; I.entry A hA p.1 p.2)
      (by
        intro t ht
        refine Fintype.mem_piFinset.mpr fun k => Finset.mem_image.mpr ?_
        have har := enc.arity_le_two hr
        have hbounds : (enc.tupleToCoords r t).1 ≤ m ∧ (enc.tupleToCoords r t).2 ≤ n := by
          by_contra hnb
          apply ht
          dsimp only [MatInstance.entry_eq, m, n] at hnb ⊢
          by_cases h1 : (enc.tupleToCoords r t).1.val - 1 <
              (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ)
          · by_cases h2 : (enc.tupleToCoords r t).2.val - 1 <
                (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ)
            · exfalso; apply hnb
              exact ⟨pnat_le_of_pred_lt h1, pnat_le_of_pred_lt h2⟩
            · simp [h1, h2]
          · simp [h1]
        have htk : t k ≤ max m n := by
          have hklt := k.isLt
          have h0 : arity r ≠ 0 := by omega
          by_cases h1 : arity r = 1
          · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [hk0]
            rw [enc.tupleToCoords_one h1] at hbounds
            split_ifs at hbounds
            · exact le_trans hbounds.1 (le_max_left m n)
            · exact le_trans hbounds.2 (le_max_right m n)
          · have h2 : arity r = 2 := by omega
            rw [enc.tupleToCoords_two h2] at hbounds
            by_cases hkv : k.val = 0
            · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hkv
              rw [hk0]
              exact le_trans hbounds.1 (le_max_left m n)
            · have hk1v : k.val = 1 := by omega
              have hk1 : k = ⟨1, by omega⟩ := Fin.ext hk1v
              rw [hk1]
              exact le_trans hbounds.2 (le_max_right m n)
        have hlt : (t k).val - 1 < (max m n : ℕ) := by
          have hp := (t k).pos; have hle : ((t k) : ℕ) ≤ (max m n : ℕ) := htk; omega
        exact ⟨⟨(t k).val - 1, hlt⟩, Finset.mem_univ _, succPNat_pred⟩)

public theorem toDatabase_relVal_apply {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) {r : R} (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) :
    (enc.toDatabase I).relVal r hr t =
      let p := enc.tupleToCoords r t
      I.entry (enc.matOf r) (enc.matOf_mem hr) p.1 p.2 := by
  simp [toDatabase]

/-- Matrix encoding `Mat(db)` of a database `db` over `Voc`. -/
@[expose] public def toMatInstance {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (db : Database K Voc) : MatInstance K Sch where
  sizeVal α hα := db.constVal (enc.constOf α) (enc.constOf_mem hα)
  sizeVal_one := by
    have : db.constVal (enc.constOf .one) (enc.constOf_mem Sch.one_mem) =
        db.constVal .one Voc.one_mem := by
      congr 1; exact enc.constOf_one
    rw [this, db.constVal_one]
  matVal A hA :=
    Matrix.of fun i j =>
      db.relVal (enc.relOf A) (enc.relOf_mem hA)
        (enc.coordsToTuple (enc.relOf A) (succPNat i.val) (succPNat j.val))

public theorem toDatabase_isConsistent {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) : enc.IsConsistent (enc.toDatabase I) := by
  intro r hr t ht
  rw [enc.toDatabase_relVal_apply I hr t] at ht
  simp only [toDatabase, MatInstance.entry_eq] at ht ⊢
  have h1 : enc.sizeOf (enc.constOf (Sch.typeOf (enc.matOf r)).1) = (Sch.typeOf (enc.matOf r)).1 :=
    enc.sizeOf_constOf (Sch.type_mem _ (enc.matOf_mem hr)).1
  have h2 : enc.sizeOf (enc.constOf (Sch.typeOf (enc.matOf r)).2) = (Sch.typeOf (enc.matOf r)).2 :=
    enc.sizeOf_constOf (Sch.type_mem _ (enc.matOf_mem hr)).2
  have hd1 : I.dim (enc.sizeOf (enc.constOf (Sch.typeOf (enc.matOf r)).1))
      (enc.sizeOf_mem (enc.constOf_mem (Sch.type_mem _ (enc.matOf_mem hr)).1)) =
      I.dim (Sch.typeOf (enc.matOf r)).1 (Sch.type_mem _ (enc.matOf_mem hr)).1 := by congr 1
  have hd2 : I.dim (enc.sizeOf (enc.constOf (Sch.typeOf (enc.matOf r)).2))
      (enc.sizeOf_mem (enc.constOf_mem (Sch.type_mem _ (enc.matOf_mem hr)).2)) =
      I.dim (Sch.typeOf (enc.matOf r)).2 (Sch.type_mem _ (enc.matOf_mem hr)).2 := by congr 1
  rw [hd1, hd2]
  by_cases hi : (enc.tupleToCoords r t).1.val - 1 <
      (I.dim (Sch.typeOf (enc.matOf r)).1 (Sch.type_mem _ (enc.matOf_mem hr)).1 : ℕ)
  · by_cases hj : (enc.tupleToCoords r t).2.val - 1 <
        (I.dim (Sch.typeOf (enc.matOf r)).2 (Sch.type_mem _ (enc.matOf_mem hr)).2 : ℕ)
    · exact ⟨pnat_le_of_pred_lt hi, pnat_le_of_pred_lt hj⟩
    · simp [hi, hj] at ht
  · simp [hi] at ht

private theorem tupleToCoords_coordsToTuple (enc : SchemaEncoding Sch Voc) {r : R}
    (hr : r ∈ Voc.rels) {m n : ℕ+} {i j : ℕ+}
    (hm : (Sch.typeOf (enc.matOf r)).1 = .one → m = 1)
    (hn : (Sch.typeOf (enc.matOf r)).2 = .one → n = 1)
    (hi : i ≤ m) (hj : j ≤ n) :
    enc.tupleToCoords r (enc.coordsToTuple r i j) = (i, j) := by
  have har := enc.arity_le_two hr
  by_cases h0 : arity r = 0
  · have hsc := enc.nullary_isScalar hr h0
    have hm1 : m = 1 := hm (congrArg Prod.fst hsc)
    have hn1 : n = 1 := hn (congrArg Prod.snd hsc)
    have hi1 : i = 1 := le_antisymm (hm1 ▸ hi) one_le
    have hj1 : j = 1 := le_antisymm (hn1 ▸ hj) one_le
    simp [tupleToCoords, h0, hi1, hj1]
  · by_cases h1 : arity r = 1
    · have hvec := enc.unary_isVector hr h1
      simp only [tupleToCoords, coordsToTuple, h1]
      by_cases h2 : (Sch.typeOf (enc.matOf r)).2 = .one
      · have hn1 : n = 1 := hn h2
        have hj1 : j = 1 := le_antisymm (hn1 ▸ hj) one_le
        simp [h2, hj1]
      · have h1one : (Sch.typeOf (enc.matOf r)).1 = .one := hvec.resolve_right h2
        have hm1 : m = 1 := hm h1one
        have hi1 : i = 1 := le_antisymm (hm1 ▸ hi) one_le
        simp [h2, hi1]
    · have h2 : arity r = 2 := by omega
      simp [tupleToCoords, coordsToTuple, h2]

private theorem coordsToTuple_tupleToCoords (enc : SchemaEncoding Sch Voc) {r : R}
    (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) :
    let p := enc.tupleToCoords r t
    enc.coordsToTuple r p.1 p.2 = t := by
  have har := enc.arity_le_two hr
  ext k
  have hklt := k.isLt
  have h0 : arity r ≠ 0 := by omega
  by_cases h1 : arity r = 1
  · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hk0]
    rw [enc.tupleToCoords_one h1]
    simp only [coordsToTuple, h1, ↓reduceIte]
    split_ifs <;> rfl
  · have h2 : arity r = 2 := by omega
    rw [enc.tupleToCoords_two h2]
    simp only [coordsToTuple, h2, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hkv : k.val = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hkv
      simp [hk0]
    · have hk1v : k.val = 1 := by omega
      have hk1 : k = ⟨1, by omega⟩ := Fin.ext hk1v
      simp [hk1]

private theorem fin_val_eq_of_heq {a b : ℕ} {x : Fin a} {y : Fin b}
    (hab : a = b) (hxy : HEq x y) : x.val = y.val := by
  subst hab; cases hxy; rfl

/-- **Proposition (`prop:encodings`)**: `Rel` and `Mat = Rel⁻¹` form a lossless bijection between
matrix instances over `Sch` and `Mat`-consistent databases over `Voc`, preserving sparse size. -/
public theorem toMatInstance_toDatabase {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) : enc.toMatInstance (enc.toDatabase I) = I := by
  have hsz : ∀ α (hα : α ∈ Sch.sizes),
      (enc.toMatInstance (enc.toDatabase I)).sizeVal α hα = I.sizeVal α hα := by
    intro α hα
    simp only [toMatInstance, toDatabase, MatInstance.dim_eq]
    congr 1; exact enc.sizeOf_constOf hα
  have hsz_fun : (enc.toMatInstance (enc.toDatabase I)).sizeVal = I.sizeVal := by
    funext α hα; exact hsz α hα
  refine MatInstance.ext hsz_fun ?_
  refine Function.hfunext rfl fun A A' hAA => ?_
  subst hAA
  refine Function.hfunext rfl fun hA hA' _ => ?_
  have h1 : ((enc.toMatInstance (enc.toDatabase I)).sizeVal (Sch.typeOf A).1
      (Sch.type_mem A hA).1 : ℕ) = (I.sizeVal (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ) :=
    congrArg PNat.val (hsz _ _)
  have h2 : ((enc.toMatInstance (enc.toDatabase I)).sizeVal (Sch.typeOf A).2
      (Sch.type_mem A hA).2 : ℕ) = (I.sizeVal (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ) :=
    congrArg PNat.val (hsz _ _)
  refine Function.hfunext (congrArg Fin h1) fun i i' hi => ?_
  refine Function.hfunext (congrArg Fin h2) fun j j' hj => ?_
  have hival : i.val = i'.val := fin_val_eq_of_heq h1 hi
  have hjval : j.val = j'.val := fin_val_eq_of_heq h2 hj
  have hmar : enc.matOf (enc.relOf A) = A := enc.matOf_relOf hA
  have htc := enc.tupleToCoords_coordsToTuple (enc.relOf_mem hA)
    (m := I.sizeVal (Sch.typeOf A).1 (Sch.type_mem A hA).1)
    (n := I.sizeVal (Sch.typeOf A).2 (Sch.type_mem A hA).2)
    (i := succPNat i'.val) (j := succPNat j'.val)
    (by intro hs1; rw [hmar] at hs1
        rw [show I.sizeVal (Sch.typeOf A).1 _ = I.sizeVal .one Sch.one_mem from by congr 1]
        exact I.sizeVal_one)
    (by intro hs2; rw [hmar] at hs2
        rw [show I.sizeVal (Sch.typeOf A).2 _ = I.sizeVal .one Sch.one_mem from by congr 1]
        exact I.sizeVal_one)
    (Nat.succ_le_of_lt i'.isLt)
    (Nat.succ_le_of_lt j'.isLt)
  rw [heq_eq_eq]
  change (enc.toDatabase I).relVal (enc.relOf A) (enc.relOf_mem hA)
      (enc.coordsToTuple (enc.relOf A) (succPNat i.val) (succPNat j.val)) = I.matVal A hA' i' j'
  rw [hival, hjval, enc.toDatabase_relVal_apply I (enc.relOf_mem hA)]
  dsimp only
  rw [htc]
  have hstep :
      I.entry (enc.matOf (enc.relOf A)) (enc.matOf_mem (enc.relOf_mem hA))
        (succPNat i'.val) (succPNat j'.val) =
      I.entry A hA' (succPNat i'.val) (succPNat j'.val) := by
    congr 1
  rw [hstep]
  simp only [MatInstance.entry_eq, MatInstance.dim_eq, succPNat_val, Nat.add_sub_cancel,
    i'.isLt, j'.isLt, ↓reduceDIte]

public theorem toDatabase_toMatInstance {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    {db : Database K Voc} (hcons : enc.IsConsistent db) :
    enc.toDatabase (enc.toMatInstance db) = db := by
  apply Database.ext
  · funext c hc
    simp only [toDatabase, toMatInstance, MatInstance.dim_eq]
    congr 1; exact enc.constOf_sizeOf hc
  · funext r hr
    ext t
    rw [enc.toDatabase_relVal_apply (enc.toMatInstance db) hr t]
    dsimp only
    simp only [MatInstance.entry_eq, toMatInstance, MatInstance.dim_eq, Matrix.of_apply]
    by_cases hi : (enc.tupleToCoords r t).1.val - 1 <
        (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
          (enc.constOf_mem (Sch.type_mem (enc.matOf r) (enc.matOf_mem hr)).1) : ℕ)
    · simp only [hi, ↓reduceDIte]
      by_cases hj : (enc.tupleToCoords r t).2.val - 1 <
          (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
            (enc.constOf_mem (Sch.type_mem (enc.matOf r) (enc.matOf_mem hr)).2) : ℕ)
      · simp only [hj, ↓reduceDIte, succPNat_pred]
        have hrA : enc.relOf (enc.matOf r) = r := enc.relOf_matOf hr
        have hct : enc.coordsToTuple r (enc.tupleToCoords r t).1 (enc.tupleToCoords r t).2 = t :=
          enc.coordsToTuple_tupleToCoords hr t
        have hrel : ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
            db.relVal r' hr' (enc.coordsToTuple r'
              (enc.tupleToCoords r t).1 (enc.tupleToCoords r t).2) =
            db.relVal r hr (enc.coordsToTuple r
              (enc.tupleToCoords r t).1 (enc.tupleToCoords r t).2) := by
          intro r' hr' heq; subst heq; rfl
        rw [hrel _ _ hrA, hct]
      · simp only [hj, ↓reduceDIte]
        symm
        by_contra hne
        exact hj (pnat_pred_lt_of_le (hcons r hr t hne).2)
    · simp only [hi, ↓reduceDIte]
      symm
      by_contra hne
      exact hi (pnat_pred_lt_of_le (hcons r hr t hne).1)

/-- Exact entry-count preservation per relation symbol under `Rel(I)`. -/
public theorem support_card_toDatabase {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) {r : R} (hr : r ∈ Voc.rels) :
    ((enc.toDatabase I).relVal r hr).support.card =
      I.matSize (enc.matOf r) (enc.matOf_mem hr) := by
  classical
  set A := enc.matOf r
  set hA := enc.matOf_mem hr
  simp only [MatInstance.matSize_eq]
  refine Finset.card_bij
    (fun t ht =>
      let p := enc.tupleToCoords r t
      have hnz : (enc.toDatabase I).relVal r hr t ≠ 0 := Finsupp.mem_support_iff.mp ht
      have hbd := enc.toDatabase_isConsistent I r hr t hnz
      have h1 : p.1.val - 1 < (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ) := by
        have hp := p.1.pos
        have hd : (enc.toDatabase I).constVal (enc.constOf (Sch.typeOf A).1)
            (enc.constOf_mem (Sch.type_mem A hA).1) =
            I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 := by
          simp only [toDatabase, MatInstance.dim_eq]
          congr 1; exact enc.sizeOf_constOf (Sch.type_mem A hA).1
        have hle : (p.1 : ℕ) ≤ (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ) := by
          have h1' : (p.1 : ℕ) ≤
              ((enc.toDatabase I).constVal (enc.constOf (Sch.typeOf A).1)
                (enc.constOf_mem (Sch.type_mem A hA).1) : ℕ) := hbd.1
          rw [hd] at h1'
          exact h1'
        omega
      have h2 : p.2.val - 1 < (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ) := by
        have hp := p.2.pos
        have hd : (enc.toDatabase I).constVal (enc.constOf (Sch.typeOf A).2)
            (enc.constOf_mem (Sch.type_mem A hA).2) =
            I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 := by
          simp only [toDatabase, MatInstance.dim_eq]
          congr 1; exact enc.sizeOf_constOf (Sch.type_mem A hA).2
        have hle : (p.2 : ℕ) ≤ (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ) := by
          have h2' : (p.2 : ℕ) ≤
              ((enc.toDatabase I).constVal (enc.constOf (Sch.typeOf A).2)
                (enc.constOf_mem (Sch.type_mem A hA).2) : ℕ) := hbd.2
          rw [hd] at h2'
          exact h2'
        omega
      ((⟨p.1.val - 1, h1⟩, ⟨p.2.val - 1, h2⟩) :
        Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
        Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2)))
    ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hnz := Finsupp.mem_support_iff.mp ht
    rw [enc.toDatabase_relVal_apply I hr t] at hnz
    simp only [MatInstance.entry_eq] at hnz
    intro heq
    apply hnz
    split_ifs with h1 h2
    · exact heq
    · rfl
    · rfl
  · intro t₁ _ t₂ _ heq
    have hp1 : (enc.tupleToCoords r t₁).1 = (enc.tupleToCoords r t₂).1 := by
      apply PNat.eq
      have hv := congrArg (fun x => x.1.val) heq
      dsimp at hv
      have := (enc.tupleToCoords r t₁).1.pos
      have := (enc.tupleToCoords r t₂).1.pos
      omega
    have hp2 : (enc.tupleToCoords r t₁).2 = (enc.tupleToCoords r t₂).2 := by
      apply PNat.eq
      have hv := congrArg (fun x => x.2.val) heq
      dsimp at hv
      have := (enc.tupleToCoords r t₁).2.pos
      have := (enc.tupleToCoords r t₂).2.pos
      omega
    rw [← enc.coordsToTuple_tupleToCoords hr t₁, ← enc.coordsToTuple_tupleToCoords hr t₂,
      hp1, hp2]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let t := enc.coordsToTuple r (succPNat q.1.val) (succPNat q.2.val)
    have htc : enc.tupleToCoords r t = (succPNat q.1.val, succPNat q.2.val) :=
      enc.tupleToCoords_coordsToTuple hr
        (m := I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1)
        (n := I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2)
        (by intro h1; rw [show I.dim (Sch.typeOf A).1 _ = I.dim .one Sch.one_mem from by congr 1]
            exact I.sizeVal_one)
        (by intro h2; rw [show I.dim (Sch.typeOf A).2 _ = I.dim .one Sch.one_mem from by congr 1]
            exact I.sizeVal_one)
        q.1.isLt q.2.isLt
    refine ⟨t, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, enc.toDatabase_relVal_apply I hr t, htc]
      simp only [MatInstance.entry_eq, succPNat_val, Nat.add_sub_cancel, q.1.isLt, q.2.isLt,
        ↓reduceDIte]
      exact hq
    · ext <;> simp [htc]

/-- Sparse size is linearly preserved by `Rel(I)`: `‖I‖ ≤ ‖Rel(I)‖ ≤ 3 · ‖I‖`. -/
public theorem size_toDatabase_bounds {K : Type*} [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) :
    I.size ≤ (enc.toDatabase I).size ∧ (enc.toDatabase I).size ≤ 3 * I.size := by
  classical
  simp only [Database.size_eq, MatInstance.size_eq]
  have hconsts : Voc.consts.card = Sch.sizes.card := by
    refine Finset.card_bij (fun c hc => enc.sizeOf c)
      (fun c hc => enc.sizeOf_mem hc) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [← enc.constOf_sizeOf hc₁, ← enc.constOf_sizeOf hc₂, heq]
    · intro α hα
      exact ⟨enc.constOf α, enc.constOf_mem hα, enc.sizeOf_constOf hα⟩
  have hsum_eq :
      (Voc.rels.attach.sum fun r => ((enc.toDatabase I).relVal r.1 r.2).support.card) =
        Sch.mats.attach.sum fun A => I.matSize A.1 A.2 := by
    refine Finset.sum_bij (fun r _ => ⟨enc.matOf r.1, enc.matOf_mem r.2⟩)
      (fun r _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro r₁ _ r₂ _ heq
      apply Subtype.ext
      have h1 := congrArg Subtype.val heq
      dsimp at h1
      rw [← enc.relOf_matOf r₁.2, ← enc.relOf_matOf r₂.2, h1]
    · intro A _
      refine ⟨⟨enc.relOf A.1, enc.relOf_mem A.2⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext; exact enc.matOf_relOf A.2
    · intro r _
      exact enc.support_card_toDatabase I r.2
  have hlow : (Voc.rels.attach.sum fun r => ((enc.toDatabase I).relVal r.1 r.2).support.card) ≤
      Voc.rels.attach.sum fun r =>
        (arity r.1 + 1) * ((enc.toDatabase I).relVal r.1 r.2).support.card := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hhigh :
      (Voc.rels.attach.sum fun r =>
          (arity r.1 + 1) * ((enc.toDatabase I).relVal r.1 r.2).support.card) ≤
        3 * (Voc.rels.attach.sum fun r => ((enc.toDatabase I).relVal r.1 r.2).support.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have har := enc.arity_le_two r.2
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Restrict a schema encoding on extended schemas `Sch.extend H t`, `Voc.extend H'` back to
`Sch` and `Voc` when `enc.relOf H = H'`. -/
@[expose] public def restrict {H : M} {H' : R} {t : MatType S}
    {ht₁ : t.1 ∈ Sch.sizes} {ht₂ : t.2 ∈ Sch.sizes}
    (hH : H ∉ Sch.mats) (hH' : H' ∉ Voc.rels)
    (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) (Voc.extend H'))
    (hmap : enc.relOf H = H') : SchemaEncoding Sch Voc where
  relOf := enc.relOf
  matOf := enc.matOf
  constOf := enc.constOf
  sizeOf := enc.sizeOf
  relOf_mem {A} hA := by
    have h1 := enc.relOf_mem (Finset.mem_insert_of_mem hA)
    have hne : enc.relOf A ≠ H' := by
      intro heq
      have hAeq : A = H := by
        calc A = enc.matOf (enc.relOf A) := (enc.matOf_relOf (Finset.mem_insert_of_mem hA)).symm
          _ = enc.matOf H' := congrArg enc.matOf heq
          _ = enc.matOf (enc.relOf H) := congrArg enc.matOf hmap.symm
          _ = H := enc.matOf_relOf (Finset.mem_insert_self H _)
      exact hH (hAeq ▸ hA)
    exact Finset.mem_of_mem_insert_of_ne h1 hne
  matOf_mem {r} hr := by
    have h1 := enc.matOf_mem (Finset.mem_insert_of_mem hr)
    have hne : enc.matOf r ≠ H := by
      intro heq
      have hreq : r = H' := by
        calc r = enc.relOf (enc.matOf r) := (enc.relOf_matOf (Finset.mem_insert_of_mem hr)).symm
          _ = enc.relOf H := congrArg enc.relOf heq
          _ = H' := hmap
      exact hH' (hreq ▸ hr)
    exact Finset.mem_of_mem_insert_of_ne h1 hne
  matOf_relOf {A} hA := enc.matOf_relOf (Finset.mem_insert_of_mem hA)
  relOf_matOf {r} hr := enc.relOf_matOf (Finset.mem_insert_of_mem hr)
  constOf_mem hα := enc.constOf_mem hα
  sizeOf_mem hc := enc.sizeOf_mem hc
  sizeOf_constOf hα := enc.sizeOf_constOf hα
  constOf_sizeOf hc := enc.constOf_sizeOf hc
  constOf_one := enc.constOf_one
  sizeOf_one := enc.sizeOf_one
  arity_le_two hr := enc.arity_le_two (Finset.mem_insert_of_mem hr)
  unary_isVector {r} hr h1 := by
    have hv := enc.unary_isVector (Finset.mem_insert_of_mem hr) h1
    have hne : enc.matOf r ≠ H := by
      intro heq
      have hreq : r = H' := by
        calc r = enc.relOf (enc.matOf r) := (enc.relOf_matOf (Finset.mem_insert_of_mem hr)).symm
          _ = enc.relOf H := congrArg enc.relOf heq
          _ = H' := hmap
      exact hH' (hreq ▸ hr)
    simpa [MatSchema.extend_eq, hne] using hv
  nullary_isScalar {r} hr h0 := by
    have hs := enc.nullary_isScalar (Finset.mem_insert_of_mem hr) h0
    have hne : enc.matOf r ≠ H := by
      intro heq
      have hreq : r = H' := by
        calc r = enc.relOf (enc.matOf r) := (enc.relOf_matOf (Finset.mem_insert_of_mem hr)).symm
          _ = enc.relOf H := congrArg enc.relOf heq
          _ = H' := hmap
      exact hH' (hreq ▸ hr)
    simpa [MatSchema.extend_eq, hne] using hs

end SchemaEncoding

/-! ### Well-Typedness of `FO⁺` and `FO⁺_=` Formulas and Queries (`fig:well-typedness`) -/

section WellTyped

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Compatibility of two variable-to-size maps on their overlap (`τ₁ ∼ τ₂`). -/
@[expose] public def TypeEnvCompat (s₁ s₂ : Finset Var) (τ₁ τ₂ : Var → SizeSym S) : Prop :=
  ∀ x, x ∈ s₁ → x ∈ s₂ → τ₁ x = τ₂ x

/-- Well-typedness `Mat ⊢ φ : τ` of an `FO⁺` formula w.r.t. schema encoding `enc`
(`fig:well-typedness`). -/
public inductive WellTypedFormula (enc : SchemaEncoding Sch Voc) :
    FOFormula arity C → (Var → SizeSym S) → Prop where
  | rel0 {r : R} (hr : r ∈ Voc.rels) (h0 : arity r = 0) (args : Fin (arity r) → Var)
      (τ : Var → SizeSym S) :
      (Sch.typeOf (enc.matOf r)).IsScalar →
      WellTypedFormula enc (.rel r args) τ
  | rel1 {r : R} (hr : r ∈ Voc.rels) (h1 : arity r = 1) (args : Fin (arity r) → Var)
      (α : SizeSym S) (τ : Var → SizeSym S) :
      (Sch.typeOf (enc.matOf r) = (α, .one) ∨ Sch.typeOf (enc.matOf r) = (.one, α)) →
      τ (args ⟨0, by omega⟩) = α →
      WellTypedFormula enc (.rel r args) τ
  | rel2 {r : R} (hr : r ∈ Voc.rels) (h2 : arity r = 2) (args : Fin (arity r) → Var)
      (τ : Var → SizeSym S) :
      τ (args ⟨0, by omega⟩) = (Sch.typeOf (enc.matOf r)).1 →
      τ (args ⟨1, by omega⟩) = (Sch.typeOf (enc.matOf r)).2 →
      WellTypedFormula enc (.rel r args) τ
  | le {x : Var} {c : ConstSym C} (hc : c ∈ Voc.consts) (τ : Var → SizeSym S) :
      τ x = enc.sizeOf c →
      WellTypedFormula enc (.le x c) τ
  | and {φ₁ φ₂ : FOFormula arity C} {τ : Var → SizeSym S} :
      WellTypedFormula enc φ₁ τ → WellTypedFormula enc φ₂ τ →
      WellTypedFormula enc (.and φ₁ φ₂) τ
  | or {φ₁ φ₂ : FOFormula arity C} {τ : Var → SizeSym S} :
      WellTypedFormula enc φ₁ τ → WellTypedFormula enc φ₂ τ →
      WellTypedFormula enc (.or φ₁ φ₂) τ
  | ex {y : Var} {φ : FOFormula arity C} {τ τ' : Var → SizeSym S} :
      WellTypedFormula enc φ τ' →
      (∀ x ∈ φ.freeVars.erase y, τ x = τ' x) →
      WellTypedFormula enc (.ex y φ) τ

/-- Well-typedness `Mat ⊢ φ : τ` for `FO⁺_=` formulas (adding the equality rule `τ(x) = τ(y)`). -/
public inductive WellTypedEqFormula (enc : SchemaEncoding Sch Voc) :
    FOEqFormula arity C → (Var → SizeSym S) → Prop where
  | rel0 {r : R} (hr : r ∈ Voc.rels) (h0 : arity r = 0) (args : Fin (arity r) → Var)
      (τ : Var → SizeSym S) :
      (Sch.typeOf (enc.matOf r)).IsScalar →
      WellTypedEqFormula enc (.rel r args) τ
  | rel1 {r : R} (hr : r ∈ Voc.rels) (h1 : arity r = 1) (args : Fin (arity r) → Var)
      (α : SizeSym S) (τ : Var → SizeSym S) :
      (Sch.typeOf (enc.matOf r) = (α, .one) ∨ Sch.typeOf (enc.matOf r) = (.one, α)) →
      τ (args ⟨0, by omega⟩) = α →
      WellTypedEqFormula enc (.rel r args) τ
  | rel2 {r : R} (hr : r ∈ Voc.rels) (h2 : arity r = 2) (args : Fin (arity r) → Var)
      (τ : Var → SizeSym S) :
      τ (args ⟨0, by omega⟩) = (Sch.typeOf (enc.matOf r)).1 →
      τ (args ⟨1, by omega⟩) = (Sch.typeOf (enc.matOf r)).2 →
      WellTypedEqFormula enc (.rel r args) τ
  | le {x : Var} {c : ConstSym C} (hc : c ∈ Voc.consts) (τ : Var → SizeSym S) :
      τ x = enc.sizeOf c →
      WellTypedEqFormula enc (.le x c) τ
  | eq {x y : Var} {α : SizeSym S} (hα : α ∈ Sch.sizes) (τ : Var → SizeSym S) :
      τ x = α → τ y = α →
      WellTypedEqFormula enc (.eq x y) τ
  | and {φ₁ φ₂ : FOEqFormula arity C} {τ : Var → SizeSym S} :
      WellTypedEqFormula enc φ₁ τ → WellTypedEqFormula enc φ₂ τ →
      WellTypedEqFormula enc (.and φ₁ φ₂) τ
  | or {φ₁ φ₂ : FOEqFormula arity C} {τ : Var → SizeSym S} :
      WellTypedEqFormula enc φ₁ τ → WellTypedEqFormula enc φ₂ τ →
      WellTypedEqFormula enc (.or φ₁ φ₂) τ
  | ex {y : Var} {φ : FOEqFormula arity C} {τ τ' : Var → SizeSym S} :
      WellTypedEqFormula enc φ τ' →
      (∀ x ∈ φ.freeVars.erase y, τ x = τ' x) →
      WellTypedEqFormula enc (.ex y φ) τ

/-- Uniqueness of the type map `τ` on free variables of a well-typed `FO⁺` formula. -/
public theorem WellTypedFormula.unique {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ₁ τ₂ : Var → SizeSym S} (h₁ : WellTypedFormula enc φ τ₁) (h₂ : WellTypedFormula enc φ τ₂)
    {x : Var} (hx : x ∈ φ.freeVars) : τ₁ x = τ₂ x := by
  induction h₁ generalizing τ₂ x with
  | rel0 _ h0 _ _ _ =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, _⟩
    exact absurd i.isLt (by omega)
  | rel1 _ h1 args α _ hty hτ₁ =>
    cases h₂ with
    | rel0 _ h0 _ => omega
    | rel1 _ _ _ α' _ hty' hτ₂ =>
      simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, rfl⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi
      rw [hτ₁, hτ₂]
      rcases hty with hA | hA <;> rcases hty' with hB | hB
      · rw [hA] at hB; exact congrArg Prod.fst hB
      · rw [hA] at hB; exact (congrArg Prod.fst hB).trans (congrArg Prod.snd hB)
      · rw [hA] at hB; exact (congrArg Prod.snd hB).trans (congrArg Prod.fst hB)
      · rw [hA] at hB; exact congrArg Prod.snd hB
    | rel2 _ h2 _ => omega
  | rel2 _ h2 args _ hτ₁0 hτ₁1 =>
    cases h₂ with
    | rel0 _ h0 _ => omega
    | rel1 _ h1 _ => omega
    | rel2 _ _ _ _ hτ₂0 hτ₂1 =>
      simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, rfl⟩
      have hlt := i.isLt
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi, hτ₁0, hτ₂0]
      · have hi1 : i.val = 1 := by omega
        have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi, hτ₁1, hτ₂1]
  | le _ _ hτ₁ =>
    cases h₂ with | le _ _ hτ₂ =>
    simp only [FOFormula.freeVars_le, Finset.mem_singleton] at hx
    subst hx
    rw [hτ₁, hτ₂]
  | and _ _ ih₁ ih₂ =>
    cases h₂ with | and h₂₁ h₂₂ =>
    rcases Finset.mem_union.mp hx with h | h
    · exact ih₁ h₂₁ h
    · exact ih₂ h₂₂ h
  | or _ _ ih₁ ih₂ =>
    cases h₂ with | or h₂₁ h₂₂ =>
    rcases Finset.mem_union.mp hx with h | h
    · exact ih₁ h₂₁ h
    · exact ih₂ h₂₂ h
  | ex _ heq ih =>
    cases h₂ with | ex h₂' heq₂ =>
    rw [heq x hx, heq₂ x hx]
    exact ih h₂' (Finset.mem_of_mem_erase hx)

/-- Every free variable of a well-typed `FO⁺` formula is assigned a size symbol in `Sch.sizes`. -/
public theorem WellTypedFormula.type_mem {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ : Var → SizeSym S} (hwt : WellTypedFormula enc φ τ) {x : Var} (hx : x ∈ φ.freeVars) :
    τ x ∈ Sch.sizes := by
  induction hwt generalizing x with
  | rel0 _ h0 _ _ _ =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, _⟩; exact absurd i.isLt (by omega)
  | rel1 hr h1 args α _ hty hτ =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi; rw [hτ]
    have hm := Sch.type_mem _ (enc.matOf_mem hr)
    rcases hty with hA | hA
    · rw [hA] at hm; exact hm.1
    · rw [hA] at hm; exact hm.2
  | rel2 hr h2 args _ hτ0 hτ1 =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    have hlt := i.isLt
    have hm := Sch.type_mem _ (enc.matOf_mem hr)
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi, hτ0]; exact hm.1
    · have hi1 : i.val = 1 := by omega
      have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi, hτ1]; exact hm.2
  | le hc _ hτ =>
    simp only [FOFormula.freeVars_le, Finset.mem_singleton] at hx
    subst hx; rw [hτ]; exact enc.sizeOf_mem hc
  | and _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hx with h | h
    · exact ih₁ h
    · exact ih₂ h
  | or _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hx with h | h
    · exact ih₁ h
    · exact ih₂ h
  | ex _ heq ih =>
    rw [heq x hx]
    exact ih (Finset.mem_of_mem_erase hx)

/-- Formula-level strengthening of **Proposition (`prop:welltype-consistent`)**: if `Mat ⊢ φ : τ`
and `φ` is safe, then on any `Mat`-consistent database `db`, `⟦φ⟧_db(ν) = 0` whenever some free
variable `x ∈ free(φ)` satisfies `ν(x) > τ(x)^db`. -/
public theorem WellTypedFormula.eval_eq_zero_of_gt_type {K : Type*} [CommSemiring K]
    {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C} {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc φ τ) (hsafe : φ.IsSafe)
    {db : Database K Voc} (hcons : enc.IsConsistent db) {ν : Var → ℕ+}
    {x : Var} (hx : x ∈ φ.freeVars)
    (hgt : db.constVal (enc.constOf (τ x)) (enc.constOf_mem (hwt.type_mem hx)) < ν x) :
    φ.eval db ν = 0 := by
  induction hwt generalizing ν x with
  | rel0 _ h0 _ _ _ =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, _⟩; exact absurd i.isLt (by omega)
  | @rel1 r hr h1 args α τ hty hτ =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    simp only [FOFormula.eval_rel, hr, ↓reduceDIte]
    by_contra hne
    have hbd := hcons r hr (ν ∘ args) hne
    rw [enc.tupleToCoords_one h1] at hbd
    split_ifs at hbd with h2
    · have hα : (Sch.typeOf (enc.matOf r)).1 = α := by
        rcases hty with hA | hA
        · exact congrArg Prod.fst hA
        · rw [hA] at h2; simp only at h2; rw [hA, h2]
      have hle := hbd.1
      have hceq : enc.constOf (τ (args ⟨0, by omega⟩)) =
          enc.constOf (Sch.typeOf (enc.matOf r)).1 := by rw [hτ, hα]
      have hgt' : db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
          (enc.constOf_mem (Sch.type_mem _ (enc.matOf_mem hr)).1) < ν (args ⟨0, by omega⟩) := by
        convert hgt using 1
        congr 1; exact hceq.symm
      exact not_lt_of_ge hle hgt'
    · have hα : (Sch.typeOf (enc.matOf r)).2 = α := by
        rcases hty with hA | hA
        · exact absurd (congrArg Prod.snd hA) h2
        · exact congrArg Prod.snd hA
      have hle := hbd.2
      have hceq : enc.constOf (τ (args ⟨0, by omega⟩)) =
          enc.constOf (Sch.typeOf (enc.matOf r)).2 := by rw [hτ, hα]
      have hgt' : db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
          (enc.constOf_mem (Sch.type_mem _ (enc.matOf_mem hr)).2) < ν (args ⟨0, by omega⟩) := by
        convert hgt using 1
        congr 1; exact hceq.symm
      exact not_lt_of_ge hle hgt'
  | @rel2 r hr h2 args τ hτ0 hτ1 =>
    simp only [FOFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    have hlt := i.isLt
    simp only [FOFormula.eval_rel, hr, ↓reduceDIte]
    by_contra hne
    have hbd := hcons r hr (ν ∘ args) hne
    rw [enc.tupleToCoords_two h2] at hbd
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hval : ν (args i) = ν (args ⟨0, by omega⟩) := congrArg (fun j => ν (args j)) hieq
      have htau : τ (args i) = (Sch.typeOf (enc.matOf r)).1 := by rw [hieq, hτ0]
      have hgt' : db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
          (enc.constOf_mem (Sch.type_mem _ (enc.matOf_mem hr)).1) < ν (args ⟨0, by omega⟩) := by
        rw [← hval]
        convert hgt using 1
        congr 1; exact congrArg enc.constOf htau.symm
      exact not_lt_of_ge hbd.1 hgt'
    · have hi1 : i.val = 1 := by omega
      have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
      have hval : ν (args i) = ν (args ⟨1, by omega⟩) := congrArg (fun j => ν (args j)) hieq
      have htau : τ (args i) = (Sch.typeOf (enc.matOf r)).2 := by rw [hieq, hτ1]
      have hgt' : db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
          (enc.constOf_mem (Sch.type_mem _ (enc.matOf_mem hr)).2) < ν (args ⟨1, by omega⟩) := by
        rw [← hval]
        convert hgt using 1
        congr 1; exact congrArg enc.constOf htau.symm
      exact not_lt_of_ge hbd.2 hgt'
  | le hc τ hτ =>
    simp only [FOFormula.freeVars_le, Finset.mem_singleton] at hx
    subst hx
    simp only [FOFormula.eval_le, hc, ↓reduceDIte]
    have hgt' : db.constVal _ hc < ν x := by
      convert hgt using 1
      congr 1
      rw [hτ, enc.constOf_sizeOf hc]
    have hnot : ¬ ν x ≤ db.constVal _ hc := not_le_of_gt hgt'
    simp [hnot]
  | and h₁ h₂ ih₁ ih₂ =>
    simp only [FOFormula.eval_and]
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rw [ih₁ hsafe.1 hx₁ hgt, zero_mul]
    · rw [ih₂ hsafe.2 hx₂ hgt, mul_zero]
  | @or φ₁ φ₂ τ h₁ h₂ ih₁ ih₂ =>
    simp only [FOFormula.eval_or]
    rcases hsafe with ⟨hs₁, hs₂, hfv⟩
    have hx₁ : x ∈ φ₁.freeVars := by
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · exact hfv ▸ h
    have hx₂ : x ∈ φ₂.freeVars := hfv ▸ hx₁
    rw [ih₁ hs₁ hx₁ hgt, ih₂ hs₂ hx₂ hgt, add_zero]
  | @ex y φ τ τ' hφ heq ih =>
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    have hxφ : x ∈ φ.freeVars := Finset.mem_of_mem_erase hx
    have hgt' : db.constVal (enc.constOf (τ' x)) (enc.constOf_mem (hφ.type_mem hxφ)) < ν x := by
      convert hgt using 1
      congr 1; exact congrArg enc.constOf (heq x hx).symm
    simp only [FOFormula.eval_ex]
    split_ifs with hy
    · have hzero : ∀ d : ℕ+, φ.eval db (Function.update ν y d) = 0 := fun d =>
        ih hsafe hxφ (by simpa [Function.update_of_ne hxy] using hgt')
      simp [hzero]
    · exact ih hsafe hxφ hgt'

/-- Well-typedness `Mat ⊢ Q : τ` of a binary `FO⁺` query `Q : H(x) ← φ` w.r.t. a schema encoding
`enc` on the extended schema/vocabulary (`sections-fo-matlang.tex`). -/
public structure WellTypedQuery {Q : FOQuery arity C Voc}
    {SchExt : MatSchema M S} (enc : SchemaEncoding SchExt Q.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (τ : Var → SizeSym S) : Prop where
  /-- The body formula `φ` is well-typed with type map `τ`. -/
  body_wt : WellTypedFormula encBase Q.body τ
  /-- Head typing matches the output matrix type `Mat(H)`. -/
  head_wt :
    (∀ _h0 : arity Q.head = 0, (SchExt.typeOf (enc.matOf Q.head)).IsScalar) ∧
    (∀ h1 : arity Q.head = 1,
      SchExt.typeOf (enc.matOf Q.head) = (τ (Q.headVars ⟨0, by omega⟩), .one) ∨
      SchExt.typeOf (enc.matOf Q.head) = (.one, τ (Q.headVars ⟨0, by omega⟩))) ∧
    (∀ h2 : arity Q.head = 2,
      SchExt.typeOf (enc.matOf Q.head) =
        (τ (Q.headVars ⟨0, by omega⟩), τ (Q.headVars ⟨1, by omega⟩)))

/-- **Proposition (`prop:welltype-consistent`)**: If `Q : H(x) ← φ` is well-typed w.r.t. `enc`,
then for every `Mat`-consistent database `db`, the evaluated database `⟦Q⟧_db` is consistent with
the extended encoding `enc`. -/
public theorem prop_welltype_consistent {K : Type*} [CommSemiring K]
    {Q : FOQuery arity C Voc} {SchExt : MatSchema M S}
    (enc : SchemaEncoding SchExt Q.extVoc) (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hSchType : ∀ A ∈ Sch.mats, SchExt.typeOf A = Sch.typeOf A)
    {τ : Var → SizeSym S} (hwt : WellTypedQuery enc encBase hres τ)
    {db : Database K Voc} (hcons : encBase.IsConsistent db) :
    enc.IsConsistent (Q.eval db) := by
  intro r hr t hne
  by_cases hrH : r = Q.head
  · subst hrH
    simp only [FOQuery.eval_eq, Database.extend_eq, ↓reduceDIte] at hne ⊢
    rw [Q.evalHead_apply] at hne
    split_ifs at hne with hm
    · have har := enc.arity_le_two hr
      by_cases h0 : arity Q.head = 0
      · rw [enc.tupleToCoords_zero h0]
        exact ⟨one_le, one_le⟩
      · by_cases h1 : arity Q.head = 1
        · rw [enc.tupleToCoords_one h1]
          have hfv : Q.headVars ⟨0, by omega⟩ ∈ Q.body.freeVars := by
            rw [← Q.headVars_eq_freeVars]
            exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
          have hle_tau : t ⟨0, by omega⟩ ≤
              db.constVal (encBase.constOf (τ (Q.headVars ⟨0, by omega⟩)))
                (encBase.constOf_mem (hwt.body_wt.type_mem hfv)) := by
            by_contra hgt
            push Not at hgt
            have hval := valuationOfTuple_apply hm ⟨0, by omega⟩
            exact hne (hwt.body_wt.eval_eq_zero_of_gt_type Q.safe hcons hfv (hval.symm ▸ hgt))
          have hty := hwt.head_wt.2.1 h1
          split_ifs with h2
          · refine ⟨?_, one_le⟩
            have hα : (SchExt.typeOf (enc.matOf Q.head)).1 = τ (Q.headVars ⟨0, by omega⟩) := by
              rcases hty with hA | hA
              · exact congrArg Prod.fst hA
              · rw [hA] at h2; simp only at h2; rw [hA, h2]
            convert hle_tau using 1
            congr 1; rw [hα, hres.2.2.1]
          · refine ⟨one_le, ?_⟩
            have hα : (SchExt.typeOf (enc.matOf Q.head)).2 = τ (Q.headVars ⟨0, by omega⟩) := by
              rcases hty with hA | hA
              · exact absurd (congrArg Prod.snd hA) h2
              · exact congrArg Prod.snd hA
            convert hle_tau using 1
            congr 1; rw [hα, hres.2.2.1]
        · have h2 : arity Q.head = 2 := by omega
          rw [enc.tupleToCoords_two h2]
          have hty := hwt.head_wt.2.2 h2
          have hfv0 : Q.headVars ⟨0, by omega⟩ ∈ Q.body.freeVars := by
            rw [← Q.headVars_eq_freeVars]
            exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
          have hfv1 : Q.headVars ⟨1, by omega⟩ ∈ Q.body.freeVars := by
            rw [← Q.headVars_eq_freeVars]
            exact Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
          have hle0 : t ⟨0, by omega⟩ ≤
              db.constVal (encBase.constOf (τ (Q.headVars ⟨0, by omega⟩)))
                (encBase.constOf_mem (hwt.body_wt.type_mem hfv0)) := by
            by_contra hgt; push Not at hgt
            have hval := valuationOfTuple_apply hm ⟨0, by omega⟩
            exact hne (hwt.body_wt.eval_eq_zero_of_gt_type Q.safe hcons hfv0 (hval.symm ▸ hgt))
          have hle1 : t ⟨1, by omega⟩ ≤
              db.constVal (encBase.constOf (τ (Q.headVars ⟨1, by omega⟩)))
                (encBase.constOf_mem (hwt.body_wt.type_mem hfv1)) := by
            by_contra hgt; push Not at hgt
            have hval := valuationOfTuple_apply hm ⟨1, by omega⟩
            exact hne (hwt.body_wt.eval_eq_zero_of_gt_type Q.safe hcons hfv1 (hval.symm ▸ hgt))
          refine ⟨?_, ?_⟩
          · convert hle0 using 1
            congr 1; rw [congrArg Prod.fst hty, hres.2.2.1]
          · convert hle1 using 1
            congr 1; rw [congrArg Prod.snd hty, hres.2.2.1]
    · exact absurd rfl hne
  · have hr' : r ∈ Voc.rels := Finset.mem_of_mem_insert_of_ne hr hrH
    simp only [FOQuery.eval_eq, Database.extend_eq, hrH, ↓reduceDIte] at hne ⊢
    have hbd := hcons r hr' t hne
    have hA : encBase.matOf r ∈ Sch.mats := encBase.matOf_mem hr'
    have htyEq : SchExt.typeOf (enc.matOf r) = Sch.typeOf (encBase.matOf r) := by
      rw [← hres.2.1]; exact hSchType _ hA
    have htcEq : enc.tupleToCoords r t = encBase.tupleToCoords r t := by
      simp only [SchemaEncoding.tupleToCoords, htyEq]
    rw [htcEq]
    refine ⟨?_, ?_⟩
    · convert hbd.1 using 1
      congr 1; rw [htyEq, hres.2.2.1]
    · convert hbd.2 using 1
      congr 1; rw [htyEq, hres.2.2.1]

end WellTyped

/-! ## Public Semantic API Lemmas -/

section EncodingsAPI

variable {K M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

public theorem SchemaEncoding.tupleToCoords_eq (enc : SchemaEncoding Sch Voc) (r : R)
    (t : Fin (arity r) → ℕ+) :
    enc.tupleToCoords r t =
      if h0 : arity r = 0 then (1, 1)
      else if h1 : arity r = 1 then
        let v := t ⟨0, by omega⟩
        if (Sch.typeOf (enc.matOf r)).2 = .one then (v, 1) else (1, v)
      else if h2 : arity r = 2 then
        (t ⟨0, by omega⟩, t ⟨1, by omega⟩)
      else (1, 1) := rfl

public theorem SchemaEncoding.coordsToTuple_eq (enc : SchemaEncoding Sch Voc) (r : R)
    (i j : ℕ+) (k : Fin (arity r)) :
    enc.coordsToTuple r i j k =
      if arity r = 1 then
        if (Sch.typeOf (enc.matOf r)).2 = .one then i else j
      else if k.val = 0 then i else j := rfl

public theorem SchemaEncoding.toDatabase_constVal [Zero K] (enc : SchemaEncoding Sch Voc)
    (I : MatInstance K Sch) (c : ConstSym C) (hc : c ∈ Voc.consts) :
    (enc.toDatabase I).constVal c hc = I.dim (enc.sizeOf c) (enc.sizeOf_mem hc) := rfl

public theorem SchemaEncoding.toMatInstance_sizeVal [Zero K] (enc : SchemaEncoding Sch Voc)
    (db : Database K Voc) (α : SizeSym S) (hα : α ∈ Sch.sizes) :
    (enc.toMatInstance db).sizeVal α hα = db.constVal (enc.constOf α) (enc.constOf_mem hα) := rfl

public theorem SchemaEncoding.toMatInstance_dim [Zero K] (enc : SchemaEncoding Sch Voc)
    (db : Database K Voc) (α : SizeSym S) (hα : α ∈ Sch.sizes) :
    (enc.toMatInstance db).dim α hα = db.constVal (enc.constOf α) (enc.constOf_mem hα) := rfl

public theorem SchemaEncoding.toMatInstance_matVal [Zero K] (enc : SchemaEncoding Sch Voc)
    (db : Database K Voc) (A : M) (hA : A ∈ Sch.mats)
    (i : Fin (db.constVal (enc.constOf (Sch.typeOf A).1)
      (enc.constOf_mem (Sch.type_mem A hA).1)))
    (j : Fin (db.constVal (enc.constOf (Sch.typeOf A).2)
      (enc.constOf_mem (Sch.type_mem A hA).2))) :
    (enc.toMatInstance db).matVal A hA i j =
      db.relVal (enc.relOf A) (enc.relOf_mem hA)
        (enc.coordsToTuple (enc.relOf A) (succPNat i.val) (succPNat j.val)) := rfl

end EncodingsAPI

end

end Papers.arxiv_2310_04118
