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

public import Papers.arxiv_2310_04118.RAM

import Mathlib.Tactic.Linarith

/-!
# Enumeration & Dynamic Complexity Classes, `SumMaintainable`, and Conjectures

This module builds on `RAM.lean` to define the query evaluation complexity classes, dynamic
maintainability, `SumMaintainable` semirings (with concrete witnesses for `BoolSemiring`,
`CommRing`, and `ℕ`), and the four fine-grained complexity conjectures (`SparseBMMConjecture`,
`TriangleDetectionConjecture`, `HypercliqueConjecture`, `OMvConjecture`) from Section 6 and
Appendices B–C of `arXiv:2310.04118`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 4. Query Answer Sets (`AnsEnum`), Sparse Encodings, and Complexity Classes -/

/-- Answer set `AnsEnum(Q, db)` of an `FOQuery` `Q` on `db`: the set of pairs `(d, v)` with
`v = Q(db)(H)(d) ≠ 0`. -/
@[expose] public def FOQuery.ansEnum {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : FOQuery arity C Voc) (db : Database K Voc) : Set ((Fin (arity Q.head) → ℕ+) × K) :=
  { p | Q.evalHead db p.1 = p.2 ∧ p.2 ≠ 0 }

/-- Answer set `AnsEnum(Q, db)` of a `CQ`. -/
@[expose] public def CQ.ansEnum {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) (db : Database K Voc) : Set ((Fin (arity Q.head) → ℕ+) × K) :=
  Q.toFOQuery.ansEnum db

/-- Sparse answer set `AnsEnum(mQ, I)` of a `sum-MATLANG` query `mQ` on matrix instance `I`:
triples `(i, j, v)` with `1 ≤ i ≤ I(α)`, `1 ≤ j ≤ I(β)`, and `v = (mQ(I))_{i,j} ≠ 0`. -/
@[expose] public def SumMatlangQuery.ansEnum {K M S : Type*} [CommSemiring K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (mQ : SumMatlangQuery M S Sch) (I : MatInstance K Sch) : Set ((ℕ+ × ℕ+) × K) :=
  { p | p.1.1.val ≤ I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 ∧
        p.1.2.val ≤ I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 ∧
        mQ.body.evalEntry I (fun _ _ => 0) p.1.1 p.1.2 = p.2 ∧ p.2 ≠ 0 }

/-- Sparse `URAM` input encoding specification for an input type `I` over semiring `K`. -/
public structure InputEncoding (I : Type*) (K : Type*) where
  /-- Input size measure `‖x‖`. -/
  size : I → ℕ
  /-- Predicate stating that `σ` is a valid initial `URAM` state encoding `x`. -/
  Encodes : I → URAMState K → Prop
  /-- Every input admits at least one valid initial `URAM` state. -/
  nonempty : ∀ x : I, ∃ σ, Encodes x σ

/-- A fixed finite ordering of the relation and constant symbols of `Voc` for sparse RAM layout. -/
public structure VocLayout {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) where
  /-- Duplicate-free list enumerating `Voc.rels`. -/
  rels : List R
  rels_nodup : rels.Nodup
  rels_mem : ∀ r, r ∈ rels ↔ r ∈ Voc.rels
  /-- Duplicate-free list enumerating `Voc.consts`. -/
  consts : List (ConstSym C)
  consts_nodup : consts.Nodup
  consts_mem : ∀ c, c ∈ consts ↔ c ∈ Voc.consts

/-- Every finite vocabulary admits a `VocLayout`. -/
public theorem VocLayout.exists_layout {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C) : Nonempty (VocLayout Voc) := by
  rcases Voc.rels.exists_list_nodup_eq with ⟨rs, hrs_nd, hrs_eq⟩
  rcases Voc.consts.exists_list_nodup_eq with ⟨cs, hcs_nd, hcs_eq⟩
  exact ⟨⟨rs, hrs_nd, fun r => by rw [← hrs_eq, List.mem_toFinset],
          cs, hcs_nd, fun c => by rw [← hcs_eq, List.mem_toFinset]⟩⟩

/-- Standard sparse `URAM` input encoding of a `Database K Voc` relative to `L : VocLayout Voc`:
- Bank `0`: unused (reserved as scratch/constants)
- Bank `1`: `nMem 1 ci = (db.constVal L.consts[ci]).val`
- Bank `2`: `nMem 2 ri = (db.relVal L.rels[ri]).support.card`
- Bank `10 + ri`: for `t < card`, `kMem (10 + ri) t = v_t ≠ 0` and
  `nMem (10 + ri) (t * arity r + j) = (d_t j).val`, listing `(db.relVal r).support` without
  duplicates. All higher banks `≥ 10 + L.rels.length` and all registers start at `0`. -/
@[expose] public def Database.sparseEncoding {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (L : VocLayout Voc) :
    InputEncoding (Database K Voc) K where
  size := Database.size
  Encodes db σ :=
    (∀ r, σ.nReg r = 0) ∧ (∀ r, σ.kReg r = 0) ∧
    (∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) ∧
    (∀ ci : Fin L.consts.length,
      σ.nMem 1 ci.val = (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
    (∀ ri : Fin L.rels.length,
      let r := L.rels[ri]
      let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
      ∃ ts : List (Fin (arity r) → ℕ+),
        ts.Nodup ∧
        (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
        σ.nMem 2 ri.val = ts.length ∧
        ∀ t : Fin ts.length,
          σ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin (arity r), σ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val)
  nonempty db := by
    classical
    have hts : ∀ ri : Fin L.rels.length,
        ∃ ts : List (Fin (arity L.rels[ri]) → ℕ+),
          ts.Nodup ∧ ∀ d, d ∈ ts ↔ db.relVal L.rels[ri]
            ((L.rels_mem _).mp (List.getElem_mem _)) d ≠ 0 := by
      intro ri
      let r := L.rels[ri]
      let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
      rcases (db.relVal r hr).support.exists_list_nodup_eq with ⟨ts, hnd, heq⟩
      exact ⟨ts, hnd, fun d => by rw [← Finsupp.mem_support_iff, ← heq, List.mem_toFinset]⟩
    choose ts hts_nd hts_mem using hts
    refine ⟨{
      nReg := fun _ => 0
      kReg := fun _ => 0
      nMem := fun b a =>
        if b = 1 then
          if h : a < L.consts.length then
            (db.constVal L.consts[a] ((L.consts_mem _).mp (List.getElem_mem _))).val
          else 0
        else if b = 2 then
          if h : a < L.rels.length then (ts ⟨a, h⟩).length else 0
        else if h : 10 ≤ b ∧ b - 10 < L.rels.length then
          let ri : Fin L.rels.length := ⟨b - 10, h.2⟩
          let ar := arity L.rels[ri]
          if har : 0 < ar then
            if ht : a / ar < (ts ri).length then
              ((ts ri)[a / ar] ⟨a % ar, Nat.mod_lt a har⟩).val
            else 0
          else 0
        else 0
      kMem := fun b a =>
        if h : 10 ≤ b ∧ b - 10 < L.rels.length then
          let ri : Fin L.rels.length := ⟨b - 10, h.2⟩
          if ht : a < (ts ri).length then
            db.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem _)) (ts ri)[a]
          else 0
        else 0 }, ?_⟩
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · intro b hb a
      have h1 : b ≠ 1 := by omega
      have h2 : b ≠ 2 := by omega
      have h3 : ¬ (10 ≤ b ∧ b - 10 < L.rels.length) := by omega
      simp [h1, h2, h3]
    · intro ci; simp [ci.isLt]
    · intro ri
      refine ⟨ts ri, hts_nd ri, hts_mem ri, by simp [ri.isLt], fun t => ⟨?_, ?_⟩⟩
      · have h10 : 10 ≤ 10 + ri.val ∧ 10 + ri.val - 10 < L.rels.length := ⟨by omega, by omega⟩
        simp only [h10, and_self, ↓reduceDIte]
        have hri : (⟨10 + ri.val - 10, h10.2⟩ : Fin L.rels.length) = ri :=
          Fin.ext (Nat.add_sub_cancel_left 10 ri.val)
        suffices ∀ (ri' : Fin L.rels.length), ri' = ri →
            (if ht : t.val < (ts ri').length then
              db.relVal L.rels[ri'] ((L.rels_mem _).mp (List.getElem_mem ri'.isLt)) (ts ri')[t.val]
            else 0) =
            db.relVal L.rels[ri] ((L.rels_mem _).mp (List.getElem_mem ri.isLt)) (ts ri)[t] from
          this ⟨10 + ri.val - 10, h10.2⟩ hri
        rintro _ rfl
        simp only [t.isLt, ↓reduceDIte]
        rfl
      · intro j
        have har : 0 < arity L.rels[ri] := Nat.pos_of_ne_zero (by have := j.isLt; omega)
        have h10 : 10 ≤ 10 + ri.val ∧ 10 + ri.val - 10 < L.rels.length := ⟨by omega, by omega⟩
        have hri : (⟨10 + ri.val - 10, h10.2⟩ : Fin L.rels.length) = ri :=
          Fin.ext (Nat.add_sub_cancel_left 10 ri.val)
        have hne1 : 10 + ri.val ≠ 1 := by omega
        have hne2 : 10 + ri.val ≠ 2 := by omega
        have hdiv : (t.val * arity L.rels[ri] + j.val) / arity L.rels[ri] = t.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ har, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (t.val * arity L.rels[ri] + j.val) % arity L.rels[ri] = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        simp only [hne1, hne2, h10, and_self, ↓reduceIte, ↓reduceDIte]
        suffices ∀ (ri' : Fin L.rels.length), ri' = ri →
            (if har' : 0 < arity L.rels[ri'] then
              if ht : (t.val * arity L.rels[ri] + j.val) / arity L.rels[ri'] < (ts ri').length then
                ((ts ri')[(t.val * arity L.rels[ri] + j.val) / arity L.rels[ri']]
                  ⟨(t.val * arity L.rels[ri] + j.val) % arity L.rels[ri'],
                    Nat.mod_lt _ har'⟩).val
              else 0
            else 0) = ((ts ri)[t] j).val from
          this ⟨10 + ri.val - 10, h10.2⟩ hri
        rintro ri rfl
        simp only [har, hdiv, t.isLt, ↓reduceDIte]
        have hj_eq : (⟨(t.val * arity L.rels[ri] + j.val) % arity L.rels[ri],
            Nat.mod_lt _ har⟩ : Fin (arity L.rels[ri])) = j := Fin.ext hmod
        rw [hj_eq]
        have hget : (ts ri)[(t.val * arity L.rels[ri] + j.val) / arity L.rels[ri]]'(by omega) =
            (ts ri)[t] := by
          have aux : ∀ m (hm : m < (ts ri).length), m = t.val → (ts ri)[m]'hm = (ts ri)[t] := by
            rintro _ _ rfl; rfl
          exact aux _ _ hdiv
        rw [hget]

/-- A fixed finite ordering of matrix symbols and size symbols of a `MatSchema`. -/
public structure MatSchemaLayout {M S : Type*} [DecidableEq M] [DecidableEq S]
    (Sch : MatSchema M S) where
  /-- Duplicate-free list enumerating `Sch.mats`. -/
  mats : List M
  mats_nodup : mats.Nodup
  mats_mem : ∀ A, A ∈ mats ↔ A ∈ Sch.mats
  /-- Duplicate-free list enumerating `Sch.sizes`. -/
  sizes : List (SizeSym S)
  sizes_nodup : sizes.Nodup
  sizes_mem : ∀ α, α ∈ sizes ↔ α ∈ Sch.sizes

public theorem MatSchemaLayout.exists_layout {M S : Type*} [DecidableEq M] [DecidableEq S]
    (Sch : MatSchema M S) : Nonempty (MatSchemaLayout Sch) := by
  rcases Sch.mats.exists_list_nodup_eq with ⟨ms, hms_nd, hms_eq⟩
  rcases Sch.sizes.exists_list_nodup_eq with ⟨ss, hss_nd, hss_eq⟩
  exact ⟨⟨ms, hms_nd, fun A => by rw [← hms_eq, List.mem_toFinset],
          ss, hss_nd, fun α => by rw [← hss_eq, List.mem_toFinset]⟩⟩

/-- Sparse `URAM` input encoding of a `MatInstance K Sch` relative to `L : MatSchemaLayout Sch`. -/
@[expose] public noncomputable def MatInstance.sparseEncoding {K M S : Type*} [Zero K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S} (L : MatSchemaLayout Sch) :
    InputEncoding (MatInstance K Sch) K where
  size := MatInstance.size
  Encodes I σ :=
    (∀ r, σ.nReg r = 0) ∧ (∀ r, σ.kReg r = 0) ∧
    (∀ b ≥ 10 + L.mats.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) ∧
    (∀ si : Fin L.sizes.length,
      σ.nMem 1 si.val = (I.sizeVal L.sizes[si] ((L.sizes_mem _).mp (List.getElem_mem _))).val) ∧
    (∀ mi : Fin L.mats.length,
      let A := L.mats[mi]
      let hA : A ∈ Sch.mats := (L.mats_mem A).mp (List.getElem_mem _)
      ∃ ts : List (ℕ+ × ℕ+),
        ts.Nodup ∧
        (∀ p : ℕ+ × ℕ+, p ∈ ts ↔
          p.1.val ≤ I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 ∧
          p.2.val ≤ I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 ∧
          I.entry A hA p.1 p.2 ≠ 0) ∧
        σ.nMem 2 mi.val = ts.length ∧
        ∀ t : Fin ts.length,
          σ.kMem (10 + mi.val) t.val = I.entry A hA ts[t].1 ts[t].2 ∧
          σ.nMem (10 + mi.val) (t.val * 2) = ts[t].1.val ∧
          σ.nMem (10 + mi.val) (t.val * 2 + 1) = ts[t].2.val)
  nonempty I := by
    classical
    have hts : ∀ mi : Fin L.mats.length,
        ∃ ts : List (ℕ+ × ℕ+), ts.Nodup ∧
          ∀ p : ℕ+ × ℕ+, p ∈ ts ↔
            p.1.val ≤ I.dim (Sch.typeOf L.mats[mi]).1
              (Sch.type_mem _ ((L.mats_mem _).mp (List.getElem_mem _))).1 ∧
            p.2.val ≤ I.dim (Sch.typeOf L.mats[mi]).2
              (Sch.type_mem _ ((L.mats_mem _).mp (List.getElem_mem _))).2 ∧
            I.entry L.mats[mi] ((L.mats_mem _).mp (List.getElem_mem _)) p.1 p.2 ≠ 0 := by
      intro mi
      let A := L.mats[mi]
      let hA : A ∈ Sch.mats := (L.mats_mem A).mp (List.getElem_mem _)
      let S : Finset (ℕ+ × ℕ+) :=
        (Finset.univ.filter fun p :
            Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
            Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) =>
          I.matVal A hA p.1 p.2 ≠ 0).image
          (fun p => (⟨p.1.val + 1, Nat.succ_pos _⟩, ⟨p.2.val + 1, Nat.succ_pos _⟩))
      rcases S.exists_list_nodup_eq with ⟨ts, hnd, heq⟩
      refine ⟨ts, hnd, fun p => ?_⟩
      rcases p with ⟨i, j⟩
      rw [← List.mem_toFinset, heq]
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, b⟩, hne, hpeq⟩
        have hi : i.val = a.val + 1 := congrArg (fun q : ℕ+ × ℕ+ => q.1.val) hpeq.symm
        have hj : j.val = b.val + 1 := congrArg (fun q : ℕ+ × ℕ+ => q.2.val) hpeq.symm
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        have hi' : i.val - 1 < I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 := by
          rw [hi, Nat.add_sub_cancel]; exact ha_lt
        have hj' : j.val - 1 < I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 := by
          rw [hj, Nat.add_sub_cancel]; exact hb_lt
        refine ⟨by rw [hi]; exact ha_lt, by rw [hj]; exact hb_lt, ?_⟩
        change I.entry A hA i j ≠ 0
        simp only [MatInstance.entry_eq, hi', hj', ↓reduceDIte]
        have hEq : I.matVal A hA ⟨i.val - 1, hi'⟩ ⟨j.val - 1, hj'⟩ = I.matVal A hA a b := by
          congr 1 <;> exact Fin.ext (by dsimp only; omega)
        exact hEq.symm ▸ hne
      · rintro ⟨hi, hj, hne⟩
        have hip : 0 < i.val := i.pos
        have hjp : 0 < j.val := j.pos
        have hi' : i.val - 1 < I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 :=
          lt_of_lt_of_le (Nat.sub_lt hip Nat.zero_lt_one) hi
        have hj' : j.val - 1 < I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 :=
          lt_of_lt_of_le (Nat.sub_lt hjp Nat.zero_lt_one) hj
        refine ⟨(⟨i.val - 1, hi'⟩, ⟨j.val - 1, hj'⟩), ?_, ?_⟩
        · change I.entry A hA i j ≠ 0 at hne
          simp only [MatInstance.entry_eq, hi', hj', ↓reduceDIte] at hne
          exact hne
        · refine Prod.ext (PNat.eq ?_) (PNat.eq ?_)
          · exact Nat.sub_add_cancel hip
          · exact Nat.sub_add_cancel hjp
    choose ts hts_nd hts_mem using hts
    refine ⟨{
      nReg := fun _ => 0, kReg := fun _ => 0
      nMem := fun b a =>
        if b = 1 then
          if h : a < L.sizes.length then
            (I.sizeVal L.sizes[a] ((L.sizes_mem _).mp (List.getElem_mem _))).val
          else 0
        else if b = 2 then
          if h : a < L.mats.length then (ts ⟨a, h⟩).length else 0
        else if h : 10 ≤ b ∧ b - 10 < L.mats.length then
          let mi : Fin L.mats.length := ⟨b - 10, h.2⟩
          if ht : a / 2 < (ts mi).length then
            if a % 2 = 0 then (ts mi)[a / 2].1.val else (ts mi)[a / 2].2.val
          else 0
        else 0
      kMem := fun b a =>
        if h : 10 ≤ b ∧ b - 10 < L.mats.length then
          let mi : Fin L.mats.length := ⟨b - 10, h.2⟩
          if ht : a < (ts mi).length then
            I.entry L.mats[mi] ((L.mats_mem _).mp (List.getElem_mem _))
              (ts mi)[a].1 (ts mi)[a].2
          else 0
        else 0 }, ?_⟩
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · intro b hb a
      have h1 : b ≠ 1 := by omega
      have h2 : b ≠ 2 := by omega
      have h3 : ¬ (10 ≤ b ∧ b - 10 < L.mats.length) := by omega
      simp [h1, h2, h3]
    · intro si; simp [si.isLt]
    · intro mi
      refine ⟨ts mi, hts_nd mi, hts_mem mi, by simp [mi.isLt], fun t => ⟨?_, ?_, ?_⟩⟩
      · have h10 : 10 ≤ 10 + mi.val ∧ 10 + mi.val - 10 < L.mats.length := ⟨by omega, by omega⟩
        have hmi : (⟨10 + mi.val - 10, h10.2⟩ : Fin L.mats.length) = mi :=
          Fin.ext (Nat.add_sub_cancel_left 10 mi.val)
        simp only [h10, and_self, ↓reduceDIte]
        simp only [hmi, t.isLt, ↓reduceDIte]
        rfl
      · have h10 : 10 ≤ 10 + mi.val ∧ 10 + mi.val - 10 < L.mats.length := ⟨by omega, by omega⟩
        have hmi : (⟨10 + mi.val - 10, h10.2⟩ : Fin L.mats.length) = mi :=
          Fin.ext (Nat.add_sub_cancel_left 10 mi.val)
        have hne1 : 10 + mi.val ≠ 1 := by omega
        have hne2 : 10 + mi.val ≠ 2 := by omega
        have hd : t.val * 2 / 2 = t.val := by omega
        have hm : t.val * 2 % 2 = 0 := by omega
        simp only [hne1, hne2, h10, and_self, ↓reduceIte, ↓reduceDIte]
        simp only [hmi, hd, hm, t.isLt, ↓reduceIte, ↓reduceDIte]
        rfl
      · have h10 : 10 ≤ 10 + mi.val ∧ 10 + mi.val - 10 < L.mats.length := ⟨by omega, by omega⟩
        have hmi : (⟨10 + mi.val - 10, h10.2⟩ : Fin L.mats.length) = mi :=
          Fin.ext (Nat.add_sub_cancel_left 10 mi.val)
        have hne1 : 10 + mi.val ≠ 1 := by omega
        have hne2 : 10 + mi.val ≠ 2 := by omega
        have hd : (t.val * 2 + 1) / 2 = t.val := by omega
        have hm : (t.val * 2 + 1) % 2 ≠ 0 := by omega
        simp only [hne1, hne2, h10, and_self, ↓reduceIte, ↓reduceDIte]
        simp only [hmi, hd, hm, t.isLt, ↓reduceIte, ↓reduceDIte]
        rfl

/-- One iteration trace of a `URAM` enumeration iterator (`next` program) starting from state `σ`,
producing a list of `(Fin outAr → ℕ+) × K` outputs with every step bounded by `delayBound`. -/
public inductive EnumTrace {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {outAr : ℕ} (next : URAMStmt) (doneReg : ℕ) (outRegs : Fin outAr → ℕ) (outKReg : ℕ)
    (delayBound : ℕ) : URAMState K → List ((Fin outAr → ℕ+) × K) → Prop where
  | stop {σ σ' t} (hex : URAMExec ops next σ σ' t) (ht : t ≤ delayBound)
      (hdone : σ'.nReg doneReg ≠ 0) :
      EnumTrace ops next doneReg outRegs outKReg delayBound σ []
  | emit {σ σ' t rest} (hex : URAMExec ops next σ σ' t) (ht : t ≤ delayBound)
      (hnot : σ'.nReg doneReg = 0)
      (hpos : ∀ j : Fin outAr, 0 < σ'.nReg (outRegs j))
      (hrest : EnumTrace ops next doneReg outRegs outKReg delayBound σ' rest) :
      EnumTrace ops next doneReg outRegs outKReg delayBound σ
        ((fun j => ⟨σ'.nReg (outRegs j), hpos j⟩, σ'.kReg outKReg) :: rest)

/-- A `URAM` enumeration algorithm for output arity `outAr` over `ops : URAMOps K`. -/
public structure URAMEnumAlg {K : Type*} [CommSemiring K] (ops : URAMOps K) (outAr : ℕ) where
  /-- Preprocessing program executed once on the input encoding. -/
  preproc : URAMStmt
  /-- Iterator program producing the next output tuple or signaling completion. -/
  next : URAMStmt
  preproc_valid : preproc.Valid ops
  next_valid : next.Valid ops
  /-- `ℕ`-register set nonzero by `next` when enumeration terminates. -/
  doneReg : ℕ
  /-- `ℕ`-registers holding the coordinates of each emitted tuple. -/
  outRegs : Fin outAr → ℕ
  /-- `K`-register holding the semiring weight of each emitted tuple. -/
  outKReg : ℕ

/-- `EnumClass ops enc P f g`: the enumeration problem `(enc, P)` is solvable on `URAM` over `ops`
with preprocessing `O(f(‖x‖))` and delay `O(g(‖x‖))` (`appendix-upper-lower-bounds-enum-defs`). -/
@[expose] public def EnumClass {I K : Type*} [CommSemiring K] (ops : URAMOps K)
    (enc : InputEncoding I K) {outAr : ℕ}
    (P : I → Set ((Fin outAr → ℕ+) × K)) (f g : ℕ → ℕ) : Prop :=
  ∃ (A : URAMEnumAlg ops outAr) (C_p C_d : ℕ),
    ∀ (x : I) (σ_in : URAMState K), enc.Encodes x σ_in →
      ∃ σ₀ t_p outs,
        URAMExec ops A.preproc σ_in σ₀ t_p ∧
        t_p ≤ C_p * (f (enc.size x) + 1) ∧
        EnumTrace ops A.next A.doneReg A.outRegs A.outKReg (C_d * (g (enc.size x) + 1)) σ₀ outs ∧
        outs.Nodup ∧
        ∀ p, p ∈ outs ↔ p ∈ P x

/-- Linear-time preprocessing and constant-delay enumeration (`CDoLin = EnumClass(‖I‖, 1)`). -/
@[expose] public def CDOLIN {I K : Type*} [CommSemiring K] (ops : URAMOps K)
    (enc : InputEncoding I K) {outAr : ℕ}
    (P : I → Set ((Fin outAr → ℕ+) × K)) : Prop :=
  EnumClass ops enc P (fun n => n) (fun _ => 1)

/-- Query evaluation problem `Eval(Q, Voc, K) ∈ EnumClass(f, g)` for a `CQ` (independent of layout
choice by existential quantification, or relative to any `VocLayout Voc`). -/
@[expose] public def CQEvalInCDOLIN {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc) (Q : CQ arity C Voc) : Prop :=
  CDOLIN ops (Database.sparseEncoding L) (Q.ansEnum (K := K))

/-- Matrix query evaluation problem `Eval(mQ, Sch, K) ∈ CDoLin`. -/
@[expose] public def MatEvalInCDOLIN {K M S : Type*} [CommSemiring K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (ops : URAMOps K) (L : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch) : Prop :=
  CDOLIN ops (MatInstance.sparseEncoding L)
    (fun I => { p : (Fin 2 → ℕ+) × K | ((p.1 0, p.1 1), p.2) ∈ mQ.ansEnum I })

/-! ## 5. Dynamic Enumeration Algorithms & `Maintainable` -/

/-- A `URAM` dynamic enumeration algorithm over `ops` for output arity `outAr` and vocabulary
updates encoded in dedicated update-input registers (`updKindReg`, `updRelReg`, `updArgRegs`,
`updKReg`). -/
public structure URAMDynAlg {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (outAr maxRelAr : ℕ) where
  /-- Preprocessing program executed once on the initial input encoding. -/
  preproc : URAMStmt
  /-- Single-tuple update program updating the maintained data structure. -/
  update : URAMStmt
  /-- Enumeration initialization program resetting the output cursor. -/
  enumInit : URAMStmt
  /-- Enumeration step program emitting the next answer tuple or signaling completion. -/
  enumNext : URAMStmt
  preproc_valid : preproc.Valid ops
  update_valid : update.Valid ops
  enumInit_valid : enumInit.Valid ops
  enumNext_valid : enumNext.Valid ops
  /-- `ℕ`-register holding the update kind (`1` for insert, `0` for delete). -/
  updKindReg : ℕ
  /-- `ℕ`-register holding the updated relation index in `VocLayout.rels`. -/
  updRelReg : ℕ
  /-- `ℕ`-registers holding the coordinates of the updated tuple. -/
  updArgRegs : Fin maxRelAr → ℕ
  /-- `K`-register holding the inserted semiring weight. -/
  updKReg : ℕ
  /-- `ℕ`-register set nonzero by `enumNext` when enumeration terminates. -/
  doneReg : ℕ
  /-- `ℕ`-registers holding the coordinates of each emitted tuple. -/
  outRegs : Fin outAr → ℕ
  /-- `K`-register holding the semiring weight of each emitted tuple. -/
  outKReg : ℕ

/-- Load a `Database.Update K Voc` into the designated update-input registers of a `URAMDynAlg`. -/
@[expose] public noncomputable def loadDbUpdate {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (updKindReg updRelReg : ℕ) (updArgRegs : Fin maxRelAr → ℕ) (updKReg : ℕ)
    (u : Database.Update K Voc) (σ : URAMState K) : URAMState K :=
  let writeArgs : ∀ (r : R), r ∈ Voc.rels → (Fin (arity r) → ℕ+) →
      URAMState K → URAMState K := fun r hr t s =>
    { s with
      nReg := fun reg =>
        if h : ∃ j : Fin (arity r), updArgRegs ⟨j.val, lt_of_lt_of_le j.isLt (hmax r hr)⟩ = reg then
          (t (Classical.choose h)).val
        else s.nReg reg }
  match u with
  | .insert r hr t k =>
    let ri := L.rels.idxOf r
    let s1 := writeArgs r hr t σ
    ((s1.setNReg updKindReg 1).setNReg updRelReg ri).setKReg updKReg k
  | .delete r hr t =>
    let ri := L.rels.idxOf r
    let s1 := writeArgs r hr t σ
    ((s1.setNReg updKindReg 0).setNReg updRelReg ri).setKReg updKReg 0

/-- Inductive validity of a dynamic algorithm `A` on a restricted domain `ValidDb` and update set
`ValidUpd` with preprocessing `O(f(|db|))`, update `O(h(|db|))`, and delay `O(g(|db|))`. -/
@[expose] public def DynEvalClass {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc)
    (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (ValidDb : Database K Voc → Prop)
    (ValidUpd : Database.Update K Voc → Prop)
    {outAr : ℕ} (P : Database K Voc → Set ((Fin outAr → ℕ+) × K))
    (f g h : ℕ → ℕ) : Prop :=
  ∃ (A : URAMDynAlg ops outAr maxRelAr) (C_p C_u C_d : ℕ)
    (Inv : Database K Voc → URAMState K → Prop),
    -- 1. Preprocessing establishes `Inv db σ₀` in `O(f(|db|))` steps.
    (∀ db σ_in, ValidDb db → (Database.sparseEncoding L).Encodes db σ_in →
      ∃ σ₀ t_p, URAMExec ops A.preproc σ_in σ₀ t_p ∧
        t_p ≤ C_p * (f db.size + 1) ∧ Inv db σ₀) ∧
    -- 2. Update transitions `Inv db σ` to `Inv (db.applyUpdate u) σ'` in `O(h(|db|))` steps.
    (∀ db σ u, ValidDb db → ValidUpd u → Inv db σ →
      ∃ σ' t_u,
        URAMExec ops A.update
          (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
        t_u ≤ C_u * (h db.size + 1) ∧ Inv (db.applyUpdate u) σ') ∧
    -- 3. Enumeration from any `Inv db σ` succeeds with delay `O(g(|db|))` without corrupting `σ`.
    (∀ db σ, ValidDb db → Inv db σ →
      ∃ σ_e t_i outs,
        URAMExec ops A.enumInit σ σ_e t_i ∧
        t_i ≤ C_d * (g db.size + 1) ∧
        EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg (C_d * (g db.size + 1)) σ_e outs ∧
        outs.Nodup ∧
        ∀ p, p ∈ outs ↔ p ∈ P db) ∧
    -- 4. Interleaved enumeration preserves `Inv db` across `enumInit` and `enumNext`.
    (∀ db σ σ' t, ValidDb db → Inv db σ →
      (URAMExec ops A.enumInit σ σ' t ∨ URAMExec ops A.enumNext σ σ' t) → Inv db σ')

/-- Unbounded dynamic maintainability (`Maintainable = DynClass(‖db‖, 1, 1)`). -/
@[expose] public def CQMaintainable {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc)
    (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) : Prop :=
  DynEvalClass ops L maxRelAr hmax (fun _ => True) (fun _ => True)
    (Q.ansEnum (K := K)) (fun n => n) (fun _ => 1) (fun _ => 1)

/-- Bounded dynamic maintainability for a FIXED bound `M : ℕ+` (non-uniform in `M`). -/
@[expose] public def CQBoundedMaintainable {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc)
    (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (M : ℕ+) : Prop :=
  DynEvalClass ops L maxRelAr hmax (Database.ActiveDomainBounded M) (Database.Update.Bounded M)
    (Q.ansEnum (K := K)) (fun n => n) (fun _ => 1) (fun _ => 1)

/-- Uniform-in-`M` bounded dynamic maintainability: a single algorithm and fixed constants work
for every active-domain bound `M : ℕ+`. -/
@[expose] public def CQUniformBoundedMaintainable {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (L : VocLayout Voc)
    (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) : Prop :=
  ∃ (A : URAMDynAlg ops (arity Q.head) maxRelAr) (C_p C_u C_d : ℕ)
    (Inv : Database K Voc → URAMState K → Prop),
    ∀ M : ℕ+,
      (∀ db σ_in, Database.ActiveDomainBounded M db →
        (Database.sparseEncoding L).Encodes db σ_in →
        ∃ σ₀ t_p, URAMExec ops A.preproc σ_in σ₀ t_p ∧
          t_p ≤ C_p * (db.size + 1) ∧ Inv db σ₀) ∧
      (∀ db σ u, Database.ActiveDomainBounded M db → u.Bounded M → Inv db σ →
        ∃ σ' t_u,
          URAMExec ops A.update
            (loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg u σ) σ' t_u ∧
          t_u ≤ C_u ∧ Inv (db.applyUpdate u) σ') ∧
      (∀ db σ, Database.ActiveDomainBounded M db → Inv db σ →
        ∃ σ_e t_i outs,
          URAMExec ops A.enumInit σ σ_e t_i ∧ t_i ≤ C_d ∧
          EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg C_d σ_e outs ∧
          outs.Nodup ∧ ∀ p, p ∈ outs ↔ p ∈ Q.ansEnum db) ∧
      (∀ db σ σ' t, Database.ActiveDomainBounded M db → Inv db σ →
        (URAMExec ops A.enumInit σ σ' t ∨ URAMExec ops A.enumNext σ σ' t) → Inv db σ')

/-- Unbounded maintainability immediately implies uniform-in-`M` bounded maintainability. -/
public theorem CQMaintainable.toUniformBounded {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {ops : URAMOps K} {L : VocLayout Voc}
    {maxRelAr : ℕ} {hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr} {Q : CQ arity C Voc}
    (h : CQMaintainable ops L maxRelAr hmax Q) :
    CQUniformBoundedMaintainable ops L maxRelAr hmax Q := by
  rcases h with ⟨A, C_p, C_u, C_d, Inv, hp, hu, he, hpres⟩
  refine ⟨A, C_p, 2 * C_u, 2 * C_d, Inv, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro db σ_in _ henc; exact hp db σ_in trivial henc
  · intro db σ u _ _ hinv
    rcases hu db σ u trivial trivial hinv with ⟨σ', t_u, hex, ht, hinv'⟩
    exact ⟨σ', t_u, hex, by linarith, hinv'⟩
  · intro db σ _ hinv
    rcases he db σ trivial hinv with ⟨σ_e, t_i, outs, hex, ht, htr, hnd, hiff⟩
    refine ⟨σ_e, t_i, outs, hex, by linarith, ?_, hnd, hiff⟩
    have hmono : ∀ {σ' l d₁ d₂}, d₁ ≤ d₂ →
        EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg d₁ σ' l →
        EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg d₂ σ' l := by
      intro σ' l d₁ d₂ hd htr'
      induction htr' with
      | stop hx ht' hdn => exact .stop hx (le_trans ht' hd) hdn
      | emit hx ht' hdn hpos _ ih => exact .emit hx (le_trans ht' hd) hdn hpos ih
    exact hmono (by linarith) htr
  · intro db σ σ' t _ hinv hex; exact hpres db σ σ' t trivial hinv hex

/-- Matrix single-entry update (addition or deletion at `(i, j)` in matrix `A`). -/
public inductive MatUpdate (K : Type*) {M S : Type*} [DecidableEq M] [DecidableEq S]
    (Sch : MatSchema M S) where
  | addEntry (A : M) (hA : A ∈ Sch.mats) (i j : ℕ+) (k : K) : MatUpdate K Sch
  | delEntry (A : M) (hA : A ∈ Sch.mats) (i j : ℕ+) : MatUpdate K Sch

/-- Apply a single-entry update to a `MatInstance K Sch` (no-op if `(i, j)` is out of bounds). -/
@[expose] public def MatInstance.applyUpdate {K M S : Type*} [AddZeroClass K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (u : MatUpdate K Sch) : MatInstance K Sch :=
  match u with
  | .addEntry A₀ _ i j k =>
    { sizeVal := I.sizeVal, sizeVal_one := I.sizeVal_one,
      matVal := fun A hA r c =>
        if A = A₀ then
          if r.val + 1 = i.val ∧ c.val + 1 = j.val then I.matVal A hA r c + k
          else I.matVal A hA r c
        else I.matVal A hA r c }
  | .delEntry A₀ _ i j =>
    { sizeVal := I.sizeVal, sizeVal_one := I.sizeVal_one,
      matVal := fun A hA r c =>
        if A = A₀ then
          if r.val + 1 = i.val ∧ c.val + 1 = j.val then 0
          else I.matVal A hA r c
        else I.matVal A hA r c }

/-- Load a `MatUpdate K Sch` into update-input registers. -/
@[expose] public def loadMatUpdate {K M S : Type*} [Zero K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S} (L : MatSchemaLayout Sch)
    (updKindReg updMatReg updIReg updJReg updKReg : ℕ)
    (u : MatUpdate K Sch) (σ : URAMState K) : URAMState K :=
  match u with
  | .addEntry A _ i j k =>
    ((((σ.setNReg updKindReg 1).setNReg updMatReg (L.mats.idxOf A)).setNReg updIReg i.val).setNReg
      updJReg j.val).setKReg updKReg k
  | .delEntry A _ i j =>
    ((((σ.setNReg updKindReg 0).setNReg updMatReg (L.mats.idxOf A)).setNReg updIReg i.val).setNReg
      updJReg j.val).setKReg updKReg 0

/-- Dynamic maintainability `DynEval(mQ, Sch, K) ∈ Maintainable` for a `sum-MATLANG` query. -/
@[expose] public def MatMaintainable {K M S : Type*} [CommSemiring K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (ops : URAMOps K) (L : MatSchemaLayout Sch) (mQ : SumMatlangQuery M S Sch) : Prop :=
  ∃ (A : URAMDynAlg ops 2 2) (C_p C_u C_d : ℕ)
    (Inv : MatInstance K Sch → URAMState K → Prop),
    (∀ I σ_in, (MatInstance.sparseEncoding L).Encodes I σ_in →
      ∃ σ₀ t_p, URAMExec ops A.preproc σ_in σ₀ t_p ∧
        t_p ≤ C_p * (I.size + 1) ∧ Inv I σ₀) ∧
    (∀ I σ u, Inv I σ →
      ∃ σ' t_u,
        URAMExec ops A.update
          (loadMatUpdate L A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1)
            A.updKReg u σ) σ' t_u ∧
        t_u ≤ C_u ∧ Inv (I.applyUpdate u) σ') ∧
    (∀ I σ, Inv I σ →
      ∃ σ_e t_i outs,
        URAMExec ops A.enumInit σ σ_e t_i ∧ t_i ≤ C_d ∧
        EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg C_d σ_e outs ∧
        outs.Nodup ∧
        ∀ p : (Fin 2 → ℕ+) × K, p ∈ outs ↔ ((p.1 0, p.1 1), p.2) ∈ mQ.ansEnum I) ∧
    (∀ I σ σ' t, Inv I σ →
      (URAMExec ops A.enumInit σ σ' t ∨ URAMExec ops A.enumNext σ σ' t) → Inv I σ')

/-! ## 6. Sum-Maintainable Semirings on `URAM` (`sections-evaluation.tex`) -/

/-- A commutative semiring `K` (with operations `ops : URAMOps K`) is **sum-maintainable** if
there is a `URAM`-implementable data structure maintaining a family of multisets of `K` indexed by
slot `s : ℕ` (occupying `bankWidth` banks starting at bank `0`, with slot in `nReg 0` and argument
or output in `kReg 0`) supporting `init` (0-initialized), `insert`, `delete`, and `querySum` in
constant time `≤ cost`. -/
public structure SumMaintainable {K : Type*} [CommSemiring K] (ops : URAMOps K) where
  /-- Number of contiguous memory banks occupied by the data structure. -/
  bankWidth : ℕ
  /-- Constant worst-case step bound for `insProg`, `delProg`, and `sumProg`. -/
  cost : ℕ
  /-- Program inserting `kReg 0` into slot `nReg 0`. -/
  insProg : URAMStmt
  /-- Program deleting `kReg 0` from slot `nReg 0`. -/
  delProg : URAMStmt
  /-- Program writing the sum of slot `nReg 0` into `kReg 0`. -/
  sumProg : URAMStmt
  ins_valid : insProg.Valid ops
  del_valid : delProg.Valid ops
  sum_valid : sumProg.Valid ops
  ins_writesN : ∀ b ∈ insProg.writesNBank, b < bankWidth
  ins_writesK : ∀ b ∈ insProg.writesKBank, b < bankWidth
  del_writesN : ∀ b ∈ delProg.writesNBank, b < bankWidth
  del_writesK : ∀ b ∈ delProg.writesKBank, b < bankWidth
  sum_writesN : sumProg.writesNBank = ∅
  sum_writesK : sumProg.writesKBank = ∅
  /-- Representation invariant for an indexed family of multisets `M : ℕ → Multiset K`. -/
  Inv : (ℕ → Multiset K) → URAMState K → Prop
  /-- An all-zero bank region represents the empty family of multisets `fun _ => 0`. -/
  inv_empty : ∀ σ : URAMState K,
    (∀ b < bankWidth, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) → Inv (fun _ => 0) σ
  /-- `Inv` depends only on memory banks `< bankWidth` (allowing disjoint composition). -/
  inv_frame : ∀ M σ₁ σ₂,
    (∀ b < bankWidth, ∀ a, σ₁.nMem b a = σ₂.nMem b a ∧ σ₁.kMem b a = σ₂.kMem b a) →
    Inv M σ₁ → Inv M σ₂
  /-- `insProg` inserts `k = σ.kReg 0` into slot `s = σ.nReg 0` in `≤ cost` steps. -/
  ins_spec : ∀ M σ, Inv M σ →
    ∃ σ' t, URAMExec ops insProg σ σ' t ∧ t ≤ cost ∧
      Inv (Function.update M (σ.nReg 0) (σ.kReg 0 ::ₘ M (σ.nReg 0))) σ'
  /-- `delProg` deletes `k = σ.kReg 0` from slot `s = σ.nReg 0` (when `M s = k ::ₘ m'`) in `≤ cost`
  steps. -/
  del_spec : ∀ M σ, Inv M σ → ∀ m', M (σ.nReg 0) = σ.kReg 0 ::ₘ m' →
    ∃ σ' t, URAMExec ops delProg σ σ' t ∧ t ≤ cost ∧
      Inv (Function.update M (σ.nReg 0) m') σ'
  /-- `sumProg` computes `(M (σ.nReg 0)).sum` into `kReg 0` in `≤ cost` steps, preserving `Inv`. -/
  sum_spec : ∀ M σ, Inv M σ →
    ∃ σ' t, URAMExec ops sumProg σ σ' t ∧ t ≤ cost ∧
      σ'.kReg 0 = (M (σ.nReg 0)).sum ∧ Inv M σ'

/-- **Witness 1**: `BoolSemiring` is `SumMaintainable` under `URAMOps.standard BoolSemiring`
(no subtraction needed: bank `0` stores the `ℕ`-count of `1`s in each slot). -/
public noncomputable def sumMaintainable_boolSemiring :
    SumMaintainable (URAMOps.standard BoolSemiring) where
  bankWidth := 1
  cost := 10
  insProg := URAMStmt.seqList [
    .instr (.kIsZero 1 0),
    .ifnz 1 .skip (URAMStmt.seqList [
      .instr (.nLoad 2 0 0),
      .instr (.nConst 3 1),
      .instr (.nBin .add 2 2 3),
      .instr (.nStore 0 0 2)
    ])
  ]
  delProg := URAMStmt.seqList [
    .instr (.kIsZero 1 0),
    .ifnz 1 .skip (URAMStmt.seqList [
      .instr (.nLoad 2 0 0),
      .instr (.nConst 3 1),
      .instr (.nBin .sub 2 2 3),
      .instr (.nStore 0 0 2)
    ])
  ]
  sumProg := URAMStmt.seqList [
    .instr (.nLoad 1 0 0),
    .ifnz 1 (.instr (.kOne 0)) (.instr (.kZero 0))
  ]
  ins_valid := by repeat constructor
  del_valid := by repeat constructor
  sum_valid := by repeat constructor
  ins_writesN := by intro b hb; simp [
    URAMInstr.writesNBank_eq] at hb; omega
  ins_writesK := by intro b hb; simp [
    URAMInstr.writesKBank_eq] at hb
  del_writesN := by intro b hb; simp [
    URAMInstr.writesNBank_eq] at hb; omega
  del_writesK := by intro b hb; simp [
    URAMInstr.writesKBank_eq] at hb
  sum_writesN := by simp [URAMInstr.writesNBank_eq]
  sum_writesK := by simp [URAMInstr.writesKBank_eq]
  Inv M σ := ∀ s, σ.nMem 0 s = (M s).count (1 : BoolSemiring)
  inv_empty σ h0 s := by simp [(h0 0 (by omega) s).1]
  inv_frame _ _ _ heq hinv s := by rw [← (heq 0 (by omega) s).1, hinv s]
  ins_spec M σ hinv := by
    let σ₁ := (URAMInstr.kIsZero 1 0).step (URAMOps.standard BoolSemiring) σ
    rcases BoolSemiring.eq_zero_or_eq_one (σ.kReg 0) with hk | hk
    · refine ⟨σ₁, 2, .seq (.instr _ _) (.ifnz_true ?_ (.skip _)), by omega, ?_⟩
      · simp [URAMInstr.step_eq, URAMState.setNReg_eq, hk]
      · intro s'
        have hm : σ₁.nMem 0 s' = σ.nMem 0 s' := rfl
        rw [hm, hinv s']
        by_cases hs : s' = σ.nReg 0
        · subst hs
          rw [Function.update_self, hk, Multiset.count_cons_of_ne (show (1 : BoolSemiring) ≠ 0 by
            exact one_ne_zero)]
        · rw [Function.update_of_ne hs]
    · have hk1 : σ.kReg 0 ≠ 0 := by rw [hk]; exact one_ne_zero
      let σ₂ := (URAMInstr.nLoad 2 0 0).step (URAMOps.standard BoolSemiring) σ₁
      let σ₃ := (URAMInstr.nConst 3 1).step (URAMOps.standard BoolSemiring) σ₂
      let σ₄ := (URAMInstr.nBin .add 2 2 3).step (URAMOps.standard BoolSemiring) σ₃
      let σ₅ := (URAMInstr.nStore 0 0 2).step (URAMOps.standard BoolSemiring) σ₄
      refine ⟨σ₅, 6, .seq (.instr _ _) (.ifnz_false ?_
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))), by omega, ?_⟩
      · simp [URAMInstr.step_eq, URAMState.setNReg_eq, hk1]
      · intro s'
        simp only [σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNMem_eq,
          URAMState.setNReg_eq,
          NBinOp.eval_eq, Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega),
          Function.update_of_ne (show (0 : ℕ) ≠ 2 by omega),
          Function.update_of_ne (show (0 : ℕ) ≠ 3 by omega),
          Function.update_of_ne (show (2 : ℕ) ≠ 3 by omega)]
        by_cases hs : s' = σ.nReg 0
        · subst hs; rw [Function.update_self, Function.update_self, hk, Multiset.count_cons_self,
            hinv]
        · rw [Function.update_of_ne hs, Function.update_of_ne hs, hinv]
  del_spec M σ hinv m' hm' := by
    let σ₁ := (URAMInstr.kIsZero 1 0).step (URAMOps.standard BoolSemiring) σ
    rcases BoolSemiring.eq_zero_or_eq_one (σ.kReg 0) with hk | hk
    · refine ⟨σ₁, 2, .seq (.instr _ _) (.ifnz_true ?_ (.skip _)), by omega, ?_⟩
      · simp [URAMInstr.step_eq, URAMState.setNReg_eq, hk]
      · intro s'
        have hm : σ₁.nMem 0 s' = σ.nMem 0 s' := rfl
        rw [hm, hinv s']
        by_cases hs : s' = σ.nReg 0
        · subst hs
          rw [Function.update_self, hm', hk,
            Multiset.count_cons_of_ne (show (1 : BoolSemiring) ≠ 0 by exact one_ne_zero)]
        · rw [Function.update_of_ne hs]
    · have hk1 : σ.kReg 0 ≠ 0 := by rw [hk]; exact one_ne_zero
      let σ₂ := (URAMInstr.nLoad 2 0 0).step (URAMOps.standard BoolSemiring) σ₁
      let σ₃ := (URAMInstr.nConst 3 1).step (URAMOps.standard BoolSemiring) σ₂
      let σ₄ := (URAMInstr.nBin .sub 2 2 3).step (URAMOps.standard BoolSemiring) σ₃
      let σ₅ := (URAMInstr.nStore 0 0 2).step (URAMOps.standard BoolSemiring) σ₄
      refine ⟨σ₅, 6, .seq (.instr _ _) (.ifnz_false ?_
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))), by omega, ?_⟩
      · simp [URAMInstr.step_eq, URAMState.setNReg_eq, hk1]
      · intro s'
        simp only [σ₅, σ₄, σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setNMem_eq,
          URAMState.setNReg_eq,
          NBinOp.eval_eq, Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega),
          Function.update_of_ne (show (0 : ℕ) ≠ 2 by omega),
          Function.update_of_ne (show (0 : ℕ) ≠ 3 by omega),
          Function.update_of_ne (show (2 : ℕ) ≠ 3 by omega)]
        by_cases hs : s' = σ.nReg 0
        · subst hs
          rw [Function.update_self, Function.update_self, hinv, hm', hk, Multiset.count_cons_self]
          omega
        · rw [Function.update_of_ne hs, Function.update_of_ne hs, hinv]
  sum_spec M σ hinv := by
    let σ₁ := (URAMInstr.nLoad 1 0 0).step (URAMOps.standard BoolSemiring) σ
    have hcnt : σ₁.nReg 1 = (M (σ.nReg 0)).count (1 : BoolSemiring) := by
      simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hinv]
    have hsum_iff : (M (σ.nReg 0)).sum = 0 ↔ (M (σ.nReg 0)).count (1 : BoolSemiring) = 0 := by
      have haux : ∀ m : Multiset BoolSemiring, m.sum = 0 ↔ m.count 1 = 0 := by
        intro m; induction m using Multiset.induction with
        | empty => simp
        | cons a m ih =>
          rcases BoolSemiring.eq_zero_or_eq_one a with rfl | rfl
          · simp [Multiset.count_cons_of_ne, ih]
          · simp [Multiset.count_cons_self, BoolSemiring.ext_iff]
      exact haux _
    by_cases hc : σ₁.nReg 1 = 0
    · refine ⟨(URAMInstr.kZero 0).step _ σ₁, 3,
        .seq (.instr _ _) (.ifnz_false hc (.instr _ _)), by omega, ?_, hinv⟩
      rw [hcnt] at hc
      simp [URAMInstr.step_eq, URAMState.setKReg_eq, hsum_iff.mpr hc]
    · refine ⟨(URAMInstr.kOne 0).step _ σ₁, 3,
        .seq (.instr _ _) (.ifnz_true hc (.instr _ _)), by omega, ?_, hinv⟩
      rw [hcnt] at hc
      have hne : (M (σ.nReg 0)).sum ≠ 0 := fun h0 => hc (hsum_iff.mp h0)
      rw [(BoolSemiring.ne_zero_iff_eq_one _).mp hne]
      simp [URAMInstr.step_eq, URAMState.setKReg_eq]

/-- **Witness 2**: Every `CommRing K` (in particular `ℤ` and `ℝ`) is `SumMaintainable` under
`URAMOps.withSub K` (bank `0` stores the running sum directly). -/
public noncomputable def sumMaintainable_commRing (K : Type*) [CommRing K] :
    SumMaintainable (URAMOps.withSub K) where
  bankWidth := 1
  cost := 4
  insProg := URAMStmt.seqList [
    .instr (.kLoad 1 0 0),
    .instr (.kAdd 1 1 0),
    .instr (.kStore 0 0 1)
  ]
  delProg := URAMStmt.seqList [
    .instr (.kLoad 1 0 0),
    .instr (.kExtra 0 1 1 0),
    .instr (.kStore 0 0 1)
  ]
  sumProg := .instr (.kLoad 0 0 0)
  ins_valid := by repeat constructor
  del_valid := by
    refine ⟨trivial, ?_, trivial⟩
    simp [URAMInstr.Valid_eq, URAMOps.withSub_eq]
  sum_valid := trivial
  ins_writesN := by simp [URAMInstr.writesNBank_eq]
  ins_writesK := by intro b hb; simp [
    URAMInstr.writesKBank_eq] at hb; omega
  del_writesN := by simp [URAMInstr.writesNBank_eq]
  del_writesK := by intro b hb; simp [
    URAMInstr.writesKBank_eq] at hb; omega
  sum_writesN := by simp [URAMInstr.writesNBank_eq]
  sum_writesK := by simp [URAMInstr.writesKBank_eq]
  Inv M σ := ∀ s, σ.kMem 0 s = (M s).sum
  inv_empty σ h0 s := by simp [(h0 0 (by omega) s).2]
  inv_frame _ _ _ heq hinv s := by rw [← (heq 0 (by omega) s).2, hinv s]
  ins_spec M σ hinv := by
    let σ₁ := (URAMInstr.kLoad 1 0 0).step (URAMOps.withSub K) σ
    let σ₂ := (URAMInstr.kAdd 1 1 0).step (URAMOps.withSub K) σ₁
    let σ₃ := (URAMInstr.kStore 0 0 1).step (URAMOps.withSub K) σ₂
    refine ⟨σ₃, 3, .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)), by omega, fun s' => ?_⟩
    simp only [σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq,
      Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)]
    by_cases hs : s' = σ.nReg 0
    · subst hs; simp [hinv, Function.update_self, add_comm]
    · simp [hs, hinv]
  del_spec M σ hinv m' hm' := by
    let σ₁ := (URAMInstr.kLoad 1 0 0).step (URAMOps.withSub K) σ
    let σ₂ := (URAMInstr.kExtra 0 1 1 0).step (URAMOps.withSub K) σ₁
    let σ₃ := (URAMInstr.kStore 0 0 1).step (URAMOps.withSub K) σ₂
    refine ⟨σ₃, 3, .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)), by omega, fun s' => ?_⟩
    have hσ₂ : σ₂ = σ₁.setKReg 1 (σ₁.kReg 1 - σ₁.kReg 0) := by
      simp [σ₂, URAMInstr.step_eq, URAMOps.withSub_eq]; rfl
    rw [show σ₃ = σ₂.setKMem 0 (σ₂.nReg 0) (σ₂.kReg 1) from rfl, hσ₂]
    simp only [σ₁, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq,
      Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)]
    by_cases hs : s' = σ.nReg 0
    · subst hs
      rw [Function.update_self, Function.update_self, hinv, hm', Multiset.sum_cons,
        add_sub_cancel_left]
    · rw [Function.update_of_ne hs, Function.update_of_ne hs, hinv]
  sum_spec M σ hinv :=
    ⟨(URAMInstr.kLoad 0 0 0).step _ σ, 1, .instr _ _, by omega,
      by simp [URAMInstr.step_eq, URAMState.setKReg_eq, hinv], hinv⟩

/-- **Witness 3**: `ℕ` is `SumMaintainable` under `URAMOps.withSub ℕ` (exact same 3-instruction
running-sum data structure, using `Nat.add_sub_cancel_left` when `M s = k ::ₘ m'`). -/
public noncomputable def sumMaintainable_nat : SumMaintainable (URAMOps.withSub ℕ) where
  bankWidth := 1
  cost := 4
  insProg := URAMStmt.seqList [
    .instr (.kLoad 1 0 0),
    .instr (.kAdd 1 1 0),
    .instr (.kStore 0 0 1)
  ]
  delProg := URAMStmt.seqList [
    .instr (.kLoad 1 0 0),
    .instr (.kExtra 0 1 1 0),
    .instr (.kStore 0 0 1)
  ]
  sumProg := .instr (.kLoad 0 0 0)
  ins_valid := by repeat constructor
  del_valid := by
    refine ⟨trivial, ?_, trivial⟩
    simp [URAMInstr.Valid_eq, URAMOps.withSub_eq]
  sum_valid := trivial
  ins_writesN := by simp [URAMInstr.writesNBank_eq]
  ins_writesK := by intro b hb; simp [
    URAMInstr.writesKBank_eq] at hb; omega
  del_writesN := by simp [URAMInstr.writesNBank_eq]
  del_writesK := by intro b hb; simp [
    URAMInstr.writesKBank_eq] at hb; omega
  sum_writesN := by simp [URAMInstr.writesNBank_eq]
  sum_writesK := by simp [URAMInstr.writesKBank_eq]
  Inv M σ := ∀ s, σ.kMem 0 s = (M s).sum
  inv_empty σ h0 s := by simp [(h0 0 (by omega) s).2]
  inv_frame _ _ _ heq hinv s := by rw [← (heq 0 (by omega) s).2, hinv s]
  ins_spec M σ hinv := by
    let σ₁ := (URAMInstr.kLoad 1 0 0).step (URAMOps.withSub ℕ) σ
    let σ₂ := (URAMInstr.kAdd 1 1 0).step (URAMOps.withSub ℕ) σ₁
    let σ₃ := (URAMInstr.kStore 0 0 1).step (URAMOps.withSub ℕ) σ₂
    refine ⟨σ₃, 3, .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)), by omega, fun s' => ?_⟩
    simp only [σ₃, σ₂, σ₁, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq,
      Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)]
    by_cases hs : s' = σ.nReg 0
    · subst hs; simp [hinv, Function.update_self, add_comm]
    · simp [hs, hinv]
  del_spec M σ hinv m' hm' := by
    let σ₁ := (URAMInstr.kLoad 1 0 0).step (URAMOps.withSub ℕ) σ
    let σ₂ := (URAMInstr.kExtra 0 1 1 0).step (URAMOps.withSub ℕ) σ₁
    let σ₃ := (URAMInstr.kStore 0 0 1).step (URAMOps.withSub ℕ) σ₂
    refine ⟨σ₃, 3, .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)), by omega, fun s' => ?_⟩
    have hσ₂ : σ₂ = σ₁.setKReg 1 (σ₁.kReg 1 - σ₁.kReg 0) := by
      simp [σ₂, URAMInstr.step_eq, URAMOps.withSub_eq]; rfl
    rw [show σ₃ = σ₂.setKMem 0 (σ₂.nReg 0) (σ₂.kReg 1) from rfl, hσ₂]
    simp only [σ₁, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq,
      Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)]
    by_cases hs : s' = σ.nReg 0
    · subst hs
      rw [Function.update_self, Function.update_self, hinv, hm', Multiset.sum_cons,
        Nat.add_sub_cancel_left]
    · rw [Function.update_of_ne hs, Function.update_of_ne hs, hinv]
  sum_spec M σ hinv :=
    ⟨(URAMInstr.kLoad 0 0 0).step _ σ, 1, .instr _ _, by omega,
      by simp [URAMInstr.step_eq, URAMState.setKReg_eq, hinv], hinv⟩

/-! ## 7. Fine-Grained Complexity Conjectures on `URAM` -/

/-- Sparse Boolean Matrix Multiplication instance: two finite sets of nonzero coordinates. -/
public structure SparseBMMInst where
  /-- Nonzero entry coordinates of the left Boolean matrix `A`. -/
  A : Finset (ℕ+ × ℕ+)
  /-- Nonzero entry coordinates of the right Boolean matrix `B`. -/
  B : Finset (ℕ+ × ℕ+)

/-- Nonzero entries of the Boolean matrix product `A · B`. -/
@[expose] public def SparseBMMInst.prod (inst : SparseBMMInst) : Finset (ℕ+ × ℕ+) :=
  (inst.A.biUnion fun a => (inst.B.filter fun b => a.2 = b.1).image fun b => (a.1, b.2))

/-- Sparse `URAM` input encoding of a `SparseBMMInst` (bank 1 = `A`, bank 2 = `B`). -/
@[expose] public def SparseBMMInst.encoding : InputEncoding SparseBMMInst BoolSemiring where
  size inst := inst.A.card + inst.B.card
  Encodes inst σ :=
    (∀ r, σ.nReg r = 0) ∧ (∀ r, σ.kReg r = 0) ∧
    (∀ b ≥ 10, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) ∧
    ∃ lA lB : List (ℕ+ × ℕ+),
      lA.Nodup ∧ (∀ p, p ∈ lA ↔ p ∈ inst.A) ∧
      lB.Nodup ∧ (∀ p, p ∈ lB ↔ p ∈ inst.B) ∧
      σ.nMem 2 0 = lA.length ∧ σ.nMem 2 1 = lB.length ∧
      (∀ t : Fin lA.length,
        σ.nMem 3 (t.val * 2) = lA[t].1.val ∧ σ.nMem 3 (t.val * 2 + 1) = lA[t].2.val) ∧
      (∀ t : Fin lB.length,
        σ.nMem 4 (t.val * 2) = lB[t].1.val ∧ σ.nMem 4 (t.val * 2 + 1) = lB[t].2.val)
  nonempty inst := by
    rcases inst.A.exists_list_nodup_eq with ⟨lA, hA_nd, hA_eq⟩
    rcases inst.B.exists_list_nodup_eq with ⟨lB, hB_nd, hB_eq⟩
    refine ⟨{
      nReg := fun _ => 0, kReg := fun _ => 0, kMem := fun _ _ => 0
      nMem := fun b a =>
        if b = 2 then if a = 0 then lA.length else if a = 1 then lB.length else 0
        else if b = 3 then
          if h : a / 2 < lA.length then if a % 2 = 0 then lA[a / 2].1.val else lA[a / 2].2.val
          else 0
        else if b = 4 then
          if h : a / 2 < lB.length then if a % 2 = 0 then lB[a / 2].1.val else lB[a / 2].2.val
          else 0
        else 0 }, fun _ => rfl, fun _ => rfl, ?_, lA, lB, hA_nd, ?_, hB_nd, ?_, rfl, rfl, ?_, ?_⟩
    · intro b hb a
      have h2 : b ≠ 2 := by omega
      have h3 : b ≠ 3 := by omega
      have h4 : b ≠ 4 := by omega
      simp [h2, h3, h4]
    · intro p; rw [← hA_eq, List.mem_toFinset]
    · intro p; rw [← hB_eq, List.mem_toFinset]
    · intro t
      have hd0 : t.val * 2 / 2 = t.val := by omega
      have hm0 : t.val * 2 % 2 = 0 := by omega
      have hd1 : (t.val * 2 + 1) / 2 = t.val := by omega
      exact ⟨by simp [hd0, hm0, t.isLt], by simp [hd1, t.isLt]⟩
    · intro t
      have hd0 : t.val * 2 / 2 = t.val := by omega
      have hm0 : t.val * 2 % 2 = 0 := by omega
      have hd1 : (t.val * 2 + 1) / 2 = t.val := by omega
      exact ⟨by simp [hd0, hm0, t.isLt], by simp [hd1, t.isLt]⟩

/-- **Sparse Boolean Matrix Multiplication Conjecture** (`appendix-upper-lower-bounds-enum-defs`):
No `URAM` algorithm computes the sparse Boolean matrix product `A · B` in total time
`O(|A| + |B| + |A · B|)`. -/
@[expose] public def SparseBMMConjecture : Prop :=
  ¬ ∃ (prog : URAMStmt) (C outLenBank outPairBank : ℕ),
      prog.Valid (URAMOps.standard BoolSemiring) ∧
      ∀ (inst : SparseBMMInst) (σ_in : URAMState BoolSemiring),
        SparseBMMInst.encoding.Encodes inst σ_in →
        ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) prog σ_in σ' t ∧
          t ≤ C * (inst.A.card + inst.B.card + inst.prod.card + 1) ∧
          let m := σ'.nMem outLenBank 0
          ∃ outs : List (ℕ+ × ℕ+),
            outs.length = m ∧ outs.Nodup ∧ (∀ p, p ∈ outs ↔ p ∈ inst.prod) ∧
            ∀ idx : Fin outs.length,
              σ'.nMem outPairBank (idx.val * 2) = outs[idx].1.val ∧
              σ'.nMem outPairBank (idx.val * 2 + 1) = outs[idx].2.val

/-- Directed graph instance for Triangle Detection. -/
public structure DigraphInst where
  /-- Directed edge set of the graph instance. -/
  edges : Finset (ℕ+ × ℕ+)

/-- `G` has a directed triangle `(a, b), (b, c), (c, a)`. -/
@[expose] public def DigraphInst.hasTriangle (G : DigraphInst) : Prop :=
  ∃ a b c : ℕ+, (a, b) ∈ G.edges ∧ (b, c) ∈ G.edges ∧ (c, a) ∈ G.edges

/-- Sparse `URAM` encoding of a `DigraphInst`. -/
@[expose] public def DigraphInst.encoding : InputEncoding DigraphInst BoolSemiring where
  size G := G.edges.card
  Encodes G σ :=
    (∀ r, σ.nReg r = 0) ∧ (∀ r, σ.kReg r = 0) ∧
    (∀ b ≥ 10, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) ∧
    ∃ lE : List (ℕ+ × ℕ+),
      lE.Nodup ∧ (∀ e, e ∈ lE ↔ e ∈ G.edges) ∧
      σ.nMem 2 0 = lE.length ∧
      ∀ t : Fin lE.length,
        σ.nMem 3 (t.val * 2) = lE[t].1.val ∧ σ.nMem 3 (t.val * 2 + 1) = lE[t].2.val
  nonempty G := by
    rcases G.edges.exists_list_nodup_eq with ⟨lE, hnd, heq⟩
    refine ⟨{
      nReg := fun _ => 0, kReg := fun _ => 0, kMem := fun _ _ => 0
      nMem := fun b a =>
        if b = 2 then if a = 0 then lE.length else 0
        else if b = 3 then
          if h : a / 2 < lE.length then if a % 2 = 0 then lE[a / 2].1.val else lE[a / 2].2.val
          else 0
        else 0 }, fun _ => rfl, fun _ => rfl, ?_, lE, hnd, ?_, rfl, ?_⟩
    · intro b hb a
      have h2 : b ≠ 2 := by omega
      have h3 : b ≠ 3 := by omega
      simp [h2, h3]
    · intro e; rw [← heq, List.mem_toFinset]
    · intro t
      have hd0 : t.val * 2 / 2 = t.val := by omega
      have hm0 : t.val * 2 % 2 = 0 := by omega
      have hd1 : (t.val * 2 + 1) / 2 = t.val := by omega
      exact ⟨by simp [hd0, hm0, t.isLt], by simp [hd1, t.isLt]⟩

/-- **Triangle Detection Conjecture**: No `URAM` algorithm decides directed triangle existence in
linear time `O(|E|)`. -/
@[expose] public def TriangleDetectionConjecture : Prop :=
  ¬ ∃ (prog : URAMStmt) (C ansReg : ℕ),
      prog.Valid (URAMOps.standard BoolSemiring) ∧
      ∀ (G : DigraphInst) (σ_in : URAMState BoolSemiring),
        DigraphInst.encoding.Encodes G σ_in →
        ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) prog σ_in σ' t ∧
          t ≤ C * (G.edges.card + 1) ∧
          (σ'.nReg ansReg ≠ 0 ↔ G.hasTriangle)

/-- `k`-uniform hypergraph instance for `(k, k+1)`-Hyperclique detection (`k ≥ 3`). -/
public structure HypergraphInst (k : ℕ) where
  /-- Set of `k`-ary hyperedges of the hypergraph instance. -/
  edges : Finset (Fin k → ℕ+)

/-- `H` contains a `(k, k+1)`-hyperclique: a tuple `v : Fin (k + 1) → ℕ+` such that for every
omitted vertex `i : Fin (k + 1)`, the remaining `k`-tuple `v ∘ i.succAbove` belongs to `H.edges`. -/
@[expose] public def HypergraphInst.hasHyperclique {k : ℕ} (H : HypergraphInst k) : Prop :=
  ∃ v : Fin (k + 1) → ℕ+, ∀ i : Fin (k + 1), (fun j : Fin k => v (i.succAbove j)) ∈ H.edges

/-- Sparse `URAM` encoding of a `k`-uniform `HypergraphInst k`. -/
@[expose] public def HypergraphInst.encoding (k : ℕ) (hk : 0 < k) :
    InputEncoding (HypergraphInst k) BoolSemiring where
  size H := H.edges.card
  Encodes H σ :=
    (∀ r, σ.nReg r = 0) ∧ (∀ r, σ.kReg r = 0) ∧
    (∀ b ≥ 10, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) ∧
    ∃ lH : List (Fin k → ℕ+),
      lH.Nodup ∧ (∀ e, e ∈ lH ↔ e ∈ H.edges) ∧
      σ.nMem 2 0 = lH.length ∧
      ∀ (t : Fin lH.length) (j : Fin k), σ.nMem 3 (t.val * k + j.val) = (lH[t] j).val
  nonempty H := by
    rcases H.edges.exists_list_nodup_eq with ⟨lH, hnd, heq⟩
    refine ⟨{
      nReg := fun _ => 0, kReg := fun _ => 0, kMem := fun _ _ => 0
      nMem := fun b a =>
        if b = 2 then if a = 0 then lH.length else 0
        else if b = 3 then
          if h : a / k < lH.length then (lH[a / k] ⟨a % k, Nat.mod_lt a hk⟩).val else 0
        else 0 }, fun _ => rfl, fun _ => rfl, ?_, lH, hnd, ?_, rfl, ?_⟩
    · intro b hb a
      have h2 : b ≠ 2 := by omega
      have h3 : b ≠ 3 := by omega
      simp [h2, h3]
    · intro e; rw [← heq, List.mem_toFinset]
    · intro t j
      have hdiv : (t.val * k + j.val) / k = t.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (t.val * k + j.val) % k = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hdiv, t.isLt, ↓reduceDIte]
      have hj_eq : (⟨(t.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
      rw [hj_eq]
      have hget : lH[(t.val * k + j.val) / k]'(by omega) = lH[t] := by
        simp [hdiv]
      rw [hget]

/-- **`(k, k+1)`-Hyperclique Conjecture** (`k ≥ 3`): No `URAM` algorithm decides whether a
`k`-uniform hypergraph contains a `(k, k+1)`-hyperclique in linear time `O(|H|)`. -/
@[expose] public def HypercliqueConjecture (k : ℕ) (hk : 3 ≤ k) : Prop :=
  ¬ ∃ (prog : URAMStmt) (C ansReg : ℕ),
      prog.Valid (URAMOps.standard BoolSemiring) ∧
      ∀ (H : HypergraphInst k) (σ_in : URAMState BoolSemiring),
        (HypergraphInst.encoding k (by omega)).Encodes H σ_in →
        ∃ σ' t, URAMExec (URAMOps.standard BoolSemiring) prog σ_in σ' t ∧
          t ≤ C * (H.edges.card + 1) ∧
          (σ'.nReg ansReg ≠ 0 ↔ H.hasHyperclique)

/-- **Online Boolean Matrix-Vector Multiplication (`OMv`) Conjecture**
(Henzinger–Krinninger–Nanongkai–Saranurak 2015 / `sections-evaluation.tex`):
For every rational exponent `p / q < 3` (i.e., `q > 0` and `p < 3 * q`), no `URAM` algorithm
preprocesses an `n × n` Boolean matrix `M` (in `nMem 1`) and answers `n` online Boolean
matrix-vector multiplication queries `v_t ↦ M v_t` (input in `nMem 2`, output in `nMem 3`) in
total time `T` satisfying `T ^ q ≤ C * (n ^ p + 1)` (i.e., `T = O(n ^ (p / q))`).
In particular, taking `p = 2, q = 1` rules out `O(n²)` total time. -/
@[expose] public def OMvConjecture : Prop :=
  ∀ (p q : ℕ), 0 < q → p < 3 * q →
  ¬ ∃ (preproc query : URAMStmt) (C : ℕ),
      preproc.Valid (URAMOps.standard BoolSemiring) ∧
      query.Valid (URAMOps.standard BoolSemiring) ∧
      ∀ (n : ℕ) (M : Fin n → Fin n → Bool) (vs : Fin n → Fin n → Bool),
        let σ_init : URAMState BoolSemiring :=
          { nReg := fun r => if r = 0 then n else 0
            kReg := fun _ => 0
            kMem := fun _ _ => 0
            nMem := fun b a =>
              if b = 1 then
                if h : a / n < n ∧ a % n < n then if M ⟨a / n, h.1⟩ ⟨a % n, h.2⟩ then 1 else 0
                else 0
              else 0 }
        ∃ (σ₀ : URAMState BoolSemiring) (t_p : ℕ)
          (σs : Fin (n + 1) → URAMState BoolSemiring) (ts : Fin n → ℕ),
          URAMExec (URAMOps.standard BoolSemiring) preproc σ_init σ₀ t_p ∧
          σs 0 = σ₀ ∧
          (∀ round : Fin n,
            let σ_in := { σs round.castSucc with
              nMem := Function.update (σs round.castSucc).nMem 2
                (fun j => if hj : j < n then if vs round ⟨j, hj⟩ then 1 else 0 else 0) }
            URAMExec (URAMOps.standard BoolSemiring) query σ_in (σs round.succ) (ts round) ∧
            ∀ i : Fin n,
              ((σs round.succ).nMem 3 i.val ≠ 0 ↔
                ∃ j : Fin n, M i j = true ∧ vs round j = true)) ∧
          (t_p + ∑ r : Fin n, ts r) ^ q ≤ C * (n ^ p + 1)

/-! ## 8. Public Semantic API Lemmas -/

public theorem FOQuery.ansEnum_eq {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : FOQuery arity C Voc) (db : Database K Voc) :
    Q.ansEnum db = { p | Q.evalHead db p.1 = p.2 ∧ p.2 ≠ 0 } := rfl

public theorem CQ.ansEnum_eq {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) (db : Database K Voc) :
    Q.ansEnum db = Q.toFOQuery.ansEnum db := rfl

public theorem SumMatlangQuery.ansEnum_eq {K M S : Type*} [CommSemiring K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (mQ : SumMatlangQuery M S Sch) (I : MatInstance K Sch) :
    mQ.ansEnum I =
      { p | p.1.1 ≤ I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 ∧
            p.1.2 ≤ I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 ∧
            mQ.body.evalEntry I (fun _ _ => 0) p.1.1 p.1.2 = p.2 ∧ p.2 ≠ 0 } := rfl

public theorem Database.sparseEncoding_size {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (L : VocLayout Voc)
    (db : Database K Voc) :
    (Database.sparseEncoding L).size db = db.size := rfl

public theorem Database.sparseEncoding_encodes_eq {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (L : VocLayout Voc)
    (db : Database K Voc) (σ : URAMState K) :
    (Database.sparseEncoding L).Encodes db σ =
      ((∀ r, σ.nReg r = 0) ∧ (∀ r, σ.kReg r = 0) ∧
      (∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) ∧
      (∀ ci : Fin L.consts.length,
        σ.nMem 1 ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
      (∀ ri : Fin L.rels.length,
        let r := L.rels[ri]
        let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
        ∃ ts : List (Fin (arity r) → ℕ+),
          ts.Nodup ∧
          (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
          σ.nMem 2 ri.val = ts.length ∧
          ∀ t : Fin ts.length,
            σ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
            ∀ j : Fin (arity r),
              σ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val)) := rfl

public theorem loadDbUpdate_eq {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (updKindReg updRelReg : ℕ) (updArgRegs : Fin maxRelAr → ℕ) (updKReg : ℕ)
    (u : Database.Update K Voc) (σ : URAMState K) :
    loadDbUpdate L hmax updKindReg updRelReg updArgRegs updKReg u σ =
      let writeArgs : ∀ (r : R), r ∈ Voc.rels → (Fin (arity r) → ℕ+) →
          URAMState K → URAMState K := fun r hr t s =>
        { s with
          nReg := fun reg =>
            if h : ∃ j : Fin (arity r),
                updArgRegs ⟨j.val, lt_of_lt_of_le j.isLt (hmax r hr)⟩ = reg then
              (t (Classical.choose h)).val
            else s.nReg reg }
      match u with
      | .insert r hr t k =>
        let ri := L.rels.idxOf r
        let s1 := writeArgs r hr t σ
        ((s1.setNReg updKindReg 1).setNReg updRelReg ri).setKReg updKReg k
      | .delete r hr t =>
        let ri := L.rels.idxOf r
        let s1 := writeArgs r hr t σ
        ((s1.setNReg updKindReg 0).setNReg updRelReg ri).setKReg updKReg 0 := rfl

public theorem MatInstance.applyUpdate_eq {K M S : Type*} [AddZeroClass K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (u : MatUpdate K Sch) :
    I.applyUpdate u = match u with
      | .addEntry A₀ _ i j k =>
        { sizeVal := I.sizeVal, sizeVal_one := I.sizeVal_one,
          matVal := fun A hA r c =>
            if A = A₀ then
              if r.val + 1 = i.val ∧ c.val + 1 = j.val then I.matVal A hA r c + k
              else I.matVal A hA r c
            else I.matVal A hA r c }
      | .delEntry A₀ _ i j =>
        { sizeVal := I.sizeVal, sizeVal_one := I.sizeVal_one,
          matVal := fun A hA r c =>
            if A = A₀ then
              if r.val + 1 = i.val ∧ c.val + 1 = j.val then 0
              else I.matVal A hA r c
            else I.matVal A hA r c } := rfl

public theorem loadMatUpdate_eq {K M S : Type*} [Zero K]
    [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S} (L : MatSchemaLayout Sch)
    (updKindReg updMatReg updIReg updJReg updKReg : ℕ)
    (u : MatUpdate K Sch) (σ : URAMState K) :
    loadMatUpdate L updKindReg updMatReg updIReg updJReg updKReg u σ = match u with
      | .addEntry A _ i j k =>
        ((((σ.setNReg updKindReg 1).setNReg updMatReg (L.mats.idxOf A)).setNReg
          updIReg i.val).setNReg updJReg j.val).setKReg updKReg k
      | .delEntry A _ i j =>
        ((((σ.setNReg updKindReg 0).setNReg updMatReg (L.mats.idxOf A)).setNReg
          updIReg i.val).setNReg updJReg j.val).setKReg updKReg 0 := rfl

end

end Papers.arxiv_2310_04118
