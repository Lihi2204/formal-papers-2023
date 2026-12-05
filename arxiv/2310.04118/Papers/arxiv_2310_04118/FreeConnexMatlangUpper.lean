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


public import Papers.arxiv_2310_04118.FreeConnexUpper
public import Papers.arxiv_2310_04118.FreeConnexMatlang

import Mathlib.Tactic.Linarith

/-!
# Free-Connex `fc-MATLANG` Upper Bound (`theo:free-connex-upper-bound-body`)

Lifts `theo_free_connex_upper_bound` to `fc-MATLANG` queries via the zero-overhead
`MatSchema.binaryEncoding` / `MatSchemaLayout.toBinaryVocLayout` equivalence.
-/

namespace Papers.arxiv_2310_04118

public section


/-! ## 3. `fc-MATLANG` `CDoLin` Upper Bound (`theo:free-connex-upper-bound-body`) -/

section FcMatlangUpper

/-- Canonical bijection `SizeSym S → ConstSym S`. -/
@[expose] public def SizeSym.toConstSym {S : Type*} : SizeSym S → ConstSym S
  | .one => .one | .sym s => .sym s

/-- Canonical bijection `ConstSym S → SizeSym S`. -/
@[expose] public def ConstSym.toSizeSym {S : Type*} : ConstSym S → SizeSym S
  | .one => .one | .sym s => .sym s

public theorem sizeToConst_leftInv {S : Type*} (α : SizeSym S) : α.toConstSym.toSizeSym = α := by
  cases α <;> rfl

public theorem constToSize_leftInv {S : Type*} (c : ConstSym S) : c.toSizeSym.toConstSym = c := by
  cases c <;> rfl

variable {M S : Type*} [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}

/-- Canonical all-binary relational vocabulary `Voc_Sch` directly mirroring `Sch : MatSchema M S`
with `R := M`, `C := S`, `arity := fun _ => 2`. -/
@[expose] public def MatSchema.toBinaryVoc (Sch : MatSchema M S) : Vocab (fun _ : M => 2) S where
  rels := Sch.mats
  consts := Sch.sizes.image SizeSym.toConstSym
  one_mem := Finset.mem_image.mpr ⟨.one, Sch.one_mem, rfl⟩

/-- Canonical `SchemaEncoding` between `Sch` and `Sch.toBinaryVoc`. -/
@[expose] public def MatSchema.binaryEncoding (Sch : MatSchema M S) :
    SchemaEncoding Sch Sch.toBinaryVoc where
  relOf := id
  matOf := id
  constOf := SizeSym.toConstSym
  sizeOf := ConstSym.toSizeSym
  relOf_mem h := h
  matOf_mem h := h
  matOf_relOf _ := rfl
  relOf_matOf _ := rfl
  constOf_mem h := Finset.mem_image.mpr ⟨_, h, rfl⟩
  sizeOf_mem h := by
    rcases Finset.mem_image.mp h with ⟨α, hα, rfl⟩; rwa [sizeToConst_leftInv]
  sizeOf_constOf _ := sizeToConst_leftInv _
  constOf_sizeOf _ := constToSize_leftInv _
  constOf_one := rfl
  sizeOf_one := rfl
  arity_le_two _ := le_rfl
  unary_isVector _ h := by omega
  nullary_isScalar _ h := by omega

/-- Layout mirroring `LM : MatSchemaLayout Sch` on `Sch.toBinaryVoc`. -/
@[expose] public def MatSchemaLayout.toBinaryVocLayout (LM : MatSchemaLayout Sch) :
    VocLayout Sch.toBinaryVoc where
  rels := LM.mats
  rels_nodup := LM.mats_nodup
  rels_mem := LM.mats_mem
  consts := LM.sizes.map SizeSym.toConstSym
  consts_nodup := LM.sizes_nodup.map fun a b h => by
    have := congrArg ConstSym.toSizeSym h; rwa [sizeToConst_leftInv, sizeToConst_leftInv] at this
  consts_mem c := by
    simp only [List.mem_map, MatSchema.toBinaryVoc, Finset.mem_image, LM.sizes_mem]

/-- Zero-overhead encoding equivalence: a `URAMState` sparse-encoding a matrix instance `I` under
`LM` ALREADY sparse-encodes `Sch.binaryEncoding.toDatabase I` under `LM.toBinaryVocLayout`! -/
public theorem matInstance_encodes_toBinaryDatabase {K : Type*} [Zero K]
    (LM : MatSchemaLayout Sch) (I : MatInstance K Sch) (σ : URAMState K)
    (hEnc : (MatInstance.sparseEncoding LM).Encodes I σ) :
    (Database.sparseEncoding LM.toBinaryVocLayout).Encodes (Sch.binaryEncoding.toDatabase I) σ := by
  rcases hEnc with ⟨hnr, hkr, hhi, hsz, hmats⟩
  refine ⟨hnr, hkr, hhi, fun ci => ?_, fun mi => ?_⟩
  · have hlt : ci.val < LM.sizes.length := by
      simpa [MatSchemaLayout.toBinaryVocLayout] using ci.isLt
    have hget : LM.toBinaryVocLayout.consts[ci] = (LM.sizes[ci.val]'hlt).toConstSym :=
      List.getElem_map ..
    have hcv : (Sch.binaryEncoding.toDatabase I).constVal LM.toBinaryVocLayout.consts[ci]
        ((LM.toBinaryVocLayout.consts_mem _).mp (List.getElem_mem ci.isLt)) =
        I.sizeVal (LM.sizes[ci.val]'hlt) ((LM.sizes_mem _).mp (List.getElem_mem hlt)) := by
      simp only [SchemaEncoding.toDatabase_constVal,
        MatSchema.binaryEncoding, hget, sizeToConst_leftInv]
      rfl
    rw [hcv]; exact hsz ⟨ci.val, hlt⟩
  · let mi' : Fin LM.mats.length := ⟨mi.val, mi.isLt⟩
    rcases hmats mi' with ⟨ts, hnd, hmem, hlen, htups⟩
    let toTup : ℕ+ × ℕ+ → Fin 2 → ℕ+ := fun p j => if j.val = 0 then p.1 else p.2
    have htoTup_inj : Function.Injective toTup := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (by simpa [toTup] using congrFun h 0) (by simpa [toTup] using congrFun h 1)
    let A := LM.mats[mi']
    let hA : A ∈ Sch.mats := (LM.mats_mem A).mp (List.getElem_mem _)
    have h2A : (fun _ : M => 2) A = 2 := rfl
    refine ⟨ts.map toTup, hnd.map htoTup_inj, fun d => ?_, by simpa using hlen, fun t => ?_⟩
    · simp only [List.mem_map, hmem]
      change (∃ a, _ ∧ toTup a = d) ↔ (Sch.binaryEncoding.toDatabase I).relVal A hA d ≠ 0
      rw [Sch.binaryEncoding.toDatabase_relVal_apply I hA d]
      rw [SchemaEncoding.tupleToCoords_two Sch.binaryEncoding h2A d]
      dsimp only [MatSchema.binaryEncoding, A]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨_, _, hne⟩, rfl⟩; simpa [toTup] using hne
      · intro hne
        refine ⟨(d 0, d 1), ⟨?_, ?_, hne⟩, funext fun k => by fin_cases k <;> rfl⟩
        · by_contra hgt; dsimp only at hgt; apply hne
          refine (MatInstance.entry_eq I _ _ _ _).trans ?_
          have hnot : ¬ ((d 0).val - 1 < (I.dim (Sch.typeOf LM.mats[mi']).1
              (Sch.type_mem LM.mats[mi'] hA).1 : ℕ)) := by
            have := (d 0).pos; omega
          split_ifs with hi hj
          · exact absurd hi hnot
          · rfl
          · rfl
        · by_contra hgt; dsimp only at hgt; apply hne
          refine (MatInstance.entry_eq I _ _ _ _).trans ?_
          have hnot : ¬ ((d 1).val - 1 < (I.dim (Sch.typeOf LM.mats[mi']).2
              (Sch.type_mem LM.mats[mi'] hA).2 : ℕ)) := by
            have := (d 1).pos; omega
          split_ifs with hi hj
          · exact absurd hj hnot
          · rfl
          · rfl
    · have ht_lt : t.val < ts.length := by simpa using t.isLt
      have hget : (ts.map toTup)[t] = toTup (ts[t.val]'ht_lt) := List.getElem_map ..
      refine ⟨?_, fun j => ?_⟩
      · change σ.kMem (10 + mi'.val) t.val =
          (Sch.binaryEncoding.toDatabase I).relVal A hA (ts.map toTup)[t]
        rw [hget, Sch.binaryEncoding.toDatabase_relVal_apply I hA]
        rw [SchemaEncoding.tupleToCoords_two Sch.binaryEncoding h2A]
        dsimp only [MatSchema.binaryEncoding, A]
        simpa [toTup] using (htups ⟨t.val, ht_lt⟩).1
      · rw [hget]; fin_cases j
        · simpa [toTup] using (htups ⟨t.val, ht_lt⟩).2.1
        · simpa [toTup] using (htups ⟨t.val, ht_lt⟩).2.2

private theorem theo_free_connex_matlang_upper_bound_aux {K : Type} [CommSemiring K]
    (ops : URAMOps K) (LM : MatSchemaLayout Sch)
    (mQ : MatlangQuery M S Sch) (hfc : mQ.IsFc)
    (hCQ : ∀ (Q : CQ (fun _ : M => 2) S Sch.toBinaryVoc), Q.IsFreeConnex →
      CQEvalInCDOLIN ops LM.toBinaryVocLayout Q) :
    MatEvalInCDOLIN ops LM mQ.toSumQuery := by
  let encBase := Sch.binaryEncoding
  let encExt : SchemaEncoding mQ.extSchema (Sch.toBinaryVoc.extend mQ.head) :=
    { relOf := id, matOf := id, constOf := SizeSym.toConstSym, sizeOf := ConstSym.toSizeSym
      relOf_mem := fun h => h, matOf_mem := fun h => h
      matOf_relOf := fun _ => rfl, relOf_matOf := fun _ => rfl
      constOf_mem := fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩
      sizeOf_mem := fun h => by
        rcases Finset.mem_image.mp h with ⟨α, hα, rfl⟩; rwa [sizeToConst_leftInv]
      sizeOf_constOf := fun _ => sizeToConst_leftInv _
      constOf_sizeOf := fun _ => constToSize_leftInv _
      constOf_one := rfl, sizeOf_one := rfl, arity_le_two := fun _ => le_rfl
      unary_isVector := fun _ h => by omega, nullary_isScalar := fun _ h => by omega }
  rcases cor_fcLang_equiv_free_connex_cq.1 mQ hfc mQ.head mQ.head_not_mem encExt encBase
      ⟨rfl, rfl, rfl, rfl⟩ rfl with ⟨Q, hHq, _, hQfc, hsim⟩
  rcases hCQ Q hQfc with ⟨A, C_p, C_d, hA⟩
  refine ⟨A, 3 * C_p, C_d, fun I σ_in hEnc => ?_⟩
  have hEnc_db := matInstance_encodes_toBinaryDatabase LM I σ_in hEnc
  rcases hA (encBase.toDatabase I) σ_in hEnc_db with ⟨σ₀, t_p, outs, hex, ht, htr, hnd, hmem⟩
  have hsz := (encBase.size_toDatabase_bounds I).2
  refine ⟨σ₀, t_p, outs, hex, ?_, htr, hnd, fun ⟨d, v⟩ => ?_⟩
  · change t_p ≤ 3 * C_p * (I.size + 1)
    change t_p ≤ C_p * ((encBase.toDatabase I).size + 1) at ht
    nlinarith
  rw [hmem]
  have hsimI := hsim K I
  have heval_eq : Q.toFOQuery.evalHead (encBase.toDatabase I) d =
      if (d 0).val ≤ I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 ∧
         (d 1).val ≤ I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 then
        mQ.toSumQuery.body.evalEntry I (fun _ _ => 0) (d 0) (d 1)
      else 0 := by
    have hH_mem : Q.head ∈ Q.toFOQuery.extVoc.rels := Finset.mem_insert_self _ _
    have hrel_eq := DFunLike.congr_fun (congrArg (fun db' : Database K Q.toFOQuery.extVoc =>
      db'.relVal Q.head hH_mem) hsimI) d
    have hq : Q.head = Q.toFOQuery.head := rfl
    simp only [FOQuery.eval_eq, Database.extend_eq, hq, ↓reduceDIte] at hrel_eq
    change (Q.toFOQuery.evalHead (encBase.toDatabase I)) d = _
    rw [← hrel_eq]
    rw [SchemaEncoding.toDatabase_relVal_apply]
    have hcast_eq : ∀ (H : M) (heq : H = mQ.head) (hH' : H ∈ (Sch.toBinaryVoc.extend H).rels),
        (mQ.toSumQuery.eval I).entry
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H) heq.symm)).matOf H)
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H) heq.symm)).matOf_mem hH')
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H)
            heq.symm)).tupleToCoords H d).1
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H)
            heq.symm)).tupleToCoords H d).2 =
        if (d 0).val ≤ I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 ∧
           (d 1).val ≤ I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 then
          mQ.toSumQuery.body.evalEntry I (fun _ _ => 0) (d 0) (d 1)
        else 0 := by
      rintro _ rfl hH'
      have h2m : (fun _ : M => 2) mQ.head = 2 := rfl
      have htc : (encExt.castVoc rfl).tupleToCoords mQ.head d = (d 0, d 1) :=
        SchemaEncoding.tupleToCoords_two (encExt.castVoc rfl) h2m d
      rw [htc]
      change (mQ.toSumQuery.eval I).entry mQ.toSumQuery.head
        (Finset.mem_insert_self _ _) (d 0) (d 1) = _
      rw [SumMatlangQuery.eval_entry_head]
      split_ifs with hbd
      · rfl
      · exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds _ mQ.wellTyped hbd
    exact hcast_eq Q.head hHq hH_mem
  change Q.toFOQuery.evalHead (encBase.toDatabase I) d = v ∧ v ≠ 0 ↔
    (d 0).val ≤ I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 ∧
    (d 1).val ≤ I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 ∧
    mQ.toSumQuery.body.evalEntry I (fun _ _ => 0) (d 0) (d 1) = v ∧ v ≠ 0
  rw [heval_eq]
  split_ifs with hbd
  · exact ⟨fun h => ⟨hbd.1, hbd.2, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
  · constructor
    · rintro ⟨h0, hv⟩; exact absurd h0.symm hv
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hbd

/-- **Theorem (`theo:free-connex-upper-bound-body`, `fc-MATLANG` part)**: Every `fc-MATLANG` query
`mQ` is in `CDoLin` over any commutative semiring `K : Type` with `[NoZeroDivisors K]` and
`ops.allowNatCast = true`. -/
public theorem theo_free_connex_matlang_upper_bound {K : Type} [CommSemiring K] [NoZeroDivisors K]
    (ops : URAMOps K) (hnc : ops.allowNatCast = true) (LM : MatSchemaLayout Sch)
    (mQ : MatlangQuery M S Sch) (hfc : mQ.IsFc) :
    MatEvalInCDOLIN ops LM mQ.toSumQuery :=
  theo_free_connex_matlang_upper_bound_aux ops LM mQ hfc
    (fun Q hQfc => theo_free_connex_upper_bound ops hnc LM.toBinaryVocLayout Q hQfc)

/-- **Theorem (`theo:free-connex-upper-bound-body`, `fc-MATLANG` `BoolSemiring` variant)**: Every
`fc-MATLANG` query `mQ` is in `CDoLin` over `BoolSemiring` under ANY `URAMOps BoolSemiring`. -/
public theorem theo_free_connex_matlang_upper_bound_bool
    (ops : URAMOps BoolSemiring) (LM : MatSchemaLayout Sch)
    (mQ : MatlangQuery M S Sch) (hfc : mQ.IsFc) :
    MatEvalInCDOLIN ops LM mQ.toSumQuery :=
  theo_free_connex_matlang_upper_bound_aux ops LM mQ hfc
    (fun Q hQfc => theo_free_connex_upper_bound_bool ops LM.toBinaryVocLayout Q hQfc)

/-- **Theorem (`theo:free-connex-upper-bound-body`, combined Section 6.1 statement)**: Over any
commutative semiring `K : Type` with `[NoZeroDivisors K]` and `ops.allowNatCast = true`:
1. Every free-connex CQ is in `CDoLin`.
2. Every `fc-MATLANG` query is in `CDoLin`. -/
public theorem theo_free_connex_upper_bound_body {K : Type} [CommSemiring K] [NoZeroDivisors K]
    (ops : URAMOps K) (hnc : ops.allowNatCast = true) :
    (∀ {R C : Type} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
      (L : VocLayout Voc) (Q : CQ arity C Voc), Q.IsFreeConnex → CQEvalInCDOLIN ops L Q) ∧
    (∀ {M S : Type} [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
      (LM : MatSchemaLayout Sch) (mQ : MatlangQuery M S Sch), mQ.IsFc →
      MatEvalInCDOLIN ops LM mQ.toSumQuery) :=
  ⟨fun L Q hfc => theo_free_connex_upper_bound ops hnc L Q hfc,
   fun LM mQ hfc => theo_free_connex_matlang_upper_bound ops hnc LM mQ hfc⟩

omit [DecidableEq S] in
public theorem SizeSym.toConstSym_one : SizeSym.toConstSym (S := S) .one = .one := rfl
omit [DecidableEq S] in
public theorem SizeSym.toConstSym_sym (s : S) :
    SizeSym.toConstSym (.sym s) = .sym s := rfl
public theorem MatSchema.binaryEncoding_relOf (Sch : MatSchema M S) :
    Sch.binaryEncoding.relOf = id := rfl
public theorem MatSchema.binaryEncoding_matOf (Sch : MatSchema M S) :
    Sch.binaryEncoding.matOf = id := rfl
public theorem MatSchema.binaryEncoding_constOf (Sch : MatSchema M S) :
    Sch.binaryEncoding.constOf = SizeSym.toConstSym := rfl
public theorem MatSchema.binaryEncoding_sizeOf (Sch : MatSchema M S) :
    Sch.binaryEncoding.sizeOf = ConstSym.toSizeSym := rfl
public theorem MatSchemaLayout.toBinaryVocLayout_rels (LM : MatSchemaLayout Sch) :
    LM.toBinaryVocLayout.rels = LM.mats := rfl
public theorem MatSchemaLayout.toBinaryVocLayout_consts (LM : MatSchemaLayout Sch) :
    LM.toBinaryVocLayout.consts = LM.sizes.map SizeSym.toConstSym := rfl

end FcMatlangUpper

end

end Papers.arxiv_2310_04118
