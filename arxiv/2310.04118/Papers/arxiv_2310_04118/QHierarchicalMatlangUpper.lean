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

public import Papers.arxiv_2310_04118.QHierarchicalIneqLift
public import Papers.arxiv_2310_04118.FreeConnexMatlangUpper
public import Papers.arxiv_2310_04118.QHierarchicalCQ

import Papers.arxiv_2310_04118.QHierarchicalLowerOMv
import Mathlib.Tactic.Linarith

/-!
# `qh-MATLANG` Dynamic Maintainability Upper Bound

Proves `theo_upper_bound_q_hierarchical_matlang` / `theo_upper_bound_q_hierarchical_body`
(+ `_bool` variants): every `qh-MATLANG` query is `MatMaintainable` over any sum-maintainable
zero-divisor-free commutative semiring (and over `BoolSemiring`).
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 2. `qh-MATLANG` Maintainability Upper Bound (`theo:upper-bound-q-hierarchical-body`) -/

section QhMatlangUpper

variable {M S : Type*} [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}

/-- Copy a sparse-encoded matrix instance into shifted banks `shiftB := 10 + LM.mats.length + 1`
so that bank `1` (matrix dimensions) remains permanently preserved during dynamic maintenance. -/
@[expose] public def copyMatToShiftedProg (LM : MatSchemaLayout Sch) : URAMStmt :=
  let shiftB := 10 + LM.mats.length + 1
  .seq (copyConstsProg LM.sizes.length (1 + shiftB))
    (URAMStmt.seqList ((List.finRange LM.mats.length).map fun mi =>
      filterRelProg (10 + mi.val) ((10 + mi.val) + shiftB) 2 (2 + shiftB) mi.val mi.val 2
        true [] []))

public theorem copyMatToShiftedProg_valid {K : Type*} [CommSemiring K]
    (ops : URAMOps K) (LM : MatSchemaLayout Sch) :
    (copyMatToShiftedProg LM).Valid ops :=
  ⟨copyConstsProg_valid ops _ _, URAMStmt.seqList_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨mi, _, rfl⟩
    exact filterRelProg_valid ops _ _ _ _ _ _ _ _ _ _⟩

private lemma rel_support_card_le_size {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database K Voc) (r : R) (hr : r ∈ Voc.rels) :
    (db.relVal r hr).support.card ≤ db.size := by
  rw [Database.size_eq]
  have h1 : (db.relVal r hr).support.card ≤ (arity r + 1) * (db.relVal r hr).support.card :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h2 : (arity r + 1) * (db.relVal r hr).support.card ≤
      Voc.rels.attach.sum (fun t => (arity t.1 + 1) * (db.relVal t.1 t.2).support.card) :=
    Finset.single_le_sum (f := fun t : {t // t ∈ Voc.rels} =>
      (arity t.1 + 1) * (db.relVal t.1 t.2).support.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨r, hr⟩)
  exact le_trans h1 (le_trans h2 (Nat.le_add_right _ _))

private theorem copyMatToShiftedProg_exec {K : Type*} [CommSemiring K]
    (ops : URAMOps K) (LM : MatSchemaLayout Sch) (I : MatInstance K Sch) (σ : URAMState K)
    (hEnc : (MatInstance.sparseEncoding LM).Encodes I σ) :
    let shiftB := 10 + LM.mats.length + 1
    let db := Sch.binaryEncoding.toDatabase I
    ∃ σ' t,
      URAMExec ops (copyMatToShiftedProg LM) σ σ' t ∧
      t ≤ (3 * LM.sizes.length + LM.mats.length * 52 + 5) * (db.size + 1) ∧
      (∀ b < shiftB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
      (∀ r > 6, σ'.nReg r = 0) ∧ (∀ r > 1, σ'.kReg r = 0) ∧
      (∀ b ≥ 10 + LM.mats.length, ∀ a,
        σ'.nMem (b + shiftB) a = 0 ∧ σ'.kMem (b + shiftB) a = 0) ∧
      (∀ ci : Fin LM.toBinaryVocLayout.consts.length,
        σ'.nMem (1 + shiftB) ci.val =
          (db.constVal LM.toBinaryVocLayout.consts[ci]
            ((LM.toBinaryVocLayout.consts_mem _).mp (List.getElem_mem _))).val) ∧
      (∀ mi : Fin LM.toBinaryVocLayout.rels.length,
        let r := LM.toBinaryVocLayout.rels[mi]
        let hr : r ∈ Sch.toBinaryVoc.rels :=
          (LM.toBinaryVocLayout.rels_mem r).mp (List.getElem_mem _)
        ∃ ts : List (Fin 2 → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
          σ'.nMem (2 + shiftB) mi.val = ts.length ∧
          ∀ t : Fin ts.length,
            σ'.kMem ((10 + mi.val) + shiftB) t.val = db.relVal r hr ts[t] ∧
            ∀ j : Fin 2, σ'.nMem ((10 + mi.val) + shiftB) (t.val * 2 + j.val) = (ts[t] j).val) := by
  intro shiftB db
  have hEnc_db := matInstance_encodes_toBinaryDatabase LM I σ hEnc
  rcases hEnc_db with ⟨hnr, hkr, hhi, hconsts, hrels⟩
  let L := LM.toBinaryVocLayout
  have hclen : L.consts.length = LM.sizes.length := by
    simp [L, MatSchemaLayout.toBinaryVocLayout_consts]
  have hrlen : L.rels.length = LM.mats.length := rfl
  rcases copyConstsProg_exec ops LM.sizes.length (1 + shiftB) (by omega) σ with
    ⟨σ₁, t_c, hex_c, ht_c, hkm₁, hkr₁, hrg₁, hne₁, hci₁, _⟩
  let stepOf : Fin LM.mats.length → URAMStmt := fun mi =>
    filterRelProg (10 + mi.val) ((10 + mi.val) + shiftB) 2 (2 + shiftB) mi.val mi.val 2
      true [] []
  have hloop : ∀ (ls : List (Fin LM.mats.length)), ls.Nodup →
      ∀ τ : URAMState K,
        (∀ b < shiftB, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
        (∀ b ≥ 10 + LM.mats.length, ∀ a, τ.nMem (b + shiftB) a = 0 ∧ τ.kMem (b + shiftB) a = 0) →
        (∀ ci : Fin L.consts.length, τ.nMem (1 + shiftB) ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) →
        (∀ r > 6, τ.nReg r = 0) → (∀ r > 1, τ.kReg r = 0) →
        ∃ τ' t,
          URAMExec ops (URAMStmt.seqList (ls.map stepOf)) τ τ' t ∧
          t ≤ ls.length * (52 * (db.size + 1)) ∧
          (∀ b < shiftB, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) ∧
          (∀ b ≥ 10 + LM.mats.length, ∀ a,
            τ'.nMem (b + shiftB) a = 0 ∧ τ'.kMem (b + shiftB) a = 0) ∧
          (∀ ci : Fin L.consts.length, τ'.nMem (1 + shiftB) ci.val =
            (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
          (∀ r > 6, τ'.nReg r = 0) ∧ (∀ r > 1, τ'.kReg r = 0) ∧
          (∀ mi' : Fin LM.mats.length, mi' ∉ ls →
            τ'.nMem (2 + shiftB) mi'.val = τ.nMem (2 + shiftB) mi'.val ∧
            τ'.nMem ((10 + mi'.val) + shiftB) = τ.nMem ((10 + mi'.val) + shiftB) ∧
            τ'.kMem ((10 + mi'.val) + shiftB) = τ.kMem ((10 + mi'.val) + shiftB)) ∧
          (∀ mi' ∈ ls,
            let r := L.rels[mi']
            let hr : r ∈ Sch.toBinaryVoc.rels := (L.rels_mem r).mp (List.getElem_mem _)
            ∃ ts : List (Fin 2 → ℕ+), ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
              τ'.nMem (2 + shiftB) mi'.val = ts.length ∧
              ∀ t : Fin ts.length,
                τ'.kMem ((10 + mi'.val) + shiftB) t.val = db.relVal r hr ts[t] ∧
                ∀ j : Fin 2,
                  τ'.nMem ((10 + mi'.val) + shiftB) (t.val * 2 + j.val) = (ts[t] j).val) := by
    intro ls; induction ls with
    | nil =>
      intro _ τ hlt hhi_τ hc_τ hrg_τ hkr_τ
      exact ⟨τ, 0, .skip τ, by simp, hlt, hhi_τ, hc_τ, hrg_τ, hkr_τ,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => nomatch h⟩
    | cons mi rest ih =>
      intro hnd τ hlt hhi_τ hc_τ hrg_τ hkr_τ
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let r := L.rels[mi]
      let hr : r ∈ Sch.toBinaryVoc.rels := (L.rels_mem r).mp (List.getElem_mem _)
      rcases hrels mi with ⟨ts, hts_nd, hts_mem, hts_len, hts_tups⟩
      have hcnt_τ : τ.nMem 2 mi.val = ts.length := by rw [(hlt 2 (by omega)).1]; exact hts_len
      have htups_τ : ∀ t : Fin ts.length,
          τ.kMem (10 + mi.val) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin 2, τ.nMem (10 + mi.val) (t.val * 2 + j.val) = (ts[t] j).val := fun t => by
        rw [(hlt (10 + mi.val) (by omega)).2, (hlt (10 + mi.val) (by omega)).1]
        exact hts_tups t
      rcases filterRelProg_exec ops (10 + mi.val) ((10 + mi.val) + shiftB) 2 (2 + shiftB)
          mi.val mi.val 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          true [] [] hcnt_τ htups_τ with
        ⟨τ₁, t₁, hex₁, ht₁, hrg₁', hkr₁', hne_n₁, hne_k₁, hcd_o₁, hlen₁, htups₁⟩
      have hts_le_db : ts.length ≤ db.size := by
        have hcard : ts.length = (db.relVal r hr).support.card := by
          rw [← List.toFinset_card_of_nodup hts_nd]
          apply congrArg Finset.card
          ext d
          rw [List.mem_toFinset, Finsupp.mem_support_iff]
          exact hts_mem d
        exact hcard ▸ rel_support_card_le_size db r hr
      have hfilt : ts.filter (fun d =>
          if true = true then
            decide (∀ p ∈ ([] : List (Fin 2 × Fin 2)), d p.1 = d p.2) &&
            decide (∀ p ∈ ([] : List (Fin 2 × ℕ)), (d p.1).val ≤ τ.nMem 1 p.2)
          else
            !decide (∀ p ∈ ([] : List (Fin 2 × Fin 2)), d p.1 = d p.2) ||
            decide (∀ p ∈ ([] : List (Fin 2 × ℕ)), (d p.1).val ≤ τ.nMem 1 p.2)) = ts := by simp
      rw [hfilt] at hlen₁
      have htups₁' : ∀ t : Fin ts.length,
          τ₁.kMem (10 + mi.val + shiftB) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin 2, τ₁.nMem (10 + mi.val + shiftB) (t.val * 2 + j.val) = (ts[t] j).val := by
        intro t
        have h := htups₁ ⟨t.val, hfilt.symm ▸ t.isLt⟩
        have hget : ∀ (l : List (Fin 2 → ℕ+)) (heq : l = ts),
            l[t.val]'(heq.symm ▸ t.isLt) = ts[t] := by rintro _ rfl; rfl
        have hg := hget _ hfilt
        exact ⟨by rw [← hg]; exact h.1, fun j => by rw [← hg]; exact h.2 j⟩
      have hmi_spec : ∃ ts' : List (Fin 2 → ℕ+), ts'.Nodup ∧
          (∀ d, d ∈ ts' ↔ db.relVal r hr d ≠ 0) ∧
          τ₁.nMem (2 + shiftB) mi.val = ts'.length ∧
          ∀ t : Fin ts'.length,
            τ₁.kMem ((10 + mi.val) + shiftB) t.val = db.relVal r hr ts'[t] ∧
            ∀ j : Fin 2, τ₁.nMem ((10 + mi.val) + shiftB) (t.val * 2 + j.val) = (ts'[t] j).val :=
        ⟨ts, hts_nd, hts_mem, hlen₁, htups₁'⟩
      have hlt₁ : ∀ b < shiftB, τ₁.nMem b = σ.nMem b ∧ τ₁.kMem b = σ.kMem b := fun b hb =>
        ⟨(hne_n₁ b (by omega) (by omega)).trans (hlt b hb).1,
         (hne_k₁ b (by omega)).trans (hlt b hb).2⟩
      have hhi₁' : ∀ b ≥ 10 + LM.mats.length, ∀ a,
          τ₁.nMem (b + shiftB) a = 0 ∧ τ₁.kMem (b + shiftB) a = 0 := fun b hb a =>
        ⟨by rw [hne_n₁ (b + shiftB) (by omega) (by omega)]; exact (hhi_τ b hb a).1,
         by rw [hne_k₁ (b + shiftB) (by omega)]; exact (hhi_τ b hb a).2⟩
      have hc₁' : ∀ ci : Fin L.consts.length, τ₁.nMem (1 + shiftB) ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val :=
        fun ci => by rw [hne_n₁ (1 + shiftB) (by omega) (by omega)]; exact hc_τ ci
      have hrg₁'' : ∀ r > 6, τ₁.nReg r = 0 := fun r hr => (hrg₁' r hr).trans (hrg_τ r hr)
      have hkr₁'' : ∀ r > 1, τ₁.kReg r = 0 := fun r hr =>
        (hkr₁' r (by omega)).trans (hkr_τ r hr)
      have hother₁ : ∀ mi' : Fin LM.mats.length, mi' ≠ mi →
          τ₁.nMem (2 + shiftB) mi'.val = τ.nMem (2 + shiftB) mi'.val ∧
          τ₁.nMem ((10 + mi'.val) + shiftB) = τ.nMem ((10 + mi'.val) + shiftB) ∧
          τ₁.kMem ((10 + mi'.val) + shiftB) = τ.kMem ((10 + mi'.val) + shiftB) := by
        intro mi' hne
        have hv : mi'.val ≠ mi.val := fun h => hne (Fin.ext h)
        exact ⟨hcd_o₁ mi'.val hv, hne_n₁ _ (by omega) (by omega), hne_k₁ _ (by omega)⟩
      have ht₁_le : t₁ ≤ 52 * (db.size + 1) := by
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at ht₁; omega
      cases rest with
      | nil =>
        refine ⟨τ₁, t₁, hex₁, by
          simp only [List.length_cons, List.length_nil, zero_add, one_mul]; exact ht₁_le,
          hlt₁, hhi₁', hc₁', hrg₁'', hkr₁'',
          fun mi' hnm => hother₁ mi' (fun h => hnm (h ▸ List.mem_singleton_self _)),
          fun mi' hmem => by
            simp only [List.mem_singleton] at hmem; subst hmem; exact hmi_spec⟩
      | cons mi₂ ms =>
        rcases ih hnd' τ₁ hlt₁ hhi₁' hc₁' hrg₁'' hkr₁'' with
          ⟨τ', t₂, hex₂, ht₂, hlt', hhi', hc', hrg', hkr', hoth', hspec'⟩
        refine ⟨τ', t₁ + t₂, ?_, by simp only [List.length_cons] at ht₂ ⊢; nlinarith,
          hlt', hhi', hc', hrg', hkr', ?_, ?_⟩
        · change URAMExec ops (.seq (stepOf mi) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex₁ hex₂
        · intro mi' hnm
          have hne1 : mi' ≠ mi := fun h => hnm (h ▸ List.mem_cons_self)
          have hnm' : mi' ∉ mi₂ :: ms := fun h => hnm (List.mem_cons_of_mem _ h)
          rcases hoth' mi' hnm' with ⟨ha, hb, hc⟩
          rcases hother₁ mi' hne1 with ⟨ha1, hb1, hc1⟩
          exact ⟨ha.trans ha1, hb.trans hb1, hc.trans hc1⟩
        · intro mi' hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rcases hoth' mi' hnot with ⟨ha, hb, hc⟩
            rcases hmi_spec with ⟨ts', hnd_s, hmem_s, hlen_s, htups_s⟩
            exact ⟨ts', hnd_s, hmem_s, ha.trans hlen_s,
              fun t => ⟨by rw [hc]; exact (htups_s t).1,
                fun j => by rw [hb]; exact (htups_s t).2 j⟩⟩
          · exact hspec' mi' hrest
  have hlt₁ : ∀ b < shiftB, σ₁.nMem b = σ.nMem b ∧ σ₁.kMem b = σ.kMem b := fun b hb =>
    ⟨hne₁ b (by omega), by rw [hkm₁]⟩
  have hhi₁ : ∀ b ≥ 10 + LM.mats.length, ∀ a,
      σ₁.nMem (b + shiftB) a = 0 ∧ σ₁.kMem (b + shiftB) a = 0 := fun b hb a =>
    have hrl : LM.toBinaryVocLayout.rels.length = LM.mats.length := hrlen
    ⟨by rw [hne₁ (b + shiftB) (by omega)]; exact (hhi (b + shiftB) (by omega) a).1,
     by rw [hkm₁]; exact (hhi (b + shiftB) (by omega) a).2⟩
  have hc₁ : ∀ ci : Fin L.consts.length, σ₁.nMem (1 + shiftB) ci.val =
      (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val := fun ci =>
    (hci₁ ci.val (by omega)).trans (hconsts ci)
  rcases hloop (List.finRange LM.mats.length) (List.nodup_finRange _) σ₁ hlt₁ hhi₁ hc₁
      (fun r hr => (hrg₁ r hr).trans (hnr r))
      (fun r _ => by rw [hkr₁]; exact hkr r) with
    ⟨σ', t_l, hex_l, ht_l, hlt', hhi', hc', hrg', hkr', _, hspec'⟩
  rw [List.length_finRange] at ht_l
  refine ⟨σ', t_c + t_l, .seq hex_c hex_l, by nlinarith, hlt', hrg', hkr', hhi', hc',
    fun mi => hspec' mi (List.mem_finRange mi)⟩

private theorem toBinaryDatabase_applyUpdate {K : Type*} [CommSemiring K]
    (I : MatInstance K Sch) (u : MatUpdate K Sch) :
    match u with
    | .addEntry A hA i j k =>
      if i.val ≤ (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1).val ∧
         j.val ≤ (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2).val then
        Sch.binaryEncoding.toDatabase (I.applyUpdate u) =
          (Sch.binaryEncoding.toDatabase I).applyUpdate
            (.insert A hA (fun idx : Fin 2 => if idx.val = 0 then i else j) k)
      else I.applyUpdate u = I
    | .delEntry A hA i j =>
      if i.val ≤ (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1).val ∧
         j.val ≤ (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2).val then
        Sch.binaryEncoding.toDatabase (I.applyUpdate u) =
          (Sch.binaryEncoding.toDatabase I).applyUpdate
            (.delete A hA (fun idx : Fin 2 => if idx.val = 0 then i else j))
      else I.applyUpdate u = I := by
  have h2 : ∀ A : M, (fun _ : M => 2) A = 2 := fun _ => rfl
  cases u with
  | addEntry A hA i j k =>
    dsimp only
    split_ifs with hbd
    · dsimp only [MatInstance.dim_eq] at hbd
      apply Database.ext
      · funext c hc; rfl
      · funext B hB; ext d
        by_cases hBA : B = A
        · subst hBA
          simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply]
          rw [Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            SchemaEncoding.tupleToCoords_two Sch.binaryEncoding (h2 B) d]
          simp only [MatSchema.binaryEncoding_matOf, id_eq, MatInstance.entry_eq,
            MatInstance.applyUpdate_eq, MatInstance.dim_eq, ↓reduceIte, Fin.mk_zero, Fin.mk_one]
          by_cases hd0 : (d 0).val - 1 < (I.sizeVal (Sch.typeOf B).1 (Sch.type_mem B hB).1).val
          · by_cases hd1 : (d 1).val - 1 < (I.sizeVal (Sch.typeOf B).2 (Sch.type_mem B hB).2).val
            · simp only [hd0, hd1, ↓reduceDIte]
              have heq_iff : ((d 0).val - 1 + 1 = i.val ∧ (d 1).val - 1 + 1 = j.val) ↔
                  (fun idx : Fin 2 => if idx.val = 0 then i else j) = d := by
                have h0p := (d 0).pos; have h1p := (d 1).pos
                constructor
                · rintro ⟨h1, h2'⟩; funext idx; fin_cases idx
                  · apply PNat.eq; simp only [Fin.mk_zero, ↓reduceIte]; omega
                  · apply PNat.eq; simp only [Fin.mk_one, Nat.one_ne_zero, ↓reduceIte]
                    omega
                · intro h
                  have h0 := congrArg PNat.val (congrFun h 0)
                  have h1 := congrArg PNat.val (congrFun h 1)
                  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero] at h0 h1
                  omega
              by_cases hmatch : (fun idx : Fin 2 => if idx.val = 0 then i else j) = d
              · rw [ite_eq_left (heq_iff.mpr hmatch), ite_eq_left hmatch]
              · have hnot : ¬ ((d 0).val - 1 + 1 = i.val ∧ (d 1).val - 1 + 1 = j.val) :=
                  fun h => hmatch (heq_iff.mp h)
                rw [ite_eq_right hnot, ite_eq_right hmatch, add_zero]
            · simp only [hd0, hd1, ↓reduceDIte]
              have hne : (fun idx : Fin 2 => if idx.val = 0 then i else j) ≠ d := fun h => by
                have h1 := congrArg PNat.val (congrFun h 1)
                simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at h1
                have := j.pos; omega
              rw [ite_eq_right hne, add_zero]
          · simp only [hd0, ↓reduceDIte]
            have hne : (fun idx : Fin 2 => if idx.val = 0 then i else j) ≠ d := fun h => by
              have h0 := congrArg PNat.val (congrFun h 0)
              simp only [Fin.val_zero, ↓reduceIte] at h0
              have := i.pos; omega
            rw [ite_eq_right hne, add_zero]
        · simp only [Database.applyUpdate_eq, hBA, ↓reduceDIte]
          rw [Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            SchemaEncoding.tupleToCoords_two Sch.binaryEncoding (h2 B) d]
          simp only [MatSchema.binaryEncoding_matOf, id_eq, MatInstance.entry_eq,
            MatInstance.applyUpdate_eq, MatInstance.dim_eq, hBA, ↓reduceIte]
          rfl
    · cases I with
      | mk sv sv1 mv =>
        dsimp only [MatInstance.dim_eq] at hbd
        dsimp only [MatInstance.applyUpdate_eq]
        congr 1
        funext B hB r c
        by_cases hBA : B = A
        · subst hBA
          simp only [↓reduceIte]
          have hnot : ¬ (r.val + 1 = i.val ∧ c.val + 1 = j.val) := by
            rintro ⟨hr, hc⟩; apply hbd
            have := r.isLt; have := c.isLt
            exact ⟨by omega, by omega⟩
          simp [hnot]
        · simp [hBA]
  | delEntry A hA i j =>
    dsimp only
    split_ifs with hbd
    · dsimp only [MatInstance.dim_eq] at hbd
      apply Database.ext
      · funext c hc; rfl
      · funext B hB; ext d
        by_cases hBA : B = A
        · subst hBA
          simp only [Database.applyUpdate_eq, ↓reduceDIte, Finsupp.erase_apply]
          rw [Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            SchemaEncoding.tupleToCoords_two Sch.binaryEncoding (h2 B) d]
          simp only [MatSchema.binaryEncoding_matOf, id_eq, MatInstance.entry_eq,
            MatInstance.applyUpdate_eq, MatInstance.dim_eq, ↓reduceIte, Fin.mk_zero, Fin.mk_one]
          by_cases hd0 : (d 0).val - 1 < (I.sizeVal (Sch.typeOf B).1 (Sch.type_mem B hB).1).val
          · by_cases hd1 : (d 1).val - 1 < (I.sizeVal (Sch.typeOf B).2 (Sch.type_mem B hB).2).val
            · simp only [hd0, hd1, ↓reduceDIte]
              have heq_iff : ((d 0).val - 1 + 1 = i.val ∧ (d 1).val - 1 + 1 = j.val) ↔
                  d = (fun idx : Fin 2 => if idx.val = 0 then i else j) := by
                have h0p := (d 0).pos; have h1p := (d 1).pos
                constructor
                · rintro ⟨h1, h2'⟩; funext idx; fin_cases idx
                  · apply PNat.eq; simp only [Fin.mk_zero, ↓reduceIte]; omega
                  · apply PNat.eq; simp only [Fin.mk_one, Nat.one_ne_zero, ↓reduceIte]
                    omega
                · intro h
                  have h0 := congrArg PNat.val (congrFun h 0)
                  have h1 := congrArg PNat.val (congrFun h 1)
                  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero] at h0 h1
                  omega
              by_cases hmatch : d = (fun idx : Fin 2 => if idx.val = 0 then i else j)
              · rw [ite_eq_left (heq_iff.mpr hmatch), ite_eq_left hmatch]
              · have hnot : ¬ ((d 0).val - 1 + 1 = i.val ∧ (d 1).val - 1 + 1 = j.val) :=
                  fun h => hmatch (heq_iff.mp h)
                rw [ite_eq_right hnot, ite_eq_right hmatch]
            · simp only [hd0, hd1, ↓reduceDIte]
              have hne : d ≠ (fun idx : Fin 2 => if idx.val = 0 then i else j) := fun h => by
                have h1 := congrArg PNat.val (congrFun h 1)
                simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at h1
                have := j.pos; omega
              rw [ite_eq_right hne]
          · simp only [hd0, ↓reduceDIte]
            have hne : d ≠ (fun idx : Fin 2 => if idx.val = 0 then i else j) := fun h => by
              have h0 := congrArg PNat.val (congrFun h 0)
              simp only [Fin.val_zero, ↓reduceIte] at h0
              have := i.pos; omega
            rw [ite_eq_right hne]
        · simp only [Database.applyUpdate_eq, hBA, ↓reduceDIte]
          rw [Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            Sch.binaryEncoding.toDatabase_relVal_apply _ hB d,
            SchemaEncoding.tupleToCoords_two Sch.binaryEncoding (h2 B) d]
          simp only [MatSchema.binaryEncoding_matOf, id_eq, MatInstance.entry_eq,
            MatInstance.applyUpdate_eq, MatInstance.dim_eq, hBA, ↓reduceIte]
          rfl
    · cases I with
      | mk sv sv1 mv =>
        dsimp only [MatInstance.dim_eq] at hbd
        dsimp only [MatInstance.applyUpdate_eq]
        congr 1
        funext B hB r c
        by_cases hBA : B = A
        · subst hBA
          simp only [↓reduceIte]
          have hnot : ¬ (r.val + 1 = i.val ∧ c.val + 1 = j.val) := by
            rintro ⟨hr, hc⟩; apply hbd
            have := r.isLt; have := c.isLt
            exact ⟨by omega, by omega⟩
          simp [hnot]
        · simp [hBA]

private lemma matInstance_applyUpdate_sizeVal {K : Type*} [CommSemiring K]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (u : MatUpdate K Sch) (s : SizeSym S)
    (hs : s ∈ Sch.sizes) : (I.applyUpdate u).sizeVal s hs = I.sizeVal s hs := by
  cases u <;> rfl

private lemma enumTrace_spliceShift {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {k : ℕ} (stmt : URAMStmt) (doneReg : ℕ) (outRegs : Fin k → ℕ) (outKReg : ℕ)
    (pad shiftB B₁ B₂ : ℕ) (hB : B₁ ≤ B₂) {τ : URAMState K} {l : List ((Fin k → ℕ+) × K)}
    (h : EnumTrace ops stmt doneReg outRegs outKReg B₁ τ l) (σ_b : URAMState K) :
    EnumTrace ops (stmt.shift pad shiftB) (doneReg + pad) (fun j => outRegs j + pad)
      (outKReg + pad) B₂ (σ_b.spliceShift pad shiftB τ) l := by
  induction h with
  | stop hx ht hdn =>
    exact .stop (hx.shift pad shiftB σ_b) (ht.trans hB)
      (by simpa [URAMState.spliceShift_eq] using hdn)
  | @emit τ₀ τ' t rest hx ht hdn hpos _ ih =>
    have hpos' : ∀ j : Fin k, 0 < (σ_b.spliceShift pad shiftB τ').nReg (outRegs j + pad) :=
      fun j => by simpa [URAMState.spliceShift_eq] using hpos j
    have heq : (fun j : Fin k =>
        (⟨(σ_b.spliceShift pad shiftB τ').nReg (outRegs j + pad), hpos' j⟩ : ℕ+)) =
        (fun j : Fin k => (⟨τ'.nReg (outRegs j), hpos j⟩ : ℕ+)) :=
      funext fun j => PNat.eq (by simp [URAMState.spliceShift_eq])
    have hk : (σ_b.spliceShift pad shiftB τ').kReg (outKReg + pad) = τ'.kReg outKReg := by
      simp [URAMState.spliceShift_eq]
    have hstep := EnumTrace.emit (hx.shift pad shiftB σ_b) (ht.trans hB)
      (by simpa [URAMState.spliceShift_eq] using hdn) hpos' ih
    rwa [heq, hk] at hstep

private lemma qhMat_ansEnum_iff {K : Type} [CommSemiring K] {Sch : MatSchema M S}
    (mQ : MatlangQuery M S Sch) (Q : CQ (fun _ : M => 2) S Sch.toBinaryVoc)
    (hHq : Q.head = mQ.head)
    (encExt : SchemaEncoding mQ.extSchema (Sch.toBinaryVoc.extend mQ.head))
    (hmatOf : encExt.matOf mQ.head = mQ.head)
    (hsim : Q.toFOQuery.SimulatesMat K mQ.toSumQuery
      (encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H) hHq.symm))
      Sch.binaryEncoding)
    (I : MatInstance K Sch) (d : Fin 2 → ℕ+) (v : K) :
    (d, v) ∈ Q.ansEnum (Sch.binaryEncoding.toDatabase I) ↔
      ((d 0, d 1), v) ∈ mQ.toSumQuery.ansEnum I := by
  have heval_eq : Q.toFOQuery.evalHead (Sch.binaryEncoding.toDatabase I) d =
      if (d 0).val ≤ (I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1).val ∧
         (d 1).val ≤ (I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2).val then
        mQ.toSumQuery.body.evalEntry I (fun _ _ => 0) (d 0) (d 1)
      else 0 := by
    have hH_mem : Q.head ∈ Q.toFOQuery.extVoc.rels := Finset.mem_insert_self _ _
    have hrel_eq := DFunLike.congr_fun (congrArg (fun db' : Database K Q.toFOQuery.extVoc =>
      db'.relVal Q.head hH_mem) (hsim I)) d
    have hq : Q.head = Q.toFOQuery.head := rfl
    simp only [FOQuery.eval_eq, Database.extend_eq, hq, ↓reduceDIte] at hrel_eq
    change (Q.toFOQuery.evalHead (Sch.binaryEncoding.toDatabase I)) d = _
    rw [← hrel_eq, SchemaEncoding.toDatabase_relVal_apply]
    have hcast_eq : ∀ (H : M) (heq : H = mQ.head) (hH' : H ∈ (Sch.toBinaryVoc.extend H).rels),
        (mQ.toSumQuery.eval I).entry
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H) heq.symm)).matOf H)
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H) heq.symm)).matOf_mem hH')
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H)
            heq.symm)).tupleToCoords H d).1
          ((encExt.castVoc (congrArg (fun H => Sch.toBinaryVoc.extend H)
            heq.symm)).tupleToCoords H d).2 =
        if (d 0).val ≤ (I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1).val ∧
           (d 1).val ≤ (I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2).val then
          mQ.toSumQuery.body.evalEntry I (fun _ _ => 0) (d 0) (d 1)
        else 0 := by
      rintro _ rfl hH'
      have h2m : (fun _ : M => 2) mQ.head = 2 := rfl
      have htc : (encExt.castVoc rfl).tupleToCoords mQ.head d = (d 0, d 1) :=
        SchemaEncoding.tupleToCoords_two (encExt.castVoc rfl) h2m d
      rw [htc]
      dsimp only
      have hmo : (encExt.castVoc rfl).matOf mQ.head = mQ.head := hmatOf
      have hentry_eq : ∀ (A : M) (hA : A ∈ mQ.extSchema.mats), A = mQ.head →
          (mQ.toSumQuery.eval I).entry A hA (d 0) (d 1) =
          (mQ.toSumQuery.eval I).entry mQ.toSumQuery.head
            (Finset.mem_insert_self _ _) (d 0) (d 1) := by
        rintro _ _ rfl; rfl
      rw [hentry_eq _ _ hmo, SumMatlangQuery.eval_entry_head]
      split_ifs with hbd
      · rfl
      · exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds _ mQ.wellTyped hbd
    exact hcast_eq Q.head hHq hH_mem
  change Q.toFOQuery.evalHead (Sch.binaryEncoding.toDatabase I) d = v ∧ v ≠ 0 ↔
    (d 0).val ≤ (I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1).val ∧
    (d 1).val ≤ (I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2).val ∧
    mQ.toSumQuery.body.evalEntry I (fun _ _ => 0) (d 0) (d 1) = v ∧ v ≠ 0
  rw [heval_eq]
  split_ifs with hbd
  · exact ⟨fun h => ⟨hbd.1, hbd.2, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
  · constructor
    · rintro ⟨h0, hv⟩; exact absurd h0.symm hv
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hbd

private theorem theo_upper_bound_q_hierarchical_matlang_aux {K : Type} [CommSemiring K]
    (ops : URAMOps K) (LM : MatSchemaLayout Sch) (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh)
    (hCQ : ∀ (Q : CQ (fun _ : M => 2) S Sch.toBinaryVoc), Q.IsCoveredQHierarchical →
      CQMaintainable ops LM.toBinaryVocLayout 2 (fun _ _ => le_rfl) Q) :
    MatMaintainable ops LM mQ.toSumQuery := by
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
  rcases theo_qhLang_equiv_q_hierarchical_cq.1 mQ hqh mQ.head mQ.head_not_mem encExt encBase
      ⟨rfl, rfl, rfl, rfl⟩ rfl with ⟨Q, hHq, _, _, hQcov, hsim⟩
  rcases hCQ Q hQcov with ⟨A₀, C_p0, C_u0, C_d0, Inv₀, hp₀, hu₀, he₀, hpres₀⟩
  let pad := 10
  let shiftB := 10 + LM.mats.length + 1
  let matStep : Fin LM.mats.length → URAMStmt := fun mi =>
    let A_m := LM.mats[mi]
    let hA_m : A_m ∈ Sch.toBinaryVoc.rels := (LM.mats_mem A_m).mp (List.getElem_mem mi.isLt)
    let ci1 := LM.sizes.idxOf (Sch.typeOf A_m).1
    let ci2 := LM.sizes.idxOf (Sch.typeOf A_m).2
    URAMStmt.seqList [
      .instr (.nConst 4 mi.val),
      .instr (.nBin .eq 4 1 4),
      .ifnz 4 (URAMStmt.seqList [
        .instr (.nConst 5 ci1), .instr (.nLoad 5 1 5),
        .instr (.nConst 6 ci2), .instr (.nLoad 6 1 6),
        .instr (.nBin .le 7 2 5), .instr (.nBin .le 8 3 6),
        .instr (.nBin .mul 7 7 8),
        .ifnz 7 (.seq (loadUpdIntoProg LM.toBinaryVocLayout (fun _ _ => le_rfl) A_m hA_m
            A₀.updKindReg A₀.updRelReg A₀.updArgRegs A₀.updKReg pad)
          (A₀.update.shift pad shiftB)) .skip
      ]) .skip]
  let A : URAMDynAlg ops 2 2 := {
    preproc := .seq (copyMatToShiftedProg LM)
      (.seq clearRegsProg (A₀.preproc.shift pad shiftB))
    update := URAMStmt.seqList ((List.finRange LM.mats.length).map matStep)
    enumInit := A₀.enumInit.shift pad shiftB
    enumNext := A₀.enumNext.shift pad shiftB
    preproc_valid := ⟨copyMatToShiftedProg_valid ops LM, clearRegsProg_valid ops,
      URAMStmt.shift_valid pad shiftB A₀.preproc_valid⟩
    update_valid := URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨mi, _, rfl⟩
      exact ⟨trivial, trivial, ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        ⟨⟨loadUpdIntoProg_valid ops _ _ _ _ _ _ _ _ _,
          URAMStmt.shift_valid pad shiftB A₀.update_valid⟩, trivial⟩⟩, trivial⟩⟩
    enumInit_valid := URAMStmt.shift_valid pad shiftB A₀.enumInit_valid
    enumNext_valid := URAMStmt.shift_valid pad shiftB A₀.enumNext_valid
    updKindReg := 0
    updRelReg := 1
    updArgRegs := fun j => 2 + j.val
    updKReg := 0
    doneReg := A₀.doneReg + pad
    outRegs := fun j => A₀.outRegs j + pad
    outKReg := A₀.outKReg + pad }
  let Inv : MatInstance K Sch → URAMState K → Prop := fun I σ =>
    (∀ ci : Fin LM.sizes.length,
      σ.nMem 1 ci.val =
        (I.sizeVal LM.sizes[ci] ((LM.sizes_mem _).mp (List.getElem_mem ci.isLt))).val) ∧
    Inv₀ (encBase.toDatabase I) (σ.shiftedView pad shiftB)
  have hsplice_self :
      ∀ σ : URAMState K, σ.spliceShift pad shiftB (σ.shiftedView pad shiftB) = σ := by
    intro σ; ext r <;> simp only [URAMState.spliceShift_eq, URAMState.shiftedView_eq] <;>
      split_ifs with h <;> first | rfl | rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  have hsh_splice :
      ∀ σ τ : URAMState K, (σ.spliceShift pad shiftB τ).shiftedView pad shiftB = τ := by
    intro σ τ; ext r <;> simp [URAMState.shiftedView_eq, URAMState.spliceShift_eq]
  refine ⟨A, 3 * (3 * LM.sizes.length + LM.mats.length * 52 + 5 + 9 + C_p0),
    LM.mats.length * (2 * C_u0 + 25) + 1, 2 * C_d0, Inv, ?_, ?_, ?_, ?_⟩
  · -- 1. Preprocessing
    intro I σ_in hEnc
    rcases copyMatToShiftedProg_exec ops LM I σ_in hEnc with
      ⟨σ₁, t₁, hex₁, ht₁, hlt₁, hrg₁, hkr₁, hhi₁, hc₁, hrels₁⟩
    rcases clearRegsProg_exec ops σ₁ hrg₁ hkr₁ with ⟨σ₂, hex₂, hnm₂, hkm₂, hnr₂, hkr₂⟩
    have hEnc₂ : (Database.sparseEncoding LM.toBinaryVocLayout).Encodes
        (encBase.toDatabase I) (σ₂.shiftedView pad shiftB) := by
      refine ⟨fun r => by simp [URAMState.shiftedView_eq, hnr₂],
        fun r => by simp [URAMState.shiftedView_eq, hkr₂],
        fun b hb a => by
          simp only [URAMState.shiftedView_eq, hnm₂, hkm₂]; exact hhi₁ b hb a,
        fun ci => by simp only [URAMState.shiftedView_eq, hnm₂]; exact hc₁ ci,
        fun mi => by
          rcases hrels₁ mi with ⟨ts, hnd, hmem, hlen, htups⟩
          exact ⟨ts, hnd, hmem, by simpa [URAMState.shiftedView_eq, hnm₂] using hlen,
            fun t => ⟨by simpa [URAMState.shiftedView_eq, hkm₂] using (htups t).1,
              fun j => by simpa [URAMState.shiftedView_eq, hnm₂] using (htups t).2 j⟩⟩⟩
    rcases hp₀ (encBase.toDatabase I) (σ₂.shiftedView pad shiftB) trivial hEnc₂ with
      ⟨τ₀, t₃, hex₃, ht₃, hinv₀⟩
    have hex₃_sh : URAMExec ops (A₀.preproc.shift pad shiftB)
        σ₂ (σ₂.spliceShift pad shiftB τ₀) t₃ := by
      have h := hex₃.shift pad shiftB σ₂; rwa [hsplice_self] at h
    have hsz := (encBase.size_toDatabase_bounds I).2
    change t₃ ≤ C_p0 * ((encBase.toDatabase I).size + 1) at ht₃
    refine ⟨σ₂.spliceShift pad shiftB τ₀, t₁ + (9 + t₃), .seq hex₁ (.seq hex₂ hex₃_sh), ?_,
      fun ci => ?_, ?_⟩
    · nlinarith
    · simp only [URAMState.spliceShift_eq, show (1 : ℕ) < shiftB by omega, ↓reduceIte, hnm₂]
      rw [(hlt₁ 1 (by omega)).1]
      exact hEnc.2.2.2.1 ci
    · rw [hsh_splice]; exact hinv₀
  · -- 2. Update
    intro I σ u ⟨hdims, hinv₀⟩
    let σ_u := loadMatUpdate LM A.updKindReg A.updRelReg (A.updArgRegs 0) (A.updArgRegs 1)
      A.updKReg u σ
    have hsh_u : σ_u.shiftedView pad shiftB = σ.shiftedView pad shiftB := by
      cases u with
      | addEntry A_u _ i j k =>
        ext q
        · simp [URAMState.shiftedView_eq, σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq,
          URAMState.setKReg_eq,
            show q + pad ≠ 1 by omega, show q + pad ≠ 2 by omega, show q + pad ≠ 3 by omega]
        · simp [URAMState.shiftedView_eq, σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq,
          URAMState.setKReg_eq]
        · rfl
        · rfl
      | delEntry A_u _ i j =>
        ext q
        · simp [URAMState.shiftedView_eq, σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq,
          URAMState.setKReg_eq,
            show q + pad ≠ 1 by omega, show q + pad ≠ 2 by omega, show q + pad ≠ 3 by omega]
        · simp [URAMState.shiftedView_eq, σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq,
          URAMState.setKReg_eq]
        · rfl
        · rfl
    have hmem_u : σ_u.nMem = σ.nMem ∧ σ_u.kMem = σ.kMem := by cases u <;> exact ⟨rfl, rfl⟩
    have handleUpdate : ∀ (A_u : M) (hA_u : A_u ∈ Sch.mats) (i j : ℕ+) (kindVal : ℕ) (kVal : K)
        (u_db : Database.Update K Sch.toBinaryVoc),
        σ_u.nReg 0 = kindVal → σ_u.nReg 1 = LM.mats.idxOf A_u →
        σ_u.nReg 2 = i.val → σ_u.nReg 3 = j.val → σ_u.kReg 0 = kVal →
        (match u_db with
         | .insert r _ t k => r = A_u ∧ kindVal = 1 ∧ kVal = k ∧ t 0 = i ∧ t 1 = j
         | .delete r _ t => r = A_u ∧ kindVal = 0 ∧ kVal = 0 ∧ t 0 = i ∧ t 1 = j) →
        (if i.val ≤ (I.dim (Sch.typeOf A_u).1 (Sch.type_mem A_u hA_u).1).val ∧
            j.val ≤ (I.dim (Sch.typeOf A_u).2 (Sch.type_mem A_u hA_u).2).val then
           encBase.toDatabase (I.applyUpdate u) = (encBase.toDatabase I).applyUpdate u_db
         else I.applyUpdate u = I) →
        ∃ σ' t_u, URAMExec ops A.update σ_u σ' t_u ∧
          t_u ≤ LM.mats.length * (2 * C_u0 + 25) + 1 ∧ Inv (I.applyUpdate u) σ' := by
      intro A_u hA_u i j kindVal kVal u_db hr0 hr1 hr2 hr3 hk0 hudb hdb_eq
      have hA_mem : A_u ∈ LM.mats := (LM.mats_mem A_u).mpr hA_u
      let mi_u : Fin LM.mats.length := ⟨LM.mats.idxOf A_u, List.idxOf_lt_length_of_mem hA_mem⟩
      have hmi_get : LM.mats[mi_u] = A_u := List.getElem_idxOf mi_u.isLt
      have hstep : ∀ (mi : Fin LM.mats.length) (I_cur : MatInstance K Sch) (τ : URAMState K),
          (∀ ci : Fin LM.sizes.length,
            τ.nMem 1 ci.val =
              (I.sizeVal LM.sizes[ci] ((LM.sizes_mem _).mp (List.getElem_mem ci.isLt))).val) →
          τ.nReg 0 = kindVal → τ.nReg 1 = mi_u.val → τ.nReg 2 = i.val → τ.nReg 3 = j.val →
          τ.kReg 0 = kVal →
          Inv₀ (encBase.toDatabase I_cur) (τ.shiftedView pad shiftB) →
          (mi = mi_u → I_cur = I) →
          ∃ τ' t, URAMExec ops (matStep mi) τ τ' t ∧ t ≤ 2 * C_u0 + 25 ∧
            (∀ ci : Fin LM.sizes.length,
              τ'.nMem 1 ci.val =
                (I.sizeVal LM.sizes[ci] ((LM.sizes_mem _).mp (List.getElem_mem ci.isLt))).val) ∧
            τ'.nReg 0 = kindVal ∧ τ'.nReg 1 = mi_u.val ∧ τ'.nReg 2 = i.val ∧ τ'.nReg 3 = j.val ∧
            τ'.kReg 0 = kVal ∧
            Inv₀ (encBase.toDatabase (if mi = mi_u then I.applyUpdate u else I_cur))
              (τ'.shiftedView pad shiftB) := by
        intro mi I_cur τ hd_τ h0 h1 h2 h3 hk hinv_τ hIcur
        let τ₁ := (URAMInstr.nConst 4 mi.val).step ops τ
        let τ₂ := (URAMInstr.nBin .eq 4 1 4).step ops τ₁
        have hτ₂_sh : τ₂.shiftedView pad shiftB = τ.shiftedView pad shiftB := by
          ext q <;> simp [URAMState.shiftedView_eq, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            show q + pad ≠ 4 by omega]
        by_cases hmeq : mi = mi_u
        · subst hmeq
          rw [hIcur rfl] at hinv_τ
          have h4_nz : τ₂.nReg 4 ≠ 0 := by
            simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1]
          let ci1 := LM.sizes.idxOf (Sch.typeOf LM.mats[mi_u]).1
          let ci2 := LM.sizes.idxOf (Sch.typeOf LM.mats[mi_u]).2
          have hci1_lt : ci1 < LM.sizes.length :=
            List.idxOf_lt_length_of_mem ((LM.sizes_mem _).mpr
              (Sch.type_mem LM.mats[mi_u] ((LM.mats_mem _).mp (List.getElem_mem mi_u.isLt))).1)
          have hci2_lt : ci2 < LM.sizes.length :=
            List.idxOf_lt_length_of_mem ((LM.sizes_mem _).mpr
              (Sch.type_mem LM.mats[mi_u] ((LM.mats_mem _).mp (List.getElem_mem mi_u.isLt))).2)
          have hd1_eq :
              τ.nMem 1 ci1 = (I.dim (Sch.typeOf A_u).1 (Sch.type_mem A_u hA_u).1).val := by
            have hget := hd_τ ⟨ci1, hci1_lt⟩
            have hsz_eq : LM.sizes[ci1]'hci1_lt = (Sch.typeOf A_u).1 := by
              rw [List.getElem_idxOf hci1_lt, hmi_get]
            have hconv : ∀ (s : SizeSym S) (hs : s ∈ Sch.sizes), s = (Sch.typeOf A_u).1 →
                (I.sizeVal s hs).val =
                  (I.dim (Sch.typeOf A_u).1 (Sch.type_mem A_u hA_u).1).val := by
              rintro _ _ rfl; rfl
            exact hget.trans (hconv _ _ hsz_eq)
          have hd2_eq :
              τ.nMem 1 ci2 = (I.dim (Sch.typeOf A_u).2 (Sch.type_mem A_u hA_u).2).val := by
            have hget := hd_τ ⟨ci2, hci2_lt⟩
            have hsz_eq : LM.sizes[ci2]'hci2_lt = (Sch.typeOf A_u).2 := by
              rw [List.getElem_idxOf hci2_lt, hmi_get]
            have hconv : ∀ (s : SizeSym S) (hs : s ∈ Sch.sizes), s = (Sch.typeOf A_u).2 →
                (I.sizeVal s hs).val =
                  (I.dim (Sch.typeOf A_u).2 (Sch.type_mem A_u hA_u).2).val := by
              rintro _ _ rfl; rfl
            exact hget.trans (hconv _ _ hsz_eq)
          let τ₃ := (URAMInstr.nConst 5 ci1).step ops τ₂
          let τ₄ := (URAMInstr.nLoad 5 1 5).step ops τ₃
          let τ₅ := (URAMInstr.nConst 6 ci2).step ops τ₄
          let τ₆ := (URAMInstr.nLoad 6 1 6).step ops τ₅
          let τ₇ := (URAMInstr.nBin .le 7 2 5).step ops τ₆
          let τ₈ := (URAMInstr.nBin .le 8 3 6).step ops τ₇
          let τ₉ := (URAMInstr.nBin .mul 7 7 8).step ops τ₈
          have hτ₉_sh : τ₉.shiftedView pad shiftB = τ.shiftedView pad shiftB := by
            ext q <;> simp [URAMState.shiftedView_eq, τ₉, τ₈, τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁,
              URAMInstr.step_eq, URAMState.setNReg_eq,
              show q + pad ≠ 4 by omega, show q + pad ≠ 5 by omega,
              show q + pad ≠ 6 by omega, show q + pad ≠ 7 by omega, show q + pad ≠ 8 by omega]
          have hτ₉_r7 : τ₉.nReg 7 =
              if i.val ≤ (I.dim (Sch.typeOf A_u).1 (Sch.type_mem A_u hA_u).1).val ∧
                 j.val ≤ (I.dim (Sch.typeOf A_u).2 (Sch.type_mem A_u hA_u).2).val
              then 1 else 0 := by
            simp only [τ₉, τ₈, τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              NBinOp.eval_eq, Function.update_self,
              Function.update_of_ne (show (7 : ℕ) ≠ 8 by omega),
              Function.update_of_ne (show (2 : ℕ) ≠ 6 by omega),
              Function.update_of_ne (show (2 : ℕ) ≠ 5 by omega),
              Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega),
              Function.update_of_ne (show (3 : ℕ) ≠ 7 by omega),
              Function.update_of_ne (show (3 : ℕ) ≠ 6 by omega),
              Function.update_of_ne (show (3 : ℕ) ≠ 5 by omega),
              Function.update_of_ne (show (3 : ℕ) ≠ 4 by omega),
              Function.update_of_ne (show (5 : ℕ) ≠ 6 by omega),
              h2, h3, hd1_eq, hd2_eq]
            by_cases h1 : i.val ≤ (I.dim (Sch.typeOf A_u).1 (Sch.type_mem A_u hA_u).1).val
            · by_cases h2' : j.val ≤ (I.dim (Sch.typeOf A_u).2 (Sch.type_mem A_u hA_u).2).val
              · simp [h1, h2']
              · simp [h1, h2']
            · simp [h1]
          have hτ₉_low : τ₉.nReg 0 = kindVal ∧ τ₉.nReg 1 = mi_u.val ∧ τ₉.nReg 2 = i.val ∧
              τ₉.nReg 3 = j.val ∧ τ₉.kReg 0 = kVal := by
            have hlt4 : ∀ r < 4, τ₉.nReg r = τ.nReg r := fun r hr => by
              simp only [τ₉, τ₈, τ₇, τ₆, τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq,
                URAMState.setNReg_eq,
                Function.update_of_ne (show r ≠ 7 by omega),
                Function.update_of_ne (show r ≠ 8 by omega),
                Function.update_of_ne (show r ≠ 6 by omega),
                Function.update_of_ne (show r ≠ 5 by omega),
                Function.update_of_ne (show r ≠ 4 by omega)]
            have hk9 : τ₉.kReg 0 = τ.kReg 0 := rfl
            exact ⟨(hlt4 0 (by omega)).trans h0, (hlt4 1 (by omega)).trans h1,
              (hlt4 2 (by omega)).trans h2, (hlt4 3 (by omega)).trans h3, hk9.trans hk⟩
          by_cases hbd : i.val ≤ (I.dim (Sch.typeOf A_u).1 (Sch.type_mem A_u hA_u).1).val ∧
              j.val ≤ (I.dim (Sch.typeOf A_u).2 (Sch.type_mem A_u hA_u).2).val
          · have h7_nz : τ₉.nReg 7 ≠ 0 := by rw [hτ₉_r7, ite_eq_left hbd]; exact Nat.one_ne_zero
            have hA_m : LM.mats[mi_u] ∈ Sch.toBinaryVoc.rels :=
              (LM.mats_mem _).mp (List.getElem_mem mi_u.isLt)
            rcases loadUpdIntoProg_exec_uncond ops LM.toBinaryVocLayout (fun _ _ => le_rfl)
                LM.mats[mi_u] hA_m A₀.updKindReg A₀.updRelReg A₀.updArgRegs A₀.updKReg
                pad shiftB (by dsimp only [pad]; omega) (by dsimp only [pad]; omega)
                u_db τ₉ (by
                  cases u_db with
                  | insert r _ t k =>
                    rcases hudb with ⟨rfl, rfl, rfl, ht0, ht1⟩
                    exact ⟨hmi_get.symm, hτ₉_low.1, hτ₉_low.2.2.2.2, fun idx => by
                      fin_cases idx
                      · exact hτ₉_low.2.2.1.trans (congrArg PNat.val ht0.symm)
                      · exact hτ₉_low.2.2.2.1.trans (congrArg PNat.val ht1.symm)⟩
                  | delete r _ t =>
                    rcases hudb with ⟨rfl, rfl, rfl, ht0, ht1⟩
                    exact ⟨hmi_get.symm, hτ₉_low.1, hτ₉_low.2.2.2.2, fun idx => by
                      fin_cases idx
                      · exact hτ₉_low.2.2.1.trans (congrArg PNat.val ht0.symm)
                      · exact hτ₉_low.2.2.2.1.trans (congrArg PNat.val ht1.symm)⟩) with
              ⟨τ_l, t_l, hex_l, ht_l, hnm_l, hkm_l, hlow_l, hload_l⟩
            rw [hτ₉_sh] at hload_l
            rcases hu₀ (encBase.toDatabase I) (τ.shiftedView pad shiftB) u_db trivial trivial
                hinv_τ with ⟨τ_out, t_u, hex_u, ht_u, hinv_out⟩
            have hex_u_sh : URAMExec ops (A₀.update.shift pad shiftB)
                τ_l (τ_l.spliceShift pad shiftB τ_out) t_u := by
              have h := hex_u.shift pad shiftB τ_l
              rwa [← hload_l, hsplice_self] at h
            refine ⟨τ_l.spliceShift pad shiftB τ_out,
              1 + (1 + ((1 + (1 + (1 + (1 + (1 + (1 + (1 + ((t_l + t_u) + 1)))))))) + 1)),
              .seq (.instr _ _) (.seq (.instr _ _)
                (.ifnz_true h4_nz (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                  (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                    (.seq (.instr _ _) (.ifnz_true h7_nz (.seq hex_l hex_u_sh))))))))))),
              by change t_u ≤ C_u0 * (1 + 1) at ht_u; omega,
              fun ci => by
                simp only [URAMState.spliceShift_eq, show (1 : ℕ) < shiftB by omega, ↓reduceIte,
                  hnm_l]
                exact hd_τ ci,
              by simp only [URAMState.spliceShift_eq, show (0 : ℕ) < pad by omega, ↓reduceIte]
                 exact (hlow_l 0 (by omega)).1.trans hτ₉_low.1,
              by simp only [URAMState.spliceShift_eq, show (1 : ℕ) < pad by omega, ↓reduceIte]
                 exact (hlow_l 1 (by omega)).1.trans hτ₉_low.2.1,
              by simp only [URAMState.spliceShift_eq, show (2 : ℕ) < pad by omega, ↓reduceIte]
                 exact (hlow_l 2 (by omega)).1.trans hτ₉_low.2.2.1,
              by simp only [URAMState.spliceShift_eq, show (3 : ℕ) < pad by omega, ↓reduceIte]
                 exact (hlow_l 3 (by omega)).1.trans hτ₉_low.2.2.2.1,
              by simp only [URAMState.spliceShift_eq, show (0 : ℕ) < pad by omega, ↓reduceIte]
                 exact (hlow_l 0 (by omega)).2.trans hτ₉_low.2.2.2.2, ?_⟩
            simp only [↓reduceIte, hsh_splice]
            rw [ite_eq_left hbd] at hdb_eq
            rw [hdb_eq]; exact hinv_out
          · have h7_z : τ₉.nReg 7 = 0 := by rw [hτ₉_r7, ite_eq_right hbd]
            refine ⟨τ₉, 1 + (1 + ((1 + (1 + (1 + (1 + (1 + (1 + (1 + (0 + 1)))))))) + 1)),
              .seq (.instr _ _) (.seq (.instr _ _)
                (.ifnz_true h4_nz (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                  (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
                    (.seq (.instr _ _) (.ifnz_false h7_z (.skip _))))))))))),
              by omega, hd_τ, hτ₉_low.1, hτ₉_low.2.1, hτ₉_low.2.2.1, hτ₉_low.2.2.2.1,
              hτ₉_low.2.2.2.2, ?_⟩
            simp only [↓reduceIte, hτ₉_sh]
            rw [ite_eq_right hbd] at hdb_eq
            rw [hdb_eq]; exact hinv_τ
        · have hne_val : mi_u.val ≠ mi.val := fun h => hmeq (Fin.ext h.symm)
          have h4_z : τ₂.nReg 4 = 0 := by
            simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1, hne_val]
          refine ⟨τ₂, 1 + (1 + (0 + 1)),
            .seq (.instr _ _) (.seq (.instr _ _) (.ifnz_false h4_z (.skip _))),
            by omega, hd_τ,
            by simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, h0],
            by simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, h1],
            by simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, h2],
            by simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, h3],
            hk, by simp only [hmeq, ↓reduceIte, hτ₂_sh]; exact hinv_τ⟩
      have hloop : ∀ (ls : List (Fin LM.mats.length)), ls.Nodup →
          ∀ (I_cur : MatInstance K Sch) (τ : URAMState K),
          (∀ ci : Fin LM.sizes.length,
            τ.nMem 1 ci.val =
              (I.sizeVal LM.sizes[ci] ((LM.sizes_mem _).mp (List.getElem_mem ci.isLt))).val) →
          τ.nReg 0 = kindVal → τ.nReg 1 = mi_u.val → τ.nReg 2 = i.val → τ.nReg 3 = j.val →
          τ.kReg 0 = kVal →
          Inv₀ (encBase.toDatabase I_cur) (τ.shiftedView pad shiftB) →
          (mi_u ∈ ls → I_cur = I) →
          ∃ τ' t, URAMExec ops (URAMStmt.seqList (ls.map matStep)) τ τ' t ∧
            t ≤ ls.length * (2 * C_u0 + 25) ∧
            (∀ ci : Fin LM.sizes.length,
              τ'.nMem 1 ci.val =
                (I.sizeVal LM.sizes[ci] ((LM.sizes_mem _).mp (List.getElem_mem ci.isLt))).val) ∧
            Inv₀ (encBase.toDatabase (if mi_u ∈ ls then I.applyUpdate u else I_cur))
              (τ'.shiftedView pad shiftB) := by
        intro ls; induction ls with
        | nil =>
          intro _ I_cur τ hd _ _ _ _ _ hinv _
          exact ⟨τ, 0, .skip τ, by simp, hd, by simpa using hinv⟩
        | cons mi rest ih =>
          intro hnd I_cur τ hd h0 h1 h2 h3 hk hinv hIcur
          rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
          rcases hstep mi I_cur τ hd h0 h1 h2 h3 hk hinv
              (fun h => hIcur (h ▸ List.mem_cons_self)) with
            ⟨τ₁, t₁, hex₁, ht₁, hd₁, h0₁, h1₁, h2₁, h3₁, hk₁, hinv₁⟩
          cases rest with
          | nil =>
            refine ⟨τ₁, t₁, hex₁, ?_, hd₁, ?_⟩
            · simpa using ht₁
            · by_cases hmeq : mi = mi_u
              · subst hmeq; simpa using hinv₁
              · have hne : mi_u ≠ mi := Ne.symm hmeq
                simpa [hmeq, hne] using hinv₁
          | cons mi₂ ms =>
            have hIcur' : mi_u ∈ mi₂ :: ms →
                (if mi = mi_u then I.applyUpdate u else I_cur) = I := by
              intro hm; have hne : mi ≠ mi_u := fun h => hnot (h ▸ hm)
              simp only [hne, ↓reduceIte]; exact hIcur (List.mem_cons_of_mem _ hm)
            rcases ih hnd' (if mi = mi_u then I.applyUpdate u else I_cur) τ₁
                hd₁ h0₁ h1₁ h2₁ h3₁ hk₁ hinv₁ hIcur' with ⟨τ', t₂, hex₂, ht₂, hd', hinv'⟩
            refine ⟨τ', t₁ + t₂, ?_, (by simp only [List.length_cons] at ht₂ ⊢; nlinarith), hd', ?_⟩
            · change URAMExec ops (.seq (matStep mi) (URAMStmt.seqList _)) τ τ' _
              exact .seq hex₁ hex₂
            · by_cases hmeq : mi = mi_u
              · subst hmeq
                simp only [List.mem_cons, true_or, ↓reduceIte]
                simpa [hnot] using hinv'
              · have hne : mi_u ≠ mi := Ne.symm hmeq
                simpa [hmeq, hne] using hinv'
      rcases hloop (List.finRange LM.mats.length) (List.nodup_finRange _) I σ_u
          (fun ci => by rw [hmem_u.1]; exact hdims ci) hr0 hr1 hr2 hr3 hk0
          (by rw [hsh_u]; exact hinv₀) (fun _ => rfl) with ⟨σ', t_u, hex_u, ht_u, hd', hinv'⟩
      rw [List.length_finRange] at ht_u
      rw [ite_eq_left (List.mem_finRange mi_u)] at hinv'
      refine ⟨σ', t_u, hex_u, by omega, fun ci => ?_, hinv'⟩
      rw [matInstance_applyUpdate_sizeVal I u]
      exact hd' ci
    cases u with
    | addEntry A_u hA_u i j k =>
      have hbd_eq := toBinaryDatabase_applyUpdate I (.addEntry A_u hA_u i j k)
      exact handleUpdate A_u hA_u i j 1 k
        (.insert A_u hA_u (fun idx : Fin 2 => if idx.val = 0 then i else j) k)
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        ⟨rfl, rfl, rfl, rfl, rfl⟩ hbd_eq
    | delEntry A_u hA_u i j =>
      have hbd_eq := toBinaryDatabase_applyUpdate I (.delEntry A_u hA_u i j)
      exact handleUpdate A_u hA_u i j 0 0
        (.delete A_u hA_u (fun idx : Fin 2 => if idx.val = 0 then i else j))
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        (by simp [σ_u, loadMatUpdate_eq, A, URAMState.setNReg_eq, URAMState.setKReg_eq])
        ⟨rfl, rfl, rfl, rfl, rfl⟩ hbd_eq
  · -- 3. Enumeration
    intro I σ ⟨_, hinv₀⟩
    rcases he₀ (encBase.toDatabase I) (σ.shiftedView pad shiftB) trivial hinv₀ with
      ⟨τ_e, t_i, outs, hex_i, ht_i, htr, hnd, hmem⟩
    have hex_i_sh : URAMExec ops A.enumInit σ (σ.spliceShift pad shiftB τ_e) t_i := by
      have h := hex_i.shift pad shiftB σ; rwa [hsplice_self] at h
    have htr_sh : EnumTrace ops A.enumNext A.doneReg A.outRegs A.outKReg (2 * C_d0)
        (σ.spliceShift pad shiftB τ_e) outs :=
      enumTrace_spliceShift ops A₀.enumNext A₀.doneReg A₀.outRegs A₀.outKReg pad shiftB
        (C_d0 * ((fun _ => 1) (encBase.toDatabase I).size + 1)) (2 * C_d0)
        (by dsimp only; omega) htr σ
    refine ⟨σ.spliceShift pad shiftB τ_e, t_i, outs, hex_i_sh,
      by change t_i ≤ C_d0 * (1 + 1) at ht_i; omega, htr_sh, hnd, fun ⟨d, v⟩ => ?_⟩
    rw [hmem]
    exact qhMat_ansEnum_iff mQ Q hHq encExt rfl (hsim K) I d v
  · -- 4. Interleaved enumeration preservation
    intro I σ σ' t ⟨hdims, hinv₀⟩ hex
    rcases hex with hex_i | hex_n
    · rcases hex_i.unshift with ⟨hex₀, _, hlow⟩
      exact ⟨fun ci => by rw [(hlow 1 (by omega)).1]; exact hdims ci,
        hpres₀ (encBase.toDatabase I) _ _ t trivial hinv₀ (Or.inl hex₀)⟩
    · rcases hex_n.unshift with ⟨hex₀, _, hlow⟩
      exact ⟨fun ci => by rw [(hlow 1 (by omega)).1]; exact hdims ci,
        hpres₀ (encBase.toDatabase I) _ _ t trivial hinv₀ (Or.inr hex₀)⟩

/-- **Theorem (`theo:upper-bound-q-hierarchical-body`, `qh-MATLANG` part)**: Every `qh-MATLANG`
query `mQ` is dynamically `MatMaintainable` over any sum-maintainable zero-divisor-free
commutative semiring `K : Type` with `ops.allowNatCast = true`. -/
public theorem theo_upper_bound_q_hierarchical_matlang {K : Type} [CommSemiring K]
    [NoZeroDivisors K] {ops : URAMOps K} (hnc : ops.allowNatCast = true) (hS : SumMaintainable ops)
    (LM : MatSchemaLayout Sch) (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh) :
    MatMaintainable ops LM mQ.toSumQuery :=
  theo_upper_bound_q_hierarchical_matlang_aux ops LM mQ hqh
    (fun Q hQcov => theo_q_hierarchical_upper_bound_covered hnc hS LM.toBinaryVocLayout
      (fun _ _ => le_rfl) Q hQcov)

/-- **Theorem (`theo:upper-bound-q-hierarchical-body`)**: Paper-named alias of
`theo_upper_bound_q_hierarchical_matlang`. -/
public theorem theo_upper_bound_q_hierarchical_body {K : Type} [CommSemiring K]
    [NoZeroDivisors K] {ops : URAMOps K} (hnc : ops.allowNatCast = true) (hS : SumMaintainable ops)
    (LM : MatSchemaLayout Sch) (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh) :
    MatMaintainable ops LM mQ.toSumQuery :=
  theo_upper_bound_q_hierarchical_matlang hnc hS LM mQ hqh

/-- **Theorem (`theo:upper-bound-q-hierarchical-body`, `BoolSemiring` variant)**: Every
`qh-MATLANG` query `mQ` is dynamically `MatMaintainable` over `BoolSemiring` under
`URAMOps.standard BoolSemiring`. -/
public theorem theo_upper_bound_q_hierarchical_matlang_bool
    (LM : MatSchemaLayout Sch) (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh) :
    MatMaintainable (URAMOps.standard BoolSemiring) LM mQ.toSumQuery :=
  theo_upper_bound_q_hierarchical_matlang_aux (URAMOps.standard BoolSemiring) LM mQ hqh
    (fun Q hQcov => theo_q_hierarchical_upper_bound_covered_bool LM.toBinaryVocLayout
      (fun _ _ => le_rfl) Q hQcov)

/-- **Theorem (`theo:upper-bound-q-hierarchical-body`, `BoolSemiring` alias)**: Paper-named alias
of `theo_upper_bound_q_hierarchical_matlang_bool`. -/
public theorem theo_upper_bound_q_hierarchical_body_bool
    (LM : MatSchemaLayout Sch) (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh) :
    MatMaintainable (URAMOps.standard BoolSemiring) LM mQ.toSumQuery :=
  theo_upper_bound_q_hierarchical_matlang_bool LM mQ hqh

end QhMatlangUpper

end

end Papers.arxiv_2310_04118
