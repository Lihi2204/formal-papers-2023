module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky
public import Papers.arxiv_2307_04499.UndecSharedDef
import Papers.arxiv_2307_04499.UndecCommon

/-!
# Fragment Membership and Primitive Recursiveness of `redShared`

This module proves syntactic membership in `FO^2[~]` (`redShared_isFOtwoeq`) and primitive
recursiveness (`primrec_redShared`) for the shared-process reduction `redShared` defined in
`UndecSharedDef.lean`.

## Main results

* `Papers.arxiv_2307_04499.redShared_isFOtwoeq`: syntactic `FO^2[~]` membership of `redShared M`.
* `Papers.arxiv_2307_04499.primrec_redShared`: primitive recursiveness of `redShared`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Syntactic membership in `FO^2[~]` -/

private lemma shGe1S_inFrag {aS a v : ℕ} (ha : a < aS) (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false false aS 8 fv (shGe1S a v) :=
  InFrag.ex (by omega) ((InFrag.sim hv (by omega) (by simp [hvf]) (by simp)).conj
    (InFrag.actS ha (by omega) (by simp)))

private lemma shGe2S_inFrag {aS a v : ℕ} (ha : a < aS) (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false false aS 8 fv (shGe2S a v) :=
  InFrag.ex (by omega) ((InFrag.sim hv (by omega) (by simp [hvf]) (by simp)).conj
    ((InFrag.actS ha (by omega) (by simp)).conj
      (InFrag.ex hv ((InFrag.sim hv (by omega) (by simp) (by simp)).conj
        ((InFrag.equal hv (by omega) (by simp) (by simp)).neg.conj
          (InFrag.actS ha hv (by simp)))))))

private lemma shGe1E_inFrag {aS b v : ℕ} (hb : b < 8) (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false false aS 8 fv (shGe1E b v) :=
  InFrag.ex (by omega) ((InFrag.sim hv (by omega) (by simp [hvf]) (by simp)).conj
    (InFrag.actE hb (by omega) (by simp)))

private lemma shGe2E_inFrag {aS b v : ℕ} (hb : b < 8) (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false false aS 8 fv (shGe2E b v) :=
  InFrag.ex (by omega) ((InFrag.sim hv (by omega) (by simp [hvf]) (by simp)).conj
    ((InFrag.actE hb (by omega) (by simp)).conj
      (InFrag.ex hv ((InFrag.sim hv (by omega) (by simp) (by simp)).conj
        ((InFrag.equal hv (by omega) (by simp) (by simp)).neg.conj
          (InFrag.actE hb hv (by simp)))))))

private lemma shCntS_inFrag {aS a v : ℕ} (m : Fin 3) (ha : a < aS) (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag false false aS 8 fv (shCntS a m v) := by
  rcases m with ⟨_ | _ | _ | _, hm⟩
  · exact (shGe1S_inFrag ha hv hvf).neg
  · exact (shGe1S_inFrag ha hv hvf).conj (shGe2S_inFrag ha hv hvf).neg
  · exact shGe2S_inFrag ha hv hvf
  · omega

private lemma shCntE_inFrag {aS b v : ℕ} (m : Fin 3) (hb : b < 8) (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag false false aS 8 fv (shCntE b m v) := by
  rcases m with ⟨_ | _ | _ | _, hm⟩
  · exact (shGe1E_inFrag hb hv hvf).neg
  · exact (shGe1E_inFrag hb hv hvf).conj (shGe2E_inFrag hb hv hvf).neg
  · exact shGe2E_inFrag hb hv hvf
  · omega

private lemma shExists_inFrag {aS : ℕ} {P : ℕ → RawFormula}
    (hP : InFrag false false aS 8 (insert 0 ∅) (P 0)) :
    InFrag false false aS 8 ∅ (shExists P) :=
  InFrag.ex (by omega) ((InFrag.procSE (by omega) (by simp)).conj hP)

private lemma shAtMostOne_inFrag {aS : ℕ} {P : ℕ → RawFormula}
    (hP0 : InFrag false false aS 8 (insert 0 ∅) (P 0))
    (hP1 : InFrag false false aS 8 (insert 1 (insert 0 ∅)) (P 1)) :
    InFrag false false aS 8 ∅ (shAtMostOne P) :=
  (InFrag.ex (by omega) ((InFrag.procSE (by omega) (by simp)).conj
    (hP0.conj (InFrag.ex (by omega) ((InFrag.procSE (by omega) (by simp)).conj
      ((InFrag.equal (by omega) (by omega) (by simp) (by simp)).neg.conj hP1)))))).neg

private lemma shCntState_inFrag (M : MinskyMachine) (c : Bool) (x1 y1 x2 y2 : Fin 3)
    {v : ℕ} (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false false (shAS M) 8 fv (shCntState M c x1 y1 x2 y2 v) :=
  ((shCntS_inFrag x1 (by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega) hv hvf).conj
    (shCntE_inFrag y1 (by cases c <;> simp [shB1_eq]) hv hvf)).conj
    ((shCntS_inFrag x2 (by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega) hv hvf).conj
      (shCntE_inFrag y2 (by cases c <;> simp [shB2_eq]) hv hvf))

private lemma shMidAny_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag false false (shAS M) 8 fv (shMidAny M v) :=
  ((((shCntState_inFrag M false 1 0 0 0 hv hvf).disj
      (shCntState_inFrag M false 1 1 0 0 hv hvf)).disj
    (shCntState_inFrag M false 1 1 1 0 hv hvf)).disj
   (((shCntState_inFrag M true 1 0 0 0 hv hvf).disj
      (shCntState_inFrag M true 1 1 0 0 hv hvf)).disj
    (shCntState_inFrag M true 1 1 1 0 hv hvf))).disj
  ((((shCntState_inFrag M false 2 1 1 1 hv hvf).disj
      (shCntState_inFrag M false 2 2 1 1 hv hvf)).disj
    (shCntState_inFrag M false 2 2 2 1 hv hvf)).disj
   (((shCntState_inFrag M true 2 1 1 1 hv hvf).disj
      (shCntState_inFrag M true 2 2 1 1 hv hvf)).disj
    (shCntState_inFrag M true 2 2 2 1 hv hvf)))

private lemma shHasSt_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag false false (shAS M) 8 fv (shHasSt M v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hφ
  exact shGe1S_inFrag (by have := List.mem_range.mp hq; dsimp [shAS_eq]; omega) hv hvf

private lemma shHasTr_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag false false (shAS M) 8 fv (shHasTr M v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
  exact shGe1S_inFrag (by have := List.mem_range.mp hk; dsimp [shAS_eq]; omega) hv hvf

private lemma shHasTrOp_inFrag (M : MinskyMachine) (op : MinskyOp) {v : ℕ} (hv : v < 2)
    {fv : Set ℕ} (hvf : v ∈ fv) : InFrag false false (shAS M) 8 fv (shHasTrOp M op v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
  have := List.mem_range.mp hk
  cases M.trans[k]? with
  | none => exact InFrag.falsum
  | some t =>
    dsimp only; split_ifs
    · exact shGe1S_inFrag (by dsimp [shAS_eq]; omega) hv hvf
    · exact InFrag.falsum

private lemma shHasSysCtrl_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag false false (shAS M) 8 fv (shHasSysCtrl M v) :=
  ((shHasSt_inFrag M hv hvf).disj (shHasTr_inFrag M hv hvf)).disj
    ((shGe1S_inFrag (by dsimp [shAS_eq, shSAck_eq]; omega) hv hvf).disj
      (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) hv hvf))

/-- For any valid Minsky machine `M`, `redShared M` belongs to `FO^2[~]`. -/
theorem redShared_isFOtwoeq (M : MinskyMachine) (hM : M.Valid) :
    IsFOtwoeq (redShared M).1.1 (redShared M).1.2 (redShared M).2 := by
  rw [MinskyMachine.valid_iff] at hM
  refine InFrag.toIsFOtwoeq ?_
  have hE0 : shESt < 8 := by decide
  have hE1 : shETr < 8 := by decide
  have hE2 : shEAck < 8 := by decide
  have hE3 : shEFin < 8 := by decide
  have hproc : InFrag false false (shAS M) 8 ∅ (RawFormula.ex 0 (fProcSE 0)) :=
    InFrag.ex (by omega) (InFrag.procSE (by omega) (by simp))
  have hC1 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC1 M v) :=
    fun {_} hv {_} hvf => (shHasSt_inFrag M hv hvf).conj (shGe1E_inFrag (by omega) hv hvf).neg
  have hC2 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC2 M v) :=
    fun {_} hv {_} hvf => ((shHasSt_inFrag M hv hvf).conj (shGe1E_inFrag (by omega) hv hvf)).conj
      (shHasTr_inFrag M hv hvf).neg
  have hC3 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC3 M v) :=
    fun {_} hv {_} hvf => (shHasTr_inFrag M hv hvf).conj (shGe1E_inFrag (by omega) hv hvf).neg
  have hC4 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC4 M v) :=
    fun {_} hv {_} hvf => (shGe1E_inFrag (by omega) hv hvf).conj
      (shGe1S_inFrag (by dsimp [shAS_eq, shSAck_eq]; omega) hv hvf).neg
  have hC5 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC5 M v) :=
    fun {_} hv {_} hvf => (shGe1S_inFrag (by dsimp [shAS_eq, shSAck_eq]; omega) hv hvf).conj
      (shGe1E_inFrag (by omega) hv hvf).neg
  have hC6 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC6 M v) :=
    fun {_} hv {_} hvf => (shGe1E_inFrag (by omega) hv hvf).conj
      (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) hv hvf).neg
  have hC7 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC7 M v) :=
    fun {_} hv {_} hvf => (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) hv hvf).conj
      (shGe1E_inFrag (by omega) hv hvf).neg
  have hC12 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC12 M v) :=
    fun {_} hv {_} hvf => (shHasSt_inFrag M hv hvf).conj (shHasTr_inFrag M hv hvf).neg
  have hC36 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC36 M v) :=
    fun {_} hv {_} hvf => (shHasTr_inFrag M hv hvf).conj
      (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) hv hvf).neg
  have hC37 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shC37 M v) :=
    fun {_} hv {_} hvf => (shHasTr_inFrag M hv hvf).conj (shGe1E_inFrag (by omega) hv hvf).neg
  have hIncDec : ∀ {v} (_ : v < 2) {fv}, v ∈ fv →
      InFrag false false (shAS M) 8 fv (shHasTrIncDec M v) :=
    fun {_} hv {_} hvf => ((shHasTrOp_inFrag M (.inc false) hv hvf).disj
      (shHasTrOp_inFrag M (.inc true) hv hvf)).disj
      ((shHasTrOp_inFrag M (.dec false) hv hvf).disj (shHasTrOp_inFrag M (.dec true) hv hvf))
  have hIs1 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shIs1 M v) :=
    fun {_} hv {_} hvf => ((shCntState_inFrag M false 1 0 0 0 hv hvf).disj
      (shCntState_inFrag M true 1 0 0 0 hv hvf)).disj
      ((shCntState_inFrag M false 2 1 1 1 hv hvf).disj (shCntState_inFrag M true 2 1 1 1 hv hvf))
  have hIs2 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shIs2 M v) :=
    fun {_} hv {_} hvf => ((shCntState_inFrag M false 1 1 0 0 hv hvf).disj
      (shCntState_inFrag M true 1 1 0 0 hv hvf)).disj
      ((shCntState_inFrag M false 2 2 1 1 hv hvf).disj (shCntState_inFrag M true 2 2 1 1 hv hvf))
  have hIs3 : ∀ {v} (_ : v < 2) {fv}, v ∈ fv → InFrag false false (shAS M) 8 fv (shIs3 M v) :=
    fun {_} hv {_} hvf => ((shCntState_inFrag M false 1 1 1 0 hv hvf).disj
      (shCntState_inFrag M true 1 1 1 0 hv hvf)).disj
      ((shCntState_inFrag M false 2 2 2 1 hv hvf).disj (shCntState_inFrag M true 2 2 2 1 hv hvf))
  have hSErr : InFrag false false (shAS M) 8 ∅ (shSError M) := by
    refine InFrag.bigDisj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine shExists_inFrag ?_
      have hMix : InFrag false false (shAS M) 8 (insert 0 ∅) (shLocalSMix M 0) :=
        (((shHasSysCtrl_inFrag M (by omega) (by simp)).conj
          ((shGe1S_inFrag (by dsimp [shAS_eq, shA1_eq]; omega) (by omega) (by simp)).disj
            (shGe1S_inFrag (by dsimp [shAS_eq, shA2_eq]; omega) (by omega) (by simp)))).disj
          ((shHasSysCtrl_inFrag M (by omega) (by simp)).conj
          ((shGe1S_inFrag (by dsimp [shAS_eq, shA1_eq]; omega) (by omega) (by simp)).disj
            (shGe1S_inFrag (by dsimp [shAS_eq, shA2_eq]; omega) (by omega) (by simp))))).disj
          (((shGe1S_inFrag (by dsimp [shAS_eq, shA1_eq]; omega) (by omega) (by simp)).disj
            (shGe1S_inFrag (by dsimp [shAS_eq, shA2_eq]; omega) (by omega) (by simp))).conj
          ((shGe1S_inFrag (by dsimp [shAS_eq, shA1_eq]; omega) (by omega) (by simp)).disj
            (shGe1S_inFrag (by dsimp [shAS_eq, shA2_eq]; omega) (by omega) (by simp))))
      have hCtrl : InFrag false false (shAS M) 8 (insert 0 ∅) (shLocalSCtrl M 0) := by
        refine InFrag.bigDisj fun ψ hψ => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl | rfl
        · refine InFrag.bigDisj fun α hα => ?_
          obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hα
          refine InFrag.bigDisj fun β hβ => ?_
          obtain ⟨q2, hq2, rfl⟩ := List.mem_map.mp hβ
          have := List.mem_range.mp hq1; have := List.mem_range.mp hq2
          split_ifs
          · exact InFrag.falsum
          · exact (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)).conj
              (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp))
        · refine InFrag.bigDisj fun α hα => ?_
          obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hα
          refine InFrag.bigDisj fun β hβ => ?_
          obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hβ
          have := List.mem_range.mp hk1; have := List.mem_range.mp hk2
          split_ifs
          · exact InFrag.falsum
          · exact (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)).conj
              (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp))
        · refine InFrag.bigDisj fun α hα => ?_
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hα
          have hkt := List.mem_range.mp hk
          cases h : M.trans[k]? with
          | none => exact InFrag.falsum
          | some t =>
            have htmem : t ∈ M.trans := by
              rw [List.getElem?_eq_getElem hkt, Option.some.injEq] at h
              rw [← h]; exact List.getElem_mem _
            have hsrc := (hM.2.2.2 t htmem).1
            exact (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)).conj
              ((shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)).neg.disj
                (shGe1E_inFrag (by omega) (by omega) (by simp)).neg)
        · exact (shGe1S_inFrag (by dsimp [shAS_eq, shSAck_eq]; omega) (by omega) (by simp)).conj
            ((shHasTr_inFrag M (by omega) (by simp)).neg.disj
              (shGe1E_inFrag (by omega) (by omega) (by simp)).neg)
        · exact (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) (by omega) (by simp)).conj
            ((shGe1S_inFrag (by dsimp [shAS_eq, shSAck_eq]; omega) (by omega) (by simp)).neg.disj
              (shGe1E_inFrag (by omega) (by omega) (by simp)).neg)
      have hCnt : ∀ c, InFrag false false (shAS M) 8 (insert 0 ∅) (shLocalSCnt M c 0) := fun c =>
        (((shGe2S_inFrag (by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega) (by omega)
            (by simp)).conj
          (shGe1E_inFrag (by cases c <;> simp [shB2_eq]) (by omega) (by simp)).neg).disj
          ((shGe1S_inFrag (by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega) (by omega)
            (by simp)).conj
            (shGe1E_inFrag (by cases c <;> simp [shB1_eq]) (by omega) (by simp)).neg)).disj
          ((shGe2S_inFrag (by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega) (by omega)
            (by simp)).conj
            (shGe2E_inFrag (by cases c <;> simp [shB1_eq]) (by omega) (by simp)).neg)
      exact (hMix.disj hCtrl).disj ((hCnt false).disj (hCnt true))
    · exact (shAtMostOne_inFrag
        ((shHasSysCtrl_inFrag M (by omega) (by simp)).conj
          (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) (by omega) (by simp)).neg)
        ((shHasSysCtrl_inFrag M (by omega) (by simp)).conj
          (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) (by omega) (by simp)).neg)).neg
    · exact (shAtMostOne_inFrag (hC7 (by omega) (by simp)) (hC7 (by omega) (by simp))).neg
    · exact (shExists_inFrag (hC7 (by omega) (by simp))).conj
        (shExists_inFrag (hC36 (by omega) (by simp)))
    · exact ((shExists_inFrag (hC7 (by omega) (by simp))).conj
        (shExists_inFrag (hC12 (by omega) (by simp)))).conj
        (shExists_inFrag (shMidAny_inFrag M (by omega) (by simp)))
    · refine InFrag.bigDisj fun ψ hψ => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hψ
      have hkt := List.mem_range.mp hk
      cases h : M.trans[k]? with
      | none => exact InFrag.falsum
      | some t =>
        have htmem : t ∈ M.trans := by
          rw [List.getElem?_eq_getElem hkt, Option.some.injEq] at h
          rw [← h]; exact List.getElem_mem _
        have hdst := (hM.2.2.2 t htmem).2.1
        exact (shExists_inFrag ((hC7 (by omega) (by simp)).conj
            (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)))).conj
          (shExists_inFrag ((hC12 (by omega) (by simp)).conj
            (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)).neg))
    · exact ((shExists_inFrag (shGe1E_inFrag (by omega) (by omega) (by simp))).neg.conj
        (shExists_inFrag (hC7 (by omega) (by simp))).neg).conj
        (shExists_inFrag ((hC12 (by omega) (by simp)).conj
          (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)).neg))
    · exact (shAtMostOne_inFrag
        (shMidAny_inFrag M (by omega) (by simp))
        (shMidAny_inFrag M (by omega) (by simp))).neg
    · exact ((shExists_inFrag (shMidAny_inFrag M (by omega) (by simp))).conj
        (shExists_inFrag (hC37 (by omega) (by simp))).neg).conj
        ((shExists_inFrag ((shHasSysCtrl_inFrag M (by omega) (by simp)).conj
          (shGe1E_inFrag (by omega) (by omega) (by simp)).neg)).disj
          (shExists_inFrag (shGe1E_inFrag (by omega) (by omega) (by simp))).neg)
    · refine InFrag.bigDisj fun ψ hψ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      have hMI : ∀ c, InFrag false false (shAS M) 8 (insert 0 ∅) (shMidInc M c 0) := fun c =>
        ((shCntState_inFrag M c 1 0 0 0 (by omega) (by simp)).disj
          (shCntState_inFrag M c 1 1 0 0 (by omega) (by simp))).disj
          (shCntState_inFrag M c 1 1 1 0 (by omega) (by simp))
      have hMD : ∀ c, InFrag false false (shAS M) 8 (insert 0 ∅) (shMidDec M c 0) := fun c =>
        ((shCntState_inFrag M c 2 1 1 1 (by omega) (by simp)).disj
          (shCntState_inFrag M c 2 2 1 1 (by omega) (by simp))).disj
          (shCntState_inFrag M c 2 2 2 1 (by omega) (by simp))
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (shExists_inFrag ((hC37 (by omega) (by simp)).conj
          (shHasTrOp_inFrag M (.zero false) (by omega) (by simp)))).conj
          ((shExists_inFrag (shMidAny_inFrag M (by omega) (by simp))).disj
            (shExists_inFrag (shCntState_inFrag M false 1 1 1 1 (by omega) (by simp))))
      · exact (shExists_inFrag ((hC37 (by omega) (by simp)).conj
          (shHasTrOp_inFrag M (.zero true) (by omega) (by simp)))).conj
          ((shExists_inFrag (shMidAny_inFrag M (by omega) (by simp))).disj
            (shExists_inFrag (shCntState_inFrag M true 1 1 1 1 (by omega) (by simp))))
      · exact (shExists_inFrag ((hC37 (by omega) (by simp)).conj
          (shHasTrOp_inFrag M (.inc false) (by omega) (by simp)))).conj
          (shExists_inFrag ((hMI true).disj ((hMD false).disj (hMD true))))
      · exact (shExists_inFrag ((hC37 (by omega) (by simp)).conj
          (shHasTrOp_inFrag M (.inc true) (by omega) (by simp)))).conj
          (shExists_inFrag ((hMI false).disj ((hMD false).disj (hMD true))))
      · exact (shExists_inFrag ((hC37 (by omega) (by simp)).conj
          (shHasTrOp_inFrag M (.dec false) (by omega) (by simp)))).conj
          (shExists_inFrag ((hMD true).disj ((hMI false).disj (hMI true))))
      · exact (shExists_inFrag ((hC37 (by omega) (by simp)).conj
          (shHasTrOp_inFrag M (.dec true) (by omega) (by simp)))).conj
          (shExists_inFrag ((hMD false).disj ((hMI false).disj (hMI true))))
    · exact (shExists_inFrag (hC7 (by omega) (by simp))).conj
        (shExists_inFrag ((hIs1 (by omega) (by simp)).disj (hIs2 (by omega) (by simp))))
  have hEErr : InFrag false false (shAS M) 8 ∅ (shEError M) := by
    refine InFrag.bigDisj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
    · refine shExists_inFrag ?_
      have hEnvCtrl : InFrag false false (shAS M) 8 (insert 0 ∅) (shHasEnvCtrl 0) :=
        ((shGe1E_inFrag (by omega) (by omega) (by simp)).disj
          (shGe1E_inFrag (by omega) (by omega) (by simp))).disj
        ((shGe1E_inFrag (by omega) (by omega) (by simp)).disj
          (shGe1E_inFrag (by omega) (by omega) (by simp)))
      have hMix : InFrag false false (shAS M) 8 (insert 0 ∅) (shLocalEMix M 0) :=
        ((hEnvCtrl.conj (shHasSysCtrl_inFrag M (by omega) (by simp)).neg).disj
          (((shGe1E_inFrag (by simp [shB1_eq]) (by omega) (by simp)).disj
            (shGe1E_inFrag (by simp [shB2_eq]) (by omega) (by simp))).conj
            ((shGe1S_inFrag (by dsimp [shAS_eq, shA1_eq]; omega) (by omega) (by simp)).disj
              (shGe1S_inFrag (by dsimp [shAS_eq, shA2_eq]; omega) (by omega) (by simp))).neg)).disj
          (((shGe1E_inFrag (by simp [shB1_eq]) (by omega) (by simp)).disj
            (shGe1E_inFrag (by simp [shB2_eq]) (by omega) (by simp))).conj
            ((shGe1S_inFrag (by dsimp [shAS_eq, shA1_eq]; omega) (by omega) (by simp)).disj
              (shGe1S_inFrag (by dsimp [shAS_eq, shA2_eq]; omega) (by omega) (by simp))).neg)
      have hCtrl : InFrag false false (shAS M) 8 (insert 0 ∅) (shLocalECtrl M 0) := by
        refine InFrag.bigDisj fun ψ hψ => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl
        · exact (shGe1E_inFrag (by omega) (by omega) (by simp)).conj
            (shHasSt_inFrag M (by omega) (by simp)).neg
        · exact (shGe1E_inFrag (by omega) (by omega) (by simp)).conj
            (shHasTr_inFrag M (by omega) (by simp)).neg
        · exact (shGe1E_inFrag (by omega) (by omega) (by simp)).conj
            (shGe1S_inFrag (by dsimp [shAS_eq, shSAck_eq]; omega) (by omega) (by simp)).neg
        · exact (shGe1E_inFrag (by omega) (by omega) (by simp)).conj
            (shGe1S_inFrag (by dsimp [shAS_eq, shSFin_eq]; omega) (by omega) (by simp)).neg
      have hCnt : ∀ c, InFrag false false (shAS M) 8 (insert 0 ∅) (shLocalECnt M c 0) := fun c =>
        (((shGe1E_inFrag (by cases c <;> simp [shB1_eq]) (by omega) (by simp)).conj
          (shGe1S_inFrag (by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega)
            (by omega) (by simp)).neg).disj
          ((shGe2E_inFrag (by cases c <;> simp [shB1_eq]) (by omega) (by simp)).conj
            (shGe2S_inFrag (by cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega)
              (by omega) (by simp)).neg)).disj
          (((shGe1E_inFrag (by cases c <;> simp [shB2_eq]) (by omega) (by simp)).conj
            (shGe1S_inFrag (by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega)
              (by omega) (by simp)).neg).disj
            ((shGe2E_inFrag (by cases c <;> simp [shB2_eq]) (by omega) (by simp)).conj
              (shGe2S_inFrag (by cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega)
                (by omega) (by simp)).neg))
      exact (hMix.disj hCtrl).disj ((hCnt false).disj (hCnt true))
    · exact (shExists_inFrag (shGe1E_inFrag (by omega) (by omega) (by simp))).conj
        (shExists_inFrag ((shHasSysCtrl_inFrag M (by omega) (by simp)).conj
          (shGe1E_inFrag (by omega) (by omega) (by simp)).neg)).neg
    · exact (shExists_inFrag ((hC4 (by omega) (by simp)).conj (hIncDec (by omega) (by simp)))).conj
        (shExists_inFrag (shMidAny_inFrag M (by omega) (by simp))).neg
    · exact (shExists_inFrag ((hC3 (by omega) (by simp)).disj (hC4 (by omega) (by simp)))).conj
        (shExists_inFrag (hIs2 (by omega) (by simp)))
    · exact (shExists_inFrag (hC6 (by omega) (by simp))).conj
        (shExists_inFrag ((hIs1 (by omega) (by simp)).disj (hIs2 (by omega) (by simp))))
    · exact (shExists_inFrag (((hC5 (by omega) (by simp)).disj (hC6 (by omega) (by simp))).conj
        (hIncDec (by omega) (by simp)))).conj
        (shExists_inFrag (shMidAny_inFrag M (by omega) (by simp))).neg
  have hETurn : InFrag false false (shAS M) 8 ∅ (shETurn M) := by
    refine InFrag.bigDisj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact shExists_inFrag (hC1 (by omega) (by simp))
    · exact (shExists_inFrag (hC7 (by omega) (by simp))).conj
        (shExists_inFrag (hC2 (by omega) (by simp)))
    · exact shExists_inFrag ((hC3 (by omega) (by simp)).conj
        ((shHasTrOp_inFrag M (.zero false) (by omega) (by simp)).disj
          (shHasTrOp_inFrag M (.zero true) (by omega) (by simp))))
    · exact (shExists_inFrag ((hC3 (by omega) (by simp)).conj (hIncDec (by omega) (by simp)))).conj
        (shExists_inFrag (hIs1 (by omega) (by simp)))
    · exact (shExists_inFrag (hC5 (by omega) (by simp))).conj
        ((shExists_inFrag ((hC5 (by omega) (by simp)).conj
          ((shHasTrOp_inFrag M (.zero false) (by omega) (by simp)).disj
            (shHasTrOp_inFrag M (.zero true) (by omega) (by simp))))).disj
          (shExists_inFrag ((hIs1 (by omega) (by simp)).disj (hIs3 (by omega) (by simp)))))
    · exact (shExists_inFrag (hC7 (by omega) (by simp))).conj
        (shExists_inFrag (hIs3 (by omega) (by simp)))
  have hHalt : InFrag false false (shAS M) 8 ∅ (shHalted M) :=
    shExists_inFrag ((hC2 (by omega) (by simp)).conj
      (shGe1S_inFrag (by dsimp [shAS_eq]; omega) (by omega) (by simp)))
  exact hproc.conj (hSErr.neg.conj (hEErr.disj (hETurn.disj hHalt)))

/-! ### Primitive recursiveness of `redShared` -/

private lemma primrec_shGe1S {α : Type*} [Primcodable α] {fa : α → ℕ} (ha : Primrec fa) (v : ℕ) :
    Primrec fun x => shGe1S (fa x) v :=
  RawFormula.primrec_ex (Primrec.const (1 - v))
    (RawFormula.primrec_conj (Primrec.const (fSim v (1 - v)))
      (primrec_fActS ha (Primrec.const (1 - v))))

private lemma primrec_shGe2S {α : Type*} [Primcodable α] {fa : α → ℕ} (ha : Primrec fa) (v : ℕ) :
    Primrec fun x => shGe2S (fa x) v :=
  RawFormula.primrec_ex (Primrec.const (1 - v))
    (RawFormula.primrec_conj (Primrec.const (fSim v (1 - v)))
      (RawFormula.primrec_conj (primrec_fActS ha (Primrec.const (1 - v)))
        (RawFormula.primrec_ex (Primrec.const v)
          (RawFormula.primrec_conj (Primrec.const (fSim v (1 - v)))
            (RawFormula.primrec_conj (Primrec.const (RawFormula.equal v (1 - v)).neg)
              (primrec_fActS ha (Primrec.const v)))))))

private lemma primrec_shCntS {α : Type*} [Primcodable α] {fa : α → ℕ} (ha : Primrec fa)
    (m : Fin 3) (v : ℕ) : Primrec fun x => shCntS (fa x) m v := by
  rcases m with ⟨_ | _ | _ | _, hm⟩
  · exact RawFormula.primrec_neg (primrec_shGe1S ha v)
  · exact RawFormula.primrec_conj (primrec_shGe1S ha v)
      (RawFormula.primrec_neg (primrec_shGe2S ha v))
  · exact primrec_shGe2S ha v
  · omega

private lemma primrec_shExists {α : Type*} [Primcodable α] {P : α → ℕ → RawFormula}
    (hP : Primrec fun x => P x 0) : Primrec fun x => shExists (P x) :=
  RawFormula.primrec_ex (Primrec.const 0)
    (RawFormula.primrec_conj (Primrec.const (fProcSE 0)) hP)

private lemma primrec_shAtMostOne {α : Type*} [Primcodable α] {P : α → ℕ → RawFormula}
    (hP0 : Primrec fun x => P x 0) (hP1 : Primrec fun x => P x 1) :
    Primrec fun x => shAtMostOne (P x) :=
  RawFormula.primrec_neg (RawFormula.primrec_ex (Primrec.const 0)
    (RawFormula.primrec_conj (Primrec.const (fProcSE 0))
      (RawFormula.primrec_conj hP0
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fProcSE 1))
            (RawFormula.primrec_conj (Primrec.const (RawFormula.equal 0 1).neg) hP1))))))

private lemma primrec_shCntState (c : Bool) (x1 y1 x2 y2 : Fin 3) (v : ℕ) :
    Primrec fun M : MinskyMachine => shCntState M c x1 y1 x2 y2 v := by
  have hQT : Primrec fun M : MinskyMachine => M.numStates + M.trans.length :=
    Primrec.nat_add.comp MinskyMachine.primrec_numStates
      (Primrec.list_length.comp MinskyMachine.primrec_trans)
  have hA1 : Primrec fun M : MinskyMachine => shA1 M c :=
    Primrec.nat_add.comp hQT (Primrec.const (if c then 4 else 2))
  have hA2 : Primrec fun M : MinskyMachine => shA2 M c :=
    Primrec.nat_add.comp hQT (Primrec.const (if c then 5 else 3))
  exact RawFormula.primrec_conj
    (RawFormula.primrec_conj (primrec_shCntS hA1 x1 v) (Primrec.const (shCntE (shB1 c) y1 v)))
    (RawFormula.primrec_conj (primrec_shCntS hA2 x2 v) (Primrec.const (shCntE (shB2 c) y2 v)))

private lemma primrec_shHasTrOp (op : MinskyOp) (v : ℕ) :
    Primrec fun M : MinskyMachine => shHasTrOp M op v := by
  have hproj : Primrec fun p : MinskyMachine × ℕ => (p.1.numStates + p.2, p.1.trans[p.2]?) :=
    Primrec.pair
      (Primrec.nat_add.comp
        (MinskyMachine.primrec_numStates.comp
          (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)))
        (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)))
      (Primrec.list_getElem?.comp
        (MinskyMachine.primrec_trans.comp
          (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)))
        (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)))
  have hcore : Primrec fun r : (ℕ × Option MinskyTrans) × MinskyTrans =>
      if r.2.op = op then shGe1S r.1.1 v else RawFormula.falsum :=
    Primrec.ite
      (Primrec.eq.comp
        (MinskyTrans.primrec_op.comp
          (Primrec.snd : Primrec (Prod.snd : (ℕ × Option MinskyTrans) × MinskyTrans → MinskyTrans)))
        (Primrec.const op))
      (primrec_shGe1S
        ((Primrec.fst : Primrec (Prod.fst : ℕ × Option MinskyTrans → ℕ)).comp
          (Primrec.fst : Primrec
            (Prod.fst : (ℕ × Option MinskyTrans) × MinskyTrans → ℕ × Option MinskyTrans)))
        v)
      (Primrec.const RawFormula.falsum)
  have hopt : Primrec fun z : ℕ × Option MinskyTrans =>
      match z.2 with
      | none => RawFormula.falsum
      | some t => if t.op = op then shGe1S z.1 v else RawFormula.falsum :=
    (Primrec.option_casesOn
      (Primrec.snd : Primrec (Prod.snd : ℕ × Option MinskyTrans → Option MinskyTrans))
      (Primrec.const RawFormula.falsum) hcore.to₂).of_eq fun z => by cases z.2 <;> rfl
  have hbody : Primrec fun p : MinskyMachine × ℕ =>
      match p.1.trans[p.2]? with
      | some t => if t.op = op then shGe1S (p.1.numStates + p.2) v else RawFormula.falsum
      | none => RawFormula.falsum := by
    convert hopt.comp hproj using 1
    ext p; cases p.1.trans[p.2]? <;> rfl
  exact primrec_bigDisj.comp (primrec_list_map_range
    (fg := fun M k => match M.trans[k]? with
      | some t => if t.op = op then shGe1S (M.numStates + k) v else RawFormula.falsum
      | none => RawFormula.falsum)
    (Primrec.list_length.comp MinskyMachine.primrec_trans) hbody)

/-- The reduction `redShared : MinskyMachine → SynthInst` is primitive recursive. -/
theorem primrec_redShared : Primrec redShared := by
  have hQT : Primrec fun M : MinskyMachine => M.numStates + M.trans.length :=
    Primrec.nat_add.comp MinskyMachine.primrec_numStates
      (Primrec.list_length.comp MinskyMachine.primrec_trans)
  have haS : Primrec shAS := Primrec.nat_add.comp hQT (Primrec.const 6)
  have hSAck : Primrec shSAck := Primrec.nat_add.comp hQT (Primrec.const 0)
  have hSFin : Primrec shSFin := Primrec.nat_add.comp hQT (Primrec.const 1)
  have hA1 : ∀ c, Primrec fun M : MinskyMachine => shA1 M c := fun c =>
    Primrec.nat_add.comp hQT (Primrec.const (if c then 4 else 2))
  have hA2 : ∀ c, Primrec fun M : MinskyMachine => shA2 M c := fun c =>
    Primrec.nat_add.comp hQT (Primrec.const (if c then 5 else 3))
  have hHasSt : ∀ v, Primrec fun M : MinskyMachine => shHasSt M v := fun v =>
    primrec_bigDisj.comp (primrec_list_map_range MinskyMachine.primrec_numStates
      (primrec_shGe1S (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)) v))
  have hHasTr : ∀ v, Primrec fun M : MinskyMachine => shHasTr M v := fun v =>
    primrec_bigDisj.comp (primrec_list_map_range
      (Primrec.list_length.comp MinskyMachine.primrec_trans)
      (primrec_shGe1S
        (Primrec.nat_add.comp
          (MinskyMachine.primrec_numStates.comp
            (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)))
          (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))) v))
  have hHasSysCtrl : ∀ v, Primrec fun M : MinskyMachine => shHasSysCtrl M v := fun v =>
    primrec_disj (primrec_disj (hHasSt v) (hHasTr v))
      (primrec_disj (primrec_shGe1S hSAck v) (primrec_shGe1S hSFin v))
  have hHasSysCnt : ∀ c v, Primrec fun M : MinskyMachine => shHasSysCnt M c v := fun c v =>
    primrec_disj (primrec_shGe1S (hA1 c) v) (primrec_shGe1S (hA2 c) v)
  have hMidInc : ∀ c v, Primrec fun M : MinskyMachine => shMidInc M c v := fun c v =>
    primrec_disj (primrec_disj (primrec_shCntState c 1 0 0 0 v) (primrec_shCntState c 1 1 0 0 v))
      (primrec_shCntState c 1 1 1 0 v)
  have hMidDec : ∀ c v, Primrec fun M : MinskyMachine => shMidDec M c v := fun c v =>
    primrec_disj (primrec_disj (primrec_shCntState c 2 1 1 1 v) (primrec_shCntState c 2 2 1 1 v))
      (primrec_shCntState c 2 2 2 1 v)
  have hMidAny : ∀ v, Primrec fun M : MinskyMachine => shMidAny M v := fun v =>
    primrec_disj (primrec_disj (hMidInc false v) (hMidInc true v))
      (primrec_disj (hMidDec false v) (hMidDec true v))
  have hIs1 : ∀ v, Primrec fun M : MinskyMachine => shIs1 M v := fun v =>
    primrec_disj
      (primrec_disj (primrec_shCntState false 1 0 0 0 v) (primrec_shCntState true 1 0 0 0 v))
      (primrec_disj (primrec_shCntState false 2 1 1 1 v) (primrec_shCntState true 2 1 1 1 v))
  have hIs2 : ∀ v, Primrec fun M : MinskyMachine => shIs2 M v := fun v =>
    primrec_disj
      (primrec_disj (primrec_shCntState false 1 1 0 0 v) (primrec_shCntState true 1 1 0 0 v))
      (primrec_disj (primrec_shCntState false 2 2 1 1 v) (primrec_shCntState true 2 2 1 1 v))
  have hIs3 : ∀ v, Primrec fun M : MinskyMachine => shIs3 M v := fun v =>
    primrec_disj
      (primrec_disj (primrec_shCntState false 1 1 1 0 v) (primrec_shCntState true 1 1 1 0 v))
      (primrec_disj (primrec_shCntState false 2 2 2 1 v) (primrec_shCntState true 2 2 2 1 v))
  have hIncDec : ∀ v, Primrec fun M : MinskyMachine => shHasTrIncDec M v := fun v =>
    primrec_disj (primrec_disj (primrec_shHasTrOp (.inc false) v) (primrec_shHasTrOp (.inc true) v))
      (primrec_disj (primrec_shHasTrOp (.dec false) v) (primrec_shHasTrOp (.dec true) v))
  have hZero : ∀ v, Primrec fun M : MinskyMachine => shHasTrZero M v := fun v =>
    primrec_disj (primrec_shHasTrOp (.zero false) v) (primrec_shHasTrOp (.zero true) v)
  have hC1 : ∀ v, Primrec fun M : MinskyMachine => shC1 M v := fun v =>
    RawFormula.primrec_conj (hHasSt v) (Primrec.const (shGe1E shESt v).neg)
  have hC2 : ∀ v, Primrec fun M : MinskyMachine => shC2 M v := fun v =>
    RawFormula.primrec_conj (RawFormula.primrec_conj (hHasSt v) (Primrec.const (shGe1E shESt v)))
      (RawFormula.primrec_neg (hHasTr v))
  have hC3 : ∀ v, Primrec fun M : MinskyMachine => shC3 M v := fun v =>
    RawFormula.primrec_conj (hHasTr v) (Primrec.const (shGe1E shETr v).neg)
  have hC4 : ∀ v, Primrec fun M : MinskyMachine => shC4 M v := fun v =>
    RawFormula.primrec_conj (Primrec.const (shGe1E shETr v))
      (RawFormula.primrec_neg (primrec_shGe1S hSAck v))
  have hC5 : ∀ v, Primrec fun M : MinskyMachine => shC5 M v := fun v =>
    RawFormula.primrec_conj (primrec_shGe1S hSAck v) (Primrec.const (shGe1E shEAck v).neg)
  have hC6 : ∀ v, Primrec fun M : MinskyMachine => shC6 M v := fun v =>
    RawFormula.primrec_conj (Primrec.const (shGe1E shEAck v))
      (RawFormula.primrec_neg (primrec_shGe1S hSFin v))
  have hC7 : ∀ v, Primrec fun M : MinskyMachine => shC7 M v := fun v =>
    RawFormula.primrec_conj (primrec_shGe1S hSFin v) (Primrec.const (shGe1E shEFin v).neg)
  have hC12 : ∀ v, Primrec fun M : MinskyMachine => shC12 M v := fun v =>
    RawFormula.primrec_conj (hHasSt v) (RawFormula.primrec_neg (hHasTr v))
  have hC36 : ∀ v, Primrec fun M : MinskyMachine => shC36 M v := fun v =>
    RawFormula.primrec_conj (hHasTr v) (RawFormula.primrec_neg (primrec_shGe1S hSFin v))
  have hC37 : ∀ v, Primrec fun M : MinskyMachine => shC37 M v := fun v =>
    RawFormula.primrec_conj (hHasTr v) (Primrec.const (shGe1E shEFin v).neg)
  have hTwoStCore : Primrec fun z : ℕ × ℕ =>
      if z.1 = z.2 then RawFormula.falsum else (shGe1S z.1 0).conj (shGe1S z.2 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const RawFormula.falsum)
      (RawFormula.primrec_conj (primrec_shGe1S Primrec.fst 0) (primrec_shGe1S Primrec.snd 0))
  have hTwoSt : Primrec fun M : MinskyMachine => shTwoStates M 0 :=
    primrec_bigDisj.comp (primrec_list_map_range MinskyMachine.primrec_numStates
      (primrec_bigDisj.comp (primrec_list_map_range
        (MinskyMachine.primrec_numStates.comp
          (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)))
        (hTwoStCore.comp (Primrec.pair
          ((Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)).comp
            (Primrec.fst : Primrec (Prod.fst : (MinskyMachine × ℕ) × ℕ → MinskyMachine × ℕ)))
          (Primrec.snd : Primrec (Prod.snd : (MinskyMachine × ℕ) × ℕ → ℕ)))))))
  have hTwoTrCore : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      if z.1.1 = z.1.2 then RawFormula.falsum else (shGe1S z.2.1 0).conj (shGe1S z.2.2 0) :=
    Primrec.ite
      (Primrec.eq.comp
        ((Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)).comp Primrec.fst)
        ((Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp Primrec.fst))
      (Primrec.const RawFormula.falsum)
      (RawFormula.primrec_conj
        (primrec_shGe1S ((Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)).comp Primrec.snd) 0)
        (primrec_shGe1S ((Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp Primrec.snd) 0))
  have hTwoTrNat : Primrec fun z : ℕ × ℕ =>
      bigDisj ((List.range z.2).map fun k1 =>
        bigDisj ((List.range z.2).map fun k2 =>
          if k1 = k2 then RawFormula.falsum
          else (shGe1S (z.1 + k1) 0).conj (shGe1S (z.1 + k2) 0))) := by
    have hq1 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2 :=
      (Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × ℕ → ℕ)).comp Primrec.fst
    have hq2 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.2 := Primrec.snd
    have hns : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.1 :=
      (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)).comp
        ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × ℕ → ℕ × ℕ)).comp Primrec.fst)
    exact primrec_bigDisj.comp (primrec_list_map_range Primrec.snd
      (primrec_bigDisj.comp (primrec_list_map_range
        ((Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp Primrec.fst)
        (hTwoTrCore.comp (Primrec.pair (Primrec.pair hq1 hq2)
          (Primrec.pair (Primrec.nat_add.comp hns hq1) (Primrec.nat_add.comp hns hq2)))))))
  have hTwoTr : Primrec fun M : MinskyMachine => shTwoTrans M 0 :=
    (hTwoTrNat.comp (Primrec.pair MinskyMachine.primrec_numStates
      (Primrec.list_length.comp MinskyMachine.primrec_trans))).of_eq fun _ => rfl
  have hBadTrNat : Primrec fun z : ℕ × List ℕ =>
      bigDisj ((List.range z.2.length).map fun k =>
        match z.2[k]? with
        | none => RawFormula.falsum
        | some s => (shGe1S (z.1 + k) 0).conj ((shGe1S s 0).neg.disj (shGe1E shESt 0).neg)) := by
    have hproj : Primrec fun p : (ℕ × List ℕ) × ℕ => (p.1.1 + p.2, p.1.2[p.2]?) :=
      Primrec.pair
        (Primrec.nat_add.comp
          ((Primrec.fst : Primrec (Prod.fst : ℕ × List ℕ → ℕ)).comp Primrec.fst) Primrec.snd)
        (Primrec.list_getElem?.comp
          ((Primrec.snd : Primrec (Prod.snd : ℕ × List ℕ → List ℕ)).comp Primrec.fst) Primrec.snd)
    have hcore : Primrec fun r : (ℕ × Option ℕ) × ℕ =>
        (shGe1S r.1.1 0).conj ((shGe1S r.2 0).neg.disj (shGe1E shESt 0).neg) :=
      RawFormula.primrec_conj
        (primrec_shGe1S ((Primrec.fst : Primrec (Prod.fst : ℕ × Option ℕ → ℕ)).comp Primrec.fst) 0)
        (primrec_disj (RawFormula.primrec_neg (primrec_shGe1S Primrec.snd 0))
          (Primrec.const (shGe1E shESt 0).neg))
    have hopt : Primrec fun z : ℕ × Option ℕ =>
        match z.2 with
        | none => RawFormula.falsum
        | some s => (shGe1S z.1 0).conj ((shGe1S s 0).neg.disj (shGe1E shESt 0).neg) :=
      (Primrec.option_casesOn
        (Primrec.snd : Primrec (Prod.snd : ℕ × Option ℕ → Option ℕ))
        (Primrec.const RawFormula.falsum) hcore.to₂).of_eq fun z => by cases z.2 <;> rfl
    exact primrec_bigDisj.comp (primrec_list_map_range
      (Primrec.list_length.comp Primrec.snd) (hopt.comp hproj))
  have hBadTr : Primrec fun M : MinskyMachine => shBadTrOnCtrl M 0 := by
    have hsrcs : Primrec fun M : MinskyMachine => M.trans.map MinskyTrans.src :=
      Primrec.list_map MinskyMachine.primrec_trans (MinskyTrans.primrec_src.comp Primrec.snd).to₂
    exact (hBadTrNat.comp (Primrec.pair MinskyMachine.primrec_numStates hsrcs)).of_eq fun M => by
      dsimp only [shBadTrOnCtrl_eq]
      rw [List.length_map]
      congr 1; apply List.map_congr_left; intro k _
      rw [List.getElem?_map]; cases M.trans[k]? <;> rfl
  have hBadHONat : Primrec fun z : (RawFormula × RawFormula) × (ℕ × List ℕ) =>
      bigDisj ((List.range z.2.2.length).map fun k =>
        match z.2.2[k]? with
        | none => RawFormula.falsum
        | some d =>
          (RawFormula.ex 0 ((fProcSE 0).conj (z.1.1.conj (shGe1S (z.2.1 + k) 0)))).conj
            (RawFormula.ex 0 ((fProcSE 0).conj (z.1.2.conj (shGe1S d 0).neg)))) := by
    have hproj : Primrec fun p : ((RawFormula × RawFormula) × (ℕ × List ℕ)) × ℕ =>
        ((p.1.1, p.1.2.1 + p.2), p.1.2.2[p.2]?) :=
      Primrec.pair
        (Primrec.pair
          ((Primrec.fst : Primrec
            (Prod.fst : (RawFormula × RawFormula) × (ℕ × List ℕ) →
              RawFormula × RawFormula)).comp Primrec.fst)
          (Primrec.nat_add.comp
            ((Primrec.fst : Primrec (Prod.fst : ℕ × List ℕ → ℕ)).comp
              ((Primrec.snd : Primrec
                (Prod.snd : (RawFormula × RawFormula) × (ℕ × List ℕ) → ℕ × List ℕ)).comp
                Primrec.fst))
            Primrec.snd))
        (Primrec.list_getElem?.comp
          ((Primrec.snd : Primrec (Prod.snd : ℕ × List ℕ → List ℕ)).comp
            ((Primrec.snd : Primrec
              (Prod.snd : (RawFormula × RawFormula) × (ℕ × List ℕ) → ℕ × List ℕ)).comp
              Primrec.fst))
          Primrec.snd)
    have hcore : Primrec fun r : (((RawFormula × RawFormula) × ℕ) × Option ℕ) × ℕ =>
        (RawFormula.ex 0 ((fProcSE 0).conj (r.1.1.1.1.conj (shGe1S r.1.1.2 0)))).conj
          (RawFormula.ex 0 ((fProcSE 0).conj (r.1.1.1.2.conj (shGe1S r.2 0).neg))) :=
      RawFormula.primrec_conj
        (RawFormula.primrec_ex (Primrec.const 0)
          (RawFormula.primrec_conj (Primrec.const (fProcSE 0))
            (RawFormula.primrec_conj
              ((Primrec.fst : Primrec (Prod.fst : RawFormula × RawFormula → RawFormula)).comp
                ((Primrec.fst : Primrec
                    (Prod.fst : (RawFormula × RawFormula) × ℕ → RawFormula × RawFormula)).comp
                  ((Primrec.fst : Primrec
                      (Prod.fst : ((RawFormula × RawFormula) × ℕ) × Option ℕ →
                        (RawFormula × RawFormula) × ℕ)).comp Primrec.fst)))
              (primrec_shGe1S
                ((Primrec.snd : Primrec (Prod.snd : (RawFormula × RawFormula) × ℕ → ℕ)).comp
                  ((Primrec.fst : Primrec
                      (Prod.fst : ((RawFormula × RawFormula) × ℕ) × Option ℕ →
                        (RawFormula × RawFormula) × ℕ)).comp Primrec.fst)) 0))))
        (RawFormula.primrec_ex (Primrec.const 0)
          (RawFormula.primrec_conj (Primrec.const (fProcSE 0))
            (RawFormula.primrec_conj
              ((Primrec.snd : Primrec (Prod.snd : RawFormula × RawFormula → RawFormula)).comp
                ((Primrec.fst : Primrec
                    (Prod.fst : (RawFormula × RawFormula) × ℕ → RawFormula × RawFormula)).comp
                  ((Primrec.fst : Primrec
                      (Prod.fst : ((RawFormula × RawFormula) × ℕ) × Option ℕ →
                        (RawFormula × RawFormula) × ℕ)).comp Primrec.fst)))
              (RawFormula.primrec_neg (primrec_shGe1S Primrec.snd 0)))))
    have hopt : Primrec fun z : ((RawFormula × RawFormula) × ℕ) × Option ℕ =>
        match z.2 with
        | none => RawFormula.falsum
        | some d =>
          (RawFormula.ex 0 ((fProcSE 0).conj (z.1.1.1.conj (shGe1S z.1.2 0)))).conj
            (RawFormula.ex 0 ((fProcSE 0).conj (z.1.1.2.conj (shGe1S d 0).neg))) :=
      (Primrec.option_casesOn
        (Primrec.snd : Primrec (Prod.snd : ((RawFormula × RawFormula) × ℕ) × Option ℕ → Option ℕ))
        (Primrec.const RawFormula.falsum) hcore.to₂).of_eq fun z => by cases z.2 <;> rfl
    exact primrec_bigDisj.comp (primrec_list_map_range
      (Primrec.list_length.comp
        ((Primrec.snd : Primrec (Prod.snd : ℕ × List ℕ → List ℕ)).comp Primrec.snd))
      (hopt.comp hproj))
  have hBadHO : Primrec shBadHandover := by
    have hdsts : Primrec fun M : MinskyMachine => M.trans.map MinskyTrans.dst :=
      Primrec.list_map MinskyMachine.primrec_trans (MinskyTrans.primrec_dst.comp Primrec.snd).to₂
    exact (hBadHONat.comp (Primrec.pair (Primrec.pair (hC7 0) (hC12 0))
      (Primrec.pair MinskyMachine.primrec_numStates hdsts))).of_eq fun M => by
      dsimp only [shBadHandover_eq, shExists_eq]
      rw [List.length_map]
      congr 1; apply List.map_congr_left; intro k _
      rw [List.getElem?_map]; cases M.trans[k]? <;> rfl
  have hLocSMix : Primrec fun M : MinskyMachine => shLocalSMix M 0 :=
    primrec_disj
      (primrec_disj (RawFormula.primrec_conj (hHasSysCtrl 0) (hHasSysCnt false 0))
        (RawFormula.primrec_conj (hHasSysCtrl 0) (hHasSysCnt true 0)))
      (RawFormula.primrec_conj (hHasSysCnt false 0) (hHasSysCnt true 0))
  have hLocSCtrl : Primrec fun M : MinskyMachine => shLocalSCtrl M 0 :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp hTwoSt
      (Primrec.list_cons.comp hTwoTr
      (Primrec.list_cons.comp hBadTr
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shGe1S hSAck 0)
          (primrec_disj (RawFormula.primrec_neg (hHasTr 0))
            (Primrec.const (shGe1E shETr 0).neg)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shGe1S hSFin 0)
          (primrec_disj (RawFormula.primrec_neg (primrec_shGe1S hSAck 0))
            (Primrec.const (shGe1E shEAck 0).neg)))
        (Primrec.const []))))))
  have hLocSCnt : ∀ c, Primrec fun M : MinskyMachine => shLocalSCnt M c 0 := fun c =>
    primrec_disj
      (primrec_disj
        (RawFormula.primrec_conj (primrec_shGe2S (hA1 c) 0)
          (Primrec.const (shGe1E (shB2 c) 0).neg))
        (RawFormula.primrec_conj (primrec_shGe1S (hA2 c) 0)
          (Primrec.const (shGe1E (shB1 c) 0).neg)))
      (RawFormula.primrec_conj (primrec_shGe2S (hA2 c) 0)
        (Primrec.const (shGe2E (shB1 c) 0).neg))
  have hBadMidOp : Primrec shBadMidOp :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC37 0) (primrec_shHasTrOp (.zero false) 0)))
          (primrec_disj (primrec_shExists (hMidAny 0))
            (primrec_shExists (primrec_shCntState false 1 1 1 1 0))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC37 0) (primrec_shHasTrOp (.zero true) 0)))
          (primrec_disj (primrec_shExists (hMidAny 0))
            (primrec_shExists (primrec_shCntState true 1 1 1 1 0))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC37 0) (primrec_shHasTrOp (.inc false) 0)))
          (primrec_shExists (primrec_disj (hMidInc true 0)
            (primrec_disj (hMidDec false 0) (hMidDec true 0)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC37 0) (primrec_shHasTrOp (.inc true) 0)))
          (primrec_shExists (primrec_disj (hMidInc false 0)
            (primrec_disj (hMidDec false 0) (hMidDec true 0)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC37 0) (primrec_shHasTrOp (.dec false) 0)))
          (primrec_shExists (primrec_disj (hMidDec true 0)
            (primrec_disj (hMidInc false 0) (hMidInc true 0)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC37 0) (primrec_shHasTrOp (.dec true) 0)))
          (primrec_shExists (primrec_disj (hMidDec false 0)
            (primrec_disj (hMidInc false 0) (hMidInc true 0)))))
        (Primrec.const [])))))))
  have hSErr : Primrec shSError :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp
        (primrec_shExists (primrec_disj (primrec_disj hLocSMix hLocSCtrl)
          (primrec_disj (hLocSCnt false) (hLocSCnt true))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_neg (primrec_shAtMostOne
          (RawFormula.primrec_conj (hHasSysCtrl 0)
            (RawFormula.primrec_neg (primrec_shGe1S hSFin 0)))
          (RawFormula.primrec_conj (hHasSysCtrl 1)
            (RawFormula.primrec_neg (primrec_shGe1S hSFin 1)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_neg (primrec_shAtMostOne (hC7 0) (hC7 1)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shExists (hC7 0)) (primrec_shExists (hC36 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (RawFormula.primrec_conj (primrec_shExists (hC7 0)) (primrec_shExists (hC12 0)))
          (primrec_shExists (hMidAny 0)))
      (Primrec.list_cons.comp hBadHO
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (RawFormula.primrec_conj (Primrec.const (shExists shC8).neg)
            (RawFormula.primrec_neg (primrec_shExists (hC7 0))))
          (primrec_shExists (RawFormula.primrec_conj (hC12 0)
            (RawFormula.primrec_neg (primrec_shGe1S MinskyMachine.primrec_initState 0)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_neg (primrec_shAtMostOne (hMidAny 0) (hMidAny 1)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (RawFormula.primrec_conj (primrec_shExists (hMidAny 0))
            (RawFormula.primrec_neg (primrec_shExists (hC37 0))))
          (primrec_disj
            (primrec_shExists
              (RawFormula.primrec_conj (hHasSysCtrl 0) (Primrec.const (shGe1E shEFin 0).neg)))
            (Primrec.const (shExists shC8).neg)))
      (Primrec.list_cons.comp hBadMidOp
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shExists (hC7 0))
          (primrec_shExists (primrec_disj (hIs1 0) (hIs2 0))))
        (Primrec.const []))))))))))))
  have hLocEMix : Primrec fun M : MinskyMachine => shLocalEMix M 0 :=
    primrec_disj
      (primrec_disj
        (RawFormula.primrec_conj (Primrec.const (shHasEnvCtrl 0))
          (RawFormula.primrec_neg (hHasSysCtrl 0)))
        (RawFormula.primrec_conj (Primrec.const (shHasEnvCnt false 0))
          (RawFormula.primrec_neg (hHasSysCnt false 0))))
      (RawFormula.primrec_conj (Primrec.const (shHasEnvCnt true 0))
        (RawFormula.primrec_neg (hHasSysCnt true 0)))
  have hLocECtrl : Primrec fun M : MinskyMachine => shLocalECtrl M 0 :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (Primrec.const (shGe1E shESt 0))
          (RawFormula.primrec_neg (hHasSt 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (Primrec.const (shGe1E shETr 0))
          (RawFormula.primrec_neg (hHasTr 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (Primrec.const (shGe1E shEAck 0))
          (RawFormula.primrec_neg (primrec_shGe1S hSAck 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (Primrec.const (shGe1E shEFin 0))
          (RawFormula.primrec_neg (primrec_shGe1S hSFin 0)))
        (Primrec.const [])))))
  have hLocECnt : ∀ c, Primrec fun M : MinskyMachine => shLocalECnt M c 0 := fun c =>
    primrec_disj
      (primrec_disj
        (RawFormula.primrec_conj (Primrec.const (shGe1E (shB1 c) 0))
          (RawFormula.primrec_neg (primrec_shGe1S (hA1 c) 0)))
        (RawFormula.primrec_conj (Primrec.const (shGe2E (shB1 c) 0))
          (RawFormula.primrec_neg (primrec_shGe2S (hA1 c) 0))))
      (primrec_disj
        (RawFormula.primrec_conj (Primrec.const (shGe1E (shB2 c) 0))
          (RawFormula.primrec_neg (primrec_shGe1S (hA2 c) 0)))
        (RawFormula.primrec_conj (Primrec.const (shGe2E (shB2 c) 0))
          (RawFormula.primrec_neg (primrec_shGe2S (hA2 c) 0))))
  have hEErr : Primrec shEError :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp
        (primrec_shExists (primrec_disj (primrec_disj hLocEMix hLocECtrl)
          (primrec_disj (hLocECnt false) (hLocECnt true))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (Primrec.const (shExists shC8))
          (RawFormula.primrec_neg (primrec_shExists
            (RawFormula.primrec_conj (hHasSysCtrl 0) (Primrec.const (shGe1E shEFin 0).neg)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC4 0) (hIncDec 0)))
          (RawFormula.primrec_neg (primrec_shExists (hMidAny 0))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (primrec_disj (hC3 0) (hC4 0)))
          (primrec_shExists (hIs2 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shExists (hC6 0))
          (primrec_shExists (primrec_disj (hIs1 0) (hIs2 0))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (primrec_disj (hC5 0) (hC6 0)) (hIncDec 0)))
          (RawFormula.primrec_neg (primrec_shExists (hMidAny 0))))
        (Primrec.const [])))))))
  have hETurn : Primrec shETurn :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp (primrec_shExists (hC1 0))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shExists (hC7 0)) (primrec_shExists (hC2 0)))
      (Primrec.list_cons.comp
        (primrec_shExists (RawFormula.primrec_conj (hC3 0) (hZero 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (primrec_shExists (RawFormula.primrec_conj (hC3 0) (hIncDec 0)))
          (primrec_shExists (hIs1 0)))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shExists (hC5 0))
          (primrec_disj
            (primrec_shExists (RawFormula.primrec_conj (hC5 0) (hZero 0)))
            (primrec_shExists (primrec_disj (hIs1 0) (hIs3 0)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj (primrec_shExists (hC7 0)) (primrec_shExists (hIs3 0)))
        (Primrec.const [])))))))
  have hHalt : Primrec shHalted :=
    primrec_shExists (RawFormula.primrec_conj (hC2 0)
      (primrec_shGe1S MinskyMachine.primrec_haltState 0))
  have hphi : Primrec phiShared :=
    RawFormula.primrec_conj (Primrec.const (RawFormula.ex 0 (fProcSE 0)))
      (RawFormula.primrec_conj (RawFormula.primrec_neg hSErr)
        (primrec_disj hEErr (primrec_disj hETurn hHalt)))
  exact Primrec.pair (Primrec.pair haS (Primrec.const 8)) hphi

end Papers.arxiv_2307_04499
