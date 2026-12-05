module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.MatchingSplitDet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Time Computability of the Truncated Berkowitz Determinant

This file certifies that `berkowitzDet L mat` (defined and proved correct in
`MatchingSplitDet.lean`) is computable in polynomial time in `L + |mat|` under the multi-tape
Turing machine model `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Framed list encoding for polynomials in `𝔽₂[t] / (t^L)` represented as `List Bool`. -/
abbrev encPoly : List Bool ↪ List Bool := encList encBool

/-- Framed list encoding for polynomial vectors. -/
abbrev encPolyVec : List (List Bool) ↪ List Bool := encList encPoly

/-- Framed list encoding for polynomial matrices. -/
abbrev encPolyMat : List (List (List Bool)) ↪ List Bool := encList encPolyVec

private theorem length_encUnary_eq (n : ℕ) : (encUnary n).length = n := by
  change (List.replicate n true).length = n
  simp

private theorem length_encBool_eq (b : Bool) : (encBool b).length = 1 := rfl

private theorem length_encPoly_nil : (encPoly []).length = 0 := rfl

private theorem length_encPolyVec_nil : (encPolyVec []).length = 0 := rfl

private theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : (enc x).length ≤ B := hB x List.mem_cons_self
    have hxs := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_mem_le_encList {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem length_encList_mono_sublist {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  rw [length_encList, length_encList]
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem length_encPoly_le (p : List Bool) :
    (encPoly p).length ≤ 3 * p.length := by
  have h := length_encList_le_mul encBool p 1 fun b _ => by rw [length_encBool_eq]
  change (encList encBool p).length ≤ 3 * p.length
  omega

private theorem computableInPolyTime_of_ext {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (hfg : ∀ x, f x = g x) : ComputableInPolyTime g encA encB := by
  have : f = g := funext hfg
  rwa [this] at hf

theorem computableInPolyTime_boolListXor_list :
    ComputableInPolyTime boolListXor encPoly encBool := by
  rw [boolListXor_eq_fun]
  refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encPoly) (encB := encBool)
    (list := id) (init := fun _ => false) (step := xor)
    ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    (ComputableInPolyTime.of_finite fun p : Bool × Bool => xor p.1 p.2)
    (B := fun _ => 1) (PolyBounded.const 1) fun _ _ _ => by simp

theorem computableInPolyTime_polyOne :
    ComputableInPolyTime polyOne encUnary encPoly := by
  rw [polyOne_eq_fun]
  refine (ComputableInPolyTime.map ?_).comp ComputableInPolyTime.range
  exact ComputableInPolyTime.decide_eq'
    ComputableInPolyTime.unary_to_binary (ComputableInPolyTime.const 0)

theorem computableInPolyTime_polySum :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => polySum p.1 p.2)
      (encPair encUnary encPolyVec) encPoly := by
  simp only [polySum_def]
  let encP := encPair encUnary encPolyVec
  have hL := ComputableInPolyTime.fst encUnary encPolyVec
  have hps := ComputableInPolyTime.snd encUnary encPolyVec
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL) ?_
  let encA := encPair encP encUnary
  have hpA := ComputableInPolyTime.fst encP encUnary
  have hdA := ComputableInPolyTime.snd encP encUnary
  have hbits : ComputableInPolyTime
      (fun a : (ℕ × List (List Bool)) × ℕ => a.1.2.map fun p => p.getD a.2 false)
      encA encPoly := by
    refine ComputableInPolyTime.mapWithInput (hps.comp hpA) ?_
    have haB := ComputableInPolyTime.fst encA encPoly
    have hpB := ComputableInPolyTime.snd encA encPoly
    exact ComputableInPolyTime.listGetDWithInput hpB (hdA.comp haB) false
  exact computableInPolyTime_boolListXor_list.comp hbits

private theorem computableInPolyTime_polyMul :
    ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => polyMul p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encPoly encPoly)) encPoly := by
  simp only [polyMul_def]
  let encPQ := encPair encPoly encPoly
  let encP := encPair encUnary encPQ
  have hL := ComputableInPolyTime.fst encUnary encPQ
  have hpq := ComputableInPolyTime.snd encUnary encPQ
  have hp := (ComputableInPolyTime.fst encPoly encPoly).comp hpq
  have hq := (ComputableInPolyTime.snd encPoly encPoly).comp hpq
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL) ?_
  let encA := encPair encP encUnary
  have hxA := ComputableInPolyTime.fst encP encUnary
  have hdA := ComputableInPolyTime.snd encP encUnary
  have hdSucc : ComputableInPolyTime (fun a : (ℕ × (List Bool × List Bool)) × ℕ => a.2 + 1)
      encA encUnary :=
    ComputableInPolyTime.unary_add' hdA (ComputableInPolyTime.const 1)
  have hterms : ComputableInPolyTime
      (fun a : (ℕ × (List Bool × List Bool)) × ℕ =>
        (List.range (a.2 + 1)).map fun i => a.1.2.1.getD i false && a.1.2.2.getD (a.2 - i) false)
      encA encPoly := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hdSucc) ?_
    have haB := ComputableInPolyTime.fst encA encUnary
    have hiB := ComputableInPolyTime.snd encA encUnary
    have hdiff := ComputableInPolyTime.unary_sub' (hdA.comp haB) hiB
    have hb1 := ComputableInPolyTime.listGetDWithInput (hp.comp (hxA.comp haB)) hiB false
    have hb2 := ComputableInPolyTime.listGetDWithInput (hq.comp (hxA.comp haB)) hdiff false
    exact ComputableInPolyTime.bool_and' hb1 hb2
  exact computableInPolyTime_boolListXor_list.comp hterms

private theorem computableInPolyTime_polyDot :
    ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => polyDot p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encPolyVec encPolyVec)) encPoly := by
  simp only [polyDot_def]
  let encUV := encPair encPolyVec encPolyVec
  let encP := encPair encUnary encUV
  have hL := ComputableInPolyTime.fst encUnary encUV
  have huv := ComputableInPolyTime.snd encUnary encUV
  have hu := (ComputableInPolyTime.fst encPolyVec encPolyVec).comp huv
  have hv := (ComputableInPolyTime.snd encPolyVec encPolyVec).comp huv
  have hlen := (ComputableInPolyTime.length (enc := encPoly)).comp hu
  have hprods : ComputableInPolyTime
      (fun p : ℕ × (List (List Bool) × List (List Bool)) =>
        (List.range p.2.1.length).map fun i =>
          polyMul p.1 (p.2.1.getD i []) (p.2.2.getD i []))
      encP encPolyVec := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
    have hpA := ComputableInPolyTime.fst encP encUnary
    have hiA := ComputableInPolyTime.snd encP encUnary
    have hui := ComputableInPolyTime.listGetDWithInput (hu.comp hpA) hiA []
    have hvi := ComputableInPolyTime.listGetDWithInput (hv.comp hpA) hiA []
    exact computableInPolyTime_polyMul.comp ((hL.comp hpA).prod (hui.prod hvi))
  exact computableInPolyTime_polySum.comp (hL.prod hprods)

private theorem computableInPolyTime_polyMatVec :
    ComputableInPolyTime
      (fun p : ℕ × (List (List (List Bool)) × List (List Bool)) => polyMatVec p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encPolyMat encPolyVec)) encPolyVec := by
  simp only [polyMatVec_def]
  let encMV := encPair encPolyMat encPolyVec
  let encP := encPair encUnary encMV
  have hL := ComputableInPolyTime.fst encUnary encMV
  have hmv := ComputableInPolyTime.snd encUnary encMV
  have hA := (ComputableInPolyTime.fst encPolyMat encPolyVec).comp hmv
  have hv := (ComputableInPolyTime.snd encPolyMat encPolyVec).comp hmv
  refine ComputableInPolyTime.mapWithInput hA ?_
  have hpA := ComputableInPolyTime.fst encP encPolyVec
  have hrow := ComputableInPolyTime.snd encP encPolyVec
  exact computableInPolyTime_of_ext
    (computableInPolyTime_polyDot.comp ((hL.comp hpA).prod (hrow.prod (hv.comp hpA))))
    fun _ => rfl

private theorem polySum_length (L : ℕ) (ps : List (List Bool)) : (polySum L ps).length = L := by
  simp [polySum_def]

private theorem polyDot_length (L : ℕ) (u v : List (List Bool)) : (polyDot L u v).length = L := by
  simp [polyDot_def, polySum_length]

private theorem polyOne_length (L : ℕ) : (polyOne L).length = L := by
  simp [polyOne_def]

/-- Helper computing the `t`-vector of scalars `r · A^q · c` inside `berkowitzStep`. -/
private def berkowitzTVec (L : ℕ) (mat : List (List (List Bool))) : List (List Bool) :=
  let n := mat.length - 1
  let a := (mat.getD 0 []).getD 0 []
  let r := (mat.getD 0 []).drop 1
  let c := (mat.drop 1).map fun row => row.getD 0 []
  let A := (mat.drop 1).map fun row => row.drop 1
  ((List.range n).foldl
    (fun (acc : List (List Bool) × List (List Bool)) (_ : ℕ) =>
      (polyMatVec L A acc.1, acc.2 ++ [polyDot L r acc.1]))
    (c, [a])).2

private theorem computableInPolyTime_berkowitzTVec :
    ComputableInPolyTime (fun p : ℕ × List (List (List Bool)) => berkowitzTVec p.1 p.2)
      (encPair encUnary encPolyMat) encPolyVec := by
  let encP := encPair encUnary encPolyMat
  have hL := ComputableInPolyTime.fst encUnary encPolyMat
  have hmat := ComputableInPolyTime.snd encUnary encPolyMat
  have hm := (ComputableInPolyTime.length (enc := encPolyVec)).comp hmat
  have hn := ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1)
  have hrow0 := ComputableInPolyTime.listGetDWithInput hmat (ComputableInPolyTime.const 0) []
  have ha := ComputableInPolyTime.listGetDWithInput hrow0 (ComputableInPolyTime.const 0) []
  have hr := ComputableInPolyTime.listDropWithInput hrow0 (ComputableInPolyTime.const 1)
  have hdrop1 := ComputableInPolyTime.listDropWithInput hmat (ComputableInPolyTime.const 1)
  have hc := (ComputableInPolyTime.map
    (ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) [])).comp hdrop1
  have hA := (ComputableInPolyTime.map
    (ComputableInPolyTime.listDropWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1))).comp hdrop1
  let encCtx := encPair encUnary (encPair encPolyVec encPolyMat)
  let encVT := encPair encPolyVec encPolyVec
  let encSt := encPair encCtx encVT
  let stepSt : ((ℕ × (List (List Bool) × List (List (List Bool)))) ×
      (List (List Bool) × List (List Bool))) → ℕ →
      ((ℕ × (List (List Bool) × List (List (List Bool)))) ×
        (List (List Bool) × List (List Bool))) :=
    fun acc _ => (acc.1, (polyMatVec acc.1.1 acc.1.2.2 acc.2.1,
      acc.2.2 ++ [polyDot acc.1.1 acc.1.2.1 acc.2.1]))
  let initSt : ℕ × List (List (List Bool)) →
      ((ℕ × (List (List Bool) × List (List (List Bool)))) ×
        (List (List Bool) × List (List Bool))) :=
    fun p => ((p.1, ((p.2.getD 0 []).drop 1, (p.2.drop 1).map fun row => row.drop 1)),
      ((p.2.drop 1).map fun row => row.getD 0 [], [(p.2.getD 0 []).getD 0 []]))
  have hinit : ComputableInPolyTime initSt encP encSt :=
    computableInPolyTime_of_ext
      ((hL.prod (hr.prod hA)).prod
        (hc.prod (ComputableInPolyTime.cons' ha (ComputableInPolyTime.const []))))
      fun _ => rfl
  have hstep : ComputableInPolyTime (fun q => stepSt q.1 q.2) (encPair encSt encUnary) encSt := by
    have hacc := ComputableInPolyTime.fst encSt encUnary
    have hctx := (ComputableInPolyTime.fst encCtx encVT).comp hacc
    have hvt := (ComputableInPolyTime.snd encCtx encVT).comp hacc
    have hLs := (ComputableInPolyTime.fst encUnary (encPair encPolyVec encPolyMat)).comp hctx
    have hrAs := (ComputableInPolyTime.snd encUnary (encPair encPolyVec encPolyMat)).comp hctx
    have hrs := (ComputableInPolyTime.fst encPolyVec encPolyMat).comp hrAs
    have hAs := (ComputableInPolyTime.snd encPolyVec encPolyMat).comp hrAs
    have hvs := (ComputableInPolyTime.fst encPolyVec encPolyVec).comp hvt
    have hts := (ComputableInPolyTime.snd encPolyVec encPolyVec).comp hvt
    have hmv := computableInPolyTime_polyMatVec.comp (hLs.prod (hAs.prod hvs))
    have hdot := computableInPolyTime_polyDot.comp (hLs.prod (hrs.prod hvs))
    exact computableInPolyTime_of_ext
      (hctx.prod (hmv.prod (ComputableInPolyTime.listAppend' hts
        (ComputableInPolyTime.cons' hdot (ComputableInPolyTime.const [])))))
      fun _ => rfl
  have hfold : ComputableInPolyTime
      (fun p => (List.range (p.2.length - 1)).foldl stepSt (initSt p)) encP encSt := by
    refine ComputableInPolyTime.foldl'
      (encA := encUnary) (encL := encList encUnary) (encB := encSt)
      (ComputableInPolyTime.range.comp hn) hinit hstep
      (B := fun p => 80 * ((encP p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 80 2 fun p => by nlinarith)
      fun p i _ => ?_
    set N := (encP p).length
    have hN : N = 2 * p.1 + 1 + (encPolyMat p.2).length := by
      have hp := length_encPair (enc₁ := encUnary) (enc₂ := encPolyMat) p
      rw [length_encUnary_eq] at hp
      exact hp
    have hL_le : p.1 ≤ N := by omega
    have hmat_le : (encPolyMat p.2).length ≤ N := by omega
    have hm_le : p.2.length ≤ N := (length_le_length_encList encPolyVec p.2).trans hmat_le
    let ctx := (initSt p).1
    have hinv_st : ∀ (l : List ℕ),
        let res := l.foldl stepSt (initSt p)
        res.1 = ctx ∧
        res.2.1.length ≤ p.2.length ∧
        res.2.2.length = l.length + 1 ∧
        (∀ q ∈ res.2.1, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) ∧
        (∀ q ∈ res.2.2, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) := by
      intro l
      have hmem_mat : ∀ row ∈ p.2, ∀ q ∈ row, (encPoly q).length ≤ (encPolyMat p.2).length :=
        fun row hrow q hq =>
          (length_mem_le_encList encPoly hq).trans (length_mem_le_encList encPolyVec hrow)
      have hgen : ∀ (l : List ℕ) (vt : List (List Bool) × List (List Bool)),
          vt.1.length ≤ p.2.length →
          (∀ q ∈ vt.1, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) →
          (∀ q ∈ vt.2, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) →
          let res := l.foldl stepSt (ctx, vt)
          res.1 = ctx ∧ res.2.1.length ≤ p.2.length ∧ res.2.2.length = vt.2.length + l.length ∧
          (∀ q ∈ res.2.1, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) ∧
          (∀ q ∈ res.2.2, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) := by
        intro l
        induction l with
        | nil => intro vt h1 h2 h3; exact ⟨rfl, h1, by simp, h2, h3⟩
        | cons _ xs ih =>
          intro vt h1 h2 h3
          rw [List.foldl_cons]
          have hstep1 : (polyMatVec p.1 ctx.2.2 vt.1).length ≤ p.2.length := by
            simp [polyMatVec_def, ctx, initSt]
          have hstep2 : ∀ q ∈ polyMatVec p.1 ctx.2.2 vt.1,
              (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length := by
            intro q hq
            simp only [polyMatVec_def, List.mem_map] at hq
            rcases hq with ⟨row, _, rfl⟩
            have := length_encPoly_le (polyDot p.1 row vt.1)
            rw [polyDot_length] at this; omega
          have hstep3 : ∀ q ∈ vt.2 ++ [polyDot p.1 ctx.2.1 vt.1],
              (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length := by
            intro q hq
            rw [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact h3 q hq
            · have := length_encPoly_le (polyDot p.1 ctx.2.1 vt.1)
              rw [polyDot_length] at this; omega
          have hih := ih (stepSt (ctx, vt) 0).2 hstep1 hstep2 hstep3
          refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2.1, hih.2.2.2.2⟩
          rw [hih.2.2.1]; simp [stepSt]; omega
      have hc0_len : (initSt p).2.1.length ≤ p.2.length := by simp [initSt]
      have hc0_mem : ∀ q ∈ (initSt p).2.1,
          (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length := by
        intro q hq
        simp only [initSt, List.mem_map] at hq
        rcases hq with ⟨row, hrow, rfl⟩
        have hrow' := List.mem_of_mem_drop hrow
        cases row with
        | nil => rw [List.getD_nil, length_encPoly_nil]; omega
        | cons x xs =>
          have := hmem_mat (x :: xs) hrow' x List.mem_cons_self
          simp only [List.getD_cons_zero]; omega
      have ha0_mem : ∀ q ∈ (initSt p).2.2,
          (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length := by
        intro q hq
        simp only [initSt, List.mem_singleton] at hq; subst hq
        cases hmat0 : p.2 with
        | nil => rw [List.getD_nil, List.getD_nil, length_encPoly_nil]; omega
        | cons row rows =>
          cases row with
          | nil => simp only [List.getD_cons_zero, List.getD_nil, length_encPoly_nil]; omega
          | cons x xs =>
            have hle := hmem_mat (x :: xs) (by rw [hmat0]; exact List.mem_cons_self)
              x List.mem_cons_self
            rw [hmat0] at hle
            simp only [List.getD_cons_zero]; omega
      have hres := hgen l (initSt p).2 hc0_len hc0_mem ha0_mem
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2.1, hres.2.2.2.2⟩
      rw [hres.2.2.1]; simp [initSt]; omega
    set res := ((List.range (p.2.length - 1)).take i).foldl stepSt (initSt p)
    have hinv_res :
        res.1 = ctx ∧
        res.2.1.length ≤ p.2.length ∧
        res.2.2.length = ((List.range (p.2.length - 1)).take i).length + 1 ∧
        (∀ q ∈ res.2.1, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) ∧
        (∀ q ∈ res.2.2, (encPoly q).length ≤ 3 * p.1 + (encPolyMat p.2).length) :=
      hinv_st ((List.range (p.2.length - 1)).take i)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv_res
    have hctx_le : (encCtx ctx).length ≤ 5 * N + 4 := by
      have hr_le : (encPolyVec ctx.2.1).length ≤ (encPolyMat p.2).length := by
        cases hmat0 : p.2 with
        | nil =>
          have heq : ctx.2.1 = [] := by simp [ctx, initSt, hmat0]
          rw [heq, length_encPolyVec_nil]; omega
        | cons row rows =>
          have hs1 := length_encList_mono_sublist encPoly (List.drop_sublist 1 row)
          have hs2 := length_mem_le_encList encPolyVec (l := row :: rows) List.mem_cons_self
          have heq : ctx.2.1 = row.drop 1 := by simp [ctx, initSt, hmat0]
          rw [heq]; exact hs1.trans hs2
      have hA_le : (encPolyMat ctx.2.2).length ≤ (encPolyMat p.2).length := by
        have hdrop := length_encList_mono_sublist encPolyVec (List.drop_sublist 1 p.2)
        have hmap_le : ∀ ls : List (List (List Bool)),
            (encPolyMat (ls.map fun r => r.drop 1)).length ≤ (encPolyMat ls).length := by
          intro ls; induction ls with
          | nil => simp
          | cons r rs ih =>
            have hs : (encPolyVec (r.drop 1)).length ≤ (encPolyVec r).length :=
              length_encList_mono_sublist encPoly (List.drop_sublist 1 r)
            change (encList encPolyVec ((r :: rs).map fun r => r.drop 1)).length ≤
              (encList encPolyVec (r :: rs)).length
            rw [length_encList, length_encList]
            simp only [List.map_cons, List.sum_cons]
            rw [length_encList, length_encList] at ih
            omega
        exact (hmap_le (p.2.drop 1)).trans hdrop
      have hp1 := length_encPair (enc₁ := encPolyVec) (enc₂ := encPolyMat) ctx.2
      have hp2 := length_encPair (enc₁ := encUnary) (enc₂ := encPair encPolyVec encPolyMat) ctx
      rw [length_encUnary_eq] at hp2
      change (encPair encUnary (encPair encPolyVec encPolyMat) ctx).length ≤ 5 * N + 4
      have hctx1 : ctx.1 = p.1 := rfl
      omega
    have htake_le : ((List.range (p.2.length - 1)).take i).length ≤ N := by
      rw [List.length_take, List.length_range]; omega
    have hvl := length_encList_le_mul encPoly res.2.1 (4 * N) fun q hq => by
      have := h4 q hq; omega
    have htl := length_encList_le_mul encPoly res.2.2 (4 * N) fun q hq => by
      have := h5 q hq; omega
    have hvt_pair := length_encPair (enc₁ := encPolyVec) (enc₂ := encPolyVec) res.2
    have hst_pair := length_encPair (enc₁ := encCtx) (enc₂ := encVT) res
    rw [h1] at hst_pair
    have hs1 : res.2.1.length * (2 * (4 * N) + 1) ≤ (N + 1) * (8 * N + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hs2 : res.2.2.length * (2 * (4 * N) + 1) ≤ (N + 1) * (8 * N + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    change (encSt res).length ≤ 80 * (N + 1) ^ 2
    nlinarith
  have hproj := ((ComputableInPolyTime.snd encPolyVec encPolyVec).comp
    (ComputableInPolyTime.snd encCtx encVT)).comp hfold
  refine computableInPolyTime_of_ext hproj fun p => ?_
  dsimp only [Function.comp_apply, berkowitzTVec, initSt]
  have hgen : ∀ (l : List ℕ) (ctx : ℕ × (List (List Bool) × List (List (List Bool))))
      (vt : List (List Bool) × List (List Bool)),
      (l.foldl stepSt (ctx, vt)).2 =
      l.foldl (fun (acc : List (List Bool) × List (List Bool)) (_ : ℕ) =>
        (polyMatVec ctx.1 ctx.2.2 acc.1, acc.2 ++ [polyDot ctx.1 ctx.2.1 acc.1])) vt := by
    intro l ctx; induction l with
    | nil => intro _; rfl
    | cons _ xs ih => intro vt; exact ih _
  exact congrArg Prod.snd (hgen _ _ _)

private theorem computableInPolyTime_berkowitzStep :
    ComputableInPolyTime
      (fun p : ℕ × (List (List (List Bool)) × List (List Bool)) =>
        berkowitzStep p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encPolyMat encPolyVec)) encPolyVec := by
  let encMP := encPair encPolyMat encPolyVec
  let encP := encPair encUnary encMP
  have hL := ComputableInPolyTime.fst encUnary encMP
  have hmp := ComputableInPolyTime.snd encUnary encMP
  have hmat := (ComputableInPolyTime.fst encPolyMat encPolyVec).comp hmp
  have hpA := (ComputableInPolyTime.snd encPolyMat encPolyVec).comp hmp
  have hm := (ComputableInPolyTime.length (enc := encPolyVec)).comp hmat
  have hn := ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1)
  have ht := computableInPolyTime_berkowitzTVec.comp (hL.prod hmat)
  have hn2 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have houter : ComputableInPolyTime
      (fun p : ℕ × (List (List (List Bool)) × List (List Bool)) =>
        (List.range (p.2.1.length - 1 + 2)).map fun d =>
          polySum p.1
            ((if d = 0 then [] else [p.2.2.getD (d - 1) []]) ++
              (List.range (p.2.1.length - 1 + 1 - d)).map fun q =>
                polyMul p.1 ((berkowitzTVec p.1 p.2.1).getD q []) (p.2.2.getD (d + q) [])))
      encP encPolyVec := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn2) ?_
    let encA := encPair encP encUnary
    have hpA' := ComputableInPolyTime.fst encP encUnary
    have hdA := ComputableInPolyTime.snd encP encUnary
    have hpref : ComputableInPolyTime
        (fun a : (ℕ × (List (List (List Bool)) × List (List Bool))) × ℕ =>
          if a.2 = 0 then ([] : List (List Bool)) else [a.1.2.2.getD (a.2 - 1) []])
        encA encPolyVec := by
      have hcond := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp hdA) (ComputableInPolyTime.const 0)
      have hpred := ComputableInPolyTime.unary_sub' hdA (ComputableInPolyTime.const 1)
      have hget := ComputableInPolyTime.listGetDWithInput (hpA.comp hpA') hpred []
      have hite := ComputableInPolyTime.ite hcond
        (ComputableInPolyTime.const ([] : List (List Bool)))
        (ComputableInPolyTime.cons' hget (ComputableInPolyTime.const []))
      exact computableInPolyTime_of_ext hite fun a => by simp
    have hlenQ := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' (hn.comp hpA') (ComputableInPolyTime.const 1)) hdA
    have htail : ComputableInPolyTime
        (fun a : (ℕ × (List (List (List Bool)) × List (List Bool))) × ℕ =>
          (List.range (a.1.2.1.length - 1 + 1 - a.2)).map fun q =>
            polyMul a.1.1 ((berkowitzTVec a.1.1 a.1.2.1).getD q [])
              (a.1.2.2.getD (a.2 + q) []))
        encA encPolyVec := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlenQ) ?_
      have haB := ComputableInPolyTime.fst encA encUnary
      have hqB := ComputableInPolyTime.snd encA encUnary
      have hsumDQ := ComputableInPolyTime.unary_add' (hdA.comp haB) hqB
      have htq := ComputableInPolyTime.listGetDWithInput (ht.comp (hpA'.comp haB)) hqB []
      have hpq := ComputableInPolyTime.listGetDWithInput (hpA.comp (hpA'.comp haB)) hsumDQ []
      exact computableInPolyTime_of_ext
        (computableInPolyTime_polyMul.comp ((hL.comp (hpA'.comp haB)).prod (htq.prod hpq)))
        fun _ => rfl
    exact computableInPolyTime_of_ext
      (computableInPolyTime_polySum.comp
        ((hL.comp hpA').prod (ComputableInPolyTime.listAppend' hpref htail)))
      fun _ => rfl
  exact computableInPolyTime_of_ext houter fun _ => rfl

/-- **Polynomial-Time Berkowitz Determinant**: `berkowitzDet L mat` is computable in polynomial
time in `L + |mat|`. -/
theorem computableInPolyTime_berkowitzDet :
    ComputableInPolyTime (fun p : ℕ × List (List (List Bool)) => berkowitzDet p.1 p.2)
      (encPair encUnary encPolyMat) encPoly := by
  let encP := encPair encUnary encPolyMat
  have hL := ComputableInPolyTime.fst encUnary encPolyMat
  have hmat := ComputableInPolyTime.snd encUnary encPolyMat
  have hm := (ComputableInPolyTime.length (enc := encPolyVec)).comp hmat
  let encSt := encPair encP encPolyVec
  let stepB : ((ℕ × List (List (List Bool))) × List (List Bool)) → ℕ →
      ((ℕ × List (List (List Bool))) × List (List Bool)) :=
    fun acc k =>
      let off := acc.1.2.length - 1 - k
      let sub := (acc.1.2.drop off).map fun row => row.drop off
      (acc.1, berkowitzStep acc.1.1 sub acc.2)
  let initB : ℕ × List (List (List Bool)) →
      ((ℕ × List (List (List Bool))) × List (List Bool)) :=
    fun p => (p, [polyOne p.1])
  have hinit : ComputableInPolyTime initB encP encSt :=
    computableInPolyTime_of_ext
      (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.cons' (computableInPolyTime_polyOne.comp hL)
          (ComputableInPolyTime.const [])))
      fun _ => rfl
  have hstep : ComputableInPolyTime (fun q => stepB q.1 q.2) (encPair encSt encUnary) encSt := by
    have hacc := ComputableInPolyTime.fst encSt encUnary
    have hk := ComputableInPolyTime.snd encSt encUnary
    have hp := (ComputableInPolyTime.fst encP encPolyVec).comp hacc
    have hpA := (ComputableInPolyTime.snd encP encPolyVec).comp hacc
    have hLs := hL.comp hp
    have hmats := hmat.comp hp
    have hms := hm.comp hp
    have hoff := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hms (ComputableInPolyTime.const 1)) hk
    have hdropRows := ComputableInPolyTime.listDropWithInput hmats hoff
    have hsub : ComputableInPolyTime
        (fun q : ((ℕ × List (List (List Bool))) × List (List Bool)) × ℕ =>
          (q.1.1.2.drop (q.1.1.2.length - 1 - q.2)).map fun row =>
            row.drop (q.1.1.2.length - 1 - q.2))
        (encPair encSt encUnary) encPolyMat := by
      refine ComputableInPolyTime.mapWithInput hdropRows ?_
      have hq' := ComputableInPolyTime.fst (encPair encSt encUnary) encPolyVec
      have hrow := ComputableInPolyTime.snd (encPair encSt encUnary) encPolyVec
      exact ComputableInPolyTime.listDropWithInput hrow (hoff.comp hq')
    exact computableInPolyTime_of_ext
      (hp.prod (computableInPolyTime_berkowitzStep.comp (hLs.prod (hsub.prod hpA))))
      fun _ => rfl
  have hfold : ComputableInPolyTime
      (fun p => (List.range p.2.length).foldl stepB (initB p)) encP encSt := by
    refine ComputableInPolyTime.foldl'
      (encA := encUnary) (encL := encList encUnary) (encB := encSt)
      (ComputableInPolyTime.range.comp hm) hinit hstep
      (B := fun p => 80 * ((encP p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 80 2 fun _ => le_rfl)
      fun p i _ => ?_
    set N := (encP p).length
    have hN : N = 2 * p.1 + 1 + (encPolyMat p.2).length := by
      have hp := length_encPair (enc₁ := encUnary) (enc₂ := encPolyMat) p
      rw [length_encUnary_eq] at hp
      exact hp
    have hL_le : p.1 ≤ N := by omega
    have hmat_le : (encPolyMat p.2).length ≤ N := by omega
    have hm_le : p.2.length ≤ N := (length_le_length_encList encPolyVec p.2).trans hmat_le
    have hinv_b : ∀ (l : List ℕ),
        let res := l.foldl stepB (initB p)
        res.1 = p ∧
        res.2.length ≤ p.2.length + 2 ∧
        (∀ q ∈ res.2, q.length = p.1) := by
      intro l
      have hgen : ∀ (l : List ℕ) (pA : List (List Bool)),
          pA.length ≤ p.2.length + 2 →
          (∀ q ∈ pA, q.length = p.1) →
          let res := l.foldl stepB (p, pA)
          res.1 = p ∧ res.2.length ≤ p.2.length + 2 ∧ (∀ q ∈ res.2, q.length = p.1) := by
        intro l
        induction l with
        | nil => intro pA h1 h2; exact ⟨rfl, h1, h2⟩
        | cons k xs ih =>
          intro pA _ _
          rw [List.foldl_cons]
          refine ih _ ?_ ?_
          · simp only [berkowitzStep_def, List.length_map, List.length_range, List.length_drop]
            omega
          · intro q hq
            simp only [berkowitzStep_def, List.mem_map] at hq
            rcases hq with ⟨_, _, rfl⟩
            exact polySum_length p.1 _
      exact hgen l [polyOne p.1] (by simp) (fun q hq => by
        rw [List.mem_singleton] at hq; subst hq; exact polyOne_length p.1)
    set res := ((List.range p.2.length).take i).foldl stepB (initB p)
    have hinv_res : res.1 = p ∧ res.2.length ≤ p.2.length + 2 ∧ (∀ q ∈ res.2, q.length = p.1) :=
      hinv_b ((List.range p.2.length).take i)
    obtain ⟨h1, h2, h3⟩ := hinv_res
    have hpA_le : (encPolyVec res.2).length ≤ (N + 2) * (6 * N + 1) := by
      have hl := length_encList_le_mul encPoly res.2 (3 * p.1) fun q hq => by
        have := length_encPoly_le q; rw [h3 q hq] at this; exact this
      exact hl.trans (Nat.mul_le_mul (by omega) (by omega))
    have hpair := length_encPair (enc₁ := encP) (enc₂ := encPolyVec) res
    rw [h1] at hpair
    change (encSt res).length ≤ 80 * (N + 1) ^ 2
    nlinarith
  have hchar : ComputableInPolyTime
      (fun p : ℕ × List (List (List Bool)) => berkowitzCharpoly p.1 p.2)
      encP encPolyVec := by
    refine computableInPolyTime_of_ext ((ComputableInPolyTime.snd encP encPolyVec).comp hfold)
      fun p => ?_
    dsimp only [Function.comp_apply, berkowitzCharpoly_def, initB]
    have hgen : ∀ (l : List ℕ) (pA : List (List Bool)),
        (l.foldl stepB (p, pA)).2 =
        l.foldl (fun (pA : List (List Bool)) (k : ℕ) =>
          berkowitzStep p.1
            ((p.2.drop (p.2.length - 1 - k)).map fun row => row.drop (p.2.length - 1 - k)) pA)
          pA := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons k xs ih => intro pA; exact ih _
    exact hgen _ _
  exact computableInPolyTime_of_ext
    (ComputableInPolyTime.listGetDWithInput hchar (ComputableInPolyTime.const 0) [])
    fun _ => rfl

end Papers.arxiv_2301_01696
