module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.MissingStringTrace
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollary 8 (`MissingString` in Depth-3 `AC^0`) and Theorem 7 (`[VW23]`)

Builds on `MissingStringTrace.lean` and `TruthTableGenerator.lean` to prove Corollary 8
(`MissingString` for `m = 2 ^ (n / 2)` solved by a uniform family of size-`2 ^ poly(n)` depth-3
`AC^0` circuits) and Theorem 7 (`[VW23]`, equivalence between relativized
`Σ_2E^A ⊄ i.o.-SIZE^A[2 ^ Ω(n)]` for every oracle `A` and uniform size-`2 ^ poly(n)` depth-3
`AC^0` circuits for `MissingString` with `m = 2 ^ Ω(n)`), from Section 1.1 of Zeyong Li,
*Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform*
(`arXiv:2310.17762`, `ECCC_4_4_2024.tex:113-130`).

## Main results

* `missingString_depth3_AC0`: **Corollary 8** (`ECCC_4_4_2024.tex:128-130`), constructing a
  uniform family of size-`2 ^ poly(n)` depth-3 `AC^0` circuits solving `MissingString` for
  `m n = 2 ^ (n / 2)` (`n ≥ 2`).
* `vyas_williams_equiv`: **Theorem 7 (`[VW23]`, `ECCC_4_4_2024.tex:118-124`)**, proving the
  equivalence between `∀ A, Σ_2E^A ⊄ i.o.-SIZE^A[2 ^ Ω(n)]` and uniform size-`2 ^ poly(n)`
  depth-3 `AC^0` circuits for `MissingString` with `m = 2 ^ Ω(n)`.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Filter

/-! ### Corollary 8: Depth-3 `AC^0` Circuit Family for `MissingString` -/

/-- Uniform depth-3 `OR-AND-OR` `AC^0` specification solving `MissingString` for
`m n = if n < thresh then 0 else 2 ^ (n / 2)` (`thresh ≥ 2`). -/
private noncomputable def kortenDepth3Spec (thresh : ℕ) (_hthresh : 2 ≤ thresh) :
    Depth3MissingStringSpec (fun n => if n < thresh then 0 else 2 ^ (n / 2)) where
  pU := Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 2
  pV := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 2
  litList := fun q =>
    let n := q.1.1
    let j := q.1.2
    let u := q.2.1
    let v := q.2.2
    let d := n / 2
    let k := 2 * d + 1
    let bs := u.take (descBitLen d k)
    if n < thresh then []
    else if 2 * d ≤ j then []
    else if !(descOutput d k bs).getD j false then []
    else
      let w := v.take (witnessBitLen d k)
      let answers := (v.drop (witnessBitLen d k)).take ((3 * k + 2) * (2 * d))
      let res := msVerifyTrace d k answers bs w
      if res.1 then [((0, 0), true), ((0, 0), false)]
      else
        res.2.flatMap fun entry =>
          (List.range (2 * d)).map fun c => ((entry.1, c), !(entry.2.getD c false))
  litList_polyTime := by
    let encQ := encPair (encPair encUnary encUnary) (encPair encBits encBits)
    let encLit := encPair (encPair encNat encUnary) encBool
    have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.1.1)
        encQ encUnary := (ComputableInPolyTime.fst _ _).fst'
    have hj : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.1.2)
        encQ encUnary := (ComputableInPolyTime.fst _ _).snd'
    have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.2.1)
        encQ encBits := (ComputableInPolyTime.snd _ _).fst'
    have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.2.2)
        encQ encBits := (ComputableInPolyTime.snd _ _).snd'
    have hd := ComputableInPolyTime.unary_div' hn (.const 2)
    have h2d := ComputableInPolyTime.unary_mul' (.const 2) hd
    have hk := ComputableInPolyTime.unary_add' h2d (.const 1)
    have hdbl := computableInPolyTime_descBitLen.comp (hd.prod hk)
    have hbs := ComputableInPolyTime.bitsTakeWithInput hu hdbl
    have hwbl := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hk) hd
    have hw := ComputableInPolyTime.bitsTakeWithInput hv hwbl
    have hansLen := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 3) hk) (.const 2))
      h2d
    have hans := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hv hwbl) hansLen
    have hres := computableInPolyTime_msVerifyTrace.comp
      (((hd.prod hk).prod hans).prod (hbs.prod hw))
    have hflat : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
          (msVerifyTrace (q.1.1 / 2) (2 * (q.1.1 / 2) + 1)
            ((q.2.2.drop (witnessBitLen (q.1.1 / 2) (2 * (q.1.1 / 2) + 1))).take
              ((3 * (2 * (q.1.1 / 2) + 1) + 2) * (2 * (q.1.1 / 2))))
            (q.2.1.take (descBitLen (q.1.1 / 2) (2 * (q.1.1 / 2) + 1)))
            (q.2.2.take (witnessBitLen (q.1.1 / 2) (2 * (q.1.1 / 2) + 1)))).2.flatMap
            fun entry =>
              (List.range (2 * (q.1.1 / 2))).map fun c =>
                ((entry.1, c), !(entry.2.getD c false)))
        encQ (encList encLit) := by
      let encE := encPair encNat encBits
      have hbody : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × List Bool) =>
            (List.range (2 * (p.1.1.1 / 2))).map fun c =>
              ((p.2.1, c), !(p.2.2.getD c false)))
          (encPair encQ encE) (encList encLit) := by
        have hrg := computableInPolyTime_listRange.comp
          (h2d.comp (ComputableInPolyTime.fst encQ encE))
        have hmapBody : ComputableInPolyTime
            (fun r : (((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × List Bool)) × ℕ =>
              ((r.1.2.1, r.2), !(r.1.2.2.getD r.2 false)))
            (encPair (encPair encQ encE) encUnary) encLit := by
          have hrRow := (ComputableInPolyTime.fst (encPair encQ encE) encUnary).snd'.fst'
          have hrAns := (ComputableInPolyTime.fst (encPair encQ encE) encUnary).snd'.snd'
          have hrC := ComputableInPolyTime.snd (encPair encQ encE) encUnary
          exact (hrRow.prod hrC).prod
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.bitsGetDWithInput hrAns hrC false))
        exact ComputableInPolyTime.mapWithInput hrg hmapBody
      exact ComputableInPolyTime.flatMapWithInput hres.snd' hbody
    have hinner := ComputableInPolyTime.ite' hres.fst'
      (.const [((0, 0), true), ((0, 0), false)]) hflat
    have hbit := ComputableInPolyTime.bitsGetDWithInput
      (computableInPolyTime_descOutput.comp ((hd.prod hk).prod hbs)) hj false
    have hbr2 := ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hbit)
      (.const []) hinner
    have hbr1 := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le.comp (h2d.prod hj))
      (.const []) hbr2
    have hbr0 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_lt.comp (hn.prod (.const thresh)))
      (.const []) hbr1
    refine hbr0.of_enc_eq fun q => ?_
    congr 1
    by_cases h1 : q.1.1 < thresh
    · simp [h1]
    · by_cases h2 : 2 * (q.1.1 / 2) ≤ q.1.2
      · simp [h1, h2]
      · simp [h1, h2, witnessBitLen_eq]
  litList_valid := by
    intro n j u v row col s hj _ _ hmem
    dsimp only at hmem
    split_ifs at hmem with hlt h2d hbit hacc
    · simp at hmem
    · simp at hmem
    · simp at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ <;>
        exact ⟨by simp [hlt], by omega⟩
    · rw [List.mem_flatMap] at hmem
      obtain ⟨entry, hEntryMem, hMapMem⟩ := hmem
      rw [List.mem_map] at hMapMem
      obtain ⟨c, hcMem, hcEq⟩ := hMapMem
      simp only [Prod.mk.injEq] at hcEq
      rcases hcEq with ⟨⟨rfl, rfl⟩, _⟩
      have hcLt : c < 2 * (n / 2) := List.mem_range.mp hcMem
      have hvalid := msVerifyTrace_valid_rows (n / 2) (2 * (n / 2) + 1) _ _ _ entry hEntryMem
      exact ⟨by simp [hlt, hvalid.1], by omega⟩

private theorem kortenDepth3Spec_solves (thresh : ℕ) (hthresh : 2 ≤ thresh) (n : ℕ) :
    SolvesMissingString (if n < thresh then 0 else 2 ^ (n / 2)) n
      (fun x =>
        ((kortenDepth3Spec thresh hthresh).toCircuit n).eval Unbounded.interpretation x) := by
  by_cases hlt : n < thresh
  · intro x i
    simp [hlt] at i
    exact i.elim0
  · set d := n / 2
    set k := 2 * d + 1
    have hd1 : 1 ≤ d := by omega
    have h2dn : 2 * d ≤ n := by omega
    have hmEq : (if n < thresh then 0 else 2 ^ (n / 2)) = 2 ^ d := by simp [hlt, d]
    have hdescLe : descBitLen d k ≤ (kortenDepth3Spec thresh hthresh).pU.eval n := by
      simp only [descBitLen_eq, kortenDepth3Spec, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, k]
      nlinarith
    have hwAnsLe : witnessBitLen d k + (3 * k + 2) * (2 * d) ≤
        (kortenDepth3Spec thresh hthresh).pV.eval n := by
      simp only [witnessBitLen_eq, kortenDepth3Spec, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, k]
      nlinarith
    intro x0 r0
    let x : BitString (2 ^ d * n) := fun idx =>
      x0 ⟨idx.val, by simp [hmEq]⟩
    have hxCast : ∀ (r : Fin (2 ^ d)) (c : Fin n),
        missingStringBlock x0 ⟨r.val, by simp [hmEq]⟩ c =
          missingStringBlock x r c := fun r c => rfl
    have hC : ∀ a, a.length = d → (msRowFunc d n h2dn x a).length = 2 * d :=
      fun a _ => length_msRowFunc d n h2dn x a
    have hf : ∀ j, (allStringsLeaf d j).length = d := length_allStringsLeaf d
    have hHard : ∀ a : List Bool, a.length = d →
        ∃ j < 2 ^ k, ggmNodeVal d (msRowFunc d n h2dn x) a k j ≠ allStringsLeaf d j :=
      allStringsLeaf_not_in_ggm_image hd1 hC
    set Dstar := canonicalDescBits d k (msRowFunc d n h2dn x) (allStringsLeaf d)
    have hDstarLen : Dstar.length = descBitLen d k :=
      length_canonicalDescBits d k _ _ hf
    have hOutEq : descOutput d k Dstar =
        kortenOutput d k (msRowFunc d n h2dn x) (allStringsLeaf d) :=
      descOutput_canonicalDescBits hC hf hHard
    have hNonImg := kortenOutput_isNonImage hC hf hHard
    have hevalBit : ∀ (j : Fin n), j.val < 2 * d →
        ((kortenDepth3Spec thresh hthresh).toCircuit n).eval Unbounded.interpretation x0 j =
          (descOutput d k Dstar).getD j.val false := by
      intro j hj
      rw [Bool.eq_iff_iff, (kortenDepth3Spec thresh hthresh).eval_toCircuit_eq_true_iff]
      have hnot2d : ¬ 2 * d ≤ j.val := by omega
      constructor
      · rintro ⟨u, huLen, hall⟩
        set bs := u.take (descBitLen d k)
        have hbitBs : (descOutput d k bs).getD j.val false = true := by
          let v0 := List.replicate ((kortenDepth3Spec thresh hthresh).pV.eval n) false
          obtain ⟨row, col, s, hmem, -, -, -⟩ := hall v0 List.length_replicate
          change ((row, col), s) ∈ (if n < thresh then [] else if 2 * d ≤ j.val then []
            else if !(descOutput d k bs).getD j.val false then [] else _) at hmem
          simp only [hlt, hnot2d, ↓reduceIte] at hmem
          cases hb : (descOutput d k bs).getD j.val false
          · rw [hb] at hmem; simp at hmem
          · rfl
        have hAllVer : ∀ w : List Bool, w.length = witnessBitLen d k →
            verifyHistory d k (msRowFunc d n h2dn x) (allStringsLeaf d) bs w = true := by
          intro w hwLen
          obtain ⟨answers, hansLen, htruth⟩ := exists_truthful_answers d n h2dn x k bs w
          let padLen := (kortenDepth3Spec thresh hthresh).pV.eval n -
            (witnessBitLen d k + (3 * k + 2) * (2 * d))
          let v := w ++ answers ++ List.replicate padLen false
          have hvLen : v.length = (kortenDepth3Spec thresh hthresh).pV.eval n := by
            simp only [v, List.length_append, hwLen, hansLen, List.length_replicate, padLen]
            omega
          obtain ⟨row, col, s, hmem, hrow, hcol, hblk⟩ := hall v hvLen
          have hwTake : v.take (witnessBitLen d k) = w := by
            simp only [v, List.append_assoc]; exact List.take_left' hwLen
          have hansTake : (v.drop (witnessBitLen d k)).take ((3 * k + 2) * (2 * d)) = answers := by
            simp only [v, List.append_assoc, List.drop_left' hwLen]
            exact List.take_left' hansLen
          change ((row, col), s) ∈ (if n < thresh then [] else if 2 * d ≤ j.val then []
            else if !(descOutput d k bs).getD j.val false then [] else
              let res := msVerifyTrace d k
                ((v.drop (witnessBitLen d k)).take ((3 * k + 2) * (2 * d))) bs
                (v.take (witnessBitLen d k))
              if res.1 then [((0, 0), true), ((0, 0), false)]
              else res.2.flatMap fun entry =>
                (List.range (2 * d)).map fun c => ((entry.1, c), !(entry.2.getD c false))) at hmem
          simp only [hlt, hnot2d, hbitBs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hwTake, hansTake] at hmem
          cases hacc : (msVerifyTrace d k answers bs w).1 with
          | true =>
            have hag := msVerifyTrace_agrees d n h2dn x k answers bs w htruth
            rw [hacc] at hag
            exact hag.symm
          | false =>
            exfalso
            rw [hacc] at hmem
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at hmem
            obtain ⟨entry, hEntryMem, c, hcMem, hcEq⟩ := hmem
            simp only [Prod.mk.injEq] at hcEq
            rcases hcEq with ⟨⟨rfl, rfl⟩, rfl⟩
            have hcLt : c < 2 * d := List.mem_range.mp hcMem
            have hrowLt : entry.1 < 2 ^ d := by simpa [hmEq] using hrow
            have hentEq := htruth entry hEntryMem
            have hentBit : entry.2.getD c false =
                missingStringBlock x ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩ := by
              rw [hentEq, msRowOfBits_eq, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [hcLt]), Option.getD_some, List.getElem_ofFn]
              simp [hrowLt]
            have hblk' : missingStringBlock x ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩ =
                !(entry.2.getD c false) := by
              simpa [hxCast ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩] using hblk
            rw [hentBit] at hblk'
            cases hb : missingStringBlock x ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩ <;>
              simp [hb] at hblk'
        have hbsEq : bs = Dstar := (verifyHistory_iff hC hf hHard bs).mp hAllVer
        rwa [← hbsEq]
      · intro hbitTrue
        let padU := (kortenDepth3Spec thresh hthresh).pU.eval n - descBitLen d k
        let u := Dstar ++ List.replicate padU false
        have huLen : u.length = (kortenDepth3Spec thresh hthresh).pU.eval n := by
          simp only [u, List.length_append, hDstarLen, List.length_replicate, padU]
          omega
        have huTake : u.take (descBitLen d k) = Dstar := List.take_left' hDstarLen
        refine ⟨u, huLen, fun v hvLen => ?_⟩
        let w := v.take (witnessBitLen d k)
        let answers := (v.drop (witnessBitLen d k)).take ((3 * k + 2) * (2 * d))
        have hwLen : w.length = witnessBitLen d k := by
          simp only [w, List.length_take, hvLen]; omega
        have hposM : 0 < (if n < thresh then 0 else 2 ^ (n / 2)) := by simp [hlt]
        have hposN : 0 < n := by omega
        by_cases hacc : (msVerifyTrace d k answers Dstar w).1 = true
        · cases hbit0 : missingStringBlock x0 ⟨0, hposM⟩ ⟨0, hposN⟩ with
          | true =>
            refine ⟨0, 0, true, ?_, hposM, hposN, hbit0⟩
            dsimp only [kortenDepth3Spec]
            simp only [hlt, hnot2d, ↓reduceIte, d, k, huTake, hbitTrue, Bool.not_true,
              Bool.false_eq_true, w, answers, hacc, List.mem_cons, true_or]
          | false =>
            refine ⟨0, 0, false, ?_, hposM, hposN, hbit0⟩
            dsimp only [kortenDepth3Spec]
            simp only [hlt, hnot2d, ↓reduceIte, d, k, huTake, hbitTrue, Bool.not_true,
              Bool.false_eq_true, w, answers, hacc, List.mem_cons, true_or, or_true]
        · have haccF : (msVerifyTrace d k answers Dstar w).1 = false := Bool.eq_false_iff.mpr hacc
          have hnotAllTruth : ¬ ∀ p ∈ (msVerifyTrace d k answers Dstar w).2,
              p.2 = msRowOfBits d n h2dn x p.1 := by
            intro htr
            have hag := msVerifyTrace_agrees d n h2dn x k answers Dstar w htr
            have hok := (verifyHistory_iff hC hf hHard Dstar).mpr rfl w hwLen
            rw [haccF, hok] at hag
            exact Bool.noConfusion hag
          push Not at hnotAllTruth
          obtain ⟨entry, hEntryMem, hEntryNe⟩ := hnotAllTruth
          obtain ⟨hrowLt, hlenAns⟩ := msVerifyTrace_valid_rows d k answers Dstar w entry hEntryMem
          have hdiff : ∃ c < 2 * d,
              entry.2.getD c false ≠ (msRowOfBits d n h2dn x entry.1).getD c false := by
            by_contra hEqAll
            push Not at hEqAll
            apply hEntryNe
            refine List.ext_getElem (by rw [hlenAns, length_msRowOfBits]) fun c hc1 hc2 => ?_
            have hcLt : c < 2 * d := by omega
            have hget := hEqAll c hcLt
            rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2,
              Option.getD_some, Option.getD_some] at hget
          obtain ⟨c, hcLt, hcNe⟩ := hdiff
          have hrowLt' : entry.1 < (if n < thresh then 0 else 2 ^ (n / 2)) := by
            simpa [hmEq] using hrowLt
          have hblkVal : missingStringBlock x0 ⟨entry.1, hrowLt'⟩ ⟨c, by omega⟩ =
              !(entry.2.getD c false) := by
            have hms : (msRowOfBits d n h2dn x entry.1).getD c false =
                missingStringBlock x ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩ := by
              rw [msRowOfBits_eq, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [hcLt]), Option.getD_some, List.getElem_ofFn]
              simp [hrowLt]
            rw [hms] at hcNe
            rw [hxCast ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩]
            cases hb1 : entry.2.getD c false <;>
              cases hb2 : missingStringBlock x ⟨entry.1, hrowLt⟩ ⟨c, by omega⟩
            · exact absurd (hb1.trans hb2.symm) hcNe
            · rfl
            · rfl
            · exact absurd (hb1.trans hb2.symm) hcNe
          refine ⟨entry.1, c, !(entry.2.getD c false), ?_, hrowLt', by omega, hblkVal⟩
          dsimp only [kortenDepth3Spec]
          simp only [hlt, hnot2d, ↓reduceIte, d, k, huTake, hbitTrue, Bool.not_true,
            Bool.false_eq_true, w, answers, haccF, List.mem_flatMap, List.mem_map]
          exact ⟨entry, hEntryMem, c, List.mem_range.mpr hcLt, rfl⟩
    intro hEq
    dsimp only at hEq
    have hrLt : r0.val < 2 ^ d := by simpa [hmEq] using r0.isLt
    let a := encodeNat d r0.val
    have haLen : a.length = d := length_encodeNat d r0.val
    apply hNonImg.2 a haLen
    rw [← hOutEq]
    refine List.ext_getElem (by rw [length_msRowFunc, hOutEq, hNonImg.1]) fun c hc1 hc2 => ?_
    have hcLt : c < 2 * d := by simpa [length_msRowFunc] using hc1
    have hLHS : (msRowFunc d n h2dn x a)[c]'hc1 =
        missingStringBlock x0 r0 ⟨c, by omega⟩ := by
      have hdec : decodeNat (a.take d) = r0.val := by
        rw [List.take_of_length_le haLen.le]; exact decodeNat_encodeNat hrLt
      simp only [msRowFunc_eq, hdec, msRowOfBits_eq, List.getElem_ofFn, hrLt, ↓reduceDIte]
      exact (hxCast ⟨r0.val, hrLt⟩ ⟨c, by omega⟩).symm
    have hRHS : (descOutput d k Dstar)[c]'hc2 =
        ((kortenDepth3Spec thresh hthresh).toCircuit n).eval Unbounded.interpretation x0
          ⟨c, by omega⟩ := by
      rw [hevalBit ⟨c, by omega⟩ hcLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hc2, Option.getD_some]
    rw [hLHS, hRHS, hEq]

/-- **Corollary 8** (`ECCC_4_4_2024.tex:128-130`): for `m n = 2 ^ (n / 2)` (`n ≥ 2`), the
`MissingString` problem is solved by a uniform family of size-`2 ^ poly(n)` depth-3 `AC^0`
circuits. -/
theorem missingString_depth3_AC0 :
    UniformDepth3MissingString (fun n => if n < 2 then 0 else 2 ^ (n / 2)) :=
  ⟨kortenDepth3Spec 2 le_rfl, kortenDepth3Spec_solves 2 le_rfl⟩

/-! ### Theorem 7 (`[VW23]`): Relativized `Σ_2E^A` Lower Bounds ↔ Depth-3 `AC^0` `MissingString` -/

private theorem three_sq_le_two_pow {h : ℕ} (hh : 10 ≤ h) : 3 * h * h ≤ 2 ^ h := by
  induction h with
  | zero => omega
  | succ m ih =>
    by_cases hm : 10 ≤ m
    · have ihm := ih hm
      rw [Nat.pow_succ]
      nlinarith
    · have : m = 9 := by omega
      subst this
      decide

private theorem stackOracleLen_le_two_pow_div {c n : ℕ} (hc : 0 < c) (hn : 2 * c + 24 ≤ n) :
    2 * c ≤ 2 ^ n ∧ stackOracleLen n (2 ^ (n / 2)) ≤ 2 ^ n / c := by
  set h := n / 2
  have hh : c + 12 ≤ h := by omega
  have h2h : 2 * h ≤ n := by omega
  have hnLe : n ≤ 2 * h + 1 := by omega
  have h10 : 10 ≤ h := by omega
  have hpowH : 3 * h * h ≤ 2 ^ h := three_sq_le_two_pow h10
  have hnLePow : n ≤ 2 ^ h := by nlinarith
  have hclog : Nat.clog 2 (n + 2 ^ h) ≤ h + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [Nat.pow_succ]
    omega
  have hlenBound : stackOracleLen n (2 ^ h) ≤ (h + 18) * 2 ^ h := by
    rw [stackOracleLen_eq]
    have hmul : (2 ^ h + 1) * Nat.clog 2 (n + 2 ^ h) ≤ (2 ^ h + 1) * (h + 1) :=
      Nat.mul_le_mul_left _ hclog
    have h5 : h + 5 ≤ 5 * 2 ^ h := by nlinarith
    nlinarith
  have hcmul : c * (h + 18) ≤ 2 ^ h := by nlinarith
  have h2nGe : 2 ^ h * 2 ^ h ≤ 2 ^ n := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) h2h
  have hprod : stackOracleLen n (2 ^ h) * c ≤ 2 ^ n := by
    calc stackOracleLen n (2 ^ h) * c
        ≤ (h + 18) * 2 ^ h * c := Nat.mul_le_mul_right c hlenBound
      _ = (c * (h + 18)) * 2 ^ h := by ring
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ hcmul
      _ ≤ 2 ^ n := h2nGe
  refine ⟨?_, (Nat.le_div_iff_mul_le hc).mpr hprod⟩
  have h2cLe : 2 * c ≤ 2 ^ h := by nlinarith
  exact h2cLe.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The `MissingString` input vector of all size-`2 ^ (n / 2)` `A`-oracle circuit truth tables
at input length `n` (via `TTOracle n (2 ^ (n / 2))`). -/
private noncomputable def vwInput (A : Language Bool) (c n : ℕ) :
    BitString ((if 2 ^ n < 2 * c then 0 else 2 ^ (2 ^ n / c)) * 2 ^ n) :=
  fun idx =>
    let row := idx.val / 2 ^ n
    let col := idx.val % 2 ^ n
    (TTOracle n (2 ^ (n / 2))).eval (oracleInterpretation A)
      (fun t : Fin (stackOracleLen n (2 ^ (n / 2))) => row.testBit t.val)
      ⟨col, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- Hard language `L_A` derived from a uniform depth-3 `AC^0` `MissingString` circuit family
`S` applied to the list of size-`2 ^ (n / 2)` `A`-oracle circuit truth tables. -/
private noncomputable def vwLang (A : Language Bool) (c : ℕ)
    (S : Depth3MissingStringSpec (fun N => if N < 2 * c then 0 else 2 ^ (N / c))) :
    Language Bool :=
  {z | 2 * c + 24 ≤ z.length ∧
    (S.toCircuit (2 ^ z.length)).eval Unbounded.interpretation (vwInput A c z.length)
      ⟨bitsToNatLE z, bitsToNatLE_lt⟩ = true}

private theorem vwLang_mem_Sigma2EOracle (A : Language Bool) {c : ℕ} (hc : 0 < c)
    (S : Depth3MissingStringSpec (fun N => if N < 2 * c then 0 else 2 ^ (N / c))) :
    (vwLang A c S : Set (List Bool)) ∈ Sigma2EOracle (A : Set (List Bool)) encBits := by
  let pSum : Polynomial ℕ := S.pU + S.pV
  obtain ⟨C, D, hCD⟩ : ∃ C D : ℕ, ∀ m : ℕ, pSum.eval m ≤ C * (m + 1) ^ D := by
    refine ⟨pSum.sum (fun _ a => a) + 1, pSum.natDegree, fun m => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ i ∈ pSum.support, pSum.coeff i * m ^ i
        ≤ ∑ i ∈ pSum.support, pSum.coeff i * (m + 1) ^ pSum.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          have hdeg : i ≤ pSum.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
          calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
            _ ≤ (m + 1) ^ pSum.natDegree := Nat.pow_le_pow_right (Nat.succ_pos m) hdeg
      _ = (∑ i ∈ pSum.support, pSum.coeff i) * (m + 1) ^ pSum.natDegree := by rw [Finset.sum_mul]
      _ ≤ (pSum.sum (fun _ a => a) + 1) * (m + 1) ^ pSum.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  let K : ℕ := 2 * D + C + 2
  have hKbound : ∀ n ≥ 1,
      S.pU.eval (2 ^ n) ≤ 2 ^ (K * n) ∧ S.pV.eval (2 ^ n) ≤ 2 ^ (K * n) := by
    intro n hn1
    have hsum : pSum.eval (2 ^ n) ≤ 2 ^ (K * n) := by
      have h1 := hCD (2 ^ n)
      have h4 : 2 ^ n + 1 ≤ 2 ^ (2 * n) := by
        have hsq : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
        have hge2 : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
        nlinarith
      have h5 : (2 ^ n + 1) ^ D ≤ 2 ^ (2 * D * n) := by
        calc (2 ^ n + 1) ^ D ≤ (2 ^ (2 * n)) ^ D := Nat.pow_le_pow_left h4 D
          _ = 2 ^ (2 * n * D) := (Nat.pow_mul 2 (2 * n) D).symm
          _ = 2 ^ (2 * D * n) := by ring_nf
      have h6 : C ≤ 2 ^ (C * n) :=
        (le_of_lt Nat.lt_two_pow_self).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right C hn1))
      calc pSum.eval (2 ^ n) ≤ C * (2 ^ n + 1) ^ D := h1
        _ ≤ 2 ^ (C * n) * 2 ^ (2 * D * n) := Nat.mul_le_mul h6 h5
        _ = 2 ^ ((2 * D + C) * n) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (K * n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (by omega))
    have hadd : pSum.eval (2 ^ n) = S.pU.eval (2 ^ n) + S.pV.eval (2 ^ n) :=
      Polynomial.eval_add
    omega
  let encIn := encPair encBits (encPair encBits encBits)
  let encLit := encPair (encPair encNat encUnary) encBool
  let mkInst : (ℕ × ℕ) × ℕ → OracleCircuitInst := fun p =>
    ⟨(stackOracleLen p.1.2 p.2, p.1.1), TTOracleAux p.1.1 p.1.2 p.2⟩
  let buildN : List Bool × (List Bool × List Bool) → ℕ := fun q =>
    cappedTwoPow q.1.length (min q.2.1.length q.2.2.length)
  let buildS : List Bool × (List Bool × List Bool) → ℕ := fun q =>
    cappedTwoPow (q.1.length / 2) (buildN q)
  let buildInst : List Bool × (List Bool × List Bool) → OracleCircuitInst := fun q =>
    mkInst ((buildN q, q.1.length), buildS q)
  let buildLits : List Bool × (List Bool × List Bool) → List ((ℕ × ℕ) × Bool) := fun q =>
    let N := buildN q
    let j := cappedBitsToNat q.1 N
    S.litList ((N, j), (q.2.1.take (S.pU.eval N), q.2.2.take (S.pV.eval N)))
  let evalStep : (List Bool × (List Bool × List Bool)) → ℕ × Bool → ℕ × Bool := fun q st =>
    let lit := (buildLits q).getD st.1 ((0, 0), false)
    let cInst := buildInst q
    let out := evalOracleInst A cInst (lowBits cInst.1.1 lit.1.1)
    (st.1 + 1, st.2 || (out.getD lit.1.2 false == lit.2))
  let V : List Bool × (List Bool × List Bool) → Bool := fun q =>
    if 2 * c + 24 ≤ q.1.length then
      ((evalStep q)^[(buildLits q).length] (0, false)).2
    else false
  have hV : ComputableInPolyTimeWithOracle (A : Set (List Bool)) V encIn encBool := by
    have hz := ComputableInPolyTime.fst encBits (encPair encBits encBits)
    have hu := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).fst'
    have hv := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).snd'
    have hn := ComputableInPolyTime.length_bits_comp hz
    have hcap := ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.length_bits_comp hu).prod (ComputableInPolyTime.length_bits_comp hv))
    have hN : ComputableInPolyTime buildN encIn encUnary :=
      computableInPolyTime_cappedTwoPow hn hcap
    have hS : ComputableInPolyTime buildS encIn encUnary :=
      computableInPolyTime_cappedTwoPow (ComputableInPolyTime.unary_div' hn (.const 2)) hN
    have hcInst : ComputableInPolyTime buildInst encIn encOracleCircuitInst :=
      computableInPolyTime_TTOracleInst.comp ((hN.prod hn).prod hS)
    have hj := computableInPolyTime_cappedBitsToNat hz hN
    have hpU := (ComputableInPolyTime.unary_eval S.pU).comp hN
    have hpV := (ComputableInPolyTime.unary_eval S.pV).comp hN
    have hLits : ComputableInPolyTime buildLits encIn (encList encLit) :=
      S.litList_polyTime.comp
        ((hN.prod hj).prod
          ((ComputableInPolyTime.bitsTakeWithInput hu hpU).prod
            (ComputableInPolyTime.bitsTakeWithInput hv hpV)))
    have hcount := (ComputableInPolyTime.length (enc := encLit)).comp hLits
    let encSt := encPair encUnary encBool
    have hinit : ComputableInPolyTime
        (fun _ : List Bool × (List Bool × List Bool) => (0, false)) encIn encSt :=
      .const (0, false)
    have hobs : ComputableInPolyTimeWithOracle (A : Set (List Bool))
        (fun p : (List Bool × (List Bool × List Bool)) × (ℕ × Bool) =>
          let lit := (buildLits p.1).getD p.2.1 ((0, 0), false)
          let cInst := buildInst p.1
          evalOracleInst A cInst (lowBits cInst.1.1 lit.1.1))
        (encPair encIn encSt) encBits := by
      have hp1 := ComputableInPolyTime.fst encIn encSt
      have hp2 := ComputableInPolyTime.snd encIn encSt
      have hc' := hcInst.comp hp1
      have hL' := (computableInPolyTime_oracleCircuitInst_parts.comp hc').fst'.fst'
      have hlit' := ComputableInPolyTime.listGetDWithInput (hLits.comp hp1) hp2.fst' ((0, 0), false)
      have hlow := ComputableInPolyTime.bitsLow hL' hlit'.fst'.fst'
      exact computableInPolyTimeWithOracle_evalOracleInst A
        (hc'.computableInPolyTimeWithOracle (A : Set (List Bool)))
        (hlow.computableInPolyTimeWithOracle (A : Set (List Bool)))
    let transFn : ((List Bool × (List Bool × List Bool)) × (ℕ × Bool)) × List Bool → ℕ × Bool :=
      fun pr =>
        let lit := (buildLits pr.1.1).getD pr.1.2.1 ((0, 0), false)
        (pr.1.2.1 + 1, pr.1.2.2 || (pr.2.getD lit.1.2 false == lit.2))
    have htrans : ComputableInPolyTime transFn (encPair (encPair encIn encSt) encBits) encSt := by
      have ha := (ComputableInPolyTime.fst (encPair encIn encSt) encBits).fst'
      have hst := (ComputableInPolyTime.fst (encPair encIn encSt) encBits).snd'
      have hout := ComputableInPolyTime.snd (encPair encIn encSt) encBits
      have hlit := ComputableInPolyTime.listGetDWithInput (hLits.comp ha) hst.fst' ((0, 0), false)
      have hget := ComputableInPolyTime.bitsGetDWithInput hout hlit.fst'.snd' false
      have heq := computableInPolyTime_beq hget hlit.snd'
      exact (ComputableInPolyTime.unary_add' hst.fst' (.const 1)).prod
        (ComputableInPolyTime.bool_or' hst.snd' heq)
    have hiter := computableInPolyTimeWithOracle_iterate_map (A := (A : Set (List Bool)))
      hcount hinit hobs htrans (PolyBounded.const 4) fun _ st _ => by
        dsimp only [transFn]
        enc_len [encSt]
    have hacc := ComputableInPolyTimeWithOracle.map hiter
      (ComputableInPolyTime.snd encUnary encBool)
    have hpair := (hz.computableInPolyTimeWithOracle (A : Set (List Bool))).prod hacc
    have hpost : ComputableInPolyTime
        (fun p : List Bool × Bool => if 2 * c + 24 ≤ p.1.length then p.2 else false)
        (encPair encBits encBool) encBool := by
      have hp1 := ComputableInPolyTime.fst encBits encBool
      have hp2 := ComputableInPolyTime.snd encBits encBool
      have hcond := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_lt.comp
          ((ComputableInPolyTime.length_bits_comp hp1).prod (.const (2 * c + 24))))
      refine (ComputableInPolyTime.ite' hcond hp2 (.const false)).of_enc_eq fun p =>
        congrArg encBool ?_
      dsimp only [Function.comp_apply]
      by_cases hge : 2 * c + 24 ≤ p.1.length
      · have hnot : ¬ p.1.length < 2 * c + 24 := by omega
        simp only [hge, hnot, ↓reduceIte, decide_false, Bool.not_false]
      · have hlt : p.1.length < 2 * c + 24 := by omega
        simp only [hge, hlt, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
    exact hpair.map hpost
  refine ⟨K, V, hV, fun z => ?_⟩
  by_cases hge : 2 * c + 24 ≤ z.length
  · have hn1 : 1 ≤ z.length := by omega
    obtain ⟨hUle, hVle⟩ := hKbound z.length hn1
    obtain ⟨h2cLe, hstackLe⟩ := stackOracleLen_le_two_pow_div hc hge
    have hVeval : ∀ (u v : List Bool),
        u.length = 2 ^ (K * z.length) → v.length = 2 ^ (K * z.length) →
        (V (z, (u, v)) = true ↔
          ∃ row col s,
            ((row, col), s) ∈
              S.litList ((2 ^ z.length, bitsToNatLE z),
                (u.take (S.pU.eval (2 ^ z.length)), v.take (S.pV.eval (2 ^ z.length)))) ∧
            ∃ (hrow : row < if 2 ^ z.length < 2 * c then 0 else 2 ^ (2 ^ z.length / c))
              (hcol : col < 2 ^ z.length),
              missingStringBlock (vwInput A c z.length) ⟨row, hrow⟩ ⟨col, hcol⟩ = s) := by
      intro u v huLen hvLen
      have hpowK : 2 ^ z.length ≤ 2 ^ (K * z.length) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
      have hNeq : buildN (z, (u, v)) = 2 ^ z.length := by
        simp only [buildN, cappedTwoPow_eq, huLen, hvLen, min_self, Nat.min_eq_left hpowK]
      have hSeq : buildS (z, (u, v)) = 2 ^ (z.length / 2) := by
        simp only [buildS, hNeq, cappedTwoPow_eq]
        exact Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
      have hjEq : cappedBitsToNat z (buildN (z, (u, v))) = bitsToNatLE z := by
        rw [hNeq, cappedBitsToNat_eq]
        exact Nat.min_eq_left (le_of_lt bitsToNatLE_lt)
      have hcEq : buildInst (z, (u, v)) =
          ⟨(stackOracleLen z.length (2 ^ (z.length / 2)), 2 ^ z.length),
            TTOracle z.length (2 ^ (z.length / 2))⟩ :=
        congrArg (fun p : ℕ × ℕ =>
          (⟨(stackOracleLen z.length p.2, p.1), TTOracleAux p.1 z.length p.2⟩ : OracleCircuitInst))
          (Prod.ext hNeq hSeq :
            (buildN (z, (u, v)), buildS (z, (u, v))) = (2 ^ z.length, 2 ^ (z.length / 2)))
      have hLitsEq : buildLits (z, (u, v)) =
          S.litList ((2 ^ z.length, bitsToNatLE z),
            (u.take (S.pU.eval (2 ^ z.length)), v.take (S.pV.eval (2 ^ z.length)))) := by
        dsimp only [buildLits]
        rw [hjEq, hNeq]
      have hstepInv : ∀ m ≤ (buildLits (z, (u, v))).length,
          ((evalStep (z, (u, v)))^[m] (0, false)).1 = m ∧
          (((evalStep (z, (u, v)))^[m] (0, false)).2 = true ↔
            ∃ idx < m,
              let lit := (buildLits (z, (u, v))).getD idx ((0, 0), false)
              (evalOracleInst A (buildInst (z, (u, v)))
                (lowBits (buildInst (z, (u, v))).1.1 lit.1.1)).getD lit.1.2 false = lit.2) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hm)
          rw [Function.iterate_succ_apply']
          dsimp only [evalStep]
          rw [h1]
          refine ⟨rfl, ?_⟩
          rw [Bool.or_eq_true, beq_iff_eq, h2]
          constructor
          · rintro (⟨idx, hidx, hhit⟩ | hnow)
            · exact ⟨idx, Nat.lt_succ_of_lt hidx, hhit⟩
            · exact ⟨m, Nat.lt_succ_self m, hnow⟩
          · rintro ⟨idx, hidx, hhit⟩
            by_cases hlt : idx < m
            · exact Or.inl ⟨idx, hlt, hhit⟩
            · have : idx = m := by omega
              subst this; exact Or.inr hhit
      have hViff : V (z, (u, v)) = true ↔
          ∃ lit ∈ buildLits (z, (u, v)),
            (evalOracleInst A (buildInst (z, (u, v)))
              (lowBits (buildInst (z, (u, v))).1.1 lit.1.1)).getD lit.1.2 false = lit.2 := by
        simp only [V, hge, ↓reduceIte]
        rw [(hstepInv _ le_rfl).2]
        constructor
        · rintro ⟨idx, hidx, hhit⟩
          have hget : (buildLits (z, (u, v))).getD idx ((0, 0), false) =
              (buildLits (z, (u, v)))[idx]'hidx := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          rw [hget] at hhit
          exact ⟨_, List.getElem_mem hidx, hhit⟩
        · rintro ⟨lit, hmem, hhit⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
          refine ⟨idx, hidx, ?_⟩
          have hget : (buildLits (z, (u, v))).getD idx ((0, 0), false) =
              (buildLits (z, (u, v)))[idx]'hidx := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          rwa [hget]
      rw [hViff, hLitsEq, hcEq]
      have hbitMatch : ∀ (row col : ℕ)
          (hrow : row < if 2 ^ z.length < 2 * c then 0 else 2 ^ (2 ^ z.length / c))
          (hcol : col < 2 ^ z.length),
          (evalOracleInst A
            ⟨(stackOracleLen z.length (2 ^ (z.length / 2)), 2 ^ z.length),
              TTOracle z.length (2 ^ (z.length / 2))⟩
            (lowBits (stackOracleLen z.length (2 ^ (z.length / 2))) row)).getD col false =
            missingStringBlock (vwInput A c z.length) ⟨row, hrow⟩ ⟨col, hcol⟩ := by
        intro row col hrow hcol
        have hidxDiv : (row * 2 ^ z.length + col) / 2 ^ z.length = row := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hcol,
            Nat.add_zero]
        have hidxMod : (row * 2 ^ z.length + col) % 2 ^ z.length = col := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcol]
        rw [lowBits_eq_ofFn,
          evalOracleInst_ofFn A
            ⟨(stackOracleLen z.length (2 ^ (z.length / 2)), 2 ^ z.length),
              TTOracle z.length (2 ^ (z.length / 2))⟩
            (fun t : Fin (stackOracleLen z.length (2 ^ (z.length / 2))) => row.testBit t.val),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hcol]),
          Option.getD_some, List.getElem_ofFn]
        simp only [missingStringBlock_apply, vwInput, hidxDiv, hidxMod]
      have huTakeLen : (u.take (S.pU.eval (2 ^ z.length))).length = S.pU.eval (2 ^ z.length) := by
        rw [List.length_take, huLen]; exact Nat.min_eq_left hUle
      have hvTakeLen : (v.take (S.pV.eval (2 ^ z.length))).length = S.pV.eval (2 ^ z.length) := by
        rw [List.length_take, hvLen]; exact Nat.min_eq_left hVle
      constructor
      · rintro ⟨⟨⟨row, col⟩, s⟩, hmem, hhit⟩
        have hval := S.litList_valid (2 ^ z.length) (bitsToNatLE z)
          (u.take (S.pU.eval (2 ^ z.length))) (v.take (S.pV.eval (2 ^ z.length)))
          row col s bitsToNatLE_lt huTakeLen hvTakeLen hmem
        refine ⟨row, col, s, hmem, hval.1, hval.2, ?_⟩
        rwa [← hbitMatch row col hval.1 hval.2]
      · rintro ⟨row, col, s, hmem, hrow, hcol, hblk⟩
        refine ⟨((row, col), s), hmem, ?_⟩
        rwa [hbitMatch row col hrow hcol]
    change (2 * c + 24 ≤ z.length ∧
      (S.toCircuit (2 ^ z.length)).eval Unbounded.interpretation (vwInput A c z.length)
        ⟨bitsToNatLE z, bitsToNatLE_lt⟩ = true) ↔ _
    simp only [hge, true_and, S.eval_toCircuit_eq_true_iff]
    constructor
    · rintro ⟨u₀, hu₀, hall⟩
      let u := u₀ ++ List.replicate (2 ^ (K * z.length) - u₀.length) false
      have huLen : u.length = 2 ^ (K * z.length) := by
        simp only [u, List.length_append, List.length_replicate]; omega
      have huTake : u.take (S.pU.eval (2 ^ z.length)) = u₀ := by
        rw [← hu₀]; exact List.take_left' rfl
      refine ⟨u, huLen, fun v hvLen => (hVeval u v huLen hvLen).mpr ?_⟩
      rw [huTake]
      exact hall (v.take (S.pV.eval (2 ^ z.length)))
        (by rw [List.length_take, hvLen]; exact Nat.min_eq_left hVle)
    · rintro ⟨u, huLen, hall⟩
      refine ⟨u.take (S.pU.eval (2 ^ z.length)),
        by rw [List.length_take, huLen]; exact Nat.min_eq_left hUle, fun v₀ hv₀ => ?_⟩
      let v := v₀ ++ List.replicate (2 ^ (K * z.length) - v₀.length) false
      have hvLen : v.length = 2 ^ (K * z.length) := by
        simp only [v, List.length_append, List.length_replicate]; omega
      have hvTake : v.take (S.pV.eval (2 ^ z.length)) = v₀ := by
        rw [← hv₀]; exact List.take_left' rfl
      have hres := (hVeval u v huLen hvLen).mp (hall v hvLen)
      rwa [hvTake] at hres
  · change (2 * c + 24 ≤ z.length ∧ _) ↔ _
    simp only [hge, false_and, false_iff, not_exists, not_and]
    intro u _ hall
    have h0 := hall (List.replicate (2 ^ (K * z.length)) false) List.length_replicate
    simp [V, hge] at h0

private theorem vwLang_not_mem_ioSIZEOracle (A : Language Bool) {c : ℕ} (hc : 0 < c)
    (S : Depth3MissingStringSpec (fun N => if N < 2 * c then 0 else 2 ^ (N / c)))
    (hS : ∀ N, SolvesMissingString (if N < 2 * c then 0 else 2 ^ (N / c)) N
      (fun x => (S.toCircuit N).eval Unbounded.interpretation x)) :
    vwLang A c S ∉ IoSIZEOracle A (fun n => 2 ^ (n / 2)) := by
  classical
  intro hio
  rw [mem_ioSIZEOracle_iff] at hio
  obtain ⟨n, hn, C, hCsize, hCcomp⟩ := hio (2 * c + 24)
  obtain ⟨h2cLe, hstackLe⟩ := stackOracleLen_le_two_pow_div hc hn
  have hnot2c : ¬ 2 ^ n < 2 * c := by omega
  obtain ⟨w, hw⟩ := TTOracle_covers_oracleCircuit A C hCsize
  set row := bitsToNatLE (List.ofFn w)
  have hrowLt : row < if 2 ^ n < 2 * c then 0 else 2 ^ (2 ^ n / c) := by
    simp only [hnot2c, ↓reduceIte]
    have h1 : row < 2 ^ stackOracleLen n (2 ^ (n / 2)) := by
      simpa [row] using bitsToNatLE_lt (l := List.ofFn w)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hstackLe)
  apply hS (2 ^ n) (vwInput A c n) ⟨row, hrowLt⟩
  funext col
  let x : Fin n → Bool := fun k => col.val.testBit k.val
  have hxIdx : bitsToNatLE (List.ofFn x) = col.val := by
    apply (eq_iff_forall_testBit_lt (by simpa using bitsToNatLE_lt (l := List.ofFn x)) col.isLt).mp
    intro k
    exact testBit_bitsToNatLE_ofFn x k
  have hidxDiv : (row * 2 ^ n + col.val) / 2 ^ n = row := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have hidxMod : (row * 2 ^ n + col.val) % 2 ^ n = col.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  have hwFun : (fun t : Fin (stackOracleLen n (2 ^ (n / 2))) => row.testBit t.val) = w := by
    funext t; exact testBit_bitsToNatLE_ofFn w t
  have hRHS : missingStringBlock (vwInput A c n) ⟨row, hrowLt⟩ col =
      C.eval (oracleInterpretation A) x 0 := by
    simp only [missingStringBlock_apply, vwInput, hidxDiv, hwFun]
    have hcolEq : (⟨(row * 2 ^ n + col.val) % 2 ^ n,
        Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
        ⟨bitsToNatLE (List.ofFn x), by simpa using bitsToNatLE_lt (l := List.ofFn x)⟩ :=
      Fin.ext (hidxMod.trans hxIdx.symm)
    rw [hcolEq]
    exact hw x
  dsimp only
  rw [hRHS]
  have hCeval : C.eval (oracleInterpretation A) x 0 = (vwLang A c S).slice n x :=
    congrFun (hCcomp x) 0
  rw [hCeval]
  change _ = decide (List.ofFn x ∈ vwLang A c S)
  have hmemAux : ∀ (l : List Bool) (hl : l.length = n) (hi : bitsToNatLE l = col.val),
      l ∈ vwLang A c S ↔
        (S.toCircuit (2 ^ n)).eval Unbounded.interpretation (vwInput A c n) col = true := by
    intro l hl hi
    subst hl
    change (2 * c + 24 ≤ l.length ∧
      (S.toCircuit (2 ^ l.length)).eval Unbounded.interpretation (vwInput A c l.length)
        ⟨bitsToNatLE l, bitsToNatLE_lt⟩ = true) ↔ _
    simp only [hn, true_and]
    have hcolEq : (⟨bitsToNatLE l, bitsToNatLE_lt⟩ : Fin (2 ^ l.length)) = col := Fin.ext hi
    rw [hcolEq]
  have hmem := hmemAux (List.ofFn x) List.length_ofFn hxIdx
  cases hval : (S.toCircuit (2 ^ n)).eval Unbounded.interpretation (vwInput A c n) col with
  | true => exact (decide_eq_true (hmem.mpr hval)).symm
  | false =>
    exact (decide_eq_false (fun hm => Bool.noConfusion (hval.symm.trans (hmem.mp hm)))).symm

/-- **Theorem 7 (`[VW23]`, `ECCC_4_4_2024.tex:118-124`)**: relativized `Σ_2E^A` requires
`2 ^ Ω(n)`-size `A`-oracle circuits almost everywhere for every oracle `A` if and only if
`MissingString` for `m = 2 ^ Ω(n)` is solved by a uniform family of size-`2 ^ poly(n)` depth-3
`AC^0` circuits. -/
theorem vyas_williams_equiv :
    (∀ A : Language Bool, ∃ c > 0,
      ¬ (Sigma2EOracle (A : Set (List Bool)) encBits ⊆
        IoSIZEOracle A (fun n => 2 ^ (n / c)))) ↔
    (∃ c > 0, UniformDepth3MissingString (fun n => if n < 2 * c then 0 else 2 ^ (n / c))) := by
  constructor
  · intro _
    exact ⟨2, by decide, kortenDepth3Spec 4 (by decide), kortenDepth3Spec_solves 4 (by decide)⟩
  · rintro ⟨c, hc, S, hS⟩ A
    refine ⟨2, by decide, fun hsub => vwLang_not_mem_ioSIZEOracle A hc S hS ?_⟩
    exact hsub (vwLang_mem_Sigma2EOracle A hc S)

end Papers.arxiv_2310_17762
