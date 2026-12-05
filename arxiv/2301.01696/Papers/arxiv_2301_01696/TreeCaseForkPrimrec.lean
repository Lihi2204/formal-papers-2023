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

public import Papers.arxiv_2301_01696.TreeCaseForkDef
import Papers.arxiv_2301_01696.TreeCaseStarDef
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI
import Mathlib.Computability.Primrec.List

/-!
# Section 4.3 (`TreeCaseFork`): Primitive Recursiveness of `findCaseFork`

Proves `Primrec` / `Computable` for `forkQ`, `forkQCert`, `deglBool`, `sortDescBy`,
`pickForkRayA`, `pickForkRayB`, `forkCoreMap`, `tryCaseForkAB`, and `findCaseFork`.
-/

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

private theorem primrec_forkV1 : Primrec forkV1 :=
  Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

private theorem primrec_forkV2 : Primrec forkV2 :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

private theorem primrec_forkSInt :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => forkSInt p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hN := Primrec.nat_mul.comp h2k h2k
  have ha1 := Primrec.nat_sub.comp ha (Primrec.const 1)
  have ht1 := Primrec.nat_sub.comp ht (Primrec.const 1)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
      (Primrec.nat_mul.comp hv ha1)) ht1

private theorem primrec_forkQuad (ca cb : ℕ) (useA : Bool) :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      let N := 2 * p.1.1.1 * (2 * p.1.1.1)
      let step := if useA then p.1.1.2 - 1 else p.1.2 - 1
      2 * N + ca * N * (p.1.1.2 - 1) + cb * N * (p.1.2 - 1) + p.2.1 * step + (p.2.2 - 1)) := by
  let P := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hN := Primrec.nat_mul.comp h2k h2k
  have ha1 := Primrec.nat_sub.comp ha (Primrec.const 1)
  have hb1 := Primrec.nat_sub.comp hb (Primrec.const 1)
  have ht1 := Primrec.nat_sub.comp ht (Primrec.const 1)
  have hstep : Primrec (fun p : P => if useA then p.1.1.2 - 1 else p.1.2 - 1) := by
    cases useA
    · simpa using hb1
    · simpa using ha1
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const ca) hN) ha1))
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const cb) hN) hb1))
      (Primrec.nat_mul.comp hv hstep)) ht1

private theorem primrec_forkMInt :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      forkMInt p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) :=
  (primrec_forkQuad 1 0 false).of_eq fun p => by
    simp [forkMInt_def]

private theorem primrec_forkBInt :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      forkBInt p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) :=
  (primrec_forkQuad 1 1 true).of_eq fun p => by
    simp [forkBInt_def]

private theorem primrec_forkLInt :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      forkLInt p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) :=
  (primrec_forkQuad 2 1 false).of_eq fun p => by
    simp [forkLInt_def]

private theorem primrec_forkMid :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      forkMid p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  let P := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hN := Primrec.nat_mul.comp h2k h2k
  have ha1 := Primrec.nat_sub.comp ha (Primrec.const 1)
  have hb1 := Primrec.nat_sub.comp hb (Primrec.const 1)
  have hu := primrec_hexWallNbrNat.comp ((hk.pair hv).pair hc)
  have hmin : Primrec (fun p : P => min p.2.2 (hexWallNbrNat p.1.1.1 p.2.2 p.2.1)) :=
    (Primrec.ite (Primrec.nat_le.comp hv hu) hv hu).of_eq fun p => by
      by_cases h : p.2.2 ≤ hexWallNbrNat p.1.1.1 p.2.2 p.2.1
      · simp [h]
      · simp [h, Nat.min_eq_right (le_of_not_ge h)]
  have hres := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) ha1))
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hb1))
      (Primrec.nat_mul.comp (Primrec.const 3) hmin)) hc
  exact hres.of_eq fun p => by simp only [forkMid_def, hexWallNbrNat_def]

private theorem primrec_forkPathEdges {α : Type*} [Primcodable α]
    {fu₀ fuE flen : α → ℕ} {fmid : α → ℕ → ℕ}
    (hu₀ : Primrec fu₀) (huE : Primrec fuE) (hlen : Primrec flen) (hmid : Primrec₂ fmid) :
    Primrec (fun a => forkPathEdges (fu₀ a) (fuE a) (flen a) (fmid a)) := by
  have h1 := Primrec.list_cons.comp (hu₀.pair huE) (Primrec.const ([] : List (ℕ × ℕ)))
  have hfirst := Primrec.list_cons.comp
    (hu₀.pair (hmid.comp Primrec.id (Primrec.const 1))) (Primrec.const ([] : List (ℕ × ℕ)))
  have hmidStep : Primrec₂ (fun a s => (fmid a (s + 1), fmid a (s + 2))) :=
    ((hmid.comp Primrec.fst (Primrec.succ.comp Primrec.snd)).pair
      (hmid.comp Primrec.fst
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))).to₂
  have hmidList := Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp hlen (Primrec.const 2))) hmidStep
  have hlast := Primrec.list_cons.comp
    ((hmid.comp Primrec.id (Primrec.nat_sub.comp hlen (Primrec.const 1))).pair huE)
    (Primrec.const ([] : List (ℕ × ℕ)))
  have h2 := Primrec.list_append.comp (Primrec.list_append.comp hfirst hmidList) hlast
  exact (Primrec.ite (Primrec.nat_le.comp hlen (Primrec.const 1)) h1 h2).of_eq fun a => rfl

private theorem primrec_forkQ :
    Primrec (fun p : (ℕ × ℕ) × ℕ => forkQ p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × ℕ
  have pk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have pa : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have pb : Primrec (fun p : P => p.2) := Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) pk
  have hN := Primrec.nat_mul.comp h2k h2k
  let Q := P × ℕ
  have qk : Primrec (fun q : Q => q.1.1.1) := pk.comp Primrec.fst
  have qa : Primrec (fun q : Q => q.1.1.2) := pa.comp Primrec.fst
  have qb : Primrec (fun q : Q => q.1.2) := pb.comp Primrec.fst
  have qv : Primrec (fun q : Q => q.2) := Primrec.snd
  have hv12 := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_cons.comp (primrec_forkV1.comp qv)
      (Primrec.list_cons.comp (primrec_forkV2.comp qv) (Primrec.const ([] : List ℕ)))).to₂
  have hsV := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp qa (Primrec.const 1)))
      (primrec_forkSInt.comp
        (((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂).to₂
  have hmV := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp qb (Primrec.const 1)))
      (primrec_forkMInt.comp
        ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair (qb.comp Primrec.fst)).pair
          ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂).to₂
  have hbV := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp qa (Primrec.const 1)))
      (primrec_forkBInt.comp
        ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair (qb.comp Primrec.fst)).pair
          ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂).to₂
  have hlV := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp qb (Primrec.const 1)))
      (primrec_forkLInt.comp
        ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair (qb.comp Primrec.fst)).pair
          ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂).to₂
  have hmidStep : Primrec₂ (fun (q : Q) (c : ℕ) =>
      if q.2 < hexWallNbrNat q.1.1.1 q.2 c then
        some (forkMid q.1.1.1 q.1.1.2 q.1.2 c q.2)
      else none) :=
    (Primrec.ite
      (Primrec.nat_lt.comp (qv.comp Primrec.fst)
        (primrec_hexWallNbrNat.comp (((qk.comp Primrec.fst).pair (qv.comp Primrec.fst)).pair
          Primrec.snd)))
      (Primrec.option_some.comp
        (primrec_forkMid.comp
          ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair (qb.comp Primrec.fst)).pair
            (Primrec.snd.pair (qv.comp Primrec.fst)))))
      (Primrec.const (none : Option ℕ))).to₂
  have hmidV := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (primrec_list_filterMap (Primrec.const (List.range 3)) hmidStep).to₂
  have hverts := Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.list_append.comp hv12 hsV) hmV) hbV) hlV) hmidV
  have heS := primrec_forkPathEdges (primrec_forkV1.comp qv)
    (primrec_forkMid.comp (((qk.pair qa).pair qb).pair ((Primrec.const 0).pair qv))) qa
    (primrec_forkSInt.comp (((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
      ((qv.comp Primrec.fst).pair Primrec.snd))).to₂
  have heM := primrec_forkPathEdges (primrec_forkV1.comp qv)
    (primrec_forkMid.comp (((qk.pair qa).pair qb).pair ((Primrec.const 1).pair qv))) qb
    (primrec_forkMInt.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
      (qb.comp Primrec.fst)).pair ((qv.comp Primrec.fst).pair Primrec.snd))).to₂
  have heB := primrec_forkPathEdges (primrec_forkV2.comp qv) (primrec_forkV1.comp qv) qa
    (primrec_forkBInt.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
      (qb.comp Primrec.fst)).pair ((qv.comp Primrec.fst).pair Primrec.snd))).to₂
  have heL := primrec_forkPathEdges (primrec_forkV2.comp qv)
    (primrec_forkMid.comp (((qk.pair qa).pair qb).pair ((Primrec.const 2).pair qv))) qb
    (primrec_forkLInt.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
      (qb.comp Primrec.fst)).pair ((qv.comp Primrec.fst).pair Primrec.snd))).to₂
  have hedges := Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp heS heM) heB) heL).to₂
  exact (primrec_graph_mk.comp hverts hedges).of_eq fun p => by
    simp only [forkQ_def, hexWallNbrNat_def]; rfl

private theorem primrec_forkQCert :
    Primrec (fun p : (ℕ × ℕ) × ℕ => forkQCert p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × ℕ
  let B := (P × ℕ) × (ℕ × ℕ)
  have hbag : Primrec (fun b : B =>
      let k := b.1.1.1.1; let a := b.1.1.1.2; let b' := b.1.1.2
      let v := b.1.2; let coord := b.2
      [(forkV1 v, coord), (forkV2 v, coord)] ++
      ((List.range (a - 1)).map fun s => (forkSInt k a v (s + 1), coord)) ++
      ((List.range (b' - 1)).map fun s => (forkMInt k a b' v (s + 1), coord)) ++
      ((List.range (a - 1)).map fun s => (forkBInt k a b' v (s + 1), coord)) ++
      ((List.range (b' - 1)).map fun s => (forkLInt k a b' v (s + 1), coord)) ++
      ((List.range 3).filterMap fun c =>
        let u := hexWallNbrNat k v c
        if v < u || decide (k ≤ u / (2 * k)) then some (forkMid k a b' c v, coord) else none)) := by
    have bk : Primrec (fun b : B => b.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ba : Primrec (fun b : B => b.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have bb : Primrec (fun b : B => b.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have bv : Primrec (fun b : B => b.1.2) := Primrec.snd.comp Primrec.fst
    have bc : Primrec (fun b : B => b.2) := Primrec.snd
    have hp0 := Primrec.list_cons.comp ((primrec_forkV1.comp bv).pair bc)
      (Primrec.list_cons.comp ((primrec_forkV2.comp bv).pair bc)
        (Primrec.const ([] : List (ℕ × (ℕ × ℕ)))))
    have hp1 := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp ba (Primrec.const 1)))
      ((primrec_forkSInt.comp (((bk.comp Primrec.fst).pair (ba.comp Primrec.fst)).pair
        ((bv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).pair
        (bc.comp Primrec.fst)).to₂
    have hp2 := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp bb (Primrec.const 1)))
      ((primrec_forkMInt.comp ((((bk.comp Primrec.fst).pair (ba.comp Primrec.fst)).pair
        (bb.comp Primrec.fst)).pair ((bv.comp Primrec.fst).pair
        (Primrec.succ.comp Primrec.snd)))).pair (bc.comp Primrec.fst)).to₂
    have hp3 := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp ba (Primrec.const 1)))
      ((primrec_forkBInt.comp ((((bk.comp Primrec.fst).pair (ba.comp Primrec.fst)).pair
        (bb.comp Primrec.fst)).pair ((bv.comp Primrec.fst).pair
        (Primrec.succ.comp Primrec.snd)))).pair (bc.comp Primrec.fst)).to₂
    have hp4 := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp bb (Primrec.const 1)))
      ((primrec_forkLInt.comp ((((bk.comp Primrec.fst).pair (ba.comp Primrec.fst)).pair
        (bb.comp Primrec.fst)).pair ((bv.comp Primrec.fst).pair
        (Primrec.succ.comp Primrec.snd)))).pair (bc.comp Primrec.fst)).to₂
    have hmidStep : Primrec₂ (fun (b : B) (c : ℕ) =>
        let u := hexWallNbrNat b.1.1.1.1 b.1.2 c
        if b.1.2 < u || decide (b.1.1.1.1 ≤ u / (2 * b.1.1.1.1)) then
          some (forkMid b.1.1.1.1 b.1.1.1.2 b.1.1.2 c b.1.2, b.2)
        else none) := by
      let Q := B × ℕ
      have qk : Primrec (fun q : Q => q.1.1.1.1.1) := bk.comp Primrec.fst
      have qa : Primrec (fun q : Q => q.1.1.1.1.2) := ba.comp Primrec.fst
      have qb : Primrec (fun q : Q => q.1.1.1.2) := bb.comp Primrec.fst
      have qv : Primrec (fun q : Q => q.1.1.2) := bv.comp Primrec.fst
      have qc : Primrec (fun q : Q => q.1.2) := bc.comp Primrec.fst
      have qi : Primrec (fun q : Q => q.2) := Primrec.snd
      have qu := primrec_hexWallNbrNat.comp ((qk.pair qv).pair qi)
      have hc1 := Primrec.ite (Primrec.nat_lt.comp qv qu)
        (Primrec.const true) (Primrec.const false)
      have hc2 := Primrec.ite
        (Primrec.nat_le.comp qk
          (Primrec.nat_div.comp qu (Primrec.nat_mul.comp (Primrec.const 2) qk)))
        (Primrec.const true) (Primrec.const false)
      have hcond := primrec_bool_or.comp hc1 hc2
      exact (Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
        (Primrec.option_some.comp
          ((primrec_forkMid.comp (((qk.pair qa).pair qb).pair (qi.pair qv))).pair qc))
        (Primrec.const (none : Option (ℕ × (ℕ × ℕ))))).to₂.of_eq fun b c => by
        by_cases h1 : b.1.2 < hexWallNbrNat b.1.1.1.1 b.1.2 c <;>
          by_cases h2 : b.1.1.1.1 ≤ hexWallNbrNat b.1.1.1.1 b.1.2 c / (2 * b.1.1.1.1) <;>
          simp [h1, h2]
    have hp5 := primrec_list_filterMap (Primrec.const (List.range 3)) hmidStep
    exact Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.list_append.comp hp0 hp1) hp2) hp3) hp4) hp5
  have hcells : Primrec (fun p : P => (forkQCert p.1.1 p.1.2 p.2).cell) := by
    let Q := (P × ℕ) × ℕ
    have qp : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
    have qk : Primrec (fun q : Q => q.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp qp)
    have qr : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
    have qc : Primrec (fun q : Q => q.2) := Primrec.snd
    have qm := Primrec.nat_mul.comp (Primrec.const 2) qk
    have qv0 := Primrec.nat_add.comp (Primrec.nat_mul.comp qr qm)
      (Primrec.nat_mul.comp (Primrec.const 2) qc)
    have qv1 := Primrec.nat_add.comp (Primrec.nat_mul.comp qr qm)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) qc) (Primrec.const 1))
    have hpair := Primrec.list_append.comp
      (hbag.comp ((qp.pair qv0).pair (qr.pair qc)))
      (hbag.comp ((qp.pair qv1).pair (qr.pair qc)))
    exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_flatMap
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        hpair.to₂).to₂).of_eq fun p => by simp only [forkQCert_def, hexWallNbrNat_def]; rfl
  exact primrec_gridMinorCert_mk primrec_forkQ (Primrec.fst.comp Primrec.fst) hcells

private theorem primrec_deglBool : Primrec₂ deglBool := by
  have hfilt := primrec_list_filter (primrec_treeNbrs.comp Primrec.fst Primrec.snd)
    (primrec_isRayNbrBool.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact (Primrec.list_length.comp hfilt).to₂

private theorem primrec_sortDescBy_degl :
    Primrec (fun p : Graph × List ℕ => sortDescBy (deglBool p.1) p.2) := by
  let S := Graph × (ℕ × List ℕ)
  have hstep : Primrec₂ (fun (p : Graph × List ℕ) (q : ℕ × List ℕ) =>
      q.2.filter (fun y => decide (deglBool p.1 q.1 < deglBool p.1 y)) ++ [q.1] ++
        q.2.filter (fun y => decide (deglBool p.1 y ≤ deglBool p.1 q.1))) := by
    let Q := (Graph × List ℕ) × (ℕ × List ℕ)
    have qT : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
    have qx : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
    have qacc : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
    have hdx : Primrec (fun q : Q => deglBool q.1.1 q.2.1) := primrec_deglBool.comp qT qx
    have hdy : Primrec (fun r : Q × ℕ => deglBool r.1.1.1 r.2) :=
      primrec_deglBool.comp (qT.comp Primrec.fst) Primrec.snd
    have hp1 : Primrec₂ (fun (q : Q) (y : ℕ) => decide (deglBool q.1.1 q.2.1 < deglBool q.1.1 y)) :=
      (Primrec.ite (Primrec.nat_lt.comp (hdx.comp Primrec.fst) hdy)
        (Primrec.const true) (Primrec.const false)).to₂.of_eq fun q y => by
        by_cases h : deglBool q.1.1 q.2.1 < deglBool q.1.1 y <;> simp [h]
    have hp2 : Primrec₂ (fun (q : Q) (y : ℕ) => decide (deglBool q.1.1 y ≤ deglBool q.1.1 q.2.1)) :=
      (Primrec.ite (Primrec.nat_le.comp hdy (hdx.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false)).to₂.of_eq fun q y => by
        by_cases h : deglBool q.1.1 y ≤ deglBool q.1.1 q.2.1 <;> simp [h]
    have hf1 := primrec_list_filter qacc hp1
    have hf2 := primrec_list_filter qacc hp2
    exact (Primrec.list_append.comp
      (Primrec.list_append.comp hf1 (Primrec.list_cons.comp qx (Primrec.const ([] : List ℕ))))
      hf2).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const ([] : List ℕ)) hstep).of_eq fun p => rfl

private theorem primrec_pickForkRayA :
    Primrec (fun p : (Graph × ℕ) × ℕ => pickForkRayA p.1.1 p.1.2 p.2) := by
  let P := (Graph × ℕ) × ℕ
  have hT : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun p : P => p.2) := Primrec.snd
  let Q := P × ℕ
  have hray := primrec_rayEndLen.comp
    ((hT.comp Primrec.fst).pair ((hs.comp Primrec.fst).pair Primrec.snd))
  have hsome : Primrec₂ (fun (q : Q) (path : List ℕ) =>
      if path.length = q.1.1.2 + 1 then some path else none) :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.succ.comp (ha.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.const (none : Option (List ℕ)))).to₂
  have hfm : Primrec₂ (fun (p : P) (w : ℕ) =>
      match rayEndLen p.1.1 p.2 w with
      | some path => if path.length = p.1.2 + 1 then some path else none
      | none => none) :=
    (Primrec.option_casesOn hray (Primrec.const (none : Option (List ℕ))) hsome).to₂.of_eq
      fun p w => by cases rayEndLen p.1.1 p.2 w <;> rfl
  have hlist := primrec_list_filterMap (primrec_treeNbrs.comp hT hs) hfm
  exact (Primrec.option_casesOn (Primrec.list_getElem?.comp hlist (Primrec.const 0))
    (Primrec.const ([] : List ℕ)) Primrec.snd.to₂).of_eq fun p => by
    simp only [pickForkRayA_def]
    rw [List.getD_eq_getElem?_getD]
    have hopt : ∀ o : Option (List ℕ), Option.casesOn o ([] : List ℕ) (fun b => b) = o.getD [] :=
      fun o => by cases o <;> rfl
    exact hopt _

private theorem primrec_pickForkRayB :
    Primrec (fun p : ((Graph × ℕ) × ℕ) × ℕ => pickForkRayB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((Graph × ℕ) × ℕ) × ℕ
  have hT : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun p : P => p.2) := Primrec.snd
  have hrA := primrec_pickForkRayA.comp ((hT.pair ha).pair hs)
  let Q := P × ℕ
  have hray := primrec_rayEndLen.comp
    ((hT.comp Primrec.fst).pair ((hs.comp Primrec.fst).pair Primrec.snd))
  have hsome : Primrec₂ (fun (q : Q) (path : List ℕ) =>
      if path.length = q.1.1.2 + 1 && !decide (path = pickForkRayA q.1.1.1.1 q.1.1.1.2 q.1.2) then
        some path
      else none) := by
    have hpath : Primrec (fun r : Q × List ℕ => r.2) := Primrec.snd
    have hc1 := Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp hpath)
        (Primrec.succ.comp (hb.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.const true) (Primrec.const false)
    have hc2 := primrec_bool_not.comp
      (Primrec.ite (Primrec.eq.comp hpath (hrA.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const true) (Primrec.const false))
    exact (Primrec.ite (Primrec.eq.comp (primrec_bool_and.comp hc1 hc2) (Primrec.const true))
      (Primrec.option_some.comp hpath)
      (Primrec.const (none : Option (List ℕ)))).to₂.of_eq fun q path => by
      by_cases h1 : path.length = q.1.1.2 + 1 <;>
        by_cases h2 : path = pickForkRayA q.1.1.1.1 q.1.1.1.2 q.1.2 <;> simp [h1, h2]
  have hfm : Primrec₂ (fun (p : P) (w : ℕ) =>
      match rayEndLen p.1.1.1 p.2 w with
      | some path =>
          if path.length = p.1.2 + 1 && !decide (path = pickForkRayA p.1.1.1 p.1.1.2 p.2) then
            some path
          else none
      | none => none) :=
    (Primrec.option_casesOn hray (Primrec.const (none : Option (List ℕ))) hsome).to₂.of_eq
      fun p w => by cases rayEndLen p.1.1.1 p.2 w <;> rfl
  have hlist := primrec_list_filterMap (primrec_treeNbrs.comp hT hs) hfm
  exact (Primrec.option_casesOn (Primrec.list_getElem?.comp hlist (Primrec.const 0))
    (Primrec.const ([] : List ℕ)) Primrec.snd.to₂).of_eq fun p => by
    simp only [pickForkRayB_def]
    rw [List.getD_eq_getElem?_getD]
    have hopt : ∀ o : Option (List ℕ), Option.casesOn o ([] : List ℕ) (fun b => b) = o.getD [] :=
      fun o => by cases o <;> rfl
    exact hopt _

private theorem primrec_list_getD_nat {α : Type*} [Primcodable α]
    {fl : α → List ℕ} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) :
    Primrec (fun a => (fl a).getD (fi a) 0) :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi)
    (Primrec.const 0) Primrec.snd.to₂).of_eq fun a => by
    rw [List.getD_eq_getElem?_getD]; cases (fl a)[fi a]? <;> rfl

private theorem primrec_list_getD_list {α : Type*} [Primcodable α]
    {fl : α → List (List ℕ)} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) :
    Primrec (fun a => (fl a).getD (fi a) []) :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi)
    (Primrec.const ([] : List ℕ)) Primrec.snd.to₂).of_eq fun a => by
    rw [List.getD_eq_getElem?_getD]; cases (fl a)[fi a]? <;> rfl

private theorem primrec_forkCoreMap :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (List ℕ × (List (List ℕ) × List (List ℕ))) =>
      forkCoreMap p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := ((ℕ × ℕ) × ℕ) × (List ℕ × (List (List ℕ) × List (List ℕ)))
  have pk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pa : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pb : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have psrc : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have prA : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have prB : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) pk
  have hN := Primrec.nat_mul.comp h2k h2k
  let Q := P × ℕ
  have qk : Primrec (fun q : Q => q.1.1.1.1) := pk.comp Primrec.fst
  have qa : Primrec (fun q : Q => q.1.1.1.2) := pa.comp Primrec.fst
  have qb : Primrec (fun q : Q => q.1.1.2) := pb.comp Primrec.fst
  have qsrc : Primrec (fun q : Q => q.1.2.1) := psrc.comp Primrec.fst
  have qrA : Primrec (fun q : Q => q.1.2.2.1) := prA.comp Primrec.fst
  have qrB : Primrec (fun q : Q => q.1.2.2.2) := prB.comp Primrec.fst
  have qv : Primrec (fun q : Q => q.2) := Primrec.snd
  have q2v := Primrec.nat_mul.comp (Primrec.const 2) qv
  have q2v1 := Primrec.succ.comp q2v
  have qs1 := primrec_list_getD_nat qsrc q2v
  have qs2 := primrec_list_getD_nat qsrc q2v1
  have qrA1 := primrec_list_getD_list qrA q2v
  have qrB1 := primrec_list_getD_list qrB q2v
  have qrA2 := primrec_list_getD_list qrA q2v1
  have qrB2 := primrec_list_getD_list qrB q2v1
  have hp0 := Primrec.list_cons.comp (qs1.pair (primrec_forkV1.comp qv))
    (Primrec.const ([] : List (ℕ × ℕ)))
  have hp1 := Primrec.list_map (Primrec.list_range.comp qa)
    ((primrec_list_getD_nat (qrA1.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).pair
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (qa.comp Primrec.fst))
        (primrec_forkSInt.comp (((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd))))
        (primrec_forkMid.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          (qb.comp Primrec.fst)).pair ((Primrec.const 0).pair (qv.comp Primrec.fst)))))).to₂
  have hp2 := Primrec.list_map (Primrec.list_range.comp qb)
    ((primrec_list_getD_nat (qrB1.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).pair
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (qb.comp Primrec.fst))
        (primrec_forkMInt.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          (qb.comp Primrec.fst)).pair ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd))))
        (primrec_forkMid.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          (qb.comp Primrec.fst)).pair ((Primrec.const 1).pair (qv.comp Primrec.fst)))))).to₂
  have hp3 := Primrec.list_cons.comp (qs2.pair (primrec_forkV2.comp qv))
    (Primrec.const ([] : List (ℕ × ℕ)))
  have hp4 := Primrec.list_map (Primrec.list_range.comp qa)
    ((primrec_list_getD_nat (qrA2.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).pair
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (qa.comp Primrec.fst))
        (primrec_forkBInt.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          (qb.comp Primrec.fst)).pair ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd))))
        (primrec_forkV1.comp (qv.comp Primrec.fst)))).to₂
  have hp5 := Primrec.list_map (Primrec.list_range.comp qb)
    ((primrec_list_getD_nat (qrB2.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).pair
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (qb.comp Primrec.fst))
        (primrec_forkLInt.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          (qb.comp Primrec.fst)).pair ((qv.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd))))
        (primrec_forkMid.comp ((((qk.comp Primrec.fst).pair (qa.comp Primrec.fst)).pair
          (qb.comp Primrec.fst)).pair ((Primrec.const 2).pair (qv.comp Primrec.fst)))))).to₂
  have hbody := Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.list_append.comp hp0 hp1) hp2) hp3) hp4) hp5
  exact (Primrec.list_flatMap (Primrec.list_range.comp hN) hbody.to₂).of_eq fun p => rfl

private theorem primrec_list_take {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (l : List α) => l.take n) := by
  have hstep : Primrec₂ (fun (p : ℕ × List α) (q : (ℕ × List α) × α) =>
      if q.1.1 < p.1 then (q.1.1 + 1, q.2 :: q.1.2) else q.1) :=
    (Primrec.ite
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst))
      ((Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.snd)).to₂
  have hfold := Primrec.list_foldl Primrec.snd
    (Primrec.const ((0 : ℕ), ([] : List α))) hstep
  exact (Primrec.list_reverse.comp (Primrec.snd.comp hfold)).to₂.of_eq fun n l => by
    suffices ∀ (i : ℕ) (acc : List α) (xs : List α),
        (xs.foldl (fun (st : ℕ × List α) (x : α) =>
          if st.1 < n then (st.1 + 1, x :: st.2) else st) (i, acc)).2.reverse =
          acc.reverse ++ xs.take (n - i) by
      simpa using this 0 [] l
    intro i acc xs
    induction xs generalizing i acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      split_ifs with hlt
      · rw [ih (i + 1) (x :: acc)]
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      · have hsub : n - i = 0 := by omega
        simp [ih i acc, hsub]

private theorem primrec_tryCaseForkAB :
    Primrec (fun p : (ℕ × Graph) × (ℕ × ℕ) => tryCaseForkAB p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × Graph) × (ℕ × ℕ)
  have pk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have pT : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have pa : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have pb : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) pk
  have hN := Primrec.nat_mul.comp h2k h2k
  have h2N := Primrec.nat_mul.comp (Primrec.const 2) hN
  have hcands := primrec_list_filter (primrec_graphVerts.comp pT)
    (primrec_isABForkBool.comp
      (((pT.comp Primrec.fst).pair ((pa.comp Primrec.fst).pair (pb.comp Primrec.fst))).pair
        Primrec.snd)).to₂
  have hsorted := primrec_sortDescBy_degl.comp (pT.pair hcands)
  have hsrc := primrec_list_take.comp h2N hsorted
  have hrA := Primrec.list_map hsrc
    (primrec_pickForkRayA.comp (((pT.comp Primrec.fst).pair (pa.comp Primrec.fst)).pair
      Primrec.snd)).to₂
  have hrB := Primrec.list_map hsrc
    (primrec_pickForkRayB.comp ((((pT.comp Primrec.fst).pair (pa.comp Primrec.fst)).pair
      (pb.comp Primrec.fst)).pair Primrec.snd)).to₂
  have hcert := primrec_forkQCert.comp ((pk.pair pa).pair pb)
  have hcmap := primrec_forkCoreMap.comp (((pk.pair pa).pair pb).pair (hsrc.pair (hrA.pair hrB)))
  exact (Primrec.ite (Primrec.nat_le.comp h2N (Primrec.list_length.comp hsorted))
    (Primrec.option_some.comp (hcert.pair hcmap))
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun p => rfl

public theorem primrec_findCaseFork : Primrec₂ findCaseFork := by
  let P := ℕ × Graph
  have pk : Primrec (fun p : P => p.1) := Primrec.fst
  have pT : Primrec (fun p : P => p.2) := Primrec.snd
  have pn := Primrec.list_length.comp (primrec_graphVerts.comp pT)
  let Q := P × ℕ
  have hinner : Primrec₂ (fun (q : Q) (d0 : ℕ) =>
      tryCaseForkAB q.1.1 q.1.2 (q.2 + 1) (q.2 + 1 + d0)) :=
    (primrec_tryCaseForkAB.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.succ.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
            Primrec.snd)))).to₂
  have houter : Primrec₂ (fun (p : P) (a0 : ℕ) =>
      (List.range ((graphVerts p.2).length - a0)).findSome? fun d0 =>
        tryCaseForkAB p.1 p.2 (a0 + 1) (a0 + 1 + d0)) :=
    (primrec_list_findSome?
      (Primrec.list_range.comp (Primrec.nat_sub.comp (pn.comp Primrec.fst) Primrec.snd))
      hinner).to₂
  exact (Primrec.ite (Primrec.nat_lt.comp pk (Primrec.const 2))
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))
    (primrec_list_findSome? (Primrec.list_range.comp pn) houter)).to₂.of_eq fun k T => rfl

public theorem computable_findCaseFork : Computable₂ findCaseFork :=
  primrec_findCaseFork.to_comp

end Papers.arxiv_2301_01696
