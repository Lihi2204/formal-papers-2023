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

public import Papers.arxiv_2301_01696.TreeCaseHDef

import Mathlib.Computability.Primrec.List

/-!
# Section 4.1 Part 2 (`TreeCaseH`): Primitive Recursiveness of `findCaseH`

Proves `Primrec` / `Computable` for `caseHQCert`, `caseHCoreMap`, `tryJuncWindow`, and
`findCaseH` defined in `TreeCaseHDef`.
-/

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

public theorem primrec_hexWallHamVert : Primrec₂ hexWallHamVert := by
  let P := ℕ × ℕ
  have pk : Primrec (fun p : P => p.1) := Primrec.fst
  have pt : Primrec (fun p : P => p.2) := Primrec.snd
  have pm : Primrec (fun p : P => 2 * p.1) := Primrec.nat_mul.comp (Primrec.const 2) pk
  have hdiv : Primrec (fun p : P => p.2 / (2 * p.1)) := Primrec.nat_div.comp pt pm
  have hmod : Primrec (fun p : P => p.2 % (2 * p.1)) := Primrec.nat_mod.comp pt pm
  have heven : PrimrecPred (fun p : P => p.2 / (2 * p.1) % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp hdiv (Primrec.const 2)) (Primrec.const 0)
  have h1 : Primrec (fun p : P => p.2 / (2 * p.1) * (2 * p.1) + p.2 % (2 * p.1)) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hdiv pm) hmod
  have h2 : Primrec (fun p : P =>
      p.2 / (2 * p.1) * (2 * p.1) + (2 * p.1 - 1 - p.2 % (2 * p.1))) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hdiv pm)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp pm (Primrec.const 1)) hmod)
  exact (Primrec.ite heven h1 h2).to₂

public theorem primrec_chordNbr : Primrec₂ chordNbr := by
  let P := ℕ × ℕ
  have pk : Primrec (fun p : P => p.1) := Primrec.fst
  have pj : Primrec (fun p : P => p.2) := Primrec.snd
  have pm : Primrec (fun p : P => 2 * p.1) := Primrec.nat_mul.comp (Primrec.const 2) pk
  have pN : Primrec (fun p : P => 2 * p.1 * (2 * p.1)) := Primrec.nat_mul.comp pm pm
  have pu : Primrec (fun p : P => hexWallHamVert p.1 p.2) := primrec_hexWallHamVert.comp pk pj
  have hprev : Primrec (fun p : P =>
      hexWallHamVert p.1 ((p.2 + 2 * p.1 * (2 * p.1) - 1) % (2 * p.1 * (2 * p.1)))) :=
    primrec_hexWallHamVert.comp pk
      (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp (Primrec.nat_add.comp pj pN) (Primrec.const 1)) pN)
  have hnext : Primrec (fun p : P =>
      hexWallHamVert p.1 ((p.2 + 1) % (2 * p.1 * (2 * p.1)))) :=
    primrec_hexWallHamVert.comp pk (Primrec.nat_mod.comp (Primrec.succ.comp pj) pN)
  have pdiv : Primrec (fun p : P => hexWallHamVert p.1 p.2 / (2 * p.1)) :=
    Primrec.nat_div.comp pu pm
  have pmod : Primrec (fun p : P => hexWallHamVert p.1 p.2 % (2 * p.1)) :=
    Primrec.nat_mod.comp pu pm
  have hHplus : Primrec (fun p : P =>
      hexWallHamVert p.1 p.2 / (2 * p.1) * (2 * p.1) +
        (hexWallHamVert p.1 p.2 % (2 * p.1) + 1) % (2 * p.1)) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp pdiv pm)
      (Primrec.nat_mod.comp (Primrec.succ.comp pmod) pm)
  have hHminus : Primrec (fun p : P =>
      hexWallHamVert p.1 p.2 / (2 * p.1) * (2 * p.1) +
        (hexWallHamVert p.1 p.2 % (2 * p.1) + 2 * p.1 - 1) % (2 * p.1)) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp pdiv pm)
      (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp (Primrec.nat_add.comp pmod pm) (Primrec.const 1)) pm)
  have hVplus : Primrec (fun p : P =>
      (hexWallHamVert p.1 p.2 / (2 * p.1) + 1) % (2 * p.1) * (2 * p.1) +
        hexWallHamVert p.1 p.2 % (2 * p.1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mod.comp (Primrec.succ.comp pdiv) pm) pm) pmod
  have hVminus : Primrec (fun p : P =>
      (hexWallHamVert p.1 p.2 / (2 * p.1) + 2 * p.1 - 1) % (2 * p.1) * (2 * p.1) +
        hexWallHamVert p.1 p.2 % (2 * p.1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_sub.comp (Primrec.nat_add.comp pdiv pm) (Primrec.const 1)) pm) pm) pmod
  have hn0 : Primrec (fun p : P => hexWallNbr p.1 (hexWallHamVert p.1 p.2) 0) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp pmod (Primrec.const 2)) (Primrec.const 0))
      hHplus hHminus).of_eq fun _ => rfl
  have hn1 : Primrec (fun p : P => hexWallNbr p.1 (hexWallHamVert p.1 p.2) 1) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp pmod (Primrec.const 2)) (Primrec.const 1))
      hHplus hHminus).of_eq fun _ => rfl
  have hn2 : Primrec (fun p : P => hexWallNbr p.1 (hexWallHamVert p.1 p.2) 2) :=
    (Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.nat_add.comp pdiv pmod) (Primrec.const 2))
        (Primrec.const 1))
      hVplus hVminus).of_eq fun _ => rfl
  have hc0 : PrimrecPred (fun p : P =>
      hexWallNbr p.1 (hexWallHamVert p.1 p.2) 0 ≠
        hexWallHamVert p.1 ((p.2 + 2 * p.1 * (2 * p.1) - 1) % (2 * p.1 * (2 * p.1))) ∧
      hexWallNbr p.1 (hexWallHamVert p.1 p.2) 0 ≠
        hexWallHamVert p.1 ((p.2 + 1) % (2 * p.1 * (2 * p.1)))) :=
    (Primrec.eq.comp hn0 hprev).not.and (Primrec.eq.comp hn0 hnext).not
  have hc1 : PrimrecPred (fun p : P =>
      hexWallNbr p.1 (hexWallHamVert p.1 p.2) 1 ≠
        hexWallHamVert p.1 ((p.2 + 2 * p.1 * (2 * p.1) - 1) % (2 * p.1 * (2 * p.1))) ∧
      hexWallNbr p.1 (hexWallHamVert p.1 p.2) 1 ≠
        hexWallHamVert p.1 ((p.2 + 1) % (2 * p.1 * (2 * p.1)))) :=
    (Primrec.eq.comp hn1 hprev).not.and (Primrec.eq.comp hn1 hnext).not
  exact (Primrec.ite hc0 hn0 (Primrec.ite hc1 hn1 hn2)).to₂

public theorem primrec_chordPartner : Primrec₂ chordPartner :=
  (primrec_hexWallHamVert.comp Primrec.fst (primrec_chordNbr.comp Primrec.fst Primrec.snd)).to₂

private theorem primrec_nat_getD0 {α : Type*} [Primcodable α] {fl : α → List ℕ} {fi : α → ℕ}
    (hl : Primrec fl) (hi : Primrec fi) : Primrec (fun a => (fl a).getD (fi a) 0) :=
  (Primrec.option_casesOn (o := fun a => (fl a)[fi a]?)
    (Primrec.list_getElem?.comp hl hi) (Primrec.const 0) Primrec.snd.to₂).of_eq fun a => by
    simp only [List.getD_eq_getElem?_getD]
    cases (fl a)[fi a]? <;> rfl

public theorem primrec_caseHCoreLen : Primrec₂ caseHCoreLen := by
  let P := ℕ × List ℕ
  have pk : Primrec (fun p : P => p.1) := Primrec.fst
  have pj : Primrec (fun p : P => p.2) := Primrec.snd
  have pN1 : Primrec (fun p : P => 2 * p.1 * (2 * p.1) - 1) :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) pk)
        (Primrec.nat_mul.comp (Primrec.const 2) pk)) (Primrec.const 1)
  exact (Primrec.nat_sub.comp (primrec_nat_getD0 pj pN1)
    (primrec_nat_getD0 pj (Primrec.const 0))).to₂

public theorem primrec_caseHJPos : Primrec₂ caseHJPos :=
  (Primrec.nat_sub.comp (primrec_nat_getD0 Primrec.fst Primrec.snd)
    (primrec_nat_getD0 Primrec.fst (Primrec.const 0))).to₂

public theorem primrec_caseHRayVert :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => caseHRayVert p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × ℕ) × (ℕ × ℕ)
  have hL : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.succ.comp hL)
      (Primrec.nat_mul.comp hr (Primrec.nat_sub.comp hd (Primrec.const 1))))
    (Primrec.nat_sub.comp ht (Primrec.const 1))

public theorem primrec_caseHMidVert :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => caseHMidVert p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hd : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hN : Primrec (fun p : P => 2 * p.1.1 * (2 * p.1.1)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)
      (Primrec.nat_mul.comp (Primrec.const 2) hk)
  have hcp := primrec_chordPartner.comp hk hr
  have hmin : Primrec (fun p : P => min p.2.2 (chordPartner p.1.1 p.2.2)) :=
    (Primrec.ite (Primrec.nat_le.comp hr hcp) hr hcp).of_eq fun p => by
      simp [min_def]
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.succ.comp hL)
      (Primrec.nat_mul.comp hN (Primrec.nat_sub.comp hd (Primrec.const 1))))
    hmin

public theorem primrec_caseHRayImg :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      caseHRayImg p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  let P := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hL : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hlt : PrimrecPred (fun p : P => p.2.2 + 1 < p.1.2) :=
    Primrec.nat_lt.comp (Primrec.succ.comp hs) hd
  have h1 := primrec_caseHRayVert.comp ((hL.pair hd).pair (hr.pair (Primrec.succ.comp hs)))
  have h2 := primrec_caseHMidVert.comp ((hk.pair hL).pair (hd.pair hr))
  exact Primrec.ite hlt h1 h2

private def caseHQRayEBody (q : ((ℕ × ℕ) × List ℕ) × ℕ) : List (ℕ × ℕ) :=
  let k := q.1.1.1
  let d := q.1.1.2
  let juncs := q.1.2
  let r := q.2
  let L := caseHCoreLen k juncs
  if d ≤ 1 then [(caseHJPos juncs r, caseHMidVert k L d r)]
  else
    [(caseHJPos juncs r, caseHRayVert L d r 1)] ++
    ((List.range (d - 2)).map fun s =>
      (caseHRayVert L d r (s + 1), caseHRayVert L d r (s + 2))) ++
    [(caseHRayVert L d r (d - 1), caseHMidVert k L d r)]

private theorem primrec_caseHQRayEBody : Primrec caseHQRayEBody := by
  let Q := ((ℕ × ℕ) × List ℕ) × ℕ
  have qk : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qd : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qj : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have qr : Primrec (fun q : Q => q.2) := Primrec.snd
  have qL := primrec_caseHCoreLen.comp qk qj
  have hjp := primrec_caseHJPos.comp qj qr
  have hmid := primrec_caseHMidVert.comp ((qk.pair qL).pair (qd.pair qr))
  have hbr1 := Primrec.list_cons.comp (hjp.pair hmid) (Primrec.const ([] : List (ℕ × ℕ)))
  have hr1 := primrec_caseHRayVert.comp ((qL.pair qd).pair (qr.pair (Primrec.const 1)))
  have hpart1 := Primrec.list_cons.comp (hjp.pair hr1) (Primrec.const ([] : List (ℕ × ℕ)))
  have hpart2 := Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp qd (Primrec.const 2)))
    ((primrec_caseHRayVert.comp
        (((qL.comp Primrec.fst).pair (qd.comp Primrec.fst)).pair
          ((qr.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).pair
     (primrec_caseHRayVert.comp
        (((qL.comp Primrec.fst).pair (qd.comp Primrec.fst)).pair
          ((qr.comp Primrec.fst).pair
            (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))))).to₂
  have hrd1 := primrec_caseHRayVert.comp
    ((qL.pair qd).pair (qr.pair (Primrec.nat_sub.comp qd (Primrec.const 1))))
  have hpart3 := Primrec.list_cons.comp (hrd1.pair hmid) (Primrec.const ([] : List (ℕ × ℕ)))
  exact Primrec.ite (Primrec.nat_le.comp qd (Primrec.const 1)) hbr1
    (Primrec.list_append.comp (Primrec.list_append.comp hpart1 hpart2) hpart3)

public theorem primrec_caseHQ :
    Primrec (fun p : (ℕ × ℕ) × List ℕ => caseHQ p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × List ℕ
  have pk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have pd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have pj : Primrec (fun p : P => p.2) := Primrec.snd
  have pN : Primrec (fun p : P => 2 * p.1.1 * (2 * p.1.1)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) pk)
      (Primrec.nat_mul.comp (Primrec.const 2) pk)
  have pL : Primrec (fun p : P => caseHCoreLen p.1.1 p.2) := primrec_caseHCoreLen.comp pk pj
  have hspineV := Primrec.list_range.comp (Primrec.succ.comp pL)
  have hrayV := Primrec.list_flatMap (Primrec.list_range.comp pN)
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (pd.comp Primrec.fst) (Primrec.const 1)))
      (primrec_caseHRayVert.comp
        (((pL.comp (Primrec.fst.comp Primrec.fst)).pair
            (pd.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.snd.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂).to₂
  have hmidV := primrec_list_filterMap (Primrec.list_range.comp pN)
    (Primrec.ite
      (Primrec.nat_lt.comp Primrec.snd
        (primrec_chordPartner.comp (pk.comp Primrec.fst) Primrec.snd))
      (Primrec.option_some.comp (primrec_caseHMidVert.comp
        (((pk.comp Primrec.fst).pair (pL.comp Primrec.fst)).pair
          ((pd.comp Primrec.fst).pair Primrec.snd))))
      (Primrec.const (none : Option ℕ))).to₂
  have hspineE := Primrec.list_map (Primrec.list_range.comp pL)
    (Primrec.snd.pair (Primrec.succ.comp Primrec.snd)).to₂
  have hrayE := Primrec.list_flatMap (Primrec.list_range.comp pN) primrec_caseHQRayEBody.to₂
  have hV := Primrec.list_append.comp (Primrec.list_append.comp hspineV hrayV) hmidV
  have hE := Primrec.list_append.comp hspineE hrayE
  exact (primrec_graph_mk.comp hV hE).of_eq fun _ => rfl

public theorem primrec_caseHVertBag :
    Primrec (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => caseHVertBag p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((ℕ × ℕ) × List ℕ) × ℕ
  have pk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pd : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have pr : Primrec (fun p : P => p.2) := Primrec.snd
  have pL := primrec_caseHCoreLen.comp pk pj
  have pp0 := primrec_caseHJPos.comp pj pr
  have pp1 := primrec_caseHJPos.comp pj (Primrec.succ.comp pr)
  have hseg := Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp pp1 pp0))
    (Primrec.nat_add.comp (pp0.comp Primrec.fst) Primrec.snd).to₂
  have hray := Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp pd (Primrec.const 1)))
    (primrec_caseHRayVert.comp
      (((pL.comp Primrec.fst).pair (pd.comp Primrec.fst)).pair
        ((pr.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂
  have hmid := Primrec.ite (Primrec.nat_lt.comp pr (primrec_chordPartner.comp pk pr))
    (Primrec.list_cons.comp (primrec_caseHMidVert.comp ((pk.pair pL).pair (pd.pair pr)))
      (Primrec.const ([] : List ℕ)))
    (Primrec.const ([] : List ℕ))
  exact Primrec.list_append.comp (Primrec.list_append.comp hseg hray) hmid

private def caseHQCertCellInner (r : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) : List (ℕ × (ℕ × ℕ)) :=
  let k := r.1.1.1.1
  let d := r.1.1.1.2
  let juncs := r.1.1.2
  let a := r.1.2
  let b := r.2
  let m := 2 * k
  let r0 := hexWallHamVert k (a * m + 2 * b)
  let r1 := hexWallHamVert k (a * m + (2 * b + 1))
  ((caseHVertBag k d juncs r0).map fun x => (x, (a, b))) ++
  ((caseHVertBag k d juncs r1).map fun x => (x, (a, b)))

private theorem primrec_caseHQCertCellInner : Primrec caseHQCertCellInner := by
  let R := (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ
  have rp : Primrec (fun r : R => r.1.1) := Primrec.fst.comp Primrec.fst
  have rk : Primrec (fun r : R => r.1.1.1.1) := (Primrec.fst.comp Primrec.fst).comp rp
  have ra : Primrec (fun r : R => r.1.2) := Primrec.snd.comp Primrec.fst
  have rb : Primrec (fun r : R => r.2) := Primrec.snd
  have rm := Primrec.nat_mul.comp (Primrec.const 2) rk
  have hr0 := primrec_hexWallHamVert.comp rk
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ra rm)
      (Primrec.nat_mul.comp (Primrec.const 2) rb))
  have hr1 := primrec_hexWallHamVert.comp rk
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ra rm)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) rb)))
  have hb0 := Primrec.list_map (primrec_caseHVertBag.comp (rp.pair hr0))
    (Primrec.snd.pair ((ra.comp Primrec.fst).pair (rb.comp Primrec.fst))).to₂
  have hb1 := Primrec.list_map (primrec_caseHVertBag.comp (rp.pair hr1))
    (Primrec.snd.pair ((ra.comp Primrec.fst).pair (rb.comp Primrec.fst))).to₂
  exact Primrec.list_append.comp hb0 hb1

public theorem primrec_caseHQCert :
    Primrec (fun p : (ℕ × ℕ) × List ℕ => caseHQCert p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × List ℕ
  have pk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hcell : Primrec (fun p : P => (caseHQCert p.1.1 p.1.2 p.2).cell) :=
    (Primrec.list_flatMap (Primrec.list_range.comp pk)
      (Primrec.list_flatMap (Primrec.list_range.comp (pk.comp Primrec.fst))
        primrec_caseHQCertCellInner.to₂).to₂).of_eq fun p => rfl
  exact primrec_gridMinorCert_mk primrec_caseHQ pk hcell

private def caseHCoreRayBody
    (q : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List (List ℕ)) × ℕ) : List (ℕ × ℕ) :=
  let k := q.1.1.1.1
  let d := q.1.1.1.2
  let juncs := q.1.1.2.2
  let rays := q.1.2
  let r := q.2
  let L := caseHCoreLen k juncs
  let ray := rays.getD r []
  (List.range d).map fun s => (ray.getD (s + 1) 0, caseHRayImg k L d r s)

private theorem primrec_caseHCoreRayBody : Primrec caseHCoreRayBody := by
  let P := ((ℕ × ℕ) × (List ℕ × List ℕ)) × List (List ℕ)
  let Q := P × ℕ
  have qp : Primrec (fun q : Q => q.1) := Primrec.fst
  have qk : Primrec (fun q : Q => q.1.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).comp qp
  have qd : Primrec (fun q : Q => q.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).comp qp
  have qjuncs : Primrec (fun q : Q => q.1.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).comp qp
  have qrays : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp qp
  have qr : Primrec (fun q : Q => q.2) := Primrec.snd
  have qL := primrec_caseHCoreLen.comp qk qjuncs
  have qray : Primrec (fun q : Q => q.1.2.getD q.2 []) :=
    (Primrec.option_casesOn (o := fun q : Q => q.1.2[q.2]?)
      (Primrec.list_getElem?.comp qrays qr)
      (Primrec.const ([] : List ℕ)) Primrec.snd.to₂).of_eq fun q => by
      simp only [List.getD_eq_getElem?_getD]; cases q.1.2[q.2]? <;> rfl
  exact Primrec.list_map (Primrec.list_range.comp qd)
    ((primrec_nat_getD0 (qray.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).pair
      (primrec_caseHRayImg.comp
        ((((qk.comp Primrec.fst).pair (qL.comp Primrec.fst)).pair (qd.comp Primrec.fst)).pair
          ((qr.comp Primrec.fst).pair Primrec.snd)))).to₂

public theorem primrec_caseHCoreMap :
    Primrec (fun p : ((ℕ × ℕ) × (List ℕ × List ℕ)) × List (List ℕ) =>
      caseHCoreMap p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let P := ((ℕ × ℕ) × (List ℕ × List ℕ)) × List (List ℕ)
  have pk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ppath : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pjuncs : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have pN : Primrec (fun p : P => 2 * p.1.1.1 * (2 * p.1.1.1)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) pk)
      (Primrec.nat_mul.comp (Primrec.const 2) pk)
  have pL := primrec_caseHCoreLen.comp pk pjuncs
  have pi0 := primrec_nat_getD0 pjuncs (Primrec.const 0)
  have hspine := Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp pL))
    ((primrec_nat_getD0 (ppath.comp Primrec.fst)
      (Primrec.nat_add.comp (pi0.comp Primrec.fst) Primrec.snd)).pair Primrec.snd).to₂
  have hray := Primrec.list_flatMap (Primrec.list_range.comp pN) primrec_caseHCoreRayBody.to₂
  exact (Primrec.list_append.comp hspine hray).of_eq fun p => rfl

private def optLenEq (p : ℕ × Option (List ℕ)) : Option (List ℕ) :=
  match p.2 with
  | some r => if r.length = p.1 + 1 then some r else none
  | none => none

private theorem primrec_optLenEq : Primrec optLenEq :=
  (Primrec.option_casesOn (o := fun p : ℕ × Option (List ℕ) => p.2)
    Primrec.snd (Primrec.const (none : Option (List ℕ)))
    (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.const (none : Option (List ℕ)))).to₂).of_eq fun p => by
    unfold optLenEq; cases p.2 <;> rfl

public theorem primrec_offPathRayLen :
    Primrec (fun p : (Graph × ℕ) × (List ℕ × ℕ) =>
      offPathRayLen p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (Graph × ℕ) × (List ℕ × ℕ)
  have pT : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have pd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have ppath : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have pidx : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have px := primrec_nat_getD0 ppath pidx
  have hxP := primrec_nat_getD0 ppath (Primrec.nat_sub.comp pidx (Primrec.const 1))
  have hxN := primrec_nat_getD0 ppath (Primrec.nat_add.comp pidx (Primrec.const 1))
  let Q := P × ℕ
  have qT : Primrec (fun q : Q => q.1.1.1) := pT.comp Primrec.fst
  have qd : Primrec (fun q : Q => q.1.1.2) := pd.comp Primrec.fst
  have qx : Primrec (fun q : Q => q.1.2.1.getD q.1.2.2 0) := px.comp Primrec.fst
  have qw : Primrec (fun q : Q => q.2) := Primrec.snd
  have hcond : PrimrecPred (fun q : Q =>
      q.2 ≠ q.1.2.1.getD (q.1.2.2 - 1) 0 ∧ q.2 ≠ q.1.2.1.getD (q.1.2.2 + 1) 0) :=
    (Primrec.eq.comp qw (hxP.comp Primrec.fst)).not.and
      (Primrec.eq.comp qw (hxN.comp Primrec.fst)).not
  have hray := primrec_rayEndLen.comp (qT.pair (qx.pair qw))
  have hmatch := primrec_optLenEq.comp (qd.pair hray)
  exact (primrec_list_findSome? (primrec_treeNbrs.comp pT px)
    (Primrec.ite hcond hmatch (Primrec.const (none : Option (List ℕ)))).to₂).of_eq fun p => by
    simp only [offPathRayLen_def]
    congr 1

private theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool}
    (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec (fun a => (fl a).all (fp a)) := by
  have hf := primrec_list_filter hl (primrec_bool_not.comp (hp.comp Primrec.fst Primrec.snd)).to₂
  have hpred : Primrec (fun a =>
      decide (((fl a).filter (fun b => !(fp a b))).length = 0)) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hf) (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)).of_eq fun a => by
      by_cases h : ((fl a).filter (fun b => !(fp a b))).length = 0
      · simp only [h, ↓reduceIte, decide_true]
      · simp only [h, ↓reduceIte, decide_false]
  exact hpred.of_eq fun a => by
    induction fl a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.all_cons, List.filter_cons]
      cases h : fp a x
      · simp
      · simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and] using ih

private theorem primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool}
    (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec (fun a => (fl a).find? (fp a)) :=
  (primrec_list_findSome? hl
    (Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst Primrec.snd) (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.const (none : Option β))).to₂).of_eq fun a => by
    induction fl a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.find?_cons, List.findSome?_cons]
      cases fp a x <;> simp [ih]

private def optLenLe (p : ℕ × Option (List ℕ)) : Bool :=
  match p.2 with
  | some r => decide (r.length ≤ p.1 + 1)
  | none => false

private theorem primrec_optLenLe : Primrec optLenLe := by
  have hle : Primrec (fun s : (ℕ × Option (List ℕ)) × List ℕ => decide (s.2.length ≤ s.1.1 + 1)) :=
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)))
      (Primrec.const true) (Primrec.const false)).of_eq fun s => by
        by_cases h : s.2.length ≤ s.1.1 + 1
        · simp only [h, ↓reduceIte, decide_true]
        · simp only [h, ↓reduceIte, decide_false]
  exact (Primrec.option_casesOn (o := fun p : ℕ × Option (List ℕ) => p.2)
    Primrec.snd (Primrec.const false) hle.to₂).of_eq fun p => by
    unfold optLenLe; cases p.2 <;> rfl

private def halNbrCheck (r : (((Graph × ℕ) × List ℕ) × ℕ) × ℕ) : Bool :=
  let T := r.1.1.1.1
  let d := r.1.1.1.2
  let path := r.1.1.2
  let idx := r.1.2
  let w := r.2
  let x := path.getD idx 0
  let xPrev := path.getD (idx - 1) 0
  let xNext := path.getD (idx + 1) 0
  decide (w = xPrev ∨ w = xNext) ||
    match rayEndLen T x w with
    | some p => decide (p.length ≤ d + 1)
    | none => false

private theorem primrec_halNbrCheck : Primrec halNbrCheck := by
  let Q := ((Graph × ℕ) × List ℕ) × ℕ
  let R := Q × ℕ
  have qT : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qd : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qpath : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have qidx : Primrec (fun q : Q => q.2) := Primrec.snd
  have qx := primrec_nat_getD0 qpath qidx
  have qxP := primrec_nat_getD0 qpath (Primrec.nat_sub.comp qidx (Primrec.const 1))
  have qxN := primrec_nat_getD0 qpath (Primrec.nat_add.comp qidx (Primrec.const 1))
  have hpn : Primrec (fun r : R =>
      decide (r.2 = r.1.1.2.getD (r.1.2 - 1) 0 ∨ r.2 = r.1.1.2.getD (r.1.2 + 1) 0)) :=
    (Primrec.ite
      ((Primrec.eq.comp Primrec.snd (qxP.comp Primrec.fst)).or
        (Primrec.eq.comp Primrec.snd (qxN.comp Primrec.fst)))
      (Primrec.const true) (Primrec.const false)).of_eq fun r => by
      by_cases h : r.2 = r.1.1.2.getD (r.1.2 - 1) 0 ∨
          r.2 = r.1.1.2.getD (r.1.2 + 1) 0
      · simp only [h, ↓reduceIte, decide_true]
      · simp only [h, ↓reduceIte, decide_false]
  have hray := primrec_rayEndLen.comp
    ((qT.comp Primrec.fst).pair ((qx.comp Primrec.fst).pair Primrec.snd))
  have hrm := primrec_optLenLe.comp ((qd.comp Primrec.fst).pair hray)
  exact (primrec_bool_or.comp hpn hrm).of_eq fun r => by
    unfold halNbrCheck
    dsimp only
    cases rayEndLen r.1.1.1.1 (r.1.1.2.getD r.1.2 0) r.2 with
    | none => simp [optLenLe]
    | some p => simp [optLenLe]

private def halIdxCheck (q : ((Graph × ℕ) × List ℕ) × ℕ) : Bool :=
  let T := q.1.1.1
  let path := q.1.2
  let idx := q.2
  if 0 < idx ∧ idx + 1 < path.length then
    let nbrs := treeNbrs T (path.getD idx 0)
    decide (nbrs.length = 2) || (decide (3 ≤ nbrs.length) && nbrs.all fun w => halNbrCheck (q, w))
  else true

private theorem primrec_halIdxCheck : Primrec halIdxCheck := by
  let Q := ((Graph × ℕ) × List ℕ) × ℕ
  have qT : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qpath : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have qidx : Primrec (fun q : Q => q.2) := Primrec.snd
  have qx := primrec_nat_getD0 qpath qidx
  have qnbrs := primrec_treeNbrs.comp qT qx
  have hdeg2 : Primrec (fun q : Q => decide ((treeNbrs q.1.1.1 (q.1.2.getD q.2 0)).length = 2)) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp qnbrs) (Primrec.const 2))
      (Primrec.const true) (Primrec.const false)).of_eq fun q => by
      by_cases h : (treeNbrs q.1.1.1 (q.1.2.getD q.2 0)).length = 2
      · simp only [h, ↓reduceIte, decide_true]
      · simp only [h, ↓reduceIte, decide_false]
  have hdeg3 : Primrec (fun q : Q =>
      decide (3 ≤ (treeNbrs q.1.1.1 (q.1.2.getD q.2 0)).length)) :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) (Primrec.list_length.comp qnbrs))
      (Primrec.const true) (Primrec.const false)).of_eq fun q => by
      by_cases h : 3 ≤ (treeNbrs q.1.1.1 (q.1.2.getD q.2 0)).length
      · simp only [h, ↓reduceIte, decide_true]
      · simp only [h, ↓reduceIte, decide_false]
  have hall_nbrs := primrec_list_all qnbrs primrec_halNbrCheck.to₂
  exact Primrec.ite
    ((Primrec.nat_lt.comp (Primrec.const 0) qidx).and
      (Primrec.nat_lt.comp (Primrec.succ.comp qidx) (Primrec.list_length.comp qpath)))
    (primrec_bool_or.comp hdeg2 (primrec_bool_and.comp hdeg3 hall_nbrs))
    (Primrec.const true)

public theorem primrec_isHalPathBool :
    Primrec (fun p : (Graph × ℕ) × List ℕ => isHalPathBool p.1.1 p.1.2 p.2) :=
  (primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    primrec_halIdxCheck.to₂).of_eq fun _ => rfl

private theorem primrec_option_isSome {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Primrec f) : Primrec (fun a => (f a).isSome) :=
  (Primrec.option_casesOn (o := f) hf (Primrec.const false) (Primrec.const true).to₂).of_eq
    fun a => by cases f a <;> rfl

private def greedyJuncsSome (b : ((Graph × ℕ) × (List ℕ × ℕ)) × List ℕ) : Option (List ℕ) :=
  let T := b.1.1.1
  let d := b.1.1.2
  let path := b.1.2.1
  let iEnd := b.1.2.2
  let js := b.2
  let prev := js.getD (js.length - 1) 0
  match (List.range iEnd).find? fun j =>
      decide (prev + 2 * d < j) && (offPathRayLen T d path j).isSome with
  | some j => some (js ++ [j])
  | none => none

private theorem primrec_greedyJuncsSome : Primrec greedyJuncsSome := by
  let B := ((Graph × ℕ) × (List ℕ × ℕ)) × List ℕ
  have bT : Primrec (fun b : B => b.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have bd : Primrec (fun b : B => b.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have bpath : Primrec (fun b : B => b.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have biE : Primrec (fun b : B => b.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have bjs : Primrec (fun b : B => b.2) := Primrec.snd
  have bprev := primrec_nat_getD0 bjs
    (Primrec.nat_sub.comp (Primrec.list_length.comp bjs) (Primrec.const 1))
  have hlt : Primrec (fun c : B × ℕ =>
      decide (c.1.2.getD (c.1.2.length - 1) 0 + 2 * c.1.1.1.2 < c.2)) :=
    (Primrec.ite
      (Primrec.nat_lt.comp
        (Primrec.nat_add.comp (bprev.comp Primrec.fst)
          (Primrec.nat_mul.comp (Primrec.const 2) (bd.comp Primrec.fst)))
        Primrec.snd)
      (Primrec.const true) (Primrec.const false)).of_eq fun c => by
      by_cases h : c.1.2.getD (c.1.2.length - 1) 0 + 2 * c.1.1.1.2 < c.2
      · simp only [h, ↓reduceIte, decide_true]
      · simp only [h, ↓reduceIte, decide_false]
  have hray := primrec_option_isSome
    (primrec_offPathRayLen.comp
      (((bT.comp Primrec.fst).pair (bd.comp Primrec.fst)).pair
        ((bpath.comp Primrec.fst).pair Primrec.snd)))
  have hfind := primrec_list_find? (Primrec.list_range.comp biE)
    (primrec_bool_and.comp hlt hray).to₂
  exact (Primrec.option_casesOn
    (o := fun b : B => (List.range b.1.2.2).find? fun j =>
      decide (b.2.getD (b.2.length - 1) 0 + 2 * b.1.1.2 < j) &&
        (offPathRayLen b.1.1.1 b.1.1.2 b.1.2.1 j).isSome)
    hfind (Primrec.const (none : Option (List ℕ)))
    (Primrec.option_some.comp (Primrec.list_append.comp (bjs.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))).to₂).of_eq fun b => by
    unfold greedyJuncsSome
    dsimp only
    cases (List.range b.1.2.2).find? fun j =>
        decide (b.2.getD (b.2.length - 1) 0 + 2 * b.1.1.2 < j) &&
          (offPathRayLen b.1.1.1 b.1.1.2 b.1.2.1 j).isSome <;> rfl

public theorem primrec_greedyJuncsStep :
    Primrec (fun p : ((Graph × ℕ) × (List ℕ × ℕ)) × Option (List ℕ) =>
      greedyJuncsStep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  (Primrec.option_casesOn (o := fun p : ((Graph × ℕ) × (List ℕ × ℕ)) × Option (List ℕ) => p.2)
    Primrec.snd (Primrec.const (none : Option (List ℕ)))
    (primrec_greedyJuncsSome.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq
    fun p => by
    cases p.2 with
    | none => rfl
    | some js => rfl

private def tryJuncBuild (q : (((ℕ × ℕ) × (Graph × List ℕ)) × (ℕ × ℕ)) × List ℕ) :
    Option (GridMinorCert × List (ℕ × ℕ)) :=
  let k := q.1.1.1.1
  let d := q.1.1.1.2
  let T := q.1.1.2.1
  let path := q.1.1.2.2
  let iEnd := q.1.2.2
  let js := q.2
  let last := js.getD (js.length - 1) 0
  if decide (last + 2 * d < iEnd) then
    let juncs := js ++ [iEnd]
    let rays := juncs.map fun j => (offPathRayLen T d path j).getD []
    some (caseHQCert k d juncs, caseHCoreMap k d path juncs rays)
  else none

private theorem primrec_tryJuncBuild : Primrec tryJuncBuild := by
  let Q := (((ℕ × ℕ) × (Graph × List ℕ)) × (ℕ × ℕ)) × List ℕ
  have qk : Primrec (fun q : Q => q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have qd : Primrec (fun q : Q => q.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have qT : Primrec (fun q : Q => q.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have qpath : Primrec (fun q : Q => q.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have qiE : Primrec (fun q : Q => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have qjs : Primrec (fun q : Q => q.2) := Primrec.snd
  have qlast := primrec_nat_getD0 qjs
    (Primrec.nat_sub.comp (Primrec.list_length.comp qjs) (Primrec.const 1))
  have qjuncs : Primrec (fun q : Q => q.2 ++ [q.1.2.2]) :=
    Primrec.list_append.comp qjs
      (Primrec.list_cons.comp qiE (Primrec.const ([] : List ℕ)))
  have qrayOf : Primrec₂ (fun (q : Q) (j : ℕ) =>
      (offPathRayLen q.1.1.2.1 q.1.1.1.2 q.1.1.2.2 j).getD []) :=
    (Primrec.option_casesOn
      (o := fun s : Q × ℕ => offPathRayLen s.1.1.1.2.1 s.1.1.1.1.2 s.1.1.1.2.2 s.2)
      (primrec_offPathRayLen.comp
        (((qT.comp Primrec.fst).pair (qd.comp Primrec.fst)).pair
          ((qpath.comp Primrec.fst).pair Primrec.snd)))
      (Primrec.const ([] : List ℕ)) Primrec.snd.to₂).to₂.of_eq fun q j => by
      cases offPathRayLen q.1.1.2.1 q.1.1.1.2 q.1.1.2.2 j <;> rfl
  have qrays := Primrec.list_map qjuncs qrayOf
  have hcert := primrec_caseHQCert.comp ((qk.pair qd).pair qjuncs)
  have hcmap := primrec_caseHCoreMap.comp (((qk.pair qd).pair (qpath.pair qjuncs)).pair qrays)
  exact (Primrec.ite
    (Primrec.nat_lt.comp
      (Primrec.nat_add.comp qlast (Primrec.nat_mul.comp (Primrec.const 2) qd)) qiE)
    (Primrec.option_some.comp (hcert.pair hcmap))
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun q => by
    unfold tryJuncBuild
    dsimp only
    by_cases h : q.2.getD (q.2.length - 1) 0 + 2 * q.1.1.1.2 < q.1.2.2
    · simp only [h, ↓reduceIte, decide_true]
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]

public theorem primrec_tryJuncWindow :
    Primrec (fun p : ((ℕ × ℕ) × (Graph × List ℕ)) × (ℕ × ℕ) =>
      tryJuncWindow p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let P := ((ℕ × ℕ) × (Graph × List ℕ)) × (ℕ × ℕ)
  have pk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pd : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pT : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ppath : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have piS : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have piE : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have pN2 : Primrec (fun p : P => 2 * p.1.1.1 * (2 * p.1.1.1) - 2) :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) pk)
        (Primrec.nat_mul.comp (Primrec.const 2) pk)) (Primrec.const 2)
  have hcond_b : Primrec (fun p : P =>
      decide (2 * p.1.1.2 < p.2.1 ∧ p.2.1 < p.2.2 ∧
        p.2.2 + 2 * p.1.1.2 + 1 < p.1.2.2.length) &&
        !(isForkBool p.1.2.1 (p.1.2.2.getD p.2.1 0)) &&
        !(isForkBool p.1.2.1 (p.1.2.2.getD p.2.2 0)) &&
        (offPathRayLen p.1.2.1 p.1.1.2 p.1.2.2 p.2.1).isSome &&
        (offPathRayLen p.1.2.1 p.1.1.2 p.1.2.2 p.2.2).isSome) := by
    have h1 : Primrec (fun p : P =>
        decide (2 * p.1.1.2 < p.2.1 ∧ p.2.1 < p.2.2 ∧
          p.2.2 + 2 * p.1.1.2 + 1 < p.1.2.2.length)) :=
      (Primrec.ite
        (((Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) pd) piS).and
          (Primrec.nat_lt.comp piS piE)).and
          (Primrec.nat_lt.comp
            (Primrec.nat_add.comp (Primrec.nat_add.comp piE
              (Primrec.nat_mul.comp (Primrec.const 2) pd)) (Primrec.const 1))
            (Primrec.list_length.comp ppath)))
        (Primrec.const true) (Primrec.const false)).of_eq fun p => by
        split_ifs with h'
        · exact (decide_eq_true ⟨h'.1.1, h'.1.2, h'.2⟩).symm
        · exact (decide_eq_false fun h => h' ⟨⟨h.1, h.2.1⟩, h.2.2⟩).symm
    have h2 := primrec_bool_not.comp
      (primrec_isForkBool.comp pT (primrec_nat_getD0 ppath piS))
    have h3 := primrec_bool_not.comp
      (primrec_isForkBool.comp pT (primrec_nat_getD0 ppath piE))
    have h4 := primrec_option_isSome
      (primrec_offPathRayLen.comp ((pT.pair pd).pair (ppath.pair piS)))
    have h5 := primrec_option_isSome
      (primrec_offPathRayLen.comp ((pT.pair pd).pair (ppath.pair piE)))
    exact primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp (primrec_bool_and.comp h1 h2) h3) h4) h5
  have hiter : Primrec (fun p : P =>
      (greedyJuncsStep p.1.2.1 p.1.1.2 p.1.2.2 p.2.2)^[2 * p.1.1.1 * (2 * p.1.1.1) - 2]
        (some [p.2.1])) := by
    have hinit : Primrec (fun p : P => some [p.2.1]) :=
      Primrec.option_some.comp (Primrec.list_cons.comp piS (Primrec.const ([] : List ℕ)))
    have hstep : Primrec₂ (fun (p : P) (q : Option (List ℕ) × ℕ) =>
        greedyJuncsStep p.1.2.1 p.1.1.2 p.1.2.2 p.2.2 q.1) :=
      (primrec_greedyJuncsStep.comp
        ((((pT.comp Primrec.fst).pair (pd.comp Primrec.fst)).pair
          ((ppath.comp Primrec.fst).pair (piE.comp Primrec.fst))).pair
         (Primrec.fst.comp Primrec.snd))).to₂
    exact (Primrec.list_foldl (Primrec.list_range.comp pN2) hinit hstep).of_eq fun p => by
      dsimp only
      generalize 2 * p.1.1.1 * (2 * p.1.1.1) - 2 = n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Function.iterate_succ_apply', ih]
  have hmatch := Primrec.option_casesOn
    (o := fun p : P =>
      (greedyJuncsStep p.1.2.1 p.1.1.2 p.1.2.2 p.2.2)^[2 * p.1.1.1 * (2 * p.1.1.1) - 2]
        (some [p.2.1]))
    hiter (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))
    primrec_tryJuncBuild.to₂
  exact (Primrec.ite (Primrec.eq.comp hcond_b (Primrec.const true))
    hmatch (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun p => by
    simp only [tryJuncWindow_def]
    by_cases hc :
        (decide (2 * p.1.1.2 < p.2.1 ∧ p.2.1 < p.2.2 ∧
          p.2.2 + 2 * p.1.1.2 + 1 < p.1.2.2.length) &&
          !isForkBool p.1.2.1 (p.1.2.2.getD p.2.1 0) &&
          !isForkBool p.1.2.1 (p.1.2.2.getD p.2.2 0) &&
          (offPathRayLen p.1.2.1 p.1.1.2 p.1.2.2 p.2.1).isSome &&
          (offPathRayLen p.1.2.1 p.1.1.2 p.1.2.2 p.2.2).isSome) = true
    · simp only [hc, ↓reduceIte]
      generalize (greedyJuncsStep p.1.2.1 p.1.1.2 p.1.2.2 p.2.2)^[2 * p.1.1.1 * (2 * p.1.1.1) - 2]
        (some [p.2.1]) = o
      cases o <;> rfl
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]

private def caseHTryPath (p : ((ℕ × ℕ) × Graph) × List ℕ) :
    Option (GridMinorCert × List (ℕ × ℕ)) :=
  if isHalPathBool p.1.2 p.1.1.2 p.2 then
    (List.range p.2.length).findSome? fun iStart =>
      (List.range p.2.length).findSome? fun iEnd =>
        tryJuncWindow p.1.1.1 p.1.1.2 p.1.2 p.2 iStart iEnd
  else none

private theorem primrec_caseHTryPath : Primrec caseHTryPath := by
  let P := ((ℕ × ℕ) × Graph) × List ℕ
  have pk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pd : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pT : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have ppath : Primrec (fun p : P => p.2) := Primrec.snd
  have hhal := primrec_isHalPathBool.comp ((pT.pair pd).pair ppath)
  have hinner : Primrec₂ (fun (q : P × ℕ) (iEnd : ℕ) =>
      tryJuncWindow q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 iEnd) :=
    (primrec_tryJuncWindow.comp
      ((((pk.comp (Primrec.fst.comp Primrec.fst)).pair
          (pd.comp (Primrec.fst.comp Primrec.fst))).pair
        ((pT.comp (Primrec.fst.comp Primrec.fst)).pair
          (ppath.comp (Primrec.fst.comp Primrec.fst)))).pair
       ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  have hsearch := primrec_list_findSome? (Primrec.list_range.comp (Primrec.list_length.comp ppath))
    (primrec_list_findSome?
      (Primrec.list_range.comp (Primrec.list_length.comp (ppath.comp Primrec.fst))) hinner).to₂
  exact (Primrec.ite (Primrec.eq.comp hhal (Primrec.const true)) hsearch
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun p => by
    unfold caseHTryPath; simp

private def caseHTryUV (p : ((ℕ × ℕ) × Graph) × (ℕ × ℕ)) :
    Option (GridMinorCert × List (ℕ × ℕ)) :=
  match treePath p.1.2 p.2.1 p.2.2 with
  | some path => caseHTryPath (p.1, path)
  | none => none

private theorem primrec_caseHTryUV : Primrec caseHTryUV := by
  let P := ((ℕ × ℕ) × Graph) × (ℕ × ℕ)
  have pT : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have pu : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have pv : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.option_casesOn (o := fun p : P => treePath p.1.2 p.2.1 p.2.2)
    (primrec_treePath.comp (pT.pair (pu.pair pv)))
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))
    (primrec_caseHTryPath.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq
    fun p => by
      unfold caseHTryUV
      generalize treePath p.1.2 p.2.1 p.2.2 = o
      cases o <;> rfl

public theorem primrec_findCaseH : Primrec findCaseH := by
  let P := ℕ × Graph
  have pk : Primrec (fun p : P => p.1) := Primrec.fst
  have pT : Primrec (fun p : P => p.2) := Primrec.snd
  have pvs := primrec_graphVerts.comp pT
  have houterD : Primrec₂ (fun (p : P) (d : ℕ) =>
      if decide (1 ≤ d) then
        (graphVerts p.2).findSome? fun u =>
          (graphVerts p.2).findSome? fun v =>
            caseHTryUV (((p.1, d), p.2), (u, v))
      else none) := by
    let Q := P × ℕ
    have qk : Primrec (fun q : Q => q.1.1) := pk.comp Primrec.fst
    have qT : Primrec (fun q : Q => q.1.2) := pT.comp Primrec.fst
    have qd : Primrec (fun q : Q => q.2) := Primrec.snd
    have qvs := primrec_graphVerts.comp qT
    have hinnerV : Primrec₂ (fun (r : Q × ℕ) (v : ℕ) =>
        caseHTryUV (((r.1.1.1, r.1.2), r.1.1.2), (r.2, v))) :=
      (primrec_caseHTryUV.comp
        ((((qk.comp (Primrec.fst.comp Primrec.fst)).pair
            (qd.comp (Primrec.fst.comp Primrec.fst))).pair
          (qT.comp (Primrec.fst.comp Primrec.fst))).pair
         ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
    have hsearchU := primrec_list_findSome? qvs
      (primrec_list_findSome? (qvs.comp Primrec.fst) hinnerV).to₂
    exact (Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) qd) hsearchU
      (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).to₂.of_eq fun p d => by
      simp
  exact (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) pk)
    (primrec_list_findSome?
      (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.list_length.comp pvs)
        (Primrec.const 1)))
      houterD)
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun p => by
    simp only [findCaseH_def]; unfold caseHTryUV caseHTryPath
    simp only [decide_eq_true_eq]
    by_cases h2 : 2 ≤ p.1
    · simp only [h2, ↓reduceIte]
      rfl
    · simp only [h2, ↓reduceIte]

public theorem computable_findCaseH : Computable findCaseH :=
  primrec_findCaseH.to_comp

end Papers.arxiv_2301_01696
