module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.BicliqueEnum

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Exact Degeneracy and Base-`B` Odometers

This module provides two shared primitives used across the FPT algorithms in Sections 2, 3, and 4:
* `degenBound_eq_graphDegeneracy`: the greedy degeneracy bound `degenBound G (degenOrder G)` equals
  `graphDegeneracy G` exactly.
* `nextOdometer` and `odomVal`: a division-free little-endian base-`base` odometer over `List ℕ`,
  together with exact coverage (`exists_iter_nextOdometer`), encoded-size bounds
  (`length_encList_odom_le`), and a polynomial-time certificate
  (`computableInPolyTime_nextOdometer`).

## Main definitions

* `Papers.«arxiv-2308.00501».nextOdometer`: increment a little-endian base-`base` digit list.
* `Papers.«arxiv-2308.00501».odomVal`: numerical value of a little-endian base-`base` digit list.

## Main results

* `Papers.«arxiv-2308.00501».degenBound_eq_graphDegeneracy`: exact degeneracy via `degenBound`.
* `Papers.«arxiv-2308.00501».exists_iter_nextOdometer`: exact coverage of all length-`k` lists.
* `Papers.«arxiv-2308.00501».computableInPolyTime_nextOdometer`: polynomial-time odometer step.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Exact degeneracy via `degenBound` -/

/-- `degenBound G (degenOrder G)` equals `graphDegeneracy G` exactly. -/
theorem degenBound_eq_graphDegeneracy (G : Graph) :
    degenBound G (degenOrder G) = graphDegeneracy G := by
  classical
  refine le_antisymm (degenBound_le_graphDegeneracy G) ?_
  rw [graphDegeneracy_eq]
  refine SimpleGraph.IsSubgraphDegenerate.degeneracy_le fun S _ hSne => ?_
  set ord := degenOrder G
  have hmem_ord : ∀ x : { u // u ∈ G.vertices }, x.1 ∈ ord := fun x =>
    mem_degenOrder_iff.mpr x.2
  have hidx_lt : ∀ x : { u // u ∈ G.vertices }, ord.idxOf x.1 < ord.length := fun x =>
    List.idxOf_lt_length_of_mem (hmem_ord x)
  have hget_idx : ∀ x : { u // u ∈ G.vertices }, ord.getD (ord.idxOf x.1) 0 = x.1 := fun x => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt x), Option.getD_some]
    exact List.getElem_idxOf (hidx_lt x)
  have hidx_inj : Function.Injective (fun x : { u // u ∈ G.vertices } => ord.idxOf x.1) := by
    intro x y hxy
    dsimp only at hxy
    apply Subtype.ext
    rw [← hget_idx x, ← hget_idx y, hxy]
  have hSfin : S.Finite := Set.toFinite S
  let idxs : Finset ℕ := hSfin.toFinset.image (fun x => ord.idxOf x.1)
  have hidxs_ne : idxs.Nonempty := by
    obtain ⟨v, hv⟩ := hSne
    exact ⟨ord.idxOf v.1, Finset.mem_image_of_mem _ (hSfin.mem_toFinset.mpr hv)⟩
  let r : ℕ := idxs.min' hidxs_ne
  obtain ⟨v, hv_fin, hvr⟩ := Finset.mem_image.mp (Finset.min'_mem idxs hidxs_ne)
  have hvS : v ∈ S := hSfin.mem_toFinset.mp hv_fin
  have hr_eq : r = ord.idxOf v.1 := hvr.symm
  have hr_lt : r < ord.length := by rw [hr_eq]; exact hidx_lt v
  refine ⟨v, hvS, ?_⟩
  have hsub : Subtype.val '' { w ∈ S | G.induced.Adj v w } ⊆
      ((laterNeighbors G ord r).toFinset : Set ℕ) := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset, mem_laterNeighbors_iff]
    have hget_r : ord.getD r 0 = v.1 := by rw [hr_eq]; exact hget_idx v
    rw [hget_r]
    refine ⟨?_, (Graph.adjBool_eq_true_iff G v.1 w.1).mpr hadj⟩
    have hle : r ≤ ord.idxOf w.1 :=
      Finset.min'_le idxs (ord.idxOf w.1)
        (Finset.mem_image_of_mem _ (hSfin.mem_toFinset.mpr hwS))
    have hne : r ≠ ord.idxOf w.1 := fun heq => hadj.ne (hidx_inj (hvr.trans heq))
    have hlt : r < ord.idxOf w.1 := lt_of_le_of_ne hle hne
    rw [List.mem_iff_getElem]
    refine ⟨ord.idxOf w.1 - (r + 1), by rw [List.length_drop]; have := hidx_lt w; omega, ?_⟩
    rw [List.getElem_drop]
    have heq : r + 1 + (ord.idxOf w.1 - (r + 1)) = ord.idxOf w.1 := by omega
    simp only [heq]
    exact List.getElem_idxOf (hidx_lt w)
  calc { w ∈ S | G.induced.Adj v w }.ncard
      = (Subtype.val '' { w ∈ S | G.induced.Adj v w }).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((laterNeighbors G ord r).toFinset : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (laterNeighbors G ord r).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (laterNeighbors G ord r).length := List.toFinset_card_le _
    _ ≤ degenBound G ord := length_laterNeighbors_le_degenBound G ord r hr_lt

/-! ### Division-free base-`base` odometer over `List ℕ` -/

/-- Increment a little-endian base-`base` counter `ds : List ℕ` (wrapping modulo
`base ^ ds.length`), using only addition and comparison. -/
def nextOdometer (base : ℕ) (ds : List ℕ) : List ℕ :=
  (ds.foldl (fun (st : List ℕ × Bool) d =>
    if st.2 then
      if d + 1 < base then (st.1 ++ [d + 1], false) else (st.1 ++ [0], true)
    else (st.1 ++ [d], false)) ([], true)).1

/-- Numerical value of a little-endian base-`base` digit list. -/
def odomVal (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + base * odomVal base ds

private lemma nextOdometer_foldl_false (base : ℕ) (ds acc : List ℕ) :
    (ds.foldl (fun (st : List ℕ × Bool) d =>
      if st.2 then
        if d + 1 < base then (st.1 ++ [d + 1], false) else (st.1 ++ [0], true)
      else (st.1 ++ [d], false)) (acc, false)).1 = acc ++ ds := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, ih, List.append_assoc,
      List.singleton_append]

private lemma nextOdometer_foldl_true (base : ℕ) (ds acc : List ℕ) :
    (ds.foldl (fun (st : List ℕ × Bool) d =>
      if st.2 then
        if d + 1 < base then (st.1 ++ [d + 1], false) else (st.1 ++ [0], true)
      else (st.1 ++ [d], false)) (acc, true)).1 = acc ++ nextOdometer base ds := by
  induction ds generalizing acc with
  | nil => simp [nextOdometer]
  | cons d ds ih =>
    unfold nextOdometer
    simp only [List.foldl_cons, ↓reduceIte, List.nil_append]
    split_ifs
    · rw [nextOdometer_foldl_false, nextOdometer_foldl_false]
      simp [List.append_assoc]
    · rw [ih (acc ++ [0]), ih [0]]
      simp [List.append_assoc]

/-- Recursive equation for `nextOdometer` on `[]`. -/
@[simp]
theorem nextOdometer_nil (base : ℕ) : nextOdometer base [] = [] := by
  exact (rfl : [] = nextOdometer base []).symm

/-- Recursive equation for `nextOdometer` on `d :: ds`. -/
theorem nextOdometer_cons (base d : ℕ) (ds : List ℕ) :
    nextOdometer base (d :: ds) =
      if d + 1 < base then (d + 1) :: ds else 0 :: nextOdometer base ds := by
  unfold nextOdometer
  simp only [List.foldl_cons, ↓reduceIte, List.nil_append]
  split_ifs
  · rw [nextOdometer_foldl_false]; rfl
  · rw [nextOdometer_foldl_true]; rfl

/-- `nextOdometer` preserves list length. -/
theorem length_nextOdometer (base : ℕ) (ds : List ℕ) :
    (nextOdometer base ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [nextOdometer_cons]
    split_ifs <;> simp [ih]

/-- Iterating `nextOdometer` preserves list length. -/
theorem length_iterate_nextOdometer (base n : ℕ) (ds : List ℕ) :
    ((nextOdometer base)^[n] ds).length = ds.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', length_nextOdometer, ih]

/-- `nextOdometer` preserves digit bounds `< base` when `1 ≤ base`. -/
theorem nextOdometer_lt {base : ℕ} (hbase : 1 ≤ base) {ds : List ℕ} (hds : ∀ d ∈ ds, d < base) :
    ∀ d ∈ nextOdometer base ds, d < base := by
  induction ds with
  | nil => intro d hd; cases hd
  | cons a ds ih =>
    rw [nextOdometer_cons]
    have ha : a < base := hds a (List.mem_cons_self ..)
    have hrest : ∀ d ∈ ds, d < base := fun d hd => hds d (List.mem_cons_of_mem _ hd)
    split_ifs with hlt
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hlt
      · exact hrest d hd'
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · exact ih hrest d hd'

/-- Iterating `nextOdometer` preserves digit bounds `< base` when `1 ≤ base`. -/
theorem iterate_nextOdometer_lt {base : ℕ} (hbase : 1 ≤ base) (n : ℕ) {ds : List ℕ}
    (hds : ∀ d ∈ ds, d < base) :
    ∀ d ∈ (nextOdometer base)^[n] ds, d < base := by
  induction n with
  | zero => exact hds
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact nextOdometer_lt hbase ih

/-- Value of a digit list with entries `< base` is strictly less than `base ^ ds.length`. -/
theorem odomVal_lt {base : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < base) :
    odomVal base ds < base ^ ds.length := by
  induction ds with
  | nil => simp [odomVal]
  | cons a ds ih =>
    simp only [odomVal, List.length_cons, pow_succ']
    have ha : a < base := hds a (List.mem_cons_self ..)
    have htail := ih fun d hd => hds d (List.mem_cons_of_mem _ hd)
    have hmul : base * (odomVal base ds + 1) ≤ base * base ^ ds.length :=
      Nat.mul_le_mul_left base htail
    nlinarith

/-- `odomVal` is injective on equal-length lists with digits `< base`. -/
theorem odomVal_injective {base : ℕ} {xs ys : List ℕ}
    (hlen : xs.length = ys.length)
    (hxs : ∀ d ∈ xs, d < base) (hys : ∀ d ∈ ys, d < base)
    (hval : odomVal base xs = odomVal base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [odomVal] at hval
      have ha : a < base := hxs a (List.mem_cons_self ..)
      have hb : b < base := hys b (List.mem_cons_self ..)
      have hpos : 0 < base := by omega
      have hab : a = b := by
        have h1 : (a + base * odomVal base xs) % base = a := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have h2 : (b + base * odomVal base ys) % base = b := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
        rw [← h1, hval, h2]
      have htail : odomVal base xs = odomVal base ys := by
        have : base * odomVal base xs = base * odomVal base ys := by omega
        exact Nat.eq_of_mul_eq_mul_left hpos this
      rw [hab, ih (by simpa using hlen) (fun d hd => hxs d (List.mem_cons_of_mem _ hd))
        (fun d hd => hys d (List.mem_cons_of_mem _ hd)) htail]

/-- Stepping `nextOdometer` increments `odomVal` by `1` before wrap-around. -/
theorem odomVal_nextOdometer {base : ℕ} {ds : List ℕ}
    (hds : ∀ d ∈ ds, d < base) (hlt : odomVal base ds + 1 < base ^ ds.length) :
    odomVal base (nextOdometer base ds) = odomVal base ds + 1 := by
  induction ds with
  | nil => simp [odomVal] at hlt
  | cons a ds ih =>
    rw [nextOdometer_cons]
    have ha : a < base := hds a (List.mem_cons_self ..)
    have hrest : ∀ d ∈ ds, d < base := fun d hd => hds d (List.mem_cons_of_mem _ hd)
    split_ifs with hnext
    · simp only [odomVal]; omega
    · have ha_eq : a + 1 = base := by omega
      have htail_lt : odomVal base ds + 1 < base ^ ds.length := by
        simp only [odomVal, List.length_cons, pow_succ'] at hlt
        by_contra hge
        have hle : base ^ ds.length ≤ odomVal base ds + 1 := Nat.le_of_not_lt hge
        have hmul := Nat.mul_le_mul_left base hle
        nlinarith
      simp only [odomVal, ih hrest htail_lt]
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Exact coverage of `nextOdometer`: every digit list `target` of length `k` with entries `< base`
is reached at step `t = odomVal base target < base ^ k`. -/
theorem exists_iter_nextOdometer {base k : ℕ} (hbase : 1 ≤ base)
    {target : List ℕ} (hlen : target.length = k) (hlt : ∀ d ∈ target, d < base) :
    odomVal base target < base ^ k ∧
      (nextOdometer base)^[odomVal base target] (List.replicate k 0) = target := by
  have hzero : ∀ t, t < base ^ k →
      let cur := (nextOdometer base)^[t] (List.replicate k 0)
      cur.length = k ∧ (∀ d ∈ cur, d < base) ∧ odomVal base cur = t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp, fun d hd => by
        rw [(List.mem_replicate.mp hd).2]; omega, ?_⟩
      have hv0 : ∀ m, odomVal base (List.replicate m 0) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, odomVal, ih]
      exact hv0 k
    | succ t ih =>
      intro ht
      obtain ⟨hl, hd, hv⟩ := ih (Nat.lt_of_succ_lt ht)
      rw [Function.iterate_succ_apply']
      refine ⟨(length_nextOdometer base _).trans hl, nextOdometer_lt hbase hd, ?_⟩
      rw [odomVal_nextOdometer hd (by rw [hl, hv]; exact ht), hv]
  have hval_lt : odomVal base target < base ^ k := hlen ▸ odomVal_lt hlt
  obtain ⟨hl, hd, hv⟩ := hzero (odomVal base target) hval_lt
  exact ⟨hval_lt, odomVal_injective (hl.trans hlen.symm) hd hlt hv⟩

/-- Encoded length of a digit list whose entries are strictly bounded by `base`. -/
theorem length_encList_odom_le {ds : List ℕ} {base : ℕ} (hds : ∀ d ∈ ds, d < base) :
    (encList encNat ds).length ≤ ds.length * (2 * (encNat base).length + 1) := by
  induction ds with
  | nil => simp [encList_nil]
  | cons d ds ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hd : (encNat d).length ≤ (encNat base).length :=
      length_encNat_mono (hds d (List.mem_cons_self ..)).le
    have htail := ih fun x hx => hds x (List.mem_cons_of_mem _ hx)
    nlinarith

/-- `nextOdometer` is computable in polynomial time. -/
theorem computableInPolyTime_nextOdometer :
    ComputableInPolyTime (fun p : ℕ × List ℕ => nextOdometer p.1 p.2)
      (encPair encNat (encList encNat)) (encList encNat) := by
  let encIn := encPair encNat (encList encNat)
  let encSt := encPair (encList encNat) encBool
  let encQ := encPair (encPair encIn encSt) encNat
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ =>
        if q.1.2.2 then
          if q.2 + 1 < q.1.1.1 then (q.1.2.1 ++ [q.2 + 1], false) else (q.1.2.1 ++ [0], true)
        else (q.1.2.1 ++ [q.2], false))
      encQ encSt := by
    have hbase : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ => q.1.1.1)
        encQ encNat := (fst encNat (encList encNat)).comp ((fst encIn encSt).comp (fst _ encNat))
    have hacc : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ => q.1.2.1)
        encQ (encList encNat) := (fst (encList encNat) encBool).comp
          ((snd encIn encSt).comp (fst _ encNat))
    have hcarry : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ => q.1.2.2)
        encQ encBool := (snd (encList encNat) encBool).comp
          ((snd encIn encSt).comp (fst _ encNat))
    have hd : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ => q.2)
        encQ encNat := snd (encPair encIn encSt) encNat
    have hd1 : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ => q.2 + 1)
        encQ encNat := binary_add.comp (hd.prod (const 1))
    have hlt : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ => decide (q.2 + 1 < q.1.1.1))
        encQ encBool := binary_lt.comp (hd1.prod hbase)
    have h1 := ((listAppend encNat).comp
      (hacc.prod ((cons encNat).comp (hd1.prod (const (encOut := encList encNat) []))))).prod
      (const (encOut := encBool) false)
    have h2 := ((listAppend encNat).comp
      (hacc.prod (const (encOut := encList encNat) [0]))).prod (const (encOut := encBool) true)
    have h3 := ((listAppend encNat).comp
      (hacc.prod ((cons encNat).comp (hd.prod (const (encOut := encList encNat) []))))).prod
      (const (encOut := encBool) false)
    have hinner : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ =>
          if q.2 + 1 < q.1.1.1 then (q.1.2.1 ++ [q.2 + 1], false) else (q.1.2.1 ++ [0], true))
        encQ encSt :=
      (ComputableInPolyTime.ite hlt h1 h2).of_enc_eq fun q => by
        simp only [Function.comp_apply, decide_eq_true_eq, encSt]
    exact (ComputableInPolyTime.ite hcarry hinner h3).of_enc_eq fun q => by
      simp only [Function.comp_apply, encSt]
  have hfold := foldlWith (encA := encNat) (encL := encList encNat) (encP := encIn) (encB := encSt)
    (par := id) (list := Prod.snd) (init := fun _ => ([], true))
    (step := fun p st d =>
      if st.2 then
        if d + 1 < p.1 then (st.1 ++ [d + 1], false) else (st.1 ++ [0], true)
      else (st.1 ++ [d], false))
    id' (snd encNat (encList encNat)) (const ([], true)) hstep
    (B := fun p => 10 * (encIn p).length + 10)
    (((PolyBounded.const 10).mul PolyBounded.self).add (PolyBounded.const 10)) (by
      intro p k _
      dsimp only [id]
      have hlen_step : ∀ (xs : List ℕ) (st : List ℕ × Bool),
          (encList encNat (xs.foldl (fun (st : List ℕ × Bool) d =>
            if st.2 then
              if d + 1 < p.1 then (st.1 ++ [d + 1], false) else (st.1 ++ [0], true)
            else (st.1 ++ [d], false)) st).1).length ≤
          (encList encNat st.1).length + (encList encNat xs).length + 2 * xs.length := by
        intro xs
        induction xs with
        | nil => intro st; simp
        | cons d xs ih =>
          intro st
          dsimp only [List.foldl_cons]
          have h1 : (encNat (d + 1)).length ≤ (encNat d).length + 1 := by
            change (d + 1).bits.length ≤ d.bits.length + 1
            rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
            apply Nat.size_le.mpr
            have hd_lt : d < 2 ^ d.size := Nat.lt_size_self d
            have hpos : 1 ≤ 2 ^ d.size := Nat.two_pow_pos _
            rw [pow_succ]
            omega
          have h0 : (encNat 0).length = 0 := by change (0 : ℕ).bits.length = 0; simp
          have hcons : (encList encNat (d :: xs)).length =
              2 * (encNat d).length + 1 + (encList encNat xs).length := by
            rw [encList_cons, List.length_append, length_frame]
          split_ifs
          · have hr := ih (st.1 ++ [d + 1], false)
            rw [encList_append, List.length_append, encList_cons, encList_nil,
              List.append_nil, length_frame] at hr
            simp only [List.length_cons]
            omega
          · have hr := ih (st.1 ++ [0], true)
            rw [encList_append, List.length_append, encList_cons, encList_nil,
              List.append_nil, length_frame, h0] at hr
            simp only [List.length_cons]
            omega
          · have hr := ih (st.1 ++ [d], false)
            rw [encList_append, List.length_append, encList_cons, encList_nil,
              List.append_nil, length_frame] at hr
            simp only [List.length_cons]
            omega
      have hbound := hlen_step (p.2.take k) ([], true)
      have htake_enc : (encList encNat (p.2.take k)).length ≤ (encList encNat p.2).length :=
        length_encList_take_le encNat p.2 k
      have htake_len : (p.2.take k).length ≤ (encList encNat p.2).length :=
        (by simp : (p.2.take k).length ≤ p.2.length).trans
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2)
      have hpair : (encList encNat p.2).length ≤ (encIn p).length :=
        length_le_encPair_right encNat (encList encNat) p
      rw [length_encPair]
      have hbool : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
      rw [hbool]
      have hnil : (encList encNat ([], true).1).length = 0 := by simp [encList_nil]
      rw [hnil, Nat.zero_add] at hbound
      omega)
  unfold nextOdometer
  exact hfold.fst'

end Papers.arxiv_2308_00501
