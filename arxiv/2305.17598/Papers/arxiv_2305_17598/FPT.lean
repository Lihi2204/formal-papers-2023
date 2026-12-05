module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
public import Papers.arxiv_2305_17598.FPTCore
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Finset.Card

/-!
# Fixed-parameter tractability of Local and Robust ECC (Section 5.2)

This module formalizes the three fixed-parameter tractability theorems of Section 5.2 of
Crane–Lavallee–Sullivan–Veldt (`arXiv:2305.17598`) under the combined parameter `t + b`,
unconditionally under standard Lean axioms:

* **Theorem 5.4**: `LocalECC` is in `FPT` with respect to `t + b`, via `(b + 1)`-way branching on
  a conflict vertex with at least `b + 1` incident active colors (`O((b + 1)^t r |E|)`).
* **Theorem 5.5 (`thm:goecc-fpt`)**: `GlobalECC` is in `FPT` with respect to `t + b`, via 4-way
  branching on a conflict `(v, e₁, e₂)` of two active incident hyperedges of distinct uncovered
  colors (`O(4^(t + b) r |E|)`).
* **Theorem 5.6 (`thm:recc-fpt`)**: `RobustECC` is in `FPT` with respect to `t + b`, via 3-way
  branching on a conflict `(v, e₁, e₂)` at an undeleted vertex (`O(3^(t + b) r |E|)`).

Each branching tree is simulated deterministically by enumerating bounded-length choice sequences
packed into a unary padding `2 ^ ν x` (`ComputableInPolyTime.exists_computableInO_pad`) and
folding a zero-growth fixed-length bitmask transition (`foldlWith_of_bounded_growth`).

## Main results

* `Papers.arxiv_2305_17598.LocalECC_mem_FPT` (Theorem 5.4).
* `Papers.arxiv_2305_17598.RobustECC_mem_FPT` (Theorem 5.6, `thm:recc-fpt`).
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Shared path-simulation and bitmask helpers -/

/-- Unpack candidate index `r` into `len` choices, each represented on `w` bits and capped at
`cap`. -/
def unpackChoices (len w cap r : ℕ) : List ℕ :=
  (BitString.listRows len w (BitString.lowBits (len * w) r)).map
    (BitString.boundedBinaryValue cap)

theorem length_unpackChoices (len w cap r : ℕ) :
    (unpackChoices len w cap r).length = len := by
  simp [unpackChoices]

theorem exists_unpackChoices_eq {len w cap : ℕ} (hcap : cap < 2 ^ w)
    (cs : List ℕ) (hlen : cs.length = len) (hle : ∀ c ∈ cs, c ≤ cap) :
    ∃ r < 2 ^ (len * w), unpackChoices len w cap r = cs := by
  let words : List (List Bool) := cs.map (BitString.binaryWord w)
  have hwords_len : ∀ wd ∈ words, wd.length = w := by
    intro wd hwd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hwd
    exact BitString.length_binaryWord (Nat.lt_of_le_of_lt (hle c hc) hcap)
  let bs : List Bool := words.flatten
  have hbs_len : bs.length = len * w := by
    have hmap : words.map List.length = List.replicate cs.length w := by
      refine List.ext_getElem (by simp [words]) fun idx h1 h2 ↦ ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hwords_len _ (List.getElem_mem _)
    rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul, hlen]
  let r : ℕ := (BitVec.ofBoolListLE bs).toNat
  have hr_lt : r < 2 ^ (len * w) := (BitVec.isLt _).trans_eq (by simp [hbs_len])
  have hlow : BitString.lowBits (len * w) r = bs := by
    refine List.ext_getElem (by simp [hbs_len]) fun j hj1 hj2 ↦ ?_
    simp only [BitString.lowBits, List.getElem_map, List.getElem_range, r, BitVec.testBit_toNat,
      BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj2, Option.getD_some]
  refine ⟨r, hr_lt, ?_⟩
  rw [unpackChoices, hlow]
  refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ ?_
  simp only [BitString.length_listRows, List.length_map] at h1
  have hidx_words : idx < words.length := by simpa [words, hlen] using h1
  simp only [List.getElem_map, BitString.listRows, List.getElem_range]
  rw [BitString.listRow_flatten hwords_len hidx_words,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_words, Option.getD_some]
  simp only [words, List.getElem_map, BitString.boundedBinaryValue_eq,
    BitString.binaryValue_binaryWord]
  exact Nat.min_eq_right (hle _ (List.getElem_mem _))

theorem computableInPolyTime_unpackChoices {γ : Type} {encIn : γ ↪ List Bool}
    {len w cap r : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x ↦ unpackChoices (len x) (w x) (cap x) (r x))
      encIn (encList encUnary) := by
  unfold unpackChoices
  have hprod := ComputableInPolyTime.unary_mul' hlen hw
  have hlow := ComputableInPolyTime.bitsLow hprod (ComputableInPolyTime.unary_to_binary.comp hr)
  have hrows := ComputableInPolyTime.bitsRowsWithInput hlen hw hlow
  exact ComputableInPolyTime.mapWithInput
    (f := fun (x : γ) (row : List Bool) ↦ BitString.boundedBinaryValue (cap x) row)
    hrows
    (ComputableInPolyTime.bitsBoundedBinaryValueWithInput
      (hcap.comp (ComputableInPolyTime.fst encIn encBits))
      (ComputableInPolyTime.snd encIn encBits))

/-- Generic padding wrapper converting a polynomial-time padded decider with parameter-bounded
exponent `ν x ≤ F (x.t + x.b)` into membership in `FPT encECCInstance (fun x ↦ x.t + x.b)`. -/
theorem mem_FPT_of_pad {A : Set ECCInstance}
    {f : ECCInstance × ℕ → Bool} {ν : ECCInstance → ℕ} {F : ℕ → ℕ}
    (hf : ComputableInPolyTime f (encPair encECCInstance encUnary) encBool)
    (hν : ComputableInPolyTime ν encECCInstance encUnary)
    (hν_le : ∀ x, ν x ≤ F (x.t + x.b))
    (hiff : ∀ x, x ∈ A ↔ f (x, 2 ^ ν x) = true) :
    A ∈ FPT encECCInstance (fun x ↦ x.t + x.b) := by
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  have hle (x : ECCInstance) :
      C * 2 ^ (D * ν x) * ((encECCInstance x).length + 1) ^ D ≤
        C * 2 ^ (D * F (x.t + x.b)) * ((encECCInstance x).length + 1) ^ D := by
    gcongr
    exact hν_le x
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨fun x ↦ f (x, 2 ^ ν x),
      ComputableInO.computableInFPTTime
        (F := fun k ↦ C * 2 ^ (D * F k)) (c := D) (hO.mono_le hle hle),
      hiff⟩

theorem mem_zipIdx_iff' {α : Type*} {l : List α} {a : α} {idx : ℕ} :
    (a, idx) ∈ l.zipIdx ↔ ∃ h : idx < l.length, l[idx]'h = a := by
  constructor
  · intro h
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
    exact ⟨hget.2 ▸ hk, hget.2 ▸ hget.1⟩
  · rintro ⟨h, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simpa using h, by simp⟩

/-- First undeleted edge index incident to vertex `v` having color `c`. -/
def firstEdgeOfColor (H : EncodedHypergraph) (delE : List Bool) (v c : ℕ) : ℕ :=
  ((H.edges.zipIdx.filter fun p ↦
    !(delE.getD p.2 false) && decide (v ∈ p.1.1) && (p.1.2 == c)).map Prod.snd).headD 0

theorem firstEdgeOfColor_spec {H : EncodedHypergraph} {delE : List Bool} {v c : ℕ}
    (hv : v ∈ H.vertices) (hc : c ∈ activeIncColors H delE v) :
    ∃ hidx : firstEdgeOfColor H delE v c < H.edges.length,
      delE.getD (firstEdgeOfColor H delE v c) false = false ∧
      v ∈ H.edges[firstEdgeOfColor H delE v c].1 ∧
      H.edges[firstEdgeOfColor H delE v c].2 = c := by
  rw [mem_activeIncColors_iff hv, EdgeColoredHypergraph.mem_incColors_iff] at hc
  obtain ⟨e0, he0_del, hv_inc0, hcol0⟩ := hc
  obtain ⟨-, he0_not⟩ := (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he0_del
  rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he0_del,
    EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc0
  rw [EdgeColoredHypergraph.deleteEdges_color,
    EncodedHypergraph.toEdgeColoredHypergraph_color] at hcol0
  have he0_false : delE.getD e0.1 false = false := by
    rw [mem_maskToEdgeSet_iff] at he0_not
    cases h : delE.getD e0.1 false <;> simp_all
  let L := (H.edges.zipIdx.filter fun p ↦
    !(delE.getD p.2 false) && decide (v ∈ p.1.1) && (p.1.2 == c)).map Prod.snd
  have he0_mem : e0.1 ∈ L := by
    simp only [L, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq]
    exact ⟨(H.edges[e0], e0.1), ⟨mem_zipIdx_iff'.2 ⟨e0.isLt, rfl⟩, ⟨he0_false, hv_inc0.1⟩, hcol0⟩,
      rfl⟩
  cases hL : L with
  | nil => simp [hL] at he0_mem
  | cons idx rest =>
    have hidx_mem : idx ∈ L := by rw [hL]; simp
    have hhead : firstEdgeOfColor H delE v c = idx := by
      change L.headD 0 = idx
      rw [hL]; rfl
    simp only [L, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq] at hidx_mem
    obtain ⟨⟨⟨vs, col⟩, idx'⟩, ⟨hzip, ⟨hfalse, hv_vs⟩, rfl⟩, rfl⟩ := hidx_mem
    obtain ⟨hlt, hget⟩ := mem_zipIdx_iff'.1 hzip
    rw [hhead]
    exact ⟨hlt, hfalse, by rw [hget]; exact hv_vs, by rw [hget]⟩

theorem computableInPolyTime_firstEdgeOfColor :
    ComputableInPolyTime
      (fun q : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦
        firstEdgeOfColor q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encEncodedHypergraph encBits) encNat) encNat) encUnary := by
  unfold firstEdgeOfColor
  let encHB := encPair encEncodedHypergraph encBits
  let encHBV := encPair encHB encNat
  let encQ := encPair encHBV encNat
  let encEIdx := encPair encColoredEdge encUnary
  let encQE := encPair encQ encEIdx
  have hH : ComputableInPolyTime
      (fun q : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1)
      encQ encEncodedHypergraph :=
    (ComputableInPolyTime.fst encEncodedHypergraph encBits).comp
      ((ComputableInPolyTime.fst encHB encNat).comp (ComputableInPolyTime.fst encHBV encNat))
  have hzip : ComputableInPolyTime
      (fun q : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.edges.zipIdx)
      encQ (encList encEIdx) :=
    (ComputableInPolyTime.zipIdx encColoredEdge).comp
      (computableInPolyTime_encodedHypergraph_edges hH)
  have hdelE : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦ p.1.1.1.2)
      encQE encBits :=
    (ComputableInPolyTime.snd encEncodedHypergraph encBits).comp
      ((ComputableInPolyTime.fst encHB encNat).comp
        ((ComputableInPolyTime.fst encHBV encNat).comp (ComputableInPolyTime.fst encQ encEIdx)))
  have hidx : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦ p.2.2)
      encQE encUnary :=
    (ComputableInPolyTime.snd encColoredEdge encUnary).comp (ComputableInPolyTime.snd encQ encEIdx)
  have hnot : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦
        !(p.1.1.1.2.getD p.2.2 false))
      encQE encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsGetDWithInput hdelE hidx false)
  have hvs : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦ p.2.1.1)
      encQE (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encNat).comp
      ((ComputableInPolyTime.fst encColoredEdge encUnary).comp
        (ComputableInPolyTime.snd encQ encEIdx))
  have hv : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦ p.1.1.2)
      encQE encNat :=
    (ComputableInPolyTime.snd encHB encNat).comp
      ((ComputableInPolyTime.fst encHBV encNat).comp (ComputableInPolyTime.fst encQ encEIdx))
  have hmem := ComputableInPolyTime.decide_mem hvs hv
  have hcol : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦ p.2.1.2)
      encQE encNat :=
    (ComputableInPolyTime.snd (encList encNat) encNat).comp
      ((ComputableInPolyTime.fst encColoredEdge encUnary).comp
        (ComputableInPolyTime.snd encQ encEIdx))
  have hc : ComputableInPolyTime
      (fun p : (((EncodedHypergraph × List Bool) × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦ p.1.2)
      encQE encNat :=
    (ComputableInPolyTime.snd encHBV encNat).comp (ComputableInPolyTime.fst encQ encEIdx)
  have hceq := hcol.beq hc
  have htest := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hnot hmem) hceq
  have hflt := ComputableInPolyTime.filterWithInput
    (test := fun (q : ((EncodedHypergraph × List Bool) × ℕ) × ℕ) (p : (List ℕ × ℕ) × ℕ) ↦
      !(q.1.1.2.getD p.2 false) && decide (q.1.2 ∈ p.1.1) && (p.1.2 == q.2))
    hzip htest
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ((EncodedHypergraph × List Bool) × ℕ) × ℕ) (p : (List ℕ × ℕ) × ℕ) ↦ p.2)
    hflt hidx
  exact (ComputableInPolyTime.headD (encA := encUnary) 0).comp hmap

/-! ### Theorem 5.4: `LocalECC` is in `FPT` with respect to `t + b` -/

section Theorem54

/-- One branching step of the Theorem 5.4 algorithm: find the first conflict vertex with strictly
more than `b'` active incident colors, pick its `choice`-th active incident color, and delete the
first active incident edge of that color. -/
private def localStep (Hb : EncodedHypergraph × ℕ) (delE : List Bool) (choice : ℕ) : List Bool :=
  let bad := (distinctVerts Hb.1).filter fun v ↦
    decide (Hb.2 < (activeIncColors Hb.1 delE v).length)
  if bad.length == 0 then delE
  else
    let v := bad.headD 0
    let c := (activeIncColors Hb.1 delE v).getD choice 0
    setBit delE (firstEdgeOfColor Hb.1 delE v c)

/-- Padding exponent for Theorem 5.4: `min m t * (min m b + 1).size`. -/
private def localPadExp (x : ECCInstance) : ℕ :=
  let m := x.graph.edges.length
  min m x.t * (min m x.b + 1).size

/-- Padded Theorem 5.4 decider checking all `N` choice paths of length `min m t`. -/
private def localSearchPadded (x : ECCInstance) (N : ℕ) : Bool :=
  let m := x.graph.edges.length
  if decide (m ≤ x.t) then true
  else if decide (m ≤ x.b) then true
  else
    let t' := min m x.t
    let b' := min m x.b
    (List.range N).any fun r ↦
      let cs := unpackChoices t' (b' + 1).size b' r
      let finalDelE := cs.foldl (localStep (x.graph, b')) (List.replicate m false)
      canSatisfyLocalBool x.graph finalDelE x.b

private theorem length_localStep (Hb : EncodedHypergraph × ℕ) (delE : List Bool) (choice : ℕ) :
    (localStep Hb delE choice).length = delE.length := by
  unfold localStep
  dsimp only
  split_ifs
  · rfl
  · exact length_setBit _ _

private theorem count_localStep_le (Hb : EncodedHypergraph × ℕ) (delE : List Bool) (choice : ℕ) :
    (localStep Hb delE choice).count true ≤ delE.count true + 1 := by
  unfold localStep
  dsimp only
  split_ifs
  · omega
  · exact count_setBit_le _ _

private theorem count_foldl_localStep_le (Hb : EncodedHypergraph × ℕ)
    (cs : List ℕ) (delE : List Bool) :
    (cs.foldl (localStep Hb) delE).count true ≤ delE.count true + cs.length := by
  induction cs generalizing delE with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (localStep Hb delE c)
    have h2 := count_localStep_le Hb delE c
    omega

private theorem length_foldl_localStep (Hb : EncodedHypergraph × ℕ)
    (cs : List ℕ) (delE : List Bool) :
    (cs.foldl (localStep Hb) delE).length = delE.length := by
  induction cs generalizing delE with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons, ih, length_localStep]

private theorem exists_localChoices (H : EncodedHypergraph) (b : ℕ)
    (X : Finset (Fin H.edges.length))
    (hsat : (H.toEdgeColoredHypergraph.deleteEdges X).CanSatisfyLocal b) :
    ∀ (steps : ℕ) (delE : List Bool),
      delE.length = H.edges.length →
      maskToEdgeSet H delE ⊆ X →
      X.card ≤ delE.count true + steps →
      ∃ cs : List ℕ, cs.length = steps ∧ (∀ c ∈ cs, c ≤ b) ∧
        canSatisfyLocalBool H (cs.foldl (localStep (H, b)) delE) b = true := by
  intro steps
  induction steps with
  | zero =>
    intro delE hlen hsub hcard
    have hcnt : (maskToEdgeSet H delE).card = delE.count true :=
      card_maskToEdgeSet_eq_count H delE hlen
    have heq : maskToEdgeSet H delE = X :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨[], rfl, by simp, ?_⟩
    rw [List.foldl_nil, canSatisfyLocalBool_eq_true_iff, heq]
    exact hsat
  | succ k ih =>
    intro delE hlen hsub hcard
    let bad := (distinctVerts H).filter fun v ↦
      decide (b < (activeIncColors H delE v).length)
    by_cases hbad : bad.length = 0
    · -- Already no conflict: follow dummy choice `0` (all remaining steps are no-ops).
      have hstep0 : localStep (H, b) delE 0 = delE := by
        unfold localStep; dsimp only
        have hb0 : (bad.length == 0) = true := beq_iff_eq.2 hbad
        simp [bad, hb0]
      have hsat_cur : canSatisfyLocalBool H delE b = true := by
        rw [canSatisfyLocalBool_eq_true_iff, EdgeColoredHypergraph.canSatisfyLocal_iff]
        intro v hv
        rw [EdgeColoredHypergraph.deleteEdges_verts,
          EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
        rw [← length_activeIncColors_eq_chromaticDegree hv]
        by_contra hgt
        have hmem : v ∈ bad :=
          List.mem_filter.2 ⟨mem_distinctVerts.2 hv, decide_eq_true (Nat.lt_of_not_ge hgt)⟩
        have hpos := List.length_pos_of_mem hmem
        omega
      -- Repeat `0` for all `k + 1` steps; `delE` never changes!
      have hnoop : ∀ n, ((List.replicate n 0).foldl (localStep (H, b)) delE) = delE := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [List.replicate_succ, List.foldl_cons, hstep0, ihn]
      refine ⟨List.replicate (k + 1) 0, List.length_replicate,
        fun c hc ↦ by rw [(List.mem_replicate.1 hc).2]; exact Nat.zero_le b, ?_⟩
      rw [hnoop (k + 1)]
      exact hsat_cur
    · -- Conflict vertex `v = bad.headD 0` has `≥ b + 1` distinct active incident colors.
      have hbad_ne : bad ≠ [] := fun h ↦ hbad (by simp [h])
      let v := bad.headD 0
      have hv_bad : v ∈ bad := by
        cases h : bad with
        | nil => exact (hbad_ne h).elim
        | cons a tl => simp [v, h]
      obtain ⟨hv_dv, hv_gt⟩ := List.mem_filter.1 hv_bad
      have hvV : v ∈ H.vertices := mem_distinctVerts.1 hv_dv
      rw [decide_eq_true_eq] at hv_gt
      -- Among the first `b + 1` active incident colors at `v`, at least one first edge lies in `X`.
      have hex_j : ∃ j < b + 1,
          ∃ hlt : firstEdgeOfColor H delE v ((activeIncColors H delE v).getD j 0) < H.edges.length,
            ⟨firstEdgeOfColor H delE v ((activeIncColors H delE v).getD j 0), hlt⟩ ∈ X ∧
            delE.getD (firstEdgeOfColor H delE v ((activeIncColors H delE v).getD j 0)) false =
              false := by
        by_contra! hnone
        -- If none of the `b + 1` edges is in `X`, all `b + 1` colors stay in `(H \ X).incColors v`.
        let cs := (activeIncColors H delE v).take (b + 1)
        have hcs_len : cs.length = b + 1 := by
          simp only [cs, List.length_take]; omega
        have hcs_nodup : cs.Nodup :=
          (nodup_activeIncColors H delE v).sublist (List.take_sublist _ _)
        have hcs_sub : cs.toFinset ⊆ (H.toEdgeColoredHypergraph.deleteEdges X).incColors v := by
          intro c hc
          rw [List.mem_toFinset] at hc
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          have hj_b : j < b + 1 := by omega
          have hj_act : j < (activeIncColors H delE v).length := by omega
          have hcj : cs[j]'hj = (activeIncColors H delE v).getD j 0 := by
            simp only [cs, List.getElem_take]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_act, Option.getD_some]
          have hc_mem : (activeIncColors H delE v).getD j 0 ∈ activeIncColors H delE v := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_act, Option.getD_some]
            exact List.getElem_mem hj_act
          obtain ⟨hlt, hfalse, hv_inc, hcol⟩ := firstEdgeOfColor_spec hvV hc_mem
          have hnotX :
              (⟨firstEdgeOfColor H delE v ((activeIncColors H delE v).getD j 0), hlt⟩ :
                Fin H.edges.length) ∉ X :=
            fun hx ↦ (hnone j hj_b hlt hx) hfalse
          rw [hcj, EdgeColoredHypergraph.mem_incColors_iff]
          let e : Fin H.edges.length := ⟨_, hlt⟩
          have he_mem : e ∈ H.toEdgeColoredHypergraph.edges := by
            rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
          have he_del : e ∈ (H.toEdgeColoredHypergraph.deleteEdges X).edges :=
            (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨he_mem, hnotX⟩
          refine ⟨e, he_del, ?_, ?_⟩
          · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
              EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
            exact ⟨hv_inc, hvV⟩
          · rw [EdgeColoredHypergraph.deleteEdges_color,
              EncodedHypergraph.toEdgeColoredHypergraph_color]
            exact hcol
        rw [EdgeColoredHypergraph.canSatisfyLocal_iff] at hsat
        have hdeg := hsat v (by
          rw [EdgeColoredHypergraph.deleteEdges_verts,
            EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
          exact hvV)
        rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors] at hdeg
        have hcard_cs : b + 1 ≤ ((H.toEdgeColoredHypergraph.deleteEdges X).incColors v).card := by
          calc b + 1 = cs.length := hcs_len.symm
            _ = cs.toFinset.card := (List.toFinset_card_of_nodup hcs_nodup).symm
            _ ≤ ((H.toEdgeColoredHypergraph.deleteEdges X).incColors v).card :=
              Finset.card_le_card hcs_sub
        omega
      obtain ⟨j, hj, hlt, heX, hfalse⟩ := hex_j
      let delE' := localStep (H, b) delE j
      have hdelE'_eq : delE' =
          setBit delE (firstEdgeOfColor H delE v ((activeIncColors H delE v).getD j 0)) := by
        unfold delE' localStep; dsimp only
        have hbne : (bad.length == 0) = false := beq_false_of_ne hbad
        simp [bad, v, hbne]
      have hlen' : delE'.length = H.edges.length := by rw [hdelE'_eq, length_setBit, hlen]
      have hsub' : maskToEdgeSet H delE' ⊆ X := by
        intro e he
        rw [mem_maskToEdgeSet_iff, hdelE'_eq, getD_setBit] at he
        split_ifs at he with hmatch
        · have : e = ⟨firstEdgeOfColor H delE v ((activeIncColors H delE v).getD j 0), hlt⟩ :=
            Fin.ext hmatch.1
          exact this ▸ heX
        · exact hsub (mem_maskToEdgeSet_iff.2 he)
      have hcnt' : delE'.count true = delE.count true + 1 := by
        rw [hdelE'_eq]
        exact count_setBit_of_false delE (by omega) hfalse
      obtain ⟨rest, hrest_len, hrest_le, hrest_sat⟩ := ih delE' hlen' hsub' (by omega)
      refine ⟨j :: rest, by simp [hrest_len], ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hr
        · omega
        · exact hrest_le c hr
      · simpa [List.foldl_cons, delE'] using hrest_sat

private theorem computableInPolyTime_localStep :
    ComputableInPolyTime
      (fun p : ((EncodedHypergraph × ℕ) × List Bool) × ℕ ↦ localStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encEncodedHypergraph encUnary) encBits) encUnary) encBits := by
  unfold localStep
  let encHb := encPair encEncodedHypergraph encUnary
  let encHbB := encPair encHb encBits
  let encP := encPair encHbB encUnary
  have hH : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × ℕ) × List Bool) × ℕ ↦ p.1.1.1)
      encP encEncodedHypergraph :=
    (ComputableInPolyTime.fst encEncodedHypergraph encUnary).comp
      ((ComputableInPolyTime.fst encHb encBits).comp (ComputableInPolyTime.fst encHbB encUnary))
  have hb' : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × ℕ) × List Bool) × ℕ ↦ p.1.1.2) encP encUnary :=
    (ComputableInPolyTime.snd encEncodedHypergraph encUnary).comp
      ((ComputableInPolyTime.fst encHb encBits).comp (ComputableInPolyTime.fst encHbB encUnary))
  have hdelE : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × ℕ) × List Bool) × ℕ ↦ p.1.2) encP encBits :=
    (ComputableInPolyTime.snd encHb encBits).comp (ComputableInPolyTime.fst encHbB encUnary)
  have hvs := computableInPolyTime_distinctVerts.comp hH
  let encPV := encPair encP encNat
  have hactV : ComputableInPolyTime
      (fun q : (((EncodedHypergraph × ℕ) × List Bool) × ℕ) × ℕ ↦
        activeIncColors q.1.1.1.1 q.1.1.2 q.2)
      encPV (encList encNat) :=
    computableInPolyTime_activeIncColors.comp
      (((hH.comp (ComputableInPolyTime.fst encP encNat)).prod
        (hdelE.comp (ComputableInPolyTime.fst encP encNat))).prod
        (ComputableInPolyTime.snd encP encNat))
  have hlt : ComputableInPolyTime
      (fun q : (((EncodedHypergraph × ℕ) × List Bool) × ℕ) × ℕ ↦
        decide (q.1.1.1.2 < (activeIncColors q.1.1.1.1 q.1.1.2 q.2).length))
      encPV encBool :=
    ComputableInPolyTime.unary_lt' (hb'.comp (ComputableInPolyTime.fst encP encNat))
      ((ComputableInPolyTime.length_list encNat).comp hactV)
  have hbad := ComputableInPolyTime.filterWithInput
    (test := fun (p : ((EncodedHypergraph × ℕ) × List Bool) × ℕ) (v : ℕ) ↦
      decide (p.1.1.2 < (activeIncColors p.1.1.1 p.1.2 v).length))
    hvs hlt
  have hcond := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encNat).comp hbad) (.const 0)
  have hv := (ComputableInPolyTime.headD (encA := encNat) 0).comp hbad
  have hact_v : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × ℕ) × List Bool) × ℕ ↦
        activeIncColors p.1.1.1 p.1.2
          (((distinctVerts p.1.1.1).filter fun v ↦
            decide (p.1.1.2 < (activeIncColors p.1.1.1 p.1.2 v).length)).headD 0))
      encP (encList encNat) :=
    computableInPolyTime_activeIncColors.comp ((hH.prod hdelE).prod hv)
  have hc := ComputableInPolyTime.listGetDWithInput hact_v
    (ComputableInPolyTime.snd encHbB encUnary) 0
  have he := computableInPolyTime_firstEdgeOfColor.comp (((hH.prod hdelE).prod hv).prod hc)
  have hset := computableInPolyTime_setBit.comp (hdelE.prod he)
  exact ComputableInPolyTime.ite' hcond hdelE hset

private theorem computableInPolyTime_localSearchPadded :
    ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ localSearchPadded p.1 p.2)
      (encPair encECCInstance encUnary) encBool := by
  let encP := encPair encECCInstance encUnary
  have hH : ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ p.1.graph)
      encP encEncodedHypergraph :=
    computableInPolyTime_eccInstance_graph (ComputableInPolyTime.fst encECCInstance encUnary)
  have ht : ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ p.1.t) encP encNat :=
    computableInPolyTime_eccInstance_t (ComputableInPolyTime.fst encECCInstance encUnary)
  have hb : ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ p.1.b) encP encNat :=
    computableInPolyTime_eccInstance_b (ComputableInPolyTime.fst encECCInstance encUnary)
  have hm : ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ p.1.graph.edges.length)
      encP encUnary :=
    (ComputableInPolyTime.length_list encColoredEdge).comp
      (computableInPolyTime_encodedHypergraph_edges hH)
  have hm_bin := ComputableInPolyTime.unary_to_binary.comp hm
  have hcond1 := ComputableInPolyTime.binary_le' hm_bin ht
  have hcond2 := ComputableInPolyTime.binary_le' hm_bin hb
  let encQ := encPair encP encUnary
  have hH_q := hH.comp (ComputableInPolyTime.fst encP encUnary)
  have ht_q := ht.comp (ComputableInPolyTime.fst encP encUnary)
  have hb_q := hb.comp (ComputableInPolyTime.fst encP encUnary)
  have hm_q := hm.comp (ComputableInPolyTime.fst encP encUnary)
  have ht'_q := ComputableInPolyTime.binary_min_unary' hm_q ht_q
  have hb'_q := ComputableInPolyTime.binary_min_unary' hm_q hb_q
  have hw_q : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦ (min q.1.1.graph.edges.length q.1.1.b + 1).size)
      encQ encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hb'_q (.const 1)))
  have hcs := computableInPolyTime_unpackChoices ht'_q hw_q hb'_q
    (ComputableInPolyTime.snd encP encUnary)
  have hinit : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦ List.replicate q.1.1.graph.edges.length false)
      encQ encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hm_q (.const false))
  have hfold : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        (unpackChoices (min q.1.1.graph.edges.length q.1.1.t)
          (min q.1.1.graph.edges.length q.1.1.b + 1).size
          (min q.1.1.graph.edges.length q.1.1.b) q.2).foldl
          (localStep (q.1.1.graph, min q.1.1.graph.edges.length q.1.1.b))
          (List.replicate q.1.1.graph.edges.length false))
      encQ encBits :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun q : (ECCInstance × ℕ) × ℕ ↦ (q.1.1.graph, min q.1.1.graph.edges.length q.1.1.b))
      (step := localStep)
      (hH_q.prod hb'_q) hcs hinit computableInPolyTime_localStep (.const 0)
      fun _ st c _ ↦ by simp [encBits, length_localStep]
  have hcand : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        canSatisfyLocalBool q.1.1.graph
          ((unpackChoices (min q.1.1.graph.edges.length q.1.1.t)
            (min q.1.1.graph.edges.length q.1.1.b + 1).size
            (min q.1.1.graph.edges.length q.1.1.b) q.2).foldl
            (localStep (q.1.1.graph, min q.1.1.graph.edges.length q.1.1.b))
            (List.replicate q.1.1.graph.edges.length false))
          q.1.1.b)
      encQ encBool :=
    computableInPolyTime_canSatisfyLocalBool.comp ((hH_q.prod hfold).prod hb_q)
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun (p : ECCInstance × ℕ) (r : ℕ) ↦
      canSatisfyLocalBool p.1.graph
        ((unpackChoices (min p.1.graph.edges.length p.1.t)
          (min p.1.graph.edges.length p.1.b + 1).size
          (min p.1.graph.edges.length p.1.b) r).foldl
          (localStep (p.1.graph, min p.1.graph.edges.length p.1.b))
          (List.replicate p.1.graph.edges.length false))
        p.1.b)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encECCInstance encUnary)) hcand
  unfold localSearchPadded
  exact ComputableInPolyTime.ite' hcond1 (.const true)
    (ComputableInPolyTime.ite' hcond2 (.const true) hany)

/-- **Theorem 5.4**: `LocalECC` is fixed-parameter tractable (`FPT`) with respect to `t + b`. -/
theorem LocalECC_mem_FPT : LocalECC ∈ FPT encECCInstance (fun x ↦ x.t + x.b) := by
  have hν : ComputableInPolyTime localPadExp encECCInstance encUnary := by
    unfold localPadExp
    have hm : ComputableInPolyTime (fun x : ECCInstance ↦ x.graph.edges.length)
        encECCInstance encUnary :=
      (ComputableInPolyTime.length_list encColoredEdge).comp
        (computableInPolyTime_encodedHypergraph_edges
          (computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'))
    have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
    have hb := computableInPolyTime_eccInstance_b ComputableInPolyTime.id'
    have ht' := ComputableInPolyTime.binary_min_unary' hm ht
    have hb' := ComputableInPolyTime.binary_min_unary' hm hb
    have hw := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hb' (.const 1)))
    exact ComputableInPolyTime.unary_mul' ht' hw
  refine mem_FPT_of_pad (F := fun k ↦ k * (k + 1).size)
    computableInPolyTime_localSearchPadded hν (fun x ↦ ?_) (fun x ↦ ?_)
  · unfold localPadExp
    have h1 : min x.graph.edges.length x.t ≤ x.t + x.b :=
      (Nat.min_le_right _ _).trans (Nat.le_add_right _ _)
    have h2 : min x.graph.edges.length x.b + 1 ≤ x.t + x.b + 1 :=
      Nat.add_le_add_right ((Nat.min_le_right _ _).trans (Nat.le_add_left _ _)) 1
    exact Nat.mul_le_mul h1 (Nat.size_le_size h2)
  · rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges]
    unfold localSearchPadded localPadExp
    dsimp only
    by_cases hmt : x.graph.edges.length ≤ x.t
    · simp only [decide_eq_true hmt, ↓reduceIte, iff_true]
      have hsub : Finset.univ ⊆ x.graph.toEdgeColoredHypergraph.edges := by
        rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]
      exact ⟨Finset.univ, hsub, by simpa using hmt, canSatisfyLocal_deleteEdges_univ _ _⟩
    · simp only [decide_eq_false hmt, Bool.false_eq_true, ↓reduceIte]
      by_cases hmb : x.graph.edges.length ≤ x.b
      · simp only [decide_eq_true hmb, ↓reduceIte, iff_true]
        refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
        rw [EdgeColoredHypergraph.canSatisfyLocal_iff]
        intro v _
        have hdeg : (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v ≤
            x.graph.edges.length := by
          rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
          have hsub : (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).incColors v ⊆
              Finset.univ.image (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).color := by
            intro c hc
            obtain ⟨e, -, -, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
            exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        omega
      · simp only [decide_eq_false hmb, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
          List.mem_range, canSatisfyLocalBool_eq_true_iff]
        have ht'_eq : min x.graph.edges.length x.t = x.t := Nat.min_eq_right (by omega)
        have hb'_eq : min x.graph.edges.length x.b = x.b := Nat.min_eq_right (by omega)
        constructor
        · rintro ⟨X, -, hXt, hsat⟩
          obtain ⟨cs, hcs_len, hcs_le, hcs_sat⟩ :=
            exists_localChoices x.graph x.b X hsat x.t (List.replicate x.graph.edges.length false)
              List.length_replicate
              (by
                intro e he
                rw [mem_maskToEdgeSet_iff, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simp), List.getElem_replicate] at he
                simp at he)
              (by simp [List.count_replicate, hXt])
          have hcap : x.b < 2 ^ (x.b + 1).size :=
            Nat.lt_trans (Nat.lt_succ_self x.b) (Nat.lt_size_self (x.b + 1))
          obtain ⟨r, hr_lt, hcs_eq⟩ := exists_unpackChoices_eq hcap cs hcs_len hcs_le
          refine ⟨r, by simpa [ht'_eq, hb'_eq] using hr_lt, ?_⟩
          rw [ht'_eq, hb'_eq, hcs_eq]
          exact (canSatisfyLocalBool_eq_true_iff _ _ _).1 hcs_sat
        · rintro ⟨r, -, hsat⟩
          let finalDelE :=
            (unpackChoices (min x.graph.edges.length x.t)
              (min x.graph.edges.length x.b + 1).size
              (min x.graph.edges.length x.b) r).foldl
              (localStep (x.graph, min x.graph.edges.length x.b))
              (List.replicate x.graph.edges.length false)
          have hsub : maskToEdgeSet x.graph finalDelE ⊆ x.graph.toEdgeColoredHypergraph.edges := by
            rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _
          have hcard : (maskToEdgeSet x.graph finalDelE).card ≤ x.t := by
            have h1 := card_maskToEdgeSet_le_count x.graph finalDelE
            have h2 := count_foldl_localStep_le (x.graph, min x.graph.edges.length x.b)
              (unpackChoices (min x.graph.edges.length x.t)
                (min x.graph.edges.length x.b + 1).size
                (min x.graph.edges.length x.b) r)
              (List.replicate x.graph.edges.length false)
            rw [List.count_replicate, length_unpackChoices] at h2
            simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, zero_add] at h2
            change finalDelE.count true ≤ min x.graph.edges.length x.t at h2
            omega
          exact ⟨maskToEdgeSet x.graph finalDelE, hsub, hcard, hsat⟩

end Theorem54

/-! ### Theorem 5.6 (`thm:recc-fpt`): `RobustECC` is in `FPT` with respect to `t + b` -/

section Theorem56

/-- List of undeleted vertex indices `vi < (distinctVerts H).length` that currently have a Robust
ECC conflict (`≥ 2` active incident colors). -/
private def robustConflictVerts (H : EncodedHypergraph) (delE delV : List Bool) : List ℕ :=
  (List.range (distinctVerts H).length).filter fun vi ↦
    !(delV.getD vi false) &&
      decide (2 ≤ (activeIncColors H delE ((distinctVerts H).getD vi 0)).length)

/-- One 3-way branching step for Theorem 5.6 on state `(delE, delV)`:
`0`: delete `e₁`, `1`: delete `e₂`, `≥ 2`: delete vertex `vi`. -/
private def robustStep (H : EncodedHypergraph) (st : List Bool × List Bool) (choice : ℕ) :
    List Bool × List Bool :=
  let bad := robustConflictVerts H st.1 st.2
  if bad.length == 0 then st
  else
    let vi := bad.headD 0
    let v := (distinctVerts H).getD vi 0
    let act := activeIncColors H st.1 v
    let c₁ := act.getD 0 0
    let c₂ := act.getD 1 0
    if choice == 0 then (setBit st.1 (firstEdgeOfColor H st.1 v c₁), st.2)
    else if choice == 1 then (setBit st.1 (firstEdgeOfColor H st.1 v c₂), st.2)
    else (st.1, setBit st.2 vi)

/-- Padding exponent for Theorem 5.6: `2 * (min m t + min |V| b)`. -/
private def robustPadExp (x : ECCInstance) : ℕ :=
  2 * (min x.graph.edges.length x.t + min (distinctVerts x.graph).length x.b)

/-- Padded Theorem 5.6 decider simulating all `N` paths of length `t' + b'`. -/
private def robustSearchPadded (x : ECCInstance) (N : ℕ) : Bool :=
  let H := x.graph
  let m := H.edges.length
  let nV := (distinctVerts H).length
  if decide (m ≤ x.t) then true
  else if decide (nV ≤ x.b) then true
  else
    let t' := min m x.t
    let b' := min nV x.b
    (List.range N).any fun r ↦
      let cs := unpackChoices (t' + b') 2 3 r
      let initSt := (List.replicate m false, List.replicate nV false)
      let finalSt := cs.foldl (robustStep H) initSt
      decide (finalSt.1.count true ≤ t') && decide (finalSt.2.count true ≤ b') &&
        ((robustConflictVerts H finalSt.1 finalSt.2).length == 0)

private theorem length_robustStep (H : EncodedHypergraph) (st : List Bool × List Bool)
    (choice : ℕ) :
    (robustStep H st choice).1.length = st.1.length ∧
      (robustStep H st choice).2.length = st.2.length := by
  unfold robustStep
  dsimp only
  split_ifs <;> simp [length_setBit]

private theorem robust_sound_of_no_conflict (H : EncodedHypergraph)
    {delE delV : List Bool} {b : ℕ}
    (hlenV : delV.length = (distinctVerts H).length)
    (hcnt : delV.count true ≤ b)
    (hno : (robustConflictVerts H delE delV).length = 0) :
    (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).CanSatisfyRobust b := by
  have hne : (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne]
  let V := distinctVerts H
  let X := maskToEdgeSet H delE
  let delVSet : Finset (Fin V.length) :=
    Finset.univ.filter fun vi : Fin V.length ↦ delV.getD vi.1 false = true
  have hdelV_card : delVSet.card = delV.count true := by
    rw [count_true_eq_card_fin]
    let e : Fin V.length ≃ Fin delV.length := Fin.castOrderIso hlenV.symm |>.toEquiv
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [e] using hi
    · intro _ _ _ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, by simp⟩
      simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [e] using hj
  have hsub : @Finset.filter ℕ
      (fun v ↦ 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v)
      (Classical.decPred _) (H.toEdgeColoredHypergraph.deleteEdges X).verts ⊆
      delVSet.image fun vi : Fin V.length ↦ V[vi] := by
    intro v hv
    rw [@Finset.mem_filter _ _ (Classical.decPred _), EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
    obtain ⟨vi, hvi, rfl⟩ := List.getElem_of_mem (mem_distinctVerts.2 hv.1)
    refine Finset.mem_image.2 ⟨⟨vi, hvi⟩, ?_, rfl⟩
    simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnt
    have hfalse : delV.getD vi false = false := by
      cases h : delV.getD vi false <;> simp_all
    have hVget : V.getD vi 0 = V[vi]'hvi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]
    have h2 : 2 ≤ (activeIncColors H delE (V.getD vi 0)).length := by
      rw [hVget, length_activeIncColors_eq_chromaticDegree hv.1]
      exact hv.2
    have hmem : vi ∈ robustConflictVerts H delE delV :=
      List.mem_filter.2 ⟨List.mem_range.2 hvi, by
        rw [hfalse, decide_eq_true h2]; rfl⟩
    have hpos := List.length_pos_of_mem hmem
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by omega))

private theorem exists_robustChoices (H : EncodedHypergraph) (t b : ℕ)
    (X : Finset (Fin H.edges.length)) (hXt : X.card ≤ t)
    (hsat : (H.toEdgeColoredHypergraph.deleteEdges X).CanSatisfyRobust b) :
    ∃ cs : List ℕ, cs.length = t + b ∧ (∀ c ∈ cs, c ≤ 3) ∧
      let st := cs.foldl (robustStep H)
        (List.replicate H.edges.length false, List.replicate (distinctVerts H).length false)
      st.1.count true ≤ t ∧ st.2.count true ≤ b ∧
        (robustConflictVerts H st.1 st.2).length = 0 := by
  classical
  have hne : (H.toEdgeColoredHypergraph.deleteEdges X).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne] at hsat
  let V := distinctVerts H
  let targetV : Finset (Fin V.length) :=
    Finset.univ.filter fun vi : Fin V.length ↦
      2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree V[vi]
  have htargetV_card : targetV.card ≤ b := by
    have himg : targetV.image (fun vi : Fin V.length ↦ V[vi]) =
        @Finset.filter ℕ
          (fun v ↦ 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v)
          (Classical.decPred _) (H.toEdgeColoredHypergraph.deleteEdges X).verts := by
      ext v
      rw [@Finset.mem_filter _ _ (Classical.decPred _), EdgeColoredHypergraph.deleteEdges_verts,
        EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨vi, hvi, rfl⟩
        simp only [targetV, Finset.mem_filter, Finset.mem_univ, true_and] at hvi
        exact ⟨mem_distinctVerts.1 (List.getElem_mem vi.isLt), hvi⟩
      · rintro ⟨hvV, h2⟩
        obtain ⟨vi, hvi, rfl⟩ := List.getElem_of_mem (mem_distinctVerts.2 hvV)
        exact ⟨⟨vi, hvi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
    have hinj : Function.Injective (fun vi : Fin V.length ↦ V[vi]) := fun a b hab ↦
      Fin.ext ((List.Nodup.getElem_inj_iff (nodup_distinctVerts H)).1 hab)
    rw [← Finset.card_image_of_injective targetV hinj, himg]
    exact hsat
  let delVSet : List Bool → Finset (Fin V.length) := fun delV ↦
    Finset.univ.filter fun vi : Fin V.length ↦ delV.getD vi.1 false = true
  have hdelVSet_card : ∀ delV : List Bool, delV.length = V.length →
      (delVSet delV).card = delV.count true := by
    intro delV hlen
    rw [count_true_eq_card_fin]
    let e : Fin V.length ≃ Fin delV.length := Fin.castOrderIso hlen.symm |>.toEquiv
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [e] using hi
    · intro _ _ _ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, by simp⟩
      simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [e] using hj
  have hmain : ∀ (steps : ℕ) (st : List Bool × List Bool),
      st.1.length = H.edges.length →
      st.2.length = V.length →
      maskToEdgeSet H st.1 ⊆ X →
      delVSet st.2 ⊆ targetV →
      X.card + targetV.card ≤ st.1.count true + st.2.count true + steps →
      ∃ cs : List ℕ, cs.length = steps ∧ (∀ c ∈ cs, c ≤ 3) ∧
        let st' := cs.foldl (robustStep H) st
        st'.1.count true ≤ t ∧ st'.2.count true ≤ b ∧
          (robustConflictVerts H st'.1 st'.2).length = 0 := by
    intro steps
    induction steps with
    | zero =>
      intro st hlen1 hlen2 hsubX hsubV hsum
      have h1 := card_maskToEdgeSet_eq_count H st.1 hlen1
      have h2 := hdelVSet_card st.2 hlen2
      have hleX : st.1.count true ≤ X.card := h1 ▸ Finset.card_le_card hsubX
      have hleV : st.2.count true ≤ targetV.card := h2 ▸ Finset.card_le_card hsubV
      have heqX : maskToEdgeSet H st.1 = X :=
        Finset.eq_of_subset_of_card_le hsubX (by omega)
      have heqV : delVSet st.2 = targetV :=
        Finset.eq_of_subset_of_card_le hsubV (by omega)
      refine ⟨[], rfl, by simp, by simp only [List.foldl_nil]; omega,
        by simp only [List.foldl_nil]; omega, ?_⟩
      simp only [List.foldl_nil]
      by_contra hpos
      have hne_bad : robustConflictVerts H st.1 st.2 ≠ [] := fun h ↦ hpos (by simp [h])
      obtain ⟨vi, hvi⟩ := List.exists_mem_of_ne_nil _ hne_bad
      obtain ⟨hvi_r, hprop⟩ := List.mem_filter.1 hvi
      rw [List.mem_range] at hvi_r
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hprop
      have hvV : V[vi]'hvi_r ∈ H.vertices := mem_distinctVerts.1 (List.getElem_mem hvi_r)
      have hVget : V.getD vi 0 = V[vi]'hvi_r := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi_r, Option.getD_some]
      have h2deg : 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree (V[vi]'hvi_r) := by
        rw [← heqX, ← length_activeIncColors_eq_chromaticDegree hvV, ← hVget]
        exact hprop.2
      have hmemT : (⟨vi, hvi_r⟩ : Fin V.length) ∈ targetV :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2deg⟩
      rw [← heqV] at hmemT
      have htrue : st.2.getD vi false = true := (Finset.mem_filter.1 hmemT).2
      rw [hprop.1] at htrue
      simp at htrue
    | succ k ih =>
      intro st hlen1 hlen2 hsubX hsubV hsum
      have h1 := card_maskToEdgeSet_eq_count H st.1 hlen1
      have h2 := hdelVSet_card st.2 hlen2
      have hleX : st.1.count true ≤ X.card := h1 ▸ Finset.card_le_card hsubX
      have hleV : st.2.count true ≤ targetV.card := h2 ▸ Finset.card_le_card hsubV
      by_cases hno : (robustConflictVerts H st.1 st.2).length = 0
      · have hstep0 : robustStep H st 0 = st := by
          unfold robustStep; dsimp only
          have hb0 : ((robustConflictVerts H st.1 st.2).length == 0) = true := beq_iff_eq.2 hno
          simp [hb0]
        have hnoop : ∀ n, ((List.replicate n 0).foldl (robustStep H) st) = st := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => simp only [List.replicate_succ, List.foldl_cons, hstep0, ihn]
        refine ⟨List.replicate (k + 1) 0, List.length_replicate,
          fun c hc ↦ by rw [(List.mem_replicate.1 hc).2]; decide, ?_⟩
        rw [hnoop (k + 1)]
        exact ⟨by omega, by omega, hno⟩
      · let bad := robustConflictVerts H st.1 st.2
        have hbad_ne : bad ≠ [] := fun h ↦ hno (by simp [bad, h])
        let vi := bad.headD 0
        have hvi_bad : vi ∈ bad := by
          cases h : bad with
          | nil => exact (hbad_ne h).elim
          | cons a tl => simp [vi, h]
        obtain ⟨hvi_r, hprop⟩ := List.mem_filter.1 hvi_bad
        rw [List.mem_range] at hvi_r
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hprop
        have hvV : V[vi]'hvi_r ∈ H.vertices := mem_distinctVerts.1 (List.getElem_mem hvi_r)
        have hVget : V.getD vi 0 = V[vi]'hvi_r := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi_r, Option.getD_some]
        let act := activeIncColors H st.1 (V[vi]'hvi_r)
        have hact_len : 2 ≤ act.length := by
          change 2 ≤ (activeIncColors H st.1 (V[vi]'hvi_r)).length
          rw [← hVget]
          exact hprop.2
        have h0lt : 0 < act.length := by omega
        have h1lt : 1 < act.length := by omega
        let c₁ := act.getD 0 0
        let c₂ := act.getD 1 0
        have hc₁_eq : c₁ = act[0]'h0lt := by
          dsimp only [c₁]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt, Option.getD_some]
        have hc₂_eq : c₂ = act[1]'h1lt := by
          dsimp only [c₂]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some]
        have hc_ne : c₁ ≠ c₂ := by
          rw [hc₁_eq, hc₂_eq]
          intro heq
          have := (List.Nodup.getElem_inj_iff (nodup_activeIncColors H st.1 (V[vi]'hvi_r))).1 heq
          omega
        obtain ⟨he₁_lt, he₁_false, he₁_inc, he₁_col⟩ :=
          firstEdgeOfColor_spec hvV (hc₁_eq ▸ List.getElem_mem h0lt)
        obtain ⟨he₂_lt, he₂_false, he₂_inc, he₂_col⟩ :=
          firstEdgeOfColor_spec hvV (hc₂_eq ▸ List.getElem_mem h1lt)
        have hbne : (bad.length == 0) = false := beq_false_of_ne hno
        have hstep_ok : ∀ (ch : ℕ), ch ≤ 3 →
            maskToEdgeSet H (robustStep H st ch).1 ⊆ X →
            delVSet (robustStep H st ch).2 ⊆ targetV →
            (robustStep H st ch).1.count true + (robustStep H st ch).2.count true =
              st.1.count true + st.2.count true + 1 →
            ∃ cs : List ℕ, cs.length = k + 1 ∧ (∀ c ∈ cs, c ≤ 3) ∧
              let st' := cs.foldl (robustStep H) st
              st'.1.count true ≤ t ∧ st'.2.count true ≤ b ∧
                (robustConflictVerts H st'.1 st'.2).length = 0 := by
          intro ch hch hsubX' hsubV' hinc
          have hlens := length_robustStep H st ch
          obtain ⟨rest, hrest_len, hrest_le, hrest_res⟩ := ih (robustStep H st ch)
            (hlens.1.trans hlen1) (hlens.2.trans hlen2) hsubX' hsubV' (by omega)
          refine ⟨ch :: rest, by simp [hrest_len], ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hr
            · exact hch
            · exact hrest_le c hr
          · simpa [List.foldl_cons] using hrest_res
        by_cases he1X : (⟨firstEdgeOfColor H st.1 (V[vi]'hvi_r) c₁, he₁_lt⟩ :
            Fin H.edges.length) ∈ X
        · have hst0 : robustStep H st 0 =
              (setBit st.1 (firstEdgeOfColor H st.1 (V[vi]'hvi_r) c₁), st.2) := by
            unfold robustStep; dsimp only
            simp only [show robustConflictVerts H st.1 st.2 = bad from rfl, hbne,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
              show bad.headD 0 = vi from rfl, show distinctVerts H = V from rfl, hVget]
            rfl
          refine hstep_ok 0 (by decide) ?_ (by rw [hst0]; exact hsubV) ?_
          · rw [hst0]
            intro e he
            rw [mem_maskToEdgeSet_iff, getD_setBit] at he
            split_ifs at he with hm
            · exact (Fin.ext hm.1 : e = ⟨_, he₁_lt⟩) ▸ he1X
            · exact hsubX (mem_maskToEdgeSet_iff.2 he)
          · rw [hst0, count_setBit_of_false st.1 (hlen1 ▸ he₁_lt) he₁_false]
            dsimp only; omega
        · by_cases he2X : (⟨firstEdgeOfColor H st.1 (V[vi]'hvi_r) c₂, he₂_lt⟩ :
              Fin H.edges.length) ∈ X
          · have hst1 : robustStep H st 1 =
                (setBit st.1 (firstEdgeOfColor H st.1 (V[vi]'hvi_r) c₂), st.2) := by
              unfold robustStep; dsimp only
              simp only [show robustConflictVerts H st.1 st.2 = bad from rfl, hbne,
                Bool.false_eq_true, ↓reduceIte, show (1 == 0) = false from rfl, beq_self_eq_true,
                show bad.headD 0 = vi from rfl, show distinctVerts H = V from rfl, hVget]
              rfl
            refine hstep_ok 1 (by decide) ?_ (by rw [hst1]; exact hsubV) ?_
            · rw [hst1]
              intro e he
              rw [mem_maskToEdgeSet_iff, getD_setBit] at he
              split_ifs at he with hm
              · exact (Fin.ext hm.1 : e = ⟨_, he₂_lt⟩) ▸ he2X
              · exact hsubX (mem_maskToEdgeSet_iff.2 he)
            · rw [hst1, count_setBit_of_false st.1 (hlen1 ▸ he₂_lt) he₂_false]
              dsimp only; omega
          · -- Neither `e₁` nor `e₂` is in `X`, so `c₁, c₂ ∈ (H \ X).incColors V[vi]`.
            have h01 : ({c₁, c₂} : Finset ℕ) ⊆
                (H.toEdgeColoredHypergraph.deleteEdges X).incColors (V[vi]'hvi_r) := by
              intro c hc
              rw [EdgeColoredHypergraph.mem_incColors_iff]
              rcases Finset.mem_insert.1 hc with rfl | hc'
              · let e : Fin H.edges.length := ⟨_, he₁_lt⟩
                have he_mem : e ∈ H.toEdgeColoredHypergraph.edges := by
                  rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
                have he_del : e ∈ (H.toEdgeColoredHypergraph.deleteEdges X).edges :=
                  (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨he_mem, he1X⟩
                refine ⟨e, he_del, ?_, ?_⟩
                · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
                    EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
                  exact ⟨he₁_inc, hvV⟩
                · rw [EdgeColoredHypergraph.deleteEdges_color,
                    EncodedHypergraph.toEdgeColoredHypergraph_color]
                  exact he₁_col
              · rw [Finset.mem_singleton.1 hc']
                let e : Fin H.edges.length := ⟨_, he₂_lt⟩
                have he_mem : e ∈ H.toEdgeColoredHypergraph.edges := by
                  rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
                have he_del : e ∈ (H.toEdgeColoredHypergraph.deleteEdges X).edges :=
                  (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨he_mem, he2X⟩
                refine ⟨e, he_del, ?_, ?_⟩
                · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
                    EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
                  exact ⟨he₂_inc, hvV⟩
                · rw [EdgeColoredHypergraph.deleteEdges_color,
                    EncodedHypergraph.toEdgeColoredHypergraph_color]
                  exact he₂_col
            have hdeg2 : 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree
                (V[vi]'hvi_r) := by
              rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
              calc 2 = ({c₁, c₂} : Finset ℕ).card := (Finset.card_pair hc_ne).symm
                _ ≤ ((H.toEdgeColoredHypergraph.deleteEdges X).incColors (V[vi]'hvi_r)).card :=
                  Finset.card_le_card h01
            have hvi_T : (⟨vi, hvi_r⟩ : Fin V.length) ∈ targetV :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hdeg2⟩
            have hst2 : robustStep H st 2 = (st.1, setBit st.2 vi) := by
              unfold robustStep; dsimp only; simp [bad, hbne, vi]
            refine hstep_ok 2 (by decide) (by rw [hst2]; exact hsubX) ?_ ?_
            · rw [hst2]
              intro u hu
              simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and, getD_setBit] at hu
              split_ifs at hu with hm
              · exact (Fin.ext hm.1 : u = ⟨vi, hvi_r⟩) ▸ hvi_T
              · exact hsubV (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
            · rw [hst2, count_setBit_of_false st.2 (hlen2 ▸ hvi_r) hprop.1]; dsimp only; omega
  exact hmain (t + b)
    (List.replicate H.edges.length false, List.replicate V.length false)
    List.length_replicate List.length_replicate
    (by
      intro e he
      rw [mem_maskToEdgeSet_iff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp), List.getElem_replicate] at he
      simp at he)
    (by
      intro u hu
      simp only [delVSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        List.getElem_replicate] at hu
      simp at hu)
    (by
      dsimp only
      rw [List.count_replicate, List.count_replicate]
      simp; omega)

private theorem computableInPolyTime_robustConflictVerts :
    ComputableInPolyTime
      (fun p : EncodedHypergraph × (List Bool × List Bool) ↦
        robustConflictVerts p.1 p.2.1 p.2.2)
      (encPair encEncodedHypergraph (encPair encBits encBits)) (encList encUnary) := by
  unfold robustConflictVerts
  let encSt := encPair encBits encBits
  let encHSt := encPair encEncodedHypergraph encSt
  let encQ := encPair encHSt encUnary
  have hH := ComputableInPolyTime.fst encEncodedHypergraph encSt
  have hrng := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_distinctVerts.comp hH))
  have hH_q := hH.comp (ComputableInPolyTime.fst encHSt encUnary)
  have hst_q := (ComputableInPolyTime.snd encEncodedHypergraph encSt).comp
    (ComputableInPolyTime.fst encHSt encUnary)
  have hdelE_q := (ComputableInPolyTime.fst encBits encBits).comp hst_q
  have hdelV_q := (ComputableInPolyTime.snd encBits encBits).comp hst_q
  have hvi_q := ComputableInPolyTime.snd encHSt encUnary
  have hnot := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput hdelV_q hvi_q false)
  have hv_q := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_distinctVerts.comp hH_q) hvi_q 0
  have hact_len := (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_activeIncColors.comp ((hH_q.prod hdelE_q).prod hv_q))
  have h2le := ComputableInPolyTime.unary_le' (.const 2) hact_len
  exact ComputableInPolyTime.filterWithInput
    (test := fun (p : EncodedHypergraph × (List Bool × List Bool)) (vi : ℕ) ↦
      !(p.2.2.getD vi false) &&
        decide (2 ≤ (activeIncColors p.1 p.2.1 ((distinctVerts p.1).getD vi 0)).length))
    hrng (ComputableInPolyTime.bool_and' hnot h2le)

private theorem computableInPolyTime_robustStep :
    ComputableInPolyTime
      (fun p : (EncodedHypergraph × (List Bool × List Bool)) × ℕ ↦
        robustStep p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph (encPair encBits encBits)) encUnary)
      (encPair encBits encBits) := by
  unfold robustStep
  let encSt := encPair encBits encBits
  let encHSt := encPair encEncodedHypergraph encSt
  have hHSt := ComputableInPolyTime.fst encHSt encUnary
  have hH := (ComputableInPolyTime.fst encEncodedHypergraph encSt).comp hHSt
  have hst := (ComputableInPolyTime.snd encEncodedHypergraph encSt).comp hHSt
  have hdelE := (ComputableInPolyTime.fst encBits encBits).comp hst
  have hdelV := (ComputableInPolyTime.snd encBits encBits).comp hst
  have hch := ComputableInPolyTime.snd encHSt encUnary
  have hbad := computableInPolyTime_robustConflictVerts.comp hHSt
  have hcond := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encUnary).comp hbad) (.const 0)
  have hvi := (ComputableInPolyTime.headD (encA := encUnary) 0).comp hbad
  have hv := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_distinctVerts.comp hH) hvi 0
  have hact := computableInPolyTime_activeIncColors.comp ((hH.prod hdelE).prod hv)
  have hc₁ := ComputableInPolyTime.listGetDWithInput hact (.const 0) 0
  have hc₂ := ComputableInPolyTime.listGetDWithInput hact (.const 1) 0
  have he₁ := computableInPolyTime_firstEdgeOfColor.comp (((hH.prod hdelE).prod hv).prod hc₁)
  have he₂ := computableInPolyTime_firstEdgeOfColor.comp (((hH.prod hdelE).prod hv).prod hc₂)
  have hbr0 := (computableInPolyTime_setBit.comp (hdelE.prod he₁)).prod hdelV
  have hbr1 := (computableInPolyTime_setBit.comp (hdelE.prod he₂)).prod hdelV
  have hbr2 := hdelE.prod (computableInPolyTime_setBit.comp (hdelV.prod hvi))
  exact ComputableInPolyTime.ite' hcond hst
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hch (.const 0)) hbr0
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hch (.const 1)) hbr1 hbr2))

private theorem computableInPolyTime_robustSearchPadded :
    ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ robustSearchPadded p.1 p.2)
      (encPair encECCInstance encUnary) encBool := by
  let encP := encPair encECCInstance encUnary
  let encQ := encPair encP encUnary
  let encSt := encPair encBits encBits
  have hH := computableInPolyTime_eccInstance_graph
    (ComputableInPolyTime.fst encECCInstance encUnary)
  have ht := computableInPolyTime_eccInstance_t
    (ComputableInPolyTime.fst encECCInstance encUnary)
  have hb := computableInPolyTime_eccInstance_b
    (ComputableInPolyTime.fst encECCInstance encUnary)
  have hm := (ComputableInPolyTime.length_list encColoredEdge).comp
    (computableInPolyTime_encodedHypergraph_edges hH)
  have hnV := (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_distinctVerts.comp hH)
  have hcond1 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hm) ht
  have hcond2 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hnV) hb
  have hH_q := hH.comp (ComputableInPolyTime.fst encP encUnary)
  have ht_q := ht.comp (ComputableInPolyTime.fst encP encUnary)
  have hb_q := hb.comp (ComputableInPolyTime.fst encP encUnary)
  have hm_q := hm.comp (ComputableInPolyTime.fst encP encUnary)
  have hnV_q := hnV.comp (ComputableInPolyTime.fst encP encUnary)
  have ht'_q := ComputableInPolyTime.binary_min_unary' hm_q ht_q
  have hb'_q := ComputableInPolyTime.binary_min_unary' hnV_q hb_q
  have hcs := computableInPolyTime_unpackChoices (ComputableInPolyTime.unary_add' ht'_q hb'_q)
    (.const 2) (.const 3) (ComputableInPolyTime.snd encP encUnary)
  have hinit : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        (List.replicate q.1.1.graph.edges.length false,
          List.replicate (distinctVerts q.1.1.graph).length false))
      encQ encSt :=
    (ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hm_q (.const false))).prod
      (ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hnV_q (.const false)))
  have hfold : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        (unpackChoices
          (min q.1.1.graph.edges.length q.1.1.t + min (distinctVerts q.1.1.graph).length q.1.1.b)
          2 3 q.2).foldl
          (robustStep q.1.1.graph)
          (List.replicate q.1.1.graph.edges.length false,
            List.replicate (distinctVerts q.1.1.graph).length false))
      encQ encSt :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun q : (ECCInstance × ℕ) × ℕ ↦ q.1.1.graph)
      (step := robustStep)
      hH_q hcs hinit computableInPolyTime_robustStep (.const 0)
      fun q st c _ ↦ by
        have hlen := length_robustStep q.1.1.graph st c
        simp only [encSt, length_encPair, encBits_apply, hlen.1, hlen.2, Nat.add_zero, le_refl]
  have hf1 := (ComputableInPolyTime.fst encBits encBits).comp hfold
  have hf2 := (ComputableInPolyTime.snd encBits encBits).comp hfold
  have hok1 := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.bitsCountWithInput hf1 (.const true)) ht'_q
  have hok2 := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.bitsCountWithInput hf2 (.const true)) hb'_q
  have hok3 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encUnary).comp
      (computableInPolyTime_robustConflictVerts.comp (hH_q.prod hfold)))
    (.const 0)
  have hcand : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        let st := (unpackChoices
          (min q.1.1.graph.edges.length q.1.1.t + min (distinctVerts q.1.1.graph).length q.1.1.b)
          2 3 q.2).foldl
          (robustStep q.1.1.graph)
          (List.replicate q.1.1.graph.edges.length false,
            List.replicate (distinctVerts q.1.1.graph).length false)
        decide (st.1.count true ≤ min q.1.1.graph.edges.length q.1.1.t) &&
          decide (st.2.count true ≤ min (distinctVerts q.1.1.graph).length q.1.1.b) &&
          ((robustConflictVerts q.1.1.graph st.1 st.2).length == 0))
      encQ encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hok1 hok2) hok3
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun (p : ECCInstance × ℕ) (r : ℕ) ↦
      let st := (unpackChoices
        (min p.1.graph.edges.length p.1.t + min (distinctVerts p.1.graph).length p.1.b)
        2 3 r).foldl
        (robustStep p.1.graph)
        (List.replicate p.1.graph.edges.length false,
          List.replicate (distinctVerts p.1.graph).length false)
      decide (st.1.count true ≤ min p.1.graph.edges.length p.1.t) &&
        decide (st.2.count true ≤ min (distinctVerts p.1.graph).length p.1.b) &&
        ((robustConflictVerts p.1.graph st.1 st.2).length == 0))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encECCInstance encUnary)) hcand
  unfold robustSearchPadded
  exact ComputableInPolyTime.ite' hcond1 (.const true)
    (ComputableInPolyTime.ite' hcond2 (.const true) hany)

/-- **Theorem 5.6 (`thm:recc-fpt`)**: `RobustECC` is fixed-parameter tractable (`FPT`) with
respect to `t + b`. -/
theorem RobustECC_mem_FPT : RobustECC ∈ FPT encECCInstance (fun x ↦ x.t + x.b) := by
  have hν : ComputableInPolyTime robustPadExp encECCInstance encUnary := by
    unfold robustPadExp
    have hH := computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'
    have hm := (ComputableInPolyTime.length_list encColoredEdge).comp
      (computableInPolyTime_encodedHypergraph_edges hH)
    have hnV := (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_distinctVerts.comp hH)
    have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
    have hb := computableInPolyTime_eccInstance_b ComputableInPolyTime.id'
    exact ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.binary_min_unary' hm ht)
        (ComputableInPolyTime.binary_min_unary' hnV hb))
  refine mem_FPT_of_pad (F := fun k ↦ 2 * k)
    computableInPolyTime_robustSearchPadded hν (fun x ↦ ?_) (fun x ↦ ?_)
  · unfold robustPadExp
    have h1 : min x.graph.edges.length x.t ≤ x.t := Nat.min_le_right _ _
    have h2 : min (distinctVerts x.graph).length x.b ≤ x.b := Nat.min_le_right _ _
    omega
  · rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges]
    unfold robustSearchPadded robustPadExp
    dsimp only
    by_cases hmt : x.graph.edges.length ≤ x.t
    · simp only [decide_eq_true hmt, ↓reduceIte, iff_true]
      have hsub : Finset.univ ⊆ x.graph.toEdgeColoredHypergraph.edges := by
        rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]
      exact ⟨Finset.univ, hsub, by simpa using hmt, canSatisfyRobust_deleteEdges_univ _ _⟩
    · simp only [decide_eq_false hmt, Bool.false_eq_true, ↓reduceIte]
      by_cases hvb : (distinctVerts x.graph).length ≤ x.b
      · simp only [decide_eq_true hvb, ↓reduceIte, iff_true]
        refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
        rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _
          (by rw [EdgeColoredHypergraph.deleteEdges_colors]; exact x.graph.colors_nonempty)]
        calc (@Finset.filter ℕ
              (fun v ↦ 2 ≤ (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v)
              (Classical.decPred _) (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).verts).card
            ≤ (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).verts.card :=
              Finset.card_le_card (@Finset.filter_subset _ _ (Classical.decPred _) _)
          _ = (distinctVerts x.graph).length := by
              rw [EdgeColoredHypergraph.deleteEdges_verts, ← toFinset_distinctVerts,
                List.toFinset_card_of_nodup (nodup_distinctVerts _)]
          _ ≤ x.b := hvb
      · simp only [decide_eq_false hvb, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have ht'_eq : min x.graph.edges.length x.t = x.t := Nat.min_eq_right (by omega)
        have hb'_eq : min (distinctVerts x.graph).length x.b = x.b := Nat.min_eq_right (by omega)
        constructor
        · rintro ⟨X, -, hXt, hsat⟩
          obtain ⟨cs, hcs_len, hcs_le, h1, h2, h3⟩ :=
            exists_robustChoices x.graph x.t x.b X hXt hsat
          obtain ⟨r, hr_lt, hcs_eq⟩ := exists_unpackChoices_eq (by decide : 3 < 2 ^ 2) cs hcs_len
            hcs_le
          refine ⟨r, by simpa [ht'_eq, hb'_eq, Nat.mul_comm] using hr_lt, ?_⟩
          rw [ht'_eq, hb'_eq, hcs_eq]
          exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨r, -, ⟨h1, h2⟩, h3⟩
          let cs := unpackChoices
            (min x.graph.edges.length x.t + min (distinctVerts x.graph).length x.b) 2 3 r
          let st := cs.foldl (robustStep x.graph)
            (List.replicate x.graph.edges.length false,
              List.replicate (distinctVerts x.graph).length false)
          have hlen_st : st.2.length = (distinctVerts x.graph).length := by
            have hinv : ∀ (l : List ℕ) (s : List Bool × List Bool),
                (l.foldl (robustStep x.graph) s).2.length = s.2.length := by
              intro l; induction l with
              | nil => intro s; rfl
              | cons c tl ih =>
                intro s; simp only [List.foldl_cons, ih, (length_robustStep _ _ _).2]
            rw [hinv, List.length_replicate]
          have hsub : maskToEdgeSet x.graph st.1 ⊆ x.graph.toEdgeColoredHypergraph.edges := by
            rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _
          have h1' : st.1.count true ≤ x.t := by
            change st.1.count true ≤ min x.graph.edges.length x.t at h1; omega
          have h2' : st.2.count true ≤ x.b := by
            change st.2.count true ≤ min (distinctVerts x.graph).length x.b at h2; omega
          exact ⟨maskToEdgeSet x.graph st.1, hsub,
            (card_maskToEdgeSet_le_count _ _).trans h1',
            robust_sound_of_no_conflict x.graph hlen_st h2' h3⟩

end Theorem56

end Papers.arxiv_2305_17598
