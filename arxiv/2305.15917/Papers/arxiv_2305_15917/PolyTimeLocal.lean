module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.PolyTimeBase
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Consistency Update Complexity (Lemma `lemma:local`, `main.tex:602-612`)

This module constructs the concrete bit-matrix algorithm `localConsistentUpdateMat` computing
`localConsistentUpdate` over an arbitrary variable subset `s : List ℕ`, and proves:
- `matToMrn_localConsistentUpdateMat`: exact agreement with `localConsistentUpdate`.
- `local_consistent_update_fpt`: `localConsistentUpdateMat` is computable in FPT time
  (`Cslib.Complexity.ComputableInFPTTime`) parameterized by `s.length`.
- `local_consistent_update_polyTime_fixed_k`: for every fixed subset size bound `k₀`, the
  bounded-size restriction `localConsistentUpdateMatBounded k₀` is computable in polynomial time
  (`ComputableInPolyTime`) and agrees with `localConsistentUpdate` whenever `s.length ≤ k₀`.
-/

public section

namespace Papers.arxiv_2305_15917

open Cslib.Complexity Turing.MultiTapeTM

private local instance instInhabitedRawPotInstanceLocal : Inhabited RawPotInstance :=
  ⟨figure1Instance⟩

/-! ### Base-4 Encoding of `k × k` Relational Networks -/

/-- Normalize a variable list `s` into a duplicate-free sorted list of elements `< n`. -/
public def subsetNorm (n : ℕ) (s : List ℕ) : List ℕ :=
  (List.range n).filter fun i => s.any fun w => w == i

private theorem subsetNorm_nodup (n : ℕ) (s : List ℕ) : (subsetNorm n s).Nodup :=
  List.nodup_range.filter _

private theorem mem_subsetNorm_iff (n : ℕ) (s : List ℕ) (i : ℕ) :
    i ∈ subsetNorm n s ↔ i < n ∧ i ∈ s := by
  simp [subsetNorm]

private theorem subsetNorm_length_le (n : ℕ) (s : List ℕ) :
    (subsetNorm n s).length ≤ s.length := by
  classical
  rw [← List.toFinset_card_of_nodup (subsetNorm_nodup n s)]
  have hsub : (subsetNorm n s).toFinset ⊆ s.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact ((mem_subsetNorm_iff n s x).mp hx).2
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le s)

/-- Read the 2-bit relation index `(a, b)` from a base-4 code on `k × k`. -/
@[expose]
public def codeRel (code k a b : ℕ) : ℕ :=
  (code >>> (2 * (a * k + b))) &&& 3

private theorem codeRel_lt_four (code k a b : ℕ) : codeRel code k a b < 4 := by
  unfold codeRel
  have h : (code >>> (2 * (a * k + b))) &&& 3 = (code >>> (2 * (a * k + b))) % 4 :=
    Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [h]
  exact Nat.mod_lt _ (by decide)

private def encodeBase4 (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => encodeBase4 v m + (v m % 4) * 4 ^ m

private theorem encodeBase4_lt (v : ℕ → ℕ) : ∀ m, encodeBase4 v m < 4 ^ m
  | 0 => by simp [encodeBase4]
  | m + 1 => by
    have ih := encodeBase4_lt v m
    have hmod : v m % 4 ≤ 3 := by have := Nat.mod_lt (v m) (by decide : 0 < 4); omega
    have hmul : (v m % 4) * 4 ^ m ≤ 3 * 4 ^ m := Nat.mul_le_mul_right _ hmod
    have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
    unfold encodeBase4
    omega

private theorem encodeBase4_read (v : ℕ → ℕ) :
    ∀ (m j : ℕ), j < m → ((encodeBase4 v m >>> (2 * j)) &&& 3) = v j % 4 := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have hshift : ∀ x, (x >>> (2 * j)) &&& 3 = (x / 4 ^ j) % 4 := fun x => by
      rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ (2 * j) = 4 ^ j by
        rw [pow_mul]; norm_num, Nat.and_two_pow_sub_one_eq_mod _ 2]
    rw [hshift]
    unfold encodeBase4
    by_cases hjm : j = m
    · subst hjm
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 4)),
        Nat.div_eq_of_lt (encodeBase4_lt v j), zero_add, Nat.mod_mod]
    · have hjlt : j < m := by omega
      have hdiv : 4 ^ m = 4 ^ j * (4 * 4 ^ (m - 1 - j)) := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
      have hq : (encodeBase4 v m + (v m % 4) * 4 ^ m) / 4 ^ j =
          encodeBase4 v m / 4 ^ j + (v m % 4) * 4 * 4 ^ (m - 1 - j) := by
        rw [hdiv, show (v m % 4) * (4 ^ j * (4 * 4 ^ (m - 1 - j))) =
          ((v m % 4) * 4 * 4 ^ (m - 1 - j)) * 4 ^ j by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
      rw [hq, show (v m % 4) * 4 * 4 ^ (m - 1 - j) =
          4 * ((v m % 4) * 4 ^ (m - 1 - j)) by ring,
        Nat.add_mul_mod_self_left, ← hshift]
      exact ih j hjlt

/-! ### Local Code Verification and Matrix Update -/

/-- Check whether `code` encodes a consistent `RelNet` on `sd` respecting matrix `M`. -/
public def checkLocalCode (n : ℕ) (M : List Bool) (sd : List ℕ) (code : ℕ) : Bool :=
  let k := sd.length
  ((List.range k).all fun a => codeRel code k a a == 3) &&
  ((List.range k).all fun a => (List.range k).all fun b =>
    codeRel code k b a == PotRel.invIdx (codeRel code k a b)) &&
  ((List.range k).all fun a => (List.range k).all fun b => (List.range k).all fun c =>
    triConsistent3 (codeRel code k a b) (codeRel code k a c) (codeRel code k b c)) &&
  ((List.range k).all fun a => (List.range k).all fun b =>
    matGet n M (sd.getD a 0) (sd.getD b 0) (codeRel code k a b))

/-- One step of scanning `code` from `0` to `4 ^ (k * k) - 1`. -/
private def localUpdateStep (n : ℕ) (M : List Bool) (sd : List ℕ) (st : ℕ × List Bool) :
    ℕ × List Bool :=
  let code := st.1
  let acc := st.2
  let k := sd.length
  let acc' :=
    if checkLocalCode n M sd code then
      buildMat n fun i j r =>
        matGet n acc i j r ||
        (sd.any (fun w => w == i) && sd.any (fun w => w == j) &&
          (codeRel code k (sd.idxOf i) (sd.idxOf j) == r))
    else acc
  (code + 1, acc')

/-- Initial accumulator for `localConsistentUpdateMat`: keeps `M` outside `sd × sd`, zeros
inside. -/
private def localUpdateInit (n : ℕ) (M : List Bool) (sd : List ℕ) : List Bool :=
  buildMat n fun i j r =>
    if sd.any (fun w => w == i) && sd.any (fun w => w == j) then false
    else matGet n M i j r

/-- Concrete bit-matrix algorithm for `localConsistentUpdate`. -/
public def localConsistentUpdateMat (n : ℕ) (M : List Bool) (s : List ℕ) : List Bool :=
  let sd := subsetNorm n s
  let k := sd.length
  ((localUpdateStep n M sd)^[4 ^ (k * k)] (0, localUpdateInit n M sd)).2

/-- Fixed-`k₀` bounded variant of `localConsistentUpdateMat`. -/
public def localConsistentUpdateMatBounded (k₀ n : ℕ) (M : List Bool) (s : List ℕ) : List Bool :=
  let sd := (subsetNorm n s).take k₀
  let k := sd.length
  ((localUpdateStep n M sd)^[4 ^ (k * k)] (0, localUpdateInit n M sd)).2

private theorem checkLocalCode_iff (n : ℕ) (M : List Bool) (sd : List ℕ)
    (hsd_lt : ∀ w ∈ sd, w < n) (hsd_nd : sd.Nodup) (code : ℕ) :
    let sSet : Set (Fin n) := { x | x.val ∈ sd }
    checkLocalCode n M sd code = true ↔
      ∃ g : RelNet sSet, IsConsistentRelNet g ∧ (∀ u v : sSet, g u v ∈ matToMrn n M u.1 v.1) ∧
        ∀ (a b : Fin sd.length),
          g ⟨⟨sd[a.val], hsd_lt _ (List.getElem_mem a.isLt)⟩, List.getElem_mem a.isLt⟩
            ⟨⟨sd[b.val], hsd_lt _ (List.getElem_mem b.isLt)⟩, List.getElem_mem b.isLt⟩ =
          PotRel.ofIdx (codeRel code sd.length a.val b.val) := by
  intro sSet
  unfold checkLocalCode
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hrefl, hsym⟩, htrans⟩, hmem⟩
    let idxOf : sSet → Fin sd.length := fun u => ⟨sd.idxOf u.1.val, List.idxOf_lt_length_of_mem u.2⟩
    let g : RelNet sSet := fun u v =>
      PotRel.ofIdx (codeRel code sd.length (idxOf u).val (idxOf v).val)
    have hidx_get : ∀ a : Fin sd.length,
        idxOf ⟨⟨sd[a.val], hsd_lt _ (List.getElem_mem a.isLt)⟩, List.getElem_mem a.isLt⟩ = a := by
      intro a; apply Fin.ext; exact List.Nodup.idxOf_getElem hsd_nd a.val a.isLt
    have hget_idx : ∀ u : sSet, sd.getD (idxOf u).val 0 = u.1.val := by
      intro u
      rw [List.getD, List.getElem?_eq_getElem (idxOf u).isLt]
      exact List.getElem_idxOf (idxOf u).isLt
    have hg_cons : IsConsistentRelNet g := by
      rw [isConsistentRelNet_iff]
      refine ⟨fun x => by simp [g, hrefl _ (idxOf x).isLt, PotRel.ofIdx_three],
        fun x y => ?_, fun x y z => ?_⟩
      · simp only [g, hsym _ (idxOf x).isLt _ (idxOf y).isLt]
        exact PotRel.ofIdx_invIdx (codeRel_lt_four _ _ _ _)
      · have ht := htrans (idxOf x).val (idxOf x).isLt (idxOf y).val (idxOf y).isLt
          (idxOf z).val (idxOf z).isLt
        have htri := (triConsistent3_iff (g x y) (g x z) (g y z)).mp
          (by simpa [g, PotRel.toIdx_ofIdx (codeRel_lt_four _ _ _ _)] using ht)
        have hc := (isConsistentRelNet_iff _).mp htri |>.2.2 (0 : Fin 3) 1 2
        simpa [rel3_01, rel3_02, rel3_12] using hc
    refine ⟨g, hg_cons, fun u v => ?_, fun a b => by simp [g, hidx_get]⟩
    rw [mem_matToMrn_iff, PotRel.toIdx_ofIdx (codeRel_lt_four _ _ _ _)]
    have hm := hmem (idxOf u).val (idxOf u).isLt (idxOf v).val (idxOf v).isLt
    rwa [hget_idx u, hget_idx v] at hm
  · rintro ⟨g, hg, hgm, hge⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    have hge' : ∀ (a b : ℕ) (ha : a < sd.length) (hb : b < sd.length),
        codeRel code sd.length a b =
          (g ⟨⟨sd[a], hsd_lt _ (List.getElem_mem ha)⟩, List.getElem_mem ha⟩
             ⟨⟨sd[b], hsd_lt _ (List.getElem_mem hb)⟩, List.getElem_mem hb⟩).toIdx := by
      intro a b ha hb
      have := congrArg PotRel.toIdx (hge ⟨a, ha⟩ ⟨b, hb⟩)
      rw [PotRel.toIdx_ofIdx (codeRel_lt_four _ _ _ _)] at this
      exact this.symm
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a ha; rw [hge' a a ha ha, hgc.1]; rfl
    · intro a ha b hb; rw [hge' b a hb ha, hge' a b ha hb, hgc.2.1, PotRel.invIdx_toIdx]
    · intro a ha b hb c hc
      rw [hge' a b ha hb, hge' a c ha hc, hge' b c hb hc, triConsistent3_iff]
      rcases hg with ⟨S, PS, φ, hφ⟩
      let pa : sSet := ⟨⟨sd[a], hsd_lt _ (List.getElem_mem ha)⟩, List.getElem_mem ha⟩
      let pb : sSet := ⟨⟨sd[b], hsd_lt _ (List.getElem_mem hb)⟩, List.getElem_mem hb⟩
      let pc : sSet := ⟨⟨sd[c], hsd_lt _ (List.getElem_mem hc)⟩, List.getElem_mem hc⟩
      let el : Fin 3 → sSet := fun i => if i = 0 then pa else if i = 1 then pb else pc
      refine ⟨S, PS, fun i => φ (el i), fun i j => ?_⟩
      rw [hφ]
      fin_cases i <;> fin_cases j <;>
        simp [el, rel3_diag, rel3_01, rel3_02, rel3_12, rel3_10, rel3_20, rel3_21,
          pa, pb, pc, hgc.1, ← hgc.2.1]
    · intro a ha b hb
      rw [hge' a b ha hb]
      have h1 : sd.getD a 0 = sd[a] := by rw [List.getD, List.getElem?_eq_getElem ha]; rfl
      have h2 : sd.getD b 0 = sd[b] := by rw [List.getD, List.getElem?_eq_getElem hb]; rfl
      rw [h1, h2]
      exact (mem_matToMrn_iff n M ⟨sd[a], hsd_lt _ (List.getElem_mem ha)⟩
        ⟨sd[b], hsd_lt _ (List.getElem_mem hb)⟩ _).mp
        (hgm ⟨⟨sd[a], hsd_lt _ (List.getElem_mem ha)⟩, List.getElem_mem ha⟩
          ⟨⟨sd[b], hsd_lt _ (List.getElem_mem hb)⟩, List.getElem_mem hb⟩)

private theorem iterate_localUpdateStep (n : ℕ) (M : List Bool) (sd : List ℕ) :
    ∀ t : ℕ,
      let st := (localUpdateStep n M sd)^[t] (0, localUpdateInit n M sd)
      st.1 = t ∧ st.2.length = 4 * n * n ∧
      ∀ (i j : Fin n) (r : PotRel),
        matGet n st.2 i.val j.val r.toIdx = true ↔
          if i.val ∈ sd ∧ j.val ∈ sd then
            ∃ code < t, checkLocalCode n M sd code = true ∧
              codeRel code sd.length (sd.idxOf i.val) (sd.idxOf j.val) = r.toIdx
          else matGet n M i.val j.val r.toIdx = true := by
  intro t
  induction t with
  | zero =>
    refine ⟨rfl, buildMat_length n _, fun i j r => ?_⟩
    simp only [Function.iterate_zero_apply, localUpdateInit]
    rw [matGet_buildMat _ _ i.isLt j.isLt r.toIdx_lt_four]
    by_cases hi : i.val ∈ sd <;> by_cases hj : j.val ∈ sd <;> simp [hi, hj, List.any_eq_true]
  | succ t ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rw [Function.iterate_succ_apply']
    set st := (localUpdateStep n M sd)^[t] (0, localUpdateInit n M sd)
    unfold localUpdateStep
    dsimp only
    rw [h1]
    refine ⟨rfl, ?_, fun i j r => ?_⟩
    · split_ifs
      · exact buildMat_length n _
      · exact h2
    · by_cases hchk : checkLocalCode n M sd t = true
      · simp only [hchk, ↓reduceIte]
        rw [matGet_buildMat _ _ i.isLt j.isLt r.toIdx_lt_four, Bool.or_eq_true, h3 i j r]
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, exists_eq_right]
        by_cases h : i.val ∈ sd ∧ j.val ∈ sd
        · simp only [h, true_and, ↓reduceIte]
          constructor
          · rintro (⟨c, hc, hcc, hcr⟩ | hcr)
            · exact ⟨c, Nat.lt_succ_of_lt hc, hcc, hcr⟩
            · exact ⟨t, Nat.lt_succ_self t, hchk, hcr⟩
          · rintro ⟨c, hc, hcc, hcr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
            · exact Or.inl ⟨c, hlt, hcc, hcr⟩
            · exact Or.inr hcr
        · have hnot : ¬ (i.val ∈ sd ∧ j.val ∈ sd) := h
          simp only [hnot, ↓reduceIte, false_and, or_false]
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte, h3 i j r]
        by_cases h : i.val ∈ sd ∧ j.val ∈ sd
        · simp only [h]
          constructor
          · rintro ⟨c, hc, hcc, hcr⟩; exact ⟨c, Nat.lt_succ_of_lt hc, hcc, hcr⟩
          · rintro ⟨c, hc, hcc, hcr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
            · exact ⟨c, hlt, hcc, hcr⟩
            · exact absurd hcc hchk
        · simp [h]

private theorem matToMrn_localUpdate_sd (n : ℕ) (M : List Bool) (sd : List ℕ)
    (hsd_lt : ∀ w ∈ sd, w < n) (hsd_nd : sd.Nodup) :
    matToMrn n ((localUpdateStep n M sd)^[4 ^ (sd.length * sd.length)]
      (0, localUpdateInit n M sd)).2 =
    localConsistentUpdate (matToMrn n M) { x : Fin n | x.val ∈ sd } := by
  funext i j; ext r
  rw [mem_matToMrn_iff, (iterate_localUpdateStep n M sd _).2.2 i j r]
  by_cases h : i.val ∈ sd ∧ j.val ∈ sd
  · rw [mem_localConsistentUpdate_of_mem _ _ h.1 h.2]
    simp only [h]
    constructor
    · rintro ⟨code, _, hchk, hrel⟩
      obtain ⟨g, hg, hgm, hge⟩ := (checkLocalCode_iff n M sd hsd_lt hsd_nd code).mp hchk
      refine ⟨g, hg, hgm, ?_⟩
      let ai : Fin sd.length := ⟨sd.idxOf i.val, List.idxOf_lt_length_of_mem h.1⟩
      let aj : Fin sd.length := ⟨sd.idxOf j.val, List.idxOf_lt_length_of_mem h.2⟩
      have h1 := hge ai aj
      have hsub_i : (⟨⟨sd[ai.val], hsd_lt _ (List.getElem_mem ai.isLt)⟩,
          List.getElem_mem ai.isLt⟩ : { x : Fin n | x.val ∈ sd }) = ⟨i, h.1⟩ :=
        Subtype.ext (Fin.ext (List.getElem_idxOf ai.isLt))
      have hsub_j : (⟨⟨sd[aj.val], hsd_lt _ (List.getElem_mem aj.isLt)⟩,
          List.getElem_mem aj.isLt⟩ : { x : Fin n | x.val ∈ sd }) = ⟨j, h.2⟩ :=
        Subtype.ext (Fin.ext (List.getElem_idxOf aj.isLt))
      rw [hsub_i, hsub_j] at h1
      rw [h1, hrel, PotRel.ofIdx_toIdx]
    · rintro ⟨g, hg, hgm, hgr⟩
      let k := sd.length
      let v : ℕ → ℕ := fun idx =>
        let a := idx / k; let b := idx % k
        if ha : a < k then
          if hb : b < k then
            (g ⟨⟨sd[a], hsd_lt _ (List.getElem_mem ha)⟩, List.getElem_mem ha⟩
               ⟨⟨sd[b], hsd_lt _ (List.getElem_mem hb)⟩, List.getElem_mem hb⟩).toIdx
          else 0
        else 0
      let code := encodeBase4 v (k * k)
      have hcode_lt : code < 4 ^ (k * k) := encodeBase4_lt v (k * k)
      have hread : ∀ (a b : Fin k), codeRel code k a.val b.val =
          (g ⟨⟨sd[a.val], hsd_lt _ (List.getElem_mem a.isLt)⟩, List.getElem_mem a.isLt⟩
             ⟨⟨sd[b.val], hsd_lt _ (List.getElem_mem b.isLt)⟩, List.getElem_mem b.isLt⟩).toIdx := by
        intro a b
        have hlt : a.val * k + b.val < k * k := by
          have : a.val + 1 ≤ k := a.isLt; nlinarith [b.isLt]
        unfold codeRel
        rw [encodeBase4_read v (k * k) _ hlt]
        have hdiv : (a.val * k + b.val) / k = a.val := by
          have hk_pos : 0 < k := by omega
          rw [add_comm, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt b.isLt, zero_add]
        have hmod : (a.val * k + b.val) % k = b.val := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
        simp only [v, hdiv, hmod, a.isLt, b.isLt, ↓reduceDIte]
        exact Nat.mod_eq_of_lt (PotRel.toIdx_lt_four _)
      refine ⟨code, hcode_lt, (checkLocalCode_iff n M sd hsd_lt hsd_nd code).mpr
        ⟨g, hg, hgm, fun a b => by rw [hread a b, PotRel.ofIdx_toIdx]⟩, ?_⟩
      let ai : Fin k := ⟨sd.idxOf i.val, List.idxOf_lt_length_of_mem h.1⟩
      let aj : Fin k := ⟨sd.idxOf j.val, List.idxOf_lt_length_of_mem h.2⟩
      rw [hread ai aj]
      have hsub_i : (⟨⟨sd[ai.val], hsd_lt _ (List.getElem_mem ai.isLt)⟩,
          List.getElem_mem ai.isLt⟩ : { x : Fin n | x.val ∈ sd }) = ⟨i, h.1⟩ :=
        Subtype.ext (Fin.ext (List.getElem_idxOf ai.isLt))
      have hsub_j : (⟨⟨sd[aj.val], hsd_lt _ (List.getElem_mem aj.isLt)⟩,
          List.getElem_mem aj.isLt⟩ : { x : Fin n | x.val ∈ sd }) = ⟨j, h.2⟩ :=
        Subtype.ext (Fin.ext (List.getElem_idxOf aj.isLt))
      rw [hsub_i, hsub_j, hgr]
  · have hnot : ¬ (i.val ∈ sd ∧ j.val ∈ sd) := h
    rw [localConsistentUpdate_of_not_mem _ _ hnot]
    simp only [hnot, ↓reduceIte, mem_matToMrn_iff]

/-- Exact agreement between `localConsistentUpdateMat` and `localConsistentUpdate`. -/
public theorem matToMrn_localConsistentUpdateMat (n : ℕ) (M : List Bool) (s : List ℕ) :
    matToMrn n (localConsistentUpdateMat n M s) =
      localConsistentUpdate (matToMrn n M) { x : Fin n | x.val ∈ s } := by
  unfold localConsistentUpdateMat
  have hset : ({ x : Fin n | x.val ∈ subsetNorm n s } : Set (Fin n)) = { x | x.val ∈ s } := by
    ext x; simp [mem_subsetNorm_iff]
  rw [matToMrn_localUpdate_sd n M (subsetNorm n s)
    (fun w hw => ((mem_subsetNorm_iff n s w).mp hw).1) (subsetNorm_nodup n s), hset]

/-- Exact agreement of `localConsistentUpdateMatBounded k₀` when `s.length ≤ k₀`. -/
public theorem matToMrn_localConsistentUpdateMatBounded (k₀ n : ℕ) (M : List Bool) (s : List ℕ)
    (hs : s.length ≤ k₀) :
    matToMrn n (localConsistentUpdateMatBounded k₀ n M s) =
      localConsistentUpdate (matToMrn n M) { x : Fin n | x.val ∈ s } := by
  unfold localConsistentUpdateMatBounded
  rw [List.take_of_length_le (le_trans (subsetNorm_length_le n s) hs)]
  exact matToMrn_localConsistentUpdateMat n M s

/-! ### Polynomial-Time Certificates for `checkLocalCode` and `localUpdateStep` -/

private theorem computableInPolyTime_codeRel {γ : Type} {encIn : γ ↪ List Bool}
    {code : γ → ℕ} {k a b : γ → ℕ}
    (hcode : ComputableInPolyTime code encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => codeRel (code x) (k x) (a x) (b x)) encIn encUnary := by
  unfold codeRel
  have hshift_u : ComputableInPolyTime (fun x => 2 * (a x * k x + b x)) encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha hk) hb)
  have hbin := ComputableInPolyTime.binary_and'
    (ComputableInPolyTime.binary_shiftRight' hcode
      (ComputableInPolyTime.unary_to_binary.comp hshift_u))
    (ComputableInPolyTime.const 3)
  have hmin := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const 3) hbin
  refine hmin.of_enc_eq fun x => ?_
  have hle : ((code x >>> (2 * (a x * k x + b x))) &&& 3) ≤ 3 := by
    have := codeRel_lt_four (code x) (k x) (a x) (b x)
    unfold codeRel at this; omega
  dsimp only [Function.comp_apply]
  rw [Nat.min_eq_right hle]

private theorem computableInPolyTime_subsetNorm :
    ComputableInPolyTime (fun p : ℕ × List ℕ => subsetNorm p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold subsetNorm
  let encP := encPair encUnary (encList encUnary)
  have hn : ComputableInPolyTime (fun p => p.1) encP encUnary := by fun_prop
  refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hn) ?_
  let encQ := encPair encP encUnary
  have qs : ComputableInPolyTime (fun q => q.1.2) encQ (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.anyWithInput qs ?_
  let encR := encPair encQ encUnary
  exact (by fun_prop : ComputableInPolyTime (fun r => r.2) encR encUnary).beq
    (by fun_prop : ComputableInPolyTime (fun r => r.1.2) encR encUnary)

private theorem computableInPolyTime_checkLocalCode :
    ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × ℕ => checkLocalCode q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encBits) (encList encUnary)) encNat) encBool := by
  unfold checkLocalCode
  let encIn := encPair (encPair (encPair encUnary encBits) (encList encUnary)) encNat
  have hidIn : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List ℕ) × ℕ => q) encIn encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsd : ComputableInPolyTime (fun q => q.1.2) encIn (encList encUnary) := hidIn.fst'.snd'
  have hk : ComputableInPolyTime (fun q => q.1.2.length) encIn encUnary :=
    (ComputableInPolyTime.length encUnary).comp hsd
  have h1 : ComputableInPolyTime
      (fun q => (List.range q.1.2.length).all fun a => codeRel q.2 q.1.2.length a a == 3)
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hk) ?_
    let encA := encPair encIn encUnary
    have hidA : ComputableInPolyTime (fun p : (((ℕ × List Bool) × List ℕ) × ℕ) × ℕ => p)
        encA encA := ComputableInPolyTime.of_eq fun _ => rfl
    have ac : ComputableInPolyTime (fun p => p.1.2) encA encNat := hidA.fst'.snd'
    have ak : ComputableInPolyTime (fun p => p.1.1.2.length) encA encUnary := hk.comp hidA.fst'
    have aa : ComputableInPolyTime (fun p => p.2) encA encUnary := hidA.snd'
    exact (computableInPolyTime_codeRel ac ak aa aa).beq (ComputableInPolyTime.const 3)
  have h2 : ComputableInPolyTime
      (fun q => (List.range q.1.2.length).all fun a => (List.range q.1.2.length).all fun b =>
        codeRel q.2 q.1.2.length b a == PotRel.invIdx (codeRel q.2 q.1.2.length a b))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hk) ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.unary_range' (hk.comp (by fun_prop))) ?_
    let encB := encPair (encPair encIn encUnary) encUnary
    have hidB : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ => p)
        encB encB := ComputableInPolyTime.of_eq fun _ => rfl
    have bc : ComputableInPolyTime (fun p => p.1.1.2) encB encNat := hidB.fst'.fst'.snd'
    have bk : ComputableInPolyTime (fun p => p.1.1.1.2.length) encB encUnary :=
      hk.comp hidB.fst'.fst'
    have ba : ComputableInPolyTime (fun p => p.1.2) encB encUnary := hidB.fst'.snd'
    have bb : ComputableInPolyTime (fun p => p.2) encB encUnary := hidB.snd'
    have hrab := computableInPolyTime_codeRel bc bk ba bb
    have hrba := computableInPolyTime_codeRel bc bk bb ba
    have hinv : ComputableInPolyTime (fun p => PotRel.invIdx (codeRel p.1.1.2 p.1.1.1.2.length
        p.1.2 p.2)) encB encUnary :=
      computableInPolyTime_potRel_invIdx hrab
    exact hrba.beq hinv
  have h3 : ComputableInPolyTime
      (fun q => (List.range q.1.2.length).all fun a => (List.range q.1.2.length).all fun b =>
        (List.range q.1.2.length).all fun c =>
          triConsistent3 (codeRel q.2 q.1.2.length a b) (codeRel q.2 q.1.2.length a c)
            (codeRel q.2 q.1.2.length b c)) encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hk) ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.unary_range' (hk.comp (by fun_prop))) ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.unary_range' (hk.comp (by fun_prop))) ?_
    let encC := encPair (encPair (encPair encIn encUnary) encUnary) encUnary
    have hidC : ComputableInPolyTime
        (fun p : (((((ℕ × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p) encC encC :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have cc : ComputableInPolyTime (fun p => p.1.1.1.2) encC encNat := hidC.fst'.fst'.fst'.snd'
    have ck : ComputableInPolyTime (fun p => p.1.1.1.1.2.length) encC encUnary :=
      hk.comp hidC.fst'.fst'.fst'
    have ca : ComputableInPolyTime (fun p => p.1.1.2) encC encUnary := hidC.fst'.fst'.snd'
    have cb : ComputableInPolyTime (fun p => p.1.2) encC encUnary := hidC.fst'.snd'
    have cc' : ComputableInPolyTime (fun p => p.2) encC encUnary := hidC.snd'
    exact computableInPolyTime_triConsistent3.comp
      (((computableInPolyTime_codeRel cc ck ca cb).prod
        (computableInPolyTime_codeRel cc ck ca cc')).prod
        (computableInPolyTime_codeRel cc ck cb cc'))
  have h4 : ComputableInPolyTime
      (fun q => (List.range q.1.2.length).all fun a => (List.range q.1.2.length).all fun b =>
        matGet q.1.1.1 q.1.1.2 (q.1.2.getD a 0) (q.1.2.getD b 0) (codeRel q.2 q.1.2.length a b))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hk) ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.unary_range' (hk.comp (by fun_prop))) ?_
    let encB := encPair (encPair encIn encUnary) encUnary
    have hidB : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ => p)
        encB encB := ComputableInPolyTime.of_eq fun _ => rfl
    have bn : ComputableInPolyTime (fun p => p.1.1.1.1.1) encB encUnary :=
      hidB.fst'.fst'.fst'.fst'.fst'
    have bM : ComputableInPolyTime (fun p => p.1.1.1.1.2) encB encBits :=
      hidB.fst'.fst'.fst'.fst'.snd'
    have bsd : ComputableInPolyTime (fun p => p.1.1.1.2) encB (encList encUnary) :=
      hidB.fst'.fst'.fst'.snd'
    have bc : ComputableInPolyTime (fun p => p.1.1.2) encB encNat := hidB.fst'.fst'.snd'
    have bk : ComputableInPolyTime (fun p => p.1.1.1.2.length) encB encUnary :=
      hk.comp hidB.fst'.fst'
    have ba : ComputableInPolyTime (fun p => p.1.2) encB encUnary := hidB.fst'.snd'
    have bb : ComputableInPolyTime (fun p => p.2) encB encUnary := hidB.snd'
    exact computableInPolyTime_matGet bn bM
      (ComputableInPolyTime.listGetDWithInput bsd ba 0)
      (ComputableInPolyTime.listGetDWithInput bsd bb 0)
      (computableInPolyTime_codeRel bc bk ba bb)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
      (h1.prod h2)).prod h3)).prod h4)

private theorem computableInPolyTime_localUpdateInit :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ => localUpdateInit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) (encList encUnary)) encBits := by
  unfold localUpdateInit
  let encP := encPair (encPair encUnary encBits) (encList encUnary)
  have hn : ComputableInPolyTime (fun p => p.1.1) encP encUnary := by fun_prop
  refine computableInPolyTime_buildMat hn ?_
  let encQ := encPair (encPair (encPair encP encUnary) encUnary) encUnary
  have hidQ : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ => q)
      encQ encQ := ComputableInPolyTime.of_eq fun _ => rfl
  have qn : ComputableInPolyTime (fun q => q.1.1.1.1.1) encQ encUnary :=
    hidQ.fst'.fst'.fst'.fst'.fst'
  have qM : ComputableInPolyTime (fun q => q.1.1.1.1.2) encQ encBits :=
    hidQ.fst'.fst'.fst'.fst'.snd'
  have qsd : ComputableInPolyTime (fun q => q.1.1.1.2) encQ (encList encUnary) :=
    hidQ.fst'.fst'.fst'.snd'
  have qi : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary := hidQ.fst'.fst'.snd'
  have qj : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
  have qr : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
  have hmem_i : ComputableInPolyTime (fun q => q.1.1.1.2.any fun w => w == q.1.1.2)
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput qsd ?_
    let encR := encPair encQ encUnary
    have hidR : ComputableInPolyTime
        (fun r : (((((ℕ × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r) encR encR :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact hidR.snd'.beq hidR.fst'.fst'.fst'.snd'
  have hmem_j : ComputableInPolyTime (fun q => q.1.1.1.2.any fun w => w == q.1.2)
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput qsd ?_
    let encR := encPair encQ encUnary
    have hidR : ComputableInPolyTime
        (fun r : (((((ℕ × List Bool) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r) encR encR :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact hidR.snd'.beq hidR.fst'.fst'.snd'
  exact (ComputableInPolyTime.bool_and.comp (hmem_i.prod hmem_j)).ite
    (ComputableInPolyTime.const false) (computableInPolyTime_matGet qn qM qi qj qr)

private theorem computableInPolyTime_localUpdateStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × (ℕ × List Bool) =>
        localUpdateStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encBits) (encList encUnary)) (encPair encNat encBits))
      (encPair encNat encBits) := by
  unfold localUpdateStep
  let encP := encPair (encPair encUnary encBits) (encList encUnary)
  let encIn := encPair encP (encPair encNat encBits)
  have hidIn : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × (ℕ × List Bool) => q) encIn encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hcode : ComputableInPolyTime (fun q => q.2.1) encIn encNat := hidIn.snd'.fst'
  have hacc : ComputableInPolyTime (fun q => q.2.2) encIn encBits := hidIn.snd'.snd'
  have hcode' : ComputableInPolyTime (fun q => q.2.1 + 1) encIn encNat :=
    ComputableInPolyTime.binary_add' hcode (ComputableInPolyTime.const 1)
  have hchk : ComputableInPolyTime (fun q => checkLocalCode q.1.1.1 q.1.1.2 q.1.2 q.2.1)
      encIn encBool :=
    computableInPolyTime_checkLocalCode.comp (hidIn.fst'.prod hcode)
  have hbuild : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × (ℕ × List Bool) =>
        buildMat q.1.1.1 fun i j r =>
          matGet q.1.1.1 q.2.2 i j r ||
          (q.1.2.any (fun w => w == i) && q.1.2.any (fun w => w == j) &&
            (codeRel q.2.1 q.1.2.length (q.1.2.idxOf i) (q.1.2.idxOf j) == r)))
      encIn encBits := by
    refine computableInPolyTime_buildMat hidIn.fst'.fst'.fst' ?_
    let encQ := encPair (encPair (encPair encIn encUnary) encUnary) encUnary
    have hidQ : ComputableInPolyTime
        (fun q : (((((ℕ × List Bool) × List ℕ) × (ℕ × List Bool)) × ℕ) × ℕ) × ℕ => q)
        encQ encQ := ComputableInPolyTime.of_eq fun _ => rfl
    have qn : ComputableInPolyTime (fun q => q.1.1.1.1.1.1) encQ encUnary :=
      hidQ.fst'.fst'.fst'.fst'.fst'.fst'
    have qsd : ComputableInPolyTime (fun q => q.1.1.1.1.2) encQ (encList encUnary) :=
      hidQ.fst'.fst'.fst'.fst'.snd'
    have qcode : ComputableInPolyTime (fun q => q.1.1.1.2.1) encQ encNat :=
      hidQ.fst'.fst'.fst'.snd'.fst'
    have qacc : ComputableInPolyTime (fun q => q.1.1.1.2.2) encQ encBits :=
      hidQ.fst'.fst'.fst'.snd'.snd'
    have qi : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary := hidQ.fst'.fst'.snd'
    have qj : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
    have qr : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
    have hget := computableInPolyTime_matGet qn qacc qi qj qr
    have hmem_i : ComputableInPolyTime (fun q => q.1.1.1.1.2.any fun w => w == q.1.1.2)
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput qsd ?_
      let encR := encPair encQ encUnary
      have hidR : ComputableInPolyTime
          (fun r : ((((((ℕ × List Bool) × List ℕ) × (ℕ × List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => r)
          encR encR := ComputableInPolyTime.of_eq fun _ => rfl
      exact hidR.snd'.beq hidR.fst'.fst'.fst'.snd'
    have hmem_j : ComputableInPolyTime (fun q => q.1.1.1.1.2.any fun w => w == q.1.2)
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput qsd ?_
      let encR := encPair encQ encUnary
      have hidR : ComputableInPolyTime
          (fun r : ((((((ℕ × List Bool) × List ℕ) × (ℕ × List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => r)
          encR encR := ComputableInPolyTime.of_eq fun _ => rfl
      exact hidR.snd'.beq hidR.fst'.fst'.snd'
    have hidx_i := ComputableInPolyTime.idxOfWithInput qsd qi
    have hidx_j := ComputableInPolyTime.idxOfWithInput qsd qj
    have hrel := computableInPolyTime_codeRel qcode
      ((ComputableInPolyTime.length encUnary).comp qsd) hidx_i hidx_j
    exact ComputableInPolyTime.bool_or.comp
      (hget.prod (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hmem_i.prod hmem_j)).prod (hrel.beq qr))))
  exact hcode'.prod (hchk.ite hbuild hacc)

/-! ### Main Complexity Theorems for Lemma `lemma:local` -/

/-- **Lemma `lemma:local` (`main.tex:602-612`, fixed-`k` polynomial-time form)**:
For every fixed subset-size bound `k₀ : ℕ`, `localConsistentUpdateMatBounded k₀` is computable in
polynomial time (and equals `localConsistentUpdate` on all subsets of size `≤ k₀`). -/
public theorem local_consistent_update_polyTime_fixed_k (k₀ : ℕ) :
    ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ =>
        localConsistentUpdateMatBounded k₀ p.1.numVars (matOfRaw p.1) p.2)
      (encPair encRawPotInstance (encList encUnary)) encBits := by
  let encIn := encPair encRawPotInstance (encList encUnary)
  have hidIn : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p) encIn encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpot : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p.1)
      encIn encRawPotInstance := hidIn.fst'
  have hs : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p.2)
      encIn (encList encUnary) := hidIn.snd'
  have hn : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p.1.numVars)
      encIn encUnary :=
    ((ComputableInPolyTime.of_eq
      (f := fun I : RawPotInstance => (I.numVars, I.constraints))
      (encIn := encRawPotInstance)
      (encOut := encPair encUnary (encList encRawConstraint))
      fun _ => rfl).fst').comp hpot
  have hM : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => matOfRaw p.1) encIn encBits :=
    computableInPolyTime_matOfRaw.comp hpot
  have hsd : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ => (subsetNorm p.1.numVars p.2).take k₀)
      encIn (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput
      (computableInPolyTime_subsetNorm.comp (hn.prod hs)) (ComputableInPolyTime.const k₀)
  have hk : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ => ((subsetNorm p.1.numVars p.2).take k₀).length)
      encIn encUnary :=
    (ComputableInPolyTime.length encUnary).comp hsd
  have hcount : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ =>
        4 ^ (((subsetNorm p.1.numVars p.2).take k₀).length *
          ((subsetNorm p.1.numVars p.2).take k₀).length)) encIn encUnary := by
    have hk_le : ∀ p : RawPotInstance × List ℕ,
        ((subsetNorm p.1.numVars p.2).take k₀).length ≤ k₀ := fun p => by
      simp [List.length_take]
    have hstep : ComputableInPolyTime
        (fun p : RawPotInstance × List ℕ =>
          (List.range (k₀ + 1)).foldl
            (fun acc j =>
              if ((subsetNorm p.1.numVars p.2).take k₀).length == j then 4 ^ (j * j) else acc) 0)
        encIn encUnary := by
      have hfold : ∀ l : List ℕ,
          ComputableInPolyTime
            (fun p : RawPotInstance × List ℕ =>
              l.foldl (fun acc j =>
                if ((subsetNorm p.1.numVars p.2).take k₀).length == j then 4 ^ (j * j) else acc) 0)
            encIn encUnary := by
        intro l
        have hgen : ∀ (l : List ℕ) (init : RawPotInstance × List ℕ → ℕ),
            ComputableInPolyTime init encIn encUnary →
            ComputableInPolyTime
              (fun p => l.foldl (fun acc j =>
                if ((subsetNorm p.1.numVars p.2).take k₀).length == j then 4 ^ (j * j) else acc)
                (init p)) encIn encUnary := by
          intro l
          induction l with
          | nil => intro init hinit; exact hinit
          | cons j rest ih =>
            intro init hinit
            exact ih _ ((hk.beq (ComputableInPolyTime.const j)).ite
              (ComputableInPolyTime.const (4 ^ (j * j))) hinit)
        exact hgen l (fun _ => 0) (ComputableInPolyTime.const 0)
      exact hfold (List.range (k₀ + 1))
    refine hstep.of_enc_eq fun p => ?_
    congr 1
    have hfold_spec : ∀ (l : List ℕ) (acc : ℕ) (v : ℕ),
        (v ∈ l → l.Nodup → l.foldl (fun a j => if v == j then 4 ^ (j * j) else a) acc =
          4 ^ (v * v)) ∧
        (v ∉ l → l.foldl (fun a j => if v == j then 4 ^ (j * j) else a) acc = acc) := by
      intro l
      induction l with
      | nil => intro acc v; simp
      | cons j rest ih =>
        intro acc v
        constructor
        · intro hmem hnd
          rw [List.nodup_cons] at hnd
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp only [beq_self_eq_true, ↓reduceIte]
            exact (ih (4 ^ (v * v)) v).2 hnd.1
          · have hvj : (v == j) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hmem'))
            simp only [hvj, Bool.false_eq_true, ↓reduceIte]
            exact (ih acc v).1 hmem' hnd.2
        · intro hnot
          have hvj : (v == j) = false := beq_false_of_ne (fun h => hnot (h ▸ by simp))
          simp only [List.foldl_cons, hvj, Bool.false_eq_true, ↓reduceIte]
          exact (ih acc v).2 (fun h => hnot (List.mem_cons_of_mem j h))
    exact ((hfold_spec (List.range (k₀ + 1)) 0 _).1
      (List.mem_range.mpr (Nat.lt_succ_of_le (hk_le p))) List.nodup_range).symm
  have hinit : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ =>
        (0, localUpdateInit p.1.numVars (matOfRaw p.1) ((subsetNorm p.1.numVars p.2).take k₀)))
      encIn (encPair encNat encBits) :=
    (ComputableInPolyTime.const 0).prod
      (computableInPolyTime_localUpdateInit.comp ((hn.prod hM).prod hsd))
  let encQ := encPair encIn (encPair encNat encBits)
  have hidQ : ComputableInPolyTime
      (fun q : (RawPotInstance × List ℕ) × (ℕ × List Bool) => q) encQ encQ :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hstep_loop : ComputableInPolyTime
      (fun q : (RawPotInstance × List ℕ) × (ℕ × List Bool) =>
        localUpdateStep q.1.1.numVars (matOfRaw q.1.1)
          ((subsetNorm q.1.1.numVars q.1.2).take k₀) q.2) encQ (encPair encNat encBits) :=
    (computableInPolyTime_localUpdateStep.comp
      ((((hn.comp hidQ.fst').prod (hM.comp hidQ.fst')).prod (hsd.comp hidQ.fst')).prod
        hidQ.snd')).of_enc_eq fun _ => congrArg (encPair encNat encBits) rfl
  have hgrowth : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ => 4 * p.1.numVars * p.1.numVars + 4) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hn) hn)
      (ComputableInPolyTime.const 4)
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (encIn := encIn) (encState := encPair encNat encBits)
    (step := fun p => localUpdateStep p.1.numVars (matOfRaw p.1)
      ((subsetNorm p.1.numVars p.2).take k₀))
    hcount hinit hstep_loop
    (growth := fun p => 4 * p.1.numVars * p.1.numVars + 4) ⟨hgrowth.polyBounded, fun p st => by
      simp only [localUpdateStep, length_encPair, encNat_apply, encBits_apply, Nat.size_eq_bits_len]
      have hs1 : (st.1 + 1).size ≤ st.1.size + 2 := by
        have := Nat.size_add_le_max st.1 1
        have h1 : (1 : ℕ).size = 1 := by decide
        rw [h1] at this
        have hle : max st.1.size 1 ≤ st.1.size + 1 := by omega
        omega
      split_ifs
      · rw [buildMat_length]; omega
      · omega⟩
  exact (hiter.snd').of_enc_eq fun _ => congrArg encBits rfl

/-- **Lemma `lemma:local` (`main.tex:602-612`, parameterized FPT form)**:
Computing `localConsistentUpdateMat` on `(I, s)` is fixed-parameter tractable
(`Cslib.Complexity.ComputableInFPTTime`) in the subset size `s.length`. -/
public theorem local_consistent_update_fpt :
    ComputableInFPTTime
      (fun p : RawPotInstance × List ℕ =>
        localConsistentUpdateMat p.1.numVars (matOfRaw p.1) p.2)
      (encPair encRawPotInstance (encList encUnary)) encBits (fun p => p.2.length) := by
  let encIn := encPair encRawPotInstance (encList encUnary)
  let encS := encPair encIn (encPair encNat encBits)
  have hidIn : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p) encIn encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hidS : ComputableInPolyTime
      (fun q : (RawPotInstance × List ℕ) × (ℕ × List Bool) => q) encS encS :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpot : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p.1)
      encIn encRawPotInstance := hidIn.fst'
  have hs : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p.2)
      encIn (encList encUnary) := hidIn.snd'
  have hn : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => p.1.numVars)
      encIn encUnary :=
    ((ComputableInPolyTime.of_eq
      (f := fun I : RawPotInstance => (I.numVars, I.constraints))
      (encIn := encRawPotInstance)
      (encOut := encPair encUnary (encList encRawConstraint))
      fun _ => rfl).fst').comp hpot
  have hM : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => matOfRaw p.1) encIn encBits :=
    computableInPolyTime_matOfRaw.comp hpot
  have hsd : ComputableInPolyTime (fun p : RawPotInstance × List ℕ => subsetNorm p.1.numVars p.2)
      encIn (encList encUnary) :=
    computableInPolyTime_subsetNorm.comp (hn.prod hs)
  have hk : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ => (subsetNorm p.1.numVars p.2).length) encIn encUnary :=
    (ComputableInPolyTime.length encUnary).comp hsd
  have hcount : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ =>
        4 ^ ((subsetNorm p.1.numVars p.2).length * (subsetNorm p.1.numVars p.2).length))
      encIn encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.unary_mul' hk hk)
  have hinit : ComputableInPolyTime
      (fun p : RawPotInstance × List ℕ =>
        (p, (0, localUpdateInit p.1.numVars (matOfRaw p.1) (subsetNorm p.1.numVars p.2))))
      encIn encS :=
    hidIn.prod ((ComputableInPolyTime.const 0).prod
      (computableInPolyTime_localUpdateInit.comp ((hn.prod hM).prod hsd)))
  have hstep : ComputableInPolyTime
      (fun q : (RawPotInstance × List ℕ) × (ℕ × List Bool) =>
        (q.1, localUpdateStep q.1.1.numVars (matOfRaw q.1.1)
          (subsetNorm q.1.1.numVars q.1.2) q.2)) encS encS :=
    (hidS.fst'.prod
      (computableInPolyTime_localUpdateStep.comp
        ((((hn.comp hidS.fst').prod (hM.comp hidS.fst')).prod
          (hsd.comp hidS.fst')).prod hidS.snd'))).of_enc_eq fun _ => congrArg encS rfl
  obtain ⟨dc, _, hc_deg⟩ := hcount.exists_degree
  obtain ⟨di, _, hi_deg⟩ := hinit.exists_degree
  obtain ⟨ds, _, hs_deg⟩ := hstep.exists_degree
  have hc_inO := hc_deg.inO
  have hi_inO := hi_deg.inO
  have hs_inO := hs_deg.inO
  have hcount_len : ∀ p : RawPotInstance × List ℕ,
      (encNat (4 ^ ((subsetNorm p.1.numVars p.2).length *
        (subsetNorm p.1.numVars p.2).length))).length ≤
        3 * (p.2.length * p.2.length + 1) := by
    intro p
    rw [encNat_apply, Nat.size_eq_bits_len]
    have h1 := Nat.size_pow_le 4 ((subsetNorm p.1.numVars p.2).length *
      (subsetNorm p.1.numVars p.2).length)
    have h4 : (4 : ℕ).size = 3 := by decide
    have hlen := subsetNorm_length_le p.1.numVars p.2
    have hmul : (subsetNorm p.1.numVars p.2).length * (subsetNorm p.1.numVars p.2).length ≤
        p.2.length * p.2.length := Nat.mul_le_mul hlen hlen
    rw [h4] at h1
    omega
  have hmat_len : ∀ p : RawPotInstance × List ℕ,
      4 * p.1.numVars * p.1.numVars ≤ 4 * ((encIn p).length + 1) ^ 2 := by
    intro p
    have h1 : p.1.numVars ≤ (encIn p).length := by
      simp only [encIn, length_encPair]
      have := numVars_le_length_encRawPotInstance p.1
      omega
    nlinarith
  have hiter_st : ∀ (p : RawPotInstance × List ℕ) (t : ℕ),
      ((fun q : (RawPotInstance × List ℕ) × (ℕ × List Bool) =>
        (q.1, localUpdateStep q.1.1.numVars (matOfRaw q.1.1)
          (subsetNorm q.1.1.numVars q.1.2) q.2))^[t]
        (p, (0, localUpdateInit p.1.numVars (matOfRaw p.1) (subsetNorm p.1.numVars p.2)))) =
      (p, (localUpdateStep p.1.numVars (matOfRaw p.1) (subsetNorm p.1.numVars p.2))^[t]
        (0, localUpdateInit p.1.numVars (matOfRaw p.1) (subsetNorm p.1.numVars p.2))) := by
    intro p t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  have hstate_len : ∀ (p : RawPotInstance × List ℕ),
      ∀ t ≤ 4 ^ ((subsetNorm p.1.numVars p.2).length * (subsetNorm p.1.numVars p.2).length),
        (encS ((fun q => (q.1, localUpdateStep q.1.1.numVars (matOfRaw q.1.1)
          (subsetNorm q.1.1.numVars q.1.2) q.2))^[t]
          (p, (0, localUpdateInit p.1.numVars (matOfRaw p.1)
            (subsetNorm p.1.numVars p.2))))).length ≤
        (6 * (p.2.length * p.2.length + 1) + 12) * ((encIn p).length + 1) ^ 2 := by
    intro p t ht
    rw [hiter_st p t]
    have hinv := iterate_localUpdateStep p.1.numVars (matOfRaw p.1)
      (subsetNorm p.1.numVars p.2) t
    have hclen : (encNat t).length ≤ 3 * (p.2.length * p.2.length + 1) :=
      (length_encNat_mono ht).trans (hcount_len p)
    simp only [encS, length_encPair, encBits_apply, hinv.1, hinv.2.1]
    have hm := hmat_len p
    have hL : (encIn p).length ≤ ((encIn p).length + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ ((encIn p).length + 1) ^ 2 := by nlinarith
    nlinarith
  let Fb (k : ℕ) : ℕ := 6 * (k * k + 1) + 12
  let B (p : RawPotInstance × List ℕ) : ℕ := Fb p.2.length * ((encIn p).length + 1) ^ 2
  have hiter := ComputableInO.iterate hc_inO hi_inO hs_inO
    (R := fun p => (B p + 1) ^ ds) (Q := fun p => (B p + 1) ^ ds) (B := B)
    (fun p t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate_len p t ht) 1) ds)
    (fun p t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate_len p t ht) 1) ds)
    hstate_len
  have hres := hiter.snd'.snd'
  have hfn_eq : (fun p : RawPotInstance × List ℕ =>
      (((fun q => (q.1, localUpdateStep q.1.1.numVars (matOfRaw q.1.1)
        (subsetNorm q.1.1.numVars q.1.2) q.2))^[4 ^ ((subsetNorm p.1.numVars p.2).length *
          (subsetNorm p.1.numVars p.2).length)]
        (p, (0, localUpdateInit p.1.numVars (matOfRaw p.1) (subsetNorm p.1.numVars p.2)))).2).2) =
      (fun p : RawPotInstance × List ℕ =>
        localConsistentUpdateMat p.1.numVars (matOfRaw p.1) p.2) := by
    funext p; rw [hiter_st p]; rfl
  rw [hfn_eq] at hres
  let e : ℕ := max (max dc di) (2 * ds + 2) + 2
  let F (k : ℕ) : ℕ :=
    (4 ^ (k * k) + 1) * ((Fb k + 1) ^ ds + Fb k + (3 * (k * k + 1) + 1) ^ 2 + 10) + 10
  have hmono : ComputableInO
      (fun p : RawPotInstance × List ℕ =>
        localConsistentUpdateMat p.1.numVars (matOfRaw p.1) p.2)
      encIn encBits
      (fun p => F p.2.length * ((encIn p).length + 1) ^ e)
      (fun p => F p.2.length * ((encIn p).length + 1) ^ e) := by
    refine hres.mono_le (fun p => ?_) (fun p => ?_)
    · have hL1 : 1 ≤ (encIn p).length + 1 := Nat.succ_pos _
      have hpow : ∀ {m}, m ≤ e → ((encIn p).length + 1) ^ m ≤ ((encIn p).length + 1) ^ e :=
        fun hm => Nat.pow_le_pow_right hL1 hm
      have h1 : ((encIn p).length + 1) ^ dc ≤ ((encIn p).length + 1) ^ e :=
        hpow (by dsimp [e]; omega)
      have h2 : ((encIn p).length + 1) ^ di ≤ ((encIn p).length + 1) ^ e :=
        hpow (by dsimp [e]; omega)
      have h3 : (B p + 1) ^ ds ≤ (Fb p.2.length + 1) ^ ds * ((encIn p).length + 1) ^ e := by
        have hB1 : B p + 1 ≤ (Fb p.2.length + 1) * ((encIn p).length + 1) ^ 2 := by
          dsimp only [B]
          have : 1 ≤ ((encIn p).length + 1) ^ 2 := by nlinarith
          nlinarith
        calc (B p + 1) ^ ds
            ≤ ((Fb p.2.length + 1) * ((encIn p).length + 1) ^ 2) ^ ds := Nat.pow_le_pow_left hB1 ds
          _ = (Fb p.2.length + 1) ^ ds * ((encIn p).length + 1) ^ (2 * ds) := by
              rw [mul_pow, ← pow_mul]
          _ ≤ (Fb p.2.length + 1) ^ ds * ((encIn p).length + 1) ^ e :=
              Nat.mul_le_mul_left _ (hpow (by dsimp [e]; omega))
      have h4 : B p ≤ Fb p.2.length * ((encIn p).length + 1) ^ e :=
        Nat.mul_le_mul_left _ (hpow (by dsimp [e]; omega))
      have h5 : (encNat (4 ^ ((subsetNorm p.1.numVars p.2).length *
          (subsetNorm p.1.numVars p.2).length))).length + 1 ≤
          3 * (p.2.length * p.2.length + 1) + 1 := by
        have := hcount_len p; omega
      have h6 : ((encNat (4 ^ ((subsetNorm p.1.numVars p.2).length *
          (subsetNorm p.1.numVars p.2).length))).length + 1) ^ 2 ≤
          (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 * ((encIn p).length + 1) ^ e := by
        calc _ ≤ (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 := Nat.pow_le_pow_left h5 2
          _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1)
      have hcnt : 4 ^ ((subsetNorm p.1.numVars p.2).length *
          (subsetNorm p.1.numVars p.2).length) + 1 ≤ 4 ^ (p.2.length * p.2.length) + 1 := by
        have hlen := subsetNorm_length_le p.1.numVars p.2
        have hmul := Nat.mul_le_mul hlen hlen
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hmul
        omega
      have hpos : 1 ≤ ((encIn p).length + 1) ^ e := Nat.one_le_pow _ _ hL1
      have hsum : (B p + 1) ^ ds + B p +
          ((encNat (4 ^ ((subsetNorm p.1.numVars p.2).length *
            (subsetNorm p.1.numVars p.2).length))).length + 1) ^ 2 ≤
          ((Fb p.2.length + 1) ^ ds + Fb p.2.length +
            (3 * (p.2.length * p.2.length + 1) + 1) ^ 2) * ((encIn p).length + 1) ^ e := by
        nlinarith
      have hprod := (Nat.mul_le_mul hcnt hsum).trans_eq (mul_assoc _ _ _).symm
      have hcoeff : (4 ^ (p.2.length * p.2.length) + 1) *
          ((Fb p.2.length + 1) ^ ds + Fb p.2.length +
            (3 * (p.2.length * p.2.length + 1) + 1) ^ 2) + 2 ≤ F p.2.length := by
        dsimp only [F]
        have hfp : 1 ≤ 4 ^ (p.2.length * p.2.length) + 1 := Nat.succ_pos _
        nlinarith
      have hmul := Nat.mul_le_mul_right (((encIn p).length + 1) ^ e) hcoeff
      rw [add_mul] at hmul
      linarith
    · have hL1 : 1 ≤ (encIn p).length + 1 := Nat.succ_pos _
      have hpow : ∀ {m}, m ≤ e → ((encIn p).length + 1) ^ m ≤ ((encIn p).length + 1) ^ e :=
        fun hm => Nat.pow_le_pow_right hL1 hm
      have h1 : ((encIn p).length + 1) ^ dc ≤ ((encIn p).length + 1) ^ e :=
        hpow (by dsimp [e]; omega)
      have h2 : ((encIn p).length + 1) ^ di ≤ ((encIn p).length + 1) ^ e :=
        hpow (by dsimp [e]; omega)
      have h3 : (B p + 1) ^ ds ≤ (Fb p.2.length + 1) ^ ds * ((encIn p).length + 1) ^ e := by
        have hB1 : B p + 1 ≤ (Fb p.2.length + 1) * ((encIn p).length + 1) ^ 2 := by
          dsimp only [B]
          have : 1 ≤ ((encIn p).length + 1) ^ 2 := by nlinarith
          nlinarith
        calc (B p + 1) ^ ds
            ≤ ((Fb p.2.length + 1) * ((encIn p).length + 1) ^ 2) ^ ds := Nat.pow_le_pow_left hB1 ds
          _ = (Fb p.2.length + 1) ^ ds * ((encIn p).length + 1) ^ (2 * ds) := by
              rw [mul_pow, ← pow_mul]
          _ ≤ (Fb p.2.length + 1) ^ ds * ((encIn p).length + 1) ^ e :=
              Nat.mul_le_mul_left _ (hpow (by dsimp [e]; omega))
      have h4 : B p ≤ Fb p.2.length * ((encIn p).length + 1) ^ e :=
        Nat.mul_le_mul_left _ (hpow (by dsimp [e]; omega))
      have h5 : (encNat (4 ^ ((subsetNorm p.1.numVars p.2).length *
          (subsetNorm p.1.numVars p.2).length))).length ≤
          3 * (p.2.length * p.2.length + 1) * ((encIn p).length + 1) ^ e :=
        (hcount_len p).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1))
      have hpos : 1 ≤ ((encIn p).length + 1) ^ e := Nat.one_le_pow _ _ hL1
      have hsq : 3 * (p.2.length * p.2.length + 1) ≤
          (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 := by nlinarith
      have hfp : 1 ≤ 4 ^ (p.2.length * p.2.length) + 1 := Nat.succ_pos _
      have hcoeff : (Fb p.2.length + 1) ^ ds + Fb p.2.length +
          (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 + 2 ≤ F p.2.length := by
        dsimp only [F]
        have h1' : (Fb p.2.length + 1) ^ ds + Fb p.2.length +
            (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 + 2 ≤
            (Fb p.2.length + 1) ^ ds + Fb p.2.length +
            (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 + 10 := by omega
        exact h1'.trans ((Nat.le_mul_of_pos_left _ hfp).trans (Nat.le_add_right _ 10))
      have hmul := Nat.mul_le_mul_right (((encIn p).length + 1) ^ e) hcoeff
      have h5' : (encNat (4 ^ ((subsetNorm p.1.numVars p.2).length *
          (subsetNorm p.1.numVars p.2).length))).length ≤
          (3 * (p.2.length * p.2.length + 1) + 1) ^ 2 * ((encIn p).length + 1) ^ e :=
        h5.trans (Nat.mul_le_mul_right _ hsq)
      nlinarith
  exact hmono.computableInFPTTime

end Papers.arxiv_2305_15917
