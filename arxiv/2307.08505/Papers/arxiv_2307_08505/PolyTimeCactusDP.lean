module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusApprox
public import Papers.arxiv_2307_08505.PolyTimeHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Cactus DP Primitives (`arXiv:2307.08505`, Theorem 1)

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for the exact cactus `r`-dominating-set DP
operators (`shiftEdgeTable`, `combinePointTable`, `runPathTables`, `peelCycleTable`) and proves
their hard and soft polynomial encoding-size bounds (`TableSoftBound`, `TableHardBound`), used by
`PolyTimeCactus` to certify **Theorem 1**.
-/

public section

namespace Papers.arxiv_2307_08505

open Cslib Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encodings for DP entries and tables -/

/-- Encoded cactus DP entry `(cost, centers)`. -/
abbrev encDPEntry : DPEntry ↪ List Bool :=
  encPair encUnary (encList encUnary)

/-- Encoded per-vertex cactus DP table `(prov, need)`. -/
abbrev encDPTable : DPTable ↪ List Bool :=
  encPair (encList encDPEntry) (encList encDPEntry)

/-! ### Adjacency matching for `ugraphInstanceToAdj` -/

lemma matchesAdjMatrix_ugraphInstanceToAdj (G : UGraphInstance) :
    MatchesAdjMatrix (ugraphInstanceToAdj G) G.graph :=
  ⟨ugraphInstanceToAdj_length G, fun u v ↦ by
    rw [adjGet_eq]
    exact ugraphInstanceToAdj_getD G u v⟩

/-! ### Polynomial-time certificates for DP entry and table operators -/

theorem computableInPolyTime_infEntry' {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x ↦ infEntry (n x)) encIn encDPEntry :=
  (unary_add.comp (hn.prod (const 1))).prod (const [])

theorem computableInPolyTime_minEntry' {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → DPEntry}
    (ha : ComputableInPolyTime a encIn encDPEntry)
    (hb : ComputableInPolyTime b encIn encDPEntry) :
    ComputableInPolyTime (fun x ↦ minEntry (a x) (b x)) encIn encDPEntry :=
  (ite_decide (unary_le.comp (ha.fst'.prod hb.fst')) ha hb).of_enc_eq fun x ↦
    congrArg _ (minEntry_eq_ite (a x) (b x)).symm

theorem computableInPolyTime_addEntry' {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {a b : γ → DPEntry}
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn encDPEntry)
    (hb : ComputableInPolyTime b encIn encDPEntry) :
    ComputableInPolyTime (fun x ↦ addEntry (n x) (a x) (b x)) encIn encDPEntry := by
  have hsum := unary_add.comp (ha.fst'.prod hb.fst')
  have hcat := (listAppend encUnary).comp (ha.snd'.prod hb.snd')
  exact (ite_decide (unary_le.comp (hsum.prod hn)) (hsum.prod hcat)
    (computableInPolyTime_infEntry' hn)).of_enc_eq fun x ↦
    congrArg _ (addEntry_eq_ite (n x) (a x) (b x)).symm

theorem computableInPolyTime_getEntry' {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {xs : γ → List DPEntry} {i : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encDPEntry))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x ↦ getEntry (n x) (xs x) (i x)) encIn encDPEntry := by
  have hite : ComputableInPolyTime
      (fun x ↦ if i x < (xs x).length then (xs x).getD (i x) (0, []) else infEntry (n x))
      encIn encDPEntry :=
    ite_decide (unary_lt.comp (hi.prod ((length_list encDPEntry).comp hxs)))
      (listGetDWithInput hxs hi (0, [])) (computableInPolyTime_infEntry' hn)
  exact hite.of_enc_eq fun x ↦ by
    apply congrArg
    rw [getEntry_eq_getD]
    by_cases h : i x < (xs x).length
    · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
        Option.getD_some]
    · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]

theorem computableInPolyTime_initVertexTable' {γ : Type} {encIn : γ ↪ List Bool}
    {r v : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ initVertexTable (r x) (v x)) encIn encDPTable := by
  have hr1 := unary_add.comp (hr.prod (const 1))
  have hval : ComputableInPolyTime (fun x ↦ (1, [v x])) encIn encDPEntry :=
    (const 1).prod ((cons encUnary).comp (hv.prod (const [])))
  exact ((replicate hr1 hval).prod (computableInPolyTime_listReplicateConst (0, []) hr1)).of_enc_eq
    fun x ↦ congrArg _ (initVertexTable_eq_pair (r x) (v x)).symm

theorem computableInPolyTime_getTableOrInit' {γ : Type} {encIn : γ ↪ List Bool}
    {r v : γ → ℕ} {tables : γ → List DPTable}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (ht : ComputableInPolyTime tables encIn (encList encDPTable)) :
    ComputableInPolyTime (fun x ↦ (tables x).getD (v x) (initVertexTable (r x) (v x)))
      encIn encDPTable := by
  have hite : ComputableInPolyTime
      (fun x ↦ if v x < (tables x).length then (tables x).getD (v x) ([], [])
        else initVertexTable (r x) (v x)) encIn encDPTable :=
    ite_decide (unary_lt.comp (hv.prod ((length_list encDPTable).comp ht)))
      (listGetDWithInput ht hv ([], [])) (computableInPolyTime_initVertexTable' hr hv)
  exact hite.of_enc_eq fun x ↦ by
    apply congrArg
    by_cases h : v x < (tables x).length
    · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
        Option.getD_some]
    · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]

theorem computableInPolyTime_dummyBoundaryTable :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ dummyBoundaryTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encDPTable := by
  let E := encPair (encPair encUnary encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) E encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) E encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hdL : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2) E encUnary := snd _ _
  have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 + 1) E encUnary :=
    unary_add.comp (hr.prod (const 1))
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ if q.2 ≤ q.1.2 then (0, []) else infEntry q.1.1.1)
      (encPair E encUnary) encDPEntry :=
    ite_decide (unary_le.comp ((snd E encUnary).prod (hdL.comp (fst E encUnary))))
      (const (0, [])) (computableInPolyTime_infEntry' (hn.comp (fst E encUnary)))
  have hprov := mapWithInput (f := fun (p : (ℕ × ℕ) × ℕ) (e : ℕ) ↦
      if e ≤ p.2 then (0, []) else infEntry p.1.1) (range.comp hr1) hbody
  exact (hprov.prod (computableInPolyTime_listReplicateConst (0, []) hr1)).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_shiftEdgeTable :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × DPTable ↦ shiftEdgeTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encDPTable) encDPTable := by
  let E := encPair (encPair encUnary encUnary) encDPTable
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPTable ↦ p.1.1) E encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPTable ↦ p.1.2) E encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPTable ↦ p.2) E encDPTable := snd _ _
  have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × DPTable ↦ p.1.2 + 1) E encUnary :=
    unary_add.comp (hr.prod (const 1))
  have hprovBody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × DPTable) × ℕ ↦
        if q.2 < q.1.1.2 then getEntry q.1.1.1 q.1.2.1 (q.2 + 1) else infEntry q.1.1.1)
      (encPair E encUnary) encDPEntry :=
    ite_decide (unary_lt.comp ((snd E encUnary).prod (hr.comp (fst E encUnary))))
      (computableInPolyTime_getEntry' (hn.comp (fst E encUnary)) (ht.fst'.comp (fst E encUnary))
        (unary_add.comp ((snd E encUnary).prod (const 1))))
      (computableInPolyTime_infEntry' (hn.comp (fst E encUnary)))
  have hneedBody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × DPTable) × ℕ ↦
        if q.2 == 0 then getEntry q.1.1.1 q.1.2.1 0 else getEntry q.1.1.1 q.1.2.2 (q.2 - 1))
      (encPair E encUnary) encDPEntry :=
    ite (unary_beq (snd E encUnary) (const 0))
      (computableInPolyTime_getEntry' (hn.comp (fst E encUnary)) (ht.fst'.comp (fst E encUnary))
        (const 0))
      (computableInPolyTime_getEntry' (hn.comp (fst E encUnary)) (ht.snd'.comp (fst E encUnary))
        (unary_sub.comp ((snd E encUnary).prod (const 1))))
  have hprov := mapWithInput (f := fun (p : (ℕ × ℕ) × DPTable) (e : ℕ) ↦
      if e < p.1.2 then getEntry p.1.1 p.2.1 (e + 1) else infEntry p.1.1) (range.comp hr1) hprovBody
  have hneed := mapWithInput (f := fun (p : (ℕ × ℕ) × DPTable) (d : ℕ) ↦
      if d == 0 then getEntry p.1.1 p.2.1 0 else getEntry p.1.1 p.2.2 (d - 1))
    (range.comp hr1) hneedBody
  exact (hprov.prod hneed).of_enc_eq fun p ↦ by
    apply congrArg
    apply Prod.ext
    · rw [shiftEdgeTable_fst]; rfl
    · rw [shiftEdgeTable_snd]
      refine List.map_congr_left fun d _ ↦ ?_
      simp only [beq_iff_eq]

/-! ### Encoding-length and size invariants for `combinePointTable`, `runPathTables`,
  `peelCycleTable` -/

lemma getEntry_mem_or_inf (n : ℕ) (xs : List DPEntry) (i : ℕ) :
    getEntry n xs i = infEntry n ∨ getEntry n xs i ∈ xs := by
  rw [getEntry_eq_getD]
  by_cases h : i < xs.length
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]

private lemma length_encDPEntry_entry_le_table {t : DPTable} {e : DPEntry}
    (he : e ∈ t.1 ∨ e ∈ t.2) :
    (encList encUnary e.2).length ≤ (encDPTable t).length := by
  have h1 : (encList encUnary e.2).length ≤ (encDPEntry e).length := by
    simp only [encDPEntry, length_encPair]; omega
  rcases he with h | h
  · have h2 : (encDPEntry e).length ≤ (encList encDPEntry t.1).length :=
      SizedListEncoding.length_elem_le t.1 e h
    have h3 : (encList encDPEntry t.1).length ≤ (encDPTable t).length := by
      simp only [encDPTable, length_encPair]; omega
    omega
  · have h2 : (encDPEntry e).length ≤ (encList encDPEntry t.2).length :=
      SizedListEncoding.length_elem_le t.2 e h
    have h3 : (encList encDPEntry t.2).length ≤ (encDPTable t).length := by
      simp only [encDPTable, length_encPair]; omega
    omega

private lemma addEntry_enc_bound {n B₁ B₂ : ℕ} {a b : DPEntry}
    (ha : (encList encUnary a.2).length ≤ B₁) (hb : (encList encUnary b.2).length ≤ B₂) :
    (addEntry n a b).1 ≤ n + 1 ∧ (encList encUnary (addEntry n a b).2).length ≤ B₁ + B₂ := by
  rw [addEntry_eq_ite]
  split_ifs with h
  · refine ⟨by omega, ?_⟩
    simp only [encList_append, List.length_append]
    omega
  · simp [infEntry_fst, infEntry_snd]

private lemma foldl_combineProv_bound {n : ℕ} {t₁ t₂ : DPTable} {e : ℕ} :
    ∀ (l : List ℕ) (best : DPEntry),
      best.1 ≤ n + 1 →
      (encList encUnary best.2).length ≤ (encDPTable t₁).length + (encDPTable t₂).length →
      let r := l.foldl (fun b off ↦
        let k := e + off
        let c₁ := addEntry n (getEntry n t₁.1 k) (getEntry n t₂.2 k)
        let c₂ := addEntry n (getEntry n t₁.2 k) (getEntry n t₂.1 k)
        minEntry b (minEntry c₁ c₂)) best
      r.1 ≤ n + 1 ∧
        (encList encUnary r.2).length ≤ (encDPTable t₁).length + (encDPTable t₂).length
  | [], best, h1, h2 => ⟨h1, h2⟩
  | off :: xs, best, h1, h2 => by
    simp only [List.foldl_cons]
    have hget : ∀ (t : DPTable) (xs : List DPEntry) (_ : xs = t.1 ∨ xs = t.2) (k : ℕ),
        (encList encUnary (getEntry n xs k).2).length ≤ (encDPTable t).length := by
      intro t xs hxs k
      rcases getEntry_mem_or_inf n xs k with h | h
      · rw [h]; simp [infEntry_snd]
      · rcases hxs with rfl | rfl
        · exact length_encDPEntry_entry_le_table (Or.inl h)
        · exact length_encDPEntry_entry_le_table (Or.inr h)
    let P : DPEntry → Prop := fun x ↦ x.1 ≤ n + 1 ∧
      (encList encUnary x.2).length ≤ (encDPTable t₁).length + (encDPTable t₂).length
    have hc₁ : P (addEntry n (getEntry n t₁.1 (e + off)) (getEntry n t₂.2 (e + off))) :=
      addEntry_enc_bound (hget t₁ t₁.1 (Or.inl rfl) (e + off))
        (hget t₂ t₂.2 (Or.inr rfl) (e + off))
    have hc₂ : P (addEntry n (getEntry n t₁.2 (e + off)) (getEntry n t₂.1 (e + off))) :=
      addEntry_enc_bound (hget t₁ t₁.2 (Or.inr rfl) (e + off))
        (hget t₂ t₂.1 (Or.inl rfl) (e + off))
    have hnext : P _ := minEntry_mem (P := P) ⟨h1, h2⟩ (minEntry_mem (P := P) hc₁ hc₂)
    exact foldl_combineProv_bound xs _ hnext.1 hnext.2

private def combineProvStep (p : ((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) (best : DPEntry)
    (off : ℕ) : DPEntry :=
  let k := p.2 + off
  let c₁ := addEntry p.1.1.1 (getEntry p.1.1.1 p.1.2.1.1 k) (getEntry p.1.1.1 p.1.2.2.2 k)
  let c₂ := addEntry p.1.1.1 (getEntry p.1.1.1 p.1.2.1.2 k) (getEntry p.1.1.1 p.1.2.2.1 k)
  minEntry best (minEntry c₁ c₂)

theorem computableInPolyTime_combinePointTable :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (DPTable × DPTable) ↦ combinePointTable p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encDPTable encDPTable)) encDPTable := by
  let E := encPair (encPair encUnary encUnary) (encPair encDPTable encDPTable)
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (DPTable × DPTable) ↦ p.1.1) E encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × (DPTable × DPTable) ↦ p.1.2) E encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have ht₁ : ComputableInPolyTime (fun p : (ℕ × ℕ) × (DPTable × DPTable) ↦ p.2.1) E encDPTable :=
    (fst encDPTable encDPTable).comp (snd _ _)
  have ht₂ : ComputableInPolyTime (fun p : (ℕ × ℕ) × (DPTable × DPTable) ↦ p.2.2) E encDPTable :=
    (snd encDPTable encDPTable).comp (snd _ _)
  have hr1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (DPTable × DPTable) ↦ p.1.2 + 1) E encUnary :=
    unary_add.comp (hr.prod (const 1))
  let Q := encPair E encUnary
  let R := encPair (encPair Q encDPEntry) encUnary
  have hstep : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) × DPEntry) × ℕ ↦
        combineProvStep r.1.1 r.1.2 r.2) R encDPEntry := by
    unfold combineProvStep
    have hq : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) × DPEntry) × ℕ ↦
        r.1.1) R Q := (fst Q encDPEntry).comp (fst _ _)
    have hp : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) × DPEntry) × ℕ ↦
        r.1.1.1) R E := (fst E encUnary).comp hq
    have he : ComputableInPolyTime (fun r : ((((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) × DPEntry) × ℕ ↦
        r.1.1.2) R encUnary := (snd E encUnary).comp hq
    have hbest : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) × DPEntry) × ℕ ↦ r.1.2) R encDPEntry :=
      (snd Q encDPEntry).comp (fst _ _)
    have hoff : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (DPTable × DPTable)) × ℕ) × DPEntry) × ℕ ↦ r.2) R encUnary :=
      snd _ _
    have hk := unary_add.comp (he.prod hoff)
    have hnR := hn.comp hp
    have ht₁R := ht₁.comp hp
    have ht₂R := ht₂.comp hp
    have hc₁ := computableInPolyTime_addEntry' hnR
      (computableInPolyTime_getEntry' hnR ht₁R.fst' hk)
      (computableInPolyTime_getEntry' hnR ht₂R.snd' hk)
    have hc₂ := computableInPolyTime_addEntry' hnR
      (computableInPolyTime_getEntry' hnR ht₁R.snd' hk)
      (computableInPolyTime_getEntry' hnR ht₂R.fst' hk)
    exact computableInPolyTime_minEntry' hbest (computableInPolyTime_minEntry' hc₁ hc₂)
  have hprovElem : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (DPTable × DPTable)) × ℕ ↦
        (List.range (q.1.1.2 + 1 - q.2)).foldl (combineProvStep q) (infEntry q.1.1.1))
      Q encDPEntry := by
    have hlist : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (DPTable × DPTable)) × ℕ ↦ List.range (q.1.1.2 + 1 - q.2))
        Q (encList encUnary) :=
      range.comp (unary_sub.comp ((hr1.comp (fst E encUnary)).prod (snd E encUnary)))
    have hinit : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (DPTable × DPTable)) × ℕ ↦ infEntry q.1.1.1) Q encDPEntry :=
      computableInPolyTime_infEntry' (hn.comp (fst E encUnary))
    have hB : PolyBounded (fun q : ((ℕ × ℕ) × (DPTable × DPTable)) × ℕ ↦ (Q q).length)
        (fun q ↦ 4 * ((Q q).length + 1)) :=
      PolyBounded.of_forall_le 4 1 fun _ ↦ by simp only [pow_one]; omega
    refine foldlWith (encA := encUnary) (encB := encDPEntry) (encL := encList encUnary)
      (encP := Q) id' hlist hinit hstep hB fun q i _ ↦ ?_
    have hb := foldl_combineProv_bound (n := q.1.1.1) (t₁ := q.1.2.1) (t₂ := q.1.2.2) (e := q.2)
      ((List.range (q.1.1.2 + 1 - q.2)).take i) (infEntry q.1.1.1) (by simp [infEntry_fst])
      (by simp [infEntry_snd])
    have hn_le : q.1.1.1 ≤ (Q q).length := by
      simp only [Q, E, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ht1_le : (encDPTable q.1.2.1).length ≤ (Q q).length := by
      simp only [Q, E, length_encPair]; omega
    have ht2_le : (encDPTable q.1.2.2).length ≤ (Q q).length := by
      simp only [Q, E, length_encPair]; omega
    simp only [encDPEntry, length_encPair, encUnary_apply, List.length_replicate]
    change 2 * (((List.range (q.1.1.2 + 1 - q.2)).take i).foldl (combineProvStep q)
        (infEntry q.1.1.1)).1 + 1 +
      (encList encUnary (((List.range (q.1.1.2 + 1 - q.2)).take i).foldl (combineProvStep q)
        (infEntry q.1.1.1)).2).length ≤ 4 * ((Q q).length + 1)
    have h1 : (((List.range (q.1.1.2 + 1 - q.2)).take i).foldl (combineProvStep q)
        (infEntry q.1.1.1)).1 ≤ q.1.1.1 + 1 := hb.1
    have h2 : (encList encUnary (((List.range (q.1.1.2 + 1 - q.2)).take i).foldl (combineProvStep q)
        (infEntry q.1.1.1)).2).length ≤ (encDPTable q.1.2.1).length + (encDPTable q.1.2.2).length :=
      hb.2
    omega
  have hprov := mapWithInput
    (f := fun (p : (ℕ × ℕ) × (DPTable × DPTable)) (e : ℕ) ↦
      (List.range (p.1.2 + 1 - e)).foldl (combineProvStep (p, e)) (infEntry p.1.1))
    (range.comp hr1) hprovElem
  have hneedBody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (DPTable × DPTable)) × ℕ ↦
        let prov := (List.range (q.1.1.2 + 1)).map fun e ↦
          (List.range (q.1.1.2 + 1 - e)).foldl (combineProvStep (q.1, e)) (infEntry q.1.1.1)
        minEntry (addEntry q.1.1.1 (getEntry q.1.1.1 q.1.2.1.2 q.2)
          (getEntry q.1.1.1 q.1.2.2.2 q.2)) (getEntry q.1.1.1 prov q.2))
      Q encDPEntry :=
    computableInPolyTime_minEntry'
      (computableInPolyTime_addEntry' (hn.comp (fst E encUnary))
        (computableInPolyTime_getEntry' (hn.comp (fst E encUnary))
          (ht₁.snd'.comp (fst E encUnary)) (snd E encUnary))
        (computableInPolyTime_getEntry' (hn.comp (fst E encUnary))
          (ht₂.snd'.comp (fst E encUnary)) (snd E encUnary)))
      (computableInPolyTime_getEntry' (hn.comp (fst E encUnary))
        (hprov.comp (fst E encUnary)) (snd E encUnary))
  have hneed := mapWithInput
    (f := fun (p : (ℕ × ℕ) × (DPTable × DPTable)) (d : ℕ) ↦
      let prov := (List.range (p.1.2 + 1)).map fun e ↦
        (List.range (p.1.2 + 1 - e)).foldl (combineProvStep (p, e)) (infEntry p.1.1)
      minEntry (addEntry p.1.1 (getEntry p.1.1 p.2.1.2 d) (getEntry p.1.1 p.2.2.2 d))
        (getEntry p.1.1 prov d))
    (range.comp hr1) hneedBody
  exact (hprov.prod hneed).of_enc_eq fun p ↦ by
    apply congrArg
    apply Prod.ext
    · rw [combinePointTable_fst]; unfold combineProvStep; rfl
    · rw [combinePointTable_snd, combinePointTable_fst]; unfold combineProvStep; rfl

/-- Soft polynomial encoding-size bound on a `DPTable` (entries have cost `≤ n + 1` and center-list
encoding length `≤ B`). -/
def TableSoftBound (n r B : ℕ) (t : DPTable) : Prop :=
  t.1.length = r + 1 ∧ t.2.length = r + 1 ∧
    (∀ e ∈ t.1, e.1 ≤ n + 1 ∧ (encList encUnary e.2).length ≤ B) ∧
    (∀ e ∈ t.2, e.1 ≤ n + 1 ∧ (encList encUnary e.2).length ≤ B)

private lemma tableSoftBound_dummy (n r dL : ℕ) :
    TableSoftBound n r 0 (dummyBoundaryTable n r dL) := by
  refine ⟨by simp [dummyBoundaryTable_fst], by simp [dummyBoundaryTable_snd], fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · rw [dummyBoundaryTable_fst] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    split_ifs <;> simp [infEntry_fst, infEntry_snd]
  · rw [dummyBoundaryTable_snd] at he
    rw [(List.mem_replicate.mp he).2]; simp

private lemma tableSoftBound_shift {n r B : ℕ} {t : DPTable} (h : TableSoftBound n r B t) :
    TableSoftBound n r B (shiftEdgeTable n r t) := by
  refine ⟨by simp [shiftEdgeTable_fst], by simp [shiftEdgeTable_snd], fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · rw [shiftEdgeTable_fst] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    split_ifs
    · rcases getEntry_mem_or_inf n t.1 (i + 1) with heq | hmem
      · rw [heq]; simp [infEntry_fst, infEntry_snd]
      · exact h.2.2.1 _ hmem
    · simp [infEntry_fst, infEntry_snd]
  · rw [shiftEdgeTable_snd] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    split_ifs
    · rcases getEntry_mem_or_inf n t.1 0 with heq | hmem
      · rw [heq]; simp [infEntry_fst, infEntry_snd]
      · exact h.2.2.1 _ hmem
    · rcases getEntry_mem_or_inf n t.2 (i - 1) with heq | hmem
      · rw [heq]; simp [infEntry_fst, infEntry_snd]
      · exact h.2.2.2 _ hmem

private lemma tableSoftBound_combine {n r B₁ B₂ : ℕ} {t₁ t₂ : DPTable}
    (h1 : TableSoftBound n r B₁ t₁)
    (h2 : ∀ e ∈ t₂.1 ++ t₂.2, (encList encUnary e.2).length ≤ B₂) :
    TableSoftBound n r (B₁ + B₂) (combinePointTable n r t₁ t₂) := by
  let P : DPEntry → Prop := fun y ↦ y.1 ≤ n + 1 ∧ (encList encUnary y.2).length ≤ B₁ + B₂
  have hg1 : ∀ (xs : List DPEntry) (_ : xs = t₁.1 ∨ xs = t₁.2) (k : ℕ),
      (encList encUnary (getEntry n xs k).2).length ≤ B₁ := by
    intro xs hxs k
    rcases getEntry_mem_or_inf n xs k with heq | hmem
    · rw [heq]; simp [infEntry_snd]
    · rcases hxs with rfl | rfl
      · exact (h1.2.2.1 _ hmem).2
      · exact (h1.2.2.2 _ hmem).2
  have hg2 : ∀ (xs : List DPEntry) (_ : xs = t₂.1 ∨ xs = t₂.2) (k : ℕ),
      (encList encUnary (getEntry n xs k).2).length ≤ B₂ := by
    intro xs hxs k
    rcases getEntry_mem_or_inf n xs k with heq | hmem
    · rw [heq]; simp [infEntry_snd]
    · rcases hxs with rfl | rfl
      · exact h2 _ (List.mem_append_left _ hmem)
      · exact h2 _ (List.mem_append_right _ hmem)
  have hprov_bound : ∀ e ∈ (combinePointTable n r t₁ t₂).1, P e := by
    intro x hx
    rw [combinePointTable_fst] at hx
    obtain ⟨idx, -, rfl⟩ := List.mem_map.mp hx
    have hfold : ∀ (l : List ℕ) (init : DPEntry), P init →
        P (l.foldl (fun b off ↦
          let k := idx + off
          let c₁ := addEntry n (getEntry n t₁.1 k) (getEntry n t₂.2 k)
          let c₂ := addEntry n (getEntry n t₁.2 k) (getEntry n t₂.1 k)
          minEntry b (minEntry c₁ c₂)) init) := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons off xs ih =>
        intro init hi
        have hc₁ : P (addEntry n (getEntry n t₁.1 (idx + off)) (getEntry n t₂.2 (idx + off))) :=
          addEntry_enc_bound (hg1 t₁.1 (Or.inl rfl) _) (hg2 t₂.2 (Or.inr rfl) _)
        have hc₂ : P (addEntry n (getEntry n t₁.2 (idx + off)) (getEntry n t₂.1 (idx + off))) :=
          addEntry_enc_bound (hg1 t₁.2 (Or.inr rfl) _) (hg2 t₂.1 (Or.inl rfl) _)
        exact ih _ (minEntry_mem (P := P) hi (minEntry_mem (P := P) hc₁ hc₂))
    exact hfold _ _ (by simp [P, infEntry_fst, infEntry_snd])
  refine ⟨by simp [combinePointTable_fst], by simp [combinePointTable_snd], hprov_bound,
    fun x hx ↦ ?_⟩
  rw [combinePointTable_snd] at hx
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hx
  have hadd : P (addEntry n (getEntry n t₁.2 d) (getEntry n t₂.2 d)) :=
    addEntry_enc_bound (hg1 t₁.2 (Or.inr rfl) d) (hg2 t₂.2 (Or.inr rfl) d)
  refine minEntry_mem (P := P) hadd ?_
  rcases getEntry_mem_or_inf n (combinePointTable n r t₁ t₂).1 d with heq | hmem
  · rw [heq]; simp [P, infEntry_fst, infEntry_snd]
  · exact hprov_bound _ hmem

lemma length_encDPTable_of_softBound {n r B : ℕ} {t : DPTable}
    (h : TableSoftBound n r B t) :
    (encDPTable t).length ≤ 3 * ((r + 1) * (2 * (2 * (n + 1) + 1 + B) + 1)) + 1 := by
  have he : ∀ xs : List DPEntry, xs.length = r + 1 →
      (∀ e ∈ xs, e.1 ≤ n + 1 ∧ (encList encUnary e.2).length ≤ B) →
      (encList encDPEntry xs).length ≤ (r + 1) * (2 * (2 * (n + 1) + 1 + B) + 1) := by
    intro xs hlen hmem
    have hb := length_encList_le encDPEntry xs (b := 2 * (n + 1) + 1 + B) fun e he ↦ by
      have hm := hmem e he
      simp only [encDPEntry, length_encPair, encUnary_apply, List.length_replicate]
      omega
    rw [hlen] at hb
    exact hb
  have h1 := he t.1 h.1 h.2.2.1
  have h2 := he t.2 h.2.1 h.2.2.2
  simp only [encDPTable, length_encPair]
  omega

/-- Framed encoding of the input tuple `(((n, r), dL), vs, tables)` for `runPathTables`. -/
abbrev encRunPathIn : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encList encUnary))
    (encList encDPTable)

private abbrev encRunPathPar : (ℕ × ℕ) × List DPTable ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList encDPTable)

theorem computableInPolyTime_runPathTables :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable) ↦
        runPathTables p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encRunPathIn encDPTable := by
  have hnr : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ p.1.1.1)
      encRunPathIn (encPair encUnary encUnary) :=
    (fst _ encUnary).comp ((fst _ (encList encUnary)).comp (fst _ _))
  have hn : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ p.1.1.1.1)
      encRunPathIn encUnary := (fst encUnary encUnary).comp hnr
  have hr : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ p.1.1.1.2)
      encRunPathIn encUnary := (snd encUnary encUnary).comp hnr
  have hdL : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ p.1.1.2)
      encRunPathIn encUnary := (snd _ encUnary).comp ((fst _ (encList encUnary)).comp (fst _ _))
  have hvs : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ p.1.2)
      encRunPathIn (encList encUnary) := (snd _ (encList encUnary)).comp (fst _ _)
  have htabs : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ p.2)
      encRunPathIn (encList encDPTable) := snd _ _
  have hpar := hnr.prod htabs
  have hinit : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦
        dummyBoundaryTable p.1.1.1.1 p.1.1.1.2 p.1.1.2)
      encRunPathIn encDPTable :=
    (computableInPolyTime_dummyBoundaryTable.comp ((hn.prod hr).prod hdL)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  let S := encPair (encPair encRunPathPar encDPTable) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦
        combinePointTable q.1.1.1.1 q.1.1.1.2
          (shiftEdgeTable q.1.1.1.1 q.1.1.1.2 q.1.2)
          (q.1.1.2.getD q.2 (initVertexTable q.1.1.1.2 q.2)))
      S encDPTable := by
    have hparS : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦ q.1.1) S encRunPathPar :=
      (fst encRunPathPar encDPTable).comp (fst _ _)
    have hnrS : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦ q.1.1.1) S (encPair encUnary encUnary)
          :=
      (fst _ (encList encDPTable)).comp hparS
    have hrS : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦ q.1.1.1.2) S encUnary :=
      (snd encUnary encUnary).comp hnrS
    have htabsS : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦ q.1.1.2) S (encList encDPTable) :=
      (snd _ (encList encDPTable)).comp hparS
    have hcurS : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦ q.1.2) S encDPTable :=
      (snd encRunPathPar encDPTable).comp (fst _ _)
    have hvS : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦ q.2) S encUnary := snd _ _
    have hsh : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × DPTable) × ℕ ↦
          shiftEdgeTable q.1.1.1.1 q.1.1.1.2 q.1.2) S encDPTable :=
      (computableInPolyTime_shiftEdgeTable.comp (hnrS.prod hcurS)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have htv := computableInPolyTime_getTableOrInit' hrS hvS htabsS
    exact (computableInPolyTime_combinePointTable.comp (hnrS.prod (hsh.prod htv))).of_enc_eq
      fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
  have hB : PolyBounded (fun p : (((ℕ × ℕ) × ℕ) × List ℕ) × List DPTable ↦ (encRunPathIn p).length)
      (fun p ↦ 40 * ((encRunPathIn p).length + 1) ^ 3) :=
    PolyBounded.of_forall_le 40 3 fun _ ↦ le_rfl
  have hfold := foldlWith (encA := encUnary) (encB := encDPTable) (encL := encList encUnary)
    (encP := encRunPathPar)
    (step := fun par cur v ↦ combinePointTable par.1.1 par.1.2
      (shiftEdgeTable par.1.1 par.1.2 cur) (par.2.getD v (initVertexTable par.1.2 v)))
    hpar hvs hinit hstep hB fun p i _ ↦ by
      set L := (encRunPathIn p).length
      have hn_le : p.1.1.1.1 ≤ L := by
        simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hr_le : p.1.1.1.2 ≤ L := by
        simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hvs_len : p.1.2.length ≤ L := by
        have := list_length_le_encList_unary p.1.2
        simp only [L, length_encPair]; omega
      have htab_le : (encList encDPTable p.2).length ≤ L := by
        simp only [L, length_encPair]; omega
      set B₀ := 3 * L + 1
      have haux : ∀ (xs : List ℕ) (_ : ∀ v ∈ xs, v ≤ L) (cur : DPTable) (B : ℕ),
          TableSoftBound p.1.1.1.1 p.1.1.1.2 B cur →
          TableSoftBound p.1.1.1.1 p.1.1.1.2 (B + xs.length * B₀)
            (xs.foldl (fun c v ↦
              combinePointTable p.1.1.1.1 p.1.1.1.2
                (shiftEdgeTable p.1.1.1.1 p.1.1.1.2 c)
                (p.2.getD v (initVertexTable p.1.1.1.2 v))) cur) := by
        intro xs
        induction xs with
        | nil => intro _ cur B hc; simpa using hc
        | cons v vs ih =>
          intro hvs' cur B hc
          simp only [List.foldl_cons, List.length_cons]
          have hv_le : v ≤ L := hvs' v List.mem_cons_self
          have htv : ∀ e ∈ (p.2.getD v (initVertexTable p.1.1.1.2 v)).1 ++
              (p.2.getD v (initVertexTable p.1.1.1.2 v)).2,
              (encList encUnary e.2).length ≤ B₀ := by
            intro e he
            by_cases hlt : v < p.2.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at he
              have ht_mem : p.2[v]'hlt ∈ p.2 := List.getElem_mem hlt
              have he_le : (encList encUnary e.2).length ≤ (encDPTable (p.2[v]'hlt)).length :=
                length_encDPEntry_entry_le_table (List.mem_append.mp he)
              have ht_le : (encDPTable (p.2[v]'hlt)).length ≤ (encList encDPTable p.2).length :=
                SizedListEncoding.length_elem_le p.2 _ ht_mem
              omega
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                Option.getD_none] at he
              rcases List.mem_append.mp he with h1 | h2
              · rw [(List.mem_replicate.mp h1).2]
                simp only [encList_cons, encList_nil, List.append_nil, length_frame,
                  encUnary_apply, List.length_replicate]
                omega
              · rw [(List.mem_replicate.mp h2).2]; simp
          have hstep' := tableSoftBound_combine (tableSoftBound_shift hc) htv
          have hrec := ih (fun w hw ↦ hvs' w (List.mem_cons_of_mem v hw)) _ (B + B₀) hstep'
          have harith : B + B₀ + vs.length * B₀ = B + (vs.length + 1) * B₀ := by ring
          rwa [harith] at hrec
      have htake_mem : ∀ v ∈ p.1.2.take i, v ≤ L := fun v hv ↦ by
        have := mem_le_encList_unary p.1.2 (List.mem_of_mem_take hv)
        simp only [L, length_encPair]; omega
      have hsoft := haux (p.1.2.take i) htake_mem
        (dummyBoundaryTable p.1.1.1.1 p.1.1.1.2 p.1.1.2) 0
        (tableSoftBound_dummy p.1.1.1.1 p.1.1.1.2 p.1.1.2)
      rw [zero_add] at hsoft
      have hlen_enc := length_encDPTable_of_softBound hsoft
      have htake_le : (p.1.2.take i).length ≤ L := by
        have : (p.1.2.take i).length ≤ p.1.2.length := by simp
        omega
      have hB_le : (p.1.2.take i).length * B₀ ≤ L * (3 * L + 1) :=
        Nat.mul_le_mul_right B₀ htake_le
      have hinner : 2 * (2 * (p.1.1.1.1 + 1) + 1 + (p.1.2.take i).length * B₀) + 1 ≤
          10 * (L + 1) ^ 2 := by nlinarith
      have hprod : (p.1.1.1.2 + 1) *
          (2 * (2 * (p.1.1.1.1 + 1) + 1 + (p.1.2.take i).length * B₀) + 1) ≤
          (L + 1) * (10 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) hinner
      have hpow : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
      dsimp only
      exact hlen_enc.trans (by nlinarith)
  exact (computableInPolyTime_shiftEdgeTable.comp (hnr.prod hfold)).of_enc_eq fun p ↦
    congrArg _ (by
      dsimp only [Function.comp_apply]
      rw [runPathTables_eq_foldl])

/-- Framed encoding of the input tuple `(((n, r), vs), tables)` for `peelCycleTable`. -/
abbrev encPeelCycleIn : ((ℕ × ℕ) × List ℕ) × List DPTable ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encDPTable)

private def peelCycleProvStep (p : (((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ)
    (best : DPEntry) (off : ℕ) : DPEntry :=
  let k := p.2 + off
  let f := getEntry p.1.1.1.1 (p.1.1.2.getD k ([], [])).1 k
  let b := getEntry p.1.1.1.1 (p.1.2.getD k ([], [])).1 k
  minEntry best (minEntry f b)

private lemma foldl_peelCycleProv_bound (n : ℕ) (rpFwd rpRev : List DPTable) (e : ℕ) :
    ∀ (l : List ℕ) (best : DPEntry),
      (encDPEntry best).length ≤ 2 * (n + 1) + 1 + (encList encDPTable rpFwd).length +
        (encList encDPTable rpRev).length →
      (encDPEntry (l.foldl (fun b off ↦
        let k := e + off
        let f := getEntry n (rpFwd.getD k ([], [])).1 k
        let bv := getEntry n (rpRev.getD k ([], [])).1 k
        minEntry b (minEntry f bv)) best)).length ≤
      2 * (n + 1) + 1 + (encList encDPTable rpFwd).length +
        (encList encDPTable rpRev).length
  | [], best, hb => hb
  | off :: xs, best, hb => by
    simp only [List.foldl_cons]
    have hget : ∀ (rp : List DPTable) (k : ℕ),
        (encDPEntry (getEntry n (rp.getD k ([], [])).1 k)).length ≤
          2 * (n + 1) + 1 + (encList encDPTable rp).length := by
      intro rp k
      rcases getEntry_mem_or_inf n (rp.getD k ([], [])).1 k with heq | hmem
      · rw [heq]; simp [infEntry_eq_pair, encDPEntry]
      · by_cases hlt : k < rp.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hmem
          have h1 : (encDPEntry (getEntry n (rp.getD k ([], [])).1 k)).length ≤
              (encList encDPEntry (rp[k]'hlt).1).length := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact SizedListEncoding.length_elem_le _ _ hmem
          have h2 : (encList encDPEntry (rp[k]'hlt).1).length ≤
            (encDPTable (rp[k]'hlt)).length := by
            simp only [encDPTable, length_encPair]; omega
          have h3 : (encDPTable (rp[k]'hlt)).length ≤ (encList encDPTable rp).length :=
            SizedListEncoding.length_elem_le rp _ (List.getElem_mem hlt)
          omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            Option.getD_none] at hmem
          simp at hmem
    let P : DPEntry → Prop := fun x ↦ (encDPEntry x).length ≤
      2 * (n + 1) + 1 + (encList encDPTable rpFwd).length + (encList encDPTable rpRev).length
    have hf : P (getEntry n (rpFwd.getD (e + off) ([], [])).1 (e + off)) :=
      (hget rpFwd (e + off)).trans (Nat.le_add_right _ _)
    have hbv : P (getEntry n (rpRev.getD (e + off) ([], [])).1 (e + off)) := by
      have := hget rpRev (e + off); dsimp only [P]; omega
    have hnext : P _ := minEntry_mem (P := P) hb (minEntry_mem (P := P) hf hbv)
    exact foldl_peelCycleProv_bound n rpFwd rpRev e xs _ hnext

theorem computableInPolyTime_peelCycleTable :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ peelCycleTable p.1.1.1 p.1.1.2 p.1.2 p.2)
      encPeelCycleIn encDPTable := by
  have hnr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ p.1.1)
      encPeelCycleIn (encPair encUnary encUnary) :=
    (fst _ (encList encUnary)).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ p.1.1.2)
      encPeelCycleIn encUnary := (snd encUnary encUnary).comp hnr
  have hvs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ p.1.2)
      encPeelCycleIn (encList encUnary) := (snd _ (encList encUnary)).comp (fst _ _)
  have htabs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ p.2)
      encPeelCycleIn (encList encDPTable) := snd _ _
  have hr1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ p.1.1.2 + 1)
      encPeelCycleIn encUnary := unary_add.comp (hr.prod (const 1))
  have hvsRev : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List DPTable ↦ p.1.2.reverse)
      encPeelCycleIn (encList encUnary) := (listReverse encUnary).comp hvs
  have hnrQ : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List DPTable) × ℕ ↦ q.1.1.1)
      (encPair encPeelCycleIn encUnary) (encPair encUnary encUnary) :=
    hnr.comp (fst encPeelCycleIn encUnary)
  have hvsQ : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List DPTable) × ℕ ↦ q.1.1.2)
      (encPair encPeelCycleIn encUnary) (encList encUnary) :=
    hvs.comp (fst encPeelCycleIn encUnary)
  have hvsRevQ : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List DPTable) × ℕ ↦ q.1.1.2.reverse)
      (encPair encPeelCycleIn encUnary) (encList encUnary) :=
    hvsRev.comp (fst encPeelCycleIn encUnary)
  have htabsQ : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List DPTable) × ℕ ↦ q.1.2)
      (encPair encPeelCycleIn encUnary) (encList encDPTable) :=
    htabs.comp (fst encPeelCycleIn encUnary)
  have hrpFwdBody : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List DPTable) × ℕ ↦
        runPathTables q.1.1.1.1 q.1.1.1.2 q.2 q.1.1.2 q.1.2)
      (encPair encPeelCycleIn encUnary) encDPTable :=
    (computableInPolyTime_runPathTables.comp
      (((hnrQ.prod (snd encPeelCycleIn encUnary)).prod hvsQ).prod htabsQ)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hrpRevBody : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List DPTable) × ℕ ↦
        runPathTables q.1.1.1.1 q.1.1.1.2 q.2 q.1.1.2.reverse q.1.2)
      (encPair encPeelCycleIn encUnary) encDPTable :=
    (computableInPolyTime_runPathTables.comp
      (((hnrQ.prod (snd encPeelCycleIn encUnary)).prod hvsRevQ).prod htabsQ)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hrpFwd := mapWithInput
    (f := fun (p : ((ℕ × ℕ) × List ℕ) × List DPTable) (k : ℕ) ↦
      runPathTables p.1.1.1 p.1.1.2 k p.1.2 p.2)
    (range.comp hr1) hrpFwdBody
  have hrpRev := mapWithInput
    (f := fun (p : ((ℕ × ℕ) × List ℕ) × List DPTable) (k : ℕ) ↦
      runPathTables p.1.1.1 p.1.1.2 k p.1.2.reverse p.2)
    (range.comp hr1) hrpRevBody
  let M := encPair (encPair (encPair encUnary encUnary) (encList encDPTable)) (encList encDPTable)
  have hpost : ComputableInPolyTime
      (fun m : ((ℕ × ℕ) × List DPTable) × List DPTable ↦
        let provC := (List.range (m.1.1.2 + 1)).map fun e ↦
          (List.range (m.1.1.2 - e)).foldl (peelCycleProvStep (m, e)) (infEntry m.1.1.1)
        let needC := (List.range (m.1.1.2 + 1)).map fun d ↦
          minEntry (getEntry m.1.1.1 (m.1.2.getD d ([], [])).2 d) (getEntry m.1.1.1 provC d)
        (provC, needC))
      M encDPTable := by
    have hnM : ComputableInPolyTime (fun m : ((ℕ × ℕ) × List DPTable) × List DPTable ↦ m.1.1.1)
        M encUnary := (fst encUnary encUnary).comp ((fst _ (encList encDPTable)).comp (fst _ _))
    have hrM : ComputableInPolyTime (fun m : ((ℕ × ℕ) × List DPTable) × List DPTable ↦ m.1.1.2)
        M encUnary := (snd encUnary encUnary).comp ((fst _ (encList encDPTable)).comp (fst _ _))
    have hfM : ComputableInPolyTime (fun m : ((ℕ × ℕ) × List DPTable) × List DPTable ↦ m.1.2)
        M (encList encDPTable) := (snd _ (encList encDPTable)).comp (fst _ _)
    have hbM : ComputableInPolyTime (fun m : ((ℕ × ℕ) × List DPTable) × List DPTable ↦ m.2)
        M (encList encDPTable) := snd _ _
    have hr1M : ComputableInPolyTime (fun m : ((ℕ × ℕ) × List DPTable) × List DPTable ↦ m.1.1.2 + 1)
        M encUnary := unary_add.comp (hrM.prod (const 1))
    let Q := encPair M encUnary
    let R := encPair (encPair Q encDPEntry) encUnary
    have hstepR : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ) × DPEntry) × ℕ ↦
          peelCycleProvStep r.1.1 r.1.2 r.2) R encDPEntry := by
      have hq : ComputableInPolyTime
          (fun r : (((((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ) × DPEntry) × ℕ ↦ r.1.1) R Q :=
        (fst Q encDPEntry).comp (fst _ _)
      have hm : ComputableInPolyTime
          (fun r : (((((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ) × DPEntry) × ℕ ↦ r.1.1.1) R M :=
        (fst M encUnary).comp hq
      have he : ComputableInPolyTime
          (fun r : (((((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ) × DPEntry) × ℕ ↦ r.1.1.2)
          R encUnary := (snd M encUnary).comp hq
      have hbest : ComputableInPolyTime
          (fun r : (((((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ) × DPEntry) × ℕ ↦ r.1.2)
          R encDPEntry := (snd Q encDPEntry).comp (fst _ _)
      have hoff : ComputableInPolyTime
          (fun r : (((((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ) × DPEntry) × ℕ ↦ r.2)
          R encUnary := snd _ _
      have hk := unary_add.comp (he.prod hoff)
      have hnR := hnM.comp hm
      have hfR := computableInPolyTime_getEntry' hnR
        (listGetDWithInput (hfM.comp hm) hk ([], [])).fst' hk
      have hbR := computableInPolyTime_getEntry' hnR
        (listGetDWithInput (hbM.comp hm) hk ([], [])).fst' hk
      exact (computableInPolyTime_minEntry' hbest
        (computableInPolyTime_minEntry' hfR hbR)).of_enc_eq fun _ ↦
        congrArg _ (by unfold peelCycleProvStep; dsimp only [Function.comp_apply])
    have hprovElem : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ ↦
          (List.range (q.1.1.1.2 - q.2)).foldl (peelCycleProvStep q) (infEntry q.1.1.1.1))
        Q encDPEntry := by
      have hlist := range.comp (unary_sub.comp ((hrM.comp (fst M encUnary)).prod (snd M encUnary)))
      have hinit := computableInPolyTime_infEntry' (hnM.comp (fst M encUnary))
      have hB : PolyBounded
          (fun q : (((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ ↦ (Q q).length)
          (fun q ↦ 4 * ((Q q).length + 1)) :=
        PolyBounded.of_forall_le 4 1 fun _ ↦ by simp only [pow_one]; omega
      refine foldlWith (encA := encUnary) (encB := encDPEntry) (encL := encList encUnary)
        (encP := Q) id' hlist hinit hstepR hB fun q i _ ↦ ?_
      have hb := foldl_peelCycleProv_bound q.1.1.1.1 q.1.1.2 q.1.2 q.2
        ((List.range (q.1.1.1.2 - q.2)).take i) (infEntry q.1.1.1.1) (by
          simp [infEntry_eq_pair, encDPEntry]; omega)
      have hn_le : q.1.1.1.1 ≤ (Q q).length := by
        simp only [Q, M, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hf_le : (encList encDPTable q.1.1.2).length ≤ (Q q).length := by
        simp only [Q, M, length_encPair]; omega
      have hb_le : (encList encDPTable q.1.2).length ≤ (Q q).length := by
        simp only [Q, M, length_encPair]; omega
      exact hb.trans (by omega)
    have hprov := mapWithInput
      (f := fun (m : ((ℕ × ℕ) × List DPTable) × List DPTable) (e : ℕ) ↦
        (List.range (m.1.1.2 - e)).foldl (peelCycleProvStep (m, e)) (infEntry m.1.1.1))
      (range.comp hr1M) hprovElem
    have hneedBody : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List DPTable) × List DPTable) × ℕ ↦
          let provC := (List.range (q.1.1.1.2 + 1)).map fun e ↦
            (List.range (q.1.1.1.2 - e)).foldl (peelCycleProvStep (q.1, e)) (infEntry q.1.1.1.1)
          minEntry (getEntry q.1.1.1.1 (q.1.1.2.getD q.2 ([], [])).2 q.2)
            (getEntry q.1.1.1.1 provC q.2))
        Q encDPEntry :=
      (computableInPolyTime_minEntry'
        (computableInPolyTime_getEntry' (hnM.comp (fst M encUnary))
          (listGetDWithInput (hfM.comp (fst M encUnary)) (snd M encUnary) ([], [])).snd'
          (snd M encUnary))
        (computableInPolyTime_getEntry' (hnM.comp (fst M encUnary))
          (hprov.comp (fst M encUnary)) (snd M encUnary))).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hneed := mapWithInput
      (f := fun (m : ((ℕ × ℕ) × List DPTable) × List DPTable) (d : ℕ) ↦
        let provC := (List.range (m.1.1.2 + 1)).map fun e ↦
          (List.range (m.1.1.2 - e)).foldl (peelCycleProvStep (m, e)) (infEntry m.1.1.1)
        minEntry (getEntry m.1.1.1 (m.1.2.getD d ([], [])).2 d) (getEntry m.1.1.1 provC d))
      (range.comp hr1M) hneedBody
    exact hprov.prod hneed
  exact (hpost.comp ((hnr.prod hrpFwd).prod hrpRev)).of_enc_eq fun p ↦ congrArg _ (by
    dsimp only [Function.comp_apply]
    apply Prod.ext
    · rw [peelCycleTable_fst]; unfold peelCycleProvStep; rfl
    · rw [peelCycleTable_snd, peelCycleTable_fst]; unfold peelCycleProvStep; rfl)

/-! ### Hard size invariant preserved across cactus peeling steps -/

/-- Hard polynomial size invariant for DP entries during `cactusRDomList`. -/
def EntryHardBound (n : ℕ) (e : DPEntry) : Prop :=
  e.1 ≤ n + 1 ∧ e.2.length ≤ e.1 ∧ ∀ x ∈ e.2, x ≤ n

/-- Hard polynomial size invariant for DP tables during `cactusRDomList`. -/
def TableHardBound (n r : ℕ) (t : DPTable) : Prop :=
  t.1.length = r + 1 ∧ t.2.length = r + 1 ∧
    (∀ e ∈ t.1, EntryHardBound n e) ∧ (∀ e ∈ t.2, EntryHardBound n e)

lemma entryHardBound_inf (n : ℕ) : EntryHardBound n (infEntry n) :=
  ⟨le_rfl, by simp [infEntry_snd], by simp [infEntry_snd]⟩

lemma entryHardBound_add {n : ℕ} {a b : DPEntry}
    (ha : EntryHardBound n a) (hb : EntryHardBound n b) :
    EntryHardBound n (addEntry n a b) := by
  rw [addEntry_eq_ite]
  split_ifs with h
  · have ha2 := ha.2.1
    have hb2 := hb.2.1
    refine ⟨by omega, by simp only [List.length_append]; omega, fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact ha.2.2 x h1
    · exact hb.2.2 x h2
  · exact entryHardBound_inf n

lemma tableHardBound_init {n r v : ℕ} (hv : v ≤ n) :
    TableHardBound n r (initVertexTable r v) := by
  refine ⟨by simp [initVertexTable_fst], by simp [initVertexTable_snd], fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · rw [initVertexTable_fst] at he
    rw [(List.mem_replicate.mp he).2]
    exact ⟨by omega, by simp, fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hv⟩
  · rw [initVertexTable_snd] at he
    rw [(List.mem_replicate.mp he).2]
    exact ⟨by omega, by simp, by simp⟩

lemma tableHardBound_dummy (n r dL : ℕ) :
    TableHardBound n r (dummyBoundaryTable n r dL) := by
  refine ⟨by simp [dummyBoundaryTable_fst], by simp [dummyBoundaryTable_snd], fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · rw [dummyBoundaryTable_fst] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    split_ifs
    · exact ⟨by omega, by simp, by simp⟩
    · exact entryHardBound_inf n
  · rw [dummyBoundaryTable_snd] at he
    rw [(List.mem_replicate.mp he).2]
    exact ⟨by omega, by simp, by simp⟩

lemma tableHardBound_shift {n r : ℕ} {t : DPTable} (h : TableHardBound n r t) :
    TableHardBound n r (shiftEdgeTable n r t) := by
  refine ⟨by simp [shiftEdgeTable_fst], by simp [shiftEdgeTable_snd], fun e he ↦ ?_,
    fun e he ↦ ?_⟩
  · rw [shiftEdgeTable_fst] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    split_ifs
    · rcases getEntry_mem_or_inf n t.1 (i + 1) with heq | hm
      · rw [heq]; exact entryHardBound_inf n
      · exact h.2.2.1 _ hm
    · exact entryHardBound_inf n
  · rw [shiftEdgeTable_snd] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    split_ifs
    · rcases getEntry_mem_or_inf n t.1 0 with heq | hm
      · rw [heq]; exact entryHardBound_inf n
      · exact h.2.2.1 _ hm
    · rcases getEntry_mem_or_inf n t.2 (i - 1) with heq | hm
      · rw [heq]; exact entryHardBound_inf n
      · exact h.2.2.2 _ hm

lemma tableHardBound_combine {n r : ℕ} {t₁ t₂ : DPTable}
    (h1 : TableHardBound n r t₁) (h2 : TableHardBound n r t₂) :
    TableHardBound n r (combinePointTable n r t₁ t₂) := by
  have hg : ∀ (t : DPTable) (_ : TableHardBound n r t) (xs : List DPEntry)
      (_ : xs = t.1 ∨ xs = t.2) (k : ℕ), EntryHardBound n (getEntry n xs k) := by
    intro t ht xs hxs k
    rcases getEntry_mem_or_inf n xs k with heq | hm
    · rw [heq]; exact entryHardBound_inf n
    · rcases hxs with rfl | rfl
      · exact ht.2.2.1 _ hm
      · exact ht.2.2.2 _ hm
  have hprov : ∀ e ∈ (combinePointTable n r t₁ t₂).1, EntryHardBound n e := by
    intro e he
    rw [combinePointTable_fst] at he
    obtain ⟨idx, -, rfl⟩ := List.mem_map.mp he
    have hfold : ∀ (l : List ℕ) (init : DPEntry), EntryHardBound n init →
        EntryHardBound n (l.foldl (fun best off ↦
          let k := idx + off
          let c₁ := addEntry n (getEntry n t₁.1 k) (getEntry n t₂.2 k)
          let c₂ := addEntry n (getEntry n t₁.2 k) (getEntry n t₂.1 k)
          minEntry best (minEntry c₁ c₂)) init) := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons off xs ih =>
        intro init hi
        exact ih _ (minEntry_mem (P := EntryHardBound n) hi
          (minEntry_mem (P := EntryHardBound n)
            (entryHardBound_add (hg t₁ h1 t₁.1 (Or.inl rfl) _) (hg t₂ h2 t₂.2 (Or.inr rfl) _))
            (entryHardBound_add (hg t₁ h1 t₁.2 (Or.inr rfl) _) (hg t₂ h2 t₂.1 (Or.inl rfl) _))))
    exact hfold _ _ (entryHardBound_inf n)
  refine ⟨by simp [combinePointTable_fst], by simp [combinePointTable_snd], hprov,
    fun e he ↦ ?_⟩
  rw [combinePointTable_snd] at he
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
  refine minEntry_mem (P := EntryHardBound n)
    (entryHardBound_add (hg t₁ h1 t₁.2 (Or.inr rfl) d) (hg t₂ h2 t₂.2 (Or.inr rfl) d)) ?_
  rcases getEntry_mem_or_inf n (combinePointTable n r t₁ t₂).1 d with heq | hm
  · rw [heq]; exact entryHardBound_inf n
  · exact hprov _ hm

lemma tableHardBound_runPath {n r dL : ℕ} {vs : List ℕ} {tables : List DPTable}
    (hvs : ∀ v ∈ vs, v ≤ n) (htabs : ∀ t ∈ tables, TableHardBound n r t) :
    TableHardBound n r (runPathTables n r dL vs tables) := by
  rw [runPathTables_eq_foldl]
  refine tableHardBound_shift ?_
  have hfold : ∀ (l : List ℕ) (_ : ∀ v ∈ l, v ≤ n) (cur : DPTable),
      TableHardBound n r cur →
      TableHardBound n r (l.foldl (fun c v ↦
        combinePointTable n r (shiftEdgeTable n r c) (tables.getD v (initVertexTable r v))) cur)
          := by
    intro l
    induction l with
    | nil => intro _ cur hc; exact hc
    | cons v xs ih =>
      intro hl cur hc
      have htv : TableHardBound n r (tables.getD v (initVertexTable r v)) := by
        by_cases hlt : v < tables.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact htabs _ (List.getElem_mem hlt)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            Option.getD_none]
          exact tableHardBound_init (hl v List.mem_cons_self)
      exact ih (fun w hw ↦ hl w (List.mem_cons_of_mem v hw)) _
        (tableHardBound_combine (tableHardBound_shift hc) htv)
  exact hfold vs hvs _ (tableHardBound_dummy n r dL)

lemma tableHardBound_peelCycle {n r : ℕ} {vs : List ℕ} {tables : List DPTable}
    (hvs : ∀ v ∈ vs, v ≤ n) (htabs : ∀ t ∈ tables, TableHardBound n r t) :
    TableHardBound n r (peelCycleTable n r vs tables) := by
  have hrpF : ∀ t ∈ (List.range (r + 1)).map fun k ↦ runPathTables n r k vs tables,
      TableHardBound n r t := by
    intro t ht; obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    exact tableHardBound_runPath hvs htabs
  have hrpR : ∀ t ∈ (List.range (r + 1)).map fun k ↦ runPathTables n r k vs.reverse tables,
      TableHardBound n r t := by
    intro t ht; obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    exact tableHardBound_runPath (fun v hv ↦ hvs v (List.mem_reverse.mp hv)) htabs
  have hgetRp : ∀ (rp : List DPTable) (_ : ∀ t ∈ rp, TableHardBound n r t) (k : ℕ),
      EntryHardBound n (getEntry n (rp.getD k ([], [])).1 k) ∧
      EntryHardBound n (getEntry n (rp.getD k ([], [])).2 k) := by
    intro rp hrp k
    by_cases hlt : k < rp.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have ht := hrp _ (List.getElem_mem hlt)
      constructor
      · rcases getEntry_mem_or_inf n (rp[k]'hlt).1 k with heq | hm
        · rw [heq]; exact entryHardBound_inf n
        · exact ht.2.2.1 _ hm
      · rcases getEntry_mem_or_inf n (rp[k]'hlt).2 k with heq | hm
        · rw [heq]; exact entryHardBound_inf n
        · exact ht.2.2.2 _ hm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Option.getD_none]
      simp only [getEntry_nil]
      exact ⟨entryHardBound_inf n, entryHardBound_inf n⟩
  have hprov : ∀ e ∈ (peelCycleTable n r vs tables).1, EntryHardBound n e := by
    intro e he
    rw [peelCycleTable_fst] at he
    obtain ⟨idx, -, rfl⟩ := List.mem_map.mp he
    have hfold : ∀ (l : List ℕ) (init : DPEntry), EntryHardBound n init →
        EntryHardBound n (l.foldl (fun best off ↦
          let k := idx + off
          let f := getEntry n (((List.range (r + 1)).map fun j ↦
            runPathTables n r j vs tables).getD k ([], [])).1 k
          let b := getEntry n (((List.range (r + 1)).map fun j ↦
            runPathTables n r j vs.reverse tables).getD k ([], [])).1 k
          minEntry best (minEntry f b)) init) := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons off xs ih =>
        intro init hi
        exact ih _ (minEntry_mem (P := EntryHardBound n) hi
          (minEntry_mem (P := EntryHardBound n)
            (hgetRp _ hrpF (idx + off)).1 (hgetRp _ hrpR (idx + off)).1))
    exact hfold _ _ (entryHardBound_inf n)
  refine ⟨by simp [peelCycleTable_fst], by simp [peelCycleTable_snd], hprov, fun e he ↦ ?_⟩
  rw [peelCycleTable_snd] at he
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
  refine minEntry_mem (P := EntryHardBound n) (hgetRp _ hrpF d).2 ?_
  rcases getEntry_mem_or_inf n (peelCycleTable n r vs tables).1 d with heq | hm
  · rw [heq]; exact entryHardBound_inf n
  · exact hprov _ hm

lemma tableHardBound_to_softBound {n r : ℕ} {t : DPTable} (h : TableHardBound n r t) :
    TableSoftBound n r ((n + 1) * (2 * n + 1)) t := by
  refine ⟨h.1, h.2.1, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have hm := h.2.2.1 e he
    have hl := length_encList_unary_le e.2 hm.2.2
    exact ⟨hm.1, hl.trans (Nat.mul_le_mul_right _ (hm.2.1.trans hm.1))⟩
  · have hm := h.2.2.2 e he
    have hl := length_encList_unary_le e.2 hm.2.2
    exact ⟨hm.1, hl.trans (Nat.mul_le_mul_right _ (hm.2.1.trans hm.1))⟩

end Papers.arxiv_2307_08505
