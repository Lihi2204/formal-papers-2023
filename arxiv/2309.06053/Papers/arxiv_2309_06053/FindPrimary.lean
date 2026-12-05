module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.CommonCauses

/-!
# Finding Primary Adjustment Sets (Algorithm 2 and Complete Branching)

This module formalizes Section 5.4 (`Algorithm 2`, `alg:primary`), complete branching
`findPrimaryComplete`, soundness/minimality/completeness theorems, concrete instantiations, and the
incompleteness witness `findPrimaryAlg2_incomplete_witness` for `arXiv:2309.06053` (*Confounder
selection via iterative graph expansion* by F. Richard Guo and Qingyuan Zhao) on
`Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- `IsCommonCauseOracle`, `trimPrimary`, `findPrimaryAlg2`, `findPrimaryComplete`,
- `findPrimaryAlg2_sound`, `findPrimaryAlg2_sound_target`, `findPrimaryAlg2_minimal`,
  `findPrimaryAlg2_minimal_target`, `findPrimaryComplete_sound`,
  `findPrimaryComplete_sound_target`, `findPrimaryComplete_minimal`,
  `findPrimaryComplete_minimal_target`, `findPrimaryComplete_complete`,
  `findPrimaryComplete_complete_target`,
- `defaultPop`, `defaultCommonCause`, `defaultFindMediator`, `concreteFindPrimaryAlg2`,
  `concreteFindPrimaryComplete`, `concreteFindPrimaryCompleteTarget`,
- `alg2IncompleteDAG` and `findPrimaryAlg2_incomplete_witness`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section TerminationMeasure

private def queueMeasure {α : Type*} [Fintype α] (q : Finset (Finset α)) : ℕ :=
  ∑ U ∈ q, (2 ^ Fintype.card α + 1) ^ (Fintype.card α - U.card)

private lemma queueMeasure_erase_union_lt {α : Type*} [Fintype α] [DecidableEq α]
    {q new : Finset (Finset α)} {T : Finset α} (hT : T ∈ q)
    (hnew : ∀ U ∈ new, T.card < U.card) :
    queueMeasure ((q.erase T) ∪ new) < queueMeasure q := by
  classical
  dsimp only [queueMeasure]
  let N := Fintype.card α; let B := 2 ^ N + 1; let w : Finset α → ℕ := fun U ↦ B ^ (N - U.card)
  have hunion : ∑ U ∈ (q.erase T) ∪ new, w U ≤ (∑ U ∈ q.erase T, w U) + ∑ U ∈ new, w U := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
  have hq : ∑ U ∈ q, w U = w T + ∑ U ∈ q.erase T, w U := (Finset.add_sum_erase q w hT).symm
  have hlt : ∑ U ∈ new, w U < w T := by
    by_cases hne : new.Nonempty
    · obtain ⟨U₀, hU₀⟩ := hne
      have hTU₀ := hnew U₀ hU₀; have hU₀N := Finset.card_le_univ U₀
      let k := N - T.card - 1; have hk : N - T.card = k + 1 := by omega
      have hsum_le : ∑ U ∈ new, w U ≤ new.card * B ^ k := by
        simpa [smul_eq_mul] using Finset.sum_le_card_nsmul new w (B ^ k) fun U hU ↦ by
          have hTU := hnew U hU; have hUN := Finset.card_le_univ U
          exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hcard_lt : new.card < B := by
        have hle_u := Finset.card_le_univ new; rw [Fintype.card_finset] at hle_u
        exact Nat.lt_of_le_of_lt hle_u (Nat.lt_succ_self (2 ^ N))
      calc ∑ U ∈ new, w U ≤ new.card * B ^ k := hsum_le
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right hcard_lt (Nat.pow_pos (Nat.succ_pos _))
        _ = B ^ (k + 1) := (pow_succ' B k).symm
        _ = w T := by simp only [w, hk]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      simpa only [Finset.sum_empty] using Nat.pow_pos (Nat.succ_pos (2 ^ N))
  exact Nat.lt_of_le_of_lt hunion (hq ▸ Nat.add_comm (∑ U ∈ q.erase T, w U) (w T) ▸
    Nat.add_lt_add_left hlt _)


end TerminationMeasure

/-! ### Section 5.4: Algorithm 2 (`alg:primary`), incompleteness, and complete branching -/

section Algorithm2

/-- Exact specification for a `CommonCause` oracle returning either some `C ∈ commonCauses ...`
or `none` when `commonCauses ... = ∅`. -/
def IsCommonCauseOracle {Vbar : Type*} (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop)
    (A B : {v // obs v}) (commonCause : Finset {v // obs v} → Option Vbar) : Prop :=
  (∀ T C, commonCause T = some C →
    C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v}))) ∧
  (∀ T, commonCause T = none →
    commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) = ∅)

lemma isCommonCauseOracle_def {Vbar : Type*} (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop)
    (A B : {v // obs v}) (commonCause : Finset {v // obs v} → Option Vbar) :
    IsCommonCauseOracle Gbar obs A B commonCause =
      ((∀ T C, commonCause T = some C →
          C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v}))) ∧
        (∀ T, commonCause T = none →
          commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) = ∅)) := by rfl

theorem isCommonCauseOracle_iff {Vbar : Type*} {Gbar : DirectedMixedGraph Vbar}
    {obs : Vbar → Prop} {A B : {v // obs v}} {commonCause : Finset {v // obs v} → Option Vbar} :
    IsCommonCauseOracle Gbar obs A B commonCause ↔
      (∀ T C, commonCause T = some C →
        C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v}))) ∧
      (∀ T, commonCause T = none →
        commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) = ∅) := by rfl

theorem IsCommonCauseOracle.none_iff {Vbar : Type*} {Gbar : DirectedMixedGraph Vbar}
    {obs : Vbar → Prop} {A B : {v // obs v}} {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause) (T : Finset {v // obs v}) :
    commonCause T = none ↔
      commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) = ∅ := by
  refine ⟨hCC.2 T, fun h ↦ ?_⟩
  cases hres : commonCause T with
  | none => rfl
  | some C => have hm := hCC.1 T C hres; rw [h] at hm; exact False.elim hm

/-- Greedy redundancy-trimming pass (`alg:primary` lines 9–17): given `S` and a primary candidate
`L`, removes any `Z ∈ L` for which `commonCause (S ∪ L.erase Z)` remains `none`. -/
noncomputable def trimPrimary {Vobs Vbar : Type*} [DecidableEq Vobs]
    (commonCause : Finset Vobs → Option Vbar) (S L : Finset Vobs) : Finset Vobs :=
  L.toList.foldl (fun cur Z ↦
    if Z ∈ cur ∧ (commonCause (S ∪ cur.erase Z)).isNone then cur.erase Z else cur) L

lemma trimPrimary_def {Vobs Vbar : Type*} [DecidableEq Vobs]
    (commonCause : Finset Vobs → Option Vbar) (S L : Finset Vobs) :
    trimPrimary commonCause S L = L.toList.foldl (fun cur Z ↦
      if Z ∈ cur ∧ (commonCause (S ∪ cur.erase Z)).isNone then cur.erase Z else cur) L := by rfl

private lemma foldl_trimPrimary_subset {Vobs Vbar : Type*} [DecidableEq Vobs]
    (cc : Finset Vobs → Option Vbar) (S : Finset Vobs) :
    ∀ (zs : List Vobs) (cur : Finset Vobs), zs.foldl (fun c Z ↦
      if Z ∈ c ∧ (cc (S ∪ c.erase Z)).isNone then c.erase Z else c) cur ⊆ cur
  | [], _ => Finset.Subset.rfl
  | z :: zs, cur => by
    rw [List.foldl_cons]; split_ifs
    · exact (foldl_trimPrimary_subset cc S zs _).trans (Finset.erase_subset z cur)
    · exact foldl_trimPrimary_subset cc S zs cur

theorem trimPrimary_subset {Vobs Vbar : Type*} [DecidableEq Vobs]
    (commonCause : Finset Vobs → Option Vbar) (S L : Finset Vobs) :
    trimPrimary commonCause S L ⊆ L := foldl_trimPrimary_subset commonCause S L.toList L

private lemma foldl_trimPrimary_none {Vobs Vbar : Type*} [DecidableEq Vobs]
    (cc : Finset Vobs → Option Vbar) (S : Finset Vobs) :
    ∀ (zs : List Vobs) (cur : Finset Vobs), cc (S ∪ cur) = none →
      cc (S ∪ zs.foldl (fun c Z ↦
        if Z ∈ c ∧ (cc (S ∪ c.erase Z)).isNone then c.erase Z else c) cur) = none
  | [], _, hcur => hcur
  | _ :: zs, cur, hcur => by
    rw [List.foldl_cons]; split_ifs with h
    · exact foldl_trimPrimary_none cc S zs _ (Option.isNone_iff_eq_none.mp h.2)
    · exact foldl_trimPrimary_none cc S zs cur hcur

theorem trimPrimary_commonCause_none {Vobs Vbar : Type*} [DecidableEq Vobs]
    (commonCause : Finset Vobs → Option Vbar) (S L : Finset Vobs)
    (hL : commonCause (S ∪ L) = none) :
    commonCause (S ∪ trimPrimary commonCause S L) = none :=
  foldl_trimPrimary_none commonCause S L.toList L hL

theorem trimPrimary_minimal {Vbar : Type*} [DecidableEq Vbar]
    {Gbar : DirectedMixedGraph Vbar} {obs : Vbar → Prop} {A B : {v // obs v}}
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause) (S L : Finset {v // obs v}) :
    ∀ L' ⊂ trimPrimary commonCause S L,
      commonCauses Gbar A.1 B.1 (Subtype.val '' (↑(S ∪ L') : Set {v // obs v})) ≠ ∅ := by
  let step : Finset {v // obs v} → {v // obs v} → Finset {v // obs v} :=
    fun c Z ↦ if Z ∈ c ∧ (commonCause (S ∪ c.erase Z)).isNone then c.erase Z else c
  have hstep : ∀ (zs : List {v // obs v}) (cur : Finset {v // obs v}) {Z : {v // obs v}},
      Z ∈ zs → Z ∈ zs.foldl step cur →
      ∃ c, zs.foldl step cur ⊆ c ∧ Z ∈ c ∧ (commonCause (S ∪ c.erase Z)).isNone = false := by
    intro zs; induction zs with
    | nil => intro _ _ h; simp at h
    | cons z₀ zs ih =>
      intro cur Z hZ hZ_out; rw [List.foldl_cons] at hZ_out ⊢
      rcases List.mem_cons.mp hZ with rfl | hZ_zs
      · have hZs := foldl_trimPrimary_subset commonCause S zs (step cur Z) hZ_out
        have hnot : ¬ (Z ∈ cur ∧ (commonCause (S ∪ cur.erase Z)).isNone = true) := fun hc ↦
          Finset.notMem_erase Z cur
            ((ite_eq_left_iff.mpr fun h ↦ absurd hc h : step cur Z = cur.erase Z) ▸ hZs)
        have hcur : step cur Z = cur := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        refine ⟨cur, (by dsimp only [step] at hcur ⊢; rw [hcur]
                         exact foldl_trimPrimary_subset _ _ zs cur), hcur ▸ hZs, ?_⟩
        cases hr : (commonCause (S ∪ cur.erase Z)).isNone <;>
          [rfl; exact (hnot ⟨hcur ▸ hZs, hr⟩).elim]
      · exact ih (step cur z₀) hZ_zs hZ_out
  intro L' hL' hemp
  obtain ⟨Z, hZ_trim, hZ_not⟩ := Finset.exists_of_ssubset hL'
  obtain ⟨c, htrim_c, _, hc_false⟩ := hstep L.toList L
    (Finset.mem_toList.mpr (trimPrimary_subset commonCause S L hZ_trim)) hZ_trim
  have hsub : Subtype.val '' (↑(S ∪ L') : Set {v // obs v}) ⊆
      Subtype.val '' (↑(S ∪ c.erase Z) : Set {v // obs v}) :=
    Set.image_mono (Finset.coe_subset.mpr (Finset.union_subset_union_right fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxz ↦ hZ_not (hxz ▸ hx), htrim_c (hL'.subset hx)⟩))
  have hnone := (hCC.none_iff (S ∪ c.erase Z)).mpr
    (Set.eq_empty_of_subset_empty (hemp ▸ commonCauses_anti hsub))
  rw [hnone, Option.isNone_none] at hc_false; exact Bool.noConfusion hc_false

theorem trimPrimary_eq_of_minimal {Vbar : Type*} [DecidableEq Vbar]
    {Gbar : DirectedMixedGraph Vbar} {obs : Vbar → Prop} {A B : {v // obs v}}
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause) (S L : Finset {v // obs v})
    (hmin : ∀ L' ⊂ L,
      commonCauses Gbar A.1 B.1 (Subtype.val '' (↑(S ∪ L') : Set {v // obs v})) ≠ ∅) :
    trimPrimary commonCause S L = L := by
  let step : Finset {v // obs v} → {v // obs v} → Finset {v // obs v} :=
    fun c Z ↦ if Z ∈ c ∧ (commonCause (S ∪ c.erase Z)).isNone then c.erase Z else c
  suffices h : ∀ zs : List {v // obs v}, zs.foldl step L = L from h L.toList
  intro zs; induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons, (by
      dsimp only [step]; split_ifs with hc
      · exact (hmin (L.erase z) (Finset.erase_ssubset hc.1)
          (hCC.2 _ (Option.isNone_iff_eq_none.mp hc.2))).elim
      · rfl : step L z = L), ih]

private noncomputable def findPrimaryWorklist {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (obs : Vbar → Prop) [DecidablePred obs] (commonCause : Finset {v // obs v} → Option Vbar)
    (expand : Finset {v // obs v} → Vbar → Finset (Finset {v // obs v}))
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool)
    (q acc : Finset (Finset {v // obs v})) : Finset (Finset {v // obs v}) :=
  if hq : q.Nonempty then
    match commonCause (pop q hq).1 with
    | none =>
      let L₀ := (pop q hq).1 \ S
      let L := if minimalOnly then trimPrimary commonCause S L₀ else L₀
      findPrimaryWorklist obs commonCause expand pop S minimalOnly
        (q.erase (pop q hq).1) (insert L acc)
    | some C =>
      let new := (expand (pop q hq).1 C).filter (fun U ↦ (pop q hq).1.card < U.card)
      findPrimaryWorklist obs commonCause expand pop S minimalOnly
        ((q.erase (pop q hq).1) ∪ new) acc
  else acc
termination_by queueMeasure q
decreasing_by
  · simpa using queueMeasure_erase_union_lt (new := ∅) (pop q hq).2 (by simp)
  · exact queueMeasure_erase_union_lt (pop q hq).2 fun U hU ↦ (Finset.mem_filter.mp hU).2

private def expandAlg2 {Vbar : Type*} [DecidableEq Vbar] (obs : Vbar → Prop) [DecidablePred obs]
    (findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v}))
    (S T : Finset {v // obs v}) (C : Vbar) : Finset (Finset {v // obs v}) :=
  if hc : obs C then if ⟨C, hc⟩ ∈ T then ∅ else {insert ⟨C, hc⟩ T}
  else ((findMediator C S).toFinset.filter (fun M ↦ ¬ M ⊆ T)).image (fun M ↦ T ∪ M)

private def expandComplete {Vbar : Type*} [DecidableEq Vbar] (obs : Vbar → Prop)
    [DecidablePred obs] (findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v}))
    (T : Finset {v // obs v}) (C : Vbar) : Finset (Finset {v // obs v}) :=
  (if hc : obs C then if ⟨C, hc⟩ ∈ T then ∅ else {insert ⟨C, hc⟩ T} else ∅) ∪
    ((findMediator C T).toFinset.filter (fun M ↦ ¬ M ⊆ T)).image (fun M ↦ T ∪ M)

/-- **Algorithm 2 (`alg:primary`, `main.tex:1809–1842`)**: worklist procedure starting from
`{S}`, popping candidate `T`, checking `commonCause T`, trimming via `trimPrimary` when
`minimalOnly = true`, and otherwise pushing `insert ⟨C, hc⟩ T` if `obs C` or `T ∪ M` for each
`M ∈ findMediator C S` if `¬ obs C`. -/
noncomputable def findPrimaryAlg2 {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (obs : Vbar → Prop) [DecidablePred obs] (commonCause : Finset {v // obs v} → Option Vbar)
    (findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v}))
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) : Finset (Finset {v // obs v}) :=
  findPrimaryWorklist obs commonCause (expandAlg2 obs findMediator S) pop S minimalOnly {S} ∅

/-- **Complete branching variant of Algorithm 2 (`findPrimaryComplete`)**: whenever
`commonCause T = some C`, branches on BOTH `insert ⟨C, hc⟩ T` (if `obs C`) AND all `T ∪ M` for
`M ∈ findMediator C T`. -/
noncomputable def findPrimaryComplete {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (obs : Vbar → Prop) [DecidablePred obs] (commonCause : Finset {v // obs v} → Option Vbar)
    (findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v}))
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) : Finset (Finset {v // obs v}) :=
  findPrimaryWorklist obs commonCause (expandComplete obs findMediator) pop S minimalOnly {S} ∅

private lemma findPrimaryWorklist_sound_inv {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    {Gbar : DirectedMixedGraph Vbar} (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {expand : Finset {v // obs v} → Vbar → Finset (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) (admSet : Finset {v // obs v} → Prop)
    (hadm_mono : ∀ ⦃L₁ L₂⦄, L₁ ⊆ L₂ → admSet L₂ → admSet L₁)
    (hExpAdm : ∀ T C, S ⊆ T → admSet (T \ S) → commonCause T = some C →
      ∀ U ∈ expand T C, S ⊆ U ∧ admSet (U \ S)) :
    ∀ n q acc, queueMeasure q ≤ n → (∀ T ∈ q, S ⊆ T ∧ admSet (T \ S)) →
      (∀ L ∈ acc, admSet L ∧ ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L) ∧
        (minimalOnly = true → ∀ L' ⊂ L,
          HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L'))) →
      ∀ L ∈ findPrimaryWorklist obs commonCause expand pop S minimalOnly q acc,
        admSet L ∧ ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L) ∧
        (minimalOnly = true → ∀ L' ⊂ L,
          HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L')) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q acc hn hq_inv hacc_inv L hL
    by_cases hq : q.Nonempty
    · set T := (pop q hq).1; have hTq : T ∈ q := (pop q hq).2
      obtain ⟨hST, hadmT⟩ := hq_inv T hTq
      cases hres : commonCause T with
      | none =>
        rw [findPrimaryWorklist, dite_eq_left hq, hres] at hL
        have hnone₀ : commonCause (S ∪ (T \ S)) = none := by rwa [Finset.union_sdiff_of_subset hST]
        let L₀ := T \ S; let L₁ := if minimalOnly then trimPrimary commonCause S L₀ else L₀
        have hL₁_sub : L₁ ⊆ L₀ := by
          dsimp only [L₁]; split_ifs <;> [exact trimPrimary_subset _ _ _; exact Finset.Subset.rfl]
        have hL₁_none : commonCause (S ∪ L₁) = none := by
          dsimp only [L₁]; split_ifs
          · exact trimPrimary_commonCause_none commonCause S L₀ hnone₀
          · exact hnone₀
        have hmeas : queueMeasure (q.erase T) < queueMeasure q := by
          simpa using queueMeasure_erase_union_lt (new := ∅) hTq (by simp)
        refine ih _ (Nat.lt_of_lt_of_le hmeas hn) _ _ le_rfl
          (fun U hU ↦ hq_inv U (Finset.erase_subset T q hU)) (fun U hU ↦ ?_) L hL
        rcases Finset.mem_insert.mp hU with rfl | hU_acc
        · refine ⟨hadm_mono hL₁_sub hadmT,
            (not_hasConfArcConn_latentProjection_finset_iff hGbar obs hne S L₁).mpr
              (hCC.2 _ hL₁_none), fun ht L' hL' ↦ by_contra fun hnconf ↦ ?_⟩
          exact trimPrimary_minimal hCC S L₀ L' (by simpa [L₁, ht] using hL')
            ((not_hasConfArcConn_latentProjection_finset_iff hGbar obs hne S L').mp hnconf)
        · exact hacc_inv U hU_acc
      | some C =>
        rw [findPrimaryWorklist, dite_eq_left hq, hres] at hL
        have hmeas := queueMeasure_erase_union_lt
          (new := (expand T C).filter (T.card < ·.card)) hTq fun _ hU ↦ (Finset.mem_filter.mp hU).2
        refine ih _ (Nat.lt_of_lt_of_le hmeas hn) _ _ le_rfl (fun U hU ↦ ?_) hacc_inv L hL
        exact (Finset.mem_union.mp hU).elim (fun h ↦ hq_inv U (Finset.erase_subset T q h))
          fun h ↦ hExpAdm T C hST hadmT hres U (Finset.mem_filter.mp h).1
    · rw [findPrimaryWorklist, dite_eq_right hq] at hL; exact hacc_inv L hL

private lemma findPrimaryWorklist_complete_inv {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    {Gbar : DirectedMixedGraph Vbar} (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {expand : Finset {v // obs v} → Vbar → Finset (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) (admSet : Finset {v // obs v} → Prop)
    (hadm_mono : ∀ ⦃L₁ L₂⦄, L₁ ⊆ L₂ → admSet L₂ → admSet L₁)
    (L : Finset {v // obs v}) (hL_adm : admSet L)
    (hL_min : ∀ L' ⊂ L, admSet L' →
      HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L'))
    (hStep : ∀ T C, S ⊆ T → T ⊆ S ∪ L → commonCause T = some C →
      ∃ U ∈ expand T C, T.card < U.card ∧ S ⊆ U ∧ U ⊆ S ∪ L) :
    ∀ n q acc, queueMeasure q ≤ n → (L ∈ acc ∨ ∃ T ∈ q, S ⊆ T ∧ T ⊆ S ∪ L) →
      L ∈ findPrimaryWorklist obs commonCause expand pop S minimalOnly q acc := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q acc hn hinv
    by_cases hq : q.Nonempty
    · set T := (pop q hq).1; have hTq : T ∈ q := (pop q hq).2
      cases hres : commonCause T with
      | none =>
        rw [findPrimaryWorklist, dite_eq_left hq, hres]
        have hmeas : queueMeasure (q.erase T) < queueMeasure q := by
          simpa using queueMeasure_erase_union_lt (new := ∅) hTq (by simp)
        refine ih _ (Nat.lt_of_lt_of_le hmeas hn) _ _ le_rfl ?_
        rcases hinv with hacc | ⟨T₀, hT₀q, hST₀, hT₀SL⟩
        · exact .inl (Finset.mem_insert_of_mem hacc)
        · by_cases hEq : T₀ = T
          · cases hEq
            have hT_nconf : ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B
                (↑S ∪ ((T \ S : Finset _) : Set _)) := by
              rw [not_hasConfArcConn_latentProjection_finset_iff hGbar obs hne S (T \ S),
                Finset.union_sdiff_of_subset hST₀]; exact hCC.2 T hres
            have hsub_L : T \ S ⊆ L := fun x hx ↦
              (Finset.mem_union.mp (hT₀SL (Finset.mem_sdiff.mp hx).1)).resolve_left
                (Finset.mem_sdiff.mp hx).2
            have heq_L : T \ S = L := by_contra fun hneL ↦ hT_nconf
              (hL_min (T \ S) (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_L, hneL⟩)
                (hadm_mono hsub_L hL_adm))
            have htrim_L := trimPrimary_eq_of_minimal hCC S L fun L' hL' hemp ↦
              ((not_hasConfArcConn_latentProjection_finset_iff hGbar obs hne S L').mpr hemp)
                (hL_min L' hL' (hadm_mono hL'.subset hL_adm))
            have hL₁ : (if minimalOnly then trimPrimary commonCause S (T \ S) else T \ S) = L := by
              rw [heq_L]; cases minimalOnly <;> simp [htrim_L]
            rw [hL₁]; exact .inl (Finset.mem_insert_self L acc)
          · exact .inr ⟨T₀, Finset.mem_erase.mpr ⟨hEq, hT₀q⟩, hST₀, hT₀SL⟩
      | some C =>
        rw [findPrimaryWorklist, dite_eq_left hq, hres]
        have hmeas := queueMeasure_erase_union_lt
          (new := (expand T C).filter (T.card < ·.card)) hTq fun _ hU ↦ (Finset.mem_filter.mp hU).2
        refine ih _ (Nat.lt_of_lt_of_le hmeas hn) _ _ le_rfl ?_
        rcases hinv with hacc | ⟨T₀, hT₀q, hST₀, hT₀SL⟩
        · exact .inl hacc
        · by_cases hEq : T₀ = T
          · cases hEq; obtain ⟨U, hU_exp, hU_card, hSU, hUSL⟩ := hStep T C hST₀ hT₀SL hres
            exact .inr ⟨U, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hU_exp, hU_card⟩),
              hSU, hUSL⟩
          · exact .inr ⟨T₀, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hEq, hT₀q⟩), hST₀, hT₀SL⟩
    · rw [findPrimaryWorklist, dite_eq_right hq]
      exact hinv.resolve_right fun ⟨T, hT, _⟩ ↦ hq ⟨T, hT⟩

private def AdmClosed {α : Type*} [DecidableEq α] (adm : Finset α → Prop) : Prop :=
  adm ∅ ∧ (∀ ⦃L₁ L₂⦄, L₁ ⊆ L₂ → adm L₂ → adm L₁) ∧ (∀ ⦃L₁ L₂⦄, adm L₁ → adm L₂ → adm (L₁ ∪ L₂))

private lemma adj_admClosed {V : Type*} [DecidableEq V] (G : DirectedMixedGraph V) (A B : V) :
    AdmClosed (fun L : Finset V ↦ IsAdjustmentSet G A B ↑L) := by
  refine ⟨by simp, fun _ _ hs h ↦ h.mono (Finset.coe_subset.mpr hs), fun _ _ h₁ h₂ ↦ ?_⟩
  dsimp only at h₁ h₂ ⊢
  rw [Finset.coe_union, isAdjustmentSet_iff]
  have h₁' := isAdjustmentSet_iff.mp h₁; have h₂' := isAdjustmentSet_iff.mp h₂
  exact ⟨Set.union_subset h₁'.1 h₂'.1, Disjoint.union_left h₁'.2.1 h₂'.2.1,
    Disjoint.union_left h₁'.2.2 h₂'.2.2⟩

private lemma target_admClosed {V : Type*} [DecidableEq V] (G : DirectedMixedGraph V)
    (X Y A B : V) : AdmClosed (fun L : Finset V ↦
      (L : Set V) ⊆ ({A, B} : Set V)ᶜ ∧ IsAdjustmentSet G X Y ↑L) := by
  have hc := adj_admClosed G X Y
  refine ⟨⟨by simp, hc.1⟩, fun _ _ hs h ↦ ⟨(Finset.coe_subset.mpr hs).trans h.1, hc.2.1 hs h.2⟩,
    fun _ _ h₁ h₂ ↦ ⟨?_, hc.2.2 h₁.2 h₂.2⟩⟩
  rw [Finset.coe_union]; exact Set.union_subset h₁.1 h₂.1

private lemma minimalPrimary_of {V : Type*} {G : DirectedMixedGraph V} {A B : V} {S L : Finset V}
    (h₁ : IsAdjustmentSet G A B ↑L) (h₂ : ¬ HasConfArcConn G A B (↑S ∪ ↑L))
    (h₃ : ∀ L' ⊂ L, HasConfArcConn G A B (↑S ∪ ↑L')) :
    IsMinimalPrimaryAdjustmentSet G A B ↑S ↑L := by
  refine isMinimalPrimaryAdjustmentSet_iff.mpr
    ⟨isPrimaryAdjustmentSet_iff.mpr ⟨h₁, h₂⟩, fun C' hC' hprim ↦ ?_⟩
  let L' : Finset V := ((Finset.finite_toSet L).subset hC'.subset).toFinset
  have hcoe : (L' : Set V) = C' := Set.Finite.coe_toFinset _
  exact (isPrimaryAdjustmentSet_iff.mp hprim).2 (hcoe ▸ h₃ L' (Finset.coe_ssubset.mp (hcoe ▸ hC')))

private lemma minimalTargetPrimary_of {V : Type*} {G : DirectedMixedGraph V} {X Y A B : V}
    {S L : Finset V} (h₁ : (L : Set V) ⊆ ({A, B} : Set V)ᶜ ∧ IsAdjustmentSet G X Y ↑L)
    (h₂ : ¬ HasConfArcConn G A B (↑S ∪ ↑L)) (h₃ : ∀ L' ⊂ L, HasConfArcConn G A B (↑S ∪ ↑L')) :
    IsMinimalTargetPrimaryAdjustmentSet G X Y A B ↑S ↑L := by
  refine isMinimalTargetPrimaryAdjustmentSet_iff.mpr
    ⟨isTargetPrimaryAdjustmentSet_iff.mpr ⟨h₁.1, h₁.2, h₂⟩, fun C' hC' htp ↦ ?_⟩
  let L' : Finset V := ((Finset.finite_toSet L).subset hC'.subset).toFinset
  have hcoe : (L' : Set V) = C' := Set.Finite.coe_toFinset _
  exact (isTargetPrimaryAdjustmentSet_iff.mp htp).2.2
    (hcoe ▸ h₃ L' (Finset.coe_ssubset.mp (hcoe ▸ hC')))

private lemma adm_union_sdiff {α : Type*} [DecidableEq α] {admSet : Finset α → Prop}
    (hc : AdmClosed admSet) {S T M : Finset α} (hT : admSet (T \ S)) (hM : admSet M) :
    admSet ((T ∪ M) \ S) :=
  hc.2.1 (fun _ hx ↦ by
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    exact hx.1.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hx.2⟩))
      fun h ↦ Finset.mem_union_right _ h) (hc.2.2 hT hM)

section Alg2Theorems
variable {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar] {Gbar : DirectedMixedGraph Vbar}

private lemma alg2_props (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) {admSet : Finset {v // obs v} → Prop}
    (hc : AdmClosed admSet)
    (hObs : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ hc' : obs C, admSet {⟨C, hc'⟩})
    (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ¬ obs C → ∀ M ∈ findMediator C S, admSet M) :
    ∀ L ∈ findPrimaryAlg2 obs commonCause findMediator pop S minimalOnly, admSet L ∧
      ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L) ∧
      (minimalOnly = true → ∀ L' ⊂ L,
        HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L')) := by
  refine findPrimaryWorklist_sound_inv hGbar obs hne hCC pop S minimalOnly admSet hc.2.1
    (fun T C hST hadmT hres U hU ↦ ?_) (queueMeasure {S}) {S} ∅ le_rfl
    (fun T hT ↦ by rw [Finset.mem_singleton] at hT; subst hT; simpa using hc.1) (by simp)
  have hC := hCC.1 T C hres
  dsimp only [expandAlg2] at hU; split_ifs at hU with hobs _
  · exact (Finset.notMem_empty _ hU).elim
  · rw [Finset.mem_singleton] at hU; subst hU; rw [← Finset.singleton_union, Finset.union_comm]
    exact ⟨hST.trans Finset.subset_union_left, adm_union_sdiff hc hadmT (hObs T C hST hC hobs)⟩
  · simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hU
    obtain ⟨M, ⟨hM, _⟩, rfl⟩ := hU
    exact ⟨hST.trans Finset.subset_union_left, adm_union_sdiff hc hadmT (hMed T C hST hC hobs M hM)⟩

private lemma complete_props (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) {admSet : Finset {v // obs v} → Prop}
    (hc : AdmClosed admSet)
    (hObs : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ hc' : obs C, admSet {⟨C, hc'⟩})
    (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ M ∈ findMediator C T, admSet M) :
    ∀ L ∈ findPrimaryComplete obs commonCause findMediator pop S minimalOnly, admSet L ∧
      ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L) ∧
      (minimalOnly = true → ∀ L' ⊂ L,
        HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L')) := by
  refine findPrimaryWorklist_sound_inv hGbar obs hne hCC pop S minimalOnly admSet hc.2.1
    (fun T C hST hadmT hres U hU ↦ ?_) (queueMeasure {S}) {S} ∅ le_rfl
    (fun T hT ↦ by rw [Finset.mem_singleton] at hT; subst hT; simpa using hc.1) (by simp)
  have hC := hCC.1 T C hres
  dsimp only [expandComplete] at hU; rcases Finset.mem_union.mp hU with hObsU | hMedU
  · split_ifs at hObsU with hobs _
    · exact (Finset.notMem_empty _ hObsU).elim
    · rw [Finset.mem_singleton] at hObsU; subst hObsU
      rw [← Finset.singleton_union, Finset.union_comm]
      exact ⟨hST.trans Finset.subset_union_left, adm_union_sdiff hc hadmT (hObs T C hST hC hobs)⟩
    · exact (Finset.notMem_empty _ hObsU).elim
  · simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hMedU
    obtain ⟨M, ⟨hM, _⟩, rfl⟩ := hMedU
    exact ⟨hST.trans Finset.subset_union_left, adm_union_sdiff hc hadmT (hMed T C hST hC M hM)⟩

/-- Soundness of `findPrimaryAlg2` for `IsPrimaryAdjustmentSet`. -/
theorem findPrimaryAlg2_sound (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) → ¬ obs C →
      ∀ M ∈ findMediator C S, IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑M)
    (minimalOnly : Bool) :
    ∀ L ∈ findPrimaryAlg2 obs commonCause findMediator pop S minimalOnly,
      IsPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L := fun L hL ↦
  have h := alg2_props hGbar obs hne hCC pop S minimalOnly
    (adj_admClosed (Gbar.latentProjection {v | obs v}) A B) (fun _ _ _ hC hc' ↦
      Finset.coe_singleton _ ▸ isAdjustmentSet_singleton_of_mem_commonCauses hGbar.isADMG obs
        hne hC hc') hMed L hL
  isPrimaryAdjustmentSet_iff.mpr ⟨h.1, h.2.1⟩

/-- Soundness of `findPrimaryAlg2` for `IsTargetPrimaryAdjustmentSet`. -/
theorem findPrimaryAlg2_sound_target (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y})
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) → ¬ obs C →
      ∀ M ∈ findMediator C S, (M : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
        IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑M)
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q}) (minimalOnly : Bool) :
    ∀ L ∈ findPrimaryAlg2 obs commonCause findMediator pop S minimalOnly,
      IsTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L := fun L hL ↦
  have h := alg2_props hGbar obs hne hCC pop S minimalOnly
    (target_admClosed (Gbar.latentProjection {v | obs v}) X Y A B) (fun _ _ _ hC hc' ↦ by
      rw [Finset.coe_singleton]
      exact mem_compl_and_not_descendants_of_mem_commonCauses hGbar.isADMG obs hne hS hA hB hC hc')
    hMed L hL
  isTargetPrimaryAdjustmentSet_iff.mpr ⟨h.1.1, h.1.2, h.2.1⟩

/-- When `minimalOnly = true`, every output of `findPrimaryAlg2` is an
`IsMinimalPrimaryAdjustmentSet`. -/
theorem findPrimaryAlg2_minimal (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) → ¬ obs C →
      ∀ M ∈ findMediator C S, IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑M) :
    ∀ L ∈ findPrimaryAlg2 obs commonCause findMediator pop S true,
      IsMinimalPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L := fun L hL ↦
  have h := alg2_props hGbar obs hne hCC pop S true
    (adj_admClosed (Gbar.latentProjection {v | obs v}) A B) (fun _ _ _ hC hc' ↦
      Finset.coe_singleton _ ▸ isAdjustmentSet_singleton_of_mem_commonCauses hGbar.isADMG obs
        hne hC hc') hMed L hL
  minimalPrimary_of h.1 h.2.1 (h.2.2 rfl)

/-- When `minimalOnly = true`, every output of `findPrimaryAlg2` is an
`IsMinimalTargetPrimaryAdjustmentSet`. -/
theorem findPrimaryAlg2_minimal_target (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y})
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) → ¬ obs C →
      ∀ M ∈ findMediator C S, (M : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
        IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑M)
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q}) :
    ∀ L ∈ findPrimaryAlg2 obs commonCause findMediator pop S true,
      IsMinimalTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L :=
  fun L hL ↦
  have h := alg2_props hGbar obs hne hCC pop S true
    (target_admClosed (Gbar.latentProjection {v | obs v}) X Y A B) (fun _ _ _ hC hc' ↦ by
      rw [Finset.coe_singleton]
      exact mem_compl_and_not_descendants_of_mem_commonCauses hGbar.isADMG obs hne hS hA hB hC hc')
    hMed L hL
  minimalTargetPrimary_of h.1 h.2.1 (h.2.2 rfl)

/-- Soundness of `findPrimaryComplete` for `IsPrimaryAdjustmentSet`. -/
theorem findPrimaryComplete_sound (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ M ∈ findMediator C T, IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑M)
    (minimalOnly : Bool) :
    ∀ L ∈ findPrimaryComplete obs commonCause findMediator pop S minimalOnly,
      IsPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L := fun L hL ↦
  have h := complete_props hGbar obs hne hCC pop S minimalOnly
    (adj_admClosed (Gbar.latentProjection {v | obs v}) A B) (fun _ _ _ hC hc' ↦
      Finset.coe_singleton _ ▸ isAdjustmentSet_singleton_of_mem_commonCauses hGbar.isADMG obs
        hne hC hc') hMed L hL
  isPrimaryAdjustmentSet_iff.mpr ⟨h.1, h.2.1⟩

/-- Soundness of `findPrimaryComplete` for `IsTargetPrimaryAdjustmentSet`. -/
theorem findPrimaryComplete_sound_target (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y})
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ M ∈ findMediator C T, (M : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
        IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑M)
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q}) (minimalOnly : Bool) :
    ∀ L ∈ findPrimaryComplete obs commonCause findMediator pop S minimalOnly,
      IsTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L :=
  fun L hL ↦
  have h := complete_props hGbar obs hne hCC pop S minimalOnly
    (target_admClosed (Gbar.latentProjection {v | obs v}) X Y A B) (fun _ _ _ hC hc' ↦ by
      rw [Finset.coe_singleton]
      exact mem_compl_and_not_descendants_of_mem_commonCauses hGbar.isADMG obs hne hS hA hB hC hc')
    hMed L hL
  isTargetPrimaryAdjustmentSet_iff.mpr ⟨h.1.1, h.1.2, h.2.1⟩

/-- When `minimalOnly = true`, every output of `findPrimaryComplete` is an
`IsMinimalPrimaryAdjustmentSet`. -/
theorem findPrimaryComplete_minimal (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ M ∈ findMediator C T, IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑M) :
    ∀ L ∈ findPrimaryComplete obs commonCause findMediator pop S true,
      IsMinimalPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L := fun L hL ↦
  have h := complete_props hGbar obs hne hCC pop S true
    (adj_admClosed (Gbar.latentProjection {v | obs v}) A B) (fun _ _ _ hC hc' ↦
      Finset.coe_singleton _ ▸ isAdjustmentSet_singleton_of_mem_commonCauses hGbar.isADMG obs
        hne hC hc') hMed L hL
  minimalPrimary_of h.1 h.2.1 (h.2.2 rfl)

/-- When `minimalOnly = true`, every output of `findPrimaryComplete` is an
`IsMinimalTargetPrimaryAdjustmentSet`. -/
theorem findPrimaryComplete_minimal_target (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y})
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (hMed : ∀ T C, S ⊆ T →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ∀ M ∈ findMediator C T, (M : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
        IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑M)
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q}) :
    ∀ L ∈ findPrimaryComplete obs commonCause findMediator pop S true,
      IsMinimalTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L :=
  fun L hL ↦
  have h := complete_props hGbar obs hne hCC pop S true
    (target_admClosed (Gbar.latentProjection {v | obs v}) X Y A B) (fun _ _ _ hC hc' ↦ by
      rw [Finset.coe_singleton]
      exact mem_compl_and_not_descendants_of_mem_commonCauses hGbar.isADMG obs hne hS hA hB hC hc')
    hMed L hL
  minimalTargetPrimary_of h.1 h.2.1 (h.2.2 rfl)

private lemma findPrimaryComplete_complete_general (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {A B : {v // obs v}} (hne : A ≠ B)
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (minimalOnly : Bool) (admSet : Finset {v // obs v} → Prop)
    (hadm_mono : ∀ ⦃L₁ L₂⦄, L₁ ⊆ L₂ → admSet L₂ → admSet L₁)
    (hMedComp : ∀ (T : Finset {v // obs v}) (C : Vbar) (L : Finset {v // obs v}),
      S ⊆ T → T ⊆ S ∪ L →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) → admSet L →
      (¬ HasDirectedConn Gbar C A.1
          (insert B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v}))) ∨
        ¬ HasDirectedConn Gbar C B.1
          (insert A.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v})))) →
      ∃ M ∈ findMediator C T, M ⊆ L ∧ ¬ (M ⊆ T))
    (L : Finset {v // obs v}) (hL_adm : admSet L)
    (hL_prim : ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L))
    (hL_min : ∀ L' ⊂ L, admSet L' →
      HasConfArcConn (Gbar.latentProjection {v | obs v}) A B (↑S ∪ ↑L')) :
    L ∈ findPrimaryComplete obs commonCause findMediator pop S minimalOnly := by
  refine findPrimaryWorklist_complete_inv hGbar obs hne hCC pop S minimalOnly admSet hadm_mono L
    hL_adm hL_min (fun T C hST hTSL hres ↦ ?_) (queueMeasure {S}) {S} ∅ le_rfl
    (.inr ⟨S, Finset.mem_singleton_self S, Finset.Subset.rfl, Finset.subset_union_left⟩)
  have hC := hCC.1 T C hres
  have hC_not :
      C ∉ commonCauses Gbar A.1 B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v})) := by
    rw [(not_hasConfArcConn_latentProjection_finset_iff hGbar obs hne S L).mp hL_prim]; simp
  obtain ⟨hCT, hCA, hCB, _, _⟩ := mem_commonCauses_iff.mp hC
  rw [mem_commonCauses_iff] at hC_not; push Not at hC_not
  by_cases hCSL : C ∈ Subtype.val '' (↑(S ∪ L) : Set {v // obs v})
  · obtain ⟨w, hwSL, rfl⟩ := hCSL
    have hwT : w ∉ T := fun hw ↦ hCT ⟨w, hw, rfl⟩
    refine ⟨insert w T, ?_, by rw [Finset.card_insert_of_notMem hwT]; omega,
      hST.trans (Finset.subset_insert w T), Finset.insert_subset_iff.mpr ⟨hwSL, hTSL⟩⟩
    dsimp only [expandComplete]; refine Finset.mem_union_left _ ?_
    rw [dite_eq_left w.2, ite_eq_right_iff.mpr fun h ↦ (hwT h).elim]
    exact Finset.mem_singleton_self _
  · have hblk : ¬ HasDirectedConn Gbar C A.1
          (insert B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v}))) ∨
        ¬ HasDirectedConn Gbar C B.1
          (insert A.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v}))) := by
      by_contra hboth; push Not at hboth; exact hC_not hCSL hCA hCB hboth.1 hboth.2
    obtain ⟨M, hM_mem, hML, hMT⟩ := hMedComp T C L hST hTSL hC hL_adm hblk
    exact ⟨T ∪ M, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨M, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hM_mem, hMT⟩, rfl⟩),
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq ↦ hMT (heq ▸ Finset.subset_union_right)⟩),
      hST.trans Finset.subset_union_left,
      Finset.union_subset hTSL (hML.trans Finset.subset_union_right)⟩

/-- **Completeness of `findPrimaryComplete` for `IsMinimalPrimaryAdjustmentSet`**: every minimal
primary adjustment set `L` for `(A, B)` relative to `S` is returned by `findPrimaryComplete`. -/
theorem findPrimaryComplete_complete (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (hMedComp : ∀ (T : Finset {v // obs v}) (C : Vbar)
      (L : Finset {v // obs v}), S ⊆ T → T ⊆ S ∪ L →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑L →
      (¬ HasDirectedConn Gbar C A.1
          (insert B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v}))) ∨
        ¬ HasDirectedConn Gbar C B.1
          (insert A.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v})))) →
      ∃ M ∈ findMediator C T, M ⊆ L ∧ ¬ (M ⊆ T))
    (minimalOnly : Bool) {L : Finset {v // obs v}}
    (hL : IsMinimalPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L) :
    L ∈ findPrimaryComplete obs commonCause findMediator pop S minimalOnly := by
  obtain ⟨hprim, hmin⟩ := isMinimalPrimaryAdjustmentSet_iff.mp hL
  obtain ⟨hadj, hnconf⟩ := isPrimaryAdjustmentSet_iff.mp hprim
  exact findPrimaryComplete_complete_general hGbar obs hne hCC pop S minimalOnly
    (fun L ↦ IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑L)
    (fun _ _ hsub h ↦ h.mono (Finset.coe_subset.mpr hsub)) hMedComp L hadj hnconf
    fun L' hL' hadj' ↦ by_contra fun hnc ↦ hmin ↑L' (Finset.coe_ssubset.mpr hL')
      (isPrimaryAdjustmentSet_iff.mpr ⟨hadj', hnc⟩)

/-- **Completeness of `findPrimaryComplete` for `IsMinimalTargetPrimaryAdjustmentSet`**: every
minimal target-admissible primary adjustment set `L` for `(A, B)` relative to `S` with target
`(X, Y)` is returned by `findPrimaryComplete`. -/
theorem findPrimaryComplete_complete_target (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B)
    {commonCause : Finset {v // obs v} → Option Vbar}
    (hCC : IsCommonCauseOracle Gbar obs A B commonCause)
    {findMediator : Vbar → Finset {v // obs v} → List (Finset {v // obs v})}
    (pop : ∀ q : Finset (Finset {v // obs v}), q.Nonempty → {T // T ∈ q})
    (S : Finset {v // obs v}) (hMedComp : ∀ (T : Finset {v // obs v}) (C : Vbar)
      (L : Finset {v // obs v}), S ⊆ T → T ⊆ S ∪ L →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) →
      ((L : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
        IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑L) →
      (¬ HasDirectedConn Gbar C A.1
          (insert B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v}))) ∨
        ¬ HasDirectedConn Gbar C B.1
          (insert A.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v})))) →
      ∃ M ∈ findMediator C T, M ⊆ L ∧ ¬ (M ⊆ T))
    (minimalOnly : Bool) {L : Finset {v // obs v}}
    (hL : IsMinimalTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L) :
    L ∈ findPrimaryComplete obs commonCause findMediator pop S minimalOnly := by
  obtain ⟨htp, hmin⟩ := isMinimalTargetPrimaryAdjustmentSet_iff.mp hL
  obtain ⟨hcomp, hadj, hnconf⟩ := isTargetPrimaryAdjustmentSet_iff.mp htp
  exact findPrimaryComplete_complete_general hGbar obs hne hCC pop S minimalOnly
    (fun L ↦ (L : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
      IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑L)
    (fun _ _ hsub h ↦
      ⟨(Finset.coe_subset.mpr hsub).trans h.1, h.2.mono (Finset.coe_subset.mpr hsub)⟩)
    hMedComp L ⟨hcomp, hadj⟩ hnconf fun L' hL' hadj' ↦ by_contra fun hnc ↦
      hmin ↑L' (Finset.coe_ssubset.mpr hL')
        (isTargetPrimaryAdjustmentSet_iff.mpr ⟨hadj'.1, hadj'.2, hnc⟩)

end Alg2Theorems
end Algorithm2

section ConcreteInstantiations

/-- Canonical min-cardinality queue selector `defaultPop`. -/
noncomputable def defaultPop {α : Type*} (q : Finset (Finset α)) (hq : q.Nonempty) :
    {T : Finset α // T ∈ q} := by
  classical
  have h := q.exists_min_image Finset.card hq
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- Concrete `CommonCause` oracle selecting a witness from `commonCauses` via `Finset.univ`. -/
noncomputable def defaultCommonCause {Vbar : Type*} [Fintype Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) (A B : {v // obs v})
    (T : Finset {v // obs v}) : Option Vbar := by
  classical
  exact (Finset.univ.filter (fun C : Vbar ↦
    C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})))).toList.head?

theorem isCommonCauseOracle_defaultCommonCause {Vbar : Type*} [Fintype Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) (A B : {v // obs v}) :
    IsCommonCauseOracle Gbar obs A B (defaultCommonCause Gbar obs A B) := by
  classical
  refine ⟨fun T C hres ↦
      (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_head? hres))).2,
    fun T hres ↦ ?_⟩
  have hnil := List.head?_eq_none_iff.mp hres
  ext C; simp only [mem_empty_iff_false, iff_false]; intro hC
  have hmem : C ∈ (Finset.univ.filter (fun C : Vbar ↦
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})))).toList := by
    rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ C, hC⟩
  rw [hnil] at hmem; simp at hmem

/-- Concrete `FindMediator` enumerating all inclusion-minimal `admSet` subsets blocking `C ↝ A`
or `C ↝ B` relative to `U ∪ M`. -/
noncomputable def defaultFindMediator {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) (admSet : Finset {v // obs v} → Prop)
    (A B : {v // obs v}) (C : Vbar) (U : Finset {v // obs v}) : List (Finset {v // obs v}) := by
  classical
  let cond : Finset {v // obs v} → Prop := fun M ↦ admSet M ∧
    (¬ HasDirectedConn Gbar C A.1 (insert B.1 (Subtype.val '' (↑(U ∪ M) : Set {v // obs v}))) ∨
      ¬ HasDirectedConn Gbar C B.1 (insert A.1 (Subtype.val '' (↑(U ∪ M) : Set {v // obs v}))))
  exact (Finset.univ.filter fun M : Finset {v // obs v} ↦ cond M ∧ ∀ M' ⊂ M, ¬ cond M').toList

private lemma defaultFindMediator_adm {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) (admSet : Finset {v // obs v} → Prop)
    (A B : {v // obs v}) (C : Vbar) (U : Finset {v // obs v}) :
    ∀ M ∈ defaultFindMediator Gbar obs admSet A B C U, admSet M := by
  classical
  intro M hM; simp only [defaultFindMediator, Finset.mem_toList, Finset.mem_filter] at hM
  exact hM.2.1.1

private lemma defaultFindMediator_comp {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) (admSet : Finset {v // obs v} → Prop)
    (hadm_mono : ∀ ⦃L₁ L₂⦄, L₁ ⊆ L₂ → admSet L₂ → admSet L₁) (A B : {v // obs v})
    (S : Finset {v // obs v}) :
    ∀ (T : Finset {v // obs v}) (C : Vbar) (L : Finset {v // obs v}), S ⊆ T → T ⊆ S ∪ L →
      C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})) → admSet L →
      (¬ HasDirectedConn Gbar C A.1
          (insert B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v}))) ∨
        ¬ HasDirectedConn Gbar C B.1
          (insert A.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v})))) →
      ∃ M ∈ defaultFindMediator Gbar obs admSet A B C T, M ⊆ L ∧ ¬ (M ⊆ T) := by
  classical
  intro T C L hST hTSL hC hL_adm hblk
  let cond : Finset {v // obs v} → Prop := fun M ↦ admSet M ∧
    (¬ HasDirectedConn Gbar C A.1 (insert B.1 (Subtype.val '' (↑(T ∪ M) : Set {v // obs v}))) ∨
      ¬ HasDirectedConn Gbar C B.1 (insert A.1 (Subtype.val '' (↑(T ∪ M) : Set {v // obs v}))))
  have hTU : T ∪ (L \ T) = S ∪ L := by
    rw [Finset.union_sdiff_self_eq_union]
    exact Finset.Subset.antisymm (Finset.union_subset hTSL Finset.subset_union_right)
      (Finset.union_subset_union_left hST)
  let cand := Finset.univ.filter (fun M : Finset {v // obs v} ↦ M ⊆ L \ T ∧ cond M)
  obtain ⟨M, hM_cand, hM_min⟩ := cand.exists_min_image Finset.card
    ⟨L \ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl,
      hadm_mono Finset.sdiff_subset hL_adm, by simpa [hTU] using hblk⟩⟩
  obtain ⟨_, hMM₀, hM_cond⟩ := Finset.mem_filter.mp hM_cand
  refine ⟨M, ?_, hMM₀.trans Finset.sdiff_subset, not_subset_of_blocks_directedConn hC hM_cond.2⟩
  simp only [defaultFindMediator, Finset.mem_toList, Finset.mem_filter]
  exact ⟨Finset.mem_univ M, hM_cond, fun M' hM' hM'_cond ↦ absurd (Finset.card_lt_card hM')
    (not_lt_of_ge (hM_min M' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ M', hM'.subset.trans hMM₀, hM'_cond⟩)))⟩

/-- Hypothesis-free concrete instantiation of `findPrimaryAlg2` for `(A, B)`-primary sets. -/
noncomputable def concreteFindPrimaryAlg2 {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) [DecidablePred obs]
    (A B : {v // obs v}) (S : Finset {v // obs v}) (minimalOnly : Bool) :
    Finset (Finset {v // obs v}) :=
  findPrimaryAlg2 obs (defaultCommonCause Gbar obs A B) (defaultFindMediator Gbar obs
    (fun M ↦ IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑M) A B)
    defaultPop S minimalOnly

/-- Hypothesis-free concrete instantiation of `findPrimaryComplete` for `(A, B)`-primary sets. -/
noncomputable def concreteFindPrimaryComplete {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) [DecidablePred obs]
    (A B : {v // obs v}) (S : Finset {v // obs v}) (minimalOnly : Bool) :
    Finset (Finset {v // obs v}) :=
  findPrimaryComplete obs (defaultCommonCause Gbar obs A B) (defaultFindMediator Gbar obs
    (fun M ↦ IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑M) A B)
    defaultPop S minimalOnly

/-- Hypothesis-free concrete instantiation of `findPrimaryComplete` for target `(X, Y)`-admissible
primary adjustment sets. -/
noncomputable def concreteFindPrimaryCompleteTarget {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar]
    (Gbar : DirectedMixedGraph Vbar) (obs : Vbar → Prop) [DecidablePred obs]
    (X Y A B : {v // obs v}) (S : Finset {v // obs v}) (minimalOnly : Bool) :
    Finset (Finset {v // obs v}) :=
  findPrimaryComplete obs (defaultCommonCause Gbar obs A B) (defaultFindMediator Gbar obs
    (fun M ↦ (M : Set _) ⊆ ({A, B} : Set _)ᶜ ∧
      IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑M) A B)
    defaultPop S minimalOnly

section ConcreteTheorems
variable {Vbar : Type*} [Fintype Vbar] [DecidableEq Vbar] {Gbar : DirectedMixedGraph Vbar}

theorem concreteFindPrimaryAlg2_sound (hGbar : Gbar.IsDAG) (obs : Vbar → Prop) [DecidablePred obs]
    {A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v}) (minimalOnly : Bool) :
    ∀ L ∈ concreteFindPrimaryAlg2 Gbar obs A B S minimalOnly,
      IsPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L :=
  findPrimaryAlg2_sound hGbar obs hne (isCommonCauseOracle_defaultCommonCause Gbar obs A B)
    defaultPop S (fun _ C _ _ _ M hM ↦ defaultFindMediator_adm Gbar obs _ A B C S M hM)
    minimalOnly

theorem concreteFindPrimaryComplete_sound (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (minimalOnly : Bool) : ∀ L ∈ concreteFindPrimaryComplete Gbar obs A B S minimalOnly,
      IsPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L :=
  findPrimaryComplete_sound hGbar obs hne (isCommonCauseOracle_defaultCommonCause Gbar obs A B)
    defaultPop S (fun T C _ _ M hM ↦ defaultFindMediator_adm Gbar obs _ A B C T M hM) minimalOnly

theorem concreteFindPrimaryComplete_minimal (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v}) :
    ∀ L ∈ concreteFindPrimaryComplete Gbar obs A B S true,
      IsMinimalPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L :=
  findPrimaryComplete_minimal hGbar obs hne (isCommonCauseOracle_defaultCommonCause Gbar obs A B)
    defaultPop S (fun T C _ _ M hM ↦ defaultFindMediator_adm Gbar obs _ A B C T M hM)

theorem concreteFindPrimaryComplete_complete (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (minimalOnly : Bool) {L : Finset {v // obs v}}
    (hL : IsMinimalPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L) :
    L ∈ concreteFindPrimaryComplete Gbar obs A B S minimalOnly :=
  findPrimaryComplete_complete hGbar obs hne (isCommonCauseOracle_defaultCommonCause Gbar obs A B)
    defaultPop S (defaultFindMediator_comp Gbar obs _
      (fun _ _ hsub h ↦ h.mono (Finset.coe_subset.mpr hsub)) A B S) minimalOnly hL

theorem mem_concreteFindPrimaryComplete_true_iff (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {A B : {v // obs v}} (hne : A ≠ B) (S L : Finset {v // obs v}) :
    L ∈ concreteFindPrimaryComplete Gbar obs A B S true ↔
      IsMinimalPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) A B ↑S ↑L :=
  ⟨fun h ↦ concreteFindPrimaryComplete_minimal hGbar obs hne S L h,
    fun h ↦ concreteFindPrimaryComplete_complete hGbar obs hne S true h⟩

theorem concreteFindPrimaryCompleteTarget_sound (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y}) (minimalOnly : Bool) :
    ∀ L ∈ concreteFindPrimaryCompleteTarget Gbar obs X Y A B S minimalOnly,
      IsTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L :=
  findPrimaryComplete_sound_target hGbar obs hne S hS hA hB
    (isCommonCauseOracle_defaultCommonCause Gbar obs A B)
    (fun T C _ _ M hM ↦ defaultFindMediator_adm Gbar obs _ A B C T M hM) defaultPop minimalOnly

theorem concreteFindPrimaryCompleteTarget_minimal (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y}) :
    ∀ L ∈ concreteFindPrimaryCompleteTarget Gbar obs X Y A B S true,
      IsMinimalTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L :=
  findPrimaryComplete_minimal_target hGbar obs hne S hS hA hB
    (isCommonCauseOracle_defaultCommonCause Gbar obs A B)
    (fun T C _ _ M hM ↦ defaultFindMediator_adm Gbar obs _ A B C T M hM) defaultPop

theorem concreteFindPrimaryCompleteTarget_complete (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B) (S : Finset {v // obs v})
    (minimalOnly : Bool) {L : Finset {v // obs v}}
    (hL : IsMinimalTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L) :
    L ∈ concreteFindPrimaryCompleteTarget Gbar obs X Y A B S minimalOnly :=
  findPrimaryComplete_complete_target hGbar obs hne
    (isCommonCauseOracle_defaultCommonCause Gbar obs A B) defaultPop S
    (defaultFindMediator_comp Gbar obs _ (fun _ _ hsub h ↦ ⟨(Finset.coe_subset.mpr hsub).trans h.1,
      h.2.mono (Finset.coe_subset.mpr hsub)⟩) A B S) minimalOnly hL

theorem mem_concreteFindPrimaryCompleteTarget_true_iff (hGbar : Gbar.IsDAG) (obs : Vbar → Prop)
    [DecidablePred obs] {X Y A B : {v // obs v}} (hne : A ≠ B) (S L : Finset {v // obs v})
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y ↑S)
    (hA : A ∈ (S : Set _) ∪ {X, Y}) (hB : B ∈ (S : Set _) ∪ {X, Y}) :
    L ∈ concreteFindPrimaryCompleteTarget Gbar obs X Y A B S true ↔
      IsMinimalTargetPrimaryAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y A B ↑S ↑L :=
  ⟨fun h ↦ concreteFindPrimaryCompleteTarget_minimal hGbar obs hne S hS hA hB L h,
    fun h ↦ concreteFindPrimaryCompleteTarget_complete hGbar obs hne S true h⟩

end ConcreteTheorems
end ConcreteInstantiations

/-! ### Section 5.4: Incompleteness witness for Algorithm 2 -/

private lemma hasDirectedConn_elim {V : Type*} {G : DirectedMixedGraph V} {u v : V} {T : Set V}
    (h : HasDirectedConn G u v T) :
    ∃ p : G.Walk u v, 0 < p.length ∧ p.IsPath ∧ p.IsDirected ∧ p.IsAncestrallyUnblocked T := by
  obtain ⟨p, hp⟩ := hasDirectedConn_iff.mp h
  obtain ⟨hp_dir, hunb⟩ := mem_unblockedDirectedPaths_iff.mp hp
  obtain ⟨hl, hpath, hdir⟩ := mem_directedPaths_iff.mp hp_dir
  exact ⟨p, hl, hpath, hdir, hunb⟩

section IncompletenessWitness

/-- Four-vertex DAG on `Fin 4` (`0 = X`, `1 = Y`, `2 = C`, `3 = M`) with directed edges
`2 → 3`, `3 → 0`, `2 → 1` and `bidirected = ⊥`. -/
def alg2IncompleteDAG : DirectedMixedGraph (Fin 4) :=
  pureDirected ⟨fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 1)⟩

lemma alg2IncompleteDAG_def : alg2IncompleteDAG =
    pureDirected ⟨fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 1)⟩ := by rfl

@[simp, grind =] theorem alg2IncompleteDAG_directed_adj (u v : Fin 4) :
    alg2IncompleteDAG.directed.Adj u v ↔
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 1) := by simp [alg2IncompleteDAG]

@[simp, grind =] theorem alg2IncompleteDAG_bidirected :
    alg2IncompleteDAG.bidirected = ⊥ := by simp [alg2IncompleteDAG]

theorem isDAG_alg2IncompleteDAG : alg2IncompleteDAG.IsDAG := by
  rw [isDAG_iff]; refine ⟨isADMG_iff_forall_not_transGen.mpr fun v hv ↦ ?_, by simp⟩
  let rank : Fin 4 → ℕ := ![2, 2, 0, 1]
  have hlt : ∀ {a b : Fin 4}, TransGen alg2IncompleteDAG.directed.Adj a b → rank a < rank b := by
    intro a b ht; induction ht with
    | single h => rcases (alg2IncompleteDAG_directed_adj _ _).mp h with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ h ih => exact ih.trans (by
        rcases (alg2IncompleteDAG_directed_adj _ _).mp h with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  exact lt_irrefl (rank v) (hlt hv)

private lemma mem_commonCauses_alg2IncompleteDAG_imp_eq_two {T : Set (Fin 4)} {c : Fin 4}
    (hc : c ∈ commonCauses alg2IncompleteDAG 0 1 T) : c = 2 := by
  obtain ⟨p, hl, -, hdir, -⟩ := hasDirectedConn_elim (mem_commonCauses_iff.mp hc).2.2.2.2
  obtain ⟨w, hcw, hw1⟩ := TransGen.tail'_iff.mp (hdir.transGen hl)
  have hw2 : w = 2 := by
    rcases (alg2IncompleteDAG_directed_adj w 1).mp hw1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ <;>
      first | rfl | exact absurd h (by decide)
  subst hw2; rcases ReflTransGen.cases_tail hcw with rfl | ⟨z, -, hz2⟩
  · rfl
  · rcases (alg2IncompleteDAG_directed_adj z 2).mp hz2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd h (by decide)

theorem commonCauses_alg2IncompleteDAG_empty_eq :
    commonCauses alg2IncompleteDAG 0 1 ∅ = {2} := by
  ext c; refine ⟨mem_commonCauses_alg2IncompleteDAG_imp_eq_two, fun hc ↦ ?_⟩
  rw [mem_singleton_iff] at hc; subst hc; rw [mem_commonCauses_iff]
  refine ⟨by simp, by decide, by decide, ?_, ?_⟩
  · let p : alg2IncompleteDAG.Walk 2 0 :=
      .cons (.fwd ((alg2IncompleteDAG_directed_adj 2 3).mpr (.inl ⟨rfl, rfl⟩)))
        (.single (.fwd ((alg2IncompleteDAG_directed_adj 3 0).mpr (.inr (.inl ⟨rfl, rfl⟩)))))
    refine hasDirectedConn_iff.mpr ⟨p, mem_unblockedDirectedPaths_iff.mpr
      ⟨mem_directedPaths_iff.mpr ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p]⟩,
        Walk.isAncestrallyUnblocked_iff.mpr ⟨fun z hz ↦ ?_, by simp [p]⟩⟩⟩
    obtain rfl : z = 3 := by simpa [p] using hz
    decide
  · let p : alg2IncompleteDAG.Walk 2 1 :=
      .single (.fwd ((alg2IncompleteDAG_directed_adj 2 1).mpr (.inr (.inr ⟨rfl, rfl⟩))))
    exact hasDirectedConn_iff.mpr ⟨p, mem_unblockedDirectedPaths_iff.mpr
      ⟨mem_directedPaths_iff.mpr ⟨by simp [p], Walk.isPath_cons_nil_iff.mpr (by decide),
        by simp [p]⟩, by simp [p]⟩⟩

theorem commonCauses_alg2IncompleteDAG_singleton2_eq :
    commonCauses alg2IncompleteDAG 0 1 {2} = ∅ := by
  ext c; simp only [mem_empty_iff_false, iff_false]; intro hc
  obtain rfl := mem_commonCauses_alg2IncompleteDAG_imp_eq_two hc
  exact (mem_commonCauses_iff.mp hc).1 (by simp)

theorem commonCauses_alg2IncompleteDAG_singleton3_eq :
    commonCauses alg2IncompleteDAG 0 1 {3} = ∅ := by
  ext c; simp only [mem_empty_iff_false, iff_false]; intro hc
  obtain rfl := mem_commonCauses_alg2IncompleteDAG_imp_eq_two hc
  obtain ⟨p, -, -, hdir, hunb⟩ := hasDirectedConn_elim (mem_commonCauses_iff.mp hc).2.2.2.1
  cases p with | @cons _ m _ s q =>
  obtain ⟨hs, hq⟩ := Walk.isDirected_cons.mp hdir
  rcases (alg2IncompleteDAG_directed_adj 2 m).mp hs.adj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
  · cases q with | cons s₂ r =>
    have h3nc : (3 : Fin 4) ∈ (Walk.cons s (Walk.cons s₂ r)).nonColliders := by
      rw [hdir.isColliderFree.nonColliders_eq_interiorSupport, Walk.interiorSupport_cons_cons]
      exact List.mem_cons_self
    exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 3 h3nc (by simp)
  · exact absurd h (by decide)
  · cases q with | cons s₂ _ =>
    rcases (alg2IncompleteDAG_directed_adj 1 _).mp (Walk.isDirected_cons.mp hq).1.adj with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- **Incompleteness witness of `if IsObserved(C)` in Algorithm 2 (`alg:primary`)**: on the
4-vertex DAG `alg2IncompleteDAG` (`2 → 3 → 0`, `2 → 1`) with all vertices observed, `{3}` (`{M}`)
is a minimal primary (and minimal target-admissible primary) adjustment set for `(0, 1)` relative
to `∅`, yet for EVERY valid `commonCause` oracle, `findMediator`, `pop`, and `minimalOnly : Bool`,
`findPrimaryAlg2` never outputs `{3}`, whereas `concreteFindPrimaryComplete` always outputs `{3}`.
-/
theorem findPrimaryAlg2_incomplete_witness :
    let obs : Fin 4 → Prop := fun _ ↦ True
    let G := alg2IncompleteDAG.latentProjection {v | obs v}
    let A : {v // obs v} := ⟨0, trivial⟩
    let B : {v // obs v} := ⟨1, trivial⟩
    let M : Finset {v // obs v} := {⟨3, trivial⟩}
    IsMinimalPrimaryAdjustmentSet G A B ∅ (M : Set _) ∧
      IsMinimalTargetPrimaryAdjustmentSet G A B A B ∅ (M : Set _) ∧
      (∀ commonCause findMediator pop minimalOnly,
        IsCommonCauseOracle alg2IncompleteDAG obs A B commonCause →
        M ∉ findPrimaryAlg2 obs commonCause findMediator pop ∅ minimalOnly) ∧
      (∀ minimalOnly, M ∈ concreteFindPrimaryComplete alg2IncompleteDAG obs A B ∅ minimalOnly) := by
  intro obs G A B M
  have hne : A ≠ B := by decide
  have not_desc : ∀ {u : {v // obs v}}, u.1 = 0 ∨ u.1 = 1 →
      Disjoint (M : Set _) (G.strictDescendants u) := fun hu ↦ disjoint_left.mpr fun _ _ hd ↦ by
    obtain ⟨w, h, _⟩ := TransGen.head'_iff.mp
      ((isDAG_alg2IncompleteDAG.isADMG.transGen_latentProjection_directed_iff
        (S := {v | obs v})).mp (mem_strictDescendants_iff.mp hd))
    rcases hu with h0 | h1
    · rw [h0] at h; simp at h
    · rw [h1] at h; simp at h
  have hadjM : IsAdjustmentSet G A B (M : Set _) := isAdjustmentSet_iff.mpr
    ⟨fun z hz hAB ↦ by
      simp only [M, Finset.coe_singleton, mem_singleton_iff] at hz
      rcases hAB with rfl | rfl <;> exact absurd (congrArg Subtype.val hz) (by decide),
      not_desc (.inl rfl), not_desc (.inr rfl)⟩
  have hnconfM : ¬ HasConfArcConn G A B (∅ ∪ (M : Set _)) := by
    rw [empty_union, not_hasConfArcConn_latentProjection_iff_commonCauses_eq_empty
      isDAG_alg2IncompleteDAG obs hne]
    simpa [M] using commonCauses_alg2IncompleteDAG_singleton3_eq
  have hconf_empty : HasConfArcConn G A B ∅ := by
    by_contra hn
    rw [not_hasConfArcConn_latentProjection_iff_commonCauses_eq_empty isDAG_alg2IncompleteDAG obs
      hne, Set.image_empty, commonCauses_alg2IncompleteDAG_empty_eq] at hn
    exact Set.singleton_ne_empty 2 hn
  have hminM : IsMinimalPrimaryAdjustmentSet G A B ∅ (M : Set _) := by
    refine isMinimalPrimaryAdjustmentSet_iff.mpr
      ⟨isPrimaryAdjustmentSet_iff.mpr ⟨hadjM, hnconfM⟩, fun C' hC' hprim ↦ ?_⟩
    have hC'_empty : C' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hC'.2 fun z hz ↦ by
      obtain rfl : x = ⟨3, trivial⟩ := by simpa [M] using hC'.1 hx
      obtain rfl : z = ⟨3, trivial⟩ := by simpa [M] using hz
      exact hx
    subst hC'_empty; exact (isPrimaryAdjustmentSet_iff.mp hprim).2 (by simpa using hconf_empty)
  refine ⟨hminM, isMinimalTargetPrimaryAdjustmentSet_self_iff.mpr hminM,
    fun commonCause findMediator pop minimalOnly hCC ↦ ?_, fun minimalOnly ↦
      concreteFindPrimaryComplete_complete isDAG_alg2IncompleteDAG obs hne ∅ minimalOnly
        (by simpa [G] using hminM)⟩
  have h0 : commonCause ∅ = some 2 := by
    cases hres : commonCause ∅ with
    | none =>
      have hemp := hCC.2 ∅ hres
      rw [Finset.coe_empty, Set.image_empty, commonCauses_alg2IncompleteDAG_empty_eq] at hemp
      exact (Set.singleton_ne_empty 2 hemp).elim
    | some C =>
      have hmem := hCC.1 ∅ C hres
      rw [Finset.coe_empty, Set.image_empty, commonCauses_alg2IncompleteDAG_empty_eq,
        Set.mem_singleton_iff] at hmem; exact congrArg some hmem
  let S₂ : Finset {v // obs v} := {⟨2, trivial⟩}
  have hS₂_none : commonCause S₂ = none := (hCC.none_iff S₂).mpr
    (by simpa [S₂] using commonCauses_alg2IncompleteDAG_singleton2_eq)
  have hne0 : ({∅} : Finset (Finset {v // obs v})).Nonempty := ⟨∅, by simp⟩
  have hpop0 : (pop {∅} hne0).1 = ∅ := Finset.mem_singleton.mp (pop {∅} hne0).2
  have hne2 : ({S₂} : Finset (Finset {v // obs v})).Nonempty := ⟨S₂, by simp⟩
  have hpop2 : (pop {S₂} hne2).1 = S₂ := Finset.mem_singleton.mp (pop {S₂} hne2).2
  have hexp : (expandAlg2 obs findMediator ∅ ∅ 2).filter
      (fun U : Finset {v // obs v} ↦ (∅ : Finset {v // obs v}).card < U.card) = {S₂} := by
    dsimp only [expandAlg2]; rw [dite_eq_left (by simp [obs]), ite_eq_right_iff.mpr (by simp)]
    ext U; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_empty, Finset.card_pos,
      S₂]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ by simp⟩⟩
  have hout : findPrimaryAlg2 obs commonCause findMediator pop ∅ minimalOnly =
      {if minimalOnly then trimPrimary commonCause ∅ S₂ else S₂} := by
    dsimp only [findPrimaryAlg2]
    rw [findPrimaryWorklist, dite_eq_left hne0,
      (by rw [hpop0, h0] : commonCause (pop {∅} hne0).1 = some 2)]
    dsimp only; rw [hpop0, Finset.erase_singleton, Finset.empty_union, hexp,
      findPrimaryWorklist, dite_eq_left hne2,
      (by rw [hpop2, hS₂_none] : commonCause (pop {S₂} hne2).1 = none)]
    dsimp only; rw [hpop2, Finset.sdiff_empty, Finset.erase_singleton, findPrimaryWorklist,
      dite_eq_right (by simp : ¬ (∅ : Finset (Finset {v // obs v})).Nonempty)]
    ext U; simp
  rw [hout, Finset.mem_singleton]; intro hM_eq
  have hsub : M ⊆ S₂ := by rw [hM_eq]; split_ifs <;> [exact trimPrimary_subset _ _ _; rfl]
  have h3_in : (⟨3, trivial⟩ : {v // obs v}) ∈ S₂ := hsub (Finset.mem_singleton_self _)
  simp [S₂] at h3_in

end IncompletenessWitness

end Papers.arxiv_2309_06053
