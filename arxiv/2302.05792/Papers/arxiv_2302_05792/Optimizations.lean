module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Std.Data.HashMap
public import Papers.arxiv_2302_05792.Eval
public import Papers.arxiv_2302_05792.PHL
import Mathlib.Logic.Relation

/-!
# Optimizations for RHL Evaluation

Formalizes Section 3 (`main.tex:428-570`) of Martin E. Bidlingmaier, *An Evaluation Algorithm
for Datalog with Equality* (`arXiv:2302.05792`):

* **Section 3.1 (Semi-naive evaluation, `main.tex:435-481`)**: delta tracking (`SemiNaiveState`),
  completeness of semi-naive premise matching (`semiNaive_matches_complete`), soundness of
  semi-naive fixpoints (`semiNaive_fixpoint_satisfies`), necessity of treating normalization-changed
  tuples as new data (`semiNaive_normalization_delta_necessary`), and online incremental closure
  (`online_incremental_closure_sound`).
* **Section 3.2 (Symmetries, `main.tex:483-505`)**: premise symmetries (`PremiseSymmetry`),
  single-loop completeness for symmetric 2-atom premises (`symmetry_reduced_semiNaive_complete`),
  and concrete instantiations for binary functionality (`binaryFunctionalitySymmetry`) and
  antisymmetry (`antisymmetrySymmetry`).
* **Section 3.3 (Indices, occurrence lists, and split conclusion phase, `main.tex:506-554`)**:
  materialized hash-map single-projection indices (`SingleProjIndex`, `mem_singleProjIndex_iff`),
  transitivity indexed-join equivalence (`transitivity_indexedJoin_eq_nestedLoop`), occurrence-list
  incremental normalization (`occurrenceList_normalize_eq_full_normalize`), work-minimizing
  canonical representative selection (`occurrenceList_longer_kept_minimizes_work`), and split
  equality/normalize/relation conclusion application (`splitConclusion_phase_equiv`).
* **Section 3.4 (Functional projections, `main.tex:555-570`)**: functional projection predicate
  (`IsFunctionalProjection`), functionality and injectivity instances, at-most-one-tuple
  `FunctionalIndex` with collision-time equality emission, and equivalence with full-relation
  functional closure (`functionalIndex_equiv_fullRelation`).

## Main definitions

* `Papers.arxiv_2302_05792.SemiNaiveState`, `findSemiNaiveMatches`: semi-naive evaluation state
  and delta-restricted premise matching (`main.tex:441-472`).
* `Papers.arxiv_2302_05792.PremiseSymmetry`: variable/atom symmetry of a sequent premise
  (`main.tex:499-504`).
* `Papers.arxiv_2302_05792.SingleProjIndex`, `occurrenceListNormalize`, `splitConclusionStep`:
  materialized projection indices, incremental occurrence-list normalization, and split
  equality/relation phase (`main.tex:509-553`).
* `Papers.arxiv_2302_05792.IsFunctionalProjection`, `FunctionalIndex`: functional projections and
  signature-table functional index (`main.tex:557-569`).

## Main results

* `semiNaive_matches_complete`, `semiNaive_fixpoint_satisfies`,
  `semiNaive_normalization_delta_necessary`, `online_incremental_closure_sound`.
* `symmetry_reduced_semiNaive_complete`, `binaryFunctionalitySymmetry`, `antisymmetrySymmetry`.
* `mem_singleProjIndex_iff`, `transitivity_indexedJoin_eq_nestedLoop`,
  `occurrenceList_normalize_eq_full_normalize`, `occurrenceList_longer_kept_minimizes_work`,
  `splitConclusion_phase_equiv`.
* `functionality_isFunctionalProjection`, `injectivity_isFunctionalProjection`,
  `functionalIndex_equiv_fullRelation`.
-/

public section

namespace Papers.arxiv_2302_05792

universe u v w

/-! ### Section 3.1: Semi-naive evaluation (`main.tex:435-481`) -/

/-- State for semi-naive RHL evaluation (`main.tex:441`): stores the full canonical state `all`
together with the per-sort new canonical elements `newElems` and per-relation new canonical tuples
`newRels` added (or modified by normalization) in the last iteration. -/
structure SemiNaiveState (sig : RHLSignature.{0, 0}) where
  /-- Full finite relational state. -/
  all : FinRHLState sig
  /-- Canonical elements added in the last iteration for each sort. -/
  newElems : sig.Sorts → Finset ℕ
  /-- Canonical tuples added or changed by normalization in the last iteration for each relation. -/
  newRels : (r : sig.Rels) → Finset (Fin (sig.arity r).length → ℕ)

/-- Delta invariant relating a previous canonical state `prev` to a semi-naive state `sns`
(`main.tex:440-441, 473-474`): every canonical element of `sns.all` either was already a canonical
root of `prev` or lies in `sns.newElems`, and every canonical tuple of `sns.all` either was
already present unchanged in `prev` or lies in `sns.newRels`. -/
def SemiNaiveState.IsDeltaOf {sig : RHLSignature.{0, 0}} (prev : FinRHLState sig)
    (sns : SemiNaiveState sig) : Prop :=
  prev.IsCanonical ∧ sns.all.IsCanonical ∧ Evolves prev sns.all ∧
  (∀ s x, x ∈ ufRoots (sns.all.uf s) → x ∈ ufRoots (prev.uf s) ∨ x ∈ sns.newElems s) ∧
  (∀ r t, t ∈ sns.all.rels r → t ∈ prev.rels r ∨ t ∈ sns.newRels r)

/-- Characterization of `SemiNaiveState.IsDeltaOf`. -/
theorem SemiNaiveState.isDeltaOf_iff {sig : RHLSignature.{0, 0}} (prev : FinRHLState sig)
    (sns : SemiNaiveState sig) :
    sns.IsDeltaOf prev ↔
      prev.IsCanonical ∧ sns.all.IsCanonical ∧ Evolves prev sns.all ∧
      (∀ s x, x ∈ ufRoots (sns.all.uf s) → x ∈ ufRoots (prev.uf s) ∨ x ∈ sns.newElems s) ∧
      (∀ r t, t ∈ sns.all.rels r → t ∈ prev.rels r ∨ t ∈ sns.newRels r) := by rfl

/-- An atom matches the *new* data of `sns` under root assignment `ρ` (`main.tex:440-442`). -/
def MatchesAtomNew {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (sns : SemiNaiveState sig) (ρ : α → ℕ) : RHLAtom sig varSort → Prop
  | .rel r args _ => FinRHLState.normTuple sns.all.uf r (fun i ↦ ρ (args i)) ∈ sns.newRels r
  | .sort v => ρ v ∈ sns.newElems (varSort v)
  | .eq u v _ => (sns.all.uf (varSort u)).Equiv (ρ u) (ρ v)

/-- Characterization of `MatchesAtomNew` on a relation atom. -/
theorem matchesAtomNew_rel_iff {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (sns : SemiNaiveState sig) (ρ : α → ℕ) (r : sig.Rels)
    (args : Fin (sig.arity r).length → α) (hargs : ∀ i, varSort (args i) = (sig.arity r)[i]) :
    MatchesAtomNew sns ρ (.rel r args hargs) ↔
      FinRHLState.normTuple sns.all.uf r (fun i ↦ ρ (args i)) ∈ sns.newRels r := by rfl

/-- Characterization of `MatchesAtomNew` on a sort atom. -/
theorem matchesAtomNew_sort_iff {sig : RHLSignature.{0, 0}} {α : Type*} (varSort : α → sig.Sorts)
    (sns : SemiNaiveState sig) (ρ : α → ℕ) (v : α) :
    MatchesAtomNew sns ρ (RHLAtom.sort (varSort := varSort) v) ↔
      ρ v ∈ sns.newElems (varSort v) := by rfl

/-- Semi-naive premise matches of `seq` in `sns` (`main.tex:442-472`): the union over all premise
atom positions `i` of matches where atom `i` is matched against new data and all atoms match
`sns.all`. -/
@[expose]
noncomputable def findSemiNaiveMatches {sig : RHLSignature.{0, 0}} (sns : SemiNaiveState sig)
    (seq : RHLSequent sig) : Finset (Fin seq.nPrem → ℕ) := by
  classical
  exact (findMatches sns.all seq).filter (fun ρ ↦
    ∃ i : Fin seq.premise.length, MatchesAtomNew sns ρ seq.premise[i])

/-- Membership characterization for `findSemiNaiveMatches`. -/
theorem mem_findSemiNaiveMatches_iff {sig : RHLSignature.{0, 0}} (sns : SemiNaiveState sig)
    (seq : RHLSequent sig) (ρ : Fin seq.nPrem → ℕ) :
    ρ ∈ findSemiNaiveMatches sns seq ↔
      ρ ∈ findMatches sns.all seq ∧
        ∃ i : Fin seq.premise.length, MatchesAtomNew sns ρ seq.premise[i] := by
  classical
  change ρ ∈ (findMatches sns.all seq).filter
    (fun ρ ↦ ∃ i : Fin seq.premise.length, MatchesAtomNew sns ρ seq.premise[i]) ↔ _
  simp

/-- Completeness of semi-naive matching (`main.tex:439-442`): if `sns` is a valid delta over a
canonical state `prev` and `seq` has no equality atoms in its premise (Section 1.2,
`main.tex:103-104`), then every match `ρ ∈ findMatches sns.all seq` either was already a match
in `prev` or is enumerated by `findSemiNaiveMatches sns seq` (or assigns some variable to a new
element in `sns.newElems`). -/
theorem semiNaive_matches_complete {sig : RHLSignature.{0, 0}} {prev : FinRHLState sig}
    {sns : SemiNaiveState sig} (hdelta : sns.IsDeltaOf prev) (seq : RHLSequent sig)
    (hnoeq : ∀ a ∈ seq.premise, a.isEq = false)
    (hvar_cov : ∀ v : Fin seq.nPrem, ∃ a ∈ seq.premise,
      (a = .sort v) ∨ ∃ (r : sig.Rels) (args : Fin (sig.arity r).length → Fin seq.nPrem)
        (hargs : ∀ i, seq.premSort (args i) = (sig.arity r)[i]) (j : Fin (sig.arity r).length),
        a = .rel r args hargs ∧ args j = v)
    (ρ : Fin seq.nPrem → ℕ) (hρ : ρ ∈ findMatches sns.all seq) :
    ρ ∈ findMatches prev seq ∨ ρ ∈ findSemiNaiveMatches sns seq := by
  obtain ⟨hprev_can, hall_can, _, hroots_d, hrels_d⟩ := hdelta
  have hprev_norm : prev.normalize = prev := FinRHLState.normalize_eq_self_of_isCanonical hprev_can
  have hall_norm : sns.all.normalize = sns.all :=
    FinRHLState.normalize_eq_self_of_isCanonical hall_can
  have hm := (mem_findMatches_iff sns.all seq ρ).mp hρ
  by_cases hsn : ρ ∈ findSemiNaiveMatches sns seq
  · exact .inr hsn
  · left
    rw [mem_findSemiNaiveMatches_iff] at hsn
    have hnotnew : ∀ i : Fin seq.premise.length, ¬ MatchesAtomNew sns ρ seq.premise[i] := by
      intro i hi
      exact hsn ⟨hρ, i, hi⟩
    have hnotnew_mem : ∀ a ∈ seq.premise, ¬ MatchesAtomNew sns ρ a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact hnotnew ⟨i, hi⟩
    have hprev_can' := (FinRHLState.isCanonical_iff _).mp hprev_can
    have hprev_wf := (FinRHLState.wellFormed_iff _).mp hprev_can'.1
    have hroots_prev : ∀ v, ρ v ∈ ufRoots (prev.uf (seq.premSort v)) := by
      intro v
      obtain ⟨a, ha_mem, ha_v⟩ := hvar_cov v
      rcases ha_v with rfl | ⟨r, args, hargs, j, rfl, hj⟩
      · have hnot := hnotnew_mem (.sort v) ha_mem
        rw [matchesAtomNew_sort_iff] at hnot
        exact (hroots_d (seq.premSort v) (ρ v) (hm.1 v)).resolve_right hnot
      · have hmat := hm.2 _ ha_mem
        rw [matchesAtomNat_rel_iff, hall_norm] at hmat
        have hnot := hnotnew_mem _ ha_mem
        rw [matchesAtomNew_rel_iff] at hnot
        have hprev_rel : FinRHLState.normTuple sns.all.uf r (fun i ↦ ρ (args i)) ∈ prev.rels r :=
          (hrels_d r _ hmat).resolve_right hnot
        have hroot_all : (sns.all.uf (sig.arity r)[j]).rootD (ρ (args j)) = ρ (args j) := by
          have hr := (mem_ufRoots.mp (hm.1 (args j))).2
          rwa [hargs j] at hr
        have hlt := hprev_wf r _ hprev_rel j
        have hrt := hprev_can'.2 r _ hprev_rel j
        rw [FinRHLState.normTuple_eval] at hlt hrt
        rw [hroot_all, hj] at hlt hrt
        have hargs_v : (sig.arity r)[j] = seq.premSort v := (hargs j).symm.trans (congrArg _ hj)
        rw [hargs_v] at hlt hrt
        exact mem_ufRoots.mpr ⟨hlt, hrt⟩
    rw [mem_findMatches_iff]
    refine ⟨hroots_prev, fun a ha ↦ ?_⟩
    have hnot := hnotnew_mem a ha
    have hmat := hm.2 a ha
    cases a with
    | sort v =>
      rw [matchesAtomNat_sort_iff]
      exact (mem_ufRoots.mp (hroots_prev v)).1
    | eq u v heq =>
      have heqf := hnoeq _ ha
      simp at heqf
    | rel r args hargs =>
      rw [matchesAtomNat_rel_iff, hall_norm] at hmat
      rw [matchesAtomNew_rel_iff] at hnot
      have hprev_rel : FinRHLState.normTuple sns.all.uf r (fun i ↦ ρ (args i)) ∈ prev.rels r :=
        (hrels_d r _ hmat).resolve_right hnot
      rw [matchesAtomNat_rel_iff, hprev_norm]
      have hnt_eq : FinRHLState.normTuple prev.uf r (fun i ↦ ρ (args i)) =
          FinRHLState.normTuple sns.all.uf r (fun i ↦ ρ (args i)) := by
        funext i
        have h1 := (mem_ufRoots.mp (hroots_prev (args i))).2
        have h2 := (mem_ufRoots.mp (hm.1 (args i))).2
        rw [hargs i] at h1 h2
        exact h1.trans h2.symm
      rwa [hnt_eq]

private theorem hasCanonExtension_mono_opt {sig : RHLSignature.{0, 0}}
    {st₁ st₂ : FinRHLState sig} (hev : Evolves st₁ st₂) {seq : RHLSequent sig}
    {ρ : Fin seq.nPrem → ℕ} (hex : HasCanonExtension st₁ seq ρ) :
    HasCanonExtension st₂ seq ρ := by
  rw [hasCanonExtension_iff] at hex ⊢
  obtain ⟨τ, hτr, hτm⟩ := hex
  refine ⟨fun w ↦ (st₂.uf (seq.extSort w)).rootD (τ w), fun w ↦ ?_, fun a ha ↦ ?_⟩
  · have hlt : τ w < (st₂.uf (seq.extSort w)).size :=
      Nat.lt_of_lt_of_le (mem_ufRoots.mp (hτr w)).1 (hev.size_le _)
    exact mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hlt, Batteries.UnionFind.rootD_rootD⟩
  · cases a with
    | rel r args hargs =>
      have hm := hτm _ ha
      rw [matchesAtomNat_rel_iff] at hm ⊢
      rcases Finset.mem_image.mp hm with ⟨t₀, ht₀, heq⟩
      have hmem := hev.rels_mono r t₀ ht₀
      have hfun : FinRHLState.normTuple st₂.uf r t₀ =
          FinRHLState.normTuple st₂.uf r
            (fun i ↦ Sum.elim ρ (fun w ↦ (st₂.uf (seq.extSort w)).rootD (τ w)) (args i)) := by
        funext i
        have h1 : (st₂.uf (sig.arity r)[i]).rootD (t₀ i) =
            (st₂.uf (sig.arity r)[i]).rootD (Sum.elim ρ τ (args i)) :=
          hev.equiv_mono _ _ _ (congrFun heq i)
        rw [FinRHLState.normTuple_eval, FinRHLState.normTuple_eval]
        refine h1.trans ?_
        cases hi : args i with
        | inl _ => rfl
        | inr w =>
          have harg := hargs i
          rw [hi] at harg
          dsimp only [Sum.elim] at harg ⊢
          rw [← harg]
          exact Batteries.UnionFind.rootD_rootD.symm
      rwa [← hfun]
    | eq u v heq =>
      have hm := hτm _ ha
      rw [matchesAtomNat_eq_iff] at hm ⊢
      have h1 := hev.equiv_mono _ _ _ hm
      have hroot : ∀ x : Fin seq.nPrem ⊕ Fin seq.nExt,
          (st₂.uf (Sum.elim seq.premSort seq.extSort x)).rootD
            (Sum.elim ρ (fun w ↦ (st₂.uf (seq.extSort w)).rootD (τ w)) x) =
          (st₂.uf (Sum.elim seq.premSort seq.extSort x)).rootD (Sum.elim ρ τ x) := by
        intro x; cases x with
        | inl _ => rfl
        | inr w => exact Batteries.UnionFind.rootD_rootD
      change (st₂.uf _).rootD _ = (st₂.uf _).rootD _
      rw [hroot u]
      have hv := hroot v
      rw [← heq] at hv
      rw [hv]
      exact h1
    | sort v =>
      have hm := hτm _ ha
      rw [matchesAtomNat_sort_iff] at hm ⊢
      cases v with
      | inl _ => exact Nat.lt_of_lt_of_le hm (hev.size_le _)
      | inr w => exact Batteries.UnionFind.rootD_lt.mpr (Nat.lt_of_lt_of_le hm (hev.size_le _))

/-- Soundness of semi-naive fixpoints (`main.tex:438-442`): if every old match in `prev` already
has a canonical extension in `prev`, and every semi-naive match in `sns` has a canonical extension
in `sns.all`, then `sns.all.toRHLStructure` satisfies `seq`. -/
theorem semiNaive_fixpoint_satisfies {sig : RHLSignature.{0, 0}} {prev : FinRHLState sig}
    {sns : SemiNaiveState sig} (hdelta : sns.IsDeltaOf prev) (seq : RHLSequent sig)
    (hnoeq : ∀ a ∈ seq.premise, a.isEq = false)
    (hvar_cov : ∀ v : Fin seq.nPrem, ∃ a ∈ seq.premise,
      (a = .sort v) ∨ ∃ (r : sig.Rels) (args : Fin (sig.arity r).length → Fin seq.nPrem)
        (hargs : ∀ i, seq.premSort (args i) = (sig.arity r)[i]) (j : Fin (sig.arity r).length),
        a = .rel r args hargs ∧ args j = v)
    (hold : ∀ ρ ∈ findMatches prev seq, HasCanonExtension prev seq ρ)
    (hnew : ∀ ρ ∈ findSemiNaiveMatches sns seq, HasCanonExtension sns.all seq ρ) :
    SatisfiesSequent sns.all.toRHLStructure seq := by
  rw [satisfiesSequent_iff]
  intro ρ hρ
  let ρNat : Fin seq.nPrem → ℕ := fun v ↦ (ρ v).1
  have hρ_mem : ρNat ∈ findMatches sns.all seq := by
    rw [mem_findMatches_iff]
    refine ⟨fun v ↦ mem_ufRoots.mpr (ρ v).2, fun a ha ↦ ?_⟩
    have hsat := (satisfiesFormula_iff _ _ _).mp hρ a ha
    have hcan := (FinRHLState.isCanonical_iff _).mp hdelta.2.1
    have hwf := (FinRHLState.wellFormed_iff _).mp hcan.1
    have hlift : liftAssign sns.all ρNat (fun v ↦ (ρ v).2.1) = ρ := by
      funext v; apply Subtype.ext; exact (ρ v).2.2
    rw [matchesAtomNat_iff_satisfiesAtom sns.all ρNat (fun v ↦ (ρ v).2.1) a, hlift]
    exact hsat
  have hex : HasCanonExtension sns.all seq ρNat := by
    rcases semiNaive_matches_complete hdelta seq hnoeq hvar_cov ρNat hρ_mem with hp | hn
    · exact hasCanonExtension_mono_opt hdelta.2.2.1 (hold ρNat hp)
    · exact hnew ρNat hn
  obtain ⟨τ, hτr, hτm⟩ := (hasCanonExtension_iff _ _ _).mp hex
  refine ⟨fun w ↦ ⟨τ w, mem_ufRoots.mp (hτr w)⟩, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
  have hassign_b : ∀ x,
    Sum.elim ρNat τ x < (sns.all.uf (Sum.elim seq.premSort seq.extSort x)).size := by
    intro x; cases x with
    | inl v => exact (ρ v).2.1
    | inr w => exact (mem_ufRoots.mp (hτr w)).1
  have hsat :=
    (matchesAtomNat_iff_satisfiesAtom sns.all (Sum.elim ρNat τ) hassign_b a).mp (hτm a ha)
  convert hsat using 1
  funext x; cases x with
  | inl v => apply Subtype.ext; exact (ρ v).2.2.symm
  | inr w => apply Subtype.ext; exact (mem_ufRoots.mp (hτr w)).2.symm

/-- Online incremental closure (`main.tex:479-481`): if `prev` is already closed under `T` and
ad-hoc data is adjoined producing `sns` with delta `sns.IsDeltaOf prev`, then every match in
`sns.all` lacking a canonical extension belongs to `findSemiNaiveMatches sns seq` — so the first
semi-naive iteration need only process matches touching the adjoined data. -/
theorem online_incremental_closure_sound {sig : RHLSignature.{0, 0}} {prev : FinRHLState sig}
    {sns : SemiNaiveState sig} (hdelta : sns.IsDeltaOf prev) (seq : RHLSequent sig)
    (hclosed : SatisfiesSequent prev.toRHLStructure seq)
    (hnoeq : ∀ a ∈ seq.premise, a.isEq = false)
    (hvar_cov : ∀ v : Fin seq.nPrem, ∃ a ∈ seq.premise,
      (a = .sort v) ∨ ∃ (r : sig.Rels) (args : Fin (sig.arity r).length → Fin seq.nPrem)
        (hargs : ∀ i, seq.premSort (args i) = (sig.arity r)[i]) (j : Fin (sig.arity r).length),
        a = .rel r args hargs ∧ args j = v)
    (ρ : Fin seq.nPrem → ℕ) (hρ : ρ ∈ findMatches sns.all seq)
    (hunsat : ¬ HasCanonExtension sns.all seq ρ) :
    ρ ∈ findSemiNaiveMatches sns seq := by
  rcases semiNaive_matches_complete hdelta seq hnoeq hvar_cov ρ hρ with hprev | hsn
  · exfalso
    apply hunsat
    apply hasCanonExtension_mono_opt hdelta.2.2.1
    have hm := (mem_findMatches_iff prev seq ρ).mp hprev
    have hρb : ∀ v, ρ v < (prev.uf (seq.premSort v)).size := fun v ↦ (mem_ufRoots.mp (hm.1 v)).1
    have hprem : SatisfiesFormula prev.toRHLStructure (liftAssign prev ρ hρb) seq.premise :=
      (satisfiesFormula_iff _ _ _).mpr fun a ha ↦
        (matchesAtomNat_iff_satisfiesAtom prev ρ hρb a).mp (hm.2 a ha)
    obtain ⟨τ, hτ⟩ := (satisfiesSequent_iff _ _).mp hclosed (liftAssign prev ρ hρb) hprem
    rw [hasCanonExtension_iff]
    refine ⟨fun w ↦ (τ w).1, fun w ↦ mem_ufRoots.mpr (τ w).2, fun a ha ↦ ?_⟩
    have hcomb_b : ∀ x, Sum.elim ρ (fun w ↦ (τ w).1) x <
        (prev.uf (Sum.elim seq.premSort seq.extSort x)).size := fun x ↦ by
      cases x with
      | inl v => exact hρb v
      | inr w => exact (τ w).2.1
    rw [matchesAtomNat_iff_satisfiesAtom prev (Sum.elim ρ (fun w ↦ (τ w).1)) hcomb_b a]
    have hsat := (satisfiesFormula_iff _ _ _).mp hτ a ha
    convert hsat using 1
    funext x; cases x with
    | inl v => rfl
    | inr w => apply Subtype.ext; exact (τ w).2.2
  · exact hsn

/-- Necessity of adding normalization-changed tuples to `newRels` (`main.tex:473-474`):
if a tuple `(y, z) ∈ Q` is modified by normalizing `y` after an equality merge, omitting the
newly normalized tuple from `newRels` causes `findSemiNaiveMatches` to miss a valid new premise
match of `P(x, y) ∧ Q(y, z) ⟹ R(x, z)`. -/
theorem semiNaive_normalization_delta_necessary :
    ∃ (sig : RHLSignature.{0, 0}) (seq : RHLSequent sig) (prev : FinRHLState sig)
      (stMerged : FinRHLState sig) (ρ : Fin seq.nPrem → ℕ),
      prev.IsCanonical ∧ stMerged.IsCanonical ∧ Evolves prev stMerged ∧
      stMerged.uf ≠ prev.uf ∧
      (∀ s, (stMerged.uf s).size = (prev.uf s).size) ∧
      stMerged = ({ prev with uf := stMerged.uf } : FinRHLState sig).normalize ∧
      ρ ∉ findMatches prev seq ∧
      ρ ∈ findMatches stMerged seq ∧
      ρ ∉ findSemiNaiveMatches
        { all := stMerged
          newElems := fun _ ↦ ∅
          newRels := fun _ ↦ ∅ } seq := by
  let sig : RHLSignature.{0, 0} :=
    { Sorts := Unit
      Rels := Fin 3
      arity _ := [(), ()] }
  let seq : RHLSequent sig :=
    { nPrem := 3
      premSort _ := ()
      premise :=
        [.rel ⟨0, by decide⟩ (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          (fun _ ↦ rfl),
         .rel ⟨1, by decide⟩ (fun i ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩)
          (fun _ ↦ rfl)]
      nExt := 0
      extSort := Fin.elim0
      conclusion :=
        [.rel ⟨2, by decide⟩ (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inl ⟨2, by decide⟩)
          (fun _ ↦ rfl)] }
  -- 4 elements `{0, 1, 2, 3}`, `P = {(0, 1)}`, `Q = {(2, 3)}`, `R = ∅`.
  let uf4 : Batteries.UnionFind := Batteries.UnionFind.empty.push.push.push.push
  have huf4_sz : uf4.size = 4 := by
    simp [uf4, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
  have huf4_root : ∀ x, uf4.rootD x = x := fun x ↦ by
    dsimp only [uf4]
    rw [Batteries.UnionFind.root_push, Batteries.UnionFind.root_push,
      Batteries.UnionFind.root_push, Batteries.UnionFind.root_push]
    unfold Batteries.UnionFind.rootD
    have hem : Batteries.UnionFind.empty.size = 0 := rfl
    split_ifs with h <;> [omega; rfl]
  let p2 : ℕ → ℕ → Fin 2 → ℕ := fun a b i ↦ if i.1 = 0 then a else b
  let prev : FinRHLState sig :=
    { uf := fun _ ↦ uf4
      rels := fun r ↦ match r.1 with | 0 => {p2 0 1} | 1 => {p2 2 3} | _ => ∅ }
  have hprev_wf : prev.WellFormed := by
    rw [FinRHLState.wellFormed_iff]
    intro r t ht i; rcases r with ⟨rk, hrk⟩
    match rk with
    | 0 =>
      simp only [prev, Finset.mem_singleton] at ht; subst ht; rw [huf4_sz]
      rcases i with ⟨k, hk⟩; match k with | 0 => simp [p2] | 1 => simp [p2]
    | 1 =>
      simp only [prev, Finset.mem_singleton] at ht; subst ht; rw [huf4_sz]
      rcases i with ⟨k, hk⟩; match k with | 0 => simp [p2] | 1 => simp [p2]
    | 2 => exact False.elim (Finset.notMem_empty _ ht)
  have hprev_can : prev.IsCanonical :=
    (FinRHLState.isCanonical_iff _).mpr ⟨hprev_wf, fun _ _ _ _ ↦ huf4_root _⟩
  let ufM : Batteries.UnionFind := ufUnionD uf4 1 2
  have hufM_sz : ufM.size = 4 := (ufUnionD_size uf4 1 2).trans huf4_sz
  have hev_pre : Evolves prev { uf := fun _ ↦ ufM, rels := prev.rels } :=
    { size_le := fun _ ↦ by rw [hufM_sz, huf4_sz]
      equiv_mono := fun _ x y hxy ↦
        (ufUnionD_equiv (by rw [huf4_sz]; decide) (by rw [huf4_sz]; decide)).mpr (.inl hxy)
      rels_mono := fun r t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩ }
  let stMerged : FinRHLState sig :=
    ({ uf := fun _ ↦ ufM, rels := prev.rels } : FinRHLState sig).normalize
  have hwf_pre : ({ uf := fun _ ↦ ufM, rels := prev.rels } : FinRHLState sig).WellFormed := by
    rw [FinRHLState.wellFormed_iff]; intro r t ht i; rw [hufM_sz, ← huf4_sz]
    exact ((FinRHLState.wellFormed_iff _).mp hprev_wf) r t ht i
  have hm_can : stMerged.IsCanonical := FinRHLState.normalize_isCanonical hwf_pre
  have hev : Evolves prev stMerged := hev_pre.trans (Evolves.toNormalize _)
  let ρ : Fin 3 → ℕ := fun i ↦
    match i with | ⟨0, _⟩ => ufM.rootD 0 | ⟨1, _⟩ => ufM.rootD 1 | ⟨2, _⟩ => ufM.rootD 3
  have heq12 : ufM.rootD 1 = ufM.rootD 2 :=
    (ufUnionD_equiv (by rw [huf4_sz]; decide) (by rw [huf4_sz]; decide)).mpr
      (.inr (.inl ⟨Batteries.UnionFind.Equiv.rfl, Batteries.UnionFind.Equiv.rfl⟩))
  refine ⟨sig, seq, prev, stMerged, ρ, hprev_can, hm_can, hev, ?_,
    fun _ ↦ hufM_sz.trans huf4_sz.symm, rfl, ?_, ?_, ?_⟩
  · intro heq
    have hr1 := congrArg (fun f ↦ (f ()).rootD 1) heq
    have hr2 := congrArg (fun f ↦ (f ()).rootD 2) heq
    change ufM.rootD 1 = (prev.uf ()).rootD 1 at hr1
    change ufM.rootD 2 = (prev.uf ()).rootD 2 at hr2
    rw [heq12, hr2, huf4_root, huf4_root] at hr1; omega
  · intro hmem
    have hp := ((mem_findMatches_iff prev seq ρ).mp hmem).2
    have h0 := hp _ List.mem_cons_self
    have h1 := hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hprev_can] at h0 h1
    simp only [prev, Finset.mem_singleton] at h0 h1
    have hv1 : ρ ⟨1, by decide⟩ = 1 := by
      have := congrFun h0 ⟨1, by decide⟩
      rw [FinRHLState.normTuple_eval] at this; dsimp only [p2] at this; rwa [huf4_root] at this
    have hv2 : ρ ⟨1, by decide⟩ = 2 := by
      have := congrFun h1 ⟨0, by decide⟩
      rw [FinRHLState.normTuple_eval] at this; dsimp only [p2] at this; rwa [huf4_root] at this
    omega
  · rw [mem_findMatches_iff]
    refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
    · rcases v with ⟨k, hk⟩
      match k with
      | 0 => exact mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr (by rw [hufM_sz]; decide),
          Batteries.UnionFind.rootD_rootD⟩
      | 1 => exact mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr (by rw [hufM_sz]; decide),
          Batteries.UnionFind.rootD_rootD⟩
      | 2 => exact mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr (by rw [hufM_sz]; decide),
          Batteries.UnionFind.rootD_rootD⟩
    · simp only [seq, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hm_can]
        refine Finset.mem_image.mpr ⟨p2 0 1, Finset.mem_singleton_self _, ?_⟩
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact Batteries.UnionFind.rootD_rootD.symm
        | 1 => exact Batteries.UnionFind.rootD_rootD.symm
      · rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hm_can]
        refine Finset.mem_image.mpr ⟨p2 2 3, Finset.mem_singleton_self _, ?_⟩
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact heq12.symm.trans Batteries.UnionFind.rootD_rootD.symm
        | 1 => exact Batteries.UnionFind.rootD_rootD.symm
  · rw [mem_findSemiNaiveMatches_iff]
    rintro ⟨_, ⟨i, hi⟩⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      have h0 : seq.premise[(⟨0, hk⟩ : Fin seq.premise.length)] =
          RHLAtom.rel (sig := sig) (varSort := seq.premSort) ⟨0, by decide⟩
            (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) (fun _ ↦ rfl) := rfl
      rw [h0, matchesAtomNew_rel_iff] at hi
      exact Finset.notMem_empty _ hi
    | 1 =>
      have h1 : seq.premise[(⟨1, hk⟩ : Fin seq.premise.length)] =
          RHLAtom.rel (sig := sig) (varSort := seq.premSort) ⟨1, by decide⟩
            (fun i ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩) (fun _ ↦ rfl) := rfl
      rw [h1, matchesAtomNew_rel_iff] at hi
      exact Finset.notMem_empty _ hi

/-! ### Section 3.2: Symmetries (`main.tex:483-505`) -/

/-- A symmetry of a sequent `seq` (`main.tex:499-504`): a sort-preserving permutation of premise
variables together with a permutation of premise atoms that commutes with both full and delta
matching and preserves canonical conclusion extensions. -/
structure PremiseSymmetry {sig : RHLSignature.{0, 0}} (seq : RHLSequent sig) where
  /-- Permutation of premise variables. -/
  varPerm : Equiv.Perm (Fin seq.nPrem)
  /-- The variable permutation preserves variable sorts. -/
  sort_eq : ∀ v, seq.premSort (varPerm v) = seq.premSort v
  /-- Induced permutation of premise atom indices. -/
  atomPerm : Equiv.Perm (Fin seq.premise.length)
  /-- Full matching commutes with `(varPerm, atomPerm)`. -/
  matches_all_iff : ∀ (st : FinRHLState sig) (ρ : Fin seq.nPrem → ℕ) (i : Fin seq.premise.length),
    MatchesAtomNat st (ρ ∘ varPerm) seq.premise[i] ↔ MatchesAtomNat st ρ seq.premise[atomPerm i]
  /-- Delta matching commutes with `(varPerm, atomPerm)`. -/
  matches_new_iff : ∀ (sns : SemiNaiveState sig) (ρ : Fin seq.nPrem → ℕ)
      (i : Fin seq.premise.length),
    MatchesAtomNew sns (ρ ∘ varPerm) seq.premise[i] ↔ MatchesAtomNew sns ρ seq.premise[atomPerm i]
  /-- Canonical conclusion extension is invariant under `varPerm`. -/
  ext_iff : ∀ (st : FinRHLState sig) (ρ : Fin seq.nPrem → ℕ),
    HasCanonExtension st seq (ρ ∘ varPerm) ↔ HasCanonExtension st seq ρ

private theorem getElem_fin_congr {α : Type*} (l : List α) {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by
  subst h; rfl

private theorem list_getElem_fin_zero {α : Type*} (a b : α) (h : 0 < [a, b].length) :
    ([a, b])[(⟨0, h⟩ : Fin [a, b].length)] = a := rfl

private theorem list_getElem_fin_one {α : Type*} (a b : α) (h : 1 < [a, b].length) :
    ([a, b])[(⟨1, h⟩ : Fin [a, b].length)] = b := rfl

/-- Symmetry-reduced semi-naive completeness (`main.tex:499-503`): for a 2-atom premise admitting
a symmetry that swaps atom `0` and atom `1`, checking only the *single* loop where atom `0`
matches new data guarantees canonical extensions for *all* semi-naive matches (making the second
loop redundant). -/
theorem symmetry_reduced_semiNaive_complete {sig : RHLSignature.{0, 0}} {seq : RHLSequent sig}
    (hlen : seq.premise.length = 2) (sym : PremiseSymmetry seq)
    (hswap : sym.atomPerm ⟨0, by omega⟩ = ⟨1, by omega⟩)
    (sns : SemiNaiveState sig)
    (hloop0 : ∀ ρ ∈ findMatches sns.all seq,
      MatchesAtomNew sns ρ (seq.premise[0]'(by omega)) → HasCanonExtension sns.all seq ρ) :
    ∀ ρ ∈ findSemiNaiveMatches sns seq, HasCanonExtension sns.all seq ρ := by
  intro ρ hρ
  rw [mem_findSemiNaiveMatches_iff] at hρ
  obtain ⟨hmatch, ⟨i, hi⟩, hnew⟩ := hρ
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl
  · exact hloop0 ρ hmatch hnew
  · have hmatch' : (ρ ∘ sym.varPerm) ∈ findMatches sns.all seq := by
      have hm := (mem_findMatches_iff sns.all seq ρ).mp hmatch
      rw [mem_findMatches_iff]
      refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
      · have hv := hm.1 (sym.varPerm v)
        rwa [sym.sort_eq v] at hv
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        exact (sym.matches_all_iff sns.all ρ ⟨j, hj⟩).mpr (hm.2 _ (List.getElem_mem _))
    have hnew' : MatchesAtomNew sns (ρ ∘ sym.varPerm) (seq.premise[0]'(by omega)) := by
      have h := (sym.matches_new_iff sns ρ ⟨0, by omega⟩).mpr
      rw [getElem_fin_congr seq.premise hswap] at h
      exact h hnew
    exact (sym.ext_iff sns.all ρ).mp (hloop0 (ρ ∘ sym.varPerm) hmatch' hnew')

/-- Signature for a binary function graph `f : s × s × s` (`main.tex:486-503`). -/
abbrev binFuncSig : RHLSignature.{0, 0} where
  Sorts := Unit
  Rels := Unit
  arity _ := [(), (), ()]

/-- Binary functionality axiom `f(v₀, v₁, u) ∧ f(v₀, v₁, w) ⟹ u = w` (`main.tex:500`). -/
abbrev binFuncSequent : RHLSequent binFuncSig where
  nPrem := 4
  premSort _ := ()
  premise :=
    [.rel () (fun i ↦ match i with
        | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩)
      (fun _ ↦ rfl),
     .rel () (fun i ↦ match i with
        | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩)
      (fun _ ↦ rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨2, by decide⟩) (.inl ⟨3, by decide⟩) rfl]

/-- The symmetry swapping `u` and `w` in the binary functionality axiom `binFuncSequent`
(`main.tex:500-503`), eliminating the second semi-naive loop. -/
def binaryFunctionalitySymmetry : PremiseSymmetry binFuncSequent where
  varPerm := Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩
  sort_eq _ := rfl
  atomPerm := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
  matches_all_iff st ρ i := by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [getElem_fin_congr binFuncSequent.premise
        (Equiv.swap_apply_left (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [binFuncSequent]
      rw [list_getElem_fin_zero, list_getElem_fin_one, matchesAtomNat_rel_iff,
        matchesAtomNat_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩
      match m with | 0 => rfl | 1 => rfl | 2 => rfl
    | 1 =>
      rw [getElem_fin_congr binFuncSequent.premise
        (Equiv.swap_apply_right (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [binFuncSequent]
      rw [list_getElem_fin_one, list_getElem_fin_zero, matchesAtomNat_rel_iff,
        matchesAtomNat_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩
      match m with | 0 => rfl | 1 => rfl | 2 => rfl
  matches_new_iff sns ρ i := by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [getElem_fin_congr binFuncSequent.premise
        (Equiv.swap_apply_left (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [binFuncSequent]
      rw [list_getElem_fin_zero, list_getElem_fin_one, matchesAtomNew_rel_iff,
        matchesAtomNew_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩
      match m with | 0 => rfl | 1 => rfl | 2 => rfl
    | 1 =>
      rw [getElem_fin_congr binFuncSequent.premise
        (Equiv.swap_apply_right (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [binFuncSequent]
      rw [list_getElem_fin_one, list_getElem_fin_zero, matchesAtomNew_rel_iff,
        matchesAtomNew_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩
      match m with | 0 => rfl | 1 => rfl | 2 => rfl
  ext_iff st ρ := by
    simp only [hasCanonExtension_iff]
    constructor
    · rintro ⟨τ, hτ, h⟩
      refine ⟨τ, hτ, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      have h0 := (matchesAtomNat_eq_iff _ _ _ _ _).mp (h _ List.mem_cons_self)
      exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr h0.symm
    · rintro ⟨τ, hτ, h⟩
      refine ⟨τ, hτ, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      have h0 := (matchesAtomNat_eq_iff _ _ _ _ _).mp (h _ List.mem_cons_self)
      exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr h0.symm

/-- Single-loop semi-naive completeness for binary functionality (`main.tex:486-503`). -/
theorem binaryFunctionality_single_loop_complete (sns : SemiNaiveState binFuncSig)
    (hloop0 : ∀ ρ ∈ findMatches sns.all binFuncSequent,
      MatchesAtomNew sns ρ binFuncSequent.premise[0] →
        HasCanonExtension sns.all binFuncSequent ρ) :
    ∀ ρ ∈ findSemiNaiveMatches sns binFuncSequent, HasCanonExtension sns.all binFuncSequent ρ :=
  symmetry_reduced_semiNaive_complete rfl binaryFunctionalitySymmetry rfl sns hloop0

/-- Signature for a binary order relation `Le` (`main.tex:504, 511`). -/
abbrev leSig : RHLSignature.{0, 0} where
  Sorts := Unit
  Rels := Unit
  arity _ := [(), ()]

/-- Anti-symmetry axiom `Le(u, v) ∧ Le(v, u) ⟹ u = v` (`main.tex:504`). -/
abbrev antisymSequent : RHLSequent leSig where
  nPrem := 2
  premSort _ := ()
  premise :=
    [.rel () (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) (fun _ ↦ rfl),
     .rel () (fun i ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩) (fun _ ↦ rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨0, by decide⟩) (.inl ⟨1, by decide⟩) rfl]

/-- The symmetry swapping `u` and `v` in the anti-symmetry axiom (`main.tex:504`). -/
def antisymmetrySymmetry : PremiseSymmetry antisymSequent where
  varPerm := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
  sort_eq _ := rfl
  atomPerm := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
  matches_all_iff st ρ i := by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [getElem_fin_congr antisymSequent.premise
        (Equiv.swap_apply_left (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [antisymSequent]
      rw [list_getElem_fin_zero, list_getElem_fin_one, matchesAtomNat_rel_iff,
        matchesAtomNat_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩; match m with | 0 => rfl | 1 => rfl
    | 1 =>
      rw [getElem_fin_congr antisymSequent.premise
        (Equiv.swap_apply_right (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [antisymSequent]
      rw [list_getElem_fin_one, list_getElem_fin_zero, matchesAtomNat_rel_iff,
        matchesAtomNat_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩; match m with | 0 => rfl | 1 => rfl
  matches_new_iff sns ρ i := by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [getElem_fin_congr antisymSequent.premise
        (Equiv.swap_apply_left (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [antisymSequent]
      rw [list_getElem_fin_zero, list_getElem_fin_one, matchesAtomNew_rel_iff,
        matchesAtomNew_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩; match m with | 0 => rfl | 1 => rfl
    | 1 =>
      rw [getElem_fin_congr antisymSequent.premise
        (Equiv.swap_apply_right (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩)]
      dsimp only [antisymSequent]
      rw [list_getElem_fin_one, list_getElem_fin_zero, matchesAtomNew_rel_iff,
        matchesAtomNew_rel_iff]
      apply Eq.to_iff; congr 2; funext j; rcases j with ⟨m, hm⟩; match m with | 0 => rfl | 1 => rfl
  ext_iff st ρ := by
    simp only [hasCanonExtension_iff]
    constructor
    · rintro ⟨τ, hτ, h⟩
      refine ⟨τ, hτ, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      have h0 := (matchesAtomNat_eq_iff _ _ _ _ _).mp (h _ List.mem_cons_self)
      exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr h0.symm
    · rintro ⟨τ, hτ, h⟩
      refine ⟨τ, hτ, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      have h0 := (matchesAtomNat_eq_iff _ _ _ _ _).mp (h _ List.mem_cons_self)
      exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr h0.symm

/-- Single-loop semi-naive completeness for anti-symmetry (`main.tex:504`). -/
theorem antisymmetry_single_loop_complete (sns : SemiNaiveState leSig)
    (hloop0 : ∀ ρ ∈ findMatches sns.all antisymSequent,
      MatchesAtomNew sns ρ antisymSequent.premise[0] →
        HasCanonExtension sns.all antisymSequent ρ) :
    ∀ ρ ∈ findSemiNaiveMatches sns antisymSequent, HasCanonExtension sns.all antisymSequent ρ :=
  symmetry_reduced_semiNaive_complete rfl antisymmetrySymmetry rfl sns hloop0

/-! ### Section 3.3: Indices, occurrence lists & split conclusion phase (`main.tex:506-554`) -/

/-- Materialized single-projection hash-map index on a relation (`main.tex:509-522`): stores a
`Std.HashMap` mapping each value `v` of coordinate `coord` to the bucket of tuples whose
`coord`-th entry equals `v`. -/
structure SingleProjIndex (n : ℕ) where
  /-- Indexed coordinate. -/
  coord : Fin n
  /-- Materialized hash map from coordinate values to tuple buckets. -/
  buckets : Std.HashMap ℕ (Finset (Fin n → ℕ))

namespace SingleProjIndex

/-- Empty materialized index for coordinate `k`. -/
@[expose] def empty {n : ℕ} (k : Fin n) : SingleProjIndex n := ⟨k, ∅⟩

/-- Sublinear hash-map lookup of all indexed tuples with `t idx.coord = v`. -/
@[expose] def lookup {n : ℕ} (idx : SingleProjIndex n) (v : ℕ) : Finset (Fin n → ℕ) :=
  idx.buckets.getD v ∅

/-- Insert a tuple `t` into the materialized index (`main.tex:526`). -/
@[expose] def insert {n : ℕ} (idx : SingleProjIndex n) (t : Fin n → ℕ) : SingleProjIndex n :=
  ⟨idx.coord, idx.buckets.insert (t idx.coord) (Insert.insert t (idx.lookup (t idx.coord)))⟩

/-- Remove a tuple `t` from the materialized index (`main.tex:545`). -/
@[expose] def erase {n : ℕ} (idx : SingleProjIndex n) (t : Fin n → ℕ) : SingleProjIndex n :=
  ⟨idx.coord, idx.buckets.insert (t idx.coord) ((idx.lookup (t idx.coord)).erase t)⟩

/-- Construct a materialized index from a list of tuples (`main.tex:522`). -/
@[expose] def ofList {n : ℕ} (k : Fin n) (ts : List (Fin n → ℕ)) : SingleProjIndex n :=
  ts.foldl SingleProjIndex.insert (SingleProjIndex.empty k)

/-- Specification predicate: `idx` is a sound and complete materialized index on coordinate `k`
for relation `R` (`main.tex:509-513`). -/
def IsIndexFor {n : ℕ} (idx : SingleProjIndex n) (R : Finset (Fin n → ℕ))
    (k : Fin n) : Prop :=
  idx.coord = k ∧ ∀ v t, t ∈ idx.lookup v ↔ t ∈ R ∧ t k = v

/-- The empty index represents the empty relation. -/
theorem empty_isIndexFor {n : ℕ} (k : Fin n) : (empty k).IsIndexFor ∅ k :=
  ⟨rfl, fun v t ↦ by simp [lookup, empty]⟩

/-- Inserting `t` into an index for `R` yields an index for `insert t R` (`main.tex:526`). -/
theorem insert_isIndexFor {n : ℕ} {idx : SingleProjIndex n} {R : Finset (Fin n → ℕ)}
    {k : Fin n} (hidx : idx.IsIndexFor R k) (t : Fin n → ℕ) :
    (idx.insert t).IsIndexFor (Insert.insert t R) k := by
  rcases hidx with ⟨rfl, hmem⟩; dsimp only [lookup] at hmem; refine ⟨rfl, fun v t' ↦ ?_⟩
  simp only [lookup, insert, Std.HashMap.getD_insert]
  by_cases hv : t idx.coord = v
  · simp only [hv, beq_self_eq_true, ↓reduceIte, Finset.mem_insert]; rw [hmem]
    exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨.inl heq, heq ▸ hv⟩) (fun ⟨h1, h2⟩ ↦ ⟨.inr h1, h2⟩),
      fun ⟨h, h2⟩ ↦ h.elim .inl (fun h1 ↦ .inr ⟨h1, h2⟩)⟩
  · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]; rw [hmem]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨.inr h1, h2⟩,
      fun ⟨h, h2⟩ ↦ ⟨h.resolve_left (fun heq ↦ hv (heq ▸ h2)), h2⟩⟩

/-- Erasing `t` from an index for `R` yields an index for `R.erase t` (`main.tex:545`). -/
theorem erase_isIndexFor {n : ℕ} {idx : SingleProjIndex n} {R : Finset (Fin n → ℕ)}
    {k : Fin n} (hidx : idx.IsIndexFor R k) (t : Fin n → ℕ) :
    (idx.erase t).IsIndexFor (R.erase t) k := by
  rcases hidx with ⟨rfl, hmem⟩; dsimp only [lookup] at hmem; refine ⟨rfl, fun v t' ↦ ?_⟩
  simp only [lookup, erase, Std.HashMap.getD_insert]
  by_cases hv : t idx.coord = v
  · simp only [hv, beq_self_eq_true, ↓reduceIte, Finset.mem_erase]; rw [hmem]
    exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨⟨hne, h1⟩, h2⟩, fun ⟨⟨hne, h1⟩, h2⟩ ↦ ⟨hne, h1, h2⟩⟩
  · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase]; rw [hmem]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun heq ↦ hv (heq ▸ h2), h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Folding `insert` over a list `ts` builds a valid materialized index for `ts.toFinset`. -/
theorem ofList_isIndexFor {n : ℕ} (k : Fin n) (ts : List (Fin n → ℕ)) :
    (ofList k ts).IsIndexFor ts.toFinset k := by
  have hgen : ∀ (l : List (Fin n → ℕ)) (R : Finset (Fin n → ℕ)) (idx : SingleProjIndex n),
      idx.IsIndexFor R k → (l.foldl SingleProjIndex.insert idx).IsIndexFor (R ∪ l.toFinset) k := by
    intro l; induction l with
    | nil => intro R idx hidx; simpa using hidx
    | cons t rest ih =>
      intro R idx hidx; simp only [List.foldl_cons]
      have h := ih (Insert.insert t R) (idx.insert t) (insert_isIndexFor hidx t)
      have hset : Insert.insert t R ∪ rest.toFinset = R ∪ (t :: rest).toFinset := by
        ext x; simp
      rwa [hset] at h
  have h := hgen ts ∅ (empty k) (empty_isIndexFor k)
  rwa [Finset.empty_union] at h

end SingleProjIndex

/-- Materialized single-projection hash-map index built from relation `R` on coordinate `k`
(`main.tex:509-513, 521-522`). -/
noncomputable def singleProjIndex {n : ℕ} (R : Finset (Fin n → ℕ)) (k : Fin n) :
    SingleProjIndex n := SingleProjIndex.ofList k R.toList

/-- Correctness of `singleProjIndex`: `singleProjIndex R k` satisfies `IsIndexFor R k`. -/
theorem singleProjIndex_isIndexFor {n : ℕ} (R : Finset (Fin n → ℕ)) (k : Fin n) :
    (singleProjIndex R k).IsIndexFor R k := by
  simpa [singleProjIndex] using SingleProjIndex.ofList_isIndexFor k R.toList

/-- Soundness and completeness of materialized single-projection indexed lookup
(`main.tex:509-513`). -/
theorem mem_singleProjIndex_iff {n : ℕ} (R : Finset (Fin n → ℕ)) (k : Fin n) (v : ℕ)
    (t : Fin n → ℕ) : t ∈ (singleProjIndex R k).lookup v ↔ t ∈ R ∧ t k = v :=
  (singleProjIndex_isIndexFor R k).2 v t

/-- Indexed join for the transitivity premise `Le(u, v) ∧ Le(v, w)` (`main.tex:511-520`):
for each `(u, v) ∈ Le`, looks up all `(v, w)` in the materialized index `idx` at key `v`. -/
@[expose]
def transitivityIndexedJoin (Le : Finset (Fin 2 → ℕ)) (idx : SingleProjIndex 2) :
    Finset (ℕ × ℕ × ℕ) :=
  Le.biUnion fun t₁ ↦
    (idx.lookup (t₁ ⟨1, by decide⟩)).image fun t₂ ↦
      (t₁ ⟨0, by decide⟩, t₁ ⟨1, by decide⟩, t₂ ⟨1, by decide⟩)

/-- Nested-loop enumeration of `Le(u, v) ∧ Le(v, w)` (`main.tex:511-520`). -/
@[expose]
def transitivityNestedLoop (Le : Finset (Fin 2 → ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  Le.biUnion fun t₁ ↦
    (Le.filter fun t₂ ↦ t₂ ⟨0, by decide⟩ = t₁ ⟨1, by decide⟩).image fun t₂ ↦
      (t₁ ⟨0, by decide⟩, t₁ ⟨1, by decide⟩, t₂ ⟨1, by decide⟩)

/-- Indexed join for transitivity using any valid materialized index `idx` (whether incrementally
maintained or freshly rebuilt) enumerates the exact same set of matches `(u, v, w)` as the nested
loop (`main.tex:511-520`). -/
theorem transitivity_indexedJoin_eq_nestedLoop (Le : Finset (Fin 2 → ℕ))
    (idx : SingleProjIndex 2) (hidx : idx.IsIndexFor Le ⟨0, by decide⟩) :
    transitivityIndexedJoin Le idx = transitivityNestedLoop Le := by
  ext ⟨u, v, w⟩
  simp only [transitivityIndexedJoin, transitivityNestedLoop, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_filter, hidx.2]

/-- Occurrence-list invariant (`main.tex:537-545`): for every relation `r`, every stored tuple
`t ∈ st.rels r`, and every coordinate `i`, the tagged tuple `⟨r, t⟩` appears in the occurrence
list of element `t i` of sort `(sig.arity r)[i]`. -/
def OccurrenceListInv {sig : RHLSignature.{0, 0}} (st : FinRHLState sig)
    (occ : (s : sig.Sorts) → ℕ → Finset (Σ r : sig.Rels, Fin (sig.arity r).length → ℕ)) : Prop :=
  ∀ (r : sig.Rels), ∀ t ∈ st.rels r, ∀ i : Fin (sig.arity r).length,
    ⟨r, t⟩ ∈ occ (sig.arity r)[i] (t i)

/-- Occurrence-list incremental normalization (`main.tex:535-545`): given a set `touched` of
tagged tuples collected from the occurrence lists of elements that ceased to be canonical under
`uf'`, removes only tuples in `touched` from each relation and reinserts their `uf'`-normalized
versions. -/
@[expose]
def occurrenceListNormalize {sig : RHLSignature.{0, 0}}
    (st : FinRHLState sig) [DecidableEq sig.Rels] (uf' : sig.Sorts → Batteries.UnionFind)
    (touched : Finset (Σ r : sig.Rels, Fin (sig.arity r).length → ℕ)) : FinRHLState sig where
  uf := uf'
  rels r :=
    let affected :=
      (st.rels r).filter (fun t ↦ (⟨r, t⟩ : Σ r, Fin (sig.arity r).length → ℕ) ∈ touched)
    (st.rels r \ affected) ∪ affected.image (FinRHLState.normTuple uf' r)

private theorem occurrenceList_normalize_aux {sig : RHLSignature.{0, 0}}
    (st : FinRHLState sig) [DecidableEq sig.Rels] (uf' : sig.Sorts → Batteries.UnionFind)
    (touched : Finset (Σ r : sig.Rels, Fin (sig.arity r).length → ℕ))
    (hdemoted : ∀ r, ∀ t₀ ∈ st.rels r, ∀ i : Fin (sig.arity r).length,
      (uf' (sig.arity r)[i]).rootD (t₀ i) ≠ t₀ i →
        (⟨r, t₀⟩ : Σ r, Fin (sig.arity r).length → ℕ) ∈ touched) :
    ∀ r, (occurrenceListNormalize st uf' touched).rels r =
      ({ st with uf := uf' } : FinRHLState sig).normalize.rels r := by
  intro r; ext t; rw [FinRHLState.normalize_rels]
  simp only [occurrenceListNormalize, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨ht_mem, ht_not⟩ | ⟨t₀, ⟨ht₀_mem, _⟩, rfl⟩)
    · exact ⟨t, ht_mem, funext fun i ↦ by
        by_contra hne; exact ht_not ⟨ht_mem, hdemoted r t ht_mem i hne⟩⟩
    · exact ⟨t₀, ht₀_mem, rfl⟩
  · rintro ⟨t₀, ht₀_mem, rfl⟩
    by_cases hchg : ∃ i, (uf' (sig.arity r)[i]).rootD (t₀ i) ≠ t₀ i
    · obtain ⟨i, hi⟩ := hchg; exact .inr ⟨t₀, ⟨ht₀_mem, hdemoted r t₀ ht₀_mem i hi⟩, rfl⟩
    · push Not at hchg
      have hfixed : FinRHLState.normTuple uf' r t₀ = t₀ := funext hchg
      rw [hfixed]
      by_cases htouch : (⟨r, t₀⟩ : Σ r, Fin (sig.arity r).length → ℕ) ∈ touched
      · exact .inr ⟨t₀, ⟨ht₀_mem, htouch⟩, hfixed⟩
      · exact .inl ⟨ht₀_mem, fun h ↦ htouch h.2⟩

/-- Exactness of occurrence-list incremental normalization (`main.tex:535-545`): if `st` is
canonical, `occ` satisfies `OccurrenceListInv st occ`, and `touched` contains the occurrence list
of every element that ceased to be canonical under `uf'` (i.e., `uf' s |>.rootD x ≠ x`), then
`occurrenceListNormalize` produces the *exact same* relations as full normalization. -/
theorem occurrenceList_normalize_eq_full_normalize {sig : RHLSignature.{0, 0}}
    (st : FinRHLState sig) [DecidableEq sig.Rels] (uf' : sig.Sorts → Batteries.UnionFind)
    (occ : (s : sig.Sorts) → ℕ → Finset (Σ r : sig.Rels, Fin (sig.arity r).length → ℕ))
    (hocc : OccurrenceListInv st occ)
    (touched : Finset (Σ r : sig.Rels, Fin (sig.arity r).length → ℕ))
    (hdemoted : ∀ s x, (uf' s).rootD x ≠ x → occ s x ⊆ touched) :
    ∀ r, (occurrenceListNormalize st uf' touched).rels r =
      ({ st with uf := uf' } : FinRHLState sig).normalize.rels r :=
  occurrenceList_normalize_aux st uf' touched fun r t₀ ht₀ i hne ↦
    hdemoted (sig.arity r)[i] (t₀ i) hne (hocc r t₀ ht₀ i)

/-- Merge two distinct canonical roots `kept` and `demoted` of a `Batteries.UnionFind`,
keeping `kept` as the canonical root of the merged class (`main.tex:547-549`). -/
def ufLinkKeep (uf : Batteries.UnionFind) (kept demoted : ℕ)
    (hk : kept < uf.size) (hd : demoted < uf.size)
    (hrk : uf.parent kept = kept) (hrd : uf.parent demoted = demoted)
    (hne : kept ≠ demoted) : Batteries.UnionFind where
  arr :=
    let rk := max (uf.rank kept) (uf.rank demoted + 1)
    (uf.arr.set kept ⟨kept, rk⟩ hk).set demoted ⟨kept, uf.rank demoted⟩ (by simp [hd])
  parentD_lt {i} hi := by
    dsimp only; have hsz2 : i < uf.arr.size := by simpa [Array.size_set] using hi
    rw [Batteries.UnionFind.parentD_set, Batteries.UnionFind.parentD_set]
    simp only [Array.size_set]; split_ifs <;> [exact hk; exact hk; exact uf.parentD_lt hsz2]
  rankD_lt {i} hne_p := by
    dsimp only at hne_p ⊢
    rw [Batteries.UnionFind.parentD_set, Batteries.UnionFind.parentD_set] at hne_p ⊢
    rw [Batteries.UnionFind.rankD_set, Batteries.UnionFind.rankD_set]
    by_cases hid : demoted = i
    · subst hid
      simp only [↓reduceIte, Batteries.UnionFind.rankD_set]
      rw [ite_eq_right (fun h ↦ False.elim (hne h.symm))]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · simp only [hid, ↓reduceIte] at hne_p ⊢
      by_cases hik : kept = i
      · subst hik; simp at hne_p
      · simp only [hik, ↓reduceIte] at hne_p ⊢
        have hlt := uf.rank_lt hne_p
        rw [Batteries.UnionFind.rankD_set, Batteries.UnionFind.rankD_set]
        split_ifs with h1 h2
        · subst h1; exact hlt
        · subst h2; exact Nat.lt_of_lt_of_le hlt (Nat.le_max_left (uf.rank (uf.parent i)) _)
        · exact hlt

private theorem ufLinkKeep_parent (uf : Batteries.UnionFind) (kept demoted : ℕ)
    (hk : kept < uf.size) (hd : demoted < uf.size)
    (hrk : uf.parent kept = kept) (hrd : uf.parent demoted = demoted)
    (hne : kept ≠ demoted) (i : ℕ) :
    (ufLinkKeep uf kept demoted hk hd hrk hrd hne).parent i =
      if demoted = i then kept else if kept = i then kept else uf.parent i := by
  dsimp only [ufLinkKeep, Batteries.UnionFind.parent]
  rw [Batteries.UnionFind.parentD_set, Batteries.UnionFind.parentD_set]

/-- Linking `demoted` under `kept` maps `demoted`'s equivalence class to `kept` and leaves all
other canonical roots unchanged (`main.tex:547-549`). -/
theorem ufLinkKeep_rootD (uf : Batteries.UnionFind) (kept demoted : ℕ)
    (hk : kept < uf.size) (hd : demoted < uf.size)
    (hrk : uf.parent kept = kept) (hrd : uf.parent demoted = demoted)
    (hne : kept ≠ demoted) (z : ℕ) :
    (ufLinkKeep uf kept demoted hk hd hrk hrd hne).rootD z =
      if uf.rootD z = demoted then kept else uf.rootD z := by
  set uf' := ufLinkKeep uf kept demoted hk hd hrk hrd hne
  have hrk' : uf'.rootD kept = kept := by
    rw [Batteries.UnionFind.rootD_eq_self, ufLinkKeep_parent]; simp [hne.symm]
  have hrd' : uf'.rootD demoted = kept := by
    have hp : uf'.parent demoted = kept := by rw [ufLinkKeep_parent]; simp
    rw [← Batteries.UnionFind.rootD_parent, hp, hrk']
  have hind : ∀ n z, uf.rankMax - uf.rank z ≤ n →
      uf'.rootD z = if uf.rootD z = demoted then kept else uf.rootD z := by
    intro n; induction n with
    | zero => intro z hz; have := uf.lt_rankMax z; omega
    | succ n ih =>
      intro z hz
      by_cases hpz : uf.parent z = z
      · rw [Batteries.UnionFind.rootD_eq_self.mpr hpz]
        by_cases hzd : z = demoted
        · subst hzd; simpa using hrd'
        · by_cases hzk : z = kept
          · subst hzk; simpa [hne] using hrk'
          · have hpz' : uf'.parent z = z := by
              rw [ufLinkKeep_parent]; simp [Ne.symm hzd, Ne.symm hzk, hpz]
            rw [Batteries.UnionFind.rootD_eq_self.mpr hpz']; simp [hzd]
      · have hpz' : uf'.parent z = uf.parent z := by
          rw [ufLinkKeep_parent]
          simp [show demoted ≠ z from fun h ↦ hpz (h ▸ hrd),
            show kept ≠ z from fun h ↦ hpz (h ▸ hrk)]
        have hlt₁ := uf.rank_lt hpz; have hlt₂ := uf.lt_rankMax (uf.parent z)
        have hrec := ih (uf.parent z) (by omega)
        rw [← Batteries.UnionFind.rootD_parent (self := uf') z, hpz', hrec,
          Batteries.UnionFind.rootD_parent]
  exact hind (uf.rankMax - uf.rank z) z (Nat.le_refl _)

/-- Union-find family obtained from `st.uf` by merging distinct canonical roots `kept` and
`demoted` of sort `s` while keeping `kept` canonical (`main.tex:547-549`). -/
def mergeRootsUF {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    (st : FinRHLState sig) (s : sig.Sorts) (kept demoted : ℕ)
    (hk : kept < (st.uf s).size) (hd : demoted < (st.uf s).size)
    (hrk : (st.uf s).parent kept = kept) (hrd : (st.uf s).parent demoted = demoted)
    (hne : kept ≠ demoted) : sig.Sorts → Batteries.UnionFind :=
  let ufNew := ufLinkKeep (st.uf s) kept demoted hk hd hrk hrd hne
  fun s' ↦ if s' = s then ufNew else st.uf s'

/-- Work-minimizing canonical representative choice (`main.tex:547-549`): when merging distinct
canonical classes `rx` and `ry` of sort `s` in a canonical state `st` equipped with occurrence
lists `occ`, keeping the representative `kept` with the longer occurrence list unifies `rx` and `ry`
under `kept`, and passing only the demoted representative's occurrence list `occ s demoted` to
`occurrenceListNormalize` produces the exact same relations as full normalization while minimizing
the number of tuples touched (`(occ s demoted).card ≤ (occ s rx).card` and `≤ (occ s ry).card`). -/
theorem occurrenceList_longer_kept_minimizes_work {sig : RHLSignature.{0, 0}}
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (st : FinRHLState sig) (hcan : st.IsCanonical)
    (occ : (s : sig.Sorts) → ℕ → Finset (Σ r : sig.Rels, Fin (sig.arity r).length → ℕ))
    (hocc : OccurrenceListInv st occ) (s : sig.Sorts) (rx ry : ℕ)
    (hrx_lt : rx < (st.uf s).size) (hry_lt : ry < (st.uf s).size)
    (hrx_root : (st.uf s).parent rx = rx) (hry_root : (st.uf s).parent ry = ry)
    (hne : rx ≠ ry) :
    let kept := if (occ s rx).card ≥ (occ s ry).card then rx else ry
    let demoted := if (occ s rx).card ≥ (occ s ry).card then ry else rx
    let uf' := mergeRootsUF st s kept demoted
      (by dsimp only [kept]; split_ifs <;> assumption)
      (by dsimp only [demoted]; split_ifs <;> assumption)
      (by dsimp only [kept]; split_ifs <;> assumption)
      (by dsimp only [demoted]; split_ifs <;> assumption)
      (by dsimp only [kept, demoted]; split_ifs <;> [exact hne; exact hne.symm])
    (uf' s).rootD rx = kept ∧ (uf' s).rootD ry = kept ∧
    (∀ r, (occurrenceListNormalize st uf' (occ s demoted)).rels r =
      ({ st with uf := uf' } : FinRHLState sig).normalize.rels r) ∧
    (occ s demoted).card ≤ (occ s rx).card ∧
    (occ s demoted).card ≤ (occ s ry).card := by
  intro kept demoted uf'
  have hrx' : (st.uf s).rootD rx = rx := Batteries.UnionFind.rootD_eq_self.mpr hrx_root
  have hry' : (st.uf s).rootD ry = ry := Batteries.UnionFind.rootD_eq_self.mpr hry_root
  refine ⟨?_, ?_,
    occurrenceList_normalize_aux st uf' (occ s demoted) (fun r t₀ ht₀ i hchg ↦ ?_), ?_⟩
  · dsimp only [uf', mergeRootsUF]; simp only [↓reduceIte, ufLinkKeep_rootD, hrx']
    by_cases hc : (occ s rx).card ≥ (occ s ry).card <;> simp [kept, demoted, hc, hne]
  · dsimp only [uf', mergeRootsUF]; simp only [↓reduceIte, ufLinkKeep_rootD, hry']
    by_cases hc : (occ s rx).card ≥ (occ s ry).card <;> simp [kept, demoted, hc, hne.symm]
  · have hcan_i : (st.uf (sig.arity r)[i]).rootD (t₀ i) = t₀ i :=
      (FinRHLState.isCanonical_iff st).mp hcan |>.2 r t₀ ht₀ i
    by_cases hs : (sig.arity r)[i] = s
    · dsimp only [uf', mergeRootsUF] at hchg
      have hcan_s : (st.uf s).rootD (t₀ i) = t₀ i := by rw [← hs]; exact hcan_i
      simp only [hs, ↓reduceIte] at hchg; rw [ufLinkKeep_rootD, hcan_s] at hchg
      have hti : t₀ i = demoted := by by_contra hne_d; simp [hne_d] at hchg
      simpa [hs, hti] using hocc r t₀ ht₀ i
    · simp only [uf', mergeRootsUF, hs, ↓reduceIte] at hchg; exact False.elim (hchg hcan_i)
  · dsimp only [demoted]; split_ifs with h
    · exact ⟨h, Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, Nat.le_of_not_ge h⟩

/-- Split conclusion application (`main.tex:551-553`): first apply all equality atoms, then
normalize existing relations, then insert already-normalized tuples for all relation atoms. -/
@[expose]
def splitConclusionStep {sig : RHLSignature.{0, 0}} {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (assign : α → ℕ)
    (atoms : List (RHLAtom sig varSort)) : FinRHLState sig :=
  let stEq := applyConclusionAtoms st assign (atoms.filter RHLAtom.isEq)
  let stNorm := stEq.normalize
  let relAtoms := atoms.filter (fun a ↦ !a.isEq)
  relAtoms.foldl (fun acc a ↦
    match a with
    | .rel r args _ =>
        { acc with rels := fun r' ↦
            if h : r' = r then
              let t := FinRHLState.normTuple acc.uf r'
                (fun i ↦ assign (args (Fin.cast (by subst h; rfl) i)))
              insert t (acc.rels r')
            else acc.rels r' }
    | .eq _ _ _ => acc
    | .sort _ => acc) stNorm

private theorem applyConclusionAtoms_uf_eq_filter {sig : RHLSignature.{0, 0}}
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (assign : α → ℕ) (atoms : List (RHLAtom sig varSort)) :
    (applyConclusionAtoms st assign atoms).uf =
      (applyConclusionAtoms st assign (atoms.filter RHLAtom.isEq)).uf := by
  induction atoms generalizing st with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | eq u v heq =>
      simp only [List.filter_cons, RHLAtom.isEq_eq, ↓reduceIte]
      rw [applyConclusionAtoms_cons, applyConclusionAtoms_cons]
      exact ih (applyConclusionAtom st assign (.eq u v heq))
    | rel r args hargs =>
      simp only [List.filter_cons, RHLAtom.isEq_rel, Bool.false_eq_true, ↓reduceIte]
      rw [applyConclusionAtoms_cons]
      have huf_eq : (applyConclusionAtom st assign (.rel r args hargs)).uf = st.uf := rfl
      have hgen : ∀ (st₁ st₂ : FinRHLState sig), st₁.uf = st₂.uf →
          ∀ (l : List (RHLAtom sig varSort)),
            (applyConclusionAtoms st₁ assign l).uf = (applyConclusionAtoms st₂ assign l).uf := by
        intro st₁ st₂ huf l
        induction l generalizing st₁ st₂ with
        | nil => exact huf
        | cons b bs ihb =>
          rw [applyConclusionAtoms_cons, applyConclusionAtoms_cons]
          apply ihb
          cases b with
          | rel _ _ _ => exact huf
          | sort _ => exact huf
          | eq u v _ =>
            rw [applyConclusionAtom_eq, applyConclusionAtom_eq]
            dsimp only
            funext s; split_ifs <;> rw [huf]
      exact (ih _).trans (hgen _ _ huf_eq _)
    | sort v =>
      simp only [List.filter_cons, RHLAtom.isEq_sort, Bool.false_eq_true, ↓reduceIte]
      rw [applyConclusionAtoms_cons, applyConclusionAtom_sort]
      exact ih st

private theorem applyConclusionAtoms_rels_eq_filter {sig : RHLSignature.{0, 0}}
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (assign : α → ℕ) (atoms : List (RHLAtom sig varSort)) :
    (applyConclusionAtoms st assign atoms).rels =
      (applyConclusionAtoms st assign (atoms.filter (fun a ↦ !a.isEq))).rels := by
  induction atoms generalizing st with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | rel r args hargs =>
      simp only [List.filter_cons, RHLAtom.isEq_rel, Bool.not_false, ↓reduceIte]
      rw [applyConclusionAtoms_cons, applyConclusionAtoms_cons]
      exact ih _
    | sort v =>
      simp only [List.filter_cons, RHLAtom.isEq_sort, Bool.not_false, ↓reduceIte]
      rw [applyConclusionAtoms_cons, applyConclusionAtoms_cons, applyConclusionAtom_sort]
      exact ih st
    | eq u v heq =>
      simp only [List.filter_cons, RHLAtom.isEq_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [applyConclusionAtoms_cons]
      have hgen : ∀ (st₁ st₂ : FinRHLState sig), st₁.rels = st₂.rels →
          ∀ (l : List (RHLAtom sig varSort)),
            (applyConclusionAtoms st₁ assign l).rels =
              (applyConclusionAtoms st₂ assign l).rels := by
        intro st₁ st₂ hrels l
        induction l generalizing st₁ st₂ with
        | nil => exact hrels
        | cons b bs ihb =>
          rw [applyConclusionAtoms_cons, applyConclusionAtoms_cons]
          apply ihb
          cases b with
          | eq _ _ _ => exact hrels
          | sort _ => exact hrels
          | rel r args _ =>
            rw [applyConclusionAtom_rel, applyConclusionAtom_rel]
            dsimp only
            funext r'; split_ifs <;> rw [hrels]
      exact (ih _).trans (hgen (applyConclusionAtom st assign (.eq u v heq)) st rfl _)

private theorem applyConclusionAtoms_eq_rels_unchanged {sig : RHLSignature.{0, 0}}
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] {α : Type*} {varSort : α → sig.Sorts}
    (st : FinRHLState sig) (assign : α → ℕ) (atoms : List (RHLAtom sig varSort)) :
    (applyConclusionAtoms st assign (atoms.filter RHLAtom.isEq)).rels = st.rels := by
  induction atoms generalizing st with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | eq u v heq =>
      simp only [List.filter_cons, RHLAtom.isEq_eq, ↓reduceIte]
      rw [applyConclusionAtoms_cons]
      exact (ih _).trans rfl
    | rel _ _ _ =>
      simp only [List.filter_cons, RHLAtom.isEq_rel, Bool.false_eq_true, ↓reduceIte]
      exact ih st
    | sort _ =>
      simp only [List.filter_cons, RHLAtom.isEq_sort, Bool.false_eq_true, ↓reduceIte]
      exact ih st

/-- Equivalence and canonicality of the split conclusion phase (`main.tex:551-553`):
applying equalities, then normalizing, then inserting normalized relation tuples produces the
exact same canonical state as applying all conclusion atoms and normalizing afterward, without
requiring normalization of the newly inserted tuples. -/
theorem splitConclusion_phase_equiv {sig : RHLSignature.{0, 0}}
    {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (hwf : st.WellFormed) (assign : α → ℕ)
    (hassign : ∀ x, assign x < (st.uf (varSort x)).size)
    (atoms : List (RHLAtom sig varSort)) :
    splitConclusionStep st assign atoms = (applyConclusionAtoms st assign atoms).normalize ∧
    (splitConclusionStep st assign atoms).IsCanonical := by
  set ufF := (applyConclusionAtoms st assign (atoms.filter RHLAtom.isEq)).uf
  have huf_eq : (applyConclusionAtoms st assign atoms).uf = ufF :=
    applyConclusionAtoms_uf_eq_filter st assign atoms
  have hrel_step : ∀ (l : List (RHLAtom sig varSort)) (acc₁ acc₂ : FinRHLState sig),
      acc₁.uf = ufF →
      (∀ r, acc₁.rels r = (acc₂.rels r).image (FinRHLState.normTuple ufF r)) →
      let res₁ := l.foldl (fun acc a ↦
        match a with
        | .rel r args _ =>
            { acc with rels := fun r' ↦
                if h : r' = r then
                  let t := FinRHLState.normTuple acc.uf r'
                    (fun i ↦ assign (args (Fin.cast (by subst h; rfl) i)))
                  insert t (acc.rels r')
                else acc.rels r' }
        | .eq _ _ _ => acc
        | .sort _ => acc) acc₁
      let res₂ := applyConclusionAtoms acc₂ assign l
      res₁.uf = ufF ∧
      (∀ r, res₁.rels r = (res₂.rels r).image (FinRHLState.normTuple ufF r)) := by
    intro l
    induction l with
    | nil => intro acc₁ acc₂ huf hr; exact ⟨huf, hr⟩
    | cons a rest ih =>
      intro acc₁ acc₂ huf hr
      simp only [List.foldl_cons]
      rw [applyConclusionAtoms_cons]
      cases a with
      | sort _ => rw [applyConclusionAtom_sort]; exact ih acc₁ acc₂ huf hr
      | eq _ _ _ => exact ih acc₁ _ huf hr
      | rel r args hargs =>
        apply ih
        · exact huf
        · intro r'
          rw [applyConclusionAtom_rel]
          by_cases h : r' = r
          · subst h
            simp only [↓reduceDIte, Finset.image_insert, huf, hr]
          · simp only [h, ↓reduceDIte, hr]
  have hbase_rels : ∀ r,
      (applyConclusionAtoms st assign (atoms.filter RHLAtom.isEq)).normalize.rels r =
      (st.rels r).image (FinRHLState.normTuple ufF r) := fun r ↦ by
    rw [FinRHLState.normalize_rels, applyConclusionAtoms_eq_rels_unchanged]
  have hmain := hrel_step (atoms.filter (fun a ↦ !a.isEq))
    (applyConclusionAtoms st assign (atoms.filter RHLAtom.isEq)).normalize st rfl hbase_rels
  have heq : splitConclusionStep st assign atoms =
    (applyConclusionAtoms st assign atoms).normalize := by
    have huf_n : (splitConclusionStep st assign atoms).uf =
        (applyConclusionAtoms st assign atoms).normalize.uf := by
      rw [FinRHLState.normalize_uf]
      exact hmain.1.trans huf_eq.symm
    have hrels_n : (splitConclusionStep st assign atoms).rels =
        (applyConclusionAtoms st assign atoms).normalize.rels := by
      funext r
      dsimp only [splitConclusionStep]
      rw [FinRHLState.normalize_rels, hmain.2 r,
        ← applyConclusionAtoms_rels_eq_filter st assign atoms, huf_eq]
    cases h1 : splitConclusionStep st assign atoms
    cases h2 : (applyConclusionAtoms st assign atoms).normalize
    rw [h1, h2] at huf_n hrels_n
    cases huf_n; cases hrels_n; rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  exact FinRHLState.normalize_isCanonical (applyConclusionAtoms_spec st hwf assign hassign atoms).1

/-! ### Section 3.4: Functional projections (`main.tex:555-570`) -/

/-- A subset `I` of projections of relation `r` is *functional* in structure `M`
(`main.tex:557-558`) if whenever two tuples in `M.interp r` agree on all complementary coordinates
`j ∉ I`, they also agree on all coordinates `i ∈ I`. -/
def IsFunctionalProjection {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig)
    (r : sig.Rels) (I : Finset (Fin (sig.arity r).length)) : Prop :=
  ∀ t₁ t₂ : Tuple sig M.carrier r,
    t₁ ∈ M.interp r → t₂ ∈ M.interp r →
    (∀ j, j ∉ I → t₁ j = t₂ j) →
    ∀ i ∈ I, t₁ i = t₂ i

/-- Characterization of `IsFunctionalProjection`. -/
theorem isFunctionalProjection_iff {sig : RHLSignature.{u, v}} (M : RHLStructure.{u, v, w} sig)
    (r : sig.Rels) (I : Finset (Fin (sig.arity r).length)) :
    IsFunctionalProjection M r I ↔
      ∀ t₁ t₂ : Tuple sig M.carrier r,
        t₁ ∈ M.interp r → t₂ ∈ M.interp r →
        (∀ j, j ∉ I → t₁ j = t₂ j) →
        ∀ i ∈ I, t₁ i = t₂ i := by rfl

/-- Functionality example (`main.tex:559`): in any structure satisfying the PHL functionality axiom
for an `n`-ary function `f`, the last projection `{Fin.last n}` of the graph relation of `f` is
functional. -/
theorem functionality_isFunctionalProjection {psig : PHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} psig.toRHLSignature) (f : psig.Funcs)
    (hfunc : SatisfiesSequent M (functionalitySequent psig f)) :
    IsFunctionalProjection M (.inr f)
      {⟨(psig.funcDom f).length, by simp⟩} := by
  rw [isFunctionalProjection_iff]
  intro t₁ t₂ ht₁ ht₂ hagree i hi
  rw [Finset.mem_singleton] at hi
  subst hi
  have hfun := (satisfies_functionalitySequent_iff M f).mp hfunc t₁ t₂ ht₁ ht₂
    (fun j ↦ hagree ⟨j.1, by simp; omega⟩ (by
      rw [Finset.mem_singleton]
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega))
  exact hfun

/-- Injectivity example (`main.tex:560`): if an `(n + 1)`-ary graph relation `r` represents an
injective function (unique arguments for each output), then the complementary set of the first `n`
projections is functionally determined by the last projection. -/
theorem injectivity_isFunctionalProjection {sig : RHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig) (r : sig.Rels) (n : ℕ)
    (hlen : (sig.arity r).length = n + 1)
    (hinj : ∀ t₁ t₂ : Tuple sig M.carrier r,
      t₁ ∈ M.interp r → t₂ ∈ M.interp r →
      t₁ ⟨n, by omega⟩ = t₂ ⟨n, by omega⟩ →
      ∀ i : Fin (sig.arity r).length, i.1 < n → t₁ i = t₂ i) :
    IsFunctionalProjection M r (Finset.univ.filter fun i : Fin (sig.arity r).length ↦ i.1 < n) := by
  rw [isFunctionalProjection_iff]
  intro t₁ t₂ ht₁ ht₂ hagree i hi
  rw [Finset.mem_filter] at hi
  have hlast_not : (⟨n, by omega⟩ : Fin (sig.arity r).length) ∉
      Finset.univ.filter (fun j : Fin (sig.arity r).length ↦ j.1 < n) := by
    simp
  exact hinj t₁ t₂ ht₁ ht₂ (hagree ⟨n, by omega⟩ hlast_not) i hi.2

/-- At-most-one-tuple functional index (`main.tex:564-567`, signature table): maps each key `k` to
at most one stored output value `table k : Option V` and records equality constraints `eqs`
whenever a second colliding value is inserted for an existing key. -/
structure FunctionalIndex (K V : Type*) where
  /-- Functional table storing at most one value per key. -/
  table : K → Option V
  /-- Emitted equality constraints `(v_new, v_existing)` on key collisions. -/
  eqs : List (V × V)

/-- Empty functional index. -/
@[expose]
def FunctionalIndex.empty {K V : Type*} : FunctionalIndex K V where
  table _ := none
  eqs := []

/-- Insert `(k, v)` into a functional index (`main.tex:565-567`): if key `k` is absent, bind
`k ↦ some v`; if key `k` already maps to `some v₀`, keep `v₀` and emit the equality `(v, v₀)`. -/
@[expose]
def FunctionalIndex.insert {K V : Type*} [DecidableEq K] (idx : FunctionalIndex K V) (k : K)
    (v : V) : FunctionalIndex K V :=
  match idx.table k with
  | none => { table := fun k' ↦ if k' = k then some v else idx.table k', eqs := idx.eqs }
  | some v₀ => { table := idx.table, eqs := (v, v₀) :: idx.eqs }

/-- Build a functional index by inserting a list of `(key, val)` pairs sequentially. -/
@[expose]
def FunctionalIndex.ofList {K V : Type*} [DecidableEq K] (pairs : List (K × V)) :
    FunctionalIndex K V :=
  pairs.foldl (fun idx kv ↦ idx.insert kv.1 kv.2) FunctionalIndex.empty

/-- Equivalence between `FunctionalIndex` collision-time equalities and full-relation
functionality closure (`main.tex:562-569`):
1. Every `(k, v) ∈ pairs` has a unique representative `v₀` stored in `idx.table k = some v₀`,
   with `v` equivalent to `v₀` under the emitted collision equalities `idx.eqs`.
2. The equivalence relation generated by the collision equalities `idx.eqs` coincides identically
   with the equivalence relation generated by all pairwise functionality collisions
   `{(v₁, v₂) | ∃ k, (k, v₁) ∈ pairs ∧ (k, v₂) ∈ pairs}`. -/
theorem functionalIndex_equiv_fullRelation {K V : Type*} [DecidableEq K] (pairs : List (K × V)) :
    let idx := FunctionalIndex.ofList pairs
    (∀ k v, (k, v) ∈ pairs →
      ∃ v₀, idx.table k = some v₀ ∧
        Relation.EqvGen (fun x y ↦ (x, y) ∈ idx.eqs) v v₀) ∧
    (∀ x y : V,
      Relation.EqvGen (fun a b ↦ (a, b) ∈ idx.eqs) x y ↔
      Relation.EqvGen (fun a b ↦ ∃ k, (k, a) ∈ pairs ∧ (k, b) ∈ pairs) x y) := by
  have hinv : ∀ (ps : List (K × V)) (acc : FunctionalIndex K V) (seen : List (K × V)),
      (∀ k v₀, acc.table k = some v₀ → (k, v₀) ∈ seen) →
      (∀ k v, (k, v) ∈ seen →
        ∃ v₀, acc.table k = some v₀ ∧
          Relation.EqvGen (fun a b ↦ (a, b) ∈ acc.eqs) v v₀) →
      (∀ p ∈ acc.eqs, ∃ k, (k, p.1) ∈ seen ∧ (k, p.2) ∈ seen) →
      let res := ps.foldl (fun idx kv ↦ idx.insert kv.1 kv.2) acc
      (∀ k v₀, res.table k = some v₀ → (k, v₀) ∈ ps ++ seen) ∧
      (∀ k v, (k, v) ∈ ps ++ seen →
        ∃ v₀, res.table k = some v₀ ∧
          Relation.EqvGen (fun a b ↦ (a, b) ∈ res.eqs) v v₀) ∧
      (∀ p ∈ res.eqs, ∃ k, (k, p.1) ∈ ps ++ seen ∧ (k, p.2) ∈ ps ++ seen) := by
    intro ps
    induction ps with
    | nil =>
      intro acc seen htab hcov heqs
      exact ⟨htab, hcov, heqs⟩
    | cons kv rest ih =>
      intro acc seen htab hcov heqs
      rcases kv with ⟨k₀, v₀⟩
      simp only [List.foldl_cons]
      have hstep_tab : ∀ k w, (acc.insert k₀ v₀).table k = some w → (k, w) ∈ (k₀, v₀) :: seen := by
        intro k w hw
        dsimp only [FunctionalIndex.insert] at hw
        cases htk : acc.table k₀ with
        | none =>
          rw [htk] at hw
          dsimp only at hw
          by_cases hk : k = k₀
          · subst hk
            simp only [↓reduceIte, Option.some.injEq] at hw
            subst hw
            exact List.mem_cons_self
          · simp only [hk, ↓reduceIte] at hw
            exact List.mem_cons_of_mem _ (htab k w hw)
        | some u =>
          rw [htk] at hw
          exact List.mem_cons_of_mem _ (htab k w hw)
      have hstep_eqs : ∀ p ∈ (acc.insert k₀ v₀).eqs,
          ∃ k, (k, p.1) ∈ (k₀, v₀) :: seen ∧ (k, p.2) ∈ (k₀, v₀) :: seen := by
        intro p hp
        dsimp only [FunctionalIndex.insert] at hp
        cases htk : acc.table k₀ with
        | none =>
          rw [htk] at hp
          obtain ⟨k, h1, h2⟩ := heqs p hp
          exact ⟨k, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        | some u =>
          rw [htk] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨k₀, List.mem_cons_self, List.mem_cons_of_mem _ (htab k₀ u htk)⟩
          · obtain ⟨k, h1, h2⟩ := heqs p hp'
            exact ⟨k, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
      have heqs_mono : ∀ {a b},
          Relation.EqvGen (fun x y ↦ (x, y) ∈ acc.eqs) a b →
          Relation.EqvGen (fun x y ↦ (x, y) ∈ (acc.insert k₀ v₀).eqs) a b := by
        intro a b hab
        induction hab with
        | rel x y hxy =>
          apply Relation.EqvGen.rel
          dsimp only [FunctionalIndex.insert]
          cases acc.table k₀ with
          | none => exact hxy
          | some _ => exact List.mem_cons_of_mem _ hxy
        | refl x => exact Relation.EqvGen.refl x
        | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      have hstep_cov : ∀ k v, (k, v) ∈ (k₀, v₀) :: seen →
          ∃ w, (acc.insert k₀ v₀).table k = some w ∧
            Relation.EqvGen (fun a b ↦ (a, b) ∈ (acc.insert k₀ v₀).eqs) v w := by
        intro k v hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · injection hhead with hk hv
          subst hk; subst hv
          dsimp only [FunctionalIndex.insert]
          cases htk : acc.table k with
          | none =>
            exact ⟨v, by simp, Relation.EqvGen.refl v⟩
          | some u =>
            exact ⟨u, htk, Relation.EqvGen.rel v u List.mem_cons_self⟩
        · obtain ⟨w, hw, heqv⟩ := hcov k v htail
          refine ⟨w, ?_, heqs_mono heqv⟩
          dsimp only [FunctionalIndex.insert]
          cases htk : acc.table k₀ with
          | none =>
            dsimp only
            by_cases hk : k = k₀
            · subst hk; rw [htk] at hw; cases hw
            · simp [hk, hw]
          | some _ => exact hw
      have hih := ih (acc.insert k₀ v₀) ((k₀, v₀) :: seen) hstep_tab hstep_cov hstep_eqs
      have hmem_perm : ∀ x, x ∈ rest ++ (k₀, v₀) :: seen ↔ x ∈ (k₀, v₀) :: rest ++ seen := by
        intro x; simp [or_left_comm]
      refine ⟨fun k w hw ↦ (hmem_perm _).mp (hih.1 k w hw),
        fun k v hv ↦ hih.2.1 k v ((hmem_perm _).mpr hv),
        fun p hp ↦ ?_⟩
      obtain ⟨k, h1, h2⟩ := hih.2.2 p hp
      exact ⟨k, (hmem_perm _).mp h1, (hmem_perm _).mp h2⟩
  have hres := hinv pairs FunctionalIndex.empty [] (fun _ _ h ↦ by cases h)
    (fun _ _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ h ↦ False.elim (List.not_mem_nil h))
  simp only [List.append_nil] at hres
  refine ⟨hres.2.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · intro h
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel a b (hres.2.2 (a, b) hab)
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨k, ha, hb⟩ := hab
      obtain ⟨v₁, ht₁, heq₁⟩ := hres.2.1 k a ha
      obtain ⟨v₂, ht₂, heq₂⟩ := hres.2.1 k b hb
      rw [ht₁] at ht₂
      injection ht₂ with hv
      subst hv
      exact Relation.EqvGen.trans _ _ _ heq₁ (Relation.EqvGen.symm _ _ heq₂)
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Papers.arxiv_2302_05792
