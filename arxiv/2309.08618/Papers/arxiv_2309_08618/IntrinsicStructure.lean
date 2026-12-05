module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuyu Xiong, "Superpositioner -- A
   non-logical computation model", arXiv:2309.08618, https://arxiv.org/abs/2309.08618. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08618.Defs
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# Structural Properties of Reentry Configurations, Intrinsic Functions, and Dispositioners

This module establishes the general mathematical properties of reentry configurations, intrinsic
function sets, constructed Boolean functions, and probabilistic dispositioners stated in §§3–4 of
Chuyu Xiong, *"Superpositioner -- A non-logical computation model"* (`arXiv:2309.08618`), under
standard Lean axioms:

* Equivalence between Definition 3.2 (coordinate components of all induced $N$-bit state maps
  $C \diamond S$ including $F_0 = \mathrm{id}$, `content.tex:89-103`), Definition 4.2
  (coordinate projections together with node-disposed functions $(C \diamond S)_{j_1}$,
  `content.tex:220-223`), the union of per-node intrinsic sets `intrinsicFunctionsAt`, and the
  range of `disposeExt`.
* Infinitude of the reentry configuration set $W$ for every positive scale $N \ge 1$ alongside
  finiteness and the sharp $2^{2^N}$ cardinality bound on `C.intrinsicFunctions`
  (`content.tex:105, 221`).
* Support containment and complete realizability of probability distributions over
  `C.intrinsicFunctions` by `Dispositioner`s (`content.tex:182-200`).
-/

public section

namespace Papers.arxiv_2309_08618

open Cslib

namespace Superpositioner

/-- If node `j` does not occur in schedule `w`, then `C.evalSchedule w` leaves coordinate `j`
unchanged (`(C ⋄ w)_j(b) = b_j`). -/
theorem evalSchedule_apply_of_notMem {N : ℕ} (C : Superpositioner N) {w : List (Fin N)}
    {j : Fin N} (hj : j ∉ w) (b : BitString N) :
    C.evalSchedule w b j = b j := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have hjk : j ≠ k := fun h ↦ hj (by simp [h])
    have hjw : j ∉ w := fun h ↦ hj (List.mem_cons_of_mem k h)
    rw [evalSchedule_cons, stepMap_of_ne C (C.evalSchedule w b) hjk, ih hjw]

/-- Leftmost-write reduction: if node `j` occurs in schedule `w`, then there exists a
positive-length reentry configuration `S : ReentrySeq N` with `S.head = j` whose disposition
`C.dispose S` agrees with coordinate `j` of `C.evalSchedule w`. -/
theorem exists_reentrySeq_head_eq_of_mem {N : ℕ} (C : Superpositioner N) {w : List (Fin N)}
    {j : Fin N} (hj : j ∈ w) :
    ∃ S : ReentrySeq N, S.head = j ∧ (fun b ↦ C.evalSchedule w b j) = C.dispose S := by
  induction w with
  | nil => nomatch hj
  | cons k w ih =>
    by_cases hjk : j = k
    · subst hjk
      refine ⟨⟨j, w⟩, rfl, ?_⟩
      ext b
      simp
    · have hjw : j ∈ w := (List.mem_cons.mp hj).resolve_left hjk
      obtain ⟨S, hhead, hfun⟩ := ih hjw
      refine ⟨S, hhead, ?_⟩
      ext b
      rw [evalSchedule_cons, stepMap_of_ne C _ hjk]
      exact congrFun hfun b

/-- The intrinsic functions of `C` at node `j` coincide with the `j`-th coordinate components of
`C.evalSchedule w` over all finite schedules `w : List (Fin N)`. -/
theorem intrinsicFunctionsAt_eq_schedule_coord {N : ℕ} (C : Superpositioner N) (j : Fin N) :
    C.intrinsicFunctionsAt j = {g | ∃ w : List (Fin N), g = fun b ↦ C.evalSchedule w b j} := by
  ext g
  rw [mem_intrinsicFunctionsAt_iff]
  constructor
  · rintro (rfl | ⟨S, rfl, rfl⟩)
    · exact ⟨[], rfl⟩
    · exact ⟨S.toList, rfl⟩
  · rintro ⟨w, rfl⟩
    by_cases hj : j ∈ w
    · obtain ⟨S, hhead, hfun⟩ := C.exists_reentrySeq_head_eq_of_mem hj
      exact Or.inr ⟨S, hhead, hfun.symm⟩
    · left
      ext b
      exact C.evalSchedule_apply_of_notMem hj b

/-- Every coordinate projection `b ↦ b j` is an intrinsic function of `C` at node `j` and of `C`
overall (`content.tex:105, 221`). -/
theorem coord_mem_intrinsicFunctionsAt {N : ℕ} (C : Superpositioner N) (j : Fin N) :
    (fun b : BitString N ↦ b j) ∈ C.intrinsicFunctionsAt j :=
  (C.mem_intrinsicFunctionsAt_iff j _).mpr (Or.inl rfl)

/-- Every coordinate projection `b ↦ b j` belongs to `C.intrinsicFunctions`. -/
theorem coord_mem_intrinsicFunctions {N : ℕ} (C : Superpositioner N) (j : Fin N) :
    (fun b : BitString N ↦ b j) ∈ C.intrinsicFunctions :=
  (C.mem_intrinsicFunctions_iff _).mpr (Or.inl ⟨j, rfl⟩)

/-- Every reentry function `C.reentry j` belongs to `C.intrinsicFunctionsAt j` via the singleton
reentry configuration `(j)`. -/
theorem reentry_mem_intrinsicFunctionsAt {N : ℕ} (C : Superpositioner N) (j : Fin N) :
    C.reentry j ∈ C.intrinsicFunctionsAt j := by
  rw [mem_intrinsicFunctionsAt_iff]
  refine Or.inr ⟨ReentrySeq.singleton j, rfl, ?_⟩
  ext b
  exact C.dispose_singleton j b

/-- Every disposed function `C.dispose S` belongs to `C.intrinsicFunctionsAt S.head`. -/
theorem dispose_mem_intrinsicFunctionsAt {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) :
    C.dispose S ∈ C.intrinsicFunctionsAt S.head :=
  (C.mem_intrinsicFunctionsAt_iff S.head _).mpr (Or.inr ⟨S, rfl, rfl⟩)

/-- Every disposed function `C.dispose S` belongs to `C.intrinsicFunctions`. -/
theorem dispose_mem_intrinsicFunctions {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) :
    C.dispose S ∈ C.intrinsicFunctions :=
  (C.mem_intrinsicFunctions_iff _).mpr (Or.inr ⟨S, rfl⟩)

/-- `C.intrinsicFunctions` is the union across all nodes `j : Fin N` of
`C.intrinsicFunctionsAt j`. -/
theorem intrinsicFunctions_eq_iUnion_intrinsicFunctionsAt {N : ℕ} (C : Superpositioner N) :
    C.intrinsicFunctions = ⋃ j : Fin N, C.intrinsicFunctionsAt j := by
  ext g
  simp only [mem_intrinsicFunctions_iff, Set.mem_iUnion, mem_intrinsicFunctionsAt_iff]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨S, rfl⟩)
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨S.head, Or.inr ⟨S, rfl, rfl⟩⟩
  · rintro ⟨j, rfl | ⟨S, _, rfl⟩⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨S, rfl⟩

/-- Equivalence of Definition 3.2 (`content.tex:99-102`) and Definition 4.2
(`content.tex:220-223`): `C.intrinsicFunctions` equals the set of all coordinate components
`b ↦ h b j` of all induced state-space maps `h ∈ C.stateMaps` (including `F_0 = id`). -/
theorem intrinsicFunctions_eq_stateMap_coords {N : ℕ} (C : Superpositioner N) :
    C.intrinsicFunctions = {g | ∃ h ∈ C.stateMaps, ∃ j : Fin N, g = fun b ↦ h b j} := by
  rw [intrinsicFunctions_eq_iUnion_intrinsicFunctionsAt]
  ext g
  simp only [Set.mem_iUnion, intrinsicFunctionsAt_eq_schedule_coord, Set.mem_ofPred_eq,
    mem_stateMaps_iff]
  constructor
  · rintro ⟨j, w, rfl⟩
    exact ⟨C.evalSchedule w, ⟨w, rfl⟩, j, rfl⟩
  · rintro ⟨_, ⟨w, rfl⟩, j, rfl⟩
    exact ⟨j, w, rfl⟩

/-- The range of extended disposition `C.disposeExt` equals `C.intrinsicFunctions`. -/
theorem range_disposeExt_eq_intrinsicFunctions {N : ℕ} (C : Superpositioner N) :
    Set.range C.disposeExt = C.intrinsicFunctions := by
  ext g
  simp only [Set.mem_range, mem_intrinsicFunctions_iff]
  constructor
  · rintro ⟨j | S, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨S, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨S, rfl⟩)
    · exact ⟨.zero j, rfl⟩
    · exact ⟨.seq S, rfl⟩

/-- The range of extended construction `fun cfg ↦ C.constructExt cfg feed` equals
`C.constructedFunctions feed`. -/
theorem range_constructExt_eq_constructedFunctions {N M : ℕ} (C : Superpositioner N)
    (feed : Fin N → BooleanFunction M) :
    Set.range (fun cfg ↦ C.constructExt cfg feed) = C.constructedFunctions feed := by
  ext h
  simp only [Set.mem_range, mem_constructedFunctions_iff, ← range_disposeExt_eq_intrinsicFunctions]
  constructor
  · rintro ⟨cfg, rfl⟩
    exact ⟨C.disposeExt cfg, ⟨cfg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨cfg, rfl⟩, rfl⟩
    exact ⟨cfg, rfl⟩

/-- Every feed-in function `feed j` is constructible on `C`
(`feed j ∈ C.constructedFunctions feed`). -/
theorem feed_mem_constructedFunctions {N M : ℕ} (C : Superpositioner N)
    (feed : Fin N → BooleanFunction M) (j : Fin N) :
    feed j ∈ C.constructedFunctions feed := by
  rw [← range_constructExt_eq_constructedFunctions]
  exact ⟨.zero j, C.constructExt_zero j feed⟩

/-- Every `C.construct S feed` belongs to `C.constructedFunctions feed`. -/
theorem construct_mem_constructedFunctions {N M : ℕ} (C : Superpositioner N)
    (S : ReentrySeq N) (feed : Fin N → BooleanFunction M) :
    C.construct S feed ∈ C.constructedFunctions feed := by
  rw [← range_constructExt_eq_constructedFunctions]
  exact ⟨.seq S, C.constructExt_seq S feed⟩

end Superpositioner

/-- For every positive scale `N ≥ 1`, the set `ReentrySeq N` of reentry configurations is infinite
(`content.tex:105, 221`). -/
theorem infinite_reentrySeq {N : ℕ} (hN : 0 < N) : Infinite (ReentrySeq N) := by
  let j₀ : Fin N := ⟨0, hN⟩
  refine Infinite.of_injective (ReentrySeq.replicateSucc j₀) fun k₁ k₂ h ↦ ?_
  have hlen := congrArg ReentrySeq.length h
  simpa only [ReentrySeq.length_replicateSucc, Nat.add_right_cancel_iff] using hlen

/-- There are `2 ^ (2 ^ N)` Boolean functions on `N` bits (`content.tex:63, 141`). -/
theorem card_booleanFunction (N : ℕ) : Fintype.card (BooleanFunction N) = 2 ^ (2 ^ N) := by
  change Fintype.card (BitString N → Bool) = 2 ^ (2 ^ N)
  rw [Fintype.card_fun, Fintype.card_bool, BitString.card]

/-- Although a superpositioner has infinitely many reentry configurations (for `N ≥ 1`), its set
of intrinsic functions `C.intrinsicFunctions` is always finite (`content.tex:105`). -/
theorem Superpositioner.finite_intrinsicFunctions {N : ℕ} (C : Superpositioner N) :
    C.intrinsicFunctions.Finite :=
  Set.toFinite _

/-- The number of intrinsic functions of a scale-`N` superpositioner is at most `2 ^ (2 ^ N)`. -/
theorem Superpositioner.ncard_intrinsicFunctions_le {N : ℕ} (C : Superpositioner N) :
    C.intrinsicFunctions.ncard ≤ 2 ^ (2 ^ N) := by
  calc
    C.intrinsicFunctions.ncard ≤ (Set.univ : Set (BooleanFunction N)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card (BooleanFunction N) := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = 2 ^ (2 ^ N) := card_booleanFunction N

namespace Dispositioner

/-- Every Boolean function in the support of a dispositioner's output distribution is an intrinsic
function of the underlying superpositioner `C` (`content.tex:182-200`). -/
theorem support_outputDistribution_subset {N : ℕ} {C : Superpositioner N}
    (D : Dispositioner C) :
    D.outputDistribution.support ⊆ C.intrinsicFunctions := by
  intro g hg
  rw [outputDistribution_eq_map, PMF.mem_support_map_iff] at hg
  obtain ⟨cfg, _, rfl⟩ := hg
  rw [← C.range_disposeExt_eq_intrinsicFunctions]
  exact ⟨cfg, rfl⟩

/-- Complete realizability for dispositioners (例 3.5 & 例 3.6, `content.tex:191-200`): every
probability mass function `p : PMF (BooleanFunction N)` supported inside `C.intrinsicFunctions`
is the output distribution of some dispositioner `D : Dispositioner C`. -/
theorem exists_of_support_subset {N : ℕ} (C : Superpositioner N)
    (p : PMF (BooleanFunction N)) (hp : p.support ⊆ C.intrinsicFunctions) :
    ∃ D : Dispositioner C, D.outputDistribution = p := by
  classical
  have hrange : p.support ⊆ Set.range C.disposeExt := by
    rwa [C.range_disposeExt_eq_intrinsicFunctions]
  obtain ⟨g₀, hg₀⟩ := p.support_nonempty
  obtain ⟨cfg₀, _⟩ := hrange hg₀
  let sec : BooleanFunction N → ExtendedReentrySeq N := fun g ↦
    if h : g ∈ Set.range C.disposeExt then h.choose else cfg₀
  refine ⟨⟨PMF.map sec p⟩, ?_⟩
  rw [outputDistribution_eq_map, PMF.map_comp]
  ext g
  rw [PMF.map_apply]
  refine (tsum_eq_single g ?_).trans ?_
  · intro g' hg'
    by_cases hsupp : g' ∈ p.support
    · have hmem : g' ∈ Set.range C.disposeExt := hrange hsupp
      have hsec : C.disposeExt (sec g') = g' := by
        simp only [sec, hmem, ↓reduceDIte]
        exact hmem.choose_spec
      simp [Function.comp_apply, hsec, Ne.symm hg']
    · have hpz : p g' = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
      simp [hpz]
  · by_cases hsupp : g ∈ p.support
    · have hmem : g ∈ Set.range C.disposeExt := hrange hsupp
      have hsec : C.disposeExt (sec g) = g := by
        simp only [sec, hmem, ↓reduceDIte]
        exact hmem.choose_spec
      simp [Function.comp_apply, hsec]
    · have hpz : p g = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
      simp [hpz]

end Dispositioner

/-- When a conceiving space over `N` bits hosts a scale-`N` superpositioner `C` via its coordinate
projections, every intrinsic function of `C` is a member of the conceiving space
(`content.tex:227`). -/
theorem ConceivingSpace.intrinsicFunctions_subset_of_hosts_coords {N : ℕ}
    {W : ConceivingSpace N} {C : Superpositioner N}
    (hW : W.HostsSuperpositioner C (fun i b ↦ b i)) :
    C.intrinsicFunctions ⊆ W.functions := by
  rw [ConceivingSpace.hostsSuperpositioner_iff] at hW
  intro g hg
  exact hW.2 ((C.mem_constructedFunctions_iff _ g).mpr ⟨g, hg, rfl⟩)

end Papers.arxiv_2309_08618
