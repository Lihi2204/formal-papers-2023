module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.TangentialCycles

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Tangential Cycle `<`-Chains and Surviving Vertices (Section 4.1)

This module develops `<`-chain reachability from the central automaton, backward `≥`-edge sources,
edge-bijection compositions, and the surviving non-central vertex sets of a tangential cycle under
a block-sequential schedule `Δ`, supporting Theorem 3 (,
`main.tex:1012-1078`).

## Main definitions

* `geIndices` and `geSources`: the indices and source vertices of `≥`-edges along a vertex list.
* `IsCentralDup`, `backSource`, `centralSrc`: `<`-chain reachability from `tc.central` and
  backward `≥`-edge sources in `parallelize F Δ`.
* `nonCentralEquiv`, `chainEquiv`, `centralEquiv`, `pathEquiv`, `cyclePathEquiv`: exact bijective
  edge-map compositions along `<`-chains and full cycles.
* `survivingTangentTail`, `survivingBranch`, `survivingNonCentral`: surviving non-central vertices
  of the contracted tangential cycle.

## Main results

* `parallelize_of_isCentralDup`, `parallelize_of_not_isCentralDup`, `parallelize_central`: exact
  evaluation formulas for `parallelize F Δ` on a tangential cycle with bijective non-central maps.
* `isCentralDup_along_ltChain` and `not_isCentralDup_and_backSource_along_ltChain`: propagation of
  `IsCentralDup`, `backSource`, and `chainEquiv` along `<`-chains.
* `card_survivingNonCentral`: `(survivingNonCentral tc Δ).card + 1 + ltEdgeCount F Δ = card S`.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### `≥`-edge indices and source vertices along a path -/

/-- Indices `k` along `L` where `(L[k], L[k + 1])` is a `≥`-edge under `Δ`. -/
@[expose]
def geIndices {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) (L : List S) :
    List (Fin (L.length - 1)) :=
  (List.finRange (L.length - 1)).filter fun k ↦
    decide (Δ.blockIdx (L[k.val + 1]'(by omega)) ≤ Δ.blockIdx (L[k.val]'(by omega)))

/-- Source vertices `L[k]` of `≥`-edges along `L`. -/
@[expose]
def geSources {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) (L : List S) : List S :=
  (geIndices Δ L).map fun k ↦ L[k.val]'(by omega)

/-- List-map representation of `geSources`. -/
theorem geSources_eq_map {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) (L : List S) :
    geSources Δ L = (geIndices Δ L).map fun k ↦ L[k.val]'(by omega) :=
  rfl

/-- `geSources Δ L` has the same length as `geIndices Δ L`. -/
theorem length_geSources {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S) (L : List S) :
    (geSources Δ L).length = (geIndices Δ L).length :=
  List.length_map _

/-- `geSources Δ L` is empty iff `geIndices Δ L` is empty. -/
theorem geSources_eq_nil_iff {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (L : List S) : geSources Δ L = [] ↔ geIndices Δ L = [] :=
  List.map_eq_nil_iff

/-- Membership in `geIndices Δ L` is equivalent to `Δ.blockIdx L[k + 1] ≤ Δ.blockIdx L[k]`. -/
theorem mem_geIndices_iff {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (L : List S) (k : Fin (L.length - 1)) :
    k ∈ geIndices Δ L ↔
      Δ.blockIdx (L[k.val + 1]'(by omega)) ≤ Δ.blockIdx (L[k.val]'(by omega)) := by
  simp [geIndices]

/-- Non-membership in `geIndices Δ L` is equivalent to `(L[k], L[k + 1])` being a `<`-edge. -/
theorem notMem_geIndices_iff {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (L : List S) (k : Fin (L.length - 1)) :
    k ∉ geIndices Δ L ↔
      Δ.blockIdx (L[k.val]'(by omega)) < Δ.blockIdx (L[k.val + 1]'(by omega)) := by
  rw [mem_geIndices_iff]
  omega

/-- `geIndices Δ L` is strictly increasing. -/
theorem pairwise_lt_geIndices {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (L : List S) : (geIndices Δ L).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange (L.length - 1)).filter _

/-- `geIndices Δ L` has no duplicates. -/
theorem nodup_geIndices {S : Type u} [DecidableEq S] (Δ : BlockSequentialSchedule S)
    (L : List S) : (geIndices Δ L).Nodup :=
  (List.nodup_finRange (L.length - 1)).filter _

/-- Sum of `≥`-edge count and `<`-edge count along `L` equals `L.length - 1`. -/
theorem length_geIndices_add_pathLtCount {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (L : List S) :
    (geIndices Δ L).length + pathLtCount Δ L = L.length - 1 := by
  unfold geIndices
  rw [pathLtCount_eq_filter_length]
  let p : Fin (L.length - 1) → Bool := fun k ↦
    decide (Δ.blockIdx (L[k.val]'(by omega)) < Δ.blockIdx (L[k.val + 1]'(by omega)))
  have hnot : (fun k : Fin (L.length - 1) ↦
      decide (Δ.blockIdx (L[k.val + 1]'(by omega)) ≤ Δ.blockIdx (L[k.val]'(by omega)))) =
      fun k ↦ !(p k) := by
    funext k
    dsimp [p]
    by_cases h : Δ.blockIdx (L[k.val]'(by omega)) < Δ.blockIdx (L[k.val + 1]'(by omega))
    · have hle : ¬ Δ.blockIdx (L[k.val + 1]'(by omega)) ≤ Δ.blockIdx (L[k.val]'(by omega)) := by
        omega
      simp [h, hle]
    · have hle : Δ.blockIdx (L[k.val + 1]'(by omega)) ≤ Δ.blockIdx (L[k.val]'(by omega)) := by
        omega
      simp [h, hle]
  rw [hnot]
  have hsum : ∀ (l : List (Fin (L.length - 1))) (q : Fin (L.length - 1) → Bool),
      (l.filter fun k ↦ !(q k)).length + (l.filter q).length = l.length := by
    intro l q
    induction l with
    | nil => rfl
    | cons a rest ih =>
      cases hq : q a <;> simp [hq] <;> omega
  have h := hsum (List.finRange (L.length - 1)) p
  rw [List.length_finRange] at h
  exact h

/-- Length of `geSources Δ L` plus `pathLtCount Δ L` equals `L.length - 1`. -/
theorem length_geSources_add_pathLtCount {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) (L : List S) :
    (geSources Δ L).length + pathLtCount Δ L = L.length - 1 := by
  simpa [geSources] using length_geIndices_add_pathLtCount Δ L

/-- Every index strictly before `(geIndices Δ L)[0]` is a `<`-edge. -/
theorem lt_before_geIndices_head {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) {L : List S} (hne : (geIndices Δ L) ≠ [])
    {m : ℕ} (hm : m < ((geIndices Δ L).head hne).val) :
    Δ.blockIdx (L[m]'(by have := ((geIndices Δ L).head hne).isLt; omega)) <
      Δ.blockIdx (L[m + 1]'(by have := ((geIndices Δ L).head hne).isLt; omega)) := by
  have hmlt : m < L.length - 1 := by have := ((geIndices Δ L).head hne).isLt; omega
  rw [← notMem_geIndices_iff Δ L ⟨m, hmlt⟩]
  intro hmem
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hhead : (geIndices Δ L)[0]'(List.length_pos_of_ne_nil hne) = (geIndices Δ L).head hne :=
    (List.head_eq_getElem hne).symm
  cases idx with
  | zero =>
    rw [hhead] at hget
    have : ((geIndices Δ L).head hne).val = m := congrArg Fin.val hget
    omega
  | succ idx' =>
    have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ L) 0 (idx' + 1)
      (List.length_pos_of_ne_nil hne) hidx (by omega)
    rw [hhead, hget] at hlt
    have : ((geIndices Δ L).head hne).val < m := hlt
    omega

/-- Every index strictly between consecutive entries of `geIndices Δ L` is a `<`-edge. -/
theorem lt_between_geIndices {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) {L : List S}
    {a : ℕ} (ha : a + 1 < (geIndices Δ L).length)
    {m : ℕ} (hlo : ((geIndices Δ L)[a]'(by omega)).val < m)
    (hhi : m < ((geIndices Δ L)[a + 1]'ha).val) :
    Δ.blockIdx (L[m]'(by have := ((geIndices Δ L)[a + 1]'ha).isLt; omega)) <
      Δ.blockIdx (L[m + 1]'(by have := ((geIndices Δ L)[a + 1]'ha).isLt; omega)) := by
  have hmlt : m < L.length - 1 := by have := ((geIndices Δ L)[a + 1]'ha).isLt; omega
  rw [← notMem_geIndices_iff Δ L ⟨m, hmlt⟩]
  intro hmem
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ L)
  by_cases hle : idx ≤ a
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · have h1 := hpw idx a hidx (by omega) hlt
      rw [hget] at h1
      have : m < ((geIndices Δ L)[a]'(by omega)).val := h1
      omega
    · have : ((geIndices Δ L)[idx]'hidx).val = m := congrArg Fin.val hget
      omega
  · by_cases heq : idx = a + 1
    · subst heq
      have : ((geIndices Δ L)[a + 1]'ha).val = m := congrArg Fin.val hget
      omega
    · have hgt : a + 1 < idx := by omega
      have h1 := hpw (a + 1) idx ha hidx hgt
      rw [hget] at h1
      have : ((geIndices Δ L)[a + 1]'ha).val < m := h1
      omega

/-- Every index strictly after `(geIndices Δ L).getLast` is a `<`-edge. -/
theorem lt_after_geIndices_getLast {S : Type u} [DecidableEq S]
    (Δ : BlockSequentialSchedule S) {L : List S} (hne : (geIndices Δ L) ≠ [])
    {m : ℕ} (hlo : ((geIndices Δ L).getLast hne).val < m) (hhi : m < L.length - 1) :
    Δ.blockIdx (L[m]'(by omega)) < Δ.blockIdx (L[m + 1]'(by omega)) := by
  rw [← notMem_geIndices_iff Δ L ⟨m, hhi⟩]
  intro hmem
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hlast_pos : 0 < (geIndices Δ L).length := List.length_pos_of_ne_nil hne
  have hlast : (geIndices Δ L)[(geIndices Δ L).length - 1]'(by omega) =
      (geIndices Δ L).getLast hne :=
    (List.getLast_eq_getElem hne).symm
  by_cases hlt : idx < (geIndices Δ L).length - 1
  · have h1 := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ L)
      idx ((geIndices Δ L).length - 1) hidx (by omega) hlt
    rw [hget, hlast] at h1
    have : m < ((geIndices Δ L).getLast hne).val := h1
    omega
  · have heq : idx = (geIndices Δ L).length - 1 := by omega
    subst heq
    rw [hlast] at hget
    have : ((geIndices Δ L).getLast hne).val = m := congrArg Fin.val hget
    omega

/-! ### `<`-reachability from `central`, `backSource`, and chain bijections -/

/-- Automaton `v` is a central duplicate in `parallelize F Δ` if it is reachable from `tc.central`
by a (possibly empty) directed path of `<`-edges in `tc`. -/
inductive IsCentralDup {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) : S → Prop
  /-- The central automaton itself is a central duplicate. -/
  | central : IsCentralDup tc Δ tc.central
  /-- A non-central automaton reached via a `<`-edge from a central duplicate is a central
  duplicate. -/
  | step {v : S} (hv : v ≠ tc.central)
      (hlt : Δ.blockIdx (tc.uniquePred v hv) < Δ.blockIdx v)
      (hp : IsCentralDup tc Δ (tc.uniquePred v hv)) :
      IsCentralDup tc Δ v

/-- Characterization of `IsCentralDup` for any non-central vertex `v ≠ tc.central`. -/
theorem isCentralDup_noncentral_iff {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    {v : S} (hv : v ≠ tc.central) :
    IsCentralDup tc Δ v ↔
      Δ.blockIdx (tc.uniquePred v hv) < Δ.blockIdx v ∧
      IsCentralDup tc Δ (tc.uniquePred v hv) := by
  constructor
  · intro h
    cases h with
    | central => exact absurd rfl hv
    | step _ hlt hp => exact ⟨hlt, hp⟩
  · rintro ⟨hlt, hp⟩
    exact IsCentralDup.step hv hlt hp

/-- Every central duplicate has block index at least `Δ.blockIdx tc.central`. -/
theorem isCentralDup_blockIdx_ge {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} {tc : TangentialCycle F} {Δ : BlockSequentialSchedule S}
    {v : S} (h : IsCentralDup tc Δ v) :
    Δ.blockIdx tc.central ≤ Δ.blockIdx v := by
  induction h with
  | central => exact le_rfl
  | step _ hlt _ ih => exact le_trans ih (le_of_lt hlt)

/-- If `(tc.branchLast i, tc.central)` is a `<`-edge, then `tc.branchLast i` cannot be a central
duplicate (otherwise `G_U(F_Δ)` would contain a `<`-cycle). -/
theorem not_isCentralDup_branchLast_of_lt {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    {i : Fin tc.numCycles} (hlt : Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central) :
    ¬ IsCentralDup tc Δ (tc.branchLast i) := by
  intro hdup
  have hge := isCentralDup_blockIdx_ge hdup
  omega

/-- Walk backward along `<`-edges in `tc` until reaching either `tc.central` or the source of the
first encountered `≥`-edge. -/
noncomputable def backSource {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (v : S) : S :=
  if hv : v = tc.central then
    tc.central
  else
    let p := tc.uniquePred v hv
    if _hlt : Δ.blockIdx p < Δ.blockIdx v then
      backSource tc Δ p
    else
      p
termination_by Δ.blockIdx v

/-- Unfolding equation for `backSource` at a non-central vertex with `<`-incoming edge. -/
theorem backSource_of_lt {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    {v : S} (hv : v ≠ tc.central)
    (hlt : Δ.blockIdx (tc.uniquePred v hv) < Δ.blockIdx v) :
    backSource tc Δ v = backSource tc Δ (tc.uniquePred v hv) := by
  rw [backSource]
  simp [hv, hlt]

/-- Unfolding equation for `backSource` at a non-central vertex with `≥`-incoming edge. -/
theorem backSource_of_ge {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    {v : S} (hv : v ≠ tc.central)
    (hge : Δ.blockIdx v ≤ Δ.blockIdx (tc.uniquePred v hv)) :
    backSource tc Δ v = tc.uniquePred v hv := by
  rw [backSource]
  have hnot : ¬ Δ.blockIdx (tc.uniquePred v hv) < Δ.blockIdx v := by omega
  simp [hv, hnot]

/-- The source coordinate of branch `i`'s input to `parallelize F Δ · tc.central`. -/
@[expose]
noncomputable def centralSrc {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) : S :=
  if Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central then
    backSource tc Δ (tc.branchLast i)
  else
    tc.branchLast i

/-- Conditional characterization of `centralSrc`. -/
theorem centralSrc_eq {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) :
    centralSrc tc Δ i =
      if Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central then
        backSource tc Δ (tc.branchLast i)
      else
        tc.branchLast i :=
  rfl

/-- Chosen bijective unary map `A ≃ A` of a non-central automaton `v ≠ tc.central`. -/
noncomputable def nonCentralEquiv {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    (v : S) (hv : v ≠ tc.central) : A ≃ A :=
  Equiv.ofBijective (hbij.exists_bijective v hv).choose (hbij.exists_bijective v hv).choose_spec.1

/-- `F x v` equals `nonCentralEquiv tc hbij v hv (x (tc.uniquePred v hv))`. -/
theorem apply_nonCentralEquiv {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    {v : S} (hv : v ≠ tc.central) (x : S → A) :
    F x v = nonCentralEquiv tc hbij v hv (x (tc.uniquePred v hv)) :=
  (hbij.exists_bijective v hv).choose_spec.2 x

/-- Composition of non-central edge bijections along the backward `<`-chain ending at `v`. -/
noncomputable def chainEquiv {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective) (v : S) : A ≃ A :=
  if hv : v = tc.central then
    Equiv.refl A
  else
    let p := tc.uniquePred v hv
    if _hlt : Δ.blockIdx p < Δ.blockIdx v then
      (chainEquiv tc Δ hbij p).trans (nonCentralEquiv tc hbij v hv)
    else
      nonCentralEquiv tc hbij v hv
termination_by Δ.blockIdx v

/-- `chainEquiv` at `tc.central` is `Equiv.refl A`. -/
theorem chainEquiv_central {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective) :
    chainEquiv tc Δ hbij tc.central = Equiv.refl A := by
  rw [chainEquiv]
  simp

/-- `chainEquiv` across a `<`-edge composes with `nonCentralEquiv`. -/
theorem chainEquiv_of_lt {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    {v : S} (hv : v ≠ tc.central)
    (hlt : Δ.blockIdx (tc.uniquePred v hv) < Δ.blockIdx v) :
    chainEquiv tc Δ hbij v =
      (chainEquiv tc Δ hbij (tc.uniquePred v hv)).trans (nonCentralEquiv tc hbij v hv) := by
  rw [chainEquiv]
  simp [hv, hlt]

/-- `chainEquiv` across a `≥`-edge equals `nonCentralEquiv`. -/
theorem chainEquiv_of_ge {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    {v : S} (hv : v ≠ tc.central)
    (hge : Δ.blockIdx v ≤ Δ.blockIdx (tc.uniquePred v hv)) :
    chainEquiv tc Δ hbij v = nonCentralEquiv tc hbij v hv := by
  rw [chainEquiv]
  have hnot : ¬ Δ.blockIdx (tc.uniquePred v hv) < Δ.blockIdx v := by omega
  simp [hv, hnot]

/-- Input bijection applied to coordinate `centralSrc tc Δ i` inside `parallelize F Δ · central`. -/
@[expose]
noncomputable def centralEquiv {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    (i : Fin tc.numCycles) : A ≃ A :=
  if Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central then
    chainEquiv tc Δ hbij (tc.branchLast i)
  else
    Equiv.refl A

/-- Conditional characterization of `centralEquiv`. -/
theorem centralEquiv_eq {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    (i : Fin tc.numCycles) :
    centralEquiv tc Δ hbij i =
      if Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central then
        chainEquiv tc Δ hbij (tc.branchLast i)
      else
        Equiv.refl A :=
  rfl

/-- For every central duplicate `v`, `parallelize F Δ x v = chainEquiv v (parallelize F Δ x c)`. -/
theorem parallelize_of_isCentralDup {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    {v : S} (hdup : IsCentralDup tc Δ v) (x : S → A) :
    parallelize F Δ x v = chainEquiv tc Δ hbij v (parallelize F Δ x tc.central) := by
  induction hdup with
  | central =>
    rw [chainEquiv_central]
    rfl
  | @step v hv hlt _ ih =>
    rw [parallelize_eq_scheduleUpdate, scheduleUpdate_apply_eq_eval_hybrid,
      apply_nonCentralEquiv tc hbij hv]
    simp only [hlt, ↓reduceIte]
    rw [← parallelize_eq_scheduleUpdate, ih, chainEquiv_of_lt tc Δ hbij hv hlt]
    rfl

/-- For every non-central-duplicate `v`, `parallelize F Δ x v = chainEquiv v (x (backSource v))`. -/
theorem parallelize_of_not_isCentralDup {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    {v : S} (hnd : ¬ IsCentralDup tc Δ v) (x : S → A) :
    parallelize F Δ x v = chainEquiv tc Δ hbij v (x (backSource tc Δ v)) := by
  have haux : ∀ k (w : S), Δ.blockIdx w = k → ¬ IsCentralDup tc Δ w →
      parallelize F Δ x w = chainEquiv tc Δ hbij w (x (backSource tc Δ w)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hwk hndw
      have hwne : w ≠ tc.central := fun h ↦ hndw (h ▸ IsCentralDup.central)
      rw [parallelize_eq_scheduleUpdate, scheduleUpdate_apply_eq_eval_hybrid,
        apply_nonCentralEquiv tc hbij hwne]
      by_cases hlt : Δ.blockIdx (tc.uniquePred w hwne) < Δ.blockIdx w
      · have hndp : ¬ IsCentralDup tc Δ (tc.uniquePred w hwne) :=
          fun hp ↦ hndw (IsCentralDup.step hwne hlt hp)
        simp only [hlt, ↓reduceIte]
        rw [← parallelize_eq_scheduleUpdate,
          ih (Δ.blockIdx (tc.uniquePred w hwne)) (by omega) _ rfl hndp,
          backSource_of_lt tc Δ hwne hlt, chainEquiv_of_lt tc Δ hbij hwne hlt]
        rfl
      · have hge : Δ.blockIdx w ≤ Δ.blockIdx (tc.uniquePred w hwne) := by omega
        simp only [hlt, ↓reduceIte]
        rw [backSource_of_ge tc Δ hwne hge, chainEquiv_of_ge tc Δ hbij hwne hge]
  exact haux (Δ.blockIdx v) v rfl hnd

/-- Exact formula for `parallelize F Δ` at `tc.central`. -/
theorem parallelize_central {S : Type u} {A : Type v} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective) (a₀ : A) (x : S → A) :
    parallelize F Δ x tc.central =
      F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
        centralEquiv tc Δ hbij h.choose (x (centralSrc tc Δ h.choose)) else a₀) tc.central := by
  rw [parallelize_eq_scheduleUpdate, scheduleUpdate_apply_eq_eval_hybrid]
  apply eq_of_eq_on_influences
  intro s hs
  obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
  have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
  have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
  simp only [hex, ↓reduceDIte, hch]
  by_cases hlt : Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central
  · simp only [hlt, ↓reduceIte, centralEquiv, centralSrc]
    rw [← parallelize_eq_scheduleUpdate]
    exact parallelize_of_not_isCentralDup tc Δ hbij
      (not_isCentralDup_branchLast_of_lt tc Δ hlt) x
  · simp only [hlt, ↓reduceIte, centralEquiv, centralSrc, Equiv.refl_apply]

/-! ### Path contraction lemmas along `tangent` and `branchPath i` -/

/-- Composition of `nonCentralEquiv` along a list `L` whose consecutive pairs are valid
non-central edges of `tc` (`L[k + 1] ≠ tc.central`, `tc.uniquePred L[k + 1] = L[k]`). -/
@[expose]
noncomputable def pathEquiv {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    (L : List S) (hne : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central) :
    ∀ m (_hm : m < L.length), A ≃ A
  | 0, _ => Equiv.refl A
  | m + 1, hm =>
    (pathEquiv tc hbij L hne m (by omega)).trans
      (nonCentralEquiv tc hbij (L[m + 1]'hm) (hne m hm))

/-- `pathEquiv` at index `0` is `Equiv.refl A`. -/
@[simp]
theorem pathEquiv_zero {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    (L : List S) (hne : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central)
    (h0 : 0 < L.length) :
    pathEquiv tc hbij L hne 0 h0 = Equiv.refl A :=
  rfl

/-- Recursive step of `pathEquiv` at index `m + 1`. -/
theorem pathEquiv_succ {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    (L : List S) (hne : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central)
    (m : ℕ) (hm : m + 1 < L.length) :
    pathEquiv tc hbij L hne (m + 1) hm =
      (pathEquiv tc hbij L hne m (by omega)).trans
        (nonCentralEquiv tc hbij (L[m + 1]'hm) (hne m hm)) :=
  rfl

/-- `pathEquiv` along `a :: L` matches folding a matching function `f : S → (A ≃ A)` over `L`. -/
theorem pathEquiv_cons_eq_foldl {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    (a : S) (L : List S)
    (hne : ∀ k (hk : k + 1 < (a :: L).length), (a :: L)[k + 1]'hk ≠ tc.central)
    (f : S → (A ≃ A))
    (hf : ∀ k (hk : k < L.length),
      nonCentralEquiv tc hbij ((a :: L)[k + 1]'(by simp; omega))
        (hne k (by simp; omega)) = f (L[k]'hk)) :
    pathEquiv tc hbij (a :: L) hne L.length (by simp) =
      L.foldl (fun acc s ↦ acc.trans (f s)) (Equiv.refl A) := by
  have haux : ∀ m (hm : m ≤ L.length),
      pathEquiv tc hbij (a :: L) hne m (by simp; omega) =
        (L.take m).foldl (fun acc s ↦ acc.trans (f s)) (Equiv.refl A) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [pathEquiv]
    | succ m ih =>
      intro hm
      have htake : L.take (m + 1) = L.take m ++ [L[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, pathEquiv, ih (by omega),
        hf m (by omega)]
  simpa using haux L.length le_rfl

/-- Shifting the initial accumulator out of `List.foldl (fun acc s ↦ acc.trans (f s))`. -/
theorem foldl_trans_shift {S : Type u} {A : Type v} (f : S → (A ≃ A))
    (init : A ≃ A) (xs : List S) :
    xs.foldl (fun acc s ↦ acc.trans (f s)) init =
      init.trans (xs.foldl (fun acc s ↦ acc.trans (f s)) (Equiv.refl A)) := by
  induction xs generalizing init with
  | nil => ext t; simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Equiv.refl_trans]
    rw [ih (init.trans (f y)), ih (f y)]
    ext t; simp

/-- Along a valid non-central path `L`, if `L[a]` is a central duplicate and all edges from `a`
to `b` are `<`-edges, then `L[b]` is a central duplicate and `chainEquiv` multiplies by the path
bijections from `a` to `b`. -/
theorem isCentralDup_along_ltChain {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (hbij : tc.IsNonCentralBijective)
    (L : List S) (hne : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central)
    (hpred : ∀ k (hk : k + 1 < L.length), tc.uniquePred (L[k + 1]'hk) (hne k hk) = L[k]'(by omega))
    {a b : ℕ} (hab : a ≤ b) (hb : b < L.length)
    (ha_dup : IsCentralDup tc Δ (L[a]'(by omega)))
    (hlt : ∀ m (hm : a ≤ m ∧ m < b),
      Δ.blockIdx (L[m]'(by omega)) < Δ.blockIdx (L[m + 1]'(by omega))) :
    IsCentralDup tc Δ (L[b]'hb) ∧
      (chainEquiv tc Δ hbij (L[a]'(by omega))).trans
          ((pathEquiv tc hbij L hne a (by omega)).symm.trans (pathEquiv tc hbij L hne b hb)) =
        chainEquiv tc Δ hbij (L[b]'hb) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨ha_dup, ?_⟩
    ext t; simp [pathEquiv]
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      refine ⟨ha_dup, ?_⟩
      ext t; simp
    · have hab' : a ≤ b := by omega
      have ⟨hdup_b, heq_b⟩ := ih hab' (by omega) ha_dup (fun m hm ↦ hlt m ⟨hm.1, by omega⟩)
      have hlt_b : Δ.blockIdx (tc.uniquePred (L[b + 1]'hb) (hne b hb)) <
          Δ.blockIdx (L[b + 1]'hb) := by
        rw [hpred b hb]
        exact hlt b ⟨hab', by omega⟩
      refine ⟨IsCentralDup.step (hne b hb) hlt_b (by rw [hpred b hb]; exact hdup_b), ?_⟩
      rw [chainEquiv_of_lt tc Δ hbij (hne b hb) hlt_b, hpred b hb, ← heq_b]
      ext t
      simp [pathEquiv]

/-- Along a valid non-central path `L`, if `(L[a], L[a + 1])` is a `≥`-edge and all edges from
`a + 1` to `b` are `<`-edges (`a < b`), then `L[b]` is NOT a central duplicate, `backSource L[b] =
L[a]`, and `chainEquiv L[b]` equals the path composition from `a` to `b`. -/
theorem not_isCentralDup_and_backSource_along_ltChain {S : Type u} {A : Type v}
    [DecidableEq S] {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    (L : List S) (hne : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central)
    (hpred : ∀ k (hk : k + 1 < L.length), tc.uniquePred (L[k + 1]'hk) (hne k hk) = L[k]'(by omega))
    {a b : ℕ} (hab : a < b) (hb : b < L.length)
    (hge : Δ.blockIdx (L[a + 1]'(by omega)) ≤ Δ.blockIdx (L[a]'(by omega)))
    (hlt : ∀ m (hm : a + 1 ≤ m ∧ m < b),
      Δ.blockIdx (L[m]'(by omega)) < Δ.blockIdx (L[m + 1]'(by omega))) :
    ¬ IsCentralDup tc Δ (L[b]'hb) ∧
      backSource tc Δ (L[b]'hb) = L[a]'(by omega) ∧
      chainEquiv tc Δ hbij (L[b]'hb) =
        (pathEquiv tc hbij L hne a (by omega)).symm.trans (pathEquiv tc hbij L hne b hb) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hab' : a = b
    · subst hab'
      have hge' : Δ.blockIdx (L[a + 1]'hb) ≤
          Δ.blockIdx (tc.uniquePred (L[a + 1]'hb) (hne a hb)) := by
        rw [hpred a hb]; exact hge
      refine ⟨?_, ?_, ?_⟩
      · intro hdup
        have := ((isCentralDup_noncentral_iff tc Δ (hne a hb)).mp hdup).1
        omega
      · rw [backSource_of_ge tc Δ (hne a hb) hge', hpred a hb]
      · rw [chainEquiv_of_ge tc Δ hbij (hne a hb) hge']
        ext t
        simp [pathEquiv]
    · have hab_lt : a < b := by omega
      have ⟨hnd_b, hbs_b, hce_b⟩ :=
        ih hab_lt (by omega) hge (fun m hm ↦ hlt m ⟨hm.1, by omega⟩)
      have hlt_b : Δ.blockIdx (tc.uniquePred (L[b + 1]'hb) (hne b hb)) <
          Δ.blockIdx (L[b + 1]'hb) := by
        rw [hpred b hb]
        exact hlt b ⟨by omega, by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hdup
        have hp := ((isCentralDup_noncentral_iff tc Δ (hne b hb)).mp hdup).2
        rw [hpred b hb] at hp
        exact hnd_b hp
      · rw [backSource_of_lt tc Δ (hne b hb) hlt_b, hpred b hb, hbs_b]
      · rw [chainEquiv_of_lt tc Δ hbij (hne b hb) hlt_b, hpred b hb, hce_b]
        ext t
        simp [pathEquiv]

/-! ### Surviving tangent tail, surviving branches, and cycle path holonomy -/

/-- Non-central surviving vertices along the tangent: empty if all tangent edges are `<`-edges
(`t' = 0`), otherwise `(geSources Δ tc.tangent).tail ++ [tc.tangentEnd]` (length `t'`). -/
@[expose]
def survivingTangentTail {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) : List S :=
  if (geSources Δ tc.tangent) = [] then []
  else (geSources Δ tc.tangent).tail ++ [tc.tangentEnd]

/-- Conditional list formula for `survivingTangentTail`. -/
theorem survivingTangentTail_eq {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S) :
    survivingTangentTail tc Δ =
      if (geSources Δ tc.tangent) = [] then []
      else (geSources Δ tc.tangent).tail ++ [tc.tangentEnd] :=
  rfl

/-- Surviving internal vertices of branch `i`: `(geSources Δ (tc.branchPath i)).tail`. -/
@[expose]
def survivingBranch {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) : List S :=
  (geSources Δ (tc.branchPath i)).tail

/-- Tail formula for `survivingBranch`. -/
theorem survivingBranch_eq {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (i : Fin tc.numCycles) :
    survivingBranch tc Δ i = (geSources Δ (tc.branchPath i)).tail :=
  rfl

/-- The Finset of all surviving non-central vertices (`survivingTangentTail` and all
`survivingBranch i`). -/
@[expose]
def survivingNonCentral {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) : Finset S :=
  (survivingTangentTail tc Δ).toFinset ∪
    Finset.univ.biUnion (fun i : Fin tc.numCycles ↦ (survivingBranch tc Δ i).toFinset)

/-- Union decomposition of `survivingNonCentral`. -/
theorem survivingNonCentral_eq {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S) :
    survivingNonCentral tc Δ =
      (survivingTangentTail tc Δ).toFinset ∪
        Finset.univ.biUnion (fun i : Fin tc.numCycles ↦ (survivingBranch tc Δ i).toFinset) :=
  rfl

/-- Membership characterization of `survivingNonCentral`. -/
theorem mem_survivingNonCentral_iff {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S) (x : S) :
    x ∈ survivingNonCentral tc Δ ↔
      x ∈ survivingTangentTail tc Δ ∨ ∃ i : Fin tc.numCycles, x ∈ survivingBranch tc Δ i := by
  simp [survivingNonCentral]

/-- Exact length of `survivingTangentTail tc Δ`: `tc.tangentLength - tc.tangentLtCount Δ`. -/
theorem length_survivingTangentTail {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S) :
    (survivingTangentTail tc Δ).length = tc.tangentLength - tc.tangentLtCount Δ := by
  have hsum := length_geSources_add_pathLtCount Δ tc.tangent
  unfold survivingTangentTail
  rw [tc.tangentLength_eq, tc.tangentLtCount_eq]
  split_ifs with h
  · rw [h] at hsum; simp at hsum ⊢; omega
  · have hpos : 0 < (geSources Δ tc.tangent).length := List.length_pos_of_ne_nil h
    simp [List.length_tail]
    omega

/-- Under hypothesis (H1), `branchLtCount Δ i ≤ (branches i).length` for every cycle `i`. -/
theorem branchLtCount_le_length {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (i : Fin tc.numCycles) :
    tc.branchLtCount Δ i ≤ (tc.branches i).length := by
  have hcyc := tc.cycleLtCount_lt_cycleLength Δ i
  have hpos : 0 < tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
  rcases htan with ht_all | hno_lt
  · rw [tc.cycleLtCount_eq, tc.cycleLength_eq] at hcyc
    rw [tc.tangentLength_eq] at ht_all
    omega
  · have h0_mem : (⟨0, by rw [tc.length_branchPath]; omega⟩ :
        Fin ((tc.branchPath i).length - 1)) ∈ geIndices Δ (tc.branchPath i) := by
      rw [mem_geIndices_iff]
      simpa [TangentialCycle.branchPath_getElem_zero, tc.branchFirst_eq] using hno_lt i
    have hge_pos : 1 ≤ (geIndices Δ (tc.branchPath i)).length :=
      List.length_pos_of_mem h0_mem
    have hsum := length_geIndices_add_pathLtCount Δ (tc.branchPath i)
    have hlen_bp := tc.length_branchPath i
    rw [tc.branchLtCount_eq]
    omega

/-- Under hypothesis (H1), `geIndices Δ (tc.branchPath i)` is nonempty. -/
theorem geIndices_branchPath_ne_nil {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (i : Fin tc.numCycles) :
    geIndices Δ (tc.branchPath i) ≠ [] := by
  have hle := branchLtCount_le_length tc Δ htan i
  have hsum := length_geIndices_add_pathLtCount Δ (tc.branchPath i)
  have hlen_bp := tc.length_branchPath i
  rw [tc.branchLtCount_eq] at hle
  intro hemp
  rw [hemp] at hsum
  simp at hsum
  omega

/-- Exact length of `survivingBranch tc Δ i`: `(tc.branches i).length - tc.branchLtCount Δ i`. -/
theorem length_survivingBranch {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (i : Fin tc.numCycles) :
    (survivingBranch tc Δ i).length = (tc.branches i).length - tc.branchLtCount Δ i := by
  have hsum := length_geSources_add_pathLtCount Δ (tc.branchPath i)
  have hlen_bp := tc.length_branchPath i
  have hle := branchLtCount_le_length tc Δ htan i
  unfold survivingBranch
  rw [tc.branchLtCount_eq] at hle ⊢
  simp [List.length_tail]
  omega

/-- Every vertex in `survivingTangentTail tc Δ` belongs to `tc.tangent`. -/
theorem mem_tangent_of_mem_survivingTangentTail {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    {x : S} (hx : x ∈ survivingTangentTail tc Δ) : x ∈ tc.tangent := by
  unfold survivingTangentTail at hx
  split_ifs at hx with h
  · simp at hx
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with htail | rfl
    · have hmem : x ∈ geSources Δ tc.tangent := List.mem_of_mem_tail htail
      simp only [geSources, List.mem_map] at hmem
      rcases hmem with ⟨k, _, rfl⟩
      exact List.getElem_mem _
    · exact tc.tangentEnd_mem_tangent

/-- `survivingTangentTail tc Δ` has no duplicates. -/
theorem nodup_survivingTangentTail {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S) :
    (survivingTangentTail tc Δ).Nodup := by
  unfold survivingTangentTail
  split_ifs with h
  · exact List.nodup_nil
  · have hnodup_ge : (geSources Δ tc.tangent).Nodup := by
      unfold geSources
      apply List.Nodup.map _ (nodup_geIndices Δ tc.tangent)
      intro k₁ k₂ heq
      ext
      exact (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp heq
    rw [List.nodup_append]
    refine ⟨hnodup_ge.tail, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    have hmem : x ∈ geSources Δ tc.tangent := List.mem_of_mem_tail hx
    simp only [geSources, List.mem_map] at hmem
    rcases hmem with ⟨k, _, rfl⟩
    intro heq
    have hlast : tc.tangentEnd = tc.tangent[tc.tangent.length - 1]'(by
        have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega) :=
      List.getLast_eq_getElem tc.tangent_nonempty
    rw [hlast] at heq
    have hk := (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp heq
    omega

/-- Every vertex in `survivingBranch tc Δ i` belongs to `tc.branches i`. -/
theorem mem_branches_of_mem_survivingBranch {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (i : Fin tc.numCycles) {x : S} (hx : x ∈ survivingBranch tc Δ i) :
    x ∈ tc.branches i := by
  unfold survivingBranch geSources at hx
  rw [← List.map_tail] at hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨k, hk, rfl⟩
  have hge_ne : geIndices Δ (tc.branchPath i) ≠ [] := by
    intro hemp; rw [hemp] at hk; simp at hk
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
  have hlt0 : ((geIndices Δ (tc.branchPath i))[0]'(List.length_pos_of_ne_nil hge_ne)) < k := by
    have h1 := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ (tc.branchPath i))
      0 (idx + 1) (List.length_pos_of_ne_nil hge_ne) (by rw [List.length_tail] at hidx; omega)
      (by omega)
    have ht : (geIndices Δ (tc.branchPath i)).tail[idx]'hidx =
        (geIndices Δ (tc.branchPath i))[idx + 1]'(by rw [List.length_tail] at hidx; omega) :=
      List.getElem_tail (i := idx) (h := hidx)
    rw [← ht, hget] at h1
    exact h1
  have hkpos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt0
  have hlen := tc.length_branchPath i
  have hklt : k.val - 1 < (tc.branches i).length := by have := k.isLt; omega
  have hsub : k.val - 1 + 1 = k.val := by omega
  have hg := tc.branchPath_getElem_succ i hklt
  simp only [hsub] at hg
  rw [hg]
  exact List.getElem_mem hklt

/-- `survivingBranch tc Δ i` has no duplicates. -/
theorem nodup_survivingBranch {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (i : Fin tc.numCycles) : (survivingBranch tc Δ i).Nodup := by
  unfold survivingBranch geSources
  rw [← List.map_tail]
  have hnd : (geIndices Δ (tc.branchPath i)).tail.Nodup :=
    (nodup_geIndices Δ (tc.branchPath i)).tail
  refine List.Nodup.map_on ?_ hnd
  intro k₁ hk₁ k₂ hk₂ heq
  have hpos : ∀ k ∈ (geIndices Δ (tc.branchPath i)).tail, 0 < k.val := by
    intro k hk
    have hge_ne : geIndices Δ (tc.branchPath i) ≠ [] := by
      intro hemp; rw [hemp] at hk; simp at hk
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
    have h1 := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ (tc.branchPath i))
      0 (idx + 1) (List.length_pos_of_ne_nil hge_ne) (by rw [List.length_tail] at hidx; omega)
      (by omega)
    have ht : (geIndices Δ (tc.branchPath i)).tail[idx]'hidx =
        (geIndices Δ (tc.branchPath i))[idx + 1]'(by rw [List.length_tail] at hidx; omega) :=
      List.getElem_tail (i := idx) (h := hidx)
    rw [← ht, hget] at h1
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  have hp1 := hpos k₁ hk₁
  have hp2 := hpos k₂ hk₂
  have hlen := tc.length_branchPath i
  have hlt1 : k₁.val - 1 < (tc.branches i).length := by have := k₁.isLt; omega
  have hlt2 : k₂.val - 1 < (tc.branches i).length := by have := k₂.isLt; omega
  have hsub1 : k₁.val - 1 + 1 = k₁.val := by omega
  have hsub2 : k₂.val - 1 + 1 = k₂.val := by omega
  have hg1 := tc.branchPath_getElem_succ i hlt1
  have hg2 := tc.branchPath_getElem_succ i hlt2
  simp only [hsub1] at hg1
  simp only [hsub2] at hg2
  rw [hg1, hg2] at heq
  have hinj := (List.Nodup.getElem_inj_iff (tc.branches_nodup i)).mp heq
  ext
  omega

/-- Exact cardinality of `survivingNonCentral tc Δ`: `Fintype.card S - ltEdgeCount F Δ - 1`. -/
theorem card_survivingNonCentral {S : Type u} {A : Type v} [Fintype S] [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd) :
    (survivingNonCentral tc Δ).card + 1 + ltEdgeCount F Δ = Fintype.card S := by
  unfold survivingNonCentral
  have hdisjTB : Disjoint (survivingTangentTail tc Δ).toFinset
      (Finset.univ.biUnion fun i : Fin tc.numCycles ↦ (survivingBranch tc Δ i).toFinset) := by
    rw [Finset.disjoint_left]
    intro x hxt hxb
    simp only [List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hxt hxb
    rcases hxb with ⟨i, hi⟩
    exact tc.tangent_disjoint_branch i x (mem_tangent_of_mem_survivingTangentTail tc Δ hxt)
      (mem_branches_of_mem_survivingBranch tc Δ i hi)
  have hdisjB : Set.PairwiseDisjoint (Finset.univ : Finset (Fin tc.numCycles))
      (fun i : Fin tc.numCycles ↦ (survivingBranch tc Δ i).toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [List.mem_toFinset] at hxi hxj
    exact tc.branches_pairwise_disjoint i j hij x
      (mem_branches_of_mem_survivingBranch tc Δ i hxi)
      (mem_branches_of_mem_survivingBranch tc Δ j hxj)
  rw [Finset.card_union_of_disjoint hdisjTB, Finset.card_biUnion hdisjB,
    List.toFinset_card_of_nodup (nodup_survivingTangentTail tc Δ),
    length_survivingTangentTail tc Δ]
  have hBsum : ∑ i : Fin tc.numCycles, (survivingBranch tc Δ i).toFinset.card =
      ∑ i : Fin tc.numCycles, ((tc.branches i).length - tc.branchLtCount Δ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.toFinset_card_of_nodup (nodup_survivingBranch tc Δ i),
      length_survivingBranch tc Δ htan i]
  rw [hBsum, tc.card_eq, tc.ltEdgeCount_eq Δ]
  have htle : tc.tangentLtCount Δ ≤ tc.tangentLength := pathLtCount_le Δ tc.tangent
  have htpos : 1 ≤ tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
  have hsum_add :
      (∑ i : Fin tc.numCycles, ((tc.branches i).length - tc.branchLtCount Δ i)) +
        (∑ i : Fin tc.numCycles, tc.branchLtCount Δ i) =
      ∑ i : Fin tc.numCycles, (tc.branches i).length := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hble := branchLtCount_le_length tc Δ htan i
    omega
  rw [tc.tangentLength_eq] at htle ⊢
  omega

/-! ### Valid-path helpers and `cyclePathEquiv` -/

/-- Every entry `tc.tangent[k + 1]` is distinct from `tc.central`. -/
theorem tangent_noncentral {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (k : ℕ) (hk : k + 1 < tc.tangent.length) :
    tc.tangent[k + 1]'hk ≠ tc.central := by
  intro heq
  have h0 : tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty) = tc.central :=
    (List.head_eq_getElem tc.tangent_nonempty).symm
  have := (List.Nodup.getElem_inj_iff tc.tangent_nodup).mp (heq.trans h0.symm)
  omega

/-- The unique predecessor of `tc.tangent[k + 1]` is `tc.tangent[k]`. -/
theorem tangent_pred {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (k : ℕ) (hk : k + 1 < tc.tangent.length) :
    tc.uniquePred (tc.tangent[k + 1]'hk) (tangent_noncentral tc k hk) =
      tc.tangent[k]'(by omega) := by
  symm
  rw [← tc.influences_noncentral_iff (tangent_noncentral tc k hk), ← interactionDigraph_adj,
    tc.adj_iff_branchPath]
  left
  rw [pathEdge_iff]
  exact ⟨k, hk, rfl, rfl⟩

/-- Prefix `tc.tangentEnd :: tc.branches i` of `branchPath i` omitting the final `central`. -/
@[expose]
def branchPrefix {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (i : Fin tc.numCycles) : List S :=
  tc.tangentEnd :: tc.branches i

/-- Explicit cons formula for `branchPrefix`. -/
theorem branchPrefix_eq {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    branchPrefix tc i = tc.tangentEnd :: tc.branches i :=
  rfl

/-- Length of `branchPrefix tc i` is `(tc.branches i).length + 1`. -/
theorem length_branchPrefix {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (i : Fin tc.numCycles) :
    (branchPrefix tc i).length = (tc.branches i).length + 1 := by
  simp [branchPrefix]

/-- Entry `k` of `branchPrefix tc i` matches entry `k` of `tc.branchPath i`. -/
theorem branchPrefix_getElem {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (i : Fin tc.numCycles) {k : ℕ}
    (hk : k < (branchPrefix tc i).length) :
    (branchPrefix tc i)[k]'hk =
      (tc.branchPath i)[k]'(by rw [tc.length_branchPath, length_branchPrefix] at *; omega) := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hlt : k' < (tc.branches i).length := by rw [length_branchPrefix] at hk; omega
    simp [branchPrefix, tc.branchPath_getElem_succ i hlt]

/-- Every entry `(branchPrefix tc i)[k + 1]` is distinct from `tc.central`. -/
theorem branchPrefix_noncentral {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (i : Fin tc.numCycles) (k : ℕ)
    (hk : k + 1 < (branchPrefix tc i).length) :
    (branchPrefix tc i)[k + 1]'hk ≠ tc.central := by
  intro heq
  have hlt : k < (tc.branches i).length := by rw [length_branchPrefix] at hk; omega
  have hmem : (branchPrefix tc i)[k + 1]'hk ∈ tc.branches i := by
    simp [branchPrefix]
  rw [heq] at hmem
  exact tc.central_notMem_branch i hmem

/-- The unique predecessor of `(branchPrefix tc i)[k + 1]` is `(branchPrefix tc i)[k]`. -/
theorem branchPrefix_pred {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (i : Fin tc.numCycles) (k : ℕ)
    (hk : k + 1 < (branchPrefix tc i).length) :
    tc.uniquePred ((branchPrefix tc i)[k + 1]'hk) (branchPrefix_noncentral tc i k hk) =
      (branchPrefix tc i)[k]'(by omega) := by
  symm
  rw [← tc.influences_noncentral_iff (branchPrefix_noncentral tc i k hk), ← interactionDigraph_adj,
    tc.adj_iff_branchPath]
  right
  have hlen := length_branchPrefix tc i
  refine ⟨i, (pathEdge_iff _ _ _).mpr ⟨k, by rw [tc.length_branchPath]; omega, ?_, ?_⟩⟩
  · exact (branchPrefix_getElem tc i (by omega)).symm
  · exact (branchPrefix_getElem tc i hk).symm

/-- Composition of all non-central edge bijections along cycle `i` (from `tc.central` through
`tc.tangent` and `tc.branches i` to `tc.branchLast i`). -/
@[expose]
noncomputable def cyclePathEquiv {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective) (i : Fin tc.numCycles) : A ≃ A :=
  let tEq : A ≃ A :=
    pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (tc.tangent.length - 1)
      (by have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega)
  let bEq : A ≃ A :=
    pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i) (tc.branches i).length
      (by rw [length_branchPrefix]; omega)
  tEq.trans bEq

/-- Composition formula for `cyclePathEquiv` into tangent and branch `pathEquiv`s. -/
theorem cyclePathEquiv_eq {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective) (i : Fin tc.numCycles) :
    cyclePathEquiv tc hbij i =
      (pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (tc.tangent.length - 1)
        (by have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega)).trans
      (pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i) (tc.branches i).length
        (by rw [length_branchPrefix]; omega)) :=
  rfl

end Papers.arxiv_2304_13550

end
