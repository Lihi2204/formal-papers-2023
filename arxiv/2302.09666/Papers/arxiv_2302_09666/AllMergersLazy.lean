module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_09666.AllMergers
public import Papers.arxiv_2302_09666.AllMergersExtend

/-!
# Lazy Linear-Time Four-Pass All-Mergers Algorithm

Formalization of the lazy flag-based linear-time refinement of Algorithm 7 (`\label{alg:xxx}`,
Section 6, lines 2019–2038) from `arXiv:2302.09666v1`, proved under standard Lean axioms.

## Main declarations

* `LazyState`, `realizeLazy`, `mem_realizeLazy_iff`, `upChase`, `flushDown1`, `flushDown3`,
  `LazyPassList`, `LazyPass1Step`–`LazyPass4Step`, `LazyAllMergersRun`, `LazyAllMergers`.
* `length_sortedNodes_eq`, `length_sortedNodes_le`, `lazyPassList_bound`,
  `lazyAllMergers_upChaseSteps_le`, `lazyAllMergers_flags_card_le`,
  `lazyAllMergers_iff_algAllMergers`, `lazyAllMergers_iff_isMerger`.

## Source correspondence

* `\label{alg:xxx}` (Section 6, lines 2019–2038): `LazyState`, `realizeLazy`, `upChase`,
  `flushDown1`, `flushDown3`, `LazyPass1Step`–`LazyPass4Step`, `LazyAllMergers`,
  `lazyAllMergers_iff_algAllMergers`, `lazyAllMergers_upChaseSteps_le`,
  `lazyAllMergers_flags_card_le`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### Lazy Linear-Time Four-Pass All-Mergers Algorithm (Section 6, lines 2019–2038) -/

/-- State of the lazy four-pass Algorithm 7 (`\label{alg:xxx}`, lines 2019–2038), tracking
surviving commands together with upward and delayed downward deletion flags. -/
@[ext] structure LazyState (N C : Type*) where
  /-- Surviving commands not yet eagerly deleted. -/
  cmds : Finset (Cmd N C)
  /-- Nodes where upward destructor deletions have already been performed. -/
  upFlag : Finset N
  /-- Nodes whose strict descendants with non-empty output are flagged for lazy deletion. -/
  downNonEmpty : Finset N
  /-- Nodes whose strict descendants with empty input and non-empty output are flagged. -/
  downCons : Finset N

/-- Logical command set represented by a `LazyState`, applying any delayed downward flags. -/
noncomputable def realizeLazy {N C : Type*} [ForestNamespace N]
    (st : LazyState N C) : Finset (Cmd N C) := by
  classical
  exact st.cmds.filter fun τ ↦
    ¬ (∃ q ∈ st.downNonEmpty, IsProperAncestor q τ.node ∧ τ.output ≠ .empty) ∧
    ¬ (∃ q ∈ st.downCons, IsProperAncestor q τ.node ∧ τ.input = .empty ∧ τ.output ≠ .empty)

@[simp] theorem mem_realizeLazy_iff {N C : Type*} [ForestNamespace N] {st : LazyState N C}
    {τ : Cmd N C} :
    τ ∈ realizeLazy st ↔ τ ∈ st.cmds ∧
      ¬ (∃ q ∈ st.downNonEmpty, IsProperAncestor q τ.node ∧ τ.output ≠ .empty) ∧
      ¬ (∃ q ∈ st.downCons,
        IsProperAncestor q τ.node ∧ τ.input = .empty ∧ τ.output ≠ .empty) := by
  unfold realizeLazy; convert Finset.mem_filter

private lemma not_exists_insert_iff {N : Type*} [DecidableEq N] {n : N} {fl : Finset N}
    {P : N → Prop} : (¬ ∃ q ∈ insert n fl, P q) ↔ ¬ P n ∧ ¬ ∃ q ∈ fl, P q := by
  simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left, not_or]

/-- Eagerly performs upward destructor deletions along `upMap U` starting at `cand`, halting at
any node already in `st.upFlag`. Returns the updated state and flag checks performed. -/
noncomputable def upChase {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (cand : Option N) (st : LazyState N C) : LazyState N C × ℕ :=
  match cand with
  | none => (st, 0)
  | some p => if p ∈ st.upFlag then (st, 1) else
      let res := upChase U (upMap U p) { st with
        cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = p ∧ τ.input = .dir ∧ τ.output ≠ .dir)
        upFlag := insert p st.upFlag }
      (res.1, res.2 + 1)
termination_by match cand with | none => 0 | some p => depth p + 1
decreasing_by exact upMap_decreasing

@[simp] theorem upChase_none {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (st : LazyState N C) : upChase U none st = (st, 0) := by rw [upChase]

theorem upChase_some {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (p : N) (st : LazyState N C) :
    upChase U (some p) st = if p ∈ st.upFlag then (st, 1) else
      let res := upChase U (upMap U p) { st with
        cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = p ∧ τ.input = .dir ∧ τ.output ≠ .dir)
        upFlag := insert p st.upFlag }
      (res.1, res.2 + 1) := by conv_lhs => rw [upChase]

theorem upChase_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (cand : Option N) (st : LazyState N C) :
    upChase U cand st = match cand with
      | none => (st, 0)
      | some p => if p ∈ st.upFlag then (st, 1) else
          let res := upChase U (upMap U p) { st with
            cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = p ∧ τ.input = .dir ∧ τ.output ≠ .dir)
            upFlag := insert p st.upFlag }
          (res.1, res.2 + 1) :=
  match cand with | none => upChase_none U st | some p => upChase_some U p st

private lemma upChase_spec {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) : ∀ (cand : Option N) (st : LazyState N C),
      let r := upChase U cand st
      r.1.upFlag = algFilterUpMark U cand st.upFlag ∧ r.2 = algFilterUpMarkSteps U cand st.upFlag
      ∧ r.1.downNonEmpty = st.downNonEmpty ∧ r.1.downCons = st.downCons ∧
      ∀ τ, τ ∈ r.1.cmds ↔ τ ∈ st.cmds ∧
        ¬ (τ.node ∈ r.1.upFlag \ st.upFlag ∧ τ.input = .dir ∧ τ.output ≠ .dir) :=
  upMap_rec U (fun _ ↦ by simp [upChase_none, algFilterUpMark_none, algFilterUpMarkSteps_none])
    fun p ih st ↦ by
      rw [upChase_some, algFilterUpMark_some, algFilterUpMarkSteps_some]
      split_ifs with hp; · simp
      obtain ⟨hup, hstep, hne, hcons, hcmds⟩ := ih _
      have hs := subset_algFilterUpMark U (upMap U p) (insert p st.upFlag)
        (Finset.mem_insert_self _ _)
      refine ⟨hup, by dsimp only at hstep ⊢; omega, hne, hcons, fun τ ↦ ?_⟩
      rw [hcmds τ]; dsimp only; rw [Finset.mem_filter, hup]
      by_cases hτp : τ.node = p <;> simp [hτp, Finset.mem_sdiff, Finset.mem_insert, hs, hp]

private def CoreInv {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (st : LazyState N C) : Prop :=
  st.cmds ⊆ U ∧ UpFlagClosed U st.upFlag ∧ st.upFlag ⊆ U.image Cmd.node ∧
  (∀ τ ∈ st.cmds, τ.node ∈ st.upFlag → ¬ (τ.input = .dir ∧ τ.output ≠ .dir)) ∧
  st.downNonEmpty ⊆ U.image Cmd.node ∧ st.downCons ⊆ U.image Cmd.node

private lemma coreInv_mk {N C : Type*} [ForestNamespace N] [DecidableEq N] {U : Finset (Cmd N C)}
    {st : LazyState N C} (h : CoreInv U st) {cmds' : Finset (Cmd N C)} (hsub : cmds' ⊆ st.cmds)
    {ne' c' : Finset N} (hne : ne' ⊆ U.image Cmd.node) (hc : c' ⊆ U.image Cmd.node) :
    CoreInv U { st with cmds := cmds', downNonEmpty := ne', downCons := c' } :=
  ⟨hsub.trans h.1, h.2.1, h.2.2.1, fun τ hτ ↦ h.2.2.2.1 τ (hsub hτ), hne, hc⟩

private lemma coreInv_filter_ne {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {st : LazyState N C} (h : CoreInv U st) (n : N) (w : Cmd N C)
    {ne' c' : Finset N} (hne : ne' ⊆ U.image Cmd.node) (hc : c' ⊆ U.image Cmd.node) :
    CoreInv U { st with cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w),
                          downNonEmpty := ne', downCons := c' } :=
  coreInv_mk h (Finset.filter_subset _ _) hne hc

private lemma insert_ite_subset {α : Type*} [DecidableEq α] {x : α} {s t : Finset α}
    (hx : x ∈ t) (hs : s ⊆ t) (p : Prop) [Decidable p] : (if p then insert x s else s) ⊆ t := by
  split_ifs; exacts [Finset.insert_subset hx hs, hs]

private lemma upChase_preserves {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {cand : Option N} {st : LazyState N C} (hcore : CoreInv U st)
    (hcand : ∀ q, cand = some q → q ∈ U.image Cmd.node) :
    let res := upChase U cand st
    CoreInv U res.1 ∧ res.1.downNonEmpty = st.downNonEmpty ∧ res.1.downCons = st.downCons ∧
      res.1.cmds ⊆ st.cmds ∧ st.upFlag ⊆ res.1.upFlag ∧
      res.2 ≤ (res.1.upFlag.card - st.upFlag.card) + 1 ∧
      (∀ τ, τ ∈ realizeLazy res.1 ↔ τ ∈ realizeLazy st ∧
        ¬ (∃ q, cand = some q ∧ IsAncestor τ.node q ∧ τ.input = .dir ∧ τ.output ≠ .dir)) := by
  obtain ⟨hU, hcl, hsub, hnd, hneU, hcU⟩ := hcore
  obtain ⟨hup, hstep, hne, hcons, hcmds⟩ := upChase_spec U cand st
  have hsubC : (upChase U cand st).1.cmds ⊆ st.cmds := fun τ hτ ↦ ((hcmds τ).mp hτ).1
  have hnd' τ (hτ : τ ∈ (upChase U cand st).1.cmds)
      (hfl : τ.node ∈ (upChase U cand st).1.upFlag) : ¬ (τ.input = .dir ∧ τ.output ≠ .dir) :=
    if h0 : τ.node ∈ st.upFlag then hnd τ (hsubC hτ) h0
    else ((hcmds τ).mp hτ).2 ∘ (⟨Finset.mem_sdiff.mpr ⟨hfl, h0⟩, ·⟩)
  have hmem {τ} (hτ : τ ∈ st.cmds) := hup ▸ mem_algFilterUpMark_iff cand _ hcl hcand _
    (Finset.mem_image_of_mem Cmd.node (hU hτ))
  refine ⟨⟨hsubC.trans hU, hup ▸ upFlagClosed_of_algFilterUpMark U cand _ hcl,
      hup ▸ algFilterUpMark_subset_image U cand _ hsub hcand, hnd', hne ▸ hneU, hcons ▸ hcU⟩,
    hne, hcons, hsubC, hup ▸ subset_algFilterUpMark U cand _,
    hstep ▸ hup ▸ algFilterUpMarkSteps_le U cand _, fun τ ↦ ?_⟩
  rw [mem_realizeLazy_iff, mem_realizeLazy_iff, hne, hcons]
  refine ⟨fun ⟨hτ, h1, h2⟩ ↦ ⟨⟨hsubC hτ, h1, h2⟩, fun ⟨q, hq, ha, hi, ho⟩ ↦
      hnd' τ hτ ((hmem (hsubC hτ)).mpr (.inr ⟨q, hq, ha⟩)) ⟨hi, ho⟩⟩,
    fun ⟨⟨hτ, h1, h2⟩, hno⟩ ↦ ⟨(hcmds τ).mpr ⟨hτ, fun ⟨hsd, hi, ho⟩ ↦
      let ⟨hf', hn⟩ := Finset.mem_sdiff.mp hsd
      ((hmem hτ).mp hf').elim hn fun ⟨q, hq, ha⟩ ↦ hno ⟨q, hq, ha, hi, ho⟩⟩, h1, h2⟩⟩

/-- Top-down lazy downward-flag flush in Pass 1: if `upMap U n` is flagged in `downNonEmpty`,
marks `n` in `downNonEmpty` and deletes non-empty-output commands at `n`. -/
noncomputable def flushDown1 {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st : LazyState N C) : LazyState N C :=
  let hit : Bool := match upMap U n with | none => false | some p => decide (p ∈ st.downNonEmpty)
  if hit then { st with cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ.output ≠ .empty)
                        downNonEmpty := insert n st.downNonEmpty } else st

theorem flushDown1_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st : LazyState N C) :
    flushDown1 U n st =
      let hit : Bool :=
        match upMap U n with | none => false | some p => decide (p ∈ st.downNonEmpty)
      if hit then { st with cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ.output ≠ .empty)
                            downNonEmpty := insert n st.downNonEmpty }
      else st := by unfold flushDown1; rfl

/-- Top-down lazy downward-flag flush in Pass 3: propagates `downNonEmpty` (from Pass 2) and
`downCons` from `upMap U n` to `n` and deletes flagged commands at `n`. -/
noncomputable def flushDown3 {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st : LazyState N C) : LazyState N C :=
  let hitNE : Bool :=
    match upMap U n with | none => false | some p => decide (p ∈ st.downNonEmpty)
  let hitC : Bool := match upMap U n with | none => false | some p => decide (p ∈ st.downCons)
  { st with
    cmds := st.cmds.filter fun τ ↦ ¬ (hitNE = true ∧ τ.node = n ∧ τ.output ≠ .empty) ∧
      ¬ (hitC = true ∧ τ.node = n ∧ τ.input = .empty ∧ τ.output ≠ .empty)
    downNonEmpty := if hitNE then insert n st.downNonEmpty else st.downNonEmpty
    downCons := if hitC then insert n st.downCons else st.downCons }

theorem flushDown3_def {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st : LazyState N C) :
    flushDown3 U n st =
      let hitNE : Bool :=
        match upMap U n with | none => false | some p => decide (p ∈ st.downNonEmpty)
      let hitC : Bool := match upMap U n with | none => false | some p => decide (p ∈ st.downCons)
      { st with
        cmds := st.cmds.filter fun τ ↦ ¬ (hitNE = true ∧ τ.node = n ∧ τ.output ≠ .empty) ∧
          ¬ (hitC = true ∧ τ.node = n ∧ τ.input = .empty ∧ τ.output ≠ .empty)
        downNonEmpty := if hitNE then insert n st.downNonEmpty else st.downNonEmpty
        downCons := if hitC then insert n st.downCons else st.downCons } := by
  unfold flushDown3; rfl

private lemma flush_flag_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (U : Finset (Cmd N C)) (fl : Finset N) (n m : N) (Q : Prop) {hit : Bool}
    (hhit : hit = true → ∃ p, upMap U n = some p ∧ p ∈ fl) :
    (¬ (hit = true ∧ m = n ∧ Q) ∧
      ¬ ∃ q ∈ (if hit = true then insert n fl else fl), IsProperAncestor q m ∧ Q) ↔
      ¬ ∃ q ∈ fl, IsProperAncestor q m ∧ Q := by
  by_cases h : hit = true; swap; · simp [h]
  obtain ⟨p, hup, hp⟩ := hhit h; have hpn := (upMap_eq_some_iff.mp hup).2.1
  simp only [h, ↓reduceIte, true_and, not_exists_insert_iff]
  exact ⟨(·.2.2), fun hq ↦ ⟨fun ⟨e, hQ⟩ ↦ hq ⟨p, hp, e ▸ hpn, hQ⟩,
    fun ⟨ha, hQ⟩ ↦ hq ⟨p, hp, isProperAncestor_trans hpn ha, hQ⟩, hq⟩⟩

private lemma coreInv_flushDown1 {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {st : LazyState N C} (hn : n ∈ U.image Cmd.node)
    (h : CoreInv U st) :
    CoreInv U (flushDown1 U n st) ∧ (flushDown1 U n st).upFlag = st.upFlag ∧
      (flushDown1 U n st).cmds ⊆ st.cmds ∧ (flushDown1 U n st).downCons = st.downCons ∧
      realizeLazy (flushDown1 U n st) = realizeLazy st := by
  rw [flushDown1_def]; dsimp only; split_ifs with hh
  · refine ⟨coreInv_mk h (Finset.filter_subset _ _) (Finset.insert_subset hn h.2.2.2.2.1)
        h.2.2.2.2.2, rfl, Finset.filter_subset _ _, rfl, ?_⟩
    ext τ
    have hτ := flush_flag_iff U st.downNonEmpty n τ.node (τ.output ≠ .empty) (hit := true)
      fun _ ↦ upMap_hit_props.mp hh
    simp only [true_and, ↓reduceIte] at hτ
    simp only [mem_realizeLazy_iff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, hτ.mp ⟨h2, h3⟩, h4⟩
    · rintro ⟨h1, h2, h4⟩; obtain ⟨h2', h3'⟩ := hτ.mpr h2; exact ⟨⟨h1, h2'⟩, h3', h4⟩
  · exact ⟨h, rfl, Finset.Subset.rfl, rfl, rfl⟩

private lemma coreInv_flushDown3 {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {st : LazyState N C} (hn : n ∈ U.image Cmd.node)
    (h : CoreInv U st) :
    CoreInv U (flushDown3 U n st) ∧ (flushDown3 U n st).upFlag = st.upFlag ∧
      (flushDown3 U n st).cmds ⊆ st.cmds ∧ realizeLazy (flushDown3 U n st) = realizeLazy st := by
  rw [flushDown3_def]; dsimp only
  refine ⟨coreInv_mk h (Finset.filter_subset _ _) (insert_ite_subset hn h.2.2.2.2.1 _)
      (insert_ite_subset hn h.2.2.2.2.2 _), rfl, Finset.filter_subset _ _, ?_⟩
  ext τ; simp only [mem_realizeLazy_iff, Finset.mem_filter,
    ← flush_flag_iff U st.downNonEmpty n τ.node _ upMap_hit_props.mp,
    ← flush_flag_iff U st.downCons n τ.node _ upMap_hit_props.mp]; tauto

private def DownFlushed {N C : Type*} [ForestNamespace N] [DecidableEq N] (U : Finset (Cmd N C))
    (rem : List N) (fl : Finset N) (P : Cmd N C → Prop) (cmds : Finset (Cmd N C)) : Prop :=
  (∀ q ∈ fl, ∀ m ∈ U.image Cmd.node, m ∉ rem → IsProperAncestor q m → m ∈ fl) ∧
  ∀ τ ∈ cmds, τ.node ∉ rem → ∀ q ∈ fl, IsProperAncestor q τ.node → P τ

private lemma downFlushed_sortedNodes {N C : Type*} [ForestNamespace N] [LinearOrder N]
    {U cmds : Finset (Cmd N C)} (hcmdsU : cmds ⊆ U) (fl : Finset N) (P : Cmd N C → Prop) :
    DownFlushed U (sortedNodes U) fl P cmds :=
  ⟨fun _ _ _ hm hn _ ↦ absurd (mem_sortedNodes.mpr (Finset.mem_image.mp hm)) hn,
    fun τ hτ hn _ _ _ ↦ absurd (mem_sortedNodes.mpr ⟨τ, hcmdsU hτ, rfl⟩) hn⟩

private lemma downFlushed_mono {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {rem : List N} {fl : Finset N} {P : Cmd N C → Prop}
    {cmds cmds' : Finset (Cmd N C)} (hsub : cmds' ⊆ cmds) (hdf : DownFlushed U rem fl P cmds) :
    DownFlushed U rem fl P cmds' := ⟨hdf.1, fun τ hτ ↦ hdf.2 τ (hsub hτ)⟩

private lemma mem_realizeLazy_iff_of_not_mem {N C : Type*} [ForestNamespace N] [DecidableEq N]
    {U : Finset (Cmd N C)} {rem : List N} {st : LazyState N C}
    (hne : DownFlushed U rem st.downNonEmpty (fun τ ↦ τ.output = .empty) st.cmds)
    (hc : DownFlushed U rem st.downCons (fun τ ↦ ¬ (τ.input = .empty ∧ τ.output ≠ .empty))
      st.cmds) {τ : Cmd N C} (hτr : τ.node ∉ rem) : τ ∈ realizeLazy st ↔ τ ∈ st.cmds :=
  ⟨fun h ↦ (mem_realizeLazy_iff.mp h).1, fun hτ ↦ mem_realizeLazy_iff.mpr ⟨hτ,
    fun ⟨q, hq, ha, ho⟩ ↦ ho (hne.2 τ hτ hτr q hq ha),
    fun ⟨q, hq, ha, hi, ho⟩ ↦ hc.2 τ hτ hτr q hq ha ⟨hi, ho⟩⟩⟩

private def UpperSuffix {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C))
    (rem : List N) : Prop := rem.Pairwise (· < ·) ∧ (∀ x ∈ rem, x ∈ U.image Cmd.node) ∧
  ∀ m ∈ U.image Cmd.node, m ∉ rem → ∀ r ∈ rem, m < r

private lemma upperSuffix_sortedNodes {N C : Type*} [LinearOrder N]
    (U : Finset (Cmd N C)) : UpperSuffix U (sortedNodes U) :=
  ⟨pairwise_lt_sortedNodes U, fun _ hx ↦ let ⟨σ, hσ, h⟩ := mem_sortedNodes.mp hx
      Finset.mem_image.mpr ⟨σ, hσ, h⟩,
    fun _ hm hn _ _ ↦ absurd (mem_sortedNodes.mpr (Finset.mem_image.mp hm)) hn⟩

private lemma upperSuffix_tail {N C : Type*} [LinearOrder N]
    {U : Finset (Cmd N C)} {n : N} {suf : List N} (hs : UpperSuffix U (n :: suf)) :
    UpperSuffix U suf :=
  ⟨hs.1.tail, fun x hx ↦ hs.2.1 x (List.mem_cons_of_mem _ hx), fun m hm hms r hr ↦
    if hmn : m = n then hmn ▸ (List.pairwise_cons.mp hs.1).1 r hr
    else hs.2.2 m hm (fun h ↦ (List.mem_cons.mp h).elim hmn hms) r (List.mem_cons_of_mem _ hr)⟩

private lemma downFlushed_insert_ite {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] {U : Finset (Cmd N C)} {n : N} {suf : List N} {fl : Finset N}
    {P : Cmd N C → Prop} {cmds cmds' : Finset (Cmd N C)} (hsuf : UpperSuffix U (n :: suf))
    (hcmds'U : cmds' ⊆ U) (hcmds' : cmds' ⊆ cmds) (hdf : DownFlushed U suf fl P cmds)
    (b : Prop) [Decidable b] : DownFlushed U suf (if b then insert n fl else fl) P cmds' := by
  split_ifs; swap; · exact downFlushed_mono hcmds' hdf
  have hne {m : N} (hm : m ∈ U.image Cmd.node) (hms : m ∉ suf) (hnm : IsProperAncestor n m) :
      False := not_lt_of_gt (IsLexConsistent.lt_of_isProperAncestor hnm) (hsuf.2.2 m hm
    (fun h ↦ (List.mem_cons.mp h).elim (fun e ↦ isProperAncestor_irrefl _ (e ▸ hnm)) hms)
    n List.mem_cons_self)
  exact ⟨fun q hq m hm hms hqm ↦ (Finset.mem_insert.mp hq).elim (fun e ↦ absurd (e ▸ hqm)
      (hne hm hms)) fun hqf ↦ Finset.mem_insert_of_mem (hdf.1 q hqf m hm hms hqm),
    fun τ hτ hτs q hq hqτ ↦ (Finset.mem_insert.mp hq).elim
      (fun e ↦ absurd (e ▸ hqτ) (hne (Finset.mem_image_of_mem Cmd.node (hcmds'U hτ)) hτs))
      fun hqf ↦ hdf.2 τ (hcmds' hτ) hτs q hqf hqτ⟩

private lemma downFlushed_flush {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] {U : Finset (Cmd N C)} {n : N} {suf : List N} {fl : Finset N}
    {P : Cmd N C → Prop} {cmds cmds' : Finset (Cmd N C)} (hsuf : UpperSuffix U (n :: suf))
    (hfl : fl ⊆ U.image Cmd.node) (hcmdsU : cmds ⊆ U) (hcmds' : cmds' ⊆ cmds)
    (hspec : (match upMap U n with | none => false | some p => decide (p ∈ fl)) = true →
      ∀ τ ∈ cmds', τ.node = n → P τ) (hdf : DownFlushed U (n :: suf) fl P cmds) :
    DownFlushed U suf (if (match upMap U n with | none => false | some p => decide (p ∈ fl))
      then insert n fl else fl) P cmds' := by
  let hit : Bool := match upMap U n with | none => false | some p => decide (p ∈ fl)
  have hcase {m} (hmU : m ∈ U.image Cmd.node) (hms : m ∉ suf) q
      (hq : q ∈ if hit then insert n fl else fl) (hqm : IsProperAncestor q m) :
      (m = n ∧ hit = true) ∨ (m ≠ n ∧ q ∈ fl ∧ m ∉ n :: suf) := by
    by_cases hmn : m = n
    · refine .inl ⟨hmn, ?_⟩; split_ifs at hq with hh; · exact hh
      obtain ⟨p, hup, hpU, hpn, hqp⟩ :=
        exists_upMap_of_mem_of_isProperAncestor (hfl hq) (hmn ▸ hqm)
      have hp : p ∈ fl := (isAncestor_iff_isProperAncestor_or_eq.mp hqp).elim (fun hqp' ↦
        hdf.1 q hq p hpU (fun hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ isProperAncestor_irrefl _
          (e ▸ hpn)) fun hpr ↦ not_lt_of_gt (IsLexConsistent.lt_of_isProperAncestor hpn)
            ((List.pairwise_cons.mp hsuf.1).1 p hpr)) hqp') (· ▸ hq)
      simp [hit, hup, hp]
    · refine .inr ⟨hmn, ?_, fun h ↦ hms ((List.mem_cons.mp h).resolve_left hmn)⟩
      split_ifs at hq; exacts [(Finset.mem_insert.mp hq).resolve_left fun e ↦ not_lt_of_gt
        (IsLexConsistent.lt_of_isProperAncestor (e ▸ hqm)) (hsuf.2.2 m hmU
          (fun h ↦ (List.mem_cons.mp h).elim hmn hms) n List.mem_cons_self), hq]
  refine ⟨fun q hq m hmU hms hqm ↦ (hcase hmU hms q hq hqm).elim
      (fun ⟨e, hh⟩ ↦ by subst e; rw [ite_eq_left_iff.mpr fun h ↦ absurd hh h]; simp)
      (fun ⟨_, hqf, hmns⟩ ↦ by
        have hm := hdf.1 q hqf m hmU hmns hqm
        split_ifs; exacts [Finset.mem_insert_of_mem hm, hm]),
    fun τ hτ hτs q hq hqτ ↦ (hcase (Finset.mem_image_of_mem Cmd.node (hcmdsU (hcmds' hτ))) hτs
      q hq hqτ).elim (fun ⟨hτn, hh⟩ ↦ hspec hh τ hτ hτn)
      fun ⟨_, hqf, hτns⟩ ↦ hdf.2 τ (hcmds' hτ) hτns q hqf hqτ⟩

/-- Relational iteration of a lazy pass step along `ns`, accumulating total `upChase` steps. -/
inductive LazyPassList {N C : Type*}
    (step : N → LazyState N C → LazyState N C → ℕ → Prop) :
    List N → LazyState N C → LazyState N C → ℕ → Prop
  | nil (st : LazyState N C) : LazyPassList step [] st st 0
  | cons {n : N} {ns : List N} {st st₁ st₂ : LazyState N C} {k₁ k₂ : ℕ} :
      step n st st₁ k₁ → LazyPassList step ns st₁ st₂ k₂ →
      LazyPassList step (n :: ns) st st₂ (k₁ + k₂)

private lemma lazyPassList_inv_bound {N C : Type*}
    {step : N → LazyState N C → LazyState N C → ℕ → Prop} {Inv : LazyState N C → Prop}
    {Q : N → Prop} (c : ℕ) (hstep : ∀ n st st' k, Q n → Inv st → step n st st' k →
      Inv st' ∧ st.upFlag ⊆ st'.upFlag ∧ k ≤ (st'.upFlag.card - st.upFlag.card) + c) :
    ∀ {ns : List N} {st₀ st : LazyState N C} {k : ℕ}, LazyPassList step ns st₀ st k →
      (∀ n ∈ ns, Q n) → Inv st₀ →
      Inv st ∧ st₀.upFlag ⊆ st.upFlag ∧ k ≤ (st.upFlag.card - st₀.upFlag.card) + c * ns.length
  | _, _, _, _, .nil _, _, h0 => ⟨h0, Finset.Subset.rfl, by simp⟩
  | n :: _, _, _, _, .cons h1 hr, hQ, h0 => by
    obtain ⟨hc1, hs1, hk1⟩ := hstep n _ _ _ (hQ n List.mem_cons_self) h0 h1
    obtain ⟨hc2, hs2, hk2⟩ :=
      lazyPassList_inv_bound c hstep hr (fun m hm ↦ hQ m (List.mem_cons_of_mem n hm)) hc1
    have := Finset.card_le_card hs1; have := Finset.card_le_card hs2
    exact ⟨hc2, hs1.trans hs2, by simp only [List.length_cons, Nat.mul_succ]; omega⟩

/-- Amortized `upChase` step bound for any `LazyPassList` whose steps increase `upFlag`
monotonically and satisfy `k ≤ (st'.upFlag.card - st.upFlag.card) + 1`. -/
theorem lazyPassList_bound {N C : Type*}
    {step : N → LazyState N C → LazyState N C → ℕ → Prop}
    (hstep : ∀ n st st' k, step n st st' k →
      st.upFlag ⊆ st'.upFlag ∧ k ≤ (st'.upFlag.card - st.upFlag.card) + 1)
    {ns : List N} {st₀ st : LazyState N C} {k : ℕ} (hp : LazyPassList step ns st₀ st k) :
    st₀.upFlag ⊆ st.upFlag ∧ k ≤ (st.upFlag.card - st₀.upFlag.card) + ns.length := by
  simpa using (lazyPassList_inv_bound 1 (Inv := fun _ ↦ True) (Q := fun _ ↦ True)
    (fun n st st' k _ _ hs ↦ ⟨trivial, hstep n st st' k hs⟩) hp (fun _ _ ↦ trivial) trivial).2

private lemma coreInv_filter_upChase {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] {U : Finset (Cmd N C)} {st : LazyState N C} {P : Cmd N C → Prop}
    [DecidablePred P] (hc : CoreInv U st) (ne' c' : Finset N) (b : Prop) [Decidable b] (n : N)
    (hne : ne' ⊆ U.image Cmd.node) (hc' : c' ⊆ U.image Cmd.node) :
    let res := upChase U (if b then upMap U n else none)
      { st with cmds := st.cmds.filter P, downNonEmpty := ne', downCons := c' }
    CoreInv U res.1 ∧ st.upFlag ⊆ res.1.upFlag ∧
      res.2 ≤ (res.1.upFlag.card - st.upFlag.card) + 1 :=
  let ⟨h1, _, _, _, h2, h3, _⟩ := upChase_preserves (coreInv_mk hc (Finset.filter_subset _ _)
    hne hc') fun q hq ↦ by split_ifs at hq; exact (upMap_eq_some_iff.mp hq).1
  ⟨h1, h2, h3⟩

/-- Lazy Pass 1 step at node `n`: flushes `downNonEmpty`, resolves `.file` commands at `n`,
optionally marks `n` in `downNonEmpty`, and runs `upChase` for destructors above `n`. -/
def LazyPass1Step {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st st' : LazyState N C) (k : ℕ) : Prop :=
  let st₁ := flushDown1 U n st
  (∃ w ∈ st₁.cmds, w.node = n ∧ w.input.tp = .file ∧
    let st₂ : LazyState N C := { st₁ with
      cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)
      downNonEmpty := if w.output ≠ .dir then insert n st₁.downNonEmpty else st₁.downNonEmpty }
    (st', k) = upChase U (if w.output ≠ .empty then upMap U n else none) st₂) ∨
  ((¬ ∃ σ ∈ st₁.cmds, σ.node = n ∧ σ.input.tp = .file) ∧ st' = st₁ ∧ k = 0)

theorem lazyPass1Step_iff {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {st st' : LazyState N C} {k : ℕ} :
    LazyPass1Step U n st st' k ↔
      let st₁ := flushDown1 U n st
      (∃ w ∈ st₁.cmds, w.node = n ∧ w.input.tp = .file ∧
        let st₂ : LazyState N C := { st₁ with
          cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)
          downNonEmpty :=
            if w.output ≠ .dir then insert n st₁.downNonEmpty else st₁.downNonEmpty }
        (st', k) = upChase U (if w.output ≠ .empty then upMap U n else none) st₂) ∨
      ((¬ ∃ σ ∈ st₁.cmds, σ.node = n ∧ σ.input.tp = .file) ∧ st' = st₁ ∧ k = 0) := Iff.rfl

/-- Lazy Pass 2 step at node `p`: either marks `p` in `downNonEmpty` (delaying downward
deletions to Pass 3) or runs `upChase` from `p` upward. -/
def LazyPass2Step {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (p : N) (st st' : LazyState N C) (k : ℕ) : Prop :=
  (IsType2Parent st.cmds p ∧ ((st' = { st with downNonEmpty := insert p st.downNonEmpty } ∧ k = 0)
    ∨ (st', k) = upChase U (some p) st)) ∨ (¬ IsType2Parent st.cmds p ∧ st' = st ∧ k = 0)

theorem lazyPass2Step_iff {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {p : N} {st st' : LazyState N C} {k : ℕ} :
    LazyPass2Step U p st st' k ↔
      (IsType2Parent st.cmds p ∧
        ((st' = { st with downNonEmpty := insert p st.downNonEmpty } ∧ k = 0) ∨
         (st', k) = upChase U (some p) st)) ∨
      (¬ IsType2Parent st.cmds p ∧ st' = st ∧ k = 0) := Iff.rfl

/-- Lazy Pass 3 step at node `n`: flushes `downNonEmpty` and `downCons`, resolves `.empty`
commands at `n`, and optionally marks `n` in `downCons`. -/
def LazyPass3Step {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st st' : LazyState N C) (k : ℕ) : Prop :=
  let st₁ := flushDown3 U n st
  (∃ w ∈ st₁.cmds, w.node = n ∧ w.input = .empty ∧
    st' = { st₁ with
      cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)
      downCons := if w.output ≠ .dir then insert n st₁.downCons else st₁.downCons } ∧ k = 0) ∨
  ((¬ ∃ σ ∈ st₁.cmds, σ.node = n ∧ σ.input = .empty) ∧ st' = st₁ ∧ k = 0)

theorem lazyPass3Step_iff {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {st st' : LazyState N C} {k : ℕ} :
    LazyPass3Step U n st st' k ↔
      let st₁ := flushDown3 U n st
      (∃ w ∈ st₁.cmds, w.node = n ∧ w.input = .empty ∧
        st' = { st₁ with
          cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)
          downCons :=
            if w.output ≠ .dir then insert n st₁.downCons else st₁.downCons } ∧ k = 0) ∨
      ((¬ ∃ σ ∈ st₁.cmds, σ.node = n ∧ σ.input = .empty) ∧ st' = st₁ ∧ k = 0) := Iff.rfl

/-- Lazy Pass 4 step at node `n`: resolves `.dir` commands at `n` and runs `upChase` for
destructors strictly above `n`. -/
def LazyPass4Step {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    (U : Finset (Cmd N C)) (n : N) (st st' : LazyState N C) (k : ℕ) : Prop :=
  (∃ w ∈ st.cmds, w.node = n ∧ w.input = .dir ∧
    let st₁ : LazyState N C := { st with cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w) }
    (st', k) = upChase U (if w.output ≠ .empty then upMap U n else none) st₁) ∨
  ((¬ ∃ σ ∈ st.cmds, σ.node = n ∧ σ.input = .dir) ∧ st' = st ∧ k = 0)

theorem lazyPass4Step_iff {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {st st' : LazyState N C} {k : ℕ} :
    LazyPass4Step U n st st' k ↔
      (∃ w ∈ st.cmds, w.node = n ∧ w.input = .dir ∧
        let st₁ : LazyState N C :=
          { st with cmds := st.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w) }
        (st', k) = upChase U (if w.output ≠ .empty then upMap U n else none) st₁) ∨
      ((¬ ∃ σ ∈ st.cmds, σ.node = n ∧ σ.input = .dir) ∧ st' = st ∧ k = 0) := Iff.rfl

/-- Full execution of the lazy four-pass Algorithm 7 (`\label{alg:xxx}`, lines 2019–2038) over
`sortedNodes (⋃ᵢ Aᵢ)`, recording final state `st₄` and total `upChase` step count. -/
def LazyAllMergersRun {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (st₄ : LazyState N C) (totalUpSteps : ℕ) : Prop :=
  let U := Finset.univ.biUnion A; let ns := sortedNodes U
  ∃ st₁ st₂ st₃ k₁ k₂ k₃ k₄, totalUpSteps = k₁ + k₂ + k₃ + k₄ ∧
    LazyPassList (LazyPass1Step U) ns ⟨U, ∅, ∅, ∅⟩ st₁ k₁ ∧
    LazyPassList (LazyPass2Step U) ns.reverse st₁ st₂ k₂ ∧
    LazyPassList (LazyPass3Step U) ns st₂ st₃ k₃ ∧
    LazyPassList (LazyPass4Step U) ns.reverse st₃ st₄ k₄

theorem lazyAllMergersRun_iff {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} {st₄ : LazyState N C} {totalUpSteps : ℕ} :
    LazyAllMergersRun A st₄ totalUpSteps ↔
      let U := Finset.univ.biUnion A; let ns := sortedNodes U
      ∃ st₁ st₂ st₃ k₁ k₂ k₃ k₄, totalUpSteps = k₁ + k₂ + k₃ + k₄ ∧
        LazyPassList (LazyPass1Step U) ns ⟨U, ∅, ∅, ∅⟩ st₁ k₁ ∧
        LazyPassList (LazyPass2Step U) ns.reverse st₁ st₂ k₂ ∧
        LazyPassList (LazyPass3Step U) ns st₂ st₃ k₃ ∧
        LazyPassList (LazyPass4Step U) ns.reverse st₃ st₄ k₄ := Iff.rfl

/-- Merger relation defined by the lazy flag-based linear-time Algorithm 7. -/
def LazyAllMergers {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (M : Finset (Cmd N C)) : Prop :=
  ∃ st₄ totalUpSteps, LazyAllMergersRun A st₄ totalUpSteps ∧ M = st₄.cmds

theorem lazyAllMergers_iff {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} :
    LazyAllMergers A M ↔
      ∃ st₄ totalUpSteps, LazyAllMergersRun A st₄ totalUpSteps ∧ M = st₄.cmds := Iff.rfl

/-- Number of distinct nodes in `sortedNodes U` equals `(U.image Cmd.node).card`. -/
theorem length_sortedNodes_eq {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C)) :
    (sortedNodes U).length = (U.image Cmd.node).card := by
  rw [← List.toFinset_card_of_nodup (nodup_sortedNodes U)]; congr 1; ext; simp [mem_sortedNodes]

/-- Number of nodes in `sortedNodes U` is at most `U.card`. -/
theorem length_sortedNodes_le {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C)) :
    (sortedNodes U).length ≤ U.card := by rw [length_sortedNodes_eq]; exact Finset.card_image_le

private lemma lazyAllMergersRun_bounds {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)} {st₄ : LazyState N C}
    {totalUpSteps : ℕ} (hrun : LazyAllMergersRun A st₄ totalUpSteps) :
    st₄.upFlag ⊆ (Finset.univ.biUnion A).image Cmd.node ∧
    st₄.downNonEmpty ⊆ (Finset.univ.biUnion A).image Cmd.node ∧
    st₄.downCons ⊆ (Finset.univ.biUnion A).image Cmd.node ∧
    totalUpSteps ≤ 4 * (sortedNodes (Finset.univ.biUnion A)).length := by
  let U := Finset.univ.biUnion A
  have hns : ∀ n ∈ sortedNodes U, n ∈ U.image Cmd.node := fun n hn ↦
    let ⟨σ, hσ, h⟩ := mem_sortedNodes.mp hn; Finset.mem_image.mpr ⟨σ, hσ, h⟩
  have hnsr : ∀ n ∈ (sortedNodes U).reverse, n ∈ U.image Cmd.node :=
    fun n hn ↦ hns n (List.mem_reverse.mp hn)
  let bnd {step} (c : ℕ) {ns st₀ st k} (hns' : ∀ n ∈ ns, n ∈ U.image Cmd.node)
      (hp : LazyPassList step ns st₀ st k) (h₀ : CoreInv U st₀)
      (hs : ∀ n st st' k, n ∈ U.image Cmd.node → CoreInv U st → step n st st' k →
        CoreInv U st' ∧ st.upFlag ⊆ st'.upFlag ∧ k ≤ (st'.upFlag.card - st.upFlag.card) + c) :=
    lazyPassList_inv_bound c hs hp hns' h₀
  obtain ⟨st₁, st₂, st₃, k₁, k₂, k₃, k₄, rfl, hp1, hp2, hp3, hp4⟩ := hrun
  obtain ⟨hc1, hs1, hk1⟩ := bnd 1 hns hp1 ⟨Finset.Subset.rfl, by simp [upFlagClosed_iff],
    Finset.empty_subset _, by simp, Finset.empty_subset _, by simp⟩ fun n st st' k hn hc ↦ by
      obtain ⟨hfc, hfu, _⟩ := coreInv_flushDown1 hn hc
      rintro (⟨w, _, _, _, heq⟩ | ⟨_, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        simpa [U, hfu] using coreInv_filter_upChase (P := fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)) hfc
          _ _ (w.output ≠ .empty) n (insert_ite_subset hn hfc.2.2.2.2.1 (w.output ≠ .dir))
          hfc.2.2.2.2.2
      · exact ⟨hfc, hfu ▸ Finset.Subset.rfl, by simp⟩
  obtain ⟨hc2, hs2, hk2⟩ := bnd 1 hnsr hp2 hc1 fun p st st' k hp hc ↦ by
      rintro (⟨_, ⟨rfl, rfl⟩ | heq⟩ | ⟨_, rfl, rfl⟩)
      · exact ⟨coreInv_mk hc Finset.Subset.rfl (Finset.insert_subset hp hc.2.2.2.2.1)
          hc.2.2.2.2.2, Finset.Subset.rfl, by simp⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact let ⟨hc', _, _, _, hs', hk', _⟩ := upChase_preserves hc fun _ hq ↦
          Option.some.inj hq ▸ hp; ⟨hc', hs', hk'⟩
      · exact ⟨hc, Finset.Subset.rfl, by simp⟩
  obtain ⟨hc3, hs3, hk3⟩ := bnd 0 hns hp3 hc2 fun n st st' k hn hc ↦ by
      obtain ⟨hfc, hfu, _⟩ := coreInv_flushDown3 hn hc
      rintro (⟨w, _, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact ⟨coreInv_mk hfc (Finset.filter_subset _ _) hfc.2.2.2.2.1
          (insert_ite_subset hn hfc.2.2.2.2.2 _), hfu ▸ Finset.Subset.rfl, by simp⟩
      · exact ⟨hfc, hfu ▸ Finset.Subset.rfl, by simp⟩
  obtain ⟨hc4, hs4, hk4⟩ := bnd 1 hnsr hp4 hc3 fun n st st' k _ hc ↦ by
      rintro (⟨w, _, _, _, heq⟩ | ⟨_, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact coreInv_filter_upChase (P := fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)) hc
          st.downNonEmpty st.downCons (w.output ≠ .empty) n hc.2.2.2.2.1 hc.2.2.2.2.2
      · exact ⟨hc, Finset.Subset.rfl, by simp⟩
  have := Finset.card_le_card hs1; have := Finset.card_le_card hs2
  have := Finset.card_le_card hs3; have := Finset.card_le_card hs4
  have hcard4 : st₄.upFlag.card ≤ (sortedNodes U).length :=
    length_sortedNodes_eq U ▸ Finset.card_le_card hc4.2.2.1
  simp only [Finset.card_empty, Nat.sub_zero, one_mul, zero_mul, add_zero,
    List.length_reverse] at hk1 hk2 hk3 hk4
  exact ⟨hc4.2.2.1, hc4.2.2.2.2.1, hc4.2.2.2.2.2, by dsimp only [U] at *; omega⟩

/-- Linear upper bound on total `upChase` steps across all four passes of `LazyAllMergersRun`:
at most `4 * (sortedNodes (⋃ᵢ Aᵢ)).length` and at most `4 * (⋃ᵢ Aᵢ).card`. -/
theorem lazyAllMergers_upChaseSteps_le {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)} {st₄ : LazyState N C}
    {totalUpSteps : ℕ} (hrun : LazyAllMergersRun A st₄ totalUpSteps) :
    totalUpSteps ≤ 4 * (sortedNodes (Finset.univ.biUnion A)).length ∧
      totalUpSteps ≤ 4 * (Finset.univ.biUnion A).card :=
  let h := (lazyAllMergersRun_bounds hrun).2.2.2
  ⟨h, h.trans (Nat.mul_le_mul_left 4 (length_sortedNodes_le _))⟩

/-- Linear upper bound on all three flag sets at the end of `LazyAllMergersRun`: each flag set
has cardinality at most `(sortedNodes (⋃ᵢ Aᵢ)).length ≤ (⋃ᵢ Aᵢ).card`, and their total
cardinality is at most `3 * (sortedNodes (⋃ᵢ Aᵢ)).length ≤ 3 * (⋃ᵢ Aᵢ).card`. -/
theorem lazyAllMergers_flags_card_le {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)} {st₄ : LazyState N C}
    {totalUpSteps : ℕ} (hrun : LazyAllMergersRun A st₄ totalUpSteps) :
    st₄.upFlag.card ≤ (sortedNodes (Finset.univ.biUnion A)).length ∧
      st₄.downNonEmpty.card ≤ (sortedNodes (Finset.univ.biUnion A)).length ∧
      st₄.downCons.card ≤ (sortedNodes (Finset.univ.biUnion A)).length ∧
      st₄.upFlag.card + st₄.downNonEmpty.card + st₄.downCons.card ≤
        3 * (sortedNodes (Finset.univ.biUnion A)).length ∧
      st₄.upFlag.card + st₄.downNonEmpty.card + st₄.downCons.card ≤
        3 * (Finset.univ.biUnion A).card := by
  obtain ⟨hu, hne, hc, _⟩ := lazyAllMergersRun_bounds hrun
  have hle {s} (hs : s ⊆ (Finset.univ.biUnion A).image Cmd.node) :=
    (length_sortedNodes_eq (Finset.univ.biUnion A)).symm ▸ Finset.card_le_card hs
  have h1 := hle hu; have h2 := hle hne; have h3 := hle hc
  have := length_sortedNodes_le (Finset.univ.biUnion A)
  exact ⟨h1, h2, h3, by omega, by omega⟩

private lemma pairwise_sublist_of_subset {α : Type*} {r : α → α → Prop}
    (ha : ∀ a b, r a b → ¬ r b a) : ∀ {l₁ l₂ : List α}, l₁.Pairwise r → l₂.Pairwise r →
    (∀ x ∈ l₁, x ∈ l₂) → List.Sublist l₁ l₂
  | [], l₂, _, _, _ => List.nil_sublist l₂
  | a :: _, [], _, _, h => absurd (h a List.mem_cons_self) List.not_mem_nil
  | a :: _, b :: _, hp1, hp2, hmem => by
    rcases List.mem_cons.mp (hmem a List.mem_cons_self) with rfl | hal₂
    · exact .cons_cons a (pairwise_sublist_of_subset ha hp1.tail hp2.tail fun x hx ↦
        (List.mem_cons.mp (hmem x (.tail _ hx))).resolve_left fun e ↦
          have := e ▸ (List.pairwise_cons.mp hp1).1 x hx; ha x x this this)
    · exact .cons b (pairwise_sublist_of_subset ha hp1 hp2.tail fun x hx ↦
        have hba := (List.pairwise_cons.mp hp2).1 a hal₂
        (List.mem_cons.mp (hmem x hx)).resolve_left fun e ↦ (List.mem_cons.mp (e ▸ hx)).elim
          (fun e' ↦ ha _ _ (e' ▸ hba) (e' ▸ hba))
          fun h1 ↦ ha _ _ hba ((List.pairwise_cons.mp hp1).1 _ h1))

private lemma passList_sublist_iff {N C : Type*}
    {step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop} (hsub : ∀ n A B, step n A B → B ⊆ A)
    {S₀ S : Finset (Cmd N C)}
    (hstay : ∀ n A B, A ⊆ S₀ → (∀ σ ∈ A, σ.node ≠ n) → (step n A B ↔ B = A)) :
    ∀ {small big : List N}, big.Nodup → List.Sublist small big →
      (∀ x ∈ big, x ∉ small → ∀ σ ∈ S₀, σ.node ≠ x) → ∀ {A : Finset (Cmd N C)}, A ⊆ S₀ →
      (PassList step big A S ↔ PassList step small A S)
  | [], [], _, .slnil, _, _, _ => Iff.rfl
  | _, a :: _, hnd, .cons _ hsl, hmem, A, hAS₀ =>
    have hno : ∀ σ ∈ A, σ.node ≠ a := fun σ hσ ↦ hmem a List.mem_cons_self
      (fun h ↦ (List.nodup_cons.mp hnd).1 (hsl.subset h)) σ (hAS₀ hσ)
    have ih := passList_sublist_iff (S := S) hsub hstay (List.nodup_cons.mp hnd).2 hsl
      (fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)) hAS₀
    ⟨fun | .cons h1 hr => ih.mp (((hstay a A _ hAS₀ hno).mp h1) ▸ hr),
      fun h ↦ .cons ((hstay a A A hAS₀ hno).mpr rfl) (ih.mpr h)⟩
  | a :: _, _ :: _, hnd, .cons_cons _ hsl, hmem, _, hAS₀ =>
    have ih {A₁} (hA₁ : A₁ ⊆ S₀) := passList_sublist_iff (S := S) hsub hstay
      (List.nodup_cons.mp hnd).2 hsl (fun x hx hxs ↦ hmem x (List.mem_cons_of_mem a hx) fun h ↦
        (List.mem_cons.mp h).elim (fun e ↦ absurd (e ▸ hx) (List.nodup_cons.mp hnd).1) hxs) hA₁
    ⟨fun | .cons h1 hr => .cons h1 ((ih ((hsub _ _ _ h1).trans hAS₀)).mp hr),
      fun | .cons h1 hr => .cons h1 ((ih ((hsub _ _ _ h1).trans hAS₀)).mpr hr)⟩

private lemma passList_rel_iff {N C : Type*} [LinearOrder N]
    {step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop}
    {rel : Finset (Cmd N C) → Finset (Cmd N C) → Prop} {U S B : Finset (Cmd N C)} (rev : Bool)
    (hrel : ∀ S B, rel S B ↔
      PassList step (if rev then (sortedNodes S).reverse else sortedNodes S) S B)
    (hsub : ∀ n A B, step n A B → B ⊆ A) (hSU : S ⊆ U)
    (hstay : ∀ n A B, (∀ σ ∈ A, σ.node ≠ n) → (step n A B ↔ B = A)) :
    PassList step (if rev then (sortedNodes U).reverse else sortedNodes U) S B ↔ rel S B := by
  have hns := pairwise_sublist_of_subset (fun _ _ ↦ lt_asymm) (pairwise_lt_sortedNodes S)
    (pairwise_lt_sortedNodes U) fun x hx ↦
      let ⟨σ, hσ, h⟩ := mem_sortedNodes.mp hx; mem_sortedNodes.mpr ⟨σ, hSU hσ, h⟩
  refine Iff.trans ?_ (hrel S B).symm; cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact passList_sublist_iff hsub (fun _ _ _ _ ↦ hstay _ _ _) (nodup_sortedNodes U) hns
      (fun _ _ hx σ hσ h ↦ hx (mem_sortedNodes.mpr ⟨σ, hσ, h⟩)) Finset.Subset.rfl
  · exact passList_sublist_iff hsub (fun _ _ _ _ ↦ hstay _ _ _)
      (List.nodup_reverse.mpr (nodup_sortedNodes U)) hns.reverse
      (fun _ _ hx σ hσ h ↦ hx (List.mem_reverse.mpr (mem_sortedNodes.mpr ⟨σ, hσ, h⟩)))
      Finset.Subset.rfl

private lemma lazyPass_sim_of_step {N C : Type*} [ForestNamespace N]
    {lstep : N → LazyState N C → LazyState N C → ℕ → Prop}
    {estep : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop} {Inv : List N → LazyState N C → Prop}
    (hstep : ∀ {n suf st}, Inv (n :: suf) st →
      (∀ {st' k}, lstep n st st' k → Inv suf st' ∧ estep n (realizeLazy st) (realizeLazy st')) ∧
      (∀ {S'}, estep n (realizeLazy st) S' →
        ∃ st' k, lstep n st st' k ∧ Inv suf st' ∧ realizeLazy st' = S')) :
    (∀ {rem st₀ st k}, Inv rem st₀ → LazyPassList lstep rem st₀ st k →
      Inv [] st ∧ PassList estep rem (realizeLazy st₀) (realizeLazy st)) ∧
    (∀ {rem st₀ S}, Inv rem st₀ → PassList estep rem (realizeLazy st₀) S →
      ∃ st k, LazyPassList lstep rem st₀ st k ∧ Inv [] st ∧ realizeLazy st = S) :=
  ⟨fun hinv hp ↦ by induction hp with
    | nil => exact ⟨hinv, .nil _⟩
    | cons h1 _ ih =>
      obtain ⟨h1, hp1⟩ := (hstep hinv).1 h1; exact ⟨(ih h1).1, .cons hp1 (ih h1).2⟩,
  fun {rem st₀ S} hinv hp ↦ by induction rem generalizing st₀ with
    | nil => cases hp; exact ⟨st₀, 0, .nil st₀, hinv, rfl⟩
    | cons _ _ ih => cases hp with | cons h1 hr =>
      obtain ⟨_, k₁, hl1, hi1, hr1⟩ := (hstep hinv).2 h1
      obtain ⟨st, k₂, hlr, hif, hrf⟩ := ih hi1 (hr1 ▸ hr)
      exact ⟨st, k₁ + k₂, .cons hl1 hlr, hif, hrf⟩⟩

private def Inv1 {N C : Type*} [ForestNamespace N] [LinearOrder N] (U : Finset (Cmd N C))
    (rem : List N) (st : LazyState N C) : Prop :=
  CoreInv U st ∧ st.downCons = ∅ ∧ UpperSuffix U rem ∧
  DownFlushed U rem st.downNonEmpty (fun τ ↦ τ.output = .empty) st.cmds

private def Inv2 {N C : Type*} [ForestNamespace N] [LinearOrder N] (U : Finset (Cmd N C))
    (rem : List N) (st : LazyState N C) : Prop :=
  CoreInv U st ∧ st.downCons = ∅ ∧ rem.Pairwise (· > ·) ∧ (∀ x ∈ rem, x ∈ U.image Cmd.node) ∧
  ∃ fl₁ ⊆ st.downNonEmpty, DownFlushed U [] fl₁ (fun τ ↦ τ.output = .empty) st.cmds ∧
    ∀ q ∈ st.downNonEmpty, q ∈ fl₁ ∨ ∀ r ∈ rem, r < q

private def Inv3 {N C : Type*} [ForestNamespace N] [LinearOrder N] (U : Finset (Cmd N C))
    (rem : List N) (st : LazyState N C) : Prop :=
  CoreInv U st ∧ UpperSuffix U rem ∧
  DownFlushed U rem st.downNonEmpty (fun τ ↦ τ.output = .empty) st.cmds ∧
  DownFlushed U rem st.downCons (fun τ ↦ ¬ (τ.input = .empty ∧ τ.output ≠ .empty)) st.cmds

private def Inv4 {N C : Type*} [ForestNamespace N] [LinearOrder N] (U : Finset (Cmd N C))
    (rem : List N) (st : LazyState N C) : Prop :=
  CoreInv U st ∧ rem.Pairwise (· > ·) ∧ (∀ x ∈ rem, x ∈ U.image Cmd.node) ∧
  DownFlushed U [] st.downNonEmpty (fun τ ↦ τ.output = .empty) st.cmds ∧
  DownFlushed U [] st.downCons (fun τ ↦ ¬ (τ.input = .empty ∧ τ.output ≠ .empty)) st.cmds

private lemma upChase_upMap_preserves {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] {U : Finset (Cmd N C)} {st : LazyState N C} (P : Prop) [Decidable P]
    {n : N} (hc : CoreInv U st) :
    let res := upChase U (if P then upMap U n else none) st
    CoreInv U res.1 ∧ res.1.downNonEmpty = st.downNonEmpty ∧ res.1.downCons = st.downCons ∧
      res.1.cmds ⊆ st.cmds ∧ ∀ τ, τ ∈ realizeLazy res.1 ↔ τ ∈ realizeLazy st ∧
        ¬ (P ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir) := by
  obtain ⟨hc', hne', hcons', hsubC, _, _, hreal'⟩ := upChase_preserves
    (cand := if P then upMap U n else none) hc
    fun q hq ↦ by split_ifs at hq; exact (upMap_eq_some_iff.mp hq).1
  refine ⟨hc', hne', hcons', hsubC, fun τ ↦ ?_⟩; rw [hreal' τ]
  by_cases hτ : τ ∈ st.cmds
  · have ha := upMap_if_anc_iff (U := U) P (n := n) (Finset.mem_image_of_mem Cmd.node (hc.1 hτ))
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun ⟨q, hq, h1, h2, h3⟩ ↦ let ⟨hP, hp⟩ := ha.mp ⟨q, hq, h1⟩; ⟨hP, hp, h2, h3⟩,
       fun ⟨hP, hp, h2, h3⟩ ↦ let ⟨q, hq, h1⟩ := ha.mpr ⟨hP, hp⟩; ⟨q, hq, h1, h2, h3⟩⟩
  · simp [show τ ∉ realizeLazy st from fun h ↦ hτ (mem_realizeLazy_iff.mp h).1]

private lemma node_step_sim {N C : Type*} [ForestNamespace N] {n : N} {st st₁ : LazyState N C}
    {P : Cmd N C → Prop} {ltrans : Cmd N C → LazyState N C → LazyState N C × ℕ}
    {Q : Cmd N C → Cmd N C → Prop} {InvSuf : LazyState N C → Prop}
    (hreal1 : realizeLazy st₁ = realizeLazy st) (hinv1 : InvSuf st₁)
    (hmem_n : ∀ {τ : Cmd N C}, τ.node = n → (τ ∈ st₁.cmds ↔ τ ∈ realizeLazy st))
    (hres : ∀ {w : Cmd N C}, w ∈ st₁.cmds → w.node = n → P w → InvSuf (ltrans w st₁).1 ∧
      ∀ τ, τ ∈ realizeLazy (ltrans w st₁).1 ↔ τ ∈ realizeLazy st ∧ Q w τ) :
    (∀ {st' k}, ((∃ w ∈ st₁.cmds, w.node = n ∧ P w ∧ (st', k) = ltrans w st₁) ∨
        ((¬ ∃ σ ∈ st₁.cmds, σ.node = n ∧ P σ) ∧ st' = st₁ ∧ k = 0)) →
      InvSuf st' ∧ ((∃ w ∈ realizeLazy st, w.node = n ∧ P w ∧
          ∀ τ, τ ∈ realizeLazy st' ↔ τ ∈ realizeLazy st ∧ Q w τ) ∨
        ((¬ ∃ σ ∈ realizeLazy st, σ.node = n ∧ P σ) ∧ realizeLazy st' = realizeLazy st))) ∧
    (∀ {S'}, ((∃ w ∈ realizeLazy st, w.node = n ∧ P w ∧ ∀ τ, τ ∈ S' ↔ τ ∈ realizeLazy st ∧ Q w τ)
        ∨ ((¬ ∃ σ ∈ realizeLazy st, σ.node = n ∧ P σ) ∧ S' = realizeLazy st)) →
      ∃ st' k, ((∃ w ∈ st₁.cmds, w.node = n ∧ P w ∧ (st', k) = ltrans w st₁) ∨
          ((¬ ∃ σ ∈ st₁.cmds, σ.node = n ∧ P σ) ∧ st' = st₁ ∧ k = 0)) ∧
        InvSuf st' ∧ realizeLazy st' = S') := by
  refine ⟨fun {st' k} hs ↦ ?_, fun {S'} hs ↦ ?_⟩
  · rcases hs with ⟨w, hw, hwn, hP, heq⟩ | ⟨hno, rfl, _⟩
    · obtain ⟨hinv', hiff⟩ := hres hw hwn hP; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact ⟨hinv', .inl ⟨w, (hmem_n hwn).mp hw, hwn, hP, hiff⟩⟩
    · exact ⟨hinv1, .inr ⟨fun ⟨σ, hσ, hσn, hσP⟩ ↦ hno ⟨σ, (hmem_n hσn).mpr hσ, hσn, hσP⟩, hreal1⟩⟩
  · rcases hs with ⟨w, hw, hwn, hP, hS'⟩ | ⟨hno, rfl⟩
    · have hw1 := (hmem_n hwn).mpr hw; obtain ⟨hinv', hiff⟩ := hres hw1 hwn hP
      exact ⟨_, _, .inl ⟨w, hw1, hwn, hP, rfl⟩, hinv', by ext τ; rw [hiff τ, hS' τ]⟩
    · exact ⟨_, 0, .inr ⟨fun ⟨σ, hσ, hσn, hσP⟩ ↦ hno ⟨σ, (hmem_n hσn).mp hσ, hσn, hσP⟩, rfl, rfl⟩,
        hinv1, hreal1⟩

private lemma pass1_sim {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]
    [DecidableEq C] {U : Finset (Cmd N C)} {n : N} {suf : List N} {st : LazyState N C} :
    Inv1 U (n :: suf) st →
    (∀ {st' k}, LazyPass1Step U n st st' k →
      Inv1 U suf st' ∧ Pass1Step n (realizeLazy st) (realizeLazy st')) ∧
    (∀ {S'}, Pass1Step n (realizeLazy st) S' →
      ∃ st' k, LazyPass1Step U n st st' k ∧ Inv1 U suf st' ∧ realizeLazy st' = S') := by
  rintro ⟨hc, hcons, hsuf, hdf⟩; have hnU := hsuf.2.1 n List.mem_cons_self
  obtain ⟨hc1, _, hsub1, hcons1, hreal1⟩ := coreInv_flushDown1 hnU hc
  have hcons1' : (flushDown1 U n st).downCons = ∅ := hcons1.trans hcons
  have hdf1 : DownFlushed U suf (flushDown1 U n st).downNonEmpty
      (fun τ ↦ τ.output = .empty) (flushDown1 U n st).cmds := by
    have h := downFlushed_flush (P := fun τ ↦ τ.output = .empty) hsuf hc.2.2.2.2.1 hc.1 hsub1
      (fun hh τ hτ hτn ↦ by
        rw [flushDown1_def] at hτ; dsimp only at hτ
        split_ifs at hτ with h'
        · exact by_contra fun hne ↦ (Finset.mem_filter.mp hτ).2 ⟨hτn, hne⟩
        · exact absurd hh h') hdf
    rwa [flushDown1_def, apply_ite LazyState.downNonEmpty]
  have hsim := node_step_sim (InvSuf := Inv1 U suf) (P := fun w ↦ w.input.tp = .file)
    (ltrans := fun w st₁ ↦ upChase U (if w.output ≠ .empty then upMap U n else none)
      { st₁ with cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)
                 downNonEmpty :=
                   if w.output ≠ .dir then insert n st₁.downNonEmpty else st₁.downNonEmpty })
    (Q := fun w τ ↦ ¬ (τ.node = n ∧ τ ≠ w) ∧
      ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.output ≠ .empty) ∧
      ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir))
    hreal1 ⟨hc1, hcons1', upperSuffix_tail hsuf, hdf1⟩
    (fun {τ} hτn ↦ by rw [← hreal1]; exact (mem_realizeLazy_iff_of_not_mem hdf1
      (hcons1'.symm ▸ ⟨by simp, by simp⟩) (hτn ▸ (List.nodup_cons.mp hsuf.1.nodup).1)).symm)
    (fun {w} _ _ _ ↦ by
      have h2 := coreInv_filter_ne hc1 n w (insert_ite_subset hnU hc1.2.2.2.2.1 (w.output ≠ .dir))
        hc1.2.2.2.2.2
      obtain ⟨hc', hne', hcons', hsubC, hreal'⟩ :=
        upChase_upMap_preserves (w.output ≠ .empty) (n := n) h2
      refine ⟨⟨hc', hcons'.trans hcons1', upperSuffix_tail hsuf, hne' ▸ downFlushed_mono hsubC
        (downFlushed_insert_ite hsuf h2.1 (Finset.filter_subset _ _) hdf1 _)⟩, fun τ ↦ ?_⟩
      rw [hreal' τ, ← hreal1]; simp only [mem_realizeLazy_iff, Finset.mem_filter]
      split_ifs with hb <;> [rw [not_exists_insert_iff]; skip] <;> tauto)
  exact ⟨fun hs ↦ And.imp id pass1Step_iff.mpr (hsim.1 hs), fun hs ↦ hsim.2 (pass1Step_iff.mp hs)⟩

private lemma pass2_sim {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]
    [DecidableEq C] {U : Finset (Cmd N C)} {p : N} {suf : List N} {st : LazyState N C} :
    Inv2 U (p :: suf) st →
    (∀ {st' k}, LazyPass2Step U p st st' k →
      Inv2 U suf st' ∧ Pass2Step p (realizeLazy st) (realizeLazy st')) ∧
    (∀ {S'}, Pass2Step p (realizeLazy st) S' →
      ∃ st' k, LazyPass2Step U p st st' k ∧ Inv2 U suf st' ∧ realizeLazy st' = S') := by
  rintro ⟨hcore, hc, hpw, himg, fl₁, hfl1, hdf1, hfl⟩
  have hmem {τ} (hτ : τ ∈ st.cmds) (hnc : τ.node = p ∨ ForestNamespace.parent τ.node = some p) :
      τ ∈ realizeLazy st := mem_realizeLazy_iff.mpr ⟨hτ, fun ⟨q, hq, ha, ho⟩ ↦
    (hfl q hq).elim (fun hq1 ↦ ho (hdf1.2 τ hτ List.not_mem_nil q hq1 ha)) fun hgt ↦
      not_lt_of_ge (le_of_isAncestor (hnc.elim (fun e ↦ isAncestor_of_isProperAncestor (e ▸ ha))
        (isAncestor_parent_of_isProperAncestor ha))) (hgt p List.mem_cons_self),
    fun ⟨q, hq, _⟩ ↦ by simp [hc] at hq⟩
  have ht2 : IsType2Parent st.cmds p ↔ IsType2Parent (realizeLazy st) p :=
    isType2Parent_iff.trans (Iff.trans ⟨fun ⟨⟨σ, hσ, h⟩, ⟨τ, hτ, h'⟩⟩ ↦
      ⟨⟨σ, hmem hσ (.inl h.1), h⟩, ⟨τ, hmem hτ (.inr h'.1), h'⟩⟩,
      fun ⟨⟨σ, hσ, h⟩, ⟨τ, hτ, h'⟩⟩ ↦
      ⟨⟨σ, (mem_realizeLazy_iff.mp hσ).1, h⟩, ⟨τ, (mem_realizeLazy_iff.mp hτ).1, h'⟩⟩⟩
      isType2Parent_iff.symm)
  have mk2 {st'} (hc' : CoreInv U st') (hcs : st'.downCons = ∅) (hsubC : st'.cmds ⊆ st.cmds)
      (hfl' : fl₁ ⊆ st'.downNonEmpty)
      (hnew : ∀ q ∈ st'.downNonEmpty, q ∈ st.downNonEmpty ∨ ∀ r ∈ suf, r < q) : Inv2 U suf st' :=
    ⟨hc', hcs, hpw.tail, fun x hx ↦ himg x (List.mem_cons_of_mem p hx), fl₁, hfl',
      downFlushed_mono hsubC hdf1, fun q hq ↦ (hnew q hq).elim
        (fun h0 ↦ (hfl q h0).imp id fun hgt r hr ↦ hgt r (List.mem_cons_of_mem p hr)) Or.inr⟩
  have hne : Inv2 U suf { st with downNonEmpty := insert p st.downNonEmpty } ∧
      ∀ τ, τ ∈ realizeLazy { st with downNonEmpty := insert p st.downNonEmpty } ↔
        τ ∈ realizeLazy st ∧ ¬ (IsProperAncestor p τ.node ∧ τ.output ≠ .empty) :=
    ⟨mk2 (coreInv_mk hcore Finset.Subset.rfl
        (Finset.insert_subset (himg p List.mem_cons_self) hcore.2.2.2.2.1) hcore.2.2.2.2.2) hc
        Finset.Subset.rfl (hfl1.trans (Finset.subset_insert _ _)) fun q hq ↦
          (Finset.mem_insert.mp hq).elim (fun e ↦ .inr (e ▸ (List.pairwise_cons.mp hpw).1)) .inl,
      fun τ ↦ by simp only [mem_realizeLazy_iff, not_exists_insert_iff]; tauto⟩
  have hc_up : Inv2 U suf (upChase U (some p) st).1 ∧
      ∀ τ, τ ∈ realizeLazy (upChase U (some p) st).1 ↔
        τ ∈ realizeLazy st ∧ ¬ (IsAncestor τ.node p ∧ τ.input = .dir ∧ τ.output ≠ .dir) :=
    let ⟨hc', hne', hcons', hsubC, _, _, hreal'⟩ :=
      upChase_preserves hcore fun _ hq ↦ Option.some.inj hq ▸ himg p List.mem_cons_self
    ⟨mk2 hc' (hcons'.trans hc) hsubC (hne' ▸ hfl1) fun _ hq ↦ .inl (hne' ▸ hq),
      fun τ ↦ by simp [hreal' τ]⟩
  have htl := mk2 hcore hc Finset.Subset.rfl hfl1 fun _ ↦ .inl
  refine ⟨fun {st' k} hs ↦ ?_, fun {S'} hs ↦ ?_⟩
  · rcases hs with ⟨hp2, ⟨rfl, _⟩ | heq⟩ | ⟨hno, rfl, _⟩
    · exact ⟨hne.1, pass2Step_iff.mpr (.inl ⟨ht2.mp hp2, .inl hne.2⟩)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact ⟨hc_up.1, pass2Step_iff.mpr (.inl ⟨ht2.mp hp2, .inr hc_up.2⟩)⟩
    · exact ⟨htl, pass2Step_iff.mpr (.inr ⟨mt ht2.mpr hno, rfl⟩)⟩
  · rcases pass2Step_iff.mp hs with ⟨hp2, h1 | h2⟩ | ⟨hno, rfl⟩
    · exact ⟨_, 0, .inl ⟨ht2.mpr hp2, .inl ⟨rfl, rfl⟩⟩, hne.1, by ext τ; rw [hne.2 τ, h1 τ]⟩
    · exact ⟨_, _, .inl ⟨ht2.mpr hp2, .inr rfl⟩, hc_up.1, by ext τ; rw [hc_up.2 τ, h2 τ]⟩
    · exact ⟨_, 0, .inr ⟨mt ht2.mp hno, rfl, rfl⟩, htl, rfl⟩

private lemma pass3_sim {N C : Type*} [ForestNamespace N] [LinearOrder N] [IsLexConsistent N]
    [DecidableEq C] {U : Finset (Cmd N C)} {n : N} {suf : List N} {st : LazyState N C} :
    Inv3 U (n :: suf) st →
    (∀ {st' k}, LazyPass3Step U n st st' k →
      Inv3 U suf st' ∧ Pass3Step n (realizeLazy st) (realizeLazy st')) ∧
    (∀ {S'}, Pass3Step n (realizeLazy st) S' →
      ∃ st' k, LazyPass3Step U n st st' k ∧ Inv3 U suf st' ∧ realizeLazy st' = S') := by
  rintro ⟨hc, hsuf, hdfne, hdfc⟩; have hnU := hsuf.2.1 n List.mem_cons_self
  obtain ⟨hc1, _, _, hreal1⟩ := coreInv_flushDown3 hnU hc
  have hdfne1 : DownFlushed U suf (flushDown3 U n st).downNonEmpty
      (fun τ ↦ τ.output = .empty) (flushDown3 U n st).cmds := by
    rw [flushDown3_def]; exact downFlushed_flush (P := fun τ ↦ τ.output = .empty) hsuf
      hc.2.2.2.2.1 hc.1 (Finset.filter_subset _ _)
      (fun hh τ hτ hτn ↦ by_contra fun hne ↦ (Finset.mem_filter.mp hτ).2.1 ⟨hh, hτn, hne⟩) hdfne
  have hdfc1 : DownFlushed U suf (flushDown3 U n st).downCons
      (fun τ ↦ ¬ (τ.input = .empty ∧ τ.output ≠ .empty)) (flushDown3 U n st).cmds := by
    rw [flushDown3_def]; exact downFlushed_flush (P := fun τ ↦ ¬ (τ.input = .empty ∧
      τ.output ≠ .empty)) hsuf hc.2.2.2.2.2 hc.1 (Finset.filter_subset _ _)
      (fun hh τ hτ hτn hbad ↦ (Finset.mem_filter.mp hτ).2.2 ⟨hh, hτn, hbad⟩) hdfc
  have hsim := node_step_sim (InvSuf := Inv3 U suf) (P := fun w ↦ w.input = .empty)
    (ltrans := fun w st₁ ↦ ({ st₁ with
      cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w)
      downCons := if w.output ≠ .dir then insert n st₁.downCons else st₁.downCons }, 0))
    (Q := fun w τ ↦ ¬ (τ.node = n ∧ τ ≠ w) ∧
      ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.input = .empty ∧ τ.output ≠ .empty))
    hreal1 ⟨hc1, upperSuffix_tail hsuf, hdfne1, hdfc1⟩
    (fun {τ} hτn ↦ by rw [← hreal1]; exact (mem_realizeLazy_iff_of_not_mem hdfne1 hdfc1
      (hτn ▸ (List.nodup_cons.mp hsuf.1.nodup).1)).symm)
    (fun {w} _ _ _ ↦ by
      have hc' := coreInv_filter_ne hc1 n w hc1.2.2.2.2.1
        (insert_ite_subset hnU hc1.2.2.2.2.2 (w.output ≠ .dir))
      refine ⟨⟨hc', upperSuffix_tail hsuf, downFlushed_mono (Finset.filter_subset _ _) hdfne1,
          downFlushed_insert_ite hsuf hc'.1 (Finset.filter_subset _ _) hdfc1 _⟩, fun τ ↦ by
        rw [← hreal1]; simp only [mem_realizeLazy_iff, Finset.mem_filter]
        split_ifs with hb <;> [rw [not_exists_insert_iff]; skip] <;> tauto⟩)
  exact ⟨fun hs ↦ And.imp id pass3Step_iff.mpr (hsim.1 (hs.elim (fun ⟨w, hw, hwn, hwi, h1, h2⟩ ↦
      .inl ⟨w, hw, hwn, hwi, Prod.ext h1 h2⟩) .inr)),
    fun hs ↦ let ⟨st', k, hs', hi, hr⟩ := hsim.2 (pass3Step_iff.mp hs); ⟨st', k,
      hs'.elim (fun ⟨w, hw, hwn, hwi, h⟩ ↦ .inl ⟨w, hw, hwn, hwi, Prod.ext_iff.mp h⟩) .inr,
      hi, hr⟩⟩

private lemma pass4_sim {N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    {U : Finset (Cmd N C)} {n : N} {suf : List N} {st : LazyState N C} :
    Inv4 U (n :: suf) st →
    (∀ {st' k}, LazyPass4Step U n st st' k →
      Inv4 U suf st' ∧ Pass4Step n (realizeLazy st) (realizeLazy st')) ∧
    (∀ {S'}, Pass4Step n (realizeLazy st) S' →
      ∃ st' k, LazyPass4Step U n st st' k ∧ Inv4 U suf st' ∧ realizeLazy st' = S') := by
  rintro ⟨hc, hpw, himg, hdfne, hdfc⟩
  have hreal0 : realizeLazy st = st.cmds := by
    ext τ; exact mem_realizeLazy_iff_of_not_mem hdfne hdfc List.not_mem_nil
  have hsim := node_step_sim (n := n) (InvSuf := Inv4 U suf) (P := fun w ↦ w.input = .dir)
    (ltrans := fun w st₁ ↦ upChase U (if w.output ≠ .empty then upMap U n else none)
      { st₁ with cmds := st₁.cmds.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w) })
    (Q := fun w τ ↦ ¬ (τ.node = n ∧ τ ≠ w) ∧
      ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir))
    rfl ⟨hc, hpw.tail, fun x hx ↦ himg x (List.mem_cons_of_mem n hx), hdfne, hdfc⟩
    (fun _ ↦ by rw [hreal0]) (fun {w} _ _ _ ↦ by
      obtain ⟨hc', hne', hcons', hsubC, hreal'⟩ := upChase_upMap_preserves (w.output ≠ .empty)
        (n := n) (coreInv_filter_ne hc n w hc.2.2.2.2.1 hc.2.2.2.2.2)
      refine ⟨⟨hc', hpw.tail, fun x hx ↦ himg x (List.mem_cons_of_mem n hx),
          by rw [hne']; exact downFlushed_mono (hsubC.trans (Finset.filter_subset _ _)) hdfne,
          by rw [hcons']; exact downFlushed_mono (hsubC.trans (Finset.filter_subset _ _)) hdfc⟩,
        fun τ ↦ by rw [hreal' τ]; simp only [mem_realizeLazy_iff, Finset.mem_filter]; tauto⟩)
  exact ⟨fun hs ↦ And.imp id pass4Step_iff.mpr (hsim.1 hs), fun hs ↦ hsim.2 (pass4Step_iff.mp hs)⟩

/-- Exact equivalence between the lazy linear-time four-pass algorithm `LazyAllMergers` and
the abstract four-pass specification `AlgAllMergers`. -/
theorem lazyAllMergers_iff_algAllMergers {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] (A : ι → Finset (Cmd N C))
    (M : Finset (Cmd N C)) :
    LazyAllMergers A M ↔ AlgAllMergers A M := by
  let U := Finset.univ.biUnion A; let ns := sortedNodes U
  have hsub2 {S B} (hSU : S ⊆ U) := passList_rel_iff (B := B) true (fun _ _ ↦ pass2Rel_iff)
    pass2Step_subset hSU fun n _ _ hno ↦ ⟨fun h ↦ (pass2Step_iff.mp h).elim (fun ⟨h2, _⟩ ↦
      let ⟨⟨σ, hσ, h1, _⟩, _⟩ := isType2Parent_iff.mp h2; absurd h1 (hno σ hσ)) (·.2),
    fun hba ↦ hba.symm ▸ pass2Step_iff.mpr (.inr
      ⟨fun h2 ↦ let ⟨⟨σ, hσ, h1, _⟩, _⟩ := isType2Parent_iff.mp h2; hno σ hσ h1, rfl⟩)⟩
  have hsub3 {S B} (hSU : S ⊆ U) := passList_rel_iff (B := B) false (fun _ _ ↦ pass3Rel_iff)
    pass3Step_subset hSU fun n _ _ hno ↦
    ⟨fun h ↦ (pass3Step_iff.mp h).elim (fun ⟨w, hw, hwn, _⟩ ↦ absurd hwn (hno w hw)) (·.2),
     fun hba ↦ hba.symm ▸ pass3Step_iff.mpr (.inr ⟨fun ⟨σ, hσ, hσn, _⟩ ↦ hno σ hσ hσn, rfl⟩)⟩
  have hsub4 {S B} (hSU : S ⊆ U) := passList_rel_iff (B := B) true (fun _ _ ↦ pass4Rel_iff)
    pass4Step_subset hSU fun n _ _ hno ↦
    ⟨fun h ↦ (pass4Step_iff.mp h).elim (fun ⟨w, hw, hwn, _⟩ ↦ absurd hwn (hno w hw)) (·.2),
     fun hba ↦ hba.symm ▸ pass4Step_iff.mpr (.inr ⟨fun ⟨σ, hσ, hσn, _⟩ ↦ hno σ hσ hσn, rfl⟩)⟩
  have hns_img : ∀ x ∈ ns.reverse, x ∈ U.image Cmd.node := fun x hx ↦
    let ⟨σ, hσ, h⟩ := mem_sortedNodes.mp (List.mem_reverse.mp hx); Finset.mem_image.mpr ⟨σ, hσ, h⟩
  have to2 st : Inv1 U [] st → Inv2 U ns.reverse st := fun ⟨hc, hcons, _, hdf⟩ ↦
    ⟨hc, hcons, pairwise_gt_reverse_sortedNodes U, hns_img, st.downNonEmpty, Finset.Subset.rfl,
      hdf, fun _ ↦ .inl⟩
  have to3 st : Inv2 U [] st → Inv3 U ns st := fun ⟨hc, _⟩ ↦ ⟨hc, upperSuffix_sortedNodes U,
    downFlushed_sortedNodes hc.1 _ _, downFlushed_sortedNodes hc.1 _ _⟩
  have to4 st : Inv3 U [] st → Inv4 U ns.reverse st := fun ⟨hc, _, hdfne, hdfc⟩ ↦
    ⟨hc, pairwise_gt_reverse_sortedNodes U, hns_img, hdfne, hdfc⟩
  have hinv0 : Inv1 U ns ⟨U, ∅, ∅, ∅⟩ := ⟨⟨Finset.Subset.rfl, by simp [upFlagClosed_iff],
    Finset.empty_subset _, by simp, Finset.empty_subset _, Finset.empty_subset _⟩, rfl,
    upperSuffix_sortedNodes U, downFlushed_sortedNodes Finset.Subset.rfl _ _⟩
  have hr0 : realizeLazy (N := N) (C := C) ⟨U, ∅, ∅, ∅⟩ = U := by ext; simp [mem_realizeLazy_iff]
  have hrend st (hi : Inv4 U [] st) : realizeLazy st = st.cmds := by
    ext τ; exact mem_realizeLazy_iff_of_not_mem hi.2.2.2.1 hi.2.2.2.2 List.not_mem_nil
  rw [algAllMergers_def]; constructor
  · rintro ⟨st₄, _, ⟨st₁, st₂, st₃, k₁, k₂, k₃, k₄, _, hp1, hp2, hp3, hp4⟩, rfl⟩
    obtain ⟨hi1, ep1⟩ := (lazyPass_sim_of_step pass1_sim).1 hinv0 hp1; rw [hr0] at ep1
    have h1U := passList_subset pass1Step_subset ep1
    obtain ⟨hi2, ep2⟩ := (lazyPass_sim_of_step pass2_sim).1 (to2 st₁ hi1) hp2
    have h2U := (passList_subset pass2Step_subset ep2).trans h1U
    obtain ⟨hi3, ep3⟩ := (lazyPass_sim_of_step pass3_sim).1 (to3 st₂ hi2) hp3
    obtain ⟨hi4, ep4⟩ := (lazyPass_sim_of_step pass4_sim).1 (to4 st₃ hi3) hp4
    rw [hrend st₄ hi4] at ep4; exact ⟨_, _, _, pass1Rel_iff.mpr ep1, (hsub2 h1U).mp ep2,
      (hsub3 h2U).mp ep3, (hsub4 ((passList_subset pass3Step_subset ep3).trans h2U)).mp ep4⟩
  · rintro ⟨S₁, S₂, S₃, ep1, ep2, ep3, ep4⟩; rw [pass1Rel_iff] at ep1
    have h1U := passList_subset pass1Step_subset ep1
    have h2U := (passList_subset pass2Step_subset (pass2Rel_iff.mp ep2)).trans h1U
    have h3U := (passList_subset pass3Step_subset (pass3Rel_iff.mp ep3)).trans h2U
    have hp1' : PassList Pass1Step ns (realizeLazy (N := N) (C := C) ⟨U, ∅, ∅, ∅⟩) S₁ := by
      simpa [ns, hr0, U] using ep1
    obtain ⟨st₁, k₁, hp1, hi1, hr1⟩ := (lazyPass_sim_of_step pass1_sim).2 hinv0 hp1'
    have hp2' : PassList Pass2Step ns.reverse (realizeLazy st₁) S₂ :=
      hr1.symm ▸ (by simpa [ns] using (hsub2 h1U).mpr ep2)
    obtain ⟨st₂, k₂, hp2, hi2, hr2⟩ := (lazyPass_sim_of_step pass2_sim).2 (to2 st₁ hi1) hp2'
    have hp3' : PassList Pass3Step ns (realizeLazy st₂) S₃ :=
      hr2.symm ▸ (by simpa [ns] using (hsub3 h2U).mpr ep3)
    obtain ⟨st₃, k₃, hp3, hi3, hr3⟩ := (lazyPass_sim_of_step pass3_sim).2 (to3 st₂ hi2) hp3'
    have hp4' : PassList Pass4Step ns.reverse (realizeLazy st₃) M :=
      hr3.symm ▸ (by simpa [ns] using (hsub4 h3U).mpr ep4)
    obtain ⟨st₄, k₄, hp4, hi4, hr4⟩ := (lazyPass_sim_of_step pass4_sim).2 (to4 st₃ hi3) hp4'
    exact ⟨st₄, _, ⟨st₁, st₂, st₃, k₁, k₂, k₃, k₄, rfl, hp1, hp2, hp3, hp4⟩,
      hr4.symm.trans (hrend st₄ hi4)⟩

/-- Exact soundness and completeness of the lazy linear-time four-pass algorithm:
`LazyAllMergers A M` holds if and only if `M` is a merger of `A`. -/
theorem lazyAllMergers_iff_isMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) (M : Finset (Cmd N C)) :
    LazyAllMergers A M ↔ IsMerger A M :=
  (lazyAllMergers_iff_algAllMergers A M).trans (algAllMergers_iff_isMerger hjr M)

end Papers.arxiv_2302_09666
end
