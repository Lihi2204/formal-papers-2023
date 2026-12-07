module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v2),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2302_09666.Canonical

/-!
# Update Detection, Sequence Canonization, and Refluence Characterizations

Canonical set execution, state-based and operation-based update detection, and structural
characterizations of pairwise and joint refluence from `arXiv:2302.09666v2`, proved under
standard Lean axioms.

## Main declarations
* `execSet`, `execSet_eq_execSeq_of_isCanonicalSeq`, `execSet_eq_some_iff`,
  `execSet_image_inv_of_execSet_eq_some`, `execSet_eq_bind_of_isInitialSegment`.
* `IsCanonicalCmdSet`, `updateDetectorSet`, `isCanonicalCmdSet_updateDetectorSet`,
  `updateDetector`, `updateDetectorFintype`, `isCanonicalSet_updateDetector`,
  `setApplicable_updateDetector`, `execSet_updateDetector`,
  `eq_updateDetector_of_execSet_eq_some`.
* `cmdsOnNode`, `netCmdOnNode`, `canonizeSet`, `canonizeSet_eq_updateDetector_of_execSeq_eq_some`,
  `exists_isCanonicalSeq_semLe_of_isNonBreaking`.
* `Claim2Cond`, `areRefluent_iff_claim2Cond`, `areJointlyRefluent_of_pairwise_areRefluent`,
  `areJointlyRefluent_iff_pairwise`, `isInitialSegment_inter_of_areRefluent`,
  `execSet_inter_sdiff_of_areRefluent`, `semEquiv_inter_sdiff_of_areRefluent`.
* `nodeIndexSet`, `nodeIndexFinset`, `CheckRefluentCond`,
  `nodeIndexSet_parent_nonempty_iff_between_nonempty`, `areJointlyRefluent_iff_checkRefluentCond`,
  `checkRefluentCond_iff_nodeIndexFinset`.

## Source correspondence
* Section 2.4 (lines 819–846), Theorem 4 part c (lines 792–795), Algorithm 4 / Code 4
  (lines 1409–1462), Theorem 6 (`synchronizing-v2.tex`, lines 921–929), Claim 10
  (lines 1609–1641), Proposition 11 (lines 1643–1661), Claim 12 (lines 1663–1674), and
  Theorem 13 (lines 1679–1742).

## Formalization Notes
* Theorem 6 (`synchronizing-v2.tex`, lines 921–929): on an arbitrary (possibly infinite)
  `ForestNamespace N`, two filesystems `Φ` and `Ψ` may differ at infinitely many nodes. The
  unrestricted set-valued detector `updateDetectorSet Φ Ψ : Set (Cmd N C)` satisfies
  `IsCanonicalCmdSet` unconditionally (`isCanonicalCmdSet_updateDetectorSet`). Packaging the
  commands as a `Finset (Cmd N C)` for finite-sequence execution (`execSet`) requires the sharp
  hypothesis `hfin : {n : N | Φ n ≠ Ψ n}.Finite` (`updateDetector`), which is necessary for any
  `Finset` execution (`finite_diff_of_execSet_eq_some`) and automatic on finite namespaces
  (`updateDetectorFintype`).
-/

public section
namespace Papers.arxiv_2302_09666

private lemma comparable_of_properAnc {N : Type*} [ForestNamespace N] {m n : N}
    (h : IsProperAncestor m n) : Comparable m n :=
  comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor h))

/-! ### 1. Canonical Command Set Execution and Composition -/

section ExecSet
variable {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]

omit [DecidableEq N] [DecidableEq C] in
private lemma val_eq_input_of_setApplicable {A : Finset (Cmd N C)} {Φ : Filesystem N C}
    {σ : Cmd N C} (hA : IsCanonicalSet A) (happ : SetApplicable A Φ) (hσ : σ ∈ A) :
    Φ σ.node = σ.input := by
  classical exact (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond hA).mp happ) σ hσ).1

/-- Execute a command set `A` on `Φ` via any canonical ordering when `A` is canonical. -/
noncomputable def execSet (A : Finset (Cmd N C)) (Φ : Filesystem N C) :
    Option (Filesystem N C) := by
  classical
  if hA : IsCanonicalSet A then
    exact execSeq (exists_isCanonicalSeq_of_isCanonicalSet hA).choose Φ
  else exact none

/-- Non-canonical command sets evaluate to `none` under `execSet`. -/
theorem execSet_eq_none_of_not_isCanonicalSet {A : Finset (Cmd N C)}
    (hA : ¬ IsCanonicalSet A) (Φ : Filesystem N C) : execSet A Φ = none := by
  classical unfold execSet; split_ifs; rfl

/-- Executing a canonical command set `A` agrees with executing any canonical sequence for `A`. -/
theorem execSet_eq_execSeq_of_isCanonicalSeq {A : Finset (Cmd N C)} {α : List (Cmd N C)}
    (hα : IsCanonicalSeq α) (hset : α.toFinset = A) (Φ : Filesystem N C) :
    execSet A Φ = execSeq α Φ := by
  classical unfold execSet; split_ifs with hA
  · have hspec := (exists_isCanonicalSeq_of_isCanonicalSet hA).choose_spec
    exact semEquiv_iff.mp (semEquiv_of_isCanonicalSeq hspec.1 hα (hspec.2.trans hset.symm)) Φ
  · exact absurd (hset ▸ (isCanonicalSeq_iff.mp hα).2.1) hA

@[simp] theorem execSet_empty (Φ : Filesystem N C) :
    execSet (∅ : Finset (Cmd N C)) Φ = some Φ := by
  rw [execSet_eq_execSeq_of_isCanonicalSeq isCanonicalSeq_nil List.toFinset_nil, execSeq_nil]

@[simp] theorem isSome_execSet_iff_setApplicable {A : Finset (Cmd N C)} {Φ : Filesystem N C} :
    (execSet A Φ).isSome ↔ SetApplicable A Φ := by
  by_cases hA : IsCanonicalSet A
  · obtain ⟨α, hα, hset⟩ := exists_isCanonicalSeq_of_isCanonicalSet hA
    rw [execSet_eq_execSeq_of_isCanonicalSeq hα hset, ← seqApplicable_iff]
    exact ⟨fun h ↦ setApplicable_iff.mpr ⟨α, hα, hset, h⟩,
      fun h ↦ (setApplicable_iff_forall_isCanonicalSeq hA).mp h α hα hset⟩
  · simp only [execSet_eq_none_of_not_isCanonicalSet hA, Option.isSome_none, Bool.false_eq_true,
      false_iff]
    rintro h; rcases setApplicable_iff.mp h with ⟨α, hα, rfl, _⟩
    exact hA (isCanonicalSeq_iff.mp hα).2.1

/-- Set execution succeeds with `Ψ` iff some canonical ordering of `A` yields `Ψ`. -/
theorem execSet_eq_some_iff_exists_isCanonicalSeq {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C} :
    execSet A Φ = some Ψ ↔
      ∃ α : List (Cmd N C), IsCanonicalSeq α ∧ α.toFinset = A ∧ execSeq α Φ = some Ψ := by
  refine ⟨fun hexec ↦ ?_, fun ⟨α, hα, hset, hexec⟩ ↦ ?_⟩
  · have hA : IsCanonicalSet A := by
      by_contra hnc; rw [execSet_eq_none_of_not_isCanonicalSet hnc] at hexec; nomatch hexec
    obtain ⟨α, hα, hset⟩ := exists_isCanonicalSeq_of_isCanonicalSet hA
    rw [execSet_eq_execSeq_of_isCanonicalSeq hα hset] at hexec; exact ⟨α, hα, hset, hexec⟩
  · rwa [execSet_eq_execSeq_of_isCanonicalSeq hα hset]

/-- Nodewise characterization of `execSet A Φ = some Ψ`. -/
theorem execSet_eq_some_iff {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C} :
    execSet A Φ = some Ψ ↔ IsCanonicalSet A ∧ SetApplicable A Φ ∧
      (∀ σ ∈ A, Ψ σ.node = σ.output) ∧ (∀ n : N, (∀ σ ∈ A, σ.node ≠ n) → Ψ n = Φ n) := by
  refine ⟨fun hexec ↦ ?_, fun ⟨_, happ, hout, hfix⟩ ↦ ?_⟩
  · obtain ⟨α, hα, rfl, hseq⟩ := execSet_eq_some_iff_exists_isCanonicalSeq.mp hexec
    exact ⟨(isCanonicalSeq_iff.mp hα).2.1,
      setApplicable_iff.mpr ⟨α, hα, rfl, (seqApplicable_iff α Φ).mpr (by simp [hseq])⟩,
      execSeq_eq_some_of_isCanonicalSeq hα hseq⟩
  · obtain ⟨Ψ', hΨ'⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr happ)
    obtain ⟨α, hα, hset, hseq⟩ := execSet_eq_some_iff_exists_isCanonicalSeq.mp hΨ'
    obtain ⟨hout', hfix'⟩ := execSeq_eq_some_of_isCanonicalSeq hα hseq; rw [hset] at hout' hfix'
    suffices h : Ψ' = Ψ by rwa [← h]
    ext n; by_cases hn : ∃ σ ∈ A, σ.node = n
    · obtain ⟨σ, hσ, rfl⟩ := hn; exact (hout' σ hσ).trans (hout σ hσ).symm
    · push Not at hn; exact (hfix' n hn).trans (hfix n hn).symm

theorem val_eq_output_of_execSet_eq_some {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSet A Φ = some Ψ) {σ : Cmd N C} (hσ : σ ∈ A) : Ψ σ.node = σ.output :=
  (execSet_eq_some_iff.mp hexec).2.2.1 σ hσ

theorem val_eq_of_execSet_eq_some_of_forall_node_ne {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSet A Φ = some Ψ) {n : N} (hn : ∀ σ ∈ A, σ.node ≠ n) : Ψ n = Φ n :=
  (execSet_eq_some_iff.mp hexec).2.2.2 n hn

/-- Rollback identity for canonical command sets via elementwise command inversion. -/
theorem execSet_image_inv_of_execSet_eq_some {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSet A Φ = some Ψ) : execSet (A.image Cmd.inv) Ψ = some Φ := by
  obtain ⟨α, hα, rfl, hseq⟩ := execSet_eq_some_iff_exists_isCanonicalSeq.mp hexec
  rw [← toFinset_seqInv, execSet_eq_execSeq_of_isCanonicalSeq (isCanonicalSeq_seqInv hα) rfl]
  exact execSeq_seqInv_of_execSeq_eq_some hseq

/-- Initial-segment decomposition: executing `A` equals executing `B` followed by `A \ B`. -/
theorem execSet_eq_bind_of_isInitialSegment {B A : Finset (Cmd N C)}
    (hseg : IsInitialSegment B A) (Φ : Filesystem N C) :
    execSet A Φ = (execSet B Φ).bind (execSet (A \ B)) := by
  obtain ⟨β, hβ, hβs⟩ :=
    exists_isCanonicalSeq_of_isCanonicalSet (isCanonicalSet_of_isInitialSegment hseg)
  obtain ⟨γ, hγ, hγs⟩ :=
    exists_isCanonicalSeq_of_isCanonicalSet (isCanonicalSet_sdiff_of_isInitialSegment hseg)
  obtain ⟨hβγ, hβγs⟩ := isCanonicalSeq_append_of_isInitialSegment hseg hβ hβs hγ hγs
  rw [execSet_eq_execSeq_of_isCanonicalSeq hβγ hβγs, execSeq_append,
    execSet_eq_execSeq_of_isCanonicalSeq hβ hβs]
  cases execSeq β Φ with
  | none => rfl
  | some Θ => simp [execSet_eq_execSeq_of_isCanonicalSeq hγ hγs]

end ExecSet

/-! ### 2. State-Based Update Detector -/

section UpdateDetector
variable {N C : Type*} [ForestNamespace N]

/-- Unrestricted (`Set`-level) canonical command-set predicate matching Definition 3 on arbitrary
(possibly infinite) namespaces. -/
def IsCanonicalCmdSet (A : Set (Cmd N C)) : Prop :=
  (∀ σ ∈ A, ¬ σ.IsNull) ∧ (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node = τ.node → σ = τ) ∧
    ∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node ≠ τ.node → Comparable σ.node τ.node →
      Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ ExecOrder a b) σ τ ∨
        Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ ExecOrder a b) τ σ

theorem isCanonicalCmdSet_iff {A : Set (Cmd N C)} :
    IsCanonicalCmdSet A ↔
      (∀ σ ∈ A, ¬ σ.IsNull) ∧ (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node = τ.node → σ = τ) ∧
        ∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node ≠ τ.node → Comparable σ.node τ.node →
          Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ ExecOrder a b) σ τ ∨
            Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ ExecOrder a b) τ σ := Iff.rfl

theorem isCanonicalCmdSet_coe_iff {A : Finset (Cmd N C)} :
    IsCanonicalCmdSet (A : Set (Cmd N C)) ↔ IsCanonicalSet A := by
  simp only [IsCanonicalCmdSet, isCanonicalSet_iff, isExecConnected_iff, execChain_iff,
    execPath_iff, Finset.mem_coe]

/-- Unrestricted state-based update detector command set
$A_{\Phi \to \Psi} = \{\langle n, \Phi(n), \Psi(n)\rangle \mid \Phi(n) \neq \Psi(n)\}$
on an arbitrary (possibly infinite) namespace. -/
def updateDetectorSet (Φ Ψ : Filesystem N C) : Set (Cmd N C) :=
  {σ : Cmd N C | σ.input = Φ σ.node ∧ σ.output = Ψ σ.node ∧ Φ σ.node ≠ Ψ σ.node}

theorem updateDetectorSet_def (Φ Ψ : Filesystem N C) :
    updateDetectorSet Φ Ψ =
      {σ : Cmd N C | σ.input = Φ σ.node ∧ σ.output = Ψ σ.node ∧ Φ σ.node ≠ Ψ σ.node} := by
  unfold updateDetectorSet; rfl

@[simp] theorem mem_updateDetectorSet_iff {Φ Ψ : Filesystem N C} {σ : Cmd N C} :
    σ ∈ updateDetectorSet Φ Ψ ↔
      σ.input = Φ σ.node ∧ σ.output = Ψ σ.node ∧ Φ σ.node ≠ Ψ σ.node := Iff.rfl

private lemma updateDetectorSet_pair_of_parent {Φ Ψ : Filesystem N C} {p n : N}
    (hp : ForestNamespace.parent n = some p) (hpm : Φ p ≠ Ψ p) (hnm : Φ n ≠ Ψ n) :
    (IsConstructorPair ⟨p, Φ p, Ψ p⟩ ⟨n, Φ n, Ψ n⟩ ∧ Φ n = .empty) ∨
      (IsDestructorPair ⟨n, Φ n, Ψ n⟩ ⟨p, Φ p, Ψ p⟩ ∧ Ψ n = .empty) := by
  by_cases hn_emp : Φ n = .empty
  · have hΨn : Ψ n ≠ .empty := fun h ↦ hnm (hn_emp.trans h.symm)
    have hΨp : Ψ p = .dir := Ψ.parent_eq_dir_of_ne_empty hp hΨn
    exact Or.inl ⟨isConstructorPair_iff.mpr
      ⟨hp, fun h ↦ hpm (h.trans hΨp.symm), hΨp, hn_emp, hΨn⟩, hn_emp⟩
  · have hΦp : Φ p = .dir := Φ.parent_eq_dir_of_ne_empty hp hn_emp
    have hΨp : Ψ p ≠ .dir := fun h ↦ hpm (hΦp.trans h.symm)
    have hΨn := Ψ.descendant_eq_empty_of_ne_dir (isProperAncestor_of_parent_eq_some hp) hΨp
    exact Or.inr ⟨isDestructorPair_iff.mpr ⟨hp, hn_emp, hΨn, hΦp, hΨp⟩, hΨn⟩

private lemma updateDetectorSet_chain_of_parentIter {Φ Ψ : Filesystem N C} :
    ∀ k : ℕ, ∀ {m n : N}, parentIter (k + 1) n = some m → Φ m ≠ Ψ m → Φ n ≠ Ψ n →
      Relation.TransGen
        (fun a b : Cmd N C ↦ a ∈ updateDetectorSet Φ Ψ ∧
          b ∈ updateDetectorSet Φ Ψ ∧ IsConstructorPair a b)
        ⟨m, Φ m, Ψ m⟩ ⟨n, Φ n, Ψ n⟩ ∨
      Relation.TransGen
        (fun a b : Cmd N C ↦ a ∈ updateDetectorSet Φ Ψ ∧
          b ∈ updateDetectorSet Φ Ψ ∧ IsDestructorPair a b)
        ⟨n, Φ n, Ψ n⟩ ⟨m, Φ m, Ψ m⟩ := by
  intro k
  induction k with
  | zero =>
    intro m n hiter hm hn
    rw [parentIter_one] at hiter
    have hmemM : (⟨m, Φ m, Ψ m⟩ : Cmd N C) ∈ updateDetectorSet Φ Ψ := ⟨rfl, rfl, hm⟩
    have hmemN : (⟨n, Φ n, Ψ n⟩ : Cmd N C) ∈ updateDetectorSet Φ Ψ := ⟨rfl, rfl, hn⟩
    rcases updateDetectorSet_pair_of_parent hiter hm hn with ⟨hc, _⟩ | ⟨hd, _⟩
    · exact Or.inl (Relation.TransGen.single ⟨hmemM, hmemN, hc⟩)
    · exact Or.inr (Relation.TransGen.single ⟨hmemN, hmemM, hd⟩)
  | succ k ih =>
    intro m n hiter hm hn
    rw [parentIter_succ_apply] at hiter
    cases hp : ForestNamespace.parent n with
    | none => simp [hp] at hiter
    | some p =>
      rw [hp, Option.bind_some] at hiter
      have hpm : Φ p ≠ Ψ p := by
        intro hpeq
        have hmp : IsProperAncestor m p :=
          isProperAncestor_iff.mpr ⟨k + 1, Nat.zero_lt_succ k, hiter⟩
        by_cases hpdir : Φ p = .dir
        · exact hm ((Φ.ancestor_eq_dir_of_ne_empty hmp (by simp [hpdir])).trans
            (Ψ.ancestor_eq_dir_of_ne_empty hmp (by simp [← hpeq, hpdir])).symm)
        · have hpn := isProperAncestor_of_parent_eq_some hp
          exact hn ((Φ.descendant_eq_empty_of_ne_dir hpn hpdir).trans
            (Ψ.descendant_eq_empty_of_ne_dir hpn (hpeq ▸ hpdir)).symm)
      have hmemP : (⟨p, Φ p, Ψ p⟩ : Cmd N C) ∈ updateDetectorSet Φ Ψ := ⟨rfl, rfl, hpm⟩
      have hmemN : (⟨n, Φ n, Ψ n⟩ : Cmd N C) ∈ updateDetectorSet Φ Ψ := ⟨rfl, rfl, hn⟩
      rcases ih hiter hm hpm with hcons | hdest
      · have hp_emp : Φ p = .empty := by
          cases hcons with
          | single hs => exact (isConstructorPair_iff.mp hs.2.2).2.2.2.1
          | tail _ hs => exact (isConstructorPair_iff.mp hs.2.2).2.2.2.1
        rcases updateDetectorSet_pair_of_parent hp hpm hn with ⟨hc, _⟩ | ⟨hd, _⟩
        · exact Or.inl (hcons.tail ⟨hmemP, hmemN, hc⟩)
        · have hdir : Φ p = .dir := (isDestructorPair_iff.mp hd).2.2.2.1
          exact absurd (hp_emp.symm.trans hdir) (by simp)
      · have hΨp_emp : Ψ p = .empty := by
          cases hdest using Relation.TransGen.head_induction_on with
          | single hs => exact (isDestructorPair_iff.mp hs.2.2).2.2.1
          | head hs _ => exact (isDestructorPair_iff.mp hs.2.2).2.2.1
        rcases updateDetectorSet_pair_of_parent hp hpm hn with ⟨hc, _⟩ | ⟨hd, _⟩
        · have hdir : Ψ p = .dir := (isConstructorPair_iff.mp hc).2.2.1
          exact absurd (hΨp_emp.symm.trans hdir) (by simp)
        · exact Or.inr (Relation.TransGen.head ⟨hmemN, hmemP, hd⟩ hdest)

private lemma transGen_lift_execOrder {Φ Ψ : Filesystem N C}
    {r : Cmd N C → Cmd N C → Prop} (hr : ∀ a b, r a b → ExecOrder a b) {x y : Cmd N C}
    (h : Relation.TransGen (fun a b ↦ a ∈ updateDetectorSet Φ Ψ ∧
      b ∈ updateDetectorSet Φ Ψ ∧ r a b) x y) :
    Relation.TransGen (fun a b ↦ a ∈ updateDetectorSet Φ Ψ ∧
      b ∈ updateDetectorSet Φ Ψ ∧ ExecOrder a b) x y := by
  induction h with
  | single h1 => exact .single ⟨h1.1, h1.2.1, hr _ _ h1.2.2⟩
  | tail _ h1 ih => exact ih.tail ⟨h1.1, h1.2.1, hr _ _ h1.2.2⟩

/-- The unrestricted state-based update detector set `updateDetectorSet Φ Ψ` is canonical on any
(possibly infinite) `ForestNamespace`. -/
theorem isCanonicalCmdSet_updateDetectorSet (Φ Ψ : Filesystem N C) :
    IsCanonicalCmdSet (updateDetectorSet Φ Ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ; rcases hσ with ⟨hin, hout, hne⟩; rwa [Cmd.isNull_iff, hin, hout]
  · intro σ τ hσ hτ hn
    exact Cmd.ext hn (hσ.1.trans (hn ▸ hτ.1.symm)) (hσ.2.1.trans (hn ▸ hτ.2.1.symm))
  · intro σ τ hσ hτ hne hcomp
    have helper : ∀ {a b : Cmd N C}, a ∈ updateDetectorSet Φ Ψ → b ∈ updateDetectorSet Φ Ψ →
        IsProperAncestor a.node b.node →
        Relation.TransGen (fun x y ↦ x ∈ updateDetectorSet Φ Ψ ∧
          y ∈ updateDetectorSet Φ Ψ ∧ ExecOrder x y) a b ∨
        Relation.TransGen (fun x y ↦ x ∈ updateDetectorSet Φ Ψ ∧
          y ∈ updateDetectorSet Φ Ψ ∧ ExecOrder x y) b a := by
      intro a b ha hb hab
      rcases isProperAncestor_iff.mp hab with ⟨i, hi, hiter⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm 1 k] at hiter
      have ha_eq : (⟨a.node, Φ a.node, Ψ a.node⟩ : Cmd N C) = a :=
        Cmd.ext rfl ha.1.symm ha.2.1.symm
      have hb_eq : (⟨b.node, Φ b.node, Ψ b.node⟩ : Cmd N C) = b :=
        Cmd.ext rfl hb.1.symm hb.2.1.symm
      rcases updateDetectorSet_chain_of_parentIter k hiter ha.2.2 hb.2.2 with hcons | hdest
      · refine Or.inl (ha_eq ▸ hb_eq ▸
          transGen_lift_execOrder (fun _ _ h ↦ execOrder_iff.mpr (Or.inr h)) hcons)
      · refine Or.inr (ha_eq ▸ hb_eq ▸
          transGen_lift_execOrder (fun _ _ h ↦ execOrder_iff.mpr (Or.inl h)) hdest)
    rcases comparable_iff_isProperAncestor_or_eq_or_isProperAncestor.mp hcomp with
      hσ_anc | heq | hτ_anc
    · exact helper hσ hτ hσ_anc
    · exact absurd heq hne
    · exact (helper hτ hσ hτ_anc).symm

/-- State-based update detector command set
$A_{\Phi \to \Psi} = \{\langle n, \Phi(n), \Psi(n)\rangle \mid \Phi(n) \neq \Psi(n)\}$. -/
noncomputable def updateDetector (Φ Ψ : Filesystem N C)
    (hfin : {n : N | Φ n ≠ Ψ n}.Finite) : Finset (Cmd N C) :=
  hfin.toFinset.map ⟨fun n ↦ ⟨n, Φ n, Ψ n⟩, fun _ _ h ↦ congrArg Cmd.node h⟩
theorem updateDetector_def (Φ Ψ : Filesystem N C) (hfin : {n : N | Φ n ≠ Ψ n}.Finite) :
    updateDetector Φ Ψ hfin =
      hfin.toFinset.map ⟨fun n ↦ ⟨n, Φ n, Ψ n⟩, fun _ _ h ↦ congrArg Cmd.node h⟩ := by
  unfold updateDetector; rfl

@[simp] theorem mem_updateDetector_iff {Φ Ψ : Filesystem N C}
    {hfin : {n : N | Φ n ≠ Ψ n}.Finite} {σ : Cmd N C} :
    σ ∈ updateDetector Φ Ψ hfin ↔
      σ.input = Φ σ.node ∧ σ.output = Ψ σ.node ∧ Φ σ.node ≠ Ψ σ.node := by
  simp only [updateDetector, Finset.mem_map, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hne, h⟩ ↦ h ▸ ⟨rfl, rfl, hne⟩,
    fun ⟨hin, hout, hne⟩ ↦ ⟨σ.node, hne, Cmd.ext rfl hin.symm hout.symm⟩⟩

@[simp] theorem coe_updateDetector_eq (Φ Ψ : Filesystem N C)
    (hfin : {n : N | Φ n ≠ Ψ n}.Finite) :
    (updateDetector Φ Ψ hfin : Set (Cmd N C)) = updateDetectorSet Φ Ψ := by
  ext σ; simp [mem_updateDetector_iff, mem_updateDetectorSet_iff]

/-- The state-based update detector command set between any two filesystems is canonical. -/
theorem isCanonicalSet_updateDetector (Φ Ψ : Filesystem N C)
    (hfin : {n : N | Φ n ≠ Ψ n}.Finite) : IsCanonicalSet (updateDetector Φ Ψ hfin) := by
  rw [← isCanonicalCmdSet_coe_iff, coe_updateDetector_eq]
  exact isCanonicalCmdSet_updateDetectorSet Φ Ψ

section UpdateDetectorExec
variable [DecidableEq N] [DecidableEq C]

omit [DecidableEq N] [DecidableEq C] in
/-- The state-based update detector command set `updateDetector Φ Ψ hfin` is applicable to `Φ`. -/
theorem setApplicable_updateDetector (Φ Ψ : Filesystem N C)
    (hfin : {n : N | Φ n ≠ Ψ n}.Finite) : SetApplicable (updateDetector Φ Ψ hfin) Φ := by
  classical
  refine (setApplicable_iff_claim1Cond (isCanonicalSet_updateDetector Φ Ψ hfin)).mpr
    (claim1Cond_iff.mpr fun σ hσ ↦ ?_)
  rcases mem_updateDetector_iff.mp hσ with ⟨hin, hout, _⟩
  have heq_of_no : ∀ {n' : N}, (∀ τ ∈ updateDetector Φ Ψ hfin, τ.node ≠ n') → Φ n' = Ψ n' := by
    intro n' hno; by_contra hne
    exact hno ⟨n', Φ n', Ψ n'⟩ (mem_updateDetector_iff.mpr ⟨rfl, rfl, hne⟩) rfl
  refine ⟨hin.symm, fun hd n' hn' hno ↦ ?_, fun hc n' hn' hno ↦ ?_⟩
  · rw [heq_of_no hno]; exact Ψ.descendant_eq_empty_of_ne_dir hn' (NodeVal.tp_lt_dir_iff.mp
      (lt_of_lt_of_le (hout ▸ (Cmd.isDestructor_iff σ).mp hd) (ValType.le_dir _)))
  · rw [heq_of_no hno]; exact Ψ.ancestor_eq_dir_of_ne_empty hn' (NodeVal.empty_lt_tp_iff.mp
      (lt_of_le_of_lt (ValType.empty_le _) (hout ▸ (Cmd.isConstructor_iff σ).mp hc)))

/-- Executing `updateDetector Φ Ψ hfin` on `Φ` produces `Ψ`. -/
theorem execSet_updateDetector (Φ Ψ : Filesystem N C) (hfin : {n : N | Φ n ≠ Ψ n}.Finite) :
    execSet (updateDetector Φ Ψ hfin) Φ = some Ψ := by
  refine execSet_eq_some_iff.mpr
    ⟨isCanonicalSet_updateDetector Φ Ψ hfin, setApplicable_updateDetector Φ Ψ hfin,
      fun σ hσ ↦ (mem_updateDetector_iff.mp hσ).2.1.symm, fun n hno ↦ ?_⟩
  symm; by_contra hne; exact hno ⟨n, Φ n, Ψ n⟩ (mem_updateDetector_iff.mpr ⟨rfl, rfl, hne⟩) rfl

/-- If executing `A` on `Φ` yields `Ψ`, only finitely many nodes differ between `Φ` and `Ψ`. -/
theorem finite_diff_of_execSet_eq_some {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSet A Φ = some Ψ) : {n : N | Φ n ≠ Ψ n}.Finite := by
  refine (A.image Cmd.node).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.coe_image, Set.mem_image]; by_contra hno; push Not at hno
  exact hn (val_eq_of_execSet_eq_some_of_forall_node_ne hexec
    (fun σ hσ ↦ hno σ (Finset.mem_coe.mpr hσ))).symm

/-- Uniqueness of the canonical command set transforming `Φ` into `Ψ`. -/
theorem eq_updateDetector_of_execSet_eq_some {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSet A Φ = some Ψ) (hfin : {n : N | Φ n ≠ Ψ n}.Finite) :
    A = updateDetector Φ Ψ hfin := by
  rcases execSet_eq_some_iff.mp hexec with ⟨hA, happ, hout, hfix⟩
  ext σ; rw [mem_updateDetector_iff]; constructor
  · intro hσ; have hin := (val_eq_input_of_setApplicable hA happ hσ).symm
    have ho := (hout σ hσ).symm
    exact ⟨hin, ho, fun heq ↦ (isCanonicalSet_iff.mp hA).1 σ hσ
      ((Cmd.isNull_iff σ).mpr (hin.trans (heq.trans ho.symm)))⟩
  · rintro ⟨hin, ho, hne⟩
    obtain ⟨τ, hτ, hnode⟩ : ∃ τ ∈ A, τ.node = σ.node := by
      by_contra hno; push Not at hno; exact hne (hfix σ.node hno).symm
    exact Cmd.ext hnode ((val_eq_input_of_setApplicable hA happ hτ).symm.trans (hnode ▸ hin.symm))
      ((hout τ hτ).symm.trans (hnode ▸ ho.symm)) ▸ hτ

end UpdateDetectorExec

/-- Finite-namespace convenience wrapper for `updateDetector`. -/
noncomputable def updateDetectorFintype [Fintype N] (Φ Ψ : Filesystem N C) : Finset (Cmd N C) :=
  updateDetector Φ Ψ (Set.toFinite {n : N | Φ n ≠ Ψ n})
theorem updateDetectorFintype_def [Fintype N] (Φ Ψ : Filesystem N C) :
    updateDetectorFintype Φ Ψ = updateDetector Φ Ψ (Set.toFinite {n : N | Φ n ≠ Ψ n}) := by
  unfold updateDetectorFintype; rfl
@[simp] theorem mem_updateDetectorFintype_iff [Fintype N] {Φ Ψ : Filesystem N C} {σ : Cmd N C} :
    σ ∈ updateDetectorFintype Φ Ψ ↔
      σ.input = Φ σ.node ∧ σ.output = Ψ σ.node ∧ Φ σ.node ≠ Ψ σ.node := by
  unfold updateDetectorFintype; exact mem_updateDetector_iff
theorem isCanonicalSet_updateDetectorFintype [Fintype N] (Φ Ψ : Filesystem N C) :
    IsCanonicalSet (updateDetectorFintype Φ Ψ) := by
  unfold updateDetectorFintype; exact isCanonicalSet_updateDetector Φ Ψ _
theorem setApplicable_updateDetectorFintype [Fintype N]
    (Φ Ψ : Filesystem N C) : SetApplicable (updateDetectorFintype Φ Ψ) Φ := by
  unfold updateDetectorFintype; exact setApplicable_updateDetector Φ Ψ _
theorem execSet_updateDetectorFintype [Fintype N] [DecidableEq N] [DecidableEq C]
    (Φ Ψ : Filesystem N C) : execSet (updateDetectorFintype Φ Ψ) Φ = some Ψ := by
  unfold updateDetectorFintype; exact execSet_updateDetector Φ Ψ _
theorem eq_updateDetectorFintype_of_execSet_eq_some [Fintype N] [DecidableEq N] [DecidableEq C]
    {A : Finset (Cmd N C)} {Φ Ψ : Filesystem N C} (hexec : execSet A Φ = some Ψ) :
    A = updateDetectorFintype Φ Ψ := by
  unfold updateDetectorFintype; exact eq_updateDetector_of_execSet_eq_some hexec _

end UpdateDetector

/-! ### 3. Transforming Non-Breaking Sequences into Canonical Sequences -/

section CanonizeSeq
section CanonizePure
variable {N C : Type*} [DecidableEq N]

/-- The subsequence of commands in `α` acting on node `n`, preserving relative order. -/
def cmdsOnNode (α : List (Cmd N C)) (n : N) : List (Cmd N C) :=
  α.filter fun σ ↦ decide (σ.node = n)
theorem cmdsOnNode_def (α : List (Cmd N C)) (n : N) :
    cmdsOnNode α n = α.filter fun σ ↦ decide (σ.node = n) := by unfold cmdsOnNode; rfl
@[simp] theorem cmdsOnNode_nil (n : N) : cmdsOnNode ([] : List (Cmd N C)) n = [] := by
  unfold cmdsOnNode; rfl
theorem cmdsOnNode_cons (σ : Cmd N C) (α : List (Cmd N C)) (n : N) :
    cmdsOnNode (σ :: α) n = if σ.node = n then σ :: cmdsOnNode α n else cmdsOnNode α n := by
  simp [cmdsOnNode, List.filter_cons]
@[simp] theorem mem_cmdsOnNode_iff {α : List (Cmd N C)} {n : N} {σ : Cmd N C} :
    σ ∈ cmdsOnNode α n ↔ σ ∈ α ∧ σ.node = n := by simp [cmdsOnNode]
theorem cmdsOnNode_ne_nil_iff {α : List (Cmd N C)} {n : N} :
    cmdsOnNode α n ≠ [] ↔ ∃ σ ∈ α, σ.node = n := by simp [List.eq_nil_iff_forall_not_mem]

variable [DecidableEq C]

/-- The net non-null command on node `n` induced by `α`, or `none` if untouched or null. -/
def netCmdOnNode (α : List (Cmd N C)) (n : N) : Option (Cmd N C) :=
  match cmdsOnNode α n with
  | [] => none
  | c :: cs =>
    let out := ((c :: cs).getLast (List.cons_ne_nil c cs)).output
    if c.input = out then none else some ⟨n, c.input, out⟩
theorem netCmdOnNode_def (α : List (Cmd N C)) (n : N) : netCmdOnNode α n =
    match cmdsOnNode α n with
    | [] => none
    | c :: cs =>
      let out := ((c :: cs).getLast (List.cons_ne_nil c cs)).output
      if c.input = out then none else some ⟨n, c.input, out⟩ := by unfold netCmdOnNode; rfl

theorem netCmdOnNode_eq_some_iff {α : List (Cmd N C)} {n : N} {σ : Cmd N C} :
    netCmdOnNode α n = some σ ↔ σ.node = n ∧ ∃ h : cmdsOnNode α n ≠ [],
      σ.input = ((cmdsOnNode α n).head h).input ∧
      σ.output = ((cmdsOnNode α n).getLast h).output ∧ σ.input ≠ σ.output := by
  unfold netCmdOnNode; cases h : cmdsOnNode α n with
  | nil => simp
  | cons c cs =>
    have hne : c :: cs ≠ [] := List.cons_ne_nil c cs
    dsimp only; split_ifs with heq
    · simp only [false_iff, not_and, not_exists]
      exact fun _ _ hin hout hio ↦ hio (hin.trans (heq.trans hout.symm))
    · simp only [Option.some.injEq]
      exact ⟨fun h' ↦ h' ▸ ⟨rfl, hne, rfl, rfl, heq⟩,
        fun ⟨hnode, _, hin, hout, _⟩ ↦ Cmd.ext hnode.symm hin.symm hout.symm⟩

/-- The canonicalized command set extracted from `α` via one non-null net command per node. -/
def canonizeSet (α : List (Cmd N C)) : Finset (Cmd N C) :=
  ((α.map Cmd.node).filterMap (netCmdOnNode α)).toFinset
theorem canonizeSet_def (α : List (Cmd N C)) :
    canonizeSet α = ((α.map Cmd.node).filterMap (netCmdOnNode α)).toFinset := by
  unfold canonizeSet; rfl

theorem mem_canonizeSet_iff_netCmdOnNode {α : List (Cmd N C)} {σ : Cmd N C} :
    σ ∈ canonizeSet α ↔ netCmdOnNode α σ.node = some σ := by
  simp only [canonizeSet, List.mem_toFinset, List.mem_filterMap, List.mem_map]
  refine ⟨fun ⟨_, ⟨_, _, rfl⟩, hnet⟩ ↦ ?_, fun hnet ↦ ?_⟩
  · rwa [(netCmdOnNode_eq_some_iff.mp hnet).1]
  · obtain ⟨τ, hτ, hτn⟩ := cmdsOnNode_ne_nil_iff.mp (netCmdOnNode_eq_some_iff.mp hnet).2.choose
    exact ⟨σ.node, ⟨τ, hτ, hτn⟩, hnet⟩

theorem mem_canonizeSet_iff {α : List (Cmd N C)} {σ : Cmd N C} :
    σ ∈ canonizeSet α ↔ ∃ h : cmdsOnNode α σ.node ≠ [],
      σ.input = ((cmdsOnNode α σ.node).head h).input ∧
      σ.output = ((cmdsOnNode α σ.node).getLast h).output ∧ σ.input ≠ σ.output := by
  rw [mem_canonizeSet_iff_netCmdOnNode, netCmdOnNode_eq_some_iff]; simp

/-- Two sequences with identical per-node command subsequences yield the same `canonizeSet`. -/
theorem canonizeSet_eq_of_cmdsOnNode_eq {α β : List (Cmd N C)}
    (h : ∀ n : N, cmdsOnNode α n = cmdsOnNode β n) : canonizeSet α = canonizeSet β := by
  ext σ; simp only [mem_canonizeSet_iff, h σ.node]

/-- Every node acted on by `canonizeSet α` is mentioned in `α`. -/
theorem image_node_canonizeSet_subset (α : List (Cmd N C)) :
    (canonizeSet α).image Cmd.node ⊆ (α.map Cmd.node).toFinset := by
  intro n hn; rcases Finset.mem_image.mp hn with ⟨σ, hσ, rfl⟩
  obtain ⟨τ, hτ, hτn⟩ := cmdsOnNode_ne_nil_iff.mp (mem_canonizeSet_iff.mp hσ).choose
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨τ, hτ, hτn⟩)

end CanonizePure

section CanonizeExec
variable {N C : Type*} [ForestNamespace N] [DecidableEq N]

private lemma execSeq_eq_some_cmdsOnNode {α : List (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSeq α Φ = some Ψ) (n : N) :
    (cmdsOnNode α n = [] → Ψ n = Φ n) ∧ (∀ h : cmdsOnNode α n ≠ [],
      ((cmdsOnNode α n).head h).input = Φ n ∧ ((cmdsOnNode α n).getLast h).output = Ψ n) := by
  induction α generalizing Φ with
  | nil => simp only [execSeq_nil, Option.some.injEq] at hexec; subst hexec; simp
  | cons σ β ih =>
    rcases Option.bind_eq_some_iff.mp hexec with ⟨Θ, hσcmd, hβexec⟩
    rcases execCmd_eq_some_iff.mp hσcmd with ⟨hσapp, rfl⟩
    obtain ⟨ih_nil, ih_ne⟩ := ih hβexec; by_cases hsn : σ.node = n
    · subst hsn
      have hcons : cmdsOnNode (σ :: β) σ.node = σ :: cmdsOnNode β σ.node := by
        simp [cmdsOnNode_cons]
      refine ⟨fun hnil ↦ absurd (hcons ▸ hnil) (List.cons_ne_nil _ _), fun hne ↦
        ⟨by simp [hcons, ((Cmd.applicable_def σ Φ).mp hσapp).1], ?_⟩⟩
      by_cases hβnil : cmdsOnNode β σ.node = []
      · have hlast : (cmdsOnNode (σ :: β) σ.node).getLast hne = σ := by simp [hcons, hβnil]
        rw [hlast, ih_nil hβnil, Cmd.apply_node]
      · have hlast : (cmdsOnNode (σ :: β) σ.node).getLast hne =
            (cmdsOnNode β σ.node).getLast hβnil := by simp [hcons, List.getLast_cons hβnil]
        rw [hlast, (ih_ne hβnil).2]
    · have hcons : cmdsOnNode (σ :: β) n = cmdsOnNode β n := by simp [cmdsOnNode_cons, hsn]
      have hΘn : (σ.apply Φ hσapp) n = Φ n := Cmd.apply_ne σ Φ hσapp (Ne.symm hsn)
      refine ⟨fun hnil ↦ (ih_nil (hcons ▸ hnil)).trans hΘn, fun hne ↦ ?_⟩
      have hβne : cmdsOnNode β n ≠ [] := hcons ▸ hne
      have hh : (cmdsOnNode (σ :: β) n).head hne = (cmdsOnNode β n).head hβne := by congr 1
      have hl : (cmdsOnNode (σ :: β) n).getLast hne = (cmdsOnNode β n).getLast hβne := by congr 1
      rw [hh, hl]; exact ⟨(ih_ne hβne).1.trans hΘn, (ih_ne hβne).2⟩

omit [DecidableEq N] in
/-- Executing a finite sequence `α` modifies at most the finitely many nodes mentioned in `α`. -/
theorem finite_diff_of_execSeq_eq_some {α : List (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSeq α Φ = some Ψ) : {n : N | Φ n ≠ Ψ n}.Finite := by
  classical
  refine (α.map Cmd.node).toFinset.finite_toSet.subset fun n hn ↦ ?_
  have hne : cmdsOnNode α n ≠ [] := fun hnil ↦
    hn ((execSeq_eq_some_cmdsOnNode hexec n).1 hnil).symm
  obtain ⟨τ, hτ, hτn⟩ := cmdsOnNode_ne_nil_iff.mp hne
  exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨τ, hτ, hτn⟩))

variable [DecidableEq C]

/-- Whenever `execSeq α Φ = some Ψ`, `canonizeSet α` coincides with `updateDetector Φ Ψ hfin`. -/
theorem canonizeSet_eq_updateDetector_of_execSeq_eq_some {α : List (Cmd N C)}
    {Φ Ψ : Filesystem N C} (hexec : execSeq α Φ = some Ψ) (hfin : {n : N | Φ n ≠ Ψ n}.Finite) :
    canonizeSet α = updateDetector Φ Ψ hfin := by
  ext σ; rw [mem_canonizeSet_iff, mem_updateDetector_iff]
  obtain ⟨hnil, hne_spec⟩ := execSeq_eq_some_cmdsOnNode hexec σ.node; constructor
  · rintro ⟨hne, hin, hout, hio⟩; obtain ⟨hhead, hlast⟩ := hne_spec hne
    exact ⟨hin.trans hhead, hout.trans hlast, (hin.trans hhead) ▸ (hout.trans hlast) ▸ hio⟩
  · rintro ⟨hin, hout, hne_val⟩
    have hne : cmdsOnNode α σ.node ≠ [] := fun h0 ↦ hne_val (hnil h0).symm
    obtain ⟨hhead, hlast⟩ := hne_spec hne
    exact ⟨hne, hin.trans hhead.symm, hout.trans hlast.symm, hin ▸ hout ▸ hne_val⟩

/-- If `α` is non-breaking, then `canonizeSet α` is a canonical command set. -/
theorem isCanonicalSet_canonizeSet_of_isNonBreaking {α : List (Cmd N C)}
    (hnb : IsNonBreaking α) : IsCanonicalSet (canonizeSet α) := by
  obtain ⟨Φ, hΦ⟩ := isNonBreaking_iff.mp hnb
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp ((seqApplicable_iff α Φ).mp hΦ)
  rw [canonizeSet_eq_updateDetector_of_execSeq_eq_some hΨ (finite_diff_of_execSeq_eq_some hΨ)]
  exact isCanonicalSet_updateDetector Φ Ψ _

/-- On every filesystem `Φ` where `α` succeeds with `Ψ`, executing `canonizeSet α` yields `Ψ`. -/
theorem execSet_canonizeSet_of_execSeq_eq_some {α : List (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hexec : execSeq α Φ = some Ψ) : execSet (canonizeSet α) Φ = some Ψ := by
  rw [canonizeSet_eq_updateDetector_of_execSeq_eq_some hexec
    (finite_diff_of_execSeq_eq_some hexec)]
  exact execSet_updateDetector Φ Ψ _

/-- Any canonical sequence whose command set is `canonizeSet α` semantically extends `α`. -/
theorem semLe_of_isCanonicalSeq_canonizeSet {α αStar : List (Cmd N C)}
    (hStar : IsCanonicalSeq αStar) (hset : αStar.toFinset = canonizeSet α) : SemLe α αStar := by
  refine semLe_iff.mpr fun Φ hΦ ↦ ?_
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp ((seqApplicable_iff α Φ).mp hΦ)
  rw [hΨ, ← execSet_eq_execSeq_of_isCanonicalSeq hStar hset,
    execSet_canonizeSet_of_execSeq_eq_some hΨ]

/-- Every non-breaking sequence `α` transforms into a canonical sequence `αStar` extending `α`. -/
theorem exists_isCanonicalSeq_semLe_of_isNonBreaking {α : List (Cmd N C)}
    (hnb : IsNonBreaking α) :
    ∃ αStar : List (Cmd N C), IsCanonicalSeq αStar ∧ αStar.toFinset = canonizeSet α ∧
      SemLe α αStar ∧ (αStar.map Cmd.node).toFinset ⊆ (α.map Cmd.node).toFinset := by
  obtain ⟨αStar, hStar, hset⟩ :=
    exists_isCanonicalSeq_of_isCanonicalSet (isCanonicalSet_canonizeSet_of_isNonBreaking hnb)
  refine ⟨αStar, hStar, hset, semLe_of_isCanonicalSeq_canonizeSet hStar hset, ?_⟩
  have himg : (αStar.map Cmd.node).toFinset = αStar.toFinset.image Cmd.node := by ext; simp
  rw [himg, hset]; exact image_node_canonizeSet_subset α

end CanonizeExec
end CanonizeSeq

/-! ### 4. Characterizing Pairwise Refluent Command Sets -/

section PairwiseRefluence

private lemma exists_parent_step_of_isProperAncestor {N : Type*} [ForestNamespace N]
    {P : N → Prop} {m n : N} (hmn : IsProperAncestor m n) (hn : P n) (hm : ¬ P m) :
    ∃ c p : N, ForestNamespace.parent c = some p ∧ IsAncestor m p ∧ IsAncestor c n ∧
      P c ∧ ¬ P p := by
  classical
  rcases isProperAncestor_iff.mp hmn with ⟨k, hk, hiter⟩; induction k generalizing n with
  | zero => omega
  | succ j ih =>
    rw [parentIter_succ_apply] at hiter; cases hp : ForestNamespace.parent n with
    | none => simp [hp] at hiter
    | some q =>
      rw [hp, Option.bind_some] at hiter; by_cases hPq : P q
      · cases j with
        | zero =>
          simp only [parentIter_zero, Option.some.injEq] at hiter
          exact absurd (hiter ▸ hPq) hm
        | succ j' =>
          have h1 : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le j')
          obtain ⟨c, p, hcp, hmp, hcq, hPc, hnPp⟩ :=
            ih (isProperAncestor_iff.mpr ⟨j' + 1, h1, hiter⟩) hPq h1 hiter
          exact ⟨c, p, hcp, hmp, isAncestor_trans hcq
            (isAncestor_of_isProperAncestor (isProperAncestor_of_parent_eq_some hp)), hPc, hnPp⟩
      · exact ⟨n, q, hp, isAncestor_iff.mpr ⟨j, hiter⟩, isAncestor_refl n, hn, hPq⟩

variable {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]

/-- Structural conditions characterizing when two canonical command sets `A` and `B` are
refluent. -/
def Claim2Cond (A B : Finset (Cmd N C)) : Prop :=
  (∀ σ ∈ A, ∀ τ ∈ B, σ.node = τ.node → σ.input = τ.input) ∧
  (∀ σ ∈ A ∪ B, ∀ τ ∈ A ∪ B, Comparable σ.node τ.node →
    ∀ n' : N, IsProperAncestor σ.node n' → IsProperAncestor n' τ.node →
      ∃ ρ ∈ A ∪ B, ρ.node = n') ∧
  (∀ σ ∈ A ∪ B, ∀ τ ∈ A ∪ B, ForestNamespace.parent τ.node = some σ.node →
    ((((∃ ρ ∈ A, ρ.node = τ.node) ∧ ∀ ρ ∈ A, ρ.node ≠ σ.node) ∨
      ((∃ ρ ∈ B, ρ.node = τ.node) ∧ ∀ ρ ∈ B, ρ.node ≠ σ.node)) → σ.input = .dir) ∧
    ((((∃ ρ ∈ A, ρ.node = σ.node) ∧ ∀ ρ ∈ A, ρ.node ≠ τ.node) ∨
      ((∃ ρ ∈ B, ρ.node = σ.node) ∧ ∀ ρ ∈ B, ρ.node ≠ τ.node)) → τ.input = .empty))

theorem claim2Cond_iff {A B : Finset (Cmd N C)} : Claim2Cond A B ↔
    (∀ σ ∈ A, ∀ τ ∈ B, σ.node = τ.node → σ.input = τ.input) ∧
    (∀ σ ∈ A ∪ B, ∀ τ ∈ A ∪ B, Comparable σ.node τ.node →
      ∀ n' : N, IsProperAncestor σ.node n' → IsProperAncestor n' τ.node →
        ∃ ρ ∈ A ∪ B, ρ.node = n') ∧
    (∀ σ ∈ A ∪ B, ∀ τ ∈ A ∪ B, ForestNamespace.parent τ.node = some σ.node →
      ((((∃ ρ ∈ A, ρ.node = τ.node) ∧ ∀ ρ ∈ A, ρ.node ≠ σ.node) ∨
        ((∃ ρ ∈ B, ρ.node = τ.node) ∧ ∀ ρ ∈ B, ρ.node ≠ σ.node)) → σ.input = .dir) ∧
      ((((∃ ρ ∈ A, ρ.node = σ.node) ∧ ∀ ρ ∈ A, ρ.node ≠ τ.node) ∨
        ((∃ ρ ∈ B, ρ.node = σ.node) ∧ ∀ ρ ∈ B, ρ.node ≠ τ.node)) → τ.input = .empty)) := Iff.rfl

omit [DecidableEq N] [DecidableEq C] in
private lemma ancestor_eq_dir_of_setApplicable_of_forall_node_ne
    {S : Finset (Cmd N C)} {Φ : Filesystem N C} {σ : Cmd N C} {m : N}
    (hS : IsCanonicalSet S) (happ : SetApplicable S Φ) (hσ : σ ∈ S)
    (hm : IsProperAncestor m σ.node) (hno : ∀ ρ ∈ S, ρ.node ≠ m) : Φ m = .dir := by
  classical
  rcases claim1Cond_iff.mp ((setApplicable_iff_claim1Cond hS).mp happ) σ hσ with ⟨hin, _, hc⟩
  by_cases hσemp : σ.input = .empty
  · have hout : σ.output ≠ .empty := fun ho ↦
      (isCanonicalSet_iff.mp hS).1 σ hσ ((Cmd.isNull_iff σ).mpr (hσemp.trans ho.symm))
    exact hc (by rwa [Cmd.isConstructor_iff, hσemp, NodeVal.tp_empty, NodeVal.empty_lt_tp_iff])
      m hm hno
  · exact Φ.ancestor_eq_dir_of_ne_empty hm (hin.symm ▸ hσemp)

omit [DecidableEq N] [DecidableEq C] in
private lemma descendant_eq_empty_of_setApplicable_of_forall_node_ne
    {S : Finset (Cmd N C)} {Φ : Filesystem N C} {σ : Cmd N C} {m : N}
    (hS : IsCanonicalSet S) (happ : SetApplicable S Φ) (hσ : σ ∈ S)
    (hm : IsProperAncestor σ.node m) (hno : ∀ ρ ∈ S, ρ.node ≠ m) : Φ m = .empty := by
  classical
  rcases claim1Cond_iff.mp ((setApplicable_iff_claim1Cond hS).mp happ) σ hσ with ⟨hin, hd, _⟩
  by_cases hσdir : σ.input = .dir
  · have hout : σ.output ≠ .dir := fun ho ↦
      (isCanonicalSet_iff.mp hS).1 σ hσ ((Cmd.isNull_iff σ).mpr (hσdir.trans ho.symm))
    exact hd (by rwa [Cmd.isDestructor_iff, hσdir, NodeVal.tp_dir, NodeVal.tp_lt_dir_iff])
      m hm hno
  · exact Φ.descendant_eq_empty_of_ne_dir hm (hin.symm ▸ hσdir)

omit [DecidableEq N] [DecidableEq C] in
private lemma exists_common_filesystem_with_spec {ι : Type*} {A : ι → Finset (Cmd N C)}
    (hin : ∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, σ.node = τ.node → σ.input = τ.input)
    (hbet : ∀ i j {σ τ : Cmd N C} {m : N}, σ ∈ A i → τ ∈ A j →
      IsProperAncestor σ.node m → IsProperAncestor m τ.node → ∃ k, ∃ ρ ∈ A k, ρ.node = m)
    (hpar : ∀ i j {σ τ : Cmd N C}, σ ∈ A i → τ ∈ A j →
      ForestNamespace.parent τ.node = some σ.node → τ.input ≠ .empty → σ.input = .dir) :
    ∃ Φ : Filesystem N C, (∀ i, ∀ σ ∈ A i, Φ σ.node = σ.input) ∧
      (∀ n, (¬ ∃ i, ∃ σ ∈ A i, σ.node = n) →
        (∃ i, ∃ τ ∈ A i, IsProperAncestor n τ.node) → Φ n = .dir) ∧
      (∀ n, (¬ ∃ i, ∃ σ ∈ A i, σ.node = n) →
        (¬ ∃ i, ∃ τ ∈ A i, IsProperAncestor n τ.node) → Φ n = .empty) := by
  classical
  let val : N → NodeVal C := fun n ↦
    if h : ∃ i, ∃ σ ∈ A i, σ.node = n then h.choose_spec.choose.input
    else if ∃ i, ∃ τ ∈ A i, IsProperAncestor n τ.node then .dir else .empty
  have hval_mem : ∀ (i : ι) {σ : Cmd N C}, σ ∈ A i → val σ.node = σ.input := fun i {σ} hσ ↦ by
    have hex : ∃ j, ∃ ρ ∈ A j, ρ.node = σ.node := ⟨i, σ, hσ, rfl⟩
    simp only [val, hex, ↓reduceDIte]; have hρ := hex.choose_spec.choose_spec
    exact hin hex.choose i _ hρ.1 σ hσ hρ.2
  have htree : HasTreeProperty val := hasTreeProperty_iff.mpr fun p n hp hn ↦ by
    by_cases hnU : ∃ j, ∃ τ ∈ A j, τ.node = n
    · obtain ⟨j, τ, hτ, rfl⟩ := hnU; rw [hval_mem j hτ] at hn
      by_cases hpU : ∃ i, ∃ σ ∈ A i, σ.node = p
      · obtain ⟨i, σ, hσ, rfl⟩ := hpU; rw [hval_mem i hσ]; exact hpar i j hσ hτ hp hn
      · simp [val, hpU, show ∃ k, ∃ ρ ∈ A k, IsProperAncestor p ρ.node from
          ⟨j, τ, hτ, isProperAncestor_of_parent_eq_some hp⟩]
    · by_cases hn_anc : ∃ j, ∃ τ ∈ A j, IsProperAncestor n τ.node
      · obtain ⟨j, τ, hτ, hnτ⟩ := hn_anc
        have hpU : ¬ ∃ i, ∃ σ ∈ A i, σ.node = p := fun ⟨i, σ, hσ, heq⟩ ↦
          hnU (hbet i j hσ hτ (heq ▸ isProperAncestor_of_parent_eq_some hp) hnτ)
        simp [val, hpU, show ∃ k, ∃ ρ ∈ A k, IsProperAncestor p ρ.node from
          ⟨j, τ, hτ, isProperAncestor_trans (isProperAncestor_of_parent_eq_some hp) hnτ⟩]
      · simp [val, hnU, hn_anc] at hn
  exact ⟨⟨val, htree⟩, fun i σ hσ ↦ hval_mem i hσ,
    fun n hno hanc ↦ by simp [val, hno, hanc], fun n hno hnoanc ↦ by simp [val, hno, hnoanc]⟩

private lemma input_eq_of_mem_union {A B : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) (hB : IsCanonicalSet B) (hcond : Claim2Cond A B)
    {σ τ : Cmd N C} (hσ : σ ∈ A ∪ B) (hτ : τ ∈ A ∪ B) (hn : σ.node = τ.node) :
    σ.input = τ.input := by
  rcases Finset.mem_union.mp hσ with hσA | hσB <;> rcases Finset.mem_union.mp hτ with hτA | hτB
  exacts [congrArg Cmd.input ((isCanonicalSet_iff.mp hA).2.1 hσA hτA hn),
    (claim2Cond_iff.mp hcond).1 σ hσA τ hτB hn,
    ((claim2Cond_iff.mp hcond).1 τ hτA σ hσB hn.symm).symm,
    congrArg Cmd.input ((isCanonicalSet_iff.mp hB).2.1 hσB hτB hn)]

/-- Two canonical command sets `A` and `B` are refluent if and only if `Claim2Cond A B` holds. -/
theorem areRefluent_iff_claim2Cond {A B : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) (hB : IsCanonicalSet B) : AreRefluent A B ↔ Claim2Cond A B := by
  constructor
  · intro href; rcases (areRefluent_iff.mp href).2.2 with ⟨Φ, hΦA, hΦB⟩
    have hin_u : ∀ {ξ : Cmd N C}, ξ ∈ A ∪ B → Φ ξ.node = ξ.input := fun {ξ} hξ ↦
      (Finset.mem_union.mp hξ).elim (val_eq_input_of_setApplicable hA hΦA)
        (val_eq_input_of_setApplicable hB hΦB)
    refine claim2Cond_iff.mpr ⟨fun σ hσ τ hτ hn ↦ (hin_u (Finset.mem_union_left B hσ)).symm.trans
        (hn ▸ hin_u (Finset.mem_union_right A hτ)),
      fun σ hσ τ hτ _ n' hσn' hn'τ ↦ ?_, fun σ hσ τ hτ hp ↦ ⟨?_, ?_⟩⟩
    · by_contra hno; push Not at hno
      have hnoA : ∀ ρ ∈ A, ρ.node ≠ n' := fun ρ hρ ↦ hno ρ (Finset.mem_union_left B hρ)
      have hnoB : ∀ ρ ∈ B, ρ.node ≠ n' := fun ρ hρ ↦ hno ρ (Finset.mem_union_right A hρ)
      have hemp : Φ n' = .empty := (Finset.mem_union.mp hσ).elim
        (fun h ↦ descendant_eq_empty_of_setApplicable_of_forall_node_ne hA hΦA h hσn' hnoA)
        (fun h ↦ descendant_eq_empty_of_setApplicable_of_forall_node_ne hB hΦB h hσn' hnoB)
      have hdir : Φ n' = .dir := (Finset.mem_union.mp hτ).elim
        (fun h ↦ ancestor_eq_dir_of_setApplicable_of_forall_node_ne hA hΦA h hn'τ hnoA)
        (fun h ↦ ancestor_eq_dir_of_setApplicable_of_forall_node_ne hB hΦB h hn'τ hnoB)
      simp [hemp] at hdir
    · rintro (⟨⟨ρ, hρA, hρt⟩, hnoA⟩ | ⟨⟨ρ, hρB, hρt⟩, hnoB⟩) <;> rw [← hin_u hσ]
      exacts [ancestor_eq_dir_of_setApplicable_of_forall_node_ne hA hΦA hρA
          (hρt ▸ isProperAncestor_of_parent_eq_some hp) hnoA,
        ancestor_eq_dir_of_setApplicable_of_forall_node_ne hB hΦB hρB
          (hρt ▸ isProperAncestor_of_parent_eq_some hp) hnoB]
    · rintro (⟨⟨ρ, hρA, hρs⟩, hnoA⟩ | ⟨⟨ρ, hρB, hρs⟩, hnoB⟩) <;> rw [← hin_u hτ]
      exacts [descendant_eq_empty_of_setApplicable_of_forall_node_ne hA hΦA hρA
          (hρs ▸ isProperAncestor_of_parent_eq_some hp) hnoA,
        descendant_eq_empty_of_setApplicable_of_forall_node_ne hB hΦB hρB
          (hρs ▸ isProperAncestor_of_parent_eq_some hp) hnoB]
  · intro hcond; classical
    rcases claim2Cond_iff.mp hcond with ⟨_, hb, hc⟩
    let F : Bool → Finset (Cmd N C) := fun b ↦ if b then A else B
    have hFcan : ∀ b, IsCanonicalSet (F b) := Bool.rec hB hA
    have hFU : ∀ {b} {ξ : Cmd N C}, ξ ∈ F b → ξ ∈ A ∪ B := by
      intro b ξ; cases b
      exacts [Finset.mem_union_right A, Finset.mem_union_left B]
    have hUF : ∀ {ξ : Cmd N C}, ξ ∈ A ∪ B → ∃ b, ξ ∈ F b := fun hξ ↦
      (Finset.mem_union.mp hξ).elim (⟨true, ·⟩) (⟨false, ·⟩)
    have hbetU : ∀ {σ τ : Cmd N C} {m : N}, σ ∈ A ∪ B → τ ∈ A ∪ B →
        IsProperAncestor σ.node m → IsProperAncestor m τ.node → ∃ ρ ∈ A ∪ B, ρ.node = m :=
      fun hσ hτ h1 h2 ↦ hb _ hσ _ hτ (comparable_of_properAnc (isProperAncestor_trans h1 h2))
        _ h1 h2
    have hboth : ∀ (S : Finset (Cmd N C)), IsCanonicalSet S → S ⊆ A ∪ B →
        ∀ {σ τ : Cmd N C}, σ ∈ A ∪ B → τ ∈ A ∪ B → ForestNamespace.parent τ.node = some σ.node →
          τ.input ≠ .empty → (∃ ρ ∈ S, ρ.node = σ.node) ∧ (∃ ρ ∈ S, ρ.node = τ.node) →
          σ.input = .dir := by
      intro S hS hSU σ τ hσU hτU hp hn ⟨⟨σS, hσS, hσSn⟩, ⟨τS, hτS, hτSn⟩⟩
      have hσin := input_eq_of_mem_union hA hB hcond hσU (hSU hσS) hσSn.symm
      have hτin := input_eq_of_mem_union hA hB hcond hτU (hSU hτS) hτSn.symm
      rcases isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet hS hσS hτS
          (by rwa [hτSn, hσSn]) with hcp | hdp
      exacts [absurd (hτin.trans (isConstructorPair_iff.mp hcp).2.2.2.1) hn,
        hσin.trans (isDestructorPair_iff.mp hdp).2.2.2.1]
    obtain ⟨Φ, hΦ_mem, hΦ_dir, hΦ_emp⟩ := exists_common_filesystem_with_spec (A := F)
      (fun i j σ hσ τ hτ hn ↦ input_eq_of_mem_union hA hB hcond (hFU hσ) (hFU hτ) hn)
      (fun i j {_ _ _} hσ hτ h1 h2 ↦
        let ⟨ρ, hρU, hρm⟩ := hbetU (hFU hσ) (hFU hτ) h1 h2
        let ⟨k, hρk⟩ := hUF hρU; ⟨k, ρ, hρk, hρm⟩)
      (fun i j {σ τ} hσ hτ hp hn ↦ by
        have hσU := hFU hσ; have hτU := hFU hτ
        by_cases hbA : (∃ ρ ∈ A, ρ.node = σ.node) ∧ (∃ ρ ∈ A, ρ.node = τ.node)
        · exact hboth A hA Finset.subset_union_left hσU hτU hp hn hbA
        · by_cases hbB : (∃ ρ ∈ B, ρ.node = σ.node) ∧ (∃ ρ ∈ B, ρ.node = τ.node)
          · exact hboth B hB Finset.subset_union_right hσU hτU hp hn hbB
          · exact (hc σ hσU τ hτU hp).1 ((Finset.mem_union.mp hτU).imp
              (fun hτA ↦ ⟨⟨τ, hτA, rfl⟩, fun ρ hρA hs ↦ hbA ⟨⟨ρ, hρA, hs⟩, τ, hτA, rfl⟩⟩)
              (fun hτB ↦ ⟨⟨τ, hτB, rfl⟩, fun ρ hρB hs ↦ hbB ⟨⟨ρ, hρB, hs⟩, τ, hτB, rfl⟩⟩)))
    have hΦ_u : ∀ {ξ : Cmd N C}, ξ ∈ A ∪ B → Φ ξ.node = ξ.input := fun hξ ↦
      let ⟨b, hbξ⟩ := hUF hξ; hΦ_mem b _ hbξ
    have hSetApp : ∀ b : Bool, SetApplicable (F b) Φ := fun b ↦ by
      refine (setApplicable_iff_claim1Cond (hFcan b)).mpr (claim1Cond_iff.mpr fun σ hσb ↦
        ⟨hΦ_mem b σ hσb, fun _ n' hσn' hnob ↦ ?_, fun _ n' hn'σ hnob ↦ ?_⟩)
      · by_cases hn'F : ∃ k, ∃ μ ∈ F k, μ.node = n'
        · obtain ⟨k, μ, hμk, rfl⟩ := hn'F
          obtain ⟨c, p, hcp, hσp, hcμ, hnFc, hnnFp⟩ := exists_parent_step_of_isProperAncestor
            (P := fun x ↦ ¬ ∃ ρ ∈ F b, ρ.node = x) hσn' (fun ⟨ρ, hρ, hn⟩ ↦ hnob ρ hρ hn)
            (not_not.mpr ⟨σ, hσb, rfl⟩)
          obtain ⟨ρp, hρpF, hρpn⟩ := not_not.mp hnnFp
          obtain ⟨γ, hγU, hγc⟩ : ∃ ξ ∈ A ∪ B, ξ.node = c :=
            (isAncestor_iff_isProperAncestor_or_eq.mp hcμ).elim
              (fun hprop ↦ hbetU (hFU hσb) (hFU hμk)
                (isProperAncestor_of_isAncestor_of_isProperAncestor hσp
                  (isProperAncestor_of_parent_eq_some hcp)) hprop)
              (fun heq ↦ ⟨μ, hFU hμk, heq.symm⟩)
          have hγemp : γ.input = .empty := (hc ρp (hFU hρpF) γ hγU (by rwa [hγc, hρpn])).2 <| by
            cases b
            exacts [Or.inr ⟨⟨ρp, hρpF, rfl⟩, fun ρ hρ hr ↦ hnFc ⟨ρ, hρ, hr.trans hγc⟩⟩,
              Or.inl ⟨⟨ρp, hρpF, rfl⟩, fun ρ hρ hr ↦ hnFc ⟨ρ, hρ, hr.trans hγc⟩⟩]
          have hΦc : Φ c = .empty := by rw [← hγc]; exact (hΦ_u hγU).trans hγemp
          exact (isAncestor_iff_isProperAncestor_or_eq.mp hcμ).elim
            (fun hprop ↦ Φ.descendant_eq_empty_of_ne_dir hprop (by simp [hΦc])) (· ▸ hΦc)
        · exact hΦ_emp n' hn'F fun ⟨k, τ, hτk, hn'τ⟩ ↦ hn'F <|
            let ⟨ρ, hρU, hρn⟩ := hbetU (hFU hσb) (hFU hτk) hσn' hn'τ
            let ⟨b', hρb'⟩ := hUF hρU; ⟨b', ρ, hρb', hρn⟩
      · by_cases hn'F : ∃ k, ∃ μ ∈ F k, μ.node = n'
        · obtain ⟨k, μ, hμk, rfl⟩ := hn'F
          obtain ⟨c, p, hcp, hμp, hcσ, ⟨γ, hγF, hγc⟩, hnFp⟩ :=
            exists_parent_step_of_isProperAncestor (P := fun x ↦ ∃ ρ ∈ F b, ρ.node = x) hn'σ
              ⟨σ, hσb, rfl⟩ (fun ⟨ρ, hρ, hn⟩ ↦ hnob ρ hρ hn)
          obtain ⟨αp, hαpU, hαpn⟩ : ∃ ξ ∈ A ∪ B, ξ.node = p :=
            (isAncestor_iff_isProperAncestor_or_eq.mp hμp).elim
              (fun hprop ↦ hbetU (hFU hμk) (hFU hσb) hprop
                (isProperAncestor_of_isProperAncestor_of_isAncestor
                  (isProperAncestor_of_parent_eq_some hcp) hcσ))
              (fun heq ↦ ⟨μ, hFU hμk, heq⟩)
          have hαdir : αp.input = .dir := (hc αp hαpU γ (hFU hγF) (by rwa [hγc, hαpn])).1 <| by
            cases b
            exacts [Or.inr ⟨⟨γ, hγF, rfl⟩, fun ρ hρ hr ↦ hnFp ⟨ρ, hρ, hr.trans hαpn⟩⟩,
              Or.inl ⟨⟨γ, hγF, rfl⟩, fun ρ hρ hr ↦ hnFp ⟨ρ, hρ, hr.trans hαpn⟩⟩]
          have hΦp : Φ p = .dir := by rw [← hαpn]; exact (hΦ_u hαpU).trans hαdir
          exact (isAncestor_iff_isProperAncestor_or_eq.mp hμp).elim
            (fun hprop ↦ Φ.ancestor_eq_dir_of_ne_empty hprop (by simp [hΦp])) (·.symm ▸ hΦp)
        · exact hΦ_dir n' hn'F ⟨b, σ, hσb, hn'σ⟩
    exact areRefluent_iff.mpr ⟨hA, hB, Φ, hSetApp true, hSetApp false⟩

/-! ### 5. Pairwise vs. Joint Refluence and Intersection Initial Segments -/

omit [DecidableEq N] [DecidableEq C] in
/-- If a family of canonical command sets is pairwise refluent, then it is jointly refluent. -/
theorem areJointlyRefluent_of_pairwise_areRefluent {ι : Type*} {A : ι → Finset (Cmd N C)}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hpair : ∀ i j, AreRefluent (A i) (A j)) :
    AreJointlyRefluent A := by
  classical
  have hbetween : ∀ (i j : ι) {σ τ : Cmd N C} {m : N}, σ ∈ A i → τ ∈ A j →
      IsProperAncestor σ.node m → IsProperAncestor m τ.node → ∃ k, ∃ ρ ∈ A k, ρ.node = m := by
    intro i j σ τ m hσ hτ h1 h2
    have hc2 := (areRefluent_iff_claim2Cond (hcan i) (hcan j)).mp (hpair i j)
    obtain ⟨ρ, hρ, hρm⟩ := (claim2Cond_iff.mp hc2).2.1 _ (Finset.mem_union_left _ hσ) _
      (Finset.mem_union_right _ hτ) (comparable_of_properAnc (isProperAncestor_trans h1 h2))
      _ h1 h2
    exact (Finset.mem_union.mp hρ).elim (⟨i, ρ, ·, hρm⟩) (⟨j, ρ, ·, hρm⟩)
  obtain ⟨Φ, hΦ_mem, hΦ_dir, hΦ_emp⟩ := exists_common_filesystem_with_spec (A := A)
    (fun i j σ hσ τ hτ hn ↦
      (claim2Cond_iff.mp ((areRefluent_iff_claim2Cond (hcan i) (hcan j)).mp (hpair i j))).1
        σ hσ τ hτ hn)
    hbetween
    (fun i j {σ τ} hσ hτ hp hn ↦ by
      rcases (areRefluent_iff.mp (hpair i j)).2.2 with ⟨Ψ, hΨi, hΨj⟩
      exact (val_eq_input_of_setApplicable (hcan i) hΨi hσ).symm.trans
        (Ψ.parent_eq_dir_of_ne_empty hp
          ((val_eq_input_of_setApplicable (hcan j) hΨj hτ).symm ▸ hn)))
  refine areJointlyRefluent_iff.mpr ⟨hcan, Φ, fun i ↦
    (setApplicable_iff_claim1Cond (hcan i)).mpr (claim1Cond_iff.mpr fun σ hσ ↦
      ⟨hΦ_mem i σ hσ, fun _ n' hσn' hnoi ↦ ?_, fun _ n' hn'σ hnoi ↦ ?_⟩)⟩
  · by_cases hn'U : ∃ j, ∃ μ ∈ A j, μ.node = n'
    · obtain ⟨j, μ, hμ, rfl⟩ := hn'U; rw [hΦ_mem j μ hμ]
      rcases (areRefluent_iff.mp (hpair i j)).2.2 with ⟨Ψ, hΨi, hΨj⟩
      exact (val_eq_input_of_setApplicable (hcan j) hΨj hμ).symm.trans
        (descendant_eq_empty_of_setApplicable_of_forall_node_ne (hcan i) hΨi hσ hσn' hnoi)
    · exact hΦ_emp n' hn'U fun ⟨j, τ, hτ, hn'τ⟩ ↦ hn'U (hbetween i j hσ hτ hσn' hn'τ)
  · by_cases hn'U : ∃ j, ∃ μ ∈ A j, μ.node = n'
    · obtain ⟨j, μ, hμ, rfl⟩ := hn'U; rw [hΦ_mem j μ hμ]
      rcases (areRefluent_iff.mp (hpair i j)).2.2 with ⟨Ψ, hΨi, hΨj⟩
      exact (val_eq_input_of_setApplicable (hcan j) hΨj hμ).symm.trans
        (ancestor_eq_dir_of_setApplicable_of_forall_node_ne (hcan i) hΨi hσ hn'σ hnoi)
    · exact hΦ_dir n' hn'U ⟨i, σ, hσ, hn'σ⟩

omit [DecidableEq N] [DecidableEq C] in
/-- A family of command sets is jointly refluent iff all sets are canonical and pairwise
refluent. -/
theorem areJointlyRefluent_iff_pairwise {ι : Type*} {A : ι → Finset (Cmd N C)} :
    AreJointlyRefluent A ↔ (∀ i, IsCanonicalSet (A i)) ∧ ∀ i j, AreRefluent (A i) (A j) :=
  ⟨fun h ↦ ⟨(areJointlyRefluent_iff.mp h).1, areRefluent_of_areJointlyRefluent h⟩,
    fun ⟨hcan, hpair⟩ ↦ areJointlyRefluent_of_pairwise_areRefluent hcan hpair⟩

/-- If `A` and `B` are refluent canonical command sets, `A ∩ B` is an initial segment of `A`. -/
theorem isInitialSegment_inter_of_areRefluent {A B : Finset (Cmd N C)}
    (href : AreRefluent A B) : IsInitialSegment (A ∩ B) A := by
  rcases areRefluent_iff.mp href with ⟨hA, hB, Φ, hΦA, hΦB⟩
  refine isInitialSegment_iff.mpr ⟨hA, Finset.inter_subset_left, fun σ τ hσAB hτA ho ↦ ?_⟩
  have hσB : σ ∈ B := (Finset.mem_inter.mp hσAB).2
  have hτΦ := val_eq_input_of_setApplicable hA hΦA hτA
  refine Finset.mem_inter.mpr ⟨hτA, ?_⟩; rcases execOrder_iff.mp ho with hd | hc
  · rcases isDestructorPair_iff.mp hd with ⟨hp, hτi, hτo, _, hσo⟩
    obtain ⟨μ, hμB, hμn⟩ : ∃ μ ∈ B, μ.node = τ.node := by
      by_contra hno; push Not at hno
      exact hτi (hτΦ.symm.trans (descendant_eq_empty_of_setApplicable_of_forall_node_ne hB hΦB hσB
        (isProperAncestor_of_parent_eq_some hp) hno))
    have hμi := (val_eq_input_of_setApplicable hB hΦB hμB).symm.trans (hμn ▸ hτΦ)
    rcases isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet hB hσB hμB
        (hμn ▸ hp) with hcp | hdp
    exacts [absurd (isConstructorPair_iff.mp hcp).2.2.1 hσo,
      Cmd.ext hμn hμi ((isDestructorPair_iff.mp hdp).2.2.1.trans hτo.symm) ▸ hμB]
  · rcases isConstructorPair_iff.mp hc with ⟨hp, hτi, hτo, _, hσo⟩
    obtain ⟨μ, hμB, hμn⟩ : ∃ μ ∈ B, μ.node = τ.node := by
      by_contra hno; push Not at hno
      exact hτi (hτΦ.symm.trans (ancestor_eq_dir_of_setApplicable_of_forall_node_ne hB hΦB hσB
        (isProperAncestor_of_parent_eq_some hp) hno))
    have hμi := (val_eq_input_of_setApplicable hB hΦB hμB).symm.trans (hμn ▸ hτΦ)
    rcases isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet hB hμB hσB
        (hμn.symm ▸ hp) with hcp | hdp
    exacts [Cmd.ext hμn hμi ((isConstructorPair_iff.mp hcp).2.2.1.trans hτo.symm) ▸ hμB,
      absurd (isDestructorPair_iff.mp hdp).2.2.1 hσo]

/-- Symmetric form: if `A` and `B` are refluent, `A ∩ B` is also an initial segment of `B`. -/
theorem isInitialSegment_inter_right_of_areRefluent {A B : Finset (Cmd N C)}
    (href : AreRefluent A B) : IsInitialSegment (A ∩ B) B :=
  Finset.inter_comm A B ▸ isInitialSegment_inter_of_areRefluent (areRefluent_symm href)

/-- Set-execution decomposition $A = (A \cap B) \circ (A \setminus B)$ for refluent sets. -/
theorem execSet_inter_sdiff_of_areRefluent {A B : Finset (Cmd N C)}
    (href : AreRefluent A B) (Φ : Filesystem N C) :
    execSet A Φ = (execSet (A ∩ B) Φ).bind (execSet (A \ B)) := by
  have hs : A \ (A ∩ B) = A \ B := by ext; simp
  rw [← hs]
  exact execSet_eq_bind_of_isInitialSegment (isInitialSegment_inter_of_areRefluent href) Φ

/-- Sequence-level equivalence $A \equiv (A \cap B) \circ (A \setminus B)$ for refluent sets. -/
theorem semEquiv_inter_sdiff_of_areRefluent {A B : Finset (Cmd N C)} (href : AreRefluent A B)
    {α β γ : List (Cmd N C)} (hα : IsCanonicalSeq α) (hαs : α.toFinset = A)
    (hβ : IsCanonicalSeq β) (hβs : β.toFinset = A ∩ B)
    (hγ : IsCanonicalSeq γ) (hγs : γ.toFinset = A \ B) : SemEquiv α (β ++ γ) := by
  have hs : A \ (A ∩ B) = A \ B := by ext; simp
  exact ((isInitialSegment_iff_semEquiv (areRefluent_iff.mp href).1 Finset.inter_subset_left).mp
    (isInitialSegment_inter_of_areRefluent href)).2.2 α β γ hα hαs hβ hβs hγ (hγs.trans hs.symm)

end PairwiseRefluence

/-! ### 6. Node-Index Characterization of Joint Refluence -/

section CheckRefluent
variable {N C ι : Type*}

/-- The set $I_n = \{i \mid \exists \sigma \in A_i,\, \sigma.\mathrm{node} = n\}$ of replica
indices whose command set mentions node `n`. -/
def nodeIndexSet (A : ι → Finset (Cmd N C)) (n : N) : Set ι := {i : ι | ∃ σ ∈ A i, σ.node = n}
theorem nodeIndexSet_def (A : ι → Finset (Cmd N C)) (n : N) :
    nodeIndexSet A n = {i : ι | ∃ σ ∈ A i, σ.node = n} := by unfold nodeIndexSet; rfl
@[simp] theorem mem_nodeIndexSet_iff {A : ι → Finset (Cmd N C)} {n : N} {i : ι} :
    i ∈ nodeIndexSet A n ↔ ∃ σ ∈ A i, σ.node = n := Iff.rfl

/-- Finite-index `Finset` counterpart of `nodeIndexSet` when `[Fintype ι]`. -/
def nodeIndexFinset [DecidableEq N] [Fintype ι] (A : ι → Finset (Cmd N C)) (n : N) : Finset ι :=
  Finset.univ.filter fun i ↦ ∃ σ ∈ A i, σ.node = n
theorem nodeIndexFinset_def [DecidableEq N] [Fintype ι] (A : ι → Finset (Cmd N C)) (n : N) :
    nodeIndexFinset A n = Finset.univ.filter fun i ↦ ∃ σ ∈ A i, σ.node = n := by
  unfold nodeIndexFinset; rfl
@[simp] theorem mem_nodeIndexFinset_iff [DecidableEq N] [Fintype ι]
    {A : ι → Finset (Cmd N C)} {n : N} {i : ι} :
    i ∈ nodeIndexFinset A n ↔ ∃ σ ∈ A i, σ.node = n := by simp [nodeIndexFinset]
@[simp] theorem coe_nodeIndexFinset [DecidableEq N] [Fintype ι]
    (A : ι → Finset (Cmd N C)) (n : N) :
    (nodeIndexFinset A n : Set ι) = nodeIndexSet A n := by ext i; simp

variable [ForestNamespace N]

/-- Node-index conditions characterizing joint refluence of a family `A` of canonical sets. -/
def CheckRefluentCond (A : ι → Finset (Cmd N C)) : Prop :=
  (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, σ.node = τ.node → σ.input = τ.input) ∧
  (∀ m n p : N, IsProperAncestor m n → (nodeIndexSet A n).Nonempty →
    (nodeIndexSet A m).Nonempty → ForestNamespace.parent n = some p →
    (nodeIndexSet A p).Nonempty) ∧
  (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, ForestNamespace.parent τ.node = some σ.node →
    σ.input ≠ .dir → nodeIndexSet A τ.node ⊆ nodeIndexSet A σ.node) ∧
  (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, ForestNamespace.parent τ.node = some σ.node →
    τ.input ≠ .empty → nodeIndexSet A σ.node ⊆ nodeIndexSet A τ.node)

theorem checkRefluentCond_iff {A : ι → Finset (Cmd N C)} : CheckRefluentCond A ↔
    (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, σ.node = τ.node → σ.input = τ.input) ∧
    (∀ m n p : N, IsProperAncestor m n → (nodeIndexSet A n).Nonempty →
      (nodeIndexSet A m).Nonempty → ForestNamespace.parent n = some p →
      (nodeIndexSet A p).Nonempty) ∧
    (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, ForestNamespace.parent τ.node = some σ.node →
      σ.input ≠ .dir → nodeIndexSet A τ.node ⊆ nodeIndexSet A σ.node) ∧
    (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, ForestNamespace.parent τ.node = some σ.node →
      τ.input ≠ .empty → nodeIndexSet A σ.node ⊆ nodeIndexSet A τ.node) := Iff.rfl

/-- Equivalence between parent non-emptiness of `nodeIndexSet A` below a mentioned proper ancestor
and non-emptiness at all intermediate nodes between comparable mentioned nodes. -/
theorem nodeIndexSet_parent_nonempty_iff_between_nonempty (A : ι → Finset (Cmd N C)) :
    (∀ m n p : N, IsProperAncestor m n → (nodeIndexSet A n).Nonempty →
      (nodeIndexSet A m).Nonempty → ForestNamespace.parent n = some p →
      (nodeIndexSet A p).Nonempty) ↔
    (∀ m n : N, Comparable m n → (nodeIndexSet A m).Nonempty → (nodeIndexSet A n).Nonempty →
      ∀ n' : N, IsProperAncestor m n' → IsProperAncestor n' n →
        (nodeIndexSet A n').Nonempty) := by
  refine ⟨fun hpar m n hcomp hm hn n' hmn' hn'n ↦ ?_, fun hbet m n p hmn hn hm hp ↦ ?_⟩
  · rcases isProperAncestor_iff.mp hn'n with ⟨k, hk, hiter⟩; induction k generalizing n with
    | zero => omega
    | succ j ih =>
      rw [parentIter_succ_apply] at hiter; cases hp : ForestNamespace.parent n with
      | none => simp [hp] at hiter
      | some p =>
        rw [hp, Option.bind_some] at hiter
        have hp_ne := hpar m n p (isProperAncestor_trans hmn' (isProperAncestor_iff.mpr
          ⟨j + 1, hk, by rw [parentIter_succ_apply, hp, Option.bind_some, hiter]⟩)) hn hm hp
        cases j with
        | zero => simp only [parentIter_zero, Option.some.injEq] at hiter; exact hiter ▸ hp_ne
        | succ j' =>
          have h1 : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le j')
          have hn'p := isProperAncestor_iff.mpr ⟨j' + 1, h1, hiter⟩
          exact ih p (comparable_of_properAnc (isProperAncestor_trans hmn' hn'p))
            hp_ne hn'p h1 hiter
  · exact (isAncestor_iff_isProperAncestor_or_eq.mp
      (isAncestor_parent_of_isProperAncestor hmn hp)).elim
      (fun hmp ↦ hbet m n (comparable_of_properAnc hmn) hm hn p hmp
        (isProperAncestor_of_parent_eq_some hp)) (· ▸ hm)

private lemma parent_input_dir_or_child_input_empty {A : ι → Finset (Cmd N C)}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hcond : CheckRefluentCond A) {i j : ι} {σ τ : Cmd N C}
    (hσ : σ ∈ A i) (hτ : τ ∈ A j) (hp : ForestNamespace.parent τ.node = some σ.node) :
    σ.input = .dir ∨ τ.input = .empty := by
  rcases checkRefluentCond_iff.mp hcond with ⟨ha, _, hc, _⟩
  by_cases hσdir : σ.input = .dir
  · exact Or.inl hσdir
  · obtain ⟨μ, hμ, hμn⟩ := hc i j σ hσ τ hτ hp hσdir ⟨τ, hτ, rfl⟩
    rcases isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet (hcan j) hμ hτ
        (hμn ▸ hp) with hcp | hdp
    exacts [Or.inr (isConstructorPair_iff.mp hcp).2.2.2.1,
      Or.inl ((ha i j σ hσ μ hμ hμn.symm).trans (isDestructorPair_iff.mp hdp).2.2.2.1)]

private lemma subset_nodeIndexSet_of_input_ne_empty {A : ι → Finset (Cmd N C)}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hcond : CheckRefluentCond A) {m x : N}
    (hmx : IsAncestor m x) (hm : (nodeIndexSet A m).Nonempty) {k : ι} {τ : Cmd N C}
    (hτ : τ ∈ A k) (hτx : τ.node = x) (hτne : τ.input ≠ .empty) :
    nodeIndexSet A m ⊆ nodeIndexSet A x := by
  rcases checkRefluentCond_iff.mp hcond with ⟨_, hb, _, hd⟩
  rcases isAncestor_iff.mp hmx with ⟨d, hiter⟩; induction d generalizing x k τ with
  | zero => simp only [parentIter_zero, Option.some.injEq] at hiter; subst hiter; rfl
  | succ j ih =>
    rw [parentIter_succ_apply] at hiter; cases hp : ForestNamespace.parent x with
    | none => simp [hp] at hiter
    | some p =>
      rw [hp, Option.bind_some] at hiter
      obtain ⟨kp, σp, hσp, hσpn⟩ := hb m x p (isProperAncestor_iff.mpr
        ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j),
          by rw [parentIter_succ_apply, hp, Option.bind_some, hiter]⟩) ⟨k, τ, hτ, hτx⟩ hm hp
      have hp_par : ForestNamespace.parent τ.node = some σp.node := by rwa [hτx, hσpn]
      have hσp_dir :=
        (parent_input_dir_or_child_input_empty hcan hcond hσp hτ hp_par).resolve_right hτne
      have hsub_px : nodeIndexSet A p ⊆ nodeIndexSet A x := by
        rw [← hσpn, ← hτx]; exact hd kp k σp hσp τ hτ hp_par hτne
      exact (ih (isAncestor_iff.mpr ⟨j, hiter⟩) hσp hσpn (by simp [hσp_dir]) hiter).trans hsub_px

private lemma subset_nodeIndexSet_of_input_ne_dir {A : ι → Finset (Cmd N C)}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hcond : CheckRefluentCond A) {x n : N}
    (hxn : IsAncestor x n) (hn : (nodeIndexSet A n).Nonempty) {k : ι} {σ : Cmd N C}
    (hσ : σ ∈ A k) (hσx : σ.node = x) (hσne : σ.input ≠ .dir) :
    nodeIndexSet A n ⊆ nodeIndexSet A x := by
  rcases checkRefluentCond_iff.mp hcond with ⟨_, hb, hc, _⟩
  have hbet := (nodeIndexSet_parent_nonempty_iff_between_nonempty A).mp hb
  rcases isAncestor_iff.mp hxn with ⟨d, hiter⟩; induction d generalizing x k σ with
  | zero => simp only [parentIter_zero, Option.some.injEq] at hiter; subst hiter; rfl
  | succ j ih =>
    rw [parentIter_succ] at hiter; cases hc_opt : parentIter j n with
    | none => simp [hc_opt] at hiter
    | some c =>
      rw [hc_opt, Option.bind_some] at hiter
      have hc_ne : (nodeIndexSet A c).Nonempty := by
        cases j with
        | zero => simp only [parentIter_zero, Option.some.injEq] at hc_opt; exact hc_opt ▸ hn
        | succ j' =>
          have hxc := isProperAncestor_of_parent_eq_some hiter
          have hcn := isProperAncestor_iff.mpr ⟨j' + 1, Nat.succ_le_succ (Nat.zero_le j'), hc_opt⟩
          exact hbet x n (comparable_of_properAnc (isProperAncestor_trans hxc hcn))
            ⟨k, σ, hσ, hσx⟩ hn c hxc hcn
      obtain ⟨kc, τc, hτc, hτcn⟩ := hc_ne
      have hp_par : ForestNamespace.parent τc.node = some σ.node := by rwa [hτcn, hσx]
      have hτc_emp :=
        (parent_input_dir_or_child_input_empty hcan hcond hσ hτc hp_par).resolve_left hσne
      have hsub_cx : nodeIndexSet A c ⊆ nodeIndexSet A x := by
        rw [← hτcn, ← hσx]; exact hc k kc σ hσ τc hτc hp_par hσne
      have hih := ih (isAncestor_iff.mpr ⟨j, hc_opt⟩) hτc hτcn (by simp [hτc_emp]) hc_opt
      exact hih.trans hsub_cx

/-- A family `A` of canonical command sets is jointly refluent iff `CheckRefluentCond A` holds. -/
theorem areJointlyRefluent_iff_checkRefluentCond
    {A : ι → Finset (Cmd N C)} (hcan : ∀ i, IsCanonicalSet (A i)) :
    AreJointlyRefluent A ↔ CheckRefluentCond A := by
  classical
  constructor
  · intro hjr; rcases (areJointlyRefluent_iff.mp hjr).2 with ⟨Φ, hΦ⟩
    have hin : ∀ (i : ι) {σ : Cmd N C}, σ ∈ A i → Φ σ.node = σ.input := fun i {σ} hσ ↦
      val_eq_input_of_setApplicable (hcan i) (hΦ i) hσ
    refine checkRefluentCond_iff.mpr ⟨fun i j σ hσ τ hτ hn ↦
        (hin i hσ).symm.trans (hn ▸ hin j hτ),
      fun m n p hmn ⟨in_, τ, hτ, hτn⟩ ⟨im, σ, hσ, hσm⟩ hp ↦ ?_,
      fun i j σ hσ τ hτ hp hndir k ⟨μ, hμ, hμt⟩ ↦ ?_,
      fun i j σ hσ τ hτ hp hnemp k ⟨μ, hμ, hμs⟩ ↦ ?_⟩
    · rcases isAncestor_iff_isProperAncestor_or_eq.mp
          (isAncestor_parent_of_isProperAncestor hmn hp) with hmp | rfl
      · have hc2 := (areRefluent_iff_claim2Cond (hcan im) (hcan in_)).mp
          (areRefluent_of_areJointlyRefluent hjr im in_)
        obtain ⟨ρ, hρ, hρp⟩ := (claim2Cond_iff.mp hc2).2.1 σ (Finset.mem_union_left _ hσ) τ
          (Finset.mem_union_right _ hτ) (comparable_of_properAnc (hσm ▸ hτn ▸ hmn)) p
          (hσm ▸ hmp) (hτn ▸ isProperAncestor_of_parent_eq_some hp)
        exact (Finset.mem_union.mp hρ).elim (fun h ↦ ⟨im, ρ, h, hρp⟩) (fun h ↦ ⟨in_, ρ, h, hρp⟩)
      · exact ⟨im, σ, hσ, hσm⟩
    · by_contra hno; rw [mem_nodeIndexSet_iff] at hno; push Not at hno
      exact hndir ((hin i hσ).symm.trans (ancestor_eq_dir_of_setApplicable_of_forall_node_ne
        (hcan k) (hΦ k) hμ (hμt ▸ isProperAncestor_of_parent_eq_some hp) hno))
    · by_contra hno; rw [mem_nodeIndexSet_iff] at hno; push Not at hno
      exact hnemp ((hin j hτ).symm.trans (descendant_eq_empty_of_setApplicable_of_forall_node_ne
        (hcan k) (hΦ k) hμ (hμs ▸ isProperAncestor_of_parent_eq_some hp) hno))
  · intro hcond; rcases checkRefluentCond_iff.mp hcond with ⟨ha, hb, hc, hd⟩
    have hbet := (nodeIndexSet_parent_nonempty_iff_between_nonempty A).mp hb
    refine areJointlyRefluent_of_pairwise_areRefluent hcan fun i j ↦
      (areRefluent_iff_claim2Cond (hcan i) (hcan j)).mpr (claim2Cond_iff.mpr ⟨ha i j,
        fun σ hσ τ hτ _ n' hσn' hn'τ ↦ ?_, fun σ hσ τ hτ hp ↦ ⟨?_, ?_⟩⟩)
    · have hmem_u : ∀ {m : N}, i ∈ nodeIndexSet A m ∨ j ∈ nodeIndexSet A m →
          ∃ ρ ∈ A i ∪ A j, ρ.node = m :=
        fun h ↦ h.elim (fun ⟨ρ, hρ, hn⟩ ↦ ⟨ρ, Finset.mem_union_left _ hρ, hn⟩)
          (fun ⟨ρ, hρ, hn⟩ ↦ ⟨ρ, Finset.mem_union_right _ hρ, hn⟩)
      have hσ_idx : i ∈ nodeIndexSet A σ.node ∨ j ∈ nodeIndexSet A σ.node :=
        (Finset.mem_union.mp hσ).imp (⟨σ, ·, rfl⟩) (⟨σ, ·, rfl⟩)
      have hτ_idx : i ∈ nodeIndexSet A τ.node ∨ j ∈ nodeIndexSet A τ.node :=
        (Finset.mem_union.mp hτ).imp (⟨τ, ·, rfl⟩) (⟨τ, ·, rfl⟩)
      have hne_σ : (nodeIndexSet A σ.node).Nonempty := hσ_idx.elim (⟨i, ·⟩) (⟨j, ·⟩)
      have hne_τ : (nodeIndexSet A τ.node).Nonempty := hτ_idx.elim (⟨i, ·⟩) (⟨j, ·⟩)
      obtain ⟨k, μ, hμ, hμn'⟩ := hbet σ.node τ.node
        (comparable_of_properAnc (isProperAncestor_trans hσn' hn'τ)) hne_σ hne_τ n' hσn' hn'τ
      by_cases hμemp : μ.input = .empty
      · have hsub := subset_nodeIndexSet_of_input_ne_dir hcan hcond
          (isAncestor_of_isProperAncestor hn'τ) hne_τ hμ hμn' (by simp [hμemp])
        exact hmem_u (hτ_idx.imp (fun h ↦ hsub h) (fun h ↦ hsub h))
      · have hsub := subset_nodeIndexSet_of_input_ne_empty hcan hcond
          (isAncestor_of_isProperAncestor hσn') hne_σ hμ hμn' hμemp
        exact hmem_u (hσ_idx.imp (fun h ↦ hsub h) (fun h ↦ hsub h))
    · intro hcase; by_contra hndir
      obtain ⟨kσ, hσk⟩ : ∃ k, σ ∈ A k := (Finset.mem_union.mp hσ).elim (⟨i, ·⟩) (⟨j, ·⟩)
      obtain ⟨kτ, hτk⟩ : ∃ k, τ ∈ A k := (Finset.mem_union.mp hτ).elim (⟨i, ·⟩) (⟨j, ·⟩)
      have hsub := hc kσ kτ σ hσk τ hτk hp hndir
      exact hcase.elim (fun ⟨ht, hno⟩ ↦ let ⟨ρ, hρ, hn⟩ := hsub ht; hno ρ hρ hn)
        (fun ⟨ht, hno⟩ ↦ let ⟨ρ, hρ, hn⟩ := hsub ht; hno ρ hρ hn)
    · intro hcase; by_contra hnemp
      obtain ⟨kσ, hσk⟩ : ∃ k, σ ∈ A k := (Finset.mem_union.mp hσ).elim (⟨i, ·⟩) (⟨j, ·⟩)
      obtain ⟨kτ, hτk⟩ : ∃ k, τ ∈ A k := (Finset.mem_union.mp hτ).elim (⟨i, ·⟩) (⟨j, ·⟩)
      have hsub := hd kσ kτ σ hσk τ hτk hp hnemp
      exact hcase.elim (fun ⟨hs, hno⟩ ↦ let ⟨ρ, hρ, hn⟩ := hsub hs; hno ρ hρ hn)
        (fun ⟨hs, hno⟩ ↦ let ⟨ρ, hρ, hn⟩ := hsub hs; hno ρ hρ hn)

/-- Finite-index `Finset` reformulation of `CheckRefluentCond` via `nodeIndexFinset`. -/
theorem checkRefluentCond_iff_nodeIndexFinset [DecidableEq N] [Fintype ι]
    {A : ι → Finset (Cmd N C)} : CheckRefluentCond A ↔
      (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, σ.node = τ.node → σ.input = τ.input) ∧
      (∀ m n p : N, IsProperAncestor m n → (nodeIndexFinset A n).Nonempty →
        (nodeIndexFinset A m).Nonempty → ForestNamespace.parent n = some p →
        (nodeIndexFinset A p).Nonempty) ∧
      (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, ForestNamespace.parent τ.node = some σ.node →
        σ.input ≠ .dir → nodeIndexFinset A τ.node ⊆ nodeIndexFinset A σ.node) ∧
      (∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, ForestNamespace.parent τ.node = some σ.node →
        τ.input ≠ .empty → nodeIndexFinset A σ.node ⊆ nodeIndexFinset A τ.node) := by
  rw [checkRefluentCond_iff]
  simp only [← Finset.coe_nonempty, ← Finset.coe_subset, coe_nodeIndexFinset]

end CheckRefluent

end Papers.arxiv_2302_09666
end
