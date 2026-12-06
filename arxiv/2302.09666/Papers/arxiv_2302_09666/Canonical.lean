module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09666.Defs

/-!
# Canonical Command Sets, Applicability, Ordering, and Initial Segments

Structural and semantic theory of canonical command sets, canonical sequences, and initial
segments from `arXiv:2302.09666v1`, proved under standard Lean axioms.

## Main declarations
* `hasTreeProperty_iff_branch`, `execPath_cases`, `UndirectedExecWalk`, `CommStep`,
  `isCanonicalSet_iff_parent_connected`, `isCanonicalSet_iff_undirectedExecWalk`,
  `isCanonicalSet_image_inv`, `isCanonicalSeq_seqInv`, `isCanonicalSet_of_isInitialSegment`,
  `isCanonicalSet_sdiff_of_isInitialSegment`, `exists_isCanonicalSeq_of_isCanonicalSet`,
  `reflTransGen_commStep_of_isCanonicalSeq`, `semEquiv_of_isCanonicalSeq`,
  `setApplicable_iff_claim1Cond`, `exists_setApplicable_of_isCanonicalSet`,
  `isNonBreaking_of_isCanonicalSeq`, `isInitialSegment_iff_exists_canonicalSeq_append`,
  `isInitialSegment_iff_semEquiv`, `exampleSetE`.

## Source correspondence
* Section 2.1 (lines 527–531), Section 2.3–2.4 & Section 4.2 (lines 688–763, 1317–1325),
  Equation (1) & Theorem 4 (lines 782–856), and Section 5, Claim 9 (lines 1581–1604).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2302_09666

theorem hasTreeProperty_iff_branch {N C : Type*} [ForestNamespace N] {Φ : N → NodeVal C} :
    HasTreeProperty Φ ↔ ∀ ⦃p n : N⦄, ForestNamespace.parent n = some p →
      (Φ n).tp ≤ (Φ p).tp ∧ ((Φ p).tp = .file → Φ n = .empty) := by
  refine ⟨fun hΦ p n hp ↦ ⟨tp_le_tp_of_hasTreeProperty hΦ (isAncestor_of_isProperAncestor
    (isProperAncestor_of_parent_eq_some hp)), fun hf ↦ by
      by_contra hn; have hdir := hasTreeProperty_iff.mp hΦ hp hn; simp [hdir] at hf⟩,
    fun h ↦ hasTreeProperty_iff.mpr fun p n hp hn ↦ ?_⟩
  obtain ⟨hle, hf⟩ := h hp; cases htp : (Φ p).tp with
  | empty => exact absurd (NodeVal.tp_eq_empty_iff.mp
      (le_antisymm (htp ▸ hle) (ValType.empty_le _))) hn
  | file => exact absurd (hf htp) hn
  | dir => exact NodeVal.tp_eq_dir_iff.mp htp

section CoreTheory
variable {N C : Type*} [ForestNamespace N]

theorem execPath_trans {A : Finset (Cmd N C)} {σ ρ τ : Cmd N C}
    (h₁ : ExecPath A σ ρ) (h₂ : ExecPath A ρ τ) : ExecPath A σ τ :=
  execPath_iff.mpr ((execPath_iff.mp h₁).trans (execPath_iff.mp h₂))

theorem execPath_cases {A : Finset (Cmd N C)} {σ τ : Cmd N C} (h : ExecPath A σ τ) :
    σ ∈ A ∧ τ ∈ A ∧ ((σ.IsConstructor ∧ τ.IsConstructor ∧ σ.output = .dir ∧ τ.input = .empty ∧
        IsProperAncestor σ.node τ.node) ∨
      (σ.IsDestructor ∧ τ.IsDestructor ∧ σ.output = .empty ∧ τ.input = .dir ∧
        IsProperAncestor τ.node σ.node)) := by
  rw [execPath_iff] at h; induction h with
  | single hs =>
    refine ⟨hs.1, hs.2.1, (execOrder_iff.mp hs.2.2).elim (fun hd ↦ ?_) (fun hc ↦ ?_)⟩
    · obtain ⟨d₁, d₂⟩ := isDestructor_and_isDestructor_of_isDestructorPair hd
      rcases isDestructorPair_iff.mp hd with ⟨hp, _, hσo, hτi, _⟩
      exact Or.inr ⟨d₁, d₂, hσo, hτi, isProperAncestor_of_parent_eq_some hp⟩
    · obtain ⟨c₁, c₂⟩ := isConstructor_and_isConstructor_of_isConstructorPair hc
      rcases isConstructorPair_iff.mp hc with ⟨hp, _, hσo, hτi, _⟩
      exact Or.inl ⟨c₁, c₂, hσo, hτi, isProperAncestor_of_parent_eq_some hp⟩
  | tail _ hs ih =>
    refine ⟨ih.1, hs.2.1, ?_⟩
    rcases ih.2.2 with ⟨hσc, hμc, hσo, _, hσμ⟩ | ⟨hσd, hμd, hσo, _, hμσ⟩ <;>
      rcases execOrder_iff.mp hs.2.2 with hd | hc
    · exact absurd ⟨hμc, (isDestructor_and_isDestructor_of_isDestructorPair hd).1⟩
        (Cmd.not_isConstructor_and_isDestructor _)
    · exact Or.inl ⟨hσc, (isConstructor_and_isConstructor_of_isConstructorPair hc).2, hσo,
        (isConstructorPair_iff.mp hc).2.2.2.1, isProperAncestor_trans hσμ
          (isProperAncestor_of_parent_eq_some (isConstructorPair_iff.mp hc).1)⟩
    · exact Or.inr ⟨hσd, (isDestructor_and_isDestructor_of_isDestructorPair hd).2, hσo,
        (isDestructorPair_iff.mp hd).2.2.2.1, isProperAncestor_trans
          (isProperAncestor_of_parent_eq_some (isDestructorPair_iff.mp hd).1) hμσ⟩
    · exact absurd ⟨(isConstructor_and_isConstructor_of_isConstructorPair hc).1, hμd⟩
        (Cmd.not_isConstructor_and_isDestructor _)

theorem execPath_irrefl {A : Finset (Cmd N C)} {σ : Cmd N C} : ¬ ExecPath A σ σ := fun h ↦ by
  rcases (execPath_cases h).2.2 with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ <;>
    exact isProperAncestor_irrefl σ.node ha

theorem execPath_asymm {A : Finset (Cmd N C)} {σ τ : Cmd N C} (h : ExecPath A σ τ) :
    ¬ ExecPath A τ σ := fun h' ↦ execPath_irrefl (execPath_trans h h')

private lemma ne_and_comp_of_properAnc {m n : N} (h : IsProperAncestor m n) :
    m ≠ n ∧ Comparable m n := ⟨(isProperAncestor_iff_isAncestor_and_ne.mp h).2,
  comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor h))⟩

private lemma execPath_dichotomy_of_isProperAncestor {A : Finset (Cmd N C)} {σ τ : Cmd N C}
    (hA : IsCanonicalSet A) (hσ : σ ∈ A) (hτ : τ ∈ A) (hanc : IsProperAncestor σ.node τ.node) :
    (ExecPath A σ τ ∧ σ.IsConstructor ∧ τ.IsConstructor ∧ σ.output = .dir ∧ τ.input = .empty) ∨
      (ExecPath A τ σ ∧ τ.IsDestructor ∧ σ.IsDestructor ∧
        τ.output = .empty ∧ σ.input = .dir) := by
  obtain ⟨hne, hcomp⟩ := ne_and_comp_of_properAnc hanc
  rcases execChain_iff.mp (isExecConnected_iff.mp (isCanonicalSet_iff.mp hA).2.2 hσ hτ hne hcomp)
    with hp | hp
  · rcases (execPath_cases hp).2.2 with ⟨h₁, h₂, h₃, h₄, _⟩ | ⟨_, _, _, _, hrev⟩
    exacts [Or.inl ⟨hp, h₁, h₂, h₃, h₄⟩, absurd hrev (isProperAncestor_asymm hanc)]
  · rcases (execPath_cases hp).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨h₁, h₂, h₃, h₄, _⟩
    exacts [absurd hrev (isProperAncestor_asymm hanc), Or.inr ⟨hp, h₁, h₂, h₃, h₄⟩]

/-- An undirected execution-order walk in `A` connecting `σ` and `τ`. -/
def UndirectedExecWalk (A : Finset (Cmd N C)) (σ τ : Cmd N C) : Prop :=
  Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ (ExecOrder a b ∨ ExecOrder b a)) σ τ
theorem undirectedExecWalk_iff {A : Finset (Cmd N C)} {σ τ : Cmd N C} :
    UndirectedExecWalk A σ τ ↔
      Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ (ExecOrder a b ∨ ExecOrder b a)) σ τ := Iff.rfl

private lemma undirectedExecWalk_of_execChain {A : Finset (Cmd N C)} {σ τ : Cmd N C}
    (h : ExecChain A σ τ) : UndirectedExecWalk A σ τ := by
  have hdir : ∀ {u v}, ExecPath A u v → UndirectedExecWalk A u v ∧ UndirectedExecWalk A v u := by
    intro u v hp; rw [execPath_iff] at hp; induction hp with
    | single hs => exact ⟨undirectedExecWalk_iff.mpr (.single ⟨hs.1, hs.2.1, Or.inl hs.2.2⟩),
        undirectedExecWalk_iff.mpr (.single ⟨hs.2.1, hs.1, Or.inr hs.2.2⟩)⟩
    | tail _ hs ih => exact ⟨undirectedExecWalk_iff.mpr
        ((undirectedExecWalk_iff.mp ih.1).tail ⟨hs.1, hs.2.1, Or.inl hs.2.2⟩),
        undirectedExecWalk_iff.mpr (.head ⟨hs.2.1, hs.1, Or.inr hs.2.2⟩
          (undirectedExecWalk_iff.mp ih.2))⟩
  exact (execChain_iff.mp h).elim (fun hp ↦ (hdir hp).1) (fun hp ↦ (hdir hp).2)

private lemma exists_cut_edge_of_walk {A : Finset (Cmd N C)} {σ τ : Cmd N C} {c p : N}
    (hw : UndirectedExecWalk A σ τ) (hp : ForestNamespace.parent c = some p)
    (hσc : IsProperAncestor σ.node c) (hanc : IsAncestor c τ.node) :
    ∃ a b : Cmd N C, a ∈ A ∧ b ∈ A ∧ (ExecOrder a b ∨ ExecOrder b a) ∧
      a.node = p ∧ b.node = c := by
  classical
  have hnot : ¬ IsAncestor c σ.node := fun h ↦
    isProperAncestor_irrefl σ.node (isProperAncestor_of_isProperAncestor_of_isAncestor hσc h)
  obtain ⟨a, b, ⟨ha, hb, ho⟩, hna, hnb⟩ :
      ∃ a b, (a ∈ A ∧ b ∈ A ∧ (ExecOrder a b ∨ ExecOrder b a)) ∧
        ¬ IsAncestor c a.node ∧ IsAncestor c b.node := by
    rw [undirectedExecWalk_iff] at hw; induction hw with
    | single hxy => exact ⟨σ, _, hxy, hnot, hanc⟩
    | @tail z w _ hzw ih =>
      exact if hz : IsAncestor c z.node then ih hz else ⟨z, w, hzw, hz, hanc⟩
  have hadj : ForestNamespace.parent a.node = some b.node ∨
      ForestNamespace.parent b.node = some a.node := by
    rcases ho with h | h <;> rcases execOrder_iff.mp h with hd | hc
    exacts [Or.inl (isDestructorPair_iff.mp hd).1, Or.inr (isConstructorPair_iff.mp hc).1,
      Or.inr (isDestructorPair_iff.mp hd).1, Or.inl (isConstructorPair_iff.mp hc).1]
  rcases hadj with hab | hba
  · exact absurd (isAncestor_trans hnb
      (isAncestor_of_isProperAncestor (isProperAncestor_of_parent_eq_some hab))) hna
  · rcases isAncestor_iff_isProperAncestor_or_eq.mp hnb with hcb | hcb
    exacts [absurd (isAncestor_parent_of_isProperAncestor hcb hba) hna,
      ⟨a, b, ha, hb, ho, Option.some.inj (hba.symm.trans (hcb ▸ hp)), hcb.symm⟩]

theorem exists_node_of_isCanonicalSet_between {A : Finset (Cmd N C)} {σ τ : Cmd N C} {m : N}
    (hA : IsCanonicalSet A) (hσ : σ ∈ A) (hτ : τ ∈ A)
    (hσm : IsProperAncestor σ.node m) (hmτ : IsProperAncestor m τ.node) :
    ∃ ρ ∈ A, ρ.node = m := by
  rcases isProperAncestor_iff_exists_child.mp hmτ with ⟨c, hc, hcm⟩
  obtain ⟨hne, hcomp⟩ := ne_and_comp_of_properAnc (isProperAncestor_trans hσm hmτ)
  obtain ⟨a, _, ha, _, _, hap, _⟩ := exists_cut_edge_of_walk (undirectedExecWalk_of_execChain
    (isExecConnected_iff.mp (isCanonicalSet_iff.mp hA).2.2 hσ hτ hne hcomp)) hc
    (isProperAncestor_of_isProperAncestor_of_isAncestor hσm
      (isAncestor_of_isProperAncestor (isProperAncestor_of_parent_eq_some hc))) hcm
  exact ⟨a, ha, hap⟩

theorem isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet
    {A : Finset (Cmd N C)} {σ τ : Cmd N C} (hA : IsCanonicalSet A) (hσ : σ ∈ A) (hτ : τ ∈ A)
    (hp : ForestNamespace.parent τ.node = some σ.node) :
    IsConstructorPair σ τ ∨ IsDestructorPair τ σ := by
  rcases execPath_dichotomy_of_isProperAncestor hA hσ hτ (isProperAncestor_of_parent_eq_some hp)
    with ⟨_, hσc, hτc, hσo, hτi⟩ | ⟨_, hτd, hσd, hτo, hσi⟩
  · exact Or.inl (isConstructorPair_iff.mpr ⟨hp,
      fun h ↦ Cmd.not_isNull_of_isConstructor hσc (Cmd.isNull_iff _ |>.mpr (h.trans hσo.symm)),
      hσo, hτi,
      fun h ↦ Cmd.not_isNull_of_isConstructor hτc (Cmd.isNull_iff _ |>.mpr (hτi.trans h.symm))⟩)
  · exact Or.inr (isDestructorPair_iff.mpr ⟨hp,
      fun h ↦ Cmd.not_isNull_of_isDestructor hτd (Cmd.isNull_iff _ |>.mpr (h.trans hτo.symm)),
      hτo, hσi,
      fun h ↦ Cmd.not_isNull_of_isDestructor hσd (Cmd.isNull_iff _ |>.mpr (hσi.trans h.symm))⟩)

theorem execOrder_or_execOrder_of_parent_of_isCanonicalSet {A : Finset (Cmd N C)} {σ τ : Cmd N C}
    (hA : IsCanonicalSet A) (hσ : σ ∈ A) (hτ : τ ∈ A)
    (hp : ForestNamespace.parent τ.node = some σ.node) : ExecOrder σ τ ∨ ExecOrder τ σ :=
  (isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet hA hσ hτ hp).elim
    (fun h ↦ Or.inl (execOrder_iff.mpr (Or.inr h)))
    (fun h ↦ Or.inr (execOrder_iff.mpr (Or.inl h)))

theorem isCanonicalSet_iff_parent_connected {A : Finset (Cmd N C)} :
    IsCanonicalSet A ↔ (∀ σ ∈ A, ¬ σ.IsNull) ∧
      (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node = τ.node → σ = τ) ∧
      (∀ ⦃σ τ : Cmd N C⦄ ⦃p : N⦄, σ ∈ A → τ ∈ A → IsProperAncestor σ.node τ.node →
        ForestNamespace.parent τ.node = some p → ∃ ρ ∈ A, ρ.node = p) ∧
      (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → ForestNamespace.parent τ.node = some σ.node →
        ExecOrder σ τ ∨ ExecOrder τ σ) := by
  refine ⟨fun hA ↦ ?_, fun ⟨hnull, hinj, hpar, hord⟩ ↦ isCanonicalSet_iff.mpr ⟨hnull, hinj, ?_⟩⟩
  · rcases isCanonicalSet_iff.mp hA with ⟨hnull, hinj, _⟩
    refine ⟨hnull, hinj, fun σ τ p hσ hτ hστ hp ↦ ?_,
      fun σ τ hσ hτ hp ↦ execOrder_or_execOrder_of_parent_of_isCanonicalSet hA hσ hτ hp⟩
    rcases isAncestor_iff_isProperAncestor_or_eq.mp
        (isAncestor_parent_of_isProperAncestor hστ hp) with hσp | rfl
    exacts [exists_node_of_isCanonicalSet_between hA hσ hτ hσp
      (isProperAncestor_of_parent_eq_some hp), ⟨σ, hσ, rfl⟩]
  · suffices hstep : ∀ (d : ℕ) ⦃σ τ : Cmd N C⦄, depth τ.node ≤ d → σ ∈ A → τ ∈ A →
        IsProperAncestor σ.node τ.node → ExecChain A σ τ by
      refine isExecConnected_iff.mpr fun σ τ hσ hτ hne hcomp ↦ ?_
      rcases comparable_iff_isProperAncestor_or_eq_or_isProperAncestor.mp hcomp with h | h | h
      exacts [hstep _ le_rfl hσ hτ h, absurd h hne, execChain_symm.mpr (hstep _ le_rfl hτ hσ h)]
    intro d; induction d with
    | zero => intro σ τ hd _ _ hστ; exact absurd (depth_lt_of_isProperAncestor hστ) (by omega)
    | succ d ih =>
      intro σ τ hd hσ hτ hστ
      rcases isProperAncestor_iff_parent_or_exists.mp hστ with hp | ⟨p, hp, hσp⟩
      · exact (hord hσ hτ hp).elim
          (fun ho ↦ execChain_iff.mpr (Or.inl (execPath_iff.mpr (.single ⟨hσ, hτ, ho⟩))))
          (fun ho ↦ execChain_iff.mpr (Or.inr (execPath_iff.mpr (.single ⟨hτ, hσ, ho⟩))))
      · obtain ⟨ρ, hρ, rfl⟩ := hpar hσ hτ hστ hp
        have hdρ : depth ρ.node ≤ d := by have := depth_of_parent_eq_some hp; omega
        have hne_p : ForestNamespace.parent ρ.node ≠ some τ.node := fun h ↦
          isProperAncestor_asymm (isProperAncestor_of_parent_eq_some hp)
            (isProperAncestor_of_parent_eq_some h)
        rcases hord hρ hτ hp with ho | ho <;>
          rcases execChain_iff.mp (ih hdρ hσ hρ hσp) with hpath | hpath
        · exact execChain_iff.mpr (Or.inl (execPath_iff.mpr
            ((execPath_iff.mp hpath).tail ⟨hρ, hτ, ho⟩)))
        · rcases (execPath_cases hpath).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨hρd, _⟩
          · exact absurd hrev (isProperAncestor_asymm hσp)
          · exact (execOrder_iff.mp ho).elim (fun h ↦ absurd (isDestructorPair_iff.mp h).1 hne_p)
              (fun h ↦ absurd ⟨(isConstructor_and_isConstructor_of_isConstructorPair h).1, hρd⟩
                (Cmd.not_isConstructor_and_isDestructor ρ))
        · rcases (execPath_cases hpath).2.2 with ⟨_, hρc, _⟩ | ⟨_, _, _, _, hrev⟩
          · exact (execOrder_iff.mp ho).elim
              (fun h ↦ absurd ⟨hρc, (isDestructor_and_isDestructor_of_isDestructorPair h).2⟩
                (Cmd.not_isConstructor_and_isDestructor ρ))
              (fun h ↦ absurd (isConstructorPair_iff.mp h).1 hne_p)
          · exact absurd hrev (isProperAncestor_asymm hσp)
        · exact execChain_iff.mpr (Or.inr (execPath_iff.mpr
            (.head ⟨hτ, hρ, ho⟩ (execPath_iff.mp hpath))))

theorem isCanonicalSet_iff_undirectedExecWalk {A : Finset (Cmd N C)} :
    IsCanonicalSet A ↔ (∀ σ ∈ A, ¬ σ.IsNull) ∧
      (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node = τ.node → σ = τ) ∧
      (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node ≠ τ.node →
        Comparable σ.node τ.node → UndirectedExecWalk A σ τ) := by
  refine ⟨fun hA ↦ ?_, fun ⟨hnull, hinj, hwalk⟩ ↦ isCanonicalSet_iff_parent_connected.mpr
    ⟨hnull, hinj, fun σ τ p hσ hτ hστ hp ↦ ?_, fun σ τ hσ hτ hp ↦ ?_⟩⟩
  · rcases isCanonicalSet_iff.mp hA with ⟨hnull, hinj, hconn⟩
    exact ⟨hnull, hinj, fun σ τ hσ hτ hne hc ↦
      undirectedExecWalk_of_execChain (isExecConnected_iff.mp hconn hσ hτ hne hc)⟩
  · obtain ⟨hne, hc⟩ := ne_and_comp_of_properAnc hστ
    obtain ⟨a, _, ha, _, _, hap, _⟩ := exists_cut_edge_of_walk (hwalk hσ hτ hne hc) hp hστ
      (isAncestor_refl τ.node); exact ⟨a, ha, hap⟩
  · have hστ := isProperAncestor_of_parent_eq_some hp
    obtain ⟨hne, hc⟩ := ne_and_comp_of_properAnc hστ
    obtain ⟨a, b, ha, hb, ho, hap, hbt⟩ := exists_cut_edge_of_walk (hwalk hσ hτ hne hc) hp hστ
      (isAncestor_refl τ.node); exact hinj ha hσ hap ▸ hinj hb hτ hbt ▸ ho

theorem isCanonicalSet_image_inv [DecidableEq N] [DecidableEq C] {A : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) : IsCanonicalSet (A.image Cmd.inv) := by
  rcases isCanonicalSet_iff_parent_connected.mp hA with ⟨hnull, hinj, hpar, hord⟩
  refine isCanonicalSet_iff_parent_connected.mpr
    ⟨by simpa [Finset.forall_mem_image, Cmd.isNull_inv_iff] using hnull,
      fun σ' τ' hσ' hτ' hn ↦ ?_, fun σ' τ' p hσ' hτ' hστ hp ↦ ?_, fun σ' τ' hσ' hτ' hp ↦ ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hτ'
    exact congrArg Cmd.inv (hinj hσ hτ hn)
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hτ'
    obtain ⟨ρ, hρ, hρp⟩ := hpar hσ hτ hστ hp; exact ⟨ρ.inv, Finset.mem_image_of_mem _ hρ, hρp⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hτ'
    exact (hord hσ hτ hp).elim (fun h ↦ Or.inr (execOrder_inv_iff.mpr h))
      (fun h ↦ Or.inl (execOrder_inv_iff.mpr h))

private lemma honorsExecOrder_iff_pairwise {α : List (Cmd N C)} :
    HonorsExecOrder α ↔ α.Pairwise (fun a b ↦ ¬ ExecOrder b a) := by
  rw [honorsExecOrder_iff, List.pairwise_iff_getElem]
  refine ⟨fun h i j hi hj hij ho ↦ Nat.lt_asymm hij (h hj hi ho), fun h i j hi hj ho ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  exacts [hij, absurd ho (execOrder_irrefl _), absurd ho (h j i hj hi hji)]

omit [ForestNamespace N] in
@[simp] theorem toFinset_seqInv [DecidableEq N] [DecidableEq C] (α : List (Cmd N C)) :
    (seqInv α).toFinset = α.toFinset.image Cmd.inv := by
  induction α with | nil => simp | cons σ α ih => simp [ih, Finset.image_insert]

theorem isCanonicalSeq_seqInv {α : List (Cmd N C)} (hα : IsCanonicalSeq α) :
    IsCanonicalSeq (seqInv α) := by
  classical
  have hdef : seqInv α = (α.map Cmd.inv).reverse := rfl
  rcases isCanonicalSeq_iff.mp hα with ⟨hnodup, hset, hord⟩
  refine isCanonicalSeq_iff.mpr ⟨by rwa [hdef, List.nodup_reverse,
    List.nodup_map_iff Cmd.inv_injective],
    by rw [toFinset_seqInv]; exact isCanonicalSet_image_inv hset, ?_⟩
  rw [honorsExecOrder_iff_pairwise, hdef, List.pairwise_reverse, List.pairwise_map]
  exact (honorsExecOrder_iff_pairwise.mp hord).imp fun {_ _} h ho ↦ h (execOrder_inv_iff.mp ho)

theorem isCanonicalSet_of_isInitialSegment {B A : Finset (Cmd N C)}
    (hseg : IsInitialSegment B A) : IsCanonicalSet B := by
  rcases isInitialSegment_iff.mp hseg with ⟨hA, hBA, hdown⟩
  have hback : ∀ {σ τ}, ExecPath A σ τ → τ ∈ B → ExecPath B σ τ ∧ σ ∈ B := by
    intro σ τ hp hτ; rw [execPath_iff] at hp; induction hp with
    | single hs =>
      have hσB := hdown hτ hs.1 hs.2.2; exact ⟨execPath_iff.mpr (.single ⟨hσB, hτ, hs.2.2⟩), hσB⟩
    | tail _ hs ih =>
      have hρB := hdown hτ hs.1 hs.2.2; obtain ⟨hpB, hσB⟩ := ih hρB
      exact ⟨execPath_iff.mpr ((execPath_iff.mp hpB).tail ⟨hρB, hτ, hs.2.2⟩), hσB⟩
  rcases isCanonicalSet_iff.mp hA with ⟨hnull, hinj, hconn⟩
  refine isCanonicalSet_iff.mpr ⟨fun σ hσ ↦ hnull σ (hBA hσ),
    fun σ τ hσ hτ hn ↦ hinj (hBA hσ) (hBA hτ) hn,
    isExecConnected_iff.mpr fun σ τ hσ hτ hne hc ↦ ?_⟩
  exact (execChain_iff.mp (isExecConnected_iff.mp hconn (hBA hσ) (hBA hτ) hne hc)).elim
    (fun hp ↦ execChain_iff.mpr (Or.inl (hback hp hτ).1))
    (fun hp ↦ execChain_iff.mpr (Or.inr (hback hp hσ).1))

theorem isCanonicalSet_sdiff_of_isInitialSegment [DecidableEq N] [DecidableEq C]
    {B A : Finset (Cmd N C)} (hseg : IsInitialSegment B A) : IsCanonicalSet (A \ B) := by
  rcases isInitialSegment_iff.mp hseg with ⟨hA, _, hdown⟩
  have hseg_inv : IsInitialSegment ((A \ B).image Cmd.inv) (A.image Cmd.inv) := by
    refine isInitialSegment_iff.mpr ⟨isCanonicalSet_image_inv hA,
      Finset.image_subset_image Finset.sdiff_subset, fun σ' τ' hσ' hτ' ho ↦ ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hτ'
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hτ, fun hτB ↦
      (Finset.mem_sdiff.mp hσ).2 (hdown hτB (Finset.mem_sdiff.mp hσ).1
        (execOrder_inv_iff.mp ho))⟩)
  have hinv2 : ((A \ B).image Cmd.inv).image Cmd.inv = A \ B := by ext x; simp
  exact hinv2 ▸ isCanonicalSet_image_inv (isCanonicalSet_of_isInitialSegment hseg_inv)

theorem isInitialSegment_singleton_iff {A : Finset (Cmd N C)} {σ : Cmd N C}
    (hA : IsCanonicalSet A) (hσ : σ ∈ A) :
    IsInitialSegment {σ} A ↔ ∀ τ ∈ A, ¬ ExecOrder τ σ := by
  rw [isInitialSegment_iff]; exact ⟨fun ⟨_, _, hdown⟩ τ hτ ho ↦ execOrder_irrefl σ
    (Finset.mem_singleton.mp (hdown (Finset.mem_singleton_self σ) hτ ho) ▸ ho),
    fun hmin ↦ ⟨hA, Finset.singleton_subset_iff.mpr hσ, fun x τ hx hτ ho ↦
      absurd (Finset.mem_singleton.mp hx ▸ ho) (hmin τ hτ)⟩⟩

theorem isCanonicalSeq_append_of_isInitialSegment [DecidableEq N] [DecidableEq C]
    {B A : Finset (Cmd N C)} {β γ : List (Cmd N C)} (hseg : IsInitialSegment B A)
    (hβ : IsCanonicalSeq β) (hβset : β.toFinset = B)
    (hγ : IsCanonicalSeq γ) (hγset : γ.toFinset = A \ B) :
    IsCanonicalSeq (β ++ γ) ∧ (β ++ γ).toFinset = A := by
  rcases isInitialSegment_iff.mp hseg with ⟨hA, hBA, hdown⟩
  have hto : (β ++ γ).toFinset = A := by
    rw [List.toFinset_append, hβset, hγset, Finset.union_sdiff_of_subset hBA]
  refine ⟨isCanonicalSeq_iff.mpr ⟨List.nodup_append.mpr ⟨(isCanonicalSeq_iff.mp hβ).1,
    (isCanonicalSeq_iff.mp hγ).1, fun x hx y hy hxy ↦
      (Finset.mem_sdiff.mp (hγset ▸ List.mem_toFinset.mpr hy)).2
        (hxy ▸ hβset ▸ List.mem_toFinset.mpr hx)⟩, hto ▸ hA, ?_⟩, hto⟩
  rw [honorsExecOrder_iff_pairwise, List.pairwise_append]
  refine ⟨honorsExecOrder_iff_pairwise.mp (isCanonicalSeq_iff.mp hβ).2.2,
    honorsExecOrder_iff_pairwise.mp (isCanonicalSeq_iff.mp hγ).2.2, fun x hx y hy ho ↦ ?_⟩
  have hyAB : y ∈ A \ B := hγset ▸ List.mem_toFinset.mpr hy
  exact (Finset.mem_sdiff.mp hyAB).2
    (hdown (hβset ▸ List.mem_toFinset.mpr hx) (Finset.sdiff_subset hyAB) ho)

theorem exists_min_execOrder_of_nonempty {A : Finset (Cmd N C)} (_ : IsCanonicalSet A)
    (hne : A.Nonempty) : ∃ σ ∈ A, ∀ τ ∈ A, ¬ ExecOrder τ σ := by
  classical
  let score (c : Cmd N C) : ℤ := if c.IsConstructor then depth c.node else -(depth c.node : ℤ)
  obtain ⟨σ, hσ, hmin⟩ := A.exists_min_image score hne
  refine ⟨σ, hσ, fun τ hτ ho ↦ not_lt_of_ge (hmin τ hτ) ?_⟩
  rcases execOrder_iff.mp ho with hd | hc
  · obtain ⟨hτd, hσd⟩ := isDestructor_and_isDestructor_of_isDestructorPair hd
    have hτnc : ¬ τ.IsConstructor := fun h ↦ Cmd.not_isConstructor_and_isDestructor τ ⟨h, hτd⟩
    have hσnc : ¬ σ.IsConstructor := fun h ↦ Cmd.not_isConstructor_and_isDestructor σ ⟨h, hσd⟩
    have := depth_lt_of_isProperAncestor
      (isProperAncestor_of_parent_eq_some (isDestructorPair_iff.mp hd).1)
    simp only [score, hτnc, hσnc, ↓reduceIte]; omega
  · obtain ⟨hτc, hσc⟩ := isConstructor_and_isConstructor_of_isConstructorPair hc
    have := depth_lt_of_isProperAncestor
      (isProperAncestor_of_parent_eq_some (isConstructorPair_iff.mp hc).1)
    simp only [score, hτc, hσc, ↓reduceIte]; omega

private lemma isCanonicalSeq_cons_elim [DecidableEq N] [DecidableEq C]
    {σ : Cmd N C} {α : List (Cmd N C)} (h : IsCanonicalSeq (σ :: α)) :
    σ ∉ α ∧ IsCanonicalSeq α ∧ α.toFinset = (σ :: α).toFinset \ {σ} ∧
      (∀ τ ∈ (σ :: α).toFinset, ¬ ExecOrder τ σ) := by
  rcases isCanonicalSeq_iff.mp h with ⟨hnodup, hA, hord⟩
  rcases List.nodup_cons.mp hnodup with ⟨hnotmem, hnodup'⟩
  rcases List.pairwise_cons.mp (honorsExecOrder_iff_pairwise.mp hord) with ⟨hhead, htail⟩
  have hmin : ∀ τ ∈ (σ :: α).toFinset, ¬ ExecOrder τ σ := fun τ hτ ↦
    (List.mem_cons.mp (List.mem_toFinset.mp hτ)).elim (fun h ↦ h ▸ execOrder_irrefl σ) (hhead τ)
  have hsdiff : α.toFinset = (σ :: α).toFinset \ {σ} := by ext x; by_cases hx : x = σ <;> simp_all
  have hB' := isCanonicalSet_sdiff_of_isInitialSegment
    ((isInitialSegment_singleton_iff hA (by simp)).mpr hmin)
  exact ⟨hnotmem, isCanonicalSeq_iff.mpr
    ⟨hnodup', hsdiff ▸ hB', honorsExecOrder_iff_pairwise.mpr htail⟩, hsdiff, hmin⟩

theorem exists_isCanonicalSeq_of_isCanonicalSet [DecidableEq N] [DecidableEq C]
    {A : Finset (Cmd N C)} (hA : IsCanonicalSet A) :
    ∃ α : List (Cmd N C), IsCanonicalSeq α ∧ α.toFinset = A := by
  suffices hcard : ∀ (k : ℕ) (B : Finset (Cmd N C)), B.card = k → IsCanonicalSet B →
      ∃ α : List (Cmd N C), IsCanonicalSeq α ∧ α.toFinset = B from hcard A.card A rfl hA
  intro k; induction k with
  | zero => intro B hc _; exact ⟨[], isCanonicalSeq_nil, by simp [Finset.card_eq_zero.mp hc]⟩
  | succ k ih =>
    intro B hcard hB
    obtain ⟨σ, hσ, hmin⟩ := exists_min_execOrder_of_nonempty hB (Finset.card_pos.mp (by omega))
    have hseg : IsInitialSegment {σ} B := (isInitialSegment_singleton_iff hB hσ).mpr hmin
    have hcard' : (B \ {σ}).card = k := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hσ)
      simp only [Finset.card_singleton] at this; omega
    obtain ⟨α, hα, hαs⟩ := ih (B \ {σ}) hcard' (isCanonicalSet_sdiff_of_isInitialSegment hseg)
    have hσseq : IsCanonicalSeq [σ] := isCanonicalSeq_iff.mpr ⟨List.nodup_singleton σ,
      by simpa using isCanonicalSet_of_isInitialSegment hseg,
      honorsExecOrder_iff_pairwise.mpr (List.pairwise_singleton _ σ)⟩
    exact ⟨σ :: α, isCanonicalSeq_append_of_isInitialSegment hseg hσseq (by simp) hα hαs⟩

/-- Single adjacent swap of two commands on distinct non-parent-child nodes. -/
def CommStep (α β : List (Cmd N C)) : Prop :=
  ∃ l₁ σ τ l₂, σ.node ≠ τ.node ∧ ForestNamespace.parent σ.node ≠ some τ.node ∧
    ForestNamespace.parent τ.node ≠ some σ.node ∧
    α = l₁ ++ σ :: τ :: l₂ ∧ β = l₁ ++ τ :: σ :: l₂
theorem commStep_iff {α β : List (Cmd N C)} :
    CommStep α β ↔ ∃ l₁ σ τ l₂, σ.node ≠ τ.node ∧ ForestNamespace.parent σ.node ≠ some τ.node ∧
      ForestNamespace.parent τ.node ≠ some σ.node ∧
      α = l₁ ++ σ :: τ :: l₂ ∧ β = l₁ ++ τ :: σ :: l₂ := Iff.rfl

private lemma reflTransGen_commStep_cons (ρ : Cmd N C) {α β : List (Cmd N C)}
    (h : Relation.ReflTransGen CommStep α β) :
    Relation.ReflTransGen CommStep (ρ :: α) (ρ :: β) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases commStep_iff.mp hs with ⟨l₁, σ, τ, l₂, hne, h₁, h₂, rfl, rfl⟩
    exact ih.tail (commStep_iff.mpr ⟨ρ :: l₁, σ, τ, l₂, hne, h₁, h₂, rfl, rfl⟩)

theorem reflTransGen_commStep_of_isCanonicalSeq [DecidableEq N] [DecidableEq C]
    {α β : List (Cmd N C)} (hα : IsCanonicalSeq α) (hβ : IsCanonicalSeq β)
    (hset : α.toFinset = β.toFinset) : Relation.ReflTransGen CommStep α β := by
  induction α generalizing β with
  | nil => cases β with
    | nil => exact .refl
    | cons b bs =>
      have : b ∈ ([] : List (Cmd N C)).toFinset := hset.symm ▸ List.mem_toFinset.mpr (by simp)
      simp at this
  | cons σ α ih =>
    obtain ⟨_, hα', hα'set, hmin⟩ := isCanonicalSeq_cons_elim hα
    rcases isCanonicalSeq_iff.mp hβ with ⟨hβnodup, hB, hβord⟩
    obtain ⟨β₁, β₂, rfl⟩ := List.append_of_mem (show σ ∈ β from
      List.mem_toFinset.mp (by rw [← hset]; simp))
    rcases List.nodup_append.mp hβnodup with ⟨hβ₁nodup, hσβ₂nodup, hdisj⟩
    rcases List.nodup_cons.mp hσβ₂nodup with ⟨hσnotβ₂, hβ₂nodup⟩
    have hσnotβ₁ : σ ∉ β₁ := fun h ↦ hdisj σ h σ List.mem_cons_self rfl
    have hpw := honorsExecOrder_iff_pairwise.mp hβord
    have hcomm : ∀ τ ∈ β₁, σ.node ≠ τ.node ∧ ForestNamespace.parent σ.node ≠ some τ.node ∧
        ForestNamespace.parent τ.node ≠ some σ.node := fun τ hτ ↦ by
      have hτB : τ ∈ (β₁ ++ σ :: β₂).toFinset := List.mem_toFinset.mpr (by simp [hτ])
      have hσB : σ ∈ (β₁ ++ σ :: β₂).toFinset := List.mem_toFinset.mpr (by simp)
      have hno₁ := hmin τ (hset.symm ▸ hτB)
      have hno₂ := (List.pairwise_append.mp hpw).2.2 τ hτ σ List.mem_cons_self
      exact ⟨fun hn ↦ hσnotβ₁ (((isCanonicalSet_iff.mp hB).2.1 hσB hτB hn) ▸ hτ), fun hp ↦
          (execOrder_or_execOrder_of_parent_of_isCanonicalSet hB hτB hσB hp).elim hno₁ hno₂,
        fun hp ↦
          (execOrder_or_execOrder_of_parent_of_isCanonicalSet hB hσB hτB hp).elim hno₂ hno₁⟩
    have hβ'set : (β₁ ++ β₂).toFinset = α.toFinset := by
      rw [hα'set, hset]; ext x; by_cases hx : x = σ <;> simp_all
    have hβ' : IsCanonicalSeq (β₁ ++ β₂) := isCanonicalSeq_iff.mpr ⟨List.nodup_append.mpr
      ⟨hβ₁nodup, hβ₂nodup, fun x hx₁ y hy₂ ↦ hdisj x hx₁ y (List.mem_cons_of_mem σ hy₂)⟩,
      hβ'set ▸ (isCanonicalSeq_iff.mp hα').2.1,
      honorsExecOrder_iff_pairwise.mpr (hpw.sublist (by simp))⟩
    refine (reflTransGen_commStep_cons σ (ih hα' hβ' hβ'set.symm)).trans ?_
    clear hβ hset hβnodup hB hβord hβ₁nodup hdisj hσnotβ₁ hpw hβ'set hβ'; induction β₁ with
    | nil => exact .refl
    | cons τ l ihb =>
      obtain ⟨hne, h₁, h₂⟩ := hcomm τ List.mem_cons_self
      exact (Relation.ReflTransGen.single (commStep_iff.mpr
        ⟨[], σ, τ, l ++ β₂, hne, h₁, h₂, rfl, rfl⟩)).trans
        (reflTransGen_commStep_cons τ (ihb fun ρ hρ ↦ hcomm ρ (List.mem_cons_of_mem τ hρ)))

theorem semEquiv_of_isCanonicalSeq [DecidableEq N] [DecidableEq C]
    {α β : List (Cmd N C)} (hα : IsCanonicalSeq α) (hβ : IsCanonicalSeq β)
    (hset : α.toFinset = β.toFinset) : SemEquiv α β := by
  have hrt := reflTransGen_commStep_of_isCanonicalSeq hα hβ hset
  clear hβ hset; induction hrt with
  | refl => exact semEquiv_refl α
  | tail _ hs ih =>
    refine semEquiv_trans ih (semEquiv_iff.mpr fun Φ ↦ ?_)
    rcases commStep_iff.mp hs with ⟨l₁, σ, τ, l₂, hne, h₁, h₂, rfl, rfl⟩
    have hpair := semEquiv_iff.mp (semEquiv_pair_of_not_parent_child hne h₁ h₂)
    have hst : ∀ x y : Cmd N C, x :: y :: l₂ = [x, y] ++ l₂ := fun _ _ ↦ rfl
    rw [hst σ τ, hst τ σ]; simp only [execSeq_append]
    cases execSeq l₁ Φ with | none => rfl | some Ψ => simp only [Option.bind_some, hpair Ψ]

private lemma no_anc_or_desc_of_min {A : Finset (Cmd N C)} {σ : Cmd N C}
    (hA : IsCanonicalSet A) (hσ : σ ∈ A) (hmin : ∀ τ ∈ A, ¬ ExecOrder τ σ) {m : N} :
    (σ.IsConstructor → IsProperAncestor m σ.node → ∀ τ ∈ A, τ.node ≠ m) ∧
    (σ.IsDestructor → IsProperAncestor σ.node m → ∀ τ ∈ A, τ.node ≠ m) :=
  ⟨fun hσc hm τ hτ hτm ↦ by
    subst hτm; rcases execPath_dichotomy_of_isProperAncestor hA hτ hσ hm with ⟨hp, _⟩ | ⟨_, d⟩
    · cases execPath_iff.mp hp with | single hs | tail _ hs => exact hmin _ hs.1 hs.2.2
    · exact Cmd.not_isConstructor_and_isDestructor σ ⟨hσc, d.1⟩,
   fun hσd hm τ hτ hτm ↦ by
    subst hτm; rcases execPath_dichotomy_of_isProperAncestor hA hσ hτ hm with ⟨_, c⟩ | ⟨hp, _⟩
    · exact Cmd.not_isConstructor_and_isDestructor σ ⟨c.1, hσd⟩
    · cases execPath_iff.mp hp with | single hs | tail _ hs => exact hmin _ hs.1 hs.2.2⟩

variable [DecidableEq N] [DecidableEq C]

theorem execSeq_eq_some_of_isCanonicalSeq {α : List (Cmd N C)} {Φ Ψ : Filesystem N C}
    (hα : IsCanonicalSeq α) (hexec : execSeq α Φ = some Ψ) :
    (∀ σ ∈ α.toFinset, Ψ σ.node = σ.output) ∧
      (∀ n : N, (∀ σ ∈ α.toFinset, σ.node ≠ n) → Ψ n = Φ n) := by
  induction α generalizing Φ with
  | nil =>
    simp only [execSeq_nil, Option.some.injEq] at hexec; subst hexec
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
  | cons σ α ih =>
    obtain ⟨_, hα', hα'set, _⟩ := isCanonicalSeq_cons_elim hα
    rcases Option.bind_eq_some_iff.mp hexec with ⟨Θ, hσcmd, hαexec⟩
    rcases execCmd_eq_some_iff.mp hσcmd with ⟨hσapp, rfl⟩
    obtain ⟨ih_out, ih_fix⟩ := ih hα' hαexec
    have hσ_not_α : ∀ τ ∈ α.toFinset, τ.node ≠ σ.node := fun τ hτ hn ↦ by
      have hτA := List.mem_toFinset.mpr (List.mem_cons_of_mem σ (List.mem_toFinset.mp hτ))
      have heq := (isCanonicalSet_iff.mp (isCanonicalSeq_iff.mp hα).2.1).2.1 hτA (by simp) hn
      rw [heq, hα'set] at hτ; simp at hτ
    refine ⟨fun τ hτ ↦ ?_, fun n hn ↦ ?_⟩
    · rw [List.toFinset_cons, Finset.mem_insert] at hτ; rcases hτ with hτσ | hτ'
      exacts [by rw [hτσ, ih_fix σ.node hσ_not_α, Cmd.apply_node], ih_out τ hτ']
    · rw [ih_fix n fun τ hτ ↦ hn τ (List.mem_toFinset.mpr
        (List.mem_cons_of_mem σ (List.mem_toFinset.mp hτ))),
        Cmd.apply_ne σ Φ hσapp (fun h ↦ hn σ (by simp) h.symm)]

theorem seqApplicable_iff_claim1Cond_of_isCanonicalSeq {α : List (Cmd N C)} {Φ : Filesystem N C}
    (hα : IsCanonicalSeq α) : SeqApplicable α Φ ↔ Claim1Cond α.toFinset Φ := by
  induction α generalizing Φ with
  | nil => simp [claim1Cond_iff]
  | cons σ α ih =>
    classical
    obtain ⟨_, hα', hα'set, hmin⟩ := isCanonicalSeq_cons_elim hα
    have hA := (isCanonicalSeq_iff.mp hα).2.1; have hσA : σ ∈ (σ :: α).toFinset := by simp
    have mem_sub : ∀ {τ}, τ ∈ α.toFinset → τ ∈ (σ :: α).toFinset := fun hτ ↦
      List.mem_toFinset.mpr (List.mem_cons_of_mem σ (List.mem_toFinset.mp hτ))
    have ne_σ_of_mem : ∀ {τ}, τ ∈ α.toFinset → τ.node ≠ σ.node := fun hτ hn ↦ by
      have heq := (isCanonicalSet_iff.mp hA).2.1 (mem_sub hτ) hσA hn; rw [heq, hα'set] at hτ
      simp at hτ
    constructor
    · intro hseq; rcases (seqApplicable_cons σ α Φ).mp hseq with ⟨hσapp, hαseq⟩
      have hcond' := (ih hα').mp hαseq
      rcases (Cmd.applicable_iff_ancestors_descendants σ Φ).mp hσapp with ⟨hσin, hσpar, hσdesc⟩
      refine claim1Cond_iff.mpr fun ρ hρ ↦ ?_
      rw [List.toFinset_cons, Finset.mem_insert] at hρ; rcases hρ with hρσ | hρ'
      · rw [hρσ]; exact ⟨hσin, fun hd n' hn' _ ↦ hσdesc (NodeVal.tp_lt_dir_iff.mp
          (lt_of_lt_of_le (Cmd.isDestructor_iff σ |>.mp hd) (ValType.le_dir _))) n' hn',
          fun hc n' hn' _ ↦ hσpar (NodeVal.empty_lt_tp_iff.mp
            (lt_of_le_of_lt (ValType.empty_le _) (Cmd.isConstructor_iff σ |>.mp hc))) n' hn'⟩
      · rcases (claim1Cond_iff.mp hcond') ρ hρ' with ⟨hρin, hρd, hρc⟩
        rw [Cmd.apply_ne σ Φ hσapp (ne_σ_of_mem hρ')] at hρin
        refine ⟨hρin, fun hd n' hn' hno ↦ ?_, fun hc n' hn' hno ↦ ?_⟩
        · have h := hρd hd n' hn' fun τ hτ ↦ hno τ (mem_sub hτ)
          rwa [Cmd.apply_ne σ Φ hσapp (fun h' ↦ hno σ hσA h'.symm)] at h
        · have h := hρc hc n' hn' fun τ hτ ↦ hno τ (mem_sub hτ)
          rwa [Cmd.apply_ne σ Φ hσapp (fun h' ↦ hno σ hσA h'.symm)] at h
    · intro hcond; rcases (claim1Cond_iff.mp hcond) σ hσA with ⟨hσin, hσd_cond, hσc_cond⟩
      have hσapp : σ.Applicable Φ := (Cmd.applicable_iff_ancestors_descendants σ Φ).mpr
        ⟨hσin, fun hout m hm ↦ if hc : σ.IsConstructor then
            hσc_cond hc m hm ((no_anc_or_desc_of_min hA hσA hmin).1 hc hm)
          else Φ.ancestor_eq_dir_of_ne_empty hm (hσin ▸ NodeVal.empty_lt_tp_iff.mp
            (lt_of_lt_of_le (NodeVal.empty_lt_tp_iff.mpr hout)
              (not_lt.mp (mt (Cmd.isConstructor_iff σ).mpr hc)))),
         fun hout m hm ↦ if hd : σ.IsDestructor then
            hσd_cond hd m hm ((no_anc_or_desc_of_min hA hσA hmin).2 hd hm)
          else Φ.descendant_eq_empty_of_ne_dir hm (hσin ▸ NodeVal.tp_lt_dir_iff.mp
            (lt_of_le_of_lt (not_lt.mp (mt (Cmd.isDestructor_iff σ).mpr hd))
              (NodeVal.tp_lt_dir_iff.mpr hout)))⟩
      have hno_lift : ∀ {n'}, n' ≠ σ.node → (∀ ρ ∈ α.toFinset, ρ.node ≠ n') →
          ∀ ρ ∈ (σ :: α).toFinset, ρ.node ≠ n' := fun hn'σ hno' ρ hρ ↦ by
        rw [List.toFinset_cons, Finset.mem_insert] at hρ
        exact hρ.elim (fun h ↦ h ▸ Ne.symm hn'σ) (hno' ρ)
      refine (seqApplicable_cons σ α Φ).mpr
        ⟨hσapp, (ih hα').mpr (claim1Cond_iff.mpr fun τ hτ ↦ ?_)⟩
      have hτA := mem_sub hτ; rcases (claim1Cond_iff.mp hcond) τ hτA with ⟨hτin, hτd, hτc⟩
      refine ⟨by rw [Cmd.apply_ne σ Φ hσapp (ne_σ_of_mem hτ), hτin],
        fun hd n' hn' hno' ↦ ?_, fun hc n' hn' hno' ↦ ?_⟩
      · by_cases hn'σ : n' = σ.node
        · subst hn'σ; rcases execPath_dichotomy_of_isProperAncestor hA hτA hσA hn' with
            ⟨_, hτc', _⟩ | ⟨_, _, _, hσo, _⟩
          exacts [absurd ⟨hτc', hd⟩ (Cmd.not_isConstructor_and_isDestructor τ),
            by rw [Cmd.apply_node, hσo]]
        · rw [Cmd.apply_ne σ Φ hσapp hn'σ]; exact hτd hd n' hn' (hno_lift hn'σ hno')
      · by_cases hn'σ : n' = σ.node
        · subst hn'σ; rcases execPath_dichotomy_of_isProperAncestor hA hσA hτA hn' with
            ⟨_, _, _, hσo, _⟩ | ⟨_, hτd', _⟩
          exacts [by rw [Cmd.apply_node, hσo],
            absurd ⟨hc, hτd'⟩ (Cmd.not_isConstructor_and_isDestructor τ)]
        · rw [Cmd.apply_ne σ Φ hσapp hn'σ]; exact hτc hc n' hn' (hno_lift hn'σ hno')

omit [DecidableEq N] [DecidableEq C] in
theorem setApplicable_iff_claim1Cond {A : Finset (Cmd N C)} {Φ : Filesystem N C}
    (hA : IsCanonicalSet A) : SetApplicable A Φ ↔ Claim1Cond A Φ := by
  classical
  refine ⟨fun h ↦ ?_, fun hcond ↦ ?_⟩
  · rcases setApplicable_iff.mp h with ⟨α, hα, rfl, hseq⟩
    exact (seqApplicable_iff_claim1Cond_of_isCanonicalSeq hα).mp hseq
  · obtain ⟨α, hα, hset⟩ := exists_isCanonicalSeq_of_isCanonicalSet hA
    exact setApplicable_iff.mpr
      ⟨α, hα, hset, (seqApplicable_iff_claim1Cond_of_isCanonicalSeq hα).mpr (hset.symm ▸ hcond)⟩

theorem setApplicable_iff_forall_isCanonicalSeq {A : Finset (Cmd N C)} {Φ : Filesystem N C}
    (hA : IsCanonicalSet A) : SetApplicable A Φ ↔
      ∀ α : List (Cmd N C), IsCanonicalSeq α → α.toFinset = A → SeqApplicable α Φ := by
  rw [setApplicable_iff_claim1Cond hA]; refine ⟨fun hc α hα hs ↦
    (seqApplicable_iff_claim1Cond_of_isCanonicalSeq hα).mpr (hs.symm ▸ hc), fun h ↦ ?_⟩
  obtain ⟨α, hα, hs⟩ := exists_isCanonicalSeq_of_isCanonicalSet hA
  exact hs ▸ (seqApplicable_iff_claim1Cond_of_isCanonicalSeq hα).mp (h α hα hs)

omit [DecidableEq N] [DecidableEq C] in
theorem exists_setApplicable_of_isCanonicalSet {A : Finset (Cmd N C)} (hA : IsCanonicalSet A) :
    ∃ Φ : Filesystem N C, SetApplicable A Φ := by
  classical
  let val : N → NodeVal C := fun n ↦ if h : ∃ σ ∈ A, σ.node = n then h.choose.input
    else if ∃ τ ∈ A, IsProperAncestor n τ.node then .dir else .empty
  have hval_mem : ∀ {σ : Cmd N C}, σ ∈ A → val σ.node = σ.input := fun {σ} hσ ↦ by
    have hex : ∃ ρ ∈ A, ρ.node = σ.node := ⟨σ, hσ, rfl⟩
    simp [val, hex, (isCanonicalSet_iff.mp hA).2.1 hex.choose_spec.1 hσ hex.choose_spec.2]
  have htree : HasTreeProperty val := hasTreeProperty_iff.mpr fun p n hp hn ↦ by
    by_cases hnA : ∃ τ ∈ A, τ.node = n
    · obtain ⟨τ, hτ, rfl⟩ := hnA; rw [hval_mem hτ] at hn
      by_cases hpA : ∃ σ ∈ A, σ.node = p
      · obtain ⟨σ, hσ, rfl⟩ := hpA; rw [hval_mem hσ]
        exact (isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet hA hσ hτ hp).elim
          (fun hc ↦ absurd (isConstructorPair_iff.mp hc).2.2.2.1 hn)
          (fun hd ↦ (isDestructorPair_iff.mp hd).2.2.2.1)
      · simp [val, hpA, show ∃ ρ ∈ A, IsProperAncestor p ρ.node from
          ⟨τ, hτ, isProperAncestor_of_parent_eq_some hp⟩]
    · by_cases hn_anc : ∃ τ ∈ A, IsProperAncestor n τ.node
      · obtain ⟨τ, hτ, hnτ⟩ := hn_anc
        have hpA : ¬ ∃ σ ∈ A, σ.node = p := fun ⟨σ, hσ, heq⟩ ↦ hnA
          (exists_node_of_isCanonicalSet_between hA hσ hτ
            (heq ▸ isProperAncestor_of_parent_eq_some hp) hnτ)
        simp [val, hpA, show ∃ ρ ∈ A, IsProperAncestor p ρ.node from
          ⟨τ, hτ, isProperAncestor_trans (isProperAncestor_of_parent_eq_some hp) hnτ⟩]
      · simp [val, hnA, hn_anc] at hn
  refine ⟨⟨val, htree⟩, (setApplicable_iff_claim1Cond hA).mpr (claim1Cond_iff.mpr fun σ hσ ↦
    ⟨hval_mem hσ, fun _ n' hn' hno ↦ ?_, fun _ n' hn' hno ↦ ?_⟩)⟩
  · have hno1 : ¬ ∃ τ ∈ A, τ.node = n' := fun ⟨τ, hτ, ht⟩ ↦ hno τ hτ ht
    simp [val, hno1, show ¬ ∃ τ ∈ A, IsProperAncestor n' τ.node from fun ⟨τ, hτ, ht⟩ ↦
      hno1 (exists_node_of_isCanonicalSet_between hA hσ hτ hn' ht)]
  · simp [val, show ¬ ∃ τ ∈ A, τ.node = n' from fun ⟨τ, hτ, ht⟩ ↦ hno τ hτ ht,
      show ∃ τ ∈ A, IsProperAncestor n' τ.node from ⟨σ, hσ, hn'⟩]

omit [DecidableEq N] [DecidableEq C] in
theorem isNonBreaking_of_isCanonicalSeq {α : List (Cmd N C)} (hα : IsCanonicalSeq α) :
    IsNonBreaking α := by
  classical
  have hA := (isCanonicalSeq_iff.mp hα).2.1
  obtain ⟨Φ, hΦ⟩ := exists_setApplicable_of_isCanonicalSet hA
  exact isNonBreaking_iff.mpr ⟨Φ, (setApplicable_iff_forall_isCanonicalSeq hA).mp hΦ α hα rfl⟩

theorem isInitialSegment_iff_exists_canonicalSeq_append {A B : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) (hBA : B ⊆ A) : IsInitialSegment B A ↔ ∃ β γ : List (Cmd N C),
      IsCanonicalSeq (β ++ γ) ∧ β.toFinset = B ∧ γ.toFinset = A \ B := by
  refine ⟨fun hseg ↦ ?_, fun ⟨β, γ, hβγ, hβs, hγs⟩ ↦ ?_⟩
  · obtain ⟨β, hβ, hβs⟩ :=
      exists_isCanonicalSeq_of_isCanonicalSet (isCanonicalSet_of_isInitialSegment hseg)
    obtain ⟨γ, hγ, hγs⟩ :=
      exists_isCanonicalSeq_of_isCanonicalSet (isCanonicalSet_sdiff_of_isInitialSegment hseg)
    exact ⟨β, γ, (isCanonicalSeq_append_of_isInitialSegment hseg hβ hβs hγ hγs).1, hβs, hγs⟩
  · refine isInitialSegment_iff.mpr ⟨hA, hBA, fun σ τ hσB hτA ho ↦ ?_⟩; by_contra hτnB
    have hpw := honorsExecOrder_iff_pairwise.mp (isCanonicalSeq_iff.mp hβγ).2.2
    exact (List.pairwise_append.mp hpw).2.2 σ (List.mem_toFinset.mp (hβs.symm ▸ hσB)) τ
      (List.mem_toFinset.mp (hγs.symm ▸ Finset.mem_sdiff.mpr ⟨hτA, hτnB⟩)) ho

theorem isInitialSegment_iff_semEquiv {A B : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) (hBA : B ⊆ A) :
    IsInitialSegment B A ↔ IsCanonicalSet B ∧ IsCanonicalSet (A \ B) ∧
      ∀ α β γ : List (Cmd N C), IsCanonicalSeq α → α.toFinset = A → IsCanonicalSeq β →
        β.toFinset = B → IsCanonicalSeq γ → γ.toFinset = A \ B → SemEquiv α (β ++ γ) := by
  refine ⟨fun hseg ↦ ⟨isCanonicalSet_of_isInitialSegment hseg,
    isCanonicalSet_sdiff_of_isInitialSegment hseg, fun α β γ hα hαs hβ hβs hγ hγs ↦ ?_⟩,
    fun ⟨hB, hAB, hsem⟩ ↦ isInitialSegment_iff.mpr ⟨hA, hBA, fun σ τ hσB hτA ho ↦ ?_⟩⟩
  · obtain ⟨hβγ, hβγs⟩ := isCanonicalSeq_append_of_isInitialSegment hseg hβ hβs hγ hγs
    exact semEquiv_of_isCanonicalSeq hα hβγ (hαs.trans hβγs.symm)
  · by_contra hτnB; have hτAB : τ ∈ A \ B := Finset.mem_sdiff.mpr ⟨hτA, hτnB⟩
    obtain ⟨α, hα, hαs⟩ := exists_isCanonicalSeq_of_isCanonicalSet hA
    obtain ⟨β, hβ, hβs⟩ := exists_isCanonicalSeq_of_isCanonicalSet hB
    obtain ⟨γ, hγ, hγs⟩ := exists_isCanonicalSeq_of_isCanonicalSet hAB
    obtain ⟨Φ, hΦA⟩ := exists_setApplicable_of_isCanonicalSet hA
    obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (seqApplicable_iff α Φ |>.mp
      ((setApplicable_iff_forall_isCanonicalSeq hA).mp hΦA α hα hαs))
    have hβγ_exec := (semEquiv_iff.mp (hsem α β γ hα hαs hβ hβs hγ hγs) Φ).symm.trans hΨ
    rw [execSeq_append] at hβγ_exec
    rcases Option.bind_eq_some_iff.mp hβγ_exec with ⟨Θ, hβexec, hγexec⟩
    have hΘσ := (execSeq_eq_some_of_isCanonicalSeq hβ hβexec).1 σ (hβs.symm ▸ hσB)
    have hγapp : SeqApplicable γ Θ := (seqApplicable_iff γ Θ).mpr (by simp [hγexec])
    have hΘτ := (claim1Cond_iff.mp ((seqApplicable_iff_claim1Cond_of_isCanonicalSeq hγ).mp hγapp)
      τ (hγs.symm ▸ hτAB)).1; rcases execOrder_iff.mp ho with hd | hc
    · rcases isDestructorPair_iff.mp hd with ⟨hp, hτi, _, _, hσo⟩
      exact hσo (hΘσ.symm.trans (Θ.parent_eq_dir_of_ne_empty hp (by rwa [hΘτ])))
    · rcases isConstructorPair_iff.mp hc with ⟨hp, hτi, _, _, hσo⟩
      exact hτi (hΘτ.symm.trans (Θ.parent_eq_dir_of_ne_empty hp (by rwa [hΘσ])))

end CoreTheory

/-- Bottom-up four-command sequence on `/a/b/c/d`, `/a/b/c`, `/a/b`, and `/a`. -/
@[expose] def exampleSeqE {C : Type*} (c : C) : List (Cmd PathNode C) :=
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"; let pABC := pAB.child "c"
  [⟨pABC.child "d", .file c, .empty⟩, rmdir pABC, rmdir pAB, ⟨pA, .dir, .file c⟩]
/-- Four-command canonical set on `/a`, `/a/b`, `/a/b/c`, and `/a/b/c/d`. -/
@[expose] def exampleSetE {C : Type*} [DecidableEq C] (c : C) : Finset (Cmd PathNode C) :=
  (exampleSeqE c).toFinset

private lemma nodup_map_node_exampleSeqE {C : Type*} (c : C) :
    ((exampleSeqE c).map Cmd.node).Nodup := by
  refine List.Nodup.of_map PathNode.components ?_
  have h : ((exampleSeqE c).map Cmd.node).map PathNode.components =
    [["d", "c", "b", "a"], ["c", "b", "a"], ["b", "a"], ["a"]] := rfl; rw [h]; decide

private lemma execPath_exampleSeqE {C : Type*} [DecidableEq C] (c : C) {i j : ℕ}
    (hij : i < j) (hj : j < (exampleSeqE c).length) :
    ExecPath (exampleSetE c) ((exampleSeqE c)[i]'(Nat.lt_trans hij hj))
      ((exampleSeqE c)[j]'hj) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step : ExecPath (exampleSetE c) ((exampleSeqE c)[j]'(by omega))
        ((exampleSeqE c)[j + 1]'hj) := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp [exampleSeqE] at hj; omega) with rfl | rfl | rfl
      all_goals exact execPath_iff.mpr (.single ⟨by simp [exampleSetE, exampleSeqE],
        by simp [exampleSetE, exampleSeqE], execOrder_iff.mpr (Or.inl (isDestructorPair_iff.mpr
          ⟨rfl, by simp [exampleSeqE], rfl, rfl, by simp [exampleSeqE]⟩))⟩)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hij' | rfl
    exacts [execPath_trans (ih hij' (by omega)) step, step]

theorem isCanonicalSet_exampleSetE {C : Type*} [DecidableEq C] (c : C) :
    IsCanonicalSet (exampleSetE c) := by
  have hnodup := List.Nodup.of_map Cmd.node (nodup_map_node_exampleSeqE c)
  have hinj := (List.nodup_map_iff_inj_on hnodup).mp (nodup_map_node_exampleSeqE c)
  refine isCanonicalSet_iff.mpr ⟨fun σ hσ ↦ ?_, fun σ τ hσ hτ hn ↦
    hinj σ (List.mem_toFinset.mp hσ) τ (List.mem_toFinset.mp hτ) hn,
    isExecConnected_iff.mpr fun σ τ hσ hτ hne _ ↦ ?_⟩
  · rw [exampleSetE, List.mem_toFinset] at hσ
    simp only [exampleSeqE, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> simp [Cmd.isNull_iff]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hσ)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hτ)
    rcases lt_trichotomy i j with hij | rfl | hji
    exacts [execChain_iff.mpr (Or.inl (execPath_exampleSeqE c hij hj)), absurd rfl hne,
      execChain_iff.mpr (Or.inr (execPath_exampleSeqE c hji hi))]

theorem isCanonicalSeq_exampleSeqE {C : Type*} (c : C) :
    IsCanonicalSeq (exampleSeqE c) := by
  classical
  exact isCanonicalSeq_iff.mpr ⟨List.Nodup.of_map Cmd.node (nodup_map_node_exampleSeqE c),
    isCanonicalSet_exampleSetE c, honorsExecOrder_iff_pairwise.mpr (List.pairwise_iff_getElem.mpr
      fun _ _ hi hj hij ho ↦ execPath_asymm (execPath_exampleSeqE c hij hj) (execPath_iff.mpr
        (.single ⟨List.mem_toFinset.mpr (List.getElem_mem hj),
          List.mem_toFinset.mpr (List.getElem_mem hi), ho⟩)))⟩

theorem isInitialSegment_take_exampleSetE {C : Type*} [DecidableEq C] (c : C) (k : ℕ) :
    IsInitialSegment ((exampleSeqE c).take k).toFinset (exampleSetE c) := by
  have hseq := isCanonicalSeq_exampleSeqE c; have hs := List.take_append_drop k (exampleSeqE c)
  have hunion : exampleSetE c =
      ((exampleSeqE c).take k).toFinset ∪ ((exampleSeqE c).drop k).toFinset := by
    change (exampleSeqE c).toFinset = _; rw [← List.toFinset_append, hs]
  refine (isInitialSegment_iff_exists_canonicalSeq_append
    (isCanonicalSet_exampleSetE c) (hunion ▸ Finset.subset_union_left)).mpr
    ⟨(exampleSeqE c).take k, (exampleSeqE c).drop k, hs.symm ▸ hseq, rfl, ?_⟩
  rcases List.nodup_append.mp (hs.symm ▸ (isCanonicalSeq_iff.mp hseq).1) with ⟨_, _, hdisj⟩
  rw [hunion]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
  exact ⟨fun hx ↦ ⟨Or.inr hx, fun hx1 ↦ hdisj x hx1 x hx rfl⟩,
    fun ⟨hx, hnx⟩ ↦ hx.resolve_left hnx⟩

end Papers.arxiv_2302_09666
end
