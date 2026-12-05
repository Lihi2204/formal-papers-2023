module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2303_05765.BogomolovInvariant
public import Papers.arxiv_2303_05765.BurnsideLeviGroup

import PaperLib.Order.WellQuasiOrder.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic.Group

/-!
# VP Extensions, VP Covers, Arbitrary Outer-Commutator Baer Theorem, and Schur–Baer Equivalence

This module develops varietal verbal-preserving (VP) extensions and covers, proves Baer's
Schur–Baer theorem for arbitrary (possibly infinite) sets of outer commutator words via Kruskal's
tree theorem, and proves the Leedham-Green–McKay characterization of Schur–Baer varieties together
with its consequences for $\mathcal{V}\tilde{B_0}(G)$ under standard Lean axioms for Z. Araghi
Rostami, M. Parvizi, and P. Niroomand, *Subgroup Theorems for the $\tilde{B_0}$-invariant of
groups* (`arXiv:2303.05765`):

1. **VP extensions, marginal VP subgroups, $\mathcal{V}$-stem extensions, and VP covers**:
   `IsVPExtension`, `IsMarginalExtension`, `IsMarginalVPExtension`, the marginal intersection
   characterization `isVPExtension_iff_range_inter_wordValueSet_eq_singleton`, `quotientExtension`,
   `IsVPSubgroup`, `IsMarginalVPSubgroup` (including subgroup descent
   `isMarginalVPSubgroup_subgroupOf`), `IsVStemExtension`, `IsVPCover`, and `IsVPCoveringGroup`.
2. **Unconditional Baer's theorem for outer commutator word sets**: Using Nash-Williams minimal
   bad sequences (`Order.exists_minimal_measure_isBadSeq`) and product closure
   (`WellQuasiOrdered.prod_rel`), we prove Kruskal's tree theorem on binary commutator trees and
   deduce that every (possibly infinite) set `V` of outer commutator words has a finite subset
   `V₀ ⊆ V` generating the same verbal subgroup in every group, whence `IsSchurBaerVariety V`
   (`isSchurBaerVariety_of_isOuterCommWordSet`).
3. **Leedham-Green–McKay theorem and finiteness / $p$-group inheritance for
   $\mathcal{V}\tilde{B_0}$**: `isSchurBaerVariety_iff_baerInvariant_card_dvd`,
   `bogomolovInvariant_finite_of_isSchurBaerVariety`,
   `bogomolovInvariant_card_dvd_of_isSchurBaerVariety`,
   `exists_subgroup_baerInvariant_mulEquiv_bogomolovInvariant`, and
   `isPGroup_bogomolovInvariant_of_isPGroup`.

## Main declarations

* `Papers.«arxiv-2303.05765».IsVPExtension`, `Papers.«arxiv-2303.05765».IsMarginalExtension`,
  `Papers.«arxiv-2303.05765».IsMarginalVPExtension`,
  `Papers.«arxiv-2303.05765».isVPExtension_iff_range_inter_wordValueSet_eq_singleton`
* `Papers.«arxiv-2303.05765».quotientExtension`, `Papers.«arxiv-2303.05765».IsVPSubgroup`,
  `Papers.«arxiv-2303.05765».IsMarginalVPSubgroup`,
  `Papers.«arxiv-2303.05765».isMarginalVPSubgroup_iff`,
  `Papers.«arxiv-2303.05765».isMarginalVPSubgroup_subgroupOf`
* `Papers.«arxiv-2303.05765».IsVStemExtension`, `Papers.«arxiv-2303.05765».IsVPCover`,
  `Papers.«arxiv-2303.05765».IsVPCoveringGroup`
* `Papers.«arxiv-2303.05765».isSchurBaerVariety_of_isOuterCommWordSet`
* `Papers.«arxiv-2303.05765».isSchurBaerVariety_iff_baerInvariant_card_dvd`,
  `Papers.«arxiv-2303.05765».bogomolovInvariant_finite_of_isSchurBaerVariety`,
  `Papers.«arxiv-2303.05765».bogomolovInvariant_card_dvd_of_isSchurBaerVariety`,
  `Papers.«arxiv-2303.05765».exists_subgroup_baerInvariant_mulEquiv_bogomolovInvariant`,
  `Papers.«arxiv-2303.05765».isPGroup_bogomolovInvariant_of_isPGroup`

## Source correspondence

* `main.tex` lines 73–96 (`\label{d2.1}`, `\label{d'2.1}`,
  `\label{p2.1}`, `\label{d2.2}`, and the unlabelled definitions of $\mathcal{V}$-stem extension
  and VP cover).
* `main.tex` lines 102–114 (`\label{l2.4}`, `\label{r2.5}`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2303_05765

/-! ### 1. VP Extensions, Marginal Extensions, VP Subgroups, $\mathcal{V}$-Stem, and VP Covers -/

section VPExtensionTheory

/-- A group extension `1 → N → G → Q → 1` is a *VP (verbal-preserving) extension* with respect to
a word set `V : Set (FreeGroup ℕ)` if every tuple in `Q` on which a word `v ∈ V` vanishes lifts
to a tuple in `G` on which `v` vanishes. -/
def IsVPExtension (V : Set (FreeGroup ℕ)) {N G Q : Type*} [Group N] [Group G] [Group Q]
    (E : GroupExtension N G Q) : Prop :=
  ∀ v ∈ V, ∀ q : ℕ → Q, FreeGroup.evalWord v q = 1 →
    ∃ g : ℕ → G, (∀ i, E.rightHom (g i) = q i) ∧ FreeGroup.evalWord v g = 1

/-- Definitional characterization of `IsVPExtension`. -/
@[simp, grind =]
theorem isVPExtension_iff {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N] [Group G] [Group Q]
    {E : GroupExtension N G Q} :
    IsVPExtension V E ↔
      ∀ v ∈ V, ∀ q : ℕ → Q, FreeGroup.evalWord v q = 1 →
        ∃ g : ℕ → G, (∀ i, E.rightHom (g i) = q i) ∧ FreeGroup.evalWord v g = 1 :=
  Iff.rfl

/-- A group extension `1 → N → G → Q → 1` is *marginal* with respect to `V` if the image of `N`
lies inside the marginal subgroup `marginalSubgroup G V`. -/
def IsMarginalExtension (V : Set (FreeGroup ℕ)) {N G Q : Type*} [Group N] [Group G] [Group Q]
    (E : GroupExtension N G Q) : Prop :=
  E.inl.range ≤ marginalSubgroup G V

/-- Definitional characterization of `IsMarginalExtension`. -/
@[simp, grind =]
theorem isMarginalExtension_iff {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N] [Group G]
    [Group Q] {E : GroupExtension N G Q} :
    IsMarginalExtension V E ↔ E.inl.range ≤ marginalSubgroup G V :=
  Iff.rfl

/-- A *marginal VP extension* with respect to `V` is a group extension that is both marginal and
VP. -/
def IsMarginalVPExtension (V : Set (FreeGroup ℕ)) {N G Q : Type*} [Group N] [Group G] [Group Q]
    (E : GroupExtension N G Q) : Prop :=
  IsMarginalExtension V E ∧ IsVPExtension V E

/-- Definitional characterization of `IsMarginalVPExtension`. -/
@[simp, grind =]
theorem isMarginalVPExtension_iff {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N] [Group G]
    [Group Q] {E : GroupExtension N G Q} :
    IsMarginalVPExtension V E ↔ IsMarginalExtension V E ∧ IsVPExtension V E :=
  Iff.rfl

/-- A marginal extension `1 → N → G → Q → 1` is a VP extension if and only if
`E.inl.range ∩ wordValueSet G V = {1}`. -/
theorem isVPExtension_iff_range_inter_wordValueSet_eq_singleton {V : Set (FreeGroup ℕ)}
    {N G Q : Type*} [Group N] [Group G] [Group Q] {E : GroupExtension N G Q}
    (hM : IsMarginalExtension V E) :
    IsVPExtension V E ↔ (E.inl.range : Set G) ∩ wordValueSet G V = {1} := by
  constructor
  · intro hVP
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxR, hxW⟩
      rcases mem_wordValueSet_iff.mp hxW with rfl | ⟨v, hv, g, rfl⟩
      · rfl
      · have hq : FreeGroup.evalWord v (E.rightHom ∘ g) = 1 := by
          rw [← FreeGroup.map_evalWord]
          exact MonoidHom.mem_ker.mp (E.range_inl_eq_ker_rightHom ▸ hxR)
        obtain ⟨g', hg', hv'⟩ := hVP v hv (E.rightHom ∘ g) hq
        have hcongr := evalWord_congr_mod_marginalSubgroup (G := G) hv (g₁ := g') (g₂ := g)
          fun i ↦ by
            refine hM (E.range_inl_eq_ker_rightHom.symm ▸ ?_)
            rw [MonoidHom.mem_ker, map_mul, map_inv, hg' i, Function.comp_apply, inv_mul_cancel]
        rw [← hcongr, hv']
    · rintro rfl
      exact ⟨E.inl.range.one_mem, one_mem_wordValueSet G V⟩
  · intro hInter v hv q hq
    choose g hg using fun i ↦ E.rightHom_surjective (q i)
    refine ⟨g, hg, ?_⟩
    have hker : FreeGroup.evalWord v g ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, FreeGroup.map_evalWord]
      have hcomp : E.rightHom ∘ g = q := funext hg
      rw [hcomp]
      exact hq
    have hW : FreeGroup.evalWord v g ∈ wordValueSet G V :=
      mem_wordValueSet_iff.mpr (Or.inr ⟨v, hv, g, rfl⟩)
    have hmem : FreeGroup.evalWord v g ∈ ({1} : Set G) := hInter ▸ ⟨hker, hW⟩
    exact Set.mem_singleton_iff.mp hmem

/-- Elementwise form of the marginal VP extension criterion. -/
theorem isVPExtension_iff_forall_mem_wordValueSet_eq_one {V : Set (FreeGroup ℕ)}
    {N G Q : Type*} [Group N] [Group G] [Group Q] {E : GroupExtension N G Q}
    (hM : IsMarginalExtension V E) :
    IsVPExtension V E ↔ ∀ x ∈ E.inl.range, x ∈ wordValueSet G V → x = 1 := by
  rw [isVPExtension_iff_range_inter_wordValueSet_eq_singleton hM]
  constructor
  · intro h x hxR hxW
    exact Set.mem_singleton_iff.mp (h ▸ ⟨hxR, hxW⟩)
  · intro h
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxR, hxW⟩ ↦ h x hxR hxW,
      fun hx ↦ hx ▸ ⟨E.inl.range.one_mem, one_mem_wordValueSet G V⟩⟩

/-- The canonical short exact sequence `1 → N → G → G ⧸ N → 1` associated to a normal subgroup
`N ≤ G`. -/
def quotientExtension {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    GroupExtension N G (G ⧸ N) where
  inl := N.subtype
  rightHom := QuotientGroup.mk' N
  inl_injective := N.subtype_injective
  range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
  rightHom_surjective := QuotientGroup.mk'_surjective N

/-- Range of the left inclusion in `quotientExtension N`. -/
@[simp]
theorem quotientExtension_range_inl {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (quotientExtension N).inl.range = N :=
  Subgroup.range_subtype N

/-- A normal subgroup `N` of `G` is a *VP subgroup* with respect to `V` if the canonical quotient
extension `1 → N → G → G ⧸ N → 1` is a VP extension. -/
def IsVPSubgroup (V : Set (FreeGroup ℕ)) {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Prop :=
  IsVPExtension V (quotientExtension N)

/-- Definitional characterization of `IsVPSubgroup`. -/
theorem isVPSubgroup_def (V : Set (FreeGroup ℕ)) {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] :
    IsVPSubgroup V N = IsVPExtension V (quotientExtension N) := by
  rfl

/-- A normal subgroup `N` of `G` is a *marginal VP subgroup* with respect to `V` if
`N ≤ marginalSubgroup G V` and `IsVPSubgroup V N`. -/
def IsMarginalVPSubgroup (V : Set (FreeGroup ℕ)) {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] : Prop :=
  N ≤ marginalSubgroup G V ∧ IsVPSubgroup V N

/-- Characterization of marginal VP subgroups via `N ∩ wordValueSet G V = {1}`. -/
theorem isMarginalVPSubgroup_iff {V : Set (FreeGroup ℕ)} {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] :
    IsMarginalVPSubgroup V N ↔
      N ≤ marginalSubgroup G V ∧ (N : Set G) ∩ wordValueSet G V = {1} := by
  constructor
  · rintro ⟨hM, hVP⟩
    have hM' : IsMarginalExtension V (quotientExtension N) := by
      simpa [IsMarginalExtension] using hM
    exact ⟨hM, by simpa using (isVPExtension_iff_range_inter_wordValueSet_eq_singleton hM').mp hVP⟩
  · rintro ⟨hM, hInter⟩
    have hM' : IsMarginalExtension V (quotientExtension N) := by
      simpa [IsMarginalExtension] using hM
    refine ⟨hM, (isVPExtension_iff_range_inter_wordValueSet_eq_singleton hM').mpr ?_⟩
    simpa using hInter

/-- The image `E.inl.range` of any marginal VP extension is a marginal VP subgroup of `G`. -/
theorem isMarginalVPSubgroup_inl_range {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N]
    [Group G] [Group Q] {E : GroupExtension N G Q} (hE : IsMarginalVPExtension V E) :
    IsMarginalVPSubgroup V E.inl.range :=
  (isMarginalVPSubgroup_iff E.inl.range).mpr
    ⟨hE.1, (isVPExtension_iff_range_inter_wordValueSet_eq_singleton hE.1).mp hE.2⟩

/-- Marginality descends to any intermediate subgroup `B ≤ G`. -/
theorem subgroupOf_le_marginalSubgroup {V : Set (FreeGroup ℕ)} {G : Type*} [Group G]
    {N B : Subgroup G} (hM : N ≤ marginalSubgroup G V) :
    N.subgroupOf B ≤ marginalSubgroup B V := by
  intro x hx
  rw [mem_marginalSubgroup_iff]
  intro v hv i b
  apply B.subtype_injective
  rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  have hupd : B.subtype ∘ Function.update b i (b i * x) =
      Function.update (B.subtype ∘ b) i ((B.subtype ∘ b) i * x.1) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hupd]
  exact (mem_marginalSubgroup_iff.mp (hM hx)) v hv i (B.subtype ∘ b)

/-- A marginal VP subgroup `N ≤ G` remains a marginal VP subgroup inside any subgroup `B ≤ G`
containing `N` (in fact for any `B ≤ G` as `N.subgroupOf B`). -/
theorem isMarginalVPSubgroup_subgroupOf {V : Set (FreeGroup ℕ)} {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (B : Subgroup G) (hN : IsMarginalVPSubgroup V N) :
    IsMarginalVPSubgroup V (N.subgroupOf B) := by
  obtain ⟨hM, hInter⟩ := (isMarginalVPSubgroup_iff N).mp hN
  rw [isMarginalVPSubgroup_iff]
  refine ⟨subgroupOf_le_marginalSubgroup hM, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxN, hxW⟩
    have hxWG : (x : G) ∈ wordValueSet G V :=
      image_wordValueSet_subset B.subtype V ⟨x, hxW, rfl⟩
    exact Subtype.ext (Set.mem_singleton_iff.mp (hInter ▸ ⟨hxN, hxWG⟩))
  · rintro rfl
    exact ⟨(N.subgroupOf B).one_mem, one_mem_wordValueSet B V⟩

/-- A marginal VP extension `1 → N → G → Q → 1` is *$\mathcal{V}$-stem* if
`E.inl.range ≤ Group.verbalSubgroup G V`. -/
def IsVStemExtension (V : Set (FreeGroup ℕ)) {N G Q : Type*} [Group N] [Group G] [Group Q]
    (E : GroupExtension N G Q) : Prop :=
  IsMarginalVPExtension V E ∧ E.inl.range ≤ Group.verbalSubgroup G V

/-- Definitional characterization of `IsVStemExtension`. -/
@[simp, grind =]
theorem isVStemExtension_iff {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N] [Group G]
    [Group Q] {E : GroupExtension N G Q} :
    IsVStemExtension V E ↔
      IsMarginalVPExtension V E ∧ E.inl.range ≤ Group.verbalSubgroup G V :=
  Iff.rfl

/-- A *VP cover* of `Q` with respect to `V` is a $\mathcal{V}$-stem marginal VP extension
`1 → N → G → Q → 1` with `N ≃* bogomolovInvariant V Q`. -/
def IsVPCover (V : Set (FreeGroup ℕ)) {N G Q : Type*} [Group N] [Group G] [Group Q]
    (E : GroupExtension N G Q) : Prop :=
  IsVStemExtension V E ∧ Nonempty (N ≃* bogomolovInvariant V Q)

/-- Definitional characterization of `IsVPCover`. -/
@[simp, grind =]
theorem isVPCover_iff {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N] [Group G] [Group Q]
    {E : GroupExtension N G Q} :
    IsVPCover V E ↔ IsVStemExtension V E ∧ Nonempty (N ≃* bogomolovInvariant V Q) :=
  Iff.rfl

/-- `G` is a *VP covering group* of `Q` with respect to `V` if `G` sits in the middle of a VP
cover of `Q`. -/
def IsVPCoveringGroup (V : Set (FreeGroup ℕ)) (G Q : Type*) [Group G] [Group Q] : Prop :=
  ∃ (N : Subgroup G) (E : GroupExtension N G Q), IsVPCover V E

/-- Any VP cover `E : GroupExtension N G Q` witnesses that `G` is a VP covering group of `Q`. -/
theorem IsVPCover.isVPCoveringGroup {V : Set (FreeGroup ℕ)} {N G Q : Type*} [Group N] [Group G]
    [Group Q] {E : GroupExtension N G Q} (hE : IsVPCover V E) :
    IsVPCoveringGroup V G Q := by
  let E' : GroupExtension E.inl.range G Q := {
    inl := E.inl.range.subtype
    rightHom := E.rightHom
    inl_injective := E.inl.range.subtype_injective
    range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, E.range_inl_eq_ker_rightHom]
    rightHom_surjective := E.rightHom_surjective }
  have hrange : E'.inl.range = E.inl.range := Subgroup.range_subtype E.inl.range
  refine ⟨E.inl.range, E', ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [IsMarginalExtension, hrange]; exact hE.1.1.1
  · exact hE.1.1.2
  · rw [hrange]; exact hE.1.2
  · obtain ⟨e⟩ := hE.2
    exact ⟨(MulEquiv.ofBijective E.inl.rangeRestrict
      ⟨fun a b hab ↦ E.inl_injective (congr_arg Subtype.val hab),
        E.inl.rangeRestrict_surjective⟩).symm.trans e⟩

end VPExtensionTheory

/-! ### 2. Unconditional Baer's Theorem for Arbitrary Outer Commutator Word Sets -/

section UnconditionalBaer

private inductive CommTree : Type
  | leaf : CommTree
  | node : CommTree → CommTree → CommTree

private def CommTree.size : CommTree → ℕ
  | .leaf => 0
  | .node l r => l.size + r.size + 1

private def CommTree.evalSubgroup (G : Type*) [Group G] : CommTree → Subgroup G
  | .leaf => ⊤
  | .node l r => ⁅l.evalSubgroup G, r.evalSubgroup G⁆

private theorem CommTree.evalSubgroup_normal (G : Type*) [Group G] :
    ∀ t : CommTree, (t.evalSubgroup G).Normal
  | .leaf => by change (⊤ : Subgroup G).Normal; infer_instance
  | .node l r => by
    have _ : (l.evalSubgroup G).Normal := l.evalSubgroup_normal G
    have _ : (r.evalSubgroup G).Normal := r.evalSubgroup_normal G
    change (⁅l.evalSubgroup G, r.evalSubgroup G⁆).Normal
    infer_instance

private inductive TreeEmbed : CommTree → CommTree → Prop
  | leaf (t : CommTree) : TreeEmbed .leaf t
  | left {t l r : CommTree} : TreeEmbed t l → TreeEmbed t (.node l r)
  | right {t l r : CommTree} : TreeEmbed t r → TreeEmbed t (.node l r)
  | node {l₁ r₁ l₂ r₂ : CommTree} :
      TreeEmbed l₁ l₂ → TreeEmbed r₁ r₂ → TreeEmbed (.node l₁ r₁) (.node l₂ r₂)

private theorem CommTree.evalSubgroup_le_of_treeEmbed {G : Type*} [Group G]
    {t₁ t₂ : CommTree} (h : TreeEmbed t₁ t₂) :
    t₂.evalSubgroup G ≤ t₁.evalSubgroup G := by
  induction h with
  | leaf _ => exact le_top
  | @left t l r _ ih =>
    have _ : (l.evalSubgroup G).Normal := l.evalSubgroup_normal G
    exact (Subgroup.commutator_le_left (l.evalSubgroup G) (r.evalSubgroup G)).trans ih
  | @right t l r _ ih =>
    have _ : (r.evalSubgroup G).Normal := r.evalSubgroup_normal G
    exact (Subgroup.commutator_le_right (l.evalSubgroup G) (r.evalSubgroup G)).trans ih
  | node _ _ ihl ihr => exact Subgroup.commutator_mono ihl ihr

private theorem wellQuasiOrdered_treeEmbed : WellQuasiOrdered TreeEmbed := by
  rw [Order.wellQuasiOrdered_iff_not_exists_isBadSeq]
  intro hbad
  obtain ⟨f, hf, hmin⟩ := Order.exists_minimal_measure_isBadSeq CommTree.size hbad
  have hnot_leaf : ∀ n : ℕ, ∃ l r : CommTree, f n = .node l r := by
    intro n
    cases hfn : f n with
    | leaf =>
      exact absurd (hfn.symm ▸ TreeEmbed.leaf (f (n + 1))) (hf (Nat.lt_succ_self n))
    | node l r => exact ⟨l, r, rfl⟩
  choose L R hLR using hnot_leaf
  let S : Set CommTree := Set.range L ∪ Set.range R
  have hS_wqo : WellQuasiOrdered (fun a b : {t : CommTree // t ∈ S} ↦ TreeEmbed a.1 b.1) := by
    rw [Order.wellQuasiOrdered_iff_not_exists_isBadSeq]
    rintro ⟨s, hs⟩
    have hidx : ∀ j : ℕ, ∃ k : ℕ, (s j).1 = L k ∨ (s j).1 = R k := by
      intro j
      rcases (s j).2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, Or.inl hk.symm⟩
      · exact ⟨k, Or.inr hk.symm⟩
    choose idx hidx_eq using hidx
    classical
    have hex : ∃ m : ℕ, ∃ j : ℕ, idx j = m := ⟨idx 0, 0, rfl⟩
    set n : ℕ := Nat.find hex
    obtain ⟨j₀, hj₀⟩ := Nat.find_spec hex
    have hj₀' : idx j₀ = n := hj₀
    have hn_le : ∀ j : ℕ, n ≤ idx j := fun j ↦ Nat.find_min' hex ⟨j, rfl⟩
    let h : ℕ → CommTree := fun k ↦ if k < n then f k else (s (j₀ + (k - n))).1
    have hh_lt : (h n).size < (f n).size := by
      have hhn : h n = (s j₀).1 := by simp [h]
      rw [hhn, hLR n]
      rcases hidx_eq j₀ with heq | heq
      · rw [heq, hj₀']; simp [CommTree.size]
      · rw [heq, hj₀']; simp [CommTree.size]
    have hh_bad : Order.IsBadSeq TreeEmbed h := by
      intro a b hab hrel
      by_cases hb : b < n
      · have ha : a < n := lt_trans hab hb
        simp only [h, ha, hb, ↓reduceIte] at hrel
        exact hf hab hrel
      · by_cases ha : a < n
        · simp only [h, ha, hb, ↓reduceIte] at hrel
          let j := j₀ + (b - n)
          have haj : a < idx j := lt_of_lt_of_le ha (hn_le j)
          have hfa : TreeEmbed (f a) (f (idx j)) := by
            rw [hLR (idx j)]
            rcases hidx_eq j with heq | heq
            · exact TreeEmbed.left (heq ▸ hrel)
            · exact TreeEmbed.right (heq ▸ hrel)
          exact hf haj hfa
        · simp only [h, ha, hb, ↓reduceIte] at hrel
          exact hs (by omega : j₀ + (a - n) < j₀ + (b - n)) hrel
    exact hmin n h (fun k hk ↦ by simp [h, hk]) hh_lt hh_bad
  have hprod := hS_wqo.prod_rel hS_wqo
  obtain ⟨m, n, hmn, hL, hR⟩ :=
    hprod (fun k ↦ (⟨L k, Or.inl ⟨k, rfl⟩⟩, ⟨R k, Or.inr ⟨k, rfl⟩⟩))
  exact hf hmn (by rw [hLR m, hLR n]; exact TreeEmbed.node hL hR)

private theorem exists_finset_basis_of_wellQuasiOrdered {α : Type*} {r : α → α → Prop}
    (hr : WellQuasiOrdered r) (A : Set α) :
    ∃ B : Finset α, (B : Set α) ⊆ A ∧ ∀ a ∈ A, ∃ b ∈ B, r b a := by
  classical
  by_contra hno
  push Not at hno
  let P := {B : Finset α // (B : Set α) ⊆ A}
  let pick (p : P) : α := Classical.choose (hno p.1 p.2)
  have hpick_mem (p : P) : pick p ∈ A := (Classical.choose_spec (hno p.1 p.2)).1
  have hpick_not (p : P) : ∀ b ∈ p.1, ¬ r b (pick p) := (Classical.choose_spec (hno p.1 p.2)).2
  let step (p : P) : P :=
    ⟨insert (pick p) p.1, by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpick_mem p
      · exact p.2 hx'⟩
  let S : ℕ → P := Nat.rec ⟨∅, by simp⟩ (fun _ p ↦ step p)
  have hS_mono : ∀ {m n : ℕ}, m ≤ n → (S m).1 ⊆ (S n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | @step k _ ih => exact ih.trans (Finset.subset_insert _ _)
  let f : ℕ → α := fun n ↦ pick (S n)
  obtain ⟨m, n, hmn, hrel⟩ := hr f
  have hfm_mem : f m ∈ (S n).1 := hS_mono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self _ _)
  exact hpick_not (S n) (f m) hfm_mem hrel

private theorem IsOuterCommWordOn.exists_commTree.{u} {S : Finset ℕ} {w : FreeGroup ℕ}
    (hw : IsOuterCommWordOn S w) :
    ∃ t : CommTree, ∀ (G : Type u) [Group G], Group.verbalSubgroup G {w} = t.evalSubgroup G := by
  induction hw with
  | of i =>
    refine ⟨.leaf, fun G _ ↦ ?_⟩
    rw [CommTree.evalSubgroup, eq_top_iff]
    intro x _
    simpa using Group.evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.of i)) fun _ ↦ x
  | @comm S₁ S₂ u₁ u₂ hS hu₁ hu₂ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁⟩ := ih₁
    obtain ⟨t₂, ht₂⟩ := ih₂
    refine ⟨.node t₁ t₂, fun G _ ↦ ?_⟩
    rw [IsOuterCommWordOn.verbalSubgroup_commElem hS hu₁ hu₂, ht₁ G, ht₂ G, CommTree.evalSubgroup]

/-- Every (possibly infinite) set `V` of outer commutator words contains a finite subset `V₀ ⊆ V`
generating the same verbal subgroup in every group at universe `u`. -/
theorem exists_finset_verbalSubgroup_eq_of_isOuterCommWordSet.{u} {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) :
    ∃ V₀ : Finset (FreeGroup ℕ), (V₀ : Set (FreeGroup ℕ)) ⊆ V ∧
      ∀ (G : Type u) [Group G],
        Group.verbalSubgroup G V = Group.verbalSubgroup G (V₀ : Set (FreeGroup ℕ)) := by
  classical
  rw [isOuterCommWordSet_def] at hV
  have htree : ∀ w : V, ∃ t : CommTree,
      ∀ (G : Type u) [Group G], Group.verbalSubgroup G {w.1} = t.evalSubgroup G := fun w ↦ by
    obtain ⟨S, hSw⟩ := (isOuterCommWord_def w.1).mp (hV w.1 w.2)
    exact hSw.exists_commTree.{u}
  choose treeOf htreeOf using htree
  let T : Set CommTree := Set.range treeOf
  obtain ⟨B, hBT, hBcov⟩ := exists_finset_basis_of_wellQuasiOrdered wellQuasiOrdered_treeEmbed T
  have hrep : ∀ b : B, ∃ w : V, treeOf w = b.1 := fun b ↦ hBT b.2
  choose repOf hrepOf using hrep
  let V₀ : Finset (FreeGroup ℕ) := B.attach.image (fun b ↦ (repOf b).1)
  refine ⟨V₀, ?_, fun G _ ↦ ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
    exact (repOf b).2
  · refine le_antisymm ?_ (Group.verbalSubgroup_mono fun w hw ↦ ?_)
    · rw [Group.verbalSubgroup_eq_closure G V, Subgroup.closure_le]
      rintro _ hx
      rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, g, rfl⟩
      obtain ⟨b, hbB, hle⟩ := hBcov (treeOf ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
      let w₀ := repOf ⟨b, hbB⟩
      have hw₀V₀ : w₀.1 ∈ (V₀ : Set (FreeGroup ℕ)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨b, hbB⟩, Finset.mem_attach _ _, rfl⟩)
      have hstep : Group.verbalSubgroup G {v} ≤ Group.verbalSubgroup G {w₀.1} := by
        rw [htreeOf ⟨v, hv⟩ G, htreeOf w₀ G, hrepOf ⟨b, hbB⟩]
        exact CommTree.evalSubgroup_le_of_treeEmbed hle
      exact (hstep.trans (Group.verbalSubgroup_mono (Set.singleton_subset_iff.mpr hw₀V₀)))
        (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton v) g)
    · rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
      exact (repOf b).2

/-- **Baer's Theorem (Arbitrary Outer Commutator Sets)**: every (possibly infinite) set `V` of
outer commutator words defines a Schur–Baer variety. -/
theorem isSchurBaerVariety_of_isOuterCommWordSet.{u} {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) : IsSchurBaerVariety.{u} V := by
  obtain ⟨V₀, hV₀V, hV₀eq⟩ := exists_finset_verbalSubgroup_eq_of_isOuterCommWordSet.{u} hV
  rw [isOuterCommWordSet_def] at hV
  have hSB₀ : IsSchurBaerVariety.{u} (V₀ : Set (FreeGroup ℕ)) :=
    isSchurBaerVariety_of_finite_outerComm V₀.finite_toSet
      ((isOuterCommWordSet_def _).mpr fun v hv ↦ hV v (hV₀V hv))
  rw [isSchurBaerVariety_def] at hSB₀ ⊢
  intro G _ hfin
  let q : G ⧸ marginalSubgroup G V →* G ⧸ marginalSubgroup G (V₀ : Set (FreeGroup ℕ)) :=
    QuotientGroup.lift (marginalSubgroup G V)
      (QuotientGroup.mk' (marginalSubgroup G (V₀ : Set (FreeGroup ℕ))))
      (by
        rw [QuotientGroup.ker_mk']
        exact marginalSubgroup_anti hV₀V)
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hfin₀ : Finite (G ⧸ marginalSubgroup G (V₀ : Set (FreeGroup ℕ))) :=
    Finite.of_surjective q hq_surj
  obtain ⟨hV₀fin, k, hk⟩ := hSB₀ G hfin₀
  rw [hV₀eq G]
  exact ⟨hV₀fin, k, hk.trans (pow_dvd_pow_of_dvd (Subgroup.card_dvd_of_surjective hq_surj) k)⟩

end UnconditionalBaer

/-! ### 3. Leedham-Green–McKay Theorem and Finiteness of $\mathcal{V}\tilde{B_0}$ -/

section SchurBaerBaerInvariant

universe u

private theorem finite_and_card_dvd_of_ker_le_local {A B C : Type*} [Group A] [Group B] [Group C]
    [Finite B] (f : A →* B) (g : A →* C) (hg : Function.Surjective g) (hle : f.ker ≤ g.ker) :
    Finite C ∧ Nat.card C ∣ Nat.card B := by
  let liftHom : A ⧸ f.ker →* C := QuotientGroup.lift f.ker g hle
  have hsurj : Function.Surjective liftHom := fun c ↦
    let ⟨a, ha⟩ := hg c; ⟨QuotientGroup.mk a, ha⟩
  have _ : Finite (A ⧸ f.ker) :=
    Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
  refine ⟨Finite.of_surjective liftHom hsurj, (Subgroup.card_dvd_of_surjective hsurj).trans ?_⟩
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact Subgroup.card_subgroup_dvd_card f.range

/-- **Leedham-Green–McKay Characterization of Schur–Baer Varieties**: a variety defined by
`V : Set (FreeGroup ℕ)` is a Schur–Baer variety if and only if for every finite group `G`, the
Baer invariant `baerInvariant V G` is finite of order dividing a power of `Nat.card G`. -/
theorem isSchurBaerVariety_iff_baerInvariant_card_dvd (V : Set (FreeGroup ℕ)) :
    IsSchurBaerVariety.{u} V ↔
      ∀ (G : Type u) [Group G] [Finite G],
        Finite (baerInvariant V G) ∧ ∃ k : ℕ, Nat.card (baerInvariant V G) ∣ Nat.card G ^ k := by
  rw [isSchurBaerVariety_def]
  constructor
  · intro hSB G _ _
    let π : FreeGroup G →* G := FreeGroup.lift (id : G → G)
    let R := π.ker
    let B := baerRelatorSubgroup V (FreeGroup G) R
    let Q := FreeGroup G ⧸ B
    let q := QuotientGroup.mk' B
    have hBR : B ≤ R := baerRelatorSubgroup_le_left V R
    let φ : Q →* G := QuotientGroup.lift B π hBR
    have hφ_ker : φ.ker = R.map q := by
      ext y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B y
      simp only [MonoidHom.mem_ker, Subgroup.mem_map, q, φ]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨x', hx', hxx'⟩
        have hdiff : x'⁻¹ * x ∈ B := (QuotientGroup.eq_one_iff _).mp (by
          change q (x'⁻¹ * x) = 1
          rw [map_mul, map_inv, hxx', inv_mul_cancel])
        have hxR : x ∈ R := by
          simpa [mul_assoc] using R.mul_mem hx' (hBR hdiff)
        exact hxR
    have hRmarg : R.map q ≤ marginalSubgroup Q V :=
      (map_le_marginalSubgroup_quotient_iff V R B).mpr le_rfl
    obtain ⟨hQmarg_fin, hQmarg_dvd⟩ := finite_and_card_dvd_of_ker_le_local φ
      (QuotientGroup.mk' (marginalSubgroup Q V)) (QuotientGroup.mk'_surjective _)
      (by rw [hφ_ker, QuotientGroup.ker_mk']; exact hRmarg)
    obtain ⟨hVQ_fin, k, hk⟩ := hSB Q hQmarg_fin
    let ψ : ↥(R ⊓ Group.verbalSubgroup (FreeGroup G) V) →* Group.verbalSubgroup Q V :=
      MonoidHom.codRestrict (q.comp (R ⊓ Group.verbalSubgroup (FreeGroup G) V).subtype)
        (Group.verbalSubgroup Q V)
        (fun x ↦ Group.map_verbalSubgroup_le q V (Subgroup.mem_map_of_mem q x.2.2))
    have hψ_ker : ψ.ker = B.subgroupOf (R ⊓ Group.verbalSubgroup (FreeGroup G) V) := by
      ext x
      simp only [MonoidHom.mem_ker, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subgroup.mem_subgroupOf, Subtype.ext_iff, Subgroup.coe_one, ψ, q]
      exact QuotientGroup.eq_one_iff x.1
    let ι : baerInvariant V G →* Group.verbalSubgroup Q V :=
      QuotientGroup.lift (B.subgroupOf (R ⊓ Group.verbalSubgroup (FreeGroup G) V)) ψ
        (hψ_ker ▸ le_rfl)
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_one]
      intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact (QuotientGroup.eq_one_iff x).mpr (hψ_ker ▸ hy)
    let eImg : baerInvariant V G ≃* ι.range :=
      MulEquiv.ofBijective ι.rangeRestrict
        ⟨fun a b hab ↦ hι_inj (congr_arg Subtype.val hab), ι.rangeRestrict_surjective⟩
    have _ : Finite (Group.verbalSubgroup Q V) := hVQ_fin
    refine ⟨Finite.of_equiv _ eImg.symm.toEquiv, k, ?_⟩
    rw [Nat.card_congr eImg.toEquiv]
    exact (Subgroup.card_subgroup_dvd_card ι.range).trans
      (hk.trans (pow_dvd_pow_of_dvd hQmarg_dvd k))
  · intro hB G _ hfin
    let M := marginalSubgroup G V
    let Q := G ⧸ M
    have _ : Finite Q := hfin
    let π : FreeGroup G →* G := FreeGroup.lift (id : G → G)
    have hπ_surj : Function.Surjective π := fun g ↦ ⟨FreeGroup.of g, by simp [π]⟩
    let πQ : FreeGroup G →* Q := (QuotientGroup.mk' M).comp π
    have hπQ_surj : Function.Surjective πQ := (QuotientGroup.mk'_surjective M).comp hπ_surj
    let K := πQ.ker
    have hKmap : K.map π ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff (π x)).mp hx
    have hBK_ker : baerRelatorSubgroup V (FreeGroup G) K ≤ π.ker :=
      map_baerRelatorSubgroup_le_ker V π hKmap
    let W := Group.verbalSubgroup G V
    let ψ : ↥(K ⊓ Group.verbalSubgroup (FreeGroup G) V) →* ↥(M ⊓ W) :=
      MonoidHom.codRestrict (π.comp (K ⊓ Group.verbalSubgroup (FreeGroup G) V).subtype)
        (M ⊓ W)
        (fun x ↦ ⟨hKmap (Subgroup.mem_map_of_mem π x.2.1),
          Group.map_verbalSubgroup_le π V (Subgroup.mem_map_of_mem π x.2.2)⟩)
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨g, hgM, hgW⟩
      have hg_map : g ∈ (Group.verbalSubgroup (FreeGroup G) V).map π := by
        rwa [Group.map_verbalSubgroup_of_surjective π hπ_surj V]
      rcases hg_map with ⟨x, hxV, rfl⟩
      have hxK : x ∈ K := (QuotientGroup.eq_one_iff (π x)).mpr hgM
      exact ⟨⟨x, hxK, hxV⟩, rfl⟩
    let liftψ : baerInvariantPres V (FreeGroup G) K →* ↥(M ⊓ W) :=
      QuotientGroup.lift
        ((baerRelatorSubgroup V (FreeGroup G) K).subgroupOf
          (K ⊓ Group.verbalSubgroup (FreeGroup G) V))
        ψ (fun x hx ↦ by
          rw [MonoidHom.mem_ker]
          exact Subtype.ext (MonoidHom.mem_ker.mp (hBK_ker hx)))
    have hliftψ_surj : Function.Surjective liftψ := fun y ↦ by
      obtain ⟨x, rfl⟩ := hψ_surj y
      exact ⟨QuotientGroup.mk x, rfl⟩
    let surjQ : baerInvariant V Q →* ↥(M ⊓ W) :=
      liftψ.comp (baerInvariantPresEquiv V πQ hπQ_surj).toMonoidHom
    have hsurjQ : Function.Surjective surjQ :=
      hliftψ_surj.comp (baerInvariantPresEquiv V πQ hπQ_surj).surjective
    obtain ⟨hBQ_fin, k, hk⟩ := hB Q
    have hMW_fin : Finite ↥(M ⊓ W) := Finite.of_surjective surjQ hsurjQ
    have hMW_dvd : Nat.card ↥(M ⊓ W) ∣ Nat.card Q ^ k :=
      (Subgroup.card_dvd_of_surjective hsurjQ).trans hk
    let p : W →* Q := (QuotientGroup.mk' M).comp W.subtype
    have hpker_eq : p.ker = M.subgroupOf W := by
      ext w
      exact QuotientGroup.eq_one_iff (w : G)
    let eKer : p.ker ≃* ↥(M ⊓ W) :=
      (MulEquiv.subgroupCongr hpker_eq).trans
        ((Subgroup.equivMapOfInjective (M.subgroupOf W) W.subtype W.subtype_injective).trans
          (MulEquiv.subgroupCongr (Subgroup.subgroupOf_map_subtype M W)))
    have hpker_fin : Finite p.ker := Finite.of_equiv _ eKer.symm.toEquiv
    have hprange_fin : Finite p.range := inferInstance
    let eQuot : W ⧸ p.ker ≃* p.range := QuotientGroup.quotientKerEquivRange p
    have hWquot_fin : Finite (W ⧸ p.ker) := Finite.of_equiv _ eQuot.symm.toEquiv
    have hfi : p.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hW_fin : Finite W :=
      (Subgroup.finite_iff_finite_and_finiteIndex p.ker).mpr ⟨hpker_fin, hfi⟩
    refine ⟨hW_fin, k + 1, ?_⟩
    have hW_card : Nat.card W = Nat.card ↥(M ⊓ W) * Nat.card p.range := by
      rw [← p.ker.card_mul_index, Subgroup.index_eq_card, Nat.card_congr eKer.toEquiv,
        Nat.card_congr eQuot.toEquiv]
    rw [hW_card, pow_succ]
    exact mul_dvd_mul hMW_dvd (Subgroup.card_subgroup_dvd_card p.range)

/-- For a Schur–Baer variety `V` and a finite group `G`, `bogomolovInvariant V G` is finite. -/
theorem bogomolovInvariant_finite_of_isSchurBaerVariety {V : Set (FreeGroup ℕ)}
    (hSB : IsSchurBaerVariety.{u} V) (G : Type u) [Group G] [Finite G] :
    Finite (bogomolovInvariant V G) :=
  have _ : Finite (baerInvariant V G) :=
    ((isSchurBaerVariety_iff_baerInvariant_card_dvd V).mp hSB G).1
  Finite.of_surjective (baerToBogomolovHom V G) (baerToBogomolovHom_surjective V G)

/-- For a Schur–Baer variety `V` and a finite group `G`, `Nat.card (bogomolovInvariant V G)`
divides a power of `Nat.card G`. -/
theorem bogomolovInvariant_card_dvd_of_isSchurBaerVariety {V : Set (FreeGroup ℕ)}
    (hSB : IsSchurBaerVariety.{u} V) (G : Type u) [Group G] [Finite G] :
    ∃ k : ℕ, Nat.card (bogomolovInvariant V G) ∣ Nat.card G ^ k := by
  obtain ⟨hfin, k, hk⟩ := (isSchurBaerVariety_iff_baerInvariant_card_dvd V).mp hSB G
  exact ⟨k, (Subgroup.card_dvd_of_surjective (baerToBogomolovHom_surjective V G)).trans hk⟩

/-- For a Schur–Baer variety `V` and a finite group `G`, `bogomolovInvariant V G` is isomorphic
to a subgroup of `baerInvariant V G`. -/
theorem exists_subgroup_baerInvariant_mulEquiv_bogomolovInvariant {V : Set (FreeGroup ℕ)}
    (hSB : IsSchurBaerVariety.{u} V) (G : Type u) [Group G] [Finite G] :
    ∃ K : Subgroup (baerInvariant V G), Nonempty (bogomolovInvariant V G ≃* K) :=
  have _ : Finite (baerInvariant V G) :=
    ((isSchurBaerVariety_iff_baerInvariant_card_dvd V).mp hSB G).1
  exists_subgroup_mulEquiv_of_surjective (baerToBogomolovHom V G)
    (baerToBogomolovHom_surjective V G)

/-- For a Schur–Baer variety `V`, if `G` is a finite `p`-group (with `p` prime), then
`bogomolovInvariant V G` is also a finite `p`-group. -/
theorem isPGroup_bogomolovInvariant_of_isPGroup {V : Set (FreeGroup ℕ)}
    (hSB : IsSchurBaerVariety.{u} V) {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    IsPGroup p (bogomolovInvariant V G) := by
  have _ : Finite (bogomolovInvariant V G) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB G
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨k, hk⟩ := bogomolovInvariant_card_dvd_of_isSchurBaerVariety hSB G
  rw [hm, ← pow_mul] at hk
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp.out).mp hk
  exact IsPGroup.of_card hr

end SchurBaerBaerInvariant

end Papers.arxiv_2303_05765
