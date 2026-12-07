module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea I. Luppi, Eckehard Olbrich, Conor
   Finn, Laura E. Suárez, Fernando E. Rosas, Pedro A. M. Mediano, Jürgen Jost, "Quantifying
   synergy and redundancy in multiplex networks", arXiv:2306.01645 (v2),
   https://arxiv.org/abs/2306.01645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.Antichain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Redundancy Lattice of Antichains and Lattice Inclusion-Exclusion Identities

This module formalizes the Williams–Beer / Luppi et al. redundancy lattice $\mathcal{A}$ of
nonempty antichains of nonempty layer subsets (`RedundancyLattice ι`), together with the
order-theoretic and combinatorial identities required for Partial Network Decomposition
(`arXiv:2306.01645v2`):

- **Carrier and partial order** (`RedundancyLattice ι`): nonempty antichains $\alpha$ of nonempty
  subsets $a \subseteq \iota$, ordered by $\alpha \preceq \beta \iff \forall b \in \beta,\,
  \exists a \in \alpha,\, a \subseteq b$, with canonical order embedding into
  `(Order.Antichain {a : Finset ι // a.Nonempty}ᵒᵈ)ᵒᵈ`.
- **Bounded distributive lattice structure**: least element $\bot = \{\{i\} \mid i \in \iota\}$,
  greatest element $\top = \{\iota\}$, meet $\alpha \wedge \beta = \underline{\alpha \cup \beta}$
  (Eq. (12) of `arXiv:2306.01645v2`, `inf_eq_minimalsFinset_union`), and join
  $\alpha \vee \beta = \underline{\{a \cup b \mid a \in \alpha,\, b \in \beta\}}$.
- **Finite meets and lower covers**: characterization of finite meets $\bigwedge \mathcal{B}$
  (`carrier_finsetInf`), lower covers
  $\alpha^- = \{\beta \in \mathcal{A} \mid \beta \lessdot \alpha\}$ (`lowerCovers`), and the
  crosscut covering property (`exists_mem_lowerCovers_ge`).
- **Combinatorial identities**: the alternating nonempty-subset sum identity
  $\sum_{\varnothing \neq \mathcal{B} \subseteq S} (-1)^{|\mathcal{B}| - 1} = 1$ and the
  maximum-minimums identity
  $\sum_{\varnothing \neq \mathcal{B} \subseteq S} (-1)^{|\mathcal{B}| - 1}
    \min_{\beta \in \mathcal{B}} g(\beta) = \max_{\beta \in S} g(\beta)$.

## Main declarations

- `Papers.arxiv_2306_01645.RedundancyLattice`: finite bounded distributive lattice of nonempty
  antichains of nonempty layer index sets.
- `Papers.arxiv_2306_01645.RedundancyLattice.toOrderAntichain`: canonical order embedding into
  `(Order.Antichain {a : Finset ι // a.Nonempty}ᵒᵈ)ᵒᵈ`.
- `Papers.arxiv_2306_01645.RedundancyLattice.inf_eq_minimalsFinset_union`: characterization of the
  lattice meet $\alpha \wedge \beta = \underline{\alpha \cup \beta}$ (Eq. (12)).
- `Papers.arxiv_2306_01645.RedundancyLattice.lowerCovers`: finite set $\alpha^-$ of lower covers
  of $\alpha$ in $\mathcal{A}$.
- `Papers.arxiv_2306_01645.sum_powerset_nonempty_neg_one_pow`: alternating inclusion-exclusion
  sum over nonempty subsets of a nonempty finite set.
- `Papers.arxiv_2306_01645.sum_powerset_nonempty_neg_one_pow_mul_inf'`: maximum-minimums
  identity on real-valued functions over a nonempty finite set.

## Source correspondence

- `arXiv_version_UPDATED.tex` (`arXiv:2306.01645v2`):
  - Materials and Methods, General framework of Partial Network Decomposition: `RedundancyLattice`,
    `RedundancyLattice.instPartialOrder`, `RedundancyLattice.instDistribLattice`,
    `RedundancyLattice.instBoundedOrder`.
  - Appendix Section 1, Eq. (12), Theorem 3 (Eq. (15)), and Theorem 4
    (`\label{th:f_maxmin}`, Eq. (16)): `RedundancyLattice.inf_eq_minimalsFinset_union`,
    `RedundancyLattice.carrier_finsetInf`, `RedundancyLattice.lowerCovers`,
    `RedundancyLattice.exists_mem_lowerCovers_ge`, `sum_powerset_nonempty_neg_one_pow`,
    `sum_powerset_nonempty_neg_one_pow_mul_inf'`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_01645

open Finset

section Minimals

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α]

/-- The finite set $\underline{S}$ of inclusion-minimal elements of a finite subset
`S : Finset α`. -/
def minimalsFinset (S : Finset α) : Finset α :=
  S.filter fun x ↦ ∀ y ∈ S, y ≤ x → y = x

/-- Definitional unfolding of `minimalsFinset`. -/
lemma minimalsFinset_def (S : Finset α) :
    minimalsFinset S = S.filter fun x ↦ ∀ y ∈ S, y ≤ x → y = x := rfl

/-- Membership criterion for `minimalsFinset S`. -/
@[simp] theorem mem_minimalsFinset_iff {S : Finset α} {x : α} :
    x ∈ minimalsFinset S ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x := by
  simp [minimalsFinset_def]

/-- `minimalsFinset S` is always a subset of `S`. -/
theorem minimalsFinset_subset (S : Finset α) : minimalsFinset S ⊆ S :=
  Finset.filter_subset _ _

/-- `minimalsFinset S` forms an antichain under `≤`. -/
theorem minimalsFinset_isAntichain (S : Finset α) :
    IsAntichain (· ≤ ·) (minimalsFinset S : Set α) := by
  intro x hx y hy hne hxy
  rw [Finset.mem_coe, mem_minimalsFinset_iff] at hx hy
  exact hne (hy.2 x hx.1 hxy)

/-- Every element of a finite poset subset `S` lies above at least one element of
`minimalsFinset S`. -/
theorem exists_mem_minimalsFinset_le [WellFoundedLT α] {S : Finset α} {x : α} (hx : x ∈ S) :
    ∃ m ∈ minimalsFinset S, m ≤ x := by
  obtain ⟨m, hmx, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S) x hx
  refine ⟨m, mem_minimalsFinset_iff.mpr ⟨hm.prop, fun y hy hym ↦ ?_⟩, hmx⟩
  exact le_antisymm hym (hm.le_of_le hy hym)

/-- `minimalsFinset S` is nonempty if and only if `S` is nonempty. -/
@[simp] theorem minimalsFinset_nonempty_iff [WellFoundedLT α] {S : Finset α} :
    (minimalsFinset S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, minimalsFinset_subset S hm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm, _⟩ := exists_mem_minimalsFinset_le hx
    exact ⟨m, hm⟩

/-- On an antichain `A`, `minimalsFinset A` returns `A` unchanged. -/
theorem minimalsFinset_eq_self_of_isAntichain {A : Finset α}
    (hA : IsAntichain (· ≤ ·) (A : Set α)) : minimalsFinset A = A := by
  ext x
  simp only [mem_minimalsFinset_iff, and_iff_left_iff_imp]
  intro hx y hy hyx
  by_contra hne
  exact hA hy hx hne hyx

end Minimals

section RedundancyLatticeDefs

/-- An element of the Williams–Beer / Luppi et al. redundancy lattice $\mathcal{A}$ on a finite
nonempty layer index type `ι`: a nonempty finite antichain of nonempty subsets of `ι`. -/
structure RedundancyLattice (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] where
  /-- The underlying finite set of nonempty layer subsets. -/
  carrier : Finset {a : Finset ι // a.Nonempty}
  /-- Every element of the redundancy lattice contains at least one source subset. -/
  nonempty' : carrier.Nonempty
  /-- Distinct source subsets in `carrier` are pairwise incomparable under inclusion. -/
  isAntichain' : IsAntichain (· ≤ ·) (carrier : Set {a : Finset ι // a.Nonempty})

namespace RedundancyLattice

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Coercion from `RedundancyLattice ι` to `Finset {a : Finset ι // a.Nonempty}`. -/
instance instCoeFinset : CoeOut (RedundancyLattice ι) (Finset {a : Finset ι // a.Nonempty}) :=
  ⟨RedundancyLattice.carrier⟩

/-- `SetLike` instance on `RedundancyLattice ι` via membership in `carrier`. -/
instance instSetLike : SetLike (RedundancyLattice ι) {a : Finset ι // a.Nonempty} where
  coe α := (α.carrier : Set {a : Finset ι // a.Nonempty})
  coe_injective α β h := by
    cases α; cases β; congr; exact Finset.coe_injective h

/-- Extensionality for `RedundancyLattice ι` via source membership. -/
@[ext] theorem ext {α β : RedundancyLattice ι} (h : ∀ a, a ∈ α ↔ a ∈ β) : α = β :=
  SetLike.ext h

/-- Membership in `α : RedundancyLattice ι` agrees with membership in `α.carrier`. -/
@[simp] lemma mem_carrier_iff {α : RedundancyLattice ι} {a : {a : Finset ι // a.Nonempty}} :
    a ∈ α.carrier ↔ a ∈ α := Iff.rfl

/-- Every element `α : RedundancyLattice ι` has nonempty carrier. -/
theorem nonempty (α : RedundancyLattice ι) : α.carrier.Nonempty := α.nonempty'

/-- Every element `α : RedundancyLattice ι` is an antichain under subset inclusion. -/
theorem isAntichain (α : RedundancyLattice ι) :
    IsAntichain (· ≤ ·) (α.carrier : Set {a : Finset ι // a.Nonempty}) := α.isAntichain'

/-- Decidable equality on `RedundancyLattice ι`. -/
instance instDecidableEq : DecidableEq (RedundancyLattice ι) :=
  fun α β ↦ decidable_of_iff (α.carrier = β.carrier)
    ⟨fun h ↦ by cases α; cases β; cases h; rfl, fun h ↦ by cases h; rfl⟩

/-- `Fintype` instance on `RedundancyLattice ι` via embedding into the subtype of nonempty
antichain `Finset`s. -/
noncomputable instance instFintype : Fintype (RedundancyLattice ι) := by
  classical
  exact Fintype.ofEquiv
    {s : Finset {a : Finset ι // a.Nonempty} //
      s.Nonempty ∧ IsAntichain (· ≤ ·) (s : Set {a : Finset ι // a.Nonempty})}
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun α ↦ ⟨α.carrier, α.nonempty', α.isAntichain'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Partial order $\alpha \preceq \beta \iff \forall b \in \beta,\, \exists a \in \alpha,\,
a \subseteq b$ on the redundancy lattice. -/
instance instPartialOrder : PartialOrder (RedundancyLattice ι) where
  le α β := ∀ b ∈ β.carrier, ∃ a ∈ α.carrier, a ≤ b
  le_refl α b hb := ⟨b, hb, le_rfl⟩
  le_trans α β γ hαβ hβγ c hc := by
    obtain ⟨b, hb, hbc⟩ := hβγ c hc
    obtain ⟨a, ha, hab⟩ := hαβ b hb
    exact ⟨a, ha, hab.trans hbc⟩
  le_antisymm α β hαβ hβα := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨b, hb, hbx⟩ := hβα x hx
      obtain ⟨a, ha, hab⟩ := hαβ b hb
      have hax : a = x := by
        by_contra hne
        exact α.isAntichain ha hx hne (hab.trans hbx)
      have hxb : x = b := le_antisymm (hax ▸ hab) hbx
      exact hxb ▸ hb
    · intro hx
      obtain ⟨a, ha, hax⟩ := hαβ x hx
      obtain ⟨b, hb, hba⟩ := hβα a ha
      have hbx : b = x := by
        by_contra hne
        exact β.isAntichain hb hx hne (hba.trans hax)
      have hxa : x = a := le_antisymm (hbx ▸ hba) hax
      exact hxa ▸ ha

/-- Characterization of the partial order `α ≤ β` on `RedundancyLattice ι`. -/
theorem le_iff {α β : RedundancyLattice ι} :
    α ≤ β ↔ ∀ b ∈ β.carrier, ∃ a ∈ α.carrier, a ≤ b := Iff.rfl

/-- Decidable `≤` on `RedundancyLattice ι`. -/
noncomputable instance instDecidableLE : DecidableLE (RedundancyLattice ι) := by
  classical
  exact fun _ _ ↦ inferInstance

/-- Decidable `<` on `RedundancyLattice ι`. -/
noncomputable instance instDecidableLT : DecidableLT (RedundancyLattice ι) := by
  classical
  exact fun _ _ ↦ inferInstance

/-- Locally finite order on `RedundancyLattice ι`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (RedundancyLattice ι) :=
  Fintype.toLocallyFiniteOrder

/-- Canonical order embedding of `RedundancyLattice ι` into the dual-antichain carrier
`(Order.Antichain {a : Finset ι // a.Nonempty}ᵒᵈ)ᵒᵈ` from
`PaperLib.Order.UpperLower.Antichain`. -/
def toOrderAntichain :
    RedundancyLattice ι ↪o (Order.Antichain {a : Finset ι // a.Nonempty}ᵒᵈ)ᵒᵈ where
  toFun α := OrderDual.toDual
    { carrier := {x | OrderDual.ofDual x ∈ α.carrier}
      isAntichain' := fun _ hx _ hy hne hxy ↦ α.isAntichain hy hx hne.symm hxy }
  inj' α β h := by
    apply ext
    intro a
    have h1 := congrArg (fun z ↦ OrderDual.toDual a ∈ OrderDual.ofDual z) h
    exact iff_of_eq h1
  map_rel_iff' {α β} := by
    constructor
    · intro h b hb
      obtain ⟨a, ha, hab⟩ := h (OrderDual.toDual b) hb
      exact ⟨OrderDual.ofDual a, ha, hab⟩
    · intro h b hb
      obtain ⟨a, ha, hab⟩ := h (OrderDual.ofDual b) hb
      exact ⟨OrderDual.toDual a, ha, hab⟩

/-- Singleton antichain `{a}` in `RedundancyLattice ι`. -/
def singleton (a : {a : Finset ι // a.Nonempty}) : RedundancyLattice ι where
  carrier := {a}
  nonempty' := Finset.singleton_nonempty a
  isAntichain' := by
    rw [Finset.coe_singleton]
    exact IsAntichain.singleton

/-- Carrier of `RedundancyLattice.singleton a` is `{a}`. -/
@[simp] lemma carrier_singleton (a : {a : Finset ι // a.Nonempty}) :
    (singleton a).carrier = {a} := rfl

/-- Least element $\bot = \{\{i\} \mid i \in \iota\}$ of `RedundancyLattice ι`. -/
instance instOrderBot : OrderBot (RedundancyLattice ι) where
  bot :=
    { carrier := Finset.univ.image fun i : ι ↦ ⟨{i}, Finset.singleton_nonempty i⟩
      nonempty' := Finset.univ_nonempty.image _
      isAntichain' := by
        intro x hx y hy hne hxy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
        have hij : ({i} : Finset ι) ⊆ {j} := hxy
        have heq : i = j := Finset.singleton_subset_singleton.mp hij
        exact hne (by subst heq; rfl) }
  bot_le α b _ := by
    obtain ⟨i, hi⟩ := b.2
    refine ⟨⟨{i}, Finset.singleton_nonempty i⟩, ?_, Finset.singleton_subset_iff.mpr hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Greatest element $\top = \{\iota\}$ of `RedundancyLattice ι`. -/
instance instOrderTop : OrderTop (RedundancyLattice ι) where
  top := singleton ⟨Finset.univ, Finset.univ_nonempty⟩
  le_top α b hb := by
    rw [carrier_singleton, Finset.mem_singleton] at hb
    subst hb
    obtain ⟨a, ha⟩ := α.nonempty
    exact ⟨a, ha, Finset.subset_univ _⟩

/-- `RedundancyLattice ι` is a bounded order. -/
instance instBoundedOrder : BoundedOrder (RedundancyLattice ι) where

/-- Inhabited instance on `RedundancyLattice ι` via `⊥`. -/
instance instInhabited : Inhabited (RedundancyLattice ι) := ⟨⊥⟩

/-- Characterization of `⊥.carrier`: it consists of all singleton subsets `{i}` for `i : ι`. -/
@[simp] lemma carrier_bot :
    (⊥ : RedundancyLattice ι).carrier =
      Finset.univ.image (fun i : ι ↦ ⟨{i}, Finset.singleton_nonempty i⟩) := rfl

/-- Characterization of `⊤.carrier`: it is the singleton `{Finset.univ}`. -/
@[simp] lemma carrier_top :
    (⊤ : RedundancyLattice ι).carrier = {⟨Finset.univ, Finset.univ_nonempty⟩} := rfl

/-- Binary meet $\alpha \wedge \beta = \underline{\alpha \cup \beta}$ in `RedundancyLattice ι`,
given by the inclusion-minimal elements of $\alpha \cup \beta$. -/
noncomputable instance instMin : Min (RedundancyLattice ι) where
  min α β := by
    classical
    exact
      { carrier := minimalsFinset (α.carrier ∪ β.carrier)
        nonempty' := minimalsFinset_nonempty_iff.mpr (α.nonempty.inl)
        isAntichain' := minimalsFinset_isAntichain _ }

/-- The carrier of the lattice meet `α ⊓ β` is the set of inclusion-minimal elements of
`α.carrier ∪ β.carrier`. -/
theorem inf_eq_minimalsFinset_union (α β : RedundancyLattice ι)
    [DecidableLE {a : Finset ι // a.Nonempty}] :
    (α ⊓ β).carrier = minimalsFinset (α.carrier ∪ β.carrier) := by
  ext x
  simp [Min.min, minimalsFinset_def]

/-- Binary join $\alpha \vee \beta = \underline{\{a \cup b \mid a \in \alpha,\, b \in \beta\}}$ in
`RedundancyLattice ι`. -/
noncomputable instance instMax : Max (RedundancyLattice ι) where
  max α β := by
    classical
    exact
      { carrier := minimalsFinset
          ((α.carrier ×ˢ β.carrier).image fun p ↦ ⟨p.1.1 ∪ p.2.1, p.1.2.inl⟩)
        nonempty' := by
          rw [minimalsFinset_nonempty_iff]
          exact (α.nonempty.product β.nonempty).image _
        isAntichain' := minimalsFinset_isAntichain _ }

/-- `RedundancyLattice ι` is a lattice under downward-subset domination. -/
noncomputable instance instLattice : Lattice (RedundancyLattice ι) where
  sup := Max.max
  inf := Min.min
  inf_le_left α β a ha := by
    classical
    obtain ⟨m, hm, hma⟩ := exists_mem_minimalsFinset_le (Finset.mem_union_left _ ha)
    exact ⟨m, hm, hma⟩
  inf_le_right α β b hb := by
    classical
    obtain ⟨m, hm, hmb⟩ := exists_mem_minimalsFinset_le (Finset.mem_union_right _ hb)
    exact ⟨m, hm, hmb⟩
  le_inf γ α β hγα hγβ m hm := by
    classical
    have hm_union : m ∈ α.carrier ∪ β.carrier := minimalsFinset_subset _ hm
    rcases Finset.mem_union.mp hm_union with hmα | hmβ
    · exact hγα m hmα
    · exact hγβ m hmβ
  le_sup_left α β m hm := by
    classical
    have hm_img := minimalsFinset_subset _ hm
    rcases Finset.mem_image.mp hm_img with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    exact ⟨a, hab.1, Finset.subset_union_left⟩
  le_sup_right α β m hm := by
    classical
    have hm_img := minimalsFinset_subset _ hm
    rcases Finset.mem_image.mp hm_img with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    exact ⟨b, hab.2, Finset.subset_union_right⟩
  sup_le α β γ hαγ hβγ c hc := by
    classical
    obtain ⟨a, ha, hac⟩ := hαγ c hc
    obtain ⟨b, hb, hbc⟩ := hβγ c hc
    have hab_img : (⟨a.1 ∪ b.1, a.2.inl⟩ : {s : Finset ι // s.Nonempty}) ∈
        (α.carrier ×ˢ β.carrier).image fun p ↦ ⟨p.1.1 ∪ p.2.1, p.1.2.inl⟩ :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    obtain ⟨m, hm, hm_le⟩ := exists_mem_minimalsFinset_le hab_img
    exact ⟨m, hm, hm_le.trans (Finset.union_subset hac hbc)⟩

/-- `RedundancyLattice ι` is a distributive lattice. -/
noncomputable instance instDistribLattice : DistribLattice (RedundancyLattice ι) where
  le_sup_inf x y z := by
    classical
    intro w hw
    have hw_img := minimalsFinset_subset _ hw
    rcases Finset.mem_image.mp hw_img with ⟨⟨a, m⟩, ham, rfl⟩
    rw [Finset.mem_product] at ham
    have hm_union : m ∈ y.carrier ∪ z.carrier := minimalsFinset_subset _ ham.2
    rcases Finset.mem_union.mp hm_union with hmy | hmz
    · have hxy_img : (⟨a.1 ∪ m.1, a.2.inl⟩ : {s : Finset ι // s.Nonempty}) ∈
          (x.carrier ×ˢ y.carrier).image fun p ↦ ⟨p.1.1 ∪ p.2.1, p.1.2.inl⟩ :=
        Finset.mem_image.mpr ⟨(a, m), Finset.mem_product.mpr ⟨ham.1, hmy⟩, rfl⟩
      obtain ⟨u, hu, hu_le⟩ := exists_mem_minimalsFinset_le hxy_img
      obtain ⟨v, hv, hv_le⟩ := exists_mem_minimalsFinset_le (Finset.mem_union_left _ hu)
      exact ⟨v, hv, hv_le.trans hu_le⟩
    · have hxz_img : (⟨a.1 ∪ m.1, a.2.inl⟩ : {s : Finset ι // s.Nonempty}) ∈
          (x.carrier ×ˢ z.carrier).image fun p ↦ ⟨p.1.1 ∪ p.2.1, p.1.2.inl⟩ :=
        Finset.mem_image.mpr ⟨(a, m), Finset.mem_product.mpr ⟨ham.1, hmz⟩, rfl⟩
      obtain ⟨u, hu, hu_le⟩ := exists_mem_minimalsFinset_le hxz_img
      obtain ⟨v, hv, hv_le⟩ := exists_mem_minimalsFinset_le (Finset.mem_union_right _ hu)
      exact ⟨v, hv, hv_le.trans hu_le⟩

/-- Finite meet $\bigwedge \mathcal{B}$ of a nonempty finite subset $\mathcal{B}$ of the
redundancy lattice. -/
noncomputable def finsetInf (B : Finset (RedundancyLattice ι)) (hB : B.Nonempty) :
    RedundancyLattice ι :=
  B.inf' hB id

/-- Definitional unfolding of `finsetInf`. -/
lemma finsetInf_def (B : Finset (RedundancyLattice ι)) (hB : B.Nonempty) :
    finsetInf B hB = B.inf' hB id := rfl

/-- Universal lower bound property of `finsetInf`. -/
theorem le_finsetInf_iff {γ : RedundancyLattice ι} {B : Finset (RedundancyLattice ι)}
    (hB : B.Nonempty) : γ ≤ finsetInf B hB ↔ ∀ β ∈ B, γ ≤ β :=
  Finset.le_inf'_iff (f := id) hB

/-- `finsetInf B hB` is bounded above by every `β ∈ B`. -/
theorem finsetInf_le {B : Finset (RedundancyLattice ι)} (hB : B.Nonempty)
    {β : RedundancyLattice ι} (hβ : β ∈ B) : finsetInf B hB ≤ β :=
  Finset.inf'_le id hβ

/-- The carrier of the finite meet $\bigwedge \mathcal{B}$ equals the inclusion-minimal elements of
$\bigcup_{\beta \in \mathcal{B}} \beta$. -/
theorem carrier_finsetInf (B : Finset (RedundancyLattice ι)) (hB : B.Nonempty)
    [DecidableLE {a : Finset ι // a.Nonempty}] :
    (finsetInf B hB).carrier = minimalsFinset (B.biUnion fun β ↦ β.carrier) := by
  let M : RedundancyLattice ι :=
    { carrier := minimalsFinset (B.biUnion fun β ↦ β.carrier)
      nonempty' := by
        rw [minimalsFinset_nonempty_iff]
        obtain ⟨β, hβ⟩ := hB
        obtain ⟨b, hb⟩ := β.nonempty
        exact ⟨b, Finset.mem_biUnion.mpr ⟨β, hβ, hb⟩⟩
      isAntichain' := minimalsFinset_isAntichain _ }
  suffices h_eq : finsetInf B hB = M from congrArg RedundancyLattice.carrier h_eq
  apply le_antisymm
  · intro m hm
    have hm_bi : m ∈ B.biUnion fun β ↦ β.carrier := minimalsFinset_subset _ hm
    rcases Finset.mem_biUnion.mp hm_bi with ⟨β, hβ, hmβ⟩
    exact finsetInf_le hB hβ m hmβ
  · rw [le_finsetInf_iff hB]
    intro β hβ b hb
    have hb_bi : b ∈ B.biUnion fun β' ↦ β'.carrier := Finset.mem_biUnion.mpr ⟨β, hβ, hb⟩
    obtain ⟨m, hm, hmb⟩ := exists_mem_minimalsFinset_le hb_bi
    exact ⟨m, hm, hmb⟩

/-- The finite set $\alpha^- = \{\beta \in \mathcal{A} \mid \beta \lessdot \alpha\}$ of lower
covers of $\alpha$ in the redundancy lattice. -/
noncomputable def lowerCovers (α : RedundancyLattice ι) : Finset (RedundancyLattice ι) := by
  classical
  exact Finset.univ.filter fun β ↦ β ⋖ α

/-- Definitional unfolding of `lowerCovers`. -/
lemma lowerCovers_def (α : RedundancyLattice ι) [DecidablePred (· ⋖ α)] :
    lowerCovers α = Finset.univ.filter fun β ↦ β ⋖ α := by
  ext β
  simp [lowerCovers]

/-- Membership criterion for `lowerCovers α`. -/
@[simp] theorem mem_lowerCovers_iff {α β : RedundancyLattice ι} :
    β ∈ lowerCovers α ↔ β ⋖ α := by
  classical
  simp [lowerCovers]

/-- **Crosscut / lower-cover existence**: for every strict inequality $\gamma \prec \alpha$ in the
finite redundancy lattice, there exists a lower cover $\beta \in \alpha^-$ such that
$\gamma \preceq \beta$. -/
theorem exists_mem_lowerCovers_ge {γ α : RedundancyLattice ι} (h : γ < α) :
    ∃ β ∈ lowerCovers α, γ ≤ β := by
  suffices ∀ n : ℕ, ∀ γ : RedundancyLattice ι, (Finset.Icc γ α).card = n → γ < α →
      ∃ β ∈ lowerCovers α, γ ≤ β from this _ γ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hn hγα
    by_cases hcov : γ ⋖ α
    · exact ⟨γ, mem_lowerCovers_iff.mpr hcov, le_rfl⟩
    · have hnot : ¬∀ x, γ < x → ¬x < α := fun hall ↦ hcov ⟨hγα, hall⟩
      push Not at hnot
      obtain ⟨x, hγx, hxα⟩ := hnot
      have hss : Finset.Icc x α ⊂ Finset.Icc γ α :=
        Finset.Icc_ssubset_Icc_left hγα.le hγx le_rfl
      obtain ⟨β, hβ, hxβ⟩ := ih _ (hn ▸ Finset.card_lt_card hss) x rfl hxα
      exact ⟨β, hβ, hγx.le.trans hxβ⟩

/-- An element $\alpha \in \mathcal{A}$ has a nonempty set of lower covers $\alpha^-$ if and only
if $\alpha \neq \bot$. -/
theorem lowerCovers_nonempty_iff {α : RedundancyLattice ι} :
    (lowerCovers α).Nonempty ↔ α ≠ ⊥ := by
  constructor
  · rintro ⟨β, hβ⟩ rfl
    exact not_covBy_bot (mem_lowerCovers_iff.mp hβ)
  · intro hne
    obtain ⟨β, hβ, _⟩ := exists_mem_lowerCovers_ge (bot_lt_iff_ne_bot.mpr hne)
    exact ⟨β, hβ⟩

end RedundancyLattice

end RedundancyLatticeDefs

section CombinatorialIdentities

private lemma sum_powerset_neg_one_pow_eq_zero {β : Type*} :
    ∀ {S : Finset β}, S.Nonempty → ∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hS
    exact False.elim (Finset.not_nonempty_empty hS)
  | @insert x₀ S' hx₀ ih =>
    intro _
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rcases S'.eq_empty_or_nonempty with rfl | hS'
        · simp
        · have h0 := ih hS'
          have h_neg : ∑ B ∈ S'.powerset, (-1 : ℝ) ^ (insert x₀ B).card =
              -(∑ B ∈ S'.powerset, (-1 : ℝ) ^ B.card) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun B hB ↦ ?_
            have hxB : x₀ ∉ B := fun h ↦ hx₀ (Finset.mem_powerset.mp hB h)
            simp [Finset.card_insert_of_notMem hxB, pow_succ]
          linarith
      · intro A hA B hB hab
        have hxA : x₀ ∉ A := fun h ↦ hx₀ (Finset.mem_powerset.mp hA h)
        have hxB : x₀ ∉ B := fun h ↦ hx₀ (Finset.mem_powerset.mp hB h)
        have h_er := congrArg (fun T ↦ T.erase x₀) hab
        simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h_er
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      rcases Finset.mem_image.mp hB2 with ⟨A, _, rfl⟩
      exact hx₀ (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self x₀ A))

/-- **Alternating nonempty-subset identity**: for any nonempty finite set `S`,
$\sum_{\varnothing \neq \mathcal{B} \subseteq S} (-1)^{|\mathcal{B}| - 1} = 1$. -/
theorem sum_powerset_nonempty_neg_one_pow {β : Type*} {S : Finset β}
    (hS : S.Nonempty) :
    ∑ B ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (B.card - 1) = 1 := by
  classical
  have h_all : ∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card = 0 :=
    sum_powerset_neg_one_pow_eq_zero hS
  have h_split : ∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card =
      1 + ∑ B ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ B.card := by
    have h_part := Finset.sum_filter_add_sum_filter_not S.powerset Finset.Nonempty
      (fun B ↦ (-1 : ℝ) ^ B.card)
    have h_empty : S.powerset.filter (fun B ↦ ¬B.Nonempty) = {∅} := by
      ext B
      constructor
      · intro hB
        simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hB
        exact Finset.mem_singleton.mpr hB.2
      · intro hB
        rw [Finset.mem_singleton] at hB
        subst hB
        simp
    rw [h_empty, Finset.sum_singleton, add_comm] at h_part
    simpa using h_part.symm
  have h_nonempty_neg : ∑ B ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ B.card = -1 := by
    linarith
  have h_shift : ∑ B ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (B.card - 1) =
      -(∑ B ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ B.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hc : 1 ≤ B.card := Finset.one_le_card.mpr (Finset.mem_filter.mp hB).2
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hc)
    simp [hk, pow_succ]
  linarith

/-- **Maximum-minimums identity** (Williams & Beer 2010): for any nonempty finite set `S` and
function $g : \beta \to \mathbb{R}$,
$\sum_{\varnothing \neq \mathcal{B} \subseteq S} (-1)^{|\mathcal{B}| - 1}
  \min_{\beta \in \mathcal{B}} g(\beta) = \max_{\beta \in S} g(\beta)$. -/
theorem sum_powerset_nonempty_neg_one_pow_mul_inf' {β : Type*} :
    ∀ {S : Finset β} (hS : S.Nonempty) (g : β → ℝ),
      ∑ B ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (B.card - 1) * (if hB : B.Nonempty then B.inf' hB g else 0) = S.sup' hS g := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hS
    exact False.elim (Finset.not_nonempty_empty hS)
  | @insert x₀ S' hx₀ ih =>
    intro _ g
    rcases S'.eq_empty_or_nonempty with rfl | hS'
    · have h_pow : ({x₀} : Finset β).powerset.filter Finset.Nonempty = {{x₀}} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact False.elim (Finset.not_nonempty_empty hne)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.singleton_nonempty x₀⟩
      change ∑ B ∈ ({x₀} : Finset β).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (B.card - 1) * (if hB : B.Nonempty then B.inf' hB g else 0) =
        ({x₀} : Finset β).sup' (Finset.singleton_nonempty x₀) g
      rw [h_pow, Finset.sum_singleton]
      simp
    · let F (T : Finset β) : ℝ :=
        ∑ B ∈ T.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (B.card - 1) * (if hB : B.Nonempty then B.inf' hB g else 0)
      have h_ih : F S' = S'.sup' hS' g := ih hS' g
      have h_split :
          F (insert x₀ S') =
            F S' + g x₀ +
              ∑ B ∈ S'.powerset.filter Finset.Nonempty,
                (-1 : ℝ) ^ B.card * (if hB : B.Nonempty then min (g x₀) (B.inf' hB g) else 0) := by
        dsimp only [F]
        have h_part := Finset.sum_filter_add_sum_filter_not
          ((insert x₀ S').powerset.filter Finset.Nonempty) (fun B ↦ x₀ ∈ B)
          (fun B ↦ (-1 : ℝ) ^ (B.card - 1) * (if hB : B.Nonempty then B.inf' hB g else 0))
        have h_not_mem :
            ((insert x₀ S').powerset.filter Finset.Nonempty).filter (fun B ↦ x₀ ∉ B) =
              S'.powerset.filter Finset.Nonempty := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hsub, hne⟩, hxB⟩
            exact ⟨(Finset.subset_insert_iff_of_notMem hxB).mp hsub, hne⟩
          · rintro ⟨hsub, hne⟩
            have hxB : x₀ ∉ B := fun h ↦ hx₀ (hsub h)
            exact ⟨⟨hsub.trans (Finset.subset_insert _ _), hne⟩, hxB⟩
        have h_mem :
            ((insert x₀ S').powerset.filter Finset.Nonempty).filter (fun B ↦ x₀ ∈ B) =
              S'.powerset.image (insert x₀) := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
          constructor
          · rintro ⟨⟨hsub, _⟩, hxB⟩
            refine ⟨B.erase x₀, ?_, Finset.insert_erase hxB⟩
            intro y hy
            have hyB : y ∈ B := Finset.mem_of_mem_erase hy
            have hy_ne : y ≠ x₀ := Finset.ne_of_mem_erase hy
            exact (Finset.mem_insert.mp (hsub hyB)).resolve_left hy_ne
          · rintro ⟨B', hsub, rfl⟩
            exact ⟨⟨Finset.insert_subset_insert x₀ hsub, Finset.insert_nonempty x₀ B'⟩,
              Finset.mem_insert_self x₀ B'⟩
        rw [h_not_mem, h_mem, Finset.sum_image (by
          intro A hA B hB hab
          have hxA : x₀ ∉ A := fun h ↦ hx₀ (Finset.mem_powerset.mp hA h)
          have hxB : x₀ ∉ B := fun h ↦ hx₀ (Finset.mem_powerset.mp hB h)
          have h_er := congrArg (fun T ↦ T.erase x₀) hab
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h_er)] at h_part
        have h_pow_split :
            ∑ B ∈ S'.powerset,
              (-1 : ℝ) ^ ((insert x₀ B).card - 1) *
                (if hB : (insert x₀ B).Nonempty then (insert x₀ B).inf' hB g else 0) =
            g x₀ +
              ∑ B ∈ S'.powerset.filter Finset.Nonempty,
                (-1 : ℝ) ^ B.card * (if hB : B.Nonempty then min (g x₀) (B.inf' hB g) else 0) := by
          have h_p2 := Finset.sum_filter_add_sum_filter_not S'.powerset Finset.Nonempty
            (fun B ↦ (-1 : ℝ) ^ ((insert x₀ B).card - 1) *
              (if hB : (insert x₀ B).Nonempty then (insert x₀ B).inf' hB g else 0))
          have h_p2_empty : S'.powerset.filter (fun B ↦ ¬B.Nonempty) = {∅} := by
            ext B
            constructor
            · intro hB
              simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hB
              exact Finset.mem_singleton.mpr hB.2
            · intro hB
              rw [Finset.mem_singleton] at hB
              subst hB
              simp
          rw [h_p2_empty, Finset.sum_singleton, add_comm] at h_p2
          rw [← h_p2]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun B hB ↦ ?_
            obtain ⟨hsub, hne⟩ := Finset.mem_filter.mp hB
            have hxB : x₀ ∉ B := fun h ↦ hx₀ (Finset.mem_powerset.mp hsub h)
            simp [Finset.card_insert_of_notMem hxB, hne, Finset.inf'_insert]
        rw [h_pow_split] at h_part
        linarith
      have h_ih_min :
          ∑ B ∈ S'.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ B.card * (if hB : B.Nonempty then min (g x₀) (B.inf' hB g) else 0) =
          -(min (g x₀) (S'.sup' hS' g)) := by
        have h_ih2 := ih hS' (fun β ↦ min (g x₀) (g β))
        have h_min_inf : ∀ B ∈ S'.powerset.filter Finset.Nonempty,
            (if hB : B.Nonempty then B.inf' hB (fun β ↦ min (g x₀) (g β)) else 0) =
              (if hB : B.Nonempty then min (g x₀) (B.inf' hB g) else 0) := by
          intro B hB
          obtain ⟨_, hne⟩ := Finset.mem_filter.mp hB
          simp only [hne, ↓reduceDIte]
          apply le_antisymm
          · refine le_min ?_ ?_
            · obtain ⟨b, hb⟩ := hne
              exact (Finset.inf'_le (fun β ↦ min (g x₀) (g β)) hb).trans (min_le_left _ _)
            · rw [Finset.le_inf'_iff hne]
              intro b hb
              exact (Finset.inf'_le (fun β ↦ min (g x₀) (g β)) hb).trans (min_le_right _ _)
          · rw [Finset.le_inf'_iff hne]
            intro b hb
            exact le_min (min_le_left _ _) ((min_le_right _ _).trans (Finset.inf'_le g hb))
        have h_neg :
            ∑ B ∈ S'.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ B.card * (if hB : B.Nonempty then min (g x₀) (B.inf' hB g) else 0) =
            -(∑ B ∈ S'.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (B.card - 1) *
                (if hB : B.Nonempty then B.inf' hB (fun β ↦ min (g x₀) (g β)) else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [h_min_inf B hB]
          obtain ⟨_, hne⟩ := Finset.mem_filter.mp hB
          have hc : 1 ≤ B.card := Finset.one_le_card.mpr hne
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hc)
          simp [hne, hk, pow_succ]
        have h_min_sup : S'.sup' hS' (fun β ↦ min (g x₀) (g β)) = min (g x₀) (S'.sup' hS' g) := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff hS']
            intro b hb
            exact le_min (min_le_left _ _) ((min_le_right _ _).trans (Finset.le_sup' g hb))
          · obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_sup' hS' g
            rw [hgb]
            exact Finset.le_sup' (f := fun β ↦ min (g x₀) (g β)) hb
        rw [h_neg, h_ih2, h_min_sup]
      have h_sup_insert : (insert x₀ S').sup' (Finset.insert_nonempty x₀ S') g =
          max (g x₀) (S'.sup' hS' g) :=
        Finset.sup'_insert hS' g
      have h_max_min : S'.sup' hS' g + g x₀ - min (g x₀) (S'.sup' hS' g) =
          max (g x₀) (S'.sup' hS' g) := by
        rcases le_total (g x₀) (S'.sup' hS' g) with h | h
        · rw [min_eq_left h, max_eq_right h]; ring
        · rw [min_eq_right h, max_eq_left h]; ring
      change F (insert x₀ S') = (insert x₀ S').sup' (Finset.insert_nonempty x₀ S') g
      linarith

end CombinatorialIdentities

end Papers.arxiv_2306_01645
