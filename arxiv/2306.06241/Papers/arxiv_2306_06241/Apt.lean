module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Almost
   paratopological groups", arXiv:2306.06241, https://arxiv.org/abs/2306.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2306_06241.Rsa

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.WithTopology

/-!
# Almost Paratopological Groups

This module formalizes the first half of Section 4 (`apt.tex`) of Evgenii Reznichenko, *Almost
paratopological groups* (`arXiv:2306.06241`):

- Definition of almost paratopological groups (`IsAlmostParatopologicalGroup`);
- Theorem `\ref{t:apt:1}`: stability under subgroups, arbitrary products, paratopological groups,
  Hausdorff quasitopological groups, and continuous bijective homomorphisms onto $T_1$ almost
  paratopological groups;
- Example `\ref{e:apt:1}`: the integers with the cofinite topology form a compact $T_1$
  quasitopological group that is not almost paratopological;
- Propositions `\ref{p:apt:1}` and `\ref{p:apt:2}`: closure formulas
  $\overline{M} = \bigcap_{U \in \mathcal{N}(1)} M U^{-1}
  = \bigcap_{U \in \mathcal{N}(1)} U^{-1} M$,
  the radical $E_G = \bigcap_{U \in \mathcal{N}(1)} \overline{U^{-1}}$, and the closure of the
  antidiagonal $S_G = \{(x, y) \in G \times G \mid x y = 1\}$.

## Main declarations

- `IsAlmostParatopologicalGroup`, `isAlmostParatopologicalGroup_iff`:
  almost paratopological groups.
- `IsAlmostParatopologicalGroup.subgroup`, `IsAlmostParatopologicalGroup.pi`,
  `IsAlmostParatopologicalGroup.of_continuousMul`,
  `IsAlmostParatopologicalGroup.of_t2Space_continuousInv`,
  `IsAlmostParatopologicalGroup.of_bijective_monoidHom`: Theorem `\ref{t:apt:1}`.
- `CofiniteIntGroup`, `cofiniteIntGroup_compact_t1_quasitopological_not_almostParatopological`:
  Example `\ref{e:apt:1}`.
- `closure_eq_iInter_mul_inv_nhds`, `closure_eq_iInter_inv_mul_nhds`: Proposition `\ref{p:apt:1}`.
- `antidiagonalGroupSet`, `almostParatopologicalRadical`, `almostParatopologicalRadical_eq_iInter`,
  `isAlmostParatopologicalGroup_iff_radical_eq`, `closure_antidiagonalGroupSet`,
  `isAlmostParatopologicalGroup_and_t1Space_tfae`: Proposition `\ref{p:apt:2}`.

## Source correspondence

- `apt.tex`:
  - Lines 1--4: `IsAlmostParatopologicalGroup`, `isAlmostParatopologicalGroup_iff`.
  - Lines 6--20 (`\label{t:apt:1}`): `IsAlmostParatopologicalGroup.subgroup`, `.pi`,
    `.of_continuousMul`, `.of_t2Space_continuousInv`, `.of_bijective_monoidHom`.
  - Lines 33--35 (`\label{e:apt:1}`): `CofiniteIntGroup`,
    `cofiniteIntGroup_compact_t1_quasitopological_not_almostParatopological`.
  - Lines 38--43 (`\label{p:apt:1}`): `closure_eq_iInter_mul_inv_nhds`,
    `closure_eq_iInter_inv_mul_nhds`.
  - Lines 50--81 (`\label{p:apt:2}`): `antidiagonalGroupSet`, `almostParatopologicalRadical`,
    `almostParatopologicalRadical_eq_iInter`, `isAlmostParatopologicalGroup_iff_radical_eq`,
    `closure_antidiagonalGroupSet`, `isAlmostParatopologicalGroup_and_t1Space_tfae`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2306_06241

/-! ### Definition of almost paratopological groups and Theorem `\ref{t:apt:1}` -/

/-- A semitopological group $G$ is *almost paratopological* if for every $g \in G$ with
$1 \notin \overline{\{g\}}$, there exists an open neighborhood $U$ of $1$ such that
$g \notin U \cdot U$. -/
@[expose]
def IsAlmostParatopologicalGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, (1 : G) ∉ closure ({g} : Set G) →
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ g ∉ U * U

/-- Unfolding equivalence for `IsAlmostParatopologicalGroup`. -/
@[simp, grind =]
theorem isAlmostParatopologicalGroup_iff {G : Type*} [Group G] [TopologicalSpace G] :
    IsAlmostParatopologicalGroup G ↔
      ∀ g : G, (1 : G) ∉ closure ({g} : Set G) →
        ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ g ∉ U * U :=
  Iff.rfl

/-- **Theorem `\ref{t:apt:1}` (1)**: every subgroup of an almost paratopological group is almost
paratopological. -/
theorem IsAlmostParatopologicalGroup.subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsAlmostParatopologicalGroup G) (H : Subgroup G) :
    IsAlmostParatopologicalGroup H := by
  intro h hh
  have hhG : (1 : G) ∉ closure ({(h : G)} : Set G) := by
    intro h1G
    apply hh
    rw [mem_closure_iff] at h1G ⊢
    intro V hVo h1V
    rw [isOpen_induced_iff] at hVo
    obtain ⟨U, hUo, rfl⟩ := hVo
    obtain ⟨z, hzU, rfl⟩ := h1G U hUo h1V
    exact ⟨h, hzU, rfl⟩
  obtain ⟨U, hUo, h1U, hnotUU⟩ := hG h hhG
  refine ⟨((↑) : H → G) ⁻¹' U, hUo.preimage continuous_subtype_val, h1U, ?_⟩
  rintro ⟨a, ha, b, hb, hab⟩
  apply hnotUU
  refine ⟨(a : G), ha, (b : G), hb, ?_⟩
  exact congrArg Subtype.val hab

/-- **Theorem `\ref{t:apt:1}` (2)**: an arbitrary product of almost paratopological groups is
almost paratopological. -/
theorem IsAlmostParatopologicalGroup.pi {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hG : ∀ i, IsAlmostParatopologicalGroup (G i)) :
    IsAlmostParatopologicalGroup (∀ i, G i) := by
  intro g hg
  have hex : ∃ i : ι, (1 : G i) ∉ closure ({g i} : Set (G i)) := by
    by_contra hall
    push Not at hall
    apply hg
    have hset : ({g} : Set (∀ i, G i)) = Set.univ.pi fun i ↦ ({g i} : Set (G i)) := by
      ext x
      simp [funext_iff]
    rw [hset, closure_pi_set]
    intro i _
    exact hall i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨Ui, hUio, h1Ui, hnotUi⟩ := hG i (g i) hi
  refine ⟨(fun x : ∀ j, G j ↦ x i) ⁻¹' Ui, hUio.preimage (continuous_apply i), h1Ui, ?_⟩
  rintro ⟨a, ha, b, hb, hab⟩
  apply hnotUi
  refine ⟨a i, ha, b i, hb, ?_⟩
  exact congrFun hab i

/-- **Theorem `\ref{t:apt:1}` (3)**: every paratopological group is almost paratopological. -/
theorem IsAlmostParatopologicalGroup.of_continuousMul {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] : IsAlmostParatopologicalGroup G := by
  intro g hg
  let W : Set G := (closure ({g} : Set G))ᶜ
  have hWo : IsOpen W := isClosed_closure.isOpen_compl
  have h1W : (1 : G) ∈ W := hg
  have hpre : IsOpen ((fun p : G × G ↦ p.1 * p.2) ⁻¹' W) := hWo.preimage continuous_mul
  rw [isOpen_prod_iff] at hpre
  obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, h1U₂, hsub⟩ := hpre 1 1 (by simpa using h1W)
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨h1U₁, h1U₂⟩, ?_⟩
  rintro ⟨a, ha, b, hb, hab⟩
  have hmem : (a, b) ∈ (fun p : G × G ↦ p.1 * p.2) ⁻¹' W := hsub ⟨ha.1, hb.2⟩
  change a * b ∈ W at hmem
  change a * b = g at hab
  rw [hab] at hmem
  exact hmem (subset_closure (Set.mem_singleton g))

/-- **Theorem `\ref{t:apt:1}` (4)**: every Hausdorff quasitopological group is almost
paratopological. -/
theorem IsAlmostParatopologicalGroup.of_t2Space_continuousInv {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [ContinuousInv G] [T2Space G] :
    IsAlmostParatopologicalGroup G := by
  intro g hg
  have hg1 : g ≠ 1 := fun h ↦ hg (by rw [h]; exact subset_closure (Set.mem_singleton (1 : G)))
  obtain ⟨V₁, V₂, hV₁o, hV₂o, hgV₁, h1V₂, hdisj⟩ := t2_separation hg1
  let W₁ : Set G := (fun x : G ↦ g * x) ⁻¹' V₁
  have hW₁o : IsOpen W₁ := hV₁o.preimage (continuous_const_mul g)
  have h1W₁ : (1 : G) ∈ W₁ := by simpa [W₁] using hgV₁
  let V : Set G := V₂ ∩ W₁
  have hVo : IsOpen V := hV₂o.inter hW₁o
  have h1V : (1 : G) ∈ V := ⟨h1V₂, h1W₁⟩
  let U : Set G := V ∩ V⁻¹
  have hUo : IsOpen U := hVo.inter (continuous_inv.isOpen_preimage V hVo)
  have h1U : (1 : G) ∈ U := ⟨h1V, by simpa using h1V⟩
  refine ⟨U, hUo, h1U, ?_⟩
  rintro ⟨a, ha, b, hb, hab⟩
  have hbinv : b⁻¹ ∈ V := by simpa using hb.2
  have hgb : g * b⁻¹ = a := by
    rw [← hab]
    group
  have hgbV₁ : g * b⁻¹ ∈ V₁ := hbinv.2
  rw [hgb] at hgbV₁
  exact Set.disjoint_left.1 hdisj hgbV₁ ha.1.1

/-- **Theorem `\ref{t:apt:1}` (5)**: if there exists a continuous bijective group homomorphism
from a group with topology $G$ onto a $T_1$ almost paratopological group $H$, then $G$ is almost
paratopological. -/
theorem IsAlmostParatopologicalGroup.of_bijective_monoidHom {G H : Type*} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H] [T1Space H]
    (hH : IsAlmostParatopologicalGroup H) {φ : G →* H}
    (hcont : Continuous φ) (hbij : Function.Bijective φ) :
    IsAlmostParatopologicalGroup G := by
  intro g hg
  have hg1 : g ≠ 1 := fun h ↦ hg (by rw [h]; exact subset_closure (Set.mem_singleton (1 : G)))
  have hφg1 : φ g ≠ 1 := by
    intro h
    apply hg1
    apply hbij.1
    simpa using h
  have h1not : (1 : H) ∉ closure ({φ g} : Set H) := by
    rw [closure_singleton, Set.mem_singleton_iff]
    exact hφg1.symm
  obtain ⟨V, hVo, h1V, hnotVV⟩ := hH (φ g) h1not
  refine ⟨φ ⁻¹' V, hVo.preimage hcont, by simpa using h1V, ?_⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  apply hnotVV
  refine ⟨φ a, ha, φ b, hb, ?_⟩
  simp [map_mul]

/-! ### Example `\ref{e:apt:1}`: integers with the cofinite topology -/

/-- The additive group of integers equipped with the cofinite topology, wrapped in `Multiplicative`
so group operations use standard multiplicative notation. -/
abbrev CofiniteIntGroup := WithTopology (Multiplicative ℤ) TopologicalSpace.cofinite

/-- Group instance on `CofiniteIntGroup` transported along `WithTopology.equiv`. -/
scoped instance instGroupCofiniteIntGroup : Group CofiniteIntGroup :=
  (WithTopology.equiv (X := Multiplicative ℤ) (t := TopologicalSpace.cofinite)).group

private lemma isOpen_cofiniteInt_iff (U : Set CofiniteIntGroup) :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite :=
  CofiniteTopology.isOpen_iff'

private def cofiniteIntMulEquiv : CofiniteIntGroup ≃* Multiplicative ℤ :=
  (WithTopology.equiv (X := Multiplicative ℤ) (t := TopologicalSpace.cofinite)).mulEquiv

private lemma cofiniteInt_mul_left_continuous (a : CofiniteIntGroup) :
    Continuous (fun x : CofiniteIntGroup ↦ a * x) := by
  rw [continuous_def]
  intro U hUo
  rw [isOpen_cofiniteInt_iff] at hUo ⊢
  rcases hUo with rfl | hfin
  · exact Or.inl rfl
  · right
    have hpre : ((fun x : CofiniteIntGroup ↦ a * x) ⁻¹' U)ᶜ =
        (fun x : CofiniteIntGroup ↦ a⁻¹ * x) '' (Uᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨a * x, hx, by group⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [mul_assoc] using hy
    rw [hpre]
    exact hfin.image _

private lemma cofiniteInt_inv_continuous :
    Continuous (fun x : CofiniteIntGroup ↦ x⁻¹) := by
  rw [continuous_def]
  intro U hUo
  rw [isOpen_cofiniteInt_iff] at hUo ⊢
  rcases hUo with rfl | hfin
  · exact Or.inl rfl
  · right
    have hpre : ((fun x : CofiniteIntGroup ↦ x⁻¹) ⁻¹' U)ᶜ =
        (fun x : CofiniteIntGroup ↦ x⁻¹) '' (Uᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨x⁻¹, hx, inv_inv x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    rw [hpre]
    exact hfin.image _

/-- **Example `\ref{e:apt:1}`**: the integers equipped with the cofinite topology form a compact
$T_1$ quasitopological group that is not almost paratopological. -/
theorem cofiniteIntGroup_compact_t1_quasitopological_not_almostParatopological :
    CompactSpace CofiniteIntGroup ∧
    T1Space CofiniteIntGroup ∧
    SeparatelyContinuousMul CofiniteIntGroup ∧
    ContinuousInv CofiniteIntGroup ∧
    ¬ IsAlmostParatopologicalGroup CofiniteIntGroup := by
  have hcomp : CompactSpace CofiniteIntGroup := by
    refine CompactSpace.mk (isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_)
    have hne : (Set.univ : Set CofiniteIntGroup).Nonempty := ⟨1, trivial⟩
    obtain ⟨x₀, _⟩ := hne
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ x₀))
    rcases (isOpen_cofiniteInt_iff (U i₀)).1 (hUo i₀) with hemp | hfin
    · simp [hemp] at hi₀
    · have hsub : ∀ y ∈ (U i₀)ᶜ, ∃ i : ι, y ∈ U i := fun y _ ↦
        Set.mem_iUnion.1 (hcov (Set.mem_univ y))
      choose idx hidx using hsub
      classical
      refine ⟨insert i₀ (hfin.toFinset.attach.image fun y ↦
        idx y.1 (hfin.mem_toFinset.1 y.2)), fun x _ ↦ ?_⟩
      by_cases hx : x ∈ U i₀
      · exact Set.mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, hx⟩
      · refine Set.mem_iUnion₂.2 ⟨idx x hx, Finset.mem_insert_of_mem ?_, hidx x hx⟩
        exact Finset.mem_image.2 ⟨⟨x, hfin.mem_toFinset.2 hx⟩, Finset.mem_attach _ _, rfl⟩
  have ht1 : T1Space CofiniteIntGroup := by
    rw [t1Space_iff_exists_open]
    intro x y hxy
    refine ⟨({y} : Set CofiniteIntGroup)ᶜ, ?_, ?_, by simp⟩
    · rw [isOpen_cofiniteInt_iff]
      right
      simp
    · simpa using hxy
  have hsep : SeparatelyContinuousMul CofiniteIntGroup := by
    refine ⟨fun {a} ↦ cofiniteInt_mul_left_continuous a, fun {a} ↦ ?_⟩
    have hcomm : (fun x : CofiniteIntGroup ↦ x * a) = (fun x : CofiniteIntGroup ↦ a * x) := by
      funext x
      apply cofiniteIntMulEquiv.injective
      simp [map_mul, mul_comm]
    rw [hcomm]
    exact cofiniteInt_mul_left_continuous a
  have hinv : ContinuousInv CofiniteIntGroup := ⟨cofiniteInt_inv_continuous⟩
  refine ⟨hcomp, ht1, hsep, hinv, fun hapt ↦ ?_⟩
  let g : CofiniteIntGroup := cofiniteIntMulEquiv.symm (Multiplicative.ofAdd (1 : ℤ))
  have hg1 : g ≠ 1 := by
    intro h
    have h1 : (1 : ℤ) = 0 := congrArg (fun z : CofiniteIntGroup ↦
      Multiplicative.toAdd (cofiniteIntMulEquiv z)) h
    omega
  have h1not : (1 : CofiniteIntGroup) ∉ closure ({g} : Set CofiniteIntGroup) := by
    rw [closure_singleton, Set.mem_singleton_iff]
    exact hg1.symm
  obtain ⟨U, hUo, h1U, hnotUU⟩ := hapt g h1not
  rcases (isOpen_cofiniteInt_iff U).1 hUo with rfl | hfin
  · exact h1U
  · let toZ : CofiniteIntGroup → ℤ := fun x ↦ Multiplicative.toAdd (cofiniteIntMulEquiv x)
    let fromZ : ℤ → CofiniteIntGroup := fun y ↦ cofiniteIntMulEquiv.symm (Multiplicative.ofAdd y)
    let A : Set ℤ := toZ '' (Uᶜ)
    let B : Set ℤ := (fun y : ℤ ↦ 1 - y) '' A
    have hfinAB : (A ∪ B).Finite := (hfin.image _).union ((hfin.image _).image _)
    have hex : ∃ y : ℤ, y ∉ A ∪ B := by
      by_contra hall
      push Not at hall
      have huniv : (Set.univ : Set ℤ) ⊆ A ∪ B := fun y _ ↦ hall y
      exact Set.infinite_univ (hfinAB.subset huniv)
    obtain ⟨y, hy⟩ := hex
    have hyU : fromZ y ∈ U := by
      by_contra hnotU
      refine hy (Or.inl ⟨fromZ y, hnotU, ?_⟩)
      simp [toZ, fromZ]
    have h1yU : fromZ (1 - y) ∈ U := by
      by_contra hnotU
      refine hy (Or.inr ⟨1 - y, ⟨fromZ (1 - y), hnotU, ?_⟩, by ring⟩)
      simp [toZ, fromZ]
    apply hnotUU
    refine ⟨fromZ y, hyU, fromZ (1 - y), h1yU, ?_⟩
    apply cofiniteIntMulEquiv.injective
    apply Multiplicative.toAdd.injective
    simp only [fromZ, g, map_mul, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_ofAdd]
    ring

/-! ### Closure formula (`\ref{p:apt:1}`) and radical $E_G$ (`\ref{p:apt:2}`) -/

/-- **Proposition `\ref{p:apt:1}` (right-coset form)**: in a semitopological group $G$, the
closure of any subset $M \subseteq G$ equals $\bigcap_{U \in \mathcal{N}(1)} M U^{-1}$. -/
theorem closure_eq_iInter_mul_inv_nhds {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (M : Set G) :
    closure M = ⋂ U ∈ 𝓝 (1 : G), M * U⁻¹ := by
  ext g
  simp only [Set.mem_iInter]
  constructor
  · intro hg U hU
    have hnhds : (Homeomorph.mulLeft g) '' U ∈ 𝓝 g := by
      have : (Homeomorph.mulLeft g) '' U ∈ 𝓝 ((Homeomorph.mulLeft g) 1) :=
        (Homeomorph.mulLeft g).isOpenMap.image_mem_nhds hU
      simpa using this
    obtain ⟨z, ⟨u, huU, rfl⟩, hzM⟩ := mem_closure_iff_nhds.1 hg _ hnhds
    refine ⟨g * u, hzM, u⁻¹, by simpa using huU, ?_⟩
    change (g * u) * u⁻¹ = g
    group
  · intro hall
    rw [mem_closure_iff_nhds]
    intro V hV
    have hU : (Homeomorph.mulLeft g) ⁻¹' V ∈ 𝓝 (1 : G) :=
      (Homeomorph.mulLeft g).continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨m, hmM, v, hvU, hmvg⟩ := hall _ hU
    refine ⟨m, ?_, hmM⟩
    have hvinv : v⁻¹ ∈ (Homeomorph.mulLeft g) ⁻¹' V := by simpa using hvU
    change g * v⁻¹ ∈ V at hvinv
    have hmeq : g * v⁻¹ = m := by
      rw [← hmvg]
      group
    rwa [← hmeq]

/-- **Proposition `\ref{p:apt:1}` (left-coset form)**: in a semitopological group $G$, the
closure of any subset $M \subseteq G$ equals $\bigcap_{U \in \mathcal{N}(1)} U^{-1} M$. -/
theorem closure_eq_iInter_inv_mul_nhds {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (M : Set G) :
    closure M = ⋂ U ∈ 𝓝 (1 : G), U⁻¹ * M := by
  ext g
  simp only [Set.mem_iInter]
  constructor
  · intro hg U hU
    have hnhds : (Homeomorph.mulRight g) '' U ∈ 𝓝 g := by
      have : (Homeomorph.mulRight g) '' U ∈ 𝓝 ((Homeomorph.mulRight g) 1) :=
        (Homeomorph.mulRight g).isOpenMap.image_mem_nhds hU
      simpa using this
    obtain ⟨z, ⟨u, huU, rfl⟩, hzM⟩ := mem_closure_iff_nhds.1 hg _ hnhds
    refine ⟨u⁻¹, by simpa using huU, u * g, hzM, ?_⟩
    change u⁻¹ * (u * g) = g
    group
  · intro hall
    rw [mem_closure_iff_nhds]
    intro V hV
    have hU : (Homeomorph.mulRight g) ⁻¹' V ∈ 𝓝 (1 : G) :=
      (Homeomorph.mulRight g).continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨v, hvU, m, hmM, hvmg⟩ := hall _ hU
    refine ⟨m, ?_, hmM⟩
    have hvinv : v⁻¹ ∈ (Homeomorph.mulRight g) ⁻¹' V := by simpa using hvU
    change v⁻¹ * g ∈ V at hvinv
    have hmeq : v⁻¹ * g = m := by
      rw [← hvmg]
      group
    rwa [← hmeq]

/-- The antidiagonal set $S_G = \{(x, y) \in G \times G \mid x y = 1\}$. -/
@[expose]
def antidiagonalGroupSet (G : Type*) [Group G] : Set (G × G) :=
  {p : G × G | p.1 * p.2 = 1}

/-- The radical $E_G = \bigcap_{U \in \mathcal{N}(1)} \overline{U^{-1}}$ measuring the failure of
a semitopological group $G$ to be almost paratopological. -/
@[expose]
def almostParatopologicalRadical (G : Type*) [Group G] [TopologicalSpace G] : Set G :=
  ⋂ U ∈ 𝓝 (1 : G), closure (U⁻¹)

/-- Membership characterization for `almostParatopologicalRadical`. -/
@[simp, grind =]
theorem mem_almostParatopologicalRadical_iff {G : Type*} [Group G] [TopologicalSpace G] {x : G} :
    x ∈ almostParatopologicalRadical G ↔ ∀ U ∈ 𝓝 (1 : G), x ∈ closure (U⁻¹) :=
  Set.mem_iInter₂

/-- **Proposition `\ref{p:apt:2}` (1)**: in any semitopological group $G$,
$\overline{\{1\}} \subseteq E_G = \bigcap_{U \in \mathcal{N}(1)} (U^{-1})^2$. -/
theorem almostParatopologicalRadical_eq_iInter {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    closure ({1} : Set G) ⊆ almostParatopologicalRadical G ∧
    almostParatopologicalRadical G = ⋂ U ∈ 𝓝 (1 : G), U⁻¹ * U⁻¹ := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [almostParatopologicalRadical, Set.mem_iInter]
    intro U hU
    have hsub : ({1} : Set G) ⊆ U⁻¹ :=
      Set.singleton_subset_iff.2 (by simpa using mem_of_mem_nhds hU)
    exact closure_mono hsub hx
  · refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      simp only [almostParatopologicalRadical, Set.mem_iInter] at hx ⊢
      intro U hU
      have hxcl := hx U hU
      rw [closure_eq_iInter_inv_mul_nhds] at hxcl
      exact Set.mem_iInter₂.1 hxcl U hU
    · intro x hx
      by_contra hnotE
      simp only [almostParatopologicalRadical, Set.mem_iInter] at hnotE
      push Not at hnotE
      obtain ⟨U, hU, hxnotcl⟩ := hnotE
      rw [mem_closure_iff_nhds] at hxnotcl
      push Not at hxnotcl
      obtain ⟨V, hVx, hdisj⟩ := hxnotcl
      have hV1 : (Homeomorph.mulLeft x) ⁻¹' V ∈ 𝓝 (1 : G) :=
        (Homeomorph.mulLeft x).continuous.continuousAt.preimage_mem_nhds (by simpa using hVx)
      let W : Set G := U ∩ (Homeomorph.mulLeft x) ⁻¹' V
      have hW : W ∈ 𝓝 (1 : G) := Filter.inter_mem hU hV1
      have hxWW : x ∈ W⁻¹ * W⁻¹ := Set.mem_iInter₂.1 hx W hW
      obtain ⟨a, haW, b, hbW, hmul⟩ := hxWW
      have hainv : a⁻¹ ∈ W := by simpa using haW
      have hbinv : b⁻¹ ∈ W := by simpa using hbW
      have hxbV : x * b⁻¹ ∈ V := hbinv.2
      have hcancel : x * b⁻¹ = a := by
        rw [← hmul]
        group
      rw [hcancel] at hxbV
      exact Set.disjoint_left.1 (Set.disjoint_iff_inter_eq_empty.2 hdisj) hxbV hainv.1

/-- **Proposition `\ref{p:apt:2}` (2)**: a semitopological group $G$ is almost paratopological if
and only if $E_G = \overline{\{1\}}$. -/
theorem isAlmostParatopologicalGroup_iff_radical_eq {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    IsAlmostParatopologicalGroup G ↔ almostParatopologicalRadical G = closure ({1} : Set G) := by
  obtain ⟨hsub, hrad⟩ := almostParatopologicalRadical_eq_iInter (G := G)
  have h1_iff : ∀ g : G, (1 : G) ∈ closure ({g} : Set G) ↔ g⁻¹ ∈ closure ({1} : Set G) := by
    intro g
    have himg : (Homeomorph.mulLeft g⁻¹) '' closure ({g} : Set G) = closure ({1} : Set G) := by
      rw [Homeomorph.image_closure, Set.image_singleton]
      simp
    rw [← himg]
    exact ⟨fun h ↦ ⟨1, h, by simp⟩, by
      rintro ⟨z, hz, hzeq⟩
      have h1z : z = 1 := mul_left_cancel (hzeq.trans (mul_one g⁻¹).symm)
      rwa [← h1z]⟩
  constructor
  · intro hapt
    refine Set.Subset.antisymm (fun g hgE ↦ ?_) hsub
    by_contra hgnot1
    have h1notg : (1 : G) ∉ closure ({g⁻¹} : Set G) := fun h ↦
      hgnot1 (by simpa using (h1_iff g⁻¹).1 h)
    obtain ⟨U, hUo, h1U, hnotUU⟩ := hapt g⁻¹ h1notg
    have hgWW : g ∈ U⁻¹ * U⁻¹ := by
      rw [hrad] at hgE
      exact Set.mem_iInter₂.1 hgE U (hUo.mem_nhds h1U)
    obtain ⟨a, haU, b, hbU, hmul⟩ := hgWW
    apply hnotUU
    refine ⟨b⁻¹, by simpa using hbU, a⁻¹, by simpa using haU, ?_⟩
    rw [← hmul]
    group
  · intro hEq g h1notg
    have hginv_notE : g⁻¹ ∉ almostParatopologicalRadical G := by
      rw [hEq]
      exact fun h ↦ h1notg ((h1_iff g).2 h)
    rw [hrad, Set.mem_iInter₂] at hginv_notE
    push Not at hginv_notE
    obtain ⟨V, hV, hnotVV⟩ := hginv_notE
    rw [mem_nhds_iff] at hV
    obtain ⟨U, hUV, hUo, h1U⟩ := hV
    refine ⟨U, hUo, h1U, ?_⟩
    rintro ⟨a, haU, b, hbU, rfl⟩
    apply hnotVV
    refine ⟨b⁻¹, by simpa using hUV hbU, a⁻¹, by simpa using hUV haU, ?_⟩
    group

/-- **Proposition `\ref{p:apt:2}` (3)**: in any semitopological group $G$,
$\overline{S_G} = \{(x, y) \in G \times G \mid x y \in E_G\}$. -/
theorem closure_antidiagonalGroupSet {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    closure (antidiagonalGroupSet G) =
      {p : G × G | p.1 * p.2 ∈ almostParatopologicalRadical G} := by
  obtain ⟨_, hrad⟩ := almostParatopologicalRadical_eq_iInter (G := G)
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, hrad, Set.mem_iInter₂]
  constructor
  · intro hcl U hU
    let φ : G × G ≃ₜ G × G := (Homeomorph.mulRight x).prodCongr (Homeomorph.mulLeft y)
    have hnhds : φ '' (U ×ˢ U) ∈ 𝓝 (x, y) := by
      have h1 : φ '' (U ×ˢ U) ∈ 𝓝 (φ (1, 1)) := by
        have hUU : U ×ˢ U ∈ 𝓝 ((1 : G), (1 : G)) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod hU hU
        exact φ.isOpenMap.image_mem_nhds (x := ((1 : G), (1 : G))) hUU
      simpa [φ] using h1
    obtain ⟨p, ⟨⟨u, v⟩, ⟨huU, hvU⟩, rfl⟩, hpS⟩ := mem_closure_iff_nhds.1 hcl _ hnhds
    change (u * x) * (y * v) = 1 at hpS
    refine ⟨u⁻¹, by simpa using huU, v⁻¹, by simpa using hvU, ?_⟩
    have h1 : u * (x * y) * v = 1 := by simpa [mul_assoc] using hpS
    calc
      u⁻¹ * v⁻¹ = u⁻¹ * (u * (x * y) * v) * v⁻¹ := by rw [h1]; group
      _ = x * y := by group
  · intro hall
    rw [mem_closure_iff_nhds]
    intro W hW
    rw [mem_nhds_prod_iff] at hW
    obtain ⟨W₁, hW₁, W₂, hW₂, hsubW⟩ := hW
    have hU₁ : (Homeomorph.mulRight x) ⁻¹' W₁ ∈ 𝓝 (1 : G) :=
      (Homeomorph.mulRight x).continuous.continuousAt.preimage_mem_nhds (by simpa using hW₁)
    have hU₂ : (Homeomorph.mulLeft y) ⁻¹' W₂ ∈ 𝓝 (1 : G) :=
      (Homeomorph.mulLeft y).continuous.continuousAt.preimage_mem_nhds (by simpa using hW₂)
    let U : Set G := (Homeomorph.mulRight x) ⁻¹' W₁ ∩ (Homeomorph.mulLeft y) ⁻¹' W₂
    obtain ⟨u, huU, v, hvU, hxy⟩ := hall U (Filter.inter_mem hU₁ hU₂)
    have huinv : u⁻¹ ∈ U := by simpa using huU
    have hvinv : v⁻¹ ∈ U := by simpa using hvU
    refine ⟨(u⁻¹ * x, y * v⁻¹), hsubW ⟨huinv.1, hvinv.2⟩, ?_⟩
    change (u⁻¹ * x) * (y * v⁻¹) = 1
    calc
      (u⁻¹ * x) * (y * v⁻¹) = u⁻¹ * (x * y) * v⁻¹ := by group
      _ = u⁻¹ * (u * v) * v⁻¹ := by rw [← hxy]
      _ = 1 := by group

/-- **Proposition `\ref{p:apt:2}` (4)**: for a semitopological group $G$, the following are
equivalent:
1. $G$ is an almost paratopological $T_1$ group;
2. $E_G = \{1\}$;
3. $S_G$ is closed in $G \times G$. -/
theorem isAlmostParatopologicalGroup_and_t1Space_tfae (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    List.TFAE [
      IsAlmostParatopologicalGroup G ∧ T1Space G,
      almostParatopologicalRadical G = ({1} : Set G),
      IsClosed (antidiagonalGroupSet G)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hapt, _⟩
    rw [isAlmostParatopologicalGroup_iff_radical_eq.1 hapt, closure_singleton]
  tfae_have 2 → 1 := by
    intro hE
    obtain ⟨hsub, _⟩ := almostParatopologicalRadical_eq_iInter (G := G)
    rw [hE] at hsub
    have hcl1 : closure ({1} : Set G) = {1} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (subset_closure (Set.mem_singleton 1)))
    have ht1 : T1Space G := by
      rw [t1Space_iff_exists_open]
      intro x y hxy
      have hyx1 : y⁻¹ * x ≠ 1 := by
        intro h
        have hxeq : x = y := by
          calc
            x = y * (y⁻¹ * x) := by group
            _ = y * 1 := by rw [h]
            _ = y := mul_one y
        exact hxy hxeq
      have hnot : y⁻¹ * x ∉ closure ({1} : Set G) := by
        rw [hcl1, Set.mem_singleton_iff]
        exact hyx1
      let U : Set G := (Homeomorph.mulLeft y⁻¹) ⁻¹' (closure ({1} : Set G))ᶜ
      have hUo : IsOpen U := isClosed_closure.isOpen_compl.preimage (continuous_const_mul y⁻¹)
      refine ⟨U, hUo, hnot, ?_⟩
      change ¬ y⁻¹ * y ∈ (closure ({1} : Set G))ᶜ
      simp [hcl1]
    have _ : T1Space G := ht1
    refine ⟨isAlmostParatopologicalGroup_iff_radical_eq.2 ?_, ht1⟩
    rw [hE, closure_singleton]
  tfae_have 2 → 3 := by
    intro hE
    rw [← closure_eq_iff_isClosed, closure_antidiagonalGroupSet, hE]
    rfl
  tfae_have 3 → 2 := by
    intro hclosed
    have hcl : closure (antidiagonalGroupSet G) = antidiagonalGroupSet G := hclosed.closure_eq
    rw [closure_antidiagonalGroupSet] at hcl
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hg
      have hmem : (g, (1 : G)) ∈ {p : G × G | p.1 * p.2 ∈ almostParatopologicalRadical G} := by
        simpa using hg
      rw [hcl] at hmem
      simpa [antidiagonalGroupSet] using hmem
    · rintro rfl
      have hmem : ((1 : G), (1 : G)) ∈ antidiagonalGroupSet G := by simp [antidiagonalGroupSet]
      rw [← hcl] at hmem
      simpa using hmem
  tfae_finish

end Papers.arxiv_2306_06241
