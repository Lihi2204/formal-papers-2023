module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Kumar, Sumit Mittal, Brij K. Tyagi,
   "On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces", arXiv:2307.00487,
   https://arxiv.org/abs/2307.00487v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00487.Defs
public import Papers.arxiv_2307_00487.SubspacesAndMappings
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import PaperLib.Topology.SelectionPrinciples.QuasiNormal

/-!
# Baire-Space Boundedness and Cardinal-Invariant Characterizations of Hurewicz Variants

Formalization of Section 4 (Theorems 4.1, 4.6, 4.11, and 4.12, together with Corollaries 4.2--4.5,
4.7--4.10, 4.13, and 4.14) of Kumar, Mittal, and Tyagi (`arXiv:2307.00487v1`), establishing
eventual boundedness of mildly Hurewicz, $\theta$-Hurewicz, nearly Hurewicz, and almost Hurewicz
subspaces and continuous / $\theta$-continuous images in
$\omega^\omega = (\mathbb{N} \to \mathbb{N})$, as well as bounding-number ($\mathfrak{b}$)
sufficient conditions for $\theta$-Lindelöf and mildly Lindelöf spaces to be $\theta$-Hurewicz
and mildly Hurewicz.

## Main declarations

- `Papers.arxiv_2307_00487.EventuallyLeSeq`,
  `Papers.arxiv_2307_00487.eventuallyLeSeq_refl`,
  `Papers.arxiv_2307_00487.EventuallyLeSeq.trans`,
  `Papers.arxiv_2307_00487.isEventuallyBoundedSeq_iff_eventuallyLeSeq`,
  `Papers.arxiv_2307_00487.isDominatingSeq_iff_eventuallyLeSeq`,
  `Papers.arxiv_2307_00487.aleph_one_le_boundingNumber_le_dominatingNumber_le_continuum` —
  eventual dominance $\le^*$ on $\omega^\omega$ and the cardinal chain
  $\aleph_1 \le \mathfrak{b} \le \mathfrak{d} \le \mathfrak{c}$.
- `Papers.arxiv_2307_00487.basicClopenCylinder`,
  `Papers.arxiv_2307_00487.isClopen_basicClopenCylinder`,
  `Papers.arxiv_2307_00487.IsMildlyHurewiczSpace.isEventuallyBoundedSeq`,
  `Papers.arxiv_2307_00487.not_isMildlyHurewiczSpace_of_isDominatingSeq`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.isEventuallyBoundedSeq`,
  `Papers.arxiv_2307_00487.IsNearlyHurewiczSpace.isEventuallyBoundedSeq`,
  `Papers.arxiv_2307_00487.IsAlmostHurewiczSpace.isEventuallyBoundedSeq` — Theorem 4.1 and
  Corollaries 4.2--4.5.
- `IsThetaHurewiczSpace.range_of_isThetaContinuous`,
  `IsThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_isThetaContinuous`,
  `IsThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`,
  `IsHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`,
  `IsNearlyHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`,
  `IsAlmostHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous` —
  Theorem 4.6 and Corollaries 4.7--4.10.
- `Papers.arxiv_2307_00487.IsThetaLindelofSpace`,
  `Papers.arxiv_2307_00487.IsMildlyLindelofSpace`,
  `Papers.arxiv_2307_00487.IsThetaLindelofSpace.isThetaHurewiczSpace_of_card_lt_boundingNumber`,
  `Papers.arxiv_2307_00487.IsMildlyLindelofSpace.isMildlyHurewiczSpace_of_card_lt_boundingNumber`,
  `Papers.arxiv_2307_00487.boundingNumber_le_card_of_not_isThetaHurewiczSpace_real`,
  `Papers.arxiv_2307_00487.boundingNumber_le_card_of_not_isMildlyHurewiczSpace_real` —
  Theorems 4.11 and 4.12 and Corollaries 4.13 and 4.14.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`)
- Section 4 eventual dominance $\le^*$ and cardinal invariants $\mathfrak{b}, \mathfrak{d}$
  (lines 361--364) — `EventuallyLeSeq`, `eventuallyLeSeq_refl`, `EventuallyLeSeq.trans`,
  `isEventuallyBoundedSeq_iff_eventuallyLeSeq`, `isDominatingSeq_iff_eventuallyLeSeq`,
  `aleph_one_le_boundingNumber_le_dominatingNumber_le_continuum`.
- Section 4 Theorem 4.1 and Corollaries 4.2--4.5 (lines 366--387) —
  `basicClopenCylinder`, `isClopen_basicClopenCylinder`,
  `IsMildlyHurewiczSpace.isEventuallyBoundedSeq`,
  `not_isMildlyHurewiczSpace_of_isDominatingSeq`,
  `IsThetaHurewiczSpace.isEventuallyBoundedSeq`,
  `IsNearlyHurewiczSpace.isEventuallyBoundedSeq`,
  `IsAlmostHurewiczSpace.isEventuallyBoundedSeq`.
- Section 4 Theorem 4.6 and Corollaries 4.7--4.10 (lines 388--409) —
  `IsThetaHurewiczSpace.range_of_isThetaContinuous`,
  `IsThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_isThetaContinuous`,
  `IsThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`,
  `IsHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`,
  `IsNearlyHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`,
  `IsAlmostHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous`.
- Section 4 Theorems 4.11 and 4.12 and Corollaries 4.13 and 4.14 (lines 411--430) —
  `IsThetaLindelofSpace`, `IsMildlyLindelofSpace`,
  `IsThetaLindelofSpace.isThetaHurewiczSpace_of_card_lt_boundingNumber`,
  `IsThetaLindelofSpace.isThetaHurewiczSpace_of_card_lt_boundingNumber₀`,
  `IsMildlyLindelofSpace.isMildlyHurewiczSpace_of_card_lt_boundingNumber`,
  `IsMildlyLindelofSpace.isMildlyHurewiczSpace_of_card_lt_boundingNumber₀`,
  `boundingNumber_le_card_of_not_isThetaHurewiczSpace_real`,
  `boundingNumber_le_card_of_not_isMildlyHurewiczSpace_real`.

## Formalization notes

None in this module.
-/

public section

universe u

namespace Papers.arxiv_2307_00487

open Filter PaperLib.TopologicalSpace Set TopologicalSpace
open scoped Cardinal Topology

/-! ### Section 4: Eventual dominance $\le^*$ and cardinal invariants on $\omega^\omega$ -/

section EventualDominance

/-- Eventual dominance relation $f \le^* g$ on $\omega^\omega = (\mathbb{N} \to \mathbb{N})$:
$f(n) \le g(n)$ for all but finitely many $n \in \mathbb{N}$. -/
def EventuallyLeSeq (f g : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, f n ≤ g n

theorem eventuallyLeSeq_def (f g : ℕ → ℕ) :
    EventuallyLeSeq f g = (∀ᶠ n in atTop, f n ≤ g n) := by
  rfl

@[simp, grind =]
theorem eventuallyLeSeq_iff {f g : ℕ → ℕ} :
    EventuallyLeSeq f g ↔ ∀ᶠ n in atTop, f n ≤ g n :=
  Iff.rfl

/-- The eventual dominance relation $\le^*$ on $\omega^\omega$ is reflexive. -/
theorem eventuallyLeSeq_refl (f : ℕ → ℕ) : EventuallyLeSeq f f :=
  Eventually.of_forall fun _ ↦ le_rfl

/-- The eventual dominance relation $\le^*$ on $\omega^\omega$ is transitive. -/
theorem EventuallyLeSeq.trans {f g h : ℕ → ℕ}
    (hfg : EventuallyLeSeq f g) (hgh : EventuallyLeSeq g h) :
    EventuallyLeSeq f h :=
  (hfg.and hgh).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- A subset $H \subseteq \omega^\omega$ is eventually bounded if and only if it has an upper bound
with respect to $\le^*$. -/
theorem isEventuallyBoundedSeq_iff_eventuallyLeSeq {H : Set (ℕ → ℕ)} :
    Topology.IsEventuallyBoundedSeq H ↔ ∃ g : ℕ → ℕ, ∀ f ∈ H, EventuallyLeSeq f g :=
  Topology.isEventuallyBoundedSeq_iff

/-- A subset $H \subseteq \omega^\omega$ is dominating if and only if it is cofinal in
$(\omega^\omega, \le^*)$. -/
theorem isDominatingSeq_iff_eventuallyLeSeq {H : Set (ℕ → ℕ)} :
    Topology.IsDominatingSeq H ↔ ∀ g : ℕ → ℕ, ∃ f ∈ H, EventuallyLeSeq g f :=
  Topology.isDominatingSeq_iff_le

/-- The unconditional cardinal inequality chain
$\aleph_1 \le \mathfrak{b} \le \mathfrak{d} \le \mathfrak{c}$ (line 363). -/
theorem aleph_one_le_boundingNumber_le_dominatingNumber_le_continuum :
    Cardinal.aleph 1 ≤ Cardinal.boundingNumber ∧
      Cardinal.boundingNumber ≤ Cardinal.dominatingNumber ∧
      Cardinal.dominatingNumber ≤ Cardinal.continuum :=
  ⟨Cardinal.aleph_one_le_boundingNumber,
    Cardinal.boundingNumber_le_dominatingNumber,
    Cardinal.dominatingNumber_le_continuum⟩

end EventualDominance

/-! ### Section 4: Theorem 4.1 and Corollaries 4.2--4.5 -/

section SubspacesOfBaireSpace

/-- Basic clopen cylinder $A_n^x$ in a subspace $X \subseteq \omega^\omega$ (line 370):
$A_n^x = \{h \in X \mid \forall i \le n,\ h(i) \in \{x(0), \dots, x(n)\}\}$. -/
def basicClopenCylinder (X : Set (ℕ → ℕ)) (n : ℕ) (x : X) : Set X :=
  {h : X | ∀ i ∈ Finset.range (n + 1),
    (h : ℕ → ℕ) i ∈ (Finset.range (n + 1)).image (x : ℕ → ℕ)}

theorem basicClopenCylinder_def (X : Set (ℕ → ℕ)) (n : ℕ) (x : X) :
    basicClopenCylinder X n x =
      {h : X | ∀ i ∈ Finset.range (n + 1),
        (h : ℕ → ℕ) i ∈ (Finset.range (n + 1)).image (x : ℕ → ℕ)} := by
  rfl

@[simp, grind =]
theorem mem_basicClopenCylinder_iff {X : Set (ℕ → ℕ)} {n : ℕ} {x h : X} :
    h ∈ basicClopenCylinder X n x ↔
      ∀ i ∈ Finset.range (n + 1),
        (h : ℕ → ℕ) i ∈ (Finset.range (n + 1)).image (x : ℕ → ℕ) :=
  Iff.rfl

private lemma isClopen_biInter_finset {Y ι : Type*} [TopologicalSpace Y] (s : Finset ι)
    (U : ι → Set Y) (hU : ∀ i ∈ s, IsClopen (U i)) :
    IsClopen (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
    exact isClopen_univ
  | @insert a s _ ih =>
    simp only [Finset.mem_insert, iInter_iInter_eq_or_left]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- Each basic cylinder $A_n^x$ is clopen in $X \subseteq \omega^\omega$. -/
theorem isClopen_basicClopenCylinder (X : Set (ℕ → ℕ)) (n : ℕ) (x : X) :
    IsClopen (basicClopenCylinder X n x) := by
  have heq : basicClopenCylinder X n x =
      ⋂ i ∈ Finset.range (n + 1),
        (fun h : X ↦ (h : ℕ → ℕ) i) ⁻¹'
          (((Finset.range (n + 1)).image (x : ℕ → ℕ) : Finset ℕ) : Set ℕ) := by
    ext h
    simp only [mem_basicClopenCylinder_iff, mem_iInter, mem_preimage, Finset.mem_coe]
  rw [heq]
  refine isClopen_biInter_finset (Finset.range (n + 1)) _ fun i _ ↦ ?_
  have hcont : Continuous fun h : X ↦ (h : ℕ → ℕ) i :=
    (continuous_apply i).comp continuous_subtype_val
  exact (isClopen_discrete _).preimage hcont

/-- Every point $x \in X$ belongs to its basic clopen cylinder $A_n^x$. -/
theorem self_mem_basicClopenCylinder (X : Set (ℕ → ℕ)) (n : ℕ) (x : X) :
    x ∈ basicClopenCylinder X n x :=
  fun _ hi ↦ Finset.mem_image_of_mem (x : ℕ → ℕ) hi

/-- If $h \in A_n^x$, then $h(n) \le \max_{j \le n} x(j)$. -/
theorem le_sup_of_mem_basicClopenCylinder {X : Set (ℕ → ℕ)} {n : ℕ} {x h : X}
    (hh : h ∈ basicClopenCylinder X n x) :
    (h : ℕ → ℕ) n ≤ (Finset.range (n + 1)).sup (x : ℕ → ℕ) := by
  have hn : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp (hh n hn)
  rw [← hjx]
  exact Finset.le_sup (f := (x : ℕ → ℕ)) hj

/-- Theorem 4.1: Let $X \subseteq \omega^\omega$. If $X$ is a mildly Hurewicz space
in the subspace topology, then $X$ is eventually bounded in $(\omega^\omega, \le^*)$. -/
theorem IsMildlyHurewiczSpace.isEventuallyBoundedSeq {X : Set (ℕ → ℕ)}
    (hX : IsMildlyHurewiczSpace X) :
    Topology.IsEventuallyBoundedSeq X := by
  classical
  let 𝒜 : ℕ → Set (Set X) := fun n ↦ range (basicClopenCylinder X n)
  have h𝒜 : ∀ n, (∀ A ∈ 𝒜 n, IsClopen A) ∧ ⋃₀ 𝒜 n = univ := fun n ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦
      mem_sUnion.mpr ⟨basicClopenCylinder X n x, mem_range_self x,
        self_mem_basicClopenCylinder X n x⟩⟩
    rintro _ ⟨x, rfl⟩
    exact isClopen_basicClopenCylinder X n x
  obtain ⟨ℬ, hℬ, hevt⟩ := (isMildlyHurewiczSpace_iff X).mp hX 𝒜 h𝒜
  choose xOf hxOf using fun (n : ℕ) (B : ℬ n) ↦ (hℬ n).1 B.2
  let M : ∀ n : ℕ, ℬ n → ℕ := fun n B ↦ (Finset.range (n + 1)).sup (xOf n B : ℕ → ℕ)
  let g : ℕ → ℕ := fun n ↦ (@Finset.univ (ℬ n) (hℬ n).2.fintype).sup (M n)
  rw [Topology.isEventuallyBoundedSeq_iff]
  refine ⟨g, fun f hfX ↦ ?_⟩
  refine (hevt ⟨f, hfX⟩).mono fun n hfn ↦ ?_
  obtain ⟨B, hBℬ, hfB⟩ := mem_sUnion.mp hfn
  have hfCyl : (⟨f, hfX⟩ : X) ∈ basicClopenCylinder X n (xOf n ⟨B, hBℬ⟩) := by
    rwa [hxOf n ⟨B, hBℬ⟩]
  have hle1 : f n ≤ M n ⟨B, hBℬ⟩ := le_sup_of_mem_basicClopenCylinder hfCyl
  have hle2 : M n ⟨B, hBℬ⟩ ≤ g n := by
    let _ : Fintype (ℬ n) := (hℬ n).2.fintype
    exact Finset.le_sup (f := M n) (Finset.mem_univ (⟨B, hBℬ⟩ : ℬ n))
  exact hle1.trans hle2

/-- Corollary 4.2 (line 374): No dominating subset $D \subseteq \omega^\omega$ is mildly
Hurewicz. -/
theorem not_isMildlyHurewiczSpace_of_isDominatingSeq {D : Set (ℕ → ℕ)}
    (hD : Topology.IsDominatingSeq D) :
    ¬ IsMildlyHurewiczSpace D :=
  fun hM ↦ hM.isEventuallyBoundedSeq.not_isDominatingSeq hD

/-- Corollary 4.3 (`\label{CD2}`, line 378): Every $\theta$-Hurewicz subspace
$X \subseteq \omega^\omega$ is eventually bounded. -/
theorem IsThetaHurewiczSpace.isEventuallyBoundedSeq {X : Set (ℕ → ℕ)}
    (hX : IsThetaHurewiczSpace X) :
    Topology.IsEventuallyBoundedSeq X :=
  hX.isMildlyHurewiczSpace.isEventuallyBoundedSeq

/-- Corollary 4.4 (line 381): Every nearly Hurewicz subspace $X \subseteq \omega^\omega$ is
eventually bounded. -/
theorem IsNearlyHurewiczSpace.isEventuallyBoundedSeq {X : Set (ℕ → ℕ)}
    (hX : IsNearlyHurewiczSpace X) :
    Topology.IsEventuallyBoundedSeq X :=
  hX.isAlmostHurewiczSpace.isThetaHurewiczSpace.isEventuallyBoundedSeq

/-- Corollary 4.5 (line 385): Every almost Hurewicz subspace $X \subseteq \omega^\omega$ is
eventually bounded. -/
theorem IsAlmostHurewiczSpace.isEventuallyBoundedSeq {X : Set (ℕ → ℕ)}
    (hX : IsAlmostHurewiczSpace X) :
    Topology.IsEventuallyBoundedSeq X :=
  hX.isThetaHurewiczSpace.isEventuallyBoundedSeq

end SubspacesOfBaireSpace

/-! ### Section 4: Theorem 4.6 and Corollaries 4.7--4.10 -/

section ImagesInBaireSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma isThetaContinuous_rangeFactorization [RegularSpace Y] {F : X → Y}
    (hF : IsThetaContinuous F) :
    IsThetaContinuous (rangeFactorization F) := by
  rw [isThetaContinuous_iff]
  intro x B hBo hfxB
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hBo
  have hFxV : F x ∈ V := hfxB
  obtain ⟨W, hW_nhds, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hFxV)
  obtain ⟨W', hW'W, hW'o, hFxW'⟩ := mem_nhds_iff.mp hW_nhds
  obtain ⟨A, hAo, hxA, hAW'⟩ := isThetaContinuous_iff.mp hF x W' hW'o hFxW'
  refine ⟨A, hAo, hxA, ?_⟩
  rintro _ ⟨z, hzA, rfl⟩
  apply subset_closure
  change F z ∈ V
  exact hWV ((closure_minimal hW'W hWc) (hAW' ⟨z, hzA, rfl⟩))

/-- The image `Set.range F` of a $\theta$-Hurewicz space $X$ under a $\theta$-continuous map
$F : X \to Y$ into a regular space $Y$ (in particular $Y = \omega^\omega$) is $\theta$-Hurewicz
(line 391). -/
theorem IsThetaHurewiczSpace.range_of_isThetaContinuous [RegularSpace Y]
    (hX : IsThetaHurewiczSpace X) {F : X → Y} (hF : IsThetaContinuous F) :
    IsThetaHurewiczSpace (range F) :=
  hX.of_isThetaContinuous_surjective (isThetaContinuous_rangeFactorization hF)
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- Theorem 4.6 (line 388): Let $X$ be a $\theta$-Hurewicz space. Then every $\theta$-continuous
image $F(X)$ of $X$ in $\omega^\omega = (\mathbb{N} \to \mathbb{N})$ is eventually bounded. -/
theorem IsThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_isThetaContinuous
    (hX : IsThetaHurewiczSpace X) {F : X → (ℕ → ℕ)} (hF : IsThetaContinuous F) :
    Topology.IsEventuallyBoundedSeq (range F) :=
  (hX.range_of_isThetaContinuous hF).isEventuallyBoundedSeq

/-- Corollary 4.7 (line 393): Every continuous image of a $\theta$-Hurewicz space $X$ in
$\omega^\omega$ is eventually bounded. -/
theorem IsThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous
    (hX : IsThetaHurewiczSpace X) {F : X → (ℕ → ℕ)} (hF : Continuous F) :
    Topology.IsEventuallyBoundedSeq (range F) :=
  hX.isEventuallyBoundedSeq_range_of_isThetaContinuous (IsThetaContinuous.of_continuous hF)

/-- Corollary 4.8 (line 397): Every continuous image of a Hurewicz space $X$ in $\omega^\omega$ is
eventually bounded. -/
theorem IsHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous
    (hX : IsHurewiczSpace X) {F : X → (ℕ → ℕ)} (hF : Continuous F) :
    Topology.IsEventuallyBoundedSeq (range F) :=
  hX.isThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous hF

/-- Corollary 4.9 (line 401): Every continuous image of a nearly Hurewicz space $X$ in
$\omega^\omega$ is eventually bounded. -/
theorem IsNearlyHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous
    (hX : IsNearlyHurewiczSpace X) {F : X → (ℕ → ℕ)} (hF : Continuous F) :
    Topology.IsEventuallyBoundedSeq (range F) :=
  hX.isAlmostHurewiczSpace.isThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous hF

/-- Corollary 4.10 (line 406): Every continuous image of an almost Hurewicz space $X$ in
$\omega^\omega$ is eventually bounded. -/
theorem IsAlmostHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous
    (hX : IsAlmostHurewiczSpace X) {F : X → (ℕ → ℕ)} (hF : Continuous F) :
    Topology.IsEventuallyBoundedSeq (range F) :=
  hX.isThetaHurewiczSpace.isEventuallyBoundedSeq_range_of_continuous hF

end ImagesInBaireSpace

/-! ### Section 4: Theorems 4.11 and 4.12 and Corollaries 4.13 and 4.14 -/

section BoundingNumberThresholds

variable (X : Type u) [TopologicalSpace X]

/-- A topological space $X$ is **$\theta$-Lindelöf** if every $\theta$-open cover of $X$ admits a
countable subcover. -/
def IsThetaLindelofSpace : Prop :=
  ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsThetaOpen A) → ⋃₀ 𝒜 = univ →
    ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ

theorem isThetaLindelofSpace_def :
    IsThetaLindelofSpace X =
      (∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsThetaOpen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ) := by
  rfl

@[simp, grind =]
theorem isThetaLindelofSpace_iff :
    IsThetaLindelofSpace X ↔
      ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsThetaOpen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ :=
  Iff.rfl

/-- A topological space $X$ is **mildly Lindelöf** if every clopen cover of $X$ admits a countable
subcover. -/
def IsMildlyLindelofSpace : Prop :=
  ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsClopen A) → ⋃₀ 𝒜 = univ →
    ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ

theorem isMildlyLindelofSpace_def :
    IsMildlyLindelofSpace X =
      (∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsClopen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ) := by
  rfl

@[simp, grind =]
theorem isMildlyLindelofSpace_iff :
    IsMildlyLindelofSpace X ↔
      ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsClopen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ :=
  Iff.rfl

variable {X}

/-- Every Lindelöf space is $\theta$-Lindelöf. -/
theorem isThetaLindelofSpace_of_lindelofSpace [LindelofSpace X] : IsThetaLindelofSpace X := by
  intro 𝒜 h𝒜 hcov
  have hlind : IsLindelof (univ : Set X) := LindelofSpace.isLindelof_univ
  obtain ⟨t, htc, ht⟩ := isLindelof_iff_countable_subcover.mp hlind (fun A : 𝒜 ↦ (A : Set X))
    (fun A ↦ (h𝒜 A.1 A.2).isOpen) (fun x _ ↦ by
      obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨⟨A, hA𝒜⟩, hxA⟩)
  refine ⟨Subtype.val '' t, ?_, htc.image Subtype.val, ?_⟩
  · rintro _ ⟨A, _, rfl⟩
    exact A.2
  · refine eq_univ_of_univ_subset (ht.trans ?_)
    intro x hx
    obtain ⟨A, hAt, hxA⟩ := mem_iUnion₂.mp hx
    exact mem_sUnion.mpr ⟨A.1, ⟨A, hAt, rfl⟩, hxA⟩

/-- Every $\theta$-Lindelöf space is mildly Lindelöf. -/
theorem IsThetaLindelofSpace.isMildlyLindelofSpace (hX : IsThetaLindelofSpace X) :
    IsMildlyLindelofSpace X :=
  fun 𝒜 h𝒜 hcov ↦ hX 𝒜 (fun A hA ↦ isThetaOpen_of_isClopen (h𝒜 A hA)) hcov

/-- Every Lindelöf space is mildly Lindelöf. -/
theorem isMildlyLindelofSpace_of_lindelofSpace [LindelofSpace X] : IsMildlyLindelofSpace X :=
  isThetaLindelofSpace_of_lindelofSpace.isMildlyLindelofSpace

omit [TopologicalSpace X] in
private lemma hurewicz_of_countable_subcover_of_card_lt_boundingNumber
    {P : Set X → Prop}
    (hL : ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, P A) → ⋃₀ 𝒜 = univ →
      ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Countable ∧ ⋃₀ ℬ = univ)
    (hcard : #X < Cardinal.lift.{u} Cardinal.boundingNumber)
    (𝒜 : ℕ → Set (Set X)) (h𝒜 : ∀ n, (∀ A ∈ 𝒜 n, P A) ∧ ⋃₀ 𝒜 n = univ) :
    ∃ ℬ : ℕ → Set (Set X), (∀ n, ℬ n ⊆ 𝒜 n ∧ (ℬ n).Finite) ∧
      ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ ℬ n := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, fun x ↦ hEmpty.elim x⟩
  · obtain ⟨x₀⟩ := hNe
    choose 𝒞 h𝒞sub h𝒞cnt h𝒞cov using fun n ↦ hL (𝒜 n) (h𝒜 n).1 (h𝒜 n).2
    have h𝒞ne : ∀ n, (𝒞 n).Nonempty := fun n ↦ by
      obtain ⟨U, hU𝒞, _⟩ := mem_sUnion.mp ((h𝒞cov n).symm ▸ mem_univ x₀)
      exact ⟨U, hU𝒞⟩
    choose A hArange using fun n ↦ (h𝒞cnt n).exists_eq_range (h𝒞ne n)
    have hex : ∀ (x : X) (n : ℕ), ∃ j : ℕ, x ∈ A n j := fun x n ↦ by
      have hx : x ∈ ⋃₀ range (A n) := by
        rw [← hArange n, h𝒞cov n]
        exact mem_univ x
      obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := mem_sUnion.mp hx
      exact ⟨j, hxj⟩
    let f : X → (ℕ → ℕ) := fun x n ↦ Nat.find (hex x n)
    obtain ⟨g, hg⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber f hcard
    refine ⟨fun n ↦ (A n) '' (Finset.range (g n + 1) : Set ℕ),
      fun n ↦ ⟨?_, ((Finset.range (g n + 1)).finite_toSet).image (A n)⟩,
      fun x ↦ (hg x).mono fun n hn ↦ ?_⟩
    · rintro _ ⟨j, _, rfl⟩
      apply h𝒞sub n
      rw [hArange n]
      exact mem_range_self j
    · refine mem_sUnion.mpr ⟨A n (f x n), ?_, Nat.find_spec (hex x n)⟩
      exact mem_image_of_mem (A n)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- Theorem 4.11: Let $X$ be a $\theta$-Lindelöf space. If the cardinality of $X$ is
strictly less than the bounding number $\mathfrak{b}$, then $X$ is $\theta$-Hurewicz. -/
theorem IsThetaLindelofSpace.isThetaHurewiczSpace_of_card_lt_boundingNumber
    (hL : IsThetaLindelofSpace X)
    (hcard : #X < Cardinal.lift.{u} Cardinal.boundingNumber) :
    IsThetaHurewiczSpace X :=
  (isThetaHurewiczSpace_iff X).mpr
    (hurewicz_of_countable_subcover_of_card_lt_boundingNumber
      ((isThetaLindelofSpace_iff X).mp hL) hcard)

/-- `Type 0` specialization of Theorem 4.11. -/
theorem IsThetaLindelofSpace.isThetaHurewiczSpace_of_card_lt_boundingNumber₀
    {X₀ : Type} [TopologicalSpace X₀] (hL : IsThetaLindelofSpace X₀)
    (hcard : #X₀ < Cardinal.boundingNumber) :
    IsThetaHurewiczSpace X₀ :=
  hL.isThetaHurewiczSpace_of_card_lt_boundingNumber (by simpa using hcard)

/-- Theorem 4.12 (line 416): Let $X$ be a mildly Lindelöf space. If the cardinality of $X$ is
strictly less than the bounding number $\mathfrak{b}$, then $X$ is mildly Hurewicz. -/
theorem IsMildlyLindelofSpace.isMildlyHurewiczSpace_of_card_lt_boundingNumber
    (hL : IsMildlyLindelofSpace X)
    (hcard : #X < Cardinal.lift.{u} Cardinal.boundingNumber) :
    IsMildlyHurewiczSpace X :=
  (isMildlyHurewiczSpace_iff X).mpr
    (hurewicz_of_countable_subcover_of_card_lt_boundingNumber
      ((isMildlyLindelofSpace_iff X).mp hL) hcard)

/-- `Type 0` specialization of Theorem 4.12. -/
theorem IsMildlyLindelofSpace.isMildlyHurewiczSpace_of_card_lt_boundingNumber₀
    {X₀ : Type} [TopologicalSpace X₀] (hL : IsMildlyLindelofSpace X₀)
    (hcard : #X₀ < Cardinal.boundingNumber) :
    IsMildlyHurewiczSpace X₀ :=
  hL.isMildlyHurewiczSpace_of_card_lt_boundingNumber (by simpa using hcard)

/-- Corollary 4.13 (line 423): Let $X \subseteq \mathbb{R}$. If $X$ is not $\theta$-Hurewicz, then
$\mathfrak{b} \le |X|$. -/
theorem boundingNumber_le_card_of_not_isThetaHurewiczSpace_real
    {X : Set ℝ} (hX : ¬ IsThetaHurewiczSpace X) :
    Cardinal.boundingNumber ≤ #X := by
  by_contra! hlt
  exact hX (isThetaLindelofSpace_of_lindelofSpace.isThetaHurewiczSpace_of_card_lt_boundingNumber₀
    hlt)

/-- Corollary 4.14 (line 427): Let $X \subseteq \mathbb{R}$. If $X$ is not mildly Hurewicz, then
$\mathfrak{b} \le |X|$. -/
theorem boundingNumber_le_card_of_not_isMildlyHurewiczSpace_real
    {X : Set ℝ} (hX : ¬ IsMildlyHurewiczSpace X) :
    Cardinal.boundingNumber ≤ #X := by
  by_contra! hlt
  exact hX (isMildlyLindelofSpace_of_lindelofSpace.isMildlyHurewiczSpace_of_card_lt_boundingNumber₀
    hlt)

end BoundingNumberThresholds

end Papers.arxiv_2307_00487
