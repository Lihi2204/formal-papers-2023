module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Xuemei Liu, "An Inexact
   Deflected Subgradient Algorithm in Infinite Dimensional spaces", arXiv:2302.02072,
   https://arxiv.org/abs/2302.02072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Analysis.NormedSpace.WeakTopology
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Extended-Real Functions and Weak-Topology Semicontinuity

This module formalizes the extended-real and weak-topology definitions and basic properties from
Section 2 of Regina S. Burachik and Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm in
Infinite Dimensional spaces"* (`arXiv:2302.02072v1`), under standard Lean axioms.

## Main declarations

* Extended-real and set preliminaries:
  `Papers.arxiv_2302_02072.effectiveDomain`, `Papers.arxiv_2302_02072.IsProper`,
  `Papers.arxiv_2302_02072.epigraph`, `Papers.arxiv_2302_02072.sublevelSet`,
  `Papers.arxiv_2302_02072.graphSet`, `Papers.arxiv_2302_02072.erealIndicator`,
  `Papers.arxiv_2302_02072.erealIndicator_of_mem`,
  `Papers.arxiv_2302_02072.erealIndicator_of_notMem`,
  `Papers.arxiv_2302_02072.erealIndicator_singleton`.
* Weak-topology closedness, openness, continuity, product topology, and semicontinuity:
  `Papers.arxiv_2302_02072.IsWeaklyClosed`, `Papers.arxiv_2302_02072.IsWeaklyOpen`,
  `Papers.arxiv_2302_02072.isWeaklyOpen_iff_isWeaklyClosed_compl`,
  `Papers.arxiv_2302_02072.IsWeakWeakContinuous`,
  `Papers.arxiv_2302_02072.IsWeakStrongContinuous`,
  `Papers.arxiv_2302_02072.IsStrongStrongContinuous`,
  `Papers.arxiv_2302_02072.IsStrongWeakContinuous`,
  `Papers.arxiv_2302_02072.weakSpaceProdHomeomorph`,
  `Papers.arxiv_2302_02072.tendsto_toWeakSpace_prod_iff`,
  `Papers.arxiv_2302_02072.IsWeakLsc`, `Papers.arxiv_2302_02072.IsWeakUsc`,
  `Papers.arxiv_2302_02072.isWeakLsc_iff_isWeaklyClosed_epigraph`,
  `Papers.arxiv_2302_02072.isWeakLsc_sublevelSet_isWeaklyClosed`,
  `Papers.arxiv_2302_02072.IsWeakLsc.add`,
  `Papers.arxiv_2302_02072.IsWeakLsc.const_mul_of_pos`,
  `Papers.arxiv_2302_02072.IsWeakLsc.const_mul_of_nonneg`,
  `Papers.arxiv_2302_02072.IsWeakUsc.iInf`.

## Source correspondence

* `main.tex`, `\label{sec:Pre}` (line 273):
  `effectiveDomain`, `IsProper`, `epigraph`, `sublevelSet`, `graphSet`, `erealIndicator`,
  `erealIndicator_singleton`.
* `main.tex`, `\label{def:w-closed set}` (Definition 2.1):
  `IsWeaklyClosed`, `IsWeaklyOpen`, `IsWeakWeakContinuous`, `IsWeakStrongContinuous`,
  `IsStrongStrongContinuous`, `IsStrongWeakContinuous`, `IsWeakLsc`, `IsWeakUsc`,
  `isWeakLsc_iff_isWeaklyClosed_epigraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology

/-! ### 1. Extended-real and set preliminaries -/

section ExtendedRealPreliminaries

variable {X Y : Type*}

/-- The effective domain $\mathrm{dom}\,g = \{x \in X : g(x) < +\infty\}$ of $g : X \to
\overline{\mathbb{R}}$. -/
def effectiveDomain (g : X → EReal) : Set X := {x : X | g x < ⊤}

/-- Definitional equality for `effectiveDomain`. -/
theorem effectiveDomain_def (g : X → EReal) : effectiveDomain g = {x : X | g x < ⊤} := by rfl

/-- Membership in `effectiveDomain g` holds if and only if `g x < ⊤`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {g : X → EReal} {x : X} : x ∈ effectiveDomain g ↔ g x < ⊤ :=
  Iff.rfl

/-- An extended-real function $g : X \to \overline{\mathbb{R}}$ is proper when $g(x) > -\infty$ for
all $x \in X$ and $\mathrm{dom}\,g \neq \emptyset$. -/
def IsProper (g : X → EReal) : Prop := (∀ x, ⊥ < g x) ∧ (effectiveDomain g).Nonempty

/-- Definitional unfolding of `IsProper`. -/
theorem isProper_def (g : X → EReal) : IsProper g ↔ (∀ x, ⊥ < g x) ∧ (effectiveDomain g).Nonempty :=
  Iff.rfl

/-- Characterization of `IsProper` via `⊥ < g x` and nonempty effective domain. -/
@[simp, grind =]
theorem isProper_iff {g : X → EReal} : IsProper g ↔ (∀ x, ⊥ < g x) ∧ (effectiveDomain g).Nonempty :=
  Iff.rfl

/-- Every value of a proper extended-real function is distinct from `⊥`. -/
theorem IsProper.ne_bot {g : X → EReal} (hg : IsProper g) (x : X) : g x ≠ ⊥ := (hg.1 x).ne'

/-- The epigraph $\mathrm{epi}\,g = \{(x, t) \in X \times \mathbb{R} : g(x) \le t\}$ of
$g : X \to \overline{\mathbb{R}}$. -/
def epigraph (g : X → EReal) : Set (X × ℝ) := {p : X × ℝ | g p.1 ≤ (p.2 : EReal)}

/-- Definitional equality for `epigraph`. -/
theorem epigraph_def (g : X → EReal) : epigraph g = {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} := by rfl

/-- Membership in `epigraph g` holds if and only if `g p.1 ≤ (p.2 : EReal)`. -/
@[simp, grind =]
theorem mem_epigraph_iff {g : X → EReal} {p : X × ℝ} : p ∈ epigraph g ↔ g p.1 ≤ (p.2 : EReal) :=
  Iff.rfl

/-- The $\alpha$-sublevel set $\mathrm{lev}_g(\alpha) = \{x \in X : g(x) \le \alpha\}$ of
$g : X \to \overline{\mathbb{R}}$ at height $\alpha \in \mathbb{R}$. -/
def sublevelSet (g : X → EReal) (α : ℝ) : Set X := {x : X | g x ≤ (α : EReal)}

/-- Definitional equality for `sublevelSet`. -/
theorem sublevelSet_def (g : X → EReal) (α : ℝ) : sublevelSet g α = {x : X | g x ≤ (α : EReal)} :=
  by rfl

/-- Membership in `sublevelSet g α` holds if and only if `g x ≤ (α : EReal)`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {g : X → EReal} {α : ℝ} {x : X} :
    x ∈ sublevelSet g α ↔ g x ≤ (α : EReal) := Iff.rfl

/-- Monotonicity of sublevel sets with respect to the threshold $\alpha$. -/
theorem sublevelSet_mono {g : X → EReal} {α β : ℝ} (hαβ : α ≤ β) :
    sublevelSet g α ⊆ sublevelSet g β :=
  fun _ hx ↦ hx.trans (EReal.coe_le_coe_iff.mpr hαβ)

/-- Every real sublevel set of $g$ is contained in its effective domain. -/
theorem sublevelSet_subset_effectiveDomain (g : X → EReal) (α : ℝ) :
    sublevelSet g α ⊆ effectiveDomain g :=
  fun _ hx ↦ lt_of_le_of_lt hx (EReal.coe_lt_top α)

/-- The graph $G(F) = \{(x, v) \in X \times Y : v = F(x)\}$ of a map $F : X \to Y$. -/
def graphSet (F : X → Y) : Set (X × Y) := {p : X × Y | p.2 = F p.1}

/-- Definitional equality for `graphSet`. -/
theorem graphSet_def (F : X → Y) : graphSet F = {p : X × Y | p.2 = F p.1} := by rfl

/-- Membership in `graphSet F` holds if and only if `p.2 = F p.1`. -/
@[simp, grind =]
theorem mem_graphSet_iff {F : X → Y} {p : X × Y} : p ∈ graphSet F ↔ p.2 = F p.1 := Iff.rfl

/-- The extended-real indicator function $\delta_C : X \to \overline{\mathbb{R}}$ of $C \subseteq
X$, taking the value $0$ on $C$ and $+\infty$ outside $C$. -/
noncomputable def erealIndicator (C : Set X) (v : X) : EReal := by
  classical exact if v ∈ C then 0 else ⊤

/-- Explicit `ite` characterization of `erealIndicator`. -/
theorem erealIndicator_def (C : Set X) (v : X) [Decidable (v ∈ C)] :
    erealIndicator C v = if v ∈ C then 0 else ⊤ := by
  unfold erealIndicator; split_ifs <;> rfl

/-- The indicator function $\delta_C(v)$ equals $0$ when $v \in C$. -/
@[simp, grind =]
theorem erealIndicator_of_mem {C : Set X} {v : X} (hv : v ∈ C) : erealIndicator C v = 0 := by
  classical simp [erealIndicator_def, hv]

/-- The indicator function $\delta_C(v)$ equals $\top$ when $v \notin C$. -/
@[simp, grind =]
theorem erealIndicator_of_notMem {C : Set X} {v : X} (hv : v ∉ C) : erealIndicator C v = ⊤ := by
  classical simp [erealIndicator_def, hv]

/-- Every value of $\delta_C$ is nonnegative. -/
theorem erealIndicator_nonneg (C : Set X) (v : X) : 0 ≤ erealIndicator C v := by
  by_cases hv : v ∈ C <;> simp [hv]

/-- No value of $\delta_C$ equals $\bot$. -/
@[simp]
theorem erealIndicator_ne_bot (C : Set X) (v : X) : erealIndicator C v ≠ ⊥ := by
  by_cases hv : v ∈ C <;> simp [hv]

/-- Every value of $\delta_C$ strictly exceeds $\bot$. -/
theorem bot_lt_erealIndicator (C : Set X) (v : X) : ⊥ < erealIndicator C v :=
  bot_lt_iff_ne_bot.mpr (erealIndicator_ne_bot C v)

/-- The effective domain of $\delta_C$ is $C$ itself. -/
@[simp, grind =]
theorem effectiveDomain_erealIndicator (C : Set X) : effectiveDomain (erealIndicator C) = C := by
  ext v; by_cases hv : v ∈ C <;> simp [hv]

/-- The indicator function $\delta_C$ is proper if and only if $C$ is nonempty. -/
theorem isProper_erealIndicator_iff {C : Set X} : IsProper (erealIndicator C) ↔ C.Nonempty := by
  simp [IsProper, bot_lt_erealIndicator]

/-- Singleton indicator evaluation $\delta_{\{z\}}(v)$: $0$ if $v = z$ and $\top$ otherwise. -/
theorem erealIndicator_singleton (z v : X) [Decidable (v = z)] :
    erealIndicator ({z} : Set X) v = if v = z then 0 else ⊤ := by
  by_cases hv : v = z <;> simp [hv]

/-- At the singleton point $z$, $\delta_{\{z\}}(z) = 0$. -/
theorem erealIndicator_singleton_self (z : X) : erealIndicator ({z} : Set X) z = 0 := by simp

end ExtendedRealPreliminaries

/-! ### 2. Weak-topology sets, continuity, product topology, and semicontinuity -/

section WeakTopologyDefinitions

variable {X Y H : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A subset $K \subseteq X$ is weakly closed when its image in `WeakSpace ℝ X` is closed. -/
def IsWeaklyClosed (K : Set X) : Prop := IsClosed (toWeakSpace ℝ X '' K)

/-- Definitional unfolding of `IsWeaklyClosed`. -/
theorem isWeaklyClosed_def (K : Set X) : IsWeaklyClosed K ↔ IsClosed (toWeakSpace ℝ X '' K) :=
  Iff.rfl

/-- Simp characterization of `IsWeaklyClosed`. -/
@[simp, grind =]
theorem isWeaklyClosed_iff {K : Set X} : IsWeaklyClosed K ↔ IsClosed (toWeakSpace ℝ X '' K) :=
  Iff.rfl

/-- A subset $U \subseteq X$ is weakly open when its image in `WeakSpace ℝ X` is open. -/
def IsWeaklyOpen (U : Set X) : Prop := IsOpen (toWeakSpace ℝ X '' U)

/-- Definitional unfolding of `IsWeaklyOpen`. -/
theorem isWeaklyOpen_def (U : Set X) : IsWeaklyOpen U ↔ IsOpen (toWeakSpace ℝ X '' U) := Iff.rfl

/-- Simp characterization of `IsWeaklyOpen`. -/
@[simp, grind =]
theorem isWeaklyOpen_iff {U : Set X} : IsWeaklyOpen U ↔ IsOpen (toWeakSpace ℝ X '' U) := Iff.rfl

/-- Equivalently, $K \subseteq X$ is weakly closed iff `(toWeakSpace ℝ X).symm ⁻¹' K` is closed. -/
theorem isWeaklyClosed_iff_isClosed_preimage_symm {K : Set X} :
    IsWeaklyClosed K ↔ IsClosed ((toWeakSpace ℝ X).symm ⁻¹' K) := by
  rw [IsWeaklyClosed, (toWeakSpace ℝ X).image_eq_preimage_symm]

/-- Equivalently, $U \subseteq X$ is weakly open iff `(toWeakSpace ℝ X).symm ⁻¹' U` is open. -/
theorem isWeaklyOpen_iff_isOpen_preimage_symm {U : Set X} :
    IsWeaklyOpen U ↔ IsOpen ((toWeakSpace ℝ X).symm ⁻¹' U) := by
  rw [IsWeaklyOpen, (toWeakSpace ℝ X).image_eq_preimage_symm]

/-- A subset $U \subseteq X$ is weakly open if and only if its complement $U^c$ is weakly closed. -/
theorem isWeaklyOpen_iff_isWeaklyClosed_compl {U : Set X} : IsWeaklyOpen U ↔ IsWeaklyClosed Uᶜ := by
  rw [isWeaklyOpen_iff_isOpen_preimage_symm, isWeaklyClosed_iff_isClosed_preimage_symm,
    preimage_compl, isClosed_compl_iff]

/-- A subset $K \subseteq X$ is weakly closed if and only if its complement $K^c$ is weakly open. -/
theorem isWeaklyClosed_iff_isWeaklyOpen_compl {K : Set X} : IsWeaklyClosed K ↔ IsWeaklyOpen Kᶜ := by
  rw [isWeaklyOpen_iff_isWeaklyClosed_compl, compl_compl]

/-- Every weakly closed set is strongly (norm) closed. -/
theorem IsWeaklyClosed.isClosed {K : Set X} (hK : IsWeaklyClosed K) : IsClosed K :=
  NormedSpace.isClosed_of_isClosed_toWeakSpace_image hK

/-- Every weakly open set is strongly (norm) open. -/
theorem IsWeaklyOpen.isOpen {U : Set X} (hU : IsWeaklyOpen U) : IsOpen U :=
  NormedSpace.isOpen_of_isOpen_toWeakSpace_image hU

/-- Binary intersection of weakly closed sets is weakly closed. -/
theorem IsWeaklyClosed.inter {K L : Set X} (hK : IsWeaklyClosed K) (hL : IsWeaklyClosed L) :
    IsWeaklyClosed (K ∩ L) := by
  rw [isWeaklyClosed_iff_isClosed_preimage_symm] at hK hL ⊢; exact hK.inter hL

/-- Arbitrary intersection of weakly closed sets is weakly closed. -/
theorem isWeaklyClosed_iInter {ι : Sort*} {K : ι → Set X} (hK : ∀ i, IsWeaklyClosed (K i)) :
    IsWeaklyClosed (⋂ i, K i) := by
  rw [isWeaklyClosed_iff_isClosed_preimage_symm, preimage_iInter]
  exact isClosed_iInter fun i ↦ isWeaklyClosed_iff_isClosed_preimage_symm.mp (hK i)

/-- Every singleton in a real normed space is weakly closed (since `WeakSpace ℝ E` is $T_2$). -/
theorem isWeaklyClosed_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    IsWeaklyClosed ({z} : Set E) := by
  rw [IsWeaklyClosed, image_singleton]; exact isClosed_singleton

/-- A map $h : X \to H$ is weak-weak continuous when $h^{-1}(U)$ is weakly open in $X$ for every
weakly open subset $U \subseteq H$. -/
def IsWeakWeakContinuous (h : X → H) : Prop := ∀ U : Set H, IsWeaklyOpen U → IsWeaklyOpen (h ⁻¹' U)

/-- Definitional unfolding of `IsWeakWeakContinuous`. -/
theorem isWeakWeakContinuous_def (h : X → H) :
    IsWeakWeakContinuous h ↔ ∀ U : Set H, IsWeaklyOpen U → IsWeaklyOpen (h ⁻¹' U) := Iff.rfl

/-- Characterization of `IsWeakWeakContinuous h` as continuity between `WeakSpace ℝ X` and
`WeakSpace ℝ H`. -/
@[simp, grind =]
theorem isWeakWeakContinuous_iff_continuous {h : X → H} :
    IsWeakWeakContinuous h ↔
      Continuous (fun w : WeakSpace ℝ X ↦ toWeakSpace ℝ H (h ((toWeakSpace ℝ X).symm w))) := by
  rw [IsWeakWeakContinuous, continuous_def]
  refine ⟨fun hh V hV ↦ ?_, fun hcont U hU ↦ ?_⟩
  · have hU : IsWeaklyOpen (toWeakSpace ℝ H ⁻¹' V) := by
      rw [IsWeaklyOpen, (toWeakSpace ℝ H).surjective.image_preimage]; exact hV
    exact isWeaklyOpen_iff_isOpen_preimage_symm.mp (hh _ hU)
  · rw [isWeaklyOpen_iff_isOpen_preimage_symm]
    have heq : (toWeakSpace ℝ X).symm ⁻¹' (h ⁻¹' U) =
        (fun w : WeakSpace ℝ X ↦ toWeakSpace ℝ H (h ((toWeakSpace ℝ X).symm w))) ⁻¹'
          (toWeakSpace ℝ H '' U) := by
      ext w; simp [(toWeakSpace ℝ H).injective.eq_iff]
    exact heq ▸ hcont _ hU

/-- Weak-weak continuity pulls back weakly closed sets to weakly closed sets. -/
theorem IsWeakWeakContinuous.preimage_isWeaklyClosed {h : X → H} (hh : IsWeakWeakContinuous h)
    {K : Set H} (hK : IsWeaklyClosed K) : IsWeaklyClosed (h ⁻¹' K) := by
  rw [isWeaklyClosed_iff_isWeaklyOpen_compl] at hK ⊢; exact hh Kᶜ hK

/-- Every continuous linear map $L : X \toL[\mathbb{R}] H$ is weak-weak continuous. -/
theorem isWeakWeakContinuous_clm (L : X →L[ℝ] H) : IsWeakWeakContinuous L :=
  isWeakWeakContinuous_iff_continuous.mpr (WeakSpace.map L).continuous

omit [NormedSpace ℝ H] in
/-- A map $h : X \to H$ is weak-strong continuous when $h^{-1}(U)$ is weakly open in $X$ for every
norm-open subset $U \subseteq H$. -/
def IsWeakStrongContinuous (h : X → H) : Prop := ∀ U : Set H, IsOpen U → IsWeaklyOpen (h ⁻¹' U)

omit [NormedSpace ℝ H] in
/-- Definitional unfolding of `IsWeakStrongContinuous`. -/
theorem isWeakStrongContinuous_def (h : X → H) :
    IsWeakStrongContinuous h ↔ ∀ U : Set H, IsOpen U → IsWeaklyOpen (h ⁻¹' U) := Iff.rfl

omit [NormedSpace ℝ H] in
/-- Characterization of `IsWeakStrongContinuous h` as continuity from `WeakSpace ℝ X` to $H$. -/
@[simp, grind =]
theorem isWeakStrongContinuous_iff_continuous {h : X → H} :
    IsWeakStrongContinuous h ↔
      Continuous (fun w : WeakSpace ℝ X ↦ h ((toWeakSpace ℝ X).symm w)) := by
  rw [IsWeakStrongContinuous, continuous_def]
  exact ⟨fun hh U hU ↦ isWeaklyOpen_iff_isOpen_preimage_symm.mp (hh U hU),
    fun hcont U hU ↦ isWeaklyOpen_iff_isOpen_preimage_symm.mpr (hcont U hU)⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ H] in
/-- A map $h : X \to H$ is strong-strong continuous when $h^{-1}(U)$ is norm-open in $X$ for every
norm-open subset $U \subseteq H$. -/
def IsStrongStrongContinuous (h : X → H) : Prop := ∀ U : Set H, IsOpen U → IsOpen (h ⁻¹' U)

omit [NormedSpace ℝ X] [NormedSpace ℝ H] in
/-- Definitional unfolding of `IsStrongStrongContinuous`. -/
theorem isStrongStrongContinuous_def (h : X → H) :
    IsStrongStrongContinuous h ↔ ∀ U : Set H, IsOpen U → IsOpen (h ⁻¹' U) := Iff.rfl

omit [NormedSpace ℝ X] [NormedSpace ℝ H] in
/-- Strong-strong continuity coincides with standard norm `Continuous h`. -/
@[simp, grind =]
theorem isStrongStrongContinuous_iff_continuous {h : X → H} :
    IsStrongStrongContinuous h ↔ Continuous h := continuous_def.symm

omit [NormedSpace ℝ X] in
/-- A map $h : X \to H$ is strong-weak continuous when $h^{-1}(U)$ is norm-open in $X$ for every
weakly open subset $U \subseteq H$. -/
def IsStrongWeakContinuous (h : X → H) : Prop := ∀ U : Set H, IsWeaklyOpen U → IsOpen (h ⁻¹' U)

omit [NormedSpace ℝ X] in
/-- Definitional unfolding of `IsStrongWeakContinuous`. -/
theorem isStrongWeakContinuous_def (h : X → H) :
    IsStrongWeakContinuous h ↔ ∀ U : Set H, IsWeaklyOpen U → IsOpen (h ⁻¹' U) := Iff.rfl

omit [NormedSpace ℝ X] in
/-- Characterization of `IsStrongWeakContinuous h` as continuity from $X$ to `WeakSpace ℝ H`. -/
@[simp, grind =]
theorem isStrongWeakContinuous_iff_continuous {h : X → H} :
    IsStrongWeakContinuous h ↔ Continuous (fun x : X ↦ toWeakSpace ℝ H (h x)) := by
  rw [IsStrongWeakContinuous, continuous_def]
  refine ⟨fun hh V hV ↦ ?_, fun hcont U hU ↦ ?_⟩
  · have hU : IsWeaklyOpen (toWeakSpace ℝ H ⁻¹' V) := by
      rw [IsWeaklyOpen, (toWeakSpace ℝ H).surjective.image_preimage]; exact hV
    exact hh _ hU
  · have heq : h ⁻¹' U = (fun x : X ↦ toWeakSpace ℝ H (h x)) ⁻¹' (toWeakSpace ℝ H '' U) := by
      ext x; simp [(toWeakSpace ℝ H).injective.eq_iff]
    exact heq ▸ hcont _ hU

/-- Every weak-strong continuous map is weak-weak continuous. -/
theorem IsWeakStrongContinuous.isWeakWeakContinuous {h : X → H}
    (hh : IsWeakStrongContinuous h) : IsWeakWeakContinuous h := fun U hU ↦ hh U hU.isOpen

omit [NormedSpace ℝ H] in
/-- Every weak-strong continuous map is norm continuous. -/
theorem IsWeakStrongContinuous.continuous {h : X → H} (hh : IsWeakStrongContinuous h) :
    Continuous h := isStrongStrongContinuous_iff_continuous.mp fun U hU ↦ (hh U hU).isOpen

/-- Every weak-weak continuous map is strong-weak continuous. -/
theorem IsWeakWeakContinuous.isStrongWeakContinuous {h : X → H}
    (hh : IsWeakWeakContinuous h) : IsStrongWeakContinuous h := fun U hU ↦ (hh U hU).isOpen

omit [NormedSpace ℝ X] in
/-- Every norm-continuous map is strong-weak continuous. -/
theorem IsStrongStrongContinuous.isStrongWeakContinuous {h : X → H}
    (hh : IsStrongStrongContinuous h) : IsStrongWeakContinuous h := fun U hU ↦ hh U hU.isOpen

variable (X Y) in
/-- Canonical homeomorphism between the weak topology on a product `WeakSpace ℝ (X × Y)` and the
product of weak topologies `WeakSpace ℝ X × WeakSpace ℝ Y`. -/
noncomputable def weakSpaceProdHomeomorph :
    WeakSpace ℝ (X × Y) ≃ₜ WeakSpace ℝ X × WeakSpace ℝ Y where
  toFun w :=
    (toWeakSpace ℝ X ((toWeakSpace ℝ (X × Y)).symm w).1,
     toWeakSpace ℝ Y ((toWeakSpace ℝ (X × Y)).symm w).2)
  invFun p := toWeakSpace ℝ (X × Y) ((toWeakSpace ℝ X).symm p.1, (toWeakSpace ℝ Y).symm p.2)
  left_inv w := by simp
  right_inv p := by ext <;> simp
  continuous_toFun :=
    (WeakSpace.map (ContinuousLinearMap.fst ℝ X Y)).continuous.prodMk
      (WeakSpace.map (ContinuousLinearMap.snd ℝ X Y)).continuous
  continuous_invFun := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f ↦ ?_
    let f₁ : StrongDual ℝ X := f.comp (ContinuousLinearMap.inl ℝ X Y)
    let f₂ : StrongDual ℝ Y := f.comp (ContinuousLinearMap.inr ℝ X Y)
    have hdecomp :
        (fun p : WeakSpace ℝ X × WeakSpace ℝ Y ↦
          f ((toWeakSpace ℝ X).symm p.1, (toWeakSpace ℝ Y).symm p.2)) =
        (fun p : WeakSpace ℝ X × WeakSpace ℝ Y ↦
          f₁ ((toWeakSpace ℝ X).symm p.1) + f₂ ((toWeakSpace ℝ Y).symm p.2)) := by
      ext ⟨w₁, w₂⟩
      have hpair : ((toWeakSpace ℝ X).symm w₁, (toWeakSpace ℝ Y).symm w₂) =
          ContinuousLinearMap.inl ℝ X Y ((toWeakSpace ℝ X).symm w₁) +
          ContinuousLinearMap.inr ℝ X Y ((toWeakSpace ℝ Y).symm w₂) := by ext <;> simp
      change f ((toWeakSpace ℝ X).symm w₁, (toWeakSpace ℝ Y).symm w₂) = _
      rw [hpair, map_add]; rfl
    change Continuous (fun p : WeakSpace ℝ X × WeakSpace ℝ Y ↦
      f ((toWeakSpace ℝ X).symm p.1, (toWeakSpace ℝ Y).symm p.2))
    rw [hdecomp]
    exact ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip f₁).comp continuous_fst).add
      ((WeakBilin.eval_continuous (topDualPairing ℝ Y).flip f₂).comp continuous_snd)

/-- Forward evaluation of `weakSpaceProdHomeomorph`. -/
@[simp, grind =]
theorem weakSpaceProdHomeomorph_apply (w : WeakSpace ℝ (X × Y)) :
    weakSpaceProdHomeomorph X Y w =
      (toWeakSpace ℝ X ((toWeakSpace ℝ (X × Y)).symm w).1,
       toWeakSpace ℝ Y ((toWeakSpace ℝ (X × Y)).symm w).2) := by rfl

/-- Forward evaluation of `weakSpaceProdHomeomorph` on `toWeakSpace ℝ (X × Y) p`. -/
theorem weakSpaceProdHomeomorph_apply_toWeakSpace (p : X × Y) :
    weakSpaceProdHomeomorph X Y (toWeakSpace ℝ (X × Y) p) =
      (toWeakSpace ℝ X p.1, toWeakSpace ℝ Y p.2) := by simp

/-- Inverse evaluation of `weakSpaceProdHomeomorph`. -/
@[simp, grind =]
theorem weakSpaceProdHomeomorph_symm_apply (p : WeakSpace ℝ X × WeakSpace ℝ Y) :
    (weakSpaceProdHomeomorph X Y).symm p =
      toWeakSpace ℝ (X × Y) ((toWeakSpace ℝ X).symm p.1, (toWeakSpace ℝ Y).symm p.2) := by rfl

/-- A family in `X × Y` converges weakly if and only if both components converge weakly. -/
theorem tendsto_toWeakSpace_prod_iff {α : Type*} {l : Filter α} {u : α → X × Y} {p : X × Y} :
    Tendsto (fun i ↦ toWeakSpace ℝ (X × Y) (u i)) l (𝓝 (toWeakSpace ℝ (X × Y) p)) ↔
      Tendsto (fun i ↦ toWeakSpace ℝ X (u i).1) l (𝓝 (toWeakSpace ℝ X p.1)) ∧
        Tendsto (fun i ↦ toWeakSpace ℝ Y (u i).2) l (𝓝 (toWeakSpace ℝ Y p.2)) := by
  have hind := (weakSpaceProdHomeomorph X Y).isInducing.tendsto_nhds_iff
    (f := fun i ↦ toWeakSpace ℝ (X × Y) (u i)) (l := l) (y := toWeakSpace ℝ (X × Y) p)
  rw [hind]
  simp only [Function.comp_def, weakSpaceProdHomeomorph_apply_toWeakSpace, nhds_prod_eq,
    tendsto_prod_iff']

/-- An extended-real function $\varphi : X \to \overline{\mathbb{R}}$ is weakly lower
semicontinuous (`IsWeakLsc`) when it is lower semicontinuous with respect to `WeakSpace ℝ X`. -/
def IsWeakLsc (φ : X → EReal) : Prop :=
  LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w))

/-- Definitional unfolding of `IsWeakLsc`. -/
theorem isWeakLsc_def (φ : X → EReal) :
    IsWeakLsc φ ↔ LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
  Iff.rfl

/-- Simp characterization of `IsWeakLsc`. -/
@[simp, grind =]
theorem isWeakLsc_iff {φ : X → EReal} :
    IsWeakLsc φ ↔ LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
  Iff.rfl

/-- An extended-real function $\varphi : X \to \overline{\mathbb{R}}$ is weakly upper
semicontinuous (`IsWeakUsc`) when it is upper semicontinuous with respect to `WeakSpace ℝ X`. -/
def IsWeakUsc (φ : X → EReal) : Prop :=
  UpperSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w))

/-- Definitional unfolding of `IsWeakUsc`. -/
theorem isWeakUsc_def (φ : X → EReal) :
    IsWeakUsc φ ↔ UpperSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
  Iff.rfl

/-- Simp characterization of `IsWeakUsc`. -/
@[simp, grind =]
theorem isWeakUsc_iff {φ : X → EReal} :
    IsWeakUsc φ ↔ UpperSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
  Iff.rfl

/-- Negation exchanges weak upper semicontinuity and weak lower semicontinuity. -/
theorem isWeakLsc_neg_iff {φ : X → EReal} : IsWeakLsc (fun x ↦ -φ x) ↔ IsWeakUsc φ := by
  have hanti : Antitone (fun z : EReal ↦ -z) := fun _ _ h ↦ EReal.neg_le_neg_iff.mpr h
  refine ⟨fun h ↦ ?_, fun h ↦ continuous_neg.comp_upperSemicontinuous_antitone h hanti⟩
  simpa only [IsWeakUsc, Function.comp_def, neg_neg] using
    continuous_neg.comp_lowerSemicontinuous_antitone h hanti

/-- Negation exchanges weak lower semicontinuity and weak upper semicontinuity. -/
theorem isWeakUsc_neg_iff {φ : X → EReal} : IsWeakUsc (fun x ↦ -φ x) ↔ IsWeakLsc φ := by
  rw [← isWeakLsc_neg_iff]; simp only [neg_neg]

/-- Every weakly lower semicontinuous function is strongly (norm) lower semicontinuous. -/
theorem IsWeakLsc.lowerSemicontinuous {φ : X → EReal} (hφ : IsWeakLsc φ) :
    LowerSemicontinuous φ := by
  simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, LinearEquiv.symm_apply_apply] using
    hφ.comp (toWeakSpaceCLM ℝ X).continuous

/-- Every weakly upper semicontinuous function is strongly (norm) upper semicontinuous. -/
theorem IsWeakUsc.upperSemicontinuous {φ : X → EReal} (hφ : IsWeakUsc φ) :
    UpperSemicontinuous φ := by
  simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, LinearEquiv.symm_apply_apply] using
    hφ.comp (toWeakSpaceCLM ℝ X).continuous

/-- Every weakly lower semicontinuous function is sequentially weakly lower semicontinuous:
whenever $u_n \rightharpoonup x$ in `WeakSpace ℝ X`, $\varphi(x) \le \liminf_n \varphi(u_n)$. -/
theorem IsWeakLsc.le_liminf_of_tendsto {φ : X → EReal} (hφ : IsWeakLsc φ) {u : ℕ → X} {x : X}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    φ x ≤ liminf (fun n ↦ φ (u n)) atTop :=
  (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
    (TauCeti.isWeakSeqLowerSemicontinuous_of_weakSpace hφ)) hlim

/-- Every real sublevel set $\mathrm{lev}_\varphi(\alpha)$ of a weakly lower semicontinuous
function $\varphi$ is weakly closed. -/
theorem isWeakLsc_sublevelSet_isWeaklyClosed {φ : X → EReal} (hφ : IsWeakLsc φ) (α : ℝ) :
    IsWeaklyClosed (sublevelSet φ α) :=
  isWeaklyClosed_iff_isClosed_preimage_symm.mpr (hφ.isClosed_preimage (α : EReal))

/-- Epigraph characterization of weak lower semicontinuity: $\varphi : X \to \overline{\mathbb{R}}$
is weakly lower semicontinuous if and only if its epigraph $\mathrm{epi}\,\varphi \subseteq
X \times \mathbb{R}$ is weakly closed. -/
theorem isWeakLsc_iff_isWeaklyClosed_epigraph {φ : X → EReal} :
    IsWeakLsc φ ↔ IsWeaklyClosed (epigraph φ) := by
  let ψ : WeakSpace ℝ X → EReal := fun w ↦ φ ((toWeakSpace ℝ X).symm w)
  let e : (WeakSpace ℝ X × ℝ) ≃ₜ WeakSpace ℝ (X × ℝ) :=
    (Homeomorph.prodCongr (Homeomorph.refl (WeakSpace ℝ X))
      (NormedSpace.toWeakSpaceHomeomorph ℝ)).trans (weakSpaceProdHomeomorph X ℝ).symm
  have himg : toWeakSpace ℝ (X × ℝ) '' epigraph φ = e '' {p : WeakSpace ℝ X × ℝ | ψ p.1 ≤ p.2} := by
    ext w; constructor
    · rintro ⟨⟨x, t⟩, hxt, rfl⟩; exact ⟨(toWeakSpace ℝ X x, t), by simpa [ψ] using hxt, by simp [e]⟩
    · rintro ⟨⟨w₁, t⟩, hw₁t, rfl⟩; exact ⟨((toWeakSpace ℝ X).symm w₁, t), hw₁t, by simp [e]⟩
  rw [IsWeaklyClosed, himg, e.isClosed_image]
  refine ⟨fun hφ ↦ hφ.isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)), fun hepi ↦ ?_⟩
  rw [IsWeakLsc, lowerSemicontinuous_iff_isClosed_preimage]
  intro y; induction y with
  | top =>
    have huniv : ψ ⁻¹' Iic ⊤ = univ := by ext; simp
    exact huniv ▸ isClosed_univ
  | coe r => exact hepi.preimage (continuous_id.prodMk continuous_const)
  | bot =>
    have hbot : ψ ⁻¹' Iic ⊥ =
        ⋂ n : ℕ, (fun w : WeakSpace ℝ X ↦ (w, -(n : ℝ))) ⁻¹'
          {p : WeakSpace ℝ X × ℝ | ψ p.1 ≤ p.2} := by
      ext w; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hw _ ↦ hw ▸ bot_le, fun hw ↦ ?_⟩
      induction hψw : ψ w with
      | bot => rfl
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        linarith [EReal.coe_le_coe_iff.mp (hψw ▸ hw n)]
      | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (-(0 : ℕ) : ℝ)) (hψw ▸ hw 0))
    exact hbot ▸ isClosed_iInter fun n ↦ hepi.preimage (continuous_id.prodMk continuous_const)

/-- Characterization of weak closedness via weak lower semicontinuity of the extended-real
indicator $\delta_K$. -/
theorem isWeaklyClosed_iff_isWeakLsc_erealIndicator {K : Set X} :
    IsWeaklyClosed K ↔ IsWeakLsc (erealIndicator K) := by
  rw [isWeaklyClosed_iff_isClosed_preimage_symm, IsWeakLsc,
    lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun hK y ↦ ?_, fun hlsc ↦ ?_⟩
  · induction y with
    | top =>
      have huniv : (fun w : WeakSpace ℝ X ↦ erealIndicator K ((toWeakSpace ℝ X).symm w)) ⁻¹'
          Iic ⊤ = univ := by ext; simp
      exact huniv ▸ isClosed_univ
    | bot =>
      have hempty : (fun w : WeakSpace ℝ X ↦ erealIndicator K ((toWeakSpace ℝ X).symm w)) ⁻¹'
          Iic ⊥ = ∅ := by ext w; simp
      exact hempty ▸ isClosed_empty
    | coe r =>
      by_cases hr : 0 ≤ r
      · have heq : (fun w : WeakSpace ℝ X ↦ erealIndicator K ((toWeakSpace ℝ X).symm w)) ⁻¹'
            Iic (r : EReal) = (toWeakSpace ℝ X).symm ⁻¹' K := by
          ext w; by_cases hw : (toWeakSpace ℝ X).symm w ∈ K <;> simp [hw, hr]
        exact heq ▸ hK
      · have hempty : (fun w : WeakSpace ℝ X ↦ erealIndicator K ((toWeakSpace ℝ X).symm w)) ⁻¹'
            Iic (r : EReal) = ∅ := by
          ext w; by_cases hw : (toWeakSpace ℝ X).symm w ∈ K
          · simp only [mem_preimage, mem_Iic, erealIndicator_of_mem hw, EReal.coe_nonneg,
              mem_empty_iff_false, iff_false]; exact hr
          · simp [hw]
        exact hempty ▸ isClosed_empty
  · have heq : (fun w : WeakSpace ℝ X ↦ erealIndicator K ((toWeakSpace ℝ X).symm w)) ⁻¹' Iic 0 =
        (toWeakSpace ℝ X).symm ⁻¹' K := by
      ext w; by_cases hw : (toWeakSpace ℝ X).symm w ∈ K <;> simp [hw]
    exact heq ▸ hlsc (0 : EReal)

/-- Constant extended-real functions are weakly lower semicontinuous. -/
theorem isWeakLsc_const (c : EReal) : IsWeakLsc (fun _ : X ↦ c) := lowerSemicontinuous_const

/-- Constant extended-real functions are weakly upper semicontinuous. -/
theorem isWeakUsc_const (c : EReal) : IsWeakUsc (fun _ : X ↦ c) := upperSemicontinuous_const

/-- Every continuous linear functional $\ell \in X^*$, coerced to `EReal`, is weakly lower
semicontinuous. -/
theorem isWeakLsc_coe_strongDual (ℓ : StrongDual ℝ X) : IsWeakLsc (fun x : X ↦ (ℓ x : EReal)) :=
  (continuous_coe_real_ereal.comp
    (WeakBilin.eval_continuous (topDualPairing ℝ X).flip ℓ)).lowerSemicontinuous

/-- Every continuous linear functional $\ell \in X^*$, coerced to `EReal`, is weakly upper
semicontinuous. -/
theorem isWeakUsc_coe_strongDual (ℓ : StrongDual ℝ X) : IsWeakUsc (fun x : X ↦ (ℓ x : EReal)) :=
  (continuous_coe_real_ereal.comp
    (WeakBilin.eval_continuous (topDualPairing ℝ X).flip ℓ)).upperSemicontinuous

/-- Precomposing a weakly lower semicontinuous function with a weak-weak continuous map preserves
weak lower semicontinuity. -/
theorem IsWeakLsc.comp_isWeakWeakContinuous {ψ : H → EReal} (hψ : IsWeakLsc ψ)
    {h : X → H} (hh : IsWeakWeakContinuous h) : IsWeakLsc (fun x ↦ ψ (h x)) := by
  simpa only [IsWeakLsc, Function.comp_def, LinearEquiv.symm_apply_apply] using
    hψ.comp (isWeakWeakContinuous_iff_continuous.mp hh)

/-- Pointwise addition of weakly lower semicontinuous functions is weakly lower semicontinuous
unconditionally in `EReal` (where `⊥ + ⊤ = ⊥`). -/
theorem IsWeakLsc.add {φ ψ : X → EReal} (hφ : IsWeakLsc φ) (hψ : IsWeakLsc ψ) :
    IsWeakLsc (fun x ↦ φ x + ψ x) := by
  intro w b hb
  by_cases h1 : φ ((toWeakSpace ℝ X).symm w) = ⊥
  · simp [h1] at hb
  by_cases h2 : ψ ((toWeakSpace ℝ X).symm w) = ⊥
  · simp [h2] at hb
  exact (LowerSemicontinuousAt.add' (hφ w) (hψ w)
    (EReal.continuousAt_add (.inr h2) (.inl h1))) b hb

/-- Positive real scalar multiplication preserves weak lower semicontinuity. -/
theorem IsWeakLsc.const_mul_of_pos {φ : X → EReal} (hφ : IsWeakLsc φ) {c : ℝ} (hc : 0 < c) :
    IsWeakLsc (fun x ↦ (c : EReal) * φ x) := by
  have hcont : Continuous (fun z : EReal ↦ (c : EReal) * z) :=
    continuous_iff_continuousAt.mpr fun z ↦ by
      have hc0 : (c : EReal) ≠ 0 := EReal.coe_ne_zero.mpr hc.ne'
      exact (EReal.continuousAt_mul (.inl hc0) (.inl hc0)
        (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).comp
        (continuousAt_const.prodMk continuousAt_id)
  exact hcont.comp_lowerSemicontinuous hφ fun _ _ h ↦
    mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)

/-- Nonnegative real scalar multiplication preserves weak lower semicontinuity. -/
theorem IsWeakLsc.const_mul_of_nonneg {φ : X → EReal} (hφ : IsWeakLsc φ) {c : ℝ} (hc : 0 ≤ c) :
    IsWeakLsc (fun x ↦ (c : EReal) * φ x) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using isWeakLsc_const (0 : EReal)
  · exact hφ.const_mul_of_pos hc_pos

/-- Arbitrary indexed pointwise supremum preserves weak lower semicontinuity. -/
theorem IsWeakLsc.iSup {ι : Sort*} {φ : ι → X → EReal} (hφ : ∀ i, IsWeakLsc (φ i)) :
    IsWeakLsc (fun x ↦ ⨆ i, φ i x) := lowerSemicontinuous_iSup hφ

/-- Arbitrary indexed pointwise infimum preserves weak upper semicontinuity. -/
theorem IsWeakUsc.iInf {ι : Sort*} {φ : ι → X → EReal} (hφ : ∀ i, IsWeakUsc (φ i)) :
    IsWeakUsc (fun x ↦ ⨅ i, φ i x) := upperSemicontinuous_iInf hφ

end WeakTopologyDefinitions

end Papers.arxiv_2302_02072
