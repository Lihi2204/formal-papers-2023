module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Amartya Goswami, "Terminal spaces of monoids", arXiv:2304.11746,
   https://arxiv.org/abs/2304.11746, Commun. Korean Math. Soc. 39(1) (2024), 259-266.
   Original paper copyright (c) 2023 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Topology.Sets.CechClosure
public import Papers.arxiv_2304_11746.Ideals

import Mathlib.Topology.Inseparable

/-!
# Terminal Spaces and the Hull-Kernel Closure Operator

This module defines the terminal space `TerminalSpace M` ($\mathcal{S}(M)$) of strongly
irreducible ideals of a commutative monoid `M`, together with the kernel operator $\mathcal{K}$,
the hull operator $\mathcal{H}$, and the hull-kernel closure operator $\mathcal{HK}$, proving that
$\mathcal{HK}$ is a Kuratowski closure operator and endowing `TerminalSpace M` with the induced
Zariski (hull-kernel) topology via `TopologicalSpace.cechClosureTopology`.

All declarations are isolated inside `namespace Papers.arxiv_2304_11746`.

## Main declarations

- `Papers.arxiv_2304_11746.TerminalSpace`: the space $\mathcal{S}(M)$ of strongly irreducible
  ideals of `M`, with `nonunitsPoint`, `botPoint`, and `Nonempty (TerminalSpace M)`.
- `Papers.arxiv_2304_11746.kernel`: the intersection $\mathcal{K}(X) = \bigcap_{I \in X} I$.
- `Papers.arxiv_2304_11746.idealHull`, `Papers.arxiv_2304_11746.hull`: the hull loci
  $\mathcal{H}(I) = \{J \in \mathcal{S}(M) \mid I \subseteq J\}$ and $\mathcal{H}(S)$.
- `Papers.arxiv_2304_11746.hkClosure`: the hull-kernel operator $\mathcal{HK}(X)$.
- `Papers.arxiv_2304_11746.isKuratowskiClosureOp_hkClosure`: `hkClosure` satisfies the four
  Kuratowski closure axioms.
- `Papers.arxiv_2304_11746.hkClosureOn`,
  `Papers.arxiv_2304_11746.isKuratowskiClosureOp_hkClosureOn_of_forall`,
  `Papers.arxiv_2304_11746.isKuratowskiClosureOp_hkClosureOn_iff`,
  `Papers.arxiv_2304_11746.isKuratowskiClosureOp_hkClosureOn_iff_of_terminalSpace_subset`:
  the sufficient condition, exact repaired characterization, and maximal-class characterization
  for $\mathcal{HK}$ on a subclass $\mathcal{F}$ of ideals.
- `Papers.arxiv_2304_11746.instTopologicalSpaceTerminalSpace`: the Zariski topology on
  `TerminalSpace M`, together with `isClosed_iff`, `closure_eq_hkClosure`, and valid/repaired
  properties of `hkClosure`.

## Source correspondence

- `main.tex` (`arXiv:2304.11746`), Section 2: Equation (2.1)
  (, lines 83--90), Theorem (, lines 93--105), Proposition
  (lines 118--123), and Lemma (, lines 127--141).

## Formalization Notes

- In Theorem (, line 94), the hypothesis says "Let $M$ be a module" (typo for monoid).
- In Proposition (lines 118--123), the forward implication fails for general subclasses
  $\mathcal{F}$ (counterexample in `Papers.arxiv_2304_11746.Errata`). The reverse implication
  and repaired characterizations are proved here.
- In Lemma (, lines 127--141): item (1) applies $\mathcal{HK}$ to $M$ rather than
  $\mathcal{H}(M)$ (`idealHull ⊤ = ∅`); item (3) writes $\mathcal{HK}(X) \cup \mathcal{HK}(X') =
  \mathcal{HK}(X \cap X')$ (typo for $X \cup X'$, with $\subseteq$ for $X \cap X'$); item (4)
  asserts $\bigcap_\lambda \mathcal{HK}(X_\lambda) = \mathcal{HK}(\bigcap_\lambda X_\lambda)$
  (only $\supseteq$ holds in general); item (5) reverses the inclusions
  $\mathcal{H}(\sqrt{\langle S \rangle}) \subseteq \mathcal{H}(\langle S \rangle) =
  \mathcal{H}(S)$. Counterexamples to the literal statements are formalized in
  `Papers.arxiv_2304_11746.Errata`.
-/

namespace Papers.arxiv_2304_11746

open Set TopologicalSpace
open scoped Papers.arxiv_2304_11746

section Structure

@[expose] public section

/-- The terminal space $\mathcal{S}(M)$ of all strongly irreducible ideals of a commutative monoid
`M`, to be endowed with the Zariski (hull-kernel) topology. -/
@[ext]
structure TerminalSpace (M : Type*) [CommMonoid M] where
  /-- The underlying strongly irreducible ideal of `M`. -/
  asIdeal : SemigroupIdeal M
  /-- Proof that `asIdeal` is strongly irreducible in `SemigroupIdeal M`. -/
  isStronglyIrreducible : IsStronglyIrreducibleIdeal asIdeal

end

end Structure

public section

section Points

/-- Injectivity of `TerminalSpace.asIdeal`. -/
theorem asIdeal_injective {M : Type*} [CommMonoid M] :
    Function.Injective (TerminalSpace.asIdeal (M := M)) :=
  fun _ _ h ↦ TerminalSpace.ext h

/-- Every point of `TerminalSpace M` is a proper ideal of `M`. -/
theorem TerminalSpace.ne_top {M : Type*} [CommMonoid M] (I : TerminalSpace M) :
    I.asIdeal ≠ ⊤ :=
  I.isStronglyIrreducible.ne_top

section ExplicitPoints

variable (M : Type*) [CommMonoid M]

/-- The canonical point of `TerminalSpace M` given by `nonunitsIdeal M`. -/
def nonunitsPoint : TerminalSpace M where
  asIdeal := nonunitsIdeal M
  isStronglyIrreducible := isMaximalIdeal_nonunitsIdeal.isStronglyIrreducible

/-- Definitional equality for `(nonunitsPoint M).asIdeal`. -/
@[simp]
theorem nonunitsPoint_asIdeal : (nonunitsPoint M).asIdeal = nonunitsIdeal M := by rfl

/-- The canonical point of `TerminalSpace M` given by the empty ideal `⊥`. -/
def botPoint : TerminalSpace M where
  asIdeal := ⊥
  isStronglyIrreducible := isStronglyIrreducibleIdeal_bot

/-- Definitional equality for `(botPoint M).asIdeal`. -/
@[simp]
theorem botPoint_asIdeal : (botPoint M).asIdeal = ⊥ := by rfl

end ExplicitPoints

/-- Every strongly irreducible ideal of `M` is contained in `nonunitsPoint M`. -/
theorem TerminalSpace.le_nonunitsPoint {M : Type*} [CommMonoid M] (I : TerminalSpace M) :
    I.asIdeal ≤ (nonunitsPoint M).asIdeal :=
  nonunitsPoint_asIdeal (M := M) ▸ le_nonunitsIdeal_of_ne_top I.ne_top

/-- Every terminal space `TerminalSpace M` is nonempty, witnessed by `nonunitsPoint M`. -/
instance instNonemptyTerminalSpace {M : Type*} [CommMonoid M] : Nonempty (TerminalSpace M) :=
  ⟨nonunitsPoint M⟩

end Points

section KernelAndHull

variable {M : Type*} [CommMonoid M]

/-- The kernel $\mathcal{K}(X) = \bigcap_{I \in X} I$ of a subset `X` of `TerminalSpace M`. -/
def kernel (X : Set (TerminalSpace M)) : SemigroupIdeal M :=
  ⨅ I ∈ X, I.asIdeal

/-- Definitional unfolding of `kernel`. -/
theorem kernel_def (X : Set (TerminalSpace M)) : kernel X = ⨅ I ∈ X, I.asIdeal := by rfl

/-- Membership characterization for `kernel X`. -/
@[simp, grind =]
theorem mem_kernel_iff {X : Set (TerminalSpace M)} {m : M} :
    m ∈ kernel X ↔ ∀ I ∈ X, m ∈ I.asIdeal := by
  rw [kernel_def]
  simp

/-- If `I ∈ X`, then `kernel X ≤ I.asIdeal`. -/
theorem kernel_le_of_mem {X : Set (TerminalSpace M)} {I : TerminalSpace M} (hI : I ∈ X) :
    kernel X ≤ I.asIdeal :=
  fun _ hm ↦ (mem_kernel_iff.mp hm) I hI

/-- Inclusion characterization for `kernel X`: `J ≤ kernel X ↔ ∀ I ∈ X, J ≤ I.asIdeal`. -/
theorem le_kernel_iff {J : SemigroupIdeal M} {X : Set (TerminalSpace M)} :
    J ≤ kernel X ↔ ∀ I ∈ X, J ≤ I.asIdeal :=
  ⟨fun h _ hI ↦ h.trans (kernel_le_of_mem hI),
    fun h _ hm ↦ mem_kernel_iff.mpr fun I hI ↦ h I hI hm⟩

/-- The kernel of the empty set of `TerminalSpace M` is `⊤`. -/
@[simp]
theorem kernel_empty : kernel (∅ : Set (TerminalSpace M)) = ⊤ :=
  eq_top_iff.mpr (le_kernel_iff.mpr fun _ h ↦ h.elim)

/-- The kernel of a singleton `{I}` is `I.asIdeal`. -/
@[simp]
theorem kernel_singleton (I : TerminalSpace M) :
    kernel ({I} : Set (TerminalSpace M)) = I.asIdeal := by
  ext m
  simp [mem_kernel_iff]

/-- The kernel reverses inclusion: `X ⊆ Y → kernel Y ≤ kernel X`. -/
theorem kernel_anti {X Y : Set (TerminalSpace M)} (h : X ⊆ Y) : kernel Y ≤ kernel X :=
  le_kernel_iff.mpr fun _ hI ↦ kernel_le_of_mem (h hI)

/-- Kernel turns unions into ideal intersections: `kernel (X ∪ X') = kernel X ⊓ kernel X'`. -/
@[simp]
theorem kernel_union (X X' : Set (TerminalSpace M)) :
    kernel (X ∪ X') = kernel X ⊓ kernel X' := by
  ext m
  simp only [mem_kernel_iff, mem_union, mem_inf_iff]
  exact ⟨fun h ↦ ⟨fun I hI ↦ h I (Or.inl hI), fun I hI ↦ h I (Or.inr hI)⟩,
    fun h I hI ↦ hI.elim (h.1 I) (h.2 I)⟩

/-- The kernel of any nonempty subset `X` of `TerminalSpace M` is a proper ideal of `M`. -/
theorem kernel_ne_top_of_nonempty {X : Set (TerminalSpace M)} (hX : X.Nonempty) :
    kernel X ≠ ⊤ := by
  obtain ⟨I, hI⟩ := hX
  intro htop
  exact I.ne_top (top_le_iff.mp (htop ▸ kernel_le_of_mem hI))

/-- The kernel of any nonempty subset of `TerminalSpace M` is contained in `nonunitsIdeal M`. -/
theorem kernel_le_nonunitsIdeal_of_nonempty {X : Set (TerminalSpace M)} (hX : X.Nonempty) :
    kernel X ≤ nonunitsIdeal M :=
  le_nonunitsIdeal_of_ne_top (kernel_ne_top_of_nonempty hX)

/-- The hull $\mathcal{H}(I) = \{J \in \mathcal{S}(M) \mid I \subseteq J\}$ of an ideal `I`. -/
def idealHull (I : SemigroupIdeal M) : Set (TerminalSpace M) :=
  {J | I ≤ J.asIdeal}

/-- Definitional unfolding of `idealHull`. -/
theorem idealHull_def (I : SemigroupIdeal M) : idealHull I = {J | I ≤ J.asIdeal} := by rfl

/-- Membership characterization for `idealHull`. -/
@[simp, grind =]
theorem mem_idealHull_iff {I : SemigroupIdeal M} {J : TerminalSpace M} :
    J ∈ idealHull I ↔ I ≤ J.asIdeal := by
  rw [idealHull_def, Set.mem_ofPred_eq]

/-- The hull $\mathcal{H}(S) = \{J \in \mathcal{S}(M) \mid S \subseteq J\}$ of a subset `S`
of `M`. -/
def hull (S : Set M) : Set (TerminalSpace M) :=
  {J | S ⊆ (J.asIdeal : Set M)}

/-- Definitional unfolding of `hull`. -/
theorem hull_def (S : Set M) : hull S = {J | S ⊆ (J.asIdeal : Set M)} := by rfl

/-- Membership characterization for `hull`. -/
@[simp, grind =]
theorem mem_hull_iff {S : Set M} {J : TerminalSpace M} :
    J ∈ hull S ↔ S ⊆ (J.asIdeal : Set M) := by
  rw [hull_def, Set.mem_ofPred_eq]

/-- `idealHull (SemigroupIdeal.closure S) = hull S` for every `S : Set M`. -/
@[simp]
theorem idealHull_closure_eq (S : Set M) :
    idealHull (SemigroupIdeal.closure S) = hull S := by
  ext J
  simp [SemigroupIdeal.closure_le]

/-- The hull of the improper ideal `⊤` is empty: $\mathcal{H}(M) = \emptyset$. -/
@[simp]
theorem idealHull_top : idealHull (⊤ : SemigroupIdeal M) = ∅ := by
  ext J
  simp [J.ne_top]

/-- `idealHull ⊥ = Set.univ`. -/
@[simp]
theorem idealHull_bot : idealHull (⊥ : SemigroupIdeal M) = Set.univ := by
  ext J
  simp

/-- `nonunitsPoint M` belongs to `idealHull I` whenever `I ≠ ⊤`. -/
theorem nonunitsPoint_mem_idealHull {I : SemigroupIdeal M} (hI : I ≠ ⊤) :
    nonunitsPoint M ∈ idealHull I := by
  rw [mem_idealHull_iff, nonunitsPoint_asIdeal]
  exact le_nonunitsIdeal_of_ne_top hI

/-- `idealHull I` is nonempty if and only if `I ≠ ⊤`. -/
theorem idealHull_nonempty_iff {I : SemigroupIdeal M} : (idealHull I).Nonempty ↔ I ≠ ⊤ :=
  ⟨fun ⟨J, hJ⟩ htop ↦ J.ne_top (top_le_iff.mp (htop ▸ mem_idealHull_iff.mp hJ)),
   fun hI ↦ ⟨nonunitsPoint M, nonunitsPoint_mem_idealHull hI⟩⟩

/-- `idealHull` reverses inclusion. -/
theorem idealHull_anti {I J : SemigroupIdeal M} (h : I ≤ J) : idealHull J ⊆ idealHull I :=
  fun _ hK ↦ mem_idealHull_iff.mpr (h.trans (mem_idealHull_iff.mp hK))

/-- `idealHull` turns ideal intersections into unions (using strong irreducibility). -/
@[simp]
theorem idealHull_inf (I J : SemigroupIdeal M) :
    idealHull (I ⊓ J) = idealHull I ∪ idealHull J := by
  ext K
  simp only [mem_idealHull_iff, mem_union]
  exact ⟨fun h ↦ K.isStronglyIrreducible.le_or_le h,
    fun h ↦ h.elim (le_trans inf_le_left) (le_trans inf_le_right)⟩

/-- `idealHull` turns ideal joins into intersections. -/
@[simp]
theorem idealHull_sup (I J : SemigroupIdeal M) :
    idealHull (I ⊔ J) = idealHull I ∩ idealHull J := by
  ext K
  simp only [mem_idealHull_iff, mem_inter_iff, sup_le_iff]

/-- `idealHull` turns arbitrary ideal suprema into intersections. -/
theorem idealHull_sSup (S : Set (SemigroupIdeal M)) :
    idealHull (sSup S) = ⋂ I ∈ S, idealHull I := by
  ext K
  simp only [mem_idealHull_iff, sSup_le_iff, mem_iInter]

/-- Every ideal is recovered as `kernel (idealHull I)`. -/
@[simp]
theorem kernel_idealHull (I : SemigroupIdeal M) : kernel (idealHull I) = I := by
  conv_rhs => rw [eq_sInf_isStronglyIrreducibleIdeal I]
  ext m
  simp only [mem_kernel_iff, mem_idealHull_iff, mem_sInf_iff, mem_ofPred_eq, and_imp]
  exact ⟨fun h K hK hIK ↦ h ⟨K, hK⟩ hIK, fun h K hIK ↦ h K.asIdeal K.isStronglyIrreducible hIK⟩

/-- `idealHull` is injective on `SemigroupIdeal M`. -/
theorem idealHull_injective : Function.Injective (idealHull (M := M)) := by
  intro I J h
  rw [← kernel_idealHull I, ← kernel_idealHull J, h]

/-- `idealHull I ⊆ idealHull J ↔ J ≤ I`. -/
theorem idealHull_subset_idealHull_iff {I J : SemigroupIdeal M} :
    idealHull I ⊆ idealHull J ↔ J ≤ I :=
  ⟨fun h ↦ by simpa only [kernel_idealHull] using kernel_anti h, fun h ↦ idealHull_anti h⟩

end KernelAndHull

section KuratowskiClosure

variable {M : Type*} [CommMonoid M]

/-- The hull-kernel closure operator $\mathcal{HK}(X)$ on `TerminalSpace M`:
$\mathcal{HK}(X) = \{J \in \mathcal{S}(M) \mid \mathcal{K}(X) \subseteq J\}$ when `X` is nonempty,
and $\mathcal{HK}(\emptyset) = \emptyset$. -/
def hkClosure (X : Set (TerminalSpace M)) : Set (TerminalSpace M) :=
  {J : TerminalSpace M | X.Nonempty ∧ kernel X ≤ J.asIdeal}

/-- Definitional unfolding of `hkClosure`. -/
theorem hkClosure_def (X : Set (TerminalSpace M)) :
    hkClosure X = {J : TerminalSpace M | X.Nonempty ∧ kernel X ≤ J.asIdeal} := by rfl

/-- Membership characterization for `hkClosure`. -/
@[simp, grind =]
theorem mem_hkClosure_iff {X : Set (TerminalSpace M)} {J : TerminalSpace M} :
    J ∈ hkClosure X ↔ X.Nonempty ∧ kernel X ≤ J.asIdeal := by
  rw [hkClosure_def, Set.mem_ofPred_eq]

/-- Groundedness of the hull-kernel closure: $\mathcal{HK}(\emptyset) = \emptyset$. -/
@[simp]
theorem hkClosure_empty : hkClosure (∅ : Set (TerminalSpace M)) = ∅ := by
  ext J
  simp

/-- Formula for `hkClosure X` when `X` is nonempty: `hkClosure X = idealHull (kernel X)`. -/
theorem hkClosure_of_nonempty {X : Set (TerminalSpace M)} (hX : X.Nonempty) :
    hkClosure X = idealHull (kernel X) := by
  ext J
  simp [hX]

/-- Extensivity of the hull-kernel closure: $X \subseteq \mathcal{HK}(X)$ for all
$X \subseteq \mathcal{S}(M)$. -/
theorem subset_hkClosure (X : Set (TerminalSpace M)) : X ⊆ hkClosure X :=
  fun _ hJ ↦ mem_hkClosure_iff.mpr ⟨⟨_, hJ⟩, kernel_le_of_mem hJ⟩

/-- `hkClosure` is monotone under set inclusion. -/
theorem hkClosure_mono {X Y : Set (TerminalSpace M)} (h : X ⊆ Y) :
    hkClosure X ⊆ hkClosure Y := by
  intro J hJ
  obtain ⟨hX, hKX⟩ := mem_hkClosure_iff.mp hJ
  exact mem_hkClosure_iff.mpr ⟨hX.mono h, (kernel_anti h).trans hKX⟩

/-- `hkClosure (idealHull I) = idealHull I` for every ideal `I`. -/
@[simp]
theorem hkClosure_idealHull (I : SemigroupIdeal M) : hkClosure (idealHull I) = idealHull I := by
  by_cases hne : (idealHull I).Nonempty
  · rw [hkClosure_of_nonempty hne, kernel_idealHull]
  · rw [not_nonempty_iff_eq_empty.mp hne, hkClosure_empty]

/-- Idempotence of the hull-kernel closure: $\mathcal{HK}(\mathcal{HK}(X)) = \mathcal{HK}(X)$
for all $X \subseteq \mathcal{S}(M)$. -/
@[simp]
theorem hkClosure_hkClosure (X : Set (TerminalSpace M)) :
    hkClosure (hkClosure X) = hkClosure X := by
  by_cases hX : X.Nonempty
  · rw [hkClosure_of_nonempty hX, hkClosure_idealHull]
  · rw [not_nonempty_iff_eq_empty.mp hX, hkClosure_empty, hkClosure_empty]

/-- Finite union additivity of the hull-kernel closure:
$\mathcal{HK}(X \cup X') = \mathcal{HK}(X) \cup \mathcal{HK}(X')$ for all
$X, X' \subseteq \mathcal{S}(M)$. -/
@[simp]
theorem hkClosure_union (X X' : Set (TerminalSpace M)) :
    hkClosure (X ∪ X') = hkClosure X ∪ hkClosure X' := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  rcases X'.eq_empty_or_nonempty with rfl | hX'
  · simp
  rw [hkClosure_of_nonempty (hX.mono subset_union_left),
    hkClosure_of_nonempty hX, hkClosure_of_nonempty hX', kernel_union, idealHull_inf]

/-- `hkClosure` is a Kuratowski closure operator on `TerminalSpace M`. -/
theorem isKuratowskiClosureOp_hkClosure :
    IsKuratowskiClosureOp (hkClosure (M := M)) :=
  ⟨⟨hkClosure_empty, subset_hkClosure, hkClosure_union⟩, hkClosure_hkClosure⟩

/-- The hull-kernel closure operator restricted to a subclass `F : Set (SemigroupIdeal M)` of
ideals of `M`. -/
def hkClosureOn (F : Set (SemigroupIdeal M)) (X : Set F) : Set F :=
  {J : F | X.Nonempty ∧ (⨅ I ∈ X, (I : SemigroupIdeal M)) ≤ (J : SemigroupIdeal M)}

/-- Definitional unfolding of `hkClosureOn`. -/
theorem hkClosureOn_def (F : Set (SemigroupIdeal M)) (X : Set F) :
    hkClosureOn F X =
      {J : F | X.Nonempty ∧ (⨅ I ∈ X, (I : SemigroupIdeal M)) ≤ (J : SemigroupIdeal M)} := by
  rfl

/-- Membership characterization for `hkClosureOn`. -/
@[simp, grind =]
theorem mem_hkClosureOn_iff {F : Set (SemigroupIdeal M)} {X : Set F} {J : F} :
    J ∈ hkClosureOn F X ↔
      X.Nonempty ∧ (⨅ I ∈ X, (I : SemigroupIdeal M)) ≤ (J : SemigroupIdeal M) := by
  rw [hkClosureOn_def, Set.mem_ofPred_eq]

private theorem hkClosureOn_empty (F : Set (SemigroupIdeal M)) :
    hkClosureOn F (∅ : Set F) = ∅ := by
  ext J
  simp

private theorem subset_hkClosureOn (F : Set (SemigroupIdeal M)) (X : Set F) :
    X ⊆ hkClosureOn F X := fun _ hJ ↦ by
  refine mem_hkClosureOn_iff.mpr ⟨⟨_, hJ⟩, ?_⟩
  exact iInf₂_le _ hJ

private theorem hkClosureOn_mono (F : Set (SemigroupIdeal M)) {X Y : Set F} (h : X ⊆ Y) :
    hkClosureOn F X ⊆ hkClosureOn F Y := fun _ hJ ↦ by
  obtain ⟨hX, hle⟩ := mem_hkClosureOn_iff.mp hJ
  refine mem_hkClosureOn_iff.mpr ⟨hX.mono h, le_trans ?_ hle⟩
  exact le_iInf₂ fun I hI ↦ iInf₂_le I (h hI)

private theorem hkClosureOn_idempotent (F : Set (SemigroupIdeal M)) (X : Set F) :
    hkClosureOn F (hkClosureOn F X) = hkClosureOn F X := by
  apply Subset.antisymm _ (subset_hkClosureOn F (hkClosureOn F X))
  intro J hJ
  obtain ⟨⟨K, hK⟩, hle⟩ := mem_hkClosureOn_iff.mp hJ
  obtain ⟨hX, _⟩ := mem_hkClosureOn_iff.mp hK
  refine mem_hkClosureOn_iff.mpr ⟨hX, le_trans ?_ hle⟩
  exact le_iInf₂ fun L hL ↦ (mem_hkClosureOn_iff.mp hL).2

private theorem iInf₂_union_eq_inf {F : Set (SemigroupIdeal M)} (X X' : Set F) :
    (⨅ I ∈ X ∪ X', (I : SemigroupIdeal M)) =
      (⨅ I ∈ X, (I : SemigroupIdeal M)) ⊓ (⨅ I ∈ X', (I : SemigroupIdeal M)) := by
  apply le_antisymm
  · refine le_inf (le_iInf₂ fun I hI ↦ iInf₂_le I (Or.inl hI))
      (le_iInf₂ fun I hI ↦ iInf₂_le I (Or.inr hI))
  · refine le_iInf₂ fun I hI ↦ ?_
    rcases hI with hIX | hIX'
    · exact inf_le_of_left_le (iInf₂_le I hIX)
    · exact inf_le_of_right_le (iInf₂_le I hIX')

/-- If every `I ∈ F` satisfies the strong irreducibility implication
$J \cap K \subseteq I \implies J \subseteq I \lor K \subseteq I$ for all ideals $J, K$, then
`hkClosureOn F` is a Kuratowski closure operator on `F`. -/
theorem isKuratowskiClosureOp_hkClosureOn_of_forall (F : Set (SemigroupIdeal M))
    (hF : ∀ I ∈ F, ∀ J K : SemigroupIdeal M, J ⊓ K ≤ I → J ≤ I ∨ K ≤ I) :
    IsKuratowskiClosureOp (hkClosureOn F) := by
  refine ⟨⟨hkClosureOn_empty F, subset_hkClosureOn F, fun X X' ↦ ?_⟩, hkClosureOn_idempotent F⟩
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [hkClosureOn_empty]
  rcases X'.eq_empty_or_nonempty with rfl | hX'
  · simp [hkClosureOn_empty]
  apply Subset.antisymm _ (union_subset (hkClosureOn_mono F subset_union_left)
    (hkClosureOn_mono F subset_union_right))
  intro J hJ
  obtain ⟨_, hle⟩ := mem_hkClosureOn_iff.mp hJ
  rw [iInf₂_union_eq_inf] at hle
  rcases hF J.1 J.2 _ _ hle with h1 | h2
  · exact Or.inl (mem_hkClosureOn_iff.mpr ⟨hX, h1⟩)
  · exact Or.inr (mem_hkClosureOn_iff.mpr ⟨hX', h2⟩)

/-- Exact characterization of Kuratowski closure on an arbitrary ideal subclass `F`:
`hkClosureOn F` is a Kuratowski closure operator on `F` if and only if for all nonempty
`X, X' ⊆ F` and `I ∈ F`, $\mathcal{K}(X) \cap \mathcal{K}(X') \subseteq I$ implies
$\mathcal{K}(X) \subseteq I$ or $\mathcal{K}(X') \subseteq I$. -/
theorem isKuratowskiClosureOp_hkClosureOn_iff (F : Set (SemigroupIdeal M)) :
    IsKuratowskiClosureOp (hkClosureOn F) ↔
      ∀ (X X' : Set F), X.Nonempty → X'.Nonempty → ∀ I ∈ F,
        (⨅ A ∈ X, (A : SemigroupIdeal M)) ⊓ (⨅ B ∈ X', (B : SemigroupIdeal M)) ≤ I →
        (⨅ A ∈ X, (A : SemigroupIdeal M)) ≤ I ∨ (⨅ B ∈ X', (B : SemigroupIdeal M)) ≤ I := by
  refine ⟨fun h X X' hX hX' I hI hle ↦ ?_, fun h ↦ ?_⟩
  · let J : F := ⟨I, hI⟩
    have hmem : J ∈ hkClosureOn F (X ∪ X') := by
      refine mem_hkClosureOn_iff.mpr ⟨hX.mono subset_union_left, ?_⟩
      rwa [iInf₂_union_eq_inf]
    rw [h.union X X'] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (mem_hkClosureOn_iff.mp h1).2
    · exact Or.inr (mem_hkClosureOn_iff.mp h2).2
  · refine ⟨⟨hkClosureOn_empty F, subset_hkClosureOn F, fun X X' ↦ ?_⟩, hkClosureOn_idempotent F⟩
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [hkClosureOn_empty]
    rcases X'.eq_empty_or_nonempty with rfl | hX'
    · simp [hkClosureOn_empty]
    apply Subset.antisymm _ (union_subset (hkClosureOn_mono F subset_union_left)
      (hkClosureOn_mono F subset_union_right))
    intro J hJ
    obtain ⟨_, hle⟩ := mem_hkClosureOn_iff.mp hJ
    rw [iInf₂_union_eq_inf] at hle
    rcases h X X' hX hX' J.1 J.2 hle with h1 | h2
    · exact Or.inl (mem_hkClosureOn_iff.mpr ⟨hX, h1⟩)
    · exact Or.inr (mem_hkClosureOn_iff.mpr ⟨hX', h2⟩)

/-- Whenever `F` contains all strongly irreducible ideals of `M` (so every proper ideal is an
intersection of a nonempty subset of `F`), `hkClosureOn F` is a Kuratowski closure operator on
`F` if and only if every `I ∈ F` satisfies
$J \cap K \subseteq I \implies J \subseteq I \lor K \subseteq I$ for all ideals `J, K`. -/
theorem isKuratowskiClosureOp_hkClosureOn_iff_of_terminalSpace_subset
    (F : Set (SemigroupIdeal M))
    (hsub : {K : SemigroupIdeal M | IsStronglyIrreducibleIdeal K} ⊆ F) :
    IsKuratowskiClosureOp (hkClosureOn F) ↔
      ∀ I ∈ F, ∀ J K : SemigroupIdeal M, J ⊓ K ≤ I → J ≤ I ∨ K ≤ I := by
  refine ⟨fun h I hI J K hJK ↦ ?_, isKuratowskiClosureOp_hkClosureOn_of_forall F⟩
  by_cases hJ : J = ⊤
  · subst hJ
    simp only [top_inf_eq] at hJK
    exact Or.inr hJK
  by_cases hK : K = ⊤
  · subst hK
    simp only [inf_top_eq] at hJK
    exact Or.inl hJK
  let X : Set F := {A : F | IsStronglyIrreducibleIdeal A.1 ∧ J ≤ A.1}
  let X' : Set F := {B : F | IsStronglyIrreducibleIdeal B.1 ∧ K ≤ B.1}
  have hXne : X.Nonempty :=
    ⟨⟨nonunitsIdeal M, hsub isMaximalIdeal_nonunitsIdeal.isStronglyIrreducible⟩,
      isMaximalIdeal_nonunitsIdeal.isStronglyIrreducible, le_nonunitsIdeal_of_ne_top hJ⟩
  have hX'ne : X'.Nonempty :=
    ⟨⟨nonunitsIdeal M, hsub isMaximalIdeal_nonunitsIdeal.isStronglyIrreducible⟩,
      isMaximalIdeal_nonunitsIdeal.isStronglyIrreducible, le_nonunitsIdeal_of_ne_top hK⟩
  have hXJ : (⨅ A ∈ X, (A : SemigroupIdeal M)) = J := by
    apply le_antisymm
    · conv_rhs => rw [eq_sInf_isStronglyIrreducibleIdeal J]
      refine le_sInf fun L hL ↦ ?_
      exact iInf₂_le (⟨L, hsub hL.1⟩ : F) hL
    · exact le_iInf₂ fun A hA ↦ hA.2
  have hX'K : (⨅ B ∈ X', (B : SemigroupIdeal M)) = K := by
    apply le_antisymm
    · conv_rhs => rw [eq_sInf_isStronglyIrreducibleIdeal K]
      refine le_sInf fun L hL ↦ ?_
      exact iInf₂_le (⟨L, hsub hL.1⟩ : F) hL
    · exact le_iInf₂ fun B hB ↦ hB.2
  have hiff := (isKuratowskiClosureOp_hkClosureOn_iff F).mp h X X' hXne hX'ne I hI
  rw [hXJ, hX'K] at hiff
  exact hiff hJK

end KuratowskiClosure

section TopologyInstance

variable {M : Type*} [CommMonoid M]

/-- The Zariski (hull-kernel) topology on `TerminalSpace M` induced by `hkClosure`. -/
@[instance_reducible]
instance instTopologicalSpaceTerminalSpace : TopologicalSpace (TerminalSpace M) :=
  cechClosureTopology hkClosure isKuratowskiClosureOp_hkClosure.isCechClosureOp

/-- Definitional equality for `instTopologicalSpaceTerminalSpace`. -/
theorem topologicalSpace_def :
    (instTopologicalSpaceTerminalSpace : TopologicalSpace (TerminalSpace M)) =
      cechClosureTopology hkClosure isKuratowskiClosureOp_hkClosure.isCechClosureOp := by
  rfl

/-- Topological closure in `TerminalSpace M` coincides with the hull-kernel closure `hkClosure`:
$\mathcal{HK}(X) = \overline{X}$. -/
@[simp]
theorem closure_eq_hkClosure (X : Set (TerminalSpace M)) :
    closure X = hkClosure X := by
  rw [topologicalSpace_def]
  exact closure_cechClosureTopology_eq isKuratowskiClosureOp_hkClosure X

/-- Characterization of open subsets of `TerminalSpace M`. -/
theorem isOpen_iff {s : Set (TerminalSpace M)} :
    IsOpen s ↔ hkClosure sᶜ = sᶜ := by
  rw [topologicalSpace_def]
  exact isOpen_cechClosureTopology_iff isKuratowskiClosureOp_hkClosure.isCechClosureOp s

/-- Characterization of closed subsets of `TerminalSpace M`. -/
theorem isClosed_iff {s : Set (TerminalSpace M)} :
    IsClosed s ↔ hkClosure s = s := by
  rw [topologicalSpace_def]
  exact isClosed_cechClosureTopology_iff isKuratowskiClosureOp_hkClosure.isCechClosureOp s

/-- Every hull `idealHull I` is closed in `TerminalSpace M`. -/
theorem isClosed_idealHull (I : SemigroupIdeal M) : IsClosed (idealHull I) :=
  isClosed_iff.mpr (hkClosure_idealHull I)

/-- Every hull `hull S` of a subset `S ⊆ M` is closed in `TerminalSpace M`. -/
theorem isClosed_hull (S : Set M) : IsClosed (hull S) := by
  rw [← idealHull_closure_eq]
  exact isClosed_idealHull _

/-- Every nonempty closed subset `X` of `TerminalSpace M` equals `idealHull (kernel X)`. -/
theorem isClosed_iff_eq_idealHull {X : Set (TerminalSpace M)} :
    IsClosed X ↔ X = idealHull (kernel X) := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ isClosed_idealHull (kernel X)⟩
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (isClosed_iff.mp hX).symm.trans (hkClosure_of_nonempty hne)

/-- The `hkClosure` of a singleton `{I}` is `idealHull I.asIdeal`. -/
@[simp]
theorem hkClosure_singleton (I : TerminalSpace M) :
    hkClosure ({I} : Set (TerminalSpace M)) = idealHull I.asIdeal := by
  rw [hkClosure_of_nonempty (singleton_nonempty I), kernel_singleton]

/-- The closure of a singleton `{I}` in `TerminalSpace M` is `idealHull I.asIdeal`. -/
theorem closure_singleton_eq_idealHull (I : TerminalSpace M) :
    closure ({I} : Set (TerminalSpace M)) = idealHull I.asIdeal := by
  rw [closure_eq_hkClosure, hkClosure_singleton]

/-- Specialization in `TerminalSpace M` is ideal inclusion: `I ⤳ J ↔ I.asIdeal ≤ J.asIdeal`. -/
theorem specializes_iff_le {I J : TerminalSpace M} :
    I ⤳ J ↔ I.asIdeal ≤ J.asIdeal := by
  rw [specializes_iff_mem_closure, closure_singleton_eq_idealHull, mem_idealHull_iff]

/-- Intersection containment for the hull-kernel closure:
$\mathcal{HK}(X \cap X') \subseteq \mathcal{HK}(X) \cap \mathcal{HK}(X')$. -/
theorem hkClosure_inter_subset (X X' : Set (TerminalSpace M)) :
    hkClosure (X ∩ X') ⊆ hkClosure X ∩ hkClosure X' :=
  subset_inter (hkClosure_mono inter_subset_left) (hkClosure_mono inter_subset_right)

/-- Indexed intersection containment for the hull-kernel closure:
$\mathcal{HK}\left(\bigcap_\lambda X_\lambda\right) \subseteq \bigcap_\lambda
\mathcal{HK}(X_\lambda)$. -/
theorem hkClosure_iInter_subset {ι : Sort*} (X : ι → Set (TerminalSpace M)) :
    hkClosure (⋂ i, X i) ⊆ ⋂ i, hkClosure (X i) :=
  subset_iInter fun i ↦ hkClosure_mono (iInter_subset X i)

/-- For any subset $S \subseteq M$, the hull of the radical of the generated ideal is contained
in the hull of the generated ideal, which equals $\mathcal{H}(S)$:
$\mathcal{H}(\sqrt{\langle S \rangle}) \subseteq \mathcal{H}(\langle S \rangle) =
\mathcal{H}(S)$. -/
theorem idealHull_radical_closure_subset (S : Set M) :
    idealHull (idealRadical (SemigroupIdeal.closure S)) ⊆
      idealHull (SemigroupIdeal.closure S) :=
  idealHull_anti (le_idealRadical (SemigroupIdeal.closure S))

end TopologyInstance

end

end Papers.arxiv_2304_11746
