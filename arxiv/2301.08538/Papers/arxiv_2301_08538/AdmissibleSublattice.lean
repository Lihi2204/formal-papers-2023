module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.SupClosed
public import Papers.arxiv_2301_08538.InfinitaryExtension
public import Papers.arxiv_2301_08538.OrderBounds
public import Papers.arxiv_2301_08538.Preliminaries
public import Papers.arxiv_2301_08538.StronglyBounded

/-!
# Join-Sublattices, Zip/Unzip Functors, and Admissible Sublattices

This module formalizes the comparison with Perling's zip/unzip functors and $M$-admissible
join-sublattices at the end of Section 4 ("Finitely determined modules", lines 778–838) of Hyry and
Klemetti, *Finite presentation of finitely determined modules* (`arXiv:2301.08538`), proved under
standard Lean axioms.

Over any join-semilattice with bottom $\mathcal{C}$ (and in particular on the extended integer grid
$\overline{\mathbb{Z}}^n$), a subset $L \subseteq \mathcal{C}$ is a join-sublattice
(`IsJoinSublattice`) if $\mathrm{mub}(S) \in L$ for every finite nonempty subset $S \subseteq L$;
this is equivalent both to $\hat{L} = L$ (`isJoinSublattice_iff_hatSet_eq`) and to closure under
binary joins (`isJoinSublattice_iff_supClosed`). We also formalize the concrete one-dimensional
counterexample $L = \{(0)\} \subseteq \overline{\mathbb{Z}}^1$
(`singleton_zero_hatSet_eq_and_empty_mub_notMem`), showing that omitting nonemptiness on finite
subsets $S \subseteq L$ forces $\bot = \mathrm{mub}(\emptyset) \in L$ and breaks equivalence with
$\hat{L} = L$.

Given a commutative ring $R$ and a join-sublattice $L$, we construct the zero-extension functor
$N \mapsto \tilde{N}$ from $RL$-modules to $R\tilde{L}$-modules (`tildeExtendFunctor`), setting
$\tilde{N}(\bot) = 0$ when $\bot \notin L$ and $\tilde{N}(c) = N(c)$ for $c \in L$. On
$\overline{\mathbb{Z}}^n$, we define Perling's functors $\mathrm{zip}_L$ (`zipFunctor`) and
$\mathrm{unzip}_L$ (`unzipFunctor`) for finite join-sublattices
$L \subseteq \overline{\mathbb{Z}}^n$ without requiring $R$ to be a field, prove the natural
isomorphism $\mathrm{unzip}_L \cong \tilde{(-)} \⋙ \mathrm{res}_{\alpha_L}$
(`unzipFunctorNatIsoResAlphaTildeExtend`), and prove that a finite join-sublattice $L$ is
$M$-admissible (`IsAdmissible`) if and only if $\overline{M}$ is $L$-determined
(`isAdmissible_iff_isSDetermined`).

## Main declarations

* `Papers.arxiv_2301_08538.IsJoinSublattice`,
  `Papers.arxiv_2301_08538.isJoinSublattice_iff_hatSet_eq`,
  `Papers.arxiv_2301_08538.isJoinSublattice_iff_supClosed`: Join-sublattices and their
  equivalences with $\hat{L} = L$ and `SupClosed L`, plus closure instances for `hatSet`,
  `tildeSet`, `cartSet`, `extCartSet`, and `extBox`.
* `Papers.arxiv_2301_08538.singletonZeroSublattice`,
  `Papers.arxiv_2301_08538.singleton_zero_hatSet_eq_and_empty_mub_notMem`: Concrete witness on
  $\overline{\mathbb{Z}}^1$ demonstrating that $\hat{L} = L$ does not imply
  $\mathrm{mub}(\emptyset) \in L$.
* `Papers.arxiv_2301_08538.tildeExtendFunctor`,
  `Papers.arxiv_2301_08538.isZero_tildeExtendFunctor_bot_of_bot_notMem`,
  `Papers.arxiv_2301_08538.tildeExtendResSubposetIso`: Zero-extension $N \mapsto \tilde{N}$ from
  $RL$-modules to $R\tilde{L}$-modules and comparison with subposet restriction.
* `Papers.arxiv_2301_08538.zipFunctor`, `Papers.arxiv_2301_08538.unzipFunctor`,
  `Papers.arxiv_2301_08538.unzipFunctorObjIsoOfNonempty`,
  `Papers.arxiv_2301_08538.isZero_unzipFunctor_obj_of_empty`,
  `Papers.arxiv_2301_08538.modSupp_unzipFunctor_subset_upset`: Perling's $\mathrm{zip}_L$ and
  $\mathrm{unzip}_L$ functors over arbitrary commutative rings.
* `Papers.arxiv_2301_08538.unzipFunctorObjIsoResAlphaTildeExtend`,
  `Papers.arxiv_2301_08538.unzipFunctorNatIsoResAlphaTildeExtend`: Natural isomorphism
  $\mathrm{unzip}_L N \cong \mathrm{res}_{\alpha_L}\tilde{N}$.
* `Papers.arxiv_2301_08538.IsAdmissible`,
  `Papers.arxiv_2301_08538.isAdmissible_iff_isSDetermined`: $M$-admissible finite
  join-sublattices and their equivalence with $L$-determinacy of $\overline{M}$, together with
  benchmark examples on constant and representable $R\mathbb{Z}^n$-modules.

## Source correspondence

* Section 4, lines 778–779: `IsJoinSublattice`, `isJoinSublattice_iff_hatSet_eq`,
  `isJoinSublattice_iff_supClosed`, `singletonZeroSublattice`,
  `singleton_zero_hatSet_eq_and_empty_mub_notMem`.
* Section 4, lines 779–792: `zipFunctor`, `unzipFunctor`, `unzipFunctorObjIsoOfNonempty`,
  `isZero_unzipFunctor_obj_of_empty`, `modSupp_unzipFunctor_subset_upset`.
* Section 4, Remark 4.12 (`\label{unzip_selitys}`, lines 794–800): `tildeExtendFunctor`,
  `isZero_tildeExtendFunctor_bot_of_bot_notMem`, `unzipFunctorObjIsoResAlphaTildeExtend`,
  `unzipFunctorNatIsoResAlphaTildeExtend`.
* Section 4, line 802 and Proposition 4.13 (`\label{PerlingProposition}`, lines 804–837):
  `IsAdmissible`, `isAdmissible_iff_isSDetermined`,
  `exists_finite_isSDetermined_coinduceExt_iff_exists_isAdmissible`,
  `isFinitelyPresentedMod_coinduceExt_iff_isPointwiseFP_and_exists_isAdmissible`.

## Formalization Notes

* Section 4, p. 11 (lines 778–779 in `arXiv:2301.08538v1`): the prose recalls that a subset
  $L \subseteq \overline{\mathbb{Z}}^n$ is a join-sublattice if $\mathrm{mub}(S) \in L$ for every
  finite subset $S \subseteq L$, and states that this is equivalent to $L = \hat{L}$. Because
  $\mathrm{mub}(\emptyset) = (-\infty, \ldots, -\infty) = \bot$ whereas $\hat{L}$ ranges only over
  nonempty finite subsets (Notation 2.1 `\label{hattu}`), quantifying over $S = \emptyset$ forces
  $\bot \in L$ (`forall_finite_mub_mem_iff`), which fails for $L = \{(0)\} \subseteq
  \overline{\mathbb{Z}}^1$ despite $\hat{L} = L$ (`singleton_zero_hatSet_eq_and_empty_mub_notMem`)
  and would exclude the $\bot \notin L$ case explicitly treated in Remark 4.12. Restricting
  `IsJoinSublattice` to nonempty finite subsets $S \subseteq
  L$ (`SupClosed L`) restores exact equivalence with $\hat{L} = L$.
-/

@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### Join-sublattices, equivalence with $\hat{L} = L$, and empty-subset counterexample -/

section JoinSublattice

section Semilattice

variable {C : Type v} [SemilatticeSup C] [OrderBot C]

/-- A subset $L \subseteq \mathcal{C}$ of a join-semilattice with bottom is a join-sublattice if
$\mathrm{mub}(S) \in L$ for every finite nonempty subset $S \subseteq L$. -/
def IsJoinSublattice (L : Set C) : Prop :=
  ∀ (S : Set C) (hS : S.Finite), S ⊆ L → S.Nonempty → mub S hS ∈ L

/-- Explicit quantifier formula for `IsJoinSublattice`. -/
theorem isJoinSublattice_def (L : Set C) :
    IsJoinSublattice L ↔
      ∀ (S : Set C) (hS : S.Finite), S ⊆ L → S.Nonempty → mub S hS ∈ L := Iff.rfl

/-- Elimination rule applying `IsJoinSublattice` to a finite nonempty subset $S \subseteq L$. -/
theorem IsJoinSublattice.mub_mem {L S : Set C} (hJoin : IsJoinSublattice L) (hS : S.Finite)
    (hSL : S ⊆ L) (hne : S.Nonempty) : mub S hS ∈ L :=
  hJoin S hS hSL hne

/-- A subset $L \subseteq \mathcal{C}$ is a join-sublattice if and only if $\hat{L} = L$. -/
theorem isJoinSublattice_iff_hatSet_eq {L : Set C} :
    IsJoinSublattice L ↔ hatSet L = L := by
  constructor
  · intro hJoin
    refine Set.Subset.antisymm (fun x hx ↦ ?_) self_subset_hatSet
    rcases mem_hatSet_iff_exists_mub.mp hx with ⟨S, hS, hSL, hne, rfl⟩
    exact hJoin S hS hSL hne
  · intro hEq S hS hSL hne
    rw [← hEq]
    exact mem_hatSet_iff_exists_mub.mpr ⟨S, hS, hSL, hne, rfl⟩

/-- Every join-sublattice $L$ satisfies $\hat{L} = L$. -/
theorem IsJoinSublattice.hatSet_eq {L : Set C} (hJoin : IsJoinSublattice L) : hatSet L = L :=
  isJoinSublattice_iff_hatSet_eq.mp hJoin

/-- For a join-sublattice $L$, the bottom-augmented closure $\tilde{L}$ equals $L \cup \{\bot\}$. -/
theorem IsJoinSublattice.tildeSet_eq {L : Set C} (hJoin : IsJoinSublattice L) :
    tildeSet L = L ∪ {⊥} := by
  rw [tildeSet_def, hJoin.hatSet_eq]

/-- If a join-sublattice $L$ contains $\bot$, then $\tilde{L} = L$. -/
theorem IsJoinSublattice.tildeSet_eq_self_of_bot_mem {L : Set C} (hJoin : IsJoinSublattice L)
    (hbot : (⊥ : C) ∈ L) : tildeSet L = L := by
  rw [hJoin.tildeSet_eq, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hbot)]

/-- A subset $L \subseteq \mathcal{C}$ is a join-sublattice if and only if it is closed under binary
joins (`SupClosed L`). -/
theorem isJoinSublattice_iff_supClosed {L : Set C} :
    IsJoinSublattice L ↔ SupClosed L := by
  constructor
  · intro hJoin a ha b hb
    have hsub : ({a} : Set C) ∪ {b} ⊆ L :=
      Set.union_subset (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)
    have hne : (({a} : Set C) ∪ {b}).Nonempty := ⟨a, Or.inl rfl⟩
    have hmub := hJoin _ ((Set.finite_singleton a).union (Set.finite_singleton b)) hsub hne
    rwa [mub_union (Set.finite_singleton a) (Set.finite_singleton b), mub_singleton,
      mub_singleton] at hmub
  · intro hSup S hS hSL hne
    rw [mub_def]
    exact hSup.finsetSup_mem (hS.toFinset_nonempty.mpr hne) fun x hx ↦
      hSL (hS.mem_toFinset.mp hx)

/-- Binary join closure of a join-sublattice. -/
theorem IsJoinSublattice.sup_mem {L : Set C} (hJoin : IsJoinSublattice L) {a b : C}
    (ha : a ∈ L) (hb : b ∈ L) : a ⊔ b ∈ L :=
  isJoinSublattice_iff_supClosed.mp hJoin ha hb

/-- The empty set is a join-sublattice. -/
@[simp]
theorem isJoinSublattice_empty : IsJoinSublattice (∅ : Set C) :=
  isJoinSublattice_iff_supClosed.mpr supClosed_empty

/-- Every singleton subset $\{c\}$ is a join-sublattice. -/
@[simp]
theorem isJoinSublattice_singleton (c : C) : IsJoinSublattice ({c} : Set C) :=
  isJoinSublattice_iff_supClosed.mpr supClosed_singleton

/-- The whole poset $\mathcal{C}$ is a join-sublattice. -/
@[simp]
theorem isJoinSublattice_univ : IsJoinSublattice (Set.univ : Set C) :=
  isJoinSublattice_iff_supClosed.mpr supClosed_univ

/-- The intersection of two join-sublattices is a join-sublattice. -/
theorem IsJoinSublattice.inter {L₁ L₂ : Set C} (h₁ : IsJoinSublattice L₁)
    (h₂ : IsJoinSublattice L₂) : IsJoinSublattice (L₁ ∩ L₂) :=
  isJoinSublattice_iff_supClosed.mpr
    ((isJoinSublattice_iff_supClosed.mp h₁).inter (isJoinSublattice_iff_supClosed.mp h₂))

/-- Adjoining $\bot$ to a join-sublattice yields a join-sublattice. -/
theorem IsJoinSublattice.insert_bot {L : Set C} (hJoin : IsJoinSublattice L) :
    IsJoinSublattice (insert (⊥ : C) L) :=
  isJoinSublattice_iff_supClosed.mpr
    ((isJoinSublattice_iff_supClosed.mp hJoin).insert_lowerBounds fun _ _ ↦ bot_le)

/-- For every subset $S \subseteq \mathcal{C}$, $\hat{S}$ is a join-sublattice. -/
theorem isJoinSublattice_hatSet {S : Set C} : IsJoinSublattice (hatSet S) := by
  rw [isJoinSublattice_iff_supClosed]
  intro a ha b hb
  rcases mem_hatSet_iff_exists_mub.mp ha with ⟨S₁, hS₁, hsub₁, hne₁, rfl⟩
  rcases mem_hatSet_iff_exists_mub.mp hb with ⟨S₂, hS₂, hsub₂, _, rfl⟩
  exact mem_hatSet_iff_exists_mub.mpr ⟨S₁ ∪ S₂, hS₁.union hS₂, Set.union_subset hsub₁ hsub₂,
    hne₁.mono Set.subset_union_left, (mub_union hS₁ hS₂).symm⟩

/-- For every subset $S \subseteq \mathcal{C}$, $\tilde{S}$ is a join-sublattice. -/
theorem isJoinSublattice_tildeSet {S : Set C} : IsJoinSublattice (tildeSet S) :=
  isJoinSublattice_iff_hatSet_eq.mpr hatSet_tildeSet

/-- Requiring $\mathrm{mub}(S) \in L$ for all finite subsets $S \subseteq L$ (including $S =
\emptyset$) is strictly stronger than `IsJoinSublattice L`: it is equivalent to
`IsJoinSublattice L ∧ ⊥ ∈ L`. -/
theorem forall_finite_mub_mem_iff {L : Set C} :
    (∀ (S : Set C) (hS : S.Finite), S ⊆ L → mub S hS ∈ L) ↔
      IsJoinSublattice L ∧ (⊥ : C) ∈ L := by
  constructor
  · intro h
    refine ⟨fun S hS hSL _ ↦ h S hS hSL, ?_⟩
    simpa using h ∅ Set.finite_empty (Set.empty_subset L)
  · rintro ⟨hJoin, hbot⟩ S hS hSL
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hbot
    · exact hJoin S hS hSL hne

/-- A join-sublattice $L$ is upward-closed inside $\tilde{L}$: if $x \in L$, $y \in \tilde{L}$, and
$x \le y$, then $y \in L$. -/
theorem IsJoinSublattice.mem_of_mem_tildeSet_of_le {L : Set C} (hJoin : IsJoinSublattice L)
    {x y : C} (hx : x ∈ L) (hy : y ∈ tildeSet L) (hxy : x ≤ y) : y ∈ L := by
  rw [hJoin.tildeSet_eq] at hy
  rcases hy with hyL | rfl
  · exact hyL
  · exact le_bot_iff.mp hxy ▸ hx

/-- For any subset $S$, nonemptiness of $S \cap {\downarrow}c$ is equivalent to $c \in {\uparrow}S$.
-/
theorem inter_Iic_nonempty_iff_mem_upset {P : Type v} [PartialOrder P] {S : Set P} {c : P} :
    (S ∩ Set.Iic c).Nonempty ↔ c ∈ upset S := by
  rw [mem_upset_iff]
  exact ⟨fun ⟨s, hs, hsc⟩ ↦ ⟨s, hs, Set.mem_Iic.mp hsc⟩,
    fun ⟨s, hs, hsc⟩ ↦ ⟨s, hs, Set.mem_Iic.mpr hsc⟩⟩

/-- For any subset $S$, $S \cap {\downarrow}c = \emptyset$ is equivalent to $c \notin {\uparrow}S$.
-/
theorem inter_Iic_eq_empty_iff_notMem_upset {P : Type v} [PartialOrder P] {S : Set P} {c : P} :
    S ∩ Set.Iic c = ∅ ↔ c ∉ upset S := by
  rw [← inter_Iic_nonempty_iff_mem_upset, Set.not_nonempty_iff_eq_empty]

/-- In any poset with bottom, $\bot \notin {\uparrow}S$ if and only if $\bot \notin S$. -/
theorem bot_notMem_upset_iff {P : Type v} [PartialOrder P] [OrderBot P] {S : Set P} :
    (⊥ : P) ∉ upset S ↔ (⊥ : P) ∉ S := by
  rw [mem_upset_iff]
  exact ⟨fun h hb ↦ h ⟨⊥, hb, le_rfl⟩, fun h ⟨t, ht, htb⟩ ↦ h (le_bot_iff.mp htb ▸ ht)⟩

/-- If $L$ is a finite join-sublattice and $L \cap {\downarrow}c$ is nonempty, then
$\alpha_L(c) \in L$. -/
theorem IsJoinSublattice.alphaVal_mem_of_nonempty {L : Set C} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {c : C} (hne : (L ∩ Set.Iic c).Nonempty) :
    alphaVal L hL c ∈ L :=
  hJoin.hatSet_eq.subset (alphaVal_mem_hatSet_of_nonempty hL hne)

/-- For any finite join-sublattice $L$ and $c \in \mathcal{C}$ (whether $\bot \in L$ or $\bot \notin
L$), $\alpha_L(c) \in L$ holds if and only if $L \cap {\downarrow}c$ is nonempty. -/
theorem IsJoinSublattice.alphaVal_mem_iff_inter_Iic_nonempty {L : Set C} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {c : C} :
    alphaVal L hL c ∈ L ↔ (L ∩ Set.Iic c).Nonempty :=
  ⟨fun hmem ↦ ⟨alphaVal L hL c, hmem, Set.mem_Iic.mpr (alphaVal_le hL c)⟩,
    hJoin.alphaVal_mem_of_nonempty hL⟩

/-- For any finite join-sublattice $L$ and $c \in \mathcal{C}$, $\alpha_L(c) \in L$ holds if and
only if $c \in {\uparrow}L$. -/
theorem IsJoinSublattice.alphaVal_mem_iff_mem_upset {L : Set C} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {c : C} :
    alphaVal L hL c ∈ L ↔ c ∈ upset L :=
  (hJoin.alphaVal_mem_iff_inter_Iic_nonempty hL).trans inter_Iic_nonempty_iff_mem_upset

end Semilattice

section ExtIntGridJoinSublattice

/-- Every cartesian subset $S_1 \times \cdots \times S_n \subseteq \overline{\mathbb{Z}}^n$ is a
join-sublattice. -/
theorem isJoinSublattice_cartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} :
    IsJoinSublattice (cartSet S) :=
  fun _ hT hTS hne ↦ mub_mem_cartSet hTS hT hne

/-- Every extended cartesian subset $\overline{S} \subseteq \overline{\mathbb{Z}}^n$ is a
join-sublattice. -/
@[simp]
theorem isJoinSublattice_extCartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} :
    IsJoinSublattice (extCartSet S) :=
  isJoinSublattice_iff_hatSet_eq.mpr hatSet_extCartSet

/-- Every extended box $\overline{[a, b]} \subseteq \overline{\mathbb{Z}}^n$ is a join-sublattice.
-/
@[simp]
theorem isJoinSublattice_extBox {n : ℕ} {a b : IntGrid n} :
    IsJoinSublattice (extBox a b) :=
  isJoinSublattice_extCartSet

/-- The singleton subset $L = \{(0)\} \subseteq \overline{\mathbb{Z}}^1$, providing a finite
join-sublattice with $\hat{L} = L$ and $(-\infty) \notin L$. -/
def singletonZeroSublattice : Set (ExtIntGrid 1) :=
  {fun _ ↦ (0 : WithBot ℤ)}

theorem singletonZeroSublattice_def :
    singletonZeroSublattice = ({fun _ ↦ (0 : WithBot ℤ)} : Set (ExtIntGrid 1)) := rfl

theorem singletonZeroSublattice_finite : singletonZeroSublattice.Finite :=
  Set.finite_singleton _

theorem isJoinSublattice_singletonZeroSublattice : IsJoinSublattice singletonZeroSublattice :=
  isJoinSublattice_singleton _

theorem hatSet_singletonZeroSublattice :
    hatSet singletonZeroSublattice = singletonZeroSublattice :=
  isJoinSublattice_singletonZeroSublattice.hatSet_eq

theorem bot_notMem_singletonZeroSublattice :
    (⊥ : ExtIntGrid 1) ∉ singletonZeroSublattice := by
  intro hbot
  have h0 : ((⊥ : ExtIntGrid 1) 0 : WithBot ℤ) = (0 : WithBot ℤ) :=
    congr_fun (Set.mem_singleton_iff.mp hbot) 0
  exact WithBot.bot_ne_coe h0

/-- On $\overline{\mathbb{Z}}^1$, $L = \{(0)\}$ is finite and satisfies `IsJoinSublattice L` and
$\hat{L} = L$, yet $\emptyset \subseteq L$ is finite with $\mathrm{mub}(\emptyset) = (-\infty)
\notin L$. Consequently, omitting nonemptiness on finite subsets $S \subseteq L$ breaks equivalence
with $\hat{L} = L$. -/
theorem singleton_zero_hatSet_eq_and_empty_mub_notMem :
    singletonZeroSublattice.Finite ∧
      IsJoinSublattice singletonZeroSublattice ∧
      hatSet singletonZeroSublattice = singletonZeroSublattice ∧
      (∅ : Set (ExtIntGrid 1)) ⊆ singletonZeroSublattice ∧
      (∅ : Set (ExtIntGrid 1)).Finite ∧
      mub (∅ : Set (ExtIntGrid 1)) Set.finite_empty ∉ singletonZeroSublattice ∧
      ¬ (∀ (S : Set (ExtIntGrid 1)) (hS : S.Finite),
        S ⊆ singletonZeroSublattice → mub S hS ∈ singletonZeroSublattice) := by
  refine ⟨singletonZeroSublattice_finite, isJoinSublattice_singletonZeroSublattice,
    hatSet_singletonZeroSublattice, Set.empty_subset _, Set.finite_empty, ?_, ?_⟩
  · rw [mub_empty]
    exact bot_notMem_singletonZeroSublattice
  · rw [forall_finite_mub_mem_iff]
    exact fun h ↦ bot_notMem_singletonZeroSublattice h.2

end ExtIntGridJoinSublattice

end JoinSublattice

/-! ### Zero-extension functor $N \mapsto \tilde{N}$ from $RL$-modules to $R\tilde{L}$-modules -/

section TildeExtend

variable (R : Type u) [CommRing R] {C : Type v} [SemilatticeSup C] [OrderBot C]

/-- Pointwise object value of $\tilde{N}(t)$ on $\tilde{L}$. -/
noncomputable def tildeExtendObjVal (L : Set C) (N : ↥L ⥤ ModuleCat.{max v u} R)
    (t : ↥(tildeSet L)) : ModuleCat.{max v u} R :=
  @dite (ModuleCat.{max v u} R) (t.1 ∈ L) (Classical.dec (t.1 ∈ L))
    (fun ht ↦ N.obj ⟨t.1, ht⟩)
    (fun _ ↦ ModuleCat.of R PUnit.{max v u + 1})

theorem tildeExtendObjVal_of_mem {L : Set C} (N : ↥L ⥤ ModuleCat.{max v u} R)
    (t : ↥(tildeSet L)) (ht : t.1 ∈ L) :
    tildeExtendObjVal R L N t = N.obj ⟨t.1, ht⟩ :=
  @dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht (ModuleCat.{max v u} R)
    (fun ht' ↦ N.obj ⟨t.1, ht'⟩) (fun _ ↦ ModuleCat.of R PUnit.{max v u + 1})

theorem tildeExtendObjVal_of_notMem {L : Set C} (N : ↥L ⥤ ModuleCat.{max v u} R)
    (t : ↥(tildeSet L)) (ht : t.1 ∉ L) :
    tildeExtendObjVal R L N t = ModuleCat.of R PUnit.{max v u + 1} :=
  @dite_eq_right (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht (ModuleCat.{max v u} R)
    (fun ht' ↦ N.obj ⟨t.1, ht'⟩) (fun _ ↦ ModuleCat.of R PUnit.{max v u + 1})

theorem isZero_tildeExtendObjVal_of_notMem {L : Set C} (N : ↥L ⥤ ModuleCat.{max v u} R)
    {t : ↥(tildeSet L)} (ht : t.1 ∉ L) :
    Limits.IsZero (tildeExtendObjVal R L N t) := by
  rw [tildeExtendObjVal_of_notMem R N t ht]
  exact ModuleCat.isZero_of_subsingleton _

/-- Object-level zero-extension $\tilde{N} \colon \tilde{L} \to R\text{-}\mathbf{Mod}$ of an
$RL$-module $N$ on a join-sublattice $L \subseteq \mathcal{C}$, setting $\tilde{N}(\bot) = 0$ when
$\bot \notin L$ and $\tilde{N}(c) = N(c)$ for $c \in L$. -/
noncomputable def tildeExtendMod (L : Set C) (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) : ↥(tildeSet L) ⥤ ModuleCat.{max v u} R where
  obj t := tildeExtendObjVal R L N t
  map {t₁ t₂} f :=
    @dite (tildeExtendObjVal R L N t₁ ⟶ tildeExtendObjVal R L N t₂)
      (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L))
      (fun ht₁ ↦
        eqToHom (tildeExtendObjVal_of_mem R N t₁ ht₁) ≫
          N.map (homOfLE (f.le : (⟨t₁.1, ht₁⟩ : ↥L) ≤
            ⟨t₂.1, hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le⟩)) ≫
          eqToHom
            (tildeExtendObjVal_of_mem R N t₂
              (hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le)).symm)
      (fun _ ↦ 0)
  map_id t := by
    by_cases ht : t.1 ∈ L
    · rw [@dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht]
      have hhom (u : (⟨t.1, ht⟩ : ↥L) ⟶ ⟨t.1, ht⟩) : N.map u = 𝟙 _ := by
        rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id]
      rw [hhom, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · exact (isZero_tildeExtendObjVal_of_notMem R N ht).eq_of_src _ _
  map_comp {t₁ t₂ t₃} f g := by
    by_cases ht₁ : t₁.1 ∈ L
    · have ht₂ : t₂.1 ∈ L := hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le
      rw [@dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁,
        @dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁,
        @dite_eq_left (t₂.1 ∈ L) (Classical.dec (t₂.1 ∈ L)) ht₂]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Functor.map_comp_assoc]
      congr 2
    · exact (isZero_tildeExtendObjVal_of_notMem R N ht₁).eq_of_src _ _

/-- Morphism-level zero-extension $\tilde{\varphi} \colon \tilde{N}_1 \to \tilde{N}_2$ of a
morphism $\varphi \colon N_1 \to N_2$ of $RL$-modules. -/
noncomputable def tildeExtendMap (L : Set C) (hJoin : IsJoinSublattice L)
    {N₁ N₂ : ↥L ⥤ ModuleCat.{max v u} R} (φ : N₁ ⟶ N₂) :
    tildeExtendMod R L hJoin N₁ ⟶ tildeExtendMod R L hJoin N₂ where
  app t :=
    @dite (tildeExtendObjVal R L N₁ t ⟶ tildeExtendObjVal R L N₂ t)
      (t.1 ∈ L) (Classical.dec (t.1 ∈ L))
      (fun ht ↦
        eqToHom (tildeExtendObjVal_of_mem R N₁ t ht) ≫
          φ.app ⟨t.1, ht⟩ ≫
          eqToHom (tildeExtendObjVal_of_mem R N₂ t ht).symm)
      (fun _ ↦ 0)
  naturality {t₁ t₂} f := by
    by_cases ht₁ : t₁.1 ∈ L
    · have ht₂ : t₂.1 ∈ L := hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le
      change (tildeExtendMod R L hJoin N₁).map f ≫ _ =
        _ ≫ (tildeExtendMod R L hJoin N₂).map f
      dsimp only [tildeExtendMod]
      rw [@dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁,
        @dite_eq_left (t₂.1 ∈ L) (Classical.dec (t₂.1 ∈ L)) ht₂,
        @dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁,
        @dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (N₁.map _), φ.naturality, Category.assoc]
    · exact (isZero_tildeExtendObjVal_of_notMem R N₁ ht₁).eq_of_src _ _

/-- The zero-extension functor $N \mapsto \tilde{N}$ from $RL$-modules to $R\tilde{L}$-modules for
a join-sublattice $L \subseteq \mathcal{C}$, setting $\tilde{N}(\bot) = 0$ when $\bot \notin L$ and
$\tilde{N}(c) = N(c)$ for $c \in L$. -/
noncomputable def tildeExtendFunctor (L : Set C) (hJoin : IsJoinSublattice L) :
    (↥L ⥤ ModuleCat.{max v u} R) ⥤ (↥(tildeSet L) ⥤ ModuleCat.{max v u} R) where
  obj N := tildeExtendMod R L hJoin N
  map φ := tildeExtendMap R L hJoin φ
  map_id N := by
    ext t : 2
    by_cases ht : t.1 ∈ L
    · dsimp only [tildeExtendMap, tildeExtendMod, NatTrans.id_app]
      rw [@dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    · exact (isZero_tildeExtendObjVal_of_notMem R N ht).eq_of_src _ _
  map_comp {N₁ N₂ N₃} φ ψ := by
    ext t : 2
    dsimp only [tildeExtendMap, tildeExtendMod, NatTrans.comp_app]
    by_cases ht : t.1 ∈ L
    · rw [@dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht,
        @dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht,
        @dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [@dite_eq_right (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht,
        @dite_eq_right (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht, zero_comp]

/-- At any $t \in \tilde{L}$ with $t \in L$, $\tilde{N}(t)$ equals $N(t)$. -/
theorem tildeExtendFunctor_obj_obj_of_mem {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) (t : ↥(tildeSet L)) (ht : t.1 ∈ L) :
    ((tildeExtendFunctor R L hJoin).obj N).obj t = N.obj ⟨t.1, ht⟩ :=
  tildeExtendObjVal_of_mem R N t ht

/-- Canonical isomorphism $\tilde{N}(t) \cong N(t)$ for $t \in \tilde{L}$ with $t \in L$. -/
noncomputable def tildeExtendFunctorObjIsoOfMem {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) (t : ↥(tildeSet L)) (ht : t.1 ∈ L) :
    ((tildeExtendFunctor R L hJoin).obj N).obj t ≅ N.obj ⟨t.1, ht⟩ :=
  eqToIso (tildeExtendFunctor_obj_obj_of_mem R hJoin N t ht)

/-- Transition morphism formula for $\tilde{N}$ along $t_1 \le t_2$ when $t_1 \in L$. -/
theorem tildeExtendFunctor_obj_map_of_mem {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) {t₁ t₂ : ↥(tildeSet L)} (f : t₁ ⟶ t₂) (ht₁ : t₁.1 ∈ L) :
    ((tildeExtendFunctor R L hJoin).obj N).map f =
      eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N t₁ ht₁) ≫
        N.map (homOfLE (f.le : (⟨t₁.1, ht₁⟩ : ↥L) ≤
          ⟨t₂.1, hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le⟩)) ≫
        eqToHom
          (tildeExtendFunctor_obj_obj_of_mem R hJoin N t₂
            (hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le)).symm :=
  @dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁ _ _ _

/-- Component formula for `(tildeExtendFunctor R L hJoin).map φ` at $t \in \tilde{L}$ with
$t \in L$. -/
theorem tildeExtendFunctor_map_app_of_mem {L : Set C} (hJoin : IsJoinSublattice L)
    {N₁ N₂ : ↥L ⥤ ModuleCat.{max v u} R} (φ : N₁ ⟶ N₂) (t : ↥(tildeSet L)) (ht : t.1 ∈ L) :
    ((tildeExtendFunctor R L hJoin).map φ).app t =
      eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N₁ t ht) ≫
        φ.app ⟨t.1, ht⟩ ≫
        eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N₂ t ht).symm :=
  @dite_eq_left (t.1 ∈ L) (Classical.dec (t.1 ∈ L)) ht _ _ _

/-- At any $t \in \tilde{L}$ with $t \notin L$, $\tilde{N}(t)$ is a zero $R$-module. -/
theorem isZero_tildeExtendFunctor_obj_of_notMem {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) {t : ↥(tildeSet L)} (ht : t.1 ∉ L) :
    Limits.IsZero (((tildeExtendFunctor R L hJoin).obj N).obj t) :=
  isZero_tildeExtendObjVal_of_notMem R N ht

/-- When $\bot \notin L$, $\tilde{N}(\bot)$ is a zero $R$-module. -/
theorem isZero_tildeExtendFunctor_bot_of_bot_notMem {L : Set C} (hJoin : IsJoinSublattice L)
    (hbot : (⊥ : C) ∉ L) (N : ↥L ⥤ ModuleCat.{max v u} R) :
    Limits.IsZero (((tildeExtendFunctor R L hJoin).obj N).obj ⟨⊥, bot_mem_tildeSet⟩) :=
  isZero_tildeExtendFunctor_obj_of_notMem R hJoin N hbot

/-- `tildeExtendFunctor` preserves zero morphisms. -/
instance instPreservesZeroMorphismsTildeExtendFunctor (L : Set C) (hJoin : IsJoinSublattice L) :
    (tildeExtendFunctor R L hJoin).PreservesZeroMorphisms where
  map_zero N₁ N₂ := by
    ext t : 2
    by_cases ht : t.1 ∈ L
    · rw [tildeExtendFunctor_map_app_of_mem R hJoin 0 t ht]
      simp only [NatTrans.app_zero, zero_comp, comp_zero]
    · exact (isZero_tildeExtendFunctor_obj_of_notMem R hJoin N₁ ht).eq_of_src _ _

/-- `tildeExtendFunctor` sends zero $RL$-modules to zero $R\tilde{L}$-modules. -/
theorem isZero_tildeExtendFunctor_obj {L : Set C} (hJoin : IsJoinSublattice L)
    {N : ↥L ⥤ ModuleCat.{max v u} R} (hN : Limits.IsZero N) :
    Limits.IsZero ((tildeExtendFunctor R L hJoin).obj N) :=
  (tildeExtendFunctor R L hJoin).map_isZero hN

/-- Full subposet inclusion $L \hookrightarrow \tilde{L}$ given by `self_subset_tildeSet`. -/
@[implicit_reducible]
def inclLTilde (L : Set C) : ↥L ⥤ ↥(tildeSet L) :=
  Monotone.functor (f := fun x : ↥L ↦ (⟨x.1, self_subset_tildeSet x.2⟩ : ↥(tildeSet L)))
    fun _ _ h ↦ h

@[simp, grind =]
theorem inclLTilde_obj (L : Set C) (x : ↥L) :
    (inclLTilde L).obj x = ⟨x.1, self_subset_tildeSet x.2⟩ := rfl

@[simp, grind =]
theorem inclLTilde_map (L : Set C) {x y : ↥L} (f : x ⟶ y) :
    (inclLTilde L).map f = homOfLE f.le := rfl

/-- Restricting $\tilde{N}$ from $\tilde{L}$ back to $L$ recovers $N$ up to canonical natural
isomorphism. -/
noncomputable def resLTildeExtendIso {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) :
    (resMod R (inclLTilde L)).obj ((tildeExtendFunctor R L hJoin).obj N) ≅ N :=
  NatIso.ofComponents
    (fun x ↦ tildeExtendFunctorObjIsoOfMem R hJoin N ((inclLTilde L).obj x) x.2)
    (fun {x₁ x₂} f ↦ by
      change ((tildeExtendFunctor R L hJoin).obj N).map ((inclLTilde L).map f) ≫
          eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N _ x₂.2) =
        eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N _ x₁.2) ≫ N.map f
      rw [tildeExtendFunctor_obj_map_of_mem R hJoin N ((inclLTilde L).map f) x₁.2]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      congr 1)

theorem resLTildeExtendIso_hom_app {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) (x : ↥L) :
    (resLTildeExtendIso R hJoin N).hom.app x =
      eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N ((inclLTilde L).obj x) x.2) := rfl

theorem resLTildeExtendIso_inv_app {L : Set C} (hJoin : IsJoinSublattice L)
    (N : ↥L ⥤ ModuleCat.{max v u} R) (x : ↥L) :
    (resLTildeExtendIso R hJoin N).inv.app x =
      eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N ((inclLTilde L).obj x) x.2).symm := rfl

/-- Functor-level natural isomorphism $\tilde{(-)} \⋙ \mathrm{res}_{L \hookrightarrow \tilde{L}}
\cong \mathrm{id}_{RL\text{-}\mathbf{Mod}}$. -/
noncomputable def resLTildeExtendNatIso {L : Set C} (hJoin : IsJoinSublattice L) :
    tildeExtendFunctor R L hJoin ⋙ resMod R (inclLTilde L) ≅ 𝟭 (↥L ⥤ ModuleCat.{max v u} R) :=
  NatIso.ofComponents (resLTildeExtendIso R hJoin)
    (fun {N₁ N₂} φ ↦ by
      ext x : 2
      change ((tildeExtendFunctor R L hJoin).map φ).app ((inclLTilde L).obj x) ≫
          eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N₂ _ x.2) =
        eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N₁ _ x.2) ≫ φ.app x
      rw [tildeExtendFunctor_map_app_of_mem R hJoin φ ((inclLTilde L).obj x) x.2]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl)

/-- When $\bot \in L$, $\tilde{L} = L$ and $\tilde{N}$ agrees with $N$ along the equality order
isomorphism `Set.orderIsoOfEq (tildeSet L) L`. -/
noncomputable def tildeExtendFunctorObjIsoOfBotMem {L : Set C} (hJoin : IsJoinSublattice L)
    (hbot : (⊥ : C) ∈ L) (N : ↥L ⥤ ModuleCat.{max v u} R) :
    ((tildeExtendFunctor R L hJoin).obj N) ≅
      (resMod R (Set.orderIsoOfEq (tildeSet L) L
        (hJoin.tildeSet_eq_self_of_bot_mem hbot)).equivalence.functor).obj N :=
  NatIso.ofComponents
    (fun t ↦ tildeExtendFunctorObjIsoOfMem R hJoin N t
      ((hJoin.tildeSet_eq_self_of_bot_mem hbot).subset t.2))
    (fun {t₁ t₂} f ↦ by
      have ht₁ : t₁.1 ∈ L := (hJoin.tildeSet_eq_self_of_bot_mem hbot).subset t₁.2
      have ht₂ : t₂.1 ∈ L := (hJoin.tildeSet_eq_self_of_bot_mem hbot).subset t₂.2
      change ((tildeExtendFunctor R L hJoin).obj N).map f ≫
          eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N t₂ ht₂) =
        eqToHom (tildeExtendFunctor_obj_obj_of_mem R hJoin N t₁ ht₁) ≫
          N.map (homOfLE f.le)
      rw [tildeExtendFunctor_obj_map_of_mem R hJoin N f ht₁]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- Zero-extension $N \mapsto \tilde{N}$ is fully faithful. -/
noncomputable def fullyFaithfulTildeExtendFunctor (L : Set C) (hJoin : IsJoinSublattice L) :
    (tildeExtendFunctor R L hJoin).FullyFaithful where
  preimage {N₁ N₂} ψ :=
    (resLTildeExtendIso R hJoin N₁).inv ≫
      (resMod R (inclLTilde L)).map ψ ≫
      (resLTildeExtendIso R hJoin N₂).hom
  map_preimage {N₁ N₂} ψ := by
    ext ⟨tval, tmem⟩ : 2
    by_cases ht : tval ∈ L
    · rw [tildeExtendFunctor_map_app_of_mem R hJoin _ ⟨tval, tmem⟩ ht]
      simp only [NatTrans.comp_app, resMod_map_app, inclLTilde_obj, resLTildeExtendIso_inv_app,
        resLTildeExtendIso_hom_app, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp, Category.comp_id]
    · exact (isZero_tildeExtendFunctor_obj_of_notMem R hJoin N₁ ht).eq_of_src _ _
  preimage_map {N₁ N₂} φ := by
    ext ⟨xval, xmem⟩ : 2
    simp only [NatTrans.comp_app, resMod_map_app, inclLTilde_obj, resLTildeExtendIso_inv_app,
      resLTildeExtendIso_hom_app]
    rw [tildeExtendFunctor_map_app_of_mem R hJoin φ ⟨xval, self_subset_tildeSet xmem⟩ xmem]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]

/-- The zero-extension functor `tildeExtendFunctor` is full. -/
instance instFullTildeExtendFunctor (L : Set C) (hJoin : IsJoinSublattice L) :
    (tildeExtendFunctor R L hJoin).Full :=
  (fullyFaithfulTildeExtendFunctor R L hJoin).full

/-- The zero-extension functor `tildeExtendFunctor` is faithful. -/
instance instFaithfulTildeExtendFunctor (L : Set C) (hJoin : IsJoinSublattice L) :
    (tildeExtendFunctor R L hJoin).Faithful :=
  (fullyFaithfulTildeExtendFunctor R L hJoin).faithful

variable {R}

/-- Every zero $R$-module `ModuleCat.of R PUnit` is finitely presented over $R$. -/
private instance instFinitePresentationModuleCatPUnit :
    Module.FinitePresentation R (ModuleCat.of R PUnit.{max v u + 1}) :=
  Module.finitePresentation_of_surjective (0 : (Fin 0 → R) →ₗ[R] PUnit.{max v u + 1})
    (fun x ↦ ⟨0, Subsingleton.elim _ x⟩) (by rw [LinearMap.ker_zero]; exact Module.Finite.fg_top)

/-- Zero-extension preserves pointwise finite presentation. -/
theorem IsPointwiseFinitelyPresented.tildeExtendFunctor_obj {L : Set C}
    (hJoin : IsJoinSublattice L) {N : ↥L ⥤ ModuleCat.{max v u} R}
    (hFP : IsPointwiseFinitelyPresented N) :
    IsPointwiseFinitelyPresented ((tildeExtendFunctor R L hJoin).obj N) := by
  intro t
  by_cases ht : t.1 ∈ L
  · have := (isPointwiseFinitelyPresented_iff N).mp hFP ⟨t.1, ht⟩
    exact Module.FinitePresentation.of_equiv
      (tildeExtendFunctorObjIsoOfMem R hJoin N t ht).symm.toLinearEquiv
  · have hEq : ((tildeExtendFunctor R L hJoin).obj N).obj t =
        ModuleCat.of R PUnit.{max v u + 1} :=
      tildeExtendObjVal_of_notMem R N t ht
    rw [hEq]
    infer_instance

/-- For any ambient $R\mathcal{C}$-module $M$ satisfying $M(\bot) \cong 0$ whenever $\bot \notin L$,
the zero-extension $\widetilde{\mathrm{res}_L M}$ is naturally isomorphic to
$\mathrm{res}_{\tilde{L}} M$. -/
noncomputable def tildeExtendResSubposetIso {L : Set C} (hJoin : IsJoinSublattice L)
    (M : C ⥤ ModuleCat.{max v u} R) (hBot : (⊥ : C) ∉ L → Limits.IsZero (M.obj ⊥)) :
    (tildeExtendFunctor R L hJoin).obj ((resSubposet R L).obj M) ≅
      (resSubposet R (tildeSet L)).obj M :=
  NatIso.ofComponents
    (fun t ↦ @dite _ (t.1 ∈ L) (Classical.dec (t.1 ∈ L))
      (fun ht ↦ tildeExtendFunctorObjIsoOfMem R hJoin ((resSubposet R L).obj M) t ht)
      (fun ht ↦
        have htBot : t.1 = ⊥ := by
          have hmem : t.1 ∈ L ∪ {⊥} := hJoin.tildeSet_eq.subset t.2
          exact hmem.elim (fun h ↦ False.elim (ht h)) Set.mem_singleton_iff.mp
        have hbotNotMem : (⊥ : C) ∉ L := by rwa [← htBot]
        have hZ₁ : Limits.IsZero
            (((tildeExtendFunctor R L hJoin).obj ((resSubposet R L).obj M)).obj t) :=
          isZero_tildeExtendFunctor_obj_of_notMem R hJoin ((resSubposet R L).obj M) ht
        have hZ₂ : Limits.IsZero (((resSubposet R (tildeSet L)).obj M).obj t) := by
          change Limits.IsZero (M.obj t.1)
          rw [htBot]
          exact hBot hbotNotMem
        { hom := 0
          inv := 0
          hom_inv_id := hZ₁.eq_of_src _ _
          inv_hom_id := hZ₂.eq_of_src _ _ }))
    (fun {t₁ t₂} f ↦ by
      by_cases ht₁ : t₁.1 ∈ L
      · have ht₂ : t₂.1 ∈ L := hJoin.mem_of_mem_tildeSet_of_le ht₁ t₂.2 f.le
        simp only [@dite_eq_left (t₁.1 ∈ L) (Classical.dec (t₁.1 ∈ L)) ht₁,
          @dite_eq_left (t₂.1 ∈ L) (Classical.dec (t₂.1 ∈ L)) ht₂]
        change ((tildeExtendFunctor R L hJoin).obj ((resSubposet R L).obj M)).map f ≫
            (tildeExtendFunctorObjIsoOfMem R hJoin ((resSubposet R L).obj M) t₂ ht₂).hom =
          (tildeExtendFunctorObjIsoOfMem R hJoin ((resSubposet R L).obj M) t₁ ht₁).hom ≫
            M.map (homOfLE f.le)
        rw [tildeExtendFunctor_obj_map_of_mem R hJoin ((resSubposet R L).obj M) f ht₁]
        dsimp only [tildeExtendFunctorObjIsoOfMem, eqToIso.hom]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rfl
      · exact (isZero_tildeExtendFunctor_obj_of_notMem R hJoin
          ((resSubposet R L).obj M) ht₁).eq_of_src _ _)

end TildeExtend

/-! ### Perling's $\mathrm{zip}_L$ and $\mathrm{unzip}_L$ functors on $\overline{\mathbb{Z}}^n$ -/

section ZipUnzip

variable (R : Type u) [CommRing R] {n : ℕ}

/-- Perling's zip functor $\mathrm{zip}_L \colon R\mathbb{Z}^n\text{-}\mathbf{Mod} \to
RL\text{-}\mathbf{Mod}$ mapping an $R\mathbb{Z}^n$-module $M$ to $\mathrm{res}_L \overline{M}$. -/
noncomputable def zipFunctor (L : Set (ExtIntGrid n)) :
    (IntGrid n ⥤ ModuleCat.{u} R) ⥤ (↥L ⥤ ModuleCat.{u} R) :=
  coinduceExt R n ⋙ resSubposet R L

theorem zipFunctor_def (L : Set (ExtIntGrid n)) :
    zipFunctor R L = coinduceExt R n ⋙ resSubposet R L := rfl

theorem zipFunctor_obj (L : Set (ExtIntGrid n)) (M : IntGrid n ⥤ ModuleCat.{u} R) :
    (zipFunctor R L).obj M = (resSubposet R L).obj ((coinduceExt R n).obj M) := rfl

theorem zipFunctor_obj_obj (L : Set (ExtIntGrid n)) (M : IntGrid n ⥤ ModuleCat.{u} R) (s : ↥L) :
    ((zipFunctor R L).obj M).obj s = ((coinduceExt R n).obj M).obj s.1 := rfl

theorem zipFunctor_obj_map (L : Set (ExtIntGrid n)) (M : IntGrid n ⥤ ModuleCat.{u} R)
    {s₁ s₂ : ↥L} (f : s₁ ⟶ s₂) :
    ((zipFunctor R L).obj M).map f = ((coinduceExt R n).obj M).map (homOfLE f.le) := rfl

theorem zipFunctor_map (L : Set (ExtIntGrid n)) {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R}
    (φ : M₁ ⟶ M₂) :
    (zipFunctor R L).map φ = (resSubposet R L).map ((coinduceExt R n).map φ) := rfl

/-- Perling's `zipFunctor` preserves zero morphisms. -/
instance instPreservesZeroMorphismsZipFunctor (L : Set (ExtIntGrid n)) :
    (zipFunctor R L).PreservesZeroMorphisms where
  map_zero M₁ M₂ := by
    rw [zipFunctor_map, Functor.map_zero]
    rfl

theorem isZero_zipFunctor_obj (L : Set (ExtIntGrid n)) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hM : Limits.IsZero M) : Limits.IsZero ((zipFunctor R L).obj M) :=
  (zipFunctor R L).map_isZero hM

/-- Pointwise object value of $(\mathrm{unzip}_L N)(c)$ on $\overline{\mathbb{Z}}^n$. -/
noncomputable def unzipObjVal (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R)
    (c : ExtIntGrid n) : ModuleCat.{u} R :=
  @dite (ModuleCat.{u} R) (L ∩ Set.Iic c).Nonempty (Classical.dec (L ∩ Set.Iic c).Nonempty)
    (fun hne ↦ N.obj ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
      hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩)
    (fun _ ↦ ModuleCat.of R PUnit.{u + 1})

theorem unzipObjVal_of_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hne : (L ∩ Set.Iic c).Nonempty) :
    unzipObjVal R L hL hJoin N c =
      N.obj ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
        hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ :=
  @dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec (L ∩ Set.Iic c).Nonempty) hne
    (ModuleCat.{u} R)
    (fun hne' ↦ N.obj ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
      hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne'⟩)
    (fun _ ↦ ModuleCat.of R PUnit.{u + 1})

theorem unzipObjVal_of_not_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hne : ¬ (L ∩ Set.Iic c).Nonempty) :
    unzipObjVal R L hL hJoin N c = ModuleCat.of R PUnit.{u + 1} :=
  @dite_eq_right (L ∩ Set.Iic c).Nonempty (Classical.dec (L ∩ Set.Iic c).Nonempty) hne
    (ModuleCat.{u} R)
    (fun hne' ↦ N.obj ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
      hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne'⟩)
    (fun _ ↦ ModuleCat.of R PUnit.{u + 1})

theorem isZero_unzipObjVal_of_not_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hne : ¬ (L ∩ Set.Iic c).Nonempty) :
    Limits.IsZero (unzipObjVal R L hL hJoin N c) := by
  rw [unzipObjVal_of_not_nonempty R hL hJoin N hne]
  exact ModuleCat.isZero_of_subsingleton _

/-- Object-level construction of $\mathrm{unzip}_L N$ on $\overline{\mathbb{Z}}^n$, sending $c$ to
$N(\mathrm{mub}(L \cap {\downarrow}c))$ if $L \cap {\downarrow}c \ne \emptyset$ and to $0$
otherwise. -/
noncomputable def unzipMod (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) :
    ExtIntGrid n ⥤ ModuleCat.{u} R where
  obj c := unzipObjVal R L hL hJoin N c
  map {c₁ c₂} f :=
    @dite (unzipObjVal R L hL hJoin N c₁ ⟶ unzipObjVal R L hL hJoin N c₂)
      (L ∩ Set.Iic c₁).Nonempty (Classical.dec (L ∩ Set.Iic c₁).Nonempty)
      (fun hne₁ ↦
        eqToHom (unzipObjVal_of_nonempty R hL hJoin N hne₁) ≫
          N.map (homOfLE (mub_mono (hL.inter_of_left _) (hL.inter_of_left _)
            (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr f.le)))) ≫
          eqToHom (unzipObjVal_of_nonempty R hL hJoin N
            (hne₁.mono (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr f.le)))).symm)
      (fun _ ↦ 0)
  map_id c := by
    by_cases hne : (L ∩ Set.Iic c).Nonempty
    · rw [@dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne]
      let x₀ : ↥L := ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
        hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩
      have hhom (u : x₀ ⟶ x₀) : N.map u = 𝟙 _ := by
        rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id]
      rw [hhom, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · exact (isZero_unzipObjVal_of_not_nonempty R hL hJoin N hne).eq_of_src _ _
  map_comp {c₁ c₂ c₃} f g := by
    by_cases hne₁ : (L ∩ Set.Iic c₁).Nonempty
    · have hne₂ : (L ∩ Set.Iic c₂).Nonempty :=
        hne₁.mono (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr f.le))
      rw [@dite_eq_left (L ∩ Set.Iic c₁).Nonempty (Classical.dec _) hne₁,
        @dite_eq_left (L ∩ Set.Iic c₁).Nonempty (Classical.dec _) hne₁,
        @dite_eq_left (L ∩ Set.Iic c₂).Nonempty (Classical.dec _) hne₂]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Functor.map_comp_assoc]
      congr 2
    · exact (isZero_unzipObjVal_of_not_nonempty R hL hJoin N hne₁).eq_of_src _ _

/-- Morphism-level construction of $\mathrm{unzip}_L \varphi \colon \mathrm{unzip}_L N_1 \to
\mathrm{unzip}_L N_2$. -/
noncomputable def unzipMap (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {N₁ N₂ : ↥L ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂) :
    unzipMod R L hL hJoin N₁ ⟶ unzipMod R L hL hJoin N₂ where
  app c :=
    @dite (unzipObjVal R L hL hJoin N₁ c ⟶ unzipObjVal R L hL hJoin N₂ c)
      (L ∩ Set.Iic c).Nonempty (Classical.dec (L ∩ Set.Iic c).Nonempty)
      (fun hne ↦
        eqToHom (unzipObjVal_of_nonempty R hL hJoin N₁ hne) ≫
          φ.app ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
            hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ ≫
          eqToHom (unzipObjVal_of_nonempty R hL hJoin N₂ hne).symm)
      (fun _ ↦ 0)
  naturality {c₁ c₂} f := by
    by_cases hne₁ : (L ∩ Set.Iic c₁).Nonempty
    · have hne₂ : (L ∩ Set.Iic c₂).Nonempty :=
        hne₁.mono (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr f.le))
      change (unzipMod R L hL hJoin N₁).map f ≫ _ = _ ≫ (unzipMod R L hL hJoin N₂).map f
      dsimp only [unzipMod]
      rw [@dite_eq_left (L ∩ Set.Iic c₁).Nonempty (Classical.dec _) hne₁,
        @dite_eq_left (L ∩ Set.Iic c₂).Nonempty (Classical.dec _) hne₂,
        @dite_eq_left (L ∩ Set.Iic c₁).Nonempty (Classical.dec _) hne₁,
        @dite_eq_left (L ∩ Set.Iic c₁).Nonempty (Classical.dec _) hne₁]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (N₁.map _), φ.naturality, Category.assoc]
    · exact (isZero_unzipObjVal_of_not_nonempty R hL hJoin N₁ hne₁).eq_of_src _ _

/-- Perling's unzip functor $\mathrm{unzip}_L \colon RL\text{-}\mathbf{Mod} \to
R\overline{\mathbb{Z}}^n\text{-}\mathbf{Mod}$ for a finite join-sublattice $L \subseteq
\overline{\mathbb{Z}}^n$, sending $N$ at $c \in \overline{\mathbb{Z}}^n$ to
$N(\mathrm{mub}(L \cap {\downarrow}c))$ if $L \cap {\downarrow}c \ne \emptyset$ and to $0$
otherwise. -/
noncomputable def unzipFunctor (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) :
    (↥L ⥤ ModuleCat.{u} R) ⥤ (ExtIntGrid n ⥤ ModuleCat.{u} R) where
  obj N := unzipMod R L hL hJoin N
  map φ := unzipMap R L hL hJoin φ
  map_id N := by
    ext c : 2
    by_cases hne : (L ∩ Set.Iic c).Nonempty
    · dsimp only [unzipMap, unzipMod, NatTrans.id_app]
      rw [@dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne,
        Category.id_comp, eqToHom_trans, eqToHom_refl]
    · exact (isZero_unzipObjVal_of_not_nonempty R hL hJoin N hne).eq_of_src _ _
  map_comp {N₁ N₂ N₃} φ ψ := by
    ext c : 2
    dsimp only [unzipMap, unzipMod, NatTrans.comp_app]
    by_cases hne : (L ∩ Set.Iic c).Nonempty
    · rw [@dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne,
        @dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne,
        @dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [@dite_eq_right (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne,
        @dite_eq_right (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne, zero_comp]

/-- When $L \cap {\downarrow}c$ is nonempty, $(\mathrm{unzip}_L N)(c)$ equals
$N(\mathrm{mub}(L \cap {\downarrow}c))$. -/
theorem unzipFunctor_obj_obj_of_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hne : (L ∩ Set.Iic c).Nonempty) :
    ((unzipFunctor R L hL hJoin).obj N).obj c =
      N.obj ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
        hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ :=
  unzipObjVal_of_nonempty R hL hJoin N hne

/-- Canonical isomorphism $(\mathrm{unzip}_L N)(c) \cong N(\mathrm{mub}(L \cap {\downarrow}c))$ when
$L \cap {\downarrow}c$ is nonempty. -/
noncomputable def unzipFunctorObjIsoOfNonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hne : (L ∩ Set.Iic c).Nonempty) :
    ((unzipFunctor R L hL hJoin).obj N).obj c ≅
      N.obj ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
        hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ :=
  eqToIso (unzipFunctor_obj_obj_of_nonempty R hL hJoin N hne)

/-- Transition morphism formula for $\mathrm{unzip}_L N$ along $c_1 \le c_2$ when
$L \cap {\downarrow}c_1$ is nonempty. -/
theorem unzipFunctor_obj_map_of_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c₁ c₂ : ExtIntGrid n}
    (f : c₁ ⟶ c₂) (hne₁ : (L ∩ Set.Iic c₁).Nonempty) :
    ((unzipFunctor R L hL hJoin).obj N).map f =
      eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N hne₁) ≫
        N.map (homOfLE (mub_mono (hL.inter_of_left _) (hL.inter_of_left _)
          (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr f.le)))) ≫
        eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N
          (hne₁.mono (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr f.le)))).symm :=
  @dite_eq_left (L ∩ Set.Iic c₁).Nonempty (Classical.dec _) hne₁ _ _ _

/-- Component formula for `(unzipFunctor R L hL hJoin).map φ` when $L \cap {\downarrow}c$ is
nonempty. -/
theorem unzipFunctor_map_app_of_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {N₁ N₂ : ↥L ⥤ ModuleCat.{u} R} (φ : N₁ ⟶ N₂)
    {c : ExtIntGrid n} (hne : (L ∩ Set.Iic c).Nonempty) :
    ((unzipFunctor R L hL hJoin).map φ).app c =
      eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N₁ hne) ≫
        φ.app ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
          hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ ≫
        eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N₂ hne).symm :=
  @dite_eq_left (L ∩ Set.Iic c).Nonempty (Classical.dec _) hne _ _ _

/-- When $L \cap {\downarrow}c$ is not nonempty, $(\mathrm{unzip}_L N)(c)$ is a zero $R$-module. -/
theorem isZero_unzipFunctor_obj_of_not_nonempty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hne : ¬ (L ∩ Set.Iic c).Nonempty) :
    Limits.IsZero (((unzipFunctor R L hL hJoin).obj N).obj c) :=
  isZero_unzipObjVal_of_not_nonempty R hL hJoin N hne

/-- When $L \cap {\downarrow}c = \emptyset$, $(\mathrm{unzip}_L N)(c)$ is a zero $R$-module. -/
theorem isZero_unzipFunctor_obj_of_empty {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hemp : L ∩ Set.Iic c = ∅) :
    Limits.IsZero (((unzipFunctor R L hL hJoin).obj N).obj c) :=
  isZero_unzipFunctor_obj_of_not_nonempty R hL hJoin N
    (Set.not_nonempty_iff_eq_empty.mpr hemp)

/-- Outside ${\uparrow}L$, $(\mathrm{unzip}_L N)(c)$ is a zero $R$-module. -/
theorem isZero_unzipFunctor_obj_of_notMem_upset {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) {c : ExtIntGrid n}
    (hc : c ∉ upset L) :
    Limits.IsZero (((unzipFunctor R L hL hJoin).obj N).obj c) :=
  isZero_unzipFunctor_obj_of_empty R hL hJoin N (inter_Iic_eq_empty_iff_notMem_upset.mpr hc)

/-- For every $RL$-module $N$, the support of $\mathrm{unzip}_L N$ is contained in ${\uparrow}L$. -/
theorem modSupp_unzipFunctor_subset_upset {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) :
    modSupp ((unzipFunctor R L hL hJoin).obj N) ⊆ upset L := by
  intro c hc
  by_contra hcNot
  exact hc (isZero_unzipFunctor_obj_of_notMem_upset R hL hJoin N hcNot)

/-- Perling's `unzipFunctor` preserves zero morphisms. -/
instance instPreservesZeroMorphismsUnzipFunctor (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) :
    (unzipFunctor R L hL hJoin).PreservesZeroMorphisms where
  map_zero N₁ N₂ := by
    ext c : 2
    by_cases hne : (L ∩ Set.Iic c).Nonempty
    · rw [unzipFunctor_map_app_of_nonempty R hL hJoin 0 hne]
      simp only [NatTrans.app_zero, zero_comp, comp_zero]
    · exact (isZero_unzipFunctor_obj_of_not_nonempty R hL hJoin N₁ hne).eq_of_src _ _

theorem isZero_unzipFunctor_obj {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {N : ↥L ⥤ ModuleCat.{u} R} (hN : Limits.IsZero N) :
    Limits.IsZero ((unzipFunctor R L hL hJoin).obj N) :=
  (unzipFunctor R L hL hJoin).map_isZero hN

/-- Pointwise object equality between $(\mathrm{unzip}_L N)(c)$ and
$(\mathrm{res}_{\alpha_L}\tilde{N})(c)$ at every $c \in \overline{\mathbb{Z}}^n$. -/
theorem unzipFunctor_obj_obj_eq_resAlphaTildeExtend {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) (c : ExtIntGrid n) :
    ((unzipFunctor R L hL hJoin).obj N).obj c =
      ((resMod R (alphaFunctor L hL)).obj ((tildeExtendFunctor R L hJoin).obj N)).obj c := by
  by_cases hne : (L ∩ Set.Iic c).Nonempty
  · have ht : ((alphaFunctor L hL).obj c).1 ∈ L := by
      rw [alphaFunctor_obj, coe_alphaHom_apply]
      exact hJoin.alphaVal_mem_of_nonempty hL hne
    rw [unzipFunctor_obj_obj_of_nonempty R hL hJoin N hne, resMod_obj_obj,
      tildeExtendFunctor_obj_obj_of_mem R hJoin N ((alphaFunctor L hL).obj c) ht]
    rfl
  · have ht : ((alphaFunctor L hL).obj c).1 ∉ L := by
      rw [alphaFunctor_obj, coe_alphaHom_apply, hJoin.alphaVal_mem_iff_inter_Iic_nonempty hL]
      exact hne
    have h₁ : ((unzipFunctor R L hL hJoin).obj N).obj c = ModuleCat.of R PUnit.{u + 1} :=
      unzipObjVal_of_not_nonempty R hL hJoin N hne
    have h₂ : ((tildeExtendFunctor R L hJoin).obj N).obj ((alphaFunctor L hL).obj c) =
        ModuleCat.of R PUnit.{u + 1} :=
      tildeExtendObjVal_of_notMem R N ((alphaFunctor L hL).obj c) ht
    rw [h₁, resMod_obj_obj, h₂]

/-- Natural isomorphism of $R\overline{\mathbb{Z}}^n$-modules
$$\mathrm{unzip}_L N \cong \mathrm{res}_{\alpha_L}\tilde{N}$$
for any finite join-sublattice $L \subseteq \overline{\mathbb{Z}}^n$ and $RL$-module $N$. -/
noncomputable def unzipFunctorObjIsoResAlphaTildeExtend {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) :
    (unzipFunctor R L hL hJoin).obj N ≅
      (resMod R (alphaFunctor L hL)).obj ((tildeExtendFunctor R L hJoin).obj N) :=
  NatIso.ofComponents
    (fun c ↦ eqToIso (unzipFunctor_obj_obj_eq_resAlphaTildeExtend R hL hJoin N c))
    (fun {c₁ c₂} f ↦ by
      by_cases hne₁ : (L ∩ Set.Iic c₁).Nonempty
      · have ht₁ : ((alphaFunctor L hL).obj c₁).1 ∈ L := by
          rw [alphaFunctor_obj, coe_alphaHom_apply]
          exact hJoin.alphaVal_mem_of_nonempty hL hne₁
        change ((unzipFunctor R L hL hJoin).obj N).map f ≫
            eqToHom (unzipFunctor_obj_obj_eq_resAlphaTildeExtend R hL hJoin N c₂) =
          eqToHom (unzipFunctor_obj_obj_eq_resAlphaTildeExtend R hL hJoin N c₁) ≫
            ((tildeExtendFunctor R L hJoin).obj N).map ((alphaFunctor L hL).map f)
        rw [unzipFunctor_obj_map_of_nonempty R hL hJoin N f hne₁,
          tildeExtendFunctor_obj_map_of_mem R hJoin N ((alphaFunctor L hL).map f) ht₁]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        rfl
      · exact (isZero_unzipFunctor_obj_of_not_nonempty R hL hJoin N hne₁).eq_of_src _ _)

/-- Functor-level natural isomorphism
$$\mathrm{unzip}_L \cong \tilde{(-)} \⋙ \mathrm{res}_{\alpha_L}$$
between Perling's unzip functor and zero-extension followed by restriction along $\alpha_L$. -/
noncomputable def unzipFunctorNatIsoResAlphaTildeExtend (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) :
    unzipFunctor R L hL hJoin ≅ tildeExtendFunctor R L hJoin ⋙ resMod R (alphaFunctor L hL) :=
  NatIso.ofComponents (unzipFunctorObjIsoResAlphaTildeExtend R hL hJoin)
    (fun {N₁ N₂} φ ↦ by
      ext c : 2
      by_cases hne : (L ∩ Set.Iic c).Nonempty
      · have ht : ((alphaFunctor L hL).obj c).1 ∈ L := by
          rw [alphaFunctor_obj, coe_alphaHom_apply]
          exact hJoin.alphaVal_mem_of_nonempty hL hne
        change ((unzipFunctor R L hL hJoin).map φ).app c ≫
            eqToHom (unzipFunctor_obj_obj_eq_resAlphaTildeExtend R hL hJoin N₂ c) =
          eqToHom (unzipFunctor_obj_obj_eq_resAlphaTildeExtend R hL hJoin N₁ c) ≫
            ((tildeExtendFunctor R L hJoin).map φ).app ((alphaFunctor L hL).obj c)
        rw [unzipFunctor_map_app_of_nonempty R hL hJoin φ hne,
          tildeExtendFunctor_map_app_of_mem R hJoin φ ((alphaFunctor L hL).obj c) ht]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        rfl
      · exact (isZero_unzipFunctor_obj_of_not_nonempty R hL hJoin N₁ hne).eq_of_src _ _)

/-- Restricting $\mathrm{unzip}_L N$ to the subposet $L \subseteq \overline{\mathbb{Z}}^n$ recovers
$N$ up to canonical natural isomorphism. -/
noncomputable def resSubposetUnzipIso {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) :
    (resSubposet R L).obj ((unzipFunctor R L hL hJoin).obj N) ≅ N :=
  NatIso.ofComponents
    (fun s ↦
      have hne : (L ∩ Set.Iic s.1).Nonempty := ⟨s.1, Set.mem_inter s.2 (Set.mem_Iic.mpr le_rfl)⟩
      have hα : (⟨mub (L ∩ Set.Iic s.1) (hL.inter_of_left _),
          hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ : ↥L) = s :=
        Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s.2))
      unzipFunctorObjIsoOfNonempty R hL hJoin N hne ≪≫ eqToIso (congrArg N.obj hα))
    (fun {s₁ s₂} f ↦ by
      have hne₁ : (L ∩ Set.Iic s₁.1).Nonempty :=
        ⟨s₁.1, Set.mem_inter s₁.2 (Set.mem_Iic.mpr le_rfl)⟩
      have hne₂ : (L ∩ Set.Iic s₂.1).Nonempty :=
        ⟨s₂.1, Set.mem_inter s₂.2 (Set.mem_Iic.mpr le_rfl)⟩
      have hα₁ : (⟨mub (L ∩ Set.Iic s₁.1) (hL.inter_of_left _),
          hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne₁⟩ : ↥L) = s₁ :=
        Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s₁.2))
      have hα₂ : (⟨mub (L ∩ Set.Iic s₂.1) (hL.inter_of_left _),
          hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne₂⟩ : ↥L) = s₂ :=
        Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s₂.2))
      change ((unzipFunctor R L hL hJoin).obj N).map (homOfLE f.le) ≫
          (eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N hne₂) ≫
            eqToHom (congrArg N.obj hα₂)) =
        (eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N hne₁) ≫
          eqToHom (congrArg N.obj hα₁)) ≫ N.map f
      rw [unzipFunctor_obj_map_of_nonempty R hL hJoin N (homOfLE f.le) hne₁]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← eqToHom_map N hα₁, ← eqToHom_map N hα₂, ← Functor.map_comp]
      congr 2)

theorem resSubposetUnzipIso_hom_app {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) (s : ↥L) :
    (resSubposetUnzipIso R hL hJoin N).hom.app s =
      eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N
          ⟨s.1, Set.mem_inter s.2 (Set.mem_Iic.mpr le_rfl)⟩) ≫
        eqToHom (congrArg N.obj
          (Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s.2)))) := rfl

theorem resSubposetUnzipIso_inv_app {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) (s : ↥L) :
    (resSubposetUnzipIso R hL hJoin N).inv.app s =
      eqToHom (congrArg N.obj
          (Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s.2)))).symm ≫
        eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N
          ⟨s.1, Set.mem_inter s.2 (Set.mem_Iic.mpr le_rfl)⟩).symm := rfl

/-- Functor-level natural isomorphism $\mathrm{unzip}_L \⋙ \mathrm{res}_L \cong
\mathrm{id}_{RL\text{-}\mathbf{Mod}}$. -/
noncomputable def resSubposetUnzipNatIso (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) :
    unzipFunctor R L hL hJoin ⋙ resSubposet R L ≅ 𝟭 (↥L ⥤ ModuleCat.{u} R) :=
  NatIso.ofComponents (resSubposetUnzipIso R hL hJoin)
    (fun {N₁ N₂} φ ↦ by
      ext s : 2
      have hne : (L ∩ Set.Iic s.1).Nonempty := ⟨s.1, Set.mem_inter s.2 (Set.mem_Iic.mpr le_rfl)⟩
      have hα : (⟨mub (L ∩ Set.Iic s.1) (hL.inter_of_left _),
          hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩ : ↥L) = s :=
        Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s.2))
      change ((unzipFunctor R L hL hJoin).map φ).app s.1 ≫
          (resSubposetUnzipIso R hL hJoin N₂).hom.app s =
        (resSubposetUnzipIso R hL hJoin N₁).hom.app s ≫ φ.app s
      rw [unzipFunctor_map_app_of_nonempty R hL hJoin φ hne, resSubposetUnzipIso_hom_app,
        resSubposetUnzipIso_hom_app]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hnat := φ.naturality (eqToHom hα)
      rw [eqToHom_map, eqToHom_map] at hnat
      rw [← hnat, eqToHom_trans_assoc])

/-- Perling's unzip functor $\mathrm{unzip}_L$ is fully faithful for every finite join-sublattice
$L \subseteq \overline{\mathbb{Z}}^n$. -/
noncomputable def fullyFaithfulUnzipFunctor (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) : (unzipFunctor R L hL hJoin).FullyFaithful where
  preimage {N₁ N₂} ψ :=
    (resSubposetUnzipIso R hL hJoin N₁).inv ≫
      (resSubposet R L).map ψ ≫
      (resSubposetUnzipIso R hL hJoin N₂).hom
  map_preimage {N₁ N₂} ψ := by
    ext c : 2
    by_cases hne : (L ∩ Set.Iic c).Nonempty
    · let s : ↥L := ⟨mub (L ∩ Set.Iic c) (hL.inter_of_left _),
        hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hne⟩
      have hsle : s.1 ≤ c := alphaVal_le hL c
      have hneS : (L ∩ Set.Iic s.1).Nonempty := ⟨s.1, Set.mem_inter s.2 (Set.mem_Iic.mpr le_rfl)⟩
      have hαS : (⟨mub (L ∩ Set.Iic s.1) (hL.inter_of_left _),
          hJoin.mub_mem (hL.inter_of_left _) Set.inter_subset_left hneS⟩ : ↥L) = s :=
        Subtype.ext (alphaVal_eq_self_of_mem_hatSet hL (self_subset_hatSet s.2))
      have hMapEq : ∀ N : ↥L ⥤ ModuleCat.{u} R,
          ((unzipFunctor R L hL hJoin).obj N).map (homOfLE hsle) =
            (resSubposetUnzipIso R hL hJoin N).hom.app s ≫
              eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N hne).symm := fun N ↦ by
        rw [unzipFunctor_obj_map_of_nonempty R hL hJoin N (homOfLE hsle) hneS,
          resSubposetUnzipIso_hom_app, Category.assoc]
        congr 1
        have hm : N.map (homOfLE (mub_mono (hL.inter_of_left _) (hL.inter_of_left _)
            (Set.inter_subset_inter_right L (Set.Iic_subset_Iic.mpr hsle)))) =
            eqToHom (congrArg N.obj hαS) := by
          rw [← eqToHom_map N hαS]
          exact congrArg N.map (Subsingleton.elim _ _)
        rw [hm]
      have hnat := ψ.naturality (homOfLE hsle)
      rw [hMapEq N₁, hMapEq N₂] at hnat
      rw [unzipFunctor_map_app_of_nonempty R hL hJoin _ hne]
      simp only [NatTrans.comp_app, resSubposet_map_app, Category.assoc]
      change eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N₁ hne) ≫
          (resSubposetUnzipIso R hL hJoin N₁).inv.app s ≫ ψ.app s.1 ≫
            (resSubposetUnzipIso R hL hJoin N₂).hom.app s ≫
          eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N₂ hne).symm = ψ.app c
      rw [← cancel_epi (eqToHom (unzipFunctor_obj_obj_of_nonempty R hL hJoin N₁ hne).symm),
        ← cancel_epi ((resSubposetUnzipIso R hL hJoin N₁).hom.app s)]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app_assoc]
      exact hnat.symm
    · exact (isZero_unzipFunctor_obj_of_not_nonempty R hL hJoin N₁ hne).eq_of_src _ _
  preimage_map {N₁ N₂} φ := by
    have hnat := (resSubposetUnzipNatIso R L hL hJoin).hom.naturality φ
    dsimp only [resSubposetUnzipNatIso, NatIso.ofComponents_hom_app,
      Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hnat
    rw [hnat, Iso.inv_hom_id_assoc]

/-- Perling's `unzipFunctor` is full. -/
instance instFullUnzipFunctor (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) : (unzipFunctor R L hL hJoin).Full :=
  (fullyFaithfulUnzipFunctor R L hL hJoin).full

/-- Perling's `unzipFunctor` is faithful. -/
instance instFaithfulUnzipFunctor (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) : (unzipFunctor R L hL hJoin).Faithful :=
  (fullyFaithfulUnzipFunctor R L hL hJoin).faithful

variable {R}

/-- Every module in the image of $\mathrm{unzip}_L$ is encoded by $\alpha_L$. -/
theorem isEncodedBy_alphaFunctor_unzipFunctor_obj {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) :
    IsEncodedBy (alphaFunctor L hL) ((unzipFunctor R L hL hJoin).obj N) :=
  ⟨(tildeExtendFunctor R L hJoin).obj N,
    ⟨(unzipFunctorObjIsoResAlphaTildeExtend R hL hJoin N).symm⟩⟩

/-- Every module $\mathrm{unzip}_L N$ for a finite join-sublattice $L \subseteq
\overline{\mathbb{Z}}^n$ is $L$-determined. -/
theorem isSDetermined_unzipFunctor_obj {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) (N : ↥L ⥤ ModuleCat.{u} R) :
    IsSDetermined L ((unzipFunctor R L hL hJoin).obj N) :=
  (isSDetermined_iff_modSupp_subset_and_isEncodedBy_alphaFunctor hL _).mpr
    ⟨modSupp_unzipFunctor_subset_upset R hL hJoin N,
      isEncodedBy_alphaFunctor_unzipFunctor_obj hL hJoin N⟩

/-- `unzipFunctor` preserves pointwise finite presentation. -/
theorem IsPointwiseFinitelyPresented.unzipFunctor_obj {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {N : ↥L ⥤ ModuleCat.{u} R}
    (hFP : IsPointwiseFinitelyPresented N) :
    IsPointwiseFinitelyPresented ((unzipFunctor R L hL hJoin).obj N) := by
  refine IsPointwiseFinitelyPresented.of_iso
    (unzipFunctorObjIsoResAlphaTildeExtend R hL hJoin N).symm ?_
  intro c
  exact (isPointwiseFinitelyPresented_iff _).mp (hFP.tildeExtendFunctor_obj hJoin)
    ((alphaFunctor L hL).obj c)

/-- For any pointwise finitely presented $RL$-module $N$ over a finite join-sublattice
$L \subseteq \overline{\mathbb{Z}}^n$, $\mathrm{unzip}_L N$ is a finitely presented
$R\overline{\mathbb{Z}}^n$-module. -/
theorem isFinitelyPresentedMod_unzipFunctor_obj {L : Set (ExtIntGrid n)} (hL : L.Finite)
    (hJoin : IsJoinSublattice L) {N : ↥L ⥤ ModuleCat.{u} R}
    (hFP : IsPointwiseFinitelyPresented N) :
    IsFinitelyPresentedMod ((unzipFunctor R L hL hJoin).obj N) :=
  isFinitelyPresentedMod_of_isPointwiseFP_of_isSDetermined
    (hFP.unzipFunctor_obj hL hJoin) hL (isSDetermined_unzipFunctor_obj hL hJoin N)

end ZipUnzip

/-! ### $M$-admissible join-sublattices and equivalence with $L$-determinacy of $\overline{M}$ -/

section AdmissibleSublattice

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Given an $R\mathbb{Z}^n$-module $M$, a finite join-sublattice $L \subseteq
\overline{\mathbb{Z}}^n$ is $M$-admissible if $\overline{M} \cong \mathrm{unzip}_L(\mathrm{zip}_L
M)$. -/
def IsAdmissible (M : IntGrid n ⥤ ModuleCat.{u} R) (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) : Prop :=
  Nonempty ((coinduceExt R n).obj M ≅ (unzipFunctor R L hL hJoin).obj ((zipFunctor R L).obj M))

theorem isAdmissible_def (M : IntGrid n ⥤ ModuleCat.{u} R) (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) :
    IsAdmissible M L hL hJoin ↔
      Nonempty ((coinduceExt R n).obj M ≅
        (unzipFunctor R L hL hJoin).obj ((zipFunctor R L).obj M)) := Iff.rfl

@[simp, grind =]
theorem isAdmissible_iff (M : IntGrid n ⥤ ModuleCat.{u} R) (L : Set (ExtIntGrid n)) (hL : L.Finite)
    (hJoin : IsJoinSublattice L) :
    IsAdmissible M L hL hJoin ↔
      Nonempty ((coinduceExt R n).obj M ≅
        (unzipFunctor R L hL hJoin).obj ((zipFunctor R L).obj M)) := Iff.rfl

/-- Isomorphic $R\mathbb{Z}^n$-modules have the same admissible finite join-sublattices. -/
theorem IsAdmissible.of_iso {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (e : M₁ ≅ M₂)
    {L : Set (ExtIntGrid n)} {hL : L.Finite} {hJoin : IsJoinSublattice L}
    (hAdm : IsAdmissible M₁ L hL hJoin) : IsAdmissible M₂ L hL hJoin := by
  rcases hAdm with ⟨iso⟩
  exact ⟨(coinduceExt R n).mapIso e.symm ≪≫ iso ≪≫
    (unzipFunctor R L hL hJoin).mapIso ((zipFunctor R L).mapIso e)⟩

theorem isAdmissible_iff_of_iso {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (e : M₁ ≅ M₂)
    (L : Set (ExtIntGrid n)) (hL : L.Finite) (hJoin : IsJoinSublattice L) :
    IsAdmissible M₁ L hL hJoin ↔ IsAdmissible M₂ L hL hJoin :=
  ⟨IsAdmissible.of_iso e, IsAdmissible.of_iso e.symm⟩

/-- Every finite join-sublattice $L \subseteq \overline{\mathbb{Z}}^n$ is $M$-admissible for any
zero $R\mathbb{Z}^n$-module $M$. -/
theorem isAdmissible_of_isZero {M : IntGrid n ⥤ ModuleCat.{u} R} (hM : Limits.IsZero M)
    (L : Set (ExtIntGrid n)) (hL : L.Finite) (hJoin : IsJoinSublattice L) :
    IsAdmissible M L hL hJoin := by
  have hZ₁ : Limits.IsZero ((coinduceExt R n).obj M) := isZero_coinduceExt_obj hM
  have hZ₂ : Limits.IsZero ((unzipFunctor R L hL hJoin).obj ((zipFunctor R L).obj M)) :=
    isZero_unzipFunctor_obj R hL hJoin (isZero_zipFunctor_obj R L hM)
  exact ⟨{ hom := 0, inv := 0, hom_inv_id := hZ₁.eq_of_src _ _, inv_hom_id := hZ₂.eq_of_src _ _ }⟩

/-- Piecewise identification of $(\mathrm{res}_{\alpha_L}\widetilde{\mathrm{res}_L M})(c)$ when
$L \cap {\downarrow}c \ne \emptyset$: it agrees with
$(\mathrm{res}_{\alpha_L}\mathrm{res}_{\tilde{L}} M)(c) = M(\alpha_L(c))$. -/
noncomputable def resAlphaTildeExtendResSubposetAppIsoOfNonempty {C : Type v}
    [SemilatticeSup C] [OrderBot C] {L : Set C} (hL : L.Finite) (hJoin : IsJoinSublattice L)
    (M : C ⥤ ModuleCat.{max v u} R) {c : C} (hne : (L ∩ Set.Iic c).Nonempty) :
    ((resMod R (alphaFunctor L hL)).obj
        ((tildeExtendFunctor R L hJoin).obj ((resSubposet R L).obj M))).obj c ≅
      ((resMod R (alphaFunctor L hL)).obj ((resSubposet R (tildeSet L)).obj M)).obj c :=
  tildeExtendFunctorObjIsoOfMem R hJoin ((resSubposet R L).obj M) ((alphaFunctor L hL).obj c)
    (by
      rw [alphaFunctor_obj, coe_alphaHom_apply]
      exact hJoin.alphaVal_mem_of_nonempty hL hne)

/-- Piecewise identification of $(\mathrm{res}_{\alpha_L}\widetilde{\mathrm{res}_L M})(c)$ when
$L \cap {\downarrow}c = \emptyset$: it is a zero $R$-module. -/
theorem isZero_resAlphaTildeExtendResSubposet_of_empty {C : Type v}
    [SemilatticeSup C] [OrderBot C] {L : Set C} (hL : L.Finite) (hJoin : IsJoinSublattice L)
    (M : C ⥤ ModuleCat.{max v u} R) {c : C} (hemp : L ∩ Set.Iic c = ∅) :
    Limits.IsZero (((resMod R (alphaFunctor L hL)).obj
      ((tildeExtendFunctor R L hJoin).obj ((resSubposet R L).obj M))).obj c) := by
  have ht : ((alphaFunctor L hL).obj c).1 ∉ L := by
    rw [alphaFunctor_obj, coe_alphaHom_apply, hJoin.alphaVal_mem_iff_inter_Iic_nonempty hL]
    exact Set.not_nonempty_iff_eq_empty.mpr hemp
  exact isZero_tildeExtendFunctor_obj_of_notMem R hJoin ((resSubposet R L).obj M) ht

/-- Forward implication: if a finite join-sublattice $L$ is $M$-admissible, then $\overline{M}$ is
$L$-determined. -/
theorem IsAdmissible.isSDetermined {M : IntGrid n ⥤ ModuleCat.{u} R} {L : Set (ExtIntGrid n)}
    {hL : L.Finite} {hJoin : IsJoinSublattice L} (hAdm : IsAdmissible M L hL hJoin) :
    IsSDetermined L ((coinduceExt R n).obj M) := by
  rcases hAdm with ⟨e⟩
  exact IsSDetermined.of_iso e.symm (isSDetermined_unzipFunctor_obj hL hJoin _)

/-- Canonical isomorphism $\overline{M} \cong \mathrm{unzip}_L(\mathrm{zip}_L M)$ for any
$R\mathbb{Z}^n$-module $M$ whose coinduced extension $\overline{M}$ is $L$-determined on a finite
join-sublattice $L \subseteq \overline{\mathbb{Z}}^n$. -/
noncomputable def isoUnzipZipOfIsSDetermined {M : IntGrid n ⥤ ModuleCat.{u} R}
    {L : Set (ExtIntGrid n)} (hL : L.Finite) (hJoin : IsJoinSublattice L)
    (hDet : IsSDetermined L ((coinduceExt R n).obj M)) :
    (coinduceExt R n).obj M ≅ (unzipFunctor R L hL hJoin).obj ((zipFunctor R L).obj M) := by
  have hBotZero : (⊥ : ExtIntGrid n) ∉ L →
      Limits.IsZero (((coinduceExt R n).obj M).obj ⊥) := fun hbot ↦ by
    have hbotUpset : (⊥ : ExtIntGrid n) ∉ upset L := bot_notMem_upset_iff.mpr hbot
    exact notMem_modSupp_iff.mp fun hm ↦ hbotUpset (((isSDetermined_iff L _).mp hDet).1 hm)
  exact (alphaNatTransIso hL hDet).symm ≪≫
    (resMod R (alphaFunctor L hL)).mapIso
      (tildeExtendResSubposetIso hJoin ((coinduceExt R n).obj M) hBotZero).symm ≪≫
    (unzipFunctorObjIsoResAlphaTildeExtend R hL hJoin ((zipFunctor R L).obj M)).symm

/-- Backward implication: if $\overline{M}$ is $L$-determined for a finite join-sublattice $L$, then
$L$ is $M$-admissible. -/
theorem IsSDetermined.isAdmissible {M : IntGrid n ⥤ ModuleCat.{u} R} {L : Set (ExtIntGrid n)}
    (hL : L.Finite) (hJoin : IsJoinSublattice L)
    (hDet : IsSDetermined L ((coinduceExt R n).obj M)) :
    IsAdmissible M L hL hJoin :=
  ⟨isoUnzipZipOfIsSDetermined hL hJoin hDet⟩

/-- Let $M$ be an $R\mathbb{Z}^n$-module and $L \subseteq \overline{\mathbb{Z}}^n$ a finite
join-sublattice. Then $L$ is $M$-admissible if and only if $\overline{M}$ is $L$-determined. -/
theorem isAdmissible_iff_isSDetermined (M : IntGrid n ⥤ ModuleCat.{u} R)
    (L : Set (ExtIntGrid n)) (hL : L.Finite) (hJoin : IsJoinSublattice L) :
    IsAdmissible M L hL hJoin ↔ IsSDetermined L ((coinduceExt R n).obj M) :=
  ⟨IsAdmissible.isSDetermined, IsSDetermined.isAdmissible hL hJoin⟩

/-- Monotonicity of $M$-admissibility among finite join-sublattices: if $L_1 \subseteq L_2$ are
finite join-sublattices and $L_1$ is $M$-admissible, then $L_2$ is $M$-admissible. -/
theorem IsAdmissible.mono {M : IntGrid n ⥤ ModuleCat.{u} R} {L₁ L₂ : Set (ExtIntGrid n)}
    {hL₁ : L₁.Finite} {hJoin₁ : IsJoinSublattice L₁} (hL₂ : L₂.Finite)
    (hJoin₂ : IsJoinSublattice L₂) (hSub : L₁ ⊆ L₂) (hAdm : IsAdmissible M L₁ hL₁ hJoin₁) :
    IsAdmissible M L₂ hL₂ hJoin₂ :=
  (isAdmissible_iff_isSDetermined M L₂ hL₂ hJoin₂).mpr (hAdm.isSDetermined.mono hSub)

/-- For any $R\mathbb{Z}^n$-module $M$, $\overline{M}$ is $S$-determined for some finite subset
$S \subseteq \overline{\mathbb{Z}}^n$ if and only if $M$ admits an $M$-admissible finite
join-sublattice $L \subseteq \overline{\mathbb{Z}}^n$ (taking $L = \hat{S}$). -/
theorem exists_finite_isSDetermined_coinduceExt_iff_exists_isAdmissible
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    (∃ S : Set (ExtIntGrid n), S.Finite ∧ IsSDetermined S ((coinduceExt R n).obj M)) ↔
      ∃ (L : Set (ExtIntGrid n)) (hL : L.Finite) (hJoin : IsJoinSublattice L),
        IsAdmissible M L hL hJoin := by
  constructor
  · rintro ⟨S, hS, hDet⟩
    refine ⟨hatSet S, hatSet_finite hS, isJoinSublattice_hatSet, ?_⟩
    rw [isAdmissible_iff_isSDetermined, isSDetermined_hatSet_iff hS]
    exact hDet
  · rintro ⟨L, hL, hJoin, hAdm⟩
    exact ⟨L, hL, hAdm.isSDetermined⟩

/-- An $R\overline{\mathbb{Z}}^n$-coinduced module $\overline{M}$ is finitely presented if and only
if $\overline{M}$ is pointwise finitely presented and $M$ admits a finite $M$-admissible
join-sublattice $L \subseteq \overline{\mathbb{Z}}^n$. -/
theorem isFinitelyPresentedMod_coinduceExt_iff_isPointwiseFP_and_exists_isAdmissible
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsFinitelyPresentedMod ((coinduceExt R n).obj M) ↔
      IsPointwiseFinitelyPresented ((coinduceExt R n).obj M) ∧
        ∃ (L : Set (ExtIntGrid n)) (hL : L.Finite) (hJoin : IsJoinSublattice L),
          IsAdmissible M L hL hJoin := by
  rw [isFinitelyPresentedMod_iff_isPointwiseFP_and_exists_isSDetermined,
    exists_finite_isSDetermined_coinduceExt_iff_exists_isAdmissible]

/-! ### Intended-domain benchmarks and sharpness on constant and representable modules -/

/-- Any finite join-sublattice $L \subseteq \overline{\mathbb{Z}}^n$ containing $\bot$ is admissible
for every constant $R\mathbb{Z}^n$-module. -/
theorem isAdmissible_const_of_bot_mem (V : ModuleCat.{u} R) {L : Set (ExtIntGrid n)}
    (hL : L.Finite) (hJoin : IsJoinSublattice L) (hbot : (⊥ : ExtIntGrid n) ∈ L) :
    IsAdmissible ((Functor.const (IntGrid n)).obj V) L hL hJoin := by
  rw [isAdmissible_iff_isSDetermined]
  refine IsSDetermined.of_iso (coinduceConstIso n V).symm ?_
  rw [isSDetermined_iff, upset_eq_univ_of_bot_mem hbot]
  refine ⟨Set.subset_univ _, fun _ _ _ _ ↦ ?_⟩
  rw [Functor.const_obj_map]
  infer_instance

/-- Over a nontrivial commutative ring $R$, a finite join-sublattice $L \subseteq
\overline{\mathbb{Z}}^n$ is admissible for the constant $R\mathbb{Z}^n$-module with fiber $R$ if
and only if $\bot \in L$. -/
theorem isAdmissible_const_ring_iff_bot_mem [Nontrivial R] {L : Set (ExtIntGrid n)}
    (hL : L.Finite) (hJoin : IsJoinSublattice L) :
    IsAdmissible ((Functor.const (IntGrid n)).obj (ModuleCat.of R R)) L hL hJoin ↔
      (⊥ : ExtIntGrid n) ∈ L := by
  refine ⟨fun hAdm ↦ ?_, isAdmissible_const_of_bot_mem (ModuleCat.of R R) hL hJoin⟩
  by_contra hbot
  have hDet : IsSDetermined L ((Functor.const (ExtIntGrid n)).obj (ModuleCat.of R R)) :=
    IsSDetermined.of_iso (coinduceConstIso n (ModuleCat.of R R)) hAdm.isSDetermined
  have hbotMemSupp : (⊥ : ExtIntGrid n) ∈
      modSupp ((Functor.const (ExtIntGrid n)).obj (ModuleCat.of R R)) := by
    rw [mem_modSupp_iff, Functor.const_obj_obj, ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton (ModuleCat.of R R)
  exact (bot_notMem_upset_iff.mpr hbot) (((isSDetermined_iff L _).mp hDet).1 hbotMemSupp)

/-- For any $a \in \mathbb{Z}^n$, the restricted representable $R\mathbb{Z}^n$-module
$\mathrm{res}_{\mathbb{Z}^n} R[\mathrm{Mor}_{\overline{\mathbb{Z}}^n}(a, -)]$ has $\{a\} \subseteq
\overline{\mathbb{Z}}^n$ as an admissible finite join-sublattice (even when $n \ge 1$, where
$\bot \notin \{a\}$). -/
theorem isAdmissible_singleton_resIntGrid_freeMorMod (a : IntGrid n) :
    IsAdmissible
      ((resMod R (intGridIncl n)).obj (freeMorMod R (intToExtGrid n a)))
      ({intToExtGrid n a} : Set (ExtIntGrid n))
      (Set.finite_singleton _)
      (isJoinSublattice_singleton _) := by
  let S : Fin n → Set (WithBot ℤ) := fun i ↦ {(a i : WithBot ℤ)}
  have hS : ∀ i : Fin n, (S i).Finite := fun _ ↦ Set.finite_singleton _
  have haMem : intToExtGrid n a ∈ extCartSet S :=
    mem_extCartSet_iff.mpr fun i ↦ Or.inl (Set.mem_singleton (a i : WithBot ℤ))
  have hDetSingleton : IsSDetermined ({intToExtGrid n a} : Set (ExtIntGrid n))
      (freeMorMod R (intToExtGrid n a)) :=
    isSDetermined_singleton_freeMorMod (intToExtGrid n a)
  have hDetExtCart : IsSDetermined (extCartSet S) (freeMorMod R (intToExtGrid n a)) :=
    hDetSingleton.mono (Set.singleton_subset_iff.mpr haMem)
  have hEnc : IsEncodedBy (alphaCartFunctor S hS) (freeMorMod R (intToExtGrid n a)) :=
    (isSDetermined_iff_isEncodedBy_of_tildeSet_eq_self (extCartSet_finite hS) tildeSet_extCartSet
      (alphaCartFunctor S hS) (fun c ↦ rfl) _).mp hDetExtCart
  rcases (isEncodedBy_iff _ _).mp hEnc with ⟨N, ⟨eN⟩⟩
  have hEss : (coinduceExt R n).essImage (freeMorMod R (intToExtGrid n a)) :=
    (Functor.essImage.ofIso eN (mem_essImage_coinduceExt_resAlphaCart hS N))
  rw [isAdmissible_iff_isSDetermined]
  exact IsSDetermined.of_iso (isoCoinduceResOfMemEssImage hEss).symm hDetSingleton

/-- Non-vacuity witness in positive dimension $m + 1$ over any nontrivial commutative ring $R$: for
every $a \in \mathbb{Z}^{m + 1}$, $L = \{a\} \subseteq \overline{\mathbb{Z}}^{m + 1}$ is a nonempty
finite join-sublattice with $\bot \notin L$ that is admissible for the non-zero
$R\mathbb{Z}^{m + 1}$-module $\mathrm{res}_{\mathbb{Z}^{m + 1}}
R[\mathrm{Mor}_{\overline{\mathbb{Z}}^{m + 1}}(a, -)]$. -/
theorem nonvacuity_admissible_without_bot [Nontrivial R] (m : ℕ) (a : IntGrid (m + 1)) :
    let L : Set (ExtIntGrid (m + 1)) := {intToExtGrid (m + 1) a}
    let M : IntGrid (m + 1) ⥤ ModuleCat.{u} R :=
      (resMod R (intGridIncl (m + 1))).obj (freeMorMod R (intToExtGrid (m + 1) a))
    L.Nonempty ∧
      (⊥ : ExtIntGrid (m + 1)) ∉ L ∧
      ¬ Limits.IsZero M ∧
      IsAdmissible M L (Set.finite_singleton _) (isJoinSublattice_singleton _) := by
  refine ⟨Set.singleton_nonempty _, ?_, ?_, isAdmissible_singleton_resIntGrid_freeMorMod a⟩
  · intro hbot
    have h0 : ((⊥ : ExtIntGrid (m + 1)) 0 : WithBot ℤ) = (a 0 : WithBot ℤ) :=
      congr_fun (Set.mem_singleton_iff.mp hbot) 0
    exact WithBot.bot_ne_coe h0
  · intro hZeroM
    have hZeroObj : Limits.IsZero ((freeMorMod R (intToExtGrid (m + 1) a)).obj
        (intToExtGrid (m + 1) a)) := by
      have hId : 𝟙 (((resMod R (intGridIncl (m + 1))).obj
          (freeMorMod R (intToExtGrid (m + 1) a))).obj a) = 0 :=
        congr_app ((Limits.IsZero.iff_id_eq_zero _).mp hZeroM) a
      exact (Limits.IsZero.iff_id_eq_zero _).mpr hId
    exact (isZero_freeMorMod_obj_iff R).mp hZeroObj le_rfl

end AdmissibleSublattice

end Papers.arxiv_2301_08538
