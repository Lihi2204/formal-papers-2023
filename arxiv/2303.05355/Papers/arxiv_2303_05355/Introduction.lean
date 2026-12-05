module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.Sigma1Separation
public import PaperLib.Logic.ReverseMathematics.TypeCombinators

import Mathlib.Data.Set.Function
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.FinCases

/-!
# Banach's Partition Theorem and Second-Order Countable Banach Principles

This module formalizes the classical Banach partition and bijection theorems together with the
second-order countable Banach principles, range-bound equivalences, and higher-order search
equivalence from Section 1 of Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order
reverse mathematics* (`main.tex`, `arXiv:2303.05355v1`):

1. **Classical Banach partition and bijection**: Knaster--Tarski fixed-point decomposition
   `banach_partition_of_mapsTo` and `banach_partition`, yielding the restricted and total-type
   bijections `banach_bijection_on` and `banach_bijection`.
2. **Second-order countable Banach principles**: `ModelsCountableBanach`,
   `ModelsBoundedCountableBanach`, `IsRangeBound`, and `ModelsRangeBoundedBanach`.
3. **Range-bound equivalence in $\mathsf{RCA}_0^*$ and $\mathsf{RCA}_0$**:
   `exists_isRangeBound_of_range_mem`, `range_mem_of_isRangeBound`, and
   `modelsBoundedCountableBanach_iff_modelsRangeBoundedBanach`.
4. **Search functional equivalence over $\mathsf{RCA}_0^\omega$**:
   `modelsExists2_tfae_modelsMu` (`Proposition \ref{K3.9}`).

## Main declarations

- `banach_partition_of_mapsTo`, `banach_partition`, `banach_bijection_on`, `banach_bijection`:
  classical Banach partition and bijection theorems.
- `ModelsCountableBanach`, `modelsCountableBanach_def`, `modelsCountableBanach_iff`,
  `ModelsBoundedCountableBanach`, `modelsBoundedCountableBanach_def`,
  `modelsBoundedCountableBanach_iff`, `IsRangeBound`, `isRangeBound_def`, `isRangeBound_iff`,
  `ModelsRangeBoundedBanach`, `modelsRangeBoundedBanach_def`, `modelsRangeBoundedBanach_iff`:
  second-order countable Banach principles and range-bounding predicate.
- `exists_isRangeBound_of_range_mem`, `range_mem_of_isRangeBound`,
  `modelsBoundedCountableBanach_iff_modelsRangeBoundedBanach`: equivalence between range existence
  and coded range-bounding functions over $\mathsf{RCA}_0^*$ and $\mathsf{RCA}_0$.
- `modelsExists2_iff_modelsMu0`, `modelsMu0_iff_modelsMu`, `modelsExists2_iff_modelsMu`,
  `modelsExists2_tfae_modelsMu`: pairwise equivalence of $(\exists^2)$, $(\mu_0)$, and $(\mu)$
  over $\mathsf{RCA}_0^\omega$.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 1 & Subsection 1.1):
  - `Theorem [Banach]` (lines 109–115): `banach_partition_of_mapsTo`, `banach_partition`.
  - `Corollary \ref{banachcor}` (lines 120–125): `banach_bijection_on`, `banach_bijection`.
  - `Theorem \ref{t:hirst1}` (lines 130–136): `ModelsCountableBanach`.
  - `Theorem \ref{t:hirst2}` (lines 138–145): `ModelsBoundedCountableBanach`,
    `ModelsRangeBoundedBanach`, `modelsBoundedCountableBanach_iff_modelsRangeBoundedBanach`.
  - `Proposition \ref{K3.9}` (lines 211–219): `modelsExists2_iff_modelsMu0`,
    `modelsMu0_iff_modelsMu`, `modelsExists2_iff_modelsMu`, `modelsExists2_tfae_modelsMu`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

section ClassicalBanach

/-- Classical Banach partition theorem for arbitrary maps between sets: given $f : A \to B$ and
$g : B \to A$, there exist partitions $A = A_1 \cup A_2$ and $B = B_1 \cup B_2$ with
$f(A_1) = B_1$ and $g(B_2) = A_2$. -/
theorem banach_partition_of_mapsTo {α β : Type*} {A : Set α} {B : Set β}
    {f : α → β} {g : β → α}
    (hf_maps : Set.MapsTo f A B) (hg_maps : Set.MapsTo g B A) :
    ∃ A₁ A₂ : Set α, ∃ B₁ B₂ : Set β,
      A₁ ∪ A₂ = A ∧ Disjoint A₁ A₂ ∧ B₁ ∪ B₂ = B ∧ Disjoint B₁ B₂ ∧
      f '' A₁ = B₁ ∧ g '' B₂ = A₂ := by
  let Φ : Set α →o Set α :=
    { toFun := fun S ↦ A \ g '' (B \ f '' S)
      monotone' := fun S T hST x ⟨hxA, hxnot⟩ ↦ ⟨hxA, fun ⟨b, hb, hbx⟩ ↦
        hxnot ⟨b, ⟨hb.1, fun hfb ↦ hb.2 (Set.image_mono hST hfb)⟩, hbx⟩⟩ }
  let A₁ : Set α := Φ.lfp
  let B₁ : Set β := f '' A₁
  have hfix : A \ g '' (B \ B₁) = A₁ := Φ.map_lfp
  have hA₁_sub : A₁ ⊆ A := by rw [← hfix]; exact Set.sdiff_subset
  have hB₁_sub : B₁ ⊆ B := (Set.image_mono hA₁_sub).trans hf_maps.image_subset
  have hgB₂_sub : g '' (B \ B₁) ⊆ A := (Set.image_mono Set.sdiff_subset).trans hg_maps.image_subset
  refine ⟨A₁, A \ A₁, B₁, B \ B₁, Set.union_sdiff_cancel hA₁_sub, disjoint_sdiff_self_right,
    Set.union_sdiff_cancel hB₁_sub, disjoint_sdiff_self_right, rfl, ?_⟩
  rw [← hfix, Set.sdiff_sdiff_right_self, Set.inter_eq_right.mpr hgB₂_sub]

/-- Classical Banach partition theorem for injections between sets: given `Set.InjOn f A` and
`Set.InjOn g B` with `Set.MapsTo f A B` and `Set.MapsTo g B A`, there exist partitions
$A = A_1 \cup A_2$ and $B = B_1 \cup B_2$ with $f(A_1) = B_1$, $g(B_2) = A_2$,
`Set.InjOn f A₁`, and `Set.InjOn g B₂`. -/
theorem banach_partition {α β : Type*} {A : Set α} {B : Set β} {f : α → β} {g : β → α}
    (hf_maps : Set.MapsTo f A B) (hg_maps : Set.MapsTo g B A)
    (hf_inj : Set.InjOn f A) (hg_inj : Set.InjOn g B) :
    ∃ A₁ A₂ : Set α, ∃ B₁ B₂ : Set β,
      A₁ ∪ A₂ = A ∧ Disjoint A₁ A₂ ∧ B₁ ∪ B₂ = B ∧ Disjoint B₁ B₂ ∧
      f '' A₁ = B₁ ∧ g '' B₂ = A₂ ∧ Set.InjOn f A₁ ∧ Set.InjOn g B₂ := by
  obtain ⟨A₁, A₂, B₁, B₂, hA, hAd, hB, hBd, hfA₁, hgB₂⟩ :=
    banach_partition_of_mapsTo hf_maps hg_maps
  exact ⟨A₁, A₂, B₁, B₂, hA, hAd, hB, hBd, hfA₁, hgB₂,
    hf_inj.mono (hA ▸ Set.subset_union_left), hg_inj.mono (hB ▸ Set.subset_union_right)⟩

/-- Set-restricted Banach bijection theorem: given injections $f : A \to B$ and $g : B \to A$,
there exists a bijection $h : A \to B$ such that for all $a \in A$, either $h(a) = f(a)$ or
$g(h(a)) = a$. -/
theorem banach_bijection_on {α β : Type*} {A : Set α} {B : Set β} {f : α → β} {g : β → α}
    (hf_maps : Set.MapsTo f A B) (hg_maps : Set.MapsTo g B A)
    (hf_inj : Set.InjOn f A) (hg_inj : Set.InjOn g B) :
    ∃ h : α → β, Set.BijOn h A B ∧ ∀ a ∈ A, h a = f a ∨ g (h a) = a := by
  classical
  rcases isEmpty_or_nonempty β with _ | hβ
  · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a _ ↦ IsEmpty.false (f a)
    have hB : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b _ ↦ IsEmpty.false b
    subst hA hB; exact ⟨f, Set.bijOn_empty f, fun a ha ↦ absurd ha (Set.notMem_empty a)⟩
  obtain ⟨A₁, A₂, B₁, B₂, hA, hAd, hB, hBd, hfA₁, hgB₂, hfA₁_inj, hgB₂_inj⟩ :=
    banach_partition hf_maps hg_maps hf_inj hg_inj
  let g' : α → β := Function.invFunOn g B₂
  let h : α → β := fun a ↦ if a ∈ A₁ then f a else g' a
  have hInv : Set.InvOn g' g B₂ A₂ :=
    ⟨hgB₂_inj.leftInvOn_invFunOn, hgB₂ ▸ (Set.surjOn_image g B₂).rightInvOn_invFunOn⟩
  have hg'_maps : Set.MapsTo g' A₂ B₂ := fun a ha ↦ by
    have ha' : a ∈ g '' B₂ := hgB₂.symm ▸ ha
    exact Function.invFunOn_mem ha'
  have hmaps : Set.MapsTo h A B := fun a ha ↦ by
    rcases hA ▸ ha with ha₁ | ha₂
    · simp only [h, ha₁, ↓reduceIte]; exact hB ▸ Or.inl (hfA₁ ▸ Set.mem_image_of_mem f ha₁)
    · have ha_not : a ∉ A₁ := Set.disjoint_right.mp hAd ha₂
      simp only [h, ha_not, ↓reduceIte]; exact hB ▸ Or.inr (hg'_maps ha₂)
  have hinj : Set.InjOn h A := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    by_cases h1 : a₁ ∈ A₁ <;> by_cases h2 : a₂ ∈ A₁
    · simp only [h, h1, h2, ↓reduceIte] at heq; exact hfA₁_inj h1 h2 heq
    · have ha₂2 : a₂ ∈ A₂ := (hA ▸ ha₂).resolve_left h2
      simp only [h, h1, h2, ↓reduceIte] at heq
      exact absurd (heq ▸ hfA₁ ▸ Set.mem_image_of_mem f h1)
        (Set.disjoint_right.mp hBd (hg'_maps ha₂2))
    · have ha₁2 : a₁ ∈ A₂ := (hA ▸ ha₁).resolve_left h1
      simp only [h, h1, h2, ↓reduceIte] at heq
      exact absurd (heq.symm ▸ hfA₁ ▸ Set.mem_image_of_mem f h2)
        (Set.disjoint_right.mp hBd (hg'_maps ha₁2))
    · have ha₁2 : a₁ ∈ A₂ := (hA ▸ ha₁).resolve_left h1
      have ha₂2 : a₂ ∈ A₂ := (hA ▸ ha₂).resolve_left h2
      simp only [h, h1, h2, ↓reduceIte] at heq
      rw [← hInv.right ha₁2, ← hInv.right ha₂2, heq]
  have hsurj : Set.SurjOn h A B := fun b hb ↦ by
    rcases hB ▸ hb with hb₁ | hb₂
    · obtain ⟨a, ha₁, rfl⟩ := hfA₁ ▸ hb₁
      exact ⟨a, hA ▸ Or.inl ha₁, by simp [h, ha₁]⟩
    · have ha₂ : g b ∈ A₂ := hgB₂ ▸ Set.mem_image_of_mem g hb₂
      have ha_not : g b ∉ A₁ := Set.disjoint_right.mp hAd ha₂
      exact ⟨g b, hA ▸ Or.inr ha₂, by simp only [h, ha_not, ↓reduceIte]; exact hInv.left hb₂⟩
  refine ⟨h, ⟨hmaps, hinj, hsurj⟩, fun a ha ↦ ?_⟩
  by_cases ha₁ : a ∈ A₁
  · exact Or.inl (by simp [h, ha₁])
  · exact Or.inr (by simp only [h, ha₁, ↓reduceIte]; exact hInv.right ((hA ▸ ha).resolve_left ha₁))

/-- Total-type Banach bijection theorem: given injections $f : \alpha \to \beta$ and
$g : \beta \to \alpha$, there exists a bijection $h : \alpha \to \beta$ such that for all
$a : \alpha$, either $h(a) = f(a)$ or $g(h(a)) = a$. -/
theorem banach_bijection {α β : Type*} {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Bijective h ∧ ∀ a : α, h a = f a ∨ g (h a) = a := by
  obtain ⟨h, hbij, hprop⟩ := banach_bijection_on
    (Set.mapsTo_univ f Set.univ) (Set.mapsTo_univ g Set.univ) hf.injOn hg.injOn
  exact ⟨h, Set.bijOn_univ.mp hbij, fun a ↦ hprop a (Set.mem_univ a)⟩

end ClassicalBanach

section SecondOrderPrinciples

/-- Second-order Countable Banach's Theorem on $(M, \mathcal{S})$: every pair of coded injections
$f_0, f_1 : M \to M$ admits a coded bijection $h : M \to M$ such that for all $m, n \in M$,
$h(m) = n$ implies $f_0(m) = n$ or $f_1(n) = m$. -/
@[expose] def ModelsCountableBanach (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ f₀ f₁ : M → M, IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
    Function.Injective f₀ → Function.Injective f₁ →
    ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
      ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m

/-- Definitional unfolding of `ModelsCountableBanach`. -/
theorem modelsCountableBanach_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsCountableBanach M 𝒮 =
      (∀ f₀ f₁ : M → M, IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
        Function.Injective f₀ → Function.Injective f₁ →
        ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
          ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m) := rfl

/-- Equivalence characterization of `ModelsCountableBanach`. -/
@[simp, grind =] theorem modelsCountableBanach_iff {M : Type*} [ExpArith M]
    {𝒮 : Set (Set M)} :
    ModelsCountableBanach M 𝒮 ↔
      ∀ f₀ f₁ : M → M, IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
        Function.Injective f₀ → Function.Injective f₁ →
        ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
          ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m := Iff.rfl

/-- Second-order Bounded Countable Banach's Theorem on $(M, \mathcal{S})$: every pair of coded
injections $f_0, f_1 : M \to M$ whose ranges belong to $\mathcal{S}$ admits a coded bijection
$h : M \to M$ such that for all $m, n \in M$, $h(m) = n$ implies $f_0(m) = n$ or
$f_1(n) = m$. -/
@[expose] def ModelsBoundedCountableBanach (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ f₀ f₁ : M → M, IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
    Function.Injective f₀ → Function.Injective f₁ →
    Set.range f₀ ∈ 𝒮 → Set.range f₁ ∈ 𝒮 →
    ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
      ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m

/-- Definitional unfolding of `ModelsBoundedCountableBanach`. -/
theorem modelsBoundedCountableBanach_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsBoundedCountableBanach M 𝒮 =
      (∀ f₀ f₁ : M → M, IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
        Function.Injective f₀ → Function.Injective f₁ →
        Set.range f₀ ∈ 𝒮 → Set.range f₁ ∈ 𝒮 →
        ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
          ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m) := rfl

/-- Equivalence characterization of `ModelsBoundedCountableBanach`. -/
@[simp, grind =] theorem modelsBoundedCountableBanach_iff {M : Type*} [ExpArith M]
    {𝒮 : Set (Set M)} :
    ModelsBoundedCountableBanach M 𝒮 ↔
      ∀ f₀ f₁ : M → M, IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
        Function.Injective f₀ → Function.Injective f₁ →
        Set.range f₀ ∈ 𝒮 → Set.range f₁ ∈ 𝒮 →
        ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
          ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m := Iff.rfl

/-- Range-bounding predicate $\beta(f, b)$: $n$ lies in the range of $f$ if and only if some
$t \le b(n)$ satisfies $f(t) = n$. -/
@[expose] def IsRangeBound {M : Type*} [LE M] (f b : M → M) : Prop :=
  ∀ n : M, (∃ m : M, f m = n) ↔ ∃ t ≤ b n, f t = n

/-- Definitional unfolding of `IsRangeBound`. -/
theorem isRangeBound_def {M : Type*} [LE M] (f b : M → M) :
    IsRangeBound f b = (∀ n : M, (∃ m : M, f m = n) ↔ ∃ t ≤ b n, f t = n) := rfl

/-- Equivalence characterization of `IsRangeBound`. -/
@[simp, grind =] theorem isRangeBound_iff {M : Type*} [LE M] {f b : M → M} :
    IsRangeBound f b ↔ ∀ n : M, (∃ m : M, f m = n) ↔ ∃ t ≤ b n, f t = n := Iff.rfl

/-- Range-bounding-function variant of Bounded Countable Banach's Theorem on $(M, \mathcal{S})$:
every pair of coded injections $f_0, f_1$ equipped with coded range-bounding functions $b_0, b_1$
admits a coded Banach bijection $h$. -/
@[expose] def ModelsRangeBoundedBanach (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ f₀ f₁ b₀ b₁ : M → M,
    IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
    IsCodedFun M 𝒮 b₀ → IsCodedFun M 𝒮 b₁ →
    Function.Injective f₀ → Function.Injective f₁ →
    IsRangeBound f₀ b₀ → IsRangeBound f₁ b₁ →
    ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
      ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m

/-- Definitional unfolding of `ModelsRangeBoundedBanach`. -/
theorem modelsRangeBoundedBanach_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsRangeBoundedBanach M 𝒮 =
      (∀ f₀ f₁ b₀ b₁ : M → M,
        IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
        IsCodedFun M 𝒮 b₀ → IsCodedFun M 𝒮 b₁ →
        Function.Injective f₀ → Function.Injective f₁ →
        IsRangeBound f₀ b₀ → IsRangeBound f₁ b₁ →
        ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
          ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m) := by rfl

/-- Equivalence characterization of `ModelsRangeBoundedBanach`. -/
@[simp, grind =] theorem modelsRangeBoundedBanach_iff {M : Type*} [ExpArith M]
    {𝒮 : Set (Set M)} :
    ModelsRangeBoundedBanach M 𝒮 ↔
      ∀ f₀ f₁ b₀ b₁ : M → M,
        IsCodedFun M 𝒮 f₀ → IsCodedFun M 𝒮 f₁ →
        IsCodedFun M 𝒮 b₀ → IsCodedFun M 𝒮 b₁ →
        Function.Injective f₀ → Function.Injective f₁ →
        IsRangeBound f₀ b₀ → IsRangeBound f₁ b₁ →
        ∃ h : M → M, IsCodedFun M 𝒮 h ∧ Function.Bijective h ∧
          ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m := by rfl

end SecondOrderPrinciples

section RangeBoundEquivalence

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩
private theorem eval_fv {M : Type*} [ExpArith M] {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ := by
  have heq : (⟨i, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl; rw [heq, Fin.snoc_castSucc]

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := by
  have heq : (⟨m, h⟩ : Fin (m + 1)) = Fin.last m := rfl; rw [heq, Fin.snoc_last]

private def map₂ {n : ℕ} (a b : Fin n) : Fin 2 → Fin n | ⟨0, _⟩ => a | ⟨1, _⟩ => b
private theorem map₂_0 {n : ℕ} (a b : Fin n) {h : 0 < 2} : map₂ a b ⟨0, h⟩ = a := rfl
private theorem map₂_1 {n : ℕ} (a b : Fin n) {h : 1 < 2} : map₂ a b ⟨1, h⟩ = b := rfl

private theorem mPair_graph_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f : M → M) (x y : M) :
    ExpArith.mPair x y ∈ {p : M | ∃ a : M, p = ExpArith.mPair a (f a)} ↔ f x = y := by
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 ha; rfl,
    fun h ↦ ⟨x, by rw [h]⟩⟩

private def rangeBoundRelF : L2Formula 2 2 :=
  (L2Formula.not (.mem 0 (fv 0))).or (ExpArith.mPairMemFormula 1 (fv 1) (fv 0))

private theorem isSigma0_rangeBoundRelF : rangeBoundRelF.IsSigma0 :=
  .or (.not (.mem _ _)) (ExpArith.isSigma0_mPairMemFormula _ _ _)

private theorem holds_rangeBoundRelF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f : M → M) (n t : M) :
    rangeBoundRelF.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t)
        ![Set.range f, {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}] ↔
      n ∉ Set.range f ∨ f t = n := by
  simp only [rangeBoundRelF, L2Formula.holds_or, L2Formula.holds_not, L2Formula.holds_mem,
    ExpArith.holds_mPairMemFormula_iff hI0, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  have h0 : (![Set.range f, {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}] : Fin 2 → Set M) 0 =
      Set.range f := rfl
  have h1 : (![Set.range f, {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}] : Fin 2 → Set M) 1 =
      {p : M | ∃ x : M, p = ExpArith.mPair x (f x)} := rfl
  rw [h0, h1, mPair_graph_iff hI0]

/-- In any model of $\mathsf{RCA}_0^*$, if a coded function $f$ has `Set.range f ∈ 𝒮`, then there
exists a coded range-bounding function $b$ satisfying `IsRangeBound f b`. -/
theorem exists_isRangeBound_of_range_mem {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0Star M 𝒮) {f : M → M} (hf : IsCodedFun M 𝒮 f)
    (hrange : Set.range f ∈ 𝒮) :
    ∃ b : M → M, IsCodedFun M 𝒮 b ∧ IsRangeBound f b := by
  classical
  let R := Set.range f; let G := {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}
  have hS : ∀ j : Fin 2, (![R, G] j) ∈ 𝒮 := fun j ↦ by fin_cases j <;> [exact hrange; exact hf]
  let gr : L2Formula 2 2 := rangeBoundRelF.and
    (L2Formula.bdAllLt (fv 1) (rangeBoundRelF.renameVars (map₂ ⟨0, by omega⟩ ⟨2, by omega⟩)).not)
  have hev : ∀ n t : M, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![R, G] ↔
      (n ∉ R ∨ f t = n) ∧ ∀ s < t, ¬ (n ∉ R ∨ f s = n) := fun n t ↦ by
    have hvec (s : M) : (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) t) s ∘
        map₂ ⟨0, by omega⟩ ⟨2, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 n) s := by
      ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
        snoc_mk_lt, snoc_mk_last]
    simp only [gr, L2Formula.holds_and, L2Formula.holds_bdAllLt, L2Formula.holds_not,
      L2Formula.holds_renameVars, eval_fv]
    simp (discharger := omega) only [snoc_mk_last]
    dsimp only [R, G]; simp only [hvec, holds_rangeBoundRelF_iff hRCA.1]
  have hex : ∀ n : M, ∃ t : M, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![R, G] := fun n ↦ by
    have h1 : ∃ t : M, rangeBoundRelF.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![R, G] := by
      by_cases hn : n ∈ R
      · obtain ⟨t, ht⟩ := hn; exact ⟨t, (holds_rangeBoundRelF_iff hRCA.1 f n t).mpr (Or.inr ht)⟩
      · exact ⟨0, (holds_rangeBoundRelF_iff hRCA.1 f n 0).mpr (Or.inl hn)⟩
    obtain ⟨t, ht, hmin⟩ := exists_least_sigma0 hRCA.1 rangeBoundRelF isSigma0_rangeBoundRelF
      (Fin.snoc Fin.elim0 n) ![R, G] hS h1
    exact ⟨t, (hev n t).mpr ⟨(holds_rangeBoundRelF_iff hRCA.1 f n t).mp ht,
      fun s hs hPs ↦ hmin s hs ((holds_rangeBoundRelF_iff hRCA.1 f n s).mpr hPs)⟩⟩
  let b : M → M := fun n ↦ Classical.choose (hex n)
  have hb_spec : ∀ n : M, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) (b n)) ![R, G] :=
    fun n ↦ Classical.choose_spec (hex n)
  refine ⟨b, hRCA.isCodedFun_of_isSigma0 gr
      (.and isSigma0_rangeBoundRelF (.bdAllLt _ (isSigma0_rangeBoundRelF.renameVars _).not))
      Fin.elim0 ![R, G] hS b (fun n t ↦ ⟨fun ht ↦ ?_, fun h ↦ h ▸ hb_spec n⟩), fun n ↦ ?_⟩
  · obtain ⟨hbt, hmin_b⟩ := (hev n (b n)).mp (hb_spec n)
    obtain ⟨htt, hmin_t⟩ := (hev n t).mp ht
    rcases lt_trichotomy (b n) t with hlt | heq | hgt
    · exact absurd hbt (hmin_t (b n) hlt)
    · exact heq
    · exact absurd htt (hmin_b t hgt)
  · exact ⟨fun ⟨m, hm⟩ ↦ ⟨b n, le_rfl,
      ((hev n (b n)).mp (hb_spec n)).1.resolve_left (not_not.mpr ⟨m, hm⟩)⟩,
      fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩

/-- In any model of $\mathsf{RCA}_0^*$, if $f$ and $b$ are coded functions satisfying
`IsRangeBound f b`, then `Set.range f ∈ 𝒮`. -/
theorem range_mem_of_isRangeBound {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0Star M 𝒮) {f b : M → M} (hf : IsCodedFun M 𝒮 f) (hb : IsCodedFun M 𝒮 b)
    (hbound : IsRangeBound f b) : Set.range f ∈ 𝒮 := by
  let Gf := {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}
  let Gb := {p : M | ∃ x : M, p = ExpArith.mPair x (b x)}
  have hS : ∀ j : Fin 2, (![Gf, Gb] j) ∈ 𝒮 := fun j ↦ by fin_cases j <;> [exact hf; exact hb]
  let φ : L2Formula 1 2 := ((ExpArith.mPairMemFormula 1 (fv 0) (fv 1)).and
    (L2Formula.bdExLe (fv 1) (ExpArith.mPairMemFormula 0 (fv 2) (fv 0)))).ex
  let ψ : L2Formula 1 2 := (L2Formula.imp (ExpArith.mPairMemFormula 1 (fv 0) (fv 1))
    (L2Formula.bdExLe (fv 1) (ExpArith.mPairMemFormula 0 (fv 2) (fv 0)))).all
  have h0 : (![Gf, Gb] : Fin 2 → Set M) 0 = Gf := rfl
  have h1 : (![Gf, Gb] : Fin 2 → Set M) 1 = Gb := rfl
  have hφ_iff : ∀ n : M, φ.Holds (Fin.snoc Fin.elim0 n) ![Gf, Gb] ↔ n ∈ Set.range f := fun n ↦ by
    simp only [φ, L2Formula.holds_ex, L2Formula.holds_and, L2Formula.holds_bdExLe,
      ExpArith.holds_mPairMemFormula_iff hRCA.1, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h0, h1]; simp only [Gf, Gb, mPair_graph_iff hRCA.1, Set.mem_range]
    exact ⟨fun ⟨_, _, t, _, hft⟩ ↦ ⟨t, hft⟩,
      fun hn ↦ let ⟨t, ht, hft⟩ := (hbound n).mp hn; ⟨b n, rfl, t, ht, hft⟩⟩
  have hψ_iff : ∀ n : M, ψ.Holds (Fin.snoc Fin.elim0 n) ![Gf, Gb] ↔ n ∈ Set.range f := fun n ↦ by
    simp only [ψ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_bdExLe,
      ExpArith.holds_mPairMemFormula_iff hRCA.1, eval_fv]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h0, h1]; simp only [Gf, Gb, mPair_graph_iff hRCA.1, Set.mem_range]
    exact ⟨fun hall ↦ let ⟨t, _, hft⟩ := hall (b n) rfl; ⟨t, hft⟩,
      fun hn u hu ↦ hu ▸ (hbound n).mp hn⟩
  have hmem := hRCA.2 φ ψ (.ex_isSigma0 (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
      (.bdExLe _ (ExpArith.isSigma0_mPairMemFormula _ _ _))))
    (.all_isSigma0 (.imp (ExpArith.isSigma0_mPairMemFormula _ _ _)
      (.bdExLe _ (ExpArith.isSigma0_mPairMemFormula _ _ _))))
    Fin.elim0 ![Gf, Gb] hS (fun n ↦ (hφ_iff n).trans (hψ_iff n).symm)
  convert hmem using 1; ext n; exact (hφ_iff n).symm

/-- Over $\mathsf{RCA}_0$, Bounded Countable Banach's Theorem is equivalent to its
range-bounding-function variant `ModelsRangeBoundedBanach`. -/
theorem modelsBoundedCountableBanach_iff_modelsRangeBoundedBanach
    {M : Type*} [ExpArith M] {𝒮 : Set (Set M)} (hRCA : ModelsRCA0 M 𝒮) :
    ModelsBoundedCountableBanach M 𝒮 ↔ ModelsRangeBoundedBanach M 𝒮 :=
  ⟨fun h f₀ f₁ b₀ b₁ hf₀ hf₁ hb₀ hb₁ h0 h1 hd₀ hd₁ ↦ h f₀ f₁ hf₀ hf₁ h0 h1
      (range_mem_of_isRangeBound hRCA.1 hf₀ hb₀ hd₀)
      (range_mem_of_isRangeBound hRCA.1 hf₁ hb₁ hd₁),
    fun h f₀ f₁ hf₀ hf₁ h0 h1 hr₀ hr₁ ↦ by
      obtain ⟨b₀, hb₀, hd₀⟩ := exists_isRangeBound_of_range_mem hRCA.1 hf₀ hr₀
      obtain ⟨b₁, hb₁, hd₁⟩ := exists_isRangeBound_of_range_mem hRCA.1 hf₁ hr₁
      exact h f₀ f₁ b₀ b₁ hf₀ hf₁ hb₀ hb₁ h0 h1 hd₀ hd₁⟩

end RangeBoundEquivalence

section SearchEquivalence

open scoped SimpleType

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to Kohlenbach's weak search
principle $(\mu_0)$. -/
theorem modelsExists2_iff_modelsMu0 {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ M.ModelsMu0 :=
  hRCA.modelsExists2_iff_modelsMu0

/-- Over $\mathsf{RCA}_0^\omega$, Kohlenbach's weak search principle $(\mu_0)$ is equivalent to
Feferman's least-zero search principle $(\mu)$ via bounded search $\mu(f) = (\mu t \le \mu_0(f))
(f(t) = 0)$. -/
theorem modelsMu0_iff_modelsMu {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsMu0 ↔ M.ModelsMu :=
  hRCA.modelsMu0_iff_modelsMu

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to Feferman's $(\mu)$. -/
theorem modelsExists2_iff_modelsMu {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ M.ModelsMu :=
  hRCA.modelsExists2_iff_modelsMu

/-- Pairwise equivalence of $(\exists^2)$, $(\mu_0)$, and $(\mu)$ over $\mathsf{RCA}_0^\omega$. -/
theorem modelsExists2_tfae_modelsMu {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2, M.ModelsMu0, M.ModelsMu] :=
  hRCA.modelsExists2_tfae_modelsMu

end SearchEquivalence

end Papers.arxiv_2303_05355
