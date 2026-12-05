module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04439.MainTheorem
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Injective Endomorphisms, Open Problems, and Witnesses (`arXiv:2312.04439`)

This module formalizes the Section 3 injective-endomorphism remark (`sect_2.tex:469–480`) and the
Section 4 open problems (`sect_2.tex:483–499`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439`), together with concrete
intended-domain witnesses:

1. **Section 3 remark (`dilateHom`, `dilateHom_injective`, `injective_dilateHom_comp`)**:
   for every `k ≥ 1`, the `k`-dilation endomorphism `X ↦ k * X` on `𝒫_{fin,0}(ℕ)` is injective, so
   composing any injective endomorphism `f` with `dilateHom k` produces infinitely many injective
   endomorphisms (`sect_2.tex:472`).
2. **Section 4 conjecture (`NumericalMonoidAutTrivialConjecture`)**: for every proper numerical
   submonoid `S ⊊ ℕ` (`AddSubmonoid.IsNumericalSemigroup S` and `S ≠ ⊤`), the automorphism group
   of `𝒫_{fin,0}(S)` is trivial (`sect_2.tex:489–491`), accompanied by the non-degeneracy witness
   `closure_two_three_isNumericalSemigroup_ne_top` for `⟨2, 3⟩`.
3. **Section 4 inverse realization question (`HasPowerMonoidAutGroup`)**: predicate asking
   whether a group `G` arises as `MulAut (ReducedFinPowerMonoid H)` for some monoid `H`
   (`sect_2.tex:495–497`), witnessed unconditionally at `PUnit` (`hasPowerMonoidAutGroup_punit`)
   and `Multiplicative (ZMod 2)` via `Multiplicative ℕ` (`hasPowerMonoidAutGroup_zmod_two`).
4. **Concrete witnesses (`sampleFourSet_sanity`, `rem_boxingDim_wellSeparated_witnesses`)**:
   verification of `boxingDimNat`, `reversion`, and `natMaxGap` on `{0, 2, 5, 6}` and the
   well-separated set examples from Remark `rem:boxing-dim(1)` (`sect_2.tex:317`).

## Main declarations

* `Papers.«arxiv-2312.04439».dilateHom`, `Papers.«arxiv-2312.04439».dilateHom_def`,
  `Papers.«arxiv-2312.04439».mem_dilateHom`, `Papers.«arxiv-2312.04439».dilateHom_injective`,
  `Papers.«arxiv-2312.04439».injective_dilateHom_comp`
* `Papers.«arxiv-2312.04439».NumericalMonoidAutTrivialConjecture`,
  `Papers.«arxiv-2312.04439».numericalMonoidAutTrivialConjecture_def`,
  `Papers.«arxiv-2312.04439».numericalMonoidAutTrivialConjecture_iff_subsingleton`,
  `Papers.«arxiv-2312.04439».closure_two_three_isNumericalSemigroup_ne_top`
* `Papers.«arxiv-2312.04439».HasPowerMonoidAutGroup`,
  `Papers.«arxiv-2312.04439».hasPowerMonoidAutGroup_def`,
  `Papers.«arxiv-2312.04439».hasPowerMonoidAutGroup_punit`,
  `Papers.«arxiv-2312.04439».hasPowerMonoidAutGroup_zmod_two`
* `Papers.«arxiv-2312.04439».sampleFourSet_sanity`,
  `Papers.«arxiv-2312.04439».rem_boxingDim_wellSeparated_witnesses`

## Source correspondence (`arXiv:2312.04439`)

* `sect_2.tex:317` (`\label{rem:boxing-dim(1)}`): `rem_boxingDim_wellSeparated_witnesses`.
* `sect_2.tex:472, 477` (Section 3 Remark): `dilateHom`, `dilateHom_injective`,
  `injective_dilateHom_comp`.
* `sect_2.tex:489–491` (Section 4 Conjecture): `NumericalMonoidAutTrivialConjecture`,
  `numericalMonoidAutTrivialConjecture_def`,
  `numericalMonoidAutTrivialConjecture_iff_subsingleton`.
* `sect_2.tex:495–497` (Section 4 Question): `HasPowerMonoidAutGroup`,
  `hasPowerMonoidAutGroup_def`, `hasPowerMonoidAutGroup_punit`,
  `hasPowerMonoidAutGroup_zmod_two`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Section 3 Remark: `k`-dilation injective endomorphisms (`sect_2.tex:472, 477`) -/

section DilationEndomorphisms

/-- Section 3 Remark (`sect_2.tex:472`): the `k`-dilation endomorphism `X ↦ k * X` on
`𝒫_{fin,0}(ℕ)`. -/
def dilateHom (k : ℕ) : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ :=
  ReducedFinAddPowerMonoid.map (AddMonoidHom.mulLeft k)

/-- Definitional unfolding of `dilateHom`. -/
lemma dilateHom_def (k : ℕ) :
    dilateHom k = ReducedFinAddPowerMonoid.map (AddMonoidHom.mulLeft k) := rfl

@[simp, grind =]
lemma mem_dilateHom (k : ℕ) (X : ReducedFinAddPowerMonoid ℕ) {y : ℕ} :
    y ∈ dilateHom k X ↔ ∃ x ∈ X, k * x = y := by
  rw [dilateHom_def, mem_map]
  rfl

/-- For `k ≥ 1`, `dilateHom k` is an injective endomorphism of `𝒫_{fin,0}(ℕ)`
(`sect_2.tex:472, 477`). -/
theorem dilateHom_injective {k : ℕ} (hk : 0 < k) : Function.Injective (dilateHom k) := by
  intro X Y hXY
  ext x
  constructor
  · intro hx
    have hkx : k * x ∈ dilateHom k Y := hXY ▸ (mem_dilateHom k X).mpr ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hx'eq⟩ := (mem_dilateHom k Y).mp hkx
    have hxx' : x' = x := Nat.mul_left_cancel hk hx'eq
    exact hxx' ▸ hx'
  · intro hx
    have hkx : k * x ∈ dilateHom k X := hXY.symm ▸ (mem_dilateHom k Y).mpr ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hx'eq⟩ := (mem_dilateHom k X).mp hkx
    have hxx' : x' = x := Nat.mul_left_cancel hk hx'eq
    exact hxx' ▸ hx'

/-- Composing any injective endomorphism of `𝒫_{fin,0}(ℕ)` with `dilateHom k` (`k ≥ 1`) yields an
injective endomorphism (`sect_2.tex:472`). -/
theorem injective_dilateHom_comp {k : ℕ} (hk : 0 < k)
    {f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ} (hf : Function.Injective f) :
    Function.Injective ((dilateHom k).comp f) :=
  (dilateHom_injective hk).comp hf

end DilationEndomorphisms

/-! ### 2. Section 4 Open Conjecture, Realization Question, and Concrete Witnesses -/

section OpenProblemsAndWitnesses

/-- **Section 4 Conjecture (`sect_2.tex:489–491`)**: the automorphism group of the reduced
power monoid `𝒫_{fin,0}(S)` of every proper numerical submonoid `S ⊊ ℕ` is trivial. -/
def NumericalMonoidAutTrivialConjecture : Prop :=
  ∀ (S : AddSubmonoid ℕ), S.IsNumericalSemigroup → S ≠ ⊤ →
    ∀ f : AddAut (ReducedFinAddPowerMonoid S), f = AddEquiv.refl (ReducedFinAddPowerMonoid S)

/-- Definitional unfolding of `NumericalMonoidAutTrivialConjecture`. -/
lemma numericalMonoidAutTrivialConjecture_def :
    NumericalMonoidAutTrivialConjecture ↔
      ∀ (S : AddSubmonoid ℕ), S.IsNumericalSemigroup → S ≠ ⊤ →
        ∀ f : AddAut (ReducedFinAddPowerMonoid S), f = AddEquiv.refl (ReducedFinAddPowerMonoid S) :=
  Iff.rfl

/-- Equivalent `Subsingleton` formulation of `NumericalMonoidAutTrivialConjecture`. -/
lemma numericalMonoidAutTrivialConjecture_iff_subsingleton :
    NumericalMonoidAutTrivialConjecture ↔
      ∀ (S : AddSubmonoid ℕ), S.IsNumericalSemigroup → S ≠ ⊤ →
        Subsingleton (AddAut (ReducedFinAddPowerMonoid S)) := by
  constructor
  · intro h S hS htop
    exact ⟨fun f g ↦ (h S hS htop f).trans (h S hS htop g).symm⟩
  · intro h S hS htop f
    have : Subsingleton (AddAut (ReducedFinAddPowerMonoid S)) := h S hS htop
    exact Subsingleton.elim f _

/-- Intended-domain witness that proper numerical semigroups inhabiting the hypotheses of
`NumericalMonoidAutTrivialConjecture` exist (`S = ⟨2, 3⟩`). -/
lemma closure_two_three_isNumericalSemigroup_ne_top :
    let S := AddSubmonoid.closure ({2, 3} : Set ℕ)
    S.IsNumericalSemigroup ∧ S ≠ ⊤ := by
  intro S
  refine ⟨(AddSubmonoid.isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide), ?_⟩
  intro htop
  have h1 : (1 : ℕ) ∈ S := htop ▸ trivial
  have h01 : ∀ n ∈ S, n = 0 ∨ 2 ≤ n := by
    intro n hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy => rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
  rcases h01 1 h1 with h | h <;> omega

/-- Concrete intended-domain check on `{0, 2, 5, 6}`: its boxing dimension is `3`, its image
under `reversion` is `{0, 1, 4, 6}`, and its maximum gap and maximum are preserved. -/
lemma sampleFourSet_sanity :
    let X : ReducedFinAddPowerMonoid ℕ := ofFinset {0, 2, 5, 6} (by simp)
    boxingDimNat X = 3 ∧
      reversion X = ofFinset {0, 1, 4, 6} (by simp) ∧
      reversion X ≠ X ∧
      natMaxGap (reversion X) = natMaxGap X := by
  intro X
  classical
  let ℱ : Finset (Set ℤ) := {{(0 : ℤ)}, {(2 : ℤ)}, Set.Icc (5 : ℤ) 6}
  have h02 : ({(0 : ℤ)} : Set ℤ) ≠ {(2 : ℤ)} := by
    intro h; have : (0 : ℤ) ∈ ({(2 : ℤ)} : Set ℤ) := h ▸ rfl; simp at this
  have h05 : ({(0 : ℤ)} : Set ℤ) ≠ Set.Icc (5 : ℤ) 6 := by
    intro h; have : (0 : ℤ) ∈ Set.Icc (5 : ℤ) 6 := h ▸ rfl; simp at this
  have h25 : ({(2 : ℤ)} : Set ℤ) ≠ Set.Icc (5 : ℤ) 6 := by
    intro h; have : (2 : ℤ) ∈ Set.Icc (5 : ℤ) 6 := h ▸ rfl; simp at this
  have hcard : ℱ.card = 3 := by simp [ℱ, h02, h05, h25]
  have hnon : ∀ I ∈ ℱ, I.Nonempty ∧ I.OrdConnected := by
    intro I hI
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl
    · exact ⟨⟨0, rfl⟩, Set.ordConnected_singleton⟩
    · exact ⟨⟨2, rfl⟩, Set.ordConnected_singleton⟩
    · exact ⟨⟨5, by simp⟩, Set.ordConnected_Icc⟩
  have hsep : (ℱ : Set (Set ℤ)).Pairwise Set.IsWellSeparated := by
    intro A hA B hB hne
    simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · intro x hx y hy; simp_all
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hx; subst hx
      simp only [Set.mem_Icc] at hy; rw [abs_of_nonpos (by omega)]; omega
    · intro x hx y hy; simp_all
    · exact False.elim (hne rfl)
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hx; subst hx
      simp only [Set.mem_Icc] at hy; rw [abs_of_nonpos (by omega)]; omega
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
      simp only [Set.mem_Icc] at hx; rw [abs_of_nonneg (by omega)]; omega
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
      simp only [Set.mem_Icc] at hx; rw [abs_of_nonneg (by omega)]; omega
    · exact False.elim (hne rfl)
  have hcov : ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ)) = ⋃ I ∈ ℱ, I := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, X, mem_ofFinset, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_iUnion, exists_prop, ℱ]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨{0}, Or.inl rfl, rfl⟩
      · exact ⟨{2}, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨Set.Icc 5 6, Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨Set.Icc 5 6, Or.inr (Or.inr rfl), by simp⟩
    · rintro ⟨I, rfl | rfl | rfl, hz⟩
      · exact ⟨0, Or.inl rfl, by simpa using hz.symm⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by simpa using hz.symm⟩
      · obtain ⟨hz1, hz2⟩ := Set.mem_Icc.mp hz
        have h56 : z = 5 ∨ z = 6 := by omega
        rcases h56 with rfl | rfl
        · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have hdim_set := Set.boxingDim_eq_card_of_pairwise_isWellSeparated hnon hsep hcov
  have hdim : boxingDimNat X = 3 := by
    rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDimNat, hdim_set, hcard]
  have hmax : natMax X = 6 := by
    apply le_antisymm
    · exact natMax_le_iff.mpr fun x hx ↦ by
        simp only [X, mem_ofFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        omega
    · exact le_natMax (by simp [X])
  have hrev : reversion X = ofFinset {0, 1, 4, 6} (by simp) := by
    ext x
    simp only [mem_reversion, mem_ofFinset, Finset.mem_insert, Finset.mem_singleton, X, hmax]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨0, Or.inl rfl, rfl⟩
  refine ⟨hdim, hrev, ?_, natMaxGap_aut reversion X⟩
  intro heq
  have h1 : (1 : ℕ) ∈ X := heq ▸ (hrev ▸ by simp)
  simp [X] at h1

/-- Remark `rem:boxing-dim(1)` (`sect_2.tex:317`): `{0, 5} ∪ ⟦7, ∞)` and `{-2, 2, 3}` are well
separated, whereas the sets of even and odd integers are not well separated. -/
lemma rem_boxingDim_wellSeparated_witnesses :
    Set.IsWellSeparated ({0, 5} ∪ Set.Ici (7 : ℤ)) ({-2, 2, 3} : Set ℤ) ∧
      ¬ Set.IsWellSeparated {x : ℤ | Even x} {x : ℤ | Odd x} := by
  refine ⟨fun x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici] at hx hy
    rcases hx with (rfl | rfl) | hx <;> rcases hy with rfl | rfl | rfl
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  · have h01 := h 0 ⟨0, by ring⟩ 1 ⟨0, by ring⟩
    rw [abs_of_nonpos (by omega)] at h01
    omega

/-- **Section 4 Question (`sect_2.tex:495–497`)**: realization predicate asking whether a group
`G` arises as the automorphism group of the reduced finitary power monoid `𝒫_{fin,1}(H)` of
some monoid `H`. -/
def HasPowerMonoidAutGroup.{u} (G : Type u) [Group G] : Prop :=
  ∃ (H : Type u) (_ : Monoid H), Nonempty (MulAut (ReducedFinPowerMonoid H) ≃* G)

/-- Definitional unfolding of `HasPowerMonoidAutGroup`. -/
lemma hasPowerMonoidAutGroup_def.{u} (G : Type u) [Group G] :
    HasPowerMonoidAutGroup G ↔
      ∃ (H : Type u) (_ : Monoid H), Nonempty (MulAut (ReducedFinPowerMonoid H) ≃* G) :=
  Iff.rfl

/-- The trivial group `PUnit` is realized as `Aut(𝒫_{fin,1}(PUnit))`. -/
theorem hasPowerMonoidAutGroup_punit : HasPowerMonoidAutGroup PUnit := by
  refine ⟨PUnit, inferInstance, ⟨?_⟩⟩
  have hsub : Subsingleton (MulAut (ReducedFinPowerMonoid PUnit)) := by
    refine ⟨fun φ ψ ↦ MulEquiv.ext fun X ↦ Subtype.ext ?_⟩
    ext x
    constructor <;> intro hx
    · exact Subsingleton.elim x 1 ▸ (ψ X).one_mem
    · exact Subsingleton.elim x 1 ▸ (φ X).one_mem
  exact
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ MulEquiv.refl _
      left_inv := fun φ ↦ Subsingleton.elim _ _
      right_inv := fun x ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ rfl }

private noncomputable def equivMultiplicativeNat :
    ReducedFinPowerMonoid (Multiplicative ℕ) ≃* Multiplicative (ReducedFinAddPowerMonoid ℕ) where
  toFun X := Multiplicative.ofAdd
    ⟨Multiplicative.toAdd '' (X : Set (Multiplicative ℕ)), X.coe_finite.image _,
      ⟨1, X.one_mem, rfl⟩⟩
  invFun Y :=
    ⟨Multiplicative.ofAdd '' (Y.toAdd : Set ℕ), Y.toAdd.coe_finite.image _,
      ⟨0, Y.toAdd.zero_mem, rfl⟩⟩
  left_inv X := by
    apply SetLike.coe_injective
    change Multiplicative.ofAdd '' (Multiplicative.toAdd '' (X : Set (Multiplicative ℕ))) = X
    rw [← Set.image_comp]
    simp
  right_inv Y := by
    apply Multiplicative.toAdd.injective
    apply SetLike.coe_injective
    change Multiplicative.toAdd '' (Multiplicative.ofAdd '' (Y.toAdd : Set ℕ)) = Y.toAdd
    rw [← Set.image_comp]
    simp
  map_mul' X Y := by
    apply Multiplicative.toAdd.injective
    ext z
    simp only [toAdd_mul, ReducedFinAddPowerMonoid.mem_add]
    change z ∈ (Multiplicative.toAdd '' ((X * Y : ReducedFinPowerMonoid (Multiplicative ℕ)) :
        Set (Multiplicative ℕ))) ↔
      ∃ a ∈ Multiplicative.toAdd '' (X : Set (Multiplicative ℕ)),
        ∃ b ∈ Multiplicative.toAdd '' (Y : Set (Multiplicative ℕ)), a + b = z
    simp only [Set.mem_image, SetLike.mem_coe, ReducedFinPowerMonoid.mem_mul]
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a.toAdd, ⟨a, ha, rfl⟩, b.toAdd, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rfl⟩

private noncomputable def mulAutMultiplicativeEquiv (A : Type*) [AddZeroClass A] :
    MulAut (Multiplicative A) ≃* Multiplicative (AddAut A) where
  toFun φ := Multiplicative.ofAdd
    { toFun := fun a ↦ (φ (Multiplicative.ofAdd a)).toAdd
      invFun := fun a ↦ (φ.symm (Multiplicative.ofAdd a)).toAdd
      left_inv := fun a ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun a b ↦ by
        rw [ofAdd_add, map_mul, toAdd_mul] }
  invFun ψ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (ψ.toAdd x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (ψ.toAdd.symm x.toAdd)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by
        rw [toAdd_mul, map_add, ofAdd_add] }
  left_inv φ := by
    ext x
    simp
  right_inv ψ := by
    apply Multiplicative.toAdd.injective
    ext x
    simp
  map_mul' φ₁ φ₂ := by
    apply Multiplicative.toAdd.injective
    ext a
    rfl

/-- **Theorem `thm:main` (Section 4 realization witness)**: `Multiplicative (ZMod 2)` is
realized as `Aut(𝒫_{fin,1}(Multiplicative ℕ))` (`sect_2.tex:486, 495–497`). -/
theorem hasPowerMonoidAutGroup_zmod_two : HasPowerMonoidAutGroup (Multiplicative (ZMod 2)) := by
  refine ⟨Multiplicative ℕ, inferInstance, ⟨?_⟩⟩
  let e1 : MulAut (ReducedFinPowerMonoid (Multiplicative ℕ)) ≃*
      MulAut (Multiplicative (ReducedFinAddPowerMonoid ℕ)) :=
    { toFun := fun φ ↦ (equivMultiplicativeNat.symm.trans φ).trans equivMultiplicativeNat
      invFun := fun ψ ↦ (equivMultiplicativeNat.trans ψ).trans equivMultiplicativeNat.symm
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext y; simp
      map_mul' := fun φ₁ φ₂ ↦ by
        ext x
        simp only [MulAut.mul_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] }
  exact (e1.trans (mulAutMultiplicativeEquiv (ReducedFinAddPowerMonoid ℕ))).trans
    autMulEquivZModTwo

end OpenProblemsAndWitnesses

end Papers.arxiv_2312_04439
