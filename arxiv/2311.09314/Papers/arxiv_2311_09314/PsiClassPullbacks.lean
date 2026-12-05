module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.ColoredFan
public import Papers.arxiv_2311_09314.ColoredChow
public import Papers.arxiv_2311_09314.PsiClasses

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Stellahedral Pullbacks and Psi-Class Realization of `h_S`

Formalizes Remark 6.1 (`rem:M(T)geometric`), Lemma 6.2 (`lem:hS-pullback-psi`), Remark 6.3, and
Lemma 6.4 (`lem:xTtimeshS`) of Section 6 of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids
and Rational Curves with Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`).

## Main declarations

- `subsetFanEmb`, `IsSubsetChain`, `subsetColoredChain_mem_cones`, `subsetStellaCone_mem_cones`,
  `subsetMaxChains`, `maxChainsWithTop_equiv_subsetMaxChains` (`rem:M(T)geometric`).
- `hClass_eq_sum`, `hClass_singleton_eq_sum`, `rayClass_mul_eq_zero_of_incomp`,
  `hClass_singleton_eq_of_color_eq`, `hClass_singleton_mul_rayClass_eq_zero` (`lem:xTtimeshS`).
- `psiPullback`, `psiPullback_stellaDivisor`, `psiPullback_stellaCoordDivisor`,
  `psiPullback_psiY` (`lem:hS-pullback-psi`), `psiPullback_comp_stellaForgetPullErase`,
  `psiPullback_zero_of_forget_invariant`, `psiPullback_neg_stellaCoordDivisor_singleton`
  (Remark 6.3).

## Formalization Notes

See `ColoredFan.lean` and `ColoredChow.lean` for the standing Section 2 assumption
`∀ i, 2 ≤ (fiber π i).card`.
-/

public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

/-! ### 1. Remark 6.1 (`rem:M(T)geometric`): Fan Embeddings `Σ_T ↪ Σ_st(T)` and `Σ_T ↪ Σ^π` -/

section FanEmbeddings

variable {E ι : Type}

/-- Embedding of nonempty subsets of `T` into `NonemptyColored π` (`rem:M(T)geometric`). -/
def subsetFanEmb {π : E → ι} (T : ColoredFinset π) :
    {A : Finset ↥T.1 // A.Nonempty} ↪ NonemptyColored π where
  toFun A := ⟨ColoredFinset.ofSubtype T A.1, A.2.map⟩
  inj' _ _ h := Subtype.ext <| Finset.map_injective (.subtype _) <| by
    simpa only [ColoredFinset.coe_ofSubtype] using
      congrArg (fun S : NonemptyColored π ↦ S.1.1) h

@[simp] theorem subsetFanEmb_coe {π : E → ι} (T : ColoredFinset π)
    (A : {A : Finset ↥T.1 // A.Nonempty}) :
    (subsetFanEmb T A).1.1 = A.1.map (.subtype _) := by rfl

/-- Inclusion of nonempty subsets of `T` corresponds to inclusion under `subsetFanEmb T`. -/
theorem subsetFanEmb_subset_iff {π : E → ι} (T : ColoredFinset π)
    (A₁ A₂ : {A : Finset ↥T.1 // A.Nonempty}) :
    A₁.1 ⊆ A₂.1 ↔ (subsetFanEmb T A₁).1.1 ⊆ (subsetFanEmb T A₂).1.1 :=
  Finset.map_subset_map.symm

/-- Predicate asserting that a finite collection of nonempty subsets of `α` forms a chain. -/
def IsSubsetChain (α : Type) (σ : Finset {A : Finset α // A.Nonempty}) : Prop :=
  ∀ A ∈ σ, ∀ B ∈ σ, A.1 ⊆ B.1 ∨ B.1 ⊆ A.1

/-- Every chain of nonempty subsets of `T` embeds as a cone of `coloredFan π hfib`
(`rem:M(T)fan`, `rem:M(T)geometric`). -/
theorem subsetColoredChain_mem_cones [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (T : ColoredFinset π)
    {σ : Finset {A : Finset ↥T.1 // A.Nonempty}} (hσ : IsSubsetChain ↥T.1 σ) :
    σ.map (subsetFanEmb T) ∈ (coloredFan π hfib).cones := by
  rw [mem_coloredFan_cones_iff, isColoredChain_iff]
  intro _ h₁ _ h₂
  obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp h₁
  obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_map.mp h₂
  exact (hσ A₁ hA₁ A₂ hA₂).imp
    (subsetFanEmb_subset_iff T A₁ A₂).mp (subsetFanEmb_subset_iff T A₂ A₁).mp

/-- Every chain of nonempty subsets of `T` embeds into the positive orthant of `stellaFan ↥T.1`
(`rem:M(T)fan`, `rem:M(T)geometric`). -/
theorem subsetStellaCone_mem_cones [DecidableEq E] {π : E → ι} (T : ColoredFinset π)
    {σ : Finset {A : Finset ↥T.1 // A.Nonempty}} (hσ : IsSubsetChain ↥T.1 σ) :
    σ.map ⟨Sum.inr, Sum.inr_injective⟩ ∈ (stellaFan ↥T.1).cones :=
  mem_stellaFan_cones_iff.mpr ⟨fun _ _ h₁ h₂ ↦ by
    obtain ⟨A₁, hA₁, h₁⟩ := Finset.mem_map.mp h₁
    obtain ⟨A₂, hA₂, h₂⟩ := Finset.mem_map.mp h₂
    rw [← Sum.inr.inj h₁, ← Sum.inr.inj h₂]
    exact hσ A₁ hA₁ A₂ hA₂,
    fun _ _ ha _ ↦ let ⟨_, _, h⟩ := Finset.mem_map.mp ha; absurd h Sum.inr_ne_inl⟩

/-- The finite set of maximal chains of nonempty subsets of `α`. -/
noncomputable def subsetMaxChains (α : Type) [Fintype α] :
    Finset (Finset {A : Finset α // A.Nonempty}) := by
  classical exact Finset.univ.filter fun σ ↦ IsSubsetChain α σ ∧ σ.card = Fintype.card α

/-- Membership characterization for `subsetMaxChains α`. -/
theorem mem_subsetMaxChains_iff {α : Type} [Fintype α]
    {σ : Finset {A : Finset α // A.Nonempty}} :
    σ ∈ subsetMaxChains α ↔ IsSubsetChain α σ ∧ σ.card = Fintype.card α := by
  classical simp only [subsetMaxChains, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equivalence between `maxChainsWithTop π T` and `subsetMaxChains ↥T.1`
(`rem:M(T)geometric`). -/
noncomputable def maxChainsWithTop_equiv_subsetMaxChains [Fintype E] [DecidableEq E]
    [Fintype ι] (π : E → ι) {T : ColoredFinset π} (hT : IsMaxColored π T.1) :
    ↥(maxChainsWithTop π T) ≃ ↥(subsetMaxChains ↥T.1) :=
  let hfil : ∀ τ : ↥(maxChainsWithTop π T),
      (Finset.univ.filter fun A : {A : Finset ↥T.1 // A.Nonempty} ↦
        subsetFanEmb T A ∈ τ.1).map (subsetFanEmb T) = τ.1 :=
    fun τ ↦ by
      ext S
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨A, hA, rfl⟩; exact hA, fun hS ↦ ?_⟩
      let A : {A : Finset ↥T.1 // A.Nonempty} := ⟨Finset.univ.filter fun x : ↥T.1 ↦ x.1 ∈ S.1.1,
        let ⟨e, he⟩ := S.2
        ⟨⟨e, (mem_maxChainsWithTop_iff.mp τ.2).2 S hS he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩⟩
      have hEq : subsetFanEmb T A = S := by
        ext e
        simp only [subsetFanEmb_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
          exists_eq_right, A]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(mem_maxChainsWithTop_iff.mp τ.2).2 S hS h, h⟩⟩
      exact ⟨A, hEq ▸ hS, hEq⟩
  { toFun := fun τ ↦ ⟨Finset.univ.filter fun A ↦ subsetFanEmb T A ∈ τ.1,
      mem_subsetMaxChains_iff.mpr
        ⟨fun A hA B hB ↦ ((mem_maxChains_iff.mp (mem_maxChainsWithTop_iff.mp τ.2).1).1 _
          (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB).2).imp
          (subsetFanEmb_subset_iff T A B).mpr (subsetFanEmb_subset_iff T B A).mpr, by
          rw [← Finset.card_map (subsetFanEmb T), hfil τ,
            (mem_maxChains_iff.mp (mem_maxChainsWithTop_iff.mp τ.2).1).2, ← hT.card_eq,
            Fintype.card_coe]⟩⟩
    invFun := fun σ ↦ ⟨σ.1.map (subsetFanEmb T), mem_maxChainsWithTop_iff.mpr
      ⟨mem_maxChains_iff.mpr
        ⟨by
          rw [isColoredChain_iff]
          intro _ h₁ _ h₂
          obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp h₁
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_map.mp h₂
          exact ((mem_subsetMaxChains_iff.mp σ.2).1 A₁ hA₁ A₂ hA₂).imp
            (subsetFanEmb_subset_iff T A₁ A₂).mp (subsetFanEmb_subset_iff T A₂ A₁).mp,
         by rw [Finset.card_map, (mem_subsetMaxChains_iff.mp σ.2).2,
              Fintype.card_coe, hT.card_eq]⟩,
      fun S hS ↦ by
        obtain ⟨A, _, hEq⟩ := Finset.mem_map.mp hS
        exact hEq ▸ ColoredFinset.ofSubtype_le T A.1⟩⟩
    left_inv := fun τ ↦ Subtype.ext (hfil τ)
    right_inv := fun _ ↦ Subtype.ext <| by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        (subsetFanEmb T).injective.eq_iff, exists_eq_right] }

end FanEmbeddings

/-! ### 2. Lemma 6.4 (`lem:xTtimeshS`) -/

section Lemma64

/-- A product over a finite set vanishes if two distinct elements multiply to `0`. -/
theorem prod_eq_zero_of_pair {α R : Type*} [CommRing R] {s : Finset α} {f : α → R}
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) (h0 : f a * f b = 0) :
    ∏ x ∈ s, f x = 0 := by
  classical
  rw [← Finset.mul_prod_erase s f ha,
    ← Finset.mul_prod_erase (s.erase a) f (Finset.mem_erase.mpr ⟨hne.symm, hb⟩),
    ← mul_assoc, h0, zero_mul]

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Sum expansion of `hClass` over intersecting ray classes (`eq:hS`). -/
theorem hClass_eq_sum (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) :
    hClass π hfib S =
      ∑ S' : NonemptyColored π with (S'.1.1 ∩ S.1).Nonempty,
        (coloredFan π hfib).rayClass S' := by rfl

/-- Sum expansion of a singleton `hClass` over ray classes containing `a`. -/
theorem hClass_singleton_eq_sum (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (a : E) :
    hClass π hfib (ColoredFinset.singleton π a) =
      ∑ S' : NonemptyColored π with a ∈ S'.1.1, (coloredFan π hfib).rayClass S' := by
  rw [hClass_eq_sum]
  exact Finset.sum_congr (by ext S'; simp [ColoredFinset.coe_singleton, Finset.Nonempty])
    fun _ _ ↦ rfl

/-- Quadratic Stanley–Reisner vanishing of incomparable ray classes in `A^*(Σ^π)`. -/
theorem rayClass_mul_eq_zero_of_incomp (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {R₁ R₂ : NonemptyColored π} (hinc : ¬ (R₁.1.1 ⊆ R₂.1.1 ∨ R₂.1.1 ⊆ R₁.1.1)) :
    (coloredFan π hfib).rayClass R₁ * (coloredFan π hfib).rayClass R₂ = 0 := by
  have hcm := (coloredFan π hfib).coneMonomial_eq_zero_of_notMem
    (τ := ({R₁, R₂} : Finset (NonemptyColored π))) (by
      rw [mem_coloredFan_cones_iff, isColoredChain_iff]
      exact fun h ↦ hinc (h R₁ (by simp) R₂ (by simp)))
  rwa [SimplicialFan.coneMonomial_def,
    Finset.prod_pair fun h ↦ hinc (Or.inl (by rw [h]))] at hcm

/-- Linear relation invariance of singleton classes: `h_{\{a\}} = h_{\{b\}}` whenever
`π a = π b`. -/
theorem hClass_singleton_eq_of_color_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {a b : E} (hπ : π a = π b) :
    hClass π hfib (ColoredFinset.singleton π a) =
      hClass π hfib (ColoredFinset.singleton π b) := by
  let w : E → ℝ := Pi.single a 1 - Pi.single b 1
  have hsum : ∀ (s : Finset E) (x : E),
      ∑ y ∈ s, Pi.single (M := fun _ ↦ ℝ) x 1 y = if x ∈ s then 1 else 0 :=
    fun _ _ ↦ by simp [Pi.single_apply]
  have h0 := (coloredFan π hfib).sum_smul_rayClass_eq_zero
    ((mem_coloredFan_linForms_iff π hfib _).mpr ⟨w, fun i ↦ by
      simp only [w, Pi.sub_apply, Finset.sum_sub_distrib, hsum, mem_fiber, hπ, sub_self],
      fun _ ↦ rfl⟩)
  have hsplit : (∑ S : NonemptyColored π, (∑ e ∈ S.1.1, w e) • (coloredFan π hfib).rayClass S) =
      hClass π hfib (ColoredFinset.singleton π a) -
        hClass π hfib (ColoredFinset.singleton π b) := by
    simp_rw [show ∀ S : NonemptyColored π, (∑ e ∈ S.1.1, w e) =
      (if a ∈ S.1.1 then (1 : ℝ) else 0) - (if b ∈ S.1.1 then 1 else 0) from fun S ↦ by
        simp only [w, Pi.sub_apply, Finset.sum_sub_distrib, hsum],
      sub_smul, Finset.sum_sub_distrib, hClass_singleton_eq_sum]
    congr 1 <;>
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  exact sub_eq_zero.mp (hsplit ▸ h0)

/-- **Lemma 6.4 (`lem:xTtimeshS`)**: if `x ∈ R` and `π x = π e`, then `h_{\{e\}} · x_R = 0`. -/
theorem hClass_singleton_mul_rayClass_eq_zero (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {e x : E} {R : NonemptyColored π} (hx : x ∈ R.1.1) (hπ : π x = π e) :
    hClass π hfib (ColoredFinset.singleton π e) * (coloredFan π hfib).rayClass R = 0 := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (mem_fiber (π := π) (e := x).mpr rfl)]
    have := hfib (π x); omega)
  obtain ⟨hyx, hyfib⟩ := Finset.mem_erase.mp hy
  rw [hClass_singleton_eq_of_color_eq π hfib (hπ.symm.trans (mem_fiber.mp hyfib).symm),
    hClass_singleton_eq_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun R' hR' ↦ rayClass_mul_eq_zero_of_incomp π hfib fun hcomp ↦ ?_
  have hyR' : y ∈ R'.1.1 := (Finset.mem_filter.mp hR').2
  exact hcomp.elim (fun hR'R ↦ hyx (R.1.isColored (hR'R hyR') hx (mem_fiber.mp hyfib)))
    (fun hRR' ↦ hyx (R'.1.isColored hyR' (hRR' hx) (mem_fiber.mp hyfib)))

end Lemma64

/-! ### 3. Lemma 6.2 (`lem:hS-pullback-psi`) & Remark 6.3 (`psiPullback`) -/

section SumFiberHelpers

/-- Reindexing a double sum over fibers of `g : α → β` along an injective parameterization
`val : σ → β`. -/
theorem sum_fiber_preimage {α β σ M : Type*} [Fintype α] [Fintype σ] [DecidableEq β]
    [AddCommMonoid M] (val : σ → β) (hval : Function.Injective val) (P : β → Prop)
    [DecidablePred P] (g : α → β) (himg : ∀ a, P (g a) → ∃ s : σ, val s = g a) (c : α → M) :
    (∑ s : σ with P (val s), ∑ a : α with g a = val s, c a) = ∑ a : α with P (g a), c a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun a ↦ P (g a)))
    (t := (Finset.univ.filter (fun s : σ ↦ P (val s))).image val) (g := g) fun a ha ↦
      let ⟨s, hs⟩ := himg a (Finset.mem_filter.mp ha).2
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hs.symm ▸ (Finset.mem_filter.mp ha).2⟩, hs⟩, Finset.sum_image fun _ _ _ _ h ↦ hval h]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h.symm ▸ (Finset.mem_filter.mp hs).2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Characterization of `R.filter p = T.map (.subtype _)` via subtype filtering. -/
theorem filter_eq_map_subtype_iff {E : Type} (p : E → Prop) [DecidablePred p] (R : Finset E)
    (T : Finset {e : E // p e}) [Fintype {e : E // p e}] [DecidableEq E] :
    R.filter p = T.map (.subtype _) ↔ Finset.univ.filter (fun x : {e : E // p e} ↦ x.1 ∈ R) = T :=
  ⟨fun h ↦ by ext x; simpa [x.2] using congrArg (fun s : Finset E ↦ x.1 ∈ s) h, fun h ↦ by
    subst h; ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩⟩

private lemma inter_eq_map_subtype_iff {E : Type} [DecidableEq E] (A R : Finset E)
    (T : Finset ↥A) :
    R ∩ A = T.map (.subtype _) ↔ Finset.univ.filter (fun x : ↥A ↦ x.1 ∈ R) = T := by
  rw [← Finset.filter_mem_eq_inter]
  exact filter_eq_map_subtype_iff (· ∈ A) R T

end SumFiberHelpers

section PsiPullback

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

private lemma sum_stellaFiber_rayClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) (P : Finset ↥S.1.1 → Prop) [DecidablePred P]
    (hP : ∀ T, P T → T.Nonempty) :
    (∑ T : {T : Finset ↥S.1.1 // T.Nonempty} with P T.1,
        ∑ R : NonemptyColored π with R.1.1 ∩ S.1.1 = T.1.map (.subtype _),
          (coloredFan π hfib).rayClass R) =
      ∑ R : NonemptyColored π with P (Finset.univ.filter fun x : ↥S.1.1 ↦ x.1 ∈ R.1.1),
        (coloredFan π hfib).rayClass R := by
  let g : NonemptyColored π → Finset ↥S.1.1 :=
    fun R ↦ Finset.univ.filter fun x : ↥S.1.1 ↦ x.1 ∈ R.1.1
  simp_rw [inter_eq_map_subtype_iff]
  exact sum_fiber_preimage Subtype.val Subtype.val_injective P g
    (fun R hR ↦ ⟨⟨g R, hP _ hR⟩, rfl⟩) (coloredFan π hfib).rayClass

/-- The geometric forgetful pullback homomorphism `F_S^* : A^*(Σ_st(S)) →ₐ[ℝ] A^*(Σ^π)`
(`lem:hS-pullback-psi`). -/
noncomputable def psiPullback (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) : (stellaFan ↥S.1.1).ChowRing →ₐ[ℝ] (coloredFan π hfib).ChowRing :=
  (stellaFan ↥S.1.1).liftChowHom
    (Sum.elim (fun a ↦ hClass π hfib (ColoredFinset.singleton π a.1))
      (fun T ↦ ∑ R : NonemptyColored π with R.1.1 ∩ S.1.1 = T.1.map (.subtype _),
        (coloredFan π hfib).rayClass R))
    (fun τ hτ ↦ by
      have hnot := hτ
      rw [mem_stellaFan_cones_iff] at hnot
      change ¬ ((∀ T₁ T₂ : {T : Finset ↥S.1.1 // T.Nonempty},
          Sum.inr T₁ ∈ τ → Sum.inr T₂ ∈ τ → T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1) ∧
        (∀ (a : ↥S.1.1) (T : {T : Finset ↥S.1.1 // T.Nonempty}),
          Sum.inl a ∈ τ → Sum.inr T ∈ τ → a ∉ T.1)) at hnot
      push Not at hnot
      by_cases h1 : ∃ T₁ T₂ : {T : Finset ↥S.1.1 // T.Nonempty},
          Sum.inr T₁ ∈ τ ∧ Sum.inr T₂ ∈ τ ∧ ¬ (T₁.1 ⊆ T₂.1 ∨ T₂.1 ⊆ T₁.1)
      · obtain ⟨T₁, T₂, hT₁, hT₂, hinc⟩ := h1
        refine prod_eq_zero_of_pair hT₁ hT₂ (fun h ↦ hinc (Or.inl (Sum.inr.inj h).le)) ?_
        simp only [Sum.elim_inr, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_eq_zero fun R₁ hR₁ ↦ Finset.sum_eq_zero fun R₂ hR₂ ↦ ?_
        have h1' := (Finset.mem_filter.mp hR₁).2
        have h2' := (Finset.mem_filter.mp hR₂).2
        exact rayClass_mul_eq_zero_of_incomp π hfib fun hcomp ↦ hinc <| hcomp.imp
          (fun h ↦ Finset.map_subset_map.mp (h1' ▸ h2' ▸ Finset.inter_subset_inter h le_rfl))
          (fun h ↦ Finset.map_subset_map.mp (h2' ▸ h1' ▸ Finset.inter_subset_inter h le_rfl))
      · push Not at h1
        obtain ⟨a, T, ha, hT, haT⟩ := hnot h1
        refine prod_eq_zero_of_pair ha hT Sum.inl_ne_inr ?_
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
        refine Finset.sum_eq_zero fun R hR ↦ ?_
        have hmem : a.1 ∈ T.1.map (.subtype _) := Finset.mem_map.mpr ⟨a, haT, rfl⟩
        rw [← (Finset.mem_filter.mp hR).2] at hmem
        exact hClass_singleton_mul_rayClass_eq_zero π hfib (Finset.mem_inter.mp hmem).1 rfl)
    (fun f hf ↦ by
      obtain ⟨w, rfl⟩ := mem_stellaFan_linForms_iff.mp hf
      rw [Fintype.sum_sum_type]
      simp only [stellaFanLinMap_inl, stellaFanLinMap_inr, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_smul]
      have hswap : (∑ T : {T : Finset ↥S.1.1 // T.Nonempty}, ∑ a ∈ T.1, w a •
              ∑ R : NonemptyColored π with R.1.1 ∩ S.1.1 = T.1.map (.subtype _),
                (coloredFan π hfib).rayClass R) =
          ∑ a : ↥S.1.1, w a • ∑ T : {T : Finset ↥S.1.1 // T.Nonempty} with a ∈ T.1,
              ∑ R : NonemptyColored π with R.1.1 ∩ S.1.1 = T.1.map (.subtype _),
                (coloredFan π hfib).rayClass R := by
        simp_rw [Finset.smul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [sum_stellaFiber_rayClass π hfib S (fun T ↦ a ∈ T) (fun _ h ↦ ⟨a, h⟩),
        show ∑ R : NonemptyColored π with a ∈ Finset.univ.filter (fun x : ↥S.1.1 ↦ x.1 ∈ R.1.1),
            (coloredFan π hfib).rayClass R =
          hClass π hfib (ColoredFinset.singleton π a.1) from by
          rw [hClass_singleton_eq_sum]
          exact Finset.sum_congr (by ext R; simp) fun _ _ ↦ rfl,
        neg_smul, neg_add_cancel])

@[simp] theorem psiPullback_stellaDivisor (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) (T : {T : Finset ↥S.1.1 // T.Nonempty}) :
    psiPullback π hfib S (stellaDivisor T) =
      ∑ R : NonemptyColored π with R.1.1 ∩ S.1.1 = T.1.map (.subtype _),
        (coloredFan π hfib).rayClass R :=
  (stellaFan ↥S.1.1).liftChowHom_rayClass _ _ _ (Sum.inr T)

@[simp] theorem psiPullback_stellaCoordDivisor (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (S : NonemptyColored π) (a : ↥S.1.1) :
    psiPullback π hfib S (stellaCoordDivisor a) =
      hClass π hfib (ColoredFinset.singleton π a.1) :=
  (stellaFan ↥S.1.1).liftChowHom_rayClass _ _ _ (Sum.inl a)

/-- **Lemma 6.2 (`lem:hS-pullback-psi`)**: `F_S^*(ψ_y) = h_S` in `A^1(Σ^π)`. -/
theorem psiPullback_psiY (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) : psiPullback π hfib S (psiY ↥S.1.1) = hClass π hfib S.1 := by
  change psiPullback π hfib S (∑ T : {T : Finset ↥S.1.1 // T.Nonempty}, stellaDivisor T) = _
  rw [map_sum]
  simp only [psiPullback_stellaDivisor]
  rw [← Finset.filter_true_of_mem (s := Finset.univ)
      (p := fun T : {T : Finset ↥S.1.1 // T.Nonempty} ↦ T.1.Nonempty) fun T _ ↦ T.2,
    sum_stellaFiber_rayClass π hfib S Finset.Nonempty (fun _ h ↦ h), hClass_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩,
    fun ⟨e, he⟩ ↦ ⟨⟨e, (Finset.mem_inter.mp he).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp he).1⟩⟩⟩

/-- Compatibility of `psiPullback` with `stellaForgetPullErase`: `F_S^* ∘ f^* = F_{S \ {a}}^*`. -/
theorem psiPullback_comp_stellaForgetPullErase (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) (a : ↥S.1.1) (hne : (S.1.1.erase a.1).Nonempty)
    (z : (stellaFan ↥(S.1.1.erase a.1)).ChowRing) :
    psiPullback π hfib S (stellaForgetPullErase S.1.1 a z) =
      psiPullback π hfib
        ⟨⟨S.1.1.erase a.1, S.1.isColored.subset (Finset.erase_subset _ _)⟩, hne⟩ z := by
  let S' : NonemptyColored π :=
    ⟨⟨S.1.1.erase a.1, S.1.isColored.subset (Finset.erase_subset _ _)⟩, hne⟩
  change ((psiPullback π hfib S).comp (stellaForgetPullErase S.1.1 a)) z =
    psiPullback π hfib S' z
  refine AlgHom.congr_fun ((stellaFan ↥(S.1.1.erase a.1)).chowRing_algHom_ext fun v ↦ ?_) z
  cases v with
  | inl x =>
    change psiPullback π hfib S (stellaForgetPullErase S.1.1 a (stellaCoordDivisor x)) =
      psiPullback π hfib S' (stellaCoordDivisor x)
    rw [stellaForgetPullErase_stellaCoordDivisor, psiPullback_stellaCoordDivisor,
      psiPullback_stellaCoordDivisor]
  | inr T =>
    change psiPullback π hfib S (stellaForgetPull a
      ((stellaFanIso (subtypeEraseEquiv S.1.1 a)).chowEquiv (stellaDivisor T))) =
      psiPullback π hfib S' (stellaDivisor T)
    rw [stellaFanIso_chowEquiv_stellaDivisor, stellaForgetPull_stellaDivisor, map_add,
      psiPullback_stellaDivisor, psiPullback_stellaDivisor, psiPullback_stellaDivisor]
    let Tmap : Finset E := T.1.map (.subtype _)
    have ha_not : a.1 ∉ Tmap := fun hm ↦
      let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; (Finset.mem_erase.mp x.2).1 hx
    have hins : ∀ R : NonemptyColored π, R.1.1 ∩ S.1.1 = R.1.1 ∩ insert a.1 S'.1.1 :=
      fun R ↦ congrArg (R.1.1 ∩ ·) (Finset.insert_erase a.2).symm
    rw [show (liftStellaSubset a ⟨T.1.map (subtypeEraseEquiv S.1.1 a).toEmbedding,
          T.2.map⟩).1.map (.subtype _) = Tmap from by
        change ((T.1.map (subtypeEraseEquiv S.1.1 a).toEmbedding).map (.subtype _)).map
          (.subtype _) = _
        rw [Finset.map_map, Finset.map_map]; congr 1,
      show (insertStellaSubset a ⟨T.1.map (subtypeEraseEquiv S.1.1 a).toEmbedding,
          T.2.map⟩).1.map (.subtype _) = insert a.1 Tmap from by
        change (insert a ((T.1.map (subtypeEraseEquiv S.1.1 a).toEmbedding).map (.subtype _))).map
          (.subtype _) = _
        rw [Finset.map_insert, Finset.map_map, Finset.map_map]; congr 2,
      add_comm, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun R : NonemptyColored π ↦ R.1.1 ∩ S'.1.1 = Tmap)
        (fun R ↦ a.1 ∈ R.1.1)]
    congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext R <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · refine ⟨fun h ↦ ?_, fun ⟨h, haR⟩ ↦ by rw [hins R, Finset.inter_insert_of_mem haR, h]⟩
      have haR : a.1 ∈ R.1.1 := (Finset.mem_inter.mp (h ▸ Finset.mem_insert_self a.1 Tmap)).1
      have ha_not' : a.1 ∉ R.1.1 ∩ S'.1.1 := fun hm ↦
        (Finset.mem_erase.mp (Finset.mem_inter.mp hm).2).1 rfl
      have h' := congrArg (·.erase a.1) h
      rw [hins R, Finset.inter_insert_of_mem haR, Finset.erase_insert ha_not',
        Finset.erase_insert ha_not] at h'
      exact ⟨h', haR⟩
    · refine ⟨fun h ↦ ?_, fun ⟨h, haR⟩ ↦ by rw [hins R, Finset.inter_insert_of_notMem haR, h]⟩
      have haR : a.1 ∉ R.1.1 := fun hm ↦ ha_not (h ▸ Finset.mem_inter.mpr ⟨hm, a.2⟩)
      exact ⟨by rw [← h, hins R, Finset.inter_insert_of_notMem haR], haR⟩

/-- **Remark 6.3**: any forget-invariant family `ψ` on `Σ_st` vanishing on `∅` pulls back
under `F_S^*` to `0`. -/
theorem psiPullback_zero_of_forget_invariant (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) (ψ : ∀ A : Finset ↥S.1.1, (stellaFan ↥A).ChowRing) (h0 : ψ ∅ = 0)
    (hinv : ∀ (A : Finset ↥S.1.1) (a : ↥A), stellaForgetPullErase A a (ψ (A.erase a.1)) = ψ A) :
    psiPullback π hfib S
      ((stellaFanIso (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)).chowEquiv
        (ψ Finset.univ)) = 0 := by
  rw [eq_zero_of_stellaForgetPullErase_invariant ψ h0 hinv Finset.univ, map_zero, map_zero]

/-- **Remark 6.3**: for a singleton `S = {e}`, `F_{\{e\}}^*(-E_e) = -h_{\{e\}}`. -/
theorem psiPullback_neg_stellaCoordDivisor_singleton (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (e : E) :
    psiPullback π hfib (NonemptyColored.singleton π e)
      (-stellaCoordDivisor
        (⟨e, Finset.mem_singleton_self e⟩ : ↥(NonemptyColored.singleton π e).1.1)) =
      -hClass π hfib (ColoredFinset.singleton π e) := by
  rw [map_neg, psiPullback_stellaCoordDivisor]

end PsiPullback

end Papers.arxiv_2311_09314
