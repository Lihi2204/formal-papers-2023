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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Basic

/-!
# Chow Ring Presentation, Alternative Generators, and Fiber-Size `1` Erratum

Formalizes the Chow ring presentation (`prop:Chowring`, `eq:quadratic`, `eq:linear`), the
alternative divisor generators `h_S` and `f_S` (`eq:hS`, `eq:fS`), Möbius inversion
(`lem:hStoxS`), Remark 2.5, and the Section 2 fiber-size `1` counterexamples for
Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and Rational Curves with Cyclic Action*
(`arXiv:2311.09314`, compiled source `CDEHLV2.tex`).

## Main declarations

- `incompIdeal`, `linRelIdeal`, `coloredFan_srIdeal_eq`, `coloredFan_linIdeal_eq`,
  `coloredFan_chowIdeal_eq`, `IntegralChowRing`, `integralToRealChow` (`prop:Chowring`).
- `hOfX`, `fOfX`, `hOfX_eq_sum_fOfX`, `fOfX_eq_sum_hOfX`, `x_eq_sum_fOfX`,
  `basis_change_x_to_h`, `hCoordEquiv` (`lem:hStoxS`).
- `xClass`, `hClass`, `fClass`, `xClass_eq_sum_hClass`, `xClass_eq_sum_hClass_fails_at_bot`.
- `subsingleton_fiberQuot_id`, `nonunique_degree_on_fiber_size_one`.

## Formalization Notes

Section 2 of `CDEHLV2.tex` (`arXiv:2311.09314`) assumes only surjectivity `π : E → [n]`, omitting
`2 ≤ |E_i|` for every color `i`. When `|E_i| = 1`, `FiberQuot π i` is trivial
(`subsingleton_fiberQuot_id`) and for `id : Fin 2 → Fin 2` the degree-2 Chow piece admits two
distinct linear functionals sending every maximal chain monomial to `1`
(`nonunique_degree_on_fiber_size_one`). We make `∀ i, 2 ≤ (fiber π i).card` explicit throughout.
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

/-! ### 1. Chow Ring Presentation (`prop:Chowring`) -/

section ChowPresentation

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- The quadratic incomparability ideal `I = ⟨x_S x_{S'} | S, S' incomparable⟩` (`eq:quadratic`). -/
noncomputable def incompIdeal (R : Type*) [CommRing R] (π : E → ι) :
    Ideal (MvPolynomial (NonemptyColored π) R) :=
  Ideal.span {p | ∃ S T : NonemptyColored π, ¬ (S ≤ T ∨ T ≤ S) ∧
    p = MvPolynomial.X S * MvPolynomial.X T}

/-- The fiberwise linear-relation ideal `J = ⟨∑_{S ∋ e} x_S - ∑_{S ∋ e'} x_S | π e = π e'⟩`
(`eq:linear`). -/
noncomputable def linRelIdeal (R : Type*) [CommRing R] (π : E → ι) :
    Ideal (MvPolynomial (NonemptyColored π) R) :=
  Ideal.span {p | ∃ e e' : E, π e = π e' ∧
    p = (∑ S : NonemptyColored π with e ∈ S.1.1, MvPolynomial.X S) -
        (∑ S : NonemptyColored π with e' ∈ S.1.1, MvPolynomial.X S)}

theorem coloredFan_srIdeal_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).srIdeal = incompIdeal ℝ π := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_; rintro p ⟨τ, hτ, rfl⟩
    rw [mem_coloredFan_cones_iff, isColoredChain_iff] at hτ; push Not at hτ
    obtain ⟨S, hSτ, T, hTτ, hST, hTS⟩ := hτ
    have hT_er : T ∈ τ.erase S := Finset.mem_erase.mpr ⟨fun h ↦ hST h.symm.le, hTτ⟩
    have hprod : ∏ U ∈ τ, (MvPolynomial.X U : MvPolynomial (NonemptyColored π) ℝ) =
        (MvPolynomial.X S * MvPolynomial.X T) * ∏ U ∈ (τ.erase S).erase T, MvPolynomial.X U := by
      rw [← Finset.mul_prod_erase τ _ hSτ, ← Finset.mul_prod_erase (τ.erase S) _ hT_er, mul_assoc]
    rw [SetLike.mem_coe, hprod]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨S, T, fun h ↦ h.elim hST hTS, rfl⟩)
  · rw [incompIdeal, Ideal.span_le]; rintro p ⟨S, T, hinc, rfl⟩
    have hnot : ({S, T} : Finset (NonemptyColored π)) ∉ (coloredFan π hfib).cones := fun hc ↦
      hinc ((mem_coloredFan_cones_iff π hfib).mp hc S (by simp) T (by simp))
    rw [SetLike.mem_coe, ← Finset.prod_pair (fun h ↦ hinc (Or.inl h.le))]
    exact Ideal.subset_span ⟨{S, T}, hnot, rfl⟩

theorem coloredFan_linIdeal_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).linIdeal = linRelIdeal ℝ π := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_; rintro p ⟨f, hf, rfl⟩
    obtain ⟨w, hw, hf_eq⟩ := (mem_coloredFan_linForms_iff π hfib f).mp hf
    have hrew : linFormPoly f = ∑ i : ι, ∑ e ∈ fiber π i,
        MvPolynomial.C (w e) * ∑ S : NonemptyColored π with e ∈ S.1.1, MvPolynomial.X S := by
      rw [linFormPoly_def]
      calc ∑ S : NonemptyColored π, MvPolynomial.C (f S) * MvPolynomial.X S
          = ∑ S : NonemptyColored π, ∑ e ∈ S.1.1, MvPolynomial.C (w e) * MvPolynomial.X S :=
            Finset.sum_congr rfl fun S _ ↦ by rw [hf_eq S, map_sum, Finset.sum_mul]
        _ = ∑ e : E, MvPolynomial.C (w e) *
              ∑ S : NonemptyColored π with e ∈ S.1.1, MvPolynomial.X S := by
            simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun S _ ↦ by
              rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
        _ = _ := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _)]; rfl
    rw [SetLike.mem_coe, hrew]; refine Ideal.sum_mem _ fun i _ ↦ ?_
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by have := hfib i; omega : 0 < (fiber π i).card)
    have h0 : ∑ e ∈ fiber π i,
        MvPolynomial.C (w e) * ∑ S : NonemptyColored π with e₀ ∈ S.1.1, MvPolynomial.X S = 0 := by
      rw [← Finset.sum_mul, ← map_sum, hw i, map_zero, zero_mul]
    rw [← sub_zero (∑ e ∈ fiber π i, _), ← h0, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun e he ↦ ?_; rw [← mul_sub]
    exact Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨e, e₀, (mem_fiber.mp he).trans (mem_fiber.mp he₀).symm, rfl⟩)
  · rw [linRelIdeal, Ideal.span_le]; rintro p ⟨e, e', hπ, rfl⟩
    let w : E → ℝ := Pi.single e 1 - Pi.single e' 1
    have hsum_s : ∀ (s : Finset E) (a : E),
        ∑ x ∈ s, Pi.single (M := fun _ ↦ ℝ) a 1 x = if a ∈ s then 1 else 0 := fun _ _ ↦ by
      simp [Pi.single_apply]
    have hw : ∀ i : ι, ∑ x ∈ fiber π i, w x = 0 := fun i ↦ by
      simp only [w, Pi.sub_apply, Finset.sum_sub_distrib, hsum_s, mem_fiber, hπ, sub_self]
    let f : NonemptyColored π → ℝ := fun S ↦ ∑ x ∈ S.1.1, w x
    have hpoly : (∑ S : NonemptyColored π with e ∈ S.1.1, MvPolynomial.X S) -
        (∑ S : NonemptyColored π with e' ∈ S.1.1, MvPolynomial.X S) = linFormPoly f := by
      rw [linFormPoly_def]
      have hfS : ∀ S : NonemptyColored π,
          f S = (if e ∈ S.1.1 then (1 : ℝ) else 0) - (if e' ∈ S.1.1 then 1 else 0) := fun S ↦ by
        simp only [f, w, Pi.sub_apply, Finset.sum_sub_distrib, hsum_s]
      simp_rw [hfS, map_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;>
      · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [SetLike.mem_coe, hpoly]
    exact Ideal.subset_span ⟨f, (mem_coloredFan_linForms_iff π hfib f).mpr ⟨w, hw, fun _ ↦ rfl⟩,
      rfl⟩

/-- Presentation of the Chow ideal of `coloredFan π hfib` (`prop:Chowring`). -/
theorem coloredFan_chowIdeal_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).chowIdeal = incompIdeal ℝ π ⊔ linRelIdeal ℝ π :=
  congrArg₂ (· ⊔ ·) (coloredFan_srIdeal_eq π hfib) (coloredFan_linIdeal_eq π hfib)

/-- The integral Chow ring `A^*(Σ^π)_ℤ = ℤ[x_S | S ∈ R_π^×] / (I + J)` (`prop:Chowring`). -/
abbrev IntegralChowRing (π : E → ι) :=
  MvPolynomial (NonemptyColored π) ℤ ⧸ (incompIdeal ℤ π ⊔ linRelIdeal ℤ π)

/-- Canonical ring homomorphism `A^*(Σ^π)_ℤ → A^*(Σ^π)_ℝ` (`prop:Chowring`). -/
noncomputable def integralToRealChow (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    IntegralChowRing π →+* (coloredFan π hfib).ChowRing :=
  Ideal.Quotient.lift (incompIdeal ℤ π ⊔ linRelIdeal ℤ π)
    ((Ideal.Quotient.mk (coloredFan π hfib).chowIdeal).comp
      (MvPolynomial.map (Int.castRingHom ℝ))) fun p hp ↦ by
    let φ := (Ideal.Quotient.mk (coloredFan π hfib).chowIdeal).comp
      (MvPolynomial.map (Int.castRingHom ℝ))
    change p ∈ RingHom.ker φ
    refine (sup_le ?_ ?_ : incompIdeal ℤ π ⊔ linRelIdeal ℤ π ≤ RingHom.ker φ) hp
    · rw [incompIdeal, Ideal.span_le]; rintro _ ⟨S, T, hinc, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        coloredFan_chowIdeal_eq, map_mul, MvPolynomial.map_X, MvPolynomial.map_X]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨S, T, hinc, rfl⟩)
    · rw [linRelIdeal, Ideal.span_le]; rintro _ ⟨e, e', hπ, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        coloredFan_chowIdeal_eq, map_sub, map_sum, map_sum]
      simp_rw [MvPolynomial.map_X]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨e, e', hπ, rfl⟩)

@[simp] theorem integralToRealChow_mk_X (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) :
    integralToRealChow π hfib (Ideal.Quotient.mk _ (MvPolynomial.X S)) =
      (coloredFan π hfib).rayClass S := by
  rw [SimplicialFan.rayClass_def]; simp [integralToRealChow]

end ChowPresentation

/-! ### 2. Alternative Generators `h_S`, `f_S`, Möbius Inversion (`lem:hStoxS`), and Remark 2.5 -/

section AlternativeGenerators

variable {E ι : Type*} [Fintype E] [DecidableEq E]

private lemma sum_filter_smul_filter {α M : Type*} [Fintype α] [AddCommGroup M]
    (P : α → Prop) [DecidablePred P] (Q : α → α → Prop) [DecidableRel Q]
    (c : α → α → ℤ) (g : α → M) :
    (∑ a with P a, ∑ b with Q a b, c a b • g b) =
      ∑ b, (∑ a with P a ∧ Q a b, c a b) • g b := by
  simp only [Finset.sum_filter, Finset.sum_smul, ite_smul, zero_smul]
  trans ∑ a, ∑ b, if P a ∧ Q a b then c a b • g b else 0
  · exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : P a <;> simp [ha]
  · rw [Finset.sum_comm]

private lemma sum_interval_neg_one_pow {π : E → ι} {U V : NonemptyColored π} (hUV : U ≤ V) :
    ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1 ∧ T.1.1 ⊆ V.1.1,
      (-1 : ℤ) ^ (T.1.1.card + U.1.1.card) = if U = V then 1 else 0 := by
  have hbij : ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1 ∧ T.1.1 ⊆ V.1.1,
        (-1 : ℤ) ^ (T.1.1.card + U.1.1.card) =
      ∑ D ∈ (V.1.1 \ U.1.1).powerset, (-1 : ℤ) ^ D.card := by
    symm
    refine Finset.sum_bij (fun D hD ↦ (⟨⟨U.1.1 ∪ D, V.1.isColored.subset
      (Finset.union_subset hUV ((Finset.mem_powerset.mp hD).trans Finset.sdiff_subset))⟩,
      U.2.mono Finset.subset_union_left⟩ : NonemptyColored π)) ?_ ?_ ?_ ?_
    · intro D hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
        Finset.union_subset hUV ((Finset.mem_powerset.mp hD).trans Finset.sdiff_subset)⟩
    · intro D₁ hD₁ D₂ hD₂ hEq
      have hu : U.1.1 ∪ D₁ = U.1.1 ∪ D₂ := congrArg (fun S : NonemptyColored π ↦ S.1.1) hEq
      rw [← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right
          (Finset.mem_powerset.mp hD₁)),
        ← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right
          (Finset.mem_powerset.mp hD₂)), hu]
    · intro T hT; obtain ⟨_, hUT, hTV⟩ := Finset.mem_filter.mp hT
      exact ⟨T.1.1 \ U.1.1,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTV Finset.Subset.rfl),
        Subtype.ext (ColoredFinset.ext (Finset.union_sdiff_of_subset hUT))⟩
    · intro D hD
      change (-1 : ℤ) ^ D.card = (-1 : ℤ) ^ ((U.1.1 ∪ D).card + U.1.1.card)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right
          (Finset.mem_powerset.mp hD)),
        show U.1.1.card + D.card + U.1.1.card = D.card + 2 * U.1.1.card by omega, pow_add, pow_mul]
      norm_num
  rw [hbij, Finset.sum_powerset_neg_one_pow_card_of_ring]
  by_cases hEq : U = V
  · subst hEq; simp
  · have hne : V.1.1 \ U.1.1 ≠ ∅ := fun h ↦ hEq (Subtype.ext (ColoredFinset.ext
      (Finset.Subset.antisymm hUV (Finset.sdiff_eq_empty_iff_subset.mp h))))
    simp [hEq, hne]

section GeneralGroup

variable {M : Type*} [AddCommGroup M]

/-- The linear combinations `h_S = ∑_{S' ∩ S ≠ ∅} x_{S'}` in any abelian group `M` (`eq:hS`). -/
noncomputable def hOfX {π : E → ι} (x : NonemptyColored π → M) (S : ColoredFinset π) : M :=
  ∑ S' : NonemptyColored π with (S'.1.1 ∩ S.1).Nonempty, x S'

/-- The auxiliary linear combinations `f_T = ∑_{Z ≥ T} x_Z` in any abelian group `M` (`eq:fS`). -/
noncomputable def fOfX {π : E → ι} (x : NonemptyColored π → M) (T : NonemptyColored π) : M :=
  ∑ Z : NonemptyColored π with T.1.1 ⊆ Z.1.1, x Z

@[simp] theorem hOfX_bot {π : E → ι} (x : NonemptyColored π → M) : hOfX x ⊥ = 0 := by simp [hOfX]

/-- Inclusion-exclusion formula `h_S = ∑_{∅ ≠ T ⊆ S} (-1)^{|T|+1} f_T` (`eq:fStohS`). -/
theorem hOfX_eq_sum_fOfX {π : E → ι} (x : NonemptyColored π → M) (S : ColoredFinset π) :
    hOfX x S =
      ∑ T : NonemptyColored π with T.1.1 ⊆ S.1,
        ((-1 : ℤ) ^ (T.1.1.card + 1)) • fOfX x T := by
  simp only [fOfX, Finset.smul_sum]
  rw [sum_filter_smul_filter (fun T : NonemptyColored π ↦ T.1.1 ⊆ S.1)
    (fun T Z ↦ T.1.1 ⊆ Z.1.1) (fun T _ ↦ (-1 : ℤ) ^ (T.1.1.card + 1)) x, hOfX, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  let I : Finset E := Z.1.1 ∩ S.1
  have hinner : ∑ T : NonemptyColored π with T.1.1 ⊆ S.1 ∧ T.1.1 ⊆ Z.1.1,
        (-1 : ℤ) ^ (T.1.1.card + 1) =
      ∑ A ∈ I.powerset.erase ∅, (-1 : ℤ) ^ (A.card + 1) := by
    symm
    refine Finset.sum_bij (fun A hA ↦ (⟨⟨A, S.isColored.subset
      ((Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2).trans Finset.inter_subset_right)⟩,
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1⟩ : NonemptyColored π)) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · intro A hA; have h1 := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans Finset.inter_subset_right,
        h1.trans Finset.inter_subset_left⟩
    · intro _ _ _ _ hEq; exact congrArg (fun T : NonemptyColored π ↦ T.1.1) hEq
    · intro T hT; obtain ⟨_, hTS, hTZ⟩ := Finset.mem_filter.mp hT
      exact ⟨T.1.1, Finset.mem_erase.mpr ⟨T.2.ne_empty,
        Finset.mem_powerset.mpr (Finset.subset_inter hTZ hTS)⟩, rfl⟩
  rw [hinner]; change (if I.Nonempty then x Z else 0) = _
  by_cases hI : I.Nonempty
  · have hsum0 := Finset.sum_powerset_neg_one_pow_card_of_ring (R := ℤ) I
    simp only [hI.ne_empty, ite_false] at hsum0
    have hsplit : ∑ A ∈ I.powerset.erase ∅, (-1 : ℤ) ^ A.card = -1 := by
      have := Finset.add_sum_erase I.powerset (fun A ↦ (-1 : ℤ) ^ A.card)
        (Finset.empty_mem_powerset I)
      simp only [Finset.card_empty, pow_zero] at this; linarith
    have hneg : ∑ A ∈ I.powerset.erase ∅, (-1 : ℤ) ^ (A.card + 1) = 1 := by
      simp_rw [pow_succ, mul_neg_one]; rw [Finset.sum_neg_distrib, hsplit]; ring
    simp only [hneg, one_zsmul, hI, ite_true]
  · have her : I.powerset.erase ∅ = ∅ := by simp [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp only [her, Finset.sum_empty, zero_zsmul, hI, ite_false]

/-- Möbius inversion formula `f_S = ∑_{∅ ≠ T ⊆ S} (-1)^{|T|+1} h_T` (`eq:hStofS`). -/
theorem fOfX_eq_sum_hOfX {π : E → ι} (x : NonemptyColored π → M) (S : NonemptyColored π) :
    fOfX x S =
      ∑ T : NonemptyColored π with T.1.1 ⊆ S.1.1,
        ((-1 : ℤ) ^ (T.1.1.card + 1)) • hOfX x T.1 := by
  have h1 : ∑ T : NonemptyColored π with T.1.1 ⊆ S.1.1,
        ((-1 : ℤ) ^ (T.1.1.card + 1)) • hOfX x T.1 =
      ∑ T : NonemptyColored π with T.1.1 ⊆ S.1.1,
        ∑ U : NonemptyColored π with U.1.1 ⊆ T.1.1,
          ((-1 : ℤ) ^ (T.1.1.card + U.1.1.card)) • fOfX x U := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [hOfX_eq_sum_fOfX x T.1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [smul_smul, ← pow_add, show T.1.1.card + 1 + (U.1.1.card + 1) =
      T.1.1.card + U.1.1.card + 2 by omega, pow_add]
    norm_num
  rw [h1, sum_filter_smul_filter (fun T : NonemptyColored π ↦ T.1.1 ⊆ S.1.1)
    (fun T U ↦ U.1.1 ⊆ T.1.1) (fun T U ↦ (-1 : ℤ) ^ (T.1.1.card + U.1.1.card)) (fOfX x)]
  rw [Finset.sum_eq_single S]
  · have := sum_interval_neg_one_pow (le_refl S)
    rw [show (∑ T : NonemptyColored π with T.1.1 ⊆ S.1.1 ∧ S.1.1 ⊆ T.1.1,
        (-1 : ℤ) ^ (T.1.1.card + S.1.1.card)) = 1 by
      simpa [and_comm] using this, one_zsmul]
  · intro U _ hUS
    by_cases hle : U ≤ S
    · have := sum_interval_neg_one_pow hle
      rw [show (∑ T : NonemptyColored π with T.1.1 ⊆ S.1.1 ∧ U.1.1 ⊆ T.1.1,
          (-1 : ℤ) ^ (T.1.1.card + U.1.1.card)) = 0 by
        simpa [and_comm, hUS] using this, zero_zsmul]
    · have hempty : Finset.univ.filter (fun T : NonemptyColored π ↦
          T.1.1 ⊆ S.1.1 ∧ U.1.1 ⊆ T.1.1) = ∅ := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        exact fun hTS hUT ↦ hle (hUT.trans hTS)
      rw [hempty, Finset.sum_empty, zero_zsmul]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- Möbius inversion formula `x_S = ∑_{T ≥ S} (-1)^{|T|+|S|} f_T` (`eq:fStoxS`). -/
theorem x_eq_sum_fOfX {π : E → ι} (x : NonemptyColored π → M) (S : NonemptyColored π) :
    x S =
      ∑ T : NonemptyColored π with S.1.1 ⊆ T.1.1,
        ((-1 : ℤ) ^ (T.1.1.card + S.1.1.card)) • fOfX x T := by
  simp only [fOfX, Finset.smul_sum]
  rw [sum_filter_smul_filter (fun T : NonemptyColored π ↦ S.1.1 ⊆ T.1.1)
    (fun T Z ↦ T.1.1 ⊆ Z.1.1) (fun T _ ↦ (-1 : ℤ) ^ (T.1.1.card + S.1.1.card)) x,
    Finset.sum_eq_single S]
  · rw [sum_interval_neg_one_pow (le_refl S)]; simp
  · intro Z _ hZS
    by_cases hle : S ≤ Z
    · rw [sum_interval_neg_one_pow hle]; simp [Ne.symm hZS]
    · have hempty : Finset.univ.filter (fun T : NonemptyColored π ↦
          S.1.1 ⊆ T.1.1 ∧ T.1.1 ⊆ Z.1.1) = ∅ := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        exact fun hST hTZ ↦ hle (hST.trans hTZ)
      rw [hempty, Finset.sum_empty, zero_zsmul]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- General `AddCommGroup` change-of-basis identity expressing `x_S` in terms of `h_U`
(`lem:hStoxS`). -/
theorem basis_change_x_to_h {π : E → ι} (x : NonemptyColored π → M) (S : NonemptyColored π) :
    x S =
      ∑ T : NonemptyColored π with S.1.1 ⊆ T.1.1,
        ∑ U : NonemptyColored π with U.1.1 ⊆ T.1.1,
          ((-1 : ℤ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) • hOfX x U.1 := by
  rw [x_eq_sum_fOfX x S]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [fOfX_eq_sum_hOfX x T, Finset.smul_sum]; refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [smul_smul, ← pow_add, show T.1.1.card + S.1.1.card + (U.1.1.card + 1) =
    T.1.1.card + S.1.1.card + U.1.1.card + 1 by omega]

end GeneralGroup

/-- The `ℝ`-linear change-of-coordinates equivalence converting `x_S`-coefficients `c` to
`h_U`-coefficients `a` so that `∑ S, c S • x_S = ∑ U, a U • h_U`. -/
noncomputable def hCoordEquiv (π : E → ι) :
    (NonemptyColored π → ℝ) ≃ₗ[ℝ] (NonemptyColored π → ℝ) where
  toFun c U :=
    ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
      ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
        ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) * c S
  invFun a S := ∑ U : NonemptyColored π with (S.1.1 ∩ U.1.1).Nonempty, a U
  map_add' _ _ := by ext U; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    ext U; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv c := by
    let toX : (NonemptyColored π → ℝ) →ₗ[ℝ] (NonemptyColored π → ℝ) :=
      { toFun := fun a S ↦ ∑ U : NonemptyColored π with (S.1.1 ∩ U.1.1).Nonempty, a U
        map_add' := fun _ _ ↦ by ext S; simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext S; simp [Finset.mul_sum] }
    have hleft : Function.LeftInverse (fun c U ↦
        ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
          ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
            ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) * c S) toX := fun a ↦ by
      funext U; conv_rhs => rw [basis_change_x_to_h (π := π) (M := ℝ) a U]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
      have hcomm : hOfX a S.1 = toX a S :=
        Finset.sum_congr (by ext X; simp [Finset.inter_comm]) fun _ _ ↦ rfl
      rw [hcomm, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]; push_cast; congr 2; omega
    obtain ⟨a, rfl⟩ := (LinearMap.injective_iff_surjective.mp hleft.injective) c
    exact congrArg toX (hleft a)
  right_inv a := by
    funext U; conv_rhs => rw [basis_change_x_to_h (π := π) (M := ℝ) a U]
    refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    have hcomm : hOfX a S.1 = ∑ U' : NonemptyColored π with (S.1.1 ∩ U'.1.1).Nonempty, a U' :=
      Finset.sum_congr (by ext X; simp [Finset.inter_comm]) fun _ _ ↦ rfl
    rw [hcomm, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]; push_cast; congr 2; omega

theorem hCoordEquiv_apply (π : E → ι) (c : NonemptyColored π → ℝ) (U : NonemptyColored π) :
    hCoordEquiv π c U =
      ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
        ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
          ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) * c S := rfl

theorem hCoordEquiv_symm_apply (π : E → ι) (a : NonemptyColored π → ℝ) (S : NonemptyColored π) :
    (hCoordEquiv π).symm a S =
      ∑ U : NonemptyColored π with (S.1.1 ∩ U.1.1).Nonempty, a U := rfl

theorem sum_smul_hOfX_eq_sum_hCoordEquiv_symm {M : Type*} [AddCommGroup M] [Module ℝ M]
    {π : E → ι} (x : NonemptyColored π → M) (a : NonemptyColored π → ℝ) :
    ∑ U : NonemptyColored π, a U • hOfX x U.1 =
      ∑ S : NonemptyColored π, (hCoordEquiv π).symm a S • x S := by
  simp only [hOfX, hCoordEquiv_symm_apply, Finset.smul_sum, Finset.sum_smul, Finset.sum_filter,
    smul_ite, smul_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]

theorem sum_smul_eq_sum_hCoordEquiv_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {π : E → ι} (x : NonemptyColored π → M) (c : NonemptyColored π → ℝ) :
    ∑ S : NonemptyColored π, c S • x S =
      ∑ U : NonemptyColored π, hCoordEquiv π c U • hOfX x U.1 := by
  rw [sum_smul_hOfX_eq_sum_hCoordEquiv_symm x (hCoordEquiv π c)]; simp

end AlternativeGenerators

section ChowGenerators

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- The divisor generator `x_S ∈ A^1(Σ^π)` extended by `x_⊥ = 0` (Remark 2.5). -/
noncomputable def xClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) : (coloredFan π hfib).ChowRing :=
  if h : S.1.Nonempty then (coloredFan π hfib).rayClass ⟨S, h⟩ else 0

@[simp] theorem xClass_bot (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    xClass π hfib ⊥ = 0 := by simp [xClass]

@[simp] theorem xClass_of_nonempty (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) : xClass π hfib S.1 = (coloredFan π hfib).rayClass S := by
  simp [xClass, S.2]

theorem xClass_mem_piece_one (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) : xClass π hfib S ∈ (coloredFan π hfib).piece 1 := by
  by_cases h : S.1.Nonempty
  · simp only [xClass, h, dite_true]; exact (coloredFan π hfib).rayClass_mem_one _
  · simp only [xClass, h, dite_false]; exact Submodule.zero_mem _

/-- The alternative divisor generator `h_S = ∑_{S' ∩ S ≠ ∅} x_{S'} ∈ A^1(Σ^π)` (`eq:hS`). -/
noncomputable def hClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) : (coloredFan π hfib).ChowRing :=
  hOfX (coloredFan π hfib).rayClass S

@[simp] theorem hClass_bot (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    hClass π hfib ⊥ = 0 := hOfX_bot _

theorem hClass_mem_piece_one (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) : hClass π hfib S ∈ (coloredFan π hfib).piece 1 :=
  Submodule.sum_mem _ fun S' _ ↦ (coloredFan π hfib).rayClass_mem_one S'

/-- The auxiliary divisor generator `f_T = ∑_{Z ≥ T} x_Z ∈ A^1(Σ^π)` (`eq:fS`). -/
noncomputable def fClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (T : NonemptyColored π) : (coloredFan π hfib).ChowRing :=
  fOfX (coloredFan π hfib).rayClass T

theorem fClass_mem_piece_one (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (T : NonemptyColored π) : fClass π hfib T ∈ (coloredFan π hfib).piece 1 :=
  Submodule.sum_mem _ fun Z _ ↦ (coloredFan π hfib).rayClass_mem_one Z

theorem hClass_eq_sum_fClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) :
    hClass π hfib S =
      ∑ T : NonemptyColored π with T.1.1 ⊆ S.1,
        ((-1 : ℝ) ^ (T.1.1.card + 1)) • fClass π hfib T := by
  rw [hClass, hOfX_eq_sum_fOfX]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

theorem fClass_eq_sum_hClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) :
    fClass π hfib S =
      ∑ T : NonemptyColored π with T.1.1 ⊆ S.1.1,
        ((-1 : ℝ) ^ (T.1.1.card + 1)) • hClass π hfib T.1 := by
  rw [fClass, fOfX_eq_sum_hOfX]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

theorem xClass_eq_sum_fClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) :
    (coloredFan π hfib).rayClass S =
      ∑ T : NonemptyColored π with S.1.1 ⊆ T.1.1,
        ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card)) • fClass π hfib T := by
  rw [x_eq_sum_fOfX (coloredFan π hfib).rayClass S]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

/-- Lemma 2.4 (`lem:hStoxS`): expression of `x_S` in terms of `h_U` in `A^*(Σ^π)`. -/
theorem xClass_eq_sum_hClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : NonemptyColored π) :
    (coloredFan π hfib).rayClass S =
      ∑ T : NonemptyColored π with S.1.1 ⊆ T.1.1,
        ∑ U : NonemptyColored π with U.1.1 ⊆ T.1.1,
          ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) • hClass π hfib U.1 := by
  rw [basis_change_x_to_h (coloredFan π hfib).rayClass S]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

theorem sum_smul_rayClass_eq_sum_hCoordEquiv_smul (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (c : NonemptyColored π → ℝ) :
    ∑ S : NonemptyColored π, c S • (coloredFan π hfib).rayClass S =
      ∑ U : NonemptyColored π, hCoordEquiv π c U • hClass π hfib U.1 :=
  sum_smul_eq_sum_hCoordEquiv_smul (coloredFan π hfib).rayClass c

theorem sum_smul_hClass_eq_sum_hCoordEquiv_symm_smul (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (a : NonemptyColored π → ℝ) :
    ∑ U : NonemptyColored π, a U • hClass π hfib U.1 =
      ∑ S : NonemptyColored π, (hCoordEquiv π).symm a S • (coloredFan π hfib).rayClass S :=
  sum_smul_hOfX_eq_sum_hCoordEquiv_symm (coloredFan π hfib).rayClass a

/-- Remark 2.5 counterexample: for `π : Bool → Unit`, the formula of `xClass_eq_sum_hClass` fails
at `S = ⊥` in `A^*(Σ^π)`. -/
theorem xClass_eq_sum_hClass_fails_at_bot :
    let π : Bool → Unit := fun _ ↦ ()
    let hfib : ∀ i : Unit, 2 ≤ (fiber π i).card := fun _ ↦ by
      have : fiber π () = Finset.univ := by ext b; simp [π]
      rw [this]; decide
    xClass π hfib ⊥ ≠
      ∑ T : NonemptyColored π,
        ∑ U : NonemptyColored π with U.1.1 ⊆ T.1.1,
          ((-1 : ℝ) ^ (T.1.1.card + (⊥ : ColoredFinset π).1.card + U.1.1.card + 1)) •
            hClass π hfib U.1 := by
  intro π hfib hEq
  have hc1 : ∀ T : NonemptyColored π, T.1.1.card = 1 := fun T ↦
    le_antisymm (by simpa using T.card_le) T.card_pos
  have hh : ∀ T : NonemptyColored π,
      hClass π hfib T.1 = (coloredFan π hfib).rayClass T := fun T ↦ by
    rw [hClass, hOfX, Finset.sum_eq_single T]
    · intro S hS hne
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hS).2; obtain ⟨haS, haT⟩ := Finset.mem_inter.mp ha
      obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp (hc1 S)
      obtain ⟨y, hyT⟩ := Finset.card_eq_one.mp (hc1 T)
      rw [hxS, Finset.mem_singleton] at haS; rw [hyT, Finset.mem_singleton] at haT
      exact absurd (Subtype.ext (ColoredFinset.ext (by rw [hxS, hyT, ← haS, ← haT]))) hne
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by simpa using T.2⟩) h
  have hrhs : ∑ T : NonemptyColored π, ∑ U : NonemptyColored π with U.1.1 ⊆ T.1.1,
        ((-1 : ℝ) ^ (T.1.1.card + (⊥ : ColoredFinset π).1.card + U.1.1.card + 1)) •
          hClass π hfib U.1 = -(∑ T : NonemptyColored π, (coloredFan π hfib).rayClass T) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.sum_eq_single T
      (fun U hU hne ↦ absurd (Subtype.ext (ColoredFinset.ext
        (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hU).2 (by rw [hc1 U, hc1 T])))) hne)
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T, Finset.Subset.rfl⟩) h),
      hc1 T, ColoredFinset.coe_bot, Finset.card_empty, hh T]; norm_num
  rw [xClass_bot, hrhs] at hEq
  have hmem : ∑ T : NonemptyColored π, (coloredFan π hfib).rayClass T ∈
      (coloredFan π hfib).piece (Fintype.card Unit) := by
    rw [Fintype.card_unit]
    exact Submodule.sum_mem _ fun T _ ↦ (coloredFan π hfib).rayClass_mem_one T
  have hdeg0 : coloredDeg π hfib ⟨_, hmem⟩ = 0 := by
    rw [show (⟨_, hmem⟩ : (coloredFan π hfib).piece (Fintype.card Unit)) = 0 from
      Subtype.ext (neg_eq_zero.mp hEq.symm), map_zero]
  have hsub : (⟨_, hmem⟩ : (coloredFan π hfib).piece (Fintype.card Unit)) =
      ∑ T : NonemptyColored π, ⟨(coloredFan π hfib).coneMonomial {T},
        (by simp : ({T} : Finset (NonemptyColored π)).card = Fintype.card Unit) ▸
          (coloredFan π hfib).coneMonomial_mem_piece {T}⟩ := by
    ext; symm; rw [← Submodule.subtype_apply, map_sum]
    exact Finset.sum_congr rfl fun T _ ↦ SimplicialFan.coneMonomial_singleton _ T
  have hdeg_pos : coloredDeg π hfib ⟨_, hmem⟩ = (Fintype.card (NonemptyColored π) : ℝ) := by
    rw [hsub, map_sum]
    calc ∑ T : NonemptyColored π, coloredDeg π hfib ⟨(coloredFan π hfib).coneMonomial {T}, _⟩
        = ∑ _T : NonemptyColored π, (1 : ℝ) := Finset.sum_congr rfl fun T _ ↦
          coloredDeg_coneMonomial π hfib (isColoredChain_singleton π T) (by simp)
      _ = _ := by simp
  exact (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨NonemptyColored.singleton π true⟩)).ne'
    (hdeg_pos.symm.trans hdeg0)

end ChowGenerators

/-! ### 3. Fiber-Size `1` Counterexamples (Erratum for Section 2) -/

section FiberSizeOneErratum

/-- For the surjective coloring `id : Fin 2 → Fin 2` (fiber size `1`), every fiber quotient
`FiberQuot id i` is trivial (`Subsingleton`), so no inner product on `∏ i, FiberQuot id i` can
satisfy `⟪ē_e, ē_e⟫ = 1`. -/
theorem subsingleton_fiberQuot_id (i : Fin 2) :
    Subsingleton (FiberQuot (id : Fin 2 → Fin 2) i) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Submodule.Quotient.induction_on with | _ u =>
  induction b using Submodule.Quotient.induction_on with | _ v =>
  rw [Submodule.Quotient.eq]
  have hi : i ∈ fiber (id : Fin 2 → Fin 2) i := mem_fiber.mpr rfl
  have hconst : u - v = (u ⟨i, hi⟩ - v ⟨i, hi⟩) • (fun _ : ↥(fiber id i) ↦ (1 : ℝ)) := by
    ext x; rw [show x = ⟨i, hi⟩ from Subtype.ext (by simpa using mem_fiber.mp x.2)]; simp
  rw [hconst]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- For `id : Fin 2 → Fin 2` (surjective with fiber size `1`), the degree-`2` piece of
`ℝ[x_S | S ∈ R_{id}^×] ⧸ (incompIdeal ℝ id ⊔ linRelIdeal ℝ id)` admits two distinct `ℝ`-linear
functionals both sending every maximal colored chain monomial to `1`. -/
theorem nonunique_degree_on_fiber_size_one :
    let π : Fin 2 → Fin 2 := id
    let I : Ideal (MvPolynomial (NonemptyColored π) ℝ) := incompIdeal ℝ π ⊔ linRelIdeal ℝ π
    let piece2 : Submodule ℝ (MvPolynomial (NonemptyColored π) ℝ ⧸ I) :=
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (NonemptyColored π) ℝ) I 2
    ∃ φ₁ φ₂ : piece2 →ₗ[ℝ] ℝ, φ₁ ≠ φ₂ ∧
      (∀ σ ∈ maxChains π,
        ∃ hmem : (∏ S ∈ σ, Ideal.Quotient.mk I (MvPolynomial.X S)) ∈ piece2,
          φ₁ ⟨∏ S ∈ σ, Ideal.Quotient.mk I (MvPolynomial.X S), hmem⟩ = 1 ∧
          φ₂ ⟨∏ S ∈ σ, Ideal.Quotient.mk I (MvPolynomial.X S), hmem⟩ = 1) := by
  intro π I piece2
  let s0 := NonemptyColored.singleton π 0; let s1 := NonemptyColored.singleton π 1
  let s01 : NonemptyColored π :=
    ⟨⟨Finset.univ, isColored_of_injective Function.injective_id _⟩, ⟨0, Finset.mem_univ 0⟩⟩
  have hne01 : s0 ≠ s1 := fun h ↦ by
    simpa [s0, s1] using congrArg (fun S : NonemptyColored π ↦ S.1.1) h
  have hne0_01 : s0 ≠ s01 := fun h ↦ by
    simpa [s0, s01] using congrArg (fun S : NonemptyColored π ↦ S.1.1.card) h
  have hne1_01 : s1 ≠ s01 := fun h ↦ by
    simpa [s1, s01] using congrArg (fun S : NonemptyColored π ↦ S.1.1.card) h
  have hnot01 : ¬ s0.1.1 ⊆ s1.1.1 := fun h ↦ by
    simpa [s1] using h (by simp [s0] : (0 : Fin 2) ∈ s0.1.1)
  have hnot10 : ¬ s1.1.1 ⊆ s0.1.1 := fun h ↦ by
    simpa [s0] using h (by simp [s1] : (1 : Fin 2) ∈ s1.1.1)
  have hall : ∀ S : NonemptyColored π, S = s0 ∨ S = s1 ∨ S = s01 := fun S ↦ by
    by_cases h0 : (0 : Fin 2) ∈ S.1.1 <;> by_cases h1 : (1 : Fin 2) ∈ S.1.1
    · right; right; ext x; fin_cases x <;> simp [s01, h0, h1]
    · left; ext x; fin_cases x <;> simp [s0, h0, h1]
    · right; left; ext x; fin_cases x <;> simp [s1, h0, h1]
    · exfalso; obtain ⟨x, hx⟩ := S.2; fin_cases x <;> contradiction
  have hI_eq : I = Ideal.span {MvPolynomial.X s0 * MvPolynomial.X s1} := by
    have hlin : linRelIdeal ℝ π = ⊥ := by
      rw [linRelIdeal, Submodule.span_eq_bot]
      rintro _ ⟨e, e', hπ, rfl⟩; have : e = e' := hπ; subst this; simp
    change incompIdeal ℝ π ⊔ linRelIdeal ℝ π = _; rw [hlin, sup_bot_eq]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span ⟨s0, s1, fun h ↦ h.elim hnot01 hnot10, rfl⟩)))
    rintro _ ⟨S, T, hinc, rfl⟩
    have hsub01 : ∀ U : NonemptyColored π, U ≤ s01 := fun _ ↦ Finset.subset_univ _
    rcases hall S with rfl | rfl | rfl <;> rcases hall T with rfl | rfl | rfl <;>
      first
      | exact absurd (Or.inl le_rfl) hinc
      | exact absurd (Or.inl (hsub01 _)) hinc
      | exact absurd (Or.inr (hsub01 _)) hinc
      | exact Ideal.subset_span (Set.mem_singleton _)
      | (rw [SetLike.mem_coe, mul_comm]; exact Ideal.subset_span (Set.mem_singleton _))
  have hvan : ∀ (d : NonemptyColored π →₀ ℕ), d s0 = 0 ∨ d s1 = 0 → ∀ p ∈ I, p.coeff d = 0 := by
    intro d hd p hp; rw [hI_eq, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    rw [mul_comm, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_; rw [MvPolynomial.coeff_monomial]
    split_ifs with h2
    · exfalso; have hs : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
      rcases hd with h0 | h1
      · have hv : d s0 = xy.1 s0 + xy.2 s0 := by rw [← hs]; rfl
        rw [← h2, Finsupp.add_apply, Finsupp.single_eq_same] at hv; omega
      · have hv : d s1 = xy.1 s1 + xy.2 s1 := by rw [← hs]; rfl
        rw [← h2, Finsupp.add_apply, Finsupp.single_eq_same] at hv; omega
    · simp
  let d1 : NonemptyColored π →₀ ℕ := Finsupp.single s0 1 + Finsupp.single s01 1
  let d2 : NonemptyColored π →₀ ℕ := Finsupp.single s1 1 + Finsupp.single s01 1
  let d3 : NonemptyColored π →₀ ℕ := Finsupp.single s01 2
  have hd1 : d1 s1 = 0 := by simp [d1, hne01, hne1_01]
  have hd2 : d2 s0 = 0 := by simp [d2, hne01.symm, hne0_01]
  have hd3 : d3 s0 = 0 := by simp [d3, hne0_01]
  have hd3_1 : d3 s1 = 0 := by simp [d3, hne1_01]
  let ψ₁ := MvPolynomial.lcoeff ℝ d1 + MvPolynomial.lcoeff ℝ d2
  let ψ₂ := ψ₁ + MvPolynomial.lcoeff ℝ d3
  let φ₁ : piece2 →ₗ[ℝ] ℝ := (Submodule.liftQ (I.restrictScalars ℝ) ψ₁ fun p hp ↦ by
    simp [ψ₁, hvan d1 (Or.inr hd1) p hp, hvan d2 (Or.inl hd2) p hp]).comp piece2.subtype
  let φ₂ : piece2 →ₗ[ℝ] ℝ := (Submodule.liftQ (I.restrictScalars ℝ) ψ₂ fun p hp ↦ by
    simp [ψ₂, ψ₁, hvan d1 (Or.inr hd1) p hp, hvan d2 (Or.inl hd2) p hp,
      hvan d3 (Or.inl hd3) p hp]).comp piece2.subtype
  have hne_d12 : d1 ≠ d2 := fun h ↦ by
    have := congrArg (fun f : NonemptyColored π →₀ ℕ ↦ f s0) h; rw [hd2] at this; simp [d1] at this
  have hne_d13 : d1 ≠ d3 := fun h ↦ by
    have := congrArg (fun f : NonemptyColored π →₀ ℕ ↦ f s0) h; rw [hd3] at this; simp [d1] at this
  have hne_d23 : d2 ≠ d3 := fun h ↦ by
    have := congrArg (fun f : NonemptyColored π →₀ ℕ ↦ f s1) h
    rw [hd3_1] at this; simp [d2] at this
  have hφ1 : ∀ d h, φ₁ ⟨Ideal.Quotient.mk I (MvPolynomial.monomial d (1 : ℝ)), h⟩ =
      (if d = d1 then (1 : ℝ) else 0) + (if d = d2 then 1 else 0) := fun d _ ↦ by
    change (MvPolynomial.monomial d (1 : ℝ)).coeff d1 +
      (MvPolynomial.monomial d (1 : ℝ)).coeff d2 = _
    simp [MvPolynomial.coeff_monomial]
  have hφ2 : ∀ d h, φ₂ ⟨Ideal.Quotient.mk I (MvPolynomial.monomial d (1 : ℝ)), h⟩ =
      (if d = d1 then (1 : ℝ) else 0) + (if d = d2 then 1 else 0) +
        (if d = d3 then 1 else 0) := fun d _ ↦ by
    change (MvPolynomial.monomial d (1 : ℝ)).coeff d1 +
      (MvPolynomial.monomial d (1 : ℝ)).coeff d2 +
      (MvPolynomial.monomial d (1 : ℝ)).coeff d3 = _
    simp [MvPolynomial.coeff_monomial]
  refine ⟨φ₁, φ₂, ?_, ?_⟩
  · intro hEq
    have hm3 : Ideal.Quotient.mk I (MvPolynomial.monomial d3 (1 : ℝ)) ∈ piece2 :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨MvPolynomial.monomial d3 1,
        MvPolynomial.isHomogeneous_monomial 1 (by simp [d3, Finsupp.degree_single]), rfl⟩
    have hv := congrArg (fun f : piece2 →ₗ[ℝ] ℝ ↦ f ⟨_, hm3⟩) hEq
    rw [hφ1 d3 hm3, hφ2 d3 hm3] at hv; simp [hne_d13.symm, hne_d23.symm] at hv
  · intro σ hσ
    obtain ⟨hch, hcard⟩ := mem_maxChains_iff.mp hσ; rw [Fintype.card_fin] at hcard
    have hmem : (∏ S ∈ σ, Ideal.Quotient.mk I (MvPolynomial.X S)) ∈ piece2 := by
      rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff]
      refine ⟨∏ S ∈ σ, MvPolynomial.X S, ?_, by rw [map_prod]⟩
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa [hcard] using MvPolynomial.IsHomogeneous.prod σ _ (fun _ ↦ 1)
        fun S _ ↦ MvPolynomial.isHomogeneous_X ℝ S
    refine ⟨hmem, ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have hpair : ({a, b} : Finset (NonemptyColored π)) = {s0, s01} ∨
        ({a, b} : Finset (NonemptyColored π)) = {s1, s01} := by
      have hcomp := hch a (by simp) b (by simp)
      rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | exact False.elim (hcomp.elim hnot01 hnot10)
        | exact False.elim (hcomp.elim hnot10 hnot01)
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact Or.inl (Finset.pair_comm s01 s0)
        | exact Or.inr (Finset.pair_comm s01 s1)
    rcases hpair with hEq | hEq
    · have hp : (∏ S ∈ ({a, b} : Finset (NonemptyColored π)),
          Ideal.Quotient.mk I (MvPolynomial.X S)) =
          Ideal.Quotient.mk I (MvPolynomial.monomial d1 1) := by
        rw [hEq, Finset.prod_pair hne0_01, ← map_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [show (⟨_, hmem⟩ : piece2) = ⟨_, hp ▸ hmem⟩ from Subtype.ext hp, hφ1, hφ2]
      simp [hne_d12, hne_d13]
    · have hp : (∏ S ∈ ({a, b} : Finset (NonemptyColored π)),
          Ideal.Quotient.mk I (MvPolynomial.X S)) =
          Ideal.Quotient.mk I (MvPolynomial.monomial d2 1) := by
        rw [hEq, Finset.prod_pair hne1_01, ← map_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [show (⟨_, hmem⟩ : piece2) = ⟨_, hp ▸ hmem⟩ from Subtype.ext hp, hφ1, hφ2]
      simp [hne_d12.symm, hne_d23]

end FiberSizeOneErratum

end Papers.arxiv_2311_09314
