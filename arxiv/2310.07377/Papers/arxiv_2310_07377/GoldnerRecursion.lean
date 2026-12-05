module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Silversmith, "Cross‐ratio degrees and
   triangulations", arXiv:2310.07377 (v2), https://arxiv.org/abs/2310.07377v2, DOI:
   https://doi.org/10.1112/blms.13148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07377.GoldnerHensel

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Option
import Papers.arxiv_2310_07377.UltrametricTree

/-!
# Goldner's Boundary Recursion for Cross-Ratio Degrees

This module proves Goldner's boundary recursion for cross-ratio degrees over genus-zero pointed
moduli spaces under standard Lean axioms, assembling:

* Non-archimedean residue specialization, Buneman tree bounds, and two-component collapse over
  $\mathbb{C}\llbracket\mathbb{Q}\rrbracket$ (`Papers.arxiv_2310_07377.UltrametricTree`).
* Algebraic-dependence annihilators and rescaled multivariable Hensel lifting
  (`Papers.arxiv_2310_07377.GoldnerHensel`).
* Generic Zariski-open fiber counting and Jacobian nondegeneracy in $(0, 1, \infty)$-gauge
  (`Papers.arxiv_2310_07377.CrossRatioDegree`).

## Main declarations

* `Papers.arxiv_2310_07377.goldnerPartitions`, `goldnerPartitions_def`,
  `mem_goldnerPartitions_iff`: admissible bipartitions `I = A₁ ⊔ A₁ᶜ` separating `{i₁, i₂}` from
  `{i₃, i₄}` and avoiding `2`-element intersections with `U.erase {i₁, i₂, i₃, i₄}`.
* `Papers.arxiv_2310_07377.crossRatioDegree_goldner_recursion_valid`: Goldner's boundary
  recursion summed over balanced admissible bipartitions (`|U₁| = |A₁| - 2`, `|U₂| = |A₁ᶜ| - 2`).
* `Papers.arxiv_2310_07377.crossRatioDegree_goldner_recursion`: Goldner's boundary recursion
  summed over all admissible bipartitions `goldnerPartitions U i₁ i₂ i₃ i₄`.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Section 2, Lemma 2.2: `goldnerPartitions`,
    `crossRatioDegree_goldner_recursion`, `crossRatioDegree_goldner_recursion_valid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

open MvPolynomial PaperLib.AlgebraicGeometry
open scoped MatrixGroups OnePoint

/-- Classical decidable equality on `HahnSeries ℚ ℂ` for file-local cross-ratio specialization. -/
noncomputable local instance instDecidableEqHahnSeriesGR : DecidableEq (HahnSeries ℚ ℂ) :=
  Classical.decEq _

/-- Classical decidable equality on `OnePoint ℂ` for file-local residue fiber partitions. -/
noncomputable local instance instDecidableEqOnePointComplexGR : DecidableEq (OnePoint ℂ) :=
  Classical.decEq _

/-! ### 1. Admissible Goldner bipartitions and vanishing of unbalanced summands -/

section GoldnerPartitions

/-- Admissible bipartitions `I = A₁ ⊔ A₁ᶜ` separating `{i₁, i₂}` from `{i₃, i₄}` such that no
subset in `U.erase {i₁, i₂, i₃, i₄}` intersects `A₁` in exactly `2` elements. -/
def goldnerPartitions {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset (Finset I)) (i₁ i₂ i₃ i₄ : I) : Finset (Finset I) :=
  Finset.univ.filter fun A₁ : Finset I ↦
    i₁ ∈ A₁ ∧ i₂ ∈ A₁ ∧ i₃ ∉ A₁ ∧ i₄ ∉ A₁ ∧
    ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2

/-- Definitional unfolding of `goldnerPartitions`. -/
theorem goldnerPartitions_def {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset (Finset I)) (i₁ i₂ i₃ i₄ : I) :
    goldnerPartitions U i₁ i₂ i₃ i₄ =
      Finset.univ.filter fun A₁ : Finset I ↦
        i₁ ∈ A₁ ∧ i₂ ∈ A₁ ∧ i₃ ∉ A₁ ∧ i₄ ∉ A₁ ∧
        ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2 := rfl

/-- Membership characterization for `goldnerPartitions`. -/
@[simp, grind =]
theorem mem_goldnerPartitions_iff {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} {i₁ i₂ i₃ i₄ : I} {A₁ : Finset I} :
    A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄ ↔
      i₁ ∈ A₁ ∧ i₂ ∈ A₁ ∧ i₃ ∉ A₁ ∧ i₄ ∉ A₁ ∧
      ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2 := by
  simp [goldnerPartitions]

private lemma goldner_summand_eq_zero_of_not_balanced {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h34 : i₃ ≠ i₄)
    {A₁ : Finset I} (hA₁ : A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄)
    (hnot : ¬ ((splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
      (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2)) :
    crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) *
      crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) = 0 := by
  obtain ⟨hi₁, hi₂, hi₃, hi₄, -⟩ := mem_goldnerPartitions_iff.mp hA₁
  have h2_A₁ : 2 ≤ A₁.card := by
    simpa [Finset.card_pair h12] using Finset.card_le_card
      (Finset.insert_subset hi₁ (Finset.singleton_subset_iff.mpr hi₂))
  have h2_A₂ : 2 ≤ A₁ᶜ.card := by
    simpa [Finset.card_pair h34] using Finset.card_le_card
      (Finset.insert_subset (Finset.mem_compl.mpr hi₃)
        (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi₄)))
  have hc1 : Fintype.card (Option A₁) = A₁.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have hc2 : Fintype.card (Option (A₁ᶜ : Finset I)) = A₁ᶜ.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  by_cases h1 : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2
  · have h2 : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card ≠ A₁ᶜ.card - 2 :=
      fun h ↦ hnot ⟨h1, h⟩
    have hzero : crossRatioDegree (Option (A₁ᶜ : Finset I))
        (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) = 0 :=
      crossRatioDegree_eq_zero_of_not_valid (fun h ↦ h2 (by omega))
    rw [hzero, mul_zero]
  · have hzero : crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) = 0 :=
      crossRatioDegree_eq_zero_of_not_valid (fun h ↦ h1 (by omega))
    rw [hzero, zero_mul]

end GoldnerPartitions

/-! ### 2. Zariski-open polynomial conditions on the remaining `U \ {S₁}` coordinates -/

section ZariskiOpenPolys

private lemma exists_punct_poly (ι : Type*) [Finite ι] :
    ∃ W : MvPolynomial ι ℚ, W ≠ 0 ∧
      ∀ (y : ι → ℂ), aeval y W ≠ 0 → ∀ j : ι, y j ≠ 0 ∧ y j ≠ 1 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨∏ j : ι, X j * (X j - 1), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (X_ne_zero j) fun h0 ↦ ?_
    have hv := congrArg (eval (0 : ι → ℚ)) h0
    simp at hv
  · intro y hy j
    simp only [map_prod, map_mul, map_sub, aeval_X, map_one] at hy
    have hj := Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j)
    rwa [mul_ne_zero_iff, sub_ne_zero] at hj

private noncomputable def anharmPoly {ι : Type*} (a b : ι) : MvPolynomial ι ℚ :=
  (X a - X b) * (X a + X b - 1) * (X a * X b - 1) *
    ((X a - 1) * X b + 1) * (X a * (1 - X b) - 1) * (X a * (X b - 1) - X b)

private lemma anharmPoly_ne_zero {ι : Type*} {a b : ι} (hab : a ≠ b) :
    anharmPoly a b ≠ 0 := by
  classical
  intro h0
  have hv := congrArg (eval (fun k : ι ↦ if k = a then (2 : ℚ) else 3)) h0
  simp only [anharmPoly, map_mul, map_sub, map_add, map_one, map_zero, eval_X,
    ite_eq_right hab.symm] at hv
  norm_num at hv

private lemma exists_anharm_poly (ι : Type*) [Finite ι] :
    ∃ W : MvPolynomial ι ℚ, W ≠ 0 ∧
      ∀ (y : ι → ℂ), (∀ j, y j ≠ 0 ∧ y j ≠ 1) → aeval y W ≠ 0 →
        ∀ a b : ι, a ≠ b → ¬ anharmonicRel (y a) (y b) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let P : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  refine ⟨∏ p ∈ P, anharmPoly p.1 p.2, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ anharmPoly_ne_zero (Finset.mem_filter.mp hp).2
  · intro y hy01 hyW a b hab hrel
    have hmem : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, hab⟩
    rw [map_prod] at hyW
    have hne := Finset.prod_ne_zero_iff.mp hyW (a, b) hmem
    obtain ⟨hb0, hb1⟩ := hy01 b
    have h1b : (1 : ℂ) - y b ≠ 0 := sub_ne_zero.mpr hb1.symm
    have hb1' : y b - 1 ≠ 0 := sub_ne_zero.mpr hb1
    simp only [anharmPoly, map_mul, map_sub, map_add, map_one, aeval_X] at hne
    rcases (anharmonicRel_def (y a) (y b)).mp hrel with h | h | h | h | h | h
    · apply hne; rw [h]; ring
    · apply hne; rw [h]; ring
    · apply hne; rw [h, inv_mul_cancel₀ hb0]; ring
    · apply hne; rw [h]; field_simp [hb0]; ring
    · apply hne; rw [h, inv_mul_cancel₀ h1b]; ring
    · apply hne; rw [h, div_mul_cancel₀ _ hb1']; ring

private lemma charZero_hahnSeries : CharZero (HahnSeries ℚ ℂ) := by
  have hcoeff (k : ℕ) : ((k : HahnSeries ℚ ℂ)).coeff 0 = (k : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih => simp [ih]
  exact ⟨fun m n h ↦ Nat.cast_injective (R := ℂ) (by
    have h0 := congrArg (fun x : HahnSeries ℚ ℂ ↦ x.coeff 0) h
    rwa [hcoeff m, hcoeff n] at h0)⟩

private lemma algebraMap_rat_hahn_eq (q : ℚ) :
    algebraMap ℚ (HahnSeries ℚ ℂ) q = HahnSeries.C (algebraMap ℚ ℂ q) := by
  rw [← Rat.cast_id q, map_ratCast, map_ratCast, map_ratCast]

private lemma aeval_rat_hahn_field_eq {σ : Type*} (y : σ → HahnSeries ℚ ℂ)
    (p : MvPolynomial σ ℚ) :
    @aeval ℚ (HahnSeries ℚ ℂ) σ _ Field.toSemifield.toCommSemiring
      (@DivisionRing.toRatAlgebra (HahnSeries ℚ ℂ) _ charZero_hahnSeries) y p =
    @aeval ℚ (HahnSeries ℚ ℂ) σ _ HahnSeries.instCommSemiring
      (HahnSeries.powerSeriesAlgebra ℚ ℂ) y p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    rw [@aeval_C ℚ (HahnSeries ℚ ℂ) σ _ Field.toSemifield.toCommSemiring
        (@DivisionRing.toRatAlgebra (HahnSeries ℚ ℂ) _ charZero_hahnSeries),
      @aeval_C ℚ (HahnSeries ℚ ℂ) σ _ HahnSeries.instCommSemiring
        (HahnSeries.powerSeriesAlgebra ℚ ℂ),
      ← Rat.cast_id q, map_ratCast, map_ratCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul,
      @aeval_X ℚ (HahnSeries ℚ ℂ) σ _ Field.toSemifield.toCommSemiring
        (@DivisionRing.toRatAlgebra (HahnSeries ℚ ℂ) _ charZero_hahnSeries),
      @aeval_X ℚ (HahnSeries ℚ ℂ) σ _ HahnSeries.instCommSemiring
        (HahnSeries.powerSeriesAlgebra ℚ ℂ), hp]

private lemma exists_lead_poly {I : Type*} [Finite I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    {U : Finset (Finset I)} (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (eU : Rest I i₁ i₃ i₄ ≃ U)
    (heU_i₂ : eU ⟨i₂, h12.symm, h23, h24⟩ = ⟨{i₁, i₂, i₃, i₄}, hS₁⟩)
    {W_main : MvPolynomial (Rest I i₁ i₃ i₄) ℚ} (hW_main : W_main ≠ 0) :
    ∃ W_lead : MvPolynomial ↥(U.erase {i₁, i₂, i₃, i₄}) ℚ, W_lead ≠ 0 ∧
      ∀ (y₀' : ↥(U.erase {i₁, i₂, i₃, i₄}) → ℂ) (y₀ : U → ℂ),
        (∀ S : ↥(U.erase {i₁, i₂, i₃, i₄}),
          y₀ ⟨S.1, Finset.mem_of_mem_erase S.2⟩ = y₀' S) →
        aeval y₀' W_lead ≠ 0 →
        aeval (goldnerTargetHahn i₂ eU y₀) W_main ≠ 0 := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  let S₁ : Finset I := {i₁, i₂, i₃, i₄}
  let U' : Finset (Finset I) := U.erase S₁
  let r_i₂ : Rest I i₁ i₃ i₄ := ⟨i₂, h12.symm, h23, h24⟩
  let emb : U' → Rest I i₁ i₃ i₄ := fun S ↦ eU.symm ⟨S.1, Finset.mem_of_mem_erase S.2⟩
  have hemb_inj : Function.Injective emb := fun S T h ↦ by
    have h' := congrArg Subtype.val (eU.symm.injective h)
    exact Subtype.ext h'
  have hemb_ne : ∀ S : U', emb S ≠ r_i₂ := fun S h ↦ by
    have hEq : S.1 = S₁ := congrArg Subtype.val
      ((eU.apply_symm_apply ⟨S.1, Finset.mem_of_mem_erase S.2⟩).symm.trans
        ((congrArg eU h).trans heU_i₂))
    exact (Finset.mem_erase.mp S.2).1 hEq
  have himg_emb : Finset.univ.image emb = Finset.univ.erase r_i₂ := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨by rintro ⟨S, rfl⟩; exact hemb_ne S, fun hr ↦ ?_⟩
    have hneS₁ : (eU r).1 ≠ S₁ := fun hEq ↦
      hr (eU.injective ((Subtype.ext hEq).trans heU_i₂.symm))
    exact ⟨⟨(eU r).1, Finset.mem_erase.mpr ⟨hneS₁, (eU r).2⟩⟩, eU.symm_apply_apply r⟩
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hW_main
  let k₀ : ℕ := m₀ r_i₂
  let M₀ : Finset (Rest I i₁ i₃ i₄ →₀ ℕ) := W_main.support.filter fun m ↦ m r_i₂ = k₀
  have hm₀_M₀ : m₀ ∈ M₀ := Finset.mem_filter.mpr ⟨hm₀, rfl⟩
  let monU' : (Rest I i₁ i₃ i₄ →₀ ℕ) → (U' →₀ ℕ) := fun m ↦
    Finsupp.equivFunOnFinite.symm fun S : U' ↦ m (emb S)
  have hmonU'_inj : Set.InjOn monU' (M₀ : Set (Rest I i₁ i₃ i₄ →₀ ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    ext r
    by_cases hr : r = r_i₂
    · subst hr
      exact (Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm
    · have hmem : r ∈ Finset.univ.image emb := by
        rw [himg_emb]; exact Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hmem
      exact congrArg (fun f : U' →₀ ℕ ↦ f S) hEq
  let W_lead : MvPolynomial U' ℚ := ∑ m ∈ M₀, monomial (monU' m) (W_main.coeff m)
  have hW_lead0 : W_lead ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial U' ℚ ↦ p.coeff (monU' m₀)) h0
    rw [show (0 : MvPolynomial U' ℚ).coeff (monU' m₀) = 0 from rfl, MvPolynomial.coeff_sum] at hc
    have hsum : (∑ m ∈ M₀, (monomial (monU' m) (W_main.coeff m)).coeff (monU' m₀)) =
        W_main.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m hm hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ hne (hmonU'_inj hm hm₀_M₀ h))]
      · intro hnot; exact absurd hm₀_M₀ hnot
    rw [hsum] at hc
    exact MvPolynomial.mem_support_iff.mp hm₀ hc
  have hC_single (a : ℂ) : (HahnSeries.C a : HahnSeries ℚ ℂ) = HahnSeries.single (0 : ℚ) a := by
    ext g; by_cases hg : g = 0 <;> simp [hg]
  refine ⟨W_lead, hW_lead0, fun y₀' y₀ hy₀ hlead hzero ↦ hlead ?_⟩
  let yH := goldnerTargetHahn i₂ eU y₀
  have hcoeff_eq : (aeval yH W_main).coeff (k₀ : ℚ) = aeval y₀' W_lead := by
    conv_lhs => rw [W_main.as_sum]
    rw [map_sum, HahnSeries.coeff_sum]
    have hterm (m : Rest I i₁ i₃ i₄ →₀ ℕ) :
        aeval yH (monomial m (W_main.coeff m)) =
          HahnSeries.single (m r_i₂ : ℚ)
            (algebraMap ℚ ℂ (W_main.coeff m) * ∏ S : U', (y₀' S) ^ (m (emb S))) := by
      rw [aeval_monomial, algebraMap_rat_hahn_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r_i₂), ← himg_emb,
        Finset.prod_image (fun a _ b _ h ↦ hemb_inj h)]
      have hr2 : (yH r_i₂) ^ (m r_i₂) = HahnSeries.single (m r_i₂ : ℚ) (1 : ℂ) := by
        simp [yH, r_i₂, HahnSeries.single_pow]
      have hrest : (∏ S : U', (yH (emb S)) ^ (m (emb S))) =
          HahnSeries.C (∏ S : U', (y₀' S) ^ (m (emb S))) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun S _ ↦ ?_
        have hne2 : (emb S).1 ≠ i₂ := fun h ↦ hemb_ne S (Subtype.ext h)
        have heU_emb : eU (emb S) = ⟨S.1, Finset.mem_of_mem_erase S.2⟩ := eU.apply_symm_apply _
        dsimp only [yH]
        rw [goldnerTargetHahn_apply, ite_eq_right hne2, heU_emb, hy₀ S, map_pow]
      rw [hr2, hrest, hC_single, hC_single, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single]
      simp
    have hsum1 : (∑ m ∈ W_main.support, (aeval yH (monomial m (W_main.coeff m))).coeff (k₀ : ℚ)) =
        ∑ m ∈ M₀, (algebraMap ℚ ℂ (W_main.coeff m) * ∏ S : U', (y₀' S) ^ (m (emb S))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hterm m, HahnSeries.coeff_single]
      by_cases hk : m r_i₂ = k₀
      · rw [ite_eq_left (by simp [hk]), ite_eq_left hk]
      · rw [ite_eq_right (by simpa [Nat.cast_inj] using Ne.symm hk), ite_eq_right hk]
    rw [hsum1, show W_lead = ∑ m ∈ M₀, monomial (monU' m) (W_main.coeff m) from rfl, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [aeval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rfl
  rw [← hcoeff_eq, hzero, HahnSeries.coeff_zero]

private lemma exists_overdet_poly {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} (S₁ : Finset I) (eS : ∀ S : U, Fin 4 ≃ S.1) :
    ∃ W : MvPolynomial ↥(U.erase S₁) ℚ, W ≠ 0 ∧
      ∀ (y₀' : ↥(U.erase S₁) → ℂ), aeval y₀' W ≠ 0 →
        ∀ (p : I → OnePoint (HahnSeries ℚ ℂ)), Function.Injective p →
          (∀ S : ↥(U.erase S₁),
            OnePoint.crossRatio
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 0).1)
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 1).1)
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 2).1)
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 3).1) =
              ((HahnSeries.C (y₀' S) : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ))) →
          ∀ π ∈ partitionTree p, (separatedSubset (U.erase S₁) π).card ≤ π.card - 3 := by
  classical
  let U' : Finset (Finset I) := U.erase S₁
  let Overdet : Finset (Finset (Finset I)) := Finset.univ.filter fun π ↦
    IsPartition π ∧ 3 ≤ π.card ∧ π.card - 3 < (separatedSubset U' π).card
  have hex_one (π : Overdet) :
      ∃ W : MvPolynomial U' ℚ, W ≠ 0 ∧
        ∀ (y₀' : U' → ℂ), aeval y₀' W ≠ 0 →
          ∀ (p : I → OnePoint (HahnSeries ℚ ℂ)), Function.Injective p →
            (∀ S : U', OnePoint.crossRatio
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 0).1)
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 1).1)
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 2).1)
              (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 3).1) =
              ((HahnSeries.C (y₀' S) : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ))) →
            π.1 ∉ partitionTree p := by
    obtain ⟨hpart, h3, hlt⟩ := (Finset.mem_filter.mp π.2).2
    have hblk_ex (i : I) : ∃ B : π.1, i ∈ B.1 := by
      obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp (hpart.2.2 ▸ Finset.mem_univ i)
      exact ⟨⟨B, hB⟩, hiB⟩
    let blk (i : I) : π.1 := (hblk_ex i).choose
    have hmem_blk (i : I) : i ∈ (blk i).1 := (hblk_ex i).choose_spec
    have hblk_uniq {B : π.1} {i : I} (hi : i ∈ B.1) : B = blk i := by
      apply Subtype.ext; by_contra hne
      exact Finset.disjoint_left.mp (hpart.2.1 B.2 (blk i).2 hne) hi (hmem_blk i)
    let e_π : ↥(separatedSubset U' π.1) → (Fin 4 ↪ π.1) := fun k ↦
      let kU : U := ⟨k.1, Finset.mem_of_mem_erase (mem_separatedSubset_iff.mp k.2).1⟩
      ⟨fun m ↦ blk (eS kU m).1, fun m₁ m₂ hEq ↦ by
        dsimp only at hEq
        have hsep := (mem_separatedSubset_iff.mp k.2).2 (blk (eS kU m₁).1).1 (blk (eS kU m₁).1).2
        have h1 : (eS kU m₁).1 ∈ k.1 ∩ (blk (eS kU m₁).1).1 :=
          Finset.mem_inter.mpr ⟨(eS kU m₁).2, hmem_blk _⟩
        have h2 : (eS kU m₂).1 ∈ k.1 ∩ (blk (eS kU m₁).1).1 :=
          Finset.mem_inter.mpr ⟨(eS kU m₂).2, by rw [hEq]; exact hmem_blk _⟩
        exact (eS kU).injective (Subtype.ext (Finset.card_le_one.mp hsep _ h1 _ h2))⟩
    obtain ⟨W₀, hW₀_ne, hW₀⟩ := exists_annihilator_of_gt_sub_three (J := π.1)
      (K_idx := separatedSubset U' π.1) (by rw [Fintype.card_coe]; exact h3)
      (by rw [Fintype.card_coe, Fintype.card_coe]; exact hlt) e_π
    let inc : ↥(separatedSubset U' π.1) → U' := fun k ↦
      ⟨k.1, (mem_separatedSubset_iff.mp k.2).1⟩
    have hinc_inj : Function.Injective inc := fun a b h ↦ by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    refine ⟨rename inc W₀, fun h0 ↦ hW₀_ne (rename_injective inc hinc_inj
      (h0.trans (map_zero _).symm)), fun y₀' hyW p hp hcr hmem_tree ↦ ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, hπ_eq⟩ := (mem_partitionTree_iff p).mp hmem_tree
    obtain ⟨g, hga, hgb, hgc⟩ :=
      OnePoint.exists_pgl_smul_eq_zero_one_infty (hp.ne hab) (hp.ne hac) (hp.ne hbc)
    let f : I → OnePoint ℂ := fun i ↦ hahnRes (g • p i)
    have hπ_fib : π.1 = fiberPartition f := by
      rw [hπ_eq, pointPartition_def]; congr 1; ext i
      rw [OnePoint.crossRatio_eq_smul (p i) hga hgb hgc]
    let q : π.1 → OnePoint ℂ := fun B ↦ f (hpart.1 B.1 B.2).choose
    have hq_blk (i : I) : q (blk i) = f i := by
      have hB : (blk i).1 ∈ fiberPartition f := hπ_fib ▸ (blk i).2
      obtain ⟨j₀, hj₀⟩ := (mem_fiberPartition_iff f).mp hB
      have h1 : f (hpart.1 (blk i).1 (blk i).2).choose = f j₀ := by
        simpa [hj₀] using (hpart.1 (blk i).1 (blk i).2).choose_spec
      have h2 : f i = f j₀ := by simpa [hj₀] using hmem_blk i
      exact h1.trans h2.symm
    have hq_inj : Function.Injective q := by
      intro B₁ B₂ hEq
      have h1_mem : (hpart.1 B₁.1 B₁.2).choose ∈ B₁.1 := (hpart.1 B₁.1 B₁.2).choose_spec
      have h2_mem : (hpart.1 B₂.1 B₂.2).choose ∈ B₂.1 := (hpart.1 B₂.1 B₂.2).choose_spec
      have hB₁_fib : B₁.1 ∈ fiberPartition f := by rw [← hπ_fib]; exact B₁.2
      obtain ⟨j₀, hj₀⟩ := (mem_fiberPartition_iff f).mp hB₁_fib
      have hf1 : f (hpart.1 B₁.1 B₁.2).choose = f j₀ := by simpa [hj₀] using h1_mem
      have h2_in_1 : (hpart.1 B₂.1 B₂.2).choose ∈ B₁.1 := by
        rw [hj₀, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hEq.symm.trans hf1⟩
      exact (hblk_uniq h2_in_1).trans (hblk_uniq h2_mem).symm
    have hq_cr : ∀ k : ↥(separatedSubset U' π.1),
        OnePoint.crossRatio (q (e_π k 0)) (q (e_π k 1)) (q (e_π k 2)) (q (e_π k 3)) =
          (y₀' (inc k) : OnePoint ℂ) := by
      intro k
      let kU : U := ⟨k.1, Finset.mem_of_mem_erase (mem_separatedSubset_iff.mp k.2).1⟩
      have hne (m n : Fin 4) (hmn : m ≠ n) :
          hahnRes (g • p (eS kU m).1) ≠ hahnRes (g • p (eS kU n).1) := by
        change f (eS kU m).1 ≠ f (eS kU n).1
        rw [← hq_blk, ← hq_blk]
        exact hq_inj.ne ((e_π k).injective.ne hmn)
      change OnePoint.crossRatio (q (blk (eS kU 0).1)) (q (blk (eS kU 1).1))
        (q (blk (eS kU 2).1)) (q (blk (eS kU 3).1)) = _
      rw [hq_blk, hq_blk, hq_blk, hq_blk]
      change OnePoint.crossRatio (hahnRes (g • p (eS kU 0).1)) (hahnRes (g • p (eS kU 1).1))
        (hahnRes (g • p (eS kU 2).1)) (hahnRes (g • p (eS kU 3).1)) = _
      rw [← hahnRes_crossRatio_of_pairwise_ne (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 1 2 (by decide)), OnePoint.crossRatio_smul, hcr (inc k), hahnRes_C]
    have hann := hW₀ ℂ q hq_inj (y₀' ∘ inc) hq_cr
    rw [aeval_rename] at hyW
    exact hyW hann
  refine ⟨∏ π : Overdet, (hex_one π).choose,
    Finset.prod_ne_zero_iff.mpr fun π _ ↦ (hex_one π).choose_spec.1,
    fun y₀' hyW p hp hcr π hπ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hmem : π ∈ Overdet := Finset.mem_filter.mpr ⟨Finset.mem_univ π,
    isPartition_of_mem_partitionTree hπ, three_le_card_of_mem_partitionTree hp hπ, hgt⟩
  rw [map_prod] at hyW
  exact (hex_one ⟨π, hmem⟩).choose_spec.2 y₀'
    (Finset.prod_ne_zero_iff.mp hyW ⟨π, hmem⟩ (Finset.mem_univ _)) p hp hcr hπ

end ZariskiOpenPolys

/-! ### 3. Balanced component data and component Zariski-open polynomial -/

section ComponentData

private structure ValidCompData {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} {U : Finset (Finset I)} (eS : ∀ S : U, Fin 4 ≃ S.1)
    {A₁ : Finset I} (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁) where
  lo₁ : LinearOrder (Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none)
  lo₂ : LinearOrder (Rest (Option (A₁ᶜ : Finset I)) none
    (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩))
  eU₁ : Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none ≃
    splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁
  eU₂ : Rest (Option (A₁ᶜ : Finset I)) none
      (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) ≃
    splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁
  eS₁ : ∀ s : splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁, Fin 4 ≃ s.1
  eS₂ : ∀ s : splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁, Fin 4 ≃ s.1
  heS₁ : ∀ (S : splitFilterOne U {i₁, i₂, i₃, i₄} A₁)
    (s₁ : splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁), S.1.image (mapToOne A₁) = s₁.1 →
    ∀ k : Fin 4, (eS₁ s₁ k).1 =
      mapToOne A₁ (eS ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩ k).1
  heS₂ : ∀ (S : splitFilterTwo U {i₁, i₂, i₃, i₄} A₁)
    (s₂ : splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁), S.1.image (mapToTwo A₁) = s₂.1 →
    ∀ k : Fin 4, (eS₂ s₂ k).1 =
      mapToTwo A₁ (eS ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩ k).1
  idx₁ : Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none →
    (U.erase {i₁, i₂, i₃, i₄} : Finset (Finset I))
  idx₂ : Rest (Option (A₁ᶜ : Finset I)) none
    (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) →
    (U.erase {i₁, i₂, i₃, i₄} : Finset (Finset I))
  hidx₁_inj : Function.Injective idx₁
  hidx₂_inj : Function.Injective idx₂
  hidx₁_img : ∀ (S : splitFilterOne U {i₁, i₂, i₃, i₄} A₁)
    (r₁ : Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none),
    S.1.image (mapToOne A₁) = (eU₁ r₁).1 → (idx₁ r₁).1 = S.1
  hidx₂_img : ∀ (S : splitFilterTwo U {i₁, i₂, i₃, i₄} A₁)
    (r₂ : Rest (Option (A₁ᶜ : Finset I)) none
      (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)),
    S.1.image (mapToTwo A₁) = (eU₂ r₂).1 → (idx₂ r₂).1 = S.1

private noncomputable def mkValidCompData {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h34 : i₃ ≠ i₄)
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4) (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (eS : ∀ S : U, Fin 4 ≃ S.1)
    {A₁ : Finset I} (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁)
    (hno2 : ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2)
    (hU₁_card : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2)
    (hU₂_card : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2) :
    ValidCompData eS hi₁ hi₂ hi₃ hi₄ := by
  let S₁ : Finset I := {i₁, i₂, i₃, i₄}
  have h12' : (some ⟨i₁, hi₁⟩ : Option A₁) ≠ some ⟨i₂, hi₂⟩ :=
    fun h ↦ h12 (congrArg Subtype.val (Option.some.inj h))
  have h34' : (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩ : Option (A₁ᶜ : Finset I)) ≠
      some ⟨i₄, Finset.mem_compl.mpr hi₄⟩ :=
    fun h ↦ h34 (congrArg Subtype.val (Option.some.inj h))
  have h2_A₁ : 2 ≤ A₁.card := by
    simpa [Finset.card_pair h12] using Finset.card_le_card
      (Finset.insert_subset hi₁ (Finset.singleton_subset_iff.mpr hi₂))
  have h2_A₂ : 2 ≤ A₁ᶜ.card := by
    simpa [Finset.card_pair h34] using Finset.card_le_card
      (Finset.insert_subset (Finset.mem_compl.mpr hi₃)
        (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi₄)))
  have hcard₁ : Fintype.card (Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none) =
      Fintype.card (splitSubsetsOne U S₁ A₁) := by
    have hc := card_rest h12' (Option.some_ne_none _) (Option.some_ne_none _)
    rw [Fintype.card_option, Fintype.card_coe] at hc
    rw [Fintype.card_coe, hU₁_card]; omega
  have hcard₂ : Fintype.card (Rest (Option (A₁ᶜ : Finset I)) none
        (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)) =
      Fintype.card (splitSubsetsTwo U S₁ A₁) := by
    have hc := card_rest (Option.some_ne_none _).symm (Option.some_ne_none _).symm h34'
    rw [Fintype.card_option, Fintype.card_coe] at hc
    rw [Fintype.card_coe, hU₂_card]; omega
  have hsplit := split_filter_card_eq_and_injOn h12 h34 hU_card hU_four hS₁ hi₁ hi₂ hi₃ hi₄
    hno2 hU₁_card hU₂_card
  let eF₁ : splitFilterOne U S₁ A₁ ≃ splitSubsetsOne U S₁ A₁ :=
    Equiv.ofBijective (fun S ↦ ⟨S.1.image (mapToOne A₁), Finset.mem_image_of_mem _ S.2⟩)
      ⟨fun S T h ↦ Subtype.ext (hsplit.2.2.1 S.2 T.2 (congrArg Subtype.val h)),
       fun s ↦ by
         obtain ⟨S, hSF, hEq⟩ := Finset.mem_image.mp s.2; exact ⟨⟨S, hSF⟩, Subtype.ext hEq⟩⟩
  let eF₂ : splitFilterTwo U S₁ A₁ ≃ splitSubsetsTwo U S₁ A₁ :=
    Equiv.ofBijective (fun S ↦ ⟨S.1.image (mapToTwo A₁), Finset.mem_image_of_mem _ S.2⟩)
      ⟨fun S T h ↦ Subtype.ext (hsplit.2.2.2 S.2 T.2 (congrArg Subtype.val h)),
       fun s ↦ by
         obtain ⟨S, hSF, hEq⟩ := Finset.mem_image.mp s.2; exact ⟨⟨S, hSF⟩, Subtype.ext hEq⟩⟩
  let eU₁ := Fintype.equivOfCardEq hcard₁
  let eU₂ := Fintype.equivOfCardEq hcard₂
  let eS₁ : ∀ s : splitSubsetsOne U S₁ A₁, Fin 4 ≃ s.1 := fun s ↦
    let S := eF₁.symm s
    have hEq : S.1.image (mapToOne A₁) = s.1 := congrArg Subtype.val (eF₁.apply_symm_apply s)
    have hSU : S.1 ∈ U := Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1
    have hS4 : S.1.card = 4 := hU_four S.1 hSU
    have h3 : 3 ≤ (S.1 ∩ A₁).card := (Finset.mem_filter.mp S.2).2
    let f : Fin 4 → s.1 := fun k ↦
      ⟨mapToOne A₁ (eS ⟨S.1, hSU⟩ k).1, hEq ▸ Finset.mem_image_of_mem _ (eS ⟨S.1, hSU⟩ k).2⟩
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab ↦ (eS ⟨S.1, hSU⟩).injective (Subtype.ext
          (injOn_mapToOne_of_card_inter hS4 h3 (eS ⟨S.1, hSU⟩ a).2 (eS ⟨S.1, hSU⟩ b).2
            (congrArg Subtype.val hab))),
       by rw [Fintype.card_fin, Fintype.card_coe, ← hEq,
         card_image_mapToOne_of_card_inter hS4 h3]⟩)
  let eS₂ : ∀ s : splitSubsetsTwo U S₁ A₁, Fin 4 ≃ s.1 := fun s ↦
    let S := eF₂.symm s
    have hEq : S.1.image (mapToTwo A₁) = s.1 := congrArg Subtype.val (eF₂.apply_symm_apply s)
    have hSU : S.1 ∈ U := Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1
    have hS4 : S.1.card = 4 := hU_four S.1 hSU
    have h3 : 3 ≤ (S.1 ∩ A₁ᶜ).card := (Finset.mem_filter.mp S.2).2
    let f : Fin 4 → s.1 := fun k ↦
      ⟨mapToTwo A₁ (eS ⟨S.1, hSU⟩ k).1, hEq ▸ Finset.mem_image_of_mem _ (eS ⟨S.1, hSU⟩ k).2⟩
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab ↦ (eS ⟨S.1, hSU⟩).injective (Subtype.ext
          (injOn_mapToTwo_of_card_inter hS4 h3 (eS ⟨S.1, hSU⟩ a).2 (eS ⟨S.1, hSU⟩ b).2
            (congrArg Subtype.val hab))),
       by rw [Fintype.card_fin, Fintype.card_coe, ← hEq,
         card_image_mapToTwo_of_card_inter hS4 h3]⟩)
  exact
    { lo₁ := (Fintype.equivFin _).linearOrder
      lo₂ := (Fintype.equivFin _).linearOrder
      eU₁ := eU₁
      eU₂ := eU₂
      eS₁ := eS₁
      eS₂ := eS₂
      heS₁ := fun S s₁ hEq k ↦ by
        have hsymm : eF₁.symm s₁ = S := eF₁.symm_apply_eq.mpr (Subtype.ext hEq.symm)
        have hval := congrArg Subtype.val hsymm
        have hUeq : (⟨(eF₁.symm s₁).1,
            Finset.mem_of_mem_erase (Finset.mem_filter.mp (eF₁.symm s₁).2).1⟩ : U) =
            ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩ := Subtype.ext hval
        change mapToOne A₁ (eS ⟨(eF₁.symm s₁).1, _⟩ k).1 = _
        rw [hUeq]
      heS₂ := fun S s₂ hEq k ↦ by
        have hsymm : eF₂.symm s₂ = S := eF₂.symm_apply_eq.mpr (Subtype.ext hEq.symm)
        have hval := congrArg Subtype.val hsymm
        have hUeq : (⟨(eF₂.symm s₂).1,
            Finset.mem_of_mem_erase (Finset.mem_filter.mp (eF₂.symm s₂).2).1⟩ : U) =
            ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩ := Subtype.ext hval
        change mapToTwo A₁ (eS ⟨(eF₂.symm s₂).1, _⟩ k).1 = _
        rw [hUeq]
      idx₁ := fun r₁ ↦ ⟨(eF₁.symm (eU₁ r₁)).1, (Finset.mem_filter.mp (eF₁.symm (eU₁ r₁)).2).1⟩
      idx₂ := fun r₂ ↦ ⟨(eF₂.symm (eU₂ r₂)).1, (Finset.mem_filter.mp (eF₂.symm (eU₂ r₂)).2).1⟩
      hidx₁_inj := fun a b h ↦ by
        have h' := congrArg Subtype.val h
        exact eU₁.injective (eF₁.symm.injective (Subtype.ext h'))
      hidx₂_inj := fun a b h ↦ by
        have h' := congrArg Subtype.val h
        exact eU₂.injective (eF₂.symm.injective (Subtype.ext h'))
      hidx₁_img := fun S r₁ hEq ↦ congrArg Subtype.val
        (eF₁.symm_apply_eq.mpr (Subtype.ext hEq.symm : eU₁ r₁ = eF₁ S))
      hidx₂_img := fun S r₂ hEq ↦ congrArg Subtype.val
        (eF₂.symm_apply_eq.mpr (Subtype.ext hEq.symm : eU₂ r₂ = eF₂ S)) }

private lemma exists_comp_poly {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h34 : i₃ ≠ i₄)
    {U : Finset (Finset I)} (eS : ∀ S : U, Fin 4 ≃ S.1)
    (ValidA₁ : Finset (Finset I))
    (hValid : ∀ A₁ ∈ ValidA₁, A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄ ∧
      (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
      (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2)
    (compData : ∀ A₁ : ValidA₁,
      let h := mem_goldnerPartitions_iff.mp (hValid A₁.1 A₁.2).1
      ValidCompData eS h.1 h.2.1 h.2.2.1 h.2.2.2.1) :
    ∃ W : MvPolynomial (U.erase {i₁, i₂, i₃, i₄} : Finset (Finset I)) ℚ, W ≠ 0 ∧
      ∀ (y₀' : (U.erase {i₁, i₂, i₃, i₄} : Finset (Finset I)) → ℂ), aeval y₀' W ≠ 0 →
        ∀ A₁ : ValidA₁,
          let h := mem_goldnerPartitions_iff.mp (hValid A₁.1 A₁.2).1
          let d := compData A₁
          let _ := d.lo₁
          let _ := d.lo₂
          let F₁ := ratMapFiber ℂ
            (PuncturedConfigSpace.discPoly (Rest (Option A₁.1) (some ⟨i₁, h.1⟩)
              (some ⟨i₂, h.2.1⟩) none))
            (crossRatioNumMap (some ⟨i₁, h.1⟩) (some ⟨i₂, h.2.1⟩) none d.eU₁ d.eS₁)
            (crossRatioDenMap (some ⟨i₁, h.1⟩) (some ⟨i₂, h.2.1⟩) none d.eU₁ d.eS₁)
            (y₀' ∘ d.idx₁)
          let F₂ := ratMapFiber ℂ
            (PuncturedConfigSpace.discPoly (Rest (Option (A₁.1ᶜ : Finset I)) none
              (some ⟨i₃, Finset.mem_compl.mpr h.2.2.1⟩)
              (some ⟨i₄, Finset.mem_compl.mpr h.2.2.2.1⟩)))
            (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr h.2.2.1⟩)
              (some ⟨i₄, Finset.mem_compl.mpr h.2.2.2.1⟩) d.eU₂ d.eS₂)
            (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr h.2.2.1⟩)
              (some ⟨i₄, Finset.mem_compl.mpr h.2.2.2.1⟩) d.eU₂ d.eS₂)
            (y₀' ∘ d.idx₂)
          F₁.Finite ∧
          F₁.ncard = crossRatioDegree (Option A₁.1) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁.1) ∧
          (∀ u ∈ F₁, (TauCeti.jacobiMatrixAt (ratMapClearedPoly
            (crossRatioNumMap (some ⟨i₁, h.1⟩) (some ⟨i₂, h.2.1⟩) none d.eU₁ d.eS₁)
            (crossRatioDenMap (some ⟨i₁, h.1⟩) (some ⟨i₂, h.2.1⟩) none d.eU₁ d.eS₁)
            (y₀' ∘ d.idx₁)) u).det ≠ 0) ∧
          F₂.Finite ∧
          F₂.ncard = crossRatioDegree (Option (A₁.1ᶜ : Finset I))
            (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁.1) ∧
          (∀ v ∈ F₂, (TauCeti.jacobiMatrixAt (ratMapClearedPoly
            (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr h.2.2.1⟩)
              (some ⟨i₄, Finset.mem_compl.mpr h.2.2.2.1⟩) d.eU₂ d.eS₂)
            (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr h.2.2.1⟩)
              (some ⟨i₄, Finset.mem_compl.mpr h.2.2.2.1⟩) d.eU₂ d.eS₂)
            (y₀' ∘ d.idx₂)) v).det ≠ 0) := by
  let U' : Finset (Finset I) := U.erase {i₁, i₂, i₃, i₄}
  have h1 (A₁ : ValidA₁) := by
    let h := mem_goldnerPartitions_iff.mp (hValid A₁.1 A₁.2).1
    let d := compData A₁
    let _ := d.lo₁
    exact exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq
      (i₀ := (some ⟨i₁, h.1⟩ : Option A₁.1)) (i₁ := some ⟨i₂, h.2.1⟩) (i₂ := none)
      (fun hEq ↦ h12 (congrArg Subtype.val (Option.some.inj hEq)))
      (Option.some_ne_none _) (Option.some_ne_none _) d.eU₁ d.eS₁
  have h2 (A₁ : ValidA₁) := by
    let h := mem_goldnerPartitions_iff.mp (hValid A₁.1 A₁.2).1
    let d := compData A₁
    let _ := d.lo₂
    exact exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq
      (i₀ := (none : Option (A₁.1ᶜ : Finset I)))
      (i₁ := some ⟨i₃, Finset.mem_compl.mpr h.2.2.1⟩)
      (i₂ := some ⟨i₄, Finset.mem_compl.mpr h.2.2.2.1⟩)
      (Option.some_ne_none _).symm (Option.some_ne_none _).symm
      (fun hEq ↦ h34 (congrArg Subtype.val (Option.some.inj hEq))) d.eU₂ d.eS₂
  let W_part (A₁ : ValidA₁) : MvPolynomial U' ℚ :=
    rename (compData A₁).idx₁ (h1 A₁).choose * rename (compData A₁).idx₂ (h2 A₁).choose
  refine ⟨∏ A₁ : ValidA₁, W_part A₁, Finset.prod_ne_zero_iff.mpr fun A₁ _ ↦ mul_ne_zero
    (fun h0 ↦ (h1 A₁).choose_spec.1 (rename_injective _ (compData A₁).hidx₁_inj
      (h0.trans (map_zero _).symm)))
    (fun h0 ↦ (h2 A₁).choose_spec.1 (rename_injective _ (compData A₁).hidx₂_inj
      (h0.trans (map_zero _).symm))),
    fun y₀' hyW A₁ ↦ ?_⟩
  rw [map_prod] at hyW
  have hpart_ne := Finset.prod_ne_zero_iff.mp hyW A₁ (Finset.mem_univ A₁)
  simp only [W_part, map_mul, aeval_rename, mul_ne_zero_iff] at hpart_ne
  obtain ⟨hfin₁, hcard₁, hjac₁⟩ := (h1 A₁).choose_spec.2 ℂ (y₀' ∘ (compData A₁).idx₁) hpart_ne.1
  obtain ⟨hfin₂, hcard₂, hjac₂⟩ := (h2 A₁).choose_spec.2 ℂ (y₀' ∘ (compData A₁).idx₂) hpart_ne.2
  exact ⟨hfin₁, hcard₁, hjac₁, hfin₂, hcard₂, hjac₂⟩

end ComponentData

/-! ### 4. Fiber disjointness, ultrametric covering, and finite `ncard` summation -/

section FiberPartition

private lemma ncard_biUnion_finset {α β : Type*}
    (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    have hdisj' : Disjoint (f a) (⋃ b ∈ s, f b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun h ↦ ha (h ▸ hb)
    have hfin_u : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj' (hfin a (Finset.mem_insert_self a s)) hfin_u,
      ih (fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb))
        (hdisj.subset (Finset.subset_insert a s))]

private lemma goldnerLiftedFiber_mem_iff_orderTop_pos {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)] {U : Finset (Finset I)} {A₁ : Finset I}
    {eU : Rest I i₁ i₃ i₄ ≃ U} {eS : ∀ S : U, Fin 4 ≃ S.1} {y₀ : U → ℂ}
    {x : Rest I i₁ i₃ i₄ → HahnSeries ℚ ℂ}
    (hx : x ∈ goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀) (r : Rest I i₁ i₃ i₄) :
    r.1 ∈ A₁ ↔ 0 < (x r).orderTop := by
  have hx' := (mem_goldnerLiftedFiber_iff_orderTop h12 h23 h24).mp hx
  constructor
  · intro hrA
    by_cases h2 : r.1 = i₂
    · rw [show r = ⟨i₂, h12.symm, h23, h24⟩ from Subtype.ext h2, hx'.2.1,
        HahnSeries.orderTop_single one_ne_zero]
      exact WithTop.coe_lt_coe.mpr zero_lt_one
    · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) (hx'.2.2.1 r hrA h2).1
  · intro hpos
    by_contra hrA
    obtain ⟨hord, hc0, -⟩ := hx'.2.2.2.2.1 r (Finset.mem_compl.mpr hrA)
    have h0 := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg hord).mpr hc0
    exact (lt_irrefl 0) (h0 ▸ hpos)

private lemma goldnerLiftedFiber_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)] {U : Finset (Finset I)}
    {eU : Rest I i₁ i₃ i₄ ≃ U} {eS : ∀ S : U, Fin 4 ≃ S.1} {y₀ : U → ℂ}
    {A₁ A₁' : Finset I}
    (hA₁ : A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄) (hA₁' : A₁' ∈ goldnerPartitions U i₁ i₂ i₃ i₄)
    (hne : A₁ ≠ A₁') :
    Disjoint (goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀)
      (goldnerLiftedFiber h12 h23 h24 A₁' eU eS y₀) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨h1, -, h3, h4, -⟩ := mem_goldnerPartitions_iff.mp hA₁
  obtain ⟨h1', -, h3', h4', -⟩ := mem_goldnerPartitions_iff.mp hA₁'
  apply hne; ext i
  by_cases hi1 : i = i₁
  · subst hi1; simp [h1, h1']
  · by_cases hi3 : i = i₃
    · subst hi3; simp [h3, h3']
    · by_cases hi4 : i = i₄
      · subst hi4; simp [h4, h4']
      · let r : Rest I i₁ i₃ i₄ := ⟨i, hi1, hi3, hi4⟩
        exact (goldnerLiftedFiber_mem_iff_orderTop_pos h12 h23 h24 hx r).trans
          (goldnerLiftedFiber_mem_iff_orderTop_pos h12 h23 h24 hx' r).symm

private lemma injOn_image_of_factor_hahnRes {I α : Type*} [DecidableEq I] [DecidableEq α]
    {U : Finset (Finset I)} {S₁ : Finset I} (eS : ∀ S : U, Fin 4 ≃ S.1)
    {y₀' : ↥(U.erase S₁) → ℂ}
    (hy01 : ∀ S, y₀' S ≠ 0 ∧ y₀' S ≠ 1)
    (hanh : ∀ S T, S ≠ T → ¬ anharmonicRel (y₀' S) (y₀' T))
    {p : I → OnePoint (HahnSeries ℚ ℂ)}
    (hcr : ∀ S : ↥(U.erase S₁),
      OnePoint.crossRatio
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 0).1)
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 1).1)
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 2).1)
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 3).1) =
        ((HahnSeries.C (y₀' S) : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)))
    (φ : I → α) (g : PGL(2, HahnSeries ℚ ℂ)) (h : α → OnePoint ℂ)
    (hh : Function.Injective h) (hfac : ∀ i : I, hahnRes (g • p i) = h (φ i))
    {F : Finset (Finset I)} (hF_sub : F ⊆ U.erase S₁)
    (hF_inj : ∀ S ∈ F, Set.InjOn φ S) :
    Set.InjOn (Finset.image φ) (F : Set (Finset I)) := by
  classical
  intro S hSF T hTF hImg
  by_contra hST
  have hS_er : S ∈ U.erase S₁ := hF_sub hSF
  have hT_er : T ∈ U.erase S₁ := hF_sub hTF
  let SU : U := ⟨S, Finset.mem_of_mem_erase hS_er⟩
  let TU : U := ⟨T, Finset.mem_of_mem_erase hT_er⟩
  let eA : Fin 4 ≃ ↥(S.image φ) := Equiv.ofBijective
    (fun k ↦ ⟨φ (eS SU k).1, Finset.mem_image_of_mem φ (eS SU k).2⟩)
    ⟨fun a b hab ↦ (eS SU).injective (Subtype.ext
        (hF_inj S hSF (eS SU a).2 (eS SU b).2 (congrArg Subtype.val hab))),
     fun y ↦ by
       obtain ⟨x, hxS, hxy⟩ := Finset.mem_image.mp y.2
       obtain ⟨k, hk⟩ := (eS SU).surjective ⟨x, hxS⟩
       exact ⟨k, Subtype.ext (by dsimp only; rw [hk]; exact hxy)⟩⟩
  let eB : Fin 4 ≃ ↥(S.image φ) := Equiv.ofBijective
    (fun k ↦ ⟨φ (eS TU k).1, hImg ▸ Finset.mem_image_of_mem φ (eS TU k).2⟩)
    ⟨fun a b hab ↦ (eS TU).injective (Subtype.ext
        (hF_inj T hTF (eS TU a).2 (eS TU b).2 (congrArg Subtype.val hab))),
     fun y ↦ by
       have hyT : y.1 ∈ T.image φ := hImg ▸ y.2
       obtain ⟨x, hxT, hxy⟩ := Finset.mem_image.mp hyT
       obtain ⟨k, hk⟩ := (eS TU).surjective ⟨x, hxT⟩
       exact ⟨k, Subtype.ext (by dsimp only; rw [hk]; exact hxy)⟩⟩
  let σ : Equiv.Perm (Fin 4) := eB.trans eA.symm
  have hσ_val (k : Fin 4) : φ (eS SU (σ k)).1 = φ (eS TU k).1 :=
    congrArg Subtype.val (eA.apply_symm_apply (eB k))
  let q : Fin 4 → OnePoint ℂ := fun k ↦ h (φ (eS SU k).1)
  have hq_inj : Function.Injective q := fun a b hab ↦
    eA.injective (Subtype.ext (hh hab))
  have hq_cr : OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) =
      (y₀' ⟨S, hS_er⟩ : OnePoint ℂ) := by
    have h01 : hahnRes (g • p (eS SU 0).1) ≠ hahnRes (g • p (eS SU 1).1) := by
      rw [hfac, hfac]; exact hq_inj.ne (by decide)
    have h02 : hahnRes (g • p (eS SU 0).1) ≠ hahnRes (g • p (eS SU 2).1) := by
      rw [hfac, hfac]; exact hq_inj.ne (by decide)
    have h12 : hahnRes (g • p (eS SU 1).1) ≠ hahnRes (g • p (eS SU 2).1) := by
      rw [hfac, hfac]; exact hq_inj.ne (by decide)
    calc OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3)
        = OnePoint.crossRatio (hahnRes (g • p (eS SU 0).1)) (hahnRes (g • p (eS SU 1).1))
            (hahnRes (g • p (eS SU 2).1)) (hahnRes (g • p (eS SU 3).1)) := by simp [q, hfac]
      _ = hahnRes (OnePoint.crossRatio (g • p (eS SU 0).1) (g • p (eS SU 1).1)
            (g • p (eS SU 2).1) (g • p (eS SU 3).1)) :=
          (hahnRes_crossRatio_of_pairwise_ne h01 h02 h12 _).symm
      _ = hahnRes (OnePoint.crossRatio (p (eS SU 0).1) (p (eS SU 1).1)
            (p (eS SU 2).1) (p (eS SU 3).1)) := by rw [OnePoint.crossRatio_smul]
      _ = (y₀' ⟨S, hS_er⟩ : OnePoint ℂ) := by rw [hcr ⟨S, hS_er⟩, hahnRes_C]
  have hq_σ_cr : OnePoint.crossRatio (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)) =
      (y₀' ⟨T, hT_er⟩ : OnePoint ℂ) := by
    have hpt (k : Fin 4) : q (σ k) = hahnRes (g • p (eS TU k).1) := by
      rw [hfac]; exact congrArg h (hσ_val k)
    have h01 : hahnRes (g • p (eS TU 0).1) ≠ hahnRes (g • p (eS TU 1).1) := by
      rw [← hpt 0, ← hpt 1]; exact hq_inj.ne (σ.injective.ne (by decide))
    have h02 : hahnRes (g • p (eS TU 0).1) ≠ hahnRes (g • p (eS TU 2).1) := by
      rw [← hpt 0, ← hpt 2]; exact hq_inj.ne (σ.injective.ne (by decide))
    have h12 : hahnRes (g • p (eS TU 1).1) ≠ hahnRes (g • p (eS TU 2).1) := by
      rw [← hpt 1, ← hpt 2]; exact hq_inj.ne (σ.injective.ne (by decide))
    calc OnePoint.crossRatio (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3))
        = OnePoint.crossRatio (hahnRes (g • p (eS TU 0).1)) (hahnRes (g • p (eS TU 1).1))
            (hahnRes (g • p (eS TU 2).1)) (hahnRes (g • p (eS TU 3).1)) := by
          rw [hpt 0, hpt 1, hpt 2, hpt 3]
      _ = hahnRes (OnePoint.crossRatio (g • p (eS TU 0).1) (g • p (eS TU 1).1)
            (g • p (eS TU 2).1) (g • p (eS TU 3).1)) :=
          (hahnRes_crossRatio_of_pairwise_ne h01 h02 h12 _).symm
      _ = hahnRes (OnePoint.crossRatio (p (eS TU 0).1) (p (eS TU 1).1)
            (p (eS TU 2).1) (p (eS TU 3).1)) := by rw [OnePoint.crossRatio_smul]
      _ = (y₀' ⟨T, hT_er⟩ : OnePoint ℂ) := by rw [hcr ⟨T, hT_er⟩, hahnRes_C]
  obtain ⟨w, hw_cr, hw_rel⟩ := crossRatio_perm_anharmonicRel q
    (hy01 ⟨S, hS_er⟩).1 (hy01 ⟨S, hS_er⟩).2 hq_cr σ
  have hw_eq : w = y₀' ⟨T, hT_er⟩ := OnePoint.coe_injective (hw_cr.symm.trans hq_σ_cr)
  exact hanh ⟨T, hT_er⟩ ⟨S, hS_er⟩ (fun hEq ↦ hST (congrArg Subtype.val hEq).symm)
    (hw_eq ▸ hw_rel)

private lemma goldnerLiftedFiber_cover {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)]
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4) (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (eU : Rest I i₁ i₃ i₄ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (heU_i₂ : eU ⟨i₂, h12.symm, h23, h24⟩ = ⟨{i₁, i₂, i₃, i₄}, hS₁⟩)
    (heS_S₁ : (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 0).1 = i₁ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 1).1 = i₃ ∧
      (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 2).1 = i₄ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 3).1 = i₂)
    {y₀' : ↥(U.erase {i₁, i₂, i₃, i₄}) → ℂ} {y₀ : U → ℂ}
    (hy₀ : ∀ S : ↥(U.erase {i₁, i₂, i₃, i₄}),
      y₀ ⟨S.1, Finset.mem_of_mem_erase S.2⟩ = y₀' S)
    (hy01 : ∀ S, y₀' S ≠ 0 ∧ y₀' S ≠ 1)
    (hanh : ∀ S T, S ≠ T → ¬ anharmonicRel (y₀' S) (y₀' T))
    (hover : ∀ (p : I → OnePoint (HahnSeries ℚ ℂ)), Function.Injective p →
      (∀ S : ↥(U.erase {i₁, i₂, i₃, i₄}),
        OnePoint.crossRatio
          (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 0).1)
          (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 1).1)
          (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 2).1)
          (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 3).1) =
          ((HahnSeries.C (y₀' S) : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ))) →
      ∀ π ∈ partitionTree p,
        (separatedSubset (U.erase {i₁, i₂, i₃, i₄}) π).card ≤ π.card - 3)
    {x : Rest I i₁ i₃ i₄ → HahnSeries ℚ ℂ}
    (hx : x ∈ ratMapFiber (HahnSeries ℚ ℂ) (PuncturedConfigSpace.discPoly (Rest I i₁ i₃ i₄))
      (crossRatioNumMap i₁ i₃ i₄ eU eS) (crossRatioDenMap i₁ i₃ i₄ eU eS)
      (goldnerTargetHahn i₂ eU y₀)) :
    ∃ A₁ ∈ (goldnerPartitions U i₁ i₂ i₃ i₄).filter (fun A₁ ↦
        (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
        (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2),
      x ∈ goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀ := by
  classical
  let S₁ : Finset I := {i₁, i₂, i₃, i₄}
  let U' : Finset (Finset I) := U.erase S₁
  let r_i₂ : Rest I i₁ i₃ i₄ := ⟨i₂, h12.symm, h23, h24⟩
  let t : HahnSeries ℚ ℂ := HahnSeries.single (1 : ℚ) (1 : ℂ)
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let px : PuncturedConfigSpace (HahnSeries ℚ ℂ) (Rest I i₁ i₃ i₄) :=
    ⟨x, (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff x).mp hx.1⟩
  let p : I → OnePoint (HahnSeries ℚ ℂ) := GenusZeroModuli.gaugeConfig i₁ i₃ i₄ px
  have hp : Function.Injective p := (GenusZeroModuli.gaugeConfig i₁ i₃ i₄ px).injective
  have hp1 : p i₁ = ((0 : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) :=
    GenusZeroModuli.gaugeConfig_apply_zero i₁ i₃ i₄ px
  have hp3 : p i₃ = ((1 : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) :=
    GenusZeroModuli.gaugeConfig_apply_one h13 px
  have hp4 : p i₄ = ∞ := GenusZeroModuli.gaugeConfig_apply_two h14 h34 px
  have hp_rest (r : Rest I i₁ i₃ i₄) : p r.1 = (x r : OnePoint (HahnSeries ℚ ℂ)) :=
    GenusZeroModuli.gaugeConfig_apply_rest i₁ i₃ i₄ px r
  have hcr_all (r : Rest I i₁ i₃ i₄) :
      OnePoint.crossRatio (p (eS (eU r) 0).1) (p (eS (eU r) 1).1)
        (p (eS (eU r) 2).1) (p (eS (eU r) 3).1) =
        (goldnerTargetHahn i₂ eU y₀ r : OnePoint (HahnSeries ℚ ℂ)) := by
    have he_ne (m n : Fin 4) (hmn : m ≠ n) : (eS (eU r) m).1 ≠ (eS (eU r) n).1 :=
      fun h ↦ hmn ((eS (eU r)).injective (Subtype.ext h))
    rw [← (hx.2 r).2, crossRatioNumMap_apply, crossRatioDenMap_apply]
    exact (GenusZeroModuli.aeval_crossRatioNumPoly_div_denPoly_eq_crossRatio h13 h14 h34 px
      (he_ne 0 1 (by decide)) (he_ne 0 2 (by decide))
      (he_ne 1 2 (by decide)) (he_ne 2 3 (by decide))).symm
  have hp2 : p i₂ = (t : OnePoint (HahnSeries ℚ ℂ)) := by
    have h := hcr_all r_i₂
    rw [heU_i₂, heS_S₁.1, heS_S₁.2.1, heS_S₁.2.2.1, heS_S₁.2.2.2, hp1, hp3, hp4,
      OnePoint.crossRatio_zero_one_infty, goldnerTargetHahn_apply, ite_eq_left rfl] at h
    exact h
  have hxr2 : x r_i₂ = t := OnePoint.coe_injective ((hp_rest r_i₂).symm.trans hp2)
  have hcr_U' (S : U') :
      OnePoint.crossRatio
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 0).1)
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 1).1)
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 2).1)
        (p (eS ⟨S.1, Finset.mem_of_mem_erase S.2⟩ 3).1) =
        ((HahnSeries.C (y₀' S) : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) := by
    let SU : U := ⟨S.1, Finset.mem_of_mem_erase S.2⟩
    let r := eU.symm SU
    have hr_ne2 : r.1 ≠ i₂ := fun h2 ↦ by
      have hEq : S.1 = S₁ := congrArg Subtype.val
        ((eU.apply_symm_apply SU).symm.trans ((congrArg eU (Subtype.ext h2 : r = r_i₂)).trans
          heU_i₂))
      exact (Finset.mem_erase.mp S.2).1 hEq
    have h := hcr_all r
    rw [eU.apply_symm_apply SU, goldnerTargetHahn_apply, ite_eq_right hr_ne2,
      eU.apply_symm_apply SU, hy₀ S] at h
    exact h
  have hU_res : ∀ S ∈ U', ∀ e : Fin 4 ≃ S, ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧
      hahnRes (OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3))) =
        (z : OnePoint ℂ) := by
    intro S hS e
    let SU : U := ⟨S, Finset.mem_of_mem_erase hS⟩
    have heS_ne (m n : Fin 4) (hmn : m ≠ n) : (eS SU m).1 ≠ (eS SU n).1 :=
      fun h ↦ hmn ((eS SU).injective (Subtype.ext h))
    obtain ⟨g, hg0, hg1, hg2⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty
      (hp.ne (heS_ne 0 1 (by decide))) (hp.ne (heS_ne 0 2 (by decide)))
      (hp.ne (heS_ne 1 2 (by decide)))
    have hg3 : g • p (eS SU 3).1 =
        ((HahnSeries.C (y₀' ⟨S, hS⟩) : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) := by
      rw [← OnePoint.crossRatio_eq_smul _ hg0 hg1 hg2, hcr_U' ⟨S, hS⟩]
    let q : Fin 4 → OnePoint ℂ := fun k ↦ hahnRes (g • p (eS SU k).1)
    have hq0 : q 0 = (0 : ℂ) := by simp [q, hg0]
    have hq1 : q 1 = (1 : ℂ) := by simp [q, hg1]
    have hq2 : q 2 = ∞ := by simp [q, hg2]
    have hq3 : q 3 = (y₀' ⟨S, hS⟩ : OnePoint ℂ) := by
      change hahnRes (g • p (eS SU 3).1) = _; rw [hg3, hahnRes_C]
    obtain ⟨hz0, hz1⟩ := hy01 ⟨S, hS⟩
    have hq_inj : Function.Injective q := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        simp [hq0, hq1, hq2, hq3, hz0, hz1, hz0.symm, hz1.symm] at hab ⊢
    let σ : Equiv.Perm (Fin 4) := e.trans (eS SU).symm
    have hσ_eq (k : Fin 4) : (eS SU (σ k)).1 = (e k).1 :=
      congrArg Subtype.val ((eS SU).apply_symm_apply (e k))
    have hq_cr : OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) = (y₀' ⟨S, hS⟩ : OnePoint ℂ) := by
      rw [hq0, hq1, hq2, hq3, OnePoint.crossRatio_zero_one_infty]
    obtain ⟨w, hw_cr, _⟩ := crossRatio_perm_anharmonicRel q hz0 hz1 hq_cr σ
    have hw_res : hahnRes (OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3))) =
        (w : OnePoint ℂ) := by
      have h01 : hahnRes (g • p (e 0)) ≠ hahnRes (g • p (e 1)) := by
        rw [← hσ_eq 0, ← hσ_eq 1]; exact hq_inj.ne (σ.injective.ne (by decide))
      have h02 : hahnRes (g • p (e 0)) ≠ hahnRes (g • p (e 2)) := by
        rw [← hσ_eq 0, ← hσ_eq 2]; exact hq_inj.ne (σ.injective.ne (by decide))
      have h12 : hahnRes (g • p (e 1)) ≠ hahnRes (g • p (e 2)) := by
        rw [← hσ_eq 1, ← hσ_eq 2]; exact hq_inj.ne (σ.injective.ne (by decide))
      calc hahnRes (OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3)))
          = hahnRes (OnePoint.crossRatio (g • p (e 0)) (g • p (e 1)) (g • p (e 2)) (g • p (e 3))) :=
            by rw [OnePoint.crossRatio_smul]
        _ = OnePoint.crossRatio (hahnRes (g • p (e 0))) (hahnRes (g • p (e 1)))
              (hahnRes (g • p (e 2))) (hahnRes (g • p (e 3))) :=
            hahnRes_crossRatio_of_pairwise_ne h01 h02 h12 _
        _ = OnePoint.crossRatio (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)) := by
            simp [q, hσ_eq]
        _ = (w : OnePoint ℂ) := hw_cr
    have hw0 : w ≠ 0 := fun h0 ↦ by
      rw [h0] at hw_cr
      exact hq_inj.ne (σ.injective.ne (by decide : (3 : Fin 4) ≠ 0))
        (OnePoint.crossRatio_eq_zero_iff.mp hw_cr).2
    have hw1 : w ≠ 1 := fun h1 ↦ by
      rw [h1] at hw_cr
      exact hq_inj.ne (σ.injective.ne (by decide : (3 : Fin 4) ≠ 1))
        (OnePoint.crossRatio_eq_one_iff.mp hw_cr).2
    exact ⟨w, hw0, hw1, hw_res⟩
  have hU_bound : ∀ π ∈ partitionTree p, (separatedSubset U' π).card ≤ π.card - 3 :=
    hover p hp hcr_U'
  obtain ⟨-, ⟨hi₁_A₁, hi₂_A₁, hi₃_A₂, hi₄_A₂⟩, hno2, ⟨hF₁_card, hF₂_card, -, -⟩,
    ⟨hcoord_A₂, hinj_A₂⟩, ⟨hcoord_A₁, hinj_A₁⟩⟩ :=
    ultrametric_specialization_dichotomy hp h12 h13 h14 h24 h34 hp1 hp2 hp3 hp4
      hU_card hU_four hS₁ hU_res hU_bound
  let A₁ : Finset I := Finset.univ.filter fun i ↦ hahnRes (p i) = (0 : ℂ)
  let f_bot : I → OnePoint ℂ := fun i ↦ hahnRes (OnePoint.crossRatio (p i₁) (p i₂) (p i₄) (p i))
  have hf_bot_A₁ (i : I) (hi : i ∈ A₁) :
      ∃ u : HahnSeries ℚ ℂ, p i = ((t * u : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) ∧
        0 ≤ u.orderTop ∧ (i ≠ i₁ → u.coeff 0 ≠ 0) ∧ f_bot i = (u.coeff 0 : OnePoint ℂ) := by
    obtain ⟨u, hpi, hu_ord, hu0⟩ := hcoord_A₁ i hi
    refine ⟨u, hpi, hu_ord, hu0, ?_⟩
    simp only [f_bot, hp1, hp2, hp4, hpi]
    rw [OnePoint.crossRatio_coe_coe_infty_coe ht_ne.symm, sub_zero, sub_zero,
      mul_div_cancel_left₀ u ht_ne, hahnRes_coe_of_nonneg hu_ord]
  have hf_bot_A₂ (i : I) (hi : i ∈ A₁ᶜ) : f_bot i = ∞ := by
    by_cases hi4 : i = i₄
    · subst hi4; simp [f_bot]
    · obtain ⟨z, hpi, hz_ord, hz0⟩ := hcoord_A₂ i hi hi4
      have hz_eq0 := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg hz_ord).mpr hz0
      have ht_inv : t⁻¹ = HahnSeries.single (-1 : ℚ) (1 : ℂ) :=
        (eq_inv_of_mul_eq_one_left (by simp [t, HahnSeries.single_mul_single] :
          HahnSeries.single (-1 : ℚ) (1 : ℂ) * t = 1)).symm
      simp only [f_bot, hp1, hp2, hp4, hpi]
      rw [OnePoint.crossRatio_coe_coe_infty_coe ht_ne.symm, sub_zero, sub_zero]
      refine hahnRes_coe_of_neg ?_
      rw [div_eq_mul_inv, HahnSeries.orderTop_mul, hz_eq0, zero_add, ht_inv,
        HahnSeries.orderTop_single one_ne_zero]
      exact WithTop.coe_lt_coe.mpr (by norm_num)
  obtain ⟨g_bot, hgb1, hgb2, hgb4⟩ :=
    OnePoint.exists_pgl_smul_eq_zero_one_infty (hp.ne h12) (hp.ne h14) (hp.ne h24)
  let h₁ : Option A₁ → OnePoint ℂ
    | some a => f_bot a.1
    | none => ∞
  have hh₁_inj : Function.Injective h₁ := by
    rintro (_ | a) (_ | b) hEq
    · rfl
    · obtain ⟨u, -, -, -, hfu⟩ := hf_bot_A₁ b.1 b.2
      exact absurd (hfu.symm.trans hEq.symm) (OnePoint.coe_ne_infty _)
    · obtain ⟨u, -, -, -, hfu⟩ := hf_bot_A₁ a.1 a.2
      exact absurd (hfu.symm.trans hEq) (OnePoint.coe_ne_infty _)
    · exact congrArg some (Subtype.ext (hinj_A₁ a.2 b.2 hEq))
  have hfac₁ (i : I) : hahnRes (g_bot • p i) = h₁ (mapToOne A₁ i) := by
    rw [← OnePoint.crossRatio_eq_smul (p i) hgb1 hgb2 hgb4]
    by_cases hi : i ∈ A₁
    · simp [mapToOne_of_mem hi, h₁, f_bot]
    · rw [mapToOne_of_notMem hi]; exact hf_bot_A₂ i (Finset.mem_compl.mpr hi)
  have hinj_split₁ : Set.InjOn (Finset.image (mapToOne A₁)) (splitFilterOne U S₁ A₁) :=
    injOn_image_of_factor_hahnRes eS hy01 hanh hcr_U' (mapToOne A₁) g_bot h₁ hh₁_inj hfac₁
      (Finset.filter_subset _ _) fun S hS ↦
        injOn_mapToOne_of_card_inter (hU_four S (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp hS).1)) (Finset.mem_filter.mp hS).2
  let h₂ : Option (A₁ᶜ : Finset I) → OnePoint ℂ
    | some a => hahnRes (p a.1)
    | none => (0 : ℂ)
  have hh₂_inj : Function.Injective h₂ := by
    rintro (_ | a) (_ | b) hEq
    · rfl
    · have hb : b.1 ∉ A₁ := Finset.mem_compl.mp b.2
      exact absurd (by simpa [A₁] using hEq.symm : b.1 ∈ A₁) hb
    · have ha : a.1 ∉ A₁ := Finset.mem_compl.mp a.2
      exact absurd (by simpa [A₁] using hEq : a.1 ∈ A₁) ha
    · exact congrArg some (Subtype.ext (hinj_A₂ a.2 b.2 hEq))
  have hfac₂ (i : I) : hahnRes ((1 : PGL(2, HahnSeries ℚ ℂ)) • p i) = h₂ (mapToTwo A₁ i) := by
    rw [one_smul]
    by_cases hi : i ∈ A₁
    · rw [mapToTwo_eq_none_of_mem hi]; exact (Finset.mem_filter.mp hi).2
    · rw [mapToTwo_of_notMem_left hi]
  have hinj_split₂ : Set.InjOn (Finset.image (mapToTwo A₁)) (splitFilterTwo U S₁ A₁) :=
    injOn_image_of_factor_hahnRes eS hy01 hanh hcr_U' (mapToTwo A₁) 1 h₂ hh₂_inj hfac₂
      (Finset.filter_subset _ _) fun S hS ↦
        injOn_mapToTwo_of_card_inter (hU_four S (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp hS).1)) (Finset.mem_filter.mp hS).2
  have hA₁_valid : A₁ ∈ (goldnerPartitions U i₁ i₂ i₃ i₄).filter (fun A₁ ↦
      (splitSubsetsOne U S₁ A₁).card = A₁.card - 2 ∧
      (splitSubsetsTwo U S₁ A₁).card = A₁ᶜ.card - 2) := by
    refine Finset.mem_filter.mpr ⟨mem_goldnerPartitions_iff.mpr
      ⟨hi₁_A₁, hi₂_A₁, Finset.mem_compl.mp hi₃_A₂, Finset.mem_compl.mp hi₄_A₂, hno2⟩, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj_split₁, hF₁_card]
    · rw [Finset.card_image_of_injOn hinj_split₂, hF₂_card]
  have hf_bot_i₂ : f_bot i₂ = (1 : ℂ) := by
    simp [f_bot, OnePoint.crossRatio_fourth_eq_second (hp.ne h12) (hp.ne h14) (hp.ne h24)]
  have hhr_i₃ : hahnRes (p i₃) = (1 : ℂ) := by rw [hp3, hahnRes_one]
  refine ⟨A₁, hA₁_valid, (mem_goldnerLiftedFiber_iff h12 h23 h24).mpr
    ⟨hx, hxr2, ?_, ?_, ?_, ?_⟩⟩
  · intro r hrA hr2
    obtain ⟨u, hpi, hu_ord, hu0, hfu⟩ := hf_bot_A₁ r.1 hrA
    have hxr : x r = t * u := OnePoint.coe_injective ((hp_rest r).symm.trans hpi)
    refine ⟨⟨u, hu_ord⟩, hxr, hu0 r.2.1, fun hu1 ↦ hr2 (hinj_A₁ hrA hi₂_A₁ ?_)⟩
    change f_bot r.1 = f_bot i₂
    rw [hfu, hu1, hf_bot_i₂]
  · intro r r' hrA _ hr'A _ hne hEq
    obtain ⟨u, hpi, _, _, hfu⟩ := hf_bot_A₁ r.1 hrA
    obtain ⟨u', hpi', _, _, hfu'⟩ := hf_bot_A₁ r'.1 hr'A
    have hxr : x r = t * u := OnePoint.coe_injective ((hp_rest r).symm.trans hpi)
    have hxr' : x r' = t * u' := OnePoint.coe_injective ((hp_rest r').symm.trans hpi')
    have hc1 : (x r).coeff 1 = u.coeff 0 := by
      rw [hxr]; simpa [t] using HahnSeries.coeff_single_mul (a := (1 : ℚ)) (b := (1 : ℚ))
        (r := (1 : ℂ)) (x := u)
    have hc1' : (x r').coeff 1 = u'.coeff 0 := by
      rw [hxr']; simpa [t] using HahnSeries.coeff_single_mul (a := (1 : ℚ)) (b := (1 : ℚ))
        (r := (1 : ℂ)) (x := u')
    refine hne (Subtype.ext (hinj_A₁ hrA hr'A ?_))
    change f_bot r.1 = f_bot r'.1
    rw [hfu, hfu', ← hc1, ← hc1', hEq]
  · intro r hrA₂
    obtain ⟨z, hpi, hz_ord, hz0⟩ := hcoord_A₂ r.1 hrA₂ r.2.2.2
    have hxz : x r = z := OnePoint.coe_injective ((hp_rest r).symm.trans hpi)
    subst hxz
    refine ⟨hz_ord, hz0, fun hx1 ↦ r.2.2.1 (hinj_A₂ hrA₂ hi₃_A₂ ?_)⟩
    change hahnRes (p r.1) = hahnRes (p i₃)
    rw [hp_rest r, hahnRes_coe_of_nonneg hz_ord, hx1, hhr_i₃]
  · intro r r' hrA₂ hr'A₂ hne hEq
    obtain ⟨z, hpi, hz_ord, _⟩ := hcoord_A₂ r.1 hrA₂ r.2.2.2
    obtain ⟨z', hpi', hz'_ord, _⟩ := hcoord_A₂ r'.1 hr'A₂ r'.2.2.2
    have hxz : x r = z := OnePoint.coe_injective ((hp_rest r).symm.trans hpi)
    have hxz' : x r' = z' := OnePoint.coe_injective ((hp_rest r').symm.trans hpi')
    exact hne (Subtype.ext (hinj_A₂ hrA₂ hr'A₂ (by
      change hahnRes (p r.1) = hahnRes (p r'.1)
      rw [hp_rest r, hp_rest r', hahnRes_coe_of_nonneg (hxz ▸ hz_ord),
        hahnRes_coe_of_nonneg (hxz' ▸ hz'_ord), hEq])))

end FiberPartition

/-! ### 5. Goldner's boundary recursion -/

section MainTheorems

private lemma ncard_goldnerLiftedFiber_eq {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4)
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (eU : Rest I i₁ i₃ i₄ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (heU_i₂ : eU ⟨i₂, h12.symm, h23, h24⟩ = ⟨{i₁, i₂, i₃, i₄}, hS₁⟩)
    (heS_S₁ : (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 0).1 = i₁ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 1).1 = i₃ ∧
      (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 2).1 = i₄ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 3).1 = i₂)
    [LinearOrder (Rest I i₁ i₃ i₄)]
    {A₁ : Finset I} (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁)
    (hno2 : ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2)
    (hU₁_card : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2)
    (hU₂_card : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2)
    (d : ValidCompData eS hi₁ hi₂ hi₃ hi₄)
    {y₀' : ↥(U.erase {i₁, i₂, i₃, i₄}) → ℂ} {y₀ : U → ℂ}
    (hy₀_eq : ∀ S : ↥(U.erase {i₁, i₂, i₃, i₄}),
      y₀ ⟨S.1, Finset.mem_of_mem_erase S.2⟩ = y₀' S)
    (hcomp :
      let _ := d.lo₁
      let _ := d.lo₂
      let F₁ := ratMapFiber ℂ
        (PuncturedConfigSpace.discPoly (Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none))
        (crossRatioNumMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none d.eU₁ d.eS₁)
        (crossRatioDenMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none d.eU₁ d.eS₁)
        (y₀' ∘ d.idx₁)
      let F₂ := ratMapFiber ℂ
        (PuncturedConfigSpace.discPoly (Rest (Option (A₁ᶜ : Finset I)) none
          (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)))
        (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) d.eU₂ d.eS₂)
        (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) d.eU₂ d.eS₂)
        (y₀' ∘ d.idx₂)
      F₁.Finite ∧
      F₁.ncard = crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) ∧
      (∀ u ∈ F₁, (TauCeti.jacobiMatrixAt (ratMapClearedPoly
        (crossRatioNumMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none d.eU₁ d.eS₁)
        (crossRatioDenMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none d.eU₁ d.eS₁)
        (y₀' ∘ d.idx₁)) u).det ≠ 0) ∧
      F₂.Finite ∧
      F₂.ncard = crossRatioDegree (Option (A₁ᶜ : Finset I))
        (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) ∧
      (∀ v ∈ F₂, (TauCeti.jacobiMatrixAt (ratMapClearedPoly
        (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) d.eU₂ d.eS₂)
        (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) d.eU₂ d.eS₂)
        (y₀' ∘ d.idx₂)) v).det ≠ 0)) :
    (goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀).ncard =
      crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) := by
  let _ := d.lo₁
  let _ := d.lo₂
  obtain ⟨hfin₁, hcard₁, hjac₁, hfin₂, hcard₂, hjac₂⟩ := hcomp
  obtain ⟨eBij⟩ := goldner_split_hensel_bijection h12 h13 h14 h23 h24 h34 hU_card hU_four hS₁
    hi₁ hi₂ hi₃ hi₄ hno2 hU₁_card hU₂_card eU eS heU_i₂ heS_S₁ d.eU₁ d.eU₂
    d.eS₁ d.eS₂ d.heS₁ d.heS₂ y₀ (y₀' ∘ d.idx₁) (y₀' ∘ d.idx₂)
    (fun S r₁ hEq ↦ by
      change y₀' (d.idx₁ r₁) = _
      rw [← hy₀_eq (d.idx₁ r₁)]
      exact congrArg y₀ (Subtype.ext (d.hidx₁_img S r₁ hEq)))
    (fun S r₂ hEq ↦ by
      change y₀' (d.idx₂ r₂) = _
      rw [← hy₀_eq (d.idx₂ r₂)]
      exact congrArg y₀ (Subtype.ext (d.hidx₂_img S r₂ hEq)))
    hjac₁ hjac₂
  have _ : Finite _ := hfin₁.to_subtype
  have _ : Finite _ := hfin₂.to_subtype
  rw [← Nat.card_coe_set_eq, Nat.card_congr eBij, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, hcard₁, hcard₂]

private theorem crossRatioDegree_goldner_recursion_aux {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4)
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (eU : Rest I i₁ i₃ i₄ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (heU_i₂ : eU ⟨i₂, h12.symm, h23, h24⟩ = ⟨{i₁, i₂, i₃, i₄}, hS₁⟩)
    (heS_S₁ : (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 0).1 = i₁ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 1).1 = i₃ ∧
      (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 2).1 = i₄ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 3).1 = i₂)
    [LinearOrder (Rest I i₁ i₃ i₄)]
    (ValidA₁ : Finset (Finset I))
    (hValid_eq : ValidA₁ = (goldnerPartitions U i₁ i₂ i₃ i₄).filter fun A₁ ↦
      (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
      (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2)
    (hValid : ∀ A₁ ∈ ValidA₁, A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄ ∧
      (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
      (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2)
    (compData : ∀ A₁ : ValidA₁,
      let h := mem_goldnerPartitions_iff.mp (hValid A₁.1 A₁.2).1
      ValidCompData eS h.1 h.2.1 h.2.2.1 h.2.2.2.1) :
    crossRatioDegree I U =
      ∑ A₁ ∈ ValidA₁,
        crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) := by
  let S₁ : Finset I := {i₁, i₂, i₃, i₄}
  let U' : Finset (Finset I) := U.erase S₁
  obtain ⟨W_punct, hW_punct0, hW_punct⟩ := exists_punct_poly U'
  obtain ⟨W_anharm, hW_anharm0, hW_anharm⟩ := exists_anharm_poly U'
  obtain ⟨W_main, hW_main0, hW_main⟩ :=
    exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq h13 h14 h34 eU eS
  obtain ⟨W_lead, hW_lead0, hW_lead⟩ := exists_lead_poly h12 h23 h24 hS₁ eU heU_i₂ hW_main0
  obtain ⟨W_overdet, hW_overdet0, hW_overdet⟩ := exists_overdet_poly S₁ eS
  obtain ⟨W_comp, hW_comp0, hW_comp⟩ := exists_comp_poly h12 h34 eS ValidA₁ hValid compData
  let W_all : MvPolynomial U' ℚ := W_punct * W_anharm * W_lead * W_overdet * W_comp
  have hW_all0 : W_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hW_punct0 hW_anharm0) hW_lead0) hW_overdet0)
      hW_comp0
  have hW_allC0 : W_all.map (algebraMap ℚ ℂ) ≠ 0 := fun h0 ↦
    hW_all0 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap ℚ ℂ))
      (h0.trans (map_zero _).symm))
  have ⟨y₀', hy₀'_allC⟩ : ∃ y₀' : U' → ℂ, aeval y₀' (W_all.map (algebraMap ℚ ℂ)) ≠ 0 := by
    have hnot : W_all.map (algebraMap ℚ ℂ) ∉
        MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (U' → ℂ)) := by
      rw [MvPolynomial.vanishingIdeal_univ]; exact Ideal.mem_bot.not.mpr hW_allC0
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot; push Not at hnot
    obtain ⟨y₀', -, hy₀'⟩ := hnot
    exact ⟨y₀', hy₀'⟩
  have hy₀'_all : aeval y₀' W_all ≠ 0 := by rwa [aeval_map_algebraMap] at hy₀'_allC
  simp only [W_all, map_mul, mul_ne_zero_iff] at hy₀'_all
  obtain ⟨⟨⟨⟨hy_punct, hy_anharm⟩, hy_lead⟩, hy_overdet⟩, hy_comp⟩ := hy₀'_all
  let y₀ : U → ℂ := fun S ↦ if h : S.1 ∈ U' then y₀' ⟨S.1, h⟩ else 2
  have hy₀_eq (S : U') : y₀ ⟨S.1, Finset.mem_of_mem_erase S.2⟩ = y₀' S := dite_eq_left S.2
  have _ : CharZero (HahnSeries ℚ ℂ) := charZero_hahnSeries
  have _ : IsAlgClosed (HahnSeries ℚ ℂ) := HahnSeries.isAlgClosed_hahnSeries_rat_complex
  have hW_main_ne : @aeval ℚ (HahnSeries ℚ ℂ) _ _ Field.toSemifield.toCommSemiring
      DivisionRing.toRatAlgebra (goldnerTargetHahn i₂ eU y₀) W_main ≠ 0 := by
    rw [aeval_rat_hahn_field_eq]
    exact hW_lead y₀' y₀ hy₀_eq hy_lead
  have hFull_spec := hW_main (HahnSeries ℚ ℂ) (goldnerTargetHahn i₂ eU y₀) hW_main_ne
  let FullFiber := ratMapFiber (HahnSeries ℚ ℂ) (PuncturedConfigSpace.discPoly (Rest I i₁ i₃ i₄))
    (crossRatioNumMap i₁ i₃ i₄ eU eS) (crossRatioDenMap i₁ i₃ i₄ eU eS)
    (goldnerTargetHahn i₂ eU y₀)
  have hFull_eq : FullFiber =
      ⋃ A₁ ∈ ValidA₁, goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_,
      by rintro ⟨A₁, -, hx⟩; exact ((mem_goldnerLiftedFiber_iff h12 h23 h24).mp hx).1⟩
    rw [hValid_eq]
    exact goldnerLiftedFiber_cover h12 h13 h14 h23 h24 h34 hU_card hU_four hS₁ eU eS
      heU_i₂ heS_S₁ hy₀_eq (hW_punct y₀' hy_punct)
      (hW_anharm y₀' (hW_punct y₀' hy_punct) hy_anharm) (hW_overdet y₀' hy_overdet) hx
  have hdisj : Set.PairwiseDisjoint (ValidA₁ : Set (Finset I))
      (fun A₁ ↦ goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀) :=
    fun A₁ hA₁ A₁' hA₁' hne ↦
      goldnerLiftedFiber_disjoint h12 h23 h24 (hValid A₁ hA₁).1 (hValid A₁' hA₁').1 hne
  have hfin_lift (A₁ : Finset I) (hA₁ : A₁ ∈ ValidA₁) :
      (goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀).Finite :=
    hFull_spec.1.subset fun _ hx ↦ ((mem_goldnerLiftedFiber_iff h12 h23 h24).mp hx).1
  have hcard_lift (A₁ : Finset I) (hA₁ : A₁ ∈ ValidA₁) :
      (goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀).ncard =
        crossRatioDegree (Option A₁) (splitSubsetsOne U S₁ A₁) *
          crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U S₁ A₁) := by
    let hv := hValid A₁ hA₁
    let h := mem_goldnerPartitions_iff.mp hv.1
    exact ncard_goldnerLiftedFiber_eq hU_card hU_four h12 h13 h14 h23 h24 h34 hS₁ eU eS heU_i₂
      heS_S₁ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hv.2.1 hv.2.2 (compData ⟨A₁, hA₁⟩) hy₀_eq
      (hW_comp y₀' hy_comp ⟨A₁, hA₁⟩)
  calc crossRatioDegree I U
      = FullFiber.ncard := hFull_spec.2.1.symm
    _ = (⋃ A₁ ∈ ValidA₁, goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀).ncard := by rw [hFull_eq]
    _ = ∑ A₁ ∈ ValidA₁, (goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀).ncard :=
        ncard_biUnion_finset ValidA₁ _ hfin_lift hdisj
    _ = ∑ A₁ ∈ ValidA₁,
          crossRatioDegree (Option A₁) (splitSubsetsOne U S₁ A₁) *
          crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U S₁ A₁) :=
        Finset.sum_congr rfl hcard_lift

/-- **Goldner's boundary recursion restricted to balanced bipartitions**: if `U` is a family of
`|I| - 3` four-element subsets of `I` containing `S₁ = {i₁, i₂, i₃, i₄}`, then
`crossRatioDegree I U` equals the sum over all admissible bipartitions `A₁` with
`|splitSubsetsOne U S₁ A₁| = |A₁| - 2` and `|splitSubsetsTwo U S₁ A₁| = |A₁ᶜ| - 2` of the
product `crossRatioDegree (Option A₁) (splitSubsetsOne U S₁ A₁) *
crossRatioDegree (Option A₁ᶜ) (splitSubsetsTwo U S₁ A₁)`. -/
theorem crossRatioDegree_goldner_recursion_valid {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4)
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U) :
    crossRatioDegree I U =
      ∑ A₁ ∈ (goldnerPartitions U i₁ i₂ i₃ i₄).filter (fun A₁ ↦
        (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2 ∧
        (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2),
        crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) := by
  let S₁ : Finset I := {i₁, i₂, i₃, i₄}
  let r_i₂ : Rest I i₁ i₃ i₄ := ⟨i₂, h12.symm, h23, h24⟩
  have hcard_rest : Fintype.card (Rest I i₁ i₃ i₄) = Fintype.card U := by
    have hc := card_rest h13 h14 h34; rw [Fintype.card_coe]; omega
  let eU₀ : Rest I i₁ i₃ i₄ ≃ U := Fintype.equivOfCardEq hcard_rest
  let eU : Rest I i₁ i₃ i₄ ≃ U := eU₀.trans (Equiv.swap (eU₀ r_i₂) ⟨S₁, hS₁⟩)
  have heU_i₂ : eU r_i₂ = ⟨S₁, hS₁⟩ := Equiv.swap_apply_left _ _
  let fS₁ : Fin 4 → S₁ := ![⟨i₁, by simp [S₁]⟩, ⟨i₃, by simp [S₁]⟩,
    ⟨i₄, by simp [S₁]⟩, ⟨i₂, by simp [S₁]⟩]
  have hfS₁_inj : Function.Injective fS₁ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [fS₁, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at hab ⊢
  let eS_S₁ : Fin 4 ≃ S₁ := Equiv.ofBijective fS₁
    ((Fintype.bijective_iff_injective_and_card fS₁).mpr
      ⟨hfS₁_inj, by rw [Fintype.card_fin, Fintype.card_coe, hU_four S₁ hS₁]⟩)
  let eS : ∀ S : U, Fin 4 ≃ S.1 := fun S ↦
    if h : S.1 = S₁ then
      eS_S₁.trans (Equiv.cast (congrArg (fun T : Finset I ↦ (T : Type _)) h.symm))
    else
      Fintype.equivOfCardEq
        (by rw [Fintype.card_fin, Fintype.card_coe]; exact (hU_four S.1 S.2).symm)
  have heS_S₁ : (eS ⟨S₁, hS₁⟩ 0).1 = i₁ ∧ (eS ⟨S₁, hS₁⟩ 1).1 = i₃ ∧
      (eS ⟨S₁, hS₁⟩ 2).1 = i₄ ∧ (eS ⟨S₁, hS₁⟩ 3).1 = i₂ := by
    simp [eS, eS_S₁, fS₁]
  let _ : LinearOrder (Rest I i₁ i₃ i₄) := (Fintype.equivFin (Rest I i₁ i₃ i₄)).linearOrder
  let ValidA₁ : Finset (Finset I) := (goldnerPartitions U i₁ i₂ i₃ i₄).filter fun A₁ ↦
    (splitSubsetsOne U S₁ A₁).card = A₁.card - 2 ∧
    (splitSubsetsTwo U S₁ A₁).card = A₁ᶜ.card - 2
  have hValid (A₁ : Finset I) (hA₁ : A₁ ∈ ValidA₁) :
      A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄ ∧
        (splitSubsetsOne U S₁ A₁).card = A₁.card - 2 ∧
        (splitSubsetsTwo U S₁ A₁).card = A₁ᶜ.card - 2 := Finset.mem_filter.mp hA₁
  exact crossRatioDegree_goldner_recursion_aux hU_card hU_four h12 h13 h14 h23 h24 h34 hS₁
    eU eS heU_i₂ heS_S₁ ValidA₁ rfl hValid fun A₁ ↦
      let hv := hValid A₁.1 A₁.2
      let h := mem_goldnerPartitions_iff.mp hv.1
      mkValidCompData h12 h34 hU_card hU_four hS₁ eS h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
        hv.2.1 hv.2.2

/-- **Goldner's boundary recursion**: if `U` is a family of `|I| - 3` four-element subsets of `I`
containing `S₁ = {i₁, i₂, i₃, i₄}`, then `crossRatioDegree I U` splits as the sum over all
admissible bipartitions `A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄` of
`crossRatioDegree (Option A₁) (splitSubsetsOne U S₁ A₁) *
crossRatioDegree (Option A₁ᶜ) (splitSubsetsTwo U S₁ A₁)`. -/
theorem crossRatioDegree_goldner_recursion {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4)
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U) :
    crossRatioDegree I U =
      ∑ A₁ ∈ goldnerPartitions U i₁ i₂ i₃ i₄,
        crossRatioDegree (Option A₁) (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁) := by
  rw [crossRatioDegree_goldner_recursion_valid hU_card hU_four h12 h13 h14 h23 h24 h34 hS₁]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun A₁ hA₁ hnot ↦ ?_
  exact goldner_summand_eq_zero_of_not_balanced h12 h34 hA₁ (fun h ↦
    hnot (Finset.mem_filter.mpr ⟨hA₁, h⟩))

end MainTheorems

end Papers.arxiv_2310_07377
