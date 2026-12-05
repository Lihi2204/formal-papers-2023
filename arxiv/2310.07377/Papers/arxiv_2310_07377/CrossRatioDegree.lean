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

public import PaperLib.AlgebraicGeometry.Moduli.GenusZeroModuli
public import Papers.arxiv_2310_07377.RationalDegree

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Sign

/-!
# Cross-Ratio Degrees on Genus-Zero Pointed Moduli Spaces

This module defines the cross-ratio rational map in $(0, 1, \infty)$-gauge coordinates on
$M_{0, I}(K)$ and the intrinsic cross-ratio degree `crossRatioDegree I U` for a finite collection
`U` of $4$-element subsets of a finite index set `I`, and establishes:
1. Complete independence of `crossRatioDegree I U` from the choice of gauge triple
   $(i_0, i_1, i_2)$, enumeration `Rest I i₀ i₁ i₂ ≃ U`, and $4$-element markings `Fin 4 ≃ S`, as
   well as reindexing invariance and base-case values on $3$-element and $4$-element index sets.
2. Generic Zariski-open fiber counting and Jacobian nondegeneracy in both $(0, 1, \infty)$-gauge
   chart coordinates (`exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq`) and intrinsic moduli
   coordinates (`exists_zariskiOpen_crossRatio_fiber_ncard_eq`), together with uniqueness from an
   open moduli fiber count (`crossRatioDegree_eq_of_exists_zariskiOpen`).
3. Vanishing for surplus subsets (`crossRatioDegree_surplus`) and multiplicativity across
   $3$-element overlap partitions (`crossRatioDegree_three_overlap`).

## Main declarations

* `Papers.arxiv_2310_07377.Rest`, `Papers.arxiv_2310_07377.crossRatioNumMap`,
  `Papers.arxiv_2310_07377.crossRatioDenMap`, `Papers.arxiv_2310_07377.crossRatioDegree`:
  gauge complement, cross-ratio polynomial numerator/denominator maps, and intrinsic cross-ratio
  degree.
* `Papers.arxiv_2310_07377.crossRatioDegree_eq_ratMapDegree`,
  `Papers.arxiv_2310_07377.crossRatioDegree_three_empty`,
  `Papers.arxiv_2310_07377.crossRatioDegree_eq_zero_of_not_valid`,
  `Papers.arxiv_2310_07377.crossRatioDegree_four_singleton`,
  `Papers.arxiv_2310_07377.crossRatioDegree_reindex`: gauge invariance, base cases, and
  reindexing invariance.
* `Papers.arxiv_2310_07377.exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq`,
  `Papers.arxiv_2310_07377.exists_zariskiOpen_crossRatio_fiber_ncard_eq`,
  `Papers.arxiv_2310_07377.crossRatioDegree_eq_of_exists_zariskiOpen`: generic Zariski-open
  fiber cardinality, cleared-system Jacobian nondegeneracy, and uniqueness.
* `Papers.arxiv_2310_07377.crossRatioDegree_surplus`,
  `Papers.arxiv_2310_07377.crossRatioDegree_three_overlap`: surplus vanishing and three-overlap
  multiplicativity.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Section 1: `crossRatioNumMap`, `crossRatioDenMap`, `crossRatioDegree`,
    `exists_zariskiOpen_crossRatio_fiber_ncard_eq`, `crossRatioDegree_eq_of_exists_zariskiOpen`.
  * Lemma 2.1: `crossRatioDegree_surplus`.
  * Lemma 2.5: `crossRatioDegree_three_overlap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

open MvPolynomial PaperLib.AlgebraicGeometry
open scoped Cardinal

/-! ### Gauge complement and cross-ratio polynomial maps -/

section GaugeMaps

/-- The complement of three gauge markings `i₀, i₁, i₂` in `I`. -/
abbrev Rest (I : Type*) (i₀ i₁ i₂ : I) := {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}

/-- Numerator polynomials of the cross-ratio map in `(i₀, i₁, i₂)`-gauge relative to an
enumeration `eU : Rest I i₀ i₁ i₂ ≃ U` and `4`-element markings `eS : ∀ S : U, Fin 4 ≃ S.1`. -/
noncomputable def crossRatioNumMap {I : Type*} {U : Finset (Finset I)}
    (i₀ i₁ i₂ : I) (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (j : Rest I i₀ i₁ i₂) : MvPolynomial (Rest I i₀ i₁ i₂) ℤ :=
  let e := eS (eU j)
  GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂ (e 0).1 (e 1).1 (e 2).1 (e 3).1

theorem crossRatioNumMap_def {I : Type*} {U : Finset (Finset I)}
    (i₀ i₁ i₂ : I) (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (j : Rest I i₀ i₁ i₂) :
    crossRatioNumMap i₀ i₁ i₂ eU eS j =
      GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂
        (eS (eU j) 0).1 (eS (eU j) 1).1 (eS (eU j) 2).1 (eS (eU j) 3).1 := rfl

@[simp, grind =]
theorem crossRatioNumMap_apply {I : Type*} {U : Finset (Finset I)}
    (i₀ i₁ i₂ : I) (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (j : Rest I i₀ i₁ i₂) :
    crossRatioNumMap i₀ i₁ i₂ eU eS j =
      GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂
        (eS (eU j) 0).1 (eS (eU j) 1).1 (eS (eU j) 2).1 (eS (eU j) 3).1 := rfl

/-- Denominator polynomials of the cross-ratio map in `(i₀, i₁, i₂)`-gauge relative to an
enumeration `eU : Rest I i₀ i₁ i₂ ≃ U` and `4`-element markings `eS : ∀ S : U, Fin 4 ≃ S.1`. -/
noncomputable def crossRatioDenMap {I : Type*} {U : Finset (Finset I)}
    (i₀ i₁ i₂ : I) (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (j : Rest I i₀ i₁ i₂) : MvPolynomial (Rest I i₀ i₁ i₂) ℤ :=
  let e := eS (eU j)
  GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂ (e 0).1 (e 1).1 (e 2).1 (e 3).1

theorem crossRatioDenMap_def {I : Type*} {U : Finset (Finset I)}
    (i₀ i₁ i₂ : I) (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (j : Rest I i₀ i₁ i₂) :
    crossRatioDenMap i₀ i₁ i₂ eU eS j =
      GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂
        (eS (eU j) 0).1 (eS (eU j) 1).1 (eS (eU j) 2).1 (eS (eU j) 3).1 := rfl

@[simp, grind =]
theorem crossRatioDenMap_apply {I : Type*} {U : Finset (Finset I)}
    (i₀ i₁ i₂ : I) (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (j : Rest I i₀ i₁ i₂) :
    crossRatioDenMap i₀ i₁ i₂ eU eS j =
      GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂
        (eS (eU j) 0).1 (eS (eU j) 1).1 (eS (eU j) 2).1 (eS (eU j) 3).1 := rfl

/-- Cardinality of the complement `Rest I i₀ i₁ i₂` for pairwise distinct `i₀, i₁, i₂ : I`. -/
theorem card_rest {I : Type*} [Fintype I] [DecidableEq I] {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    Fintype.card (Rest I i₀ i₁ i₂) + 3 = Fintype.card I := by
  have hfilter : (Finset.univ.filter (fun i : I ↦ i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂)) =
      Finset.univ \ ({i₀, i₁, i₂} : Finset I) := by ext i; simp
  have hcard3 : ({i₀, i₁, i₂} : Finset I).card = 3 := by
    simp [Finset.card_insert_of_notMem, h01, h02, h12]
  rw [Fintype.card_subtype, hfilter, ← hcard3]
  exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).trans Finset.card_univ

/-- Each cross-ratio denominator polynomial is nonzero over `ℚ` when `i₀, i₁, i₂` are pairwise
distinct. -/
theorem crossRatioDenMap_map_rat_ne_zero {I : Type*} [Finite I]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1) (j : Rest I i₀ i₁ i₂) :
    (crossRatioDenMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ) ≠ 0 := by
  classical
  have : Fintype (Rest I i₀ i₁ i₂) := Fintype.ofFinite _
  let _ : LinearOrder (Rest I i₀ i₁ i₂) := (Fintype.equivFin (Rest I i₀ i₁ i₂)).linearOrder
  obtain ⟨x⟩ := nonempty_puncturedConfigSpace_of_infinite (K := ℚ) (J := Rest I i₀ i₁ i₂)
  let e := eS (eU j)
  have hab : (e 0).1 ≠ (e 1).1 := fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
  have hcd : (e 2).1 ≠ (e 3).1 := fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
  have hne := GenusZeroModuli.aeval_crossRatioDenPoly_ne_zero h01 h02 h12 x hab hcd
  intro h0
  have h1 : MvPolynomial.aeval x.1 (crossRatioDenMap i₀ i₁ i₂ eU eS j) = 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ) (B := ℚ)]
    change MvPolynomial.aeval x.1 ((crossRatioDenMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ)) = 0
    rw [h0, map_zero]
  exact hne h1

/-- Each cross-ratio numerator polynomial is nonzero over `ℚ` when `i₀, i₁, i₂` are pairwise
distinct. -/
theorem crossRatioNumMap_map_rat_ne_zero {I : Type*} [Finite I]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1) (j : Rest I i₀ i₁ i₂) :
    (crossRatioNumMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ) ≠ 0 := by
  classical
  have : Fintype (Rest I i₀ i₁ i₂) := Fintype.ofFinite _
  let _ : LinearOrder (Rest I i₀ i₁ i₂) := (Fintype.equivFin (Rest I i₀ i₁ i₂)).linearOrder
  obtain ⟨x⟩ := nonempty_puncturedConfigSpace_of_infinite (K := ℚ) (J := Rest I i₀ i₁ i₂)
  let e := eS (eU j)
  have had : (e 0).1 ≠ (e 3).1 := fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
  have hbc : (e 1).1 ≠ (e 2).1 := fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)
  have hne := GenusZeroModuli.aeval_crossRatioNumPoly_ne_zero h01 h02 h12 x had hbc
  intro h0
  have h1 : MvPolynomial.aeval x.1 (crossRatioNumMap i₀ i₁ i₂ eU eS j) = 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ) (B := ℚ)]
    change MvPolynomial.aeval x.1 ((crossRatioNumMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ)) = 0
    rw [h0, map_zero]
  exact hne h1

end GaugeMaps

/-! ### Intrinsic cross-ratio degree and gauge / ordering invariance -/

section CrossRatioDegreeDef

private lemma crossRatio_perm_mem_subfield {F : Type*} [Field F] [DecidableEq F]
    (E : Subfield F) (q : Fin 4 → OnePoint F) (hq : Function.Injective q)
    (h1 : ∃ t : F, t ∈ E ∧ OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) = (t : OnePoint F))
    (τ : Equiv.Perm (Fin 4)) :
    ∃ t : F, t ∈ E ∧
      OnePoint.crossRatio (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) = (t : OnePoint F) := by
  induction τ using Equiv.Perm.swap_induction_on' with
  | one => exact h1
  | mul_swap τ a b hab ih =>
    obtain ⟨t, htE, hcr⟩ := ih
    have ht0 : t ≠ 0 := fun h0 ↦ by
      rw [h0, OnePoint.crossRatio_eq_zero_iff] at hcr
      exact hq.ne (τ.injective.ne (by decide : (3 : Fin 4) ≠ 0)) hcr.2
    have ht1 : t ≠ 1 := fun h1' ↦ by
      rw [h1', OnePoint.crossRatio_eq_one_iff] at hcr
      exact hq.ne (τ.injective.ne (by decide : (3 : Fin 4) ≠ 1)) hcr.2
    have h1t : 1 - t ∈ E := sub_mem (one_mem E) htE
    have hdiv : t / (t - 1) ∈ E := div_mem htE (sub_mem htE (one_mem E))
    have hinv : t⁻¹ ∈ E := inv_mem htE
    have hlt_step : ∀ {u v : Fin 4}, u < v →
        ∃ t' : F, t' ∈ E ∧
          OnePoint.crossRatio (q ((τ * Equiv.swap u v) 0)) (q ((τ * Equiv.swap u v) 1))
            (q ((τ * Equiv.swap u v) 2)) (q ((τ * Equiv.swap u v) 3)) = (t' : OnePoint F) := by
      intro u v huv
      fin_cases u <;> fin_cases v
      all_goals try exact absurd huv (lt_irrefl _)
      all_goals try exact absurd huv (by decide)
      · exact ⟨1 - t, h1t, OnePoint.crossRatio_swap_first_second hcr⟩
      · exact ⟨t⁻¹, hinv, OnePoint.crossRatio_swap_first_third hcr ht0⟩
      · exact ⟨t / (t - 1), hdiv, OnePoint.crossRatio_swap_first_fourth hcr ht1⟩
      · exact ⟨t / (t - 1), hdiv, OnePoint.crossRatio_swap_second_third hcr ht1⟩
      · exact ⟨t⁻¹, hinv, OnePoint.crossRatio_swap_second_fourth hcr ht0⟩
      · exact ⟨1 - t, h1t, OnePoint.crossRatio_swap_third_fourth hcr ht0 ht1⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hlt_step hlt
    · exact absurd rfl hab
    · rw [Equiv.swap_comm]; exact hlt_step hgt

private lemma crossRatio_perm_mem_of_hom {I K : Type*} [Field K]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS eS' : ∀ S : U, Fin 4 ≃ S.1)
    (φ : MvPolynomial (Rest I i₀ i₁ i₂) ℚ →+* K) (hφ : Function.Injective φ)
    (E : Subfield K)
    (hmem : ∀ j : Rest I i₀ i₁ i₂,
      φ ((crossRatioNumMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ)) /
        φ ((crossRatioDenMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ)) ∈ E)
    (j : Rest I i₀ i₁ i₂) :
    φ ((crossRatioNumMap i₀ i₁ i₂ eU eS' j).map (Int.castRingHom ℚ)) /
      φ ((crossRatioDenMap i₀ i₁ i₂ eU eS' j).map (Int.castRingHom ℚ)) ∈ E := by
  classical
  let R := Rest I i₀ i₁ i₂
  let xVal : R → K := fun k ↦ φ (MvPolynomial.X k)
  have hx_inj : Function.Injective xVal := by
    intro k₁ k₂ hEq
    have hv := congrArg (MvPolynomial.eval (fun k : R ↦ if k = k₁ then (1 : ℚ) else 0)) (hφ hEq)
    simp only [MvPolynomial.eval_X] at hv
    by_contra hne; simp [Ne.symm hne] at hv
  have hx_01 : ∀ k : R, xVal k ≠ 0 ∧ xVal k ≠ 1 := by
    intro k
    refine ⟨fun h0 ↦ MvPolynomial.X_ne_zero k (hφ (h0.trans (map_zero φ).symm)), fun h1 ↦ ?_⟩
    have hv := congrArg (MvPolynomial.eval (0 : R → ℚ)) (hφ (h1.trans (map_one φ).symm))
    simp at hv
  let x : PuncturedConfigSpace K R := ⟨xVal, hx_inj, hx_01⟩
  have haeval_x : ∀ p : MvPolynomial R ℤ,
      MvPolynomial.aeval x.1 p = φ (p.map (Int.castRingHom ℚ)) := by
    intro p
    let ψ : MvPolynomial R ℤ →+* K := φ.comp (MvPolynomial.map (Int.castRingHom ℚ))
    change (MvPolynomial.aeval x.1).toRingHom p = ψ p
    congr 1; exact MvPolynomial.ringHom_ext (fun _ ↦ by simp [ψ]) (fun _ ↦ by simp [ψ, x, xVal])
  let P := GenusZeroModuli.gaugeConfig i₀ i₁ i₂ x
  have hcr_poly (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
      ((φ ((GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂ a b c d).map (Int.castRingHom ℚ)) /
        φ ((GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂ a b c d).map (Int.castRingHom ℚ)) : K) :
        OnePoint K) = OnePoint.crossRatio (P a) (P b) (P c) (P d) := by
    rw [← haeval_x, ← haeval_x]
    exact GenusZeroModuli.aeval_crossRatioNumPoly_div_denPoly_eq_crossRatio
      h01 h02 h12 x hab hac hbc hcd
  let e := eS (eU j)
  let e' := eS' (eU j)
  let q : Fin 4 → OnePoint K := fun k ↦ P (e k).1
  have hq_inj : Function.Injective q := fun _ _ hEq ↦ e.injective (Subtype.ext (P.injective hEq))
  have he_ne : ∀ {a b : Fin 4}, a ≠ b → (e a).1 ≠ (e b).1 := fun hab h ↦
    hab (e.injective (Subtype.ext h))
  have he'_ne : ∀ {a b : Fin 4}, a ≠ b → (e' a).1 ≠ (e' b).1 := fun hab h ↦
    hab (e'.injective (Subtype.ext h))
  have h1 : ∃ t : K, t ∈ E ∧ OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) = (t : OnePoint K) :=
    ⟨φ ((crossRatioNumMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ)) /
      φ ((crossRatioDenMap i₀ i₁ i₂ eU eS j).map (Int.castRingHom ℚ)), hmem j,
      (hcr_poly (e 0).1 (e 1).1 (e 2).1 (e 3).1
        (he_ne (by decide)) (he_ne (by decide)) (he_ne (by decide)) (he_ne (by decide))).symm⟩
  obtain ⟨t, htE, hcr⟩ := crossRatio_perm_mem_subfield E q hq_inj h1 (e'.trans e.symm)
  have hq_eq : ∀ k : Fin 4, q ((e'.trans e.symm) k) = P (e' k).1 := fun k ↦ by simp [q]
  rw [hq_eq 0, hq_eq 1, hq_eq 2, hq_eq 3] at hcr
  have hcr' := (hcr_poly (e' 0).1 (e' 1).1 (e' 2).1 (e' 3).1
    (he'_ne (by decide)) (he'_ne (by decide)) (he'_ne (by decide)) (he'_ne (by decide))).trans hcr
  exact OnePoint.coe_injective hcr' ▸ htE

private lemma ratMapSubfield_crossRatio_perm_inv {I : Type*}
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS eS' : ∀ S : U, Fin 4 ≃ S.1) :
    ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU eS') (crossRatioDenMap i₀ i₁ i₂ eU eS') =
      ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) := by
  classical
  let _ : Algebra ℚ (FracRat (Rest I i₀ i₁ i₂)) := OreLocalization.instAlgebra
  let R := Rest I i₀ i₁ i₂
  have hle : ∀ (fS fS' : ∀ S : U, Fin 4 ≃ S.1),
      ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU fS') (crossRatioDenMap i₀ i₁ i₂ eU fS') ≤
        ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU fS) (crossRatioDenMap i₀ i₁ i₂ eU fS) := by
    intro fS fS'
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact crossRatio_perm_mem_of_hom h01 h02 h12 eU fS fS'
      (algebraMap (MvPolynomial R ℚ) (FracRat R))
      (IsFractionRing.injective (MvPolynomial R ℚ) (FracRat R))
      (ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU fS)
        (crossRatioDenMap i₀ i₁ i₂ eU fS)).toSubfield
      (fun k ↦ ratMapFrac_mem_ratMapSubfield _ _ k) j
  exact le_antisymm (hle eS eS') (hle eS' eS)

private lemma ratMapDegree_crossRatio_perm_inv {I : Type*}
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS eS' : ∀ S : U, Fin 4 ≃ S.1) :
    ratMapDegree (crossRatioNumMap i₀ i₁ i₂ eU eS') (crossRatioDenMap i₀ i₁ i₂ eU eS') =
      ratMapDegree (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) := by
  let _ : Algebra ℚ (FracRat (Rest I i₀ i₁ i₂)) := OreLocalization.instAlgebra
  have hsub := ratMapSubfield_crossRatio_perm_inv h01 h02 h12 eU eS eS'
  by_cases hfin : Module.Finite
      (ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS))
      (FracRat (Rest I i₀ i₁ i₂))
  · have hfin' : Module.Finite
        (ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU eS') (crossRatioDenMap i₀ i₁ i₂ eU eS'))
        (FracRat (Rest I i₀ i₁ i₂)) := by rwa [hsub]
    rw [ratMapDegree_eq_finrank hfin', ratMapDegree_eq_finrank hfin, hsub]
  · have hfin' : ¬ Module.Finite
        (ratMapSubfield (crossRatioNumMap i₀ i₁ i₂ eU eS') (crossRatioDenMap i₀ i₁ i₂ eU eS'))
        (FracRat (Rest I i₀ i₁ i₂)) := by rwa [hsub]
    rw [ratMapDegree_eq_zero_of_not_finite hfin', ratMapDegree_eq_zero_of_not_finite hfin]

private noncomputable def crossRatioChartFiberEquivModuli
    {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    [LinearOrder (Rest I i₀ i₁ i₂)]
    (target : ∀ S : U, GenusZeroModuli K S.1) :
    ratMapFiber K (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂))
      (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS)
      (fun j ↦ (GenusZeroModuli.fourPointEquiv (eS (eU j)) (target (eU j))).1) ≃
    {c : GenusZeroModuli K I | GenusZeroModuli.forgetProd Subtype.val c = target} where
  toFun x :=
    let px : PuncturedConfigSpace K (Rest I i₀ i₁ i₂) :=
      ⟨x.1, (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff x.1).mp x.2.1⟩
    let c := (GenusZeroModuli.gaugeChartEquiv h01 h02 h12).symm px
    ⟨c, funext fun S ↦ by
      apply (GenusZeroModuli.fourPointEquiv (eS S)).injective; apply Subtype.ext
      let j := eU.symm S
      have hj : eU j = S := eU.apply_symm_apply S
      rw [GenusZeroModuli.forgetProd_apply,
        GenusZeroModuli.fourPointEquiv_forgetFinset_gaugeChartEquiv_symm h01 h02 h12 S.1 (eS S) px]
      have hfib := (x.2.2 j).2
      rw [crossRatioNumMap_apply, crossRatioDenMap_apply] at hfib
      have hN : GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂
          (eS S 0).1 (eS S 1).1 (eS S 2).1 (eS S 3).1 =
          GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂
            (eS (eU j) 0).1 (eS (eU j) 1).1 (eS (eU j) 2).1 (eS (eU j) 3).1 := by
        dsimp only [j]; rw [eU.apply_symm_apply]
      have hQ : GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂
          (eS S 0).1 (eS S 1).1 (eS S 2).1 (eS S 3).1 =
          GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂
            (eS (eU j) 0).1 (eS (eU j) 1).1 (eS (eU j) 2).1 (eS (eU j) 3).1 := by
        dsimp only [j]; rw [eU.apply_symm_apply]
      rw [hN, hQ, hfib]; dsimp only; rw [hj]⟩
  invFun c :=
    let px := GenusZeroModuli.gaugeChartEquiv h01 h02 h12 c.1
    ⟨px.1, (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff px.1).mpr px.2, fun j ↦ by
      let e := eS (eU j)
      refine ⟨GenusZeroModuli.aeval_crossRatioDenPoly_ne_zero h01 h02 h12 px
        (fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide))
        (fun h ↦ absurd (e.injective (Subtype.ext h)) (by decide)), ?_⟩
      rw [crossRatioNumMap_apply, crossRatioDenMap_apply,
        ← GenusZeroModuli.fourPointEquiv_forgetFinset_gaugeChartEquiv_symm
          h01 h02 h12 (eU j).1 (eS (eU j)) px]
      have hsymm : (GenusZeroModuli.gaugeChartEquiv h01 h02 h12).symm px = c.1 :=
        Equiv.symm_apply_apply (GenusZeroModuli.gaugeChartEquiv h01 h02 h12) c.1
      rw [hsymm, ← GenusZeroModuli.forgetProd_apply, c.2]⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (Subtype.val : PuncturedConfigSpace K (Rest I i₀ i₁ i₂) → _)
      (Equiv.apply_symm_apply (GenusZeroModuli.gaugeChartEquiv h01 h02 h12)
        ⟨x.1, (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff x.1).mp x.2.1⟩)
  right_inv c := Subtype.ext <|
    Equiv.symm_apply_apply (GenusZeroModuli.gaugeChartEquiv h01 h02 h12) c.1

private lemma ratMapDegree_crossRatio_gauge_inv {I : Type*} [Finite I]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    {i₀' i₁' i₂' : I} (h01' : i₀' ≠ i₁') (h02' : i₀' ≠ i₂') (h12' : i₁' ≠ i₂')
    (eU' : Rest I i₀' i₁' i₂' ≃ U) (eS' : ∀ S : U, Fin 4 ≃ S.1) :
    ratMapDegree (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) =
      ratMapDegree (crossRatioNumMap i₀' i₁' i₂' eU' eS')
        (crossRatioDenMap i₀' i₁' i₂' eU' eS') := by
  rw [ratMapDegree_crossRatio_perm_inv h01' h02' h12' eU' eS eS']
  classical
  have : Fintype I := Fintype.ofFinite I
  let R₁ := Rest I i₀ i₁ i₂
  let R₂ := Rest I i₀' i₁' i₂'
  let _ : LinearOrder R₁ := (Fintype.equivFin R₁).linearOrder
  let _ : LinearOrder R₂ := (Fintype.equivFin R₂).linearOrder
  let K := AlgebraicClosure ℚ
  let e : R₁ ≃ R₂ := eU.trans eU'.symm
  let W₀ : MvPolynomial R₂ K := ∏ j₂ : R₂, MvPolynomial.X j₂ * (MvPolynomial.X j₂ - 1)
  have hW₀ : W₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j₂ _ ↦
    mul_ne_zero (MvPolynomial.X_ne_zero j₂) fun h0 ↦ by
      have hv := congrArg (MvPolynomial.eval (0 : R₂ → K)) h0; simp at hv
  refine ratMapDegree_eq_of_fiber_equiv_on_open (K := K)
    (PuncturedConfigSpace.discPoly R₁)
    (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS)
    (PuncturedConfigSpace.map_discPoly_ne_zero R₁)
    (crossRatioDenMap_map_rat_ne_zero h01 h02 h12 eU eS)
    (PuncturedConfigSpace.discPoly R₂)
    (crossRatioNumMap i₀' i₁' i₂' eU' eS) (crossRatioDenMap i₀' i₁' i₂' eU' eS)
    (PuncturedConfigSpace.map_discPoly_ne_zero R₂)
    (crossRatioDenMap_map_rat_ne_zero h01' h02' h12' eU' eS)
    e ⟨W₀, hW₀, fun y hy ↦ ?_⟩
  have hy_01 : ∀ j₂ : R₂, y j₂ ≠ 0 ∧ y j₂ ≠ 1 := fun j₂ ↦ by
    simp only [W₀, map_prod, map_mul, map_sub, MvPolynomial.eval_X, map_one] at hy
    have hj := Finset.prod_ne_zero_iff.mp hy j₂ (Finset.mem_univ j₂)
    rwa [mul_ne_zero_iff, sub_ne_zero] at hj
  let target : ∀ S : U, GenusZeroModuli K S.1 := fun S ↦
    (GenusZeroModuli.fourPointEquiv (eS S)).symm ⟨y (eU'.symm S), hy_01 (eU'.symm S)⟩
  have h1 : (fun j₁ : R₁ ↦ (GenusZeroModuli.fourPointEquiv (eS (eU j₁)) (target (eU j₁))).1) =
      y ∘ e := funext fun j₁ ↦ by
    simp only [target, Equiv.apply_symm_apply, Function.comp_apply, e, Equiv.trans_apply]
  have h2 : (fun j₂ : R₂ ↦ (GenusZeroModuli.fourPointEquiv (eS (eU' j₂)) (target (eU' j₂))).1) =
      y := funext fun j₂ ↦ by simp only [target, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  let eFib₁ := crossRatioChartFiberEquivModuli h01 h02 h12 eU eS target
  let eFib₂ := crossRatioChartFiberEquivModuli h01' h02' h12' eU' eS target
  rw [h1] at eFib₁; rw [h2] at eFib₂
  exact ⟨eFib₁.trans eFib₂.symm⟩

private lemma ratMapDegree_of_isEmpty {ι : Type*} [IsEmpty ι]
    (N Q : ι → MvPolynomial ι ℤ) : ratMapDegree N Q = 1 := by
  refine ratMapDegree_eq_of_exists_zariskiOpen (K := AlgebraicClosure ℚ) 1 N Q
    (by simp) (fun j ↦ isEmptyElim j) ⟨1, one_ne_zero, fun y _ ↦ ?_⟩
  have hfib : ratMapFiber (AlgebraicClosure ℚ) 1 N Q y = {y} := by
    ext x
    simp only [mem_ratMapFiber_iff, map_one, ne_eq, one_ne_zero, not_false_eq_true, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun _ ↦ funext fun j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j⟩
  rw [hfib]; exact ⟨Set.finite_singleton y, Set.ncard_singleton y⟩

/-- The intrinsic cross-ratio degree `d_{I, U}` of a finite collection `U` of subsets of `I`:
equals `1` when `|I| = 3` and `U = ∅`, equals the generic rational-map degree in any
`(0, 1, ∞)`-gauge chart when `|I| ≥ 4`, `|U| + 3 = |I|`, and every `S ∈ U` has cardinality `4`,
and `0` otherwise. -/
noncomputable def crossRatioDegree (I : Type*) [Fintype I] [DecidableEq I]
    (U : Finset (Finset I)) : ℕ :=
  if h3 : Fintype.card I = 3 ∧ U = ∅ then 1
  else if h : 4 ≤ Fintype.card I ∧ U.card + 3 = Fintype.card I ∧ ∀ S ∈ U, S.card = 4 then
    let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let i₀ : I := eI ⟨0, by omega⟩
    let i₁ : I := eI ⟨1, by omega⟩
    let i₂ : I := eI ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := fun hEq ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (eI.injective hEq))
    have h02 : i₀ ≠ i₂ := fun hEq ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (eI.injective hEq))
    have h12 : i₁ ≠ i₂ := fun hEq ↦ (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (eI.injective hEq))
    have hcardU : Fintype.card (Rest I i₀ i₁ i₂) = Fintype.card U := by
      have hc := card_rest h01 h02 h12; rw [Fintype.card_coe]; omega
    let eU : Rest I i₀ i₁ i₂ ≃ U := Fintype.equivOfCardEq hcardU
    let eS : ∀ S : U, Fin 4 ≃ S.1 := fun S ↦
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; exact (h.2.2 S.1 S.2).symm)
    ratMapDegree (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS)
  else 0

/-- For `|I| = 3` and `U = ∅`, the cross-ratio degree is `1`. -/
theorem crossRatioDegree_three_empty {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 3) :
    crossRatioDegree I ∅ = 1 := by
  rw [crossRatioDegree, dite_eq_left ⟨hcard, rfl⟩]

/-- Outside the valid regime `3 ≤ |I|`, `|U| + 3 = |I|`, and `∀ S ∈ U, |S| = 4`, the cross-ratio
degree is `0`. -/
theorem crossRatioDegree_eq_zero_of_not_valid {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)}
    (hnot : ¬ (3 ≤ Fintype.card I ∧ U.card + 3 = Fintype.card I ∧ ∀ S ∈ U, S.card = 4)) :
    crossRatioDegree I U = 0 := by
  have h1 : ¬ (Fintype.card I = 3 ∧ U = ∅) := by
    rintro ⟨h3, rfl⟩; exact hnot ⟨by omega, by simp [h3], by simp⟩
  have h2 : ¬ (4 ≤ Fintype.card I ∧ U.card + 3 = Fintype.card I ∧ ∀ S ∈ U, S.card = 4) := by
    rintro ⟨h4, hU, hS⟩; exact hnot ⟨by omega, hU, hS⟩
  rw [crossRatioDegree, dite_eq_right h1, dite_eq_right h2]

/-- `crossRatioDegree I U` equals `ratMapDegree (crossRatioNumMap i₀ i₁ i₂ eU eS)
(crossRatioDenMap i₀ i₁ i₂ eU eS)` for any choice of pairwise distinct `i₀, i₁, i₂ : I`,
enumeration `eU : Rest I i₀ i₁ i₂ ≃ U`, and `4`-element markings `eS : ∀ S : U, Fin 4 ≃ S.1`. -/
theorem crossRatioDegree_eq_ratMapDegree {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1) :
    crossRatioDegree I U =
      ratMapDegree (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) := by
  have hc := card_rest h01 h02 h12
  have hcard_eq : Fintype.card (Rest I i₀ i₁ i₂) = U.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr eU
  have hU_card : U.card + 3 = Fintype.card I := by omega
  have hU_four : ∀ S ∈ U, S.card = 4 := fun S hS ↦ by
    simpa [Fintype.card_coe] using (Fintype.card_congr (eS ⟨S, hS⟩)).symm
  by_cases h3 : Fintype.card I = 3
  · have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hU0
    rw [crossRatioDegree_three_empty h3]
    have hempty : IsEmpty (Rest I i₀ i₁ i₂) := Fintype.card_eq_zero_iff.mp (by omega)
    exact (ratMapDegree_of_isEmpty _ _).symm
  · have h4 : 4 ≤ Fintype.card I := by omega
    have hnot3 : ¬ (Fintype.card I = 3 ∧ U = ∅) := fun h ↦ h3 h.1
    have hvalid : 4 ≤ Fintype.card I ∧ U.card + 3 = Fintype.card I ∧ ∀ S ∈ U, S.card = 4 :=
      ⟨h4, hU_card, hU_four⟩
    unfold crossRatioDegree
    rw [dite_eq_right hnot3, dite_eq_left hvalid]
    exact ratMapDegree_crossRatio_gauge_inv
      (fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val ((Fintype.equivFin I).symm.injective h)))
      (fun h ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val ((Fintype.equivFin I).symm.injective h)))
      (fun h ↦ (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val ((Fintype.equivFin I).symm.injective h)))
      _ _ h01 h02 h12 eU eS

/-- On a `4`-element index set `I` with a single `4`-element subset `S`, the cross-ratio degree
is `1`. -/
theorem crossRatioDegree_four_singleton {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 4) {S : Finset I} (hS : S.card = 4) :
    crossRatioDegree I {S} = 1 := by
  let U : Finset (Finset I) := {S}
  let eS₀ : Fin 4 ≃ S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS])
  let i₀ : I := (eS₀ 0).1; let i₁ : I := (eS₀ 1).1
  let i₂ : I := (eS₀ 2).1; let i₃ : I := (eS₀ 3).1
  have h01 : i₀ ≠ i₁ := fun h ↦ absurd (eS₀.injective (Subtype.ext h)) (by decide)
  have h02 : i₀ ≠ i₂ := fun h ↦ absurd (eS₀.injective (Subtype.ext h)) (by decide)
  have h12 : i₁ ≠ i₂ := fun h ↦ absurd (eS₀.injective (Subtype.ext h)) (by decide)
  let j₃ : Rest I i₀ i₁ i₂ := ⟨i₃,
    fun h ↦ absurd (eS₀.injective (Subtype.ext h)) (by decide),
    fun h ↦ absurd (eS₀.injective (Subtype.ext h)) (by decide),
    fun h ↦ absurd (eS₀.injective (Subtype.ext h)) (by decide)⟩
  have hsub_rest : Subsingleton (Rest I i₀ i₁ i₂) := by
    have hc := card_rest h01 h02 h12
    exact Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let eU : Rest I i₀ i₁ i₂ ≃ U :=
    { toFun := fun _ ↦ ⟨S, Finset.mem_singleton_self S⟩, invFun := fun _ ↦ j₃
      left_inv := fun j ↦ Subsingleton.elim j₃ j
      right_inv := fun T ↦ Subtype.ext (Finset.mem_singleton.mp T.2).symm }
  let eS : ∀ T : U, Fin 4 ≃ T.1 := fun T ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, Finset.mem_singleton.mp T.2, hS])
  rw [crossRatioDegree_eq_ratMapDegree h01 h02 h12 eU eS]
  let N := crossRatioNumMap i₀ i₁ i₂ eU eS
  let Q := crossRatioDenMap i₀ i₁ i₂ eU eS
  have he_eq : ∀ k : Fin 4, (eS (eU j₃) k).1 = (eS₀ k).1 := fun k ↦ by
    have hfun : ∀ (T : U) (hTS : T.1 = S) (m : Fin 4),
        (Fintype.equivOfCardEq (by
          rw [Fintype.card_fin, Fintype.card_coe, hTS, hS] :
            Fintype.card (Fin 4) = Fintype.card T.1) m).1 = (eS₀ m).1 := by
      intro T hTS m; rcases T with ⟨T', hT'⟩; dsimp only at hTS; subst hTS; rfl
    exact hfun (eU j₃) rfl k
  have hN_val : N j₃ = - MvPolynomial.X j₃ := by
    dsimp only [N]; rw [crossRatioNumMap_apply, he_eq 0, he_eq 1, he_eq 2, he_eq 3]
    change GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂ i₀ i₁ i₂ j₃.1 = - MvPolynomial.X j₃
    rw [GenusZeroModuli.crossRatioNumPoly_def, GenusZeroModuli.gaugeHomCoord_rest,
      GenusZeroModuli.gaugeHomCoord_zero, GenusZeroModuli.gaugeHomCoord_one h01,
      GenusZeroModuli.gaugeHomCoord_two h02 h12, GenusZeroModuli.det2_def, GenusZeroModuli.det2_def]
    simp
  have hQ_val : Q j₃ = - 1 := by
    dsimp only [Q]; rw [crossRatioDenMap_apply, he_eq 0, he_eq 1, he_eq 2, he_eq 3]
    change GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂ i₀ i₁ i₂ j₃.1 = - 1
    rw [GenusZeroModuli.crossRatioDenPoly_def, GenusZeroModuli.gaugeHomCoord_rest,
      GenusZeroModuli.gaugeHomCoord_zero, GenusZeroModuli.gaugeHomCoord_one h01,
      GenusZeroModuli.gaugeHomCoord_two h02 h12, GenusZeroModuli.det2_def, GenusZeroModuli.det2_def]
    simp
  let K := AlgebraicClosure ℚ
  let _ : LinearOrder (Rest I i₀ i₁ i₂) := (Fintype.equivFin (Rest I i₀ i₁ i₂)).linearOrder
  let W₀ : MvPolynomial (Rest I i₀ i₁ i₂) K := MvPolynomial.X j₃ * (MvPolynomial.X j₃ - 1)
  have hW₀ : W₀ ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero j₃) fun h0 ↦ by
    have hv := congrArg (MvPolynomial.eval (0 : Rest I i₀ i₁ i₂ → K)) h0; simp at hv
  refine ratMapDegree_eq_of_exists_zariskiOpen (K := K)
    (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂)) N Q
    (PuncturedConfigSpace.map_discPoly_ne_zero _)
    (crossRatioDenMap_map_rat_ne_zero h01 h02 h12 eU eS)
    ⟨W₀, hW₀, fun y hy ↦ ?_⟩
  simp only [W₀, map_mul, map_sub, MvPolynomial.eval_X, map_one, mul_ne_zero_iff, sub_ne_zero] at hy
  have hfib : ratMapFiber K (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂)) N Q y = {y} := by
    ext x; simp only [mem_ratMapFiber_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hxy ↦ ?_⟩
    · have hxj := (hx.2 j₃).2
      rw [hN_val, hQ_val, map_neg, MvPolynomial.aeval_X, map_neg, map_one, neg_div_neg_eq,
        div_one] at hxj
      exact funext fun j ↦ by rw [Subsingleton.elim j j₃, hxj]
    · rw [hxy]
      refine ⟨(PuncturedConfigSpace.aeval_discPoly_ne_zero_iff y).mpr
        ⟨fun a b _ ↦ Subsingleton.elim a b, fun j ↦ by rwa [Subsingleton.elim j j₃]⟩,
        fun j ↦ by simp [Subsingleton.elim j j₃, hN_val, hQ_val]⟩
  rw [hfib]; exact ⟨Set.finite_singleton y, Set.ncard_singleton y⟩

private lemma rename_gaugeHomCoord {I₁ I₂ : Type*}
    {i₀ i₁ i₂ : I₁} {j₀ j₁ j₂ : I₂} (h01' : j₀ ≠ j₁) (h02' : j₀ ≠ j₂) (h12' : j₁ ≠ j₂)
    (f : I₁ → I₂) (fRest : Rest I₁ i₀ i₁ i₂ → Rest I₂ j₀ j₁ j₂)
    (hf0 : f i₀ = j₀) (hf1 : f i₁ = j₁) (hf2 : f i₂ = j₂)
    (hf_rest : ∀ k : Rest I₁ i₀ i₁ i₂, f k.1 = (fRest k).1) (i : I₁) (r : Fin 2) :
    MvPolynomial.rename fRest (GenusZeroModuli.gaugeHomCoord i₀ i₁ i₂ i r) =
      GenusZeroModuli.gaugeHomCoord j₀ j₁ j₂ (f i) r := by
  by_cases h0 : i = i₀
  · subst h0; rw [hf0, GenusZeroModuli.gaugeHomCoord_zero, GenusZeroModuli.gaugeHomCoord_zero]
    fin_cases r <;> simp
  · by_cases h1 : i = i₁
    · subst h1
      rw [hf1, GenusZeroModuli.gaugeHomCoord_one (Ne.symm h0),
        GenusZeroModuli.gaugeHomCoord_one h01']
      fin_cases r <;> simp
    · by_cases h2 : i = i₂
      · subst h2
        rw [hf2, GenusZeroModuli.gaugeHomCoord_two (Ne.symm h0) (Ne.symm h1),
          GenusZeroModuli.gaugeHomCoord_two h02' h12']
        fin_cases r <;> simp
      · let k : Rest I₁ i₀ i₁ i₂ := ⟨i, h0, h1, h2⟩
        rw [show i = k.1 from rfl, hf_rest k,
          GenusZeroModuli.gaugeHomCoord_rest, GenusZeroModuli.gaugeHomCoord_rest]
        fin_cases r <;> simp

private lemma rename_crossRatioNumPoly {I₁ I₂ : Type*}
    {i₀ i₁ i₂ : I₁} {j₀ j₁ j₂ : I₂} (h01' : j₀ ≠ j₁) (h02' : j₀ ≠ j₂) (h12' : j₁ ≠ j₂)
    (f : I₁ → I₂) (fRest : Rest I₁ i₀ i₁ i₂ → Rest I₂ j₀ j₁ j₂)
    (hf0 : f i₀ = j₀) (hf1 : f i₁ = j₁) (hf2 : f i₂ = j₂)
    (hf_rest : ∀ k : Rest I₁ i₀ i₁ i₂, f k.1 = (fRest k).1) (a b c d : I₁) :
    MvPolynomial.rename fRest (GenusZeroModuli.crossRatioNumPoly i₀ i₁ i₂ a b c d) =
      GenusZeroModuli.crossRatioNumPoly j₀ j₁ j₂ (f a) (f b) (f c) (f d) := by
  simp only [GenusZeroModuli.crossRatioNumPoly_def, GenusZeroModuli.det2_def,
    map_mul, map_sub, rename_gaugeHomCoord h01' h02' h12' f fRest hf0 hf1 hf2 hf_rest]

private lemma rename_crossRatioDenPoly {I₁ I₂ : Type*}
    {i₀ i₁ i₂ : I₁} {j₀ j₁ j₂ : I₂} (h01' : j₀ ≠ j₁) (h02' : j₀ ≠ j₂) (h12' : j₁ ≠ j₂)
    (f : I₁ → I₂) (fRest : Rest I₁ i₀ i₁ i₂ → Rest I₂ j₀ j₁ j₂)
    (hf0 : f i₀ = j₀) (hf1 : f i₁ = j₁) (hf2 : f i₂ = j₂)
    (hf_rest : ∀ k : Rest I₁ i₀ i₁ i₂, f k.1 = (fRest k).1) (a b c d : I₁) :
    MvPolynomial.rename fRest (GenusZeroModuli.crossRatioDenPoly i₀ i₁ i₂ a b c d) =
      GenusZeroModuli.crossRatioDenPoly j₀ j₁ j₂ (f a) (f b) (f c) (f d) := by
  simp only [GenusZeroModuli.crossRatioDenPoly_def, GenusZeroModuli.det2_def,
    map_mul, map_sub, rename_gaugeHomCoord h01' h02' h12' f fRest hf0 hf1 hf2 hf_rest]

private def finsetCastEquiv {I : Type*} {A B : Finset I} (h : A = B) : A ≃ B :=
  Equiv.cast (congrArg (fun S : Finset I ↦ (S : Type _)) h)

private lemma finsetCastEquiv_val {I : Type*} {A B : Finset I} (h : A = B) (x : A) :
    (finsetCastEquiv h x).1 = x.1 := by cases h; rfl

/-- Reindexing invariance of `crossRatioDegree` along a bijection `e : I₁ ≃ I₂`. -/
theorem crossRatioDegree_reindex {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (U : Finset (Finset I₁)) :
    crossRatioDegree I₂ (U.image (Finset.image e)) = crossRatioDegree I₁ U := by
  let U₂ := U.image (Finset.image e)
  have himg_inj : Function.Injective (Finset.image e) := fun A B hAB ↦ by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem e hx) with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · rcases Finset.mem_image.mp (hAB.symm ▸ Finset.mem_image_of_mem e hx) with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
  have hU₂_card : U₂.card = U.card := Finset.card_image_of_injective U himg_inj
  have hI_card : Fintype.card I₂ = Fintype.card I₁ := Fintype.card_congr e.symm
  have hfour_iff : (∀ S₂ ∈ U₂, S₂.card = 4) ↔ (∀ S₁ ∈ U, S₁.card = 4) := by
    simp only [U₂, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall_congr' fun S₁ ↦ by rw [Finset.card_image_of_injective S₁ e.injective]
  by_cases hvalid : 3 ≤ Fintype.card I₁ ∧ U.card + 3 = Fintype.card I₁ ∧ ∀ S ∈ U, S.card = 4
  · obtain ⟨h3le, hU_card, hU_four⟩ := hvalid
    by_cases h3 : Fintype.card I₁ = 3
    · have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hU0; simp only [Finset.image_empty]
      rw [crossRatioDegree_three_empty (hI_card.trans h3), crossRatioDegree_three_empty h3]
    · have h4 : 4 ≤ Fintype.card I₁ := by omega
      let eI : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
      let i₀ := eI ⟨0, by omega⟩; let i₁ := eI ⟨1, by omega⟩; let i₂ := eI ⟨2, by omega⟩
      have h01 : i₀ ≠ i₁ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (eI.injective h))
      have h02 : i₀ ≠ i₂ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (eI.injective h))
      have h12 : i₁ ≠ i₂ := fun h ↦ (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (eI.injective h))
      have hcardU : Fintype.card (Rest I₁ i₀ i₁ i₂) = Fintype.card U := by
        have hc := card_rest h01 h02 h12; rw [Fintype.card_coe]; omega
      let eU₁ : Rest I₁ i₀ i₁ i₂ ≃ U := Fintype.equivOfCardEq hcardU
      let eS₁ : ∀ S : U, Fin 4 ≃ S.1 := fun S ↦ Fintype.equivOfCardEq
        (by rw [Fintype.card_fin, Fintype.card_coe]; exact (hU_four S.1 S.2).symm)
      have h01' : e i₀ ≠ e i₁ := e.injective.ne h01
      have h02' : e i₀ ≠ e i₂ := e.injective.ne h02
      have h12' : e i₁ ≠ e i₂ := e.injective.ne h12
      let eRest : Rest I₁ i₀ i₁ i₂ ≃ Rest I₂ (e i₀) (e i₁) (e i₂) :=
        { toFun := fun k ↦ ⟨e k.1, e.injective.ne k.2.1, e.injective.ne k.2.2.1,
            e.injective.ne k.2.2.2⟩
          invFun := fun k ↦ ⟨e.symm k.1, fun h ↦ k.2.1 (e.symm_apply_eq.mp h),
            fun h ↦ k.2.2.1 (e.symm_apply_eq.mp h), fun h ↦ k.2.2.2 (e.symm_apply_eq.mp h)⟩
          left_inv := fun k ↦ Subtype.ext (e.symm_apply_apply k.1)
          right_inv := fun k ↦ Subtype.ext (e.apply_symm_apply k.1) }
      let eU_img : U ≃ U₂ := Equiv.ofBijective
        (fun S ↦ ⟨S.1.image e, Finset.mem_image_of_mem _ S.2⟩)
        ⟨fun A B h ↦ Subtype.ext (himg_inj (Subtype.ext_iff.mp h)),
         fun ⟨S₂, hS₂⟩ ↦ by
           rcases Finset.mem_image.mp hS₂ with ⟨S₁, hS₁, rfl⟩; exact ⟨⟨S₁, hS₁⟩, rfl⟩⟩
      let eU₂ : Rest I₂ (e i₀) (e i₁) (e i₂) ≃ U₂ := eRest.symm.trans (eU₁.trans eU_img)
      let eS_img : ∀ S : U, S.1 ≃ (eU_img S).1 := fun S ↦ Equiv.ofBijective
        (fun x ↦ ⟨e x.1, Finset.mem_image_of_mem e x.2⟩)
        ⟨fun x y h ↦ Subtype.ext (e.injective (Subtype.ext_iff.mp h)),
         fun ⟨y, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
      let eS₂ : ∀ S₂ : U₂, Fin 4 ≃ S₂.1 := fun S₂ ↦
        (eS₁ (eU_img.symm S₂)).trans ((eS_img (eU_img.symm S₂)).trans
          (finsetCastEquiv (congrArg Subtype.val (eU_img.apply_symm_apply S₂))))
      rw [crossRatioDegree_eq_ratMapDegree h01' h02' h12' eU₂ eS₂,
        crossRatioDegree_eq_ratMapDegree h01 h02 h12 eU₁ eS₁]
      have hpt : ∀ (j₂ : Rest I₂ (e i₀) (e i₁) (e i₂)) (k : Fin 4),
          (eS₂ (eU₂ j₂) k).1 = e (eS₁ (eU₁ (eRest.symm j₂)) k).1 := by
        intro j₂ k
        have h1 : eU_img.symm (eU₂ j₂) = eU₁ (eRest.symm j₂) := eU_img.symm_apply_apply _
        have h2 : (eS₂ (eU₂ j₂) k).1 =
            (eS_img (eU_img.symm (eU₂ j₂)) (eS₁ (eU_img.symm (eU₂ j₂)) k)).1 :=
          finsetCastEquiv_val (congrArg Subtype.val (eU_img.apply_symm_apply (eU₂ j₂))) _
        rw [h2]
        change e (eS₁ (eU_img.symm (eU₂ j₂)) k).1 = _
        rw [h1]
      have hN_eq : crossRatioNumMap (e i₀) (e i₁) (e i₂) eU₂ eS₂ =
          fun j₂ ↦ MvPolynomial.rename eRest
            (crossRatioNumMap i₀ i₁ i₂ eU₁ eS₁ (eRest.symm j₂)) := funext fun j₂ ↦ by
        rw [crossRatioNumMap_apply, crossRatioNumMap_apply,
          rename_crossRatioNumPoly h01' h02' h12' e eRest rfl rfl rfl (fun _ ↦ rfl),
          hpt j₂ 0, hpt j₂ 1, hpt j₂ 2, hpt j₂ 3]
      have hQ_eq : crossRatioDenMap (e i₀) (e i₁) (e i₂) eU₂ eS₂ =
          fun j₂ ↦ MvPolynomial.rename eRest
            (crossRatioDenMap i₀ i₁ i₂ eU₁ eS₁ (eRest.symm j₂)) := funext fun j₂ ↦ by
        rw [crossRatioDenMap_apply, crossRatioDenMap_apply,
          rename_crossRatioDenPoly h01' h02' h12' e eRest rfl rfl rfl (fun _ ↦ rfl),
          hpt j₂ 0, hpt j₂ 1, hpt j₂ 2, hpt j₂ 3]
      rw [hN_eq, hQ_eq]
      exact ratMapDegree_reindex eRest
        (crossRatioNumMap i₀ i₁ i₂ eU₁ eS₁) (crossRatioDenMap i₀ i₁ i₂ eU₁ eS₁)
        (crossRatioDenMap_map_rat_ne_zero h01 h02 h12 eU₁ eS₁)
  · have hnot₂ : ¬ (3 ≤ Fintype.card I₂ ∧ U₂.card + 3 = Fintype.card I₂ ∧
        ∀ S₂ ∈ U₂, S₂.card = 4) := by rw [hI_card, hU₂_card, hfour_iff]; exact hvalid
    rw [crossRatioDegree_eq_zero_of_not_valid hnot₂, crossRatioDegree_eq_zero_of_not_valid hvalid]

end CrossRatioDegreeDef

/-! ### Generic Zariski-open fiber counting and uniqueness -/

section GenericFiberCounting

/-- **Chart-level generic Zariski-open fiber counting and Jacobian nondegeneracy**:
for any gauge choice `(i₀, i₁, i₂)`, `eU`, `eS`, there exists a nonzero polynomial
`W : MvPolynomial (Rest I i₀ i₁ i₂) ℚ` such that over every algebraically closed characteristic-zero
field `K` and every `y` with `aeval y W ≠ 0`, the chart fiber of the cross-ratio map is finite of
cardinality `crossRatioDegree I U` and the cleared-system Jacobian matrix has nonzero determinant
at every fiber point. -/
theorem exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (eU : Rest I i₀ i₁ i₂ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    [LinearOrder (Rest I i₀ i₁ i₂)] :
    ∃ W : MvPolynomial (Rest I i₀ i₁ i₂) ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (y : Rest I i₀ i₁ i₂ → K),
        MvPolynomial.aeval y W ≠ 0 →
        (ratMapFiber K (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂))
          (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) y).Finite ∧
        (ratMapFiber K (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂))
          (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) y).ncard =
          crossRatioDegree I U ∧
        ∀ x ∈ ratMapFiber K (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂))
          (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) y,
          (TauCeti.jacobiMatrixAt (ratMapClearedPoly
            (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS) y) x).det ≠ 0 := by
  obtain ⟨W, hW0, hW⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq_cleared
    (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂))
    (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS)
    (PuncturedConfigSpace.map_discPoly_ne_zero _)
    (crossRatioDenMap_map_rat_ne_zero h01 h02 h12 eU eS)
  refine ⟨W, hW0, fun K _ _ _ y hy ↦ ?_⟩
  obtain ⟨hfin, hcard, hjac⟩ := hW K y hy
  exact ⟨hfin, hcard.trans (crossRatioDegree_eq_ratMapDegree h01 h02 h12 eU eS).symm, hjac⟩

/-- **Intrinsic moduli generic Zariski-open fiber counting**: for `3 ≤ |I|`, `|U| + 3 = |I|`, and
any `4`-element markings `eS : ∀ S : U, Fin 4 ≃ S.1`, there exists a nonzero polynomial
`W : MvPolynomial U ℚ` such that over every algebraically closed characteristic-zero field `K` and
every `target : ∀ S : U, GenusZeroModuli K S.1` outside `{W = 0}`, the moduli fiber of
`GenusZeroModuli.forgetProd Subtype.val` over `target` is finite of cardinality
`crossRatioDegree I U`. -/
theorem exists_zariskiOpen_crossRatio_fiber_ncard_eq {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} (hcard : 3 ≤ Fintype.card I)
    (hU_card : U.card + 3 = Fintype.card I) (eS : ∀ S : U, Fin 4 ≃ S.1) :
    ∃ W : MvPolynomial U ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
        (target : ∀ S : U, GenusZeroModuli K S.1),
        MvPolynomial.aeval
          (fun S : U ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1) W ≠ 0 →
        ({c : GenusZeroModuli K I | GenusZeroModuli.forgetProd Subtype.val c = target}).Finite ∧
        ({c : GenusZeroModuli K I | GenusZeroModuli.forgetProd Subtype.val c = target}).ncard =
          crossRatioDegree I U := by
  by_cases h3 : Fintype.card I = 3
  · have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hU0
    refine ⟨1, one_ne_zero, fun K _ _ _ _ target _ ↦ ?_⟩
    rw [crossRatioDegree_three_empty h3]
    let eI : Fin 3 ≃ I := (finCongr h3.symm).trans (Fintype.equivFin I).symm
    let eMod : GenusZeroModuli K I ≃ GenusZeroModuli K (Fin 3) := GenusZeroModuli.reindex eI
    have hsub : Subsingleton (GenusZeroModuli K I) := eMod.injective.subsingleton
    let c₀ : GenusZeroModuli K I := eMod.symm default
    have hset : {c : GenusZeroModuli K I | GenusZeroModuli.forgetProd Subtype.val c = target} =
        {c₀} := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun _ ↦ Subsingleton.elim c c₀, fun hc ↦ ?_⟩
      subst hc; funext S; exact absurd S.2 (Finset.notMem_empty S.1)
    rw [hset]; exact ⟨Set.finite_singleton c₀, Set.ncard_singleton c₀⟩
  · have h4 : 4 ≤ Fintype.card I := by omega
    let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let i₀ := eI ⟨0, by omega⟩; let i₁ := eI ⟨1, by omega⟩; let i₂ := eI ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (eI.injective h))
    have h02 : i₀ ≠ i₂ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (eI.injective h))
    have h12 : i₁ ≠ i₂ := fun h ↦ (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (eI.injective h))
    have hcardU : Fintype.card (Rest I i₀ i₁ i₂) = Fintype.card U := by
      have hc := card_rest h01 h02 h12; rw [Fintype.card_coe]; omega
    let eU : Rest I i₀ i₁ i₂ ≃ U := Fintype.equivOfCardEq hcardU
    let _ : LinearOrder (Rest I i₀ i₁ i₂) := (Fintype.equivFin (Rest I i₀ i₁ i₂)).linearOrder
    obtain ⟨W_chart, hW_chart0, hW_chart⟩ :=
      exists_zariskiOpen_crossRatio_chart_fiber_ncard_eq h01 h02 h12 eU eS
    let W : MvPolynomial U ℚ := MvPolynomial.rename eU W_chart
    have hW0 : W ≠ 0 := fun h0 ↦ hW_chart0
      (MvPolynomial.rename_injective eU eU.injective (h0.trans (map_zero _).symm))
    refine ⟨W, hW0, fun K _ _ _ _ target hy ↦ ?_⟩
    have hy_chart : MvPolynomial.aeval
        (fun j : Rest I i₀ i₁ i₂ ↦ (GenusZeroModuli.fourPointEquiv (eS (eU j)) (target (eU j))).1)
        W_chart ≠ 0 := by dsimp only [W] at hy; rwa [MvPolynomial.aeval_rename] at hy
    obtain ⟨hfin_chart, hcard_chart, _⟩ := hW_chart K _ hy_chart
    let eFib := crossRatioChartFiberEquivModuli h01 h02 h12 eU eS target
    have hfin_mod : ({c : GenusZeroModuli K I |
        GenusZeroModuli.forgetProd Subtype.val c = target}).Finite := by
      have : Finite (ratMapFiber K (PuncturedConfigSpace.discPoly (Rest I i₀ i₁ i₂))
          (crossRatioNumMap i₀ i₁ i₂ eU eS) (crossRatioDenMap i₀ i₁ i₂ eU eS)
          (fun j ↦ (GenusZeroModuli.fourPointEquiv (eS (eU j)) (target (eU j))).1)) :=
        hfin_chart.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ eFib)
    exact ⟨hfin_mod, (Set.ncard_congr' eFib.symm).trans hcard_chart⟩

/-- **Uniqueness from an open moduli fiber count**: if over some algebraically closed
characteristic-zero field `K` and nonzero polynomial `W₀ : MvPolynomial U K`, every target
outside `{W₀ = 0}` has finite moduli fiber of cardinality `d`, then `crossRatioDegree I U = d`. -/
theorem crossRatioDegree_eq_of_exists_zariskiOpen {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    {U : Finset (Finset I)} (hcard : 3 ≤ Fintype.card I)
    (hU_card : U.card + 3 = Fintype.card I) (eS : ∀ S : U, Fin 4 ≃ S.1)
    {d : ℕ}
    (hopen : ∃ W₀ : MvPolynomial U K, W₀ ≠ 0 ∧
      ∀ target : ∀ S : U, GenusZeroModuli K S.1,
        MvPolynomial.eval
          (fun S : U ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1) W₀ ≠ 0 →
        ({c : GenusZeroModuli K I | GenusZeroModuli.forgetProd Subtype.val c = target}).Finite ∧
        ({c : GenusZeroModuli K I | GenusZeroModuli.forgetProd Subtype.val c = target}).ncard = d) :
    crossRatioDegree I U = d := by
  obtain ⟨W₁, hW₁0, hW₁⟩ := exists_zariskiOpen_crossRatio_fiber_ncard_eq hcard hU_card eS
  obtain ⟨W₀, hW₀0, hW₀⟩ := hopen
  have hW₁K0 : W₁.map (algebraMap ℚ K) ≠ 0 := fun h0 ↦ hW₁0
    (MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      (h0.trans (map_zero (MvPolynomial.map (algebraMap ℚ K))).symm))
  let W_punct : MvPolynomial U K := ∏ S : U, MvPolynomial.X S * (MvPolynomial.X S - 1)
  have hW_punct0 : W_punct ≠ 0 := Finset.prod_ne_zero_iff.mpr fun S _ ↦
    mul_ne_zero (MvPolynomial.X_ne_zero S) fun h0 ↦ by
      have hv := congrArg (MvPolynomial.eval (0 : U → K)) h0; simp at hv
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero (mul_ne_zero hW₁K0 hW₀0) hW_punct0)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hy
  have hy_01 : ∀ S : U, y S ≠ 0 ∧ y S ≠ 1 := fun S ↦ by
    have hp := hy.2
    simp only [W_punct, map_prod, map_mul, map_sub, MvPolynomial.eval_X, map_one] at hp
    have hS := Finset.prod_ne_zero_iff.mp hp S (Finset.mem_univ S)
    rwa [mul_ne_zero_iff, sub_ne_zero] at hS
  let target : ∀ S : U, GenusZeroModuli K S.1 := fun S ↦
    (GenusZeroModuli.fourPointEquiv (eS S)).symm ⟨y S, hy_01 S⟩
  have hcoord : (fun S : U ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1) = y :=
    funext fun S ↦ congrArg Subtype.val
      (Equiv.apply_symm_apply (GenusZeroModuli.fourPointEquiv (eS S)) ⟨y S, hy_01 S⟩)
  have hy₁ : MvPolynomial.aeval
      (fun S : U ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1) W₁ ≠ 0 := by
    rw [hcoord]; simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hy.1.1
  have hy₀ : MvPolynomial.eval
      (fun S : U ↦ (GenusZeroModuli.fourPointEquiv (eS S) (target S)).1) W₀ ≠ 0 := by
    rw [hcoord]; exact hy.1.2
  exact (hW₁ K target hy₁).2.symm.trans (hW₀ target hy₀).2

end GenericFiberCounting

/-! ### Surplus vanishing and three-overlap multiplicativity -/

section SurplusAndThreeOverlap

private lemma vars_neg_eq {ι : Type*} (q : MvPolynomial ι ℤ) : (-q).vars = q.vars := by
  rw [show -q = MvPolynomial.C (-1 : ℤ) * q by simp,
    MvPolynomial.vars_C_mul (-1 : ℤ) (by decide) q]

private lemma vars_sub_subset {ι : Type*} [DecidableEq ι] (p q : MvPolynomial ι ℤ) :
    (p - q).vars ⊆ p.vars ∪ q.vars := by
  rw [sub_eq_add_neg, ← vars_neg_eq q]; exact MvPolynomial.vars_add_subset p (-q)

private lemma vars_gaugeHomCoord_subset {I : Type*}
    {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {V : Finset (Rest I i₀ i₁ i₂)} {V_I : Finset I}
    (hV : ∀ j : Rest I i₀ i₁ i₂, j.1 ∈ V_I → j ∈ V)
    {i : I} (hi : i ∈ V_I) (r : Fin 2) :
    (GenusZeroModuli.gaugeHomCoord i₀ i₁ i₂ i r).vars ⊆ V := by
  by_cases h0 : i = i₀
  · subst h0; rw [GenusZeroModuli.gaugeHomCoord_zero]; fin_cases r <;> simp
  · by_cases h1 : i = i₁
    · subst h1; rw [GenusZeroModuli.gaugeHomCoord_one h01]; fin_cases r <;> simp
    · by_cases h2 : i = i₂
      · subst h2; rw [GenusZeroModuli.gaugeHomCoord_two h02 h12]; fin_cases r <;> simp
      · let j : Rest I i₀ i₁ i₂ := ⟨i, h0, h1, h2⟩
        rw [show i = j.1 from rfl, GenusZeroModuli.gaugeHomCoord_rest]
        fin_cases r <;> simp [hV j hi]

private lemma vars_det2_gaugeHomCoord_subset {I : Type*}
    {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {V : Finset (Rest I i₀ i₁ i₂)} {V_I : Finset I}
    (hV : ∀ j : Rest I i₀ i₁ i₂, j.1 ∈ V_I → j ∈ V)
    {a b : I} (ha : a ∈ V_I) (hb : b ∈ V_I) :
    (GenusZeroModuli.det2
      (GenusZeroModuli.gaugeHomCoord i₀ i₁ i₂ a)
      (GenusZeroModuli.gaugeHomCoord i₀ i₁ i₂ b)).vars ⊆ V := by
  classical
  rw [GenusZeroModuli.det2_def]
  refine (vars_sub_subset _ _).trans (Finset.union_subset ?_ ?_)
  · exact (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (vars_gaugeHomCoord_subset h01 h02 h12 hV ha 0)
        (vars_gaugeHomCoord_subset h01 h02 h12 hV hb 1))
  · exact (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (vars_gaugeHomCoord_subset h01 h02 h12 hV ha 1)
        (vars_gaugeHomCoord_subset h01 h02 h12 hV hb 0))

/-- **Surplus vanishing**: if `U' ⊆ U` is nonempty and covers strictly fewer than `|U'| + 3`
elements of `I`, then `crossRatioDegree I U = 0`. -/
theorem crossRatioDegree_surplus {I : Type*} [Fintype I] [DecidableEq I]
    {U U' : Finset (Finset I)} (hsub : U' ⊆ U) (hne : U'.Nonempty)
    (hcard : (U'.biUnion id).card < U'.card + 3) :
    crossRatioDegree I U = 0 := by
  by_cases hvalid : 3 ≤ Fintype.card I ∧ U.card + 3 = Fintype.card I ∧ ∀ S ∈ U, S.card = 4
  · obtain ⟨_, hU_card, hU_four⟩ := hvalid
    set V_I : Finset I := U'.biUnion id
    obtain ⟨S₀, hS₀⟩ := hne
    have h4_VI : 4 ≤ V_I.card :=
      (hU_four S₀ (hsub hS₀)).symm.trans_le
        (Finset.card_le_card (Finset.subset_biUnion_of_mem id hS₀))
    let eV : Fin V_I.card ≃ V_I :=
      (finCongr (Fintype.card_coe V_I).symm).trans (Fintype.equivFin V_I).symm
    let i₀ : I := (eV ⟨0, by omega⟩).1; let i₁ : I := (eV ⟨1, by omega⟩).1
    let i₂ : I := (eV ⟨2, by omega⟩).1
    have hi₀ : i₀ ∈ V_I := (eV ⟨0, by omega⟩).2
    have hi₁ : i₁ ∈ V_I := (eV ⟨1, by omega⟩).2
    have hi₂ : i₂ ∈ V_I := (eV ⟨2, by omega⟩).2
    have h01 : i₀ ≠ i₁ := fun h ↦
      (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (eV.injective (Subtype.ext h)))
    have h02 : i₀ ≠ i₂ := fun h ↦
      (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (eV.injective (Subtype.ext h)))
    have h12 : i₁ ≠ i₂ := fun h ↦
      (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (eV.injective (Subtype.ext h)))
    have hcardU : Fintype.card (Rest I i₀ i₁ i₂) = Fintype.card U := by
      have hc := card_rest h01 h02 h12; rw [Fintype.card_coe]; omega
    let eU : Rest I i₀ i₁ i₂ ≃ U := Fintype.equivOfCardEq hcardU
    let eS : ∀ S : U, Fin 4 ≃ S.1 := fun S ↦ Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_coe]; exact (hU_four S.1 S.2).symm)
    rw [crossRatioDegree_eq_ratMapDegree h01 h02 h12 eU eS]
    let J : Finset (Rest I i₀ i₁ i₂) := Finset.univ.filter (fun j ↦ (eU j).1 ∈ U')
    let V : Finset (Rest I i₀ i₁ i₂) := Finset.univ.filter (fun j ↦ j.1 ∈ V_I)
    have hJ_card : J.card = U'.card := by
      have himg : J.image (fun j : Rest I i₀ i₁ i₂ ↦ (eU j).1) = U' := by
        ext S; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hjU', hjS⟩ ↦ hjS ▸ hjU',
          fun hSU' ↦ ⟨eU.symm ⟨S, hsub hSU'⟩, by simpa using hSU', by simp⟩⟩
      rw [← himg]
      exact (Finset.card_image_of_injective J (fun _ _ hab ↦ eU.injective (Subtype.ext hab))).symm
    have hV_card : V.card + 3 = V_I.card := by
      have himg : V.image Subtype.val = V_I \ ({i₀, i₁, i₂} : Finset I) := by
        ext i
        simp only [V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Subtype.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, ⟨ha0, ha1, ha2⟩, haV, rfl⟩; exact ⟨haV, by push Not; exact ⟨ha0, ha1, ha2⟩⟩
        · rintro ⟨hiV, hi_not⟩; push Not at hi_not; exact ⟨i, hi_not, hiV, rfl⟩
      have hsub3 : ({i₀, i₁, i₂} : Finset I) ⊆ V_I := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({i₀, i₁, i₂} : Finset I).card = 3 := by
        simp [Finset.card_insert_of_notMem, h01, h02, h12]
      rw [← Finset.card_image_of_injective V Subtype.val_injective, himg, ← hcard3]
      exact Finset.card_sdiff_add_card_eq_card hsub3
    have hVJ : V.card < J.card := by omega
    refine ratMapDegree_eq_zero_of_dependent_subset hVJ fun j hj ↦ ?_
    have hjU' : (eU j).1 ∈ U' := (Finset.mem_filter.mp hj).2
    have hmem_VI : ∀ k : Fin 4, (eS (eU j) k).1 ∈ V_I := fun k ↦
      Finset.subset_biUnion_of_mem id hjU' (eS (eU j) k).2
    have hV_mem : ∀ k : Rest I i₀ i₁ i₂, k.1 ∈ V_I → k ∈ V := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    refine ⟨?_, ?_⟩
    · rw [crossRatioNumMap_apply, GenusZeroModuli.crossRatioNumPoly_def]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        (vars_det2_gaugeHomCoord_subset h01 h02 h12 hV_mem (hmem_VI 3) (hmem_VI 0))
        (vars_det2_gaugeHomCoord_subset h01 h02 h12 hV_mem (hmem_VI 1) (hmem_VI 2)))
    · rw [crossRatioDenMap_apply, GenusZeroModuli.crossRatioDenPoly_def]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        (vars_det2_gaugeHomCoord_subset h01 h02 h12 hV_mem (hmem_VI 3) (hmem_VI 2))
        (vars_det2_gaugeHomCoord_subset h01 h02 h12 hV_mem (hmem_VI 1) (hmem_VI 0)))
  · exact crossRatioDegree_eq_zero_of_not_valid hvalid

private lemma subtype_injOn_of_forall_subset {I : Type*} [DecidableEq I]
    {A : Finset I} {𝒰 : Finset (Finset I)} (h𝒰 : ∀ S ∈ 𝒰, S ⊆ A) :
    Set.InjOn (Finset.subtype (· ∈ A)) 𝒰 := by
  intro S₁ hS₁ S₂ hS₂ hEq; ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' : (⟨x, h𝒰 S₁ hS₁ hx⟩ : A) ∈ S₁.subtype (· ∈ A) := Finset.mem_subtype.mpr hx
    rw [hEq] at hx'; exact Finset.mem_subtype.mp hx'
  · have hx' : (⟨x, h𝒰 S₂ hS₂ hx⟩ : A) ∈ S₂.subtype (· ∈ A) := Finset.mem_subtype.mpr hx
    rw [← hEq] at hx'; exact Finset.mem_subtype.mp hx'

private def subtypeValFinsetEquiv {I : Type*} [DecidableEq I]
    {A S : Finset I} (hSA : S ⊆ A) : S.subtype (· ∈ A) ≃ S where
  toFun u := ⟨u.1.1, Finset.mem_subtype.mp u.2⟩
  invFun v := ⟨⟨v.1, hSA v.2⟩, Finset.mem_subtype.mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_subtype_of_subset {I : Type*} [DecidableEq I]
    {S A : Finset I} (hSA : S ⊆ A) : (S.subtype (· ∈ A)).card = S.card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (subtypeValFinsetEquiv hSA)

private lemma image_subtype_val_of_subset {I : Type*} [DecidableEq I]
    {S A : Finset I} (hSA : S ⊆ A) : (S.subtype (· ∈ A)).image Subtype.val = S := by
  ext x; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hSA hx, hx, rfl⟩⟩

private lemma subtype_image_subtype_val_eq {I : Type*} [DecidableEq I]
    {A : Finset I} (s : Finset A) : (s.image Subtype.val).subtype (· ∈ A) = s := by
  ext a
  simp only [Finset.mem_subtype, Finset.mem_image, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨a.2, ha⟩⟩

private def univFinsetEquiv {I : Type*} [Fintype I]
    {A : Finset I} (hA : A = Finset.univ) : A ≃ I where
  toFun := Subtype.val
  invFun i := ⟨i, hA ▸ Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma image_subtype_univ_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A : Finset I} (hA : A = Finset.univ) (U : Finset (Finset I)) :
    (U.image (Finset.subtype (· ∈ A))).image (Finset.image (univFinsetEquiv hA)) = U := by
  ext S; simp only [Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨S', hS'U, rfl⟩, rfl⟩⟩
    have hS'_eq : (S'.subtype (· ∈ A)).image (univFinsetEquiv hA) = S' := by
      ext x; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hA ▸ Finset.mem_univ x, hx, rfl⟩⟩
    rwa [hS'_eq]
  · intro hSU
    refine ⟨S.subtype (· ∈ A), ⟨S, hSU, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hA ▸ Finset.mem_univ x, hx, rfl⟩⟩

private def threeOverlapRestEquiv {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ : I} {X Y : Finset I} (hXY : Disjoint X Y)
    (hunion : ({i₁, i₂, i₃} : Finset I) ∪ X ∪ Y = Finset.univ)
    (hi₁_AX : i₁ ∈ ({i₁, i₂, i₃} : Finset I) ∪ X) (hi₂_AX : i₂ ∈ ({i₁, i₂, i₃} : Finset I) ∪ X)
    (hi₃_AX : i₃ ∈ ({i₁, i₂, i₃} : Finset I) ∪ X) (hi₁_AY : i₁ ∈ ({i₁, i₂, i₃} : Finset I) ∪ Y)
    (hi₂_AY : i₂ ∈ ({i₁, i₂, i₃} : Finset I) ∪ Y) (hi₃_AY : i₃ ∈ ({i₁, i₂, i₃} : Finset I) ∪ Y) :
    Rest ({i₁, i₂, i₃} ∪ X : Finset I) ⟨i₁, hi₁_AX⟩ ⟨i₂, hi₂_AX⟩ ⟨i₃, hi₃_AX⟩ ⊕
      Rest ({i₁, i₂, i₃} ∪ Y : Finset I) ⟨i₁, hi₁_AY⟩ ⟨i₂, hi₂_AY⟩ ⟨i₃, hi₃_AY⟩ ≃
    Rest I i₁ i₂ i₃ where
  toFun s := match s with
    | Sum.inl rx => ⟨rx.1.1, fun h ↦ rx.2.1 (Subtype.ext h),
        fun h ↦ rx.2.2.1 (Subtype.ext h), fun h ↦ rx.2.2.2 (Subtype.ext h)⟩
    | Sum.inr ry => ⟨ry.1.1, fun h ↦ ry.2.1 (Subtype.ext h),
        fun h ↦ ry.2.2.1 (Subtype.ext h), fun h ↦ ry.2.2.2 (Subtype.ext h)⟩
  invFun r :=
    have hr_notT : r.1 ∉ ({i₁, i₂, i₃} : Finset I) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨r.2.1, r.2.2.1, r.2.2.2⟩
    if hx : r.1 ∈ X then
      Sum.inl ⟨⟨r.1, Finset.mem_union_right _ hx⟩, fun h ↦ r.2.1 (congrArg Subtype.val h),
        fun h ↦ r.2.2.1 (congrArg Subtype.val h), fun h ↦ r.2.2.2 (congrArg Subtype.val h)⟩
    else
      have hy : r.1 ∈ Y := by
        have hu : r.1 ∈ ({i₁, i₂, i₃} : Finset I) ∪ X ∪ Y := by
          rw [hunion]; exact Finset.mem_univ r.1
        simp only [Finset.mem_union, hr_notT, hx, false_or] at hu; exact hu
      Sum.inr ⟨⟨r.1, Finset.mem_union_right _ hy⟩, fun h ↦ r.2.1 (congrArg Subtype.val h),
        fun h ↦ r.2.2.1 (congrArg Subtype.val h), fun h ↦ r.2.2.2 (congrArg Subtype.val h)⟩
  left_inv s := match s with
    | Sum.inl rx => by
      have hrx_notT : rx.1.1 ∉ ({i₁, i₂, i₃} : Finset I) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ rx.2.1 (Subtype.ext h), fun h ↦ rx.2.2.1 (Subtype.ext h),
          fun h ↦ rx.2.2.2 (Subtype.ext h)⟩
      have hrxX : rx.1.1 ∈ X := by
        have hm := rx.1.2; simp only [Finset.mem_union, hrx_notT, false_or] at hm; exact hm
      simp [hrxX]
    | Sum.inr ry => by
      have hry_notT : ry.1.1 ∉ ({i₁, i₂, i₃} : Finset I) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ ry.2.1 (Subtype.ext h), fun h ↦ ry.2.2.1 (Subtype.ext h),
          fun h ↦ ry.2.2.2 (Subtype.ext h)⟩
      have hryY : ry.1.1 ∈ Y := by
        have hm := ry.1.2; simp only [Finset.mem_union, hry_notT, false_or] at hm; exact hm
      simp [Finset.disjoint_right.mp hXY hryY]
  right_inv r := by dsimp only; split_ifs <;> rfl

private def threeOverlapSumEquiv {I : Type*} [DecidableEq I]
    {AX AY : Finset I} {U : Finset (Finset I)}
    (hU : ∀ S ∈ U, S ⊆ AX ∨ S ⊆ AY)
    (hdisj : Disjoint (U.filter (· ⊆ AX)) (U.filter (· ⊆ AY))) :
    ((U.filter (· ⊆ AX)).image (Finset.subtype (· ∈ AX))) ⊕
      ((U.filter (· ⊆ AY)).image (Finset.subtype (· ∈ AY))) ≃ U where
  toFun s := match s with
    | Sum.inl sX => ⟨sX.1.image Subtype.val, by
        rcases Finset.mem_image.mp sX.2 with ⟨S, hSX, hS_eq⟩
        rw [← hS_eq, image_subtype_val_of_subset (Finset.mem_filter.mp hSX).2]
        exact (Finset.mem_filter.mp hSX).1⟩
    | Sum.inr sY => ⟨sY.1.image Subtype.val, by
        rcases Finset.mem_image.mp sY.2 with ⟨S, hSY, hS_eq⟩
        rw [← hS_eq, image_subtype_val_of_subset (Finset.mem_filter.mp hSY).2]
        exact (Finset.mem_filter.mp hSY).1⟩
  invFun S :=
    if hSAX : S.1 ⊆ AX then
      Sum.inl ⟨S.1.subtype (· ∈ AX),
        Finset.mem_image.mpr ⟨S.1, Finset.mem_filter.mpr ⟨S.2, hSAX⟩, rfl⟩⟩
    else
      Sum.inr ⟨S.1.subtype (· ∈ AY), Finset.mem_image.mpr
        ⟨S.1, Finset.mem_filter.mpr ⟨S.2, (hU S.1 S.2).resolve_left hSAX⟩, rfl⟩⟩
  left_inv s := match s with
    | Sum.inl sX => by
      have hsub : sX.1.image (Subtype.val : AX → I) ⊆ AX := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
      simp only [hsub, ↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (subtype_image_subtype_val_eq sX.1))
    | Sum.inr sY => by
      rcases Finset.mem_image.mp sY.2 with ⟨S, hSY, hS_eq⟩
      have hnotAX : ¬ (sY.1.image (Subtype.val : AY → I) ⊆ AX) := by
        rw [← hS_eq, image_subtype_val_of_subset (Finset.mem_filter.mp hSY).2]
        intro hSAX
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSY).1, hSAX⟩) hSY
      simp only [hnotAX, ↓reduceDIte]
      exact congrArg Sum.inr (Subtype.ext (subtype_image_subtype_val_eq sY.1))
  right_inv S := by
    dsimp only; split_ifs with hSAX
    · exact Subtype.ext (image_subtype_val_of_subset hSAX)
    · exact Subtype.ext (image_subtype_val_of_subset ((hU S.1 S.2).resolve_left hSAX))

/-- **Three-overlap multiplicativity**: if `I = {i₁, i₂, i₃} ⊔ X ⊔ Y` and every `S ∈ U` is
contained in either `AX = {i₁, i₂, i₃} ∪ X` or `AY = {i₁, i₂, i₃} ∪ Y`, then `crossRatioDegree I U`
equals `crossRatioDegree AX UX_sub * crossRatioDegree AY UY_sub` when `|UX| = |X|`, and `0`
otherwise. -/
theorem crossRatioDegree_three_overlap {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {X Y : Finset I}
    (hTX : Disjoint ({i₁, i₂, i₃} : Finset I) X)
    (hTY : Disjoint ({i₁, i₂, i₃} : Finset I) Y)
    (hXY : Disjoint X Y)
    (hunion : ({i₁, i₂, i₃} : Finset I) ∪ X ∪ Y = Finset.univ)
    {U : Finset (Finset I)}
    (hU : ∀ S ∈ U, S ⊆ ({i₁, i₂, i₃} : Finset I) ∪ X ∨ S ⊆ ({i₁, i₂, i₃} : Finset I) ∪ Y) :
    let AX : Finset I := {i₁, i₂, i₃} ∪ X
    let AY : Finset I := {i₁, i₂, i₃} ∪ Y
    let UX : Finset (Finset I) := U.filter (· ⊆ AX)
    let UY : Finset (Finset I) := U.filter (· ⊆ AY)
    let UX_sub : Finset (Finset AX) := UX.image (Finset.subtype (· ∈ AX))
    let UY_sub : Finset (Finset AY) := UY.image (Finset.subtype (· ∈ AY))
    crossRatioDegree I U =
      if UX.card = X.card then crossRatioDegree AX UX_sub * crossRatioDegree AY UY_sub else 0 := by
  dsimp only
  set T : Finset I := {i₁, i₂, i₃}
  set AX : Finset I := T ∪ X; set AY : Finset I := T ∪ Y
  set UX : Finset (Finset I) := U.filter (· ⊆ AX)
  set UY : Finset (Finset I) := U.filter (· ⊆ AY)
  set UX_sub : Finset (Finset AX) := UX.image (Finset.subtype (· ∈ AX))
  set UY_sub : Finset (Finset AY) := UY.image (Finset.subtype (· ∈ AY))
  have hT_card : T.card = 3 := by simp [T, Finset.card_insert_of_notMem, h12, h13, h23]
  have hAX_card : AX.card = X.card + 3 := by
    rw [Finset.card_union_of_disjoint hTX, hT_card, add_comm]
  have hAY_card : AY.card = Y.card + 3 := by
    rw [Finset.card_union_of_disjoint hTY, hT_card, add_comm]
  have hI_card : Fintype.card I = X.card + Y.card + 3 := by
    have hdisj : Disjoint (T ∪ X) Y := Finset.disjoint_union_left.mpr ⟨hTY, hXY⟩
    have hc : (T ∪ X ∪ Y).card = Fintype.card I := by rw [hunion, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj, hAX_card] at hc; omega
  have hUX_sub_card : UX_sub.card = UX.card := Finset.card_image_of_injOn
    (subtype_injOn_of_forall_subset fun S hS ↦ (Finset.mem_filter.mp hS).2)
  have hUY_sub_card : UY_sub.card = UY.card := Finset.card_image_of_injOn
    (subtype_injOn_of_forall_subset fun S hS ↦ (Finset.mem_filter.mp hS).2)
  have hAX_inter_AY : AX ∩ AY = T := by
    ext x; simp only [AX, AY, Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hxT ↦ ⟨Or.inl hxT, Or.inl hxT⟩⟩
    rintro ⟨hxT | hxX, hxT' | hxY⟩
    · exact hxT
    · exact hxT
    · exact hxT'
    · exact absurd hxY (Finset.disjoint_left.mp hXY hxX)
  have hunion_U : UX ∪ UY = U := by
    ext S; simp only [UX, UY, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hS ↦ (hU S hS).elim (fun h ↦ Or.inl ⟨hS, h⟩) (fun h ↦ Or.inr ⟨hS, h⟩)⟩
  by_cases hfour : ∀ S ∈ U, S.card = 4
  · have hdisj_U : Disjoint UX UY := Finset.disjoint_left.mpr fun S hSX hSY ↦ by
      have hsubT : S ⊆ T := by
        rw [← hAX_inter_AY]
        exact Finset.subset_inter (Finset.mem_filter.mp hSX).2 (Finset.mem_filter.mp hSY).2
      have hle := Finset.card_le_card hsubT; have hS4 := hfour S (Finset.mem_filter.mp hSX).1; omega
    have hU_card_sum : U.card = UX.card + UY.card := by
      rw [← hunion_U, Finset.card_union_of_disjoint hdisj_U]
    by_cases hU_card : U.card + 3 = Fintype.card I
    · split_ifs with hUX_eq
      · have hUY_eq : UY.card = Y.card := by omega
        by_cases hX0 : X = ∅
        · have hUX0 : UX = ∅ := Finset.card_eq_zero.mp (by rw [hUX_eq, hX0, Finset.card_empty])
          have hdegX : crossRatioDegree AX UX_sub = 1 := by
            rw [show UX_sub = ∅ by simp [UX_sub, hUX0]]
            exact crossRatioDegree_three_empty (by rw [Fintype.card_coe, hAX_card, hX0]; simp)
          have hAY_univ : AY = Finset.univ := by
            have hu : T ∪ X ∪ Y = Finset.univ := hunion; rwa [hX0, Finset.union_empty] at hu
          have hUY_eq_U : UY = U := by
            have hu := hunion_U; rwa [hUX0, Finset.empty_union] at hu
          have himg_eq : UY_sub.image (Finset.image (univFinsetEquiv hAY_univ)) = U := by
            simpa only [UY_sub, hUY_eq_U] using image_subtype_univ_eq hAY_univ U
          rw [hdegX, one_mul, ← himg_eq, crossRatioDegree_reindex (univFinsetEquiv hAY_univ) UY_sub]
        · by_cases hY0 : Y = ∅
          · have hUY0 : UY = ∅ := Finset.card_eq_zero.mp (by rw [hUY_eq, hY0, Finset.card_empty])
            have hdegY : crossRatioDegree AY UY_sub = 1 := by
              rw [show UY_sub = ∅ by simp [UY_sub, hUY0]]
              exact crossRatioDegree_three_empty (by rw [Fintype.card_coe, hAY_card, hY0]; simp)
            have hAX_univ : AX = Finset.univ := by
              have hu : T ∪ X ∪ Y = Finset.univ := hunion; rwa [hY0, Finset.union_empty] at hu
            have hUX_eq_U : UX = U := by
              have hu := hunion_U; rwa [hUY0, Finset.union_empty] at hu
            have himg_eq : UX_sub.image (Finset.image (univFinsetEquiv hAX_univ)) = U := by
              simpa only [UX_sub, hUX_eq_U] using image_subtype_univ_eq hAX_univ U
            rw [hdegY, mul_one, ← himg_eq,
              crossRatioDegree_reindex (univFinsetEquiv hAX_univ) UX_sub]
          · have hi₁_T : i₁ ∈ T := by simp [T]
            have hi₂_T : i₂ ∈ T := by simp [T]
            have hi₃_T : i₃ ∈ T := by simp [T]
            let a₁ : AX := ⟨i₁, Finset.mem_union_left _ hi₁_T⟩
            let a₂ : AX := ⟨i₂, Finset.mem_union_left _ hi₂_T⟩
            let a₃ : AX := ⟨i₃, Finset.mem_union_left _ hi₃_T⟩
            let b₁ : AY := ⟨i₁, Finset.mem_union_left _ hi₁_T⟩
            let b₂ : AY := ⟨i₂, Finset.mem_union_left _ hi₂_T⟩
            let b₃ : AY := ⟨i₃, Finset.mem_union_left _ hi₃_T⟩
            have ha12 : a₁ ≠ a₂ := fun h ↦ h12 (congrArg Subtype.val h)
            have ha13 : a₁ ≠ a₃ := fun h ↦ h13 (congrArg Subtype.val h)
            have ha23 : a₂ ≠ a₃ := fun h ↦ h23 (congrArg Subtype.val h)
            have hb12 : b₁ ≠ b₂ := fun h ↦ h12 (congrArg Subtype.val h)
            have hb13 : b₁ ≠ b₃ := fun h ↦ h13 (congrArg Subtype.val h)
            have hb23 : b₂ ≠ b₃ := fun h ↦ h23 (congrArg Subtype.val h)
            let eR := threeOverlapRestEquiv hXY hunion
              (Finset.mem_union_left _ hi₁_T) (Finset.mem_union_left _ hi₂_T)
              (Finset.mem_union_left _ hi₃_T) (Finset.mem_union_left _ hi₁_T)
              (Finset.mem_union_left _ hi₂_T) (Finset.mem_union_left _ hi₃_T)
            have hRX_card : Fintype.card (Rest AX a₁ a₂ a₃) = Fintype.card UX_sub := by
              have hc := card_rest ha12 ha13 ha23
              rw [Fintype.card_coe, hAX_card] at hc; rw [Fintype.card_coe, hUX_sub_card]; omega
            have hRY_card : Fintype.card (Rest AY b₁ b₂ b₃) = Fintype.card UY_sub := by
              have hc := card_rest hb12 hb13 hb23
              rw [Fintype.card_coe, hAY_card] at hc; rw [Fintype.card_coe, hUY_sub_card]; omega
            let eUX : Rest AX a₁ a₂ a₃ ≃ UX_sub := Fintype.equivOfCardEq hRX_card
            let eUY : Rest AY b₁ b₂ b₃ ≃ UY_sub := Fintype.equivOfCardEq hRY_card
            let eSumU : UX_sub ⊕ UY_sub ≃ U := threeOverlapSumEquiv hU hdisj_U
            let eU : Rest I i₁ i₂ i₃ ≃ U := eR.symm.trans ((Equiv.sumCongr eUX eUY).trans eSumU)
            let eSX : ∀ sX : UX_sub, Fin 4 ≃ sX.1 := fun sX ↦ Fintype.equivOfCardEq (by
              rcases Finset.mem_image.mp sX.2 with ⟨S, hSX, hS_eq⟩
              rw [Fintype.card_fin, Fintype.card_coe, ← hS_eq,
                card_subtype_of_subset (Finset.mem_filter.mp hSX).2]
              exact (hfour S (Finset.mem_filter.mp hSX).1).symm)
            let eSY : ∀ sY : UY_sub, Fin 4 ≃ sY.1 := fun sY ↦ Fintype.equivOfCardEq (by
              rcases Finset.mem_image.mp sY.2 with ⟨S, hSY, hS_eq⟩
              rw [Fintype.card_fin, Fintype.card_coe, ← hS_eq,
                card_subtype_of_subset (Finset.mem_filter.mp hSY).2]
              exact (hfour S (Finset.mem_filter.mp hSY).1).symm)
            let eS : ∀ S : U, Fin 4 ≃ S.1 := fun S ↦
              if hSAX : S.1 ⊆ AX then
                let sX : UX_sub := ⟨S.1.subtype (· ∈ AX),
                  Finset.mem_image.mpr ⟨S.1, Finset.mem_filter.mpr ⟨S.2, hSAX⟩, rfl⟩⟩
                (eSX sX).trans (subtypeValFinsetEquiv hSAX)
              else
                have hSAY : S.1 ⊆ AY := (hU S.1 S.2).resolve_left hSAX
                let sY : UY_sub := ⟨S.1.subtype (· ∈ AY),
                  Finset.mem_image.mpr ⟨S.1, Finset.mem_filter.mpr ⟨S.2, hSAY⟩, rfl⟩⟩
                (eSY sY).trans (subtypeValFinsetEquiv hSAY)
            rw [crossRatioDegree_eq_ratMapDegree h12 h13 h23 eU eS,
              crossRatioDegree_eq_ratMapDegree ha12 ha13 ha23 eUX eSX,
              crossRatioDegree_eq_ratMapDegree hb12 hb13 hb23 eUY eSY]
            let NX := crossRatioNumMap a₁ a₂ a₃ eUX eSX
            let QX := crossRatioDenMap a₁ a₂ a₃ eUX eSX
            let NY := crossRatioNumMap b₁ b₂ b₃ eUY eSY
            let QY := crossRatioDenMap b₁ b₂ b₃ eUY eSY
            let Nsum := Sum.elim (fun rx ↦ MvPolynomial.rename Sum.inl (NX rx))
              (fun ry ↦ MvPolynomial.rename Sum.inr (NY ry))
            let Qsum := Sum.elim (fun rx ↦ MvPolynomial.rename Sum.inl (QX rx))
              (fun ry ↦ MvPolynomial.rename Sum.inr (QY ry))
            have hQsum : ∀ s : Rest AX a₁ a₂ a₃ ⊕ Rest AY b₁ b₂ b₃,
                (Qsum s).map (Int.castRingHom ℚ) ≠ 0 := by
              rintro (rx | ry) h0 <;> simp only [Qsum, Sum.elim_inl, Sum.elim_inr,
                MvPolynomial.map_rename] at h0
              · exact crossRatioDenMap_map_rat_ne_zero ha12 ha13 ha23 eUX eSX rx
                  (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
                    (h0.trans (map_zero _).symm))
              · exact crossRatioDenMap_map_rat_ne_zero hb12 hb13 hb23 eUY eSY ry
                  (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
                    (h0.trans (map_zero _).symm))
            have heS_inl : ∀ (sX : UX_sub) (k : Fin 4),
                (eS (eSumU (Sum.inl sX)) k).1 = (eSX sX k).1.1 := by
              intro sX k
              have hsub : (eSumU (Sum.inl sX)).1 ⊆ AX := fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
              have hval : (eS (eSumU (Sum.inl sX)) k).1 =
                  (eSX ⟨(eSumU (Sum.inl sX)).1.subtype (· ∈ AX),
                    Finset.mem_image.mpr ⟨(eSumU (Sum.inl sX)).1,
                      Finset.mem_filter.mpr ⟨(eSumU (Sum.inl sX)).2, hsub⟩, rfl⟩⟩ k).1.1 := by
                simp only [eS, hsub, ↓reduceDIte, Equiv.trans_apply,
                  subtypeValFinsetEquiv, Equiv.coe_fn_mk]
              rw [hval]
              generalize hsX' : (⟨(eSumU (Sum.inl sX)).1.subtype (· ∈ AX), _⟩ : UX_sub) = sX'
              have hsX_eq : sX' = sX := by
                rw [← hsX']; exact Subtype.ext (subtype_image_subtype_val_eq sX.1)
              subst hsX_eq; rfl
            have heS_inr : ∀ (sY : UY_sub) (k : Fin 4),
                (eS (eSumU (Sum.inr sY)) k).1 = (eSY sY k).1.1 := by
              intro sY k
              rcases Finset.mem_image.mp sY.2 with ⟨S, hSY, hS_eq⟩
              have hnotAX : ¬ ((eSumU (Sum.inr sY)).1 ⊆ AX) := by
                change ¬ (sY.1.image (Subtype.val : AY → I) ⊆ AX)
                rw [← hS_eq, image_subtype_val_of_subset (Finset.mem_filter.mp hSY).2]
                intro hSAX
                exact Finset.disjoint_left.mp hdisj_U
                  (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSY).1, hSAX⟩) hSY
              have hval : (eS (eSumU (Sum.inr sY)) k).1 =
                  (eSY ⟨(eSumU (Sum.inr sY)).1.subtype (· ∈ AY),
                    Finset.mem_image.mpr ⟨(eSumU (Sum.inr sY)).1,
                      Finset.mem_filter.mpr ⟨(eSumU (Sum.inr sY)).2,
                        (hU _ (eSumU (Sum.inr sY)).2).resolve_left hnotAX⟩, rfl⟩⟩ k).1.1 := by
                simp only [eS, hnotAX, ↓reduceDIte, Equiv.trans_apply,
                  subtypeValFinsetEquiv, Equiv.coe_fn_mk]
              rw [hval]
              generalize hsY' : (⟨(eSumU (Sum.inr sY)).1.subtype (· ∈ AY), _⟩ : UY_sub) = sY'
              have hsY_eq : sY' = sY := by
                rw [← hsY']; exact Subtype.ext (subtype_image_subtype_val_eq sY.1)
              subst hsY_eq; rfl
            have hN_ren : crossRatioNumMap i₁ i₂ i₃ eU eS =
                fun r ↦ MvPolynomial.rename eR (Nsum (eR.symm r)) := funext fun r ↦ by
              rcases hs : eR.symm r with rx | ry
              · have hu : eU r = eSumU (Sum.inl (eUX rx)) := by simp [eU, hs]
                rw [crossRatioNumMap_apply, hu, heS_inl _ 0, heS_inl _ 1, heS_inl _ 2, heS_inl _ 3]
                simp only [Nsum, Sum.elim_inl, MvPolynomial.rename_rename, NX,
                  crossRatioNumMap_apply]
                exact (rename_crossRatioNumPoly h12 h13 h23 Subtype.val (⇑eR ∘ Sum.inl)
                  rfl rfl rfl (fun _ ↦ rfl) (eSX (eUX rx) 0).1 (eSX (eUX rx) 1).1
                  (eSX (eUX rx) 2).1 (eSX (eUX rx) 3).1).symm
              · have hu : eU r = eSumU (Sum.inr (eUY ry)) := by simp [eU, hs]
                rw [crossRatioNumMap_apply, hu, heS_inr _ 0, heS_inr _ 1, heS_inr _ 2, heS_inr _ 3]
                simp only [Nsum, Sum.elim_inr, MvPolynomial.rename_rename, NY,
                  crossRatioNumMap_apply]
                exact (rename_crossRatioNumPoly h12 h13 h23 Subtype.val (⇑eR ∘ Sum.inr)
                  rfl rfl rfl (fun _ ↦ rfl) (eSY (eUY ry) 0).1 (eSY (eUY ry) 1).1
                  (eSY (eUY ry) 2).1 (eSY (eUY ry) 3).1).symm
            have hQ_ren : crossRatioDenMap i₁ i₂ i₃ eU eS =
                fun r ↦ MvPolynomial.rename eR (Qsum (eR.symm r)) := funext fun r ↦ by
              rcases hs : eR.symm r with rx | ry
              · have hu : eU r = eSumU (Sum.inl (eUX rx)) := by simp [eU, hs]
                rw [crossRatioDenMap_apply, hu, heS_inl _ 0, heS_inl _ 1, heS_inl _ 2, heS_inl _ 3]
                simp only [Qsum, Sum.elim_inl, MvPolynomial.rename_rename, QX,
                  crossRatioDenMap_apply]
                exact (rename_crossRatioDenPoly h12 h13 h23 Subtype.val (⇑eR ∘ Sum.inl)
                  rfl rfl rfl (fun _ ↦ rfl) (eSX (eUX rx) 0).1 (eSX (eUX rx) 1).1
                  (eSX (eUX rx) 2).1 (eSX (eUX rx) 3).1).symm
              · have hu : eU r = eSumU (Sum.inr (eUY ry)) := by simp [eU, hs]
                rw [crossRatioDenMap_apply, hu, heS_inr _ 0, heS_inr _ 1, heS_inr _ 2, heS_inr _ 3]
                simp only [Qsum, Sum.elim_inr, MvPolynomial.rename_rename, QY,
                  crossRatioDenMap_apply]
                exact (rename_crossRatioDenPoly h12 h13 h23 Subtype.val (⇑eR ∘ Sum.inr)
                  rfl rfl rfl (fun _ ↦ rfl) (eSY (eUY ry) 0).1 (eSY (eUY ry) 1).1
                  (eSY (eUY ry) 2).1 (eSY (eUY ry) 3).1).symm
            rw [hN_ren, hQ_ren, ratMapDegree_reindex eR Nsum Qsum hQsum]
            exact ratMapDegree_sum NX QX NY QY
              (crossRatioDenMap_map_rat_ne_zero ha12 ha13 ha23 eUX eSX)
              (crossRatioDenMap_map_rat_ne_zero hb12 hb13 hb23 eUY eSY)
      · by_cases hlt : X.card < UX.card
        · have hUX_ne : UX.Nonempty := Finset.card_pos.mp (by omega)
          have hbi_sub : UX.biUnion id ⊆ AX := fun x hx ↦ by
            rcases Finset.mem_biUnion.mp hx with ⟨S, hSX, hxS⟩
            exact (Finset.mem_filter.mp hSX).2 hxS
          exact crossRatioDegree_surplus (U' := UX) (Finset.filter_subset _ U) hUX_ne
            (by have hle := Finset.card_le_card hbi_sub; omega)
        · have hUY_ne : UY.Nonempty := Finset.card_pos.mp (by omega)
          have hbi_sub : UY.biUnion id ⊆ AY := fun x hx ↦ by
            rcases Finset.mem_biUnion.mp hx with ⟨S, hSY, hxS⟩
            exact (Finset.mem_filter.mp hSY).2 hxS
          exact crossRatioDegree_surplus (U' := UY) (Finset.filter_subset _ U) hUY_ne
            (by have hle := Finset.card_le_card hbi_sub; omega)
    · rw [crossRatioDegree_eq_zero_of_not_valid (fun h ↦ hU_card h.2.1)]
      split_ifs with hUX_eq
      · have hnotY : ¬ (3 ≤ Fintype.card AY ∧ UY_sub.card + 3 = Fintype.card AY ∧
            ∀ S' ∈ UY_sub, S'.card = 4) := fun h ↦ by
          have hc := h.2.1; rw [Fintype.card_coe, hAY_card, hUY_sub_card] at hc; omega
        rw [crossRatioDegree_eq_zero_of_not_valid hnotY, mul_zero]
      · rfl
  · push Not at hfour
    obtain ⟨S, hSU, hS4⟩ := hfour
    rw [crossRatioDegree_eq_zero_of_not_valid (fun h ↦ hS4 (h.2.2 S hSU))]
    split_ifs with hUX_eq
    · rcases hU S hSU with hSAX | hSAY
      · have hS_sub : S.subtype (· ∈ AX) ∈ UX_sub :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSAX⟩)
        rw [crossRatioDegree_eq_zero_of_not_valid (fun h ↦
          hS4 ((card_subtype_of_subset hSAX).symm.trans (h.2.2 _ hS_sub))), zero_mul]
      · have hS_sub : S.subtype (· ∈ AY) ∈ UY_sub :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSAY⟩)
        rw [crossRatioDegree_eq_zero_of_not_valid (fun h ↦
          hS4 ((card_subtype_of_subset hSAY).symm.trans (h.2.2 _ hS_sub))), mul_zero]
    · rfl

end SurplusAndThreeOverlap

end Papers.arxiv_2310_07377
