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

public import PaperLib.RingTheory.HahnSeries.Closure
public import PaperLib.RingTheory.Henselian.Multivariable
public import Papers.arxiv_2310_07377.CrossRatioDegree

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraic-Dependence Annihilators and Rescaled Multivariable Hensel Lifting

This module develops two algebraic engines for Goldner's boundary recursion over Hahn series:
1. `exists_annihilator_of_gt_sub_three`: nonzero rational polynomial annihilator for `> |J| - 3`
   cross-ratios on `J`.
2. Partition renaming maps (`mapToOne`, `mapToTwo`, `splitFilter*`, `splitSubsets*`) and
   rescaled multivariable Hensel lifting (`goldner_split_hensel_bijection`) over
   `(HahnSeries.nonnegSubring ℚ ℂ, HahnSeries.posOrderIdeal ℚ ℂ)`.

## Main declarations

* `Papers.arxiv_2310_07377.exists_annihilator_of_gt_sub_three`: universal rational polynomial
  annihilator for strictly more than `|J| - 3` cross-ratios on `J`.
* `mapToOne`, `mapToTwo`, `splitFilterOne`, `splitFilterTwo`, `splitSubsetsOne`,
  `splitSubsetsTwo`, `injOn_mapToOne_of_card_inter`, `card_image_mapToOne_of_card_inter`,
  `injOn_mapToTwo_of_card_inter`, `card_image_mapToTwo_of_card_inter`,
  `split_filter_disjoint_and_union`, `split_filter_card_eq_and_injOn`: partition renaming maps
  and split combinatorics (plus `_def` unfolding API).
* `goldnerTargetHahn`, `goldnerLiftedFiber`, `mem_goldnerLiftedFiber_iff_orderTop`,
  `goldner_split_hensel_bijection`: rescaled multivariable Hensel lifting over
  `(HahnSeries.nonnegSubring ℚ ℂ, HahnSeries.posOrderIdeal ℚ ℂ)`.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Supporting algebraic-dependence annihilator and non-archimedean Hensel-lifting bijection for
    Lemma 2.2 (`\label{lem:Alg}`, Goldner's boundary recursion).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

open MvPolynomial PaperLib.AlgebraicGeometry
open scoped Cardinal MatrixGroups

/-! ### 1. Algebraic-dependence annihilator for more than `|J| - 3` cross-ratios -/

section AlgebraicAnnihilator

private lemma trdeg_fracRat (ι : Type*) :
    @Algebra.trdeg ℚ (FracRat ι) _ _ OreLocalization.instAlgebra = Cardinal.lift #ι := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  have halg : Algebra.IsAlgebraic (MvPolynomial ι ℚ) (FracRat ι) := ⟨fun z ↦ by
    obtain ⟨a, b, hb, hEq⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, fun h0 ↦ hb0 ?_, ?_⟩
    · simpa [Polynomial.coeff_C] using congrArg (fun p ↦ p.coeff 1) h0
    · have hbm : algebraMap (MvPolynomial ι ℚ) (FracRat ι) b ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr hb0
      have hEq' : algebraMap (MvPolynomial ι ℚ) (FracRat ι) b * z =
          algebraMap (MvPolynomial ι ℚ) (FracRat ι) a := by rw [← hEq, mul_div_cancel₀ _ hbm]
      simpa [Polynomial.aeval_def, sub_eq_zero] using hEq'⟩
  have hadd := lift_trdeg_add_eq ℚ (MvPolynomial ι ℚ) (FracRat ι)
  rw [trdeg_eq_zero_iff.mpr halg, Cardinal.lift_zero, add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.lift_id] at hadd
  simpa using hadd.symm

private noncomputable def clearDenomPoly {R_idx K_idx : Type*} [Fintype K_idx]
    (N Q : K_idx → MvPolynomial R_idx ℚ) (W : MvPolynomial K_idx ℚ) : MvPolynomial R_idx ℚ :=
  ∑ m ∈ W.support, C (W.coeff m) * ∏ k : K_idx, (N k) ^ (m k) * (Q k) ^ (W.totalDegree - m k)

private lemma map_clearDenomPoly {R_idx K_idx A : Type*} [Fintype K_idx] [Field A] [Algebra ℚ A]
    (N Q : K_idx → MvPolynomial R_idx ℚ) (W : MvPolynomial K_idx ℚ)
    (ψ : MvPolynomial R_idx ℚ →ₐ[ℚ] A) (hQ : ∀ k, ψ (Q k) ≠ 0) :
    ψ (clearDenomPoly N Q W) =
      (∏ k : K_idx, (ψ (Q k)) ^ W.totalDegree) * aeval (fun k ↦ ψ (N k) / ψ (Q k)) W := by
  classical
  rw [clearDenomPoly, map_sum, aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : ∀ k : K_idx, m k ≤ W.totalDegree := fun k ↦ by
    by_cases hk : m k = 0
    · rw [hk]; exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hk)).trans (le_totalDegree hm)
  rw [map_mul, ← algebraMap_eq, AlgHom.commutes, map_prod, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, map_pow, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel (hle k)]
  rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (hQ k)), mul_comm]

/-- **Algebraic-dependence annihilator**: for any finite index set `J` with `3 ≤ |J|` and any
family `e : K_idx → (Fin 4 ↪ J)` of strictly more than `|J| - 3` four-tuples, there exists a
nonzero rational polynomial `W : MvPolynomial K_idx ℚ` that annihilates the cross-ratio vector of
every injective configuration `q : J → OnePoint L` over every characteristic-zero field `L`. -/
theorem exists_annihilator_of_gt_sub_three
    {J K_idx : Type*} [Fintype J] [Fintype K_idx]
    (hJ : 3 ≤ Fintype.card J) (hlt : Fintype.card J - 3 < Fintype.card K_idx)
    (e : K_idx → (Fin 4 ↪ J)) :
    ∃ W : MvPolynomial K_idx ℚ, W ≠ 0 ∧
      ∀ (L : Type*) [Field L] [CharZero L] [DecidableEq L]
        (q : J → OnePoint L), Function.Injective q → ∀ (v : K_idx → L),
        (∀ k, OnePoint.crossRatio (q (e k 0)) (q (e k 1)) (q (e k 2)) (q (e k 3)) =
          (v k : OnePoint L)) →
        aeval v W = 0 := by
  classical
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let j₀ : J := eJ ⟨0, by omega⟩; let j₁ : J := eJ ⟨1, by omega⟩; let j₂ : J := eJ ⟨2, by omega⟩
  have h01 : j₀ ≠ j₁ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (eJ.injective h))
  have h02 : j₀ ≠ j₂ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (eJ.injective h))
  have h12 : j₁ ≠ j₂ := fun h ↦ (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (eJ.injective h))
  let R := Rest J j₀ j₁ j₂
  have hR_lt : Fintype.card R < Fintype.card K_idx := by
    have hc := card_rest h01 h02 h12; dsimp only [R]; omega
  let N : K_idx → MvPolynomial R ℤ := fun k ↦
    GenusZeroModuli.crossRatioNumPoly j₀ j₁ j₂ (e k 0) (e k 1) (e k 2) (e k 3)
  let Q : K_idx → MvPolynomial R ℤ := fun k ↦
    GenusZeroModuli.crossRatioDenPoly j₀ j₁ j₂ (e k 0) (e k 1) (e k 2) (e k 3)
  let Nℚ : K_idx → MvPolynomial R ℚ := fun k ↦ (N k).map (Int.castRingHom ℚ)
  let Qℚ : K_idx → MvPolynomial R ℚ := fun k ↦ (Q k).map (Int.castRingHom ℚ)
  have hQℚ_ne : ∀ k : K_idx, Qℚ k ≠ 0 := fun k h0 ↦ by
    let _ : LinearOrder R := (Fintype.equivFin R).linearOrder
    obtain ⟨x⟩ := nonempty_puncturedConfigSpace_of_infinite (K := ℚ) (J := R)
    have hne := GenusZeroModuli.aeval_crossRatioDenPoly_ne_zero h01 h02 h12 x
      ((e k).injective.ne (by decide : (0 : Fin 4) ≠ 1))
      ((e k).injective.ne (by decide : (2 : Fin 4) ≠ 3))
    have h1 : aeval x.1 (Q k) = 0 := by
      rw [← aeval_map_algebraMap (R := ℤ) (A := ℚ) (B := ℚ)]
      change aeval x.1 (Qℚ k) = 0; rw [h0, map_zero]
    exact hne h1
  let _ : Algebra ℚ (FracRat R) := OreLocalization.instAlgebra
  let f : K_idx → FracRat R := fun k ↦
    algebraMap (MvPolynomial R ℚ) (FracRat R) (Nℚ k) /
      algebraMap (MvPolynomial R ℚ) (FracRat R) (Qℚ k)
  have hnot_ind : ¬ AlgebraicIndependent ℚ f := fun hind ↦ by
    have hle := hind.lift_cardinalMk_le_trdeg
    rw [trdeg_fracRat R, Cardinal.mk_fintype, Cardinal.mk_fintype] at hle
    simp only [Cardinal.lift_natCast, Nat.cast_le] at hle; omega
  rw [algebraicIndependent_iff] at hnot_ind; push Not at hnot_ind
  obtain ⟨W, hWf, hW0⟩ := hnot_ind
  have hclear_zero : clearDenomPoly Nℚ Qℚ W = 0 := by
    let ψ : MvPolynomial R ℚ →ₐ[ℚ] FracRat R :=
      { algebraMap (MvPolynomial R ℚ) (FracRat R) with
        commutes' := fun q ↦ RingHom.map_rat_algebraMap _ q }
    have hψQ : ∀ k : K_idx, ψ (Qℚ k) ≠ 0 := fun k ↦
      (IsFractionRing.to_map_eq_zero_iff (K := FracRat R)).not.mpr (hQℚ_ne k)
    have hval := map_clearDenomPoly Nℚ Qℚ W ψ hψQ
    rw [show (fun k ↦ ψ (Nℚ k) / ψ (Qℚ k)) = f from rfl, hWf, mul_zero] at hval
    exact IsFractionRing.injective (MvPolynomial R ℚ) (FracRat R) (hval.trans (map_zero _).symm)
  refine ⟨W, hW0, fun L _ _ _ q hq v hv ↦ ?_⟩
  let p : PaperLib.Topology.OrderedConfigurationSpace (OnePoint L) J := ⟨q, hq⟩
  let x : PuncturedConfigSpace L R :=
    GenusZeroModuli.gaugeChartEquiv h01 h02 h12 (GenusZeroModuli.mk p)
  obtain ⟨g, hg⟩ := GenusZeroModuli.mk_eq_mk_iff.mp
    (Equiv.symm_apply_apply (GenusZeroModuli.gaugeChartEquiv h01 h02 h12) (GenusZeroModuli.mk p))
  have haeval_map (P : MvPolynomial R ℤ) :
      aeval x.1 (P.map (Int.castRingHom ℚ)) = aeval x.1 P := by
    rw [aeval_def, eval₂_map, aeval_def,
      RingHom.ext_int ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) (algebraMap ℤ L)]
  have hQ_eval : ∀ k : K_idx, aeval x.1 (Qℚ k) ≠ 0 := fun k ↦ by
    rw [haeval_map]
    exact GenusZeroModuli.aeval_crossRatioDenPoly_ne_zero h01 h02 h12 x
      ((e k).injective.ne (by decide : (0 : Fin 4) ≠ 1))
      ((e k).injective.ne (by decide : (2 : Fin 4) ≠ 3))
  have hdiv_eval : ∀ k : K_idx, aeval x.1 (Nℚ k) / aeval x.1 (Qℚ k) = v k := fun k ↦ by
    apply OnePoint.coe_injective
    rw [haeval_map, haeval_map, GenusZeroModuli.aeval_crossRatioNumPoly_div_denPoly_eq_crossRatio
      h01 h02 h12 x ((e k).injective.ne (by decide : (0 : Fin 4) ≠ 1))
      ((e k).injective.ne (by decide : (0 : Fin 4) ≠ 2))
      ((e k).injective.ne (by decide : (1 : Fin 4) ≠ 2))
      ((e k).injective.ne (by decide : (2 : Fin 4) ≠ 3))]
    have hpt (j : J) : GenusZeroModuli.gaugeConfig j₀ j₁ j₂ x j = g • q j :=
      (DFunLike.congr_fun hg j).symm
    rw [hpt, hpt, hpt, hpt, OnePoint.crossRatio_smul, hv k]
  have hev := map_clearDenomPoly Nℚ Qℚ W (aeval x.1) hQ_eval
  rw [hclear_zero, map_zero,
    show (fun k ↦ aeval x.1 (Nℚ k) / aeval x.1 (Qℚ k)) = v from funext hdiv_eval] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hQ_eval k))

end AlgebraicAnnihilator

/-! ### 2. Partition renaming maps and split combinatorics -/

section PartitionRenaming

/-- Renaming map `I → Option A₁` sending elements of `A₁` to `some ⟨i, hi⟩` and all elements
outside `A₁` to the collapsed boundary mark `none`. -/
def mapToOne {I : Type*} [DecidableEq I] (A₁ : Finset I) (i : I) : Option A₁ :=
  if h : i ∈ A₁ then some ⟨i, h⟩ else none
theorem mapToOne_def {I : Type*} [DecidableEq I] (A₁ : Finset I) (i : I) :
    mapToOne A₁ i = if h : i ∈ A₁ then some ⟨i, h⟩ else none := rfl
@[simp, grind =]
theorem mapToOne_of_mem {I : Type*} [DecidableEq I] {A₁ : Finset I} {i : I} (h : i ∈ A₁) :
    mapToOne A₁ i = some ⟨i, h⟩ := by simp [mapToOne, h]
@[simp, grind =]
theorem mapToOne_of_notMem {I : Type*} [DecidableEq I] {A₁ : Finset I} {i : I} (h : i ∉ A₁) :
    mapToOne A₁ i = none := by simp [mapToOne, h]

/-- Renaming map `I → Option A₁ᶜ` sending elements of `A₁ᶜ` to `some ⟨i, hi⟩` and all elements of
`A₁` to the collapsed boundary mark `none`. -/
def mapToTwo {I : Type*} [Fintype I] [DecidableEq I] (A₁ : Finset I) (i : I) :
    Option (A₁ᶜ : Finset I) :=
  if h : i ∈ A₁ᶜ then some ⟨i, h⟩ else none
theorem mapToTwo_def {I : Type*} [Fintype I] [DecidableEq I] (A₁ : Finset I) (i : I) :
    mapToTwo A₁ i = if h : i ∈ A₁ᶜ then some ⟨i, h⟩ else none := rfl
@[simp, grind =]
theorem mapToTwo_of_mem {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I} {i : I}
    (h : i ∈ A₁ᶜ) : mapToTwo A₁ i = some ⟨i, h⟩ := by simp [mapToTwo, h]
@[simp, grind =]
theorem mapToTwo_of_notMem {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I} {i : I}
    (h : i ∉ A₁ᶜ) : mapToTwo A₁ i = none := by simp [mapToTwo, h]
theorem mapToTwo_eq_none_of_mem {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I} {i : I}
    (h : i ∈ A₁) : mapToTwo A₁ i = none := mapToTwo_of_notMem (by simpa using h)
theorem mapToTwo_of_notMem_left {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I} {i : I}
    (h : i ∉ A₁) : mapToTwo A₁ i = some ⟨i, Finset.mem_compl.mpr h⟩ :=
  mapToTwo_of_mem (Finset.mem_compl.mpr h)

/-- Subsets in `U.erase S₁` meeting `A₁` in at least `3` elements. -/
abbrev splitFilterOne {I : Type*} [DecidableEq I] (U : Finset (Finset I))
    (S₁ A₁ : Finset I) : Finset (Finset I) := (U.erase S₁).filter (fun S ↦ 3 ≤ (S ∩ A₁).card)
theorem splitFilterOne_def {I : Type*} [DecidableEq I] (U : Finset (Finset I)) (S₁ A₁ : Finset I) :
    splitFilterOne U S₁ A₁ = (U.erase S₁).filter (fun S ↦ 3 ≤ (S ∩ A₁).card) := rfl
/-- Subsets in `U.erase S₁` meeting `A₁ᶜ` in at least `3` elements. -/
abbrev splitFilterTwo {I : Type*} [Fintype I] [DecidableEq I] (U : Finset (Finset I))
    (S₁ A₁ : Finset I) : Finset (Finset I) := (U.erase S₁).filter (fun S ↦ 3 ≤ (S ∩ A₁ᶜ).card)
theorem splitFilterTwo_def {I : Type*} [Fintype I] [DecidableEq I] (U : Finset (Finset I))
    (S₁ A₁ : Finset I) :
    splitFilterTwo U S₁ A₁ = (U.erase S₁).filter (fun S ↦ 3 ≤ (S ∩ A₁ᶜ).card) := rfl
/-- Induced `4`-element subset family on `Option A₁` from `splitFilterOne U S₁ A₁`. -/
abbrev splitSubsetsOne {I : Type*} [DecidableEq I] (U : Finset (Finset I))
    (S₁ A₁ : Finset I) : Finset (Finset (Option A₁)) :=
  (splitFilterOne U S₁ A₁).image (Finset.image (mapToOne A₁))
theorem splitSubsetsOne_def {I : Type*} [DecidableEq I] (U : Finset (Finset I)) (S₁ A₁ : Finset I) :
    splitSubsetsOne U S₁ A₁ = (splitFilterOne U S₁ A₁).image (Finset.image (mapToOne A₁)) := rfl
/-- Induced `4`-element subset family on `Option A₁ᶜ` from `splitFilterTwo U S₁ A₁`. -/
abbrev splitSubsetsTwo {I : Type*} [Fintype I] [DecidableEq I] (U : Finset (Finset I))
    (S₁ A₁ : Finset I) : Finset (Finset (Option (A₁ᶜ : Finset I))) :=
  (splitFilterTwo U S₁ A₁).image (Finset.image (mapToTwo A₁))
theorem splitSubsetsTwo_def {I : Type*} [Fintype I] [DecidableEq I] (U : Finset (Finset I))
    (S₁ A₁ : Finset I) :
    splitSubsetsTwo U S₁ A₁ = (splitFilterTwo U S₁ A₁).image (Finset.image (mapToTwo A₁)) := rfl

/-- If a `4`-element subset `S` intersects `A₁` in at least `3` elements, then `mapToOne A₁` is
injective on `S`. -/
theorem injOn_mapToOne_of_card_inter {I : Type*} [DecidableEq I] {A₁ S : Finset I}
    (hS4 : S.card = 4) (h3 : 3 ≤ (S ∩ A₁).card) : Set.InjOn (mapToOne A₁) S := by
  intro a ha b hb hEq
  by_cases haA : a ∈ A₁ <;> by_cases hbA : b ∈ A₁
  · rw [mapToOne_of_mem haA, mapToOne_of_mem hbA] at hEq
    exact congrArg Subtype.val (Option.some.inj hEq)
  · simp [haA, hbA] at hEq
  · simp [haA, hbA] at hEq
  · by_contra hne
    have h2 : 2 ≤ (S \ A₁).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card (Finset.insert_subset
        (Finset.mem_sdiff.mpr ⟨ha, haA⟩) (Finset.singleton_subset_iff.mpr
          (Finset.mem_sdiff.mpr ⟨hb, hbA⟩)))
    have hsum := Finset.card_sdiff_add_card_inter S A₁; omega

/-- If a `4`-element subset `S` intersects `A₁` in at least `3` elements, then its image under
`mapToOne A₁` still has cardinality `4`. -/
theorem card_image_mapToOne_of_card_inter {I : Type*} [DecidableEq I] {A₁ S : Finset I}
    (hS4 : S.card = 4) (h3 : 3 ≤ (S ∩ A₁).card) : (S.image (mapToOne A₁)).card = 4 := by
  rw [Finset.card_image_of_injOn (injOn_mapToOne_of_card_inter hS4 h3), hS4]

/-- If a `4`-element subset `S` intersects `A₁ᶜ` in at least `3` elements, then `mapToTwo A₁` is
injective on `S`. -/
theorem injOn_mapToTwo_of_card_inter {I : Type*} [Fintype I] [DecidableEq I] {A₁ S : Finset I}
    (hS4 : S.card = 4) (h3 : 3 ≤ (S ∩ A₁ᶜ).card) : Set.InjOn (mapToTwo A₁) S := by
  intro a ha b hb hEq
  by_cases haA : a ∈ A₁ᶜ <;> by_cases hbA : b ∈ A₁ᶜ
  · rw [mapToTwo_of_mem haA, mapToTwo_of_mem hbA] at hEq
    exact congrArg Subtype.val (Option.some.inj hEq)
  · simp [haA, hbA] at hEq
  · simp [haA, hbA] at hEq
  · by_contra hne
    have h2 : 2 ≤ (S \ A₁ᶜ).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card (Finset.insert_subset
        (Finset.mem_sdiff.mpr ⟨ha, haA⟩) (Finset.singleton_subset_iff.mpr
          (Finset.mem_sdiff.mpr ⟨hb, hbA⟩)))
    have hsum := Finset.card_sdiff_add_card_inter S A₁ᶜ; omega

/-- If a `4`-element subset `S` intersects `A₁ᶜ` in at least `3` elements, then its image under
`mapToTwo A₁` still has cardinality `4`. -/
theorem card_image_mapToTwo_of_card_inter {I : Type*} [Fintype I] [DecidableEq I] {A₁ S : Finset I}
    (hS4 : S.card = 4) (h3 : 3 ≤ (S ∩ A₁ᶜ).card) : (S.image (mapToTwo A₁)).card = 4 := by
  rw [Finset.card_image_of_injOn (injOn_mapToTwo_of_card_inter hS4 h3), hS4]

/-- Partition sum `(S ∩ A₁).card + (S ∩ A₁ᶜ).card = S.card` for any finite subsets `S, A₁`. -/
theorem card_inter_add_card_inter_compl {I : Type*} [Fintype I] [DecidableEq I]
    (S A₁ : Finset I) : (S ∩ A₁).card + (S ∩ A₁ᶜ).card = S.card := by
  have hsdiff : S ∩ A₁ᶜ = S \ A₁ := by ext x; simp [Finset.mem_sdiff]
  rw [hsdiff, add_comm]; exact Finset.card_sdiff_add_card_inter S A₁

/-- When no `S ∈ U.erase S₁` meets `A₁` in exactly `2` elements, `splitFilterOne U S₁ A₁` and
`splitFilterTwo U S₁ A₁` form a disjoint partition of `U.erase S₁`. -/
theorem split_filter_disjoint_and_union {I : Type*} [Fintype I] [DecidableEq I]
    {U : Finset (Finset I)} {S₁ A₁ : Finset I}
    (hU_four : ∀ S ∈ U, S.card = 4) (hno2 : ∀ S ∈ U.erase S₁, (S ∩ A₁).card ≠ 2) :
    Disjoint (splitFilterOne U S₁ A₁) (splitFilterTwo U S₁ A₁) ∧
      splitFilterOne U S₁ A₁ ∪ splitFilterTwo U S₁ A₁ = U.erase S₁ := by
  refine ⟨Finset.disjoint_left.mpr fun S h1 h2 ↦ ?_, ?_⟩
  · have := hU_four S (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
    have := card_inter_add_card_inter_compl S A₁
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  · ext S; simp only [splitFilterOne, splitFilterTwo, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hS ↦ ?_⟩
    have := hU_four S (Finset.mem_of_mem_erase hS)
    have := card_inter_add_card_inter_compl S A₁; have := hno2 S hS
    by_cases h3 : 3 ≤ (S ∩ A₁).card
    · exact Or.inl ⟨hS, h3⟩
    · exact Or.inr ⟨hS, by omega⟩

/-- Cardinality matching and injectivity of the partition renaming maps on `splitFilterOne` and
`splitFilterTwo`. -/
theorem split_filter_card_eq_and_injOn {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h34 : i₃ ≠ i₄)
    {U : Finset (Finset I)} {A₁ : Finset I}
    (hU_card : U.card + 3 = Fintype.card I) (hU_four : ∀ S ∈ U, S.card = 4)
    (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁)
    (hno2 : ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2)
    (hU₁_card : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2)
    (hU₂_card : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2) :
    (splitFilterOne U {i₁, i₂, i₃, i₄} A₁).card = (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card ∧
      (splitFilterTwo U {i₁, i₂, i₃, i₄} A₁).card = (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card ∧
      Set.InjOn (Finset.image (mapToOne A₁)) (splitFilterOne U {i₁, i₂, i₃, i₄} A₁) ∧
      Set.InjOn (Finset.image (mapToTwo A₁)) (splitFilterTwo U {i₁, i₂, i₃, i₄} A₁) := by
  set S₁ : Finset I := {i₁, i₂, i₃, i₄}
  obtain ⟨hdisj, hunion⟩ := split_filter_disjoint_and_union hU_four hno2
  have hF_sum : (splitFilterOne U S₁ A₁).card + (splitFilterTwo U S₁ A₁).card =
      (U.erase S₁).card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have herase : (U.erase S₁).card = U.card - 1 := Finset.card_erase_of_mem hS₁
  have h2_A₁ : 2 ≤ A₁.card := by
    simpa [Finset.card_pair h12] using Finset.card_le_card (Finset.insert_subset hi₁
      (Finset.singleton_subset_iff.mpr hi₂))
  have h2_A₂ : 2 ≤ A₁ᶜ.card := by
    simpa [Finset.card_pair h34] using Finset.card_le_card (Finset.insert_subset
      (Finset.mem_compl.mpr hi₃) (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi₄)))
  have hA_sum := Finset.card_add_card_compl A₁
  have hle₁ : (splitSubsetsOne U S₁ A₁).card ≤ (splitFilterOne U S₁ A₁).card := Finset.card_image_le
  have hle₂ : (splitSubsetsTwo U S₁ A₁).card ≤ (splitFilterTwo U S₁ A₁).card := Finset.card_image_le
  have hF₁_eq : (splitFilterOne U S₁ A₁).card = (splitSubsetsOne U S₁ A₁).card := by omega
  have hF₂_eq : (splitFilterTwo U S₁ A₁).card = (splitSubsetsTwo U S₁ A₁).card := by omega
  exact ⟨hF₁_eq, hF₂_eq, Finset.injOn_of_card_image_eq hF₁_eq.symm,
    Finset.injOn_of_card_image_eq hF₂_eq.symm⟩

end PartitionRenaming

/-! ### 3. Rescaled multivariable Hensel-lifting bijection over `HahnSeries ℚ ℂ` -/

section RescaledHensel

/-- The target vector in `HahnSeries ℚ ℂ` obtained from `y₀ : U → ℂ` by specializing the
`i₂`-coordinate to `t = HahnSeries.single (1 : ℚ) (1 : ℂ)` and keeping all other coordinates
constant. -/
noncomputable def goldnerTargetHahn {I : Type*} [DecidableEq I] {U : Finset (Finset I)}
    {i₁ i₃ i₄ : I} (i₂ : I) (eU : Rest I i₁ i₃ i₄ ≃ U) (y₀ : U → ℂ)
    (r : Rest I i₁ i₃ i₄) : HahnSeries ℚ ℂ :=
  if r.1 = i₂ then HahnSeries.single (1 : ℚ) (1 : ℂ) else HahnSeries.C (y₀ (eU r))

theorem goldnerTargetHahn_def {I : Type*} [DecidableEq I] {U : Finset (Finset I)}
    {i₁ i₃ i₄ : I} (i₂ : I) (eU : Rest I i₁ i₃ i₄ ≃ U) (y₀ : U → ℂ) (r : Rest I i₁ i₃ i₄) :
    goldnerTargetHahn i₂ eU y₀ r =
      if r.1 = i₂ then HahnSeries.single (1 : ℚ) (1 : ℂ) else HahnSeries.C (y₀ (eU r)) := rfl

@[simp, grind =]
theorem goldnerTargetHahn_apply {I : Type*} [DecidableEq I] {U : Finset (Finset I)}
    {i₁ i₃ i₄ : I} (i₂ : I) (eU : Rest I i₁ i₃ i₄ ≃ U) (y₀ : U → ℂ) (r : Rest I i₁ i₃ i₄) :
    goldnerTargetHahn i₂ eU y₀ r =
      if r.1 = i₂ then HahnSeries.single (1 : ℚ) (1 : ℂ) else HahnSeries.C (y₀ (eU r)) := rfl

/-- The Hahn-series lifting locus inside the cross-ratio fiber over `goldnerTargetHahn i₂ eU y₀`
corresponding to a bipartition `(A₁, A₁ᶜ)` separating `{i₁, i₂}` from `{i₃, i₄}`:
1. `x ⟨i₂, _⟩ = t`;
2. every `r ∈ A₁ \ {i₂}` satisfies `x r = t * u` with `u ∈ nonnegSubring ℚ ℂ`,
   `u.coeff 0 ∉ {0, 1}`, and distinct `r, r'` in `A₁ \ {i₂}` have distinct `(x r).coeff 1`;
3. every `r ∈ A₁ᶜ` has `0 ≤ (x r).orderTop`, `(x r).coeff 0 ∉ {0, 1}`, and distinct `r, r'` in
   `A₁ᶜ` have distinct `(x r).coeff 0`. -/
def goldnerLiftedFiber {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)] {U : Finset (Finset I)} (A₁ : Finset I)
    (eU : Rest I i₁ i₃ i₄ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1) (y₀ : U → ℂ) :
    Set (Rest I i₁ i₃ i₄ → HahnSeries ℚ ℂ) :=
  {x ∈ ratMapFiber (HahnSeries ℚ ℂ) (PuncturedConfigSpace.discPoly (Rest I i₁ i₃ i₄))
      (crossRatioNumMap i₁ i₃ i₄ eU eS) (crossRatioDenMap i₁ i₃ i₄ eU eS)
      (goldnerTargetHahn i₂ eU y₀) |
    x ⟨i₂, h12.symm, h23, h24⟩ = HahnSeries.single (1 : ℚ) (1 : ℂ) ∧
    (∀ r, r.1 ∈ A₁ → r.1 ≠ i₂ → ∃ u : HahnSeries.nonnegSubring ℚ ℂ,
      x r = HahnSeries.single (1 : ℚ) (1 : ℂ) * (u : HahnSeries ℚ ℂ) ∧
      (u : HahnSeries ℚ ℂ).coeff 0 ≠ 0 ∧ (u : HahnSeries ℚ ℂ).coeff 0 ≠ 1) ∧
    (∀ r r', r.1 ∈ A₁ → r.1 ≠ i₂ → r'.1 ∈ A₁ → r'.1 ≠ i₂ → r ≠ r' →
      (x r).coeff 1 ≠ (x r').coeff 1) ∧
    (∀ r, r.1 ∈ A₁ᶜ → 0 ≤ (x r).orderTop ∧ (x r).coeff 0 ≠ 0 ∧ (x r).coeff 0 ≠ 1) ∧
    (∀ r r', r.1 ∈ A₁ᶜ → r'.1 ∈ A₁ᶜ → r ≠ r' → (x r).coeff 0 ≠ (x r').coeff 0)}

theorem goldnerLiftedFiber_def {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)] {U : Finset (Finset I)} (A₁ : Finset I)
    (eU : Rest I i₁ i₃ i₄ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1) (y₀ : U → ℂ) :
    goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀ =
      {x ∈ ratMapFiber (HahnSeries ℚ ℂ) (PuncturedConfigSpace.discPoly (Rest I i₁ i₃ i₄))
          (crossRatioNumMap i₁ i₃ i₄ eU eS) (crossRatioDenMap i₁ i₃ i₄ eU eS)
          (goldnerTargetHahn i₂ eU y₀) |
        x ⟨i₂, h12.symm, h23, h24⟩ = HahnSeries.single (1 : ℚ) (1 : ℂ) ∧
        (∀ r, r.1 ∈ A₁ → r.1 ≠ i₂ → ∃ u : HahnSeries.nonnegSubring ℚ ℂ,
          x r = HahnSeries.single (1 : ℚ) (1 : ℂ) * (u : HahnSeries ℚ ℂ) ∧
          (u : HahnSeries ℚ ℂ).coeff 0 ≠ 0 ∧ (u : HahnSeries ℚ ℂ).coeff 0 ≠ 1) ∧
        (∀ r r', r.1 ∈ A₁ → r.1 ≠ i₂ → r'.1 ∈ A₁ → r'.1 ≠ i₂ → r ≠ r' →
          (x r).coeff 1 ≠ (x r').coeff 1) ∧
        (∀ r, r.1 ∈ A₁ᶜ → 0 ≤ (x r).orderTop ∧ (x r).coeff 0 ≠ 0 ∧ (x r).coeff 0 ≠ 1) ∧
        (∀ r r', r.1 ∈ A₁ᶜ → r'.1 ∈ A₁ᶜ → r ≠ r' → (x r).coeff 0 ≠ (x r').coeff 0)} := rfl

@[simp, grind =]
theorem mem_goldnerLiftedFiber_iff {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)] {U : Finset (Finset I)} {A₁ : Finset I}
    {eU : Rest I i₁ i₃ i₄ ≃ U} {eS : ∀ S : U, Fin 4 ≃ S.1} {y₀ : U → ℂ}
    {x : Rest I i₁ i₃ i₄ → HahnSeries ℚ ℂ} :
    x ∈ goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀ ↔
      x ∈ ratMapFiber (HahnSeries ℚ ℂ) (PuncturedConfigSpace.discPoly (Rest I i₁ i₃ i₄))
          (crossRatioNumMap i₁ i₃ i₄ eU eS) (crossRatioDenMap i₁ i₃ i₄ eU eS)
          (goldnerTargetHahn i₂ eU y₀) ∧
      x ⟨i₂, h12.symm, h23, h24⟩ = HahnSeries.single (1 : ℚ) (1 : ℂ) ∧
      (∀ r, r.1 ∈ A₁ → r.1 ≠ i₂ → ∃ u : HahnSeries.nonnegSubring ℚ ℂ,
        x r = HahnSeries.single (1 : ℚ) (1 : ℂ) * (u : HahnSeries ℚ ℂ) ∧
        (u : HahnSeries ℚ ℂ).coeff 0 ≠ 0 ∧ (u : HahnSeries ℚ ℂ).coeff 0 ≠ 1) ∧
      (∀ r r', r.1 ∈ A₁ → r.1 ≠ i₂ → r'.1 ∈ A₁ → r'.1 ≠ i₂ → r ≠ r' →
        (x r).coeff 1 ≠ (x r').coeff 1) ∧
      (∀ r, r.1 ∈ A₁ᶜ → 0 ≤ (x r).orderTop ∧ (x r).coeff 0 ≠ 0 ∧ (x r).coeff 0 ≠ 1) ∧
      (∀ r r', r.1 ∈ A₁ᶜ → r'.1 ∈ A₁ᶜ → r ≠ r' → (x r).coeff 0 ≠ (x r').coeff 0) := Iff.rfl

private lemma coeff_single_one_mul (z : HahnSeries ℚ ℂ) (g : ℚ) :
    (HahnSeries.single (1 : ℚ) (1 : ℂ) * z).coeff g = z.coeff (g - 1) := by
  simpa using HahnSeries.coeff_single_mul (a := g) (b := (1 : ℚ)) (r := (1 : ℂ)) (x := z)
private lemma coeff_single_neg_one_mul (z : HahnSeries ℚ ℂ) (g : ℚ) :
    (HahnSeries.single (-1 : ℚ) (1 : ℂ) * z).coeff g = z.coeff (g + 1) := by
  simpa [sub_neg_eq_add] using
    HahnSeries.coeff_single_mul (a := g) (b := (-1 : ℚ)) (r := (1 : ℂ)) (x := z)
private lemma single_one_mul_single_neg_one_mul (z : HahnSeries ℚ ℂ) :
    HahnSeries.single (1 : ℚ) (1 : ℂ) * (HahnSeries.single (-1 : ℚ) (1 : ℂ) * z) = z := by
  rw [← mul_assoc, HahnSeries.single_mul_single]; simp
private lemma single_neg_one_mul_single_one_mul (z : HahnSeries ℚ ℂ) :
    HahnSeries.single (-1 : ℚ) (1 : ℂ) * (HahnSeries.single (1 : ℚ) (1 : ℂ) * z) = z := by
  rw [← mul_assoc, HahnSeries.single_mul_single]; simp
private lemma orderTop_single_neg_one_mul_nonneg {z : HahnSeries ℚ ℂ}
    (hz : (1 : WithTop ℚ) ≤ z.orderTop) :
    0 ≤ (HahnSeries.single (-1 : ℚ) (1 : ℂ) * z).orderTop := by
  rw [HahnSeries.zero_le_orderTop_iff_coeff_eq_zero]; intro g hg; rw [coeff_single_neg_one_mul]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by linarith : g + 1 < 1)).trans_le hz)

/-- Order-valuation characterization of membership in `goldnerLiftedFiber`: the condition
`∃ u ∈ nonnegSubring ℚ ℂ, x r = t * u ∧ u.coeff 0 ∉ {0, 1}` is equivalent to
`(1 : WithTop ℚ) ≤ (x r).orderTop ∧ (x r).coeff 1 ∉ {0, 1}`. -/
theorem mem_goldnerLiftedFiber_iff_orderTop {I : Type*} [Fintype I] [DecidableEq I]
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄)
    [LinearOrder (Rest I i₁ i₃ i₄)] {U : Finset (Finset I)} {A₁ : Finset I}
    {eU : Rest I i₁ i₃ i₄ ≃ U} {eS : ∀ S : U, Fin 4 ≃ S.1} {y₀ : U → ℂ}
    {x : Rest I i₁ i₃ i₄ → HahnSeries ℚ ℂ} :
    x ∈ goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀ ↔
      x ∈ ratMapFiber (HahnSeries ℚ ℂ) (PuncturedConfigSpace.discPoly (Rest I i₁ i₃ i₄))
          (crossRatioNumMap i₁ i₃ i₄ eU eS) (crossRatioDenMap i₁ i₃ i₄ eU eS)
          (goldnerTargetHahn i₂ eU y₀) ∧
      x ⟨i₂, h12.symm, h23, h24⟩ = HahnSeries.single (1 : ℚ) (1 : ℂ) ∧
      (∀ r, r.1 ∈ A₁ → r.1 ≠ i₂ →
        (1 : WithTop ℚ) ≤ (x r).orderTop ∧ (x r).coeff 1 ≠ 0 ∧ (x r).coeff 1 ≠ 1) ∧
      (∀ r r', r.1 ∈ A₁ → r.1 ≠ i₂ → r'.1 ∈ A₁ → r'.1 ≠ i₂ → r ≠ r' →
        (x r).coeff 1 ≠ (x r').coeff 1) ∧
      (∀ r, r.1 ∈ A₁ᶜ → 0 ≤ (x r).orderTop ∧ (x r).coeff 0 ≠ 0 ∧ (x r).coeff 0 ≠ 1) ∧
      (∀ r r', r.1 ∈ A₁ᶜ → r'.1 ∈ A₁ᶜ → r ≠ r' → (x r).coeff 0 ≠ (x r').coeff 0) := by
  rw [mem_goldnerLiftedFiber_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₃_congr fun r _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hxr, hu0, hu1⟩
    have hcoeff1 : (x r).coeff 1 = (u : HahnSeries ℚ ℂ).coeff 0 := by
      rw [hxr, coeff_single_one_mul]; simp
    have hord : (1 : WithTop ℚ) ≤ (x r).orderTop := by
      rw [hxr, HahnSeries.le_orderTop_iff_forall]; intro g hg; rw [coeff_single_one_mul]
      exact HahnSeries.zero_le_orderTop_iff_coeff_eq_zero.mp u.2 (g - 1)
        (by have := WithTop.coe_lt_coe.mp hg; linarith)
    exact ⟨hord, hcoeff1 ▸ hu0, hcoeff1 ▸ hu1⟩
  · rintro ⟨hord, hc0, hc1⟩
    refine ⟨⟨HahnSeries.single (-1 : ℚ) (1 : ℂ) * x r, orderTop_single_neg_one_mul_nonneg hord⟩,
      (single_one_mul_single_neg_one_mul (x r)).symm,
      by simpa [coeff_single_neg_one_mul] using hc0, by simpa [coeff_single_neg_one_mul] using hc1⟩

private lemma map_eval_eq_eval_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a : σ → R) (p : MvPolynomial σ R) :
    φ (eval a p) = eval (φ ∘ a) (p.map φ) := by
  induction p using MvPolynomial.induction_on <;> simp_all

private lemma pderiv_rename_eq_zero_of_notMem_range {σ τ R : Type*} [CommSemiring R]
    (f : σ → τ) {j : τ} (hj : j ∉ Set.range f) (p : MvPolynomial σ R) :
    pderiv j (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, pderiv_X_of_ne (fun h ↦ hj ⟨i, h⟩)]

section SplitHenselInternal

open GenusZeroModuli

private noncomputable abbrev NonnegHahn := HahnSeries.nonnegSubring ℚ ℂ
private noncomputable abbrev PosIdeal := HahnSeries.posOrderIdeal ℚ ℂ
private noncomputable abbrev cHom : NonnegHahn →+* ℂ := HahnSeries.constantCoeffRingHom ℚ ℂ
private noncomputable abbrev cInc : ℂ →+* NonnegHahn := HahnSeries.nonnegC ℚ ℂ
private noncomputable abbrev tHahn : HahnSeries ℚ ℂ := HahnSeries.single (1 : ℚ) (1 : ℂ)
private noncomputable def tNonneg : NonnegHahn :=
  ⟨tHahn, HahnSeries.single_mem_nonnegSubring zero_le_one 1⟩
private lemma cHom_tNonneg : cHom tNonneg = 0 :=
  HahnSeries.coeff_single_of_ne (by norm_num : (0 : ℚ) ≠ 1)
private lemma coe_tNonneg : (tNonneg : HahnSeries ℚ ℂ) = tHahn := rfl
private lemma tHahn_ne_zero : tHahn ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

private abbrev RestOne {I : Type*} {A₁ : Finset I} {i₁ i₂ : I} (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) :=
  Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none
private abbrev RestTwo {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I}
    {i₃ i₄ : I} (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁) :=
  Rest (Option (A₁ᶜ : Finset I)) none
    (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)

private def restOneVal {I : Type*} {A₁ : Finset I} {i₁ i₂ : I} {hi₁ : i₁ ∈ A₁} {hi₂ : i₂ ∈ A₁}
    (r₁ : RestOne hi₁ hi₂) : A₁ := Option.get r₁.1 (Option.isSome_iff_ne_none.mpr r₁.2.2.2)
private lemma some_restOneVal {I : Type*} {A₁ : Finset I} {i₁ i₂ : I}
    {hi₁ : i₁ ∈ A₁} {hi₂ : i₂ ∈ A₁} (r₁ : RestOne hi₁ hi₂) :
    some (restOneVal r₁) = r₁.1 := Option.some_get _
private def restTwoVal {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I}
    {i₃ i₄ : I} {hi₃ : i₃ ∉ A₁} {hi₄ : i₄ ∉ A₁} (r₂ : RestTwo hi₃ hi₄) : (A₁ᶜ : Finset I) :=
  Option.get r₂.1 (Option.isSome_iff_ne_none.mpr r₂.2.1)
private lemma some_restTwoVal {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I}
    {i₃ i₄ : I} {hi₃ : i₃ ∉ A₁} {hi₄ : i₄ ∉ A₁} (r₂ : RestTwo hi₃ hi₄) :
    some (restTwoVal r₂) = r₂.1 := Option.some_get _
private def restOneOfMem {I : Type*} {A₁ : Finset I} {i₁ i₂ : I}
    (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) {x : I} (hxA : x ∈ A₁) (hx1 : x ≠ i₁) (hx2 : x ≠ i₂) :
    RestOne hi₁ hi₂ :=
  ⟨some ⟨x, hxA⟩, fun h ↦ hx1 (congrArg Subtype.val (Option.some.inj h)),
    fun h ↦ hx2 (congrArg Subtype.val (Option.some.inj h)), Option.some_ne_none _⟩
private lemma eq_of_restOneOfMem_eq {I : Type*} {A₁ : Finset I} {i₁ i₂ : I}
    {hi₁ : i₁ ∈ A₁} {hi₂ : i₂ ∈ A₁} {x y : I} {hxA : x ∈ A₁} {hx1 : x ≠ i₁} {hx2 : x ≠ i₂}
    {hyA : y ∈ A₁} {hy1 : y ≠ i₁} {hy2 : y ≠ i₂}
    (h : restOneOfMem hi₁ hi₂ hxA hx1 hx2 = restOneOfMem hi₁ hi₂ hyA hy1 hy2) : x = y :=
  congrArg Subtype.val (Option.some.inj (congrArg Subtype.val h))
private def restTwoOfNotMem {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I}
    {i₃ i₄ : I} (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁) {x : I}
    (hxA : x ∉ A₁) (hx3 : x ≠ i₃) (hx4 : x ≠ i₄) : RestTwo hi₃ hi₄ :=
  ⟨some ⟨x, Finset.mem_compl.mpr hxA⟩, Option.some_ne_none _,
    fun h ↦ hx3 (congrArg Subtype.val (Option.some.inj h)),
    fun h ↦ hx4 (congrArg Subtype.val (Option.some.inj h))⟩
private lemma eq_of_restTwoOfNotMem_eq {I : Type*} [Fintype I] [DecidableEq I] {A₁ : Finset I}
    {i₃ i₄ : I} {hi₃ : i₃ ∉ A₁} {hi₄ : i₄ ∉ A₁} {x y : I}
    {hxA : x ∉ A₁} {hx3 : x ≠ i₃} {hx4 : x ≠ i₄} {hyA : y ∉ A₁} {hy3 : y ≠ i₃} {hy4 : y ≠ i₄}
    (h : restTwoOfNotMem hi₃ hi₄ hxA hx3 hx4 = restTwoOfNotMem hi₃ hi₄ hyA hy3 hy4) : x = y :=
  congrArg Subtype.val (Option.some.inj (congrArg Subtype.val h))

private lemma pair_mem_A₁_of_three_in {I : Type*} [DecidableEq I] {A₁ S : Finset I}
    (hS4 : S.card = 4) (h3 : 3 ≤ (S ∩ A₁).card) {x y : I}
    (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y) : x ∈ A₁ ∨ y ∈ A₁ := by
  by_contra h; push Not at h
  have h2 : 2 ≤ (S \ A₁).card := by
    simpa [Finset.card_pair hxy] using Finset.card_le_card (Finset.insert_subset
      (Finset.mem_sdiff.mpr ⟨hxS, h.1⟩) (Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨hyS, h.2⟩)))
  have hsum := Finset.card_sdiff_add_card_inter S A₁; omega

private def tPow {I : Type*} [DecidableEq I] (A₁ : Finset I) (x y : I) : ℕ :=
  if x ∈ A₁ ∧ y ∈ A₁ then 1 else 0

private lemma tPow_add_eq_of_three_in {I : Type*} [DecidableEq I] {A₁ S : Finset I}
    (hS4 : S.card = 4) (h3 : 3 ≤ (S ∩ A₁).card) {a b c d : I}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    tPow A₁ d a + tPow A₁ b c = tPow A₁ d c + tPow A₁ b a := by
  have := pair_mem_A₁_of_three_in hS4 h3 haS hbS hab
  have := pair_mem_A₁_of_three_in hS4 h3 haS hcS hac
  have := pair_mem_A₁_of_three_in hS4 h3 haS hdS had
  have := pair_mem_A₁_of_three_in hS4 h3 hbS hcS hbc
  have := pair_mem_A₁_of_three_in hS4 h3 hbS hdS hbd
  have := pair_mem_A₁_of_three_in hS4 h3 hcS hdS hcd
  by_cases ha : a ∈ A₁ <;> by_cases hb : b ∈ A₁ <;>
    by_cases hc : c ∈ A₁ <;> by_cases hd : d ∈ A₁ <;> simp_all [tPow]

/-- Internal data bundle for the rescaled multivariable Hensel-lifting proof. -/
private structure SplitData (I : Type*) [Fintype I] [DecidableEq I] where
  i₁ : I
  i₂ : I
  i₃ : I
  i₄ : I
  h12 : i₁ ≠ i₂
  h13 : i₁ ≠ i₃
  h14 : i₁ ≠ i₄
  h23 : i₂ ≠ i₃
  h24 : i₂ ≠ i₄
  h34 : i₃ ≠ i₄
  U : Finset (Finset I)
  hU_card : U.card + 3 = Fintype.card I
  hU_four : ∀ S ∈ U, S.card = 4
  hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U
  A₁ : Finset I
  hi₁ : i₁ ∈ A₁
  hi₂ : i₂ ∈ A₁
  hi₃ : i₃ ∉ A₁
  hi₄ : i₄ ∉ A₁
  hno2 : ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2
  hU₁_card : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2
  hU₂_card : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2
  eU : Rest I i₁ i₃ i₄ ≃ U
  eS : ∀ S : U, Fin 4 ≃ S.1
  heU_i₂ : eU ⟨i₂, h12.symm, h23, h24⟩ = ⟨{i₁, i₂, i₃, i₄}, hS₁⟩
  heS_S₁ : (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 0).1 = i₁ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 1).1 = i₃ ∧
    (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 2).1 = i₄ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 3).1 = i₂
  eU₁ : RestOne hi₁ hi₂ ≃ splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁
  eU₂ : RestTwo hi₃ hi₄ ≃ splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁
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
  y₀ : U → ℂ
  y₁ : RestOne hi₁ hi₂ → ℂ
  y₂ : RestTwo hi₃ hi₄ → ℂ
  hy₁ : ∀ (S : splitFilterOne U {i₁, i₂, i₃, i₄} A₁) (r₁ : RestOne hi₁ hi₂),
    S.1.image (mapToOne A₁) = (eU₁ r₁).1 →
      y₁ r₁ = y₀ ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩
  hy₂ : ∀ (S : splitFilterTwo U {i₁, i₂, i₃, i₄} A₁) (r₂ : RestTwo hi₃ hi₄),
    S.1.image (mapToTwo A₁) = (eU₂ r₂).1 →
      y₂ r₂ = y₀ ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩

namespace SplitData

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev S₁ (ctx : SplitData I) : Finset I := {ctx.i₁, ctx.i₂, ctx.i₃, ctx.i₄}
private abbrev F₁ (ctx : SplitData I) := splitFilterOne ctx.U ctx.S₁ ctx.A₁
private abbrev F₂ (ctx : SplitData I) := splitFilterTwo ctx.U ctx.S₁ ctx.A₁
private abbrev U₁ (ctx : SplitData I) := splitSubsetsOne ctx.U ctx.S₁ ctx.A₁
private abbrev U₂ (ctx : SplitData I) := splitSubsetsTwo ctx.U ctx.S₁ ctx.A₁
private abbrev R₁ (ctx : SplitData I) := RestOne ctx.hi₁ ctx.hi₂
private abbrev R₂ (ctx : SplitData I) := RestTwo ctx.hi₃ ctx.hi₄
private abbrev Var (ctx : SplitData I) := ctx.R₁ ⊕ ctx.R₂
private abbrev r_i₂ (ctx : SplitData I) : Rest I ctx.i₁ ctx.i₃ ctx.i₄ :=
  ⟨ctx.i₂, ctx.h12.symm, ctx.h23, ctx.h24⟩
private noncomputable abbrev N (ctx : SplitData I) :=
  crossRatioNumMap ctx.i₁ ctx.i₃ ctx.i₄ ctx.eU ctx.eS
private noncomputable abbrev Q (ctx : SplitData I) :=
  crossRatioDenMap ctx.i₁ ctx.i₃ ctx.i₄ ctx.eU ctx.eS
private noncomputable abbrev N₁ (ctx : SplitData I) :=
  crossRatioNumMap (some ⟨ctx.i₁, ctx.hi₁⟩) (some ⟨ctx.i₂, ctx.hi₂⟩) none ctx.eU₁ ctx.eS₁
private noncomputable abbrev Q₁ (ctx : SplitData I) :=
  crossRatioDenMap (some ⟨ctx.i₁, ctx.hi₁⟩) (some ⟨ctx.i₂, ctx.hi₂⟩) none ctx.eU₁ ctx.eS₁
private noncomputable abbrev N₂ (ctx : SplitData I) :=
  crossRatioNumMap none (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩)
    (some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩) ctx.eU₂ ctx.eS₂
private noncomputable abbrev Q₂ (ctx : SplitData I) :=
  crossRatioDenMap none (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩)
    (some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩) ctx.eU₂ ctx.eS₂
private noncomputable abbrev cl₁ (ctx : SplitData I) := ratMapClearedPoly ctx.N₁ ctx.Q₁ ctx.y₁
private noncomputable abbrev cl₂ (ctx : SplitData I) := ratMapClearedPoly ctx.N₂ ctx.Q₂ ctx.y₂

private def rIOfOne (ctx : SplitData I) (r₁ : ctx.R₁) : Rest I ctx.i₁ ctx.i₃ ctx.i₄ :=
  ⟨(restOneVal r₁).1,
    fun h ↦ r₁.2.1 ((some_restOneVal r₁).symm.trans (congrArg some (Subtype.ext h))),
    fun h ↦ ctx.hi₃ (h ▸ (restOneVal r₁).2), fun h ↦ ctx.hi₄ (h ▸ (restOneVal r₁).2)⟩
private lemma rIOfOne_ne_i₂ (ctx : SplitData I) (r₁ : ctx.R₁) : (ctx.rIOfOne r₁).1 ≠ ctx.i₂ :=
  fun h ↦ r₁.2.2.1 ((some_restOneVal r₁).symm.trans (congrArg some (Subtype.ext h)))
private lemma rIOfOne_inj (ctx : SplitData I) : Function.Injective ctx.rIOfOne := by
  intro r₁ r₁' hEq; apply Subtype.ext; rw [← some_restOneVal r₁, ← some_restOneVal r₁']
  exact congrArg some (Subtype.ext (congrArg (Subtype.val : Rest I ctx.i₁ ctx.i₃ ctx.i₄ → I) hEq))

private def rIOfTwo (ctx : SplitData I) (r₂ : ctx.R₂) : Rest I ctx.i₁ ctx.i₃ ctx.i₄ :=
  ⟨(restTwoVal r₂).1, fun h ↦ (Finset.mem_compl.mp (restTwoVal r₂).2) (h ▸ ctx.hi₁),
    fun h ↦ r₂.2.2.1 ((some_restTwoVal r₂).symm.trans (congrArg some (Subtype.ext h))),
    fun h ↦ r₂.2.2.2 ((some_restTwoVal r₂).symm.trans (congrArg some (Subtype.ext h)))⟩
private lemma rIOfTwo_inj (ctx : SplitData I) : Function.Injective ctx.rIOfTwo := by
  intro r₂ r₂' hEq; apply Subtype.ext; rw [← some_restTwoVal r₂, ← some_restTwoVal r₂']
  exact congrArg some (Subtype.ext (congrArg (Subtype.val : Rest I ctx.i₁ ctx.i₃ ctx.i₄ → I) hEq))

private noncomputable def toFull (ctx : SplitData I) (a : ctx.Var → NonnegHahn)
    (r : Rest I ctx.i₁ ctx.i₃ ctx.i₄) : HahnSeries ℚ ℂ :=
  if h2 : r.1 = ctx.i₂ then tHahn
  else if hA : r.1 ∈ ctx.A₁ then
    tHahn * (a (Sum.inl (restOneOfMem ctx.hi₁ ctx.hi₂ hA r.2.1 h2)) : HahnSeries ℚ ℂ)
  else (a (Sum.inr (restTwoOfNotMem ctx.hi₃ ctx.hi₄ hA r.2.2.1 r.2.2.2)) : HahnSeries ℚ ℂ)
private lemma toFull_i₂ (ctx : SplitData I) (a : ctx.Var → NonnegHahn) :
    ctx.toFull a ctx.r_i₂ = tHahn := by simp [toFull]
private lemma toFull_one (ctx : SplitData I) (a : ctx.Var → NonnegHahn) (r₁ : ctx.R₁) :
    ctx.toFull a (ctx.rIOfOne r₁) = tHahn * (a (Sum.inl r₁) : HahnSeries ℚ ℂ) := by
  have h2 := ctx.rIOfOne_ne_i₂ r₁; have hA : (ctx.rIOfOne r₁).1 ∈ ctx.A₁ := (restOneVal r₁).2
  simp only [toFull, h2, hA, ↓reduceDIte]
  exact congrArg (fun k ↦ tHahn * (a (Sum.inl k) : HahnSeries ℚ ℂ))
    (Subtype.ext (some_restOneVal r₁))
private lemma toFull_two (ctx : SplitData I) (a : ctx.Var → NonnegHahn) (r₂ : ctx.R₂) :
    ctx.toFull a (ctx.rIOfTwo r₂) = (a (Sum.inr r₂) : HahnSeries ℚ ℂ) := by
  have hnotA : (ctx.rIOfTwo r₂).1 ∉ ctx.A₁ := Finset.mem_compl.mp (restTwoVal r₂).2
  have h2 : (ctx.rIOfTwo r₂).1 ≠ ctx.i₂ := fun h ↦ hnotA (h ▸ ctx.hi₂)
  simp only [toFull, h2, hnotA, ↓reduceDIte]
  exact congrArg (fun k ↦ (a (Sum.inr k) : HahnSeries ℚ ℂ)) (Subtype.ext (some_restTwoVal r₂))

private noncomputable def subR (ctx : SplitData I) (r : Rest I ctx.i₁ ctx.i₃ ctx.i₄) :
    MvPolynomial ctx.Var NonnegHahn :=
  if h2 : r.1 = ctx.i₂ then C tNonneg
  else if hA : r.1 ∈ ctx.A₁ then
    C tNonneg * X (Sum.inl (restOneOfMem ctx.hi₁ ctx.hi₂ hA r.2.1 h2))
  else X (Sum.inr (restTwoOfNotMem ctx.hi₃ ctx.hi₄ hA r.2.2.1 r.2.2.2))

private noncomputable def homR (ctx : SplitData I) (x : I) :
    Fin 2 → MvPolynomial ctx.Var NonnegHahn :=
  fun m ↦ aeval ctx.subR (gaugeHomCoord ctx.i₁ ctx.i₃ ctx.i₄ x m)
private lemma homR_def (ctx : SplitData I) (x : I) (m : Fin 2) :
    ctx.homR x m = aeval ctx.subR (gaugeHomCoord ctx.i₁ ctx.i₃ ctx.i₄ x m) := rfl

private lemma coe_eval_aeval_subR (ctx : SplitData I) (a : ctx.Var → NonnegHahn)
    (p : MvPolynomial (Rest I ctx.i₁ ctx.i₃ ctx.i₄) ℤ) :
    ((eval a (aeval ctx.subR p) : NonnegHahn) : HahnSeries ℚ ℂ) = aeval (ctx.toFull a) p := by
  let φ₁ : MvPolynomial (Rest I ctx.i₁ ctx.i₃ ctx.i₄) ℤ →+* HahnSeries ℚ ℂ :=
    (HahnSeries.nonnegSubring ℚ ℂ).subtype.comp ((eval a).comp (aeval ctx.subR).toRingHom)
  let φ₂ : MvPolynomial (Rest I ctx.i₁ ctx.i₃ ctx.i₄) ℤ →+* HahnSeries ℚ ℂ :=
    (aeval (ctx.toFull a)).toRingHom
  change φ₁ p = φ₂ p; congr 1
  refine ringHom_ext (fun n ↦ by simp [φ₁, φ₂]) fun r ↦ ?_
  simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_X, subR, toFull]
  split_ifs <;> simp [coe_tNonneg]

private noncomputable def uOneR (ctx : SplitData I) (x : I) (m : Fin 2) :
    MvPolynomial ctx.Var NonnegHahn :=
  rename Sum.inl ((gaugeHomCoord (some ⟨ctx.i₁, ctx.hi₁⟩) (some ⟨ctx.i₂, ctx.hi₂⟩) none
    (mapToOne ctx.A₁ x) m).map (Int.castRingHom NonnegHahn))
private noncomputable def uOneC (ctx : SplitData I) (x : I) (m : Fin 2) : MvPolynomial ctx.Var ℂ :=
  rename Sum.inl ((gaugeHomCoord (some ⟨ctx.i₁, ctx.hi₁⟩) (some ⟨ctx.i₂, ctx.hi₂⟩) none
    (mapToOne ctx.A₁ x) m).map (Int.castRingHom ℂ))
private noncomputable def uTwoC (ctx : SplitData I) (x : I) (m : Fin 2) : MvPolynomial ctx.Var ℂ :=
  rename Sum.inr ((gaugeHomCoord none (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩)
    (some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩) (mapToTwo ctx.A₁ x) m).map (Int.castRingHom ℂ))
private lemma map_cHom_uOneR (ctx : SplitData I) (x : I) (m : Fin 2) :
    (ctx.uOneR x m).map cHom = ctx.uOneC x m := by
  simp only [uOneR, uOneC, map_rename, map_map,
    RingHom.ext_int (cHom.comp (Int.castRingHom NonnegHahn)) (Int.castRingHom ℂ)]

private lemma homR_mem_A₁ (ctx : SplitData I) {x : I} (hx : x ∈ ctx.A₁) :
    ctx.homR x 0 = C tNonneg * ctx.uOneR x 0 ∧ ctx.homR x 1 = 1 ∧ ctx.uOneR x 1 = 1 := by
  have hx3 : x ≠ ctx.i₃ := fun h ↦ ctx.hi₃ (h ▸ hx)
  have hx4 : x ≠ ctx.i₄ := fun h ↦ ctx.hi₄ (h ▸ hx)
  have h12' : (some ⟨ctx.i₁, ctx.hi₁⟩ : Option ctx.A₁) ≠ some ⟨ctx.i₂, ctx.hi₂⟩ :=
    fun h ↦ ctx.h12 (congrArg Subtype.val (Option.some.inj h))
  by_cases hx1 : x = ctx.i₁
  · subst x; simp [homR, uOneR, mapToOne_of_mem ctx.hi₁]
  · by_cases hx2 : x = ctx.i₂
    · subst x
      have hI := gaugeHomCoord_rest ctx.i₁ ctx.i₃ ctx.i₄ ctx.r_i₂
      have h1 : gaugeHomCoord (some ⟨ctx.i₁, ctx.hi₁⟩) (some ⟨ctx.i₂, ctx.hi₂⟩) none
          (mapToOne ctx.A₁ ctx.i₂) = ![1, 1] := by
        rw [mapToOne_of_mem ctx.hi₂, gaugeHomCoord_one h12']
      simp [homR, uOneR, hI, h1, subR]
    · let rI : Rest I ctx.i₁ ctx.i₃ ctx.i₄ := ⟨x, hx1, hx3, hx4⟩
      let r₁ : ctx.R₁ := restOneOfMem ctx.hi₁ ctx.hi₂ hx hx1 hx2
      have hI := gaugeHomCoord_rest ctx.i₁ ctx.i₃ ctx.i₄ rI
      have h1 : gaugeHomCoord (some ⟨ctx.i₁, ctx.hi₁⟩) (some ⟨ctx.i₂, ctx.hi₂⟩) none
          (mapToOne ctx.A₁ x) = ![X r₁, 1] := by
        rw [mapToOne_of_mem hx]; exact gaugeHomCoord_rest _ _ _ r₁
      exact ⟨by rw [homR, uOneR, hI, h1]; simp [subR, rI, hx2, hx, r₁],
        by rw [homR, hI]; simp, by rw [uOneR, h1]; simp⟩

private lemma map_cHom_homR (ctx : SplitData I) (x : I) (m : Fin 2) :
    (ctx.homR x m).map cHom = ctx.uTwoC x m := by
  have h01' : (none : Option (ctx.A₁ᶜ : Finset I)) ≠
      some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩ := (Option.some_ne_none _).symm
  have h02' : (none : Option (ctx.A₁ᶜ : Finset I)) ≠
      some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩ := (Option.some_ne_none _).symm
  have h12' : (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩ : Option (ctx.A₁ᶜ : Finset I)) ≠
      some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩ :=
    fun h ↦ ctx.h34 (congrArg Subtype.val (Option.some.inj h))
  by_cases hxA : x ∈ ctx.A₁
  · obtain ⟨h0, h1, _⟩ := ctx.homR_mem_A₁ hxA
    have hmap : mapToTwo ctx.A₁ x = none := mapToTwo_eq_none_of_mem hxA
    fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · rw [h0, map_mul, map_C, cHom_tNonneg, map_zero, zero_mul]; simp [uTwoC, hmap]
    · simp [h1, uTwoC, hmap]
  · by_cases hx3 : x = ctx.i₃
    · subst x; rw [homR, gaugeHomCoord_one ctx.h13, uTwoC, mapToTwo_of_notMem_left ctx.hi₃,
        gaugeHomCoord_one h01']; fin_cases m <;> simp
    · by_cases hx4 : x = ctx.i₄
      · subst x; rw [homR, gaugeHomCoord_two ctx.h14 ctx.h34, uTwoC,
          mapToTwo_of_notMem_left ctx.hi₄, gaugeHomCoord_two h02' h12']; fin_cases m <;> simp
      · let rI : Rest I ctx.i₁ ctx.i₃ ctx.i₄ :=
          ⟨x, fun h ↦ hxA (h ▸ ctx.hi₁), hx3, hx4⟩
        let r₂ : ctx.R₂ := restTwoOfNotMem ctx.hi₃ ctx.hi₄ hxA hx3 hx4
        have h2 : gaugeHomCoord none (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩)
            (some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩) (mapToTwo ctx.A₁ x) = ![X r₂, 1] := by
          rw [mapToTwo_of_notMem_left hxA]; exact gaugeHomCoord_rest _ _ _ r₂
        rw [homR, gaugeHomCoord_rest ctx.i₁ ctx.i₃ ctx.i₄ rI, uTwoC, h2]
        fin_cases m <;> simp [subR, rI, show x ≠ ctx.i₂ from fun h ↦ hxA (h ▸ ctx.hi₂), hxA, r₂]

private noncomputable def det2DivT (ctx : SplitData I) (x y : I) :
    MvPolynomial ctx.Var NonnegHahn :=
  if x ∈ ctx.A₁ ∧ y ∈ ctx.A₁ then det2 (ctx.uOneR x) (ctx.uOneR y)
  else det2 (ctx.homR x) (ctx.homR y)
private noncomputable def scalePoly (ctx : SplitData I) (x : I) : MvPolynomial ctx.Var ℂ :=
  if x ∈ ctx.A₁ then 1 else (ctx.homR x 0).map cHom

private lemma det2_homR_eq (ctx : SplitData I) (x y : I) :
    det2 (ctx.homR x) (ctx.homR y) = C (tNonneg ^ tPow ctx.A₁ x y) * ctx.det2DivT x y := by
  by_cases hxy : x ∈ ctx.A₁ ∧ y ∈ ctx.A₁
  · obtain ⟨hx0, hx1, hux1⟩ := ctx.homR_mem_A₁ hxy.1
    obtain ⟨hy0, hy1, huy1⟩ := ctx.homR_mem_A₁ hxy.2
    simp only [tPow, det2DivT, hxy, and_self, ↓reduceIte, pow_one, det2_def,
      hx0, hx1, hux1, hy0, hy1, huy1]; ring
  · simp [tPow, det2DivT, hxy]

private lemma map_cHom_det2DivT (ctx : SplitData I) {x y : I} (hxy : x ∈ ctx.A₁ ∨ y ∈ ctx.A₁) :
    (ctx.det2DivT x y).map cHom =
      ctx.scalePoly x * ctx.scalePoly y * det2 (ctx.uOneC x) (ctx.uOneC y) := by
  by_cases hx : x ∈ ctx.A₁ <;> by_cases hy : y ∈ ctx.A₁
  · simp only [det2DivT, scalePoly, hx, hy, and_self, ↓reduceIte, one_mul,
      det2_def, map_sub, map_mul, map_cHom_uOneR]
  · obtain ⟨hx0, hx1, hux1⟩ := ctx.homR_mem_A₁ hx
    have hux1C : ctx.uOneC x 1 = 1 := by rw [← map_cHom_uOneR, hux1, map_one]
    have huy0C : ctx.uOneC y 0 = 1 := by simp [uOneC, mapToOne_of_notMem hy]
    have huy1C : ctx.uOneC y 1 = 0 := by simp [uOneC, mapToOne_of_notMem hy]
    simp only [det2DivT, scalePoly, hx, hy, and_false, ↓reduceIte, one_mul, det2_def, map_sub,
      map_mul, hx0, hx1, map_C, cHom_tNonneg, map_zero, zero_mul, hux1C, huy0C, huy1C]; ring
  · obtain ⟨hy0, hy1, huy1⟩ := ctx.homR_mem_A₁ hy
    have huy1C : ctx.uOneC y 1 = 1 := by rw [← map_cHom_uOneR, huy1, map_one]
    have hux0C : ctx.uOneC x 0 = 1 := by simp [uOneC, mapToOne_of_notMem hx]
    have hux1C : ctx.uOneC x 1 = 0 := by simp [uOneC, mapToOne_of_notMem hx]
    simp only [det2DivT, scalePoly, hx, hy, false_and, ↓reduceIte, mul_one, det2_def, map_sub,
      map_mul, hy0, hy1, map_C, cHom_tNonneg, map_zero, zero_mul, huy1C, hux0C, hux1C]; ring
  · exact (hxy.elim hx hy).elim

private lemma eval_scalePoly_ne_zero (ctx : SplitData I) (u0 : ctx.R₁ → ℂ) {v0 : ctx.R₂ → ℂ}
    (hv0 : ∀ r₂, v0 r₂ ≠ 0) (x : I) : eval (Sum.elim u0 v0) (ctx.scalePoly x) ≠ 0 := by
  by_cases hx : x ∈ ctx.A₁
  · simp [scalePoly, hx]
  · simp only [scalePoly, hx, ↓reduceIte, ctx.map_cHom_homR]
    by_cases hx3 : x = ctx.i₃
    · subst x; simp [uTwoC, mapToTwo_of_notMem_left ctx.hi₃]
    · by_cases hx4 : x = ctx.i₄
      · subst x
        have h02' : (none : Option (ctx.A₁ᶜ : Finset I)) ≠
            some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩ := (Option.some_ne_none _).symm
        have h12' : (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩ : Option (ctx.A₁ᶜ : Finset I)) ≠
            some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩ :=
          fun h ↦ ctx.h34 (congrArg Subtype.val (Option.some.inj h))
        simp [uTwoC, mapToTwo_of_notMem_left ctx.hi₄, gaugeHomCoord_two h02' h12']
      · let r₂ : ctx.R₂ := restTwoOfNotMem ctx.hi₃ ctx.hi₄ hx hx3 hx4
        have hcoord : gaugeHomCoord none (some ⟨ctx.i₃, Finset.mem_compl.mpr ctx.hi₃⟩)
            (some ⟨ctx.i₄, Finset.mem_compl.mpr ctx.hi₄⟩) (mapToTwo ctx.A₁ x) 0 = X r₂ := by
          rw [show mapToTwo ctx.A₁ x = r₂.1 from mapToTwo_of_notMem_left hx,
            gaugeHomCoord_rest]; rfl
        simpa [uTwoC, hcoord] using hv0 r₂

private noncomputable def eF₁ (ctx : SplitData I) : ctx.F₁ ≃ ctx.U₁ :=
  Equiv.ofBijective (fun S ↦ ⟨S.1.image (mapToOne ctx.A₁), Finset.mem_image_of_mem _ S.2⟩)
    ⟨fun S S' h ↦ Subtype.ext ((split_filter_card_eq_and_injOn ctx.h12 ctx.h34 ctx.hU_card
        ctx.hU_four ctx.hS₁ ctx.hi₁ ctx.hi₂ ctx.hi₃ ctx.hi₄ ctx.hno2 ctx.hU₁_card
        ctx.hU₂_card).2.2.1 S.2 S'.2 (Subtype.ext_iff.mp h)),
     fun s₁ ↦ by
       rcases Finset.mem_image.mp s₁.2 with ⟨S, hSF, hEq⟩; exact ⟨⟨S, hSF⟩, Subtype.ext hEq⟩⟩
private noncomputable def eF₂ (ctx : SplitData I) : ctx.F₂ ≃ ctx.U₂ :=
  Equiv.ofBijective (fun S ↦ ⟨S.1.image (mapToTwo ctx.A₁), Finset.mem_image_of_mem _ S.2⟩)
    ⟨fun S S' h ↦ Subtype.ext ((split_filter_card_eq_and_injOn ctx.h12 ctx.h34 ctx.hU_card
        ctx.hU_four ctx.hS₁ ctx.hi₁ ctx.hi₂ ctx.hi₃ ctx.hi₄ ctx.hno2 ctx.hU₁_card
        ctx.hU₂_card).2.2.2 S.2 S'.2 (Subtype.ext_iff.mp h)),
     fun s₂ ↦ by
       rcases Finset.mem_image.mp s₂.2 with ⟨S, hSF, hEq⟩; exact ⟨⟨S, hSF⟩, Subtype.ext hEq⟩⟩

private noncomputable abbrev preOne (ctx : SplitData I) (r₁ : ctx.R₁) : ctx.F₁ :=
  ctx.eF₁.symm (ctx.eU₁ r₁)
private noncomputable abbrev preTwo (ctx : SplitData I) (r₂ : ctx.R₂) : ctx.F₂ :=
  ctx.eF₂.symm (ctx.eU₂ r₂)
private lemma preOne_img (ctx : SplitData I) (r₁ : ctx.R₁) :
    (ctx.preOne r₁).1.image (mapToOne ctx.A₁) = (ctx.eU₁ r₁).1 :=
  congrArg Subtype.val (ctx.eF₁.apply_symm_apply (ctx.eU₁ r₁))
private lemma preTwo_img (ctx : SplitData I) (r₂ : ctx.R₂) :
    (ctx.preTwo r₂).1.image (mapToTwo ctx.A₁) = (ctx.eU₂ r₂).1 :=
  congrArg Subtype.val (ctx.eF₂.apply_symm_apply (ctx.eU₂ r₂))
private noncomputable abbrev preOneU (ctx : SplitData I) (r₁ : ctx.R₁) : ctx.U :=
  ⟨(ctx.preOne r₁).1, Finset.mem_of_mem_erase (Finset.mem_filter.mp (ctx.preOne r₁).2).1⟩
private noncomputable abbrev preTwoU (ctx : SplitData I) (r₂ : ctx.R₂) : ctx.U :=
  ⟨(ctx.preTwo r₂).1, Finset.mem_of_mem_erase (Finset.mem_filter.mp (ctx.preTwo r₂).2).1⟩
private noncomputable abbrev pt₁ (ctx : SplitData I) (r₁ : ctx.R₁) (k : Fin 4) : I :=
  (ctx.eS (ctx.preOneU r₁) k).1
private noncomputable abbrev pt₂ (ctx : SplitData I) (r₂ : ctx.R₂) (k : Fin 4) : I :=
  (ctx.eS (ctx.preTwoU r₂) k).1

private noncomputable def P (ctx : SplitData I) : ctx.Var → MvPolynomial ctx.Var NonnegHahn
  | Sum.inl r₁ =>
    ctx.det2DivT (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 0) * ctx.det2DivT (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 2) -
      C (cInc (ctx.y₁ r₁)) *
        (ctx.det2DivT (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 2) * ctx.det2DivT (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 0))
  | Sum.inr r₂ =>
    aeval ctx.subR (crossRatioNumPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₂ r₂ 0) (ctx.pt₂ r₂ 1) (ctx.pt₂ r₂ 2) (ctx.pt₂ r₂ 3)) -
    C (cInc (ctx.y₂ r₂)) * aeval ctx.subR (crossRatioDenPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₂ r₂ 0) (ctx.pt₂ r₂ 1) (ctx.pt₂ r₂ 2) (ctx.pt₂ r₂ 3))
private noncomputable def factor₁ (ctx : SplitData I) (r₁ : ctx.R₁) : MvPolynomial ctx.Var ℂ :=
  ctx.scalePoly (ctx.pt₁ r₁ 3) * ctx.scalePoly (ctx.pt₁ r₁ 0) *
    ctx.scalePoly (ctx.pt₁ r₁ 1) * ctx.scalePoly (ctx.pt₁ r₁ 2)
private lemma eval_factor₁_ne_zero (ctx : SplitData I) (u0 : ctx.R₁ → ℂ) {v0 : ctx.R₂ → ℂ}
    (hv0 : ∀ r₂, v0 r₂ ≠ 0) (r₁ : ctx.R₁) : eval (Sum.elim u0 v0) (ctx.factor₁ r₁) ≠ 0 := by
  simp only [factor₁, map_mul]; have hsc := ctx.eval_scalePoly_ne_zero u0 hv0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hsc _) (hsc _)) (hsc _)) (hsc _)

private lemma P_map_inl (ctx : SplitData I) (r₁ : ctx.R₁) :
    (ctx.P (Sum.inl r₁)).map cHom =
      ctx.factor₁ r₁ * rename (Sum.inl : ctx.R₁ → ctx.Var) (ctx.cl₁ r₁) := by
  have hS4 : (ctx.preOne r₁).1.card = 4 := ctx.hU_four _ (ctx.preOneU r₁).2
  have h3 : 3 ≤ ((ctx.preOne r₁).1 ∩ ctx.A₁).card := (Finset.mem_filter.mp (ctx.preOne r₁).2).2
  have hne (m n : Fin 4) (h : m ≠ n) : ctx.pt₁ r₁ m ≠ ctx.pt₁ r₁ n :=
    fun hEq ↦ h ((ctx.eS (ctx.preOneU r₁)).injective (Subtype.ext hEq))
  have hmem (m : Fin 4) : ctx.pt₁ r₁ m ∈ (ctx.preOne r₁).1 := (ctx.eS (ctx.preOneU r₁) m).2
  have h30 := pair_mem_A₁_of_three_in hS4 h3 (hmem 3) (hmem 0) (hne 3 0 (by decide))
  have h12' := pair_mem_A₁_of_three_in hS4 h3 (hmem 1) (hmem 2) (hne 1 2 (by decide))
  have h32 := pair_mem_A₁_of_three_in hS4 h3 (hmem 3) (hmem 2) (hne 3 2 (by decide))
  have h10 := pair_mem_A₁_of_three_in hS4 h3 (hmem 1) (hmem 0) (hne 1 0 (by decide))
  have he1 (k : Fin 4) : (ctx.eS₁ (ctx.eU₁ r₁) k).1 = mapToOne ctx.A₁ (ctx.pt₁ r₁ k) :=
    ctx.heS₁ (ctx.preOne r₁) (ctx.eU₁ r₁) (ctx.preOne_img r₁) k
  have hN₁ : rename (Sum.inl : ctx.R₁ → ctx.Var) ((ctx.N₁ r₁).map (Int.castRingHom ℂ)) =
      det2 (ctx.uOneC (ctx.pt₁ r₁ 3)) (ctx.uOneC (ctx.pt₁ r₁ 0)) *
      det2 (ctx.uOneC (ctx.pt₁ r₁ 1)) (ctx.uOneC (ctx.pt₁ r₁ 2)) := by
    simp only [N₁, crossRatioNumMap_apply, crossRatioNumPoly_def, det2_def, map_mul, map_sub,
      he1, uOneC]
  have hQ₁ : rename (Sum.inl : ctx.R₁ → ctx.Var) ((ctx.Q₁ r₁).map (Int.castRingHom ℂ)) =
      det2 (ctx.uOneC (ctx.pt₁ r₁ 3)) (ctx.uOneC (ctx.pt₁ r₁ 2)) *
      det2 (ctx.uOneC (ctx.pt₁ r₁ 1)) (ctx.uOneC (ctx.pt₁ r₁ 0)) := by
    simp only [Q₁, crossRatioDenMap_apply, crossRatioDenPoly_def, det2_def, map_mul, map_sub,
      he1, uOneC]
  have hcl₁ : rename (Sum.inl : ctx.R₁ → ctx.Var) (ctx.cl₁ r₁) =
      rename (Sum.inl : ctx.R₁ → ctx.Var) ((ctx.N₁ r₁).map (Int.castRingHom ℂ)) -
        C (ctx.y₁ r₁) * rename (Sum.inl : ctx.R₁ → ctx.Var) ((ctx.Q₁ r₁).map (Int.castRingHom ℂ)) :=
    by simp [cl₁, ratMapClearedPoly_def]
  simp only [P, map_sub, map_mul, map_C, HahnSeries.constantCoeffRingHom_nonnegC,
    ctx.map_cHom_det2DivT h30, ctx.map_cHom_det2DivT h12',
    ctx.map_cHom_det2DivT h32, ctx.map_cHom_det2DivT h10, hcl₁, hN₁, hQ₁, factor₁]
  ring

private lemma P_map_inr (ctx : SplitData I) (r₂ : ctx.R₂) :
    (ctx.P (Sum.inr r₂)).map cHom = rename (Sum.inr : ctx.R₂ → ctx.Var) (ctx.cl₂ r₂) := by
  have he2 (k : Fin 4) : (ctx.eS₂ (ctx.eU₂ r₂) k).1 = mapToTwo ctx.A₁ (ctx.pt₂ r₂ k) :=
    ctx.heS₂ (ctx.preTwo r₂) (ctx.eU₂ r₂) (ctx.preTwo_img r₂) k
  have hN₂ : (aeval ctx.subR (crossRatioNumPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₂ r₂ 0) (ctx.pt₂ r₂ 1) (ctx.pt₂ r₂ 2) (ctx.pt₂ r₂ 3))).map cHom =
      rename (Sum.inr : ctx.R₂ → ctx.Var) ((ctx.N₂ r₂).map (Int.castRingHom ℂ)) := by
    simp only [N₂, crossRatioNumMap_apply, crossRatioNumPoly_def, det2_def, map_mul, map_sub,
      ← ctx.homR_def, ctx.map_cHom_homR, he2, uTwoC]
  have hQ₂ : (aeval ctx.subR (crossRatioDenPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₂ r₂ 0) (ctx.pt₂ r₂ 1) (ctx.pt₂ r₂ 2) (ctx.pt₂ r₂ 3))).map cHom =
      rename (Sum.inr : ctx.R₂ → ctx.Var) ((ctx.Q₂ r₂).map (Int.castRingHom ℂ)) := by
    simp only [Q₂, crossRatioDenMap_apply, crossRatioDenPoly_def, det2_def, map_mul, map_sub,
      ← ctx.homR_def, ctx.map_cHom_homR, he2, uTwoC]
  simp only [P, cl₂, ratMapClearedPoly_def, map_sub, map_mul, map_C,
    HahnSeries.constantCoeffRingHom_nonnegC, rename_C, hN₂, hQ₂]

private lemma eval_P_inl_iff (ctx : SplitData I) (a : ctx.Var → NonnegHahn) (r₁ : ctx.R₁) :
    eval a (ctx.P (Sum.inl r₁)) = 0 ↔
      aeval (ctx.toFull a) (ctx.N (ctx.eU.symm (ctx.preOneU r₁))) -
        HahnSeries.C (ctx.y₁ r₁) *
          aeval (ctx.toFull a) (ctx.Q (ctx.eU.symm (ctx.preOneU r₁))) = 0 := by
  have hS4 : (ctx.preOne r₁).1.card = 4 := ctx.hU_four _ (ctx.preOneU r₁).2
  have h3 : 3 ≤ ((ctx.preOne r₁).1 ∩ ctx.A₁).card := (Finset.mem_filter.mp (ctx.preOne r₁).2).2
  have hne (m n : Fin 4) (h : m ≠ n) : ctx.pt₁ r₁ m ≠ ctx.pt₁ r₁ n :=
    fun hEq ↦ h ((ctx.eS (ctx.preOneU r₁)).injective (Subtype.ext hEq))
  have hmem (m : Fin 4) : ctx.pt₁ r₁ m ∈ (ctx.preOne r₁).1 := (ctx.eS (ctx.preOneU r₁) m).2
  let mExp := tPow ctx.A₁ (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 0) + tPow ctx.A₁ (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 2)
  have hmExp : mExp = tPow ctx.A₁ (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 2) +
      tPow ctx.A₁ (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 0) :=
    tPow_add_eq_of_three_in hS4 h3 (hmem 0) (hmem 1) (hmem 2) (hmem 3)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
  have hdet (u v : I) : aeval ctx.subR
      (det2 (gaugeHomCoord ctx.i₁ ctx.i₃ ctx.i₄ u) (gaugeHomCoord ctx.i₁ ctx.i₃ ctx.i₄ v)) =
      det2 (ctx.homR u) (ctx.homR v) := by simp [det2_def, homR]
  have hN_scale : aeval ctx.subR (ctx.N (ctx.eU.symm (ctx.preOneU r₁))) = C (tNonneg ^ mExp) *
      (ctx.det2DivT (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 0) *
        ctx.det2DivT (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 2)) := by
    rw [show ctx.N (ctx.eU.symm (ctx.preOneU r₁)) = crossRatioNumPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₁ r₁ 0) (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 2) (ctx.pt₁ r₁ 3) by
      rw [N, crossRatioNumMap_apply, ctx.eU.apply_symm_apply], crossRatioNumPoly_def, map_mul,
      hdet, hdet, ctx.det2_homR_eq, ctx.det2_homR_eq,
      show mExp = tPow ctx.A₁ (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 0) +
        tPow ctx.A₁ (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 2) from rfl, pow_add, map_mul]; ring
  have hQ_scale : aeval ctx.subR (ctx.Q (ctx.eU.symm (ctx.preOneU r₁))) = C (tNonneg ^ mExp) *
      (ctx.det2DivT (ctx.pt₁ r₁ 3) (ctx.pt₁ r₁ 2) *
        ctx.det2DivT (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 0)) := by
    rw [show ctx.Q (ctx.eU.symm (ctx.preOneU r₁)) = crossRatioDenPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₁ r₁ 0) (ctx.pt₁ r₁ 1) (ctx.pt₁ r₁ 2) (ctx.pt₁ r₁ 3) by
      rw [Q, crossRatioDenMap_apply, ctx.eU.apply_symm_apply], crossRatioDenPoly_def, map_mul,
      hdet, hdet, ctx.det2_homR_eq, ctx.det2_homR_eq, hmExp, pow_add, map_mul]; ring
  have hdiff :
      aeval (ctx.toFull a) (ctx.N (ctx.eU.symm (ctx.preOneU r₁))) -
        HahnSeries.C (ctx.y₁ r₁) * aeval (ctx.toFull a) (ctx.Q (ctx.eU.symm (ctx.preOneU r₁))) =
      tHahn ^ mExp * ((eval a (ctx.P (Sum.inl r₁)) : NonnegHahn) : HahnSeries ℚ ℂ) := by
    rw [← ctx.coe_eval_aeval_subR, ← ctx.coe_eval_aeval_subR, hN_scale, hQ_scale]
    simp only [P, map_sub, map_mul, eval_C]; push_cast
    simp only [coe_tNonneg, HahnSeries.coe_nonnegC]; ring
  rw [hdiff, mul_eq_zero]
  exact ⟨fun h0 ↦ Or.inr (by simp [h0]),
    fun h0 ↦ Subtype.ext (h0.resolve_left (pow_ne_zero mExp tHahn_ne_zero))⟩

private lemma eval_P_inr_iff (ctx : SplitData I) (a : ctx.Var → NonnegHahn) (r₂ : ctx.R₂) :
    eval a (ctx.P (Sum.inr r₂)) = 0 ↔
      aeval (ctx.toFull a) (ctx.N (ctx.eU.symm (ctx.preTwoU r₂))) -
        HahnSeries.C (ctx.y₂ r₂) *
          aeval (ctx.toFull a) (ctx.Q (ctx.eU.symm (ctx.preTwoU r₂))) = 0 := by
  have hdiff :
      aeval (ctx.toFull a) (ctx.N (ctx.eU.symm (ctx.preTwoU r₂))) -
        HahnSeries.C (ctx.y₂ r₂) * aeval (ctx.toFull a) (ctx.Q (ctx.eU.symm (ctx.preTwoU r₂))) =
      ((eval a (ctx.P (Sum.inr r₂)) : NonnegHahn) : HahnSeries ℚ ℂ) := by
    rw [show ctx.N (ctx.eU.symm (ctx.preTwoU r₂)) = crossRatioNumPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₂ r₂ 0) (ctx.pt₂ r₂ 1) (ctx.pt₂ r₂ 2) (ctx.pt₂ r₂ 3) by
      rw [N, crossRatioNumMap_apply, ctx.eU.apply_symm_apply],
      show ctx.Q (ctx.eU.symm (ctx.preTwoU r₂)) = crossRatioDenPoly ctx.i₁ ctx.i₃ ctx.i₄
      (ctx.pt₂ r₂ 0) (ctx.pt₂ r₂ 1) (ctx.pt₂ r₂ 2) (ctx.pt₂ r₂ 3) by
      rw [Q, crossRatioDenMap_apply, ctx.eU.apply_symm_apply],
      ← ctx.coe_eval_aeval_subR, ← ctx.coe_eval_aeval_subR]
    simp only [P, map_sub, map_mul, eval_C]; push_cast; rfl
  rw [hdiff]; exact ⟨fun h0 ↦ by simp [h0], fun h0 ↦ Subtype.ext h0⟩

private lemma N_r_i₂ (ctx : SplitData I) : ctx.N ctx.r_i₂ = -X ctx.r_i₂ := by
  rw [N, crossRatioNumMap_apply, ctx.heU_i₂, ctx.heS_S₁.1, ctx.heS_S₁.2.1, ctx.heS_S₁.2.2.1,
    ctx.heS_S₁.2.2.2, crossRatioNumPoly_def, gaugeHomCoord_rest ctx.i₁ ctx.i₃ ctx.i₄ ctx.r_i₂,
    gaugeHomCoord_zero, gaugeHomCoord_one ctx.h13, gaugeHomCoord_two ctx.h14 ctx.h34,
    det2_def, det2_def]; simp
private lemma Q_r_i₂ (ctx : SplitData I) : ctx.Q ctx.r_i₂ = -1 := by
  rw [Q, crossRatioDenMap_apply, ctx.heU_i₂, ctx.heS_S₁.1, ctx.heS_S₁.2.1, ctx.heS_S₁.2.2.1,
    ctx.heS_S₁.2.2.2, crossRatioDenPoly_def, gaugeHomCoord_rest ctx.i₁ ctx.i₃ ctx.i₄ ctx.r_i₂,
    gaugeHomCoord_zero, gaugeHomCoord_one ctx.h13, gaugeHomCoord_two ctx.h14 ctx.h34,
    det2_def, det2_def]; simp

private lemma existsUnique_hensel (ctx : SplitData I) [LinearOrder ctx.R₁] [LinearOrder ctx.R₂]
    (u0 : ctx.R₁ → ℂ) (v0 : ctx.R₂ → ℂ)
    (hu : u0 ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁)
    (hv : v0 ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂)
    (hjac₁ : (TauCeti.jacobiMatrixAt ctx.cl₁ u0).det ≠ 0)
    (hjac₂ : (TauCeti.jacobiMatrixAt ctx.cl₂ v0).det ≠ 0) :
    ∃! a : ctx.Var → NonnegHahn, (∀ k : ctx.Var, eval a (ctx.P k) = 0) ∧
      (∀ i : ctx.Var, a i - Sum.elim (cInc ∘ u0) (cInc ∘ v0) i ∈ PosIdeal) := by
  let a₀ : ctx.Var → NonnegHahn := Sum.elim (cInc ∘ u0) (cInc ∘ v0)
  let a₀C : ctx.Var → ℂ := Sum.elim u0 v0
  have hc_a₀ : cHom ∘ a₀ = a₀C := by ext (r₁ | r₂) <;> simp [a₀, a₀C]
  have hcl₁_zero (r₁ : ctx.R₁) : eval u0 (ctx.cl₁ r₁) = 0 := by
    rw [eval_ratMapClearedPoly, ← (hu.2 r₁).2, div_mul_cancel₀ _ (hu.2 r₁).1, sub_self]
  have hcl₂_zero (r₂ : ctx.R₂) : eval v0 (ctx.cl₂ r₂) = 0 := by
    rw [eval_ratMapClearedPoly, ← (hv.2 r₂).2, div_mul_cancel₀ _ (hv.2 r₂).1, sub_self]
  have hf_mem : ∀ k : ctx.Var, eval a₀ (ctx.P k) ∈ PosIdeal := fun k ↦ by
    rw [HahnSeries.mem_posOrderIdeal_iff, ← HahnSeries.constantCoeffRingHom_apply,
      map_eval_eq_eval_map, hc_a₀]
    rcases k with r₁ | r₂
    · rw [ctx.P_map_inl, map_mul, eval_rename]
      change _ * eval u0 (ctx.cl₁ r₁) = 0; rw [hcl₁_zero r₁, mul_zero]
    · rw [ctx.P_map_inr, eval_rename]; exact hcl₂_zero r₂
  have hdet_unit : IsUnit (Ideal.Quotient.mk PosIdeal (TauCeti.jacobiMatrixAt ctx.P a₀).det) := by
    rw [HahnSeries.isUnit_quotientMk_posOrderIdeal_iff, RingHom.map_det]
    let c₁ : ctx.R₁ → ℂ := fun r₁ ↦ eval a₀C (ctx.factor₁ r₁)
    have hmat : cHom.mapMatrix (TauCeti.jacobiMatrixAt ctx.P a₀) =
        Matrix.fromBlocks (Matrix.diagonal c₁ * TauCeti.jacobiMatrixAt ctx.cl₁ u0) 0 0
          (TauCeti.jacobiMatrixAt ctx.cl₂ v0) := by
      ext (r₁ | r₂) (r₁' | r₂') <;>
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, TauCeti.jacobiMatrixAt_apply,
          map_eval_eq_eval_map, hc_a₀]
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_mul, TauCeti.jacobiMatrixAt_apply,
          ← pderiv_map, ctx.P_map_inl, pderiv_mul, pderiv_rename Sum.inl_injective, map_add,
          map_mul, map_mul, eval_rename, eval_rename]
        change _ * eval u0 (ctx.cl₁ r₁) + c₁ r₁ * eval u0 (pderiv r₁' (ctx.cl₁ r₁)) = _
        rw [hcl₁_zero r₁, mul_zero, zero_add]
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ← pderiv_map, ctx.P_map_inl, pderiv_mul,
          pderiv_rename_eq_zero_of_notMem_range Sum.inl (by rintro ⟨x, h⟩; exact Sum.inl_ne_inr h),
          mul_zero, add_zero, map_mul, eval_rename]
        change _ * eval u0 (ctx.cl₁ r₁) = 0; rw [hcl₁_zero r₁, mul_zero]
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ← pderiv_map, ctx.P_map_inr,
          pderiv_rename_eq_zero_of_notMem_range Sum.inr (by rintro ⟨x, h⟩; exact Sum.inr_ne_inl h),
          map_zero]
      · rw [Matrix.fromBlocks_apply₂₂, TauCeti.jacobiMatrixAt_apply, ← pderiv_map, ctx.P_map_inr,
          pderiv_rename Sum.inr_injective, eval_rename]; rfl
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_diagonal, isUnit_iff_ne_zero]
    have hv_punct := (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff v0).mp hv.1
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r₁ _ ↦
      ctx.eval_factor₁_ne_zero u0 (fun r₂ ↦ (hv_punct.2 r₂).1) r₁) hjac₁) hjac₂
  exact TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero PosIdeal hf_mem hdet_unit

private noncomputable def extractA (ctx : SplitData I) [LinearOrder (Rest I ctx.i₁ ctx.i₃ ctx.i₄)]
    (x : goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀) :
    ctx.Var → NonnegHahn
  | Sum.inl r₁ =>
    let hx := (mem_goldnerLiftedFiber_iff_orderTop ctx.h12 ctx.h23 ctx.h24).mp x.2
    ⟨HahnSeries.single (-1 : ℚ) (1 : ℂ) * x.1 (ctx.rIOfOne r₁),
      orderTop_single_neg_one_mul_nonneg
        ((hx.2.2.1 (ctx.rIOfOne r₁) (restOneVal r₁).2 (ctx.rIOfOne_ne_i₂ r₁)).1)⟩
  | Sum.inr r₂ =>
    let hx := (mem_goldnerLiftedFiber_iff ctx.h12 ctx.h23 ctx.h24).mp x.2
    ⟨x.1 (ctx.rIOfTwo r₂), (hx.2.2.2.2.1 (ctx.rIOfTwo r₂) (restTwoVal r₂).2).1⟩

private lemma toFull_extractA (ctx : SplitData I) [LinearOrder (Rest I ctx.i₁ ctx.i₃ ctx.i₄)]
    (x : goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀) :
    ctx.toFull (ctx.extractA x) = x.1 := by
  funext r; have hx := (mem_goldnerLiftedFiber_iff ctx.h12 ctx.h23 ctx.h24).mp x.2
  by_cases h2 : r.1 = ctx.i₂
  · rw [show r = ctx.r_i₂ from Subtype.ext h2, ctx.toFull_i₂, hx.2.1]
  · by_cases hA : r.1 ∈ ctx.A₁
    · let r₁ : ctx.R₁ := restOneOfMem ctx.hi₁ ctx.hi₂ hA r.2.1 h2
      have hr : ctx.rIOfOne r₁ = r := Subtype.ext rfl
      rw [← hr, ctx.toFull_one]; exact single_one_mul_single_neg_one_mul _
    · let r₂ : ctx.R₂ := restTwoOfNotMem ctx.hi₃ ctx.hi₄ hA r.2.2.1 r.2.2.2
      have hr : ctx.rIOfTwo r₂ = r := Subtype.ext rfl
      rw [← hr, ctx.toFull_two]; rfl

private lemma aeval_crossRatioDenMap_ne_zero_of_field {K J : Type*} [Field K]
    {j₁ j₃ j₄ : J} {W : Finset (Finset J)} (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄) (h34 : j₃ ≠ j₄)
    (eW : Rest J j₁ j₃ j₄ ≃ W) (eT : ∀ S : W, Fin 4 ≃ S.1)
    (x : PuncturedConfigSpace K (Rest J j₁ j₃ j₄)) (r : Rest J j₁ j₃ j₄) :
    aeval x.1 (crossRatioDenMap j₁ j₃ j₄ eW eT r) ≠ 0 := by
  classical
  rw [crossRatioDenMap_apply]
  exact aeval_crossRatioDenPoly_ne_zero h13 h14 h34 x
    (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) ((eT (eW r)).injective (Subtype.ext h)))
    (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) ((eT (eW r)).injective (Subtype.ext h)))

private lemma sub_cInc_mem_posIdeal_iff (z : NonnegHahn) (c : ℂ) :
    z - cInc c ∈ PosIdeal ↔ (z : HahnSeries ℚ ℂ).coeff 0 = c := by
  rw [HahnSeries.mem_posOrderIdeal_iff, ← HahnSeries.constantCoeffRingHom_apply, map_sub,
    HahnSeries.constantCoeffRingHom_nonnegC, sub_eq_zero]; rfl

private lemma aeval_hahn_field_eq {σ : Type*} (x : σ → HahnSeries ℚ ℂ) (p : MvPolynomial σ ℤ) :
    @aeval ℤ (HahnSeries ℚ ℂ) σ _ Field.toSemifield.toCommSemiring
      (Ring.toIntAlgebra (HahnSeries ℚ ℂ)) x p = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => rw [@aeval_C ℤ (HahnSeries ℚ ℂ) σ _ Field.toSemifield.toCommSemiring
      (Ring.toIntAlgebra _), aeval_C]; induction n using Int.induction_on <;> simp_all [map_add]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, @aeval_X ℤ (HahnSeries ℚ ℂ) σ _
      Field.toSemifield.toCommSemiring (Ring.toIntAlgebra _), aeval_X, hp]

private lemma extractA_eval_P (ctx : SplitData I) [LinearOrder (Rest I ctx.i₁ ctx.i₃ ctx.i₄)]
    (x : goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀) (k : ctx.Var) :
    eval (ctx.extractA x) (ctx.P k) = 0 := by
  have hx := (mem_goldnerLiftedFiber_iff ctx.h12 ctx.h23 ctx.h24).mp x.2
  have hne_i₂ {S : ctx.U} (hmem : S.1 ∈ ctx.U.erase ctx.S₁) : (ctx.eU.symm S).1 ≠ ctx.i₂ := by
    intro h2
    have hS_eq : S.1 = ctx.S₁ := congrArg (fun u : ctx.U ↦ u.1)
      ((ctx.eU.apply_symm_apply S).symm.trans
        ((congrArg ctx.eU (Subtype.ext h2 : ctx.eU.symm S = ctx.r_i₂)).trans ctx.heU_i₂))
    rw [hS_eq] at hmem; exact Finset.notMem_erase _ _ hmem
  rcases k with r₁ | r₂
  · rw [ctx.eval_P_inl_iff, ctx.toFull_extractA]
    have hfib := hx.1.2 (ctx.eU.symm (ctx.preOneU r₁))
    rw [goldnerTargetHahn_apply,
      ite_eq_right (hne_i₂ (Finset.mem_filter.mp (ctx.preOne r₁).2).1), ctx.eU.apply_symm_apply,
      ← ctx.hy₁ (ctx.preOne r₁) r₁ (ctx.preOne_img r₁), aeval_hahn_field_eq,
      aeval_hahn_field_eq] at hfib
    exact sub_eq_zero.mpr ((div_eq_iff hfib.1).mp hfib.2)
  · rw [ctx.eval_P_inr_iff, ctx.toFull_extractA]
    have hfib := hx.1.2 (ctx.eU.symm (ctx.preTwoU r₂))
    rw [goldnerTargetHahn_apply,
      ite_eq_right (hne_i₂ (Finset.mem_filter.mp (ctx.preTwo r₂).2).1), ctx.eU.apply_symm_apply,
      ← ctx.hy₂ (ctx.preTwo r₂) r₂ (ctx.preTwo_img r₂), aeval_hahn_field_eq,
      aeval_hahn_field_eq] at hfib
    exact sub_eq_zero.mpr ((div_eq_iff hfib.1).mp hfib.2)

private noncomputable def fwdFn (ctx : SplitData I) [LinearOrder (Rest I ctx.i₁ ctx.i₃ ctx.i₄)]
    [LinearOrder ctx.R₁] [LinearOrder ctx.R₂]
    (x : goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀) :
    (ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁) ×
    (ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂) :=
  let u0 : ctx.R₁ → ℂ := fun r₁ ↦ cHom (ctx.extractA x (Sum.inl r₁))
  let v0 : ctx.R₂ → ℂ := fun r₂ ↦ cHom (ctx.extractA x (Sum.inr r₂))
  have hu_punct : Function.Injective u0 ∧ ∀ r₁, u0 r₁ ≠ 0 ∧ u0 r₁ ≠ 1 := by
    have hx := (mem_goldnerLiftedFiber_iff_orderTop ctx.h12 ctx.h23 ctx.h24).mp x.2
    have hu_eq (r₁ : ctx.R₁) : u0 r₁ = (x.1 (ctx.rIOfOne r₁)).coeff 1 := by
      simp [u0, extractA, coeff_single_neg_one_mul]
    refine ⟨fun r₁ r₁' hEq ↦ by_contra fun hne ↦ hx.2.2.2.1 _ _
        (restOneVal r₁).2 (ctx.rIOfOne_ne_i₂ r₁) (restOneVal r₁').2 (ctx.rIOfOne_ne_i₂ r₁')
        (ctx.rIOfOne_inj.ne hne) (by rw [← hu_eq, ← hu_eq, hEq]),
      fun r₁ ↦ hu_eq r₁ ▸ (hx.2.2.1 _ (restOneVal r₁).2 (ctx.rIOfOne_ne_i₂ r₁)).2⟩
  have hv_punct : Function.Injective v0 ∧ ∀ r₂, v0 r₂ ≠ 0 ∧ v0 r₂ ≠ 1 := by
    have hx := (mem_goldnerLiftedFiber_iff ctx.h12 ctx.h23 ctx.h24).mp x.2
    refine ⟨fun r₂ r₂' hEq ↦ by_contra fun hne ↦ hx.2.2.2.2.2 _ _
        (restTwoVal r₂).2 (restTwoVal r₂').2 (ctx.rIOfTwo_inj.ne hne) hEq,
      fun r₂ ↦ (hx.2.2.2.2.1 _ (restTwoVal r₂).2).2⟩
  have hcomp_c : cHom ∘ ctx.extractA x = Sum.elim u0 v0 := by ext (r₁ | r₂) <;> rfl
  have hu_mem : u0 ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁ := by
    refine ⟨(PuncturedConfigSpace.aeval_discPoly_ne_zero_iff u0).mpr hu_punct, fun r₁ ↦ ?_⟩
    have hQ1_ne := aeval_crossRatioDenMap_ne_zero_of_field (K := ℂ)
      (fun h ↦ ctx.h12 (congrArg Subtype.val (Option.some.inj h)))
      (Option.some_ne_none _) (Option.some_ne_none _) ctx.eU₁ ctx.eS₁ ⟨u0, hu_punct⟩ r₁
    refine ⟨hQ1_ne, ?_⟩
    have h0 := congrArg cHom (ctx.extractA_eval_P x (Sum.inl r₁))
    rw [map_zero, map_eval_eq_eval_map, hcomp_c, ctx.P_map_inl, map_mul, eval_rename] at h0
    have hcl0 : eval u0 (ctx.cl₁ r₁) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ctx.eval_factor₁_ne_zero u0 (fun r₂ ↦ (hv_punct.2 r₂).1) r₁)
    rw [eval_ratMapClearedPoly, sub_eq_zero] at hcl0
    exact (div_eq_iff hQ1_ne).mpr (by rw [hcl0, mul_comm])
  have hv_mem : v0 ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂ := by
    refine ⟨(PuncturedConfigSpace.aeval_discPoly_ne_zero_iff v0).mpr hv_punct, fun r₂ ↦ ?_⟩
    have hQ2_ne := aeval_crossRatioDenMap_ne_zero_of_field (K := ℂ)
      (Option.some_ne_none _).symm (Option.some_ne_none _).symm
      (fun h ↦ ctx.h34 (congrArg Subtype.val (Option.some.inj h))) ctx.eU₂ ctx.eS₂
      ⟨v0, hv_punct⟩ r₂
    refine ⟨hQ2_ne, ?_⟩
    have h0 := congrArg cHom (ctx.extractA_eval_P x (Sum.inr r₂))
    rw [map_zero, map_eval_eq_eval_map, hcomp_c, ctx.P_map_inr, eval_rename] at h0
    change eval v0 (ctx.cl₂ r₂) = 0 at h0
    rw [eval_ratMapClearedPoly, sub_eq_zero] at h0
    exact (div_eq_iff hQ2_ne).mpr (by rw [h0, mul_comm])
  (⟨u0, hu_mem⟩, ⟨v0, hv_mem⟩)

private lemma toFull_punctured (ctx : SplitData I) {u0 : ctx.R₁ → ℂ} {v0 : ctx.R₂ → ℂ}
    (hu_punct : Function.Injective u0 ∧ ∀ r₁, u0 r₁ ≠ 0 ∧ u0 r₁ ≠ 1)
    (hv_punct : Function.Injective v0 ∧ ∀ r₂, v0 r₂ ≠ 0 ∧ v0 r₂ ≠ 1)
    {a : ctx.Var → NonnegHahn}
    (ha_c₁ : ∀ r₁ : ctx.R₁, ((a (Sum.inl r₁) : NonnegHahn) : HahnSeries ℚ ℂ).coeff 0 = u0 r₁)
    (ha_c₂ : ∀ r₂ : ctx.R₂, ((a (Sum.inr r₂) : NonnegHahn) : HahnSeries ℚ ℂ).coeff 0 = v0 r₂) :
    Function.Injective (ctx.toFull a) ∧
      ∀ r : Rest I ctx.i₁ ctx.i₃ ctx.i₄, ctx.toFull a r ≠ 0 ∧ ctx.toFull a r ≠ 1 := by
  let x := ctx.toFull a
  have hc0_A₁ (r : Rest I ctx.i₁ ctx.i₃ ctx.i₄) (hrA : r.1 ∈ ctx.A₁) : (x r).coeff 0 = 0 := by
    by_cases h2 : r.1 = ctx.i₂
    · simp [x, toFull, h2, tHahn, HahnSeries.coeff_single_of_ne (by norm_num : (0 : ℚ) ≠ 1)]
    · simp only [x, toFull, h2, hrA, ↓reduceDIte, coeff_single_one_mul, zero_sub]
      exact HahnSeries.zero_le_orderTop_iff_coeff_eq_zero.mp
        (a (Sum.inl (restOneOfMem ctx.hi₁ ctx.hi₂ hrA r.2.1 h2))).2 (-1) (by norm_num)
  have hc1_A₁ (r : Rest I ctx.i₁ ctx.i₃ ctx.i₄) (hrA : r.1 ∈ ctx.A₁) (h2 : r.1 ≠ ctx.i₂) :
      (x r).coeff 1 = u0 (restOneOfMem ctx.hi₁ ctx.hi₂ hrA r.2.1 h2) := by
    simp only [x, toFull, h2, hrA, ↓reduceDIte, coeff_single_one_mul, sub_self, ha_c₁]
  have hc0_A₂ (r : Rest I ctx.i₁ ctx.i₃ ctx.i₄) (hrA : r.1 ∉ ctx.A₁) :
      (x r).coeff 0 = v0 (restTwoOfNotMem ctx.hi₃ ctx.hi₄ hrA r.2.2.1 r.2.2.2) := by
    have h2 : r.1 ≠ ctx.i₂ := fun h ↦ hrA (h ▸ ctx.hi₂)
    simp only [x, toFull, h2, hrA, ↓reduceDIte, ha_c₂]
  refine ⟨fun r r' hEq ↦ ?_, fun r ↦ ?_⟩
  · by_cases hrA : r.1 ∈ ctx.A₁ <;> by_cases hr'A : r'.1 ∈ ctx.A₁
    · by_cases h2 : r.1 = ctx.i₂ <;> by_cases h2' : r'.1 = ctx.i₂
      · exact Subtype.ext (h2.trans h2'.symm)
      · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 1) hEq
        have hl : (x r).coeff 1 = 1 := by simp [x, toFull, h2, tHahn]
        rw [hl, hc1_A₁ r' hr'A h2'] at hc; exact ((hu_punct.2 _).2 hc.symm).elim
      · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 1) hEq
        have hr' : (x r').coeff 1 = 1 := by simp [x, toFull, h2', tHahn]
        rw [hr', hc1_A₁ r hrA h2] at hc; exact ((hu_punct.2 _).2 hc).elim
      · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 1) hEq
        rw [hc1_A₁ r hrA h2, hc1_A₁ r' hr'A h2'] at hc
        exact Subtype.ext (eq_of_restOneOfMem_eq (hu_punct.1 hc))
    · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 0) hEq
      rw [hc0_A₁ r hrA, hc0_A₂ r' hr'A] at hc; exact ((hv_punct.2 _).1 hc.symm).elim
    · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 0) hEq
      rw [hc0_A₂ r hrA, hc0_A₁ r' hr'A] at hc; exact ((hv_punct.2 _).1 hc).elim
    · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 0) hEq
      rw [hc0_A₂ r hrA, hc0_A₂ r' hr'A] at hc
      exact Subtype.ext (eq_of_restTwoOfNotMem_eq (hv_punct.1 hc))
  · by_cases hrA : r.1 ∈ ctx.A₁
    · refine ⟨?_, fun h1 ↦ by
        have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 0) h1
        rw [hc0_A₁ r hrA] at hc; simp at hc⟩
      by_cases h2 : r.1 = ctx.i₂
      · intro h0; have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 1) h0
        simp [toFull, h2, tHahn] at hc
      · intro h0; have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 1) h0
        rw [hc1_A₁ r hrA h2, HahnSeries.coeff_zero] at hc; exact (hu_punct.2 _).1 hc
    · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 0) h0
        rw [hc0_A₂ r hrA, HahnSeries.coeff_zero] at hc; exact (hv_punct.2 _).1 hc
      · have hc := congrArg (fun z : HahnSeries ℚ ℂ ↦ z.coeff 0) h1
        rw [hc0_A₂ r hrA] at hc; exact (hv_punct.2 _).2 (by simpa using hc)

private lemma toFull_mem_liftedFiber (ctx : SplitData I) [LinearOrder (Rest I ctx.i₁ ctx.i₃ ctx.i₄)]
    [LinearOrder ctx.R₁] [LinearOrder ctx.R₂] {u0 : ctx.R₁ → ℂ} {v0 : ctx.R₂ → ℂ}
    (hu : u0 ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁)
    (hv : v0 ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂)
    {a : ctx.Var → NonnegHahn}
    (ha_eval : ∀ k : ctx.Var, eval a (ctx.P k) = 0)
    (ha_mod : ∀ i : ctx.Var, a i - Sum.elim (cInc ∘ u0) (cInc ∘ v0) i ∈ PosIdeal) :
    ctx.toFull a ∈ goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀ := by
  have ha_c₁ (r₁ : ctx.R₁) : ((a (Sum.inl r₁) : NonnegHahn) : HahnSeries ℚ ℂ).coeff 0 = u0 r₁ :=
    (sub_cInc_mem_posIdeal_iff _ _).mp (ha_mod (Sum.inl r₁))
  have ha_c₂ (r₂ : ctx.R₂) : ((a (Sum.inr r₂) : NonnegHahn) : HahnSeries ℚ ℂ).coeff 0 = v0 r₂ :=
    (sub_cInc_mem_posIdeal_iff _ _).mp (ha_mod (Sum.inr r₂))
  have hu_punct := (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff u0).mp hu.1
  have hv_punct := (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff v0).mp hv.1
  have hx_punct := ctx.toFull_punctured hu_punct hv_punct ha_c₁ ha_c₂
  have hsplit_union := split_filter_disjoint_and_union ctx.hU_four ctx.hno2
  rw [mem_goldnerLiftedFiber_iff]
  refine ⟨⟨(PuncturedConfigSpace.aeval_discPoly_ne_zero_iff (ctx.toFull a)).mpr hx_punct,
      fun r ↦ ?_⟩, ctx.toFull_i₂ a, ?_, ?_, ?_, ?_⟩
  · have hQr_ne := aeval_crossRatioDenMap_ne_zero_of_field (K := HahnSeries ℚ ℂ)
      ctx.h13 ctx.h14 ctx.h34 ctx.eU ctx.eS ⟨ctx.toFull a, hx_punct⟩ r
    refine ⟨hQr_ne, ?_⟩
    rw [aeval_hahn_field_eq, aeval_hahn_field_eq]
    rw [aeval_hahn_field_eq] at hQr_ne
    by_cases h2 : r.1 = ctx.i₂
    · rw [show r = ctx.r_i₂ from Subtype.ext h2, goldnerTargetHahn_apply, ite_eq_left rfl]
      change aeval (ctx.toFull a) (ctx.N ctx.r_i₂) / aeval (ctx.toFull a) (ctx.Q ctx.r_i₂) = _
      rw [ctx.N_r_i₂, ctx.Q_r_i₂]; simp [ctx.toFull_i₂]
    · have hS_erase : (ctx.eU r).1 ∈ ctx.U.erase ctx.S₁ :=
        Finset.mem_erase.mpr ⟨fun hEq ↦ h2 (congrArg Subtype.val
          (ctx.eU.injective (Subtype.ext (hEq.trans (congrArg Subtype.val ctx.heU_i₂).symm)) :
            r = ctx.r_i₂)), (ctx.eU r).2⟩
      rw [← hsplit_union.2, Finset.mem_union] at hS_erase
      rcases hS_erase with hF1 | hF2
      · let r₁ : ctx.R₁ := ctx.eU₁.symm (ctx.eF₁ ⟨(ctx.eU r).1, hF1⟩)
        have hpre_eq : ctx.preOneU r₁ = ctx.eU r := Subtype.ext <| by
          change (ctx.eF₁.symm (ctx.eU₁ (ctx.eU₁.symm (ctx.eF₁ ⟨(ctx.eU r).1, hF1⟩)))).1 = _
          rw [ctx.eU₁.apply_symm_apply, ctx.eF₁.symm_apply_apply]
        have hcl0 := (ctx.eval_P_inl_iff a r₁).mp (ha_eval (Sum.inl r₁))
        rw [show ctx.eU.symm (ctx.preOneU r₁) = r by rw [hpre_eq, ctx.eU.symm_apply_apply],
          sub_eq_zero] at hcl0
        rw [goldnerTargetHahn_apply, ite_eq_right h2, ← hpre_eq,
          ← ctx.hy₁ (ctx.preOne r₁) r₁ (ctx.preOne_img r₁), div_eq_iff hQr_ne]
        exact hcl0
      · let r₂ : ctx.R₂ := ctx.eU₂.symm (ctx.eF₂ ⟨(ctx.eU r).1, hF2⟩)
        have hpre_eq : ctx.preTwoU r₂ = ctx.eU r := Subtype.ext <| by
          change (ctx.eF₂.symm (ctx.eU₂ (ctx.eU₂.symm (ctx.eF₂ ⟨(ctx.eU r).1, hF2⟩)))).1 = _
          rw [ctx.eU₂.apply_symm_apply, ctx.eF₂.symm_apply_apply]
        have hcl0 := (ctx.eval_P_inr_iff a r₂).mp (ha_eval (Sum.inr r₂))
        rw [show ctx.eU.symm (ctx.preTwoU r₂) = r by rw [hpre_eq, ctx.eU.symm_apply_apply],
          sub_eq_zero] at hcl0
        rw [goldnerTargetHahn_apply, ite_eq_right h2, ← hpre_eq,
          ← ctx.hy₂ (ctx.preTwo r₂) r₂ (ctx.preTwo_img r₂), div_eq_iff hQr_ne]
        exact hcl0
  · intro r hrA h2
    exact ⟨a (Sum.inl (restOneOfMem ctx.hi₁ ctx.hi₂ hrA r.2.1 h2)),
      by simp [toFull, h2, hrA], ha_c₁ _ ▸ (hu_punct.2 _).1, ha_c₁ _ ▸ (hu_punct.2 _).2⟩
  · intro r r' hrA h2 hr'A h2' hne
    simp only [toFull, h2, hrA, h2', hr'A, ↓reduceDIte, coeff_single_one_mul, sub_self, ha_c₁]
    exact hu_punct.1.ne fun hEq ↦ hne (Subtype.ext (eq_of_restOneOfMem_eq hEq))
  · intro r hrA₂
    have hrA : r.1 ∉ ctx.A₁ := Finset.mem_compl.mp hrA₂
    have h2 : r.1 ≠ ctx.i₂ := fun h ↦ hrA (h ▸ ctx.hi₂)
    simp only [toFull, h2, hrA, ↓reduceDIte, ha_c₂]
    exact ⟨(a _).2, (hv_punct.2 _).1, (hv_punct.2 _).2⟩
  · intro r r' hrA₂ hr'A₂ hne
    have hrA : r.1 ∉ ctx.A₁ := Finset.mem_compl.mp hrA₂
    have hr'A : r'.1 ∉ ctx.A₁ := Finset.mem_compl.mp hr'A₂
    have h2 : r.1 ≠ ctx.i₂ := fun h ↦ hrA (h ▸ ctx.hi₂)
    have h2' : r'.1 ≠ ctx.i₂ := fun h ↦ hr'A (h ▸ ctx.hi₂)
    simp only [toFull, h2, hrA, h2', hr'A, ↓reduceDIte, ha_c₂]
    exact hv_punct.1.ne fun hEq ↦ hne (Subtype.ext (eq_of_restTwoOfNotMem_eq hEq))

private theorem hensel_bijection (ctx : SplitData I) [LinearOrder (Rest I ctx.i₁ ctx.i₃ ctx.i₄)]
    [LinearOrder ctx.R₁] [LinearOrder ctx.R₂]
    (hjac₁ : ∀ u ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁,
      (TauCeti.jacobiMatrixAt ctx.cl₁ u).det ≠ 0)
    (hjac₂ : ∀ v ∈ ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂,
      (TauCeti.jacobiMatrixAt ctx.cl₂ v).det ≠ 0) :
    Nonempty ((goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀) ≃
      (ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁) ×
      (ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂)) := by
  let invFn (uv : (ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₁) ctx.N₁ ctx.Q₁ ctx.y₁) ×
      (ratMapFiber ℂ (PuncturedConfigSpace.discPoly ctx.R₂) ctx.N₂ ctx.Q₂ ctx.y₂)) :
      goldnerLiftedFiber ctx.h12 ctx.h23 ctx.h24 ctx.A₁ ctx.eU ctx.eS ctx.y₀ :=
    let hEx := ctx.existsUnique_hensel uv.1.1 uv.2.1 uv.1.2 uv.2.2
      (hjac₁ uv.1.1 uv.1.2) (hjac₂ uv.2.1 uv.2.2)
    ⟨ctx.toFull hEx.choose,
      ctx.toFull_mem_liftedFiber uv.1.2 uv.2.2 hEx.choose_spec.1.1 hEx.choose_spec.1.2⟩
  refine ⟨⟨ctx.fwdFn, invFn, fun x ↦ ?_, fun uv ↦ ?_⟩⟩
  · apply Subtype.ext
    let uv := ctx.fwdFn x
    let hEx := ctx.existsUnique_hensel uv.1.1 uv.2.1 uv.1.2 uv.2.2
      (hjac₁ uv.1.1 uv.1.2) (hjac₂ uv.2.1 uv.2.2)
    have ha_eq : ctx.extractA x = hEx.choose := hEx.choose_spec.2 (ctx.extractA x)
      ⟨ctx.extractA_eval_P x, fun k ↦ by
        rcases k with r₁ | r₂ <;> exact (sub_cInc_mem_posIdeal_iff _ _).mpr rfl⟩
    change ctx.toFull hEx.choose = x.1; rw [← ha_eq, ctx.toFull_extractA]
  · let hEx := ctx.existsUnique_hensel uv.1.1 uv.2.1 uv.1.2 uv.2.2
      (hjac₁ uv.1.1 uv.1.2) (hjac₂ uv.2.1 uv.2.2)
    let a := hEx.choose
    apply Prod.ext <;> apply Subtype.ext <;> funext r
    · change cHom (ctx.extractA (invFn uv) (Sum.inl r)) = uv.1.1 r
      rw [show ctx.extractA (invFn uv) (Sum.inl r) = a (Sum.inl r) from Subtype.ext <| by
        change HahnSeries.single (-1 : ℚ) (1 : ℂ) * ctx.toFull a (ctx.rIOfOne r) = _
        rw [ctx.toFull_one, single_neg_one_mul_single_one_mul]]
      exact (sub_cInc_mem_posIdeal_iff _ _).mp (hEx.choose_spec.1.2 (Sum.inl r))
    · change cHom (ctx.extractA (invFn uv) (Sum.inr r)) = uv.2.1 r
      rw [show ctx.extractA (invFn uv) (Sum.inr r) = a (Sum.inr r) from Subtype.ext <| by
        change ctx.toFull a (ctx.rIOfTwo r) = _; rw [ctx.toFull_two]]
      exact (sub_cInc_mem_posIdeal_iff _ _).mp (hEx.choose_spec.1.2 (Sum.inr r))

end SplitData

end SplitHenselInternal

/-- **Rescaled multivariable Hensel-lifting bijection**: under the boundary-split hypotheses and
Jacobian nondegeneracy on both complex component fibers, there is a bijection between the
Hahn-series lifting locus `goldnerLiftedFiber` and the product of the two complex component
fibers `Fiber₁ × Fiber₂`. -/
theorem goldner_split_hensel_bijection {I : Type*} [Fintype I] [DecidableEq I] {i₁ i₂ i₃ i₄ : I}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4) (hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    {A₁ : Finset I} (hi₁ : i₁ ∈ A₁) (hi₂ : i₂ ∈ A₁) (hi₃ : i₃ ∉ A₁) (hi₄ : i₄ ∉ A₁)
    (hno2 : ∀ S ∈ U.erase {i₁, i₂, i₃, i₄}, (S ∩ A₁).card ≠ 2)
    (hU₁_card : (splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁).card = A₁.card - 2)
    (hU₂_card : (splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁).card = A₁ᶜ.card - 2)
    (eU : Rest I i₁ i₃ i₄ ≃ U) (eS : ∀ S : U, Fin 4 ≃ S.1)
    (heU_i₂ : eU ⟨i₂, h12.symm, h23, h24⟩ = ⟨{i₁, i₂, i₃, i₄}, hS₁⟩)
    (heS_S₁ : (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 0).1 = i₁ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 1).1 = i₃ ∧
      (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 2).1 = i₄ ∧ (eS ⟨{i₁, i₂, i₃, i₄}, hS₁⟩ 3).1 = i₂)
    (eU₁ : Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none ≃
      splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁)
    (eU₂ : Rest (Option (A₁ᶜ : Finset I)) none
        (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) ≃
      splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁)
    (eS₁ : ∀ s : splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁, Fin 4 ≃ s.1)
    (eS₂ : ∀ s : splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁, Fin 4 ≃ s.1)
    (heS₁ : ∀ (S : splitFilterOne U {i₁, i₂, i₃, i₄} A₁)
      (s₁ : splitSubsetsOne U {i₁, i₂, i₃, i₄} A₁), S.1.image (mapToOne A₁) = s₁.1 →
      ∀ k : Fin 4, (eS₁ s₁ k).1 =
        mapToOne A₁ (eS ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩ k).1)
    (heS₂ : ∀ (S : splitFilterTwo U {i₁, i₂, i₃, i₄} A₁)
      (s₂ : splitSubsetsTwo U {i₁, i₂, i₃, i₄} A₁), S.1.image (mapToTwo A₁) = s₂.1 →
      ∀ k : Fin 4, (eS₂ s₂ k).1 =
        mapToTwo A₁ (eS ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩ k).1)
    [LinearOrder (Rest I i₁ i₃ i₄)]
    [LinearOrder (Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none)]
    [LinearOrder (Rest (Option (A₁ᶜ : Finset I)) none
      (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩))]
    (y₀ : U → ℂ)
    (y₁ : Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none → ℂ)
    (y₂ : Rest (Option (A₁ᶜ : Finset I)) none
      (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) → ℂ)
    (hy₁ : ∀ (S : splitFilterOne U {i₁, i₂, i₃, i₄} A₁)
      (r₁ : Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none),
      S.1.image (mapToOne A₁) = (eU₁ r₁).1 →
        y₁ r₁ = y₀ ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩)
    (hy₂ : ∀ (S : splitFilterTwo U {i₁, i₂, i₃, i₄} A₁)
      (r₂ : Rest (Option (A₁ᶜ : Finset I)) none
        (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)),
      S.1.image (mapToTwo A₁) = (eU₂ r₂).1 →
        y₂ r₂ = y₀ ⟨S.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp S.2).1⟩)
    (hjac₁ : ∀ u ∈ ratMapFiber ℂ
        (PuncturedConfigSpace.discPoly (Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none))
        (crossRatioNumMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none eU₁ eS₁)
        (crossRatioDenMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none eU₁ eS₁) y₁,
      (TauCeti.jacobiMatrixAt (ratMapClearedPoly
        (crossRatioNumMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none eU₁ eS₁)
        (crossRatioDenMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none eU₁ eS₁) y₁) u).det ≠ 0)
    (hjac₂ : ∀ v ∈ ratMapFiber ℂ
        (PuncturedConfigSpace.discPoly (Rest (Option (A₁ᶜ : Finset I)) none
          (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)))
        (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) eU₂ eS₂)
        (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) eU₂ eS₂) y₂,
      (TauCeti.jacobiMatrixAt (ratMapClearedPoly
        (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) eU₂ eS₂)
        (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) eU₂ eS₂) y₂) v).det ≠ 0) :
    Nonempty ((goldnerLiftedFiber h12 h23 h24 A₁ eU eS y₀) ≃
      (ratMapFiber ℂ
        (PuncturedConfigSpace.discPoly (Rest (Option A₁) (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none))
        (crossRatioNumMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none eU₁ eS₁)
        (crossRatioDenMap (some ⟨i₁, hi₁⟩) (some ⟨i₂, hi₂⟩) none eU₁ eS₁) y₁) ×
      (ratMapFiber ℂ
        (PuncturedConfigSpace.discPoly (Rest (Option (A₁ᶜ : Finset I)) none
          (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩) (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩)))
        (crossRatioNumMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) eU₂ eS₂)
        (crossRatioDenMap none (some ⟨i₃, Finset.mem_compl.mpr hi₃⟩)
          (some ⟨i₄, Finset.mem_compl.mpr hi₄⟩) eU₂ eS₂) y₂)) :=
  ({ i₁, i₂, i₃, i₄, h12, h13, h14, h23, h24, h34, U, hU_card, hU_four, hS₁, A₁, hi₁, hi₂,
     hi₃, hi₄, hno2, hU₁_card, hU₂_card, eU, eS, heU_i₂, heS_S₁, eU₁, eU₂, eS₁, eS₂,
     heS₁, heS₂, y₀, y₁, y₂, hy₁, hy₂ } : SplitData I).hensel_bijection hjac₁ hjac₂

end RescaledHensel

end Papers.arxiv_2310_07377
