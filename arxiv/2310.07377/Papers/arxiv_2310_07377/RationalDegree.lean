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

public import Papers.arxiv_2310_07377.RationalDegreeBase

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Generic Zariski-Open Fiber Counting and Degree Properties of Rational Maps

This module builds on `Papers.arxiv_2310_07377.RationalDegreeBase` to establish:
1. Main Theorem A (`exists_zariskiOpen_ratMapFiber_ncard_eq` and
   `exists_zariskiOpen_ratMapFiber_ncard_eq_cleared`): for any integer-polynomial rational map
   `F = (N_j / Q_j)_{j ∈ ι}` on `{D ≠ 0}` with `D ≠ 0` and all `Q_j ≠ 0` over `ℚ`, there exists
   a single nonzero rational polynomial `W : MvPolynomial ι ℚ` such that over EVERY algebraically
   closed characteristic-zero field `K` and EVERY `y : ι → K` with `aeval y W ≠ 0`, the fiber
   `ratMapFiber K D N Q y` is finite of cardinality `ratMapDegree N Q` and has nonvanishing
   Jacobian determinant at every point.
2. Uniqueness from a Zariski-open fiber count (`ratMapDegree_eq_of_exists_zariskiOpen`).
3. Fiber-equivalence invariance on a Zariski-open subset
   (`ratMapDegree_eq_of_fiber_equiv_on_open`), reindexing invariance (`ratMapDegree_reindex`),
   disjoint-sum product rule (`ratMapDegree_sum`), and positive/negative witnesses on `Fin 2`.

## Main declarations

* `Papers.arxiv_2310_07377.exists_zariskiOpen_ratMapFiber_ncard_eq`,
  `Papers.arxiv_2310_07377.exists_zariskiOpen_ratMapFiber_ncard_eq_cleared`: generic
  Zariski-open fiber cardinality and Jacobian nondegeneracy over arbitrary algebraically closed
  characteristic-zero fields `K`.
* `Papers.arxiv_2310_07377.ratMapDegree_eq_of_exists_zariskiOpen`,
  `Papers.arxiv_2310_07377.ratMapDegree_reindex`,
  `Papers.arxiv_2310_07377.ratMapDegree_eq_of_fiber_equiv_on_open`,
  `Papers.arxiv_2310_07377.ratMapDegree_sum`: uniqueness, reindexing,
  open-fiber-equivalence invariance, and disjoint-sum multiplicativity.
* `Papers.arxiv_2310_07377.ratMapDegree_identity_fin_two`,
  `Papers.arxiv_2310_07377.ratMapDegree_zero_fin_two`: positive and negative witnesses on `Fin 2`.

## Source correspondence

Foundational algebraic-geometry engine supporting generic fiber cardinality, base-field
invariance, Lemma 2.1, and Jacobian nondegeneracy for Hensel lifting in
`CrossRatioEmbeddings_v2.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

open MvPolynomial
open scoped Cardinal Polynomial

/-! ### Main Theorem A: generic Zariski-open fiber counting and Jacobian nondegeneracy -/

section GenericFiberCounting

variable {ι : Type*}

private lemma aeval_map_intCast_rat {K : Type*} [Field K] [CharZero K] (x : ι → K)
    (p : MvPolynomial ι ℤ) :
    MvPolynomial.aeval x (p.map (Int.castRingHom ℚ)) = MvPolynomial.aeval x p := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]

private noncomputable def clearRatPoly [Fintype ι] (N Q : ι → MvPolynomial ι ℤ) (degM : ℕ)
    (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ s ∈ p.support, MvPolynomial.C (p.coeff s) *
    ∏ j : ι, ((N j).map (Int.castRingHom ℚ)) ^ (s j) *
      ((Q j).map (Int.castRingHom ℚ)) ^ (degM - s j)

private lemma coord_le_of_mem_support {p : MvPolynomial ι ℚ} {s : ι →₀ ℕ} {degM : ℕ}
    (hs : s ∈ p.support) (hp : p.totalDegree ≤ degM) (j : ι) : s j ≤ degM := by
  have h1 : s j ≤ s.sum fun _ e ↦ e := by
    by_cases h0 : s j = 0
    · simp [h0]
    · exact Finset.single_le_sum (f := fun k ↦ s k) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)
  exact h1.trans ((MvPolynomial.le_totalDegree hs).trans hp)

private lemma clearRatPoly_frac [Fintype ι] (N Q : ι → MvPolynomial ι ℤ)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0) (degM : ℕ) {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ degM) :
    algebraMap (MvPolynomial ι ℚ) (FracRat ι)
        (∏ j : ι, ((Q j).map (Int.castRingHom ℚ)) ^ degM) *
      @MvPolynomial.aeval ℚ (FracRat ι) ι _ _ OreLocalization.instAlgebra (ratMapFrac N Q) p =
    algebraMap (MvPolynomial ι ℚ) (FracRat ι) (clearRatPoly N Q degM p) := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]; simp only [clearRatPoly, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    map_prod, map_prod, map_prod]
  have h : (algebraMap (MvPolynomial ι ℚ) (FracRat ι)).comp
      (algebraMap ℚ (MvPolynomial ι ℚ)) = algebraMap ℚ (FracRat ι) := Subsingleton.elim _ _
  rw [← RingHom.congr_fun h (p.coeff s), RingHom.comp_apply,
    show algebraMap ℚ (MvPolynomial ι ℚ) (p.coeff s) = MvPolynomial.C (p.coeff s) from rfl,
    mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_pow, map_mul, MvPolynomial.aeval_X, ratMapFrac_def, div_pow]
  have hQj : algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ)) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr (hQ0 j)
  have hpow : (algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ))) ^ degM =
      (algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ))) ^ (s j) *
        (algebraMap (MvPolynomial ι ℚ) (FracRat ι)
          ((Q j).map (Int.castRingHom ℚ))) ^ (degM - s j) := by
    rw [← pow_add, Nat.add_sub_of_le (coord_le_of_mem_support hs hp j)]
  rw [hpow]; field_simp [hQj]

private lemma clearRatPoly_fiber [Fintype ι] {K : Type*} [Field K] [CharZero K]
    {D : MvPolynomial ι ℤ} {N Q : ι → MvPolynomial ι ℤ} {x y : ι → K}
    (hx : x ∈ ratMapFiber K D N Q y) (degM : ℕ) {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ degM) :
    MvPolynomial.aeval x (∏ j : ι, ((Q j).map (Int.castRingHom ℚ)) ^ degM) *
      MvPolynomial.aeval y p =
    MvPolynomial.aeval x (clearRatPoly N Q degM p) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]; simp only [clearRatPoly, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_mul, MvPolynomial.aeval_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    map_prod, map_prod, map_prod, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_pow, map_mul, aeval_X, aeval_map_intCast_rat, ← (hx.2 j).2, div_pow]
  have hQj : MvPolynomial.aeval x (Q j) ≠ 0 := (hx.2 j).1
  have hpow : (MvPolynomial.aeval x (Q j)) ^ degM =
      (MvPolynomial.aeval x (Q j)) ^ (s j) * (MvPolynomial.aeval x (Q j)) ^ (degM - s j) := by
    rw [← pow_add, Nat.add_sub_of_le (coord_le_of_mem_support hs hp j)]
  rw [hpow]; field_simp [hQj]

private lemma locAwayLift_injective {R : Type*} [CommRing R] {W : R} (hW : W ≠ 0)
    {L : Type*} [Field L] {g : R →+* L} (hg : Function.Injective g) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away W) (P := L) W
      (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW (hg (h0.trans (map_zero g).symm)))) (g := g)) := by
  set φ := IsLocalization.Away.lift (S := Localization.Away W) (P := L) W
    (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW (hg (h0.trans (map_zero g).symm)))) (g := g)
  intro x y hxy
  obtain ⟨⟨rx, sx⟩, hx_eq⟩ := IsLocalization.mk'_surjective (Submonoid.powers W) x
  obtain ⟨⟨ry, sy⟩, hy_eq⟩ := IsLocalization.mk'_surjective (Submonoid.powers W) y
  subst hx_eq; subst hy_eq; dsimp only at hxy ⊢
  have hx := congrArg φ (IsLocalization.mk'_spec' (Localization.Away W) rx sx)
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hx
  have hy := congrArg φ (IsLocalization.mk'_spec' (Localization.Away W) ry sy)
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hy
  have heq_L : g (sx.1 * ry) = g (sy.1 * rx) := by
    rw [map_mul, map_mul, ← hx, ← hy, hxy]; ring
  exact IsLocalization.mk'_eq_of_eq (hg heq_L)

private lemma exists_poly_in_locAway_of_forall {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    {g : R →+* L} (hg : Function.Injective g) (p : Polynomial L)
    (hcoeff_div : ∀ m : ℕ, ∃ a b : R, b ≠ 0 ∧ p.coeff m = g a / g b) :
    ∃ W : R, W ≠ 0 ∧
      ∀ (W' : R) (hW' : W' ≠ 0), W ∣ W' →
        ∃ pLoc : Polynomial (Localization.Away W'),
          pLoc.map (IsLocalization.Away.lift (S := Localization.Away W') (P := L) W'
            (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW' (hg (h0.trans (map_zero g).symm)))) (g := g)) =
            p ∧ pLoc.natDegree = p.natDegree := by
  classical
  choose a b hb hcab using hcoeff_div
  let S := Finset.range (p.natDegree + 1)
  let W : R := ∏ m ∈ S, b m
  refine ⟨W, Finset.prod_ne_zero_iff.mpr fun m _ ↦ hb m, fun W' hW' hdiv ↦ ?_⟩
  set φ := IsLocalization.Away.lift (S := Localization.Away W') (P := L) W'
    (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW' (hg (h0.trans (map_zero g).symm)))) (g := g)
  have hcoeff : ∀ m ∈ S, ∃ z : Localization.Away W', φ z = p.coeff m := fun m hm ↦ by
    obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem b hm).trans hdiv
    let sW : Submonoid.powers W' := ⟨W', ⟨1, pow_one W'⟩⟩
    let z : Localization.Away W' := IsLocalization.mk' (Localization.Away W') (a m * c) sW
    refine ⟨z, ?_⟩
    have hz := congrArg φ (IsLocalization.mk'_spec' (Localization.Away W') (a m * c) sW)
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hz
    have hbne : g (b m) ≠ 0 := fun h0 ↦ hb m (hg (h0.trans (map_zero g).symm))
    have hcne : g c ≠ 0 := fun h0 ↦ by
      rw [hg (h0.trans (map_zero g).symm), mul_zero] at hc; exact hW' hc
    rw [hcab m, eq_div_iff hbne]; apply mul_right_cancel₀ hcne
    have hz' : φ z * g W' = g (a m) * g c := by
      rw [mul_comm (φ z) (g W')]; exact hz.trans (map_mul g (a m) c)
    rw [mul_assoc, ← map_mul, ← hc, hz']
  let c : ℕ → Localization.Away W' := fun m ↦ if hm : m ∈ S then (hcoeff m hm).choose else 0
  let pLoc : Polynomial (Localization.Away W') := ∑ m ∈ S, Polynomial.C (c m) * Polynomial.X ^ m
  have hpLoc_map : pLoc.map φ = p := by
    ext m; rw [Polynomial.coeff_map]
    have hsum_coeff := map_sum (Polynomial.lcoeff (Localization.Away W') m)
      (fun k ↦ Polynomial.C (c k) * Polynomial.X ^ k) S
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hsum_coeff
    rw [show pLoc.coeff m = ∑ k ∈ S, if m = k then c k else 0 from hsum_coeff]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Ne.symm hkm]) (fun h ↦ (h hm).elim)]
      simp only [↓reduceIte, c, hm, dite_true]; exact (hcoeff m hm).choose_spec
    · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show m ≠ k from fun h ↦ hm (h ▸ hk)], map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simp only [S, Finset.mem_range, not_lt] at hm; omega)).symm
  exact ⟨pLoc, hpLoc_map, by
    rw [← hpLoc_map, Polynomial.natDegree_map_eq_of_injective (locAwayLift_injective hW' hg)]⟩

private lemma spec_eval_eq_target_of_frac_eq [Finite ι]
    {N Q : ι → MvPolynomial ι ℤ}
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    (hind : @AlgebraicIndependent ι ℚ (FracRat ι) (ratMapFrac N Q) _ _ OreLocalization.instAlgebra)
    {W : MvPolynomial ι ℚ} (hW : W ≠ 0)
    {K : Type*} [Field K] [CharZero K] {D : MvPolynomial ι ℤ} {x y : ι → K}
    (hx : x ∈ ratMapFiber K D N Q y) (hyW : MvPolynomial.aeval y W ≠ 0)
    (P : Polynomial (Localization.Away W))
    (gNum gDen target : MvPolynomial ι ℚ) (hgDen : gDen ≠ 0)
    (hgDen_x : MvPolynomial.aeval x gDen ≠ 0)
    (hrel :
      let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
      (P.map (IsLocalization.Away.lift (S := Localization.Away W) (P := FracRat ι) W
          (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW (algebraicIndependent_iff.mp hind W h0)))
          (g := (MvPolynomial.aeval (ratMapFrac N Q)).toRingHom))).eval
        (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
          algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) target) :
    (P.map (IsLocalization.Away.lift (S := Localization.Away W) (P := K) W
        (isUnit_iff_ne_zero.mpr hyW) (g := (MvPolynomial.aeval y).toRingHom))).eval
      (MvPolynomial.aeval x gNum / MvPolynomial.aeval x gDen) =
      MvPolynomial.aeval x target := by
  have : Fintype ι := Fintype.ofFinite ι
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  set emb : Localization.Away W →+* FracRat ι :=
    IsLocalization.Away.lift (S := Localization.Away W) (P := FracRat ι) W
      (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW (algebraicIndependent_iff.mp hind W h0)))
      (g := (MvPolynomial.aeval (ratMapFrac N Q)).toRingHom)
  set spec : Localization.Away W →+* K :=
    IsLocalization.Away.lift (S := Localization.Away W) (P := K) W
      (isUnit_iff_ne_zero.mpr hyW) (g := (MvPolynomial.aeval y).toRingHom)
  let R := Finset.range (P.natDegree + 1)
  let M : ℕ := R.sup fun m ↦ (IsLocalization.Away.sec W (P.coeff m)).2
  let numC : ℕ → MvPolynomial ι ℚ := fun m ↦
    (IsLocalization.Away.sec W (P.coeff m)).1 * W ^ (M - (IsLocalization.Away.sec W (P.coeff m)).2)
  have hnumC : ∀ m ∈ R, P.coeff m * algebraMap (MvPolynomial ι ℚ) (Localization.Away W) (W ^ M) =
      algebraMap (MvPolynomial ι ℚ) (Localization.Away W) (numC m) := fun m hm ↦ by
    set sec := IsLocalization.Away.sec W (P.coeff m)
    have hle : sec.2 ≤ M :=
      Finset.le_sup (f := fun r ↦ (IsLocalization.Away.sec W (P.coeff r)).2) hm
    rw [show W ^ M = W ^ sec.2 * W ^ (M - sec.2) by rw [← pow_add, Nat.add_sub_of_le hle],
      map_mul, ← mul_assoc, IsLocalization.Away.sec_spec, ← map_mul]
  let d : ℕ := P.natDegree
  let degM : ℕ := max (W ^ M).totalDegree (R.sup fun m ↦ (numC m).totalDegree)
  let Pden : MvPolynomial ι ℚ := ∏ j : ι, ((Q j).map (Int.castRingHom ℚ)) ^ degM
  let diffPoly : MvPolynomial ι ℚ :=
    (∑ m ∈ R, clearRatPoly N Q degM (numC m) * gNum ^ m * gDen ^ (d - m)) -
      clearRatPoly N Q degM (W ^ M) * gDen ^ d * target
  have hdiff_frac : algebraMap (MvPolynomial ι ℚ) (FracRat ι) diffPoly = 0 := by
    have hsum_F : algebraMap (MvPolynomial ι ℚ) (FracRat ι)
        (∑ m ∈ R, clearRatPoly N Q degM (numC m) * gNum ^ m * gDen ^ (d - m)) =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) Pden *
          MvPolynomial.aeval (ratMapFrac N Q) (W ^ M) *
          (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) ^ d *
          (P.map emb).eval (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
            algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      simp only [map_sum, R, d]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmd : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hcoeff : emb (P.coeff m) * MvPolynomial.aeval (ratMapFrac N Q) (W ^ M) =
          MvPolynomial.aeval (ratMapFrac N Q) (numC m) := by
        simpa [emb, map_mul, IsLocalization.Away.lift_eq] using congrArg emb (hnumC m hm)
      have hgDenF : algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr hgDen
      have hpowg : (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) ^ P.natDegree =
          (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) ^ m *
            (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) ^ (P.natDegree - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmd]
      have hcm := clearRatPoly_frac N Q hQ0 degM
        ((Finset.le_sup (f := fun r ↦ (numC r).totalDegree) hm).trans (le_max_right _ _))
      change algebraMap _ _ Pden * _ = _ at hcm
      rw [map_mul, map_mul, ← hcm, ← hcoeff, hpowg, div_pow,
        show algebraMap (MvPolynomial ι ℚ) (FracRat ι) (gNum ^ m) =
          (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum) ^ m from map_pow _ _ _,
        show algebraMap (MvPolynomial ι ℚ) (FracRat ι) (gDen ^ (P.natDegree - m)) =
          (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) ^ (P.natDegree - m) from map_pow _ _ _]
      field_simp [hgDenF]
    have hW_F := clearRatPoly_frac N Q hQ0 degM (p := W ^ M) (le_max_left _ _)
    change algebraMap _ _ Pden * _ = _ at hW_F
    have hrel' : (P.map emb).eval (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) target := hrel
    rw [map_sub, hsum_F, hrel', map_mul, map_mul, ← hW_F,
      show algebraMap (MvPolynomial ι ℚ) (FracRat ι) (gDen ^ d) =
        (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) ^ d from map_pow _ _ _]; ring
  have hdiff_zero : diffPoly = 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).mp hdiff_frac
  have hsum_x : MvPolynomial.aeval x
      (∑ m ∈ R, clearRatPoly N Q degM (numC m) * gNum ^ m * gDen ^ (d - m)) =
      MvPolynomial.aeval x Pden * MvPolynomial.aeval y (W ^ M) *
        (MvPolynomial.aeval x gDen) ^ d *
        (P.map spec).eval (MvPolynomial.aeval x gNum / MvPolynomial.aeval x gDen) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    simp only [map_sum, R, d]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmd : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcoeff : spec (P.coeff m) * MvPolynomial.aeval y (W ^ M) =
        MvPolynomial.aeval y (numC m) := by
      simpa [spec, map_mul, IsLocalization.Away.lift_eq] using congrArg spec (hnumC m hm)
    have hpowg : (MvPolynomial.aeval x gDen) ^ P.natDegree =
        (MvPolynomial.aeval x gDen) ^ m * (MvPolynomial.aeval x gDen) ^ (P.natDegree - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmd]
    have hcm := clearRatPoly_fiber hx degM
      ((Finset.le_sup (f := fun r ↦ (numC r).totalDegree) hm).trans (le_max_right _ _))
    change MvPolynomial.aeval x Pden * _ = _ at hcm
    rw [map_mul, map_mul, ← hcm, ← hcoeff, hpowg, div_pow,
      show MvPolynomial.aeval x (gNum ^ m) = (MvPolynomial.aeval x gNum) ^ m from map_pow _ _ _,
      show MvPolynomial.aeval x (gDen ^ (P.natDegree - m)) =
        (MvPolynomial.aeval x gDen) ^ (P.natDegree - m) from map_pow _ _ _]
    field_simp [hgDen_x]
  have hW_x := clearRatPoly_fiber hx degM (p := W ^ M) (le_max_left _ _)
  change MvPolynomial.aeval x Pden * _ = _ at hW_x
  have hev := congrArg (MvPolynomial.aeval x) hdiff_zero
  rw [map_zero, map_sub, hsum_x, map_mul, map_mul, ← hW_x,
    show MvPolynomial.aeval x (gDen ^ d) = (MvPolynomial.aeval x gDen) ^ d from map_pow _ _ _,
    sub_eq_zero] at hev
  have hPden_x : MvPolynomial.aeval x Pden ≠ 0 := by
    simp only [Pden, map_prod, map_pow, aeval_map_intCast_rat]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero degM (hx.2 j).1
  have hfac : MvPolynomial.aeval x Pden * MvPolynomial.aeval y (W ^ M) *
      (MvPolynomial.aeval x gDen) ^ d ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPden_x (by rw [map_pow]; exact pow_ne_zero M hyW))
      (pow_ne_zero d hgDen_x)
  exact mul_left_cancel₀ hfac hev

private lemma exists_E_primitive_data [Fintype ι] [DecidableEq ι]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
    let E := ratMapSubfield N Q
    ∃ (gNum gDen : MvPolynomial ι ℚ) (θ : FracRat ι)
      (P_E U_sep V_sep U_bad V_bad H_θ M_E : Polynomial E) (R_E H_F : ι → Polynomial E),
      let evalR : MvPolynomial ι ℚ →+* Polynomial E :=
        (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial E) R_E).toRingHom
      let badPoly : MvPolynomial ι ℚ :=
        D.map (Int.castRingHom ℚ) * (∏ j : ι, (Q j).map (Int.castRingHom ℚ)) * gDen *
          (ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ)
      gDen ≠ 0 ∧
      algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen = θ ∧
      P_E.Monic ∧ P_E.natDegree = Module.finrank E (FracRat ι) ∧
      U_sep * P_E + V_sep * P_E.derivative = 1 ∧
      U_bad * P_E + V_bad * evalR badPoly = 1 ∧
      evalR gNum - Polynomial.X * evalR gDen = P_E * H_θ ∧
      (∀ j : ι, evalR ((N j).map (Int.castRingHom ℚ)) -
        Polynomial.C (⟨ratMapFrac N Q j, ratMapFrac_mem_ratMapSubfield N Q j⟩ : E) *
          evalR ((Q j).map (Int.castRingHom ℚ)) = P_E * H_F j) ∧
      M_E.coeff 0 ≠ 0 ∧
      P_E.eval₂ (algebraMap E (FracRat ι)) θ = 0 ∧
      M_E.eval₂ (algebraMap E (FracRat ι)) (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) = 0 ∧
      (∀ i : ι, (R_E i).eval₂ (algebraMap E (FracRat ι)) θ =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)) := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  let E := ratMapSubfield N Q
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : Algebra.IsAlgebraic E (FracRat ι) := Algebra.IsAlgebraic.of_finite E (FracRat ι)
  have : Algebra.IsSeparable E (FracRat ι) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨θ, hθ_gen⟩ := Field.exists_primitive_element E (FracRat ι)
  obtain ⟨gNum, gDen, hgDen_nzd, hθ_frac⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) θ
  have hgDen0 : gDen ≠ 0 := nonZeroDivisors.ne_zero hgDen_nzd
  have hθ_int : IsIntegral E θ := Algebra.IsIntegral.isIntegral θ
  let P_E : Polynomial E := minpoly E θ
  have hP_monic : P_E.Monic := minpoly.monic hθ_int
  have hP_irred : Irreducible P_E := minpoly.irreducible hθ_int
  have hP_sep : P_E.Separable := Algebra.IsSeparable.isSeparable E θ
  have hP_deg : P_E.natDegree = Module.finrank E (FracRat ι) := by
    have h1 := IntermediateField.adjoin.finrank hθ_int; rw [hθ_gen] at h1
    exact h1.symm.trans
      (LinearEquiv.finrank_eq (IntermediateField.topEquiv (F := E) (E := FracRat ι)).toLinearEquiv)
  let xFrac : ι → FracRat ι := fun i ↦
    algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)
  have hRi_ex : ∀ i : ι, ∃ R : Polynomial E, Polynomial.aeval θ R = xFrac i := fun i ↦ by
    have hmem : xFrac i ∈ IntermediateField.adjoin E {θ} := by rw [hθ_gen]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ),
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose R_E hR_E using hRi_ex
  let evalR : MvPolynomial ι ℚ →+* Polynomial E :=
    (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial E) R_E).toRingHom
  have hevalR_θ : ∀ p : MvPolynomial ι ℚ,
      (evalR p).eval₂ (algebraMap E (FracRat ι)) θ =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [evalR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [show algebraMap ℚ (Polynomial E) r = Polynomial.C (algebraMap ℚ E r) from rfl,
        Polynomial.eval₂_C]
      have h2 : (algebraMap (MvPolynomial ι ℚ) (FracRat ι)).comp
          (algebraMap ℚ (MvPolynomial ι ℚ)) = algebraMap ℚ (FracRat ι) := Subsingleton.elim _ _
      have h3 : (algebraMap E (FracRat ι)).comp (algebraMap ℚ E) = algebraMap ℚ (FracRat ι) :=
        Subsingleton.elim _ _
      exact (RingHom.congr_fun h3 r).trans (RingHom.congr_fun h2 r).symm
    | add a b ha hb => simp only [map_add, Polynomial.eval₂_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, Polynomial.eval₂_mul, ha]
      simp only [evalR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [show (R_E i).eval₂ (algebraMap E (FracRat ι)) θ = xFrac i from hR_E i, map_mul]
  let badPoly : MvPolynomial ι ℚ :=
    D.map (Int.castRingHom ℚ) * (∏ j : ι, (Q j).map (Int.castRingHom ℚ)) * gDen *
      (ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ)
  have hbad0 : badPoly ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ0 j)) hgDen0)
      (det_ratMapJacobiNumPoly_ne_zero_of_finite hQ0 hfin)
  have hP_coprime_bad : IsCoprime P_E (evalR badPoly) := by
    refine (hP_irred.isCoprime_or_dvd (evalR badPoly)).resolve_right fun ⟨q, hq⟩ ↦ hbad0 ?_
    have h0 : (evalR badPoly).eval₂ (algebraMap E (FracRat ι)) θ = 0 := by
      rw [hq, Polynomial.eval₂_mul, show P_E.eval₂ (algebraMap E (FracRat ι)) θ = 0 from
        minpoly.aeval E θ, zero_mul]
    rw [hevalR_θ] at h0; exact (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).mp h0
  obtain ⟨U_sep, V_sep, hBez_sep⟩ := hP_sep
  obtain ⟨U_bad, V_bad, hBez_bad⟩ := hP_coprime_bad
  obtain ⟨H_θ, hH_θ⟩ : P_E ∣ evalR gNum - Polynomial.X * evalR gDen := by
    refine minpoly.dvd E θ ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      hevalR_θ, hevalR_θ, ← hθ_frac, div_mul_cancel₀ _
        ((IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr hgDen0), sub_self]
  have hdiv_F : ∀ j : ι, P_E ∣
      evalR ((N j).map (Int.castRingHom ℚ)) -
        Polynomial.C (⟨ratMapFrac N Q j, ratMapFrac_mem_ratMapSubfield N Q j⟩ : E) *
          evalR ((Q j).map (Int.castRingHom ℚ)) := fun j ↦ by
    refine minpoly.dvd E θ ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hevalR_θ, hevalR_θ]
    simp only [IntermediateField.algebraMap_apply, ratMapFrac_def]
    rw [div_mul_cancel₀ _ ((IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr (hQ0 j)),
      sub_self]
  choose H_F hH_F using hdiv_F
  let gDenF : FracRat ι := algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen
  let M_E : Polynomial E := minpoly E gDenF
  have hM_c0_ne : M_E.coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral gDenF)
      ((IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr hgDen0)
  exact ⟨gNum, gDen, θ, P_E, U_sep, V_sep, U_bad, V_bad, H_θ, M_E, R_E, H_F, hgDen0, hθ_frac,
    hP_monic, hP_deg, hBez_sep, hBez_bad, hH_θ, hH_F, hM_c0_ne, minpoly.aeval E θ,
    minpoly.aeval E gDenF, hR_E⟩

private lemma finite_iff_algebraicIndependent_ore [Finite ι] (N Q : ι → MvPolynomial ι ℤ) :
    Module.Finite (ratMapSubfield N Q) (FracRat ι) ↔
      @AlgebraicIndependent ι ℚ (FracRat ι) (ratMapFrac N Q) _ _ OreLocalization.instAlgebra := by
  have h : (DivisionRing.toRatAlgebra : Algebra ℚ (FracRat ι)) =
      (OreLocalization.instAlgebra : Algebra ℚ (FracRat ι)) := Subsingleton.elim _ _
  simpa [h] using (finite_iff_algebraicIndependent_ratMapFrac (N := N) (Q := Q))

private noncomputable def ratMapEvalHom (N Q : ι → MvPolynomial ι ℤ) :
    MvPolynomial ι ℚ →+* ratMapSubfield N Q :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (ratMapSubfield N Q))
    fun j ↦ ⟨ratMapFrac N Q j, ratMapFrac_mem_ratMapSubfield N Q j⟩

private lemma ratMapEvalHom_coe (N Q : ι → MvPolynomial ι ℤ) (p : MvPolynomial ι ℚ) :
    ((ratMapEvalHom N Q p : ratMapSubfield N Q) : FracRat ι) =
      @MvPolynomial.aeval ℚ (FracRat ι) ι _ _ OreLocalization.instAlgebra (ratMapFrac N Q) p := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : ratMapEvalHom N Q (MvPolynomial.C r) = algebraMap ℚ (ratMapSubfield N Q) r :=
      MvPolynomial.eval₂_C _ _ r
    rw [hC, MvPolynomial.aeval_C]
    have h1 : (algebraMap (ratMapSubfield N Q) (FracRat ι)).comp
        (algebraMap ℚ (ratMapSubfield N Q)) = algebraMap ℚ (FracRat ι) := Subsingleton.elim _ _
    exact RingHom.congr_fun h1 r
  | add a b ha hb =>
    rw [(ratMapEvalHom N Q).map_add, IntermediateField.coe_add, ha, hb, map_add]
  | mul_X a i ha =>
    have hX : ratMapEvalHom N Q (MvPolynomial.X i) =
        ⟨ratMapFrac N Q i, ratMapFrac_mem_ratMapSubfield N Q i⟩ := MvPolynomial.eval₂_X _ _ i
    rw [(ratMapEvalHom N Q).map_mul, hX, IntermediateField.coe_mul, ha, map_mul,
      MvPolynomial.aeval_X]

private lemma ratMapEvalHom_injective [Finite ι] {N Q : ι → MvPolynomial ι ℤ}
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    Function.Injective (ratMapEvalHom N Q) := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  have hind := (finite_iff_algebraicIndependent_ore N Q).mp hfin
  exact fun p q hpq ↦ (algebraicIndependent_iff_injective_aeval.mp hind)
    (by rw [← ratMapEvalHom_coe N Q p, ← ratMapEvalHom_coe N Q q, hpq])

private lemma exists_locAway_ring_lifts [Fintype ι] [DecidableEq ι]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
    ∃ (W : MvPolynomial ι ℚ) (hW0 : W ≠ 0) (gNum gDen c0_num c0_den : MvPolynomial ι ℚ)
      (θ : FracRat ι)
      (P_E U_sep V_sep U_bad V_bad H_θ M_E : Polynomial (ratMapSubfield N Q))
      (R_E H_F : ι → Polynomial (ratMapSubfield N Q))
      (P_loc Us_loc Vs_loc Ub_loc Vb_loc Hθ_loc M_loc : Polynomial (Localization.Away W))
      (R_loc HF_loc : ι → Polynomial (Localization.Away W)),
      let φE : Localization.Away W →+* ratMapSubfield N Q :=
        IsLocalization.Away.lift (S := Localization.Away W) (P := ratMapSubfield N Q) W
          (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW0 (ratMapEvalHom_injective hfin
            (h0.trans (map_zero (ratMapEvalHom N Q)).symm)))) (g := ratMapEvalHom N Q)
      let evalR : MvPolynomial ι ℚ →+* Polynomial (ratMapSubfield N Q) :=
        (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial (ratMapSubfield N Q)) R_E).toRingHom
      let badPoly : MvPolynomial ι ℚ :=
        D.map (Int.castRingHom ℚ) * (∏ j : ι, (Q j).map (Int.castRingHom ℚ)) * gDen *
          (ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ)
      gDen ≠ 0 ∧ c0_num ∣ W ∧ c0_den ≠ 0 ∧
      algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen = θ ∧
      P_E.Monic ∧ P_E.natDegree = Module.finrank (ratMapSubfield N Q) (FracRat ι) ∧
      U_sep * P_E + V_sep * P_E.derivative = 1 ∧
      U_bad * P_E + V_bad * evalR badPoly = 1 ∧
      evalR gNum - Polynomial.X * evalR gDen = P_E * H_θ ∧
      (∀ j : ι, evalR ((N j).map (Int.castRingHom ℚ)) -
        Polynomial.C ⟨ratMapFrac N Q j, ratMapFrac_mem_ratMapSubfield N Q j⟩ *
          evalR ((Q j).map (Int.castRingHom ℚ)) = P_E * H_F j) ∧
      M_E.coeff 0 = ratMapEvalHom N Q c0_num / ratMapEvalHom N Q c0_den ∧
      P_E.eval₂ (algebraMap (ratMapSubfield N Q) (FracRat ι)) θ = 0 ∧
      M_E.eval₂ (algebraMap (ratMapSubfield N Q) (FracRat ι))
        (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) = 0 ∧
      (∀ i : ι, (R_E i).eval₂ (algebraMap (ratMapSubfield N Q) (FracRat ι)) θ =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)) ∧
      P_loc.map φE = P_E ∧ P_loc.natDegree = P_E.natDegree ∧
      Us_loc.map φE = U_sep ∧ Vs_loc.map φE = V_sep ∧
      Ub_loc.map φE = U_bad ∧ Vb_loc.map φE = V_bad ∧
      Hθ_loc.map φE = H_θ ∧ M_loc.map φE = M_E ∧
      (∀ i : ι, (R_loc i).map φE = R_E i) ∧ (∀ j : ι, (HF_loc j).map φE = H_F j) := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  obtain ⟨gNum, gDen, θ, P_E, U_sep, V_sep, U_bad, V_bad, H_θ, M_E, R_E, H_F, hgDen0,
    hθ_frac, hP_monic, hP_deg, hBez_sep, hBez_bad, hH_θ, hH_F, hM_c0_ne, hP_eval, hM_eval,
    hR_E⟩ := exists_E_primitive_data D N Q hD0 hQ0 hfin
  have hg_inj : Function.Injective (ratMapEvalHom N Q) := ratMapEvalHom_injective hfin
  have hE_div : ∀ c : ratMapSubfield N Q,
      ∃ a b : MvPolynomial ι ℚ, b ≠ 0 ∧ c = ratMapEvalHom N Q a / ratMapEvalHom N Q b := fun c ↦ by
    obtain ⟨a, b, hb, hc⟩ := exists_mvPoly_div_of_mem_ratMapSubfield c
    refine ⟨a, b, fun h0 ↦ hb (by rw [h0, map_zero]), Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, ratMapEvalHom_coe, ratMapEvalHom_coe, hc]
  obtain ⟨W_P, hW_P, hL_P⟩ := exists_poly_in_locAway_of_forall hg_inj P_E fun m ↦ hE_div _
  obtain ⟨W_Us, hW_Us, hL_Us⟩ := exists_poly_in_locAway_of_forall hg_inj U_sep fun m ↦ hE_div _
  obtain ⟨W_Vs, hW_Vs, hL_Vs⟩ := exists_poly_in_locAway_of_forall hg_inj V_sep fun m ↦ hE_div _
  obtain ⟨W_Ub, hW_Ub, hL_Ub⟩ := exists_poly_in_locAway_of_forall hg_inj U_bad fun m ↦ hE_div _
  obtain ⟨W_Vb, hW_Vb, hL_Vb⟩ := exists_poly_in_locAway_of_forall hg_inj V_bad fun m ↦ hE_div _
  obtain ⟨W_Hθ, hW_Hθ, hL_Hθ⟩ := exists_poly_in_locAway_of_forall hg_inj H_θ fun m ↦ hE_div _
  obtain ⟨W_M, hW_M, hL_M⟩ := exists_poly_in_locAway_of_forall hg_inj M_E fun m ↦ hE_div _
  choose W_R hW_R hL_R using fun i : ι ↦
    exists_poly_in_locAway_of_forall hg_inj (R_E i) fun m ↦ hE_div _
  choose W_HF hW_HF hL_HF using fun j : ι ↦
    exists_poly_in_locAway_of_forall hg_inj (H_F j) fun m ↦ hE_div _
  obtain ⟨c0_num, c0_den, hc0_den0, hc0_frac⟩ := hE_div (M_E.coeff 0)
  have hc0_num0 : c0_num ≠ 0 := fun h0 ↦ by
    rw [h0, (ratMapEvalHom N Q).map_zero, zero_div] at hc0_frac; exact hM_c0_ne hc0_frac
  let W_rest : MvPolynomial ι ℚ := (∏ i : ι, W_R i) * (∏ j : ι, W_HF j) * c0_num * c0_den
  let W : MvPolynomial ι ℚ := W_P * W_Us * W_Vs * W_Ub * W_Vb * W_Hθ * W_M * W_rest
  have hW_rest0 : W_rest ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hW_R i)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW_HF j)) hc0_num0) hc0_den0
  have hW0 : W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hW_P hW_Us) hW_Vs) hW_Ub) hW_Vb) hW_Hθ) hW_M) hW_rest0
  obtain ⟨P_loc, hP_loc, hP_loc_deg⟩ :=
    hL_P W hW0 ⟨W_Us * W_Vs * W_Ub * W_Vb * W_Hθ * W_M * W_rest, by dsimp [W]; ring⟩
  obtain ⟨Us_loc, hUs_loc, _⟩ :=
    hL_Us W hW0 ⟨W_P * W_Vs * W_Ub * W_Vb * W_Hθ * W_M * W_rest, by dsimp [W]; ring⟩
  obtain ⟨Vs_loc, hVs_loc, _⟩ :=
    hL_Vs W hW0 ⟨W_P * W_Us * W_Ub * W_Vb * W_Hθ * W_M * W_rest, by dsimp [W]; ring⟩
  obtain ⟨Ub_loc, hUb_loc, _⟩ :=
    hL_Ub W hW0 ⟨W_P * W_Us * W_Vs * W_Vb * W_Hθ * W_M * W_rest, by dsimp [W]; ring⟩
  obtain ⟨Vb_loc, hVb_loc, _⟩ :=
    hL_Vb W hW0 ⟨W_P * W_Us * W_Vs * W_Ub * W_Hθ * W_M * W_rest, by dsimp [W]; ring⟩
  obtain ⟨Hθ_loc, hHθ_loc, _⟩ :=
    hL_Hθ W hW0 ⟨W_P * W_Us * W_Vs * W_Ub * W_Vb * W_M * W_rest, by dsimp [W]; ring⟩
  obtain ⟨M_loc, hM_loc, _⟩ :=
    hL_M W hW0 ⟨W_P * W_Us * W_Vs * W_Ub * W_Vb * W_Hθ * W_rest, by dsimp [W]; ring⟩
  have hRL : ∀ i : ι, ∃ pLoc : Polynomial (Localization.Away W),
      pLoc.map (IsLocalization.Away.lift (S := Localization.Away W) (P := ratMapSubfield N Q) W
        (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW0 (hg_inj (h0.trans (map_zero _).symm))))
        (g := ratMapEvalHom N Q)) = R_E i := fun i ↦ by
    have hdvd : W_R i ∣ W := (Finset.dvd_prod_of_mem W_R (Finset.mem_univ i)).trans
      ⟨W_P * W_Us * W_Vs * W_Ub * W_Vb * W_Hθ * W_M * (∏ j : ι, W_HF j) * c0_num * c0_den,
        by dsimp [W, W_rest]; ring⟩
    obtain ⟨pLoc, hpLoc, _⟩ := hL_R i W hW0 hdvd; exact ⟨pLoc, hpLoc⟩
  choose R_loc hR_loc using hRL
  have hHFL : ∀ j : ι, ∃ pLoc : Polynomial (Localization.Away W),
      pLoc.map (IsLocalization.Away.lift (S := Localization.Away W) (P := ratMapSubfield N Q) W
        (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW0 (hg_inj (h0.trans (map_zero _).symm))))
        (g := ratMapEvalHom N Q)) = H_F j := fun j ↦ by
    have hdvd : W_HF j ∣ W := (Finset.dvd_prod_of_mem W_HF (Finset.mem_univ j)).trans
      ⟨W_P * W_Us * W_Vs * W_Ub * W_Vb * W_Hθ * W_M * (∏ i : ι, W_R i) * c0_num * c0_den,
        by dsimp [W, W_rest]; ring⟩
    obtain ⟨pLoc, hpLoc, _⟩ := hL_HF j W hW0 hdvd; exact ⟨pLoc, hpLoc⟩
  choose HF_loc hHF_loc using hHFL
  exact ⟨W, hW0, gNum, gDen, c0_num, c0_den, θ, P_E, U_sep, V_sep, U_bad, V_bad, H_θ, M_E,
    R_E, H_F, P_loc, Us_loc, Vs_loc, Ub_loc, Vb_loc, Hθ_loc, M_loc, R_loc, HF_loc, hgDen0,
    ⟨W_P * W_Us * W_Vs * W_Ub * W_Vb * W_Hθ * W_M * (∏ i : ι, W_R i) * (∏ j : ι, W_HF j) * c0_den,
      by dsimp [W, W_rest]; ring⟩,
    hc0_den0, hθ_frac, hP_monic, hP_deg, hBez_sep, hBez_bad, hH_θ, hH_F, hc0_frac, hP_eval,
    hM_eval, hR_E, hP_loc, hP_loc_deg, hUs_loc, hVs_loc, hUb_loc, hVb_loc, hHθ_loc, hM_loc,
    hR_loc, hHF_loc⟩

private lemma exists_locAway_primitive_data [Fintype ι] [DecidableEq ι]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
    ∃ (W : MvPolynomial ι ℚ) (hW0 : W ≠ 0) (gNum gDen c0_num c0_den : MvPolynomial ι ℚ)
      (P_loc Us_loc Vs_loc Ub_loc Vb_loc Hθ_loc M_loc : Polynomial (Localization.Away W))
      (R_loc HF_loc : ι → Polynomial (Localization.Away W)),
      let hind := (finite_iff_algebraicIndependent_ore N Q).mp hfin
      let emb : Localization.Away W →+* FracRat ι :=
        IsLocalization.Away.lift (S := Localization.Away W) (P := FracRat ι) W
          (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW0 (algebraicIndependent_iff.mp hind W h0)))
          (g := (MvPolynomial.aeval (ratMapFrac N Q)).toRingHom)
      let evalR_loc : MvPolynomial ι ℚ →+* Polynomial (Localization.Away W) :=
        (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial (Localization.Away W)) R_loc).toRingHom
      let badPoly : MvPolynomial ι ℚ :=
        D.map (Int.castRingHom ℚ) * (∏ j : ι, (Q j).map (Int.castRingHom ℚ)) * gDen *
          (ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ)
      gDen ≠ 0 ∧ c0_num ∣ W ∧ P_loc.Monic ∧
      P_loc.natDegree = Module.finrank (ratMapSubfield N Q) (FracRat ι) ∧
      Us_loc * P_loc + Vs_loc * P_loc.derivative = 1 ∧
      Ub_loc * P_loc + Vb_loc * evalR_loc badPoly = 1 ∧
      evalR_loc gNum - Polynomial.X * evalR_loc gDen = P_loc * Hθ_loc ∧
      (∀ j : ι, evalR_loc ((N j).map (Int.castRingHom ℚ)) -
        Polynomial.C (algebraMap (MvPolynomial ι ℚ) (Localization.Away W) (MvPolynomial.X j)) *
          evalR_loc ((Q j).map (Int.castRingHom ℚ)) = P_loc * HF_loc j) ∧
      M_loc.coeff 0 * algebraMap (MvPolynomial ι ℚ) (Localization.Away W) c0_den =
        algebraMap (MvPolynomial ι ℚ) (Localization.Away W) c0_num ∧
      (P_loc.map emb).eval (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) 0 ∧
      (M_loc.map emb).eval (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) 1) =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) 0 ∧
      (∀ i : ι, ((R_loc i).map emb).eval (algebraMap (MvPolynomial ι ℚ) (FracRat ι) gNum /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) gDen) =
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)) := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  let E := ratMapSubfield N Q
  have hind : AlgebraicIndependent ℚ (ratMapFrac N Q) :=
    (finite_iff_algebraicIndependent_ore N Q).mp hfin
  obtain ⟨W, hW0, gNum, gDen, c0_num, c0_den, θ, P_E, U_sep, V_sep, U_bad, V_bad, H_θ, M_E,
    R_E, H_F, P_loc, Us_loc, Vs_loc, Ub_loc, Vb_loc, Hθ_loc, M_loc, R_loc, HF_loc, hgDen0,
    hc0_dvd, hc0_den0, hθ_frac, hP_monic, hP_deg, hBez_sep, hBez_bad, hH_θ,
    hH_F, hc0_frac, hP_eval, hM_eval, hR_E, hP_loc, hP_loc_deg, hUs_loc, hVs_loc, hUb_loc,
    hVb_loc, hHθ_loc, hM_loc, hR_loc, hHF_loc⟩ := exists_locAway_ring_lifts D N Q hD0 hQ0 hfin
  let fE : ι → E := fun j ↦ ⟨ratMapFrac N Q j, ratMapFrac_mem_ratMapSubfield N Q j⟩
  let g := ratMapEvalHom N Q
  have hg_inj : Function.Injective g := ratMapEvalHom_injective hfin
  have hg_coe : ∀ p : MvPolynomial ι ℚ,
      (g p : FracRat ι) = MvPolynomial.aeval (ratMapFrac N Q) p := ratMapEvalHom_coe N Q
  set φE : Localization.Away W →+* E :=
    IsLocalization.Away.lift (S := Localization.Away W) (P := E) W
      (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW0 (hg_inj (h0.trans (map_zero g).symm)))) (g := g)
  have hφE_inj : Function.Injective φE := locAwayLift_injective hW0 hg_inj
  have hφE_poly_inj : Function.Injective (Polynomial.map φE) := Polynomial.map_injective φE hφE_inj
  let evalR : MvPolynomial ι ℚ →+* Polynomial E :=
    (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial E) R_E).toRingHom
  let evalR_loc : MvPolynomial ι ℚ →+* Polynomial (Localization.Away W) :=
    (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial (Localization.Away W)) R_loc).toRingHom
  have hevalR_loc_map : ∀ p : MvPolynomial ι ℚ, (evalR_loc p).map φE = evalR p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [evalR_loc, evalR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [show algebraMap ℚ (Polynomial (Localization.Away W)) r =
            Polynomial.C (algebraMap ℚ (Localization.Away W) r) from rfl,
        show algebraMap ℚ (Polynomial E) r = Polynomial.C (algebraMap ℚ E r) from rfl,
        Polynomial.map_C]; congr 1; exact RingHom.map_rat_algebraMap φE r
    | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, Polynomial.map_mul, ha, map_mul]
      simp only [evalR_loc, evalR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        hR_loc i]
  set emb : Localization.Away W →+* FracRat ι :=
    IsLocalization.Away.lift (S := Localization.Away W) (P := FracRat ι) W
      (isUnit_iff_ne_zero.mpr (fun h0 ↦ hW0 (algebraicIndependent_iff.mp hind W h0)))
      (g := (MvPolynomial.aeval (ratMapFrac N Q)).toRingHom)
  have hemb_comp : (algebraMap E (FracRat ι)).comp φE = emb := by
    apply IsLocalization.ringHom_ext (Submonoid.powers W)
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, RingHom.coe_coe, φE, emb, IsLocalization.Away.lift_eq,
        IntermediateField.algebraMap_apply, AlgHom.toRingHom_eq_coe]
      change (g (MvPolynomial.C q) : FracRat ι) =
        MvPolynomial.aeval (ratMapFrac N Q) (MvPolynomial.C q)
      exact hg_coe (MvPolynomial.C q)
    · intro j
      simp only [RingHom.comp_apply, φE, emb, IsLocalization.Away.lift_eq,
        IntermediateField.algebraMap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change (g (MvPolynomial.X j) : FracRat ι) = _
      rw [hg_coe, MvPolynomial.aeval_X]
  have hmap_emb : ∀ (Q_loc : Polynomial (Localization.Away W)) (Q_E : Polynomial E),
      Q_loc.map φE = Q_E → Q_loc.map emb = Q_E.map (algebraMap E (FracRat ι)) := by
    intro Q_loc Q_E hQ; rw [← hQ, Polynomial.map_map, hemb_comp]
  have hP_loc_monic : P_loc.Monic := by
    have hm : (P_loc.map φE).Monic := by rw [hP_loc]; exact hP_monic
    rw [Polynomial.Monic] at hm ⊢
    rw [Polynomial.leadingCoeff, ← Polynomial.natDegree_map_eq_of_injective hφE_inj]
    exact hφE_inj (by rw [← Polynomial.coeff_map, map_one]; exact hm)
  refine ⟨W, hW0, gNum, gDen, c0_num, c0_den, P_loc, Us_loc, Vs_loc, Ub_loc, Vb_loc, Hθ_loc,
    M_loc, R_loc, HF_loc, hgDen0, hc0_dvd, hP_loc_monic, by rw [hP_loc_deg, hP_deg],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hφE_poly_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map (f := φE) (p := P_loc),
      hUs_loc, hP_loc, hVs_loc, Polynomial.map_one, hBez_sep]
  · apply hφE_poly_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      hUb_loc, hP_loc, hVb_loc, hevalR_loc_map, hBez_bad]
  · apply hφE_poly_inj
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
      hevalR_loc_map, hevalR_loc_map, hP_loc, hHθ_loc, hH_θ]
  · intro j; apply hφE_poly_inj
    have hX : φE (algebraMap (MvPolynomial ι ℚ) (Localization.Away W) (MvPolynomial.X j)) =
        fE j := by
      rw [show φE (algebraMap (MvPolynomial ι ℚ) (Localization.Away W) (MvPolynomial.X j)) =
        g (MvPolynomial.X j) from IsLocalization.Away.lift_eq (S := Localization.Away W) W _ _]
      exact MvPolynomial.eval₂_X _ _ j
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hX,
      hevalR_loc_map, hevalR_loc_map, hP_loc, hHF_loc j, hH_F j]
  · apply hφE_inj
    have hc0_denE : g c0_den ≠ 0 := fun h0 ↦ hc0_den0 (hg_inj (h0.trans (map_zero g).symm))
    rw [map_mul, ← Polynomial.coeff_map, hM_loc, IsLocalization.Away.lift_eq,
      IsLocalization.Away.lift_eq, hc0_frac, div_mul_cancel₀ _ hc0_denE]
  · rw [hmap_emb P_loc P_E hP_loc, hθ_frac, Polynomial.eval_map, map_zero]; exact hP_eval
  · rw [hmap_emb M_loc M_E hM_loc, map_one, div_one, Polynomial.eval_map, map_zero]; exact hM_eval
  · intro i; rw [hmap_emb (R_loc i) (R_E i) (hR_loc i), hθ_frac, Polynomial.eval_map]; exact hR_E i

private lemma exists_zariskiOpen_ratMapFiber_ncard_eq_of_finite [Fintype ι] [DecidableEq ι]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    ∃ W : MvPolynomial ι ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (y : ι → K),
        MvPolynomial.aeval y W ≠ 0 →
        (ratMapFiber K D N Q y).Finite ∧
        (ratMapFiber K D N Q y).ncard = ratMapDegree N Q ∧
        ∀ x ∈ ratMapFiber K D N Q y, (ratMapJacobiMatrix N Q x).det ≠ 0 := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  have hind : AlgebraicIndependent ℚ (ratMapFrac N Q) :=
    (finite_iff_algebraicIndependent_ore N Q).mp hfin
  obtain ⟨W, hW0, gNum, gDen, c0_num, c0_den, P_loc, Us_loc, Vs_loc, Ub_loc, Vb_loc, Hθ_loc,
    M_loc, R_loc, HF_loc, hgDen0, hc0_dvd, hP_loc_monic, hP_loc_natDeg, hBez_sep_loc,
    hBez_bad_loc, hHθ_loc_eq, hHF_loc_eq, hM_c0_loc, hP_loc_frac, hM_loc_frac, hR_loc_frac⟩ :=
    exists_locAway_primitive_data D N Q hD0 hQ0 hfin
  let evalR_loc : MvPolynomial ι ℚ →+* Polynomial (Localization.Away W) :=
    (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial (Localization.Away W)) R_loc).toRingHom
  let prodQ : MvPolynomial ι ℚ := ∏ j : ι, (Q j).map (Int.castRingHom ℚ)
  let badPoly : MvPolynomial ι ℚ :=
    D.map (Int.castRingHom ℚ) * prodQ * gDen * (ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ)
  refine ⟨W, hW0, fun K _ _ _ y hyW ↦ ?_⟩
  classical
  set spec : Localization.Away W →+* K :=
    IsLocalization.Away.lift (S := Localization.Away W) (P := K) W
      (isUnit_iff_ne_zero.mpr hyW) (g := (MvPolynomial.aeval y).toRingHom)
  set Py : Polynomial K := P_loc.map spec
  set Ry : ι → Polynomial K := fun i ↦ (R_loc i).map spec
  have hPy_monic : Py.Monic := hP_loc_monic.map spec
  have hPy_deg : Py.natDegree = Module.finrank (ratMapSubfield N Q) (FracRat ι) := by
    rw [hP_loc_monic.natDegree_map spec, hP_loc_natDeg]
  have hPy_sep : Py.Separable := by
    refine ⟨Us_loc.map spec, Vs_loc.map spec, ?_⟩
    have h1 := congrArg (Polynomial.map spec) hBez_sep_loc
    simpa only [Py, Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map,
      Polynomial.map_one] using h1
  have hevalR_spec : ∀ (p : MvPolynomial ι ℚ) (t : K),
      ((evalR_loc p).map spec).eval t = MvPolynomial.aeval (fun i ↦ (Ry i).eval t) p := by
    intro p t; induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [evalR_loc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [show algebraMap ℚ (Polynomial (Localization.Away W)) r =
            Polynomial.C (algebraMap ℚ (Localization.Away W) r) from rfl,
        Polynomial.map_C, Polynomial.eval_C, RingHom.map_rat_algebraMap]
    | add a b ha hb => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha, map_mul]
      simp only [evalR_loc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Ry]
  have hroot_mem : ∀ t : K, Py.eval t = 0 →
      (fun i ↦ (Ry i).eval t) ∈ ratMapFiber K D N Q y ∧
      MvPolynomial.aeval (fun i ↦ (Ry i).eval t) gNum /
        MvPolynomial.aeval (fun i ↦ (Ry i).eval t) gDen = t ∧
      (ratMapJacobiMatrix N Q (fun i ↦ (Ry i).eval t)).det ≠ 0 := by
    intro t ht; set xt : ι → K := fun i ↦ (Ry i).eval t
    have hbad_ne : MvPolynomial.aeval xt badPoly ≠ 0 := by
      have h1 := congrArg (fun q ↦ (q.map spec).eval t) hBez_bad_loc
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
        show (P_loc.map spec).eval t = 0 from ht, mul_zero, zero_add, hevalR_spec] at h1
      exact right_ne_zero_of_mul_eq_one h1
    have hDx : MvPolynomial.aeval xt D ≠ 0 := fun h0 ↦ hbad_ne (by
      simp [badPoly, aeval_map_intCast_rat, h0])
    have hQx : ∀ j : ι, MvPolynomial.aeval xt (Q j) ≠ 0 := fun j h0 ↦ hbad_ne (by
      have hprod0 : MvPolynomial.aeval xt prodQ = 0 := by
        simp only [prodQ, map_prod, aeval_map_intCast_rat]
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      simp [badPoly, hprod0])
    have hgDen_xt : MvPolynomial.aeval xt gDen ≠ 0 := fun h0 ↦ hbad_ne (by simp [badPoly, h0])
    have hJac_xt : MvPolynomial.aeval xt (ratMapJacobiNumPoly N Q).det ≠ 0 := fun h0 ↦ hbad_ne (by
      simp [badPoly, aeval_map_intCast_rat, h0])
    have hFx : ∀ j : ι, MvPolynomial.aeval xt (N j) / MvPolynomial.aeval xt (Q j) = y j := by
      intro j; have h1 := congrArg (fun q ↦ (q.map spec).eval t) (hHF_loc_eq j)
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        show (P_loc.map spec).eval t = 0 from ht, zero_mul, hevalR_spec, hevalR_spec,
        aeval_map_intCast_rat, aeval_map_intCast_rat] at h1
      have hspecX : spec (algebraMap (MvPolynomial ι ℚ) (Localization.Away W) (MvPolynomial.X j)) =
          y j := by simp [spec, IsLocalization.Away.lift_eq]
      rw [hspecX, sub_eq_zero] at h1; rw [div_eq_iff (hQx j), h1]
    have hθx : MvPolynomial.aeval xt gNum / MvPolynomial.aeval xt gDen = t := by
      have h1 := congrArg (fun q ↦ (q.map spec).eval t) hHθ_loc_eq
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
        show (P_loc.map spec).eval t = 0 from ht, zero_mul, hevalR_spec, hevalR_spec,
        sub_eq_zero] at h1
      rw [div_eq_iff hgDen_xt, h1]
    exact ⟨⟨hDx, fun j ↦ ⟨hQx j, hFx j⟩⟩, hθx, (det_ratMapJacobiMatrix_ne_zero_iff hQx).mpr hJac_xt⟩
  have hfib_root : ∀ x ∈ ratMapFiber K D N Q y,
      Py.eval (MvPolynomial.aeval x gNum / MvPolynomial.aeval x gDen) = 0 ∧
      ∀ i : ι, (Ry i).eval (MvPolynomial.aeval x gNum / MvPolynomial.aeval x gDen) = x i := by
    intro x hx
    have hgDen_x : MvPolynomial.aeval x gDen ≠ 0 := fun h0 ↦ by
      have hMeval := spec_eval_eq_target_of_frac_eq hQ0 hind hW0 hx hyW M_loc gDen 1 0
        one_ne_zero (by simp) hM_loc_frac
      change (M_loc.map spec).eval (MvPolynomial.aeval x gDen / MvPolynomial.aeval x 1) =
        MvPolynomial.aeval x 0 at hMeval
      rw [map_one, div_one, h0, map_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map] at hMeval
      have hc0 := congrArg spec hM_c0_loc
      rw [map_mul, hMeval, zero_mul] at hc0
      have hc0_num_zero : MvPolynomial.aeval y c0_num = 0 := by
        simpa [spec, IsLocalization.Away.lift_eq] using hc0.symm
      obtain ⟨q, hq⟩ := hc0_dvd
      exact hyW (by rw [hq, map_mul, hc0_num_zero, zero_mul])
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa [Py, spec] using spec_eval_eq_target_of_frac_eq hQ0 hind hW0 hx hyW P_loc
        gNum gDen 0 hgDen0 hgDen_x hP_loc_frac
    · simpa [Ry, spec] using spec_eval_eq_target_of_frac_eq hQ0 hind hW0 hx hyW (R_loc i)
        gNum gDen (MvPolynomial.X i) hgDen0 hgDen_x (hR_loc_frac i)
  let rootsSet : Set K := {t : K | Py.eval t = 0}
  have hroots_eq : rootsSet = (Py.roots.toFinset : Set K) := by
    ext t; change Py.eval t = 0 ↔ t ∈ (Py.roots.toFinset : Set K)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPy_monic.ne_zero,
      Polynomial.IsRoot.def]
  have hroots_fin : rootsSet.Finite := by rw [hroots_eq]; exact Finset.finite_toSet _
  have hroots_ncard : rootsSet.ncard = Module.finrank (ratMapSubfield N Q) (FracRat ι) := by
    rw [hroots_eq, Set.ncard_coe_finset,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPy_sep),
      ← (IsAlgClosed.splits Py).natDegree_eq_card_roots, hPy_deg]
  let eFib : ratMapFiber K D N Q y ≃ rootsSet :=
    { toFun := fun x ↦ ⟨MvPolynomial.aeval x.1 gNum / MvPolynomial.aeval x.1 gDen,
        (hfib_root x.1 x.2).1⟩
      invFun := fun t ↦ ⟨fun i ↦ (Ry i).eval t.1, (hroot_mem t.1 t.2).1⟩
      left_inv := fun x ↦ Subtype.ext (funext (hfib_root x.1 x.2).2)
      right_inv := fun t ↦ Subtype.ext (hroot_mem t.1 t.2).2.1 }
  have hfib_fin : (ratMapFiber K D N Q y).Finite := by
    have : Finite rootsSet := hroots_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv rootsSet eFib.symm)
  refine ⟨hfib_fin, by rw [Set.ncard_congr' eFib, hroots_ncard, ratMapDegree_eq_finrank hfin],
    fun x hx ↦ ?_⟩
  have ht : Py.eval (MvPolynomial.aeval x gNum / MvPolynomial.aeval x gDen) = 0 :=
    (hfib_root x hx).1
  rw [show x = fun i ↦ (Ry i).eval (MvPolynomial.aeval x gNum / MvPolynomial.aeval x gDen) from
    funext fun i ↦ ((hfib_root x hx).2 i).symm]
  exact (hroot_mem _ ht).2.2

/-- **Main Theorem A (Generic fiber cardinality and Jacobian nondegeneracy)**:
For any integer-polynomial rational map `F = (N_j / Q_j)_{j ∈ ι}` on `{D ≠ 0}` with `D ≠ 0` and
all `Q_j ≠ 0` over `ℚ`, there exists a single nonzero polynomial `W : MvPolynomial ι ℚ` such that
for EVERY algebraically closed field `K` of characteristic zero and EVERY `y : ι → K` with
`aeval y W ≠ 0`:
1. the fiber `ratMapFiber K D N Q y` is finite,
2. its cardinality equals the intrinsic degree `ratMapDegree N Q`,
3. every point `x` in the fiber has nonvanishing rational Jacobian determinant
   `(ratMapJacobiMatrix N Q x).det ≠ 0`. -/
theorem exists_zariskiOpen_ratMapFiber_ncard_eq [Fintype ι] [DecidableEq ι]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0) :
    ∃ W : MvPolynomial ι ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (y : ι → K),
        MvPolynomial.aeval y W ≠ 0 →
        (ratMapFiber K D N Q y).Finite ∧
        (ratMapFiber K D N Q y).ncard = ratMapDegree N Q ∧
        ∀ x ∈ ratMapFiber K D N Q y, (ratMapJacobiMatrix N Q x).det ≠ 0 := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  by_cases hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)
  · exact exists_zariskiOpen_ratMapFiber_ncard_eq_of_finite D N Q hD0 hQ0 hfin
  · have hnot_ind : ¬ AlgebraicIndependent ℚ (ratMapFrac N Q) := by
      rw [← finite_iff_algebraicIndependent_ore]; exact hfin
    rw [algebraicIndependent_iff] at hnot_ind; push Not at hnot_ind
    obtain ⟨W, hW_eval, hW0⟩ := hnot_ind
    refine ⟨W, hW0, fun K _ _ _ y hyW ↦ ?_⟩
    have hempty : ratMapFiber K D N Q y = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have hclear := clearRatPoly_frac N Q hQ0 W.totalDegree (p := W) le_rfl
      rw [hW_eval, mul_zero] at hclear
      have hc0 : clearRatPoly N Q W.totalDegree W = 0 :=
        (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).mp hclear.symm
      have hfib := clearRatPoly_fiber hx W.totalDegree (p := W) le_rfl
      rw [hc0, map_zero] at hfib
      have hPden : MvPolynomial.aeval x
          (∏ j : ι, ((Q j).map (Int.castRingHom ℚ)) ^ W.totalDegree) ≠ 0 := by
        simp only [map_prod, map_pow, aeval_map_intCast_rat]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hx.2 j).1
      exact hyW ((mul_eq_zero.mp hfib).resolve_left hPden)
    rw [hempty, ratMapDegree_eq_zero_of_not_finite hfin]
    exact ⟨Set.finite_empty, Set.ncard_empty _, fun _ h ↦ False.elim h⟩

/-- Corollary of `exists_zariskiOpen_ratMapFiber_ncard_eq` asserting simultaneous nonvanishing of
the cleared-system Jacobian determinant `TauCeti.jacobiMatrixAt (ratMapClearedPoly N Q y) x`. -/
theorem exists_zariskiOpen_ratMapFiber_ncard_eq_cleared [Fintype ι] [DecidableEq ι]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0) :
    ∃ W : MvPolynomial ι ℚ, W ≠ 0 ∧
      ∀ (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (y : ι → K),
        MvPolynomial.aeval y W ≠ 0 →
        (ratMapFiber K D N Q y).Finite ∧
        (ratMapFiber K D N Q y).ncard = ratMapDegree N Q ∧
        ∀ x ∈ ratMapFiber K D N Q y,
          (TauCeti.jacobiMatrixAt (ratMapClearedPoly N Q y) x).det ≠ 0 := by
  obtain ⟨W, hW0, hW⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq D N Q hD0 hQ0
  refine ⟨W, hW0, fun K _ _ _ y hy ↦ ?_⟩
  obtain ⟨hfin, hcard, hjac⟩ := hW K y hy
  exact ⟨hfin, hcard, fun x hx ↦
    (det_jacobiMatrixAt_ratMapClearedPoly_ne_zero_iff
      (fun j ↦ (hx.2 j).1) (fun j ↦ (hx.2 j).2)).mpr (hjac x hx)⟩

end GenericFiberCounting

/-! ### Uniqueness, invariance, product rule, and nontrivial witnesses -/

section DegreeProperties

/-- Over any infinite integral domain `R`, a nonzero multivariate polynomial `W` does not vanish
identically. -/
theorem exists_eval_ne_zero_of_ne_zero {ι R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {W : MvPolynomial ι R} (hW : W ≠ 0) :
    ∃ y : ι → R, MvPolynomial.eval y W ≠ 0 := by
  by_contra h; push Not at h
  exact hW (MvPolynomial.funext fun y ↦ by rw [h y, map_zero])

/-- **Uniqueness from a Zariski-open fiber count**: if over some algebraically closed field `K` of
characteristic zero there exists a nonzero polynomial `W₀ : MvPolynomial ι K` such that every
`y : ι → K` with `eval y W₀ ≠ 0` has finite fiber of cardinality `d`, then
`ratMapDegree N Q = d`. -/
theorem ratMapDegree_eq_of_exists_zariskiOpen {ι K : Type*} [Finite ι]
    [Field K] [CharZero K] [IsAlgClosed K]
    (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (hD0 : D.map (Int.castRingHom ℚ) ≠ 0)
    (hQ0 : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    {d : ℕ}
    (hopen : ∃ W₀ : MvPolynomial ι K, W₀ ≠ 0 ∧
      ∀ y : ι → K, MvPolynomial.eval y W₀ ≠ 0 →
        (ratMapFiber K D N Q y).Finite ∧ (ratMapFiber K D N Q y).ncard = d) :
    ratMapDegree N Q = d := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨W, hW0, hW⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq D N Q hD0 hQ0
  obtain ⟨W₀, hW₀0, hW₀⟩ := hopen
  have hWK0 : W.map (algebraMap ℚ K) ≠ 0 := fun h0 ↦ hW0
    (MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
      (h0.trans (map_zero (MvPolynomial.map (algebraMap ℚ K))).symm))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero hWK0 hW₀0)
  rw [map_mul, mul_ne_zero_iff] at hy
  have hyW : MvPolynomial.aeval y W ≠ 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hy.1
  exact (hW K y hyW).2.1.symm.trans (hW₀ y hy.2).2

/-- **Fiber-equivalence invariance on a Zariski-open subset**: if over some algebraically closed
characteristic-zero field `K` there is an index bijection `e : ι₁ ≃ ι₂` and a nonempty
Zariski-open locus `W₀(y) ≠ 0` on which the fibers of `(D₁, N₁, Q₁)` at `y ∘ e` and
`(D₂, N₂, Q₂)` at `y` are in bijection, then `ratMapDegree N₁ Q₁ = ratMapDegree N₂ Q₂`. -/
theorem ratMapDegree_eq_of_fiber_equiv_on_open {ι₁ ι₂ K : Type*} [Finite ι₁] [Finite ι₂]
    [Field K] [CharZero K] [IsAlgClosed K]
    (D₁ : MvPolynomial ι₁ ℤ) (N₁ Q₁ : ι₁ → MvPolynomial ι₁ ℤ)
    (hD₁ : D₁.map (Int.castRingHom ℚ) ≠ 0)
    (hQ₁ : ∀ j, (Q₁ j).map (Int.castRingHom ℚ) ≠ 0)
    (D₂ : MvPolynomial ι₂ ℤ) (N₂ Q₂ : ι₂ → MvPolynomial ι₂ ℤ)
    (hD₂ : D₂.map (Int.castRingHom ℚ) ≠ 0)
    (hQ₂ : ∀ j, (Q₂ j).map (Int.castRingHom ℚ) ≠ 0)
    (e : ι₁ ≃ ι₂)
    (hopen : ∃ W₀ : MvPolynomial ι₂ K, W₀ ≠ 0 ∧
      ∀ y : ι₂ → K, MvPolynomial.eval y W₀ ≠ 0 →
        Nonempty (ratMapFiber K D₁ N₁ Q₁ (y ∘ e) ≃ ratMapFiber K D₂ N₂ Q₂ y)) :
    ratMapDegree N₁ Q₁ = ratMapDegree N₂ Q₂ := by
  classical
  have : Fintype ι₁ := Fintype.ofFinite ι₁
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  obtain ⟨W₁, hW₁0, hW₁⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq D₁ N₁ Q₁ hD₁ hQ₁
  obtain ⟨W₂, hW₂0, hW₂⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq D₂ N₂ Q₂ hD₂ hQ₂
  obtain ⟨W₀, hW₀0, hW₀⟩ := hopen
  let W₁' : MvPolynomial ι₂ K := (MvPolynomial.rename e W₁).map (algebraMap ℚ K)
  have hmap_inj : Function.Injective (MvPolynomial.map (algebraMap ℚ K) :
      MvPolynomial ι₂ ℚ → MvPolynomial ι₂ K) :=
    MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  have hW₁'0 : W₁' ≠ 0 := fun h0 ↦ by
    have h1 : MvPolynomial.rename e W₁ = 0 :=
      hmap_inj (h0.trans (map_zero (MvPolynomial.map (algebraMap ℚ K))).symm)
    exact hW₁0 (MvPolynomial.rename_injective e e.injective (h1.trans (map_zero _).symm))
  have hW₂K0 : W₂.map (algebraMap ℚ K) ≠ 0 := fun h0 ↦
    hW₂0 (hmap_inj (h0.trans (map_zero (MvPolynomial.map (algebraMap ℚ K))).symm))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero (mul_ne_zero hW₁'0 hW₂K0) hW₀0)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hy
  have hyW₁ : MvPolynomial.aeval (y ∘ e) W₁ ≠ 0 := by
    have h1 : MvPolynomial.eval y W₁' = MvPolynomial.aeval (y ∘ e) W₁ := by
      simp only [W₁', MvPolynomial.eval_map, ← MvPolynomial.aeval_def, MvPolynomial.aeval_rename]
    rw [← h1]; exact hy.1.1
  have hyW₂ : MvPolynomial.aeval y W₂ ≠ 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hy.1.2
  obtain ⟨eFib⟩ := hW₀ y hy.2
  rw [← (hW₁ K (y ∘ e) hyW₁).2.1, ← (hW₂ K y hyW₂).2.1, Set.ncard_congr' eFib]

/-- **Reindexing invariance**: relabeling variables and coordinates along an equivalence
`e : ι₁ ≃ ι₂` preserves `ratMapDegree`. -/
theorem ratMapDegree_reindex {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (e : ι₁ ≃ ι₂) (N Q : ι₁ → MvPolynomial ι₁ ℤ)
    (hQ : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0) :
    ratMapDegree (fun j ↦ MvPolynomial.rename e (N (e.symm j)))
      (fun j ↦ MvPolynomial.rename e (Q (e.symm j))) = ratMapDegree N Q := by
  have hQ' : ∀ j : ι₂, (MvPolynomial.rename e (Q (e.symm j))).map (Int.castRingHom ℚ) ≠ 0 := by
    intro j h0; rw [MvPolynomial.map_rename] at h0
    exact hQ (e.symm j) (MvPolynomial.rename_injective e e.injective (h0.trans (map_zero _).symm))
  symm
  refine ratMapDegree_eq_of_fiber_equiv_on_open (K := AlgebraicClosure ℚ)
    1 N Q (by simp) hQ
    1 (fun j ↦ MvPolynomial.rename e (N (e.symm j)))
      (fun j ↦ MvPolynomial.rename e (Q (e.symm j))) (by simp) hQ'
    e ⟨1, one_ne_zero, fun y _ ↦ ⟨{
      toFun := fun x ↦ ⟨x.1 ∘ e.symm, by
        refine ⟨by simp, fun j ↦ ?_⟩
        have hx := x.2.2 (e.symm j); simp only [MvPolynomial.aeval_rename]
        have hcomp : (x.1 ∘ e.symm) ∘ e = x.1 := by ext i; simp
        rw [hcomp]; simpa [Function.comp_apply] using hx⟩
      invFun := fun z ↦ ⟨z.1 ∘ e, by
        refine ⟨by simp, fun i ↦ ?_⟩
        have hz := z.2.2 (e i)
        simp only [MvPolynomial.aeval_rename, Equiv.symm_apply_apply] at hz; exact hz⟩
      left_inv := fun x ↦ Subtype.ext (by ext i; simp)
      right_inv := fun z ↦ Subtype.ext (by ext j; simp) }⟩⟩

/-- **Product rule for disjoint sums**: for rational maps `(N₁, Q₁)` on `ι₁` and `(N₂, Q₂)` on
`ι₂` with nonzero denominators over `ℚ`, the degree of their disjoint-sum product map on
`ι₁ ⊕ ι₂` equals `ratMapDegree N₁ Q₁ * ratMapDegree N₂ Q₂`. -/
theorem ratMapDegree_sum {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (N₁ Q₁ : ι₁ → MvPolynomial ι₁ ℤ) (N₂ Q₂ : ι₂ → MvPolynomial ι₂ ℤ)
    (hQ₁ : ∀ j, (Q₁ j).map (Int.castRingHom ℚ) ≠ 0)
    (hQ₂ : ∀ j, (Q₂ j).map (Int.castRingHom ℚ) ≠ 0) :
    ratMapDegree
        (Sum.elim (fun j ↦ MvPolynomial.rename Sum.inl (N₁ j))
          (fun j ↦ MvPolynomial.rename Sum.inr (N₂ j)))
        (Sum.elim (fun j ↦ MvPolynomial.rename Sum.inl (Q₁ j))
          (fun j ↦ MvPolynomial.rename Sum.inr (Q₂ j))) =
      ratMapDegree N₁ Q₁ * ratMapDegree N₂ Q₂ := by
  classical
  have : Fintype ι₁ := Fintype.ofFinite ι₁
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  let Nsum := Sum.elim (fun j ↦ MvPolynomial.rename Sum.inl (N₁ j))
    (fun j ↦ MvPolynomial.rename Sum.inr (N₂ j))
  let Qsum := Sum.elim (fun j ↦ MvPolynomial.rename Sum.inl (Q₁ j))
    (fun j ↦ MvPolynomial.rename Sum.inr (Q₂ j))
  have hQsum : ∀ j : ι₁ ⊕ ι₂, (Qsum j).map (Int.castRingHom ℚ) ≠ 0 := by
    rintro (j₁ | j₂) h0 <;> simp only [Qsum, Sum.elim_inl, Sum.elim_inr,
      MvPolynomial.map_rename] at h0
    · exact hQ₁ j₁ (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
        (h0.trans (map_zero _).symm))
    · exact hQ₂ j₂ (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
        (h0.trans (map_zero _).symm))
  let K := AlgebraicClosure ℚ
  obtain ⟨W₁, hW₁0, hW₁⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq (1 : MvPolynomial ι₁ ℤ) N₁ Q₁
    (by simp) hQ₁
  obtain ⟨W₂, hW₂0, hW₂⟩ := exists_zariskiOpen_ratMapFiber_ncard_eq (1 : MvPolynomial ι₂ ℤ) N₂ Q₂
    (by simp) hQ₂
  let Wprod : MvPolynomial (ι₁ ⊕ ι₂) K :=
    (MvPolynomial.rename Sum.inl W₁).map (algebraMap ℚ K) *
      (MvPolynomial.rename Sum.inr W₂).map (algebraMap ℚ K)
  have hWprod0 : Wprod ≠ 0 := by
    have hinj : Function.Injective (MvPolynomial.map (algebraMap ℚ K) :
        MvPolynomial (ι₁ ⊕ ι₂) ℚ → MvPolynomial (ι₁ ⊕ ι₂) K) :=
      MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    refine mul_ne_zero (fun h0 ↦ ?_) (fun h0 ↦ ?_)
    · have h1 := hinj (h0.trans (map_zero (MvPolynomial.map (algebraMap ℚ K))).symm)
      exact hW₁0 (MvPolynomial.rename_injective Sum.inl Sum.inl_injective
        (h1.trans (map_zero _).symm))
    · have h2 := hinj (h0.trans (map_zero (MvPolynomial.map (algebraMap ℚ K))).symm)
      exact hW₂0 (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
        (h2.trans (map_zero _).symm))
  refine ratMapDegree_eq_of_exists_zariskiOpen (K := K) 1 Nsum Qsum (by simp) hQsum
    ⟨Wprod, hWprod0, fun y hy ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hy
  have hy₁ : MvPolynomial.aeval (y ∘ Sum.inl) W₁ ≠ 0 := by
    have h1 : MvPolynomial.eval y ((MvPolynomial.rename Sum.inl W₁).map (algebraMap ℚ K)) =
        MvPolynomial.aeval (y ∘ Sum.inl) W₁ := by
      simp [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, MvPolynomial.aeval_rename]
    rw [← h1]; exact hy.1
  have hy₂ : MvPolynomial.aeval (y ∘ Sum.inr) W₂ ≠ 0 := by
    have h2 : MvPolynomial.eval y ((MvPolynomial.rename Sum.inr W₂).map (algebraMap ℚ K)) =
        MvPolynomial.aeval (y ∘ Sum.inr) W₂ := by
      simp [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, MvPolynomial.aeval_rename]
    rw [← h2]; exact hy.2
  obtain ⟨hfin₁, hcard₁, _⟩ := hW₁ K (y ∘ Sum.inl) hy₁
  obtain ⟨hfin₂, hcard₂, _⟩ := hW₂ K (y ∘ Sum.inr) hy₂
  let eProd : ratMapFiber K 1 Nsum Qsum y ≃
      (ratMapFiber K 1 N₁ Q₁ (y ∘ Sum.inl) ×ˢ ratMapFiber K 1 N₂ Q₂ (y ∘ Sum.inr)) :=
    { toFun := fun x ↦ ⟨(x.1 ∘ Sum.inl, x.1 ∘ Sum.inr),
        ⟨⟨by simp, fun j₁ ↦ by
            simpa [Nsum, Qsum, MvPolynomial.aeval_rename] using x.2.2 (.inl j₁)⟩,
         ⟨by simp, fun j₂ ↦ by
            simpa [Nsum, Qsum, MvPolynomial.aeval_rename] using x.2.2 (.inr j₂)⟩⟩⟩
      invFun := fun p ↦ ⟨Sum.elim p.1.1 p.1.2, by
        refine ⟨by simp, ?_⟩; rintro (j₁ | j₂)
        · simpa [Nsum, Qsum, MvPolynomial.aeval_rename, Function.comp_def] using p.2.1.2 j₁
        · simpa [Nsum, Qsum, MvPolynomial.aeval_rename, Function.comp_def] using p.2.2.2 j₂⟩
      left_inv := fun x ↦ Subtype.ext (by ext (i₁ | i₂) <;> rfl)
      right_inv := fun p ↦ Subtype.ext (by ext <;> rfl) }
  have hfinProd := hfin₁.prod hfin₂
  have hfinSum : (ratMapFiber K 1 Nsum Qsum y).Finite := by
    have : Finite (ratMapFiber K 1 N₁ Q₁ (y ∘ Sum.inl) ×ˢ
        ratMapFiber K 1 N₂ Q₂ (y ∘ Sum.inr)) := hfinProd.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ eProd.symm)
  exact ⟨hfinSum, by rw [Set.ncard_congr' eProd, Set.ncard_prod, hcard₁, hcard₂]⟩

/-- Positive witness on `Fin 2`: the identity rational map `(X_0, X_1)` has intrinsic degree `1`. -/
theorem ratMapDegree_identity_fin_two :
    ratMapDegree (fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ))
      (fun _ : Fin 2 ↦ (1 : MvPolynomial (Fin 2) ℤ)) = 1 := by
  refine ratMapDegree_eq_of_exists_zariskiOpen (K := AlgebraicClosure ℚ) 1 _ _
    (by simp) (fun _ ↦ by simp) ⟨1, one_ne_zero, fun y _ ↦ ?_⟩
  have hfib : ratMapFiber (AlgebraicClosure ℚ) 1
      (fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ))
      (fun _ : Fin 2 ↦ (1 : MvPolynomial (Fin 2) ℤ)) y = {y} := by
    ext x; simp [Set.mem_singleton_iff, funext_iff]
  rw [hfib]; exact ⟨Set.finite_singleton y, Set.ncard_singleton y⟩

/-- Negative witness on `Fin 2`: the constant rational map `(0, 0)` has intrinsic degree `0`. -/
theorem ratMapDegree_zero_fin_two :
    ratMapDegree (fun _ : Fin 2 ↦ (0 : MvPolynomial (Fin 2) ℤ))
      (fun _ : Fin 2 ↦ (1 : MvPolynomial (Fin 2) ℤ)) = 0 := by
  refine ratMapDegree_eq_zero_of_dependent_subset (J := Finset.univ) (V := ∅) (by decide) ?_
  intro j _; simp

end DegreeProperties

end Papers.arxiv_2310_07377
