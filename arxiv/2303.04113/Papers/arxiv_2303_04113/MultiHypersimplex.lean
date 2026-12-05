module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import Papers.arxiv_2303_04113.ElemSymmInterval
public import Papers.arxiv_2303_04113.WeightedMultiHypersimplex
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.RingTheory.Binomial

/-!
# Explicit Ehrhart Polynomial for Panhandle Weighted Multi-Hypersimplices

This module proves the rational generating function, alternating binomial expansion, canonical
Ehrhart polynomial `LatticePolytope.panhandleMultiHypersimplexEhrPoly`, and interval elementary
symmetric coefficient expansion for the weighted multi-hypersimplex
`\Delta_{k, (1^{(n-2)}, 2), c}`, along with concrete non-vacuity verification on
`\mathrm{Pan}_{2, 2, 4}`.

## Main declarations

- `LatticePolytope.ehrCount_panhandleBlockSizes_eq_coeff_powerSeries`,
  `LatticePolytope.ehrCount_panhandleBlockSizes_eq_sum_choose`:
  power-series generating function and 3-sum alternating binomial formula for
  `\mathrm{ehr}(\Delta_{k, (1^{(n-2)}, 2), c}, t)`.
- `LatticePolytope.panhandleMultiHypersimplexEhrPoly`,
  `LatticePolytope.eval_panhandleMultiHypersimplexEhrPoly_of_pos`,
  `LatticePolytope.eval_zero_panhandleMultiHypersimplexEhrPoly`,
  `LatticePolytope.eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount`,
  `LatticePolytope.isEhrhartPoly_panhandleMatroid_sub_two`,
  `LatticePolytope.hasEhrhartRationalSeries_panhandleBlockSizes_one`:
  canonical Ehrhart polynomial and exact agreement with `ehrCount` for all `t : ℕ`.
- `LatticePolytope.factorial_mul_panhandleMultiHypersimplexEhrPoly_eq`,
  `LatticePolytope.natDegree_panhandleMultiHypersimplexEhrPoly_le`,
  `LatticePolytope.factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_of_pos`,
  `LatticePolytope.factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_zero`:
  `(n - 1)!` polynomial expansion and explicit `t^m` (`1 ≤ m ≤ n - 1`) and `t^0` coefficient
  formulas in terms of `Combinatorics.elemSymmInterval` and `Combinatorics.subsetWeightCount`.
- `Matroid.panhandleMatroid_two_two_four_properties`:
  concrete non-vacuity check on `\mathrm{Pan}_{2, 2, 4}`.

## Source correspondence

In `main.tex`:

- Section 3 (`lines 334–347`):
  `LatticePolytope.ehrCount_panhandleBlockSizes_eq_coeff_powerSeries`,
  `LatticePolytope.ehrCount_panhandleBlockSizes_eq_sum_choose`,
  `LatticePolytope.panhandleMultiHypersimplexEhrPoly`,
  `LatticePolytope.eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount`,
  `LatticePolytope.isEhrhartPoly_panhandleMatroid_sub_two`,
  `LatticePolytope.factorial_mul_panhandleMultiHypersimplexEhrPoly_eq`,
  `LatticePolytope.factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_of_pos`,
  `LatticePolytope.factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Set Function Polynomial _root_.LatticePolytope _root_.Matroid
open scoped Pointwise

namespace LatticePolytope

section PanhandleMultiHypersimplex

open Combinatorics (elemSymmInterval elemSymmInterval_def elemSymmInterval_zero
  subsetWeightCount subsetWeightCount_def subsetWeightCount_eq_zero_of_gt subsetWeightCount_ones)

private lemma one_sub_X_pow_eq_geom_mul_aux (m : ℕ) :
    (1 - (Polynomial.X : ℚ[X]) ^ m) =
      (∑ j ∈ Finset.range m, (Polynomial.X : ℚ[X]) ^ j) * (1 - Polynomial.X) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ← ih]; ring

private lemma inv_factorial_mul_iterate_derivative_geom_aux (d M : ℕ) :
    Polynomial.C ((d.factorial : ℚ)⁻¹) *
      (Polynomial.derivative^[d]
        ((1 - Polynomial.X ^ (M + (d + 1)) : ℚ[X]) / (1 - Polynomial.X))) =
      ∑ j ∈ Finset.range (M + 1),
        Polynomial.C (((j + d).choose d : ℕ) : ℚ) * (Polynomial.X : ℚ[X]) ^ j := by
  have hne : (1 - Polynomial.X : ℚ[X]) ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_zero] at hc
    norm_num at hc
  have hdiv : ((1 - Polynomial.X ^ (M + (d + 1)) : ℚ[X]) / (1 - Polynomial.X)) =
      ∑ j ∈ Finset.range (M + (d + 1)), (Polynomial.X : ℚ[X]) ^ j := by
    rw [one_sub_X_pow_eq_geom_mul_aux, mul_div_cancel_right₀ _ hne]
  have hadd : ∀ p q : ℚ[X], Polynomial.derivative^[d] (p + q) =
      Polynomial.derivative^[d] p + Polynomial.derivative^[d] q := by
    intro p q; clear hne hdiv
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, Polynomial.derivative_add]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]),
      Polynomial.derivative^[d] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[d] (f i) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [hdiv, show M + (d + 1) = d + (M + 1) by omega, Finset.sum_range_add, hadd, hsum, hsum]
  have hlow : ∑ x ∈ Finset.range d,
      Polynomial.derivative^[d] ((Polynomial.X : ℚ[X]) ^ x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Polynomial.iterate_derivative_X_pow_eq_C_mul,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx), Nat.cast_zero, map_zero,
        zero_mul]
  rw [hlow, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, show d + j - d = j by omega, ← mul_assoc,
    ← Polynomial.C_mul, show d + j = j + d by omega]
  congr 2
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

private lemma deriv_geom_mul_one_sub_sq_powerSeries (M : ℕ) :
    ((∑ j ∈ Finset.range (M + 1),
        Polynomial.C ((j + 1 : ℕ) : ℚ) * (Polynomial.X : ℚ[X]) ^ j : ℚ[X]) : PowerSeries ℚ) *
      (1 - PowerSeries.X) ^ 2 =
      1 - PowerSeries.C ((M + 2 : ℕ) : ℚ) * PowerSeries.X ^ (M + 1) +
        PowerSeries.C ((M + 1 : ℕ) : ℚ) * PowerSeries.X ^ (M + 2) := by
  have hpoly :
      (∑ j ∈ Finset.range (M + 1),
        Polynomial.C ((j + 1 : ℕ) : ℚ) * (Polynomial.X : ℚ[X]) ^ j) *
        (1 - Polynomial.X) ^ 2 =
      1 - Polynomial.C ((M + 2 : ℕ) : ℚ) * Polynomial.X ^ (M + 1) +
        Polynomial.C ((M + 1 : ℕ) : ℚ) * Polynomial.X ^ (M + 2) := by
    induction M with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add,
        Nat.cast_one, map_one, one_mul, pow_one, Nat.cast_ofNat]
      rw [show (Polynomial.C (2 : ℚ) : ℚ[X]) = 2 from map_ofNat Polynomial.C 2]
      ring
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
      ring
  have hcoe := congr_arg (fun p : ℚ[X] ↦ (p : PowerSeries ℚ)) hpoly
  simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C] using hcoe

/-- **Power-series generating function formula** for
`\mathrm{ehr}(\Delta_{k, (1^{(n-2)}, 2), c}, t)` (`2 ≤ n`, `1 ≤ t`). -/
theorem ehrCount_panhandleBlockSizes_eq_coeff_powerSeries
    {k n t : ℕ} {c : Fin (n - 1) → ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (ehrCount (weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) c) t : ℚ) =
      PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val *
        ((∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1))) -
          PowerSeries.C ((c ⟨n - 2, by omega⟩ * t + 2 : ℕ) : ℚ) *
            PowerSeries.X ^ (c ⟨n - 2, by omega⟩ * t + 1) *
            (∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1))) +
          PowerSeries.C ((c ⟨n - 2, by omega⟩ * t + 1 : ℕ) : ℚ) *
            PowerSeries.X ^ (c ⟨n - 2, by omega⟩ * t + 2) *
            (∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1))))) := by
  rw [ehrCount_weightedMultiHypersimplex_eq_coeff_prod_deriv
    (sum_panhandleBlockSizes hn) (one_le_panhandleBlockSizes n) ht]
  let P : ℚ[X] := ∏ i : Fin (n - 1),
    Polynomial.C ((panhandleBlockSizes n i - 1).factorial : ℚ)⁻¹ *
      (Polynomial.derivative^[panhandleBlockSizes n i - 1]
        ((1 - Polynomial.X ^ (c i * t + panhandleBlockSizes n i)) / (1 - Polynomial.X)))
  change P.coeff (k * t) = _
  rw [← Polynomial.coeff_coe P (k * t)]
  suffices hser : (P : PowerSeries ℚ) * (1 - PowerSeries.X) ^ n =
      (∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1))) -
        PowerSeries.C ((c ⟨n - 2, by omega⟩ * t + 2 : ℕ) : ℚ) *
          PowerSeries.X ^ (c ⟨n - 2, by omega⟩ * t + 1) *
          (∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1))) +
        PowerSeries.C ((c ⟨n - 2, by omega⟩ * t + 1 : ℕ) : ℚ) *
          PowerSeries.X ^ (c ⟨n - 2, by omega⟩ * t + 2) *
          (∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1))) by
    have heq : (P : PowerSeries ℚ) = (PowerSeries.invOneSubPow ℚ n).val *
        ((P : PowerSeries ℚ) * (1 - PowerSeries.X) ^ n) := by
      have hinv : (PowerSeries.invOneSubPow ℚ n).val * (1 - PowerSeries.X) ^ n = 1 := by
        rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ n]
        exact Units.mul_inv (PowerSeries.invOneSubPow ℚ n)
      rw [← mul_assoc, mul_comm ((PowerSeries.invOneSubPow ℚ n).val) (P : PowerSeries ℚ),
        mul_assoc, hinv, mul_one]
    rw [heq, hser]
  let lastIdx : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hP_split : P =
      (∏ i : Fin (n - 2),
        ∑ j ∈ Finset.range (c ⟨i.val, by omega⟩ * t + 1), (Polynomial.X : ℚ[X]) ^ j) *
      (∑ j ∈ Finset.range (c lastIdx * t + 1),
        Polynomial.C ((j + 1 : ℕ) : ℚ) * (Polynomial.X : ℚ[X]) ^ j) := by
    dsimp only [P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), mul_comm]
    congr 1
    · refine Finset.prod_bij (fun (i : Fin (n - 1)) hi ↦ (⟨i.val, by
          have hne : i.val ≠ n - 2 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
          have := i.isLt; omega⟩ : Fin (n - 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin (n - 2) → ℕ) h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ by have hv := congr_arg Fin.val h; dsimp only [lastIdx] at hv; omega,
            Finset.mem_univ _⟩, rfl⟩)
        fun i hi ↦ ?_
      have hne : i.val ≠ n - 2 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      have hlt : i.val + 1 < n - 1 := by have := i.isLt; omega
      rw [panhandleBlockSizes_of_lt hlt,
        inv_factorial_mul_iterate_derivative_geom_aux 0 (c i * t)]
      simp
    · rw [panhandleBlockSizes_of_not_lt (by dsimp only [lastIdx]; omega),
        inv_factorial_mul_iterate_derivative_geom_aux 1 (c lastIdx * t)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.choose_one_right]
  have hn_split : (1 - PowerSeries.X : PowerSeries ℚ) ^ n =
      (1 - PowerSeries.X) ^ (n - 2) * (1 - PowerSeries.X) ^ 2 := by
    rw [← pow_add, show n - 2 + 2 = n by omega]
  have hinit_prod :
      ((∏ i : Fin (n - 2),
        ∑ j ∈ Finset.range (c ⟨i.val, by omega⟩ * t + 1), (Polynomial.X : ℚ[X]) ^ j : ℚ[X]) :
          PowerSeries ℚ) * (1 - PowerSeries.X) ^ (n - 2) =
      ∏ i : Fin (n - 2), (1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1)) := by
    change (Polynomial.coeToPowerSeries.ringHom (R := ℚ)
      (∏ i : Fin (n - 2),
        ∑ j ∈ Finset.range (c ⟨i.val, by omega⟩ * t + 1), (Polynomial.X : ℚ[X]) ^ j)) * _ = _
    rw [map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ))]
    have hpow_card : (1 - PowerSeries.X : PowerSeries ℚ) ^ (n - 2) =
        ∏ _i : Fin (n - 2), (1 - PowerSeries.X : PowerSeries ℚ) := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hpow_card, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hgeom := congr_arg (fun p : ℚ[X] ↦ (p : PowerSeries ℚ))
      (one_sub_X_pow_eq_geom_mul_aux (c ⟨i.val, by omega⟩ * t + 1)).symm
    change ((∑ j ∈ Finset.range (c ⟨i.val, by omega⟩ * t + 1), (Polynomial.X : ℚ[X]) ^ j : ℚ[X]) :
        PowerSeries ℚ) * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ (c ⟨i.val, by omega⟩ * t + 1)
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X] using hgeom
  rw [hP_split, Polynomial.coe_mul, hn_split,
    show ∀ a b u v : PowerSeries ℚ, (a * b) * (u * v) = (a * u) * (b * v) by intros; ring,
    hinit_prod, deriv_geom_mul_one_sub_sq_powerSeries (c lastIdx * t)]
  dsimp only [lastIdx]; ring

private lemma prod_one_sub_X_pow_eq_sum_powerset {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m → ℕ) :
    ∏ u : Fin m, (1 - (PowerSeries.X : PowerSeries R) ^ (e u)) =
      ∑ I : Finset (Fin m),
        PowerSeries.C ((-1 : R) ^ I.card) * PowerSeries.X ^ (∑ u ∈ I, e u) := by
  classical
  have hsub : ∀ u : Fin m,
      (1 - (PowerSeries.X : PowerSeries R) ^ (e u)) =
        1 + PowerSeries.C (-1 : R) * PowerSeries.X ^ (e u) := fun u ↦ by simp [sub_eq_add_neg]
  simp_rw [hsub]
  rw [Finset.prod_add]
  refine Finset.sum_bij (fun I _ ↦ Finset.univ \ I)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun I₁ _ I₂ _ h ↦ by
      ext x; have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not] at hx; exact hx)
    (fun J _ ↦ ⟨Finset.univ \ J, Finset.mem_powerset.mpr (Finset.subset_univ _), by ext x; simp⟩)
    fun I _ ↦ ?_
  simp only [Finset.prod_const_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
    ← map_pow, Finset.prod_pow_eq_pow_sum]

private lemma coeff_invOneSubPow_mul_X_pow_eq_ringChoose {d N E : ℕ} (hE : E ≤ N + d) :
    PowerSeries.coeff N ((PowerSeries.invOneSubPow ℚ (d + 1)).val * PowerSeries.X ^ E) =
      ((Ring.choose ((N : ℤ) - (E : ℤ) + (d : ℤ)) d : ℤ) : ℚ) := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs with hEN
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show (N : ℤ) - (E : ℤ) + (d : ℤ) = (((d + (N - E) : ℕ) : ℤ)) by omega,
      Ring.choose_natCast]; norm_cast
  · have hlt : N + d - E < d := by omega
    rw [show (N : ℤ) - (E : ℤ) + (d : ℤ) = (((N + d - E : ℕ) : ℤ)) by omega,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt]; simp

private lemma sum_subsets_filter_eq_sum_subsetWeightCount {R : Type*} [AddCommGroup R]
    {m B : ℕ} (cInit : Fin m → ℕ) (hc : ∀ u, 1 ≤ cInit u) (K : ℕ) (hBK : B ≤ K)
    (F : ℕ → ℕ → R) :
    (∑ I : Finset (Fin m) with ∑ u ∈ I, cInit u < B, F I.card (∑ u ∈ I, cInit u)) =
      ∑ i ∈ Finset.range K, ∑ v ∈ Finset.range B, (subsetWeightCount cInit i v) • F i v := by
  classical
  let S := Finset.univ.filter fun I : Finset (Fin m) ↦ ∑ u ∈ I, cInit u < B
  have hmaps : ∀ I ∈ S, (I.card, ∑ u ∈ I, cInit u) ∈ Finset.range K ×ˢ Finset.range B := by
    intro I hI
    have hv : ∑ u ∈ I, cInit u < B := (Finset.mem_filter.mp hI).2
    have hcard_le : I.card ≤ ∑ u ∈ I, cInit u :=
      (by simp : I.card = ∑ _u ∈ I, 1).trans_le (Finset.sum_le_sum fun u _ ↦ hc u)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hv⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hvB : v < B := Finset.mem_range.mp hv
  have hfib : S.filter (fun I ↦ (I.card, ∑ u ∈ I, cInit u) = (i, v)) =
      ((Finset.univ : Finset (Fin m)).powersetCard i).filter (fun I ↦ ∑ u ∈ I, cInit u = v) := by
    ext I
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, Prod.mk.injEq]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ hvB, h1, h2⟩⟩
  rw [Finset.sum_congr hfib fun I hI ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hI
    rw [(Finset.mem_powersetCard.mp h1).2, h2],
    Finset.sum_const, ← subsetWeightCount_def]

/-- **Explicit 3-sum alternating binomial formula** for
`\mathrm{ehr}(\Delta_{k, (1^{(n-2)}, 2), c}, t)` when `2 ≤ n`, `1 ≤ k`, `∀ i, 1 ≤ c i`, and
`1 ≤ t`. -/
theorem ehrCount_panhandleBlockSizes_eq_sum_choose
    {k n t : ℕ} {c : Fin (n - 1) → ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hc : ∀ i, 1 ≤ c i) (ht : 1 ≤ t) :
    (ehrCount (weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) c) t : ℤ) =
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range k,
          (((k - v) * t + (n - 1) - i).choose (n - 1) : ℤ) *
            (subsetWeightCount (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) i v : ℤ)) -
      ((c ⟨n - 2, by omega⟩ * t + 2 : ℕ) : ℤ) *
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - c ⟨n - 2, by omega⟩),
            (((k - v - c ⟨n - 2, by omega⟩) * t + (n - 1) - (i + 1)).choose (n - 1) : ℤ) *
              (subsetWeightCount (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) i v : ℤ)) +
      ((c ⟨n - 2, by omega⟩ * t + 1 : ℕ) : ℤ) *
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - c ⟨n - 2, by omega⟩),
            (((k - v - c ⟨n - 2, by omega⟩) * t + (n - 1) - (i + 2)).choose (n - 1) : ℤ) *
              (subsetWeightCount (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) i v : ℤ)) := by
  classical
  let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
  let cLast : ℕ := c ⟨n - 2, by omega⟩
  have hcInit : ∀ u, 1 ≤ cInit u := fun u ↦ hc ⟨u.val, by omega⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ehrCount_panhandleBlockSizes_eq_coeff_powerSeries hn ht]
  change PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val *
    ((∏ u : Fin (n - 2), (1 - PowerSeries.X ^ (cInit u * t + 1))) -
      PowerSeries.C ((cLast * t + 2 : ℕ) : ℚ) * PowerSeries.X ^ (cLast * t + 1) *
        (∏ u : Fin (n - 2), (1 - PowerSeries.X ^ (cInit u * t + 1))) +
      PowerSeries.C ((cLast * t + 1 : ℕ) : ℚ) * PowerSeries.X ^ (cLast * t + 2) *
        (∏ u : Fin (n - 2), (1 - PowerSeries.X ^ (cInit u * t + 1))))) = _
  rw [prod_one_sub_X_pow_eq_sum_powerset, mul_add, mul_sub, map_add, map_sub]
  have hexp : ∀ I : Finset (Fin (n - 2)),
      ∑ u ∈ I, (cInit u * t + 1) = (∑ u ∈ I, cInit u) * t + I.card := fun I ↦ by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_one]
  simp_rw [hexp]
  have hn_succ : n = (n - 1) + 1 := by omega
  have hshift_all : ∀ (offset s B : ℕ) (hB : B ≤ k)
      (hOff : 0 < B → offset + B = k) (hk_le_off : B = 0 → k ≤ offset) (hB0_s : B = 0 → 1 ≤ s)
      (hs_le : ∀ I : Finset (Fin (n - 2)), ∑ u ∈ I, cInit u < B →
        (offset + ∑ u ∈ I, cInit u) * t + I.card + s ≤ k * t + (n - 1)),
      PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val *
        (PowerSeries.X ^ (offset * t + s) *
          ∑ I : Finset (Fin (n - 2)),
            PowerSeries.C ((-1 : ℚ) ^ I.card) *
              PowerSeries.X ^ ((∑ u ∈ I, cInit u) * t + I.card))) =
        ∑ i ∈ Finset.range k, (-1 : ℚ) ^ i *
          ∑ v ∈ Finset.range B,
            (((k - v - offset) * t + (n - 1) - (i + s)).choose (n - 1) : ℚ) *
              (subsetWeightCount cInit i v : ℚ) := by
    intro offset s B hB hOff hk_le_off hB0_s hs_le
    rw [Finset.mul_sum, Finset.mul_sum, map_sum]
    have hfilter :
        (∑ I : Finset (Fin (n - 2)),
          PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val *
            (PowerSeries.X ^ (offset * t + s) *
              (PowerSeries.C ((-1 : ℚ) ^ I.card) *
                PowerSeries.X ^ ((∑ u ∈ I, cInit u) * t + I.card))))) =
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n - 2)) ↦ ∑ u ∈ I, cInit u < B),
          (-1 : ℚ) ^ I.card * (((k - ∑ u ∈ I, cInit u - offset) * t + (n - 1) -
            (I.card + s)).choose (n - 1) : ℚ) := by
      have hpow_comb : ∀ I : Finset (Fin (n - 2)),
          (PowerSeries.X : PowerSeries ℚ) ^ (offset * t + s) *
            (PowerSeries.C ((-1 : ℚ) ^ I.card) *
              PowerSeries.X ^ ((∑ u ∈ I, cInit u) * t + I.card)) =
            PowerSeries.C ((-1 : ℚ) ^ I.card) *
              PowerSeries.X ^ ((offset + ∑ u ∈ I, cInit u) * t + (I.card + s)) := fun I ↦ by
        rw [mul_left_comm, ← pow_add]; congr 2; ring
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun I : Finset (Fin (n - 2)) ↦ ∑ u ∈ I, cInit u < B) Finset.univ)]
      · refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hv : ∑ u ∈ I, cInit u < B := (Finset.mem_filter.mp hI).2
        have hI_le : I.card ≤ n - 2 := I.card_le_univ.trans_eq (Fintype.card_fin _)
        have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hv
        have hOffEq : offset + B = k := hOff hBpos
        rw [hpow_comb, mul_left_comm, PowerSeries.coeff_C_mul]
        congr 1
        rw [show PowerSeries.invOneSubPow ℚ n = PowerSeries.invOneSubPow ℚ ((n - 1) + 1) by
          rw [← hn_succ]]
        rw [coeff_invOneSubPow_mul_X_pow_eq_ringChoose (by have := hs_le I hv; omega)]
        have harg : ((k * t : ℕ) : ℤ) -
            ((((offset + ∑ u ∈ I, cInit u) * t + (I.card + s) : ℕ) : ℤ)) +
            ((n - 1 : ℕ) : ℤ) =
            ((((k - ∑ u ∈ I, cInit u - offset) * t + (n - 1) - (I.card + s) : ℕ) : ℤ)) := by
          have hsub_eq : k - ∑ u ∈ I, cInit u - offset = k - (offset + ∑ u ∈ I, cInit u) := by omega
          rw [hsub_eq, Nat.sub_mul]
          have hvt : (offset + ∑ u ∈ I, cInit u) * t ≤ k * t :=
            Nat.mul_le_mul_right t (by omega)
          have hle_hs := hs_le I hv
          omega
        rw [harg, Ring.choose_natCast]; norm_cast
      · intro I _ hnot
        have hv : B ≤ ∑ u ∈ I, cInit u := le_of_not_gt fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h⟩)
        have hkt_lt : k * t < (offset + ∑ u ∈ I, cInit u) * t + (I.card + s) := by
          by_cases hB0 : B = 0
          · have hkoff : k ≤ offset := hk_le_off hB0
            have hspos : 1 ≤ s := hB0_s hB0
            have hle_mul : k * t ≤ (offset + ∑ u ∈ I, cInit u) * t :=
              Nat.mul_le_mul_right t (hkoff.trans (Nat.le_add_right _ _))
            omega
          · have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
            have hOffEq : offset + B = k := hOff hBpos
            have hle_mul : k * t ≤ (offset + ∑ u ∈ I, cInit u) * t :=
              Nat.mul_le_mul_right t (by omega)
            have hI_ne : I ≠ ∅ := fun h ↦ by subst h; simp at hv; omega
            have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI_ne)
            have hk_lt : k * t < (offset + ∑ u ∈ I, cInit u) * t + I.card :=
              lt_of_le_of_lt hle_mul (Nat.lt_add_of_pos_right hI_pos)
            exact lt_of_lt_of_le hk_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        rw [hpow_comb, mul_left_comm, PowerSeries.coeff_C_mul, mul_comm _ (PowerSeries.X ^ _),
          PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hkt_lt), mul_zero]
    rw [hfilter, sum_subsets_filter_eq_sum_subsetWeightCount cInit hcInit k hB
      (fun i v ↦ (-1 : ℚ) ^ i * (((k - v - offset) * t + (n - 1) - (i + s)).choose (n - 1) : ℚ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [nsmul_eq_mul]; ring
  have h1 := hshift_all 0 0 k le_rfl (fun _ ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)
    (fun I hv ↦ by
      have hI_le : I.card ≤ n - 2 := I.card_le_univ.trans_eq (Fintype.card_fin _)
      have hle : (∑ u ∈ I, cInit u + 1) * t ≤ k * t := Nat.mul_le_mul_right t hv
      rw [Nat.add_mul, one_mul] at hle
      have hsum_le : (0 + ∑ u ∈ I, cInit u) * t + t ≤ k * t := by simpa only [zero_add] using hle
      have hcard_le : I.card + 0 ≤ n - 1 := by omega
      omega)
  simp only [zero_mul, Nat.sub_zero, add_zero, pow_zero, one_mul] at h1
  have hpull : ∀ (a : ℚ) (S₁ S₂ : PowerSeries ℚ),
      PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val *
        (PowerSeries.C a * S₁ * S₂)) =
        a * PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val * (S₁ * S₂)) :=
    fun a S₁ S₂ ↦ by
      rw [show (PowerSeries.invOneSubPow ℚ n).val * (PowerSeries.C a * S₁ * S₂) =
        PowerSeries.C a * ((PowerSeries.invOneSubPow ℚ n).val * (S₁ * S₂)) by ring,
        PowerSeries.coeff_C_mul]
  rw [h1, hpull ((cLast * t + 2 : ℕ) : ℚ), hpull ((cLast * t + 1 : ℕ) : ℚ),
    hshift_all cLast 1 (k - cLast) (Nat.sub_le k cLast) (fun h ↦ by omega)
      (fun h ↦ by omega) (fun _ ↦ le_rfl)
      (fun I hv ↦ by
        have hI_le : I.card ≤ n - 2 := I.card_le_univ.trans_eq (Fintype.card_fin _)
        have hle : (cLast + ∑ u ∈ I, cInit u + 1) * t ≤ k * t := Nat.mul_le_mul_right t (by omega)
        rw [Nat.add_mul, one_mul] at hle; omega),
    hshift_all cLast 2 (k - cLast) (Nat.sub_le k cLast) (fun h ↦ by omega)
      (fun h ↦ by omega) (fun _ ↦ by omega)
      (fun I hv ↦ by
        have hI_le : I.card ≤ n - 2 := I.card_le_univ.trans_eq (Fintype.card_fin _)
        have hle : (cLast + ∑ u ∈ I, cInit u + 1) * t ≤ k * t := Nat.mul_le_mul_right t (by omega)
        rw [Nat.add_mul, one_mul] at hle; omega)]
  push_cast; rfl

/-- Linear binomial polynomial `((u * X + s) choose d)` over `ℝ[X]`. -/
noncomputable def binomLinearPoly (d u : ℕ) (s : ℤ) : ℝ[X] :=
  Polynomial.C ((d.factorial : ℝ)⁻¹) *
    ∏ r ∈ Finset.range d,
      (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ))

private lemma descPochhammer_smeval_eq_prod_range (z : ℤ) :
    ∀ d : ℕ, (descPochhammer ℤ d).smeval z = ∏ r ∈ Finset.range d, (z - (r : ℤ))
  | 0 => by simp
  | d + 1 => by
    rw [descPochhammer_succ_right, smeval_mul, descPochhammer_smeval_eq_prod_range z d,
      Finset.prod_range_succ, smeval_sub, smeval_X, smeval_natCast]; simp

private lemma eval_binomLinearPoly_nat (d u : ℕ) (s : ℤ) (t : ℕ) :
    (binomLinearPoly d u s).eval (t : ℝ) =
      ((Ring.choose ((u : ℤ) * (t : ℤ) + s) d : ℤ) : ℝ) := by
  rw [binomLinearPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod :
      (∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ)).eval (t : ℝ)) =
      (((∏ r ∈ Finset.range d, (((u : ℤ) * (t : ℤ) + s) - (r : ℤ))) : ℤ) : ℝ) := by
    rw [Int.cast_prod]; exact Finset.prod_congr rfl fun r _ ↦ by simp; ring
  rw [hprod, ← descPochhammer_smeval_eq_prod_range, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

private lemma factorial_mul_binomLinearPoly_eq_sum_elemSymmInterval
    {d : ℕ} (hd : 1 ≤ d) (u : ℕ) (s : ℤ) :
    Polynomial.C (d.factorial : ℝ) * binomLinearPoly d u s =
      ∑ m ∈ Finset.range (d + 1),
        Polynomial.X ^ m *
          Polynomial.C (((u ^ m : ℕ) : ℝ) *
            (elemSymmInterval (d - m) (s - (d : ℤ) + 1) s : ℝ)) := by
  classical
  rw [binomLinearPoly, ← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), map_one, one_mul]
  let a : ℤ := s - (d : ℤ) + 1
  have hrefl := Finset.prod_range_reflect
    (fun r : ℕ ↦ Polynomial.C (u : ℝ) * Polynomial.X +
      Polynomial.C ((a + (r : ℤ) : ℤ) : ℝ)) d
  have hprod_eq :
      (∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ))) =
      ∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((a + (r : ℤ) : ℤ) : ℝ)) := by
    rw [← hrefl]; refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp hr; congr 2
    have : (a + (((d - 1 - r : ℕ) : ℤ)) : ℤ) = s - (r : ℤ) := by dsimp only [a]; omega
    exact_mod_cast this.symm
  rw [hprod_eq, Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (d + 1)) (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans_eq (Finset.card_range d))))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hfilt : (Finset.range d).powerset.filter (fun S ↦ S.card = m) =
      (Finset.range d).powersetCard m := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [hfilt]
  have hinner : ∀ S ∈ (Finset.range d).powersetCard m,
      (∏ _x ∈ S, Polynomial.C (u : ℝ) * Polynomial.X) *
        (∏ x ∈ Finset.range d \ S, Polynomial.C ((a + (x : ℤ) : ℤ) : ℝ)) =
      Polynomial.X ^ m *
        Polynomial.C (((u ^ m : ℕ) : ℝ) *
          (((∏ x ∈ Finset.range d \ S, (a + (x : ℤ))) : ℤ) : ℝ)) := fun S hS ↦ by
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.prod_const, hScard, mul_pow, ← Polynomial.C_pow, ← map_prod Polynomial.C]
    push_cast
    rw [mul_comm (Polynomial.C ((u : ℝ) ^ m)), mul_assoc (Polynomial.X ^ m), ← Polynomial.C_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← map_sum Polynomial.C, ← Finset.mul_sum]
  congr 2
  rw [elemSymmInterval_def, Int.cast_sum]
  let shiftEmb : ℕ ↪ ℤ :=
    ⟨fun r ↦ a + (r : ℤ), fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)⟩
  have himg_range : (Finset.range d).map shiftEmb = Finset.Icc a s := by
    ext z; simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
    refine ⟨fun ⟨r, hr, hzr⟩ ↦ ?_, fun ⟨haz, hzs⟩ ↦ ?_⟩
    · change a + (r : ℤ) = z at hzr; dsimp only [a] at hzr; omega
    · refine ⟨(z - a).toNat, by dsimp only [a] at haz ⊢; omega, ?_⟩
      change a + ((z - a).toNat : ℤ) = z
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr haz), add_sub_cancel]
  rw [show (∑ i ∈ (Finset.range d).powersetCard m,
        (((∏ x ∈ Finset.range d \ i, (a + (x : ℤ))) : ℤ) : ℝ)) =
      (((∑ S ∈ (Finset.range d).powersetCard m,
        ∏ x ∈ Finset.range d \ S, (a + (x : ℤ)) : ℤ) : ℝ)) by push_cast; rfl,
    show (∑ x ∈ (Finset.Icc (s - (d : ℤ) + 1) s).powersetCard (d - m),
        ((∏ j ∈ x, j : ℤ) : ℝ)) =
      (((∑ T ∈ (Finset.Icc a s).powersetCard (d - m), ∏ j ∈ T, j : ℤ) : ℝ)) by push_cast; rfl]
  congr 1
  rw [show (∑ S ∈ (Finset.range d).powersetCard m, ∏ x ∈ Finset.range d \ S, (a + (x : ℤ))) =
      ∑ T ∈ (Finset.Icc a s).powersetCard (d - m), ∏ j ∈ T, j from
    Finset.sum_bij (fun S _ ↦ (Finset.range d \ S).map shiftEmb)
      (fun S hS ↦ by
        obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
        exact Finset.mem_powersetCard.mpr ⟨by
          rw [← himg_range]; exact Finset.map_subset_map.mpr Finset.sdiff_subset,
          by rw [Finset.card_map, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub,
            Finset.card_range, hScard]⟩)
      (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
        obtain ⟨hS₁sub, _⟩ := Finset.mem_powersetCard.mp hS₁
        obtain ⟨hS₂sub, _⟩ := Finset.mem_powersetCard.mp hS₂
        have hsdiff : Finset.range d \ S₁ = Finset.range d \ S₂ := Finset.map_inj.mp hEq
        rw [← Finset.sdiff_sdiff_eq_self hS₁sub, hsdiff, Finset.sdiff_sdiff_eq_self hS₂sub])
      (fun T hT ↦ by
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT; rw [← himg_range] at hTsub
        let U : Finset ℕ := (Finset.range d).filter fun r ↦ shiftEmb r ∈ T
        have hUmap : U.map shiftEmb = T := by
          ext z; simp only [U, Finset.mem_map, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨r, ⟨_, hrT⟩, hrz⟩ ↦ hrz ▸ hrT, fun hzT ↦ by
            obtain ⟨r, hr, hrz⟩ := Finset.mem_map.mp (hTsub hzT)
            exact ⟨r, ⟨Finset.mem_range.mp hr, hrz ▸ hzT⟩, hrz⟩⟩
        have hUsub : U ⊆ Finset.range d := Finset.filter_subset _ _
        have hUcard : U.card = d - m := by rw [← Finset.card_map shiftEmb, hUmap, hTcard]
        refine ⟨Finset.range d \ U, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub, Finset.card_range, hUcard]
          have hUle : U.card ≤ d := hUcard ▸ Nat.sub_le d m; omega
        · rw [Finset.sdiff_sdiff_eq_self hUsub, hUmap])
      (fun S _ ↦ by rw [Finset.prod_map]; rfl)]

/-- **Canonical Ehrhart polynomial** `panhandleMultiHypersimplexEhrPoly k n c : ℝ[X]` of the
weighted multi-hypersimplex `\Delta_{k, (1^{(n-2)}, 2), c}`. -/
noncomputable def panhandleMultiHypersimplexEhrPoly (k n : ℕ)
    (c : Fin (n - 1) → ℕ) : ℝ[X] :=
  if hn : 2 ≤ n then
    let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
    let cLast : ℕ := c ⟨n - 2, by omega⟩
    (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
      ∑ v ∈ Finset.range k,
        Polynomial.C (subsetWeightCount cInit i v : ℝ) *
          binomLinearPoly (n - 1) (k - v) ((n : ℤ) - 1 - (i : ℤ))) -
    (Polynomial.C (cLast : ℝ) * Polynomial.X + 2) *
      (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
        ∑ v ∈ Finset.range (k - cLast),
          Polynomial.C (subsetWeightCount cInit i v : ℝ) *
            binomLinearPoly (n - 1) (k - v - cLast) ((n : ℤ) - 2 - (i : ℤ))) +
    (Polynomial.C (cLast : ℝ) * Polynomial.X + 1) *
      (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
        ∑ v ∈ Finset.range (k - cLast),
          Polynomial.C (subsetWeightCount cInit i v : ℝ) *
            binomLinearPoly (n - 1) (k - v - cLast) ((n : ℤ) - 3 - (i : ℤ)))
  else 0

/-- Definitional unfolding of `LatticePolytope.panhandleMultiHypersimplexEhrPoly` for `2 ≤ n`. -/
theorem panhandleMultiHypersimplexEhrPoly_def (k : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (n - 1) → ℕ) :
    panhandleMultiHypersimplexEhrPoly k n c =
      (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
        ∑ v ∈ Finset.range k,
          Polynomial.C (subsetWeightCount (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) i v : ℝ) *
            binomLinearPoly (n - 1) (k - v) ((n : ℤ) - 1 - (i : ℤ))) -
      (Polynomial.C (c ⟨n - 2, by omega⟩ : ℝ) * Polynomial.X + 2) *
        (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
          ∑ v ∈ Finset.range (k - c ⟨n - 2, by omega⟩),
            Polynomial.C (subsetWeightCount (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) i v : ℝ) *
              binomLinearPoly (n - 1) (k - v - c ⟨n - 2, by omega⟩) ((n : ℤ) - 2 - (i : ℤ))) +
      (Polynomial.C (c ⟨n - 2, by omega⟩ : ℝ) * Polynomial.X + 1) *
        (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
          ∑ v ∈ Finset.range (k - c ⟨n - 2, by omega⟩),
            Polynomial.C (subsetWeightCount (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) i v : ℝ) *
              binomLinearPoly (n - 1) (k - v - c ⟨n - 2, by omega⟩)
                ((n : ℤ) - 3 - (i : ℤ))) :=
  dite_eq_left hn

/-- For `2 ≤ n`, `1 ≤ k`, `∀ i, 1 ≤ c i`, and `1 ≤ t`, evaluating
`LatticePolytope.panhandleMultiHypersimplexEhrPoly k n c` at `t` gives
`LatticePolytope.ehrCount (weightedMultiHypersimplex k (panhandleBlockSizes n) c) t`. -/
theorem eval_panhandleMultiHypersimplexEhrPoly_of_pos
    {k n t : ℕ} {c : Fin (n - 1) → ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hc : ∀ i, 1 ≤ c i) (ht : 1 ≤ t) :
    (panhandleMultiHypersimplexEhrPoly k n c).eval (t : ℝ) =
      (ehrCount (weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) c) t : ℝ) := by
  let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
  let cLast : ℕ := c ⟨n - 2, by omega⟩
  have hehr := congr_arg (Int.cast (R := ℝ))
    (ehrCount_panhandleBlockSizes_eq_sum_choose (k := k) hn hk hc ht)
  rw [Int.cast_natCast] at hehr
  rw [hehr, panhandleMultiHypersimplexEhrPoly_def k hn c]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    eval_binomLinearPoly_nat]
  have hmatch : ∀ (B : ℕ) (uF : ℕ → ℕ) (sOff : ℕ) (hsOff : 1 ≤ sOff) (hs3 : sOff ≤ 3)
      (hB : ∀ v ∈ Finset.range B, 1 ≤ uF v),
      (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
        ∑ v ∈ Finset.range B, (subsetWeightCount cInit i v : ℝ) *
          ((Ring.choose ((uF v : ℤ) * (t : ℤ) + ((n : ℤ) - (sOff : ℤ) - (i : ℤ))) (n - 1) : ℤ) :
            ℝ)) =
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
        ∑ v ∈ Finset.range B,
          (((uF v * t + (n - 1) - (i + (sOff - 1))).choose (n - 1) : ℤ) : ℝ) *
            (subsetWeightCount cInit i v : ℝ) := fun B uF sOff hsOff hs3 hB ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
    by_cases hi : i ≤ n - 2
    · have hu_pos : 1 ≤ uF v * t := Nat.mul_pos (hB v hv) ht
      have harg : (((uF v : ℕ) : ℤ) * (t : ℤ) + ((n : ℤ) - (sOff : ℤ) - (i : ℤ))) =
          ((((uF v * t + (n - 1) - (i + (sOff - 1)) : ℕ) : ℤ))) := by omega
      rw [harg, Ring.choose_natCast, mul_comm]
    · rw [subsetWeightCount_eq_zero_of_gt cInit (by omega)]; simp
  simp only [Polynomial.eval_one]
  push_cast
  have hm1 := hmatch k (fun v ↦ k - v) 1 le_rfl (by omega) (fun v hv ↦ by
    have := Finset.mem_range.mp hv; omega)
  have hm2 := hmatch (k - cLast) (fun v ↦ k - v - cLast) 2 (by omega) (by omega) (fun v hv ↦ by
    have := Finset.mem_range.mp hv; omega)
  have hm3 := hmatch (k - cLast) (fun v ↦ k - v - cLast) 3 (by omega) le_rfl (fun v hv ↦ by
    have := Finset.mem_range.mp hv; omega)
  norm_num at hm1 hm2 hm3
  change (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * ∑ v ∈ Finset.range k,
      (subsetWeightCount cInit i v : ℝ) *
        ((Ring.choose ((k - v : ℕ) * (t : ℤ) + ((n : ℤ) - 1 - (i : ℤ))) (n - 1) : ℤ) : ℝ)) -
    ((cLast : ℝ) * (t : ℝ) + 2) * (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
      ∑ v ∈ Finset.range (k - cLast), (subsetWeightCount cInit i v : ℝ) *
        ((Ring.choose ((k - v - cLast : ℕ) * (t : ℤ) + ((n : ℤ) - 2 - (i : ℤ))) (n - 1) : ℤ) :
          ℝ)) +
    ((cLast : ℝ) * (t : ℝ) + 1) * (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
      ∑ v ∈ Finset.range (k - cLast), (subsetWeightCount cInit i v : ℝ) *
        ((Ring.choose ((k - v - cLast : ℕ) * (t : ℤ) + ((n : ℤ) - 3 - (i : ℤ))) (n - 1) : ℤ) :
          ℝ)) = _
  rw [hm1, hm2, hm3]

/-- When `2 ≤ n`, `1 ≤ k`, and `k ≤ ∑ i, c i`, evaluating
`LatticePolytope.panhandleMultiHypersimplexEhrPoly k n c` at `0` yields `1`. -/
theorem eval_zero_panhandleMultiHypersimplexEhrPoly
    {k n : ℕ} {c : Fin (n - 1) → ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hk_le : k ≤ ∑ i : Fin (n - 1), c i) :
    (panhandleMultiHypersimplexEhrPoly k n c).eval 0 = 1 := by
  classical
  let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
  let cLast : ℕ := c ⟨n - 2, by omega⟩
  have hsum_c : (∑ u : Fin (n - 2), cInit u) + cLast = ∑ j : Fin (n - 1), c j := by
    let lastIdx : Fin (n - 1) := ⟨n - 2, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ lastIdx), add_comm]
    congr 1
    refine Finset.sum_bij (fun (u : Fin (n - 2)) _ ↦ (⟨u.val, by omega⟩ : Fin (n - 1)))
      (fun u _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ by have hv := congr_arg Fin.val h; dsimp only [lastIdx] at hv; omega,
          Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin (n - 1) → ℕ) h))
      (fun j hj ↦ ⟨⟨j.val, by
        have hne : j.val ≠ n - 2 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        have := j.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [panhandleMultiHypersimplexEhrPoly_def k hn c]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, mul_zero, zero_add]
  change _ - _ + _ = 1
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num]
  simp_rw [eval_binomLinearPoly_nat, Nat.cast_zero, mul_zero, zero_add]
  have hs1 :
      (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
        ∑ v ∈ Finset.range k, (subsetWeightCount cInit i v : ℝ) *
          ((Ring.choose ((n : ℤ) - 1 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
      rw [Finset.sum_eq_single 0]
      · have h00 : subsetWeightCount cInit 0 0 = 1 := by
          rw [subsetWeightCount_def, Finset.powersetCard_zero, Finset.filter_singleton,
            Finset.sum_empty, ite_eq_left rfl, Finset.card_singleton]
        rw [h00, show (n : ℤ) - 1 = (((n - 1 : ℕ) : ℤ)) by omega, Ring.choose_natCast,
          Nat.choose_self]
        simp
      · intro v _ hv0
        have h0v : subsetWeightCount cInit 0 v = 0 := by
          rw [subsetWeightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro I hI hsum
          rw [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hI).2, Finset.sum_empty] at hsum
          exact hv0 hsum.symm
        simp [h0v]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hk) h
    · intro i _ hi0
      suffices hinner : (∑ v ∈ Finset.range k, (subsetWeightCount cInit i v : ℝ) *
          ((Ring.choose ((n : ℤ) - 1 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 0 by rw [hinner, mul_zero]
      by_cases hi : i ≤ n - 2
      · rw [show (n : ℤ) - 1 - (i : ℤ) = (((n - 1 - i : ℕ) : ℤ)) by omega, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [subsetWeightCount_eq_zero_of_gt cInit (by omega)]; simp
    · exact fun h ↦ absurd (Finset.mem_range.mpr hk) h
  have hs2 :
      (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
        ∑ v ∈ Finset.range (k - cLast), (subsetWeightCount cInit i v : ℝ) *
          ((Ring.choose ((n : ℤ) - 2 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    suffices hinner : (∑ v ∈ Finset.range (k - cLast), (subsetWeightCount cInit i v : ℝ) *
        ((Ring.choose ((n : ℤ) - 2 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 0 by rw [hinner, mul_zero]
    by_cases hi : i ≤ n - 2
    · rw [show (n : ℤ) - 2 - (i : ℤ) = (((n - 2 - i : ℕ) : ℤ)) by omega, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [subsetWeightCount_eq_zero_of_gt cInit (by omega)]; simp
  have hs3 :
      (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
        ∑ v ∈ Finset.range (k - cLast), (subsetWeightCount cInit i v : ℝ) *
          ((Ring.choose ((n : ℤ) - 3 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    suffices hinner : (∑ v ∈ Finset.range (k - cLast), (subsetWeightCount cInit i v : ℝ) *
        ((Ring.choose ((n : ℤ) - 3 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 0 by rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    by_cases hcnt : subsetWeightCount cInit i v = 0
    · simp [hcnt]
    · obtain ⟨I, hI⟩ := Finset.card_ne_zero.mp (subsetWeightCount_def cInit i v ▸ hcnt)
      obtain ⟨hIpow, hIsum⟩ := Finset.mem_filter.mp hI
      have hIcard : I.card = i := (Finset.mem_powersetCard.mp hIpow).2
      have hv_lt : v < k - cLast := Finset.mem_range.mp hv
      have hne_univ : I ≠ Finset.univ := fun huniv ↦ by rw [huniv] at hIsum; omega
      have hcard_lt : i < n - 2 := by
        have hlt_univ : I.card < (Finset.univ : Finset (Fin (n - 2))).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hne_univ⟩)
        rwa [hIcard, Finset.card_fin] at hlt_univ
      rw [show (n : ℤ) - 3 - (i : ℤ) = (((n - 3 - i : ℕ) : ℤ)) by omega, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [hs1, hs2, hs3]; ring

/-- For `2 ≤ n`, `1 ≤ k`, `∀ i, 1 ≤ c i`, and `k ≤ ∑ i, c i`, the polynomial
`LatticePolytope.panhandleMultiHypersimplexEhrPoly k n c` evaluates to
`LatticePolytope.ehrCount (weightedMultiHypersimplex k (panhandleBlockSizes n) c) t` at **all**
`t : ℕ` (including `t = 0`). -/
theorem eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount
    {k n : ℕ} {c : Fin (n - 1) → ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hc : ∀ i, 1 ≤ c i) (hk_le : k ≤ ∑ i : Fin (n - 1), c i) (t : ℕ) :
    (panhandleMultiHypersimplexEhrPoly k n c).eval (t : ℝ) =
      (ehrCount (weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) c) t : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.cast_zero, eval_zero_panhandleMultiHypersimplexEhrPoly hn hk hk_le,
      ehrCount_weightedMultiHypersimplex_zero (sum_panhandleBlockSizes hn)
        (one_le_panhandleBlockSizes n) hk_le, Nat.cast_one]
  · exact eval_panhandleMultiHypersimplexEhrPoly_of_pos hn hk hc ht

/-- For `2 ≤ n` and `1 ≤ k ≤ n - 1`, `panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1)` is the
Ehrhart polynomial of `Matroid.panhandleMatroid k (n - 2) n`. -/
theorem isEhrhartPoly_panhandleMatroid_sub_two
    {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hk_le : k ≤ n - 1) :
    (Matroid.panhandleMatroid k (n - 2) n).IsEhrhartPoly
      (panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1)) := by
  rw [Matroid.isEhrhartPoly_iff]
  intro t
  rw [Matroid.ehrhartCount_eq_ehrCount,
    ← weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope hn hk_le]
  exact eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount hn hk (fun _ ↦ le_rfl)
    (by simpa using hk_le) t

/-- **Polynomial expansion in interval elementary symmetric sums**: for `2 ≤ n`, `(n - 1)!` times
`LatticePolytope.panhandleMultiHypersimplexEhrPoly k n c` expands in powers of `X` via
`Combinatorics.elemSymmInterval` and `Combinatorics.subsetWeightCount`. -/
theorem factorial_mul_panhandleMultiHypersimplexEhrPoly_eq
    (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (c : Fin (n - 1) → ℕ) :
    let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
    let cLast : ℕ := c ⟨n - 2, by omega⟩
    Polynomial.C ((n - 1).factorial : ℝ) * panhandleMultiHypersimplexEhrPoly k n c =
      (∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
          ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℝ) ^ m *
            (elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) : ℝ) *
            (subsetWeightCount cInit i v : ℝ))) -
      Polynomial.C (cLast : ℝ) * (∑ m ∈ Finset.range n, Polynomial.X ^ (m + 1) * Polynomial.C
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℝ) ^ m *
            (elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) : ℝ) *
            (subsetWeightCount cInit i v : ℝ))) -
      2 * (∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℝ) ^ m *
            (elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) : ℝ) *
            (subsetWeightCount cInit i v : ℝ))) +
      Polynomial.C (cLast : ℝ) * (∑ m ∈ Finset.range n, Polynomial.X ^ (m + 1) * Polynomial.C
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℝ) ^ m *
            (elemSymmInterval (n - 1 - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) : ℝ) *
            (subsetWeightCount cInit i v : ℝ))) +
      (∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℝ) ^ m *
            (elemSymmInterval (n - 1 - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) : ℝ) *
            (subsetWeightCount cInit i v : ℝ))) := by
  intro cInit cLast
  have hd : 1 ≤ n - 1 := by omega
  have hn_eq : (n - 1) + 1 = n := by omega
  have hsum_swap : ∀ (B : ℕ) (uF : ℕ → ℕ) (sF : ℕ → ℤ) (aF : ℕ → ℤ)
      (ha : ∀ i, sF i - ((n - 1 : ℕ) : ℤ) + 1 = aF i),
      Polynomial.C ((n - 1).factorial : ℝ) *
        (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
          ∑ v ∈ Finset.range B, Polynomial.C (subsetWeightCount cInit i v : ℝ) *
            binomLinearPoly (n - 1) (uF v) (sF i)) =
      ∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C
        (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
          ∑ v ∈ Finset.range B, ((uF v : ℝ) ^ m) *
            (elemSymmInterval (n - 1 - m) (aF i) (sF i) : ℝ) *
            (subsetWeightCount cInit i v : ℝ)) := by
    intro B uF sF aF ha
    rw [Finset.mul_sum]
    have hstep : ∀ i ∈ Finset.range k,
        Polynomial.C ((n - 1).factorial : ℝ) *
          (Polynomial.C ((-1 : ℝ) ^ i) *
            ∑ v ∈ Finset.range B, Polynomial.C (subsetWeightCount cInit i v : ℝ) *
              binomLinearPoly (n - 1) (uF v) (sF i)) =
        ∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C
          ((-1 : ℝ) ^ i * ∑ v ∈ Finset.range B, ((uF v : ℝ) ^ m) *
            (elemSymmInterval (n - 1 - m) (aF i) (sF i) : ℝ) *
            (subsetWeightCount cInit i v : ℝ)) := fun i _ ↦ by
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      have hv_step : ∀ v ∈ Finset.range B,
          Polynomial.C ((-1 : ℝ) ^ i) *
            (Polynomial.C ((n - 1).factorial : ℝ) *
              (Polynomial.C (subsetWeightCount cInit i v : ℝ) *
                binomLinearPoly (n - 1) (uF v) (sF i))) =
          ∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C
            ((-1 : ℝ) ^ i * (((uF v : ℝ) ^ m) *
              (elemSymmInterval (n - 1 - m) (aF i) (sF i) : ℝ) *
              (subsetWeightCount cInit i v : ℝ))) := fun v _ ↦ by
        rw [mul_left_comm (Polynomial.C ((n - 1).factorial : ℝ)),
          factorial_mul_binomLinearPoly_eq_sum_elemSymmInterval hd (uF v) (sF i), hn_eq, ha i,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm (Polynomial.C (subsetWeightCount cInit i v : ℝ)) (Polynomial.X ^ m),
          mul_left_comm (Polynomial.C ((-1 : ℝ) ^ i)) (Polynomial.X ^ m),
          ← Polynomial.C_mul, ← Polynomial.C_mul]
        congr 2; push_cast; ring
      rw [Finset.sum_congr rfl hv_step, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_sum, ← map_sum Polynomial.C, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum Polynomial.C]
  rw [panhandleMultiHypersimplexEhrPoly_def k hn c, mul_add, mul_sub]
  have h1 := hsum_swap k (fun v ↦ k - v) (fun i ↦ (n : ℤ) - 1 - (i : ℤ))
    (fun i ↦ -(i : ℤ) + 1) (fun _ ↦ by omega)
  have h2 := hsum_swap (k - cLast) (fun v ↦ k - v - cLast) (fun i ↦ (n : ℤ) - 2 - (i : ℤ))
    (fun i ↦ -(i : ℤ)) (fun _ ↦ by omega)
  have h3 := hsum_swap (k - cLast) (fun v ↦ k - v - cLast) (fun i ↦ (n : ℤ) - 3 - (i : ℤ))
    (fun i ↦ -(i : ℤ) - 1) (fun _ ↦ by omega)
  change (Polynomial.C ((n - 1).factorial : ℝ) * _) -
    Polynomial.C ((n - 1).factorial : ℝ) *
      ((Polynomial.C (cLast : ℝ) * Polynomial.X + 2) * _) +
    Polynomial.C ((n - 1).factorial : ℝ) *
      ((Polynomial.C (cLast : ℝ) * Polynomial.X + 1) * _) = _
  rw [mul_left_comm (Polynomial.C ((n - 1).factorial : ℝ))
      (Polynomial.C (cLast : ℝ) * Polynomial.X + 2),
    mul_left_comm (Polynomial.C ((n - 1).factorial : ℝ))
      (Polynomial.C (cLast : ℝ) * Polynomial.X + 1),
    h1, h2, h3]
  have hX_mul : ∀ f : ℕ → ℝ,
      Polynomial.X * ∑ m ∈ Finset.range n, Polynomial.X ^ m * Polynomial.C (f m) =
        ∑ m ∈ Finset.range n, Polynomial.X ^ (m + 1) * Polynomial.C (f m) := fun f ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, ← pow_succ']
  rw [add_mul, add_mul, mul_assoc (Polynomial.C (cLast : ℝ)) Polynomial.X,
    mul_assoc (Polynomial.C (cLast : ℝ)) Polynomial.X, hX_mul, hX_mul]
  ring

/-- The natural degree of `LatticePolytope.panhandleMultiHypersimplexEhrPoly k n c` (`2 ≤ n`) is at
most `n - 1` (the `X^n` terms cancel identically). -/
theorem natDegree_panhandleMultiHypersimplexEhrPoly_le
    (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (c : Fin (n - 1) → ℕ) :
    (panhandleMultiHypersimplexEhrPoly k n c).natDegree ≤ n - 1 := by
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  have hmul := congr_arg (fun p : ℝ[X] ↦ p.coeff d)
    (factorial_mul_panhandleMultiHypersimplexEhrPoly_eq k hn c)
  rw [Polynomial.coeff_C_mul] at hmul
  suffices hrhs : ((n - 1).factorial : ℝ) * (panhandleMultiHypersimplexEhrPoly k n c).coeff d = 0
    from (mul_eq_zero.mp hrhs).resolve_left hfac_ne
  rw [hmul]
  have hsum0 : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range n, (Polynomial.X : ℝ[X]) ^ j * Polynomial.C (f j)).coeff d = 0 :=
    fun f ↦ by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      simp [show d ≠ j by omega]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_ofNat_mul, hsum0, mul_zero, sub_zero, zero_sub, add_zero]
  by_cases hdn : d = n
  · subst hdn
    have hsum1 : ∀ f : ℕ → ℝ,
        (∑ j ∈ Finset.range d,
          (Polynomial.X : ℝ[X]) ^ (j + 1) * Polynomial.C (f j)).coeff d = f (d - 1) := fun f ↦ by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 1)]
      · rw [show d - 1 + 1 = d by omega]; simp
      · intro j hj hne; have hjd : j < d := Finset.mem_range.mp hj; simp [show d ≠ j + 1 by omega]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsum1, hsum1]
    simp only [Nat.sub_self, elemSymmInterval_zero, Int.cast_one, mul_one]; ring
  · have hsum_gt : ∀ f : ℕ → ℝ,
        (∑ j ∈ Finset.range n,
          (Polynomial.X : ℝ[X]) ^ (j + 1) * Polynomial.C (f j)).coeff d = 0 := fun f ↦ by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj; simp [show d ≠ j + 1 by omega]
    rw [hsum_gt, hsum_gt]; ring

/-- **Explicit `t^m` coefficient formula (`1 ≤ m ≤ n - 1`)** for
`(n - 1)! * panhandleMultiHypersimplexEhrPoly k n c`, expressing the `m`-th coefficient as the exact
5-sum integer combination of `Combinatorics.elemSymmInterval` and
`Combinatorics.subsetWeightCount`. -/
theorem factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_of_pos
    (k : ℕ) {n m : ℕ} (hn : 2 ≤ n) (hm_pos : 1 ≤ m) (hm_le : m ≤ n - 1)
    (c : Fin (n - 1) → ℕ) :
    let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
    let cLast : ℕ := c ⟨n - 2, by omega⟩
    ((n - 1).factorial : ℝ) * (panhandleMultiHypersimplexEhrPoly k n c).coeff m =
      (((∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
        (-2) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
        (-(cLast : ℤ)) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℤ) ^ (m - 1) *
            elemSymmInterval (n - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
        (cLast : ℤ) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - cLast), ((k - v - cLast : ℕ) : ℤ) ^ (m - 1) *
            elemSymmInterval (n - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) : ℤ) : ℝ) := by
  intro cInit cLast
  have hmul := congr_arg (fun p : ℝ[X] ↦ p.coeff m)
    (factorial_mul_panhandleMultiHypersimplexEhrPoly_eq k hn c)
  rw [Polynomial.coeff_C_mul] at hmul; rw [hmul]
  have hpick0 : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range n, (Polynomial.X : ℝ[X]) ^ j * Polynomial.C (f j)).coeff m = f m :=
    fun f ↦ by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · simp
      · intro j _ hne; simp [hne.symm]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  have hpick1 : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range n,
        (Polynomial.X : ℝ[X]) ^ (j + 1) * Polynomial.C (f j)).coeff m = f (m - 1) :=
    fun f ↦ by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (m - 1)]
      · rw [show m - 1 + 1 = m by omega]; simp
      · intro j _ hne; simp [show m ≠ j + 1 by omega]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_ofNat_mul, hpick0, hpick1, show n - 1 - (m - 1) = n - m by omega]
  push_cast; ring

/-- **Constant-term (`m = 0`) coefficient formula** for
`(n - 1)! * panhandleMultiHypersimplexEhrPoly k n c`. -/
theorem factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_zero
    (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (c : Fin (n - 1) → ℕ) :
    let cInit : Fin (n - 2) → ℕ := fun u ↦ c ⟨u.val, by omega⟩
    let cLast : ℕ := c ⟨n - 2, by omega⟩
    ((n - 1).factorial : ℝ) * (panhandleMultiHypersimplexEhrPoly k n c).coeff 0 =
      (((∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range k,
            elemSymmInterval (n - 1) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
        (-2) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - cLast),
            elemSymmInterval (n - 1) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - cLast),
            elemSymmInterval (n - 1) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) : ℤ) : ℝ) := by
  intro cInit cLast
  have hmul := congr_arg (fun p : ℝ[X] ↦ p.coeff 0)
    (factorial_mul_panhandleMultiHypersimplexEhrPoly_eq k hn c)
  rw [Polynomial.coeff_C_mul] at hmul; rw [hmul]
  have hpick0 : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range n, (Polynomial.X : ℝ[X]) ^ j * Polynomial.C (f j)).coeff 0 = f 0 :=
    fun f ↦ by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
      · simp
      · intro j _ hne; simp [hne.symm]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  have hpick1 : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range n,
        (Polynomial.X : ℝ[X]) ^ (j + 1) * Polynomial.C (f j)).coeff 0 = 0 :=
    fun f ↦ by rw [Polynomial.finsetSum_coeff]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_ofNat_mul, hpick0, hpick1, Nat.sub_zero, pow_zero, one_mul, mul_zero,
    sub_zero, add_zero]
  push_cast; ring

/-- For `3 ≤ n` and `1 ≤ k ≤ n - 2`, `\Delta_{k, (1^{(n-2)}, 2), (1, ..., 1)}` has a rational
Ehrhart generating series with respect to its affine dimension `n - 1`. -/
theorem hasEhrhartRationalSeries_panhandleBlockSizes_one
    {k n : ℕ} (hn : 3 ≤ n) (hk_pos : 1 ≤ k) (hk : k ≤ n - 2) :
    HasEhrhartRationalSeries
      (weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) (fun _ ↦ 1)) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly,
    affineDim_weightedMultiHypersimplex_panhandleBlockSizes_one hn hk_pos hk]
  exact ⟨panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1),
    natDegree_panhandleMultiHypersimplexEhrPoly_le k (by omega) (fun _ ↦ 1),
    fun q ↦ (eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount (by omega) hk_pos
      (fun _ ↦ le_rfl) (by simp; omega) q).symm⟩

end PanhandleMultiHypersimplex

end LatticePolytope

namespace Matroid

/-- Concrete non-vacuity verification on `\mathrm{Pan}_{2, 2, 4}` (`Matroid.panhandleMatroid 2 2 4`
on `Fin 4`): it is a `2`-connected real positroid of rank `2`, base polytope affine dimension `3`,
and vertex/lattice-point count `ehrhartCount 1 = 5`. -/
theorem panhandleMatroid_two_two_four_properties :
    (panhandleMatroid 2 2 4).IsPositroid ℝ ∧
    (panhandleMatroid 2 2 4).rank = 2 ∧
    (panhandleMatroid 2 2 4).Connected ∧
    (panhandleMatroid 2 2 4).basePolytopeDim = 3 ∧
    (panhandleMatroid 2 2 4).ehrhartCount 1 = 5 := by
  refine ⟨isPositroid_panhandleMatroid ℝ (by omega) (by omega),
    panhandleMatroid_rank (by omega) (by omega),
    panhandleMatroid_connected (by omega) (by omega) (by omega),
    basePolytopeDim_panhandleMatroid (by omega) (by omega) (by omega), ?_⟩
  rw [ehrhartCount_eq_ehrCount,
    show (panhandleMatroid 2 2 4).basePolytope =
      LatticePolytope.weightedMultiHypersimplex 2
        (LatticePolytope.panhandleBlockSizes 4) (fun _ ↦ 1) from
      (LatticePolytope.weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope
        (k := 2) (n := 4) (by omega) (by omega)).symm]
  have hcnt := LatticePolytope.ehrCount_panhandleBlockSizes_eq_sum_choose
    (k := 2) (n := 4) (t := 1) (c := fun _ ↦ 1) (by omega) (by omega) (fun _ ↦ le_rfl) le_rfl
  simp only [Combinatorics.subsetWeightCount_ones] at hcnt
  exact Int.ofNat_inj.mp (hcnt.trans (by decide))

end Matroid

end Papers.arxiv_2303_04113
