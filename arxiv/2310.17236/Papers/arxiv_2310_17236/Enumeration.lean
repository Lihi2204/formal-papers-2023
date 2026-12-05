module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Philip B. Zhang,
   "Non-overlapping descents and ascents in stack-sortable permutations", arXiv:2310.17236,
   https://arxiv.org/abs/2310.17236. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2310_17236.Involution
public import Papers.arxiv_2310_17236.BinaryTrees
public import Papers.arxiv_2310_17236.MarkedTrees

/-!
# Closed-Form Distribution of `MND` and `MNA` and Pattern-Avoidance Corollaries

This module completes the formalization of Kitaev and Zhang (`arXiv:2310.17236v1`) under standard
Lean axioms by deriving Callan's closed-form formula (`\label{231-MND}`)
$$\frac{1}{n + 1} \binom{n + 1}{2k + 1} \binom{n + k}{k}$$
via division-free Lagrange–Bürmann inversion (`PowerSeries.nsmul_coeff_succ_lagrangeSeries`) on the
coupled parity generating series of `BinaryTree.leftSegmentHalfSum`, combining it with the
bijections of Sections 3, 4, and 5 to obtain the exact distributions of `MND` and `MNA` over
$SS_n = S_n(231)$ (as well as marked rooted plane trees and full binary trees), and proving the
pattern-avoidance symmetry and $321$/$123$-avoiding corollaries of Section 6
(`\label{open-directions}`).

## Main declarations

- `Papers.«arxiv-2310.17236».callanMndNumber`,
  `Papers.«arxiv-2310.17236».succ_mul_callanMndNumber`:
  the closed-form expression $\frac{1}{n+1}\binom{n+1}{2k+1}\binom{n+k}{k}$ and exact divisibility
  by $n + 1$.
- `Papers.«arxiv-2310.17236».card_binaryTree_leftSegmentHalfSum_eq`,
  `Papers.«arxiv-2310.17236».card_markedTree_markedCount_eq`:
  closed-form enumeration of $n$-node planar binary trees by $X(T) = k$ and $n$-edge rooted plane
  trees by $M(T) = k$.
- `Papers.«arxiv-2310.17236».card_ssPerm_mnd_eq`,
  `Papers.«arxiv-2310.17236».card_ssPerm_mna_eq`:
  Equation (2) (`\label{231-MND}`) giving the exact distributions of `permMnd` and `permMna` over
  $SS_n = S_n(231)$.
- `Papers.«arxiv-2310.17236».avoidsSet`,
  `Papers.«arxiv-2310.17236».card_avoids_perm132_mnd_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm213_mnd_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm231_mnd_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm312_mnd_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm132_mna_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm213_mna_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm231_mna_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_perm312_mna_eq`,
  `Papers.«arxiv-2310.17236».card_avoids_four_patterns_mnd_mna`:
  distributions of `MND` and `MNA` over $S_n(p)$ for all $p \in \{132, 213, 231, 312\}$.
- `Papers.«arxiv-2310.17236».permMnd_eq_descentCount_of_avoids_perm321`,
  `Papers.«arxiv-2310.17236».permMna_eq_ascentCount_of_avoids_perm123`,
  `Papers.«arxiv-2310.17236».card_avoids_perm321_mnd_eq_descentCount`,
  `Papers.«arxiv-2310.17236».card_avoids_perm123_mna_eq_perm321_mnd`,
  `Papers.«arxiv-2310.17236».card_avoids_perm123_mnd_eq_perm321_mna`,
  `Papers.«arxiv-2310.17236».table2_small_values`:
  pointwise and fiber-distribution reductions of `MND` on $S_n(321)$ and `MNA` on $S_n(123)$ to
  `Equiv.Perm.descentCount` on $S_n(321)$, fiber-distribution equivalence of `MNA` on $S_n(321)$
  and `MND` on $S_n(123)$, and small-$n$ verification of Table 2 (`\label{tab-MNA-321}`).

## Source correspondence

- `main.tex`:
  - `\label{231-MND}` and `\label{trees-sub}`: `callanMndNumber`,
    `card_binaryTree_leftSegmentHalfSum_eq`, `card_markedTree_markedCount_eq`,
    `card_ssPerm_mnd_eq`, `card_ssPerm_mna_eq`.
  - `\label{open-directions}` and `\label{tab-MNA-321}`: `avoidsSet`,
    `card_avoids_four_patterns_mnd_mna`, `permMnd_eq_descentCount_of_avoids_perm321`,
    `permMna_eq_ascentCount_of_avoids_perm123`, `card_avoids_perm321_mnd_eq_descentCount`,
    `card_avoids_perm123_mna_eq_perm321_mnd`, `card_avoids_perm123_mnd_eq_perm321_mna`,
    `table2_small_values`.
-/

public section

namespace Papers.arxiv_2310_17236

open Equiv Finset
open scoped BinaryTree PowerSeries

section CallanClosedForm

/-- The closed-form count $\frac{1}{n+1}\binom{n+1}{2k+1}\binom{n+k}{k}$ giving the distribution
of `permMnd` and `permMna` over `ssPerm n`. -/
def callanMndNumber (n k : ℕ) : ℕ :=
  ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1)

/-- Definitional characterization of `callanMndNumber`. -/
theorem callanMndNumber_def (n k : ℕ) :
    callanMndNumber n k = ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  unfold callanMndNumber; rfl

private noncomputable abbrev YPoly : Polynomial ℤ := Polynomial.X

private noncomputable def segPoly (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ BinaryTree.treesOfNumNodesEq n, YPoly ^ t.leftSegmentHalfSum

private noncomputable def segPolyEven (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
    if Even t.leftPathLength then YPoly ^ t.leftSegmentHalfSum else 0

private noncomputable def segPolyOdd (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
    if Odd t.leftPathLength then YPoly ^ t.leftSegmentHalfSum else 0

private theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℤ k) f s

private theorem segPoly_eq_add (n : ℕ) : segPoly n = segPolyEven n + segPolyOdd n := by
  rw [segPoly, segPolyEven, segPolyOdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hev : Even t.leftPathLength
  · have hno : ¬ Odd t.leftPathLength := Nat.not_odd_iff_even.mpr hev
    simp [hev, hno]
  · have hod : Odd t.leftPathLength := Nat.not_even_iff_odd.mp hev
    simp [hev, hod]

private theorem sum_treesOfNumNodesEq_succ {R : Type*} [AddCommMonoid R]
    (w : BinaryTree Unit → R) (n : ℕ) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq (n + 1), w t =
      ∑ ij ∈ Finset.antidiagonal n,
        ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
          ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, w (l △ r) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.sum_map, Finset.sum_product]
    rfl
  · intro ij₁ _ ij₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product] at ht₁ ht₂
    rcases ht₁ with ⟨⟨l₁, r₁⟩, ⟨hl₁, hr₁⟩, rfl⟩
    rcases ht₂ with ⟨⟨l₂, r₂⟩, ⟨hl₂, hr₂⟩, heq⟩
    injection heq with _ hl hr
    subst hl hr
    rw [BinaryTree.mem_treesOfNumNodesEq] at hl₁ hr₁ hl₂ hr₂
    exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

private noncomputable def segSeries : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk segPoly
private noncomputable def segSeriesEven : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk segPolyEven
private noncomputable def segSeriesOdd : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk segPolyOdd

private theorem segSeries_eq_add : segSeries = segSeriesEven + segSeriesOdd :=
  PowerSeries.ext fun n ↦ by simp [segSeries, segSeriesEven, segSeriesOdd, segPoly_eq_add]

private theorem segSeriesOdd_eq :
    segSeriesOdd = PowerSeries.X * segSeriesEven * segSeries :=
  PowerSeries.ext fun n ↦ by
    cases n with
    | zero =>
      have h0 : ¬ Odd (0 : ℕ) := by decide
      simp [segSeriesOdd, segPolyOdd, BinaryTree.treesOfNumNodesEq_zero, h0]
    | succ m =>
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul, segSeriesOdd, PowerSeries.coeff_mk, segPolyOdd,
        sum_treesOfNumNodesEq_succ, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [segSeriesEven, segSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, segPolyEven,
        segPoly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpar : Odd (l △ r).leftPathLength ↔ Even l.leftPathLength := by
        rw [BinaryTree.leftPathLength_node, Nat.add_comm, Nat.odd_add_one, Nat.not_odd_iff_even]
      simp only [hpar]
      by_cases hev : Even l.leftPathLength
      · have hnot : ¬ Odd l.leftPathLength := Nat.not_odd_iff_even.mpr hev
        simp [hev, BinaryTree.leftSegmentHalfSum_node, hnot, pow_add]
      · simp [hev]

private theorem segSeriesEven_eq :
    segSeriesEven = 1 + PowerSeries.C YPoly * PowerSeries.X * segSeriesOdd * segSeries :=
  PowerSeries.ext fun n ↦ by
    cases n with
    | zero =>
      have h0 : Even (0 : ℕ) := by decide
      simp [segSeriesEven, segPolyEven, BinaryTree.treesOfNumNodesEq_zero, h0, mul_assoc]
    | succ m =>
      have hmul :
          PowerSeries.C YPoly * PowerSeries.X * segSeriesOdd * segSeries =
            PowerSeries.X * (PowerSeries.C YPoly * (segSeriesOdd * segSeries)) := by ring
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add, hmul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, segSeriesEven, PowerSeries.coeff_mk,
        segPolyEven, sum_treesOfNumNodesEq_succ, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [segSeriesOdd, segSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, segPolyOdd, segPoly,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpar : Even (l △ r).leftPathLength ↔ Odd l.leftPathLength := by
        rw [BinaryTree.leftPathLength_node, Nat.add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
      simp only [hpar]
      by_cases hod : Odd l.leftPathLength
      · simp only [hod, ↓reduceIte, BinaryTree.leftSegmentHalfSum_node]
        rw [pow_add, pow_add, pow_one]; ring
      · simp [hod]

private noncomputable def segLagrangeParam : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun ℓ ↦ YPoly ^ (ℓ / 2)

private theorem constantCoeff_segLagrangeParam :
    PowerSeries.constantCoeff segLagrangeParam = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [segLagrangeParam]

private theorem isUnit_constantCoeff_segLagrangeParam :
    IsUnit (PowerSeries.constantCoeff segLagrangeParam) :=
  constantCoeff_segLagrangeParam ▸ isUnit_one

private theorem mul_segLagrangeParam :
    (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) * segLagrangeParam = 1 + PowerSeries.X :=
  PowerSeries.ext fun ℓ ↦ by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, sq]
    cases ℓ with
    | zero =>
      simp [segLagrangeParam, mul_assoc]
    | succ m =>
      cases m with
      | zero =>
        simp [segLagrangeParam, mul_assoc, PowerSeries.coeff_succ_X_mul]
      | succ r =>
        have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          segLagrangeParam, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hdiv, pow_succ', sub_self]
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

private theorem x_mul_segSeries_eq_lagrangeSeries :
    PowerSeries.X * segSeries =
      PowerSeries.lagrangeSeries segLagrangeParam isUnit_constantCoeff_segLagrangeParam := by
  let T : (Polynomial ℤ)⟦X⟧ := PowerSeries.X * segSeries
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T]
  refine (PowerSeries.eq_lagrangeSeries_iff segLagrangeParam
    isUnit_constantCoeff_segLagrangeParam).mpr ⟨hT0, ?_⟩
  have hTs : PowerSeries.HasSubst T := .of_constantCoeff_zero' hT0
  have hunit_denom : IsUnit (1 - PowerSeries.C YPoly * T ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hT0]
  have hsubst_rel :
      (1 - PowerSeries.C YPoly * T ^ 2) * segLagrangeParam.subst T = 1 + T := by
    have h := congrArg (PowerSeries.substAlgHom hTs) mul_segLagrangeParam
    rw [map_mul, map_sub, map_add, map_one, map_mul, map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hTs, PowerSeries.subst_C] at h
    exact h
  have hFeven_inv : (1 - PowerSeries.C YPoly * T ^ 2) * segSeriesEven = 1 := by
    calc
      (1 - PowerSeries.C YPoly * T ^ 2) * segSeriesEven
        = segSeriesEven - PowerSeries.C YPoly * PowerSeries.X *
            (PowerSeries.X * segSeriesEven * segSeries) * segSeries := by
          dsimp only [T]; ring
      _ = segSeriesEven - PowerSeries.C YPoly * PowerSeries.X * segSeriesOdd * segSeries := by
          rw [← segSeriesOdd_eq]
      _ = 1 := by
          conv_lhs => rw [segSeriesEven_eq]
          ring
  have hT_quad : (1 - PowerSeries.C YPoly * T ^ 2) * T = PowerSeries.X * (1 + T) := by
    have hF_factor : segSeries = segSeriesEven * (1 + T) := by
      calc
        segSeries = segSeriesEven + segSeriesOdd := segSeries_eq_add
        _ = segSeriesEven + PowerSeries.X * segSeriesEven * segSeries := by rw [segSeriesOdd_eq]
        _ = segSeriesEven * (1 + T) := by dsimp only [T]; ring
    have hTF : T = PowerSeries.X * (segSeriesEven * (1 + T)) := by
      change PowerSeries.X * segSeries = _
      rw [hF_factor]
    calc
      (1 - PowerSeries.C YPoly * T ^ 2) * T
        = (1 - PowerSeries.C YPoly * T ^ 2) * (PowerSeries.X * (segSeriesEven * (1 + T))) := by
          nth_rw 2 [hTF]
      _ = PowerSeries.X * (((1 - PowerSeries.C YPoly * T ^ 2) * segSeriesEven) * (1 + T)) := by
          ring
      _ = PowerSeries.X * (1 + T) := by rw [hFeven_inv, one_mul]
  refine hunit_denom.mul_left_cancel ?_
  rw [hT_quad, ← mul_left_comm PowerSeries.X, hsubst_rel]

private noncomputable def negBinomEvenSeries (d : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun r ↦
    if r % 2 = 0 then ((d + r / 2).choose (r / 2) : Polynomial ℤ) * YPoly ^ (r / 2) else 0

private theorem mul_negBinomEvenSeries_zero :
    (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) * negBinomEvenSeries 0 = 1 :=
  PowerSeries.ext fun r ↦ by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, sq]
    cases r with
    | zero =>
      simp [negBinomEvenSeries, mul_assoc]
    | succ m =>
      cases m with
      | zero =>
        simp [negBinomEvenSeries, mul_assoc, PowerSeries.coeff_succ_X_mul]
      | succ s =>
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          negBinomEvenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hmod : (s + 2) % 2 = s % 2 := Nat.add_mod_right s 2
        have hdiv : (s + 2) / 2 = s / 2 + 1 := by omega
        have hne0 : s + 2 ≠ 0 := by omega
        rw [hmod, hdiv, PowerSeries.coeff_one, ite_eq_right hne0]
        split_ifs with hs
        · simp [pow_succ']
        · simp

private theorem mul_negBinomEvenSeries_succ (d : ℕ) :
    (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) * negBinomEvenSeries (d + 1) =
      negBinomEvenSeries d :=
  PowerSeries.ext fun r ↦ by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, sq]
    cases r with
    | zero =>
      simp [negBinomEvenSeries, mul_assoc]
    | succ m =>
      cases m with
      | zero =>
        simp [negBinomEvenSeries, mul_assoc, PowerSeries.coeff_succ_X_mul]
      | succ s =>
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          negBinomEvenSeries, negBinomEvenSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk]
        have hmod : (s + 2) % 2 = s % 2 := Nat.add_mod_right s 2
        have hdiv : (s + 2) / 2 = s / 2 + 1 := by omega
        rw [hmod, hdiv]
        split_ifs with hs
        · let q := s / 2
          change (((d + 1 + (q + 1)).choose (q + 1) : Polynomial ℤ) * YPoly ^ (q + 1) -
              YPoly * (((d + 1 + q).choose q : Polynomial ℤ) * YPoly ^ q)) =
            ((d + (q + 1)).choose (q + 1) : Polynomial ℤ) * YPoly ^ (q + 1)
          have hchoose : (d + 1 + (q + 1)).choose (q + 1) =
              (d + 1 + q).choose q + (d + (q + 1)).choose (q + 1) := by
            have heq1 : d + 1 + (q + 1) = (d + q + 1) + 1 := by omega
            have heq2 : d + 1 + q = d + q + 1 := by omega
            have heq3 : d + (q + 1) = d + q + 1 := by omega
            rw [heq1, heq2, heq3, Nat.choose_succ_succ]
          rw [hchoose, Nat.cast_add, pow_succ']
          ring
        · simp

private theorem pow_mul_negBinomEvenSeries (n : ℕ) :
    (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (n + 1) * negBinomEvenSeries n = 1 := by
  induction n with
  | zero => simpa using mul_negBinomEvenSeries_zero
  | succ d ih =>
    calc
      (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (d + 2) * negBinomEvenSeries (d + 1)
        = (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (d + 1) *
            ((1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) * negBinomEvenSeries (d + 1)) := by
          rw [pow_succ, mul_assoc]
      _ = (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (d + 1) * negBinomEvenSeries d := by
          rw [mul_negBinomEvenSeries_succ]
      _ = 1 := ih

private theorem segLagrangeParam_pow_eq (n : ℕ) :
    segLagrangeParam ^ (n + 1) = (1 + PowerSeries.X) ^ (n + 1) * negBinomEvenSeries n := by
  have hunit : IsUnit ((1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (n + 1)) := by
    refine IsUnit.pow _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine hunit.mul_left_cancel ?_
  calc
    (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (n + 1) * segLagrangeParam ^ (n + 1)
      = ((1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) * segLagrangeParam) ^ (n + 1) :=
        (mul_pow _ _ _).symm
    _ = (1 + PowerSeries.X) ^ (n + 1) := by rw [mul_segLagrangeParam]
    _ = (1 + PowerSeries.X) ^ (n + 1) *
          ((1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (n + 1) * negBinomEvenSeries n) := by
        rw [pow_mul_negBinomEvenSeries, mul_one]
    _ = (1 - PowerSeries.C YPoly * PowerSeries.X ^ 2) ^ (n + 1) *
          ((1 + PowerSeries.X) ^ (n + 1) * negBinomEvenSeries n) := by ring

private theorem coeff_one_add_X_pow_poly (N i : ℕ) :
    PowerSeries.coeff i ((1 + PowerSeries.X : (Polynomial ℤ)⟦X⟧) ^ N) =
      (N.choose i : Polynomial ℤ) := by
  have hpoly : (((1 + Polynomial.X : Polynomial (Polynomial ℤ)) ^ N :
      Polynomial (Polynomial ℤ)) : (Polynomial ℤ)⟦X⟧) = (1 + PowerSeries.X) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial (Polynomial ℤ)),
    Polynomial.coeff_X_add_one_pow]

/-- Exact division-free polynomial identity
$(n + 1) \cdot |\{T \in \mathrm{BinaryTree}_n \mid X(T) = k\}|
  = \binom{n + 1}{2k + 1} \binom{n + k}{k}$. -/
theorem succ_mul_card_binaryTree_leftSegmentHalfSum (n k : ℕ) :
    (n + 1) * ((BinaryTree.treesOfNumNodesEq n).filter fun t ↦ t.leftSegmentHalfSum = k).card =
      (n + 1).choose (2 * k + 1) * (n + k).choose k := by
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries segLagrangeParam
    isUnit_constantCoeff_segLagrangeParam n
  rw [← x_mul_segSeries_eq_lagrangeSeries, PowerSeries.coeff_succ_X_mul, segSeries,
    PowerSeries.coeff_mk, segLagrangeParam_pow_eq] at hlag
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) hlag
  have hlhs : ((n + 1) • segPoly n).coeff k =
      ((n + 1 : ℕ) : ℤ) *
        (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦ t.leftSegmentHalfSum = k).card : ℤ) := by
    rw [AddMonoidAlgebra.coeff_smul_apply, segPoly, poly_sum_coeff]
    simp only [YPoly, Polynomial.coeff_X_pow, @eq_comm ℕ k, Finset.sum_boole, nsmul_eq_mul]
  have hrhs :
      (PowerSeries.coeff n ((1 + PowerSeries.X) ^ (n + 1) * negBinomEvenSeries n)).coeff k =
        (((n + 1).choose (2 * k + 1) * (n + k).choose k : ℕ) : ℤ) := by
    rw [PowerSeries.coeff_mul, poly_sum_coeff]
    have hterm : ∀ ij ∈ Finset.antidiagonal n,
        (PowerSeries.coeff ij.1 ((1 + PowerSeries.X : (Polynomial ℤ)⟦X⟧) ^ (n + 1)) *
            PowerSeries.coeff ij.2 (negBinomEvenSeries n)).coeff k =
          if ij.2 = 2 * k then
            (((n + 1).choose ij.1 * (n + k).choose k : ℕ) : ℤ)
          else 0 := by
      intro ij _
      rw [coeff_one_add_X_pow_poly, negBinomEvenSeries, PowerSeries.coeff_mk]
      split_ifs with hmod h2k
      · have hdiv : ij.2 / 2 = k := by omega
        rw [hdiv, ← mul_assoc, ← Nat.cast_mul, YPoly, Polynomial.coeff_natCast_mul,
          Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · have hne : k ≠ ij.2 / 2 := by omega
        rw [← mul_assoc, ← Nat.cast_mul, YPoly, Polynomial.coeff_natCast_mul,
          Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]
      · exfalso; omega
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hle : 2 * k ≤ n
    · have hmem : (n - 2 * k, 2 * k) ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (n - 2 * k, 2 * k)]
      · simp only [↓reduceIte]
        have hsymm : (n + 1).choose (n - 2 * k) = (n + 1).choose (2 * k + 1) :=
          Nat.choose_symm_of_eq_add (by omega)
        rw [hsymm]
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        have hne2 : ij.2 ≠ 2 * k := fun h2 ↦ hne (Prod.ext (by omega) h2)
        simp [hne2]
      · intro hnot; exact absurd hmem hnot
    · have hzero : (n + 1).choose (2 * k + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, zero_mul, Nat.cast_zero]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      have hne2 : ij.2 ≠ 2 * k := by omega
      simp [hne2]
  rw [hlhs, hrhs, ← Nat.cast_mul] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Exact divisibility $(n + 1) \mid \binom{n + 1}{2k + 1} \binom{n + k}{k}$ and multiplicative
identity $(n + 1) \cdot \mathrm{callanMndNumber}(n, k) = \binom{n + 1}{2k + 1} \binom{n + k}{k}$. -/
theorem succ_mul_callanMndNumber (n k : ℕ) :
    (n + 1) * callanMndNumber n k = (n + 1).choose (2 * k + 1) * (n + k).choose k := by
  rw [callanMndNumber_def, ← succ_mul_card_binaryTree_leftSegmentHalfSum n k,
    Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

/-- Closed-form enumeration of $n$-node planar binary trees with `leftSegmentHalfSum = k`. -/
theorem card_binaryTree_leftSegmentHalfSum_eq (n k : ℕ) :
    ((BinaryTree.treesOfNumNodesEq n).filter fun t ↦ t.leftSegmentHalfSum = k).card =
      callanMndNumber n k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [succ_mul_card_binaryTree_leftSegmentHalfSum, succ_mul_callanMndNumber]

/-- Closed-form count of stack-sortable permutations in `ssPerm n` with `permMnd ω = k`, equal to
$\frac{1}{n + 1} \binom{n + 1}{2k + 1} \binom{n + k}{k}$. -/
theorem card_ssPerm_mnd_eq (n k : ℕ) :
    ((ssPerm n).filter fun ω ↦ permMnd ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_ssPerm_filter_permMnd_eq, card_binaryTree_leftSegmentHalfSum_eq, callanMndNumber_def]

/-- Closed-form count of stack-sortable permutations in `ssPerm n` with `permMna ω = k`, equal to
$\frac{1}{n + 1} \binom{n + 1}{2k + 1} \binom{n + k}{k}$. -/
theorem card_ssPerm_mna_eq (n k : ℕ) :
    ((ssPerm n).filter fun ω ↦ permMna ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_ssPerm_mna_eq_card_ssPerm_mnd, card_ssPerm_mnd_eq]

/-- Closed-form enumeration of $n$-edge unlabeled rooted plane trees with `k` marked internal
vertices. -/
theorem card_markedTree_markedCount_eq (n k : ℕ) :
    ((OrderedTree.treesOfNumEdgesEq n).filter fun t ↦ t.markedCount = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [markedTree_mnd_equiv, card_ssPerm_mnd_eq]

end CallanClosedForm

section PatternSymmetriesAnd321

/-- Finite set $S_n(p)$ of permutations of `Fin n` avoiding `p : PatternPerm`. -/
def avoidsSet (n : ℕ) (p : PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ ω.AvoidsPattern p

/-- Definitional characterization of `avoidsSet`. -/
theorem avoidsSet_def (n : ℕ) (p : PatternPerm) :
    avoidsSet n p = Finset.univ.filter fun ω ↦ ω.AvoidsPattern p := by
  unfold avoidsSet; rfl

@[simp] theorem mem_avoidsSet_iff {n : ℕ} {p : PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ avoidsSet n p ↔ ω.AvoidsPattern p := by
  simp [avoidsSet_def]

/-- `avoidsSet n PatternPerm.perm231` coincides with `ssPerm n`. -/
@[simp] theorem avoidsSet_perm231_eq_ssPerm (n : ℕ) :
    avoidsSet n PatternPerm.perm231 = ssPerm n := by
  ext ω; simp

private theorem card_filter_avoidsSet_eq_of_equiv {n : ℕ} {p q : PatternPerm}
    {stat₁ stat₂ : Perm (Fin n) → ℕ} (e : Perm (Fin n) ≃ Perm (Fin n))
    (hav : ∀ ω : Perm (Fin n), (e ω).AvoidsPattern q ↔ ω.AvoidsPattern p)
    (hst : ∀ ω : Perm (Fin n), stat₂ (e ω) = stat₁ ω) (k : ℕ) :
    ((avoidsSet n p).filter fun ω ↦ stat₁ ω = k).card =
      ((avoidsSet n q).filter fun ω ↦ stat₂ ω = k).card := by
  refine Finset.card_bij (fun ω _ ↦ e ω) (fun ω hω ↦ ?_) (fun ω₁ _ ω₂ _ h ↦ e.injective h)
    (fun ω' hω' ↦ ⟨e.symm ω', ?_, e.apply_symm_apply ω'⟩)
  · simp only [Finset.mem_filter, mem_avoidsSet_iff] at hω ⊢
    exact ⟨(hav ω).mpr hω.1, by rw [hst ω, hω.2]⟩
  · simp only [Finset.mem_filter, mem_avoidsSet_iff] at hω' ⊢
    have h1 : (e.symm ω').AvoidsPattern p := by
      rw [← hav (e.symm ω'), e.apply_symm_apply]; exact hω'.1
    have h2 : stat₁ (e.symm ω') = k := by
      rw [← hst (e.symm ω'), e.apply_symm_apply]; exact hω'.2
    exact ⟨h1, h2⟩

private def revRightEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun ω := ω * Fin.revPerm
  invFun ω := ω * Fin.revPerm
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

private def revLeftEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun ω := Fin.revPerm * ω
  invFun ω := Fin.revPerm * ω
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

private def revCompEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun ω := Fin.revPerm * ω * Fin.revPerm
  invFun ω := Fin.revPerm * ω * Fin.revPerm
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

private theorem avoids_revRight_perm231 {n : ℕ} (ω : Perm (Fin n)) :
    (revRightEquiv n ω).AvoidsPattern PatternPerm.perm231 ↔
      ω.AvoidsPattern PatternPerm.perm132 := by
  change (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm231 ↔ _
  rw [Equiv.Perm.avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm231]

private theorem avoids_revLeft_perm231 {n : ℕ} (ω : Perm (Fin n)) :
    (revLeftEquiv n ω).AvoidsPattern PatternPerm.perm231 ↔
      ω.AvoidsPattern PatternPerm.perm213 := by
  change (Fin.revPerm * ω).AvoidsPattern PatternPerm.perm231 ↔ _
  rw [Equiv.Perm.avoidsPattern_revPerm_mul_iff, PatternPerm.complement_perm231]

private theorem avoids_revComp_perm231 {n : ℕ} (ω : Perm (Fin n)) :
    (revCompEquiv n ω).AvoidsPattern PatternPerm.perm231 ↔
      ω.AvoidsPattern PatternPerm.perm312 := by
  change (Fin.revPerm * ω * Fin.revPerm).AvoidsPattern PatternPerm.perm231 ↔ _
  rw [Equiv.Perm.avoidsPattern_revComplement_iff, PatternPerm.revComplement_perm231]

/-- Distribution of `MND` over $S_n(231)$. -/
theorem card_avoids_perm231_mnd_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm231).filter fun ω ↦ permMnd ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [avoidsSet_perm231_eq_ssPerm, card_ssPerm_mnd_eq]

/-- Distribution of `MNA` over $S_n(231)$. -/
theorem card_avoids_perm231_mna_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm231).filter fun ω ↦ permMna ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [avoidsSet_perm231_eq_ssPerm, card_ssPerm_mna_eq]

/-- Distribution of `MND` over $S_n(132)$ via reversal (`perm132.reverse = perm231`). -/
theorem card_avoids_perm132_mnd_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm132).filter fun ω ↦ permMnd ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_filter_avoidsSet_eq_of_equiv (revRightEquiv n)
    (q := PatternPerm.perm231) (stat₂ := permMna)
    avoids_revRight_perm231 (fun ω ↦ permMna_mul_revPerm ω) k, card_avoids_perm231_mna_eq]

/-- Distribution of `MNA` over $S_n(132)$ via reversal (`perm132.reverse = perm231`). -/
theorem card_avoids_perm132_mna_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm132).filter fun ω ↦ permMna ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_filter_avoidsSet_eq_of_equiv (revRightEquiv n)
    (q := PatternPerm.perm231) (stat₂ := permMnd)
    avoids_revRight_perm231 (fun ω ↦ permMnd_mul_revPerm ω) k, card_avoids_perm231_mnd_eq]

/-- Distribution of `MND` over $S_n(213)$ via complement (`perm213.complement = perm231`). -/
theorem card_avoids_perm213_mnd_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm213).filter fun ω ↦ permMnd ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_filter_avoidsSet_eq_of_equiv (revLeftEquiv n)
    (q := PatternPerm.perm231) (stat₂ := permMna)
    avoids_revLeft_perm231 (fun ω ↦ permMna_revPerm_mul ω) k, card_avoids_perm231_mna_eq]

/-- Distribution of `MNA` over $S_n(213)$ via complement (`perm213.complement = perm231`). -/
theorem card_avoids_perm213_mna_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm213).filter fun ω ↦ permMna ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_filter_avoidsSet_eq_of_equiv (revLeftEquiv n)
    (q := PatternPerm.perm231) (stat₂ := permMnd)
    avoids_revLeft_perm231 (fun ω ↦ permMnd_revPerm_mul ω) k, card_avoids_perm231_mnd_eq]

/-- Distribution of `MND` over $S_n(312)$ via reverse-complement
(`perm312.revComplement = perm231`). -/
theorem card_avoids_perm312_mnd_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm312).filter fun ω ↦ permMnd ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_filter_avoidsSet_eq_of_equiv (revCompEquiv n)
    (q := PatternPerm.perm231) (stat₂ := permMnd)
    avoids_revComp_perm231 (fun ω ↦ permMnd_revComplement ω) k, card_avoids_perm231_mnd_eq]

/-- Distribution of `MNA` over $S_n(312)$ via reverse-complement
(`perm312.revComplement = perm231`). -/
theorem card_avoids_perm312_mna_eq (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm312).filter fun ω ↦ permMna ω = k).card =
      ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  rw [card_filter_avoidsSet_eq_of_equiv (revCompEquiv n)
    (q := PatternPerm.perm231) (stat₂ := permMna)
    avoids_revComp_perm231 (fun ω ↦ permMna_revComplement ω) k, card_avoids_perm231_mna_eq]

/-- For every pattern $p \in \{132, 213, 231, 312\}$, both `permMnd` and `permMna` have fiber
count $\frac{1}{n + 1} \binom{n + 1}{2k + 1} \binom{n + k}{k}$ over `avoidsSet n p`. -/
theorem card_avoids_four_patterns_mnd_mna {p : PatternPerm}
    (hp : p ∈ ({PatternPerm.perm132, PatternPerm.perm213, PatternPerm.perm231,
      PatternPerm.perm312} : Finset PatternPerm))
    (n k : ℕ) :
    ((avoidsSet n p).filter fun ω ↦ permMnd ω = k).card =
        ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) ∧
      ((avoidsSet n p).filter fun ω ↦ permMna ω = k).card =
        ((n + 1).choose (2 * k + 1) * (n + k).choose k) / (n + 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨card_avoids_perm132_mnd_eq n k, card_avoids_perm132_mna_eq n k⟩
  · exact ⟨card_avoids_perm213_mnd_eq n k, card_avoids_perm213_mna_eq n k⟩
  · exact ⟨card_avoids_perm231_mnd_eq n k, card_avoids_perm231_mna_eq n k⟩
  · exact ⟨card_avoids_perm312_mnd_eq n k, card_avoids_perm312_mna_eq n k⟩

private theorem wordMnd_eq_wordDes_of_no_three_dec {α : Type*} [LinearOrder α] :
    ∀ (w : List α),
      (∀ (i : ℕ) (h : i + 2 < w.length), ¬ (w[i + 2] < w[i + 1] ∧ w[i + 1] < w[i])) →
      wordMnd w = wordDes w
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: xs, hno => by
    have htail : ∀ (i : ℕ) (h : i + 2 < (b :: xs).length),
        ¬ ((b :: xs)[i + 2] < (b :: xs)[i + 1] ∧ (b :: xs)[i + 1] < (b :: xs)[i]) := by
      intro i hi
      have hi' : (i + 1) + 2 < (a :: b :: xs).length := by
        simp only [List.length_cons] at hi ⊢; omega
      simpa only [List.getElem_cons_succ] using hno (i + 1) hi'
    by_cases hba : b < a
    · cases xs with
      | nil => simp [hba]
      | cons c ys =>
        have h0 : 0 + 2 < (a :: b :: c :: ys).length := by simp
        have hnot_cb : ¬ c < b := fun hcb ↦ hno 0 h0 ⟨hcb, hba⟩
        have htail2 : ∀ (i : ℕ) (h : i + 2 < (c :: ys).length),
            ¬ ((c :: ys)[i + 2] < (c :: ys)[i + 1] ∧ (c :: ys)[i + 1] < (c :: ys)[i]) := by
          intro i hi
          have hi' : (i + 1) + 2 < (b :: c :: ys).length := by
            simp only [List.length_cons] at hi ⊢; omega
          simpa only [List.getElem_cons_succ] using htail (i + 1) hi'
        rw [wordMnd_cons_cons, wordDes_cons_cons, wordDes_cons_cons]
        simp only [hba, hnot_cb, ↓reduceIte, zero_add]
        rw [wordMnd_eq_wordDes_of_no_three_dec (c :: ys) htail2]
    · rw [wordMnd_cons_cons, wordDes_cons_cons]
      simp only [hba, ↓reduceIte, zero_add]
      exact wordMnd_eq_wordDes_of_no_three_dec (b :: xs) htail

/-- Every $321$-avoiding permutation has no overlapping descents, so `permMnd ω = ω.descentCount`.
-/
theorem permMnd_eq_descentCount_of_avoids_perm321 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm321) : permMnd ω = ω.descentCount := by
  rw [Equiv.Perm.avoidsPattern_perm321_iff] at h
  rw [permMnd_def, ← wordDes_toWord]
  refine wordMnd_eq_wordDes_of_no_three_dec ω.toWord fun i hi ↦ ?_
  have hn : i + 2 < n := by simpa using hi
  let i₀ : Fin n := ⟨i, by omega⟩
  let i₁ : Fin n := ⟨i + 1, by omega⟩
  let i₂ : Fin n := ⟨i + 2, hn⟩
  have h01 : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  have h12 : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  simpa [Equiv.Perm.getElem_toWord, i₀, i₁, i₂] using h i₀ i₁ i₂ h01 h12

/-- Every $123$-avoiding permutation has no overlapping ascents, so `permMna ω = ω.ascentCount`. -/
theorem permMna_eq_ascentCount_of_avoids_perm123 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm123) : permMna ω = ω.ascentCount := by
  have hrev : (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm321 := by
    rw [Equiv.Perm.avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm321]
    exact h
  have hdes : (ω * Fin.revPerm).descentCount = ω.ascentCount := by
    rw [← wordDes_toWord, Equiv.Perm.toWord_mul_revPerm, wordDes_reverse, wordAsc_toWord]
  rw [← permMnd_mul_revPerm, permMnd_eq_descentCount_of_avoids_perm321 hrev, hdes]

private theorem avoids_revRight_perm321 {n : ℕ} (ω : Perm (Fin n)) :
    (revRightEquiv n ω).AvoidsPattern PatternPerm.perm321 ↔
      ω.AvoidsPattern PatternPerm.perm123 := by
  change (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm321 ↔ _
  rw [Equiv.Perm.avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm321]

/-- On $321$-avoiding permutations of `Fin n`, `permMnd` has the same fiber counts as the classical
descent count `Equiv.Perm.descentCount`. -/
theorem card_avoids_perm321_mnd_eq_descentCount (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm321).filter fun ω ↦ permMnd ω = k).card =
      ((avoidsSet n PatternPerm.perm321).filter fun ω ↦ ω.descentCount = k).card := by
  refine congrArg Finset.card (Finset.filter_congr fun ω hω ↦ ?_)
  rw [permMnd_eq_descentCount_of_avoids_perm321 (mem_avoidsSet_iff.mp hω)]

/-- Reversal bijects $123$-avoiding permutations with `permMna ω = k` onto $321$-avoiding
permutations with `permMnd ω = k` (and hence with `ω.descentCount = k`). -/
theorem card_avoids_perm123_mna_eq_perm321_mnd (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm123).filter fun ω ↦ permMna ω = k).card =
      ((avoidsSet n PatternPerm.perm321).filter fun ω ↦ permMnd ω = k).card :=
  card_filter_avoidsSet_eq_of_equiv (revRightEquiv n)
    avoids_revRight_perm321 (fun ω ↦ permMnd_mul_revPerm ω) k

/-- Reversal bijects $123$-avoiding permutations with `permMnd ω = k` onto $321$-avoiding
permutations with `permMna ω = k` for all `n, k : ℕ`. -/
theorem card_avoids_perm123_mnd_eq_perm321_mna (n k : ℕ) :
    ((avoidsSet n PatternPerm.perm123).filter fun ω ↦ permMnd ω = k).card =
      ((avoidsSet n PatternPerm.perm321).filter fun ω ↦ permMna ω = k).card :=
  card_filter_avoidsSet_eq_of_equiv (revRightEquiv n)
    avoids_revRight_perm321 (fun ω ↦ permMna_mul_revPerm ω) k

private def wordMnaFast {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => if a < b then 1 + wordMnaFast xs else wordMnaFast (b :: xs)

private theorem wordMna_eq_fast {α : Type*} [LinearOrder α] :
    ∀ w : List α, wordMna w = wordMnaFast w
  | [] => by simp [wordMnaFast]
  | [_] => by simp [wordMnaFast]
  | a :: b :: xs => by
    rw [wordMna_cons_cons, wordMnaFast]
    split_ifs
    · rw [wordMna_eq_fast xs]
    · rw [wordMna_eq_fast (b :: xs)]

private theorem permMna_eq_fast {m : ℕ} (ω : Perm (Fin m)) :
    permMna ω = wordMnaFast ω.toWord := by
  rw [permMna_def, wordMna_eq_fast]

/-- Exact fiber counts of $321$-avoiding permutations of length $1 \le n \le 4$ with
`permMna ω = k`: row $n = 1$: `[1]`; row $n = 2$: `[1, 1]`; row $n = 3$: `[0, 5]`; row $n = 4$:
`[0, 8, 6]`. -/
theorem table2_small_values :
    ((avoidsSet 1 PatternPerm.perm321).filter fun ω ↦ permMna ω = 0).card = 1 ∧
      ((avoidsSet 2 PatternPerm.perm321).filter fun ω ↦ permMna ω = 0).card = 1 ∧
      ((avoidsSet 2 PatternPerm.perm321).filter fun ω ↦ permMna ω = 1).card = 1 ∧
      ((avoidsSet 3 PatternPerm.perm321).filter fun ω ↦ permMna ω = 0).card = 0 ∧
      ((avoidsSet 3 PatternPerm.perm321).filter fun ω ↦ permMna ω = 1).card = 5 ∧
      ((avoidsSet 4 PatternPerm.perm321).filter fun ω ↦ permMna ω = 0).card = 0 ∧
      ((avoidsSet 4 PatternPerm.perm321).filter fun ω ↦ permMna ω = 1).card = 8 ∧
      ((avoidsSet 4 PatternPerm.perm321).filter fun ω ↦ permMna ω = 2).card = 6 := by
  simp only [avoidsSet_def, permMna_eq_fast]
  decide

end PatternSymmetriesAnd321

end Papers.arxiv_2310_17236
end
