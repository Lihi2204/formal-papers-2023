module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adamoudis, K. A. Draziotis, D. Poulakis,
   "Attacking (EC)DSA scheme with ephemeral keys sharing specific bits", arXiv:2307.03979,
   https://arxiv.org/abs/2307.03979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Exact Rational Kannan Enumeration

This module implements and verifies Kannan's enumeration algorithm (`main.tex:382-388, 451-454,
461-463`; Hanrot–Stehlé Algorithm 10) over exact rational Gram–Schmidt coordinates provided by
`CslibFrontier.Algorithms.LatticeReduction.{LLL, RationalGramSchmidt}`.

## Main definitions

* `Papers.arxiv_2307_03979.validInts`: computable exact list of all integers `z` satisfying
  `(z - c)^2 < rem` for rationals `c, rem`.
* `Papers.arxiv_2307_03979.kannanEnumCoords`: recursive depth-first enumeration of all integer
  coordinate vectors `x : Fin d → ℤ` whose corresponding lattice point lies strictly inside the
  Euclidean ball of squared radius `Rsq` around `t`.
* `Papers.arxiv_2307_03979.kannanEnum`: list of all integer lattice vectors in the open ball
  `‖intToEuclidean u - ratToEuclidean t‖^2 < Rsq`.
* `Papers.arxiv_2307_03979.kannanEnumNodes`: exact recursive node count of the Kannan
  enumeration tree.

## Main results

* `Papers.arxiv_2307_03979.mem_kannanEnum_iff`: exact soundness and completeness of
  `kannanEnum` for any linearly independent integer basis `B`.
* `Papers.arxiv_2307_03979.nodup_kannanEnum`: duplicate-freeness of `kannanEnum`.
* `Papers.arxiv_2307_03979.length_kannanEnum_le_ncard`: the number of enumerated lattice
  vectors is at most `|closedBall (ratToEuclidean t) (Real.sqrt Rsq) ∩ L|`.
* `Papers.arxiv_2307_03979.kannanEnumNodes_le_prod`: exact Kannan enumeration tree-size upper
  bound `(d + 1) * ∏ j : Fin d, (2 * Real.sqrt Rsq / ‖gramSchmidt ℝ (realRows B) j‖ + 1)`.
* `Papers.arxiv_2307_03979.kannanEnumNodes_le_of_uniform_gso`: Hanrot–Stehlé uniform-GSO
  specialization `(d + 1) * (2 * Real.sqrt Rsq / c + 1) ^ d`.
-/

public section

namespace Papers.arxiv_2307_03979

open Cslib.Algorithms.LatticeReduction InnerProductSpace Metric

/-! ## Exact Integer Interval Enumeration -/

/-- Computable exact list of all integers `z` satisfying `((z : ℚ) - c) ^ 2 < rem`. -/
def validInts (c rem : ℚ) : List ℤ :=
  if rem ≤ 0 then []
  else
    let W : ℕ := Nat.sqrt (Nat.ceil rem) + 1
    let lo : ℤ := ⌊c⌋ - (W : ℤ)
    let hi : ℤ := ⌈c⌉ + (W : ℤ)
    let len : ℕ := (hi - lo + 1).toNat
    ((List.range len).map fun i : ℕ => lo + (i : ℤ)).filter fun z => ((z : ℚ) - c) ^ 2 < rem

/-- Exact membership specification for `validInts`. -/
theorem mem_validInts_iff (c rem : ℚ) (z : ℤ) :
    z ∈ validInts c rem ↔ ((z : ℚ) - c) ^ 2 < rem := by
  unfold validInts
  by_cases hrem : rem ≤ 0
  · simp only [hrem, ↓reduceIte, List.not_mem_nil, false_iff, not_lt]
    exact le_trans hrem (sq_nonneg _)
  · simp only [hrem, ↓reduceIte, List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hlt⟩
      exact hlt
    · intro hlt
      refine ⟨?_, hlt⟩
      set W : ℕ := Nat.sqrt (Nat.ceil rem) + 1 with hW_def
      have hceil : rem ≤ (Nat.ceil rem : ℚ) := Nat.le_ceil rem
      have hlt_sq : Nat.ceil rem < W ^ 2 := by
        simpa [hW_def, sq] using Nat.lt_succ_sqrt (Nat.ceil rem)
      have hrem_lt_Wsq : rem < (W : ℚ) ^ 2 := by
        have hq : (Nat.ceil rem : ℚ) < (W : ℚ) ^ 2 := by exact_mod_cast hlt_sq
        exact lt_of_le_of_lt hceil hq
      have hsq_lt : ((z : ℚ) - c) ^ 2 < (W : ℚ) ^ 2 := lt_trans hlt hrem_lt_Wsq
      have habs : |(z : ℚ) - c| < (W : ℚ) := by
        have hW_nonneg : (0 : ℚ) ≤ (W : ℚ) := Nat.cast_nonneg W
        rw [abs_lt]
        constructor <;> nlinarith
      rw [abs_lt] at habs
      have hfloor : (⌊c⌋ : ℚ) ≤ c := Int.floor_le c
      have hceil_c : c ≤ (⌈c⌉ : ℚ) := Int.le_ceil c
      have hlo : ⌊c⌋ - (W : ℤ) ≤ z := by
        have hq : ((⌊c⌋ - (W : ℤ) : ℤ) : ℚ) < (z : ℚ) := by
          push_cast
          linarith
        exact le_of_lt (by exact_mod_cast hq)
      have hhi : z ≤ ⌈c⌉ + (W : ℤ) := by
        have hq : (z : ℚ) < ((⌈c⌉ + (W : ℤ) : ℤ) : ℚ) := by
          push_cast
          linarith
        exact le_of_lt (by exact_mod_cast hq)
      refine ⟨(z - (⌊c⌋ - (W : ℤ))).toNat, ?_, ?_⟩
      · rw [List.mem_range]
        omega
      · omega

theorem nodup_validInts (c rem : ℚ) : (validInts c rem).Nodup := by
  unfold validInts
  split_ifs
  · exact List.nodup_nil
  · refine List.Nodup.filter _
      (List.Nodup.map (f := fun i : ℕ => ⌊c⌋ - ↑(Nat.sqrt (Nat.ceil rem) + 1) + (i : ℤ))
        ?_ List.nodup_range)
    intro a b hab
    dsimp at hab
    omega

/-- Upper bound on the number of integers in `validInts c rem`: at most `2 * √rem + 1`. -/
theorem length_validInts_le (c rem : ℚ) (hrem : 0 ≤ rem) :
    ((validInts c rem).length : ℝ) ≤ 2 * Real.sqrt (rem : ℝ) + 1 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (rem : ℝ) := Real.sqrt_nonneg _
  by_cases hemp : validInts c rem = []
  · rw [hemp, List.length_nil, Nat.cast_zero]
    linarith
  · let S : Finset ℤ := (validInts c rem).toFinset
    have hcard : (validInts c rem).length = S.card :=
      (List.toFinset_card_of_nodup (nodup_validInts c rem)).symm
    rw [hcard]
    have hne : S.Nonempty := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (validInts c rem) hemp
      exact ⟨z, List.mem_toFinset.mpr hz⟩
    let m : ℤ := S.min' hne
    let M : ℤ := S.max' hne
    have hsub : S ⊆ Finset.Icc m M := fun z hz =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S z hz, Finset.le_max' S z hz⟩
    have hcard_le : S.card ≤ (M - m + 1).toNat := by
      calc S.card ≤ (Finset.Icc m M).card := Finset.card_le_card hsub
        _ = (M + 1 - m).toNat := Int.card_Icc m M
        _ = (M - m + 1).toNat := by congr 1; omega
    have hm_le_M : m ≤ M := Finset.min'_le S M (Finset.max'_mem S hne)
    have hcard_real : (S.card : ℝ) ≤ (M : ℝ) - (m : ℝ) + 1 := by
      have hnat : (S.card : ℤ) ≤ M - m + 1 := by omega
      exact_mod_cast hnat
    have hbound : ∀ z ∈ S, |(z : ℝ) - (c : ℝ)| < Real.sqrt (rem : ℝ) := by
      intro z hz
      have hq : ((z : ℚ) - c) ^ 2 < rem := (mem_validInts_iff c rem z).mp (List.mem_toFinset.mp hz)
      have hr : ((z : ℝ) - (c : ℝ)) ^ 2 < (rem : ℝ) := by exact_mod_cast hq
      have hsq : Real.sqrt (rem : ℝ) ^ 2 = (rem : ℝ) := Real.sq_sqrt (by exact_mod_cast hrem)
      rw [abs_lt]
      constructor <;> nlinarith
    have hm_lt := abs_lt.mp (hbound m (Finset.min'_mem S hne))
    have hM_lt := abs_lt.mp (hbound M (Finset.max'_mem S hne))
    linarith

/-! ## Rational Gram–Schmidt Helpers and Pythagorean Decomposition -/

/-- Exact rational squared norm `‖b_k*‖^2` of the `k`-th Gram–Schmidt row of `G`. -/
def gsNormSq {d : ℕ} (G : Vector (Vector ℚ d) d) (k : Fin d) : ℚ :=
  dotProduct (fun c : Fin d => G[k][c]) (fun c : Fin d => G[k][c])

theorem cast_gsNormSq {d : ℕ} (B : Vector (Vector ℤ d) d) (k : Fin d) :
    (gsNormSq (gramSchmidtRows B) k : ℝ) = ‖gramSchmidt ℝ (realRows B) k‖ ^ 2 := by
  have hG := isGramSchmidtRows_gramSchmidtRows B
  rw [← hG.ratToEuclidean_eq k, norm_sq_ratToEuclidean, gsNormSq]

theorem gsNormSq_pos {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (k : Fin d) :
    0 < gsNormSq (gramSchmidtRows B) k := by
  have hne : gramSchmidt ℝ (realRows B) k ≠ 0 := gramSchmidt_ne_zero k hli
  have hpos : (0 : ℝ) < ‖gramSchmidt ℝ (realRows B) k‖ ^ 2 := by positivity
  rw [← cast_gsNormSq B k] at hpos
  exact_mod_cast hpos

/-- Rational shift `c_k = t_k - ∑_{i > k} x_i * μ_{i, k}` at level `k` of Kannan enumeration. -/
def kannanShift {d : ℕ} (G : Vector (Vector ℚ d) d) (B : Vector (Vector ℤ d) d)
    (tCoord : Fin d → ℚ) (k : Fin d) (x : Fin d → ℤ) : ℚ :=
  tCoord k - ∑ i : Fin d, if k < i then (x i : ℚ) * gsCoeff G B i k else 0

theorem kannanShift_congr {d : ℕ} (G : Vector (Vector ℚ d) d) (B : Vector (Vector ℤ d) d)
    (tCoord : Fin d → ℚ) (k : Fin d) {x y : Fin d → ℤ}
    (hxy : ∀ i : Fin d, k < i → x i = y i) :
    kannanShift G B tCoord k x = kannanShift G B tCoord k y := by
  unfold kannanShift
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [hxy i h]
  · rfl

/-- Exact Gram–Schmidt Pythagorean decomposition of `‖∑ x_i b_i - t‖^2`. -/
theorem norm_sq_sub_eq_sum_gs {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) (x : Fin d → ℤ) :
    let G := gramSchmidtRows B
    let tCoord : Fin d → ℚ := fun k => projCoeff (fun c => G[k][c]) t
    ‖intToEuclidean (∑ i, x i • rows B i) - ratToEuclidean t‖ ^ 2 =
      ∑ k : Fin d,
        (((x k : ℚ) - kannanShift G B tCoord k x : ℚ) : ℝ) ^ 2 *
          ‖gramSchmidt ℝ (realRows B) k‖ ^ 2 := by
  intro G tCoord
  by_cases hd : d = 0
  · subst hd
    have h0 : intToEuclidean (∑ i : Fin 0, x i • rows B i) - ratToEuclidean t = 0 := by
      ext k
      exact k.elim0
    rw [h0]
    simp
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hG : IsGramSchmidtRows G B := isGramSchmidtRows_gramSchmidtRows B
  let gs : Fin d → EuclideanSpace ℝ (Fin d) := gramSchmidt ℝ (realRows B)
  have hgs_li : LinearIndependent ℝ gs := gramSchmidt_linearIndependent hli
  have hgs_orth : ∀ i j : Fin d, i ≠ j → inner ℝ (gs i) (gs j) = 0 := fun _ _ hij =>
    gramSchmidt_orthogonal (𝕜 := ℝ) (realRows B) hij
  have ht_decomp : ratToEuclidean t = ∑ k : Fin d, (tCoord k : ℝ) • gs k := by
    let bgs : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank hgs_li
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have hbgs_coe : ∀ k : Fin d, bgs k = gs k := fun k => by simp [bgs]
    have hsum := (bgs.sum_repr (ratToEuclidean t)).symm
    have hrepr : ∀ k : Fin d, bgs.repr (ratToEuclidean t) k = (tCoord k : ℝ) := by
      intro k
      have hinner : inner ℝ (gs k) (ratToEuclidean t) =
          bgs.repr (ratToEuclidean t) k * ‖gs k‖ ^ 2 := by
        conv_lhs => rw [hsum]
        rw [inner_sum]
        rw [Finset.sum_eq_single k]
        · rw [hbgs_coe k, inner_smul_right, real_inner_self_eq_norm_sq]
        · intro j _ hjk
          rw [hbgs_coe j, inner_smul_right, hgs_orth k j hjk.symm, mul_zero]
        · intro hk
          exact (hk (Finset.mem_univ k)).elim
      have hcast : (tCoord k : ℝ) = inner ℝ (gs k) (ratToEuclidean t) / ‖gs k‖ ^ 2 := by
        simp only [tCoord, cast_projCoeff, hG.ratToEuclidean_eq k, gs]
      have hne : ‖gs k‖ ^ 2 ≠ 0 := by
        have h0 : gs k ≠ 0 := gramSchmidt_ne_zero k hli
        positivity
      rw [hcast, hinner, mul_div_cancel_right₀ _ hne]
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun k _ => by rw [hrepr k, hbgs_coe k]
  have hu_decomp : intToEuclidean (∑ i, x i • rows B i) =
      ∑ k : Fin d,
        ((x k : ℝ) + ∑ i : Fin d, if k < i then (x i : ℝ) * (gsCoeff G B i k : ℝ) else 0) •
          gs k := by
    rw [map_sum]
    have hstep1 :
        ∑ i : Fin d, intToEuclidean (x i • rows B i) =
          ∑ i : Fin d, ∑ k : Fin d,
            (if k = i then (x i : ℝ) else if k < i then (x i : ℝ) * (gsCoeff G B i k : ℝ) else 0) •
              gs k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, ← realRows_eq_intToEuclidean, ← Int.cast_smul_eq_zsmul ℝ]
      have hgs_eq := gramSchmidt_add_sum_coeff (𝕜 := ℝ) (realRows B) i
      rw [hgs_eq, smul_add, Finset.smul_sum]
      have hsum_split :
          ∑ k : Fin d,
              (if k = i then (x i : ℝ)
                else if k < i then (x i : ℝ) * (gsCoeff G B i k : ℝ) else 0) • gs k =
            (x i : ℝ) • gs i +
              ∑ k ∈ Finset.Iio i, ((x i : ℝ) * (gsCoeff G B i k : ℝ)) • gs k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · calc ∑ k ∈ Finset.univ.erase i,
                  (if k = i then (x i : ℝ)
                    else if k < i then (x i : ℝ) * (gsCoeff G B i k : ℝ) else 0) • gs k
              = ∑ k ∈ Finset.Iio i,
                  (if k = i then (x i : ℝ)
                    else if k < i then (x i : ℝ) * (gsCoeff G B i k : ℝ) else 0) • gs k := by
                symm
                refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
                · exact Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ k⟩
                · have hne : k ≠ i := (Finset.mem_erase.mp hk).1
                  have hnotlt : ¬ k < i := fun h => hnot (Finset.mem_Iio.mpr h)
                  simp [hne, hnotlt]
            _ = ∑ k ∈ Finset.Iio i, ((x i : ℝ) * (gsCoeff G B i k : ℝ)) • gs k := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hne : k ≠ i := (Finset.mem_Iio.mp hk).ne
                have hlt : k < i := Finset.mem_Iio.mp hk
                simp [hne, hlt]
      rw [hsum_split]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [← smul_assoc, smul_eq_mul, hG.cast_gsCoeff i k, gs]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : k ≠ i := (Finset.mem_erase.mp hi).1.symm
    simp [hne]
  have hdiff : intToEuclidean (∑ i, x i • rows B i) - ratToEuclidean t =
      ∑ k : Fin d, (((x k : ℚ) - kannanShift G B tCoord k x : ℚ) : ℝ) • gs k := by
    rw [hu_decomp, ht_decomp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul]
    congr 1
    simp only [kannanShift]
    push_cast
    have hsum_cast :
        ∑ i : Fin d, ((if k < i then (x i : ℚ) * gsCoeff G B i k else 0 : ℚ) : ℝ) =
          ∑ i : Fin d, if k < i then (x i : ℝ) * (gsCoeff G B i k : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hsum_cast]
    ring
  rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  · intro j _ hjk
    rw [inner_smul_left, inner_smul_right, hgs_orth k j hjk.symm, mul_zero, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-! ## Recursive Kannan Enumeration and Node Counter -/

/-- Recursive coordinate enumeration from `k - 1` down to `0`, maintaining partial squared
distance `acc = ∑_{j ≥ k} (x_j - c_j)^2 * ‖b_j*‖^2`. -/
def kannanEnumCoordsAux {d : ℕ} (G : Vector (Vector ℚ d) d) (B : Vector (Vector ℤ d) d)
    (tCoord : Fin d → ℚ) (Rsq : ℚ) :
    (k : ℕ) → k ≤ d → (Fin d → ℤ) → ℚ → List (Fin d → ℤ)
  | 0, _, x, acc => if acc < Rsq then [x] else []
  | k + 1, hk, x, acc =>
      let kf : Fin d := ⟨k, hk⟩
      let dk : ℚ := gsNormSq G kf
      if dk ≤ 0 then []
      else
        let c : ℚ := kannanShift G B tCoord kf x
        let zs : List ℤ := validInts c ((Rsq - acc) / dk)
        zs.flatMap fun z =>
          kannanEnumCoordsAux G B tCoord Rsq k (Nat.le_of_succ_le hk)
            (Function.update x kf z) (acc + ((z : ℚ) - c) ^ 2 * dk)

/-- Exact recursive node count of `kannanEnumCoordsAux`. -/
def kannanEnumNodesAux {d : ℕ} (G : Vector (Vector ℚ d) d) (B : Vector (Vector ℤ d) d)
    (tCoord : Fin d → ℚ) (Rsq : ℚ) :
    (k : ℕ) → k ≤ d → (Fin d → ℤ) → ℚ → ℕ
  | 0, _, _, _ => 1
  | k + 1, hk, x, acc =>
      let kf : Fin d := ⟨k, hk⟩
      let dk : ℚ := gsNormSq G kf
      if dk ≤ 0 then 1
      else
        let c : ℚ := kannanShift G B tCoord kf x
        let zs : List ℤ := validInts c ((Rsq - acc) / dk)
        1 + (zs.map fun z =>
          kannanEnumNodesAux G B tCoord Rsq k (Nat.le_of_succ_le hk)
            (Function.update x kf z) (acc + ((z : ℚ) - c) ^ 2 * dk)).sum

/-- Enumerates all integer coordinate vectors `x : Fin d → ℤ` whose lattice vector lies in the
open Euclidean ball `‖∑ x_i b_i - t‖^2 < Rsq`. -/
def kannanEnumCoords {d : ℕ} (B : Vector (Vector ℤ d) d) (t : Fin d → ℚ) (Rsq : ℚ) :
    List (Fin d → ℤ) :=
  let G := gramSchmidtRows B
  let tCoord : Fin d → ℚ := fun k => projCoeff (fun c => G[k][c]) t
  kannanEnumCoordsAux G B tCoord Rsq d le_rfl (fun _ => 0) 0

/-- Enumerates all integer lattice vectors `u ∈ span_ℤ(rows B)` satisfying
`‖intToEuclidean u - ratToEuclidean t‖^2 < Rsq`. -/
def kannanEnum {d : ℕ} (B : Vector (Vector ℤ d) d) (t : Fin d → ℚ) (Rsq : ℚ) :
    List (Fin d → ℤ) :=
  (kannanEnumCoords B t Rsq).map fun x => ∑ i : Fin d, x i • rows B i

/-- Total recursive tree nodes visited by `kannanEnum B t Rsq`. -/
def kannanEnumNodes {d : ℕ} (B : Vector (Vector ℤ d) d) (t : Fin d → ℚ) (Rsq : ℚ) : ℕ :=
  let G := gramSchmidtRows B
  let tCoord : Fin d → ℚ := fun k => projCoeff (fun c => G[k][c]) t
  kannanEnumNodesAux G B tCoord Rsq d le_rfl (fun _ => 0) 0

/-! ## Correctness, Duplicate-Freeness, and Tree-Size Bounds -/

private def partialSumSq {d : ℕ} (G : Vector (Vector ℚ d) d) (B : Vector (Vector ℤ d) d)
    (tCoord : Fin d → ℚ) (k : ℕ) (x : Fin d → ℤ) : ℚ :=
  ∑ j : Fin d,
    if k ≤ j.val then ((x j : ℚ) - kannanShift G B tCoord j x) ^ 2 * gsNormSq G j else 0

private theorem partialSumSq_eq_add {d : ℕ} (G : Vector (Vector ℚ d) d)
    (B : Vector (Vector ℤ d) d) (tCoord : Fin d → ℚ) {k : ℕ} (hk : k < d) (x : Fin d → ℤ) :
    partialSumSq G B tCoord k x =
      partialSumSq G B tCoord (k + 1) x +
        ((x ⟨k, hk⟩ : ℚ) - kannanShift G B tCoord ⟨k, hk⟩ x) ^ 2 * gsNormSq G ⟨k, hk⟩ := by
  unfold partialSumSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin d))]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin d))]
  have hkf : ¬ k + 1 ≤ (⟨k, hk⟩ : Fin d).val := by simp
  simp only [le_refl, ↓reduceIte, hkf, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hj).1
  have hne_val : j.val ≠ k := fun h => hne (Fin.ext h)
  have hiff : k ≤ j.val ↔ k + 1 ≤ j.val := by omega
  simp [hiff]

private theorem partialSumSq_congr {d : ℕ} (G : Vector (Vector ℚ d) d)
    (B : Vector (Vector ℤ d) d) (tCoord : Fin d → ℚ) (k : ℕ) {x y : Fin d → ℤ}
    (hxy : ∀ j : Fin d, k ≤ j.val → x j = y j) :
    partialSumSq G B tCoord k x = partialSumSq G B tCoord k y := by
  unfold partialSumSq
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [hxy j h, kannanShift_congr G B tCoord j fun i hi => hxy i (by
      have : j.val < i.val := hi
      omega)]
  · rfl

private theorem partialSumSq_le_full {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (tCoord : Fin d → ℚ) (k : ℕ) (x : Fin d → ℤ) :
    partialSumSq (gramSchmidtRows B) B tCoord k x ≤
      partialSumSq (gramSchmidtRows B) B tCoord 0 x := by
  unfold partialSumSq
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ j.val := Nat.zero_le _
  simp only [h0, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (gsNormSq_pos B hli j).le

private theorem mem_kannanEnumCoordsAux_iff {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (tCoord : Fin d → ℚ) (Rsq : ℚ) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : Fin d → ℤ) (acc : ℚ),
      acc = partialSumSq (gramSchmidtRows B) B tCoord k x →
      ∀ y : Fin d → ℤ,
        y ∈ kannanEnumCoordsAux (gramSchmidtRows B) B tCoord Rsq k hk x acc ↔
          (∀ j : Fin d, k ≤ j.val → y j = x j) ∧
          partialSumSq (gramSchmidtRows B) B tCoord 0 y < Rsq
  | 0, hk, x, acc, hacc, y => by
    simp only [kannanEnumCoordsAux]
    split_ifs with hlt
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun _ _ => rfl, hacc ▸ hlt⟩
      · rintro ⟨heq, _⟩
        ext j
        exact heq j (Nat.zero_le _)
    · simp only [List.not_mem_nil, false_iff, not_and, not_lt]
      intro heq
      have hxy : y = x := funext fun j => heq j (Nat.zero_le _)
      subst hxy
      rw [← hacc]
      exact not_lt.mp hlt
  | k + 1, hk, x, acc, hacc, y => by
    set G := gramSchmidtRows B
    set kf : Fin d := ⟨k, hk⟩
    have hdk_pos : 0 < gsNormSq G kf := gsNormSq_pos B hli kf
    have hnotle : ¬ gsNormSq G ⟨k, hk⟩ ≤ 0 := not_le.mpr hdk_pos
    simp only [kannanEnumCoordsAux, hnotle, ↓reduceIte, List.mem_flatMap]
    set c : ℚ := kannanShift G B tCoord kf x
    constructor
    · rintro ⟨z, hz, hy⟩
      have hacc' : acc + ((z : ℚ) - c) ^ 2 * gsNormSq G kf =
          partialSumSq G B tCoord k (Function.update x kf z) := by
        rw [partialSumSq_eq_add G B tCoord hk]
        have hpart : partialSumSq G B tCoord (k + 1) (Function.update x kf z) = acc := by
          rw [hacc]
          refine partialSumSq_congr G B tCoord (k + 1) fun j hj => ?_
          have hne : j ≠ kf := fun h => by
            have := congrArg Fin.val h
            simp [kf] at this
            omega
          exact Function.update_of_ne hne z x
        have hshift : kannanShift G B tCoord kf (Function.update x kf z) = c := by
          refine kannanShift_congr G B tCoord kf fun i hi => ?_
          exact Function.update_of_ne (ne_of_gt hi) z x
        rw [hpart, hshift, Function.update_self]
      have ih := (mem_kannanEnumCoordsAux_iff B hli tCoord Rsq k (Nat.le_of_succ_le hk)
        (Function.update x kf z) _ hacc' y).mp hy
      refine ⟨fun j hj => ?_, ih.2⟩
      have hne : j ≠ kf := fun h => by
        have := congrArg Fin.val h
        simp [kf] at this
        omega
      rw [ih.1 j (by omega), Function.update_of_ne hne z x]
    · rintro ⟨heq, hfull⟩
      refine ⟨y kf, ?_, ?_⟩
      · rw [mem_validInts_iff, lt_div_iff₀ hdk_pos]
        have hpart_le : partialSumSq G B tCoord k y ≤ partialSumSq G B tCoord 0 y :=
          partialSumSq_le_full B hli tCoord k y
        have hpart_lt : partialSumSq G B tCoord k y < Rsq := lt_of_le_of_lt hpart_le hfull
        rw [partialSumSq_eq_add G B tCoord hk y] at hpart_lt
        have hpart1 : partialSumSq G B tCoord (k + 1) y = acc := by
          rw [hacc]
          exact partialSumSq_congr G B tCoord (k + 1) heq
        have hshift : kannanShift G B tCoord kf y = c :=
          kannanShift_congr G B tCoord kf fun i hi => heq i hi
        rw [hpart1, hshift] at hpart_lt
        linarith
      · have hacc' : acc + ((y kf : ℚ) - c) ^ 2 * gsNormSq G kf =
            partialSumSq G B tCoord k (Function.update x kf (y kf)) := by
          rw [partialSumSq_eq_add G B tCoord hk]
          have hpart : partialSumSq G B tCoord (k + 1) (Function.update x kf (y kf)) = acc := by
            rw [hacc]
            refine partialSumSq_congr G B tCoord (k + 1) fun j hj => ?_
            have hne : j ≠ kf := fun h => by
              have := congrArg Fin.val h
              simp [kf] at this
              omega
            exact Function.update_of_ne hne (y kf) x
          have hshift : kannanShift G B tCoord kf (Function.update x kf (y kf)) = c := by
            refine kannanShift_congr G B tCoord kf fun i hi => ?_
            exact Function.update_of_ne (ne_of_gt hi) (y kf) x
          rw [hpart, hshift, Function.update_self]
        rw [mem_kannanEnumCoordsAux_iff B hli tCoord Rsq k (Nat.le_of_succ_le hk)
          (Function.update x kf (y kf)) _ hacc' y]
        refine ⟨fun j hj => ?_, hfull⟩
        by_cases hjk : j = kf
        · subst hjk
          simp
        · rw [Function.update_of_ne hjk]
          have hjgt : k + 1 ≤ j.val := by
            have hval : j.val ≠ k := fun h => hjk (Fin.ext h)
            omega
          exact heq j hjgt

private theorem nodup_kannanEnumCoordsAux {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (tCoord : Fin d → ℚ) (Rsq : ℚ) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : Fin d → ℤ) (acc : ℚ),
      acc = partialSumSq (gramSchmidtRows B) B tCoord k x →
      (kannanEnumCoordsAux (gramSchmidtRows B) B tCoord Rsq k hk x acc).Nodup
  | 0, _, x, acc, _ => by
    simp only [kannanEnumCoordsAux]
    split_ifs
    · exact List.nodup_singleton x
    · exact List.nodup_nil
  | k + 1, hk, x, acc, hacc => by
    set G := gramSchmidtRows B
    set kf : Fin d := ⟨k, hk⟩
    have hdk_pos : 0 < gsNormSq G kf := gsNormSq_pos B hli kf
    have hnotle : ¬ gsNormSq G ⟨k, hk⟩ ≤ 0 := not_le.mpr hdk_pos
    simp only [kannanEnumCoordsAux, hnotle, ↓reduceIte]
    set c : ℚ := kannanShift G B tCoord kf x
    have hacc_upd : ∀ z : ℤ,
        acc + ((z : ℚ) - c) ^ 2 * gsNormSq G kf =
          partialSumSq G B tCoord k (Function.update x kf z) := by
      intro z
      rw [partialSumSq_eq_add G B tCoord hk]
      have hpart : partialSumSq G B tCoord (k + 1) (Function.update x kf z) = acc := by
        rw [hacc]
        refine partialSumSq_congr G B tCoord (k + 1) fun j hj => ?_
        have hne : j ≠ kf := fun h => by
          have := congrArg Fin.val h
          simp [kf] at this
          omega
        exact Function.update_of_ne hne z x
      have hshift : kannanShift G B tCoord kf (Function.update x kf z) = c :=
        kannanShift_congr G B tCoord kf fun i hi => Function.update_of_ne (ne_of_gt hi) z x
      rw [hpart, hshift, Function.update_self]
    rw [List.nodup_flatMap]
    refine ⟨fun z _ => nodup_kannanEnumCoordsAux B hli tCoord Rsq k (Nat.le_of_succ_le hk)
      (Function.update x kf z) _ (hacc_upd z), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (nodup_validInts c ((Rsq - acc) / gsNormSq G kf))
    intro z₁ z₂ _ _ hne y hy₁ hy₂
    have h1 := ((mem_kannanEnumCoordsAux_iff B hli tCoord Rsq k (Nat.le_of_succ_le hk)
      (Function.update x kf z₁) _ (hacc_upd z₁) y).mp hy₁).1 kf le_rfl
    have h2 := ((mem_kannanEnumCoordsAux_iff B hli tCoord Rsq k (Nat.le_of_succ_le hk)
      (Function.update x kf z₂) _ (hacc_upd z₂) y).mp hy₂).1 kf le_rfl
    simp only [Function.update_self] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Exact soundness and completeness of `kannanEnumCoords`. -/
theorem mem_kannanEnumCoords_iff {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) (Rsq : ℚ) (x : Fin d → ℤ) :
    x ∈ kannanEnumCoords B t Rsq ↔
      ‖intToEuclidean (∑ i, x i • rows B i) - ratToEuclidean t‖ ^ 2 < (Rsq : ℝ) := by
  unfold kannanEnumCoords
  have hacc0 : (0 : ℚ) = partialSumSq (gramSchmidtRows B) B
      (fun k => projCoeff (fun c => (gramSchmidtRows B)[k][c]) t) d (fun _ => 0) := by
    unfold partialSumSq
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ d ≤ j.val := not_le.mpr j.isLt
    simp [hnot]
  rw [mem_kannanEnumCoordsAux_iff B hli _ Rsq d le_rfl (fun _ => 0) 0 hacc0 x]
  have htriv : (∀ j : Fin d, d ≤ j.val → x j = (0 : ℤ)) := fun j hj =>
    absurd hj (not_le.mpr j.isLt)
  have hiff_triv :
      ((∀ j : Fin d, d ≤ j.val → x j = 0) ∧
        partialSumSq (gramSchmidtRows B) B
          (fun k => projCoeff (fun c => (gramSchmidtRows B)[k][c]) t) 0 x < Rsq) ↔
      partialSumSq (gramSchmidtRows B) B
        (fun k => projCoeff (fun c => (gramSchmidtRows B)[k][c]) t) 0 x < Rsq :=
    and_iff_right htriv
  rw [hiff_triv]
  have hsum_cast :
      ((partialSumSq (gramSchmidtRows B) B
        (fun k => projCoeff (fun c => (gramSchmidtRows B)[k][c]) t) 0 x : ℚ) : ℝ) =
      ‖intToEuclidean (∑ i, x i • rows B i) - ratToEuclidean t‖ ^ 2 := by
    rw [norm_sq_sub_eq_sum_gs B hli t x, partialSumSq]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : 0 ≤ j.val := Nat.zero_le _
    simp only [h0, ↓reduceIte]
    push_cast
    rw [cast_gsNormSq]
  rw [← hsum_cast]
  exact Rat.cast_lt.symm

theorem nodup_kannanEnumCoords {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) (Rsq : ℚ) :
    (kannanEnumCoords B t Rsq).Nodup := by
  unfold kannanEnumCoords
  have hacc0 : (0 : ℚ) = partialSumSq (gramSchmidtRows B) B
      (fun k => projCoeff (fun c => (gramSchmidtRows B)[k][c]) t) d (fun _ => 0) := by
    unfold partialSumSq
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ d ≤ j.val := not_le.mpr j.isLt
    simp [hnot]
  exact nodup_kannanEnumCoordsAux B hli _ Rsq d le_rfl _ 0 hacc0

/-- Exact soundness and completeness of `kannanEnum` (`main.tex:382-383, 451-454`): `uInt` is
returned by `kannanEnum B t Rsq` if and only if `uInt ∈ span_ℤ(rows B)` and
`‖intToEuclidean uInt - ratToEuclidean t‖ ^ 2 < Rsq`. -/
theorem mem_kannanEnum_iff {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) (Rsq : ℚ) (uInt : Fin d → ℤ) :
    uInt ∈ kannanEnum B t Rsq ↔
      uInt ∈ Submodule.span ℤ (Set.range (rows B)) ∧
      ‖intToEuclidean uInt - ratToEuclidean t‖ ^ 2 < (Rsq : ℝ) := by
  unfold kannanEnum
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rw [Submodule.mem_span_range_iff_exists_fun]; exact ⟨x, rfl⟩,
      (mem_kannanEnumCoords_iff B hli t Rsq x).mp hx⟩
  · rintro ⟨hu, hlt⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, (mem_kannanEnumCoords_iff B hli t Rsq x).mpr hlt, rfl⟩

/-- Duplicate-freeness of `kannanEnum` for every linearly independent integer basis `B`. -/
theorem nodup_kannanEnum {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) (Rsq : ℚ) :
    (kannanEnum B t Rsq).Nodup := by
  unfold kannanEnum
  refine List.Nodup.map ?_ (nodup_kannanEnumCoords B hli t Rsq)
  intro x y hxy
  have hreal : ∑ i : Fin d, (x i : ℝ) • realRows B i = ∑ i : Fin d, (y i : ℝ) • realRows B i := by
    have h := congrArg intToEuclidean hxy
    simp only [map_sum, map_zsmul, ← realRows_eq_intToEuclidean] at h
    simpa only [← Int.cast_smul_eq_zsmul ℝ] using h
  have hsub : ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) • realRows B i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hreal, sub_self]
  have hzero := Fintype.linearIndependent_iff.mp hli _ hsub
  ext i
  have hi : (x i : ℝ) = (y i : ℝ) := sub_eq_zero.mp (hzero i)
  exact_mod_cast hi

/-- The number of vectors returned by `kannanEnum B t Rsq` is bounded above by the lattice point
count in the closed ball of radius `√Rsq`. -/
theorem length_kannanEnum_le_ncard {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) {Rsq : ℚ} (hRsq : 0 ≤ Rsq)
    (hfin : (closedBall (ratToEuclidean t) (Real.sqrt (Rsq : ℝ)) ∩
      (Submodule.span ℤ (Set.range (realRows B)) : Set (EuclideanSpace ℝ (Fin d)))).Finite) :
    (kannanEnum B t Rsq).length ≤
      (closedBall (ratToEuclidean t) (Real.sqrt (Rsq : ℝ)) ∩
        (Submodule.span ℤ (Set.range (realRows B)) : Set (EuclideanSpace ℝ (Fin d)))).ncard := by
  have hnodup : ((kannanEnum B t Rsq).map intToEuclidean).Nodup :=
    (nodup_kannanEnum B hli t Rsq).map intToEuclidean_injective
  have hlen : (kannanEnum B t Rsq).length =
      ((kannanEnum B t Rsq).map intToEuclidean).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  rw [hlen, Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_card fun v hv => ?_
  rw [List.mem_toFinset, List.mem_map] at hv
  obtain ⟨uInt, hu, rfl⟩ := hv
  obtain ⟨hspan, hlt⟩ := (mem_kannanEnum_iff B hli t Rsq uInt).mp hu
  rw [hfin.mem_toFinset]
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have hsq : Real.sqrt (Rsq : ℝ) ^ 2 = (Rsq : ℝ) := Real.sq_sqrt (by exact_mod_cast hRsq)
    nlinarith [norm_nonneg (intToEuclidean uInt - ratToEuclidean t), Real.sqrt_nonneg (Rsq : ℝ)]
  · rw [span_realRows]
    exact Submodule.mem_map_of_mem hspan

private noncomputable def enumTreeBound {d : ℕ} (B : Vector (Vector ℤ d) d) (Rsq : ℚ) :
    (k : ℕ) → k ≤ d → ℝ
  | 0, _ => 1
  | k + 1, hk =>
      1 + (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) ⟨k, hk⟩‖ + 1) *
        enumTreeBound B Rsq k (Nat.le_of_succ_le hk)

private theorem enumTreeBound_le {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) {Rsq : ℚ} (hRsq : 0 ≤ Rsq) :
    ∀ (k : ℕ) (hk : k ≤ d),
      enumTreeBound B Rsq k hk ≤
        ((k + 1 : ℕ) : ℝ) *
          ∏ j : Fin d,
            if j.val < k then
              (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1)
            else 1
  | 0, _ => by simp [enumTreeBound]
  | k + 1, hk => by
    simp only [enumTreeBound]
    set F : Fin d → ℝ := fun j =>
      2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1
    have hF_ge1 : ∀ j : Fin d, 1 ≤ F j := fun j => by
      have hpos : 0 ≤ 2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ := by positivity
      linarith
    have hprod_split :
        ∏ j : Fin d, (if j.val < k + 1 then F j else 1) =
          F ⟨k, hk⟩ * ∏ j : Fin d, (if j.val < k then F j else 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin d))]
      conv_rhs =>
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin d))]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      simp [hiff]
    have hprod_ge1 : 1 ≤ ∏ j : Fin d, (if j.val < k + 1 then F j else 1) := by
      have haux : ∀ s : Finset (Fin d), 1 ≤ ∏ j ∈ s, (if j.val < k + 1 then F j else 1) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          have ha1 : 1 ≤ (if a.val < k + 1 then F a else 1) := by
            split_ifs
            · exact hF_ge1 a
            · exact le_rfl
          nlinarith
      exact haux Finset.univ
    have ih := enumTreeBound_le B hli hRsq k (Nat.le_of_succ_le hk)
    have hFk_nonneg : 0 ≤ F ⟨k, hk⟩ := le_trans zero_le_one (hF_ge1 ⟨k, hk⟩)
    have hmul : F ⟨k, hk⟩ * enumTreeBound B Rsq k (Nat.le_of_succ_le hk) ≤
        ((k + 1 : ℕ) : ℝ) * ∏ j : Fin d, (if j.val < k + 1 then F j else 1) := by
      calc F ⟨k, hk⟩ * enumTreeBound B Rsq k (Nat.le_of_succ_le hk)
          ≤ F ⟨k, hk⟩ * (((k + 1 : ℕ) : ℝ) * ∏ j : Fin d, (if j.val < k then F j else 1)) :=
            mul_le_mul_of_nonneg_left ih hFk_nonneg
        _ = ((k + 1 : ℕ) : ℝ) * (F ⟨k, hk⟩ * ∏ j : Fin d, (if j.val < k then F j else 1)) := by
            ring
        _ = ((k + 1 : ℕ) : ℝ) * ∏ j : Fin d, (if j.val < k + 1 then F j else 1) := by
            rw [← hprod_split]
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

private theorem kannanEnumNodesAux_le {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (tCoord : Fin d → ℚ) {Rsq : ℚ} (hRsq : 0 ≤ Rsq) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : Fin d → ℤ) (acc : ℚ),
      0 ≤ acc →
      (kannanEnumNodesAux (gramSchmidtRows B) B tCoord Rsq k hk x acc : ℝ) ≤
        enumTreeBound B Rsq k hk
  | 0, _, _, _, _ => by simp [kannanEnumNodesAux, enumTreeBound]
  | k + 1, hk, x, acc, hacc => by
    set G := gramSchmidtRows B
    set kf : Fin d := ⟨k, hk⟩
    have hdk_pos : 0 < gsNormSq G kf := gsNormSq_pos B hli kf
    have hnotle : ¬ gsNormSq G ⟨k, hk⟩ ≤ 0 := not_le.mpr hdk_pos
    simp only [kannanEnumNodesAux, hnotle, ↓reduceIte, enumTreeBound, Nat.cast_add, Nat.cast_one]
    set c : ℚ := kannanShift G B tCoord kf x
    set zs : List ℤ := validInts c ((Rsq - acc) / gsNormSq G kf)
    have hsum_le :
        ((zs.map fun z =>
          kannanEnumNodesAux G B tCoord Rsq k (Nat.le_of_succ_le hk)
            (Function.update x kf z) (acc + ((z : ℚ) - c) ^ 2 * gsNormSq G kf)).sum : ℝ) ≤
        (zs.length : ℝ) * enumTreeBound B Rsq k (Nat.le_of_succ_le hk) := by
      have hterm : ∀ z ∈ zs,
          (kannanEnumNodesAux G B tCoord Rsq k (Nat.le_of_succ_le hk)
            (Function.update x kf z) (acc + ((z : ℚ) - c) ^ 2 * gsNormSq G kf) : ℝ) ≤
          enumTreeBound B Rsq k (Nat.le_of_succ_le hk) := fun z _ =>
        kannanEnumNodesAux_le B hli tCoord hRsq k (Nat.le_of_succ_le hk) _ _
          (add_nonneg hacc (mul_nonneg (sq_nonneg _) hdk_pos.le))
      have hlist : ∀ (l : List ℤ) (f : ℤ → ℕ) (M : ℝ),
          (∀ z ∈ l, (f z : ℝ) ≤ M) → ((l.map f).sum : ℝ) ≤ (l.length : ℝ) * M := by
        intro l f M hf
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hf a (by simp)
          have h2 := ih (fun z hz => hf z (by simp [hz]))
          linarith
      exact hlist zs _ _ hterm
    have hlen_le : (zs.length : ℝ) ≤
        2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖ + 1 := by
      by_cases hrem : (Rsq - acc) / gsNormSq G kf ≤ 0
      · have hemp : zs = [] := by
          simp [zs, validInts, hrem]
        rw [hemp, List.length_nil, Nat.cast_zero]
        positivity
      · have hrem_pos : 0 ≤ (Rsq - acc) / gsNormSq G kf := le_of_lt (not_le.mp hrem)
        have h1 := length_validInts_le c ((Rsq - acc) / gsNormSq G kf) hrem_pos
        have hrem_le : (((Rsq - acc) / gsNormSq G kf : ℚ) : ℝ) ≤
            (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖ ^ 2 := by
          push_cast
          rw [cast_gsNormSq B kf]
          have hdk_r : (0 : ℝ) < ‖gramSchmidt ℝ (realRows B) kf‖ ^ 2 := by
            rw [← cast_gsNormSq B kf]
            exact_mod_cast hdk_pos
          have hacc_r : (0 : ℝ) ≤ (acc : ℝ) := by exact_mod_cast hacc
          exact div_le_div_of_nonneg_right (by linarith) hdk_r.le
        have hsqrt_le : Real.sqrt (((Rsq - acc) / gsNormSq G kf : ℚ) : ℝ) ≤
            Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖ := by
          calc Real.sqrt (((Rsq - acc) / gsNormSq G kf : ℚ) : ℝ)
              ≤ Real.sqrt ((Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖ ^ 2) :=
                Real.sqrt_le_sqrt hrem_le
            _ = Real.sqrt (Rsq : ℝ) / Real.sqrt (‖gramSchmidt ℝ (realRows B) kf‖ ^ 2) :=
                Real.sqrt_div (by exact_mod_cast hRsq) _
            _ = Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖ := by
                rw [Real.sqrt_sq (norm_nonneg _)]
        have hmul2 : 2 * (Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖) =
            2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) kf‖ := by ring
        linarith
    have hbound_nonneg : 0 ≤ enumTreeBound B Rsq k (Nat.le_of_succ_le hk) := by
      have h0 := kannanEnumNodesAux_le B hli tCoord hRsq k (Nat.le_of_succ_le hk) x 0 le_rfl
      exact le_trans (Nat.cast_nonneg _) h0
    have hmul := mul_le_mul_of_nonneg_right hlen_le hbound_nonneg
    linarith

/-- Exact tree-size upper bound for Kannan enumeration:
`kannanEnumNodes B t Rsq ≤ (d + 1) * ∏ j : Fin d, (2 * √Rsq / ‖b_j*‖ + 1)`. -/
theorem kannanEnumNodes_le_prod {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) {Rsq : ℚ} (hRsq : 0 ≤ Rsq) :
    (kannanEnumNodes B t Rsq : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) *
        ∏ j : Fin d, (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1) := by
  unfold kannanEnumNodes
  have h1 := kannanEnumNodesAux_le B hli
    (fun k => projCoeff (fun c => (gramSchmidtRows B)[k][c]) t) hRsq d le_rfl (fun _ => 0) 0 le_rfl
  have h2 := enumTreeBound_le B hli hRsq d le_rfl
  have hprod :
      ∏ j : Fin d,
          (if j.val < d then (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1)
            else 1) =
        ∏ j : Fin d, (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1) := by
    refine Finset.prod_congr rfl fun j _ => by simp [j.isLt]
  rw [hprod] at h2
  exact le_trans h1 h2

/-- Uniform Gram–Schmidt lower-bound specialization (matching Hanrot–Stehlé Theorem 5.1,
`main.tex:384-387`): if `c ≤ ‖b_j*‖` for all `j`, then
`kannanEnumNodes B t Rsq ≤ (d + 1) * (2 * √Rsq / c + 1) ^ d`. -/
theorem kannanEnumNodes_le_of_uniform_gso {d : ℕ} (B : Vector (Vector ℤ d) d)
    (hli : LinearIndependent ℝ (realRows B)) (t : Fin d → ℚ) {Rsq : ℚ} (hRsq : 0 ≤ Rsq)
    {c : ℝ} (hc : 0 < c) (hgs : ∀ j : Fin d, c ≤ ‖gramSchmidt ℝ (realRows B) j‖) :
    (kannanEnumNodes B t Rsq : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) * (2 * Real.sqrt (Rsq : ℝ) / c + 1) ^ d := by
  refine le_trans (kannanEnumNodes_le_prod B hli t hRsq) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod : ∀ (s : Finset (Fin d)),
      ∏ j ∈ s, (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1) ≤
        ∏ _j ∈ s, (2 * Real.sqrt (Rsq : ℝ) / c + 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hdiv : 2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) a‖ ≤
          2 * Real.sqrt (Rsq : ℝ) / c :=
        div_le_div_of_nonneg_left (by positivity) hc (hgs a)
      have hterm : 2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) a‖ + 1 ≤
          2 * Real.sqrt (Rsq : ℝ) / c + 1 := by linarith
      have hprod_nn :
          0 ≤ ∏ j ∈ s, (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1) :=
        Finset.prod_nonneg fun j _ => by positivity
      exact mul_le_mul hterm ih hprod_nn (by positivity)
  calc ∏ j : Fin d, (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B) j‖ + 1)
      ≤ ∏ _j : Fin d, (2 * Real.sqrt (Rsq : ℝ) / c + 1) := hprod Finset.univ
    _ = (2 * Real.sqrt (Rsq : ℝ) / c + 1) ^ d := by
        simp [Finset.prod_const]

end Papers.arxiv_2307_03979
