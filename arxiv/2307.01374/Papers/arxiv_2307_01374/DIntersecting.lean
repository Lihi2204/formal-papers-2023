module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chizewer, "On Restricted
   Intersections and the Sunflower Problem", arXiv:2307.01374, https://arxiv.org/abs/2307.01374,
   DOI: https://doi.org/10.1007/s00373-024-02760-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SpreadSatisfaction
public import Papers.arxiv_2307_01374.Defs

import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
import PaperLib.Combinatorics.BooleanFunction.ParkPham
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sunflower Bounds for `d`-Intersecting Families

Formalization of the probabilistic encoding bounds, profile-satisfaction reduction, and sunflower
and large-intersection theorems for `d`-intersecting set families from Jeremy Chizewer, *On
Restricted Intersections and the Sunflower Problem* (`arXiv:2307.01374`, DOI
`10.1007/s00373-024-02760-1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_01374.expected_card_badMembers_le`: `p`-biased expectation bound on the
  number of bad sets `badMembers ℱ d W` for a `d`-intersecting `n`-uniform family.
- `Papers.arxiv_2307_01374.card_badPairs_fixed_size`: fixed-size encoding bound on bad pairs
  `(W, S)_d` with `#W = k`.
- `Papers.arxiv_2307_01374.isSatisfying_of_dIntersecting_profileSpread`: profile-satisfaction
  reduction for `d`-intersecting `s`-spread families.
- `Papers.arxiv_2307_01374.hasRSunflower_of_dIntersecting`: sunflower threshold for
  `d`-intersecting `n`-uniform families.
- `Papers.arxiv_2307_01374.exists_large_inter_of_isRSunflowerFree`: large pairwise intersection
  corollary for `r`-sunflower-free families.

## Source correspondence

From `main.tex` (`arXiv:2307.01374`):
- Encoding bounds for bad pairs (`main.tex:311-336`): `expected_card_badMembers_le`,
  `card_badPairs_fixed_size`.
- Lemma `\label{good-size-d}` (`main.tex:286-292`):
  `isSatisfying_of_dIntersecting_profileSpread`.
- Theorem `\label{intersecttheo}` (`main.tex:129-133`): `hasRSunflower_of_dIntersecting`.
- Corollary `\label{intcoro}` (`main.tex:135-141`): `exists_large_inter_of_isRSunflowerFree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01374

open Finset BooleanFunction

/-! ### 1. Bad-Pair Uniqueness and Probabilistic Encoding Bounds -/

section BadPairEncoding

private lemma eq_of_isBadPair_subset_union {X : Type*} [DecidableEq X]
    {ℱ : Finset (Finset X)} {d : ℕ} {W S S' : Finset X}
    (hInt : IsDIntersecting d (ℱ : Set (Finset X)))
    (hBad : IsBadPair ℱ d W S) (hS' : S' ∈ ℱ) (hSub : S' ⊆ W ∪ S) :
    S' = S := by
  rw [isBadPair_iff] at hBad
  have hDiffSub : S' \ W ⊆ S \ W := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    rcases Finset.mem_union.mp (hSub hx.1) with hW | hS
    · exact absurd hW hx.2
    · exact ⟨hS, hx.2⟩
  have hGt : d < #(S' \ W) := hBad.2 S' hS' hDiffSub
  have hSubInter : S' \ W ⊆ S' ∩ S := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp (hDiffSub hx)).1⟩
  have hInterGt : d < #(S' ∩ S) := lt_of_lt_of_le hGt (Finset.card_le_card hSubInter)
  by_contra hNe
  rw [isDIntersecting_iff] at hInt
  have hLe : #(S' ∩ S) ≤ d := hInt (Finset.mem_coe.mpr hS') (Finset.mem_coe.mpr hBad.1) hNe
  omega

private lemma left_eq_union_sdiff_inter {X : Type*} [DecidableEq X] (W S : Finset X) :
    W = ((W ∪ S) \ S) ∪ (W ∩ S) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma pBiasedWeight_eq_ratio_pow_mul_union {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℝ} (hp0 : 0 < p) (W S : Finset X) :
    BooleanFunction.pBiasedWeight p W =
      ((1 - p) / p) ^ #(S \ (W ∩ S)) * BooleanFunction.pBiasedWeight p (W ∪ S) := by
  rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def]
  have hSdiff : S \ (W ∩ S) = S \ W := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hSdiff]
  have hUnion : W ∪ S = W ∪ (S \ W) := (Finset.union_sdiff_self_eq_union).symm
  have hCardU : #(W ∪ S) = #W + #(S \ W) := by
    rw [hUnion, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hLeCard : #(W ∪ S) ≤ Fintype.card X := Finset.card_le_univ (W ∪ S)
  set m : ℕ := Fintype.card X - #(W ∪ S)
  have hSubCard : Fintype.card X - #W = m + #(S \ W) := by
    omega
  rw [hSubCard, hCardU, pow_add, pow_add, div_pow]
  have hpNe : p ^ #(S \ W) ≠ 0 := pow_ne_zero _ hp0.ne'
  field_simp [hpNe]

private lemma sum_pow_card_sdiff_powerset {X : Type*} [DecidableEq X] (S : Finset X) (r : ℝ) :
    ∑ I ∈ S.powerset, r ^ #(S \ I) = (1 + r) ^ #S := by
  have hSwap : ∑ I ∈ S.powerset, r ^ #(S \ I) = ∑ I ∈ S.powerset, r ^ #I := by
    refine Finset.sum_nbij (fun I ↦ S \ I) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro I₁ hI₁ I₂ hI₂ hEq
      have h1 : I₁ ⊆ S := Finset.mem_powerset.mp hI₁
      have h2 : I₂ ⊆ S := Finset.mem_powerset.mp hI₂
      have h' := congr_arg (S \ ·) hEq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using h'
    · intro I hI
      refine ⟨S \ I, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
    · intro I _
      rfl
  rw [hSwap]
  clear hSwap
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.card_insert_of_notMem ha,
      pow_succ]
    · have hSum : ∑ x ∈ s.powerset, r ^ #(insert a x) = r * ∑ x ∈ s.powerset, r ^ #x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
        rw [Finset.card_insert_of_notMem haI, pow_succ']
      rw [hSum, ih]
      ring
    · intro I₁ hI₁ I₂ hI₂ hEq
      have ha1 : a ∉ I₁ := fun h ↦ ha (Finset.mem_powerset.mp hI₁ h)
      have ha2 : a ∉ I₂ := fun h ↦ ha (Finset.mem_powerset.mp hI₂ h)
      have h' := congr_arg (fun T ↦ T.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h'
    · rw [Finset.disjoint_left]
      intro I hI hImg
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hImg
      exact ha (Finset.mem_powerset.mp hI (Finset.mem_insert_self a J))

/-- `p`-biased expectation bound on the number of bad sets `badMembers ℱ d W` in a
`d`-intersecting `n`-uniform set family. -/
theorem expected_card_badMembers_le {X : Type*} [Fintype X] [DecidableEq X]
    {ℱ : Finset (Finset X)} {d n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hℱ : (ℱ : Set (Finset X)).Sized n)
    (hInt : IsDIntersecting d (ℱ : Set (Finset X))) :
    ∑ W : Finset X, BooleanFunction.pBiasedWeight p W * (#(badMembers ℱ d W) : ℝ) ≤
      (1 / p) ^ n := by
  let E : Finset ((_ : Finset X) × Finset X) :=
    (Finset.univ : Finset (Finset X)).sigma (fun W ↦ badMembers ℱ d W)
  have hLHS :
      ∑ W : Finset X, BooleanFunction.pBiasedWeight p W * (#(badMembers ℱ d W) : ℝ) =
        ∑ e ∈ E, BooleanFunction.pBiasedWeight p e.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hLHS]
  have hFiber :
      ∑ e ∈ E, BooleanFunction.pBiasedWeight p e.1 =
        ∑ U : Finset X, ∑ e ∈ E with e.1 ∪ e.2 = U, BooleanFunction.pBiasedWeight p e.1 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hFiber]
  have hBound :
      ∀ U : Finset X,
        ∑ e ∈ E with e.1 ∪ e.2 = U, BooleanFunction.pBiasedWeight p e.1 ≤
          (1 / p) ^ n * BooleanFunction.pBiasedWeight p U := by
    intro U
    set F_U := E.filter fun e ↦ e.1 ∪ e.2 = U
    have hWeightNonneg : 0 ≤ BooleanFunction.pBiasedWeight p U :=
      BooleanFunction.pBiasedWeight_nonneg ⟨hp0.le, hp1.le⟩ U
    by_cases hEmpty : F_U = ∅
    · rw [hEmpty, Finset.sum_empty]
      positivity
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have he₀Mem := Finset.mem_filter.mp he₀
      have he₀Bad : IsBadPair ℱ d e₀.1 e₀.2 :=
        mem_badMembers.mp (Finset.mem_sigma.mp he₀Mem.1).2
      have he₀In : e₀.2 ∈ ℱ := badMembers_subset ℱ d e₀.1 (Finset.mem_sigma.mp he₀Mem.1).2
      have hS_eq : ∀ e ∈ F_U, e.2 = e₀.2 := by
        intro e he
        have heMem := Finset.mem_filter.mp he
        have heIn : e.2 ∈ ℱ := badMembers_subset ℱ d e.1 (Finset.mem_sigma.mp heMem.1).2
        have heSub : e.2 ⊆ e₀.1 ∪ e₀.2 := by
          rw [he₀Mem.2, ← heMem.2]
          exact Finset.subset_union_right
        exact eq_of_isBadPair_subset_union hInt he₀Bad heIn heSub
      have hInj : Set.InjOn (fun e : (_ : Finset X) × Finset X ↦ e.1 ∩ e₀.2) F_U := by
        intro a ha b hb hEq
        dsimp only at hEq
        have ha2 : a.2 = e₀.2 := hS_eq a ha
        have hb2 : b.2 = e₀.2 := hS_eq b hb
        have haU : a.1 ∪ e₀.2 = U := by rw [← ha2]; exact (Finset.mem_filter.mp ha).2
        have hbU : b.1 ∪ e₀.2 = U := by rw [← hb2]; exact (Finset.mem_filter.mp hb).2
        have ha1 : a.1 = b.1 := by
          rw [left_eq_union_sdiff_inter a.1 e₀.2, left_eq_union_sdiff_inter b.1 e₀.2,
            haU, hbU, hEq]
        cases a; cases b
        dsimp only at ha1 ha2 hb2
        rw [ha1, ha2, hb2]
      have hTerm : ∀ e ∈ F_U,
          BooleanFunction.pBiasedWeight p e.1 =
            ((1 - p) / p) ^ #(e₀.2 \ (e.1 ∩ e₀.2)) * BooleanFunction.pBiasedWeight p U := by
        intro e he
        have he2 : e.2 = e₀.2 := hS_eq e he
        have heU : e.1 ∪ e₀.2 = U := by rw [← he2]; exact (Finset.mem_filter.mp he).2
        rw [pBiasedWeight_eq_ratio_pow_mul_union hp0 e.1 e₀.2, heU]
      calc
        ∑ e ∈ F_U, BooleanFunction.pBiasedWeight p e.1
            = ∑ e ∈ F_U,
                ((1 - p) / p) ^ #(e₀.2 \ (e.1 ∩ e₀.2)) * BooleanFunction.pBiasedWeight p U :=
              Finset.sum_congr rfl hTerm
        _ = ∑ I ∈ F_U.image (fun e ↦ e.1 ∩ e₀.2),
              ((1 - p) / p) ^ #(e₀.2 \ I) * BooleanFunction.pBiasedWeight p U :=
            (Finset.sum_image (f := fun I ↦
              ((1 - p) / p) ^ #(e₀.2 \ I) * BooleanFunction.pBiasedWeight p U) hInj).symm
        _ ≤ ∑ I ∈ e₀.2.powerset,
              ((1 - p) / p) ^ #(e₀.2 \ I) * BooleanFunction.pBiasedWeight p U := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro I hI
              obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hI
              exact Finset.mem_powerset.mpr Finset.inter_subset_right
            · intro I _ _
              have hRatioNonneg : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
              exact mul_nonneg (pow_nonneg hRatioNonneg _) hWeightNonneg
        _ = (1 / p) ^ n * BooleanFunction.pBiasedWeight p U := by
            rw [← Finset.sum_mul, sum_pow_card_sdiff_powerset]
            have hOneAdd : (1 : ℝ) + (1 - p) / p = 1 / p := by
              field_simp [hp0.ne']
              ring
            rw [hOneAdd, hℱ he₀In]
  calc
    ∑ U : Finset X, ∑ e ∈ E with e.1 ∪ e.2 = U, BooleanFunction.pBiasedWeight p e.1
        ≤ ∑ U : Finset X, (1 / p) ^ n * BooleanFunction.pBiasedWeight p U :=
          Finset.sum_le_sum fun U _ ↦ hBound U
    _ = (1 / p) ^ n * ∑ U : Finset X, BooleanFunction.pBiasedWeight p U := by
          rw [← Finset.mul_sum]
    _ = (1 / p) ^ n := by
          rw [BooleanFunction.sum_pBiasedWeight_eq_one, mul_one]

private lemma choose_add_le_pow_mul_choose {x k : ℕ} (hk0 : 1 ≤ k) (hkx : k ≤ x) (i : ℕ) :
    (x.choose (k + i) : ℝ) ≤ (((x : ℝ) - (k : ℝ)) / (k : ℝ)) ^ i * (x.choose k : ℝ) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hrNonneg : 0 ≤ ((x : ℝ) - (k : ℝ)) / (k : ℝ) := by
    refine div_nonneg ?_ hkPos.le
    have : (k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hkx
    linarith
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hlt : k + i < x
    · have hId : (x.choose (k + i + 1) : ℝ) * (k + i + 1 : ℝ) =
          ((x : ℝ) - (k + i : ℝ)) * (x.choose (k + i) : ℝ) := by
        have hNat : x.choose (k + i + 1) * (k + i + 1) = (x - (k + i)) * x.choose (k + i) := by
          have h := Nat.choose_succ_right_eq x (k + i)
          linarith
        have hCast : ((x.choose (k + i + 1) * (k + i + 1) : ℕ) : ℝ) =
            (((x - (k + i)) * x.choose (k + i) : ℕ) : ℝ) := by exact_mod_cast hNat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k + i ≤ x)] at hCast
        push_cast at hCast ⊢
        exact hCast
      have hDenPos : (0 : ℝ) < (k + i + 1 : ℝ) := by positivity
      have hStep : (x.choose (k + i + 1) : ℝ) =
          (((x : ℝ) - (k + i : ℝ)) / (k + i + 1 : ℝ)) * (x.choose (k + i) : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hDenPos.ne']
        exact hId
      have hRatio :
          ((x : ℝ) - (k + i : ℝ)) / (k + i + 1 : ℝ) ≤ ((x : ℝ) - (k : ℝ)) / (k : ℝ) := by
        rw [div_le_div_iff₀ hDenPos hkPos]
        have hiNonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hxk : (k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hkx
        nlinarith
      rw [show k + (i + 1) = k + i + 1 by omega, hStep, pow_succ']
      calc
        (((x : ℝ) - (k + i : ℝ)) / (k + i + 1 : ℝ)) * (x.choose (k + i) : ℝ)
            ≤ (((x : ℝ) - (k : ℝ)) / (k : ℝ)) * (x.choose (k + i) : ℝ) :=
              mul_le_mul_of_nonneg_right hRatio (Nat.cast_nonneg _)
        _ ≤ (((x : ℝ) - (k : ℝ)) / (k : ℝ)) *
              ((((x : ℝ) - (k : ℝ)) / (k : ℝ)) ^ i * (x.choose k : ℝ)) :=
              mul_le_mul_of_nonneg_left ih hrNonneg
        _ = (((x : ℝ) - (k : ℝ)) / (k : ℝ)) * (((x : ℝ) - (k : ℝ)) / (k : ℝ)) ^ i *
              (x.choose k : ℝ) := by ring
    · have hZero : x.choose (k + (i + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hZero, Nat.cast_zero]
      positivity

private lemma sum_pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), r ^ i ≤ (1 + r) ^ n := by
  rw [add_comm (1 : ℝ) r, add_pow]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiLe : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hChoose : (1 : ℝ) ≤ (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos hiLe
  simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left hChoose (pow_nonneg hr i)

/-- Exact fixed-size encoding bound on bad pairs `(W, S)_d` with `#W = k`. -/
theorem card_badPairs_fixed_size {X : Type*} [Fintype X] [DecidableEq X]
    {ℱ : Finset (Finset X)} {d n k : ℕ} (hk0 : 1 ≤ k) (hkX : k ≤ Fintype.card X)
    (hℱ : (ℱ : Set (Finset X)).Sized n)
    (hInt : IsDIntersecting d (ℱ : Set (Finset X))) :
    (∑ W ∈ (Finset.univ : Finset X).powersetCard k, (#(badMembers ℱ d W) : ℝ)) ≤
      (2 / ((k : ℝ) / (Fintype.card X : ℝ))) ^ n * ((Fintype.card X).choose k : ℝ) := by
  let E : Finset ((_ : Finset X) × Finset X) :=
    ((Finset.univ : Finset X).powersetCard k).sigma (fun W ↦ badMembers ℱ d W)
  have hLHS :
      (∑ W ∈ (Finset.univ : Finset X).powersetCard k, (#(badMembers ℱ d W) : ℝ)) = (#E : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  rw [hLHS]
  have hCardE :
      #E = ∑ i ∈ Finset.range (n + 1),
        ∑ U ∈ (Finset.univ : Finset X).powersetCard (k + i),
          #(E.filter fun e ↦ e.1 ∪ e.2 = U) := by
    have hUnionCard : ∀ e ∈ E, #(e.1 ∪ e.2) - k ∈ Finset.range (n + 1) := by
      intro e he
      obtain ⟨hW, hS⟩ := Finset.mem_sigma.mp he
      have hWcard : #e.1 = k := (Finset.mem_powersetCard.mp hW).2
      have hScard : #e.2 = n := hℱ (badMembers_subset ℱ d e.1 hS)
      have hLe : #(e.1 ∪ e.2) ≤ k + n := by
        calc
          #(e.1 ∪ e.2) ≤ #e.1 + #e.2 := Finset.card_union_le e.1 e.2
          _ = k + n := by rw [hWcard, hScard]
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hUnionCard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set E_i := E.filter fun e ↦ #(e.1 ∪ e.2) - k = i
    have hMaps : ∀ e ∈ E_i, e.1 ∪ e.2 ∈ (Finset.univ : Finset X).powersetCard (k + i) := by
      intro e he
      have heMem := Finset.mem_filter.mp he
      have hWcard : #e.1 = k := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp heMem.1).1).2
      have hGe : k ≤ #(e.1 ∪ e.2) := by
        rw [← hWcard]
        exact Finset.card_le_card Finset.subset_union_left
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hMaps]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    congr 1
    ext e
    simp only [E_i, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, _⟩, hEq⟩
      exact ⟨he, hEq⟩
    · rintro ⟨he, hEq⟩
      refine ⟨⟨he, ?_⟩, hEq⟩
      rw [hEq, (Finset.mem_powersetCard.mp hU).2]
      omega
  have hFiberLe : ∀ U : Finset X, #(E.filter fun e ↦ e.1 ∪ e.2 = U) ≤ 2 ^ n := by
    intro U
    set F_U := E.filter fun e ↦ e.1 ∪ e.2 = U
    by_cases hEmpty : F_U = ∅
    · rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have he₀Mem := Finset.mem_filter.mp he₀
      have he₀Bad : IsBadPair ℱ d e₀.1 e₀.2 :=
        mem_badMembers.mp (Finset.mem_sigma.mp he₀Mem.1).2
      have he₀In : e₀.2 ∈ ℱ := badMembers_subset ℱ d e₀.1 (Finset.mem_sigma.mp he₀Mem.1).2
      have hS_eq : ∀ e ∈ F_U, e.2 = e₀.2 := by
        intro e he
        have heMem := Finset.mem_filter.mp he
        have heIn : e.2 ∈ ℱ := badMembers_subset ℱ d e.1 (Finset.mem_sigma.mp heMem.1).2
        have heSub : e.2 ⊆ e₀.1 ∪ e₀.2 := by
          rw [he₀Mem.2, ← heMem.2]
          exact Finset.subset_union_right
        exact eq_of_isBadPair_subset_union hInt he₀Bad heIn heSub
      have hCardLe : #F_U ≤ #e₀.2.powerset := by
        refine Finset.card_le_card_of_injOn (fun e ↦ e.1 ∩ e₀.2) ?_ ?_
        · intro e _
          exact Finset.mem_powerset.mpr Finset.inter_subset_right
        · intro a ha b hb hEq
          dsimp only at hEq
          have ha2 : a.2 = e₀.2 := hS_eq a ha
          have hb2 : b.2 = e₀.2 := hS_eq b hb
          have haU : a.1 ∪ e₀.2 = U := by rw [← ha2]; exact (Finset.mem_filter.mp ha).2
          have hbU : b.1 ∪ e₀.2 = U := by rw [← hb2]; exact (Finset.mem_filter.mp hb).2
          have ha1 : a.1 = b.1 := by
            rw [left_eq_union_sdiff_inter a.1 e₀.2, left_eq_union_sdiff_inter b.1 e₀.2,
              haU, hbU, hEq]
          cases a; cases b
          dsimp only at ha1 ha2 hb2
          rw [ha1, ha2, hb2]
      calc
        #F_U ≤ #e₀.2.powerset := hCardLe
        _ = 2 ^ #e₀.2 := Finset.card_powerset e₀.2
        _ = 2 ^ n := by rw [hℱ he₀In]
  have hENat : #E ≤ 2 ^ n * ∑ i ∈ Finset.range (n + 1), (Fintype.card X).choose (k + i) := by
    rw [hCardE, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      ∑ U ∈ (Finset.univ : Finset X).powersetCard (k + i),
          #(E.filter fun e ↦ e.1 ∪ e.2 = U)
          ≤ ∑ _U ∈ (Finset.univ : Finset X).powersetCard (k + i), 2 ^ n :=
            Finset.sum_le_sum fun U _ ↦ hFiberLe U
      _ = #((Finset.univ : Finset X).powersetCard (k + i)) * 2 ^ n := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ n * (Fintype.card X).choose (k + i) := by
            rw [Finset.card_powersetCard, Finset.card_univ, mul_comm]
  set x : ℕ := Fintype.card X
  set r : ℝ := ((x : ℝ) - (k : ℝ)) / (k : ℝ)
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hrNonneg : 0 ≤ r := by
    refine div_nonneg ?_ hkPos.le
    have : (k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hkX
    linarith
  have hOneAdd : (1 : ℝ) + r = 1 / ((k : ℝ) / (x : ℝ)) := by
    dsimp only [r]
    field_simp [hkPos.ne', hxPos.ne']
    ring
  calc
    (#E : ℝ) ≤ ((2 ^ n * ∑ i ∈ Finset.range (n + 1), x.choose (k + i) : ℕ) : ℝ) := by
          exact_mod_cast hENat
    _ = 2 ^ n * ∑ i ∈ Finset.range (n + 1), (x.choose (k + i) : ℝ) := by
          push_cast; rfl
    _ ≤ 2 ^ n * ∑ i ∈ Finset.range (n + 1), r ^ i * (x.choose k : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun i _ ↦ choose_add_le_pow_mul_choose hk0 hkX i
    _ = 2 ^ n * (∑ i ∈ Finset.range (n + 1), r ^ i) * (x.choose k : ℝ) := by
          rw [← Finset.sum_mul, mul_assoc]
    _ ≤ 2 ^ n * (1 + r) ^ n * (x.choose k : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (sum_pow_le_one_add_pow hrNonneg n) (by positivity)
    _ = (2 / ((k : ℝ) / (x : ℝ))) ^ n * (x.choose k : ℝ) := by
          rw [hOneAdd, ← mul_pow]
          congr 2
          field_simp [hkPos.ne', hxPos.ne']

end BadPairEncoding

/-! ### 2. Profile Satisfaction Reduction for `d`-Intersecting Families -/

section ProfileReduction

/-- Profile-satisfaction reduction for `d`-intersecting `s`-spread families:
if `ℱ` is `n`-uniform, `d`-intersecting, and `s`-spread with trailing bounds `s.bound k = 1` for
`d < k ≤ n`, and the truncated profile `s'` of width `d` is `(α', β')`-satisfying, then `ℱ` is
`(p + (1 - p) * α', β' + (2 / p) ^ n / (δ * #ℱ))`-satisfying. -/
theorem isSatisfying_of_dIntersecting_profileSpread.{u} {X : Type u} [Fintype X] [DecidableEq X]
    {ℱ : Finset (Finset X)} {d n : ℕ} {s s' : WeightProfile} {p δ α' β' : ℝ}
    (hℱ : (ℱ : Set (Finset X)).Sized n)
    (hInt : IsDIntersecting d (ℱ : Set (Finset X)))
    (hs_w : s.width = n) (hs_0 : s.bound 0 = (#ℱ : ℝ))
    (hs_tail : ∀ k, d < k → k ≤ n → s.bound k = 1)
    (hSpread : IsFamilyProfileSpread s ℱ)
    (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs'_w : s'.width = d) (hs'_0 : s'.bound 0 = (1 - δ) * (#ℱ : ℝ))
    (hs'_mid : ∀ k, 1 ≤ k → k ≤ d → s'.bound k = s.bound k)
    (hSat' : IsProfileSatisfying.{u} s' α' β')
    (hβ : β' + (2 / p) ^ n / (δ * (#ℱ : ℝ)) < 1) :
    IsSatisfying (p + (1 - p) * α') (β' + (2 / p) ^ n / (δ * (#ℱ : ℝ))) ℱ := by
  classical
  rw [isProfileSatisfying_def] at hSat'
  obtain ⟨hα'0, hα'1, hβ'0, hβ'1, hSat'All⟩ := hSat'
  rw [isFamilyProfileSpread_def] at hSpread
  obtain ⟨σ, hσNonneg, hσSpread⟩ := hSpread
  rw [isProfileSpread_def] at hσSpread
  obtain ⟨hσWidth, hσWF, hσTot, hσStar⟩ := hσSpread
  have hℱNe : ℱ.Nonempty := by
    rw [isWeightFunction_iff] at hσWF
    obtain ⟨S, hS, _⟩ := hσWF
    exact ⟨S, hS⟩
  have hCardPos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast hℱNe.card_pos
  set α : ℝ := p + (1 - p) * α'
  set ε : ℝ := (2 / p) ^ n / (δ * (#ℱ : ℝ))
  set β : ℝ := β' + ε
  have hεPos : 0 < ε := by positivity
  have hα0 : 0 < α := by dsimp only [α]; nlinarith
  have hα1 : α < 1 := by dsimp only [α]; nlinarith
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  rw [isSatisfying_iff]
  refine ⟨hα0, hα1, hβ0, hβ, ?_⟩
  by_cases hnd : n ≤ d
  · have hSpread' : IsFamilyProfileSpread s' ℱ := by
      rw [isFamilyProfileSpread_def]
      refine ⟨σ, hσNonneg, ?_⟩
      rw [isProfileSpread_def]
      refine ⟨?_, hσWF, ?_, ?_⟩
      · intro F hF
        rw [hs'_w, hℱ hF]
        exact hnd
      · rw [hs'_0]
        have hLe : (1 - δ) * (#ℱ : ℝ) ≤ (#ℱ : ℝ) := by nlinarith
        exact hLe.trans (hs_0 ▸ hσTot)
      · intro T hT1 hTd
        rw [hs'_w] at hTd
        by_cases hTn : #T ≤ n
        · rw [hs'_mid #T hT1 hTd]
          exact hσStar T hT1 (hs_w ▸ hTn)
        · have hStarEmpty : ℱ.starAt T = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro A hA
            obtain ⟨hAℱ, hTA⟩ := Finset.mem_starAt.mp hA
            have : #T ≤ #A := Finset.card_le_card hTA
            rw [hℱ hAℱ] at this
            exact hTn this
          rw [hStarEmpty, weightSum_eq, Finset.sum_empty, Rat.cast_zero]
          exact s'.nonneg #T (hs'_w ▸ hTd)
    have hSatℱ := hSat'All ℱ hSpread'
    rw [isSatisfying_iff] at hSatℱ
    have hMono : BooleanFunction.pBiasedMeasure α' (BooleanFunction.upperClosureFamily ℱ) ≤
        BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ) := by
      refine BooleanFunction.monotoneOn_pBiasedMeasure
        (BooleanFunction.isUpperSet_upperClosureFamily ℱ) ⟨hα'0.le, hα'1.le⟩ ⟨hα0.le, hα1.le⟩ ?_
      dsimp only [α]
      nlinarith
    have hβLt : 1 - β < 1 - β' := by dsimp only [β]; linarith
    exact lt_of_lt_of_le (hβLt.trans hSatℱ.2.2.2.2) hMono
  · push Not at hnd
    have hn1 : 1 ≤ n := by omega
    have hσLeOne : ∀ F ∈ ℱ, (σ F : ℝ) ≤ 1 := by
      intro F hF
      have hFCard : #F = n := hℱ hF
      have hStarF : ℱ.starAt F = {F} := by
        ext A
        simp only [Finset.mem_starAt, Finset.mem_singleton]
        constructor
        · rintro ⟨hAℱ, hFA⟩
          exact (Finset.eq_of_subset_of_card_le hFA (by rw [hFCard, hℱ hAℱ])).symm
        · rintro rfl
          exact ⟨hF, Finset.Subset.rfl⟩
      have hBound := hσStar F (by omega) (by rw [hs_w, hFCard])
      rw [hStarF, weightSum_eq, Finset.sum_singleton, hFCard, hs_tail n hnd le_rfl] at hBound
      exact hBound
    have hσEqOne : ∀ F ∈ ℱ, σ F = 1 := by
      have hSumGe : ∑ F ∈ ℱ, (1 : ℝ) ≤ ∑ F ∈ ℱ, (σ F : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hs_0]
        simpa [weightSum_eq] using hσTot
      have hSumLe : ∑ F ∈ ℱ, (σ F : ℝ) ≤ ∑ F ∈ ℱ, (1 : ℝ) :=
        Finset.sum_le_sum fun F hF ↦ hσLeOne F hF
      have hSumEq : ∑ F ∈ ℱ, (σ F : ℝ) = ∑ F ∈ ℱ, (1 : ℝ) := le_antisymm hSumLe hSumGe
      intro F hF
      have hReal : (σ F : ℝ) = 1 :=
        (Finset.sum_eq_sum_iff_of_le hσLeOne).mp hSumEq F hF
      exact_mod_cast hReal
    have hStarCardLe : ∀ T : Finset X, 1 ≤ #T → #T ≤ d → (#(ℱ.starAt T) : ℝ) ≤ s'.bound #T := by
      intro T hT1 hTd
      have hEq : (weightSum σ (ℱ.starAt T) : ℝ) = (#(ℱ.starAt T) : ℝ) := by
        rw [weightSum_eq, Rat.cast_sum]
        have hOne : ∑ F ∈ ℱ.starAt T, (σ F : ℝ) = ∑ _F ∈ ℱ.starAt T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          rw [hσEqOne F (Finset.starAt_subset ℱ T hF), Rat.cast_one]
        rw [hOne, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hEq, hs'_mid #T hT1 hTd]
      exact hσStar T hT1 (by rw [hs_w]; omega)
    set GoodW : Finset (Finset X) :=
      Finset.univ.filter fun W ↦ (#(badMembers ℱ d W) : ℝ) ≤ δ * (#ℱ : ℝ)
    set BadW : Finset (Finset X) :=
      Finset.univ.filter fun W ↦ δ * (#ℱ : ℝ) < (#(badMembers ℱ d W) : ℝ)
    have hGoodSat : ∀ W ∈ GoodW,
        1 - β' < BooleanFunction.pBiasedMeasure α'
          {A : Finset X | W ∪ A ∈ BooleanFunction.upperClosureFamily ℱ} := by
      intro W hW
      have hBadLe : (#(badMembers ℱ d W) : ℝ) ≤ δ * (#ℱ : ℝ) := (Finset.mem_filter.mp hW).2
      set G : Finset (Finset X) := ℱ \ badMembers ℱ d W
      have hGCard : (#G : ℝ) = (#ℱ : ℝ) - (#(badMembers ℱ d W) : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (badMembers_subset ℱ d W),
          Nat.cast_sub (Finset.card_le_card (badMembers_subset ℱ d W))]
      have hGGe : (1 - δ) * (#ℱ : ℝ) ≤ (#G : ℝ) := by linarith
      have hGNe : G.Nonempty := by
        rw [← Finset.card_pos]
        have hPos : (0 : ℝ) < (#G : ℝ) := lt_of_lt_of_le (by nlinarith) hGGe
        exact_mod_cast hPos
      have hGoodWit : ∀ S ∈ G, ∃ S' ∈ ℱ, S' \ W ⊆ S \ W ∧ #(S' \ W) ≤ d := by
        intro S hS
        obtain ⟨hSℱ, hNotBad⟩ := Finset.mem_sdiff.mp hS
        rw [mem_badMembers, isBadPair_def] at hNotBad
        have hGood : IsGoodPair ℱ d W S := by tauto
        exact (isGoodPair_iff ℱ d W S).mp hGood |>.2
      let witness : Finset X → Finset X := fun S ↦
        if hS : S ∈ G then (hGoodWit S hS).choose else ∅
      let f : Finset X → Finset X := fun S ↦ witness S \ W
      have hfSpec : ∀ S ∈ G, witness S ∈ ℱ ∧ f S ⊆ S \ W ∧ #(f S) ≤ d := by
        intro S hS
        have h := (hGoodWit S hS).choose_spec
        simpa only [witness, f, hS, ↓reduceDIte] using h
      let ℱ' : Finset (Finset X) := G.image f
      let σ' : Finset X → ℚ := fun U ↦ (#(G.filter fun S ↦ f S = U) : ℚ)
      have hSpread' : IsFamilyProfileSpread s' ℱ' := by
        rw [isFamilyProfileSpread_def]
        refine ⟨σ', fun U _ ↦ Nat.cast_nonneg _, ?_⟩
        rw [isProfileSpread_def]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro U hU
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
          rw [hs'_w]
          exact (hfSpec S hS).2.2
        · rw [isWeightFunction_iff]
          obtain ⟨S, hS⟩ := hGNe
          refine ⟨f S, Finset.mem_image_of_mem f hS, ?_⟩
          have hPos : 0 < #(G.filter fun T ↦ f T = f S) :=
            Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
          dsimp only [σ']
          exact_mod_cast hPos.ne'
        · have hTotEq : (weightSum σ' ℱ' : ℝ) = (#G : ℝ) := by
            rw [weightSum_eq, Rat.cast_sum]
            have hCardSum : ∑ U ∈ ℱ', #(G.filter fun S ↦ f S = U) = #G := by
              symm
              exact Finset.card_eq_sum_card_fiberwise (fun S hS ↦ Finset.mem_image_of_mem f hS)
            have hReal : ∑ U ∈ ℱ', (σ' U : ℝ) =
                ((∑ U ∈ ℱ', #(G.filter fun S ↦ f S = U) : ℕ) : ℝ) := by
              push_cast
              rfl
            rw [hReal, hCardSum]
          rw [hTotEq, hs'_0]
          exact hGGe
        · intro T hT1 hTd
          rw [hs'_w] at hTd
          have hStarEq : (weightSum σ' (ℱ'.starAt T) : ℝ) =
              (#(G.filter fun S ↦ T ⊆ f S) : ℝ) := by
            rw [weightSum_eq, Rat.cast_sum]
            have hMaps : ∀ S ∈ G.filter (fun S ↦ T ⊆ f S), f S ∈ ℱ'.starAt T := by
              intro S hS
              obtain ⟨hSG, hTf⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_starAt.mpr ⟨Finset.mem_image_of_mem f hSG, hTf⟩
            have hCardSum :
                #(G.filter fun S ↦ T ⊆ f S) =
                  ∑ U ∈ ℱ'.starAt T, #(G.filter fun S ↦ f S = U) := by
              rw [Finset.card_eq_sum_card_fiberwise hMaps]
              refine Finset.sum_congr rfl fun U hU ↦ ?_
              congr 1
              ext S
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨hSG, _⟩, hEq⟩
                exact ⟨hSG, hEq⟩
              · rintro ⟨hSG, hEq⟩
                exact ⟨⟨hSG, hEq.symm ▸ (Finset.mem_starAt.mp hU).2⟩, hEq⟩
            have hReal : ∑ U ∈ ℱ'.starAt T, (σ' U : ℝ) =
                ((∑ U ∈ ℱ'.starAt T, #(G.filter fun S ↦ f S = U) : ℕ) : ℝ) := by
              push_cast
              rfl
            rw [hReal, ← hCardSum]
          rw [hStarEq]
          have hSub : G.filter (fun S ↦ T ⊆ f S) ⊆ ℱ.starAt T := by
            intro S hS
            obtain ⟨hSG, hTf⟩ := Finset.mem_filter.mp hS
            have hSℱ : S ∈ ℱ := (Finset.mem_sdiff.mp hSG).1
            have hTS : T ⊆ S :=
              hTf.trans ((hfSpec S hSG).2.1.trans Finset.sdiff_subset)
            exact Finset.mem_starAt.mpr ⟨hSℱ, hTS⟩
          have hLe : (#(G.filter fun S ↦ T ⊆ f S) : ℝ) ≤ (#(ℱ.starAt T) : ℝ) := by
            exact_mod_cast Finset.card_le_card hSub
          exact hLe.trans (hStarCardLe T hT1 hTd)
      have hSatℱ' := hSat'All ℱ' hSpread'
      rw [isSatisfying_iff] at hSatℱ'
      have hUpperSub : BooleanFunction.upperClosureFamily ℱ' ⊆
          {A : Finset X | W ∪ A ∈ BooleanFunction.upperClosureFamily ℱ} := by
        intro A hA
        obtain ⟨U, hU, hUA⟩ := BooleanFunction.mem_upperClosureFamily_iff.mp hA
        obtain ⟨S, hSG, rfl⟩ := Finset.mem_image.mp hU
        refine BooleanFunction.mem_upperClosureFamily_iff.mpr ⟨witness S, (hfSpec S hSG).1, ?_⟩
        intro x hx
        by_cases hxW : x ∈ W
        · exact Finset.mem_union_left A hxW
        · exact Finset.mem_union_right W (hUA (Finset.mem_sdiff.mpr ⟨hx, hxW⟩))
      exact lt_of_lt_of_le hSatℱ'.2.2.2.2
        (BooleanFunction.pBiasedMeasure_mono ⟨hα'0.le, hα'1.le⟩ hUpperSub)
    have hBadWeightLe : ∑ W ∈ BadW, BooleanFunction.pBiasedWeight p W ≤
        (1 / p) ^ n / (δ * (#ℱ : ℝ)) := by
      have hDenPos : 0 < δ * (#ℱ : ℝ) := by positivity
      rw [le_div_iff₀ hDenPos]
      calc
        (∑ W ∈ BadW, BooleanFunction.pBiasedWeight p W) * (δ * (#ℱ : ℝ))
            = ∑ W ∈ BadW, BooleanFunction.pBiasedWeight p W * (δ * (#ℱ : ℝ)) := by
              rw [Finset.sum_mul]
        _ ≤ ∑ W ∈ BadW, BooleanFunction.pBiasedWeight p W * (#(badMembers ℱ d W) : ℝ) := by
              refine Finset.sum_le_sum fun W hW ↦ ?_
              have hGt := (Finset.mem_filter.mp hW).2
              exact mul_le_mul_of_nonneg_left hGt.le
                (BooleanFunction.pBiasedWeight_nonneg ⟨hp0.le, hp1.le⟩ W)
        _ ≤ ∑ W : Finset X, BooleanFunction.pBiasedWeight p W * (#(badMembers ℱ d W) : ℝ) := by
              refine Finset.sum_le_univ_sum_of_nonneg fun W ↦ ?_
              exact mul_nonneg (BooleanFunction.pBiasedWeight_nonneg ⟨hp0.le, hp1.le⟩ W)
                (Nat.cast_nonneg _)
        _ ≤ (1 / p) ^ n := expected_card_badMembers_le hp0 hp1 hℱ hInt
    have hPowLt : (1 / p) ^ n < (2 / p) ^ n := by
      have hBaseLt : (1 : ℝ) / p < 2 / p := by
        rw [div_lt_div_iff_of_pos_right hp0]
        norm_num
      exact pow_lt_pow_left₀ hBaseLt (by positivity) (by omega)
    have hBadWeightLt : ∑ W ∈ BadW, BooleanFunction.pBiasedWeight p W < ε := by
      refine lt_of_le_of_lt hBadWeightLe ?_
      exact div_lt_div_of_pos_right hPowLt (by positivity)
    have hPartition :
        ∑ W ∈ GoodW, BooleanFunction.pBiasedWeight p W +
          ∑ W ∈ BadW, BooleanFunction.pBiasedWeight p W = 1 := by
      have hDisj : Disjoint GoodW BadW := by
        rw [Finset.disjoint_filter]
        intro W _ hLe hGt
        linarith
      have hUnion : GoodW ∪ BadW = Finset.univ := by
        ext W
        simp only [GoodW, BadW, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact le_or_gt _ _
      rw [← Finset.sum_union hDisj, hUnion, BooleanFunction.sum_pBiasedWeight_eq_one]
    have hGoodWeightGt : 1 - ε < ∑ W ∈ GoodW, BooleanFunction.pBiasedWeight p W := by linarith
    have hCoupling : BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ) =
        ∑ W : Finset X, BooleanFunction.pBiasedWeight p W *
          BooleanFunction.pBiasedMeasure α'
            {A : Finset X | W ∪ A ∈ BooleanFunction.upperClosureFamily ℱ} := by
      have hEq : α = p + α' - p * α' := by dsimp only [α]; ring
      rw [hEq]
      exact BooleanFunction.pBiasedMeasure_union_coupling p α'
        (BooleanFunction.upperClosureFamily ℱ)
    have hSumGe : (1 - β') * ∑ W ∈ GoodW, BooleanFunction.pBiasedWeight p W ≤
        BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ) := by
      rw [hCoupling, Finset.mul_sum]
      calc
        ∑ W ∈ GoodW, (1 - β') * BooleanFunction.pBiasedWeight p W
            ≤ ∑ W ∈ GoodW, BooleanFunction.pBiasedWeight p W *
                BooleanFunction.pBiasedMeasure α'
                  {A : Finset X | W ∪ A ∈ BooleanFunction.upperClosureFamily ℱ} := by
              refine Finset.sum_le_sum fun W hW ↦ ?_
              rw [mul_comm (1 - β')]
              exact mul_le_mul_of_nonneg_left (hGoodSat W hW).le
                (BooleanFunction.pBiasedWeight_nonneg ⟨hp0.le, hp1.le⟩ W)
        _ ≤ ∑ W : Finset X, BooleanFunction.pBiasedWeight p W *
                BooleanFunction.pBiasedMeasure α'
                  {A : Finset X | W ∪ A ∈ BooleanFunction.upperClosureFamily ℱ} := by
              refine Finset.sum_le_univ_sum_of_nonneg fun W ↦ ?_
              exact mul_nonneg (BooleanFunction.pBiasedWeight_nonneg ⟨hp0.le, hp1.le⟩ W)
                (BooleanFunction.pBiasedMeasure_nonneg ⟨hα'0.le, hα'1.le⟩ _)
    have hStrict : 1 - β < (1 - β') * ∑ W ∈ GoodW, BooleanFunction.pBiasedWeight p W := by
      have h1 : 1 - β ≤ (1 - β') * (1 - ε) := by dsimp only [β]; nlinarith
      have h2 : (1 - β') * (1 - ε) < (1 - β') * ∑ W ∈ GoodW, BooleanFunction.pBiasedWeight p W :=
        mul_lt_mul_of_pos_left hGoodWeightGt (by linarith)
      exact lt_of_le_of_lt h1 h2
    exact lt_of_lt_of_le hStrict hSumGe

end ProfileReduction

/-! ### 3. Sunflower Threshold and Large Pairwise Intersection Corollary -/

section SunflowerAndIntersection

private lemma hasRSunflower_of_pairwise_disjoint {α : Type*} [DecidableEq α] {r : ℕ}
    {ℱ 𝒮 : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ) (hCard : #𝒮 = r)
    (hDisj : (𝒮 : Set (Finset α)).Pairwise Disjoint) : HasRSunflower r ℱ := by
  rw [hasRSunflower_iff]
  refine ⟨𝒮, h𝒮ℱ, hCard, ?_⟩
  dsimp only [Set.IsSunflower]
  rw [PaperLib.Sunflower.isSunflower_iff]
  refine ⟨∅, fun A hA B hB hne ↦ ?_⟩
  exact Finset.disjoint_iff_inter_eq_empty.mp (hDisj hA hB hne)

private lemma hasRSunflower_of_zero_intersecting {α : Type*} [DecidableEq α] {r : ℕ}
    {ℱ : Finset (Finset α)} (hInt : IsDIntersecting 0 (ℱ : Set (Finset α))) (hr : r ≤ #ℱ) :
    HasRSunflower r ℱ := by
  obtain ⟨𝒮, h𝒮ℱ, hCard⟩ := Finset.exists_subset_card_eq hr
  refine hasRSunflower_of_pairwise_disjoint h𝒮ℱ hCard ?_
  intro A hA B hB hne
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  rw [isDIntersecting_iff] at hInt
  exact Nat.eq_zero_of_le_zero (hInt (h𝒮ℱ hA) (h𝒮ℱ hB) hne)

private lemma log_ge_one_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have he : Real.exp 1 < x := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) he

private lemma isProfileSatisfying_truncated.{u} {C₀ κ m : ℝ} {d d' r : ℕ}
    (hC₀ : 1 < C₀) (hr : 3 ≤ r) (hd'1 : 1 ≤ d') (hd'Le : d' ≤ d)
    (hmPos : 0 < m) (hκGe : 8 * C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ)) ≤ κ)
    (hκPos : 0 < κ)
    (hRao : ∀ {X : Type u} [Fintype X] [DecidableEq X] {n : ℕ} {α β : ℝ}
      {ℱ : Finset (Finset X)} {w : Finset X → ℝ},
      1 ≤ n → 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
      (∀ S ∈ ℱ, S.card ≤ n) →
      (∀ A ∈ ℱ, 0 ≤ w A) → 0 < ∑ A ∈ ℱ, w A →
      (∀ S : Finset X, (∑ A ∈ ℱ with S ⊆ A, w A) ≤
        (α / (C₀ * Real.log ((n : ℝ) / β))) ^ S.card * ∑ A ∈ ℱ, w A) →
      1 - β < BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ))
    (s' : WeightProfile) (hs'_w : s'.width = d') (hs'_0 : s'.bound 0 = m / 2)
    (hs'_k : ∀ k, 1 ≤ k → k ≤ d' → s'.bound k = m / κ ^ k) :
    IsProfileSatisfying.{u} s' (1 / (2 * (r : ℝ))) (1 / (2 * (r : ℝ))) := by
  set p : ℝ := 1 / (2 * (r : ℝ))
  have hrReal : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hp0 : 0 < p := by positivity
  have hpHalf : p < 1 / 2 := by
    dsimp only [p]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp1 : p < 1 := by linarith
  have hd'Real : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'1
  have hd'LeR : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'Le
  have hArgEq : (d' : ℝ) / p = 2 * (r : ℝ) * (d' : ℝ) := by
    dsimp only [p]; field_simp [hrPos.ne']
  have hLogPos : 0 < Real.log ((d' : ℝ) / p) := by
    rw [hArgEq]
    exact Real.log_pos (by nlinarith)
  have hSpreadBound : 2 / κ ≤ p / (C₀ * Real.log ((d' : ℝ) / p)) := by
    have hArgLe : 2 * (r : ℝ) * (d' : ℝ) ≤ ((r : ℝ) * (d : ℝ)) ^ 2 := by
      have hrd : (2 : ℝ) ≤ (r : ℝ) * (d : ℝ) := by nlinarith
      calc
        2 * (r : ℝ) * (d' : ℝ) = 2 * ((r : ℝ) * (d' : ℝ)) := by ring
        _ ≤ ((r : ℝ) * (d : ℝ)) * ((r : ℝ) * (d : ℝ)) :=
              mul_le_mul hrd (mul_le_mul_of_nonneg_left hd'LeR hrPos.le) (by positivity)
                (by linarith)
        _ = ((r : ℝ) * (d : ℝ)) ^ 2 := (sq _).symm
    have hLogBound : Real.log ((d' : ℝ) / p) ≤ 2 * Real.log ((r : ℝ) * (d : ℝ)) := by
      rw [hArgEq]
      calc
        Real.log (2 * (r : ℝ) * (d' : ℝ))
            ≤ Real.log (((r : ℝ) * (d : ℝ)) ^ 2) := Real.log_le_log (by positivity) hArgLe
        _ = 2 * Real.log ((r : ℝ) * (d : ℝ)) := by rw [Real.log_pow]; ring
    rw [div_le_div_iff₀ hκPos (by positivity)]
    calc
      2 * (C₀ * Real.log ((d' : ℝ) / p))
          ≤ 2 * (C₀ * (2 * Real.log ((r : ℝ) * (d : ℝ)))) := by
            have := mul_le_mul_of_nonneg_left hLogBound (by linarith : 0 ≤ C₀)
            linarith
      _ = 4 * C₀ * Real.log ((r : ℝ) * (d : ℝ)) := by ring
      _ = p * (8 * C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))) := by
            dsimp only [p]; field_simp [hrPos.ne']; ring
      _ ≤ p * κ := mul_le_mul_of_nonneg_left hκGe hp0.le
  rw [isProfileSatisfying_def]
  refine ⟨hp0, hp1, hp0, hp1, ?_⟩
  intro Y _ _ 𝒢 h𝒢Spread
  rw [isSatisfying_iff]
  refine ⟨hp0, hp1, hp0, hp1, ?_⟩
  rw [isFamilyProfileSpread_def] at h𝒢Spread
  obtain ⟨σ', hσ'Nonneg, hσ'Spread⟩ := h𝒢Spread
  rw [isProfileSpread_def] at hσ'Spread
  obtain ⟨hσ'Width, _, hσ'Tot, hσ'Star⟩ := hσ'Spread
  let w : Finset Y → ℝ := fun A ↦ (σ' A : ℝ)
  have hwNonneg : ∀ A ∈ 𝒢, 0 ≤ w A := fun A hA ↦ Rat.cast_nonneg.mpr (hσ'Nonneg A hA)
  have hwTotGe : m / 2 ≤ ∑ A ∈ 𝒢, w A := by
    have hEq : ∑ A ∈ 𝒢, w A = (weightSum σ' 𝒢 : ℝ) := by simp [w, weightSum_eq]
    rw [hEq, ← hs'_0]
    exact hσ'Tot
  have hwTotPos : 0 < ∑ A ∈ 𝒢, w A := lt_of_lt_of_le (by positivity) hwTotGe
  refine hRao hd'1 hp0 hpHalf hp0 hpHalf (fun S hS ↦ hs'_w ▸ hσ'Width S hS)
    hwNonneg hwTotPos ?_
  intro S
  have hFiltEq : ∑ A ∈ 𝒢 with S ⊆ A, w A = (weightSum σ' (𝒢.starAt S) : ℝ) := by
    rw [Finset.starAt_def, weightSum_eq, Rat.cast_sum]
  rw [hFiltEq]
  rcases Nat.eq_zero_or_pos #S with hS0 | hSPos
  · have hSEmpty : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSEmpty
    simp [Finset.starAt_empty, w, weightSum_eq]
  · by_cases hSd' : #S ≤ d'
    · have hBound := hσ'Star S hSPos (hs'_w ▸ hSd')
      rw [hs'_k #S hSPos hSd'] at hBound
      have h2Pow : (2 : ℝ) ≤ 2 ^ #S := by
        have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ #S := pow_le_pow_right₀ (by norm_num) hSPos
        simpa only [pow_one] using h1
      calc
        (weightSum σ' (𝒢.starAt S) : ℝ)
            ≤ m / κ ^ #S := hBound
        _ = (2 / κ ^ #S) * (m / 2) := by ring
        _ ≤ (2 / κ ^ #S) * ∑ A ∈ 𝒢, w A := mul_le_mul_of_nonneg_left hwTotGe (by positivity)
        _ ≤ (2 / κ) ^ #S * ∑ A ∈ 𝒢, w A := by
              refine mul_le_mul_of_nonneg_right ?_ hwTotPos.le
              rw [div_pow]
              exact div_le_div_of_nonneg_right h2Pow (pow_nonneg hκPos.le #S)
        _ ≤ (p / (C₀ * Real.log ((d' : ℝ) / p))) ^ #S * ∑ A ∈ 𝒢, w A := by
              refine mul_le_mul_of_nonneg_right ?_ hwTotPos.le
              exact pow_le_pow_left₀ (by positivity) hSpreadBound #S
    · have hEmpty : 𝒢.starAt S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        obtain ⟨hA𝒢, hSA⟩ := Finset.mem_starAt.mp hA
        have := (Finset.card_le_card hSA).trans (hs'_w ▸ hσ'Width A hA𝒢)
        exact hSd' this
      rw [hEmpty, weightSum_eq, Finset.sum_empty, Rat.cast_zero]
      positivity

private theorem hasRSunflower_of_dIntersecting_fintype.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {d n r : ℕ}
      {ℱ : Finset (Finset X)},
      3 ≤ r → 3 ≤ n → (ℱ : Set (Finset X)).Sized n →
      IsDIntersecting d (ℱ : Set (Finset X)) →
      (4 * (r : ℝ)) ^ n * (C * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))) ^ d < (#ℱ : ℝ) →
      HasRSunflower r ℱ := by
  classical
  obtain ⟨C₀, hC₀, hRao⟩ := BooleanFunction.rao_weighted_spread_satisfaction.{u}
  refine ⟨max (8 * C₀) 4, by positivity, ?_⟩
  intro X _ _ d n r ℱ hr hn hℱ hInt hCard
  set C : ℝ := max (8 * C₀) 4
  have hC4 : 4 ≤ C := le_max_right _ _
  have hC8 : 8 * C₀ ≤ C := le_max_left _ _
  have hrReal : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have h4rGe : (12 : ℝ) ≤ 4 * (r : ℝ) := by linarith
  have h4rPowGe : (r : ℝ) ≤ (4 * (r : ℝ)) ^ n := by
    have h1 : 4 * (r : ℝ) ≤ (4 * (r : ℝ)) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4 * (r : ℝ))
        (by omega : 1 ≤ n)
    linarith
  rcases Nat.eq_zero_or_pos d with rfl | hdPos
  · rw [pow_zero, mul_one] at hCard
    have hGe : r ≤ #ℱ := by
      have : (r : ℝ) < (#ℱ : ℝ) := lt_of_le_of_lt h4rPowGe hCard
      exact_mod_cast this.le
    exact hasRSunflower_of_zero_intersecting hInt hGe
  · set κ : ℝ := C * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))
    have hrdGe3 : (3 : ℝ) ≤ (r : ℝ) * (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdPos
      nlinarith
    have hLogGt1 : 1 < Real.log ((r : ℝ) * (d : ℝ)) := log_ge_one_of_three_le hrdGe3
    have hκGe4r : 4 * (r : ℝ) ≤ κ := by
      calc
        4 * (r : ℝ) = 4 * (r : ℝ) * 1 := by ring
        _ ≤ C * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ)) :=
          mul_le_mul (by nlinarith) hLogGt1.le zero_le_one (by positivity)
    have hκGe12 : (12 : ℝ) ≤ κ := by linarith
    have hκPos : 0 < κ := by linarith
    let cand : Finset (Finset X) :=
      Finset.univ.filter fun T ↦
        #T ≤ d ∧ κ ^ (- (#T : ℤ)) * (#ℱ : ℝ) ≤ (#(ℱ.linkAt T) : ℝ)
    have hEmptyCand : (∅ : Finset X) ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, Finset.card_empty,
        Nat.zero_le, Nat.cast_zero, neg_zero, zpow_zero, one_mul, Finset.card_linkAt,
        Finset.starAt_empty, le_refl, and_self]
    obtain ⟨T, hTCand, hTMax⟩ := cand.exists_max_image (fun T ↦ #T) ⟨∅, hEmptyCand⟩
    have hTProp := (Finset.mem_filter.mp hTCand).2
    have hTd : #T ≤ d := hTProp.1
    have hTLinkGe : κ ^ (- (#T : ℤ)) * (#ℱ : ℝ) ≤ (#(ℱ.linkAt T) : ℝ) := hTProp.2
    have hLinkStrict : (4 * (r : ℝ)) ^ n * κ ^ (d - #T) < (#(ℱ.linkAt T) : ℝ) := by
      have hPowMul : κ ^ (- (#T : ℤ)) * κ ^ d = κ ^ (d - #T) := by
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hκPos.ne'),
          ← pow_add, Nat.sub_add_cancel hTd]
      have h1 : (4 * (r : ℝ)) ^ n * κ ^ (d - #T) =
          κ ^ (- (#T : ℤ)) * ((4 * (r : ℝ)) ^ n * κ ^ d) := by
        rw [← hPowMul]
        ring
      rw [h1]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hCard (zpow_pos hκPos _)) hTLinkGe
    have hTn : #T < n := by
      by_contra hGe
      push Not at hGe
      have hCardLeOne : #(ℱ.linkAt T) ≤ 1 := by
        rw [Finset.card_linkAt, Finset.card_le_one]
        intro A hA B hB
        obtain ⟨hAℱ, hTA⟩ := Finset.mem_starAt.mp hA
        obtain ⟨hBℱ, hTB⟩ := Finset.mem_starAt.mp hB
        have hEqA : T = A := Finset.eq_of_subset_of_card_le hTA (by rw [hℱ hAℱ]; exact hGe)
        have hEqB : T = B := Finset.eq_of_subset_of_card_le hTB (by rw [hℱ hBℱ]; exact hGe)
        exact hEqA.symm.trans hEqB
      have hOneLt : (1 : ℝ) < (#(ℱ.linkAt T) : ℝ) := by
        have hPow1 : (1 : ℝ) ≤ κ ^ (d - #T) := one_le_pow₀ (by linarith)
        have hPow2 : (1 : ℝ) < (4 * (r : ℝ)) ^ n := by
          have := h4rPowGe
          linarith
        nlinarith
      have hLe1 : (#(ℱ.linkAt T) : ℝ) ≤ 1 := by exact_mod_cast hCardLeOne
      linarith
    rcases eq_or_lt_of_le hTd with hTeq | hTlt
    · have hInt0 : IsDIntersecting 0 ((ℱ.linkAt T : Finset (Finset X)) : Set (Finset X)) := by
        simpa [hTeq] using hInt.linkAt hTd
      have hSizeGe : r ≤ #(ℱ.linkAt T) := by
        rw [hTeq, Nat.sub_self, pow_zero, mul_one] at hLinkStrict
        exact_mod_cast (lt_of_le_of_lt h4rPowGe hLinkStrict).le
      exact (hasRSunflower_of_zero_intersecting hInt0 hSizeGe).of_linkAt
    · set ℱ_T : Finset (Finset X) := ℱ.linkAt T
      set d' : ℕ := d - #T
      set n' : ℕ := n - #T
      have hd'1 : 1 ≤ d' := by omega
      have hn'1 : 1 ≤ n' := by omega
      have hℱ_T_sized : (ℱ_T : Set (Finset X)).Sized n' := sized_linkAt hℱ
      have hℱ_T_int : IsDIntersecting d' (ℱ_T : Set (Finset X)) := hInt.linkAt hTd
      have hℱ_T_pos : (0 : ℝ) < (#ℱ_T : ℝ) := lt_trans (by positivity) hLinkStrict
      have hℱ_T_ge_pow : ∀ k ≤ d', κ ^ k ≤ (#ℱ_T : ℝ) := by
        intro k hk
        have hPow1 : κ ^ k ≤ κ ^ d' := pow_le_pow_right₀ (by linarith) hk
        have hPow2 : (1 : ℝ) ≤ (4 * (r : ℝ)) ^ n := one_le_pow₀ (by linarith)
        nlinarith
      let s : WeightProfile :=
        { width := n'
          bound := fun k ↦ if k = 0 then (#ℱ_T : ℝ) else if k ≤ d' then (#ℱ_T : ℝ) / κ ^ k else 1
          antitone := by
            intro i _ j _ hij
            by_cases hi0 : i = 0
            · by_cases hj0 : j = 0
              · simp only [hi0, hj0, ↓reduceIte, le_refl]
              · by_cases hjd : j ≤ d'
                · simp only [hi0, hj0, hjd, ↓reduceIte]
                  exact div_le_self hℱ_T_pos.le (one_le_pow₀ (by linarith))
                · simp only [hi0, hj0, hjd, ↓reduceIte]
                  exact le_trans (one_le_pow₀ (by linarith)) (hℱ_T_ge_pow d' le_rfl)
            · have hj0 : j ≠ 0 := by omega
              by_cases hid : i ≤ d'
              · by_cases hjd : j ≤ d'
                · simp only [hi0, hj0, hid, hjd, ↓reduceIte]
                  exact div_le_div_of_nonneg_left hℱ_T_pos.le (pow_pos hκPos i)
                    (pow_le_pow_right₀ (by linarith) hij)
                · simp only [hi0, hj0, hid, hjd, ↓reduceIte]
                  rw [one_le_div (pow_pos hκPos i)]
                  exact hℱ_T_ge_pow i hid
              · have hjd : ¬ j ≤ d' := by omega
                simp only [hi0, hj0, hid, hjd, ↓reduceIte, le_refl]
          nonneg := by
            intro k _
            split_ifs
            · exact hℱ_T_pos.le
            · positivity
            · norm_num }
      let s' : WeightProfile :=
        { width := d'
          bound := fun k ↦ if k = 0 then (#ℱ_T : ℝ) / 2 else (#ℱ_T : ℝ) / κ ^ k
          antitone := by
            intro i _ j _ hij
            by_cases hi0 : i = 0
            · by_cases hj0 : j = 0
              · simp only [hi0, hj0, ↓reduceIte, le_refl]
              · simp only [hi0, hj0, ↓reduceIte]
                have h2Le : (2 : ℝ) ≤ κ ^ j :=
                  le_trans (by linarith : (2 : ℝ) ≤ κ) (le_self_pow₀ (by linarith) hj0)
                exact div_le_div_of_nonneg_left hℱ_T_pos.le (by norm_num) h2Le
            · have hj0 : j ≠ 0 := by omega
              simp only [hi0, hj0, ↓reduceIte]
              exact div_le_div_of_nonneg_left hℱ_T_pos.le (pow_pos hκPos i)
                (pow_le_pow_right₀ (by linarith) hij)
          nonneg := by
            intro k _
            split_ifs <;> positivity }
      have hSpread_s : IsFamilyProfileSpread s ℱ_T := by
        rw [isFamilyProfileSpread_def]
        refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, ?_⟩
        rw [isProfileSpread_def]
        have hWsum : ∀ 𝒮 : Finset (Finset X),
            (weightSum (fun _ ↦ (1 : ℚ)) 𝒮 : ℝ) = (#𝒮 : ℝ) := by
          intro 𝒮
          simp [weightSum_eq]
        refine ⟨fun F hF ↦ (hℱ_T_sized hF).le, ?_, ?_, ?_⟩
        · rw [isWeightFunction_iff]
          have hNe : ℱ_T.Nonempty := Finset.card_pos.mp (by exact_mod_cast hℱ_T_pos)
          obtain ⟨F, hF⟩ := hNe
          exact ⟨F, hF, one_ne_zero⟩
        · rw [hWsum]
          dsimp only [s]
          simp only [↓reduceIte, le_refl]
        · intro T' hT'1 hT'n
          rw [hWsum]
          have hT'0 : #T' ≠ 0 := by omega
          by_cases hT'd : #T' ≤ d'
          · simp only [s, hT'0, hT'd, ↓reduceIte]
            by_cases hDisj : Disjoint T T'
            · rw [Finset.card_starAt_linkAt_of_disjoint ℱ hDisj, ← Finset.card_linkAt]
              have hUnionCard : #(T ∪ T') = #T + #T' := Finset.card_union_of_disjoint hDisj
              have hUnionLe : #(T ∪ T') ≤ d := by omega
              have hNotCand : T ∪ T' ∉ cand := by
                intro hMem
                have hLeMax := hTMax (T ∪ T') hMem
                omega
              have hLt : (#(ℱ.linkAt (T ∪ T')) : ℝ) <
                  κ ^ (- (#(T ∪ T') : ℤ)) * (#ℱ : ℝ) := by
                simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                  not_le] at hNotCand
                exact hNotCand hUnionLe
              have hZpow : κ ^ (- (#(T ∪ T') : ℤ)) =
                  κ ^ (- (#T' : ℤ)) * κ ^ (- (#T : ℤ)) := by
                rw [hUnionCard, Nat.cast_add, neg_add, zpow_add₀ hκPos.ne', mul_comm]
              calc
                (#(ℱ.linkAt (T ∪ T')) : ℝ)
                    ≤ κ ^ (- (#(T ∪ T') : ℤ)) * (#ℱ : ℝ) := hLt.le
                _ = κ ^ (- (#T' : ℤ)) * (κ ^ (- (#T : ℤ)) * (#ℱ : ℝ)) := by
                      rw [hZpow, mul_assoc]
                _ ≤ κ ^ (- (#T' : ℤ)) * (#ℱ_T : ℝ) :=
                      mul_le_mul_of_nonneg_left hTLinkGe (zpow_nonneg hκPos.le _)
                _ = (#ℱ_T : ℝ) / κ ^ #T' := by
                      rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
            · have hEmpty : ℱ_T.starAt T' = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro A hA
                obtain ⟨hAℱ, hT'A⟩ := Finset.mem_starAt.mp hA
                have hAT : Disjoint A T := Finset.disjoint_of_mem_linkAt hAℱ
                exact hDisj (hAT.mono_left hT'A).symm
              rw [hEmpty, Finset.card_empty, Nat.cast_zero]
              positivity
          · simp only [s, hT'0, hT'd, ↓reduceIte]
            have hLeOne : #(ℱ_T.starAt T') ≤ 1 := by
              rw [Finset.card_le_one]
              intro A hA B hB
              obtain ⟨hAℱ, hT'A⟩ := Finset.mem_starAt.mp hA
              obtain ⟨hBℱ, hT'B⟩ := Finset.mem_starAt.mp hB
              by_contra hNe
              rw [isDIntersecting_iff] at hℱ_T_int
              have hInterLe := hℱ_T_int (Finset.mem_coe.mpr hAℱ) (Finset.mem_coe.mpr hBℱ) hNe
              have hT'Le : #T' ≤ #(A ∩ B) :=
                Finset.card_le_card (Finset.subset_inter hT'A hT'B)
              omega
            exact_mod_cast hLeOne
      set p : ℝ := 1 / (2 * (r : ℝ))
      have hp0 : 0 < p := by positivity
      have hpHalf : p < 1 / 2 := by
        dsimp only [p]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hp1 : p < 1 := by linarith
      have hSat_s' : IsProfileSatisfying.{u} s' p p :=
        isProfileSatisfying_truncated.{u} hC₀ hr hd'1 (Nat.sub_le d #T) hℱ_T_pos
          (by
            calc
              8 * C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))
                  ≤ C * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC8 hrPos.le)
                      (by linarith)
              _ = κ := rfl)
          (by linarith) hRao s' rfl (by dsimp only [s']; simp only [↓reduceIte])
          (fun k hk1 _ ↦ by
            have hk0 : k ≠ 0 := by omega
            dsimp only [s']; simp only [hk0, ↓reduceIte])
      have hErrLt : (2 / p) ^ n' / ((1 / 2 : ℝ) * (#ℱ_T : ℝ)) < 1 / (2 * (r : ℝ)) := by
        have h2p : 2 / p = 4 * (r : ℝ) := by
          dsimp only [p]; field_simp [hrPos.ne']; ring
        rw [h2p, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hPowN : (4 * (r : ℝ)) ^ n' ≤ (4 * (r : ℝ)) ^ n :=
          pow_le_pow_right₀ (by linarith) (Nat.sub_le n #T)
        have hPowκ : κ ≤ κ ^ d' := le_self_pow₀ (by linarith) (by omega)
        have hProd : 4 * (r : ℝ) * (4 * (r : ℝ)) ^ n' ≤ (4 * (r : ℝ)) ^ n * κ ^ d' := by
          calc
            4 * (r : ℝ) * (4 * (r : ℝ)) ^ n'
                ≤ κ * (4 * (r : ℝ)) ^ n := mul_le_mul hκGe4r hPowN (by positivity) hκPos.le
            _ = (4 * (r : ℝ)) ^ n * κ := mul_comm _ _
            _ ≤ (4 * (r : ℝ)) ^ n * κ ^ d' := mul_le_mul_of_nonneg_left hPowκ (by positivity)
        have hStep : 4 * (r : ℝ) * (4 * (r : ℝ)) ^ n' < (#ℱ_T : ℝ) :=
          lt_of_le_of_lt hProd hLinkStrict
        linarith only [hStep]
      have hTwoP : p + p = 1 / (r : ℝ) := by
        dsimp only [p]; field_simp [hrPos.ne']; ring
      have hβLt : p + (2 / p) ^ n' / ((1 / 2 : ℝ) * (#ℱ_T : ℝ)) < 1 / (r : ℝ) := by
        have hpEq : 1 / (2 * (r : ℝ)) = p := rfl
        linarith
      have hβLt1 : p + (2 / p) ^ n' / ((1 / 2 : ℝ) * (#ℱ_T : ℝ)) < 1 := by
        have hInvLt : 1 / (r : ℝ) < 1 := by
          rw [div_lt_one hrPos]; linarith
        linarith
      have hSatℱ_T := isSatisfying_of_dIntersecting_profileSpread.{u}
        (s := s) (s' := s') (p := p) (δ := 1 / 2) (α' := p) (β' := p)
        hℱ_T_sized hℱ_T_int rfl (by dsimp only [s]; simp only [↓reduceIte])
        (fun k hkd _ ↦ by
          have hk0 : k ≠ 0 := by omega
          have hnot : ¬ k ≤ d' := by omega
          dsimp only [s]
          simp only [hk0, hnot, ↓reduceIte])
        hSpread_s hp0 hp1 (by norm_num) (by norm_num) rfl
        (by dsimp only [s']; simp only [↓reduceIte]; ring)
        (fun k hk1 hkd ↦ by
          have hk0 : k ≠ 0 := by omega
          dsimp only [s, s']
          simp only [hk0, hkd, ↓reduceIte])
        hSat_s' hβLt1
      rw [isSatisfying_iff] at hSatℱ_T
      have hαLe : p + (1 - p) * p ≤ 1 / (r : ℝ) := by
        have hSq : 0 ≤ p * p := mul_self_nonneg p
        linarith
      have hMono := BooleanFunction.monotoneOn_pBiasedMeasure
        (BooleanFunction.isUpperSet_upperClosureFamily ℱ_T)
        ⟨hSatℱ_T.1.le, hSatℱ_T.2.1.le⟩ ⟨by positivity, by rw [div_le_one hrPos]; linarith⟩ hαLe
      have hMeasGt : 1 - 1 / (r : ℝ) <
          BooleanFunction.pBiasedMeasure (1 / (r : ℝ)) (BooleanFunction.upperClosureFamily ℱ_T) :=
        lt_of_lt_of_le (lt_trans (sub_lt_sub_left hβLt 1) hSatℱ_T.2.2.2.2) hMono
      have hEmptyNotMem : (∅ : Finset X) ∉ ℱ_T := by
        intro hMem
        have hCard0 : #(∅ : Finset X) = n' := hℱ_T_sized hMem
        simp only [Finset.card_empty] at hCard0
        omega
      obtain ⟨𝒮, h𝒮ℱ, h𝒮Card, h𝒮Disj⟩ :=
        BooleanFunction.exists_pairwise_disjoint_of_pBiasedMeasure_gt hEmptyNotMem hMeasGt
      exact (hasRSunflower_of_pairwise_disjoint h𝒮ℱ h𝒮Card h𝒮Disj).of_linkAt

/-- Sunflower threshold for `d`-intersecting `n`-uniform families:
there exists a universal constant `C > 0` such that every `n`-uniform `d`-intersecting family `ℱ`
(`n ≥ 3`, `r ≥ 3`) with `#ℱ > (4 r)^n (C r log(r d))^d` contains an `r`-sunflower. -/
theorem hasRSunflower_of_dIntersecting.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [DecidableEq α] {d n r : ℕ}
      {ℱ : Finset (Finset α)},
      3 ≤ r → 3 ≤ n → (ℱ : Set (Finset α)).Sized n →
      IsDIntersecting d (ℱ : Set (Finset α)) →
      (4 * (r : ℝ)) ^ n * (C * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))) ^ d < (#ℱ : ℝ) →
      HasRSunflower r ℱ := by
  obtain ⟨C, hC, hFin⟩ := hasRSunflower_of_dIntersecting_fintype.{u}
  refine ⟨C, hC, ?_⟩
  intro α _ d n r ℱ hr hn hℱ hInt hCard
  let U : Finset α := ℱ.biUnion id
  let e : {x : α // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  let restrict : Finset α → Finset {x : α // x ∈ U} := fun A ↦ A.subtype (· ∈ U)
  let ℱ' : Finset (Finset {x : α // x ∈ U}) := ℱ.image restrict
  have hMapRestrict : ∀ A ∈ ℱ, (restrict A).map e = A := by
    intro A hA
    ext x
    simp only [restrict, e, Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨⟨y, _⟩, hyA, rfl⟩
      exact hyA
    · intro hxA
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
      exact ⟨⟨x, hxU⟩, hxA, rfl⟩
  have hInjOn : Set.InjOn restrict ℱ := by
    intro A hA B hB hEq
    rw [← hMapRestrict A (Finset.mem_coe.mp hA), ← hMapRestrict B (Finset.mem_coe.mp hB), hEq]
  have hCardEq : #ℱ' = #ℱ := Finset.card_image_of_injOn hInjOn
  have hSized' : (ℱ' : Set (Finset {x : α // x ∈ U})).Sized n := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hCardA : #(restrict A) = #A := by
      rw [← Finset.card_map e, hMapRestrict A hA]
    rw [hCardA]
    exact hℱ hA
  have hInt' : IsDIntersecting d (ℱ' : Set (Finset {x : α // x ∈ U})) := by
    rw [isDIntersecting_iff] at hInt ⊢
    intro B₁ hB₁ B₂ hB₂ hNe
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
    have hANe : A₁ ≠ A₂ := fun hEq ↦ hNe (congr_arg restrict hEq)
    have hMapInter : ((restrict A₁) ∩ (restrict A₂)).map e = A₁ ∩ A₂ := by
      rw [Finset.map_inter, hMapRestrict A₁ hA₁, hMapRestrict A₂ hA₂]
    rw [← Finset.card_map e, hMapInter]
    exact hInt (Finset.mem_coe.mpr hA₁) (Finset.mem_coe.mpr hA₂) hANe
  have hSun' : HasRSunflower r ℱ' :=
    hFin hr hn hSized' hInt' (by rwa [hCardEq])
  have hImageEq : ℱ'.image (Finset.map e) = ℱ := by
    ext A
    simp only [ℱ', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      rwa [hMapRestrict B hB]
    · intro hA
      exact ⟨restrict A, ⟨A, hA, rfl⟩, hMapRestrict A hA⟩
  rw [← hImageEq]
  exact hSun'.image_map e

/-- Large pairwise intersection corollary for `r`-sunflower-free families:
for every `C > 1`, there exists `c > 0` such that every `n`-uniform `r`-sunflower-free family `ℱ`
with `3 ≤ r ≤ log n` and `#ℱ ≥ (4 C r)^n` contains two distinct sets whose intersection has size
at least `c n / log(log n)`. -/
theorem exists_large_inter_of_isRSunflowerFree.{u} :
    ∀ C : ℝ, 1 < C → ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type u} [DecidableEq α] {n r : ℕ} {ℱ : Finset (Finset α)},
        3 ≤ r → (r : ℝ) ≤ Real.log (n : ℝ) →
        (ℱ : Set (Finset α)).Sized n → IsRSunflowerFree r ℱ →
        (C * 4 * (r : ℝ)) ^ n ≤ (#ℱ : ℝ) →
        ∃ F₁ ∈ ℱ, ∃ F₂ ∈ ℱ, F₁ ≠ F₂ ∧
          c * (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (#(F₁ ∩ F₂) : ℝ) := by
  obtain ⟨C₀, hC₀, hThm⟩ := hasRSunflower_of_dIntersecting.{u}
  intro C hC
  set K : ℝ := max (Real.log C₀) 0 + 3
  have hKPos : 0 < K := by dsimp only [K]; linarith [le_max_right (Real.log C₀) 0]
  have hLogCPos : 0 < Real.log C := Real.log_pos hC
  set c : ℝ := min 1 (Real.log C / (2 * K))
  have hcPos : 0 < c := lt_min zero_lt_one (by positivity)
  have hcLe1 : c ≤ 1 := min_le_left _ _
  have hcLe : c ≤ Real.log C / (2 * K) := min_le_right _ _
  refine ⟨c, hcPos, ?_⟩
  intro α _ n r ℱ hr hrLog hℱ hFree hCard
  have hrReal : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hLogNGe3 : (3 : ℝ) ≤ Real.log (n : ℝ) := le_trans hrReal hrLog
  have hnPos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, Real.log_zero] at hLogNGe3
    linarith
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hnGe3 : 3 ≤ n := by
    have hExpLe : Real.exp 3 ≤ (n : ℝ) := by
      rw [← Real.exp_log hnRealPos]
      exact Real.exp_le_exp.mpr hLogNGe3
    have hExpGt : (8 : ℝ) < Real.exp 3 := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      exact h3
    have : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this.le
  set L : ℝ := Real.log (Real.log (n : ℝ))
  have hLGt1 : 1 < L := log_ge_one_of_three_le hLogNGe3
  have hLPos : 0 < L := by linarith
  by_contra hNoLarge
  push Not at hNoLarge
  set d : ℕ := Nat.floor (c * (n : ℝ) / L)
  have hInt : IsDIntersecting d (ℱ : Set (Finset α)) := by
    rw [isDIntersecting_iff]
    intro F₁ hF₁ F₂ hF₂ hNe
    have hLt := hNoLarge F₁ (Finset.mem_coe.mp hF₁) F₂ (Finset.mem_coe.mp hF₂) hNe
    exact Nat.le_floor hLt.le
  have hdLe : (d : ℝ) ≤ c * (n : ℝ) / L := Nat.floor_le (by positivity)
  have hMainLt :
      (4 * (r : ℝ)) ^ n * (C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))) ^ d <
        (C * 4 * (r : ℝ)) ^ n := by
    have hSplit : (C * 4 * (r : ℝ)) ^ n = (4 * (r : ℝ)) ^ n * C ^ n := by
      rw [mul_assoc, mul_pow, mul_comm]
    rw [hSplit]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rcases Nat.eq_zero_or_pos d with hd0 | hdPos
    · rw [hd0, pow_zero]
      exact one_lt_pow₀ hC (by omega)
    · have hrdGe3 : (3 : ℝ) ≤ (r : ℝ) * (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdPos
        nlinarith
      have hLogrdGt1 : 1 < Real.log ((r : ℝ) * (d : ℝ)) := log_ge_one_of_three_le hrdGe3
      have hBasePos : 0 < C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ)) := by positivity
      have hLogC₀Le : Real.log C₀ ≤ max (Real.log C₀) 0 * L := by
        calc
          Real.log C₀ ≤ max (Real.log C₀) 0 := le_max_left _ _
          _ ≤ max (Real.log C₀) 0 * L :=
            le_mul_of_one_le_right (le_max_right _ _) hLGt1.le
      have hLogrLe : Real.log (r : ℝ) ≤ L := Real.log_le_log (by linarith) hrLog
      have hrLeN : (r : ℝ) ≤ (n : ℝ) :=
        hrLog.trans (le_trans (Real.log_le_sub_one_of_pos hnRealPos) (by linarith))
      have hdLeN : (d : ℝ) ≤ (n : ℝ) := by
        calc
          (d : ℝ) ≤ c * (n : ℝ) / L := hdLe
          _ ≤ 1 * (n : ℝ) / 1 := by
            refine div_le_div₀ (by positivity) (by nlinarith) zero_lt_one hLGt1.le
          _ = (n : ℝ) := by ring
      have hLogrdLe : Real.log ((r : ℝ) * (d : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have hProdLe : (r : ℝ) * (d : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc
          Real.log ((r : ℝ) * (d : ℝ))
              ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hProdLe
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
          _ ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hLogLogrdLe : Real.log (Real.log ((r : ℝ) * (d : ℝ))) ≤ 2 * L := by
        calc
          Real.log (Real.log ((r : ℝ) * (d : ℝ)))
              ≤ Real.log ((Real.log (n : ℝ)) ^ 2) :=
                Real.log_le_log (by linarith) hLogrdLe
          _ = 2 * L := by rw [Real.log_pow]; ring
      have hLogBase :
          Real.log (C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))) ≤ K * L := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul hC₀.ne' (by linarith)]
        dsimp only [K]
        linarith
      have hLogPowLt :
          Real.log ((C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ))) ^ d) < Real.log (C ^ n) := by
        rw [Real.log_pow, Real.log_pow]
        have hdRealPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdPos
        have hcK : c * K < Real.log C := by
          calc
            c * K ≤ (Real.log C / (2 * K)) * K := mul_le_mul_of_nonneg_right hcLe hKPos.le
            _ = Real.log C / 2 := by field_simp [hKPos.ne']
            _ < Real.log C := by linarith
        calc
          (d : ℝ) * Real.log (C₀ * (r : ℝ) * Real.log ((r : ℝ) * (d : ℝ)))
              ≤ (d : ℝ) * (K * L) := mul_le_mul_of_nonneg_left hLogBase hdRealPos.le
          _ ≤ (c * (n : ℝ) / L) * (K * L) :=
                mul_le_mul_of_nonneg_right hdLe (by positivity)
          _ = (c * K) * (n : ℝ) := by field_simp [hLPos.ne']
          _ < Real.log C * (n : ℝ) := mul_lt_mul_of_pos_right hcK hnRealPos
          _ = (n : ℝ) * Real.log C := mul_comm _ _
      exact (Real.log_lt_log_iff (pow_pos hBasePos d) (pow_pos (by linarith) n)).mp hLogPowLt
  have hSun : HasRSunflower r ℱ := hThm hr hnGe3 hℱ hInt (lt_of_lt_of_le hMainLt hCard)
  exact (isRSunflowerFree_iff r ℱ).mp hFree hSun

end SunflowerAndIntersection

end Papers.arxiv_2307_01374
