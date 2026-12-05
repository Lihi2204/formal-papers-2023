module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09011.TwoYHomogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equivalence Theorems for (Almost) `2`-`Y`-Homogeneity (`\ref{Ek}` and `\ref{Ekk}`)

This file completes Section 2 of Fernández, Maksimović, and Rukavina (`arXiv:2308.09011`) by
establishing the universal variance identity for `g(y) = |Γ₁(x) ∩ Γ₁(y) ∩ Γ_{i-1}(z)|` on
`Γ₂(x) ∩ Γᵢ(z)` for all `2 ≤ i ≤ min(D - 1, D' - 1)` (both even and odd `i`), the sphere-size
and first/second moment invariance lemmas along `Γᵢ(x) ∩ Γᵢ(y)` for all `D ≥ 3`, and the full
three-way `List.TFAE` equivalences for all `D ≥ 3`:
- **Theorem `\ref{Ek}`** (`IsBipartiteDistanceRegularized.three_tfae_isTwoYHomogeneous`)
- **Theorem `\ref{Ekk}`** (`IsBipartiteDistanceRegularized.three_tfae_isAlmostTwoYHomogeneous`)

## Main declarations

- `IsBipartiteDistanceRegularized.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero`
- `IsBipartiteDistanceRegularized.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero`
- `IsBipartiteDistanceRegularized.forall_deltaScalar_eq_zero_of_exists_const`
- `IsBipartiteDistanceRegularized.three_tfae_isTwoYHomogeneous`
- `IsBipartiteDistanceRegularized.three_tfae_isAlmostTwoYHomogeneous`

## Source correspondence

- `1designs-2-3-3.tex`:
  - Theorem `\ref{Ek}` (lines 241–249): `three_tfae_isTwoYHomogeneous`.
  - Theorem `\ref{Ekk}` (lines 255–263): `three_tfae_isAlmostTwoYHomogeneous`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset
open scoped BigOperators

public section FintypeUniversalVariance

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

/-- Universal second moment and variance identity on `S = Γ₂(x) ∩ Γᵢ(z)` for every
`2 ≤ i ≤ min(D - 1, D' - 1)` (regardless of the parity of `i`):
`S.card * ∑ g^2 - (∑ g)^2 = bParam G z i * cParam G z i * Δᵢ(Y)`. -/
lemma IsBipartiteDistanceRegularized.variance_g_eq_all
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    {x z : V} (hx : x ∈ Y) (hz : z ∈ G.distSphere x i)
    {S : Finset V} (hS : (S : Set V) = G.distSphere x 2 ∩ G.distSphere z i) :
    let g : V → ℤ := fun y ↦
      ((G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard : ℤ)
    (∑ y ∈ S, g y ^ 2) =
      (cLeft G Y Y' 2 : ℤ) * (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) -
        (bParam G z i : ℤ) * (cParam G z i : ℤ) * ((cRight G Y Y' 2 : ℤ) - 1) ∧
    (S.card : ℤ) * (∑ y ∈ S, g y ^ 2) - (∑ y ∈ S, g y) ^ 2 =
      (bParam G z i : ℤ) * (cParam G z i : ℤ) * deltaScalar G Y Y' i := by
  classical
  have := Fintype.ofFinite V
  have hS_eq : S = (G.distSphere x 2 ∩ G.distSphere z i).toFinset :=
    Finset.coe_injective (by simp [hS])
  subst hS_eq
  have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
  have hiR : i ≤ eccentRight G Y Y' - 1 := le_trans hi2 (min_le_right _ _)
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  have hx_reg := hG.2.2 x
  have hz_reg := hG.2.2 z
  have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz
  have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hxz
  have hi_le_z : i ≤ eccentVal G z := hzx ▸ hz_reg.dist_le_eccentVal x
  have h2_le_x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  let S : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
  let U₁ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i - 1)).toFinset
  let U₂ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i + 1)).toFinset
  let g : V → ℤ := fun y ↦
    ((G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard : ℤ)
  have hS_card : S.card = pTwoI G Y Y' i := by
    dsimp only [S]
    rw [← Set.ncard_eq_toFinset_card',
      hG.ncard_distSphere_two_inter_eq_pTwoI hD hi1 hiL hx hz]
  have hU₁_card : U₁.card = cParam G z i := by
    have hset : G.distSphere x 1 ∩ G.distSphere z (i - 1) =
        G.neighborSet x ∩ G.distSphere z (i - 1) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet, hG.2.1.mem_distSphere_iff]
    dsimp only [U₁]
    rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
      hz_reg.cParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
  have hU₂_card : U₂.card = bParam G z i := by
    have hset : G.distSphere x 1 ∩ G.distSphere z (i + 1) =
        G.neighborSet x ∩ G.distSphere z (i + 1) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet, hG.2.1.mem_distSphere_iff]
    dsimp only [U₂]
    rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
      hz_reg.bParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
  have hg1_card : ∀ y ∈ S, g y = (#(U₁.filter fun u ↦ G.Adj u y) : ℤ) := by
    intro y _
    dsimp only [g]
    congr 1
    have hset : G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1) =
        (U₁.filter fun u ↦ G.Adj u y : Set V) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, hG.2.1.mem_distSphere_iff,
        Finset.coe_filter, Set.mem_ofPred_eq, U₁, Set.mem_toFinset]
      refine ⟨fun ⟨⟨hxu, hyu⟩, hzu⟩ ↦ ⟨⟨hxu, hzu⟩, hyu.symm⟩,
        fun ⟨⟨hxu, hzu⟩, huy⟩ ↦ ⟨⟨hxu, huy.symm⟩, hzu⟩⟩
    rw [hset, Set.ncard_coe_finset]
  have hU₁_S : ∀ u ∈ U₁, #(S.filter fun y ↦ G.Adj u y) = bParam G z (i - 1) - 1 := by
    intro u hu
    have hu' : G.dist x u = 1 ∧ G.dist z u = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu
    have hxu_adj : G.Adj x u := dist_eq_one_iff_adj.mp hu'.1
    have hle : i - 1 ≤ eccentVal G z := hu'.2 ▸ hz_reg.dist_le_eccentVal u
    have hb_eq : bParam G z (i - 1) = (G.neighborSet u ∩ G.distSphere z i).ncard := by
      rw [hz_reg.bParam_eq hle (hG.2.1.mem_distSphere_iff.mpr hu'.2), neighborSphereCount_def]
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub]
    have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere z i :=
      ⟨hxu_adj.symm, hG.2.1.mem_distSphere_iff.mpr hzx⟩
    have hset : ((G.neighborSet u ∩ G.distSphere z i) \ {x}) =
        (S.filter fun y ↦ G.Adj u y : Set V) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, S, Set.mem_toFinset]
      refine ⟨fun ⟨⟨huy, hzy⟩, hyx⟩ ↦ ⟨⟨?_, hzy⟩, huy⟩,
        fun ⟨⟨hxy2, hzy⟩, huy⟩ ↦ ⟨⟨huy, hzy⟩, fun h ↦ by subst h; simp at hxy2⟩⟩
      have htri : G.dist x y ≤ G.dist x u + G.dist u y := hG.2.1.dist_triangle
      have huy_d : G.dist u y = 1 := dist_eq_one_iff_adj.mpr huy
      have hne1 : G.dist x y ≠ 1 := fun h1 ↦ by
        have := hG.1.dist_ne_of_adj hG.2.1 x huy; omega
      have hne0 : G.dist x y ≠ 0 := fun h0 ↦ hyx (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hb_eq, ← hsdiff, hset, Set.ncard_coe_finset]
  have hsum1 : ∑ y ∈ S, g y = (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) := by
    have hsum1_nat : ∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) =
        cParam G z i * (bParam G z (i - 1) - 1) := by
      calc
        ∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y)
            = ∑ u ∈ U₁, #(S.filter fun y ↦ G.Adj u y) := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ u ∈ U₁, (bParam G z (i - 1) - 1) := Finset.sum_congr rfl hU₁_S
        _ = cParam G z i * (bParam G z (i - 1) - 1) := by
              rw [Finset.sum_const, smul_eq_mul, hU₁_card]
    have h1 : ∑ y ∈ S, g y = ((∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl hg1_card
    have hb_pos : 1 ≤ bParam G z (i - 1) :=
      hz_reg.pos_bParam (by omega : i - 1 < eccentVal G z)
    rw [h1, hsum1_nat, Nat.cast_mul, Nat.cast_sub hb_pos]
    norm_cast
  have hg12_sum : ∀ y ∈ S,
      #(U₁.filter fun u ↦ G.Adj u y) + #(U₂.filter fun v ↦ G.Adj v y) = cLeft G Y Y' 2 := by
    intro y hy
    have hy' : G.dist x y = 2 ∧ G.dist z y = i := by
      simpa [S, hG.2.1.mem_distSphere_iff] using hy
    have hc2y : cLeft G Y Y' 2 = (G.neighborSet y ∩ G.distSphere x 1).ncard := by
      rw [hG.cLeft_eq hx, hx_reg.cParam_eq h2_le_x (hG.2.1.mem_distSphere_iff.mpr hy'.1),
        neighborSphereCount_def]
    let Ny : Finset V := (G.neighborSet y ∩ G.distSphere x 1).toFinset
    have hdisj : Disjoint (U₁.filter fun u ↦ G.Adj u y) (U₂.filter fun v ↦ G.Adj v y) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp only [U₁, U₂, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
          hG.2.1.mem_distSphere_iff] at hu1 hu2; omega
    have hunion : Ny = (U₁.filter fun u ↦ G.Adj u y) ∪ (U₂.filter fun v ↦ G.Adj v y) := by
      ext u
      simp only [Ny, U₁, U₂, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
        Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff]
      refine ⟨fun ⟨hyu, hxu⟩ ↦ ?_,
        by rintro (⟨⟨hxu, hzu⟩, huy⟩ | ⟨⟨hxu, hzu⟩, huy⟩) <;> exact ⟨huy.symm, hxu⟩⟩
      have hne := hG.1.dist_ne_of_adj hG.2.1 z hyu.symm
      rcases hyu.symm.diff_dist_adj (u := z) with h0 | h1' | h2'
      · rw [hy'.2] at h0; omega
      · rw [hy'.2] at h1'; exact Or.inl ⟨⟨hxu, by omega⟩, hyu.symm⟩
      · rw [hy'.2] at h2'; exact Or.inr ⟨⟨hxu, by omega⟩, hyu.symm⟩
    have hNy_card : (G.neighborSet y ∩ G.distSphere x 1).ncard = Ny.card := by
      dsimp only [Ny]; rw [Set.ncard_eq_toFinset_card']
    rw [hc2y, hNy_card, hunion, Finset.card_union_of_disjoint hdisj]
  have hpair_S : ∀ u ∈ U₁, ∀ v ∈ U₂,
      #(S.filter fun y ↦ G.Adj u y ∧ G.Adj v y) = cRight G Y Y' 2 - 1 := by
    intro u hu v hv
    have hu' : G.dist x u = 1 ∧ G.dist z u = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu
    have hv' : G.dist x v = 1 ∧ G.dist z v = i + 1 := by
      simpa [U₂, hG.2.1.mem_distSphere_iff] using hv
    have huY' : u ∈ Y' :=
      hG.1.mem_right_of_mem_left_of_adj hx (dist_eq_one_iff_adj.mp hu'.1)
    have huv2 : G.dist u v = 2 := by
      have htri : G.dist u v ≤ G.dist u x + G.dist x v := hG.2.1.dist_triangle
      have hux_d : G.dist u x = 1 := (dist_comm (u := u) (v := x)).trans hu'.1
      have hne0 : G.dist u v ≠ 0 := fun h0 ↦ by
        have := hG.2.1.dist_eq_zero_iff.mp h0; subst this; omega
      have hne1 : G.dist u v ≠ 1 := fun h1 ↦
        hG.1.notMem_left_of_mem_right huY'
          (hG.1.mem_left_of_mem_right_of_adj
            (hG.1.mem_right_of_mem_left_of_adj hx (dist_eq_one_iff_adj.mp hv'.1))
            (dist_eq_one_iff_adj.mp h1).symm)
      omega
    have h2_le_u : 2 ≤ eccentVal G u := huv2 ▸ (hG.2.2 u).dist_le_eccentVal v
    have hc'2 : cRight G Y Y' 2 = (G.neighborSet v ∩ G.distSphere u 1).ncard := by
      rw [hG.cRight_eq huY',
        (hG.2.2 u).cParam_eq h2_le_u (hG.2.1.mem_distSphere_iff.mpr huv2),
        neighborSphereCount_def]
    have hx_mem : x ∈ G.neighborSet v ∩ G.distSphere u 1 :=
      ⟨(dist_eq_one_iff_adj.mp hv'.1).symm,
        by simp [distSphere_one, (dist_eq_one_iff_adj.mp hu'.1).symm]⟩
    have hset : ((G.neighborSet v ∩ G.distSphere u 1) \ {x}) =
        (S.filter fun y ↦ G.Adj u y ∧ G.Adj v y : Set V) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, distSphere_one,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, S, Set.mem_toFinset,
        hG.2.1.mem_distSphere_iff]
      refine ⟨fun ⟨⟨hvy, huy⟩, hyx⟩ ↦ ⟨⟨?_, ?_⟩, huy, hvy⟩,
        fun ⟨⟨hxy2, _⟩, huy, hvy⟩ ↦ ⟨⟨hvy, huy⟩, fun h ↦ by subst h; simp at hxy2⟩⟩
      · have htri : G.dist x y ≤ G.dist x u + G.dist u y := hG.2.1.dist_triangle
        have huy_d : G.dist u y = 1 := dist_eq_one_iff_adj.mpr huy
        have hne0 : G.dist x y ≠ 0 := fun h0 ↦ hyx (hG.2.1.dist_eq_zero_iff.mp h0).symm
        have hne1 : G.dist x y ≠ 1 := fun h1 ↦ by
          have := hG.1.dist_ne_of_adj hG.2.1 x huy; omega
        omega
      · have htri1 : G.dist z y ≤ G.dist z u + G.dist u y := hG.2.1.dist_triangle
        have htri2 : G.dist z v ≤ G.dist z y + G.dist y v := hG.2.1.dist_triangle
        have huy_d : G.dist u y = 1 := dist_eq_one_iff_adj.mpr huy
        have hyv_d : G.dist y v = 1 := dist_eq_one_iff_adj.mpr hvy.symm
        have hne : G.dist z y ≠ i + 1 := fun heq ↦ by
          have := hG.1.dist_ne_of_adj hG.2.1 z hvy; omega
        have hne' : G.dist z y ≠ i - 1 := fun heq ↦ by
          have := hG.1.dist_ne_of_adj hG.2.1 z huy; omega
        omega
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hc'2, ← hsdiff, hset, Set.ncard_coe_finset]
  have hprod_nat : ∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) * #(U₂.filter fun v ↦ G.Adj v y) =
      cParam G z i * bParam G z i * (cRight G Y Y' 2 - 1) := by
    have h1 : ∀ y ∈ S,
        #(U₁.filter fun u ↦ G.Adj u y) * #(U₂.filter fun v ↦ G.Adj v y) =
          ∑ u ∈ U₁, ∑ v ∈ U₂, if G.Adj u y ∧ G.Adj v y then 1 else 0 := by
      intro y _
      simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum, boole_mul, ite_and]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ u ∈ U₁,
        (∑ y ∈ S, ∑ v ∈ U₂, if G.Adj u y ∧ G.Adj v y then 1 else 0) =
          ∑ v ∈ U₂, #(S.filter fun y ↦ G.Adj u y ∧ G.Adj v y) := by
      intro u _
      rw [Finset.sum_comm]
      simp_rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h2]
    have h3 : ∀ u ∈ U₁,
        (∑ v ∈ U₂, #(S.filter fun y ↦ G.Adj u y ∧ G.Adj v y)) =
          bParam G z i * (cRight G Y Y' 2 - 1) := by
      intro u hu
      rw [Finset.sum_congr rfl fun v hv ↦ hpair_S u hu v hv, Finset.sum_const, smul_eq_mul,
        hU₂_card]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, hU₁_card]
    ring
  have hc'2_pos : 1 ≤ cRight G Y Y' 2 := hG.pos_cRight (by decide) (by omega)
  have hsum2 : (∑ y ∈ S, g y ^ 2) =
      (cLeft G Y Y' 2 : ℤ) * (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) -
        (bParam G z i : ℤ) * (cParam G z i : ℤ) * ((cRight G Y Y' 2 : ℤ) - 1) := by
    have hsq_step : ∀ y ∈ S, g y ^ 2 =
        g y * (cLeft G Y Y' 2 : ℤ) -
          ((#(U₁.filter fun u ↦ G.Adj u y) * #(U₂.filter fun v ↦ G.Adj v y) : ℕ) : ℤ) := by
      intro y hy
      have h12 : (g y) + (#(U₂.filter fun v ↦ G.Adj v y) : ℤ) = (cLeft G Y Y' 2 : ℤ) := by
        rw [hg1_card y hy]
        exact_mod_cast hg12_sum y hy
      rw [hg1_card y hy]
      push_cast
      rw [hg1_card y hy] at h12
      linear_combination (#(U₁.filter fun u ↦ G.Adj u y) : ℤ) * h12
    rw [Finset.sum_congr rfl hsq_step, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1,
      ← Nat.cast_sum, hprod_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc'2_pos]
    push_cast
    ring
  refine ⟨hsum2, ?_⟩
  have hc2_pos : 1 ≤ cLeft G Y Y' 2 := hG.pos_cLeft (by decide) (by omega)
  have hc2_ne : (cLeft G Y Y' 2 : ℤ) ≠ 0 := by omega
  have hp_mul := hG.cLeft_two_mul_pTwoI hD hi1 hiL
  apply mul_left_cancel₀ hc2_ne
  rw [hS_card, hsum1, hsum2, deltaScalar_def]
  split_ifs at hp_mul ⊢ with hev
  · have hzY : z ∈ Y := ((hG.1.even_dist_iff hG.2.1 x z).mp (hxz.symm ▸ hev)).mp hx
    have hci_eq : cParam G z i = cLeft G Y Y' i := (hG.cLeft_eq hzY i).symm
    have hbi_eq : bParam G z i = bLeft G Y Y' i := (hG.bLeft_eq hzY i).symm
    have hbi1_eq : bParam G z (i - 1) = bLeft G Y Y' (i - 1) := (hG.bLeft_eq hzY (i - 1)).symm
    have hci1_pos : 1 ≤ cLeft G Y Y' (i + 1) := hG.pos_cLeft (by omega) (by omega)
    have hbi1_pos : 1 ≤ bLeft G Y Y' (i - 1) := hG.pos_bLeft (by omega)
    have hp_z : (cLeft G Y Y' 2 : ℤ) * (pTwoI G Y Y' i : ℤ) =
        (bLeft G Y Y' i : ℤ) * ((cLeft G Y Y' (i + 1) : ℤ) - 1) +
          (cLeft G Y Y' i : ℤ) * ((bLeft G Y Y' (i - 1) : ℤ) - 1) := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hp_mul
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hci1_pos, Nat.cast_sub hbi1_pos] at hcast
      push_cast at hcast
      exact hcast
    rw [hci_eq, hbi_eq, hbi1_eq]
    linear_combination
      ((cLeft G Y Y' 2) * (cLeft G Y Y' i) * ((bLeft G Y Y' (i - 1) : ℤ) - 1) -
        (bLeft G Y Y' i) * (cLeft G Y Y' i) * ((cRight G Y Y' 2 : ℤ) - 1) +
        (bLeft G Y Y' i) * (cLeft G Y Y' i) * ((cRight G Y Y' 2 : ℤ) - 1)) * hp_z
  · have hzY' : z ∈ Y' := (hG.1.mem_or_mem z).resolve_left fun hzY ↦
      hev (hxz ▸ (hG.1.even_dist_iff hG.2.1 x z).mpr ⟨fun _ ↦ hzY, fun _ ↦ hx⟩)
    have hci_eq : cParam G z i = cRight G Y Y' i := (hG.cRight_eq hzY' i).symm
    have hbi_eq : bParam G z i = bRight G Y Y' i := (hG.bRight_eq hzY' i).symm
    have hbi1_eq : bParam G z (i - 1) = bRight G Y Y' (i - 1) := (hG.bRight_eq hzY' (i - 1)).symm
    have hci1_pos : 1 ≤ cRight G Y Y' (i + 1) := hG.pos_cRight (by omega) (by omega)
    have hbi1_pos : 1 ≤ bRight G Y Y' (i - 1) := hG.pos_bRight (by omega)
    have hp_z : (cLeft G Y Y' 2 : ℤ) * (pTwoI G Y Y' i : ℤ) =
        (bRight G Y Y' i : ℤ) * ((cRight G Y Y' (i + 1) : ℤ) - 1) +
          (cRight G Y Y' i : ℤ) * ((bRight G Y Y' (i - 1) : ℤ) - 1) := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hp_mul
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hci1_pos, Nat.cast_sub hbi1_pos] at hcast
      push_cast at hcast
      exact hcast
    rw [hci_eq, hbi_eq, hbi1_eq]
    linear_combination
      ((cLeft G Y Y' 2) * (cRight G Y Y' i) * ((bRight G Y Y' (i - 1) : ℤ) - 1) -
        (bRight G Y Y' i) * (cRight G Y Y' i) * ((cRight G Y Y' 2 : ℤ) - 1) +
        (bRight G Y Y' i) * (cRight G Y Y' i) * ((cRight G Y Y' 2 : ℤ) - 1)) * hp_z

end FintypeUniversalVariance

public section UniversalVariance

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

/-- For every `2 ≤ i ≤ min(D - 1, D' - 1)`, `x ∈ Y`, and `z ∈ Γᵢ(x)`, the function
`y ↦ |Γ₁(x) ∩ Γ₁(y) ∩ Γ_{i-1}(z)|` is constant on `Γ₂(x) ∩ Γᵢ(z)` iff `Δᵢ(Y) = 0`. -/
lemma IsBipartiteDistanceRegularized.const_g_iff_deltaScalar_eq_zero_all
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    {x z : V} (hx : x ∈ Y) (hz : z ∈ G.distSphere x i) :
    (∀ y₁ ∈ G.distSphere x 2 ∩ G.distSphere z i,
      ∀ y₂ ∈ G.distSphere x 2 ∩ G.distSphere z i,
        (G.distSphere x 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard =
          (G.distSphere x 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard) ↔
      deltaScalar G Y Y' i = 0 := by
  classical
  have := Fintype.ofFinite V
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz
  have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hxz
  have hi_lt_z : i < eccentVal G z := by
    by_cases hzY : z ∈ Y
    · rw [← hG.eccentLeft_eq hzY]; omega
    · have hzY' : z ∈ Y' := (hG.1.mem_or_mem z).resolve_left hzY
      rw [← hG.eccentRight_eq hzY']; omega
  let S : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
  let g : V → ℤ := fun y ↦
    ((G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard : ℤ)
  obtain ⟨_, hvar⟩ := hG.variance_g_eq_all hD hi1 hi2 hx hz (Set.coe_toFinset _)
  dsimp only at hvar
  have hb := (hG.2.2 z).pos_bParam hi_lt_z
  have hc := (hG.2.2 z).pos_cParam (by omega) hi_lt_z.le
  have hcoeff_pos : (0 : ℤ) < (bParam G z i : ℤ) * (cParam G z i : ℤ) := by positivity
  have hiff1 : (∀ y₁ ∈ G.distSphere x 2 ∩ G.distSphere z i,
      ∀ y₂ ∈ G.distSphere x 2 ∩ G.distSphere z i,
        (G.distSphere x 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard =
          (G.distSphere x 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard) ↔
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, g y₁ = g y₂) := by
    simp only [S, g, Set.mem_toFinset, Nat.cast_inj]
  have hsum_sq_iff : (∀ y₁ ∈ S, ∀ y₂ ∈ S, g y₁ = g y₂) ↔
      (S.card : ℤ) * ∑ y ∈ S, g y ^ 2 = (∑ y ∈ S, g y) ^ 2 := by
    have h1 : ∀ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 =
        (S.card : ℤ) * g a ^ 2 - 2 * g a * ∑ b ∈ S, g b + ∑ b ∈ S, g b ^ 2 := by
      intro a _
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    have htot : ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 =
        2 * (S.card : ℤ) * ∑ a ∈ S, g a ^ 2 - 2 * (∑ a ∈ S, g a) ^ 2 := by
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    constructor
    · intro hc_on
      have hz0 : ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hc_on a ha b hb]
      linarith
    · intro heq
      have hz0 : ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _)] at hz0
      intro a ha b hb
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp (hz0 a ha) b hb
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  rw [hiff1, hsum_sq_iff]
  constructor
  · intro heq
    have hzero : (bParam G z i : ℤ) * (cParam G z i : ℤ) * deltaScalar G Y Y' i = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hcoeff_pos)
  · intro hd0
    rw [hd0, mul_zero] at hvar
    linarith

/-- If `Δᵢ(Y) = 0` for `2 ≤ i ≤ min(D - 1, D' - 1)`, then there exists a constant `α` such
that for all `x ∈ Y`, `y ∈ G.distSphere x 2`, and `z ∈ G.distSphere x i ∩ G.distSphere y i`,
`(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard = α`. -/
lemma IsBipartiteDistanceRegularized.exists_const_inter_of_deltaScalar_eq_zero
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    (hd0 : deltaScalar G Y Y' i = 0) :
    ∃ α : ℕ, ∀ x ∈ Y, ∀ y ∈ G.distSphere x 2, ∀ z ∈ G.distSphere x i ∩ G.distSphere y i,
      (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard = α := by
  by_cases hp0 : pTwoI G Y Y' i = 0
  · obtain ⟨_, hemp⟩ := IsBipartiteDistanceRegularized.of_pTwoI_eq_zero hG hD hi1 hi2 hp0
    exact ⟨0, fun x hx y hy z hz ↦ by rw [hemp x hx y hy] at hz; exact False.elim hz⟩
  · have hp_pos : 0 < pTwoI G Y Y' i := Nat.pos_of_ne_zero hp0
    let num : ℕ := if Even i then
      cLeft G Y Y' i * (bLeft G Y Y' (i - 1) - 1)
    else
      cRight G Y Y' i * (bRight G Y Y' (i - 1) - 1)
    refine ⟨num / pTwoI G Y Y' i, fun x hx y hy z hz ↦ ?_⟩
    have hconst := (hG.const_g_iff_deltaScalar_eq_zero_all hD hi1 hi2 hx hz.1).mpr hd0
    have hzy : y ∈ G.distSphere z i := by
      have hyz_d : G.dist y z = i := hG.2.1.mem_distSphere_iff.mp hz.2
      exact hG.2.1.mem_distSphere_iff.mpr
        ((SimpleGraph.dist_comm (G := G) (u := z) (v := y)).trans hyz_d)
    have hyS : y ∈ G.distSphere x 2 ∩ G.distSphere z i := ⟨hy, hzy⟩
    have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
    have hS_card : (G.distSphere x 2 ∩ G.distSphere z i).ncard = pTwoI G Y Y' i :=
      hG.ncard_distSphere_two_inter_eq_pTwoI hD hi1 hiL hx hz.1
    have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz.1
    have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hxz
    have hi_le_z : i ≤ eccentVal G z := hzx ▸ (hG.2.2 z).dist_le_eccentVal x
    let U₁ : Set V := G.distSphere x 1 ∩ G.distSphere z (i - 1)
    have hU₁_card : U₁.ncard = cParam G z i := by
      have hset : U₁ = G.neighborSet x ∩ G.distSphere z (i - 1) := by
        ext u
        simp only [U₁, Set.mem_inter_iff, distSphere_one, mem_neighborSet,
          hG.2.1.mem_distSphere_iff]
      rw [hset, ← neighborSphereCount_def,
        (hG.2.2 z).cParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
    have hmul : pTwoI G Y Y' i *
        (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard = num := by
      have := Fintype.ofFinite V
      classical
      let Sfin : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
      let Ufin : Finset V := U₁.toFinset
      have hSfin : Sfin.card = pTwoI G Y Y' i := by
        dsimp only [Sfin]; rw [← Set.ncard_eq_toFinset_card', hS_card]
      have hUfin : Ufin.card = cParam G z i := by
        dsimp only [Ufin]; rw [← Set.ncard_eq_toFinset_card', hU₁_card]
      have hsum_y : ∀ y' ∈ Sfin,
          (G.distSphere x 1 ∩ G.distSphere y' 1 ∩ G.distSphere z (i - 1)).ncard =
            #(Ufin.filter fun u ↦ G.Adj u y') := by
        intro y' _
        have hset : G.distSphere x 1 ∩ G.distSphere y' 1 ∩ G.distSphere z (i - 1) =
            (Ufin.filter fun u ↦ G.Adj u y' : Set V) := by
          ext u
          simp only [Set.mem_inter_iff, distSphere_one, hG.2.1.mem_distSphere_iff,
            Finset.coe_filter, Set.mem_ofPred_eq, Ufin, U₁, Set.mem_toFinset]
          refine ⟨fun ⟨⟨hxu, hy'u⟩, hzu⟩ ↦ ⟨⟨hxu, hzu⟩, hy'u.symm⟩,
            fun ⟨⟨hxu, hzu⟩, huy'⟩ ↦ ⟨⟨hxu, huy'.symm⟩, hzu⟩⟩
        rw [hset, Set.ncard_coe_finset]
      have hU_S : ∀ u ∈ Ufin, #(Sfin.filter fun y' ↦ G.Adj u y') = bParam G z (i - 1) - 1 := by
        intro u hu
        have hu' : G.dist x u = 1 ∧ G.dist z u = i - 1 := by
          simpa [Ufin, U₁, hG.2.1.mem_distSphere_iff] using hu
        have hxu_adj : G.Adj x u := dist_eq_one_iff_adj.mp hu'.1
        have hle : i - 1 ≤ eccentVal G z := hu'.2 ▸ (hG.2.2 z).dist_le_eccentVal u
        have hb_eq : bParam G z (i - 1) = (G.neighborSet u ∩ G.distSphere z i).ncard := by
          rw [(hG.2.2 z).bParam_eq hle (hG.2.1.mem_distSphere_iff.mpr hu'.2),
            neighborSphereCount_def]
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub]
        have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere z i :=
          ⟨hxu_adj.symm, hG.2.1.mem_distSphere_iff.mpr hzx⟩
        have hset : ((G.neighborSet u ∩ G.distSphere z i) \ {x}) =
            (Sfin.filter fun y' ↦ G.Adj u y' : Set V) := by
          ext y'
          simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
            Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, Sfin, Set.mem_toFinset]
          refine ⟨fun ⟨⟨huy', hzy'⟩, hy'x⟩ ↦ ⟨⟨?_, hzy'⟩, huy'⟩,
            fun ⟨⟨hxy'2, hzy'⟩, huy'⟩ ↦ ⟨⟨huy', hzy'⟩, fun h ↦ by subst h; simp at hxy'2⟩⟩
          have htri : G.dist x y' ≤ G.dist x u + G.dist u y' := hG.2.1.dist_triangle
          have huy'_d : G.dist u y' = 1 := dist_eq_one_iff_adj.mpr huy'
          have hne1 : G.dist x y' ≠ 1 := fun h1 ↦ by
            have := hG.1.dist_ne_of_adj hG.2.1 x huy'; omega
          have hne0 : G.dist x y' ≠ 0 := fun h0 ↦ hy'x (hG.2.1.dist_eq_zero_iff.mp h0).symm
          omega
        have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
        rw [Set.ncard_singleton] at hsdiff
        rw [hb_eq, ← hsdiff, hset, Set.ncard_coe_finset]
      have htot : pTwoI G Y Y' i *
          (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard =
          cParam G z i * (bParam G z (i - 1) - 1) := by
        calc
          pTwoI G Y Y' i *
              (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard
              = Sfin.card *
                  (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard := by
                rw [hSfin]
          _ = ∑ y' ∈ Sfin,
                (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ y' ∈ Sfin, (G.distSphere x 1 ∩ G.distSphere y' 1 ∩ G.distSphere z (i - 1)).ncard :=
                Finset.sum_congr rfl fun y' hy' ↦
                  hconst y hyS y' (Set.mem_toFinset.mp hy')
          _ = ∑ y' ∈ Sfin, #(Ufin.filter fun u ↦ G.Adj u y') := Finset.sum_congr rfl hsum_y
          _ = ∑ u ∈ Ufin, #(Sfin.filter fun y' ↦ G.Adj u y') := by
                simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ = ∑ u ∈ Ufin, (bParam G z (i - 1) - 1) := Finset.sum_congr rfl hU_S
          _ = cParam G z i * (bParam G z (i - 1) - 1) := by
                rw [Finset.sum_const, smul_eq_mul, hUfin]
      rw [htot]
      dsimp only [num]
      split_ifs with hev
      · have hzY : z ∈ Y := ((hG.1.even_dist_iff hG.2.1 x z).mp (hxz.symm ▸ hev)).mp hx
        rw [hG.cLeft_eq hzY i, hG.bLeft_eq hzY (i - 1)]
      · have hzY' : z ∈ Y' := (hG.1.mem_or_mem z).resolve_left fun hzY ↦
          hev (hxz ▸ (hG.1.even_dist_iff hG.2.1 x z).mpr ⟨fun _ ↦ hzY, fun _ ↦ hx⟩)
        rw [hG.cRight_eq hzY' i, hG.bRight_eq hzY' (i - 1)]
    exact Nat.eq_div_of_mul_eq_right hp_pos.ne' hmul

/-- **Theorem `\ref{Ek}` (`(i) ↔ (iii)`)**: A `(Y, Y')`-bipartite distance-regularized graph
with `D ≥ 3` is `2`-`Y`-homogeneous if and only if `Δᵢ(Y) = 0` for all
`2 ≤ i ≤ min(D - 1, D' - 1)`. -/
theorem IsBipartiteDistanceRegularized.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') :
    IsTwoYHomogeneous G Y Y' ↔
      ∀ i : ℕ, 2 ≤ i → i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1) →
        deltaScalar G Y Y' i = 0 := by
  have hdiff := hG.eccentLeft_sub_eccentRight_le_one
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  constructor
  · intro hhom i hi1 hi2
    have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
    obtain ⟨α, hα⟩ := hhom.2 i (by omega) hiL
    obtain ⟨x, hx⟩ := hG.1.2.2.1
    have hix : i ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
    obtain ⟨z, hz⟩ := (hG.2.2 x).exists_dist_eq hix
    refine (hG.const_g_iff_deltaScalar_eq_zero_all hD hi1 hi2 hx hz).mp ?_
    intro y₁ hy₁ y₂ hy₂
    have hzy₁ : z ∈ G.distSphere y₁ i := by
      have hyz_d : G.dist z y₁ = i := hG.2.1.mem_distSphere_iff.mp hy₁.2
      exact hG.2.1.mem_distSphere_iff.mpr
        ((SimpleGraph.dist_comm (G := G) (u := y₁) (v := z)).trans hyz_d)
    have hzy₂ : z ∈ G.distSphere y₂ i := by
      have hyz_d : G.dist z y₂ = i := hG.2.1.mem_distSphere_iff.mp hy₂.2
      exact hG.2.1.mem_distSphere_iff.mpr
        ((SimpleGraph.dist_comm (G := G) (u := y₂) (v := z)).trans hyz_d)
    rw [hα x hx y₁ hy₁.1 z ⟨hz, hzy₁⟩, hα x hx y₂ hy₂.1 z ⟨hz, hzy₂⟩]
  · intro hd0
    refine ⟨hG.1, fun i hi1 hiL ↦ ?_⟩
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      exact ⟨1, fun x _ y _ z hz ↦ hG.ncard_inter_one_eq_one hz⟩
    · by_cases hiR : i ≤ eccentRight G Y Y' - 1
      · exact hG.exists_const_inter_of_deltaScalar_eq_zero hD (by omega) (le_min hiL hiR)
          (hd0 i (by omega) (le_min hiL hiR))
      · have hi_eq_R : i = eccentRight G Y Y' := by omega
        exact ⟨cLeft G Y Y' 2, fun x hx y hy z hz ↦
          hG.ncard_inter_eq_cLeft_two_of_eccentRight_eq hD hi_eq_R hx hy hz⟩

/-- **Theorem `\ref{Ekk}` (`(i) ↔ (iii)`)**: A `(Y, Y')`-bipartite distance-regularized graph
with `D ≥ 3` is almost `2`-`Y`-homogeneous if and only if `Δᵢ(Y) = 0` for all `2 ≤ i ≤ D - 2`. -/
theorem IsBipartiteDistanceRegularized.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') :
    IsAlmostTwoYHomogeneous G Y Y' ↔
      ∀ i : ℕ, 2 ≤ i → i ≤ eccentLeft G Y Y' - 2 → deltaScalar G Y Y' i = 0 := by
  have hdiff := hG.eccentLeft_sub_eccentRight_le_one
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  constructor
  · intro hhom i hi1 hi2
    have hi_min : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1) := by omega
    obtain ⟨α, hα⟩ := hhom.2 i (by omega) hi2
    obtain ⟨x, hx⟩ := hG.1.2.2.1
    have hix : i ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
    obtain ⟨z, hz⟩ := (hG.2.2 x).exists_dist_eq hix
    refine (hG.const_g_iff_deltaScalar_eq_zero_all hD hi1 hi_min hx hz).mp ?_
    intro y₁ hy₁ y₂ hy₂
    have hzy₁ : z ∈ G.distSphere y₁ i := by
      have hyz_d : G.dist z y₁ = i := hG.2.1.mem_distSphere_iff.mp hy₁.2
      exact hG.2.1.mem_distSphere_iff.mpr
        ((SimpleGraph.dist_comm (G := G) (u := y₁) (v := z)).trans hyz_d)
    have hzy₂ : z ∈ G.distSphere y₂ i := by
      have hyz_d : G.dist z y₂ = i := hG.2.1.mem_distSphere_iff.mp hy₂.2
      exact hG.2.1.mem_distSphere_iff.mpr
        ((SimpleGraph.dist_comm (G := G) (u := y₂) (v := z)).trans hyz_d)
    rw [hα x hx y₁ hy₁.1 z ⟨hz, hzy₁⟩, hα x hx y₂ hy₂.1 z ⟨hz, hzy₂⟩]
  · intro hd0
    refine ⟨hG.1, fun i hi1 hi2 ↦ ?_⟩
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      exact ⟨1, fun x _ y _ z hz ↦ hG.ncard_inter_one_eq_one hz⟩
    · have hi_min : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1) := by omega
      exact hG.exists_const_inter_of_deltaScalar_eq_zero hD (by omega) hi_min (hd0 i (by omega) hi2)

/-- **Theorem `\ref{Ek}` (`(iii) → (ii)`)**: If `G` is `2`-`Y`-homogeneous with `D ≥ 3`, then
for every `2 ≤ i ≤ D - 1`, there exist `x ∈ Y` and `y ∈ G.distSphere x 2` such that
`(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard` is independent of
`z ∈ G.distSphere x i ∩ G.distSphere y i`. -/
theorem IsBipartiteDistanceRegularized.exists_const_of_isTwoYHomogeneous
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    (hhom : IsTwoYHomogeneous G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ eccentLeft G Y Y' - 1) :
    ∃ x ∈ Y, ∃ y ∈ G.distSphere x 2,
      ∀ z₁ ∈ G.distSphere x i ∩ G.distSphere y i,
        ∀ z₂ ∈ G.distSphere x i ∩ G.distSphere y i,
          (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₁ (i - 1)).ncard =
            (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₂ (i - 1)).ncard := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  have h2x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  obtain ⟨y, hy⟩ := (hG.2.2 x).exists_dist_eq h2x
  obtain ⟨α, hα⟩ := hhom.2 i (by omega) hi2
  exact ⟨x, hx, y, hy, fun z₁ hz₁ z₂ hz₂ ↦
    (hα x hx y hy z₁ hz₁).trans (hα x hx y hy z₂ hz₂).symm⟩

/-- **Theorem `\ref{Ekk}` (`(iii) → (ii)`)**: If `G` is almost `2`-`Y`-homogeneous with `D ≥ 3`,
then for every `2 ≤ i ≤ D - 2`, there exist `x ∈ Y` and `y ∈ G.distSphere x 2` such that
`(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard` is independent of
`z ∈ G.distSphere x i ∩ G.distSphere y i`. -/
theorem IsBipartiteDistanceRegularized.exists_const_of_isAlmostTwoYHomogeneous
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    (hhom : IsAlmostTwoYHomogeneous G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ eccentLeft G Y Y' - 2) :
    ∃ x ∈ Y, ∃ y ∈ G.distSphere x 2,
      ∀ z₁ ∈ G.distSphere x i ∩ G.distSphere y i,
        ∀ z₂ ∈ G.distSphere x i ∩ G.distSphere y i,
          (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₁ (i - 1)).ncard =
            (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₂ (i - 1)).ncard := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  have h2x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  obtain ⟨y, hy⟩ := (hG.2.2 x).exists_dist_eq h2x
  obtain ⟨α, hα⟩ := hhom.2 i (by omega) hi2
  exact ⟨x, hx, y, hy, fun z₁ hz₁ z₂ hz₂ ↦
    (hα x hx y hy z₁ hz₁).trans (hα x hx y hy z₂ hz₂).symm⟩

private lemma ncard_distSphere_shift_two_eq
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (k : ℕ) {x₁ y₁ x₂ y₂ : V}
    (hx₁ : x₁ ∈ Y) (hy₁ : y₁ ∈ G.distSphere x₁ 2)
    (hx₂ : x₂ ∈ Y) (hy₂ : y₂ ∈ G.distSphere x₂ 2) :
    (G.distSphere x₁ (k + 2) ∩ G.distSphere y₁ k).ncard =
      (G.distSphere x₂ (k + 2) ∩ G.distSphere y₂ k).ncard := by
  classical
  have := Fintype.ofFinite V
  induction k with
  | zero =>
    have h0 : ∀ {x y : V}, y ∈ G.distSphere x 2 →
        (G.distSphere x 2 ∩ G.distSphere y 0).ncard = 1 := by
      intro x y hy
      have hset : G.distSphere x 2 ∩ G.distSphere y 0 = {y} := by
        ext z
        simp only [Set.mem_inter_iff, distSphere_zero, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hy, rfl⟩⟩
      rw [hset, Set.ncard_singleton]
    exact (h0 hy₁).trans (h0 hy₂).symm
  | succ k ih =>
    have hy_in : ∀ {x y : V}, x ∈ Y → y ∈ G.distSphere x 2 → y ∈ Y := by
      intro x y hx hy
      exact ((hG.1.even_dist_iff hG.2.1 x y).mp
        ((hG.2.1.mem_distSphere_iff.mp hy).symm ▸ (by decide : Even 2))).mp hx
    have hy₁Y := hy_in hx₁ hy₁
    have hy₂Y := hy_in hx₂ hy₂
    by_cases hk2 : k + 2 ≤ eccentLeft G Y Y'
    · have hk1 : k + 1 ≤ eccentLeft G Y Y' := by omega
      have hc_pos : 0 < cLeft G Y Y' (k + 1) := hG.pos_cLeft (by omega) hk1
      have hdc : ∀ {x y : V}, x ∈ Y → y ∈ Y → y ∈ G.distSphere x 2 →
          (G.distSphere x (k + 3) ∩ G.distSphere y (k + 1)).ncard * cLeft G Y Y' (k + 1) =
            (G.distSphere x (k + 2) ∩ G.distSphere y k).ncard * bLeft G Y Y' (k + 2) := by
        intro x y hx hyY hy
        have hx_reg := hG.2.2 x
        have hy_reg := hG.2.2 y
        have hxy_d : G.dist x y = 2 := hG.2.1.mem_distSphere_iff.mp hy
        have hk2_x : k + 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; exact hk2
        have hk1_y : k + 1 ≤ eccentVal G y := by rw [← hG.eccentLeft_eq hyY]; exact hk1
        let A : Finset V := (G.distSphere x (k + 2) ∩ G.distSphere y k).toFinset
        let B : Finset V := (G.distSphere x (k + 3) ∩ G.distSphere y (k + 1)).toFinset
        have hA_card : (G.distSphere x (k + 2) ∩ G.distSphere y k).ncard = A.card := by
          dsimp only [A]; rw [Set.ncard_eq_toFinset_card']
        have hB_card : (G.distSphere x (k + 3) ∩ G.distSphere y (k + 1)).ncard = B.card := by
          dsimp only [B]; rw [Set.ncard_eq_toFinset_card']
        have hA_deg : ∀ w ∈ A, #(B.filter fun u ↦ G.Adj w u) = bLeft G Y Y' (k + 2) := by
          intro w hw
          have hw' : G.dist x w = k + 2 ∧ G.dist y w = k := by
            simpa [A, hG.2.1.mem_distSphere_iff] using hw
          have hb_eq : bLeft G Y Y' (k + 2) =
              (G.neighborSet w ∩ G.distSphere x (k + 3)).ncard := by
            rw [hG.bLeft_eq hx, hx_reg.bParam_eq hk2_x (hG.2.1.mem_distSphere_iff.mpr hw'.1),
              neighborSphereCount_def]
          have hset : (G.neighborSet w ∩ G.distSphere x (k + 3)) =
              (B.filter fun u ↦ G.Adj w u : Set V) := by
            ext u
            simp only [Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
              Finset.coe_filter, Set.mem_ofPred_eq, B, Set.mem_toFinset]
            refine ⟨fun ⟨hwu, hxu⟩ ↦ ⟨⟨hxu, ?_⟩, hwu⟩, fun ⟨⟨hxu, _⟩, hwu⟩ ↦ ⟨hwu, hxu⟩⟩
            have htri1 : G.dist y u ≤ G.dist y w + G.dist w u := hG.2.1.dist_triangle
            have htri2 : G.dist x u ≤ G.dist x y + G.dist y u := hG.2.1.dist_triangle
            have hwu_d : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hwu
            omega
          rw [hb_eq, hset, Set.ncard_coe_finset]
        have hB_deg : ∀ u ∈ B, #(A.filter fun w ↦ G.Adj w u) = cLeft G Y Y' (k + 1) := by
          intro u hu
          have hu' : G.dist x u = k + 3 ∧ G.dist y u = k + 1 := by
            simpa [B, hG.2.1.mem_distSphere_iff] using hu
          have hc_eq : cLeft G Y Y' (k + 1) = (G.neighborSet u ∩ G.distSphere y k).ncard := by
            rw [hG.cLeft_eq hyY, hy_reg.cParam_eq hk1_y (hG.2.1.mem_distSphere_iff.mpr hu'.2),
              neighborSphereCount_def]
            rfl
          have hset : (G.neighborSet u ∩ G.distSphere y k) =
              (A.filter fun w ↦ G.Adj w u : Set V) := by
            ext w
            simp only [Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
              Finset.coe_filter, Set.mem_ofPred_eq, A, Set.mem_toFinset]
            refine ⟨fun ⟨huw, hyw⟩ ↦ ⟨⟨?_, hyw⟩, huw.symm⟩,
              fun ⟨⟨_, hyw⟩, hwu⟩ ↦ ⟨hwu.symm, hyw⟩⟩
            have htri1 : G.dist x w ≤ G.dist x y + G.dist y w := hG.2.1.dist_triangle
            have htri2 : G.dist x u ≤ G.dist x w + G.dist w u := hG.2.1.dist_triangle
            have hwu_d : G.dist w u = 1 := dist_eq_one_iff_adj.mpr huw.symm
            omega
          rw [hc_eq, hset, Set.ncard_coe_finset]
        rw [hA_card, hB_card]
        calc
          B.card * cLeft G Y Y' (k + 1) = ∑ u ∈ B, cLeft G Y Y' (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ u ∈ B, #(A.filter fun w ↦ G.Adj w u) :=
            Finset.sum_congr rfl fun u hu ↦ (hB_deg u hu).symm
          _ = ∑ w ∈ A, #(B.filter fun u ↦ G.Adj w u) := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ = ∑ w ∈ A, bLeft G Y Y' (k + 2) := Finset.sum_congr rfl hA_deg
          _ = A.card * bLeft G Y Y' (k + 2) := by rw [Finset.sum_const, smul_eq_mul]
      have h1 := hdc hx₁ hy₁Y hy₁
      have h2 := hdc hx₂ hy₂Y hy₂
      rw [ih] at h1
      exact Nat.eq_of_mul_eq_mul_right hc_pos (h1.trans h2.symm)
    · have hemp : ∀ {x y : V}, x ∈ Y → G.distSphere x (k + 3) ∩ G.distSphere y (k + 1) = ∅ := by
        intro x y hx
        ext u
        simp only [Set.mem_inter_iff, hG.2.1.mem_distSphere_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hxu _
        have hle := (hG.2.2 x).dist_le_eccentVal u
        rw [← hG.eccentLeft_eq hx] at hle
        omega
      rw [hemp hx₁, hemp hx₂]

private lemma ncard_distSphere_inter_eq
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (j : ℕ) {x₁ y₁ x₂ y₂ : V}
    (hx₁ : x₁ ∈ Y) (hy₁ : y₁ ∈ G.distSphere x₁ 2)
    (hx₂ : x₂ ∈ Y) (hy₂ : y₂ ∈ G.distSphere x₂ 2) :
    (G.distSphere x₁ j ∩ G.distSphere y₁ j).ncard =
      (G.distSphere x₂ j ∩ G.distSphere y₂ j).ncard := by
  classical
  have := Fintype.ofFinite V
  match j with
  | 0 =>
    have hemp : ∀ {x y : V}, y ∈ G.distSphere x 2 →
        G.distSphere x 0 ∩ G.distSphere y 0 = ∅ := by
      intro x y hy
      have hxy : G.dist x y = 2 := hG.2.1.mem_distSphere_iff.mp hy
      ext z
      simp only [Set.mem_inter_iff, distSphere_zero, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl rfl
      simp at hxy
    rw [hemp hy₁, hemp hy₂]
  | 1 =>
    have hc2_eq : ∀ {x y : V}, x ∈ Y → y ∈ G.distSphere x 2 →
        (G.distSphere x 1 ∩ G.distSphere y 1).ncard = cLeft G Y Y' 2 := by
      intro x y hx hy
      have hxy : G.dist x y = 2 := hG.2.1.mem_distSphere_iff.mp hy
      have h2x : 2 ≤ eccentVal G x := hxy ▸ (hG.2.2 x).dist_le_eccentVal y
      have hset : G.distSphere x 1 ∩ G.distSphere y 1 =
          G.neighborSet y ∩ G.distSphere x 1 := by
        ext u; simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet]; tauto
      rw [hset, ← neighborSphereCount_def, ← (hG.2.2 x).cParam_eq h2x hy, hG.cLeft_eq hx]
    exact (hc2_eq hx₁ hy₁).trans (hc2_eq hx₂ hy₂).symm
  | k + 2 =>
    have hsplit : ∀ {x y : V}, x ∈ Y → y ∈ G.distSphere x 2 →
        y ∈ Y ∧ x ∈ G.distSphere y 2 ∧
        (G.distSphere x (k + 2)).ncard =
          (G.distSphere x (k + 2) ∩ G.distSphere y k).ncard +
          (G.distSphere x (k + 2) ∩ G.distSphere y (k + 2)).ncard +
          (G.distSphere x (k + 2) ∩ G.distSphere y (k + 4)).ncard := by
      intro x y hx hy
      have hxy : G.dist x y = 2 := hG.2.1.mem_distSphere_iff.mp hy
      have hyx : G.dist y x = 2 := (dist_comm (u := y) (v := x)).trans hxy
      have hyY : y ∈ Y := ((hG.1.even_dist_iff hG.2.1 x y).mp
        (hxy.symm ▸ (by decide : Even 2))).mp hx
      let S₁ := G.distSphere x (k + 2) ∩ G.distSphere y k
      let S₂ := G.distSphere x (k + 2) ∩ G.distSphere y (k + 2)
      let S₃ := G.distSphere x (k + 2) ∩ G.distSphere y (k + 4)
      have hdisj23 : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun z hz2 hz3 ↦ by
        simp only [S₂, S₃, Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz2 hz3; omega
      have hdisj123 : Disjoint S₁ (S₂ ∪ S₃) := Set.disjoint_left.mpr fun z hz1 hz23 ↦ by
        simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_inter_iff,
          hG.2.1.mem_distSphere_iff] at hz1 hz23
        omega
      have hunion : G.distSphere x (k + 2) = S₁ ∪ (S₂ ∪ S₃) := by
        ext z
        simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_inter_iff, hG.2.1.mem_distSphere_iff]
        refine ⟨fun hxz ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
        have htri1 : G.dist y z ≤ G.dist y x + G.dist x z := hG.2.1.dist_triangle
        have htri2 : G.dist x z ≤ G.dist x y + G.dist y z := hG.2.1.dist_triangle
        have hpar : Even (G.dist x z) ↔ Even (G.dist y z) := by
          rw [hG.1.even_dist_iff hG.2.1 x z, hG.1.even_dist_iff hG.2.1 y z]
          simp [hx, hyY]
        rcases Nat.even_or_odd (G.dist x z) with ⟨m₁, hm₁⟩ | ⟨m₁, hm₁⟩
        · obtain ⟨m₂, hm₂⟩ := hpar.mp ⟨m₁, hm₁⟩
          omega
        · have hodd_y : Odd (G.dist y z) := by
            rcases Nat.even_or_odd (G.dist y z) with hev_y | hodd_y
            · have ⟨m₂, hm₂⟩ := hpar.mpr hev_y; omega
            · exact hodd_y
          obtain ⟨m₂, hm₂⟩ := hodd_y
          omega
      refine ⟨hyY, hG.2.1.mem_distSphere_iff.mpr hyx, ?_⟩
      conv_lhs => rw [hunion]
      rw [Set.ncard_union_eq hdisj123 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj23 (Set.toFinite _) (Set.toFinite _), add_assoc]
    obtain ⟨hy₁Y, hx₁_y₁, hsp₁⟩ := hsplit hx₁ hy₁
    obtain ⟨hy₂Y, hx₂_y₂, hsp₂⟩ := hsplit hx₂ hy₂
    have hsph_eq : (G.distSphere x₁ (k + 2)).ncard = (G.distSphere x₂ (k + 2)).ncard :=
      (hG.2.2 x₁).ncard_distSphere_eq_of_params_le (hG.2.2 x₂)
        (fun m _ ↦ by rw [← hG.bLeft_eq hx₁, ← hG.bLeft_eq hx₂])
        (fun m _ ↦ by rw [← hG.cLeft_eq hx₁, ← hG.cLeft_eq hx₂]) le_rfl
    have hlow := ncard_distSphere_shift_two_eq hG k hx₁ hy₁ hx₂ hy₂
    have hhigh : (G.distSphere x₁ (k + 2) ∩ G.distSphere y₁ (k + 4)).ncard =
        (G.distSphere x₂ (k + 2) ∩ G.distSphere y₂ (k + 4)).ncard := by
      simpa only [Set.inter_comm] using
        ncard_distSphere_shift_two_eq hG (k + 2) hy₁Y hx₁_y₁ hy₂Y hx₂_y₂
    omega

private lemma moments_inter_eq_of_prev_const
    (hG : IsBipartiteDistanceRegularized G Y Y')
    {i : ℕ} (hi : 2 ≤ i)
    {γ : ℕ}
    (hprev : ∀ x ∈ Y, ∀ y ∈ G.distSphere x 2,
      ∀ w ∈ G.distSphere x (i - 2) ∩ G.distSphere y (i - 2),
        (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere w (i - 1)).ncard = γ)
    {x₁ y₁ x₂ y₂ : V}
    (hx₁ : x₁ ∈ Y) (hy₁ : y₁ ∈ G.distSphere x₁ 2)
    (hx₂ : x₂ ∈ Y) (hy₂ : y₂ ∈ G.distSphere x₂ 2)
    {S₁ S₂ : Finset V}
    (hS₁ : (S₁ : Set V) = G.distSphere x₁ i ∩ G.distSphere y₁ i)
    (hS₂ : (S₂ : Set V) = G.distSphere x₂ i ∩ G.distSphere y₂ i) :
    (∑ z ∈ S₁,
      (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard) =
    (∑ z ∈ S₂,
      (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard) ∧
    (∑ z ∈ S₁,
      ((G.distSphere x₁ 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard : ℤ) ^ 2) =
    (∑ z ∈ S₂,
      ((G.distSphere x₂ 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard : ℤ) ^ 2) := by
  classical
  have := Fintype.ofFinite V
  have hS₁_eq : S₁ = (G.distSphere x₁ i ∩ G.distSphere y₁ i).toFinset := by
    ext z; simp [← Finset.mem_coe, hS₁]
  have hS₂_eq : S₂ = (G.distSphere x₂ i ∩ G.distSphere y₂ i).toFinset := by
    ext z; simp [← Finset.mem_coe, hS₂]
  rw [hS₁_eq, hS₂_eq]
  obtain ⟨u₀, hu₀Y'⟩ := hG.1.2.2.2
  have hcell : ∀ {x y u : V}, u ∈ G.distSphere x 1 ∩ G.distSphere y 1 →
      (∀ z ∈ G.distSphere u (i - 1),
        (z ∈ G.distSphere x (i - 2) ∨ z ∈ G.distSphere x i) ∧
        (z ∈ G.distSphere y (i - 2) ∨ z ∈ G.distSphere y i)) ∧
      G.distSphere x i ∩ G.distSphere y (i - 2) ⊆ G.distSphere u (i - 1) ∧
      G.distSphere x (i - 2) ∩ G.distSphere y i ⊆ G.distSphere u (i - 1) := by
    intro x y u hu
    have hxu : G.Adj x u := by simpa [distSphere_one] using hu.1
    have hyu : G.Adj y u := by simpa [distSphere_one] using hu.2
    have hxu_d : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hxu
    have hyu_d : G.dist y u = 1 := dist_eq_one_iff_adj.mpr hyu
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have huz : G.dist u z = i - 1 := hG.2.1.mem_distSphere_iff.mp hz
      simp only [hG.2.1.mem_distSphere_iff]
      have htri_x1 : G.dist x z ≤ G.dist x u + G.dist u z := hG.2.1.dist_triangle
      have htri_x2 : G.dist u z ≤ G.dist u x + G.dist x z := hG.2.1.dist_triangle
      have hux_d : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu.symm
      have hne_x : G.dist z x ≠ G.dist z u := hG.1.dist_ne_of_adj hG.2.1 z hxu
      rw [dist_comm (u := z) (v := x), dist_comm (u := z) (v := u)] at hne_x
      have htri_y1 : G.dist y z ≤ G.dist y u + G.dist u z := hG.2.1.dist_triangle
      have htri_y2 : G.dist u z ≤ G.dist u y + G.dist y z := hG.2.1.dist_triangle
      have huy_d : G.dist u y = 1 := dist_eq_one_iff_adj.mpr hyu.symm
      have hne_y : G.dist z y ≠ G.dist z u := hG.1.dist_ne_of_adj hG.2.1 z hyu
      rw [dist_comm (u := z) (v := y), dist_comm (u := z) (v := u)] at hne_y
      exact ⟨by omega, by omega⟩
    · simp only [Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz ⊢
      have htri1 : G.dist x z ≤ G.dist x u + G.dist u z := hG.2.1.dist_triangle
      have htri2 : G.dist u z ≤ G.dist u y + G.dist y z := hG.2.1.dist_triangle
      have huy_d : G.dist u y = 1 := dist_eq_one_iff_adj.mpr hyu.symm
      omega
    · simp only [Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz ⊢
      have htri1 : G.dist y z ≤ G.dist y u + G.dist u z := hG.2.1.dist_triangle
      have htri2 : G.dist u z ≤ G.dist u x + G.dist x z := hG.2.1.dist_triangle
      have hux_d : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu.symm
      omega
  have hrel : ∀ {x y : V}, x ∈ Y → y ∈ G.distSphere x 2 →
      let U := (G.distSphere x 1 ∩ G.distSphere y 1).toFinset
      let W := (G.distSphere x (i - 2) ∩ G.distSphere y (i - 2)).toFinset
      let L₁ := (G.distSphere x i ∩ G.distSphere y (i - 2)).toFinset
      let L₂ := (G.distSphere x (i - 2) ∩ G.distSphere y i).toFinset
      let Z := (G.distSphere x i ∩ G.distSphere y i).toFinset
      let f : V → ℕ := fun z ↦
        (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard
      U.card = cLeft G Y Y' 2 ∧
      U.card * (G.distSphere u₀ (i - 1)).ncard =
        W.card * γ + U.card * L₁.card + U.card * L₂.card + ∑ z ∈ Z, f z ∧
      (∑ p ∈ U.offDiag, (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard) =
        W.card * (γ * (γ - 1)) + U.offDiag.card * L₁.card + U.offDiag.card * L₂.card +
          ∑ z ∈ Z, f z * (f z - 1) := by
    intro x y hx hy
    let U := (G.distSphere x 1 ∩ G.distSphere y 1).toFinset
    let W := (G.distSphere x (i - 2) ∩ G.distSphere y (i - 2)).toFinset
    let L₁ := (G.distSphere x i ∩ G.distSphere y (i - 2)).toFinset
    let L₂ := (G.distSphere x (i - 2) ∩ G.distSphere y i).toFinset
    let Z := (G.distSphere x i ∩ G.distSphere y i).toFinset
    let f : V → ℕ := fun z ↦
      (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard
    have hxy : G.dist x y = 2 := hG.2.1.mem_distSphere_iff.mp hy
    have h2x : 2 ≤ eccentVal G x := hxy ▸ (hG.2.2 x).dist_le_eccentVal y
    have hU_card : U.card = cLeft G Y Y' 2 := by
      have hset : G.distSphere x 1 ∩ G.distSphere y 1 = G.neighborSet y ∩ G.distSphere x 1 := by
        ext u; simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet]; tauto
      dsimp only [U]
      rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
        ← (hG.2.2 x).cParam_eq h2x hy, hG.cLeft_eq hx]
    have hsymm_sph : ∀ u z : V, z ∈ G.distSphere u (i - 1) ↔ u ∈ G.distSphere z (i - 1) := by
      intro u z
      simp only [hG.2.1.mem_distSphere_iff, dist_comm]
    have hf_U : ∀ v : V,
        (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere v (i - 1)).ncard =
          #(U.filter fun u ↦ v ∈ G.distSphere u (i - 1)) := by
      intro v
      have hset : G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere v (i - 1) =
          (U.filter fun u ↦ v ∈ G.distSphere u (i - 1) : Set V) := by
        ext u
        simp only [Set.mem_inter_iff, Finset.coe_filter, Set.mem_ofPred_eq, U, Set.mem_toFinset,
          hsymm_sph]
      rw [hset, Set.ncard_coe_finset]
    have hd_12 : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [L₁, L₂, Set.mem_toFinset, Set.mem_inter_iff,
        hG.2.1.mem_distSphere_iff] at hz1 hz2
      omega
    have hu_split : ∀ u ∈ U, (G.distSphere u (i - 1)).ncard =
        #(W.filter fun w ↦ w ∈ G.distSphere u (i - 1)) + L₁.card + L₂.card +
          #(Z.filter fun z ↦ z ∈ G.distSphere u (i - 1)) := by
      intro u hu
      obtain ⟨hfour, hsub1, hsub2⟩ := hcell (Set.mem_toFinset.mp hu)
      let Fw := W.filter fun w ↦ w ∈ G.distSphere u (i - 1)
      let Fz := Z.filter fun z ↦ z ∈ G.distSphere u (i - 1)
      have hd_z : Disjoint (L₁ ∪ L₂) Fz := Finset.disjoint_left.mpr fun z hz12 hzz ↦ by
        simp only [L₁, L₂, Fz, Z, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
          Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz12 hzz
        rcases hz12 with h1 | h2 <;> omega
      have hd_w : Disjoint Fw ((L₁ ∪ L₂) ∪ Fz) := Finset.disjoint_left.mpr fun z hzw hrest ↦ by
        simp only [Fw, W, L₁, L₂, Fz, Z, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
          Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hzw hrest
        rcases hrest with (h1 | h2) | h3 <;> omega
      have hunion : (G.distSphere u (i - 1)).toFinset = Fw ∪ ((L₁ ∪ L₂) ∪ Fz) := by
        ext z
        simp only [Fw, W, L₁, L₂, Fz, Z, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
          Set.mem_inter_iff]
        refine ⟨fun hz ↦ ?_, ?_⟩
        · rcases hfour z hz with ⟨hx1 | hx2, hy1 | hy2⟩
          · exact Or.inl ⟨⟨hx1, hy1⟩, hz⟩
          · exact Or.inr (Or.inl (Or.inr ⟨hx1, hy2⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨hx2, hy1⟩))
          · exact Or.inr (Or.inr ⟨⟨hx2, hy2⟩, hz⟩)
        · rintro (⟨_, hz⟩ | (hz | hz) | ⟨_, hz⟩)
          exacts [hz, hsub1 hz, hsub2 hz, hz]
      rw [Set.ncard_eq_toFinset_card', hunion, Finset.card_union_of_disjoint hd_w,
        Finset.card_union_of_disjoint hd_z, Finset.card_union_of_disjoint hd_12]
      dsimp only [Fw, Fz]; omega
    have hu_sph_eq : ∀ u ∈ U, (G.distSphere u (i - 1)).ncard =
        (G.distSphere u₀ (i - 1)).ncard := by
      intro u hu
      have hxu : G.Adj x u := by
        simpa [U, distSphere_one] using (Set.mem_toFinset.mp hu).1
      have huY' : u ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hxu
      exact (hG.2.2 u).ncard_distSphere_eq_of_params_le (hG.2.2 u₀)
        (fun m _ ↦ by rw [← hG.bRight_eq huY', ← hG.bRight_eq hu₀Y'])
        (fun m _ ↦ by rw [← hG.cRight_eq huY', ← hG.cRight_eq hu₀Y']) le_rfl
    have hW_sum1 : ∑ u ∈ U, #(W.filter fun w ↦ w ∈ G.distSphere u (i - 1)) = W.card * γ := by
      calc
        ∑ u ∈ U, #(W.filter fun w ↦ w ∈ G.distSphere u (i - 1))
            = ∑ w ∈ W, #(U.filter fun u ↦ w ∈ G.distSphere u (i - 1)) := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ w ∈ W, γ := Finset.sum_congr rfl fun w hw ↦ by
              rw [← hf_U w]; exact hprev x hx y hy w (Set.mem_toFinset.mp hw)
        _ = W.card * γ := by rw [Finset.sum_const, smul_eq_mul]
    have hZ_sum1 : ∑ u ∈ U, #(Z.filter fun z ↦ z ∈ G.distSphere u (i - 1)) = ∑ z ∈ Z, f z := by
      calc
        ∑ u ∈ U, #(Z.filter fun z ↦ z ∈ G.distSphere u (i - 1))
            = ∑ z ∈ Z, #(U.filter fun u ↦ z ∈ G.distSphere u (i - 1)) := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ z ∈ Z, f z := Finset.sum_congr rfl fun z _ ↦ (hf_U z).symm
    have hmom1 : U.card * (G.distSphere u₀ (i - 1)).ncard =
        W.card * γ + U.card * L₁.card + U.card * L₂.card + ∑ z ∈ Z, f z := by
      calc
        U.card * (G.distSphere u₀ (i - 1)).ncard
            = ∑ u ∈ U, (G.distSphere u₀ (i - 1)).ncard := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ u ∈ U, (G.distSphere u (i - 1)).ncard :=
              Finset.sum_congr rfl fun u hu ↦ (hu_sph_eq u hu).symm
        _ = ∑ u ∈ U, (#(W.filter fun w ↦ w ∈ G.distSphere u (i - 1)) + L₁.card + L₂.card +
              #(Z.filter fun z ↦ z ∈ G.distSphere u (i - 1))) :=
              Finset.sum_congr rfl hu_split
        _ = W.card * γ + U.card * L₁.card + U.card * L₂.card + ∑ z ∈ Z, f z := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW_sum1, hZ_sum1]
    have hp_split : ∀ p ∈ U.offDiag,
        (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard =
        #(W.filter fun w ↦ w ∈ G.distSphere p.1 (i - 1) ∧ w ∈ G.distSphere p.2 (i - 1)) +
          L₁.card + L₂.card +
          #(Z.filter fun z ↦ z ∈ G.distSphere p.1 (i - 1) ∧ z ∈ G.distSphere p.2 (i - 1)) := by
      intro p hp
      obtain ⟨hu1, hu2, _⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨hfour1, hsub1_1, hsub2_1⟩ := hcell (Set.mem_toFinset.mp hu1)
      obtain ⟨_, hsub1_2, hsub2_2⟩ := hcell (Set.mem_toFinset.mp hu2)
      let Fw := W.filter fun w ↦ w ∈ G.distSphere p.1 (i - 1) ∧ w ∈ G.distSphere p.2 (i - 1)
      let Fz := Z.filter fun z ↦ z ∈ G.distSphere p.1 (i - 1) ∧ z ∈ G.distSphere p.2 (i - 1)
      have hd_z : Disjoint (L₁ ∪ L₂) Fz := Finset.disjoint_left.mpr fun z hz12 hzz ↦ by
        simp only [L₁, L₂, Fz, Z, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
          Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hz12 hzz
        rcases hz12 with h1 | h2 <;> omega
      have hd_w : Disjoint Fw ((L₁ ∪ L₂) ∪ Fz) := Finset.disjoint_left.mpr fun z hzw hrest ↦ by
        simp only [Fw, W, L₁, L₂, Fz, Z, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
          Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hzw hrest
        rcases hrest with (h1 | h2) | h3 <;> omega
      have hunion : (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).toFinset =
          Fw ∪ ((L₁ ∪ L₂) ∪ Fz) := by
        ext z
        simp only [Fw, W, L₁, L₂, Fz, Z, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
          Set.mem_inter_iff]
        refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, ?_⟩
        · rcases hfour1 z hz1 with ⟨hx1 | hx2, hy1 | hy2⟩
          · exact Or.inl ⟨⟨hx1, hy1⟩, hz1, hz2⟩
          · exact Or.inr (Or.inl (Or.inr ⟨hx1, hy2⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨hx2, hy1⟩))
          · exact Or.inr (Or.inr ⟨⟨hx2, hy2⟩, hz1, hz2⟩)
        · rintro (⟨_, hz1, hz2⟩ | (hz | hz) | ⟨_, hz1, hz2⟩)
          exacts [⟨hz1, hz2⟩, ⟨hsub1_1 hz, hsub1_2 hz⟩, ⟨hsub2_1 hz, hsub2_2 hz⟩, ⟨hz1, hz2⟩]
      rw [Set.ncard_eq_toFinset_card', hunion, Finset.card_union_of_disjoint hd_w,
        Finset.card_union_of_disjoint hd_z, Finset.card_union_of_disjoint hd_12]
      dsimp only [Fw, Fz]; omega
    have hoff_swap : ∀ S : Finset V,
        (∑ p ∈ U.offDiag, #(S.filter fun v ↦
          v ∈ G.distSphere p.1 (i - 1) ∧ v ∈ G.distSphere p.2 (i - 1))) =
        ∑ v ∈ S, #(U.filter fun u ↦ v ∈ G.distSphere u (i - 1)) *
          (#(U.filter fun u ↦ v ∈ G.distSphere u (i - 1)) - 1) := by
      intro S
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.card_filter]
      have hset : (U.offDiag.filter fun p ↦
          v ∈ G.distSphere p.1 (i - 1) ∧ v ∈ G.distSphere p.2 (i - 1)) =
          (U.filter fun u ↦ v ∈ G.distSphere u (i - 1)).offDiag := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        tauto
      rw [hset, Finset.offDiag_card, Nat.mul_sub_one, Finset.card_filter]
    have hmom2 :
        (∑ p ∈ U.offDiag, (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard) =
        W.card * (γ * (γ - 1)) + U.offDiag.card * L₁.card + U.offDiag.card * L₂.card +
          ∑ z ∈ Z, f z * (f z - 1) := by
      rw [Finset.sum_congr rfl hp_split]
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hoff_swap W, hoff_swap Z]
      have hW_off : ∑ w ∈ W, #(U.filter fun u ↦ w ∈ G.distSphere u (i - 1)) *
          (#(U.filter fun u ↦ w ∈ G.distSphere u (i - 1)) - 1) = W.card * (γ * (γ - 1)) := by
        have hcongr : ∀ w ∈ W, #(U.filter fun u ↦ w ∈ G.distSphere u (i - 1)) *
            (#(U.filter fun u ↦ w ∈ G.distSphere u (i - 1)) - 1) = γ * (γ - 1) := by
          intro w hw
          rw [← hf_U w, hprev x hx y hy w (Set.mem_toFinset.mp hw)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
      have hZ_off : ∑ z ∈ Z, #(U.filter fun u ↦ z ∈ G.distSphere u (i - 1)) *
          (#(U.filter fun u ↦ z ∈ G.distSphere u (i - 1)) - 1) =
          ∑ z ∈ Z, f z * (f z - 1) :=
        Finset.sum_congr rfl fun z _ ↦ by rw [← hf_U z]
      rw [hW_off, hZ_off]
    exact ⟨hU_card, hmom1, hmom2⟩
  obtain ⟨hU₁_c, hmom1_1, hmom2_1⟩ := hrel hx₁ hy₁
  obtain ⟨hU₂_c, hmom1_2, hmom2_2⟩ := hrel hx₂ hy₂
  dsimp only at hU₁_c hmom1_1 hmom2_1 hU₂_c hmom1_2 hmom2_2
  have hW_eq : (G.distSphere x₁ (i - 2) ∩ G.distSphere y₁ (i - 2)).toFinset.card =
      (G.distSphere x₂ (i - 2) ∩ G.distSphere y₂ (i - 2)).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
    exact ncard_distSphere_inter_eq hG (i - 2) hx₁ hy₁ hx₂ hy₂
  have hL₁_eq : (G.distSphere x₁ i ∩ G.distSphere y₁ (i - 2)).toFinset.card =
      (G.distSphere x₂ i ∩ G.distSphere y₂ (i - 2)).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
    have hsub : i - 2 + 2 = i := by omega
    simpa only [hsub] using ncard_distSphere_shift_two_eq hG (i - 2) hx₁ hy₁ hx₂ hy₂
  have hL₂_eq : (G.distSphere x₁ (i - 2) ∩ G.distSphere y₁ i).toFinset.card =
      (G.distSphere x₂ (i - 2) ∩ G.distSphere y₂ i).toFinset.card := by
    have hy₁Y : y₁ ∈ Y := ((hG.1.even_dist_iff hG.2.1 x₁ y₁).mp
      ((hG.2.1.mem_distSphere_iff.mp hy₁).symm ▸ (by decide : Even 2))).mp hx₁
    have hy₂Y : y₂ ∈ Y := ((hG.1.even_dist_iff hG.2.1 x₂ y₂).mp
      ((hG.2.1.mem_distSphere_iff.mp hy₂).symm ▸ (by decide : Even 2))).mp hx₂
    have hx₁_y₁ : x₁ ∈ G.distSphere y₁ 2 := hG.2.1.mem_distSphere_iff.mpr
      ((dist_comm (u := y₁) (v := x₁)).trans (hG.2.1.mem_distSphere_iff.mp hy₁))
    have hx₂_y₂ : x₂ ∈ G.distSphere y₂ 2 := hG.2.1.mem_distSphere_iff.mpr
      ((dist_comm (u := y₂) (v := x₂)).trans (hG.2.1.mem_distSphere_iff.mp hy₂))
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
      Set.inter_comm (G.distSphere x₁ (i - 2)), Set.inter_comm (G.distSphere x₂ (i - 2))]
    have hsub : i - 2 + 2 = i := by omega
    simpa only [hsub] using ncard_distSphere_shift_two_eq hG (i - 2) hy₁Y hx₁_y₁ hy₂Y hx₂_y₂
  have hU_eq : (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1).toFinset.card =
      (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1).toFinset.card := hU₁_c.trans hU₂_c.symm
  have hsum1_eq :
      (∑ z ∈ (G.distSphere x₁ i ∩ G.distSphere y₁ i).toFinset,
        (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard) =
      (∑ z ∈ (G.distSphere x₂ i ∩ G.distSphere y₂ i).toFinset,
        (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard) := by
    rw [hU_eq, hW_eq, hL₁_eq, hL₂_eq] at hmom1_1
    omega
  have hoff_card_eq : (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1).toFinset.offDiag.card =
      (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1).toFinset.offDiag.card := by
    rw [Finset.offDiag_card, Finset.offDiag_card, hU_eq]
  have hoff_lhs_eq :
      (∑ p ∈ (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1).toFinset.offDiag,
        (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard) =
      (∑ p ∈ (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1).toFinset.offDiag,
        (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard) := by
    have hp_pair : ∀ {x y : V}, x ∈ Y →
        ∀ p ∈ (G.distSphere x 1 ∩ G.distSphere y 1).toFinset.offDiag,
          p.1 ∈ Y' ∧ p.2 ∈ G.distSphere p.1 2 := by
      intro x y hx p hp
      obtain ⟨hu1, hu2, hne⟩ := Finset.mem_offDiag.mp hp
      have hxu1 : G.Adj x p.1 := by simpa [distSphere_one] using (Set.mem_toFinset.mp hu1).1
      have hxu2 : G.Adj x p.2 := by simpa [distSphere_one] using (Set.mem_toFinset.mp hu2).1
      have hp1Y' : p.1 ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hxu1
      have hp2Y' : p.2 ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hxu2
      refine ⟨hp1Y', hG.2.1.mem_distSphere_iff.mpr ?_⟩
      have htri : G.dist p.1 p.2 ≤ G.dist p.1 x + G.dist x p.2 := hG.2.1.dist_triangle
      have hd1 : G.dist p.1 x = 1 := dist_eq_one_iff_adj.mpr hxu1.symm
      have hd2 : G.dist x p.2 = 1 := dist_eq_one_iff_adj.mpr hxu2
      have hne0 : G.dist p.1 p.2 ≠ 0 := fun h0 ↦ hne (hG.2.1.dist_eq_zero_iff.mp h0)
      have hne1 : G.dist p.1 p.2 ≠ 1 := fun h1 ↦
        hG.1.notMem_left_of_mem_right hp1Y'
          (hG.1.mem_left_of_mem_right_of_adj hp2Y' (dist_eq_one_iff_adj.mp h1).symm)
      omega
    by_cases hne : (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1).toFinset.offDiag.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨hp₀1, hp₀2⟩ := hp_pair hx₁ p₀ hp₀
      have hc1 : ∀ p ∈ (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1).toFinset.offDiag,
          (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard =
            (G.distSphere p₀.1 (i - 1) ∩ G.distSphere p₀.2 (i - 1)).ncard := fun p hp ↦
        ncard_distSphere_inter_eq hG.symm (i - 1)
          (hp_pair hx₁ p hp).1 (hp_pair hx₁ p hp).2 hp₀1 hp₀2
      have hc2 : ∀ p ∈ (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1).toFinset.offDiag,
          (G.distSphere p.1 (i - 1) ∩ G.distSphere p.2 (i - 1)).ncard =
            (G.distSphere p₀.1 (i - 1) ∩ G.distSphere p₀.2 (i - 1)).ncard := fun p hp ↦
        ncard_distSphere_inter_eq hG.symm (i - 1)
          (hp_pair hx₂ p hp).1 (hp_pair hx₂ p hp).2 hp₀1 hp₀2
      rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, hoff_card_eq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1).toFinset.offDiag.card = 0 := by
        rw [← hoff_card_eq, hne, Finset.card_empty]
      rw [hne, Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
  have hsum_off_eq :
      (∑ z ∈ (G.distSphere x₁ i ∩ G.distSphere y₁ i).toFinset,
        (G.distSphere x₁ 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard *
          ((G.distSphere x₁ 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard - 1)) =
      (∑ z ∈ (G.distSphere x₂ i ∩ G.distSphere y₂ i).toFinset,
        (G.distSphere x₂ 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard *
          ((G.distSphere x₂ 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard - 1)) := by
    rw [hoff_lhs_eq, hW_eq, hoff_card_eq, hL₁_eq, hL₂_eq] at hmom2_1
    omega
  refine ⟨hsum1_eq, ?_⟩
  have hsq_nat : ∀ m : ℕ, (m : ℤ) ^ 2 = ((m * (m - 1) : ℕ) : ℤ) + (m : ℤ) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.cast_mul, Nat.cast_sub hm]; push_cast; ring
  simp_rw [hsq_nat, Finset.sum_add_distrib, ← Nat.cast_sum, hsum_off_eq, hsum1_eq]

/-- For any upper bound `m ≤ min(D - 1, D' - 1)` in a `(Y, Y')`-bipartite distance-regularized
graph with `D ≥ 3`, if for every `2 ≤ i ≤ m` there exist `x₀ ∈ Y` and `y₀ ∈ G.distSphere x₀ 2`
such that `(G.distSphere x₀ 1 ∩ G.distSphere y₀ 1 ∩ G.distSphere z (i - 1)).ncard` is independent
of `z ∈ G.distSphere x₀ i ∩ G.distSphere y₀ i`, then `Δᵢ(Y) = 0` for all `2 ≤ i ≤ m`. -/
theorem IsBipartiteDistanceRegularized.forall_deltaScalar_eq_zero_of_exists_const
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {m : ℕ} (hm : m ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    (hex : ∀ i : ℕ, 2 ≤ i → i ≤ m →
      ∃ x₀ ∈ Y, ∃ y₀ ∈ G.distSphere x₀ 2,
        ∀ z₁ ∈ G.distSphere x₀ i ∩ G.distSphere y₀ i,
          ∀ z₂ ∈ G.distSphere x₀ i ∩ G.distSphere y₀ i,
            (G.distSphere x₀ 1 ∩ G.distSphere y₀ 1 ∩ G.distSphere z₁ (i - 1)).ncard =
              (G.distSphere x₀ 1 ∩ G.distSphere y₀ 1 ∩ G.distSphere z₂ (i - 1)).ncard) :
    ∀ i : ℕ, 2 ≤ i → i ≤ m → deltaScalar G Y Y' i = 0 := by
  classical
  have := Fintype.ofFinite V
  intro i
  refine Nat.strong_induction_on i fun i ih hi1 hi2 ↦ ?_
  have himin : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1) := le_trans hi2 hm
  by_cases hp0 : pTwoI G Y Y' i = 0
  · exact (IsBipartiteDistanceRegularized.of_pTwoI_eq_zero hG hD hi1 himin hp0).1
  · have hp_pos : 0 < pTwoI G Y Y' i := Nat.pos_of_ne_zero hp0
    have hU_card_of : ∀ {x y : V}, x ∈ Y → y ∈ G.distSphere x 2 →
        (G.distSphere x 1 ∩ G.distSphere y 1).ncard = cLeft G Y Y' 2 := by
      intro x y hx hy
      have h2x : 2 ≤ eccentVal G x :=
        (hG.2.1.mem_distSphere_iff.mp hy) ▸ (hG.2.2 x).dist_le_eccentVal y
      have hset : G.distSphere x 1 ∩ G.distSphere y 1 =
          G.neighborSet y ∩ G.distSphere x 1 := by
        ext u; simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet]; tauto
      rw [hset, ← neighborSphereCount_def, ← (hG.2.2 x).cParam_eq h2x hy, hG.cLeft_eq hx]
    have hprev : ∃ γ : ℕ, ∀ x ∈ Y, ∀ y ∈ G.distSphere x 2,
        ∀ w ∈ G.distSphere x (i - 2) ∩ G.distSphere y (i - 2),
          (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere w (i - 1)).ncard = γ := by
      by_cases hi2_eq : i = 2
      · subst hi2_eq
        refine ⟨0, fun x _ y hy w hw ↦ ?_⟩
        have hxy : G.dist x y = 2 := hG.2.1.mem_distSphere_iff.mp hy
        simp only [Nat.sub_self, Set.mem_inter_iff, distSphere_zero,
          Set.mem_singleton_iff] at hw
        rcases hw with ⟨rfl, hwy⟩; subst hwy; simp at hxy
      · by_cases hi3_eq : i = 3
        · subst hi3_eq
          refine ⟨cLeft G Y Y' 2 - 1, fun x hx y hy w hw ↦ ?_⟩
          have hU_card := hU_card_of hx hy
          have hset : G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere w 2 =
              (G.distSphere x 1 ∩ G.distSphere y 1) \ {w} := by
            ext u
            simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
              hG.2.1.mem_distSphere_iff]
            refine ⟨fun ⟨hxy_u, hwu⟩ ↦ ⟨hxy_u, fun h ↦ by subst h; simp at hwu⟩,
              fun ⟨⟨hxu, hyu⟩, hne⟩ ↦ ⟨⟨hxu, hyu⟩, ?_⟩⟩
            have hwx : G.Adj x w := by simpa [distSphere_one] using hw.1
            have hux : G.Adj x u := by simpa [distSphere_one] using hxu
            have hwY' : w ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hwx
            have huY' : u ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hux
            have htri : G.dist w u ≤ G.dist w x + G.dist x u := hG.2.1.dist_triangle
            have hwx_d : G.dist w x = 1 := dist_eq_one_iff_adj.mpr hwx.symm
            have hxu_d : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
            have hne0 : G.dist w u ≠ 0 := fun h0 ↦ hne (hG.2.1.dist_eq_zero_iff.mp h0).symm
            have hne1 : G.dist w u ≠ 1 := fun h1 ↦
              hG.1.notMem_left_of_mem_right hwY'
                (hG.1.mem_left_of_mem_right_of_adj huY' (dist_eq_one_iff_adj.mp h1).symm)
            omega
          have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hw)
          rw [Set.ncard_singleton, hU_card] at hsdiff
          change (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere w 2).ncard =
            cLeft G Y Y' 2 - 1
          rw [hset]; exact hsdiff
        · have hd_prev : deltaScalar G Y Y' (i - 2) = 0 :=
            ih (i - 2) (by omega) (by omega) (by omega)
          obtain ⟨α, hα⟩ := hG.exists_const_inter_of_deltaScalar_eq_zero hD
            (by omega : 2 ≤ i - 2) (by omega) hd_prev
          refine ⟨cLeft G Y Y' 2 - α, fun x hx y hy w hw ↦ ?_⟩
          have hU_card := hU_card_of hx hy
          have hα_w := hα x hx y hy w hw
          have hsub3 : i - 2 - 1 = i - 3 := by omega
          rw [hsub3] at hα_w
          let S₁ := G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere w (i - 3)
          let S₂ := G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere w (i - 1)
          have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
            simp only [S₁, S₂, Set.mem_inter_iff, hG.2.1.mem_distSphere_iff] at hu1 hu2
            omega
          have hunion : G.distSphere x 1 ∩ G.distSphere y 1 = S₁ ∪ S₂ := by
            ext u
            simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff]
            refine ⟨fun ⟨hxu, hyu⟩ ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
            have hxu_adj : G.Adj x u := by simpa [distSphere_one] using hxu
            have hwx_d : G.dist w x = i - 2 :=
              (dist_comm (u := w) (v := x)).trans (hG.2.1.mem_distSphere_iff.mp hw.1)
            have htri1 : G.dist w u ≤ G.dist w x + G.dist x u := hG.2.1.dist_triangle
            have htri2 : G.dist w x ≤ G.dist w u + G.dist u x := hG.2.1.dist_triangle
            have hxu_d : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hxu_adj
            have hux_d : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu_adj.symm
            have hne : G.dist w x ≠ G.dist w u := hG.1.dist_ne_of_adj hG.2.1 w hxu_adj
            rcases (by omega : G.dist w u = i - 3 ∨ G.dist w u = i - 1) with h1 | h2
            · exact Or.inl ⟨⟨hxu, hyu⟩, hG.2.1.mem_distSphere_iff.mpr h1⟩
            · exact Or.inr ⟨⟨hxu, hyu⟩, hG.2.1.mem_distSphere_iff.mpr h2⟩
          have hsum_u : (G.distSphere x 1 ∩ G.distSphere y 1).ncard = S₁.ncard + S₂.ncard := by
            rw [hunion]; exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
          change S₂.ncard = cLeft G Y Y' 2 - α
          change S₁.ncard = α at hα_w
          omega
    obtain ⟨γ, hγ⟩ := hprev
    obtain ⟨x₀, hx₀, y₀, hy₀, hconst₀⟩ := hex i hi1 hi2
    have hix₀ : i ≤ eccentVal G x₀ := by
      rw [← hG.eccentLeft_eq hx₀]
      have := le_trans hi2 (le_trans hm (min_le_left _ _))
      omega
    obtain ⟨z₀, hz₀⟩ := (hG.2.2 x₀).exists_dist_eq hix₀
    have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans himin (min_le_left _ _)
    have hS₀_card := hG.ncard_distSphere_two_inter_eq_pTwoI hD hi1 hiL hx₀ hz₀
    obtain ⟨y₁, hy₁_sph2, hy₁_z₀⟩ :=
      (Set.ncard_pos (Set.toFinite _)).mp (hS₀_card ▸ hp_pos)
    have hz₀_y₁ : z₀ ∈ G.distSphere y₁ i := hG.2.1.mem_distSphere_iff.mpr
      ((dist_comm (u := y₁) (v := z₀)).trans (hG.2.1.mem_distSphere_iff.mp hy₁_z₀))
    let Z₀ := (G.distSphere x₀ i ∩ G.distSphere y₀ i).toFinset
    have hZ₀_pos : 0 < Z₀.card := by
      dsimp only [Z₀]
      rw [← Set.ncard_eq_toFinset_card',
        ncard_distSphere_inter_eq hG i hx₀ hy₀ hx₀ hy₁_sph2]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z₀, hz₀, hz₀_y₁⟩
    have hvar_helper : ∀ (S : Finset V) (g : V → ℤ),
        (∀ a ∈ S, ∀ b ∈ S, g a = g b) ↔
          (S.card : ℤ) * (∑ a ∈ S, g a ^ 2) = (∑ a ∈ S, g a) ^ 2 := by
      intro S g
      have h1 : ∀ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 =
          (S.card : ℤ) * g a ^ 2 - 2 * g a * ∑ b ∈ S, g b + ∑ b ∈ S, g b ^ 2 := fun a _ ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      have htot : ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 =
          2 * (S.card : ℤ) * ∑ a ∈ S, g a ^ 2 - 2 * (∑ a ∈ S, g a) ^ 2 := by
        rw [Finset.sum_congr rfl h1]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]; ring
      refine ⟨fun hc ↦ ?_, fun heq a ha b hb ↦ ?_⟩
      · have hz : ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hc a ha b hb]
        linarith
      · have hz : ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 = 0 := by linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sq_nonneg _)] at hz
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ ↦ sq_nonneg _)).mp (hz a ha) b hb
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
    let f_nat : V → V → ℕ := fun y z ↦
      (G.distSphere x₀ 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard
    have hvar₀ : (Z₀.card : ℤ) * (∑ z ∈ Z₀, (f_nat y₀ z : ℤ) ^ 2) =
        (∑ z ∈ Z₀, (f_nat y₀ z : ℤ)) ^ 2 :=
      (hvar_helper Z₀ (fun z ↦ (f_nat y₀ z : ℤ))).mp fun a ha b hb ↦ by
        exact_mod_cast hconst₀ a (Set.mem_toFinset.mp ha) b (Set.mem_toFinset.mp hb)
    have hy_val : ∀ y ∈ G.distSphere x₀ 2, ∀ z ∈ G.distSphere x₀ i ∩ G.distSphere y i,
        Z₀.card * f_nat y z = ∑ w ∈ Z₀, f_nat y₀ w := by
      intro y hy z hz
      let Zy := (G.distSphere x₀ i ∩ G.distSphere y i).toFinset
      have hZy_card : Zy.card = Z₀.card := by
        dsimp only [Zy, Z₀]
        rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
        exact ncard_distSphere_inter_eq hG i hx₀ hy hx₀ hy₀
      obtain ⟨hm1, hm2⟩ := moments_inter_eq_of_prev_const hG hi1 hγ hx₀ hy hx₀ hy₀
        (Set.coe_toFinset _) (Set.coe_toFinset _)
      have hm1_z : (∑ w ∈ Zy, (f_nat y w : ℤ)) = ∑ w ∈ Z₀, (f_nat y₀ w : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, hm1]
      have hconst_y : ∀ a ∈ Zy, ∀ b ∈ Zy, (f_nat y a : ℤ) = (f_nat y b : ℤ) := by
        refine (hvar_helper Zy (fun w ↦ (f_nat y w : ℤ))).mpr ?_
        rw [hZy_card, hm2, hm1_z]; exact hvar₀
      have hz_mem : z ∈ Zy := Set.mem_toFinset.mpr hz
      calc
        Z₀.card * f_nat y z = Zy.card * f_nat y z := by rw [hZy_card]
        _ = ∑ w ∈ Zy, f_nat y z := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ w ∈ Zy, f_nat y w := Finset.sum_congr rfl fun w hw ↦
              Nat.cast_inj.mp (hconst_y z hz_mem w hw)
        _ = ∑ w ∈ Z₀, f_nat y₀ w := hm1
    refine (hG.const_g_iff_deltaScalar_eq_zero_all hD hi1 himin hx₀ hz₀).mp ?_
    intro ya hya yb hyb
    have hza : z₀ ∈ G.distSphere x₀ i ∩ G.distSphere ya i :=
      ⟨hz₀, hG.2.1.mem_distSphere_iff.mpr
        ((dist_comm (u := ya) (v := z₀)).trans (hG.2.1.mem_distSphere_iff.mp hya.2))⟩
    have hzb : z₀ ∈ G.distSphere x₀ i ∩ G.distSphere yb i :=
      ⟨hz₀, hG.2.1.mem_distSphere_iff.mpr
        ((dist_comm (u := yb) (v := z₀)).trans (hG.2.1.mem_distSphere_iff.mp hyb.2))⟩
    exact Nat.eq_of_mul_eq_mul_left hZ₀_pos
      ((hy_val ya hya.1 z₀ hza).trans (hy_val yb hyb.1 z₀ hzb).symm)

/-- At `i = 2`, if there exist `x₀ ∈ Y` and `y₀ ∈ G.distSphere x₀ 2` such that
`(G.distSphere x₀ 1 ∩ G.distSphere y₀ 1 ∩ G.distSphere z 1).ncard` is constant for all
`z ∈ G.distSphere x₀ 2 ∩ G.distSphere y₀ 2`, then `Δ₂(Y) = 0`. -/
theorem IsBipartiteDistanceRegularized.deltaScalar_two_eq_zero_of_exists_const
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    (hex : ∃ x₀ ∈ Y, ∃ y₀ ∈ G.distSphere x₀ 2,
      ∀ z₁ ∈ G.distSphere x₀ 2 ∩ G.distSphere y₀ 2,
        ∀ z₂ ∈ G.distSphere x₀ 2 ∩ G.distSphere y₀ 2,
          (G.distSphere x₀ 1 ∩ G.distSphere y₀ 1 ∩ G.distSphere z₁ 1).ncard =
            (G.distSphere x₀ 1 ∩ G.distSphere y₀ 1 ∩ G.distSphere z₂ 1).ncard) :
    deltaScalar G Y Y' 2 = 0 := by
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  refine hG.forall_deltaScalar_eq_zero_of_exists_const hD (m := 2) (by omega)
    (fun i hi1 hi2 ↦ ?_) 2 le_rfl le_rfl
  have hi_eq : i = 2 := by omega
  subst hi_eq
  exact hex

/-- Three-way equivalence characterizing `2`-`Y`-homogeneity for any `(Y, Y')`-bipartite
distance-regularized graph with `D ≥ 3` (including `k' ≥ 3`):
1. `Δᵢ(Y) = 0` for all `2 ≤ i ≤ min(D - 1, D' - 1)`;
2. for every `2 ≤ i ≤ D - 1`, there exist `x ∈ Y` and `y ∈ G.distSphere x 2` such that
   `(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard` is independent of
   `z ∈ G.distSphere x i ∩ G.distSphere y i`;
3. `G` is `2`-`Y`-homogeneous. -/
theorem IsBipartiteDistanceRegularized.three_tfae_isTwoYHomogeneous
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') :
    List.TFAE
      [ ∀ i : ℕ, 2 ≤ i → i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1) →
          deltaScalar G Y Y' i = 0,
        ∀ i : ℕ, 2 ≤ i → i ≤ eccentLeft G Y Y' - 1 →
          ∃ x ∈ Y, ∃ y ∈ G.distSphere x 2,
            ∀ z₁ ∈ G.distSphere x i ∩ G.distSphere y i,
              ∀ z₂ ∈ G.distSphere x i ∩ G.distSphere y i,
                (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₁ (i - 1)).ncard =
                  (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₂ (i - 1)).ncard,
        IsTwoYHomogeneous G Y Y' ] := by
  tfae_have 1 ↔ 3 := (hG.isTwoYHomogeneous_iff_forall_deltaScalar_eq_zero hD).symm
  tfae_have 3 → 2 := fun hhom i hi1 hi2 ↦
    hG.exists_const_of_isTwoYHomogeneous hD hhom hi1 hi2
  tfae_have 2 → 1 := fun hex ↦
    hG.forall_deltaScalar_eq_zero_of_exists_const hD le_rfl fun i hi1 hi2 ↦
      hex i hi1 (le_trans hi2 (min_le_left _ _))
  tfae_finish

/-- Three-way equivalence characterizing almost `2`-`Y`-homogeneity for any `(Y, Y')`-bipartite
distance-regularized graph with `D ≥ 3` (including `k' ≥ 3`):
1. `Δᵢ(Y) = 0` for all `2 ≤ i ≤ D - 2`;
2. for every `2 ≤ i ≤ D - 2`, there exist `x ∈ Y` and `y ∈ G.distSphere x 2` such that
   `(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard` is independent of
   `z ∈ G.distSphere x i ∩ G.distSphere y i`;
3. `G` is almost `2`-`Y`-homogeneous. -/
theorem IsBipartiteDistanceRegularized.three_tfae_isAlmostTwoYHomogeneous
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') :
    List.TFAE
      [ ∀ i : ℕ, 2 ≤ i → i ≤ eccentLeft G Y Y' - 2 → deltaScalar G Y Y' i = 0,
        ∀ i : ℕ, 2 ≤ i → i ≤ eccentLeft G Y Y' - 2 →
          ∃ x ∈ Y, ∃ y ∈ G.distSphere x 2,
            ∀ z₁ ∈ G.distSphere x i ∩ G.distSphere y i,
              ∀ z₂ ∈ G.distSphere x i ∩ G.distSphere y i,
                (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₁ (i - 1)).ncard =
                  (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z₂ (i - 1)).ncard,
        IsAlmostTwoYHomogeneous G Y Y' ] := by
  have hdiff := hG.eccentLeft_sub_eccentRight_le_one
  tfae_have 1 ↔ 3 := (hG.isAlmostTwoYHomogeneous_iff_forall_deltaScalar_eq_zero hD).symm
  tfae_have 3 → 2 := fun hhom i hi1 hi2 ↦
    hG.exists_const_of_isAlmostTwoYHomogeneous hD hhom hi1 hi2
  tfae_have 2 → 1 := fun hex ↦
    hG.forall_deltaScalar_eq_zero_of_exists_const hD (by omega) hex
  tfae_finish

end UniversalVariance

end Papers.arxiv_2308_09011
