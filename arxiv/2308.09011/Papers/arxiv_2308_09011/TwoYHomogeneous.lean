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

public import Papers.arxiv_2308_09011.BipartiteParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The (Almost) `2`-`Y`-Homogeneous Condition and `Δᵢ` Criteria

This file formalizes the (almost) `2`-`Y`-homogeneous condition, the scalars `Δᵢ = Δᵢ(Y)`
(Definition `\ref{def}`), and the necessary and sufficient criteria in terms of `Δᵢ`
(Theorems `\ref{Ek}` and `\ref{Ekk}`) for `(Y, Y')`-bipartite distance-regularized graphs
from Section 2 of Fernández, Maksimović, and Rukavina (`arXiv:2308.09011`).

All declarations live inside `namespace Papers.arxiv_2308_09011`.
-/

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset
open scoped BigOperators

section Definitions

variable {V : Type*} (G : SimpleGraph V) (Y Y' : Set V)

/-- A `(Y, Y')`-bipartite graph in which every vertex of `Y` has eccentricity `D` is
**almost `2`-`Y`-homogeneous** if for every `1 ≤ i ≤ D - 2`, there exists a constant `α` such
that for all `x ∈ Y`, `y ∈ G.distSphere x 2`, and `z ∈ G.distSphere x i ∩ G.distSphere y i`,
the number `(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard` equals `α`. -/
@[expose] public def IsAlmostTwoYHomogeneous : Prop :=
  IsBipartitePartition G Y Y' ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ eccentLeft G Y Y' - 2 →
      ∃ α : ℕ, ∀ x ∈ Y, ∀ y ∈ G.distSphere x 2, ∀ z ∈ G.distSphere x i ∩ G.distSphere y i,
        (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard = α

/-- A `(Y, Y')`-bipartite graph in which every vertex of `Y` has eccentricity `D` is
**`2`-`Y`-homogeneous** if for every `1 ≤ i ≤ D - 1`, there exists a constant `α` such
that for all `x ∈ Y`, `y ∈ G.distSphere x 2`, and `z ∈ G.distSphere x i ∩ G.distSphere y i`,
the number `(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard` equals `α`. -/
@[expose] public def IsTwoYHomogeneous : Prop :=
  IsBipartitePartition G Y Y' ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ eccentLeft G Y Y' - 1 →
      ∃ α : ℕ, ∀ x ∈ Y, ∀ y ∈ G.distSphere x 2, ∀ z ∈ G.distSphere x i ∩ G.distSphere y i,
        (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard = α

/-- **Definition `\ref{def}`**: For a `(Y, Y')`-bipartite distance-regularized graph with
intersection numbers `bᵢ, cᵢ` for `Y` and `b'ᵢ, c'ᵢ` for `Y'`, the scalar `Δᵢ = Δᵢ(Y)` is
`(b_{i-1} - 1)(c_{i+1} - 1) - p^i_{2,i}(c'_2 - 1)` when `i` is even, and
`(b'_{i-1} - 1)(c'_{i+1} - 1) - p^i_{2,i}(c'_2 - 1)` when `i` is odd. -/
@[expose] public noncomputable def deltaScalar (i : ℕ) : ℤ :=
  if Even i then
    ((bLeft G Y Y' (i - 1) : ℤ) - 1) * ((cLeft G Y Y' (i + 1) : ℤ) - 1) -
      (pTwoI G Y Y' i : ℤ) * ((cRight G Y Y' 2 : ℤ) - 1)
  else
    ((bRight G Y Y' (i - 1) : ℤ) - 1) * ((cRight G Y Y' (i + 1) : ℤ) - 1) -
      (pTwoI G Y Y' i : ℤ) * ((cRight G Y Y' 2 : ℤ) - 1)

public lemma deltaScalar_def (i : ℕ) :
    deltaScalar G Y Y' i =
      if Even i then
        ((bLeft G Y Y' (i - 1) : ℤ) - 1) * ((cLeft G Y Y' (i + 1) : ℤ) - 1) -
          (pTwoI G Y Y' i : ℤ) * ((cRight G Y Y' 2 : ℤ) - 1)
      else
        ((bRight G Y Y' (i - 1) : ℤ) - 1) * ((cRight G Y Y' (i + 1) : ℤ) - 1) -
          (pTwoI G Y Y' i : ℤ) * ((cRight G Y Y' 2 : ℤ) - 1) := rfl

end Definitions

section VarianceHelpers

private lemma sum_sub_sq_eq {α : Type*} (S : Finset α) (f : α → ℤ) :
    ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 =
      2 * (S.card : ℤ) * ∑ a ∈ S, f a ^ 2 - 2 * (∑ a ∈ S, f a) ^ 2 := by
  have h1 : ∀ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 =
      (S.card : ℤ) * f a ^ 2 - 2 * f a * ∑ b ∈ S, f b + ∑ b ∈ S, f b ^ 2 := by
    intro a _
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

private lemma const_on_iff_card_mul_sum_sq_eq {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∀ a ∈ S, ∀ b ∈ S, f a = f b) ↔
      (S.card : ℤ) * ∑ a ∈ S, f a ^ 2 = (∑ a ∈ S, f a) ^ 2 := by
  have hvar := sum_sub_sq_eq S f
  constructor
  · intro hconst
    have hzero : ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hconst a ha b hb]
    linarith
  · intro heq
    have hzero : ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg _)] at hzero
    intro a ha b hb
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp (hzero a ha) b hb
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)

end VarianceHelpers

@[expose] public section

section FiniteBipartite

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

omit [Finite V] in
lemma IsTwoYHomogeneous.isAlmostTwoYHomogeneous
    (h : IsTwoYHomogeneous G Y Y') : IsAlmostTwoYHomogeneous G Y Y' :=
  ⟨h.1, fun i hi1 hi2 ↦ h.2 i hi1 (by omega)⟩

omit [Finite V] in
/-- When `D = 2`, every `(Y, Y')`-bipartite distance-regularized graph is `2`-`Y`-homogeneous
(for `i = 1`, `Γ_{1,1,0}(x, y, z) = {z}` has cardinality `1`). -/
lemma IsBipartiteDistanceRegularized.isTwoYHomogeneous_of_eccentLeft_eq_two
    (hG : IsBipartiteDistanceRegularized G Y Y') (hD : eccentLeft G Y Y' = 2) :
    IsTwoYHomogeneous G Y Y' := by
  refine ⟨hG.1, fun i hi1 hi2 ↦ ?_⟩
  have hi : i = 1 := by omega
  subst hi
  refine ⟨1, fun x _ y _ z hz ↦ ?_⟩
  have hsub : G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z 0 = {z} := by
    ext w
    simp only [Set.mem_inter_iff, distSphere_one, distSphere_zero, Set.mem_singleton_iff] at hz ⊢
    exact ⟨fun ⟨_, hwz⟩ ↦ hwz, fun hwz ↦ by subst hwz; exact ⟨hz, rfl⟩⟩
  rw [hsub, Set.ncard_singleton]

omit [Finite V] in
/-- Base case `i = 1`: for any `x ∈ Y`, `y ∈ G.distSphere x 2`, and
`z ∈ G.distSphere x 1 ∩ G.distSphere y 1`, `Γ_{1,1,0}(x, y, z) = {z}` has size `1`. -/
lemma IsBipartiteDistanceRegularized.ncard_inter_one_eq_one
    (hG : IsBipartiteDistanceRegularized G Y Y')
    {x y z : V} (hz : z ∈ G.distSphere x 1 ∩ G.distSphere y 1) :
    (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z 0).ncard = 1 := by
  have _ := hG
  have hsub : G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z 0 = {z} := by
    ext w
    simp only [Set.mem_inter_iff, distSphere_one, distSphere_zero, Set.mem_singleton_iff] at hz ⊢
    exact ⟨fun ⟨_, hwz⟩ ↦ hwz, fun hwz ↦ by subst hwz; exact ⟨hz, rfl⟩⟩
  rw [hsub, Set.ncard_singleton]

/-- Boundary case `i = D'` (when `D = D' + 1`): every `u ∈ G.distSphere x 1 ∩ G.distSphere y 1`
lies in `Y'`, hence has distance at most `D' = i` from `z ∈ G.distSphere x i ∩ G.distSphere y i`,
forcing `G.dist u z = i - 1` and
`(G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard = c_2`. -/
lemma IsBipartiteDistanceRegularized.ncard_inter_eq_cLeft_two_of_eccentRight_eq
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') {i : ℕ} (hiR : i = eccentRight G Y Y')
    {x y z : V} (hx : x ∈ Y) (hy : y ∈ G.distSphere x 2)
    (hz : z ∈ G.distSphere x i ∩ G.distSphere y i) :
    (G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard =
      cLeft G Y Y' 2 := by
  have hsub : G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1) =
      G.distSphere x 1 ∩ G.distSphere y 1 := by
    ext u
    simp only [Set.mem_inter_iff, distSphere_one, hG.2.1.mem_distSphere_iff] at hy hz ⊢
    refine ⟨fun h ↦ h.1, fun ⟨hxu, hyu⟩ ↦ ⟨⟨hxu, hyu⟩, ?_⟩⟩
    have huY' : u ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hxu
    have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hz.1
    have hux_d : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu.symm
    have huz_le : G.dist u z ≤ i := by
      have := (hG.2.2 u).dist_le_eccentVal z
      rw [← hG.eccentRight_eq huY', ← hiR] at this
      exact this
    have hzu_le : G.dist z u ≤ i := (dist_comm (u := z) (v := u)) ▸ huz_le
    have htri : G.dist z x ≤ G.dist z u + G.dist u x := hG.2.1.dist_triangle
    have hne : G.dist z u ≠ i := by
      intro heq
      have hne_adj := hG.1.dist_ne_of_adj hG.2.1 z hxu
      omega
    omega
  rw [hsub]
  have hy_sph : y ∈ SimpleGraph.distSphere G x 2 := hy
  rw [hG.cLeft_eq hx, (hG.2.2 x).cParam_eq (by rw [← hG.eccentLeft_eq hx]; omega) hy_sph,
    neighborSphereCount_def]
  simp only [Nat.reduceSub, distSphere_one, Set.inter_comm]

/-- If `p^i_{2,i}(Y) = 0` for `2 ≤ i ≤ min(D - 1, D' - 1)`, then `Δᵢ = 0` and
`G.distSphere x i ∩ G.distSphere y i = ∅` for all `x ∈ Y` and `y ∈ G.distSphere x 2`. -/
lemma IsBipartiteDistanceRegularized.of_pTwoI_eq_zero
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    (hp0 : pTwoI G Y Y' i = 0) :
    deltaScalar G Y Y' i = 0 ∧
      ∀ x ∈ Y, ∀ y ∈ G.distSphere x 2, G.distSphere x i ∩ G.distSphere y i = ∅ := by
  have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
  have hiR : i ≤ eccentRight G Y Y' - 1 := le_trans hi2 (min_le_right _ _)
  have hmul := hG.cLeft_two_mul_pTwoI hD hi1 hiL
  rw [hp0, mul_zero] at hmul
  have hdelta : deltaScalar G Y Y' i = 0 := by
    rw [deltaScalar_def]
    split_ifs at hmul ⊢ with hev
    · have hbi_pos : 0 < bLeft G Y Y' i := hG.pos_bLeft (by omega)
      have hci_pos : 0 < cLeft G Y Y' i := hG.pos_cLeft (by omega) (by omega)
      have hci1 : 1 ≤ cLeft G Y Y' (i + 1) := hG.pos_cLeft (by omega) (by omega)
      have hbi1 : 1 ≤ bLeft G Y Y' (i - 1) := hG.pos_bLeft (by omega)
      have h1 : cLeft G Y Y' (i + 1) - 1 = 0 := by nlinarith
      have h2 : bLeft G Y Y' (i - 1) - 1 = 0 := by nlinarith
      have h1z : ((cLeft G Y Y' (i + 1) : ℤ) - 1) = 0 := by zify [hci1] at h1; exact h1
      have h2z : ((bLeft G Y Y' (i - 1) : ℤ) - 1) = 0 := by zify [hbi1] at h2; exact h2
      rw [hp0, h1z, h2z]; ring
    · have hbi_pos : 0 < bRight G Y Y' i := hG.pos_bRight (by omega)
      have hci_pos : 0 < cRight G Y Y' i := hG.pos_cRight (by omega) (by omega)
      have hci1 : 1 ≤ cRight G Y Y' (i + 1) := hG.pos_cRight (by omega) (by omega)
      have hbi1 : 1 ≤ bRight G Y Y' (i - 1) := hG.pos_bRight (by omega)
      have h1 : cRight G Y Y' (i + 1) - 1 = 0 := by nlinarith
      have h2 : bRight G Y Y' (i - 1) - 1 = 0 := by nlinarith
      have h1z : ((cRight G Y Y' (i + 1) : ℤ) - 1) = 0 := by zify [hci1] at h1; exact h1
      have h2z : ((bRight G Y Y' (i - 1) : ℤ) - 1) = 0 := by zify [hbi1] at h2; exact h2
      rw [hp0, h1z, h2z]; ring
  refine ⟨hdelta, fun x hx y hy ↦ ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxz hyz
  have hzy : y ∈ G.distSphere z i := by
    rw [hG.2.1.mem_distSphere_iff, dist_comm] at hyz
    exact hG.2.1.mem_distSphere_iff.mpr hyz
  have hcard := hG.ncard_distSphere_two_inter_eq_pTwoI hD hi1 hiL hx hxz
  rw [hp0] at hcard
  have hne : (G.distSphere x 2 ∩ G.distSphere z i).Nonempty := ⟨y, hy, hzy⟩
  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hne
  omega

end FiniteBipartite

section FintypeVariance

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

/-- First and second moments of `g(y) = |Γ₁(x) ∩ Γ₁(y) ∩ Γ_{i-1}(z)|` over
`y ∈ S = Γ₂(x) ∩ Γᵢ(z)` for fixed `x ∈ Y` and `z ∈ Γᵢ(x)` (`2 ≤ i ≤ min(D - 1, D' - 1)`). -/
lemma IsBipartiteDistanceRegularized.first_second_moment_inter
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    {x z : V} (hx : x ∈ Y) (hz : z ∈ G.distSphere x i)
    {S : Finset V} (hS : (S : Set V) = G.distSphere x 2 ∩ G.distSphere z i) :
    let g : V → ℤ := fun y ↦
      ((G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard : ℤ)
    S.card = pTwoI G Y Y' i ∧
      (∑ y ∈ S, g y) = (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) ∧
      (∑ y ∈ S, g y ^ 2) =
        (cParam G z i : ℤ) * ((cParam G z i : ℤ) - 1) * ((cRight G Y Y' 2 : ℤ) - 1) -
          (cParam G z i : ℤ) * (cParam G z (i - 1) : ℤ) * ((cLeft G Y Y' 2 : ℤ) - 1) +
          (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) := by
  classical
  have := Fintype.ofFinite V
  have hS_eq : S = (G.distSphere x 2 ∩ G.distSphere z i).toFinset :=
    Finset.coe_injective (by simp [hS])
  subst hS_eq
  have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
  have hx_reg := hG.2.2 x
  have hz_reg := hG.2.2 z
  have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz
  have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hxz
  have hi_le_z : i ≤ eccentVal G z := hzx ▸ hz_reg.dist_le_eccentVal x
  have h2_le_x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  let S : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
  let T : Finset V := (G.distSphere x 2 ∩ G.distSphere z (i - 2)).toFinset
  let U₁ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i - 1)).toFinset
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
  have hg_card : ∀ y ∈ S, g y = (#(U₁.filter fun u ↦ G.Adj u y) : ℤ) := by
    intro y hy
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
  have hsum1_nat : ∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) =
      cParam G z i * (bParam G z (i - 1) - 1) := by
    calc
      ∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y)
          = ∑ u ∈ U₁, #(S.filter fun y ↦ G.Adj u y) := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ u ∈ U₁, (bParam G z (i - 1) - 1) := Finset.sum_congr rfl hU₁_S
      _ = cParam G z i * (bParam G z (i - 1) - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hU₁_card]
  have hsum1 : ∑ y ∈ S, g y = (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) := by
    have h1 : ∑ y ∈ S, g y = ((∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl hg_card
    have hb_pos : 1 ≤ bParam G z (i - 1) :=
      hz_reg.pos_bParam (by omega : i - 1 < eccentVal G z)
    rw [h1, hsum1_nat, Nat.cast_mul, Nat.cast_sub hb_pos]
    norm_cast
  have hU₁_T : ∀ u ∈ U₁, #(T.filter fun w ↦ G.Adj u w) = cParam G z (i - 1) := by
    intro u hu
    have hu' : G.dist x u = 1 ∧ G.dist z u = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu
    have hle : i - 1 ≤ eccentVal G z := hu'.2 ▸ hz_reg.dist_le_eccentVal u
    have hc_eq : cParam G z (i - 1) = (G.neighborSet u ∩ G.distSphere z (i - 2)).ncard := by
      rw [hz_reg.cParam_eq hle (hG.2.1.mem_distSphere_iff.mpr hu'.2), neighborSphereCount_def]
      have hsub : i - 1 - 1 = i - 2 := by omega
      rw [hsub]
    have hset : (G.neighborSet u ∩ G.distSphere z (i - 2)) =
        (T.filter fun w ↦ G.Adj u w : Set V) := by
      ext w
      simp only [Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
        Finset.coe_filter, Set.mem_ofPred_eq, T, Set.mem_toFinset]
      refine ⟨fun ⟨huw, hzw⟩ ↦ ⟨⟨?_, hzw⟩, huw⟩, fun ⟨⟨_, hzw⟩, huw⟩ ↦ ⟨huw, hzw⟩⟩
      have htri : G.dist x w ≤ G.dist x u + G.dist u w := hG.2.1.dist_triangle
      have huw_d : G.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
      have hne1 : G.dist x w ≠ 1 := fun h1 ↦ by
        have := hG.1.dist_ne_of_adj hG.2.1 x huw; omega
      have hne0 : G.dist x w ≠ 0 := by
        intro h0
        have heq := (hG.2.1.dist_eq_zero_iff.mp h0).symm
        subst heq; omega
      omega
    rw [hc_eq, hset, Set.ncard_coe_finset]
  have hT_U₁ : ∀ w ∈ T, #(U₁.filter fun u ↦ G.Adj u w) = cLeft G Y Y' 2 := by
    intro w hw
    have hw' : G.dist x w = 2 ∧ G.dist z w = i - 2 := by
      simpa [T, hG.2.1.mem_distSphere_iff] using hw
    have hc2w : cLeft G Y Y' 2 = (G.neighborSet w ∩ G.distSphere x 1).ncard := by
      rw [hG.cLeft_eq hx, hx_reg.cParam_eq h2_le_x (hG.2.1.mem_distSphere_iff.mpr hw'.1),
        neighborSphereCount_def]
    have hset : (G.neighborSet w ∩ G.distSphere x 1) =
        (U₁.filter fun u ↦ G.Adj u w : Set V) := by
      ext u
      simp only [Set.mem_inter_iff, mem_neighborSet, distSphere_one, hG.2.1.mem_distSphere_iff,
        Finset.coe_filter, Set.mem_ofPred_eq, U₁, Set.mem_toFinset]
      refine ⟨fun ⟨hwu, hxu⟩ ↦ ⟨⟨hxu, ?_⟩, hwu.symm⟩, fun ⟨⟨hxu, _⟩, huw⟩ ↦ ⟨huw.symm, hxu⟩⟩
      have htri1 : G.dist z u ≤ G.dist z w + G.dist w u := hG.2.1.dist_triangle
      have htri2 : G.dist z x ≤ G.dist z u + G.dist u x := hG.2.1.dist_triangle
      have hwu_d : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hwu
      have hux_d : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu.symm
      omega
    rw [hc2w, hset, Set.ncard_coe_finset]
  have hT_card_mul : T.card * cLeft G Y Y' 2 = cParam G z i * cParam G z (i - 1) := by
    calc
      T.card * cLeft G Y Y' 2 = ∑ w ∈ T, cLeft G Y Y' 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ w ∈ T, #(U₁.filter fun u ↦ G.Adj u w) :=
            Finset.sum_congr rfl fun w hw ↦ (hT_U₁ w hw).symm
      _ = ∑ u ∈ U₁, #(T.filter fun w ↦ G.Adj u w) := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ u ∈ U₁, cParam G z (i - 1) := Finset.sum_congr rfl hU₁_T
      _ = cParam G z i * cParam G z (i - 1) := by rw [Finset.sum_const, smul_eq_mul, hU₁_card]
  have hoff_pair : ∀ p ∈ U₁.offDiag,
      #(S.filter fun y ↦ G.Adj p.1 y ∧ G.Adj p.2 y) +
        #(T.filter fun w ↦ G.Adj p.1 w ∧ G.Adj p.2 w) = cRight G Y Y' 2 - 1 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    obtain ⟨hu1, hu2, hne⟩ := hp
    have hu1' : G.dist x p.1 = 1 ∧ G.dist z p.1 = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu1
    have hu2' : G.dist x p.2 = 1 ∧ G.dist z p.2 = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu2
    have hu1Y' : p.1 ∈ Y' :=
      hG.1.mem_right_of_mem_left_of_adj hx (dist_eq_one_iff_adj.mp hu1'.1)
    have hu12 : G.dist p.1 p.2 = 2 := by
      have htri : G.dist p.1 p.2 ≤ G.dist p.1 x + G.dist x p.2 := hG.2.1.dist_triangle
      have h1x : G.dist p.1 x = 1 := (dist_comm (u := p.1) (v := x)).trans hu1'.1
      have hne0 : G.dist p.1 p.2 ≠ 0 := fun h0 ↦ hne (hG.2.1.dist_eq_zero_iff.mp h0)
      have hne1 : G.dist p.1 p.2 ≠ 1 := fun h1 ↦
        hG.1.notMem_left_of_mem_right hu1Y'
          (hG.1.mem_left_of_mem_right_of_adj
            (hG.1.mem_right_of_mem_left_of_adj hx (dist_eq_one_iff_adj.mp hu2'.1))
            (dist_eq_one_iff_adj.mp h1).symm)
      omega
    have h2_le_u1 : 2 ≤ eccentVal G p.1 := hu12 ▸ (hG.2.2 p.1).dist_le_eccentVal p.2
    have hc'2 : cRight G Y Y' 2 = (G.neighborSet p.2 ∩ G.distSphere p.1 1).ncard := by
      rw [hG.cRight_eq hu1Y',
        (hG.2.2 p.1).cParam_eq h2_le_u1 (hG.2.1.mem_distSphere_iff.mpr hu12),
        neighborSphereCount_def]
    have hx_mem : x ∈ G.neighborSet p.2 ∩ G.distSphere p.1 1 :=
      ⟨(dist_eq_one_iff_adj.mp hu2'.1).symm,
        by simp [distSphere_one, (dist_eq_one_iff_adj.mp hu1'.1).symm]⟩
    have hdisj : Disjoint (S.filter fun y ↦ G.Adj p.1 y ∧ G.Adj p.2 y)
        (T.filter fun w ↦ G.Adj p.1 w ∧ G.Adj p.2 w) :=
      Finset.disjoint_left.mpr fun y hyS hyT ↦ by
        simp only [S, T, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
          hG.2.1.mem_distSphere_iff] at hyS hyT
        omega
    have hunion : ((G.neighborSet p.2 ∩ G.distSphere p.1 1) \ {x}) =
        ((S.filter fun y ↦ G.Adj p.1 y ∧ G.Adj p.2 y) ∪
          (T.filter fun w ↦ G.Adj p.1 w ∧ G.Adj p.2 w) : Set V) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, distSphere_one,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_union,
        Set.mem_ofPred_eq, S, T, Set.mem_toFinset, hG.2.1.mem_distSphere_iff]
      refine ⟨fun ⟨⟨h2y, h1y⟩, hyx⟩ ↦ ?_, ?_⟩
      · have hxy2 : G.dist x y = 2 := by
          have htri : G.dist x y ≤ G.dist x p.1 + G.dist p.1 y := hG.2.1.dist_triangle
          have h1y_d : G.dist p.1 y = 1 := dist_eq_one_iff_adj.mpr h1y
          have hne0 : G.dist x y ≠ 0 := fun h0 ↦ hyx (hG.2.1.dist_eq_zero_iff.mp h0).symm
          have hne1 : G.dist x y ≠ 1 := fun h1 ↦ by
            have := hG.1.dist_ne_of_adj hG.2.1 x h1y; omega
          omega
        have hzy_tri : G.dist z y ≤ G.dist z p.1 + G.dist p.1 y := hG.2.1.dist_triangle
        have h1y_d : G.dist p.1 y = 1 := dist_eq_one_iff_adj.mpr h1y
        have hzp1 : G.dist z p.1 = i - 1 := hu1'.2
        rcases h1y.diff_dist_adj (u := z) with h0 | h1' | h2'
        · rw [hzp1] at h0
          have := hG.1.dist_ne_of_adj hG.2.1 z h1y; omega
        · rw [hzp1] at h1'
          exact Or.inl ⟨⟨hxy2, by omega⟩, h1y, h2y⟩
        · rw [hzp1] at h2'
          exact Or.inr ⟨⟨hxy2, by omega⟩, h1y, h2y⟩
      · rintro (⟨⟨hxy2, _⟩, h1y, h2y⟩ | ⟨⟨hxy2, _⟩, h1y, h2y⟩)
        · refine ⟨⟨h2y, h1y⟩, fun h ↦ by subst h; simp at hxy2⟩
        · refine ⟨⟨h2y, h1y⟩, fun h ↦ by subst h; simp at hxy2⟩
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hc'2, ← hsdiff, hunion, Set.ncard_union_eq (Finset.disjoint_coe.mpr hdisj),
      Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hsum_off_S : ∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) * (#(U₁.filter fun u ↦ G.Adj u y) - 1) =
      ∑ p ∈ U₁.offDiag, #(S.filter fun y ↦ G.Adj p.1 y ∧ G.Adj p.2 y) := by
    have h1 : ∀ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) * (#(U₁.filter fun u ↦ G.Adj u y) - 1) =
        #(U₁.filter fun u ↦ G.Adj u y).offDiag := fun y _ ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hrewrite : ∀ y ∈ S,
        ∑ p ∈ (U₁.filter fun u ↦ G.Adj u y).offDiag, (1 : ℕ) =
          ∑ p ∈ U₁.offDiag, if G.Adj p.1 y ∧ G.Adj p.2 y then 1 else 0 := by
      intro y _
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hrewrite]
    exact Finset.sum_comm
  have hsum_off_T : ∑ w ∈ T, #(U₁.filter fun u ↦ G.Adj u w) * (#(U₁.filter fun u ↦ G.Adj u w) - 1) =
      ∑ p ∈ U₁.offDiag, #(T.filter fun w ↦ G.Adj p.1 w ∧ G.Adj p.2 w) := by
    have h1 : ∀ w ∈ T, #(U₁.filter fun u ↦ G.Adj u w) * (#(U₁.filter fun u ↦ G.Adj u w) - 1) =
        #(U₁.filter fun u ↦ G.Adj u w).offDiag := fun w _ ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hrewrite : ∀ w ∈ T,
        ∑ p ∈ (U₁.filter fun u ↦ G.Adj u w).offDiag, (1 : ℕ) =
          ∑ p ∈ U₁.offDiag, if G.Adj p.1 w ∧ G.Adj p.2 w then 1 else 0 := by
      intro w _
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hrewrite]
    exact Finset.sum_comm
  have hci_pos : 1 ≤ cParam G z i := hz_reg.pos_cParam (by omega) hi_le_z
  have hc2_pos : 1 ≤ cLeft G Y Y' 2 := hG.pos_cLeft (by decide) (by omega)
  have hc'2_pos : 1 ≤ cRight G Y Y' 2 := hG.pos_cRight (by decide)
    (by have := hG.three_le_eccentRight_of_three_le_eccentLeft hD; omega)
  have hsum_off_tot :
      (∑ y ∈ S, #(U₁.filter fun u ↦ G.Adj u y) * (#(U₁.filter fun u ↦ G.Adj u y) - 1)) +
        cParam G z i * cParam G z (i - 1) * (cLeft G Y Y' 2 - 1) =
      cParam G z i * (cParam G z i - 1) * (cRight G Y Y' 2 - 1) := by
    have hT_sum : ∑ w ∈ T, #(U₁.filter fun u ↦ G.Adj u w) * (#(U₁.filter fun u ↦ G.Adj u w) - 1) =
        cParam G z i * cParam G z (i - 1) * (cLeft G Y Y' 2 - 1) := by
      calc
        ∑ w ∈ T, #(U₁.filter fun u ↦ G.Adj u w) * (#(U₁.filter fun u ↦ G.Adj u w) - 1)
            = ∑ w ∈ T, cLeft G Y Y' 2 * (cLeft G Y Y' 2 - 1) :=
              Finset.sum_congr rfl fun w hw ↦ by rw [hT_U₁ w hw]
        _ = T.card * (cLeft G Y Y' 2 * (cLeft G Y Y' 2 - 1)) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = (T.card * cLeft G Y Y' 2) * (cLeft G Y Y' 2 - 1) := by ring
        _ = cParam G z i * cParam G z (i - 1) * (cLeft G Y Y' 2 - 1) := by rw [hT_card_mul]
    rw [hsum_off_S, ← hT_sum, hsum_off_T, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hoff_pair, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
      Nat.mul_sub_one, hU₁_card]
    have hle_sq : cParam G z i ≤ cParam G z i * cParam G z i := Nat.le_mul_self _
    have hle2 : cParam G z i * cParam G z i - cParam G z i ≤
        (cParam G z i * cParam G z i - cParam G z i) * cRight G Y Y' 2 :=
      Nat.le_mul_of_pos_right _ hc'2_pos
    zify
    rw [Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_sub hle_sq, Nat.cast_sub hci_pos,
      Nat.cast_sub hc'2_pos]
    push_cast
    ring
  have hsq_rel : ∀ y ∈ S, g y ^ 2 =
      ((#(U₁.filter fun u ↦ G.Adj u y) * (#(U₁.filter fun u ↦ G.Adj u y) - 1) : ℕ) : ℤ) +
        ((#(U₁.filter fun u ↦ G.Adj u y) : ℕ) : ℤ) := by
    intro y hy
    rw [hg_card y hy]
    set m := #(U₁.filter fun u ↦ G.Adj u y)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · rw [Nat.cast_mul, Nat.cast_sub hmpos]; push_cast; ring
  have hsum2 : (∑ y ∈ S, g y ^ 2) =
      (cParam G z i : ℤ) * ((cParam G z i : ℤ) - 1) * ((cRight G Y Y' 2 : ℤ) - 1) -
        (cParam G z i : ℤ) * (cParam G z (i - 1) : ℤ) * ((cLeft G Y Y' 2 : ℤ) - 1) +
        (cParam G z i : ℤ) * ((bParam G z (i - 1) : ℤ) - 1) := by
    have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hsum_off_tot
    have hci_pos : 1 ≤ cParam G z i := hz_reg.pos_cParam (by omega) hi_le_z
    have hc2_pos : 1 ≤ cLeft G Y Y' 2 := hG.pos_cLeft (by decide) (by omega)
    have hc'2_pos : 1 ≤ cRight G Y Y' 2 := hG.pos_cRight (by decide)
      (by have := hG.three_le_eccentRight_of_three_le_eccentLeft hD; omega)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hci_pos, Nat.cast_sub hc2_pos, Nat.cast_sub hc'2_pos] at hcast
    push_cast at hcast
    rw [Finset.sum_congr rfl hsq_rel, Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      hsum1_nat]
    have hb_pos : 1 ≤ bParam G z (i - 1) :=
      hz_reg.pos_bParam (by omega : i - 1 < eccentVal G z)
    rw [Nat.cast_mul, Nat.cast_sub hb_pos]
    push_cast
    linarith
  exact ⟨hS_card, hsum1, hsum2⟩

/-- Exact variance identity on `S = Γ₂(x) ∩ Γᵢ(z)` for even `2 ≤ i ≤ min(D - 1, D' - 1)`:
`S.card * ∑ g^2 - (∑ g)^2 = bᵢ cᵢ * Δᵢ(Y)`.
In particular, `g` is constant on `S` if and only if `Δᵢ(Y) = 0`. -/
lemma IsBipartiteDistanceRegularized.variance_g_eq
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    (hev : Even i)
    {x z : V} (hx : x ∈ Y) (hz : z ∈ G.distSphere x i)
    {S : Finset V} (hS : (S : Set V) = G.distSphere x 2 ∩ G.distSphere z i) :
    let g : V → ℤ := fun y ↦
      ((G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard : ℤ)
    (S.card : ℤ) * (∑ y ∈ S, g y ^ 2) - (∑ y ∈ S, g y) ^ 2 =
      (bLeft G Y Y' i : ℤ) * (cLeft G Y Y' i : ℤ) * deltaScalar G Y Y' i := by
  classical
  have := Fintype.ofFinite V
  have hS_eq : S = (G.distSphere x 2 ∩ G.distSphere z i).toFinset :=
    Finset.coe_injective (by simp [hS])
  subst hS_eq
  have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
  have hiR : i ≤ eccentRight G Y Y' - 1 := le_trans hi2 (min_le_right _ _)
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz
  obtain ⟨hS_card, hsum1, hsum2⟩ :=
    hG.first_second_moment_inter hD hi1 hi2 hx hz (Set.coe_toFinset _)
  dsimp only at hS_card hsum1 hsum2 ⊢
  have hc2_pos : 1 ≤ cLeft G Y Y' 2 := hG.pos_cLeft (by decide) (by omega)
  have hc'2_pos : 1 ≤ cRight G Y Y' 2 := hG.pos_cRight (by decide) (by omega)
  have hb0_pos : 1 ≤ bLeft G Y Y' 0 := hG.pos_bLeft (by omega)
  have hb'0_pos : 1 ≤ bRight G Y Y' 0 := hG.pos_bRight (by omega)
  have h4cyc : ((bLeft G Y Y' 0 : ℤ) - 1) * ((cRight G Y Y' 2 : ℤ) - 1) =
      ((bRight G Y Y' 0 : ℤ) - 1) * ((cLeft G Y Y' 2 : ℤ) - 1) := by
    have h4 := hG.four_cycle_param_eq (by omega : 2 ≤ eccentLeft G Y Y')
    have hb1 : bLeft G Y Y' 1 = bRight G Y Y' 0 - 1 := by
      have hodd := hG.cLeft_add_bLeft_eq_bRight_zero (by omega : 1 ≤ eccentLeft G Y Y')
        (by decide : Odd 1)
      rw [hG.cLeft_one (by omega)] at hodd
      omega
    rw [hb1] at h4
    have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) h4
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb0_pos, Nat.cast_sub hc'2_pos,
      Nat.cast_sub hb'0_pos, Nat.cast_sub hc2_pos] at hcast
    push_cast at hcast
    exact hcast
  have hp_mul := hG.cLeft_two_mul_pTwoI hD hi1 hiL
  simp only [hev, ↓reduceIte] at hp_mul
  have hc2_ne : (cLeft G Y Y' 2 : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hc2_ne
  rw [hS_card, hsum1, hsum2, deltaScalar_def]
  simp only [hev, ↓reduceIte]
  have hzY : z ∈ Y := ((hG.1.even_dist_iff hG.2.1 x z).mp (hxz.symm ▸ hev)).mp hx
  have hodd : Odd (i - 1) := by
    rcases Nat.even_or_odd (i - 1) with hev' | hodd'
    · exfalso; obtain ⟨k, hk⟩ := hev; obtain ⟨m, hm⟩ := hev'; omega
    · exact hodd'
  have hci_eq : cParam G z i = cLeft G Y Y' i := (hG.cLeft_eq hzY i).symm
  have hci1_eq : cParam G z (i - 1) = cLeft G Y Y' (i - 1) := (hG.cLeft_eq hzY (i - 1)).symm
  have hbi1_eq : bParam G z (i - 1) = bLeft G Y Y' (i - 1) := (hG.bLeft_eq hzY (i - 1)).symm
  have hsum_i : (cLeft G Y Y' i : ℤ) + (bLeft G Y Y' i : ℤ) = (bLeft G Y Y' 0 : ℤ) := by
    exact_mod_cast hG.cLeft_add_bLeft_eq_bLeft_zero (by omega) hev
  have hsum_i1 : (cLeft G Y Y' (i - 1) : ℤ) + (bLeft G Y Y' (i - 1) : ℤ) =
      (bRight G Y Y' 0 : ℤ) := by
    exact_mod_cast hG.cLeft_add_bLeft_eq_bRight_zero (by omega) hodd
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
  rw [hci_eq, hci1_eq, hbi1_eq]
  linear_combination
    (cLeft G Y Y' i * (cLeft G Y Y' i - 1) * (cRight G Y Y' 2 - 1) -
        cLeft G Y Y' i * cLeft G Y Y' (i - 1) * (cLeft G Y Y' 2 - 1) +
        cLeft G Y Y' i * (bLeft G Y Y' (i - 1) - 1) +
        bLeft G Y Y' i * cLeft G Y Y' i * (cRight G Y Y' 2 - 1)) * hp_z +
      (bLeft G Y Y' i * cLeft G Y Y' i * (cLeft G Y Y' (i + 1) - 1) +
        cLeft G Y Y' i ^ 2 * (bLeft G Y Y' (i - 1) - 1)) * h4cyc +
      (bLeft G Y Y' i * cLeft G Y Y' i * (cLeft G Y Y' (i + 1) - 1) * (cRight G Y Y' 2 - 1) +
        cLeft G Y Y' i ^ 2 * (bLeft G Y Y' (i - 1) - 1) * (cRight G Y Y' 2 - 1)) * hsum_i +
      (-bLeft G Y Y' i * cLeft G Y Y' i * (cLeft G Y Y' (i + 1) - 1) * (cLeft G Y Y' 2 - 1) -
        cLeft G Y Y' i ^ 2 * (bLeft G Y Y' (i - 1) - 1) * (cLeft G Y Y' 2 - 1)) * hsum_i1

end FintypeVariance

section EvenCriteria

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

/-- For even `2 ≤ i ≤ min(D - 1, D' - 1)`, `x ∈ Y`, and `z ∈ Γᵢ(x)`, the function
`y ↦ |Γ₁(x) ∩ Γ₁(y) ∩ Γ_{i-1}(z)|` is constant on `Γ₂(x) ∩ Γᵢ(z)` iff `Δᵢ(Y) = 0`. -/
lemma IsBipartiteDistanceRegularized.const_g_iff_deltaScalar_eq_zero
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y')
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ min (eccentLeft G Y Y' - 1) (eccentRight G Y Y' - 1))
    (hev : Even i)
    {x z : V} (hx : x ∈ Y) (hz : z ∈ G.distSphere x i) :
    (∀ y₁ ∈ G.distSphere x 2 ∩ G.distSphere z i,
      ∀ y₂ ∈ G.distSphere x 2 ∩ G.distSphere z i,
        (G.distSphere x 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard =
          (G.distSphere x 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard) ↔
      deltaScalar G Y Y' i = 0 := by
  classical
  have := Fintype.ofFinite V
  have hiL : i ≤ eccentLeft G Y Y' - 1 := le_trans hi2 (min_le_left _ _)
  have hiR : i ≤ eccentRight G Y Y' - 1 := le_trans hi2 (min_le_right _ _)
  have hD' : 3 ≤ eccentRight G Y Y' := hG.three_le_eccentRight_of_three_le_eccentLeft hD
  let S : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
  let g : V → ℤ := fun y ↦
    ((G.distSphere x 1 ∩ G.distSphere y 1 ∩ G.distSphere z (i - 1)).ncard : ℤ)
  have hvar := hG.variance_g_eq hD hi1 hi2 hev hx hz (Set.coe_toFinset _)
  dsimp only at hvar
  have hi_lt_L : i < eccentLeft G Y Y' := by omega
  have hb := hG.pos_bLeft hi_lt_L
  have hc := hG.pos_cLeft (by omega) hi_lt_L.le
  have hcoeff_pos : (0 : ℤ) < (bLeft G Y Y' i : ℤ) * (cLeft G Y Y' i : ℤ) := by positivity
  have hiff1 : (∀ y₁ ∈ G.distSphere x 2 ∩ G.distSphere z i,
      ∀ y₂ ∈ G.distSphere x 2 ∩ G.distSphere z i,
        (G.distSphere x 1 ∩ G.distSphere y₁ 1 ∩ G.distSphere z (i - 1)).ncard =
          (G.distSphere x 1 ∩ G.distSphere y₂ 1 ∩ G.distSphere z (i - 1)).ncard) ↔
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, g y₁ = g y₂) := by
    simp only [S, g, Set.mem_toFinset, Nat.cast_inj]
  rw [hiff1, const_on_iff_card_mul_sum_sq_eq]
  constructor
  · intro heq
    have hzero : (bLeft G Y Y' i : ℤ) * (cLeft G Y Y' i : ℤ) * deltaScalar G Y Y' i = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hcoeff_pos)
  · intro hd0
    rw [hd0, mul_zero] at hvar
    linarith

end EvenCriteria

end

end Papers.arxiv_2308_09011
