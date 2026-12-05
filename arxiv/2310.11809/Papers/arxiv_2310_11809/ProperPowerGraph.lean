module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, "Characterizations of
   $p$-groups whose power graphs satisfy certain connectivity conditions", arXiv:2310.11809,
   https://arxiv.org/abs/2310.11809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11809.Defs
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup

/-!
# Generalized Quaternion $2$-Groups and Proper Power Graphs of Finite $p$-Groups

This module formalizes generalized quaternion $2$-groups, their maximal cyclic subgroups and
difference numbers, and the structural lemmas on subgroups of prime order and connected components
of proper power graphs of finite $p$-groups from Ramesh Prasad Panda, *"Characterizations of
$p$-groups whose power graphs satisfy certain connectivity conditions"* (`arXiv:2310.11809`), in
standard Lean axioms:

1. **Generalized quaternion $2$-groups and maximal cyclic subgroups**: defines
   `IsGeneralizedQuaternionGroup`, establishes isomorphism invariance, finiteness, nontriviality,
   $2$-group structure, and non-cyclicity, classifies all $2^k + 1$ maximal cyclic subgroups of
   `QuaternionGroup (2 ^ k)` ($k \ge 1$) into `TauCeti.quaternionRotations (2 ^ k)` (order
   $2^{k+1}$) and `Subgroup.zpowers (QuaternionGroup.xa j)` (order $4$, giving `3` maximal cyclic
   subgroups in $Q_8$), proves that distinct maximal cyclic subgroups intersect in the central
   subgroup of order $2$, and deduces $\partial(G) = 2$ (including $\partial(Q_8) = 2$), nontrivial
   pairwise intersections, and at most one maximal cyclic subgroup of order $> 4$.
2. **Unique subgroup of prime order**: characterizes nontrivial finite $p$-groups possessing a
   unique subgroup of order $p$ as cyclic $p$-groups and generalized quaternion $2$-groups.
3. **Proper power graph components and elements of prime order**: proves that two non-identity
   elements of a finite $p$-group lie in the same connected component of `properPowerGraph G` iff
   their generated cyclic subgroups share the same unique subgroup of order $p$, characterizes
   reachability between elements of order $p$, shows disjoint subgroups separate non-identity
   elements across components, and proves that every connected component of `properPowerGraph G`
   contains exactly $p - 1$ elements of order $p$.
4. **Connectedness of the proper power graph and vertex connectivity one**: characterizes when
   `properPowerGraph G` is connected (and preconnected) on a finite $p$-group, characterizes when
   `{1}` is a vertex cutset of `Group.powerGraph G`, and proves
   `(Group.powerGraph G).vertexConnectivity = 1` for every finite $p$-group that is neither cyclic
   nor generalized quaternion.

## Main declarations

- `IsGeneralizedQuaternionGroup`, `isGeneralizedQuaternionGroup_quaternionGroup_two_pow`,
  `isGeneralizedQuaternionGroup_quaternionGroup_two`,
  `IsGeneralizedQuaternionGroup.eq_two_of_isPGroup`.
- `mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff`, `zpowers_xa_eq_zpowers_xa_iff`,
  `ncard_maximalCyclicSubgroups_quaternionGroup_two_pow`,
  `ncard_maximalCyclicSubgroups_quaternionGroup_two`,
  `inf_maximalCyclicSubgroups_quaternionGroup_two_pow`, `differenceNumber_quaternionGroup_two_pow`,
  `differenceNumber_quaternionGroup_two`, `IsGeneralizedQuaternionGroup.differenceNumber_eq_two`,
  `IsGeneralizedQuaternionGroup.inf_maximalCyclicSubgroups_ne_bot`,
  `IsGeneralizedQuaternionGroup.subsingleton_maximalCyclicSubgroups_four_lt_card`.
- `existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_isGeneralizedQuaternionGroup`.
- `reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime`,
  `reachable_properPowerGraph_iff_zpowers_eq_of_orderOf_eq_prime`,
  `not_reachable_properPowerGraph_of_inf_eq_bot`,
  `ncard_orderOf_eq_prime_in_properPowerGraph_component`.
- `connected_properPowerGraph_iff`, `preconnected_properPowerGraph_iff`,
  `isVertexCutset_singleton_one_powerGraph_iff`,
  `vertexConnectivity_powerGraph_eq_one_of_not_isCyclic_not_isGeneralizedQuaternionGroup`.

## Source correspondence

- Section 1, `main.tex` line 82, and Section 2, `main.tex` lines 277–280, 291:
  `IsGeneralizedQuaternionGroup`, `mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff`,
  `zpowers_xa_eq_zpowers_xa_iff`, `ncard_maximalCyclicSubgroups_quaternionGroup_two_pow`,
  `ncard_maximalCyclicSubgroups_quaternionGroup_two`,
  `inf_maximalCyclicSubgroups_quaternionGroup_two_pow`,
  `differenceNumber_quaternionGroup_two_pow`, `differenceNumber_quaternionGroup_two`,
  `IsGeneralizedQuaternionGroup.differenceNumber_eq_two`,
  `IsGeneralizedQuaternionGroup.inf_maximalCyclicSubgroups_ne_bot`,
  `IsGeneralizedQuaternionGroup.subsingleton_maximalCyclicSubgroups_four_lt_card`,
  `not_isGeneralizedQuaternionGroup_of_isPGroup_of_ne_two`.
- Section 2, `main.tex` lines 252–255 (Lemma 2.5 `\label{pgroup}`):
  `existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_isGeneralizedQuaternionGroup`.
- Section 2, `main.tex` lines 257–260, 281–282 (Lemma 2.6 `\label{lemmapgroup}` and vertex
  connectivity one for non-cyclic non-quaternion $p$-groups):
  `connected_properPowerGraph_iff`, `preconnected_properPowerGraph_iff`,
  `isVertexCutset_singleton_one_powerGraph_iff`,
  `vertexConnectivity_powerGraph_eq_one_of_not_isCyclic_not_isGeneralizedQuaternionGroup`.
- Section 2, `main.tex` lines 262–264, 293 (Lemma 2.7 `\label{lemmapgroup2}`):
  `reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime`,
  `reachable_properPowerGraph_iff_zpowers_eq_of_orderOf_eq_prime`,
  `not_reachable_properPowerGraph_of_inf_eq_bot`,
  `ncard_orderOf_eq_prime_in_properPowerGraph_component`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11809

/-! ### 1. Generalized Quaternion $2$-Groups and Maximal Cyclic Subgroups -/

section GeneralizedQuaternion

/-- A group `G` is a **generalized quaternion group** if `G` is isomorphic to
`QuaternionGroup (2 ^ k)` (of order $2^{k+2}$) for some integer `k ≥ 1`. -/
def IsGeneralizedQuaternionGroup (G : Type*) [Group G] : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k))

/-- Definitional unfolding of `IsGeneralizedQuaternionGroup`. -/
lemma isGeneralizedQuaternionGroup_def (G : Type*) [Group G] :
    IsGeneralizedQuaternionGroup G ↔
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k)) := by rfl

/-- Characterization of `IsGeneralizedQuaternionGroup` via `QuaternionGroup (2 ^ k)` (`1 ≤ k`). -/
@[simp, grind =]
theorem isGeneralizedQuaternionGroup_iff {G : Type*} [Group G] :
    IsGeneralizedQuaternionGroup G ↔
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k)) := by rfl

/-- Group isomorphisms preserve and reflect `IsGeneralizedQuaternionGroup`. -/
theorem IsGeneralizedQuaternionGroup.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsGeneralizedQuaternionGroup G ↔ IsGeneralizedQuaternionGroup H := by
  rw [isGeneralizedQuaternionGroup_iff, isGeneralizedQuaternionGroup_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨e.trans ψ⟩⟩

/-- For every `k ≥ 1`, `QuaternionGroup (2 ^ k)` is a generalized quaternion group. -/
theorem isGeneralizedQuaternionGroup_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    IsGeneralizedQuaternionGroup (QuaternionGroup (2 ^ k)) :=
  ⟨k, hk, ⟨MulEquiv.refl _⟩⟩

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) is a generalized quaternion
group. -/
theorem isGeneralizedQuaternionGroup_quaternionGroup_two :
    IsGeneralizedQuaternionGroup (QuaternionGroup 2) :=
  isGeneralizedQuaternionGroup_quaternionGroup_two_pow (k := 1) le_rfl

private lemma two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)

/-- Every generalized quaternion group has cardinality $2^{k+2}$ for some `k ≥ 1`. -/
theorem IsGeneralizedQuaternionGroup.exists_natCard_eq {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.card G = 2 ^ (k + 2) := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternionGroup_iff.mp hG
  exact ⟨k, hk, (Nat.card_congr e.toEquiv).trans (QuaternionGroup.nat_card_two_pow k)⟩

/-- Every generalized quaternion group is finite. -/
theorem IsGeneralizedQuaternionGroup.finite {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) : Finite G := by
  obtain ⟨k, _, hcard⟩ := hG.exists_natCard_eq
  exact Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero (k + 2) (by decide))

/-- Every generalized quaternion group is nontrivial. -/
theorem IsGeneralizedQuaternionGroup.nontrivial {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) : Nontrivial G := by
  have : Finite G := hG.finite
  obtain ⟨k, hk, hcard⟩ := hG.exists_natCard_eq
  have hgt : 1 < 2 ^ (k + 2) :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  exact Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hgt)

/-- Every generalized quaternion group is a $2$-group (`IsPGroup 2 G`). -/
theorem IsGeneralizedQuaternionGroup.isPGroup_two {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) : IsPGroup 2 G := by
  obtain ⟨_, _, hcard⟩ := hG.exists_natCard_eq
  exact IsPGroup.of_card hcard

/-- No generalized quaternion group is cyclic. -/
theorem IsGeneralizedQuaternionGroup.not_isCyclic {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) : ¬ IsCyclic G := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternionGroup_iff.mp hG
  intro hcyc
  have hcycQ : IsCyclic (QuaternionGroup (2 ^ k)) := isCyclic_of_surjective e e.surjective
  have h1 : 2 ^ k = 1 := QuaternionGroup.isCyclic_iff.mp hcycQ
  have h2 : 2 ≤ 2 ^ k := two_le_two_pow hk
  omega

/-- If a generalized quaternion group `G` is a `p`-group for a prime `p`, then `p = 2`. -/
theorem IsGeneralizedQuaternionGroup.eq_two_of_isPGroup {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hQ : IsGeneralizedQuaternionGroup G) : p = 2 := by
  have : Finite G := hQ.finite
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hP.exists_card_eq
  obtain ⟨k, _, hk⟩ := hQ.exists_natCard_eq
  have heq : p ^ a = 2 ^ (k + 2) := ha.symm.trans hk
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at heq
    have hgt : 1 < 2 ^ (k + 2) := Nat.one_lt_pow (by omega) (by decide)
    omega
  have hdvd : p ∣ 2 ^ (k + 2) := heq ▸ dvd_pow_self p ha0
  exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one

/-- For any prime `p ≠ 2`, no `p`-group is a generalized quaternion group. -/
theorem not_isGeneralizedQuaternionGroup_of_isPGroup_of_ne_two {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hp2 : p ≠ 2) : ¬ IsGeneralizedQuaternionGroup G :=
  fun hQ ↦ hp2 (hQ.eq_two_of_isPGroup hp hP)

private lemma a_natCast_sq_eq_one (n : ℕ) :
    (QuaternionGroup.a (n : ZMod (2 * n)) : QuaternionGroup n) ^ 2 = 1 := by
  rw [sq, QuaternionGroup.a_mul_a,
    show (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) by push_cast; ring,
    ZMod.natCast_self, QuaternionGroup.a_zero]

private lemma xa_pow_three_eq {n : ℕ} (j : ZMod (2 * n)) :
    (QuaternionGroup.xa j : QuaternionGroup n) ^ 3 =
      QuaternionGroup.xa (j + (n : ZMod (2 * n))) := by
  rw [pow_succ' (QuaternionGroup.xa j) 2, QuaternionGroup.xa_sq, QuaternionGroup.xa_mul_a]

private lemma xa_pow_four_eq_one {n : ℕ} (j : ZMod (2 * n)) :
    (QuaternionGroup.xa j : QuaternionGroup n) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, QuaternionGroup.xa_sq, a_natCast_sq_eq_one]

private lemma mem_zpowers_a_natCast_iff {n : ℕ} {g : QuaternionGroup n} :
    g ∈ Subgroup.zpowers (QuaternionGroup.a (n : ZMod (2 * n))) ↔
      g = 1 ∨ g = QuaternionGroup.a (n : ZMod (2 * n)) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hz2 : (QuaternionGroup.a (n : ZMod (2 * n))) ^ (2 : ℤ) = 1 := a_natCast_sq_eq_one n
    have hm : (QuaternionGroup.a (n : ZMod (2 * n))) ^ m =
        (QuaternionGroup.a (n : ZMod (2 * n))) ^ (m % 2) := by
      have hm_eq : m = 2 * (m / 2) + m % 2 := by omega
      conv_lhs => rw [hm_eq]
      rw [zpow_add, zpow_mul, hz2, one_zpow, one_mul]
    have h0 : 0 ≤ m % 2 := Int.emod_nonneg m (by decide)
    have h2 : m % 2 < 2 := Int.emod_lt_of_pos m (by decide)
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hr | hr <;> rw [hm, hr]
    · exact Or.inl (zpow_zero _)
    · exact Or.inr (zpow_one _)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

private lemma mem_zpowers_xa_iff {n : ℕ} {j : ZMod (2 * n)} {g : QuaternionGroup n} :
    g ∈ Subgroup.zpowers (QuaternionGroup.xa j) ↔
      g = 1 ∨ g = QuaternionGroup.xa j ∨ g = QuaternionGroup.a (n : ZMod (2 * n)) ∨
        g = QuaternionGroup.xa (j + (n : ZMod (2 * n))) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hz4 : (QuaternionGroup.xa j) ^ (4 : ℤ) = 1 := xa_pow_four_eq_one j
    have hm : (QuaternionGroup.xa j) ^ m = (QuaternionGroup.xa j) ^ (m % 4) := by
      have hm_eq : m = 4 * (m / 4) + m % 4 := by omega
      conv_lhs => rw [hm_eq]
      rw [zpow_add, zpow_mul, hz4, one_zpow, one_mul]
    have h0 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
    have h4 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with
      hr | hr | hr | hr <;> rw [hm, hr]
    · exact Or.inl (zpow_zero _)
    · exact Or.inr (Or.inl (zpow_one _))
    · exact Or.inr (Or.inr (Or.inl (QuaternionGroup.xa_sq j)))
    · exact Or.inr (Or.inr (Or.inr (xa_pow_three_eq j)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · rw [← QuaternionGroup.xa_sq j]; exact pow_mem (Subgroup.mem_zpowers _) 2
    · rw [← xa_pow_three_eq j]; exact pow_mem (Subgroup.mem_zpowers _) 3

private lemma exists_eq_zpowers_xa_of_isCyclic_of_not_le_rotations {n : ℕ} (hn : 0 < n)
    {K : Subgroup (QuaternionGroup n)} (hK : IsCyclic K)
    (hKR : ¬ K ≤ TauCeti.quaternionRotations n) :
    ∃ j : ZMod (2 * n), K = Subgroup.zpowers (QuaternionGroup.xa j) := by
  have hspec := QuaternionGroup.subgroup_closure_a_xa hn hKR
  set d := Nat.card ↥(K ⊓ TauCeti.quaternionRotations n) / 2
  have hd : d ∣ n := hspec.2.1
  obtain ⟨j, _, hKeq⟩ := hspec.2.2.2
  let e : K ≃* QuaternionGroup d :=
    (MulEquiv.subgroupCongr hKeq).trans (QuaternionGroup.dicyclicSubgroupMulEquiv hn hd j)
  have hd1 : d = 1 := QuaternionGroup.isCyclic_iff.mp (isCyclic_of_surjective e e.surjective)
  exact ⟨j, hKeq.trans (hd1 ▸ QuaternionGroup.dicyclicSubgroup_one_eq_zpowers_xa n j)⟩

/-- In `QuaternionGroup (2 ^ k)`, the rotation subgroup `TauCeti.quaternionRotations (2 ^ k)` has
cardinality $2^{k+1}$. -/
theorem natCard_quaternionRotations_two_pow (k : ℕ) :
    Nat.card ↥(TauCeti.quaternionRotations (2 ^ k)) = 2 ^ (k + 1) := by
  rw [QuaternionGroup.card_quaternionRotations, pow_succ']

/-- For `1 ≤ k`, every subgroup `Subgroup.zpowers (QuaternionGroup.xa j)` of
`QuaternionGroup (2 ^ k)` has cardinality `4`. -/
theorem natCard_zpowers_xa_two_pow {k : ℕ} (hk : 1 ≤ k) (j : ZMod (2 * 2 ^ k)) :
    Nat.card ↥(Subgroup.zpowers (QuaternionGroup.xa j)) = 4 := by
  rw [Nat.card_zpowers, QuaternionGroup.orderOf_xa_two_pow hk j]

/-- For `k : ℕ` and `j₁, j₂ : ZMod (2 * 2 ^ k)`, `QuaternionGroup.xa j₁` and
`QuaternionGroup.xa j₂` generate the same cyclic subgroup of `QuaternionGroup (2 ^ k)` if and only
if `j₁ = j₂` or `j₁ = j₂ + 2 ^ k`. -/
theorem zpowers_xa_eq_zpowers_xa_iff {k : ℕ} {j₁ j₂ : ZMod (2 * 2 ^ k)} :
    Subgroup.zpowers (QuaternionGroup.xa j₁) = Subgroup.zpowers (QuaternionGroup.xa j₂) ↔
      j₁ = j₂ ∨ j₁ = j₂ + 2 ^ k := by
  have hcast : ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) = 2 ^ k := by push_cast; rfl
  refine ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩
  · have hmem : QuaternionGroup.xa j₁ ∈ Subgroup.zpowers (QuaternionGroup.xa j₂) :=
      heq ▸ Subgroup.mem_zpowers (QuaternionGroup.xa j₁)
    rcases mem_zpowers_xa_iff.mp hmem with h1 | h2 | h3 | h4
    · rw [QuaternionGroup.one_def] at h1; nomatch h1
    · exact Or.inl (QuaternionGroup.xa.inj h2)
    · nomatch h3
    · exact Or.inr (by rw [← hcast]; exact QuaternionGroup.xa.inj h4)
  · rcases hor with rfl | rfl
    · rfl
    · refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
      · exact mem_zpowers_xa_iff.mpr (Or.inr (Or.inr (Or.inr (by rw [hcast]))))
      · refine mem_zpowers_xa_iff.mpr (Or.inr (Or.inr (Or.inr ?_)))
        congr 1
        rw [hcast, add_assoc,
          show (2 : ZMod (2 * 2 ^ k)) ^ k + 2 ^ k = ((2 * 2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) by
            push_cast; ring,
          ZMod.natCast_self, add_zero]

/-- For `1 ≤ k`, a subgroup `M` of `QuaternionGroup (2 ^ k)` is a maximal cyclic subgroup if and
only if either `M = TauCeti.quaternionRotations (2 ^ k)` or
`M = Subgroup.zpowers (QuaternionGroup.xa j)` for some `j : ZMod (2 * 2 ^ k)`. -/
theorem mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff {k : ℕ} (hk : 1 ≤ k)
    {M : Subgroup (QuaternionGroup (2 ^ k))} :
    M ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) ↔
      M = TauCeti.quaternionRotations (2 ^ k) ∨
        ∃ j : ZMod (2 * 2 ^ k), M = Subgroup.zpowers (QuaternionGroup.xa j) := by
  have hn : 0 < 2 ^ k := by have := two_le_two_pow hk; omega
  have : Finite (QuaternionGroup (2 ^ k)) :=
    (isGeneralizedQuaternionGroup_quaternionGroup_two_pow hk).finite
  let R := TauCeti.quaternionRotations (2 ^ k)
  rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
  refine ⟨fun ⟨hMcyc, hMmax⟩ ↦ ?_, ?_⟩
  · by_cases hMR : M ≤ R
    · exact Or.inl (hMmax R (TauCeti.isCyclic_quaternionRotations (2 ^ k)) hMR)
    · exact Or.inr (exists_eq_zpowers_xa_of_isCyclic_of_not_le_rotations hn hMcyc hMR)
  · rintro (rfl | ⟨j, rfl⟩)
    · refine ⟨TauCeti.isCyclic_quaternionRotations (2 ^ k), fun K hK hRK ↦ ?_⟩
      by_cases hKR : K ≤ R
      · exact le_antisymm hRK hKR
      · obtain ⟨j, rfl⟩ := exists_eq_zpowers_xa_of_isCyclic_of_not_le_rotations hn hK hKR
        have hle_card : Nat.card R ≤ Nat.card ↥(Subgroup.zpowers (QuaternionGroup.xa j)) :=
          Subgroup.card_le_of_le hRK
        rw [natCard_quaternionRotations_two_pow, natCard_zpowers_xa_two_pow hk] at hle_card
        have h2 : 2 ≤ 2 ^ k := two_le_two_pow hk
        have hgt : 4 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
        rcases eq_or_lt_of_le hgt with heq4 | hlt4
        · exact Subgroup.eq_of_le_of_card_ge hRK (by
            rw [natCard_quaternionRotations_two_pow, natCard_zpowers_xa_two_pow hk, heq4])
        · omega
    · refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hMK ↦ ?_⟩
      have hKR : ¬ K ≤ R := fun hle ↦
        TauCeti.xa_notMem_quaternionRotations j (hle (hMK (Subgroup.mem_zpowers _)))
      obtain ⟨j', rfl⟩ := exists_eq_zpowers_xa_of_isCyclic_of_not_le_rotations hn hK hKR
      exact Subgroup.eq_of_le_of_card_ge hMK (by
        rw [natCard_zpowers_xa_two_pow hk, natCard_zpowers_xa_two_pow hk])

/-- For every `1 ≤ k`, the generalized quaternion group `QuaternionGroup (2 ^ k)` has exactly
`2 ^ k + 1` maximal cyclic subgroups: the rotation subgroup of order $2^{k+1}$ together with
`2 ^ k` cyclic subgroups of order `4` generated by `QuaternionGroup.xa j`. -/
theorem ncard_maximalCyclicSubgroups_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k))).ncard = 2 ^ k + 1 := by
  have h2 : 2 ≤ 2 ^ k := two_le_two_pow hk
  have : NeZero (2 * 2 ^ k) := ⟨by omega⟩
  let f : Fin (2 ^ k) → Subgroup (QuaternionGroup (2 ^ k)) :=
    fun i ↦ Subgroup.zpowers (QuaternionGroup.xa (i.1 : ZMod (2 * 2 ^ k)))
  have hset : Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) =
      insert (TauCeti.quaternionRotations (2 ^ k)) (Set.range f) := by
    ext M
    rw [mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk, Set.mem_insert_iff,
      Set.mem_range]
    refine or_congr_right ⟨?_, fun ⟨i, hi⟩ ↦ ⟨(i.1 : ZMod (2 * 2 ^ k)), hi.symm⟩⟩
    rintro ⟨j, rfl⟩
    have hjlt : j.val < 2 * 2 ^ k := j.val_lt
    by_cases hlt : j.val < 2 ^ k
    · refine ⟨⟨j.val, hlt⟩, ?_⟩
      dsimp [f]
      rw [ZMod.natCast_zmod_val]
    · refine ⟨⟨j.val - 2 ^ k, by omega⟩, ?_⟩
      dsimp [f]
      refine (zpowers_xa_eq_zpowers_xa_iff.mpr (Or.inr ?_)).symm
      calc
        j = (j.val : ZMod (2 * 2 ^ k)) := (ZMod.natCast_zmod_val j).symm
        _ = ((j.val - 2 ^ k + 2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) := by congr 1; omega
        _ = ((j.val - 2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) + 2 ^ k := by push_cast; rfl
  have hnotMem : TauCeti.quaternionRotations (2 ^ k) ∉ Set.range f := by
    rintro ⟨i, hi⟩
    have hmem : QuaternionGroup.xa (i.1 : ZMod (2 * 2 ^ k)) ∈ f i := Subgroup.mem_zpowers _
    rw [hi] at hmem
    exact TauCeti.xa_notMem_quaternionRotations _ hmem
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have hi₁ : i₁.1 < 2 * 2 ^ k := by have := i₁.2; omega
    have hi₂ : i₂.1 < 2 * 2 ^ k := by have := i₂.2; omega
    rcases zpowers_xa_eq_zpowers_xa_iff.mp heq with h1 | h2_eq
    · have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hv
      exact Fin.ext hv
    · exfalso
      have hcast_add :
          (i₂.1 : ZMod (2 * 2 ^ k)) + 2 ^ k = ((i₂.1 + 2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) := by
        push_cast; rfl
      rw [hcast_add] at h2_eq
      have hv := congrArg ZMod.val h2_eq
      have hi₂_add : i₂.1 + 2 ^ k < 2 * 2 ^ k := by have := i₂.2; omega
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi₁,
        Nat.mod_eq_of_lt hi₂_add] at hv
      have := i₁.2
      omega
  rw [hset, Set.ncard_insert_of_notMem hnotMem (Set.finite_range f),
    Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) has exactly `3` maximal cyclic
subgroups. -/
theorem ncard_maximalCyclicSubgroups_quaternionGroup_two :
    (Group.maximalCyclicSubgroups (QuaternionGroup 2)).ncard = 3 :=
  ncard_maximalCyclicSubgroups_quaternionGroup_two_pow (k := 1) le_rfl

/-- For `1 ≤ k`, any two distinct maximal cyclic subgroups of `QuaternionGroup (2 ^ k)` intersect
in the unique central subgroup `Subgroup.zpowers (QuaternionGroup.a (2 ^ k))` of order `2`. -/
theorem inf_maximalCyclicSubgroups_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k)
    {M N : Subgroup (QuaternionGroup (2 ^ k))}
    (hM : M ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)))
    (hN : N ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k))) (hne : M ≠ N) :
    M ⊓ N = Subgroup.zpowers (QuaternionGroup.a (2 ^ k)) := by
  have hcast : ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) = 2 ^ k := by push_cast; rfl
  rw [← hcast]
  have hrot_inf : ∀ j : ZMod (2 * 2 ^ k),
      TauCeti.quaternionRotations (2 ^ k) ⊓ Subgroup.zpowers (QuaternionGroup.xa j) =
        Subgroup.zpowers (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))) := fun j ↦ by
    ext g
    rw [Subgroup.mem_inf, mem_zpowers_xa_iff, mem_zpowers_a_natCast_iff]
    refine ⟨fun ⟨hgR, hgx⟩ ↦ ?_, fun hg ↦ ?_⟩
    · rcases hgx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (TauCeti.xa_notMem_quaternionRotations j hgR).elim
      · exact Or.inr rfl
      · exact (TauCeti.xa_notMem_quaternionRotations _ hgR).elim
    · rcases hg with rfl | rfl
      · exact ⟨one_mem _, Or.inl rfl⟩
      · exact ⟨TauCeti.a_mem_quaternionRotations _, Or.inr (Or.inr (Or.inl rfl))⟩
  rcases (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mp hM with rfl | ⟨j₁, rfl⟩ <;>
    rcases (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mp hN with rfl | ⟨j₂, rfl⟩
  · exact (hne rfl).elim
  · exact hrot_inf j₂
  · rw [inf_comm]; exact hrot_inf j₁
  · ext g
    rw [Subgroup.mem_inf, mem_zpowers_xa_iff, mem_zpowers_xa_iff, mem_zpowers_a_natCast_iff]
    refine ⟨fun ⟨hg1, hg2⟩ ↦ ?_, fun hg ↦ ?_⟩
    · rcases hg1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        refine hne ?_
        rcases hg2 with h | h | h | h
        · rw [QuaternionGroup.one_def] at h; nomatch h
        · rw [QuaternionGroup.xa.inj h]
        · nomatch h
        · exact zpowers_xa_eq_zpowers_xa_iff.mpr
            (Or.inr (by rw [← hcast]; exact QuaternionGroup.xa.inj h))
      · exact Or.inr rfl
      · exfalso
        have hsame :
            Subgroup.zpowers (QuaternionGroup.xa (j₁ + ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)))) =
              Subgroup.zpowers (QuaternionGroup.xa j₁) :=
          zpowers_xa_eq_zpowers_xa_iff.mpr (Or.inr (by rw [hcast]))
        have hsame2 :
            Subgroup.zpowers (QuaternionGroup.xa (j₁ + ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)))) =
              Subgroup.zpowers (QuaternionGroup.xa j₂) := by
          rcases hg2 with h | h | h | h
          · rw [QuaternionGroup.one_def] at h; nomatch h
          · rw [QuaternionGroup.xa.inj h]
          · nomatch h
          · exact zpowers_xa_eq_zpowers_xa_iff.mpr
              (Or.inr (by rw [← hcast]; exact QuaternionGroup.xa.inj h))
        exact hne (hsame.symm.trans hsame2)
    · rcases hg with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl))⟩

/-- For every `1 ≤ k`, the generalized quaternion group `QuaternionGroup (2 ^ k)` has difference
number `2`. -/
theorem differenceNumber_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    differenceNumber (QuaternionGroup (2 ^ k)) = 2 := by
  have : Finite (QuaternionGroup (2 ^ k)) :=
    (isGeneralizedQuaternionGroup_quaternionGroup_two_pow hk).finite
  have hn0 : (2 ^ k : ℕ) ≠ 0 := by have := two_le_two_pow hk; omega
  have hcast : ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) = 2 ^ k := by push_cast; rfl
  have hcard_center :
      Nat.card ↥(Subgroup.zpowers (QuaternionGroup.a (2 ^ k) : QuaternionGroup (2 ^ k))) = 2 := by
    rw [← hcast]
    exact (QuaternionGroup.natCard_subgroup_eq_two_iff hn0).mpr rfl
  have hge : 2 ≤ differenceNumber (QuaternionGroup (2 ^ k)) := by
    let M := TauCeti.quaternionRotations (2 ^ k)
    let N := Subgroup.zpowers (QuaternionGroup.xa (0 : ZMod (2 * 2 ^ k)))
    have hM : M ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) :=
      (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mpr (Or.inl rfl)
    have hN : N ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) :=
      (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mpr (Or.inr ⟨0, rfl⟩)
    have hMN : M ≠ N := fun heq ↦ by
      have hmemN : QuaternionGroup.xa (0 : ZMod (2 * 2 ^ k)) ∈ N := Subgroup.mem_zpowers _
      rw [← heq] at hmemN
      exact TauCeti.xa_notMem_quaternionRotations 0 hmemN
    have hcardM : 2 < Nat.card M := by
      rw [natCard_quaternionRotations_two_pow]
      have := two_le_two_pow hk; rw [pow_succ']; omega
    have hcardN : 2 < Nat.card N := by rw [natCard_zpowers_xa_two_pow hk]; omega
    exact two_le_differenceNumber_iff.mpr ⟨M, hM, N, hN, hMN, hcardM, hcardN⟩
  have hle : differenceNumber (QuaternionGroup (2 ^ k)) ≤ 2 := by
    obtain ⟨M, hM, N, hN, heq⟩ :=
      exists_mem_maximalCyclicSubgroups_subgroupDiffCard_eq (G := QuaternionGroup (2 ^ k))
    rw [← heq]
    by_cases hMN : M = N
    · rw [hMN, subgroupDiffCard_self]; omega
    · have hinf := inf_maximalCyclicSubgroups_quaternionGroup_two_pow hk hM hN hMN
      have hcard_inf₁ : Nat.card ↥(M ⊓ N) = 2 := hinf ▸ hcard_center
      have hcard_inf₂ : Nat.card ↥(N ⊓ M) = 2 := by rw [inf_comm, hcard_inf₁]
      rw [subgroupDiffCard_def, ncard_sdiff_subgroup, ncard_sdiff_subgroup, hcard_inf₁, hcard_inf₂]
      rcases (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mp hM with
        hMR | ⟨j, rfl⟩
      · rcases (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mp hN with
          hNR | ⟨j, rfl⟩
        · exact (hMN (hMR.trans hNR.symm)).elim
        · rw [natCard_zpowers_xa_two_pow hk]; omega
      · rw [natCard_zpowers_xa_two_pow hk]; omega
  omega

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) has difference number
$\partial(Q_8) = 2$. -/
theorem differenceNumber_quaternionGroup_two : differenceNumber (QuaternionGroup 2) = 2 :=
  differenceNumber_quaternionGroup_two_pow (k := 1) le_rfl

/-- Every generalized quaternion group `G` has difference number $\partial(G) = 2$. -/
theorem IsGeneralizedQuaternionGroup.differenceNumber_eq_two {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) : differenceNumber G = 2 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternionGroup_iff.mp hG
  rw [differenceNumber_congr e, differenceNumber_quaternionGroup_two_pow hk]

/-- In any generalized quaternion group `G`, every pair of maximal cyclic subgroups has nontrivial
intersection (`M ⊓ N ≠ ⊥`). -/
theorem IsGeneralizedQuaternionGroup.inf_maximalCyclicSubgroups_ne_bot {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) {M N : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) (hN : N ∈ Group.maximalCyclicSubgroups G) :
    M ⊓ N ≠ ⊥ := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternionGroup_iff.mp hG
  have hn0 : (2 ^ k : ℕ) ≠ 0 := by have := two_le_two_pow hk; omega
  let zQ : QuaternionGroup (2 ^ k) := QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))
  have hzQ_ne : zQ ≠ 1 := fun h1 ↦ by
    have hord : orderOf zQ = 2 := (QuaternionGroup.orderOf_eq_two_iff hn0).mpr rfl
    rw [h1, orderOf_one] at hord; omega
  have hmemQ : ∀ K ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)), zQ ∈ K := by
    intro K hK
    rcases (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mp hK with rfl | ⟨j, rfl⟩
    · exact TauCeti.a_mem_quaternionRotations _
    · exact mem_zpowers_xa_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hMQ : M.map e.toMonoidHom ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) :=
    Group.mem_maximalCyclicSubgroups_iff.mpr
      ((Group.isMaximalCyclicSubgroup_map_iff e).mpr (Group.mem_maximalCyclicSubgroups_iff.mp hM))
  have hNQ : N.map e.toMonoidHom ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) :=
    Group.mem_maximalCyclicSubgroups_iff.mpr
      ((Group.isMaximalCyclicSubgroup_map_iff e).mpr (Group.mem_maximalCyclicSubgroups_iff.mp hN))
  obtain ⟨x₁, hx₁M, hx₁eq⟩ := hmemQ _ hMQ
  obtain ⟨x₂, hx₂N, hx₂eq⟩ := hmemQ _ hNQ
  have hx12 : x₁ = x₂ := e.injective (hx₁eq.trans hx₂eq.symm)
  intro hbot
  have hx₁_one : x₁ = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨hx₁M, hx12 ▸ hx₂N⟩)
  exact hzQ_ne (hx₁eq.symm.trans (hx₁_one ▸ map_one e.toMonoidHom))

/-- Every generalized quaternion group `G` has at most one maximal cyclic subgroup of order
strictly greater than `4`. -/
theorem IsGeneralizedQuaternionGroup.subsingleton_maximalCyclicSubgroups_four_lt_card
    {G : Type*} [Group G] (hG : IsGeneralizedQuaternionGroup G) :
    {M ∈ Group.maximalCyclicSubgroups G | 4 < Nat.card M}.Subsingleton := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternionGroup_iff.mp hG
  rintro M₁ ⟨hM₁, hcard₁⟩ M₂ ⟨hM₂, hcard₂⟩
  have hrot_eq : ∀ K : Subgroup G, K ∈ Group.maximalCyclicSubgroups G → 4 < Nat.card K →
      K.map e.toMonoidHom = TauCeti.quaternionRotations (2 ^ k) := by
    intro K hK hcardK
    have hKQ : K.map e.toMonoidHom ∈ Group.maximalCyclicSubgroups (QuaternionGroup (2 ^ k)) :=
      Group.mem_maximalCyclicSubgroups_iff.mpr
        ((Group.isMaximalCyclicSubgroup_map_iff e).mpr
          (Group.mem_maximalCyclicSubgroups_iff.mp hK))
    have hcardKQ : 4 < Nat.card ↥(K.map e.toMonoidHom) := by
      rwa [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]
    rcases (mem_maximalCyclicSubgroups_quaternionGroup_two_pow_iff hk).mp hKQ with hR | ⟨j, hj⟩
    · exact hR
    · rw [hj, natCard_zpowers_xa_two_pow hk] at hcardKQ; omega
  exact Subgroup.map_injective (f := e.toMonoidHom) e.injective
    ((hrot_eq M₁ hM₁ hcard₁).trans (hrot_eq M₂ hM₂ hcard₂).symm)

end GeneralizedQuaternion

/-! ### 2. Finite $p$-Groups with a Unique Subgroup of Order $p$ -/

section UniqueSubgroupPrimeOrder

/-- A nontrivial finite `p`-group `G` possesses a unique subgroup of order `p` if and only if `G`
is either cyclic or a generalized quaternion group. -/
theorem existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_isGeneralizedQuaternionGroup
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card H = p) ↔ IsCyclic G ∨ IsGeneralizedQuaternionGroup G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hG.existsUnique_subgroup_card_eq_prime_iff, isGeneralizedQuaternionGroup_iff]
  refine or_congr_right ⟨And.right, fun hQ ↦ ?_⟩
  exact ⟨(isGeneralizedQuaternionGroup_iff.mpr hQ).eq_two_of_isPGroup hp hG, hQ⟩

end UniqueSubgroupPrimeOrder

/-! ### 3. Components of `properPowerGraph` and Elements of Order $p$ -/

section ProperPowerGraphComponents

private lemma subgroup_eq_of_card_eq_of_le_zpowers {G : Type*} [Group G] [Finite G] {w : G}
    {H K : Subgroup G} (hH : H ≤ Subgroup.zpowers w) (hK : K ≤ Subgroup.zpowers w)
    (hcard : Nat.card H = Nat.card K) : H = K := by
  let Z := Subgroup.zpowers w
  have hHZ : Nat.card ↥(H.subgroupOf Z) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv
  have hKZ : Nat.card ↥(K.subgroupOf Z) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv
  have hsub : H.subgroupOf Z = K.subgroupOf Z :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hHZ.trans (hcard.trans hKZ.symm))
  calc
    H = (H.subgroupOf Z).map Z.subtype := (Subgroup.map_subgroupOf_eq_of_le hH).symm
    _ = (K.subgroupOf Z).map Z.subtype := congrArg (Subgroup.map Z.subtype) hsub
    _ = K := Subgroup.map_subgroupOf_eq_of_le hK

private lemma exists_orderOf_eq_prime_le_zpowers_and_reachable
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (u : ({1}ᶜ : Set G)) :
    ∃ x : ({1}ᶜ : Set G), orderOf x.1 = p ∧ Subgroup.zpowers x.1 ≤ Subgroup.zpowers u.1 ∧
      (properPowerGraph G).Reachable u x := by
  have : Fact p.Prime := ⟨hp⟩
  have hu1 : u.1 ≠ 1 := Set.mem_compl_singleton_iff.mp u.2
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow u.1
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    exact hu1 (orderOf_eq_one_iff.mp hm)
  let g : G := u.1 ^ (p ^ (m - 1))
  have hg_ord : orderOf g = p := by
    rw [orderOf_pow, hm, Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega : m - 1 ≤ m)),
      Nat.pow_div (by omega) hp.pos, show m - (m - 1) = 1 by omega, pow_one]
  have hg1 : g ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hg_ord, h1, orderOf_one])
  let x : ({1}ᶜ : Set G) := ⟨g, Set.mem_compl_singleton_iff.mpr hg1⟩
  have hx_mem : x.1 ∈ Subgroup.zpowers u.1 := Subgroup.npow_mem_zpowers u.1 (p ^ (m - 1))
  refine ⟨x, hg_ord, Subgroup.zpowers_le.mpr hx_mem, ?_⟩
  by_cases hne : u = x
  · exact hne ▸ .rfl
  · exact SimpleGraph.Adj.reachable (properPowerGraph_adj.mpr
      (Group.powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne, Or.inr hx_mem⟩))

private lemma subgroup_card_prime_eq_of_adj_properPowerGraph
    {G : Type*} [Group G] [Finite G] {p : ℕ} {u v : ({1}ᶜ : Set G)}
    (hadj : (properPowerGraph G).Adj u v) {H K : Subgroup G}
    (hHcard : Nat.card H = p) (hKcard : Nat.card K = p)
    (hHu : H ≤ Subgroup.zpowers u.1) (hKv : K ≤ Subgroup.zpowers v.1) : H = K := by
  rcases (Group.powerGraph_adj.mp (properPowerGraph_adj.mp hadj)).2 with huv | hvu
  · exact subgroup_eq_of_card_eq_of_le_zpowers (hHu.trans (Subgroup.zpowers_le.mpr huv)) hKv
      (hHcard.trans hKcard.symm)
  · exact subgroup_eq_of_card_eq_of_le_zpowers hHu (hKv.trans (Subgroup.zpowers_le.mpr hvu))
      (hHcard.trans hKcard.symm)

private lemma subgroup_card_prime_eq_of_walk_properPowerGraph
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    {u v : ({1}ᶜ : Set G)} (w : (properPowerGraph G).Walk u v) {H K : Subgroup G}
    (hHcard : Nat.card H = p) (hKcard : Nat.card K = p)
    (hHu : H ≤ Subgroup.zpowers u.1) (hKv : K ≤ Subgroup.zpowers v.1) : H = K := by
  induction w generalizing H with
  | nil =>
    exact subgroup_eq_of_card_eq_of_le_zpowers hHu hKv (hHcard.trans hKcard.symm)
  | @cons u m v hadj rest ih =>
    obtain ⟨x, hx_ord, hxm, -⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG m
    have hx_card : Nat.card ↥(Subgroup.zpowers x.1) = p := (Nat.card_zpowers x.1).trans hx_ord
    have hHx : H = Subgroup.zpowers x.1 :=
      subgroup_card_prime_eq_of_adj_properPowerGraph hadj hHcard hx_card hHu hxm
    exact hHx.trans (ih hx_card hxm hKv)

/-- In a finite `p`-group `G`, two vertices `u, v` of `properPowerGraph G` are mutually reachable
if and only if `Subgroup.zpowers u.1` and `Subgroup.zpowers v.1` share a common subgroup of
cardinality `p`. -/
theorem reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    {u v : ({1}ᶜ : Set G)} :
    (properPowerGraph G).Reachable u v ↔
      ∃ H : Subgroup G, Nat.card H = p ∧ H ≤ Subgroup.zpowers u.1 ∧ H ≤ Subgroup.zpowers v.1 := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨H, hHcard, hHu, hHv⟩ ↦ ?_⟩
  · obtain ⟨x, hx_ord, hxu, -⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG u
    obtain ⟨y, hy_ord, hyv, -⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG v
    have hx_card : Nat.card ↥(Subgroup.zpowers x.1) = p := (Nat.card_zpowers x.1).trans hx_ord
    have hy_card : Nat.card ↥(Subgroup.zpowers y.1) = p := (Nat.card_zpowers y.1).trans hy_ord
    have hxy : Subgroup.zpowers x.1 = Subgroup.zpowers y.1 :=
      subgroup_card_prime_eq_of_walk_properPowerGraph hp hG w hx_card hy_card hxu hyv
    exact ⟨Subgroup.zpowers x.1, hx_card, hxu, hxy ▸ hyv⟩
  · obtain ⟨x, hx_ord, hxu, hrux⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG u
    obtain ⟨y, hy_ord, hyv, hrvy⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG v
    have hx_card : Nat.card ↥(Subgroup.zpowers x.1) = p := (Nat.card_zpowers x.1).trans hx_ord
    have hy_card : Nat.card ↥(Subgroup.zpowers y.1) = p := (Nat.card_zpowers y.1).trans hy_ord
    have hxH : Subgroup.zpowers x.1 = H :=
      subgroup_eq_of_card_eq_of_le_zpowers hxu hHu (hx_card.trans hHcard.symm)
    have hyH : Subgroup.zpowers y.1 = H :=
      subgroup_eq_of_card_eq_of_le_zpowers hyv hHv (hy_card.trans hHcard.symm)
    have hrxy : (properPowerGraph G).Reachable x y := by
      obtain rfl | hne := eq_or_ne x y
      · exact .rfl
      · have hx_in_y : x.1 ∈ Subgroup.zpowers y.1 :=
          (hxH.trans hyH.symm) ▸ Subgroup.mem_zpowers x.1
        exact SimpleGraph.Adj.reachable (properPowerGraph_adj.mpr
          (Group.powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne, Or.inl hx_in_y⟩))
    exact hrux.trans (hrxy.trans hrvy.symm)

/-- In a finite `p`-group `G`, two elements `u, v : ({1}ᶜ : Set G)` of order `p` lie in the same
connected component of `properPowerGraph G` if and only if they generate the same subgroup of
order `p`. -/
theorem reachable_properPowerGraph_iff_zpowers_eq_of_orderOf_eq_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    {u v : ({1}ᶜ : Set G)} (hu : orderOf u.1 = p) (hv : orderOf v.1 = p) :
    (properPowerGraph G).Reachable u v ↔ Subgroup.zpowers u.1 = Subgroup.zpowers v.1 := by
  rw [reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime hp hG]
  have hu_card : Nat.card ↥(Subgroup.zpowers u.1) = p := (Nat.card_zpowers u.1).trans hu
  have hv_card : Nat.card ↥(Subgroup.zpowers v.1) = p := (Nat.card_zpowers v.1).trans hv
  refine ⟨fun ⟨H, hHcard, hHu, hHv⟩ ↦ ?_,
    fun heq ↦ ⟨Subgroup.zpowers u.1, hu_card, le_rfl, heq.le⟩⟩
  have h1 : Subgroup.zpowers u.1 = H :=
    subgroup_eq_of_card_eq_of_le_zpowers le_rfl hHu (hu_card.trans hHcard.symm)
  have h2 : Subgroup.zpowers v.1 = H :=
    subgroup_eq_of_card_eq_of_le_zpowers le_rfl hHv (hv_card.trans hHcard.symm)
  exact h1.trans h2.symm

/-- In a finite `p`-group `G`, if subgroups `H, K ≤ G` have trivial intersection (`H ⊓ K = ⊥`),
then non-identity elements `u ∈ H \ {1}` and `v ∈ K \ {1}` lie in distinct connected components of
`properPowerGraph G`. -/
theorem not_reachable_properPowerGraph_of_inf_eq_bot
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    {H K : Subgroup G} (hinf : H ⊓ K = ⊥) {u v : ({1}ᶜ : Set G)}
    (hu : u.1 ∈ H) (hv : v.1 ∈ K) :
    ¬ (properPowerGraph G).Reachable u v := by
  rw [reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime hp hG]
  rintro ⟨L, hLcard, hLu, hLv⟩
  have hLbot : L ≤ ⊥ :=
    hinf ▸ le_inf (hLu.trans (Subgroup.zpowers_le.mpr hu))
      (hLv.trans (Subgroup.zpowers_le.mpr hv))
  rw [le_bot_iff.mp hLbot, Subgroup.card_bot] at hLcard
  exact hp.ne_one hLcard.symm

/-- In any finite `p`-group `G`, every connected component `C` of `properPowerGraph G` contains
exactly `p - 1` elements of order `p`. -/
theorem ncard_orderOf_eq_prime_in_properPowerGraph_component
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (C : (properPowerGraph G).ConnectedComponent) :
    {v : ({1}ᶜ : Set G) | v ∈ C ∧ orderOf v.1 = p}.ncard = p - 1 := by
  induction C using SimpleGraph.ConnectedComponent.ind with | h u₀ =>
  obtain ⟨x₀, hx₀_ord, -, hru₀x₀⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG u₀
  let H₀ := Subgroup.zpowers x₀.1
  have hH₀_card : Nat.card H₀ = p := (Nat.card_zpowers x₀.1).trans hx₀_ord
  have hCeq : (properPowerGraph G).connectedComponentMk u₀ =
      (properPowerGraph G).connectedComponentMk x₀ :=
    SimpleGraph.ConnectedComponent.sound hru₀x₀
  rw [hCeq]
  have hset_eq :
      {v : ({1}ᶜ : Set G) |
        v ∈ (properPowerGraph G).connectedComponentMk x₀ ∧ orderOf v.1 = p} =
        {v : ({1}ᶜ : Set G) | v.1 ∈ H₀} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    change ((properPowerGraph G).connectedComponentMk v =
        (properPowerGraph G).connectedComponentMk x₀ ∧ orderOf v.1 = p) ↔ v.1 ∈ H₀
    rw [SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun ⟨hr, hv_ord⟩ ↦ ?_, fun hvH ↦ ?_⟩
    · have hz := (reachable_properPowerGraph_iff_zpowers_eq_of_orderOf_eq_prime
        hp hG hv_ord hx₀_ord).mp hr
      change v.1 ∈ Subgroup.zpowers x₀.1
      rw [← hz]
      exact Subgroup.mem_zpowers v.1
    · have hv1 : v.1 ≠ 1 := Set.mem_compl_singleton_iff.mp v.2
      have hdvd : orderOf v.1 ∣ p := by
        have hcoe : orderOf (⟨v.1, hvH⟩ : H₀) = orderOf v.1 :=
          (Subgroup.orderOf_coe (⟨v.1, hvH⟩ : H₀)).symm
        rw [← hH₀_card, ← hcoe]
        exact orderOf_dvd_natCard _
      have hv_ord : orderOf v.1 = p :=
        ((Nat.dvd_prime hp).mp hdvd).resolve_left (mt orderOf_eq_one_iff.mp hv1)
      have hz_eq : Subgroup.zpowers v.1 = H₀ :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hvH)
          (by rw [hH₀_card, Nat.card_zpowers, hv_ord])
      exact ⟨(reachable_properPowerGraph_iff_zpowers_eq_of_orderOf_eq_prime
        hp hG hv_ord hx₀_ord).mpr hz_eq, hv_ord⟩
  have himg :
      Subtype.val '' {v : ({1}ᶜ : Set G) | v.1 ∈ H₀} = (H₀ : Set G) \ {1} := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_compl_singleton_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]
    exact ⟨fun ⟨a, ha1, haH, hga⟩ ↦ ⟨hga ▸ haH, hga ▸ ha1⟩,
      fun ⟨hgH, hg1⟩ ↦ ⟨g, hg1, hgH, rfl⟩⟩
  rw [hset_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr H₀.one_mem) (Set.toFinite _),
    ← Nat.card_coe_set_eq (H₀ : Set G), Set.ncard_singleton]
  exact congrArg (· - 1) hH₀_card

end ProperPowerGraphComponents

/-! ### 4. Connectedness of `properPowerGraph` and Vertex Connectivity One -/

section ProperPowerGraphConnectivity

private lemma preconnected_properPowerGraph_iff_existsUnique_subgroup_card_eq_prime
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (properPowerGraph G).Preconnected ↔ ∃! H : Subgroup G, Nat.card H = p := by
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let u₀ : ({1}ᶜ : Set G) := ⟨g₀, Set.mem_compl_singleton_iff.mpr hg₀⟩
  obtain ⟨x₀, hx₀_ord, -, -⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG u₀
  have hx₀_card : Nat.card ↥(Subgroup.zpowers x₀.1) = p := (Nat.card_zpowers x₀.1).trans hx₀_ord
  refine ⟨fun hpre ↦ ⟨Subgroup.zpowers x₀.1, hx₀_card, fun H hH ↦ ?_⟩,
    fun ⟨H₀, hH₀, huniq⟩ u v ↦ ?_⟩
  · have hHcyc : IsCyclic H := @isCyclic_of_prime_card H _ p ⟨hp⟩ hH
    obtain ⟨y, rfl⟩ := H.isCyclic_iff_exists_zpowers_eq.mp hHcyc
    have hy_ord : orderOf y = p := (Nat.card_zpowers y).symm.trans hH
    have hy1 : y ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hy_ord, h1, orderOf_one])
    let vy : ({1}ᶜ : Set G) := ⟨y, Set.mem_compl_singleton_iff.mpr hy1⟩
    exact (reachable_properPowerGraph_iff_zpowers_eq_of_orderOf_eq_prime
      hp hG hy_ord hx₀_ord).mp (hpre vy x₀)
  · obtain ⟨x, hx_ord, hxu, -⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG u
    obtain ⟨y, hy_ord, hyv, -⟩ := exists_orderOf_eq_prime_le_zpowers_and_reachable hp hG v
    have hxH₀ : Subgroup.zpowers x.1 = H₀ := huniq _ ((Nat.card_zpowers x.1).trans hx_ord)
    have hyH₀ : Subgroup.zpowers y.1 = H₀ := huniq _ ((Nat.card_zpowers y.1).trans hy_ord)
    exact (reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime hp hG).mpr
      ⟨H₀, hH₀, hxH₀ ▸ hxu, hyH₀ ▸ hyv⟩

/-- For any finite `p`-group `G`, `properPowerGraph G` is preconnected if and only if `G` is
either cyclic or a generalized quaternion group. -/
theorem preconnected_properPowerGraph_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (properPowerGraph G).Preconnected ↔ IsCyclic G ∨ IsGeneralizedQuaternionGroup G := by
  by_cases hsub : Subsingleton G
  · have hsub_compl : Subsingleton ({1}ᶜ : Set G) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact iff_of_true SimpleGraph.Preconnected.of_subsingleton (Or.inl isCyclic_of_subsingleton)
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    rw [preconnected_properPowerGraph_iff_existsUnique_subgroup_card_eq_prime hp hG,
      existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_isGeneralizedQuaternionGroup hp hG]

/-- For any nontrivial finite `p`-group `G`, `properPowerGraph G` is connected if and only if `G`
is either cyclic or a generalized quaternion group. -/
theorem connected_properPowerGraph_iff
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (properPowerGraph G).Connected ↔ IsCyclic G ∨ IsGeneralizedQuaternionGroup G := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hne : Nonempty ({1}ᶜ : Set G) := ⟨⟨g, Set.mem_compl_singleton_iff.mpr hg⟩⟩
  rw [SimpleGraph.connected_iff, and_iff_left hne, preconnected_properPowerGraph_iff hp hG]

/-- For any finite `p`-group `G`, `{1}` is a vertex cutset of `Group.powerGraph G` if and only if
`G` is neither cyclic nor a generalized quaternion group. -/
theorem isVertexCutset_singleton_one_powerGraph_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsVertexCutset (Group.powerGraph G) {1} ↔
      ¬ IsCyclic G ∧ ¬ IsGeneralizedQuaternionGroup G := by
  rw [isVertexCutset_iff, ← properPowerGraph_def, preconnected_properPowerGraph_iff hp hG, not_or]

/-- For any finite `p`-group `G` that is neither cyclic nor a generalized quaternion group, the
vertex connectivity of `Group.powerGraph G` equals `1`. -/
theorem vertexConnectivity_powerGraph_eq_one_of_not_isCyclic_not_isGeneralizedQuaternionGroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hncyc : ¬ IsCyclic G) (hnquat : ¬ IsGeneralizedQuaternionGroup G) :
    (Group.powerGraph G).vertexConnectivity = 1 := by
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    hncyc (@isCyclic_of_subsingleton G _ hsub)
  have hcut : IsVertexCutset (Group.powerGraph G) {1} :=
    (isVertexCutset_singleton_one_powerGraph_iff hp hG).mpr ⟨hncyc, hnquat⟩
  have hle : (Group.powerGraph G).vertexConnectivity ≤ 1 :=
    (vertexConnectivity_le_encard_of_isVertexCutset hcut).trans_eq (Set.encard_singleton (1 : G))
  have hvc1 : (Group.powerGraph G).IsVertexConnected ((1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_one, SimpleGraph.isVertexConnected_one]
    exact ⟨Group.connected_powerGraph G, hnt⟩
  have hge : 1 ≤ (Group.powerGraph G).vertexConnectivity := by
    simpa using (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 1).mp hvc1
  exact le_antisymm hle hge

/-- Positive non-cyclic benchmark witness: `properPowerGraph (QuaternionGroup 2)` is connected. -/
theorem connected_properPowerGraph_quaternionGroup_two :
    (properPowerGraph (QuaternionGroup 2)).Connected := by
  have hQ := isGeneralizedQuaternionGroup_quaternionGroup_two
  have : Finite (QuaternionGroup 2) := hQ.finite
  have : Nontrivial (QuaternionGroup 2) := hQ.nontrivial
  exact (connected_properPowerGraph_iff Nat.prime_two hQ.isPGroup_two).mpr (Or.inr hQ)

/-- Negative benchmark witness: the Klein four-group $\mathbb{Z}_2 \times \mathbb{Z}_2$ has
disconnected proper power graph and power-graph vertex connectivity `1`. -/
theorem vertexConnectivity_powerGraph_zmod_two_prod :
    (Group.powerGraph (Multiplicative (ZMod 2 × ZMod 2))).vertexConnectivity = 1 := by
  let E := Multiplicative (ZMod 2 × ZMod 2)
  have hcard : Nat.card E = 2 ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; rfl
  have hP : IsPGroup 2 E := IsPGroup.of_card hcard
  have hncyc : ¬ IsCyclic E := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    have hsq : g ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
      obtain ⟨a, b⟩ := Multiplicative.toAdd g; fin_cases a <;> fin_cases b <;> decide
    have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 2) hsq
    omega
  have hnquat : ¬ IsGeneralizedQuaternionGroup E := fun hQ ↦ by
    obtain ⟨k, hk, hk_card⟩ := hQ.exists_natCard_eq
    have hgt : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  exact vertexConnectivity_powerGraph_eq_one_of_not_isCyclic_not_isGeneralizedQuaternionGroup
    Nat.prime_two hP hncyc hnquat

end ProperPowerGraphConnectivity

end Papers.arxiv_2310_11809
