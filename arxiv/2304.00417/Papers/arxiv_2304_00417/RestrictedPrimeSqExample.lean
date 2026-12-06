module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_00417.NonSplittingExamples

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Bases

/-!
# Restricted Prime-Square Non-Splitting Example (Remark 4.5)

This module constructs the locally compact totally disconnected second-countable non-discrete
Abelian group $X$ of Remark 4.5 of `arXiv:2304.00417v1` under standard Lean axioms:

* `RestrictedPrimeSqDual`: the restricted product
  $Y \le \prod_{k \ge 0} \mathbb{Z}/p_{k+2}^2\mathbb{Z}$ relative to the compact open subgroup
  $F = \prod_{k \ge 0} p_{k+2}(\mathbb{Z}/p_{k+2}^2\mathbb{Z})$.
* `compactCoreSubgroup_map_aut_eq`: every topological automorphism $\beta \in \mathrm{Aut}(Y)$
  leaves $F$ invariant ($\beta(F) = F$).
* `RestrictedPrimeSqPrimal`: the dual LCA group $X = \widehat{Y}$, proved to be
  second-countable, Polish, totally disconnected, non-discrete, and not topologically isomorphic
  to $C \times D$ for any compact group $C$ and discrete group $D$.

## Main declarations

* `Papers.arxiv_2304_00417.primeAt`,
  `Papers.arxiv_2304_00417.primeSqCoreSubgroup`,
  `Papers.arxiv_2304_00417.RestrictedPrimeSqDual`,
  `Papers.arxiv_2304_00417.CompactCoreSubgroup`,
  `Papers.arxiv_2304_00417.compactCoreSubgroup_map_aut_eq`,
  `Papers.arxiv_2304_00417.RestrictedPrimeSqPrimal`,
  `Papers.arxiv_2304_00417.not_exists_restrictedPrimeSqPrimal_equiv_prod`.

## Source correspondence

* Section 4 (`arXiv:2304.00417v1`, lines 706–747): Remark 4.5 group and
  invariance infrastructure.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### Remark 4.5: Restricted Product $Y$ and Non-Splitting Dual $X$ -/

section RestrictedPrimeSqGroup

/-- The $(k + 2)$-nd prime ($5, 7, 11, \dots$), matching the 1-indexed sequence $p_3, p_4, \dots$
in Remark 4.5 (`main.tex` line 709). -/
def primeAt (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 2)

theorem primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 2)

theorem primeAt_strictMono : StrictMono primeAt :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp fun _ _ h ↦ Nat.add_lt_add_right h 2

theorem five_le_primeAt (k : ℕ) : 5 ≤ primeAt k := by
  have h0_ge : 2 ≤ Nat.nth Nat.Prime 0 :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
  have h01 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime Nat.zero_lt_one
  have h1k : Nat.nth Nat.Prime 1 < Nat.nth Nat.Prime (k + 2) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hne4 : Nat.nth Nat.Prime (k + 2) ≠ 4 := fun h4 ↦
    absurd (h4 ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 2))
      (by decide : ¬ Nat.Prime 4)
  change 5 ≤ Nat.nth Nat.Prime (k + 2)
  omega

theorem primeAt_coprime_sq {j k : ℕ} (hjk : j ≠ k) :
    Nat.Coprime (primeAt j ^ 2) (primeAt k ^ 2) :=
  ((Nat.coprime_primes (primeAt_prime j) (primeAt_prime k)).mpr
    (primeAt_strictMono.injective.ne hjk)).pow 2 2

/-- The order-$p$ subgroup $K_k = p_k (\mathbb{Z}/p_k^2\mathbb{Z}) \le \mathbb{Z}/p_k^2\mathbb{Z}$
(`main.tex` line 710). -/
@[expose]
def primeSqCoreSubgroup (k : ℕ) : AddSubgroup (ZMod (primeAt k ^ 2)) :=
  AddSubgroup.zmultiples (primeAt k : ZMod (primeAt k ^ 2))

theorem mem_primeSqCoreSubgroup_iff {k : ℕ} {x : ZMod (primeAt k ^ 2)} :
    x ∈ primeSqCoreSubgroup k ↔ primeAt k • x = 0 := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨m, rfl⟩
    change primeAt k • (m • (primeAt k : ZMod (primeAt k ^ 2))) = 0
    rw [nsmul_eq_mul, zsmul_eq_mul]
    have hp2 : (primeAt k : ZMod (primeAt k ^ 2)) * (primeAt k : ZMod (primeAt k ^ 2)) = 0 := by
      rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
    rw [mul_left_comm, hp2, mul_zero]
  · have hp_pos := (primeAt_prime k).pos
    have _ : NeZero (primeAt k ^ 2) := ⟨pow_ne_zero 2 hp_pos.ne'⟩
    have hmul0 : ((primeAt k * x.val : ℕ) : ZMod (primeAt k ^ 2)) = 0 := by
      push_cast; simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hx
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left hp_pos
      (by simpa [sq] using (ZMod.natCast_eq_zero_iff _ _).mp hmul0)
    refine ⟨(c : ℤ), ?_⟩
    change (c : ℤ) • (primeAt k : ZMod (primeAt k ^ 2)) = x
    rw [zsmul_eq_mul]
    calc ((c : ℤ) : ZMod (primeAt k ^ 2)) * (primeAt k : ZMod (primeAt k ^ 2))
        = ((primeAt k * c : ℕ) : ZMod (primeAt k ^ 2)) := by push_cast; ring
      _ = x := by rw [← hc, ZMod.natCast_zmod_val]

/-- The restricted-product subgroup $Y \le \prod_{k \ge 0} \mathbb{Z}/p_{k+2}^2\mathbb{Z}$
(`main.tex` line 713). -/
@[expose]
def restrictedPrimeSqSubgroup : AddSubgroup (∀ k : ℕ, ZMod (primeAt k ^ 2)) where
  carrier := {y : ∀ k : ℕ, ZMod (primeAt k ^ 2) | {k : ℕ | y k ∉ primeSqCoreSubgroup k}.Finite}
  zero_mem' := by simp [(primeSqCoreSubgroup _).zero_mem]
  add_mem' {x y} hx hy := (hx.union hy).subset fun k hk ↦ by
    change x k + y k ∉ primeSqCoreSubgroup k at hk
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hk ((primeSqCoreSubgroup k).add_mem hnot.1 hnot.2)
  neg_mem' {x} hx := hx.subset fun k hk ↦ by
    change -x k ∉ primeSqCoreSubgroup k at hk
    simpa [Set.mem_ofPred_eq, AddSubgroup.neg_mem_iff] using hk

/-- Restricted product Abelian group $Y$ of Remark 4.5 (`main.tex` line 713). -/
abbrev RestrictedPrimeSqDual : Type := ↥restrictedPrimeSqSubgroup

private lemma mem_restrictedPrimeSqSubgroup {y : ∀ k : ℕ, ZMod (primeAt k ^ 2)} :
    y ∈ restrictedPrimeSqSubgroup ↔ {k : ℕ | y k ∉ primeSqCoreSubgroup k}.Finite := Iff.rfl

private def restrictedSingle (k : ℕ) (a : ZMod (primeAt k ^ 2)) : RestrictedPrimeSqDual :=
  ⟨Pi.single (M := fun j ↦ ZMod (primeAt j ^ 2)) k a, (Set.finite_singleton k).subset fun j hj ↦ by
    change Pi.single (M := fun j ↦ ZMod (primeAt j ^ 2)) k a j ∉ primeSqCoreSubgroup j at hj
    by_contra hjk; simp only [Set.mem_singleton_iff] at hjk
    exact hj (by
      rw [Pi.single_eq_of_ne (M := fun j ↦ ZMod (primeAt j ^ 2)) hjk]
      exact (primeSqCoreSubgroup j).zero_mem)⟩

/-- Compact open core subgroup $F = \prod_{k \ge 0} K_k \le Y$ (`main.tex` line 717). -/
@[expose]
def CompactCoreSubgroup : AddSubgroup RestrictedPrimeSqDual where
  carrier := {y : RestrictedPrimeSqDual | ∀ k : ℕ, y.1 k ∈ primeSqCoreSubgroup k}
  zero_mem' k := (primeSqCoreSubgroup k).zero_mem
  add_mem' hx hy k := (primeSqCoreSubgroup k).add_mem (hx k) (hy k)
  neg_mem' hx k := (primeSqCoreSubgroup k).neg_mem (hx k)

/-- Basic compact open neighborhoods $U_n = \{y \in F : y_k = 0 \text{ for all } k < n\}$ of $0$
in `RestrictedPrimeSqDual`. -/
@[expose]
def coreNbhd (n : ℕ) : Set RestrictedPrimeSqDual :=
  {y : RestrictedPrimeSqDual | y ∈ CompactCoreSubgroup ∧ ∀ k < n, y.1 k = 0}

private lemma coreNbhd_zero_eq : coreNbhd 0 = CompactCoreSubgroup := by ext y; simp [coreNbhd]

/-- Filter basis at $0$ defining the locally compact topology on `RestrictedPrimeSqDual`. -/
@[expose, instance_reducible]
def restrictedPrimeSqFilterBasis : AddGroupFilterBasis RestrictedPrimeSqDual :=
  addGroupFilterBasisOfComm (Set.range coreNbhd) ⟨coreNbhd 0, 0, rfl⟩
    (by
      rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨coreNbhd (max m n), ⟨max m n, rfl⟩, fun y hy ↦
        ⟨⟨hy.1, fun k hk ↦ hy.2 k (by omega)⟩, ⟨hy.1, fun k hk ↦ hy.2 k (by omega)⟩⟩⟩)
    (by rintro _ ⟨n, rfl⟩; exact ⟨CompactCoreSubgroup.zero_mem, fun _ _ ↦ rfl⟩)
    (by
      rintro _ ⟨n, rfl⟩; refine ⟨coreNbhd n, ⟨n, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨CompactCoreSubgroup.add_mem ha.1 hb.1, fun k hk ↦ by
        change a.1 k + b.1 k = 0; rw [ha.2 k hk, hb.2 k hk, add_zero]⟩)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨coreNbhd n, ⟨n, rfl⟩, fun y hy ↦ ⟨CompactCoreSubgroup.neg_mem hy.1, fun k hk ↦ ?_⟩⟩
      change -y.1 k = 0; rw [hy.2 k hk, neg_zero])

instance instTopologicalSpaceRestrictedPrimeSqDual : TopologicalSpace RestrictedPrimeSqDual :=
  restrictedPrimeSqFilterBasis.topology

instance instIsTopologicalAddGroupRestrictedPrimeSqDual :
    IsTopologicalAddGroup RestrictedPrimeSqDual :=
  restrictedPrimeSqFilterBasis.isTopologicalAddGroup

instance instT2SpaceRestrictedPrimeSqDual : T2Space RestrictedPrimeSqDual := by
  rw [restrictedPrimeSqFilterBasis.t2Space_iff_sInter_subset rfl]
  intro y hy; rw [Set.mem_singleton_iff]
  exact Subtype.ext (funext fun k ↦ (hy (coreNbhd (k + 1)) ⟨k + 1, rfl⟩).2 k (Nat.lt_succ_self k))

theorem isOpen_compactCoreSubgroup : IsOpen (CompactCoreSubgroup : Set RestrictedPrimeSqDual) := by
  refine AddSubgroup.isOpen_of_mem_nhds CompactCoreSubgroup (g := (0 : RestrictedPrimeSqDual)) ?_
  rw [← coreNbhd_zero_eq]; exact restrictedPrimeSqFilterBasis.mem_nhds_zero ⟨0, rfl⟩

private def compactCoreEquivProd : CompactCoreSubgroup ≃+ (∀ k : ℕ, primeSqCoreSubgroup k) where
  toFun y k := ⟨y.1.1 k, y.2 k⟩
  invFun z := ⟨⟨fun k ↦ (z k).1, by
    rw [mem_restrictedPrimeSqSubgroup, show {k : ℕ | (z k).1 ∉ primeSqCoreSubgroup k} = ∅
      from by ext k; simp]
    exact Set.finite_empty⟩, fun k ↦ (z k).2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma continuous_compactCoreEquivProd : Continuous compactCoreEquivProd := by
  refine continuous_of_continuousAt_zero compactCoreEquivProd ?_
  change Tendsto compactCoreEquivProd (𝓝 0) (𝓝 0)
  rw [nhds_pi]; intro U hU; rw [Filter.mem_pi'] at hU; rcases hU with ⟨I, t, ht, hI_sub⟩
  have hpre : (Subtype.val ⁻¹' coreNbhd (I.sup id + 1) : Set CompactCoreSubgroup) ∈
      𝓝 (0 : CompactCoreSubgroup) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (restrictedPrimeSqFilterBasis.mem_nhds_zero ⟨I.sup id + 1, rfl⟩)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hpre fun y hy ↦ hI_sub fun k hk ↦ ?_
  have hyk : compactCoreEquivProd y k = 0 :=
    Subtype.ext (hy.2 k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
  rw [hyk]; exact mem_of_mem_nhds (ht k)

private lemma continuous_compactCoreEquivProd_symm : Continuous compactCoreEquivProd.symm := by
  refine continuous_of_continuousAt_zero compactCoreEquivProd.symm ?_
  rw [ContinuousAt, map_zero, nhds_induced, tendsto_comap_iff]
  change Tendsto (Subtype.val ∘ compactCoreEquivProd.symm)
    (𝓝 (0 : ∀ k : ℕ, primeSqCoreSubgroup k)) (𝓝 (0 : RestrictedPrimeSqDual))
  intro U hU; rw [restrictedPrimeSqFilterBasis.nhds_zero_hasBasis.mem_iff] at hU
  rcases hU with ⟨_, ⟨N, rfl⟩, hN_sub⟩
  have hpi : {z : ∀ k : ℕ, primeSqCoreSubgroup k | ∀ k ∈ Finset.range N, z k = 0} ∈
      𝓝 (0 : ∀ k : ℕ, primeSqCoreSubgroup k) := by
    rw [nhds_pi, Filter.mem_pi']
    exact ⟨Finset.range N, fun _ ↦ {0}, fun _ ↦ (isOpen_discrete _).mem_nhds rfl, fun _ hz ↦ hz⟩
  rw [Filter.mem_map]
  exact Filter.mem_of_superset hpi fun z hz ↦ hN_sub
    ⟨(compactCoreEquivProd.symm z).2,
      fun k hk ↦ congrArg Subtype.val (hz k (Finset.mem_range.mpr hk))⟩

private def compactCoreTopEquivProd :
    CompactCoreSubgroup ≃ₜ+ (∀ k : ℕ, primeSqCoreSubgroup k) :=
  { compactCoreEquivProd with
    continuous_toFun := continuous_compactCoreEquivProd
    continuous_invFun := continuous_compactCoreEquivProd_symm }

instance instCompactSpaceCompactCoreSubgroup : CompactSpace CompactCoreSubgroup := by
  have _ : ∀ k : ℕ, NeZero (primeAt k ^ 2) := fun k ↦ ⟨pow_ne_zero 2 (primeAt_prime k).pos.ne'⟩
  have _ : ∀ k : ℕ, Finite (primeSqCoreSubgroup k) := fun _ ↦ Subtype.finite
  have _ : ∀ k : ℕ, CompactSpace (primeSqCoreSubgroup k) := fun _ ↦ inferInstance
  exact compactCoreTopEquivProd.symm.toHomeomorph.compactSpace

instance instLocallyCompactSpaceRestrictedPrimeSqDual :
    LocallyCompactSpace RestrictedPrimeSqDual := by
  have hcomp : IsCompact (CompactCoreSubgroup : Set RestrictedPrimeSqDual) :=
    isCompact_iff_compactSpace.mpr instCompactSpaceCompactCoreSubgroup
  refine LocallyCompactSpace.mk fun x U hxU ↦ ?_
  rw [(restrictedPrimeSqFilterBasis.nhds_hasBasis x).mem_iff] at hxU
  rcases hxU with ⟨_, ⟨n, rfl⟩, hnU⟩
  have hcore_closed : IsClosed (coreNbhd n) := by
    have heq : coreNbhd n = (CompactCoreSubgroup : Set RestrictedPrimeSqDual) ∩
        ⋂ k ∈ Finset.range n, {y : RestrictedPrimeSqDual | y.1 k = 0} := by
      ext y; simp [coreNbhd, Finset.mem_range]
    rw [heq]
    refine hcomp.isClosed.inter (isClosed_biInter fun k _ ↦ isOpen_compl_iff.mp ?_)
    have hopen : IsOpen {y : RestrictedPrimeSqDual | y.1 k ≠ 0} := by
      rw [isOpen_iff_mem_nhds]; intro y hy
      have hy_nhds : (fun z ↦ y + z) '' coreNbhd (k + 1) ∈ 𝓝 y := by
        rw [(restrictedPrimeSqFilterBasis.nhds_hasBasis y).mem_iff]
        exact ⟨coreNbhd (k + 1), ⟨k + 1, rfl⟩, Subset.rfl⟩
      refine Filter.mem_of_superset hy_nhds ?_
      rintro _ ⟨z, hz, rfl⟩
      change y.1 k + z.1 k ≠ 0; rw [hz.2 k (Nat.lt_succ_self k), add_zero]; exact hy
    have hcompl : ({y : RestrictedPrimeSqDual | y.1 k = 0}ᶜ) =
        {y : RestrictedPrimeSqDual | y.1 k ≠ 0} := rfl
    rwa [hcompl]
  refine ⟨(fun y ↦ x + y) '' coreNbhd n, ?_, hnU,
    (hcomp.of_isClosed_subset hcore_closed fun _ hy ↦ hy.1).image
      (continuous_const.add continuous_id)⟩
  rw [(restrictedPrimeSqFilterBasis.nhds_hasBasis x).mem_iff]
  exact ⟨coreNbhd n, ⟨n, rfl⟩, Subset.rfl⟩

private def shiftCoreHomeomorph (x : RestrictedPrimeSqDual) :
    CompactCoreSubgroup ≃ₜ
      ((fun y : RestrictedPrimeSqDual ↦ x + y) '' (CompactCoreSubgroup : Set RestrictedPrimeSqDual))
    where
  toFun y := ⟨x + y.1, y.1, y.2, rfl⟩
  invFun z := ⟨z.1 - x, by
    rcases z.2 with ⟨y, hy, hxy⟩
    rw [← hxy, add_sub_cancel_left]
    exact hy⟩
  left_inv y := Subtype.ext (add_sub_cancel_left x y.1)
  right_inv z := Subtype.ext (add_sub_cancel x z.1)
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

instance instTotallyDisconnectedSpaceRestrictedPrimeSqDual :
    TotallyDisconnectedSpace RestrictedPrimeSqDual := by
  have _ : TotallyDisconnectedSpace CompactCoreSubgroup := by
    have _ : ∀ k : ℕ, TotallyDisconnectedSpace (primeSqCoreSubgroup k) := fun _ ↦ inferInstance
    exact compactCoreTopEquivProd.symm.toHomeomorph.totallyDisconnectedSpace
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro x
  let Sx : Set RestrictedPrimeSqDual :=
    (fun y : RestrictedPrimeSqDual ↦ x + y) '' (CompactCoreSubgroup : Set RestrictedPrimeSqDual)
  have hsub : connectedComponent x ⊆ Sx := isPreconnected_connectedComponent.subset_isClopen
    ⟨((isCompact_iff_compactSpace.mpr instCompactSpaceCompactCoreSubgroup).image
        (continuous_const.add continuous_id)).isClosed,
      (Homeomorph.addLeft x).isOpenMap _ isOpen_compactCoreSubgroup⟩
    ⟨x, mem_connectedComponent, ⟨0, CompactCoreSubgroup.zero_mem, add_zero x⟩⟩
  have hSx_td : IsTotallyDisconnected Sx := by
    have h1 := (IsEmbedding.subtypeVal.isTotallyDisconnected_range).mpr
      ((shiftCoreHomeomorph x).totallyDisconnectedSpace)
    rwa [Subtype.range_coe] at h1
  exact Subset.antisymm (fun y hy ↦ (hSx_td (connectedComponent x) hsub
    isPreconnected_connectedComponent mem_connectedComponent hy).symm)
    (singleton_subset_iff.mpr mem_connectedComponent)

private lemma countable_quotient_compactCoreSubgroup :
    Countable (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) := by
  have _ : ∀ k : ℕ, NeZero (primeAt k ^ 2) := fun k ↦ ⟨pow_ne_zero 2 (primeAt_prime k).pos.ne'⟩
  let S_fin := {y : ∀ k : ℕ, ZMod (primeAt k ^ 2) // {k : ℕ | y k ≠ 0}.Finite}
  have _ : Countable S_fin := countable_finSupportedPi
  let π : S_fin → (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) := fun y ↦
    QuotientAddGroup.mk ⟨y.1, mem_restrictedPrimeSqSubgroup.mpr
      (y.2.subset fun k hk h0 ↦ hk (by rw [h0]; exact (primeSqCoreSubgroup k).zero_mem))⟩
  refine Surjective.countable (f := π) fun q ↦ ?_
  classical
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  let y₀ : ∀ k : ℕ, ZMod (primeAt k ^ 2) :=
    fun k ↦ if y.1 k ∈ primeSqCoreSubgroup k then 0 else y.1 k
  have hy₀_fin : {k : ℕ | y₀ k ≠ 0}.Finite :=
    (mem_restrictedPrimeSqSubgroup.mp y.2).subset fun k hk ↦ by
      change y₀ k ≠ 0 at hk
      change y.1 k ∉ primeSqCoreSubgroup k
      intro hmem
      simp [y₀, hmem] at hk
  refine ⟨⟨y₀, hy₀_fin⟩, QuotientAddGroup.eq.mpr fun k ↦ ?_⟩
  change -y₀ k + y.1 k ∈ primeSqCoreSubgroup k
  by_cases hmem : y.1 k ∈ primeSqCoreSubgroup k
  · simp [y₀, hmem]
  · simp [y₀, hmem, (primeSqCoreSubgroup k).zero_mem]

instance instSecondCountableTopologyRestrictedPrimeSqDual :
    SecondCountableTopology RestrictedPrimeSqDual := by
  classical
  have _ : Countable (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) :=
    countable_quotient_compactCoreSubgroup
  have _ (k : ℕ) : NeZero (primeAt k ^ 2) := ⟨pow_ne_zero 2 (primeAt_prime k).pos.ne'⟩
  have _ (k : ℕ) : Finite (primeSqCoreSubgroup k) := Subtype.finite
  have instPiSC : SecondCountableTopology (∀ k : ℕ, primeSqCoreSubgroup k) :=
    @TopologicalSpace.instSecondCountableTopologyForallOfCountable ℕ
      (fun k ↦ primeSqCoreSubgroup k) _ _ fun _ ↦ secondCountableTopology_of_countable_discrete
  have instCoreSC : SecondCountableTopology CompactCoreSubgroup :=
    @Homeomorph.secondCountableTopology _ _ _ _ instPiSC
      compactCoreTopEquivProd.toHomeomorph
  let rep : (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) → RestrictedPrimeSqDual := fun q ↦
    (QuotientAddGroup.mk_surjective q).choose
  let U : (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) → Set RestrictedPrimeSqDual := fun q ↦
    (fun y ↦ rep q + y) '' (CompactCoreSubgroup : Set RestrictedPrimeSqDual)
  have _ (q) : SecondCountableTopology (U q) :=
    @Homeomorph.secondCountableTopology _ _ _ _ instCoreSC
      (shiftCoreHomeomorph (rep q)).symm
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun q ↦ (Homeomorph.addLeft (rep q)).isOpenMap _ isOpen_compactCoreSubgroup) ?_
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let q := QuotientAddGroup.mk (s := CompactCoreSubgroup) x
  exact ⟨q, x - rep q, (QuotientAddGroup.eq_zero_iff _).mp (by
    rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.mk_surjective q).choose_spec, sub_self]),
    add_sub_cancel (rep q) x⟩

theorem restrictedPrimeSqDual_nondiscrete : ¬ DiscreteTopology RestrictedPrimeSqDual := by
  intro _
  have h0_nhds : ({(0 : RestrictedPrimeSqDual)} : Set RestrictedPrimeSqDual) ∈
      𝓝 (0 : RestrictedPrimeSqDual) := (isOpen_discrete _).mem_nhds rfl
  rw [restrictedPrimeSqFilterBasis.nhds_zero_hasBasis.mem_iff] at h0_nhds
  rcases h0_nhds with ⟨_, ⟨n, rfl⟩, hn_sub⟩
  let z := restrictedSingle n (primeAt n : ZMod (primeAt n ^ 2))
  have hz_mem : z ∈ coreNbhd n := ⟨fun k ↦ by
    by_cases hkn : k = n
    · subst hkn; exact ⟨1, by simp [z, restrictedSingle]⟩
    · simp [z, restrictedSingle, Pi.single_eq_of_ne (M := fun j ↦ ZMod (primeAt j ^ 2)) hkn,
        (primeSqCoreSubgroup k).zero_mem],
    fun k hk ↦ by
      simp [z, restrictedSingle, Pi.single_eq_of_ne (M := fun j ↦ ZMod (primeAt j ^ 2)) hk.ne]⟩
  have hcoord := congrFun (congrArg Subtype.val (Set.mem_singleton_iff.mp (hn_sub hz_mem))) n
  simp only [z, restrictedSingle, Pi.single_eq_same, AddSubgroup.coe_zero, Pi.zero_apply] at hcoord
  have h5 := five_le_primeAt n
  have _ : NeZero (primeAt n ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have hle := Nat.le_of_dvd (by omega)
    ((ZMod.natCast_eq_zero_iff (primeAt n) (primeAt n ^ 2)).mp hcoord)
  nlinarith

instance instMeasurableSpaceRestrictedPrimeSqDual : MeasurableSpace RestrictedPrimeSqDual :=
  borel RestrictedPrimeSqDual

instance instBorelSpaceRestrictedPrimeSqDual : BorelSpace RestrictedPrimeSqDual := ⟨rfl⟩

private def coordSubgroup (k : ℕ) : AddSubgroup RestrictedPrimeSqDual where
  carrier := {y : RestrictedPrimeSqDual | ∀ j : ℕ, j ≠ k → y.1 j = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy j hj := by change x.1 j + y.1 j = 0; rw [hx j hj, hy j hj, add_zero]
  neg_mem' {x} hx j hj := by change -x.1 j = 0; rw [hx j hj, neg_zero]

private lemma mem_coordSubgroup_iff_nsmul_sq_eq_zero (k : ℕ) (y : RestrictedPrimeSqDual) :
    y ∈ coordSubgroup k ↔ (primeAt k ^ 2) • y = 0 := by
  refine ⟨fun hy ↦ Subtype.ext (funext fun j ↦ ?_), fun hy j hj ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk; change (primeAt j ^ 2) • y.1 j = 0; simp [nsmul_eq_mul]
    · change (primeAt k ^ 2) • y.1 j = 0; rw [hy j hjk, smul_zero]
  · have hj0 : (primeAt k ^ 2) • y.1 j = 0 := congrFun (congrArg Subtype.val hy) j
    have hunit : IsUnit ((primeAt k ^ 2 : ℕ) : ZMod (primeAt j ^ 2)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (primeAt_coprime_sq hj.symm)
    rw [nsmul_eq_mul] at hj0; exact hunit.mul_right_eq_zero.mp hj0

private def coordCore (k : ℕ) : AddSubgroup RestrictedPrimeSqDual :=
  (coordSubgroup k).map (primeAt k • AddMonoidHom.id RestrictedPrimeSqDual)

private lemma mem_coordCore_iff (k : ℕ) (y : RestrictedPrimeSqDual) :
    y ∈ coordCore k ↔ y.1 k ∈ primeSqCoreSubgroup k ∧ ∀ j : ℕ, j ≠ k → y.1 j = 0 := by
  have _ : NeZero (primeAt k ^ 2) := ⟨pow_ne_zero 2 (primeAt_prime k).pos.ne'⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨((x.1 k).val : ℤ), ?_⟩, fun j hj ↦ ?_⟩
    · change ((x.1 k).val : ℤ) • (primeAt k : ZMod (primeAt k ^ 2)) = (primeAt k • x).1 k
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm,
        ← nsmul_eq_mul]; rfl
    · change primeAt k • x.1 j = 0; rw [hx j hj, smul_zero]
  · rintro ⟨⟨m, hm⟩, hy_zero⟩
    refine ⟨restrictedSingle k (m : ZMod (primeAt k ^ 2)),
      fun j hj ↦ by
        simp [restrictedSingle, Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) hj],
      Subtype.ext (funext fun j ↦ ?_)⟩
    change primeAt k • (restrictedSingle k (m : ZMod (primeAt k ^ 2))).1 j = y.1 j
    by_cases hjk : j = k
    · subst hjk
      simp only [restrictedSingle, Pi.single_eq_same, nsmul_eq_mul]
      change (primeAt j : ZMod (primeAt j ^ 2)) * (m : ZMod (primeAt j ^ 2)) = y.1 j
      rw [mul_comm, ← zsmul_eq_mul]; exact hm
    · simp [restrictedSingle, Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) hjk,
        hy_zero j hjk]

/-- Every topological automorphism $\beta \in \mathrm{Aut}(Y)$ of `RestrictedPrimeSqDual` leaves
`CompactCoreSubgroup` invariant: $\beta(F) = F$ (`main.tex` line 737). -/
theorem compactCoreSubgroup_map_aut_eq
    (β : RestrictedPrimeSqDual ≃ₜ+ RestrictedPrimeSqDual) :
    CompactCoreSubgroup.map β.toAddMonoidHom = CompactCoreSubgroup := by
  let finCore : AddSubgroup RestrictedPrimeSqDual := ⨆ k : ℕ, coordCore k
  have hcoord_inv (k : ℕ) : (coordSubgroup k).map β.toAddMonoidHom = coordSubgroup k := by
    ext y; rw [AddSubgroup.mem_map]
    refine ⟨?_, fun hy ↦ ⟨β.symm y, ?_, β.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_coordSubgroup_iff_nsmul_sq_eq_zero] at hx ⊢; rw [← map_nsmul, hx, map_zero]
    · rw [mem_coordSubgroup_iff_nsmul_sq_eq_zero] at hy ⊢; rw [← map_nsmul, hy, map_zero]
  have hcore_inv (k : ℕ) : (coordCore k).map β.toAddMonoidHom = coordCore k := by
    ext y; rw [AddSubgroup.mem_map]
    refine ⟨?_, fun ⟨z, hz, hyz⟩ ↦ ?_⟩
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨β z, (hcoord_inv k).le ⟨z, hz, rfl⟩, ?_⟩
      change (primeAt k • AddMonoidHom.id RestrictedPrimeSqDual) (β z) =
        β ((primeAt k • AddMonoidHom.id RestrictedPrimeSqDual) z)
      simp [map_nsmul]
    · obtain ⟨w, hw, hzw⟩ := (hcoord_inv k).ge hz
      refine ⟨(primeAt k • AddMonoidHom.id RestrictedPrimeSqDual) w, ⟨w, hw, rfl⟩, ?_⟩
      change β (primeAt k • w) = y
      rw [map_nsmul]
      calc primeAt k • β w = primeAt k • z := congrArg (primeAt k • ·) hzw
        _ = y := hyz
  have hfin_inv : finCore.map β.toAddMonoidHom = finCore := by
    dsimp only [finCore]; rw [AddSubgroup.map_iSup]; exact iSup_congr hcore_inv
  have hclosure : closure (finCore : Set RestrictedPrimeSqDual) =
      (CompactCoreSubgroup : Set RestrictedPrimeSqDual) := by
    have hfin_le : finCore ≤ CompactCoreSubgroup := iSup_le fun k y hy k' ↦ by
      obtain ⟨hyk, hy_zero⟩ := (mem_coordCore_iff k y).mp hy
      by_cases hkk' : k' = k
      · subst hkk'; exact hyk
      · rw [hy_zero k' hkk']; exact (primeSqCoreSubgroup k').zero_mem
    refine Subset.antisymm
      (closure_minimal hfin_le (CompactCoreSubgroup.isClosed_of_isOpen isOpen_compactCoreSubgroup))
      fun y hy ↦ ?_
    rw [mem_closure_iff_nhds_basis (restrictedPrimeSqFilterBasis.nhds_hasBasis y)]
    rintro _ ⟨n, rfl⟩
    let z : RestrictedPrimeSqDual := ⟨fun k ↦ if k < n then y.1 k else 0,
      (Set.finite_Iio n).subset fun k hk ↦ by
        change (if k < n then y.1 k else 0) ∉ primeSqCoreSubgroup k at hk
        by_contra hlt; simp only [Set.mem_Iio] at hlt
        exact hk (by rw [ite_eq_right hlt]; exact (primeSqCoreSubgroup k).zero_mem)⟩
    have hz_fin : z ∈ finCore := by
      have hz_sum : z = ∑ k ∈ Finset.range n, restrictedSingle k (y.1 k) := by
        apply Subtype.ext; ext j
        change z.1 j = (restrictedPrimeSqSubgroup.subtype
          (∑ k ∈ Finset.range n, restrictedSingle k (y.1 k))) j
        rw [map_sum]
        simp only [Finset.sum_apply, AddSubgroup.coe_subtype, restrictedSingle]
        change (if j < n then y.1 j else 0) = _
        by_cases hj : j < n
        · rw [ite_eq_left hj, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            simp [Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) (Ne.symm hkj)]
          · intro hnj; exact absurd (Finset.mem_range.mpr hj) hnj
        · rw [ite_eq_right hj, Finset.sum_eq_zero]
          intro k hk
          exact Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2))
            (by have := Finset.mem_range.mp hk; omega) _
      rw [hz_sum]
      refine AddSubgroup.sum_mem _ fun k _ ↦ AddSubgroup.mem_iSup_of_mem k ?_
      rw [mem_coordCore_iff]
      exact ⟨by simpa [restrictedSingle] using hy k,
        fun j hj ↦ by
          simp [restrictedSingle, Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) hj]⟩
    have hdiff : z - y ∈ coreNbhd n := ⟨fun k ↦ by
      by_cases hkn : k < n
      · change (if k < n then y.1 k else 0) - y.1 k ∈ primeSqCoreSubgroup k
        simp [hkn, (primeSqCoreSubgroup k).zero_mem]
      · change (if k < n then y.1 k else 0) - y.1 k ∈ primeSqCoreSubgroup k
        simp [hkn, (primeSqCoreSubgroup k).neg_mem (hy k)],
      fun k hk ↦ by change (if k < n then y.1 k else 0) - y.1 k = 0; simp [hk]⟩
    refine ⟨z, hz_fin, ?_⟩
    exact ⟨z - y, hdiff, add_sub_cancel y z⟩
  ext y
  change y ∈ (CompactCoreSubgroup.map β.toAddMonoidHom : Set RestrictedPrimeSqDual) ↔
    y ∈ (CompactCoreSubgroup : Set RestrictedPrimeSqDual)
  rw [AddSubgroup.coe_map, ← hclosure]
  change y ∈ β.toHomeomorph '' closure (finCore : Set RestrictedPrimeSqDual) ↔ _
  rw [β.toHomeomorph.image_closure]
  have himg : (β.toHomeomorph '' (finCore : Set RestrictedPrimeSqDual)) =
      (finCore : Set RestrictedPrimeSqDual) := by
    change (β.toAddMonoidHom : RestrictedPrimeSqDual → RestrictedPrimeSqDual) '' _ = _
    rw [← AddSubgroup.coe_map, hfin_inv]
  rw [himg]

/-- Locally compact Hausdorff second-countable nondiscrete totally disconnected dual group
$X = \widehat{Y}$ of Remark 4.5 (`main.tex` line 723). -/
abbrev RestrictedPrimeSqPrimal : Type := DualGroup RestrictedPrimeSqDual

instance instPolishSpaceRestrictedPrimeSqPrimal : PolishSpace RestrictedPrimeSqPrimal :=
  instPolishSpaceDualGroup RestrictedPrimeSqDual

private lemma quotient_compactCoreSubgroup_torsion :
    AddCommGroup.torsion (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) = ⊤ := by
  rw [eq_top_iff]; intro q _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  let S := (mem_restrictedPrimeSqSubgroup.mp y.2).toFinset
  let m : ℕ := ∏ k ∈ S, primeAt k
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m, Finset.prod_pos fun k _ ↦ (primeAt_prime k).pos, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  intro k; change m • y.1 k ∈ primeSqCoreSubgroup k
  by_cases hk : k ∈ S
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j ↦ primeAt j) hk
    change (∏ j ∈ S, primeAt j) • y.1 k ∈ primeSqCoreSubgroup k
    rw [hc, mul_comm, mul_smul, mem_primeSqCoreSubgroup_iff]
    have hp2 : (primeAt k * primeAt k) • y.1 k = 0 := by
      rw [← sq, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← mul_smul, ← mul_smul,
      show primeAt k * c * primeAt k = c * (primeAt k * primeAt k) by ring,
      mul_smul, hp2, smul_zero]
  · exact (primeSqCoreSubgroup k).nsmul_mem
      (by by_contra hnot; exact hk ((mem_restrictedPrimeSqSubgroup.mp y.2).mem_toFinset.mpr hnot)) m

private lemma map_mem_torsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ+ B) {a : A}
    (ha : a ∈ AddCommGroup.torsion A) : e a ∈ AddCommGroup.torsion B := by
  obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ha
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hna, map_zero]⟩

private lemma connectedComponentOfZero_annihilator_compactCore_eq_bot :
    AddSubgroup.connectedComponentOfZero
      (annihilatorDual CompactCoreSubgroup : AddSubgroup RestrictedPrimeSqPrimal) = ⊥ := by
  let F := CompactCoreSubgroup
  let AF : AddSubgroup RestrictedPrimeSqPrimal := annihilatorDual F
  have hF_closed : IsClosed (F : Set RestrictedPrimeSqDual) :=
    F.isClosed_of_isOpen isOpen_compactCoreSubgroup
  have _ : CompactSpace AF := isCompact_iff_compactSpace.mp
    (isCompact_annihilatorDual_of_isOpen isOpen_compactCoreSubgroup)
  let Q := RestrictedPrimeSqDual ⧸ F
  have _ : DiscreteTopology Q := QuotientAddGroup.discreteTopology isOpen_compactCoreSubgroup
  let eQ_dual : Q ≃ₜ+ DualGroup AF :=
    (bidualEquiv Q).trans (dualCongrEquiv (quotientDualEquiv F hF_closed))
  have hAF_dual_tor : AddCommGroup.torsion (DualGroup AF) = ⊤ := by
    rw [eq_top_iff]; intro ψ _
    obtain ⟨q, rfl⟩ := eQ_dual.surjective ψ
    have hq : q ∈ AddCommGroup.torsion Q := by rw [quotient_compactCoreSubgroup_torsion]; trivial
    exact map_mem_torsion eQ_dual hq
  have h1 := annihilatorDual_connectedComponentOfZero_eq_torsion AF
  rw [hAF_dual_tor] at h1
  have h2 := congrArg annihilatorPrimal h1
  rwa [annihilatorPrimal_annihilatorDual isClosed_connectedComponent, annihilatorPrimal_top] at h2

instance instTotallyDisconnectedSpaceRestrictedPrimeSqPrimal :
    TotallyDisconnectedSpace RestrictedPrimeSqPrimal := by
  let AF : AddSubgroup RestrictedPrimeSqPrimal := annihilatorDual CompactCoreSubgroup
  have hAF_open : IsOpen (AF : Set RestrictedPrimeSqPrimal) :=
    isOpen_annihilatorDual_of_isCompact
      (isCompact_iff_compactSpace.mpr instCompactSpaceCompactCoreSubgroup)
  have hAF_comp : IsCompact (AF : Set RestrictedPrimeSqPrimal) :=
    isCompact_annihilatorDual_of_isOpen isOpen_compactCoreSubgroup
  have hAF_td : TotallyDisconnectedSpace AF := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]; intro a
    have h0 : connectedComponent (0 : AF) = {0} := by
      ext y
      change y ∈ AddSubgroup.connectedComponentOfZero AF ↔ y = 0
      rw [connectedComponentOfZero_annihilator_compactCore_eq_bot, AddSubgroup.mem_bot]
    rw [← add_zero a]
    exact ((Homeomorph.addLeft a).image_connectedComponent (0 : AF)).symm.trans (by simp [h0])
  have hAF_sub_td : IsTotallyDisconnected (AF : Set RestrictedPrimeSqPrimal) := by
    have h1 := (IsEmbedding.subtypeVal.isTotallyDisconnected_range).mpr hAF_td
    simpa [Subtype.range_coe] using h1
  have hcc_sub : connectedComponent (0 : RestrictedPrimeSqPrimal) ⊆
      (AF : Set RestrictedPrimeSqPrimal) :=
    isPreconnected_connectedComponent.subset_isClopen ⟨hAF_comp.isClosed, hAF_open⟩
      ⟨0, mem_connectedComponent, AF.zero_mem⟩
  have hcc_eq : connectedComponent (0 : RestrictedPrimeSqPrimal) = {0} := Subset.antisymm
    (fun x hx ↦ (hAF_sub_td (connectedComponent (0 : RestrictedPrimeSqPrimal)) hcc_sub
      isPreconnected_connectedComponent mem_connectedComponent hx).symm)
    (singleton_subset_iff.mpr mem_connectedComponent)
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]; intro x
  rw [← add_zero x]
  exact ((Homeomorph.addLeft x).image_connectedComponent
    (0 : RestrictedPrimeSqPrimal)).symm.trans (by simp [hcc_eq])

theorem restrictedPrimeSqPrimal_nondiscrete : ¬ DiscreteTopology RestrictedPrimeSqPrimal := by
  intro _
  let F := CompactCoreSubgroup
  let AF : AddSubgroup RestrictedPrimeSqPrimal := annihilatorDual F
  have _ : CompactSpace AF := isCompact_iff_compactSpace.mp
    (isCompact_annihilatorDual_of_isOpen isOpen_compactCoreSubgroup)
  have _ : Finite AF := finite_of_compact_of_discrete
  let Q := RestrictedPrimeSqDual ⧸ F
  have _ : DiscreteTopology Q := QuotientAddGroup.discreteTopology isOpen_compactCoreSubgroup
  let eQ_dual : Q ≃ₜ+ DualGroup AF :=
    (bidualEquiv Q).trans
      (dualCongrEquiv (quotientDualEquiv F (F.isClosed_of_isOpen isOpen_compactCoreSubgroup)))
  have _ : Finite (DualGroup AF) := inferInstance
  have _ : Finite Q := Finite.of_equiv _ eQ_dual.toEquiv.symm
  let eBasis (k : ℕ) : Q := QuotientAddGroup.mk (restrictedSingle k 1)
  have hinj : Injective eBasis := fun j k hjk ↦ by
    by_contra hne
    rw [QuotientAddGroup.eq] at hjk
    have hmem := hjk k
    change -(restrictedSingle j 1).1 k + (restrictedSingle k 1).1 k ∈ primeSqCoreSubgroup k at hmem
    simp only [restrictedSingle,
      Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) (Ne.symm hne),
      Pi.single_eq_same, neg_zero, zero_add, mem_primeSqCoreSubgroup_iff, nsmul_eq_mul,
      mul_one] at hmem
    have h5 := five_le_primeAt k
    have _ : NeZero (primeAt k ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
    have hle := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff (primeAt k) (primeAt k ^ 2)).mp hmem)
    nlinarith
  exact absurd (Finite.of_injective eBasis hinj) Infinite.not_finite

theorem not_exists_restrictedPrimeSqPrimal_equiv_prod :
    ¬ ∃ (C D : Type) (_ : AddCommGroup C) (_ : TopologicalSpace C)
      (_ : IsTopologicalAddGroup C) (_ : CompactSpace C) (_ : T2Space C)
      (_ : AddCommGroup D) (_ : TopologicalSpace D) (_ : IsTopologicalAddGroup D)
      (_ : DiscreteTopology D),
      Nonempty (RestrictedPrimeSqPrimal ≃ₜ+ C × D) := by
  rintro ⟨C, D, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩
  let Δ := DualGroup C; let K := DualGroup D
  have _ : DiscreteTopology Δ := discreteTopology_dualGroup_of_compact
  have _ : CompactSpace K := compactSpace_dualGroup_of_discrete
  let f : RestrictedPrimeSqDual ≃ₜ+ Δ × K :=
    ((bidualEquiv RestrictedPrimeSqDual).trans (dualCongrEquiv e)).trans (dualProdEquiv C D)
  let K_sub := (AddSubgroup.prod ⊥ ⊤ : AddSubgroup (Δ × K)).map f.symm.toAddMonoidHom
  let Δ_sub := (AddSubgroup.prod ⊤ ⊥ : AddSubgroup (Δ × K)).map f.symm.toAddMonoidHom
  have hK_set : (K_sub : Set RestrictedPrimeSqDual) =
      f.symm '' (({(0 : Δ)} : Set Δ) ×ˢ (Set.univ : Set K)) := by
    ext y; simp only [K_sub, AddSubgroup.coe_map, Set.mem_image, SetLike.mem_coe,
      AddSubgroup.mem_prod, AddSubgroup.mem_bot, AddSubgroup.mem_top, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.exists]
    exact Iff.rfl
  have hK_comp : IsCompact (K_sub : Set RestrictedPrimeSqDual) :=
    hK_set ▸ (isCompact_singleton.prod isCompact_univ).image f.symm.continuous
  have hK_open : IsOpen (K_sub : Set RestrictedPrimeSqDual) :=
    hK_set ▸ f.symm.toHomeomorph.isOpenMap _ ((isOpen_discrete _).prod isOpen_univ)
  let π := QuotientAddGroup.mk' CompactCoreSubgroup
  have _ : DiscreteTopology (RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) :=
    QuotientAddGroup.discreteTopology isOpen_compactCoreSubgroup
  have himg_fin : (π '' (K_sub : Set RestrictedPrimeSqDual)).Finite :=
    (hK_comp.image QuotientAddGroup.continuous_mk).finite_of_discrete
  let cosetSup (q : RestrictedPrimeSqDual ⧸ CompactCoreSubgroup) : ℕ :=
    (mem_restrictedPrimeSqSubgroup.mp (QuotientAddGroup.mk_surjective q).choose.2).toFinset.sup id
      + 1
  let k₀ : ℕ := himg_fin.toFinset.sup cosetSup
  have hk₀ : ∀ z ∈ K_sub, ∀ k ≥ k₀, z.1 k ∈ primeSqCoreSubgroup k := fun z hz k hk ↦ by
    have hle_sup : cosetSup (π z) ≤ k :=
      (Finset.le_sup (himg_fin.mem_toFinset.mpr ⟨z, hz, rfl⟩)).trans hk
    let y := (QuotientAddGroup.mk_surjective (π z)).choose
    have hy_diff : z - y ∈ CompactCoreSubgroup := (QuotientAddGroup.eq_zero_iff _).mp (by
      rw [QuotientAddGroup.mk_sub]
      change π z - QuotientAddGroup.mk y = 0
      rw [(QuotientAddGroup.mk_surjective (π z)).choose_spec, sub_self])
    have hy_mem : y.1 k ∈ primeSqCoreSubgroup k := by
      by_contra hnot
      have hle : k ≤ (mem_restrictedPrimeSqSubgroup.mp y.2).toFinset.sup id :=
        Finset.le_sup (f := id) ((mem_restrictedPrimeSqSubgroup.mp y.2).mem_toFinset.mpr hnot)
      change (mem_restrictedPrimeSqSubgroup.mp y.2).toFinset.sup id + 1 ≤ k at hle_sup
      omega
    rw [show z.1 k = (z - y).1 k + y.1 k from by change z.1 k = z.1 k - y.1 k + y.1 k; ring]
    exact (primeSqCoreSubgroup k).add_mem (hy_diff k) hy_mem
  have hK_nhds : (K_sub : Set RestrictedPrimeSqDual) ∈ 𝓝 (0 : RestrictedPrimeSqDual) :=
    hK_open.mem_nhds K_sub.zero_mem
  rw [restrictedPrimeSqFilterBasis.nhds_zero_hasBasis.mem_iff] at hK_nhds
  rcases hK_nhds with ⟨_, ⟨k₁, rfl⟩, hk₁_sub⟩
  let k : ℕ := max k₀ k₁; let p : ℕ := primeAt k
  let ek := restrictedSingle k (1 : ZMod (p ^ 2))
  have hpek_K : p • ek ∈ K_sub := hk₁_sub ⟨fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; refine ⟨1, ?_⟩
      change (1 : ℤ) • (primeAt k : ZMod (primeAt k ^ 2)) =
        primeAt k • (restrictedSingle k 1).1 k
      simp [restrictedSingle, nsmul_eq_mul]
    · change p • (restrictedSingle k (1 : ZMod (p ^ 2))).1 j ∈ primeSqCoreSubgroup j
      simp [restrictedSingle, Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) hjk,
        (primeSqCoreSubgroup j).zero_mem],
    fun j hj ↦ by
      have hjk : j ≠ k := by omega
      change p • (restrictedSingle k (1 : ZMod (p ^ 2))).1 j = 0
      simp [restrictedSingle, Pi.single_eq_of_ne (M := fun i ↦ ZMod (primeAt i ^ 2)) hjk]⟩
  let d := f.symm ((f ek).1, 0); let z := f.symm (0, (f ek).2)
  have hd_mem : d ∈ Δ_sub := ⟨((f ek).1, 0), ⟨trivial, rfl⟩, rfl⟩
  have hz_mem : z ∈ K_sub := ⟨(0, (f ek).2), ⟨rfl, trivial⟩, rfl⟩
  have hek_split : ek = d + z := f.injective (by
    rw [map_add, f.apply_symm_apply, f.apply_symm_apply, Prod.mk_add_mk, add_zero, zero_add])
  have hpd_K : p • d ∈ K_sub := by
    rw [show p • d = p • ek - p • z from eq_sub_of_add_eq (by rw [← smul_add, ← hek_split])]
    exact K_sub.sub_mem hpek_K (K_sub.nsmul_mem hz_mem p)
  have hpd_Δ : p • d ∈ Δ_sub := Δ_sub.nsmul_mem hd_mem p
  have hpd_zero : p • d = 0 := by
    rcases hpd_Δ with ⟨⟨a, b⟩, ⟨_, hb⟩, hab⟩; rcases hpd_K with ⟨⟨a', b'⟩, ⟨ha', _⟩, ha'b'⟩
    have hfa : f (p • d) = (a, b) := by
      have : f (f.symm (a, b)) = (a, b) := f.apply_symm_apply (a, b)
      rwa [show f.symm (a, b) = p • d from hab] at this
    have hfb : f (p • d) = (a', b') := by
      have : f (f.symm (a', b')) = (a', b') := f.apply_symm_apply (a', b')
      rwa [show f.symm (a', b') = p • d from ha'b'] at this
    have ha0 : a = 0 := by
      have := congrArg Prod.fst (hfa.symm.trans hfb); rwa [show a' = 0 from ha'] at this
    exact f.injective (by rw [hfa, ha0, show b = 0 from hb]; exact (map_zero f).symm)
  have hpzk : p • z.1 k = 0 := (mem_primeSqCoreSubgroup_iff).mp (hk₀ z hz_mem k (le_max_left _ _))
  have hcoord : (p • ek).1 k = 0 := by
    have h1 := congrFun (congrArg Subtype.val (by rw [← smul_add, ← hek_split] :
      p • d + p • z = p • ek)) k
    change (p • d).1 k + p • z.1 k = (p • ek).1 k at h1
    rw [hpd_zero, hpzk] at h1; simpa using h1.symm
  simp only [ek, restrictedSingle, AddSubgroup.coe_nsmul, Pi.smul_apply, Pi.single_eq_same,
    nsmul_eq_mul, mul_one] at hcoord
  have h5 := five_le_primeAt k
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hcoord)
  nlinarith

end RestrictedPrimeSqGroup

end Papers.arxiv_2304_00417
