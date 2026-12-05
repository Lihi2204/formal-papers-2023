module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00417/README.md.
-/

public import Papers.arxiv_2304_00417.MainTheorem
public import Papers.arxiv_2304_00417.RestrictedPrimeSqExample

import Papers.arxiv_2304_00417.DiscreteHeyde
import Papers.arxiv_2304_00417.OddProfinite

/-!
# Characterization of Shifts of Haar Distributions on the Restricted Prime-Square Dual Group

This module formalizes the second half of Remark 4.5 of Gennadiy Feldman,
`arXiv:2304.00417v1`, proving under standard Lean axioms that the characterization of shifts of
Haar distributions on compact open subgroups holds on the non-product locally compact totally
disconnected second-countable Abelian group $X = \mathrm{RestrictedPrimeSqPrimal}$ constructed in
`Papers.arxiv_2304_00417.RestrictedPrimeSqExample`:

* `restrictedPrimeSqPrimal_haar_shift_of_charFunFunctionalEq`: measure-level characterization
  under `CharFunFunctionalEq α μ₁ μ₂` with $I \pm \alpha \in \mathrm{Aut}(X)$ and a non-zero
  absolutely continuous component with respect to a Haar measure $m_X$.
* `restrictedPrimeSqPrimal_heyde_characterization`: random-variable characterization for
  independent $X$-valued random variables $\xi_1, \xi_2$ when the conditional distribution of
  $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is symmetric.

## Main declarations

* `Papers.arxiv_2304_00417.restrictedPrimeSqPrimal_haar_shift_of_charFunFunctionalEq`,
  `Papers.arxiv_2304_00417.restrictedPrimeSqPrimal_heyde_characterization`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`), Section 4, Remark 4.5
  (`\label{re4}`, lines 725–757).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Dual Core Invariance, Two-Torsion Quotient, and Compact Open Localization -/

section RestrictedPrimeSqChar

private lemma isTopAut_id_add_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} (hIadd : IsTopAut (fun x : X ↦ x + α x)) :
    IsTopAut (fun x : X ↦ x + α.symm x) := by
  refine ⟨α.symm.trans hIadd.equiv, funext fun x ↦ ?_⟩
  change hIadd.equiv (α.symm x) = x + α.symm x
  rw [hIadd.equiv_apply, α.apply_symm_apply, add_comm]

private lemma isTopAut_id_sub_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {α : X ≃ₜ+ X} (hIsub : IsTopAut (fun x : X ↦ x - α x)) :
    IsTopAut (fun x : X ↦ x - α.symm x) := by
  let negEquiv : X ≃ₜ+ X :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, continuous_toFun := continuous_neg, continuous_invFun := continuous_neg }
  refine ⟨(α.symm.trans hIsub.equiv).trans negEquiv, funext fun x ↦ ?_⟩
  change -(hIsub.equiv (α.symm x)) = x - α.symm x
  rw [hIsub.equiv_apply, α.apply_symm_apply, neg_sub]

private lemma charFunFunctionalEq_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] {α : X ≃ₜ+ X} {μ₁ μ₂ : Measure X}
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    CharFunFunctionalEq α.symm μ₂ μ₁ := by
  intro u v
  have h := heq u ((adjointAut α).symm v)
  rw [(adjointAut α).apply_symm_apply v, adjointAut_symm] at h
  simpa only [mul_comm] using h

private def dualPrimalEquiv : RestrictedPrimeSqDual ≃ₜ+ DualGroup RestrictedPrimeSqPrimal :=
  bidualEquiv RestrictedPrimeSqDual

private def coreSubgroupInDual : AddSubgroup (DualGroup RestrictedPrimeSqPrimal) :=
  CompactCoreSubgroup.map dualPrimalEquiv.toAddMonoidHom

private lemma coreSubgroupInDual_isOpen :
    IsOpen (coreSubgroupInDual : Set (DualGroup RestrictedPrimeSqPrimal)) := by
  rw [coreSubgroupInDual, AddSubgroup.coe_map]
  exact dualPrimalEquiv.toHomeomorph.isOpenMap _ isOpen_compactCoreSubgroup

private lemma coreSubgroupInDual_isCompact :
    IsCompact (coreSubgroupInDual : Set (DualGroup RestrictedPrimeSqPrimal)) := by
  rw [coreSubgroupInDual, AddSubgroup.coe_map]
  exact (isCompact_iff_compactSpace.mpr instCompactSpaceCompactCoreSubgroup).image
    dualPrimalEquiv.continuous

private lemma coreSubgroupInDual_isClosed :
    IsClosed (coreSubgroupInDual : Set (DualGroup RestrictedPrimeSqPrimal)) :=
  coreSubgroupInDual.isClosed_of_isOpen coreSubgroupInDual_isOpen

private lemma coreSubgroupInDual_map_aut_eq
    (γ : DualGroup RestrictedPrimeSqPrimal ≃ₜ+ DualGroup RestrictedPrimeSqPrimal) :
    coreSubgroupInDual.map γ.toAddMonoidHom = coreSubgroupInDual := by
  let β : RestrictedPrimeSqDual ≃ₜ+ RestrictedPrimeSqDual :=
    (dualPrimalEquiv.trans γ).trans dualPrimalEquiv.symm
  have hβ := compactCoreSubgroup_map_aut_eq β
  ext w
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hmem : β y ∈ CompactCoreSubgroup := hβ.le ⟨y, hy, rfl⟩
    refine ⟨β y, hmem, ?_⟩
    change dualPrimalEquiv (dualPrimalEquiv.symm (γ (dualPrimalEquiv y))) = γ (dualPrimalEquiv y)
    exact dualPrimalEquiv.apply_symm_apply _
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hβ.ge hy
    refine ⟨dualPrimalEquiv z, ⟨z, hz, rfl⟩, ?_⟩
    have h1 := congrArg dualPrimalEquiv hzy
    change dualPrimalEquiv (dualPrimalEquiv.symm (γ (dualPrimalEquiv z))) = dualPrimalEquiv y at h1
    rwa [dualPrimalEquiv.apply_symm_apply] at h1

private lemma compactCoreSubgroup_two_nsmul_surjective {y : RestrictedPrimeSqDual}
    (hy : y ∈ CompactCoreSubgroup) :
    ∃ z ∈ CompactCoreSubgroup, 2 • z = y := by
  have hex : ∀ k : ℕ, ∃ d : ℤ,
      2 • (d • (primeAt k : ZMod (primeAt k ^ 2))) = y.1 k := fun k ↦ by
    obtain ⟨c, hc⟩ := hy k
    dsimp only at hc
    have hp_odd : Odd (primeAt k) :=
      (primeAt_prime k).odd_of_ne_two (by have := five_le_primeAt k; omega)
    rcases Int.even_or_odd c with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨d, ?_⟩
      rw [← hc, show c = 2 * d by omega, two_nsmul, ← two_zsmul, mul_zsmul]
    · obtain ⟨e, he⟩ := hp_odd
      refine ⟨d + e + 1, ?_⟩
      have hcp : (2 : ℤ) * (d + e + 1) = c + (primeAt k : ℤ) := by omega
      have hp2 : (primeAt k : ℤ) • (primeAt k : ZMod (primeAt k ^ 2)) = 0 := by
        rw [zsmul_eq_mul, Int.cast_natCast, ← sq, ← Nat.cast_pow, ZMod.natCast_self]
      rw [two_nsmul, ← two_zsmul, ← mul_zsmul, hcp, add_zsmul]
      exact (congrArg₂ (· + ·) hc hp2).trans (add_zero _)
  choose d hd using hex
  let z : RestrictedPrimeSqDual :=
    ⟨fun k ↦ d k • (primeAt k : ZMod (primeAt k ^ 2)),
      (Set.finite_empty).subset fun k hk ↦ hk ⟨d k, rfl⟩⟩
  refine ⟨z, fun k ↦ ⟨d k, rfl⟩, Subtype.ext (funext fun k ↦ ?_)⟩
  exact hd k

private lemma quotient_annihilatorPrimal_coreSubgroup_no_two_torsion
    (q : RestrictedPrimeSqPrimal ⧸ annihilatorPrimal coreSubgroupInDual)
    (hq2 : 2 • q = 0) : q = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [QuotientAddGroup.eq_zero_iff, mem_annihilatorPrimal]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := compactCoreSubgroup_two_nsmul_surjective hy
  let w : coreSubgroupInDual := ⟨dualPrimalEquiv z, z, hz, rfl⟩
  let ψ := (primalQuotientDualEquiv coreSubgroupInDual coreSubgroupInDual_isClosed).symm w
  have hqψ : charPair (QuotientAddGroup.mk x :
      RestrictedPrimeSqPrimal ⧸ annihilatorPrimal coreSubgroupInDual) ψ =
      charPair x (dualPrimalEquiv z) :=
    charPair_primalQuotientDualEquiv_symm_mk coreSubgroupInDual_isClosed w x
  have h1 : charPair (QuotientAddGroup.mk x :
      RestrictedPrimeSqPrimal ⧸ annihilatorPrimal coreSubgroupInDual) (2 • ψ) = 1 := by
    rw [charPair_nsmul_right, ← charPair_nsmul_left, hq2, charPair_zero_left]
  rw [charPair_nsmul_right, hqψ] at h1
  rw [map_nsmul, charPair_nsmul_right]
  exact h1

private lemma isOddTorsion_and_finite_pSocle_quotient_coreSubgroup_comap
    {E : AddSubgroup (DualGroup RestrictedPrimeSqPrimal)}
    (hE_open : IsOpen (E : Set (DualGroup RestrictedPrimeSqPrimal)))
    (hE_le : E ≤ coreSubgroupInDual) :
    let EY := E.comap dualPrimalEquiv.toAddMonoidHom
    (∀ q : RestrictedPrimeSqDual ⧸ EY, ∃ M : ℕ, 0 < M ∧ Odd M ∧ M • q = 0) ∧
      (∀ p : OddPrime, Finite (AddCommGroup.pSocle (RestrictedPrimeSqDual ⧸ EY) p.1)) := by
  let EY : AddSubgroup RestrictedPrimeSqDual := E.comap dualPrimalEquiv.toAddMonoidHom
  have hEY_open : IsOpen (EY : Set RestrictedPrimeSqDual) :=
    hE_open.preimage dualPrimalEquiv.continuous
  have hEY_le : EY ≤ CompactCoreSubgroup := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hE_le hy
    exact dualPrimalEquiv.injective hzy ▸ hz
  have hEY_nhds : (EY : Set RestrictedPrimeSqDual) ∈ 𝓝 (0 : RestrictedPrimeSqDual) :=
    hEY_open.mem_nhds EY.zero_mem
  rw [restrictedPrimeSqFilterBasis.nhds_zero_hasBasis.mem_iff] at hEY_nhds
  rcases hEY_nhds with ⟨_, ⟨n, rfl⟩, hn_sub⟩
  refine ⟨fun q ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    let S : Finset ℕ := Finset.range n ∪ y.2.toFinset
    let M : ℕ := ∏ k ∈ S, primeAt k ^ 2
    have hM_pos : 0 < M := Finset.prod_pos fun k _ ↦ pow_pos (primeAt_prime k).pos 2
    have hM_odd : Odd M := by
      have hodd_prod : ∀ T : Finset ℕ, Odd (∏ k ∈ T, primeAt k ^ 2) := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact ((primeAt_prime a).odd_of_ne_two
            (by have := five_le_primeAt a; omega)).pow.mul ih
      exact hodd_prod S
    have hMy_core : M • y ∈ coreNbhd n := by
      have hkill_S : ∀ k ∈ S, (M • y).1 k = 0 := fun k hk ↦ by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j ↦ primeAt j ^ 2) hk
        change (∏ j ∈ S, primeAt j ^ 2) • y.1 k = 0
        rw [hc, mul_comm, mul_smul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          mul_zero]
      refine ⟨fun k ↦ ?_, fun k hk ↦ hkill_S k (Finset.mem_union_left _ (Finset.mem_range.mpr hk))⟩
      by_cases hkS : k ∈ S
      · rw [hkill_S k hkS]; exact (primeSqCoreSubgroup k).zero_mem
      · have hyk : y.1 k ∈ primeSqCoreSubgroup k := by
          by_contra hnot
          exact hkS (Finset.mem_union_right _ (y.2.mem_toFinset.mpr hnot))
        exact (primeSqCoreSubgroup k).nsmul_mem hyk M
    exact ⟨M, hM_pos, hM_odd, by
      rw [← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).mpr (hn_sub hMy_core)]⟩
  · let J : Finset ℕ := Finset.range (max n (p.1 + 1))
    let FinBox := ∀ k : J, ZMod (primeAt k.1 ^ 2)
    have _ : ∀ k : J, NeZero (primeAt k.1 ^ 2) := fun k ↦
      ⟨pow_ne_zero 2 (primeAt_prime k.1).pos.ne'⟩
    have _ : Finite FinBox := inferInstance
    let liftBox : FinBox → RestrictedPrimeSqDual := fun f ↦
      ⟨fun k ↦ if hk : k ∈ J then f ⟨k, hk⟩ else 0,
        J.finite_toSet.subset fun k hk ↦ by
          change (if hk' : k ∈ J then f ⟨k, hk'⟩ else 0) ∉ primeSqCoreSubgroup k at hk
          by_contra hkJ
          rw [dite_eq_right (fun h ↦ absurd (Finset.mem_coe.mpr h) hkJ)] at hk
          exact hk (primeSqCoreSubgroup k).zero_mem⟩
    let φ : FinBox → (RestrictedPrimeSqDual ⧸ EY) := fun f ↦ QuotientAddGroup.mk (liftBox f)
    have hsurj : ∀ s : AddCommGroup.pSocle (RestrictedPrimeSqDual ⧸ EY) p.1,
        ∃ f : FinBox, φ f = s.1 := by
      rintro ⟨q, hq⟩
      rw [AddCommGroup.mem_pSocle_iff] at hq
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hpy_EY : p.1 • y ∈ EY := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hq
      have hpy_core : p.1 • y ∈ CompactCoreSubgroup := hEY_le hpy_EY
      let f : FinBox := fun k ↦ y.1 k.1
      refine ⟨f, ?_⟩
      apply QuotientAddGroup.eq.mpr
      apply hn_sub
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · change -(liftBox f).1 k + y.1 k ∈ primeSqCoreSubgroup k
        by_cases hkJ : k ∈ J
        · simp [liftBox, f, hkJ, (primeSqCoreSubgroup k).zero_mem]
        · simp only [liftBox, dite_eq_right (fun h ↦ absurd h hkJ), neg_zero, zero_add]
          rw [mem_primeSqCoreSubgroup_iff]
          have hpk : primeAt k • (p.1 • y.1 k) = 0 :=
            (mem_primeSqCoreSubgroup_iff).mp (hpy_core k)
          have hne_p : primeAt k ≠ p.1 := by
            have hk_ge : max n (p.1 + 1) ≤ k := by simpa [J, Finset.mem_range] using hkJ
            have hk_le : k ≤ primeAt k := primeAt_strictMono.id_le k
            omega
          have hcop : Nat.Coprime p.1 (primeAt k ^ 2) :=
            ((Nat.coprime_primes p.2.1 (primeAt_prime k)).mpr hne_p.symm).pow_right 2
          have hunit : IsUnit ((p.1 : ℕ) : ZMod (primeAt k ^ 2)) :=
            (ZMod.isUnit_iff_coprime _ _).mpr hcop
          rw [smul_comm, nsmul_eq_mul] at hpk
          exact hunit.mul_right_eq_zero.mp hpk
      · have hkJ : k ∈ J := Finset.mem_range.mpr (lt_of_lt_of_le hk (le_max_left _ _))
        change -(liftBox f).1 k + y.1 k = 0
        simp [liftBox, f, hkJ]
    let toBox : AddCommGroup.pSocle (RestrictedPrimeSqDual ⧸ EY) p.1 → FinBox :=
      fun s ↦ Classical.choose (hsurj s)
    exact Finite.of_injective toBox fun s₁ s₂ h ↦ Subtype.ext <| by
      dsimp only [toBox] at h
      rw [← Classical.choose_spec (hsurj s₁), ← Classical.choose_spec (hsurj s₂), h]

private lemma isOddPadicProduct_compactOpen_of_dual_le_core
    (G : OpenAddSubgroup RestrictedPrimeSqPrimal)
    {E : AddSubgroup (DualGroup RestrictedPrimeSqPrimal)}
    (hG_eq : G.toAddSubgroup = annihilatorPrimal E)
    (hE_open : IsOpen (E : Set (DualGroup RestrictedPrimeSqPrimal)))
    (hE_le : E ≤ coreSubgroupInDual) :
    let _ : CompactSpace G.toAddSubgroup :=
      isCompact_iff_compactSpace.mp (hG_eq ▸ isCompact_annihilatorPrimal_of_isOpen hE_open)
    IsOddPadicProduct (G.toAddSubgroup ⧸ AddSubgroup.connectedComponentOfZero G.toAddSubgroup) := by
  let Gs := G.toAddSubgroup
  have hE_closed : IsClosed (E : Set (DualGroup RestrictedPrimeSqPrimal)) :=
    E.isClosed_of_isOpen hE_open
  have hGs_eq : (Gs : Set RestrictedPrimeSqPrimal) = annihilatorPrimal E :=
    congrArg SetLike.coe hG_eq
  have hG_comp : IsCompact (Gs : Set RestrictedPrimeSqPrimal) :=
    hGs_eq ▸ isCompact_annihilatorPrimal_of_isOpen hE_open
  have hG_closed : IsClosed (Gs : Set RestrictedPrimeSqPrimal) :=
    hGs_eq ▸ isClosed_annihilatorPrimal E
  have _ : CompactSpace Gs := isCompact_iff_compactSpace.mp hG_comp
  have _ : TotallyDisconnectedSpace Gs := Subtype.totallyDisconnectedSpace
  have hcG_bot : AddSubgroup.connectedComponentOfZero Gs = ⊥ := by
    ext g
    change g ∈ connectedComponent (0 : Gs) ↔ g = 0
    rw [connectedComponent_eq_singleton, mem_singleton_iff]
  let EY : AddSubgroup RestrictedPrimeSqDual := E.comap dualPrimalEquiv.toAddMonoidHom
  have hEY_map : EY.map dualPrimalEquiv.toAddMonoidHom = E := by
    ext w
    rw [AddSubgroup.mem_map]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
      fun hw ↦ ⟨dualPrimalEquiv.symm w,
        by
          change dualPrimalEquiv (dualPrimalEquiv.symm w) ∈ E
          rwa [dualPrimalEquiv.apply_symm_apply],
        dualPrimalEquiv.apply_symm_apply w⟩⟩
  have hann_G : annihilatorDual Gs = E := by
    rw [show Gs = annihilatorPrimal E from hG_eq]; exact annihilatorDual_annihilatorPrimal hE_closed
  let eDualG : DualGroup Gs ≃+ (RestrictedPrimeSqDual ⧸ EY) :=
    ((subgroupDualEquiv Gs hG_closed).toAddEquiv.trans
      (QuotientAddGroup.quotientAddEquivOfEq hann_G)).trans
        (QuotientAddGroup.congr EY E dualPrimalEquiv.toAddEquiv hEY_map).symm
  obtain ⟨hEY_tors, hEY_soc⟩ := isOddTorsion_and_finite_pSocle_quotient_coreSubgroup_comap
    hE_open hE_le
  have hGs_odd : IsOddPadicProduct Gs := by
    rw [isOddPadicProduct_iff_pontryaginDual]
    refine ⟨fun ψ ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨M, hM_pos, hM_odd, hM_kill⟩ := hEY_tors (eDualG ψ)
      exact ⟨M, hM_pos, hM_odd, eDualG.injective (by rw [map_nsmul, hM_kill, map_zero])⟩
    · have _ : Finite (AddCommGroup.pSocle (RestrictedPrimeSqDual ⧸ EY) p.1) := hEY_soc p
      refine Finite.of_injective
        (fun s : AddCommGroup.pSocle (DualGroup Gs) p.1 ↦
          (⟨eDualG s.1, by
            rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul,
              AddCommGroup.mem_pSocle_iff.mp s.2, map_zero]⟩ :
            AddCommGroup.pSocle (RestrictedPrimeSqDual ⧸ EY) p.1))
        fun s₁ s₂ h ↦ Subtype.ext (eDualG.injective (Subtype.mk.inj h))
  let eQuotAlg : (Gs ⧸ AddSubgroup.connectedComponentOfZero Gs) ≃+ Gs :=
    (QuotientAddGroup.quotientAddEquivOfEq hcG_bot).trans
      { toFun := QuotientAddGroup.lift ⊥ (AddMonoidHom.id Gs) (fun _ h ↦ h),
        invFun := QuotientAddGroup.mk' ⊥,
        left_inv := fun q ↦ by obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl,
        right_inv := fun _ ↦ rfl,
        map_add' := fun a b ↦ map_add _ a b }
  have heQuot_cont : Continuous eQuotAlg :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_id
  have _ : CompactSpace (Gs ⧸ AddSubgroup.connectedComponentOfZero Gs) := inferInstance
  let hHomeo : (Gs ⧸ AddSubgroup.connectedComponentOfZero Gs) ≃ₜ Gs :=
    Continuous.homeoOfEquivCompactToT2 (f := eQuotAlg.toEquiv) heQuot_cont
  let eQuotTop : (Gs ⧸ AddSubgroup.connectedComponentOfZero Gs) ≃ₜ+ Gs :=
    { toAddEquiv := eQuotAlg,
      continuous_toFun := hHomeo.continuous,
      continuous_invFun := hHomeo.symm.continuous }
  exact isOddPadicProduct_of_equiv eQuotTop hGs_odd

private lemma mem_of_comap_symmetrize_eq_subgroupHaar_conv_dirac
    {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {G : AddSubgroup X} (hG_closed : IsClosed (G : Set X))
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : (symmetrizeMeasure μ) (G : Set X)ᶜ = 0)
    (K : AddSubgroup G) [CompactSpace K] (g : G)
    (heq : (symmetrizeMeasure μ).comap ((↑) : G → X) = subgroupHaar K ∗ Measure.dirac g) :
    g ∈ K := by
  have _ : LocallyCompactSpace G := hG_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : IsProbabilityMeasure ((symmetrizeMeasure μ).comap ((↑) : G → X)) :=
    isProbabilityMeasure_comap_subtype hG_closed hsupp
  have hK_closed : IsClosed (K : Set G) :=
    (Subtype.range_coe (s := (K : Set G)) ▸ isCompact_range continuous_subtype_val).isClosed
  rw [← annihilatorPrimal_annihilatorDual hK_closed, mem_annihilatorPrimal]
  intro ψ hψ
  obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hG_closed ψ
  have hcf := congrArg (fun m : Measure G ↦ lcaCharFun m ψ) heq
  rw [lcaCharFun_comap_of_extension hG_closed hsupp hy, lcaCharFun_symmetrizeMeasure,
    lcaCharFun_conv, (lcaCharFun_subgroupHaar K ψ).1 hψ, lcaCharFun_dirac, one_mul] at hcf
  have him : (charPair g ψ : ℂ).im = 0 := by rw [← hcf, Complex.ofReal_im]
  have hre_nn : 0 ≤ (charPair g ψ : ℂ).re := by rw [← hcf, Complex.ofReal_re]; exact sq_nonneg _
  have hnorm : ‖(charPair g ψ : ℂ)‖ = 1 := Circle.norm_coe _
  have hsq : (charPair g ψ : ℂ).re ^ 2 + (charPair g ψ : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [him] at hsq
  have hre1 : (charPair g ψ : ℂ).re = 1 := by nlinarith
  exact Subtype.ext (Complex.ext hre1 him)

private theorem restrictedPrimeSqPrimal_haar_shift_of_hasNonzeroACPart_left
    (α : RestrictedPrimeSqPrimal ≃ₜ+ RestrictedPrimeSqPrimal)
    (hIadd : IsTopAut (fun x : RestrictedPrimeSqPrimal ↦ x + α x))
    (hIsub : IsTopAut (fun x : RestrictedPrimeSqPrimal ↦ x - α x))
    (mX : Measure RestrictedPrimeSqPrimal) [mX.IsAddHaarMeasure]
    (μ₁ μ₂ : Measure RestrictedPrimeSqPrimal)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hac₁ : HasNonzeroACPart μ₁ mX)
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    ∃ (K : OpenAddSubgroup RestrictedPrimeSqPrimal)
      (_ : CompactSpace K.toAddSubgroup)
      (x₁ x₂ : RestrictedPrimeSqPrimal),
      μ₁ = subgroupHaar K.toAddSubgroup ∗ Measure.dirac x₁ ∧
      μ₂ = subgroupHaar K.toAddSubgroup ∗ Measure.dirac x₂ ∧
      K.toAddSubgroup.map α.toAddMonoidHom = K.toAddSubgroup := by
  let X := RestrictedPrimeSqPrimal
  let ν₁ : Measure X := symmetrizeMeasure μ₁
  let ν₂ : Measure X := symmetrizeMeasure μ₂
  have hnn₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0 := fun y ↦ by
    dsimp [ν₁]; rw [lcaCharFun_symmetrizeMeasure]; exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
  have hnn₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0 := fun y ↦ by
    dsimp [ν₂]; rw [lcaCharFun_symmetrizeMeasure]; exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
  have heqν : CharFunFunctionalEq α ν₁ ν₂ := heq.symmetrizeMeasure
  let FX := coreSubgroupInDual
  have hFX_open : IsOpen (FX : Set (DualGroup X)) := coreSubgroupInDual_isOpen
  have hFX_comp : IsCompact (FX : Set (DualGroup X)) := coreSubgroupInDual_isCompact
  have hFX_closed : IsClosed (FX : Set (DualGroup X)) := coreSubgroupInDual_isClosed
  have hFX_α : FX.map (adjointAut α).toAddMonoidHom = FX :=
    coreSubgroupInDual_map_aut_eq (adjointAut α)
  have hFX_add : FX.map (adjointAut hIadd.equiv).toAddMonoidHom = FX :=
    coreSubgroupInDual_map_aut_eq (adjointAut hIadd.equiv)
  have hFX_sub : FX.map (adjointAut hIsub.equiv).toAddMonoidHom = FX :=
    coreSubgroupInDual_map_aut_eq (adjointAut hIsub.equiv)
  let AFX : AddSubgroup X := annihilatorPrimal FX
  have hAFX_open : IsOpen (AFX : Set X) := isOpen_annihilatorPrimal_of_isCompact hFX_comp
  have hAFX_closed : IsClosed (AFX : Set X) := isClosed_annihilatorPrimal FX
  have hAFX_α : AFX.map α.toAddMonoidHom = AFX :=
    (map_aut_annihilatorPrimal_eq_iff hFX_closed α).mpr hFX_α
  have hAFX_add : AFX.map hIadd.equiv.toAddMonoidHom = AFX :=
    (map_aut_annihilatorPrimal_eq_iff hFX_closed hIadd.equiv).mpr hFX_add
  have hAFX_sub : AFX.map hIsub.equiv.toAddMonoidHom = AFX :=
    (map_aut_annihilatorPrimal_eq_iff hFX_closed hIsub.equiv).mpr hFX_sub
  let Q := X ⧸ AFX
  have _ : DiscreteTopology Q := QuotientAddGroup.discreteTopology hAFX_open
  have _ : BorelSpace Q := borelSpace_quotient_of_isOpen hAFX_open
  have _ : SecondCountableTopology Q :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AFX)).secondCountableTopology
  let αQ : Q ≃ₜ+ Q := quotientAut α AFX hAFX_α
  have hαQ_add : IsTopAut (fun q : Q ↦ q + αQ q) :=
    isTopAut_id_add_quotientAut hAFX_α hIadd hAFX_add
  have hαQ_sub : IsTopAut (fun q : Q ↦ q - αQ q) :=
    isTopAut_id_sub_quotientAut hAFX_α hIsub hAFX_sub
  let ν₁Q : Measure Q := ν₁.map (QuotientAddGroup.mk' AFX)
  let ν₂Q : Measure Q := ν₂.map (QuotientAddGroup.mk' AFX)
  have hν₁Q_nn : ∀ ψ : DualGroup Q, 0 ≤ (lcaCharFun ν₁Q ψ).re ∧ (lcaCharFun ν₁Q ψ).im = 0 :=
    fun ψ ↦ by
      let y := quotientDualEquiv AFX hAFX_closed ψ
      have hy : lcaCharFun ν₁Q ψ = lcaCharFun ν₁ y.1 := by
        rw [lcaCharFun_map_quotientMk hAFX_closed ν₁ y,
          (quotientDualEquiv AFX hAFX_closed).symm_apply_apply]
      rw [hy]; exact hnn₁ y.1
  have hν₂Q_nn : ∀ ψ : DualGroup Q, 0 ≤ (lcaCharFun ν₂Q ψ).re ∧ (lcaCharFun ν₂Q ψ).im = 0 :=
    fun ψ ↦ by
      let y := quotientDualEquiv AFX hAFX_closed ψ
      have hy : lcaCharFun ν₂Q ψ = lcaCharFun ν₂ y.1 := by
        rw [lcaCharFun_map_quotientMk hAFX_closed ν₂ y,
          (quotientDualEquiv AFX hAFX_closed).symm_apply_apply]
      rw [hy]; exact hnn₂ y.1
  have hαQ_disc : discreteContinuousAddEquiv αQ.toAddEquiv = αQ :=
    ContinuousAddEquiv.ext fun _ ↦ rfl
  have heqQ_disc : ∀ u v : DualGroup Q,
      lcaCharFun ν₁Q (u + v) *
          lcaCharFun ν₂Q (u + adjointAut (discreteContinuousAddEquiv αQ.toAddEquiv) v) =
        lcaCharFun ν₁Q (u - v) *
          lcaCharFun ν₂Q (u - adjointAut (discreteContinuousAddEquiv αQ.toAddEquiv) v) := by
    rw [hαQ_disc]; exact heqν.map_quotientMk hAFX_closed hAFX_α
  obtain ⟨hQ_eq, hQ_01, hQ_img_α, hQ_img_add, hQ_img_sub⟩ :=
    charFun_eq_and_zero_or_one_of_discrete_no_two_torsion
      quotient_annihilatorPrimal_coreSubgroup_no_two_torsion αQ.toAddEquiv
      ⟨fun a b hab ↦ hαQ_add.equiv.injective
          (by rw [hαQ_add.equiv_apply, hαQ_add.equiv_apply]; exact hab),
       fun b ↦ ⟨hαQ_add.equiv.symm b,
          (hαQ_add.equiv_apply (hαQ_add.equiv.symm b)).symm.trans
            (hαQ_add.equiv.apply_symm_apply b)⟩⟩
      ⟨fun a b hab ↦ hαQ_sub.equiv.injective
          (by rw [hαQ_sub.equiv_apply, hαQ_sub.equiv_apply]; exact hab),
       fun b ↦ ⟨hαQ_sub.equiv.symm b,
          (hαQ_sub.equiv_apply (hαQ_sub.equiv.symm b)).symm.trans
            (hαQ_sub.equiv.apply_symm_apply b)⟩⟩
      ν₁Q ν₂Q hν₁Q_nn hν₂Q_nn heqQ_disc
  let eFX : DualGroup Q ≃ₜ+ FX := primalQuotientDualEquiv FX hFX_closed
  have hFX_cf_eq : ∀ w ∈ FX, lcaCharFun ν₁ w = lcaCharFun ν₂ w := fun w hw ↦ by
    rw [lcaCharFun_map_primalQuotientMk hFX_closed ν₁ ⟨w, hw⟩,
      lcaCharFun_map_primalQuotientMk hFX_closed ν₂ ⟨w, hw⟩]
    exact hQ_eq _
  have hFX_cf_01 : ∀ w ∈ FX, lcaCharFun ν₁ w = 0 ∨ lcaCharFun ν₁ w = 1 := fun w hw ↦ by
    rw [lcaCharFun_map_primalQuotientMk hFX_closed ν₁ ⟨w, hw⟩]
    exact hQ_01 _
  let E : AddSubgroup (DualGroup X) := FX ⊓ charFunOneSubgroup ν₁
  have hE_le_FX : E ≤ FX := inf_le_left
  have hE_set : (E : Set (DualGroup X)) =
      (FX : Set (DualGroup X)) ∩ (lcaCharFun ν₁ ⁻¹' {z : ℂ | (1 / 2 : ℝ) < z.re}) := by
    ext w
    refine ⟨fun ⟨hw, h1⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hlt⟩ ↦ ⟨hw, ?_⟩⟩
    · change (1 / 2 : ℝ) < (lcaCharFun ν₁ w).re
      rw [h1, Complex.one_re]
      norm_num
    · rcases hFX_cf_01 w hw with h0 | h1
      · have hlt' : (1 / 2 : ℝ) < (lcaCharFun ν₁ w).re := hlt
        rw [h0, Complex.zero_re] at hlt'
        linarith
      · exact h1
  have hre_open : IsOpen (lcaCharFun ν₁ ⁻¹' {z : ℂ | (1 / 2 : ℝ) < z.re}) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_lcaCharFun ν₁))
  have hE_open : IsOpen (E : Set (DualGroup X)) := by
    rw [hE_set]
    exact hFX_open.inter hre_open
  have hE_closed : IsClosed (E : Set (DualGroup X)) := E.isClosed_of_isOpen hE_open
  have hE_comp : IsCompact (E : Set (DualGroup X)) :=
    hFX_comp.of_isClosed_subset hE_closed (SetLike.coe_subset_coe.mpr hE_le_FX)
  have hEQ_iff : ∀ ψ : DualGroup Q,
      (lcaCharFun ν₁Q ψ = 1 ∧ lcaCharFun ν₂Q ψ = 1) ↔ (eFX ψ).1 ∈ E := fun ψ ↦ by
    have h1 : lcaCharFun ν₁ (eFX ψ).1 = lcaCharFun ν₁Q ψ := by
      rw [lcaCharFun_map_primalQuotientMk hFX_closed ν₁ (eFX ψ), eFX.symm_apply_apply]
    have h2 : lcaCharFun ν₂ (eFX ψ).1 = lcaCharFun ν₂Q ψ := by
      rw [lcaCharFun_map_primalQuotientMk hFX_closed ν₂ (eFX ψ), eFX.symm_apply_apply]
    refine ⟨fun ⟨hψ1, _⟩ ↦ ⟨(eFX ψ).2, h1.trans hψ1⟩, fun ⟨hw, h1w⟩ ↦ ?_⟩
    exact ⟨h1.symm.trans h1w, h2.symm.trans ((hFX_cf_eq _ hw).symm.trans h1w)⟩
  have hE_of_img : ∀ (fQ : DualGroup Q → DualGroup Q) (γ : DualGroup X ≃ₜ+ DualGroup X),
      fQ '' {u | lcaCharFun ν₁Q u = 1 ∧ lcaCharFun ν₂Q u = 1} =
        {u | lcaCharFun ν₁Q u = 1 ∧ lcaCharFun ν₂Q u = 1} →
      (∀ ψ : DualGroup Q, (eFX (fQ ψ)).1 = γ (eFX ψ).1) →
      E.map γ.toAddMonoidHom = E := fun fQ γ hfQ_img hcomm ↦ by
    ext w
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      let ψ := eFX.symm ⟨u, hu.1⟩
      have hψ : ψ ∈ {v | lcaCharFun ν₁Q v = 1 ∧ lcaCharFun ν₂Q v = 1} :=
        (hEQ_iff ψ).mpr (by simpa [ψ] using hu)
      have hfψ : fQ ψ ∈ {v | lcaCharFun ν₁Q v = 1 ∧ lcaCharFun ν₂Q v = 1} := by
        rw [← hfQ_img]; exact ⟨ψ, hψ, rfl⟩
      have hmem := (hEQ_iff (fQ ψ)).mp hfψ
      have heu : (eFX ψ).1 = u :=
        congrArg Subtype.val (eFX.apply_symm_apply ⟨u, hu.1⟩)
      rwa [hcomm ψ, heu] at hmem
    · intro hw
      let ψ := eFX.symm ⟨w, hw.1⟩
      have hψ : ψ ∈ {v | lcaCharFun ν₁Q v = 1 ∧ lcaCharFun ν₂Q v = 1} :=
        (hEQ_iff ψ).mpr (by simpa [ψ] using hw)
      rw [← hfQ_img] at hψ
      rcases hψ with ⟨ψ₀, hψ₀, hψ₀_eq⟩
      refine ⟨(eFX ψ₀).1, (hEQ_iff ψ₀).mp hψ₀, ?_⟩
      change γ (eFX ψ₀).1 = w
      rw [← hcomm ψ₀, hψ₀_eq]
      simp [ψ]
  have hE_α : E.map (adjointAut α).toAddMonoidHom = E :=
    hE_of_img (adjointAut αQ) (adjointAut α) hQ_img_α fun ψ ↦
      congrArg Subtype.val
        (primalQuotientDualEquiv_adjointAut_quotientAut α FX hFX_closed hFX_α ψ)
  have hE_add : E.map (adjointAut hIadd.equiv).toAddMonoidHom = E :=
    hE_of_img (fun ψ ↦ ψ + adjointAut αQ ψ) (adjointAut hIadd.equiv) hQ_img_add fun ψ ↦ by
      have hcomm := congrArg Subtype.val
        (primalQuotientDualEquiv_adjointAut_quotientAut α FX hFX_closed hFX_α ψ)
      have hlin : adjointAut hIadd.equiv (eFX ψ).1 = (eFX ψ).1 + adjointAut α (eFX ψ).1 := by
        refine dualGroup_ext fun x ↦ ?_
        rw [charPair_adjointAut, hIadd.equiv_apply, charPair_add_left, charPair_add_right,
          charPair_adjointAut]
      rw [hlin, map_add, AddSubgroup.coe_add, hcomm, coe_restrictAut_apply]
  have hE_sub : E.map (adjointAut hIsub.equiv).toAddMonoidHom = E :=
    hE_of_img (fun ψ ↦ ψ - adjointAut αQ ψ) (adjointAut hIsub.equiv) hQ_img_sub fun ψ ↦ by
      have hcomm := congrArg Subtype.val
        (primalQuotientDualEquiv_adjointAut_quotientAut α FX hFX_closed hFX_α ψ)
      have hlin : adjointAut hIsub.equiv (eFX ψ).1 = (eFX ψ).1 - adjointAut α (eFX ψ).1 := by
        refine dualGroup_ext fun x ↦ ?_
        rw [charPair_adjointAut, hIsub.equiv_apply, charPair_sub_left, charPair_sub_right,
          charPair_adjointAut]
      rw [hlin, map_sub, AddSubgroup.coe_sub, hcomm, coe_restrictAut_apply]
  let G : OpenAddSubgroup X := ⟨annihilatorPrimal E, isOpen_annihilatorPrimal_of_isCompact hE_comp⟩
  let Gs : AddSubgroup X := G.toAddSubgroup
  have hG_closed : IsClosed (Gs : Set X) := isClosed_annihilatorPrimal E
  have hG_comp : IsCompact (Gs : Set X) := isCompact_annihilatorPrimal_of_isOpen hE_open
  have _ : CompactSpace Gs := isCompact_iff_compactSpace.mp hG_comp
  have hG_α : Gs.map α.toAddMonoidHom = Gs :=
    (map_aut_annihilatorPrimal_eq_iff hE_closed α).mpr hE_α
  have hG_add : Gs.map hIadd.equiv.toAddMonoidHom = Gs :=
    (map_aut_annihilatorPrimal_eq_iff hE_closed hIadd.equiv).mpr hE_add
  have hG_sub : Gs.map hIsub.equiv.toAddMonoidHom = Gs :=
    (map_aut_annihilatorPrimal_eq_iff hE_closed hIsub.equiv).mpr hE_sub
  let αG : Gs ≃ₜ+ Gs := restrictAut α Gs hG_α
  have hIadd_G : IsTopAut (fun g : Gs ↦ g + αG g) :=
    isTopAut_id_add_restrictAut hG_α hIadd hG_add
  have hIsub_G : IsTopAut (fun g : Gs ↦ g - αG g) :=
    isTopAut_id_sub_restrictAut hG_α hIsub hG_sub
  have hE_le₂ : E ≤ charFunOneSubgroup ν₂ := fun w ⟨hw, hw1⟩ ↦
    (hFX_cf_eq w hw).symm.trans hw1
  have hsupp₁ : ν₁ (Gs : Set X)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (annihilatorPrimal_antitone inf_le_right))
      (measure_compl_annihilatorPrimal_charFunOneSubgroup ν₁)
  have hsupp₂ : ν₂ (Gs : Set X)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (annihilatorPrimal_antitone hE_le₂))
      (measure_compl_annihilatorPrimal_charFunOneSubgroup ν₂)
  let ν₁G : Measure Gs := ν₁.comap ((↑) : Gs → X)
  let ν₂G : Measure Gs := ν₂.comap ((↑) : Gs → X)
  have _ : IsProbabilityMeasure ν₁G := isProbabilityMeasure_comap_subtype hG_closed hsupp₁
  have _ : IsProbabilityMeasure ν₂G := isProbabilityMeasure_comap_subtype hG_closed hsupp₂
  have hac₁_G_comap : HasNonzeroACPart ν₁G (mX.comap ((↑) : G → X)) :=
    HasNonzeroACPart.comap_openAddSubgroup G hsupp₁ hac₁.symmetrizeMeasure
  have _ : (mX.comap ((↑) : Gs → X)).IsAddHaarMeasure :=
    OpenAddSubgroup.instIsAddHaarMeasureComap mX G
  have hac₁_G : HasNonzeroACPart ν₁G (haarDist Gs) :=
    (hasNonzeroACPart_iff_of_isAddHaarMeasure ν₁G
      (mX.comap ((↑) : Gs → X)) (haarDist Gs)).mp hac₁_G_comap
  have heq_G : CharFunFunctionalEq αG ν₁G ν₂G :=
    heqν.comap_of_isClosed hG_closed hG_α hsupp₁ hsupp₂
  have hQuot_G : IsOddPadicProduct (Gs ⧸ AddSubgroup.connectedComponentOfZero Gs) :=
    isOddPadicProduct_compactOpen_of_dual_le_core G rfl hE_open hE_le_FX
  obtain ⟨KG, g₁, g₂, hν₁G_eq, hν₂G_eq, hKG_αG⟩ :=
    exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq αG hQuot_G hIadd_G hIsub_G
      ν₁G ν₂G (Or.inl hac₁_G) heq_G
  have hg₁_mem : g₁ ∈ KG.toAddSubgroup :=
    mem_of_comap_symmetrize_eq_subgroupHaar_conv_dirac hG_closed hsupp₁ KG.toAddSubgroup g₁ hν₁G_eq
  have hg₂_mem : g₂ ∈ KG.toAddSubgroup :=
    mem_of_comap_symmetrize_eq_subgroupHaar_conv_dirac hG_closed hsupp₂ KG.toAddSubgroup g₂ hν₂G_eq
  have hν₁G_haar : ν₁G = subgroupHaar KG.toAddSubgroup := by
    rw [hν₁G_eq, subgroupHaar_conv_dirac_of_mem KG.toAddSubgroup hg₁_mem]
  have hν₂G_haar : ν₂G = subgroupHaar KG.toAddSubgroup := by
    rw [hν₂G_eq, subgroupHaar_conv_dirac_of_mem KG.toAddSubgroup hg₂_mem]
  let Ks : AddSubgroup X := KG.toAddSubgroup.map Gs.subtype
  have hKs_open : IsOpen (Ks : Set X) := by
    rw [AddSubgroup.coe_map]
    exact G.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ KG.isOpen
  let K : OpenAddSubgroup X := ⟨Ks, hKs_open⟩
  have _ : CompactSpace KG.toAddSubgroup := isCompact_iff_compactSpace.mp KG.isClosed.isCompact
  have hKs_comp : IsCompact (Ks : Set X) := by
    rw [AddSubgroup.coe_map]
    exact (isCompact_iff_compactSpace.mpr inferInstance).image continuous_subtype_val
  have _ : CompactSpace K.toAddSubgroup := isCompact_iff_compactSpace.mp hKs_comp
  have hKs_α : K.toAddSubgroup.map α.toAddMonoidHom = K.toAddSubgroup := by
    ext x
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hαg : αG g ∈ KG.toAddSubgroup := hKG_αG.le ⟨g, hg, rfl⟩
      exact ⟨αG g, hαg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨g', hg', hgg'⟩ := hKG_αG.ge hg
      refine ⟨g'.1, ⟨g', hg', rfl⟩, ?_⟩
      exact congrArg Subtype.val hgg'
  have hhaar_lift :
      (subgroupHaar KG.toAddSubgroup).map Gs.subtype = subgroupHaar K.toAddSubgroup := by
    refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
    let yG : DualGroup Gs := Additive.ofMul ((Additive.toMul y).comp
      ⟨Gs.subtype.toMultiplicative,
        continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd)⟩)
    have hmap := lcaCharFun_map_continuousAddMonoidHom Gs.subtype continuous_subtype_val
      (subgroupHaar KG.toAddSubgroup) y
    have hy_ann : yG ∈ annihilatorDual KG.toAddSubgroup ↔ y ∈ annihilatorDual K.toAddSubgroup := by
      constructor
      · intro hy x hx
        rcases hx with ⟨g, hg, rfl⟩
        exact hy g hg
      · intro hy g hg
        exact hy g.1 ⟨g, hg, rfl⟩
    rw [hmap]
    by_cases hy : y ∈ annihilatorDual K.toAddSubgroup
    · rw [(lcaCharFun_subgroupHaar KG.toAddSubgroup yG).1 (hy_ann.mpr hy),
        (lcaCharFun_subgroupHaar K.toAddSubgroup y).1 hy]
    · rw [(lcaCharFun_subgroupHaar KG.toAddSubgroup yG).2 (mt hy_ann.mp hy),
        (lcaCharFun_subgroupHaar K.toAddSubgroup y).2 hy]
  have hν₁_eq : ν₁ = subgroupHaar K.toAddSubgroup := by
    rw [← map_subtype_comap_of_isClosed hG_closed hsupp₁]
    change ν₁G.map Gs.subtype = _
    rw [hν₁G_haar, hhaar_lift]
  have hν₂_eq : ν₂ = subgroupHaar K.toAddSubgroup := by
    rw [← map_subtype_comap_of_isClosed hG_closed hsupp₂]
    change ν₂G.map Gs.subtype = _
    rw [hν₂G_haar, hhaar_lift]
  obtain ⟨x₁, hx₁⟩ := exists_eq_subgroupHaar_conv_dirac K.toAddSubgroup μ₁ hν₁_eq
  obtain ⟨x₂, hx₂⟩ := exists_eq_subgroupHaar_conv_dirac K.toAddSubgroup μ₂ hν₂_eq
  exact ⟨K, inferInstance, x₁, x₂, hx₁, hx₂, hKs_α⟩

/-- Measure-level characterization on $X = \mathrm{RestrictedPrimeSqPrimal}$ (Remark 4.5): if
$\alpha \in \mathrm{Aut}(X)$ satisfies $I \pm \alpha \in \mathrm{Aut}(X)$, at least one of the
Borel probability measures $\mu_1, \mu_2$ on $X$ has a non-zero absolutely continuous component
with respect to a Haar measure $m_X$, and `CharFunFunctionalEq α μ₁ μ₂` holds, then
$\mu_j = m_K * E_{x_j}$ ($j = 1, 2$) for some $\alpha$-invariant compact open subgroup $K \le X$
and $x_1, x_2 \in X$. -/
theorem restrictedPrimeSqPrimal_haar_shift_of_charFunFunctionalEq
    (α : RestrictedPrimeSqPrimal ≃ₜ+ RestrictedPrimeSqPrimal)
    (hIadd : IsTopAut (fun x : RestrictedPrimeSqPrimal ↦ x + α x))
    (hIsub : IsTopAut (fun x : RestrictedPrimeSqPrimal ↦ x - α x))
    (mX : Measure RestrictedPrimeSqPrimal) [mX.IsAddHaarMeasure]
    (μ₁ μ₂ : Measure RestrictedPrimeSqPrimal)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hac : HasNonzeroACPart μ₁ mX ∨ HasNonzeroACPart μ₂ mX)
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    ∃ (K : OpenAddSubgroup RestrictedPrimeSqPrimal)
      (_ : CompactSpace K.toAddSubgroup)
      (x₁ x₂ : RestrictedPrimeSqPrimal),
      μ₁ = subgroupHaar K.toAddSubgroup ∗ Measure.dirac x₁ ∧
      μ₂ = subgroupHaar K.toAddSubgroup ∗ Measure.dirac x₂ ∧
      K.toAddSubgroup.map α.toAddMonoidHom = K.toAddSubgroup := by
  rcases hac with hac₁ | hac₂
  · exact restrictedPrimeSqPrimal_haar_shift_of_hasNonzeroACPart_left
      α hIadd hIsub mX μ₁ μ₂ hac₁ heq
  · obtain ⟨K, hK, x₂, x₁, hx₂, hx₁, hK_symm⟩ :=
      restrictedPrimeSqPrimal_haar_shift_of_hasNonzeroACPart_left α.symm
        (isTopAut_id_add_symm hIadd) (isTopAut_id_sub_symm hIsub) mX μ₂ μ₁ hac₂
        (charFunFunctionalEq_symm heq)
    exact ⟨K, hK, x₁, x₂, hx₁, hx₂, map_symm_eq_of_map_eq hK_symm⟩

/-- Random-variable characterization on $X = \mathrm{RestrictedPrimeSqPrimal}$ (Remark 4.5): let
$\alpha \in \mathrm{Aut}(X)$ satisfy $I \pm \alpha \in \mathrm{Aut}(X)$, and let $\xi_1, \xi_2$ be
independent $X$-valued random variables such that at least one of the distributions
$\mu_j = P \circ \xi_j^{-1}$ has a non-zero absolutely continuous component with respect to a Haar
measure $m_X$. If the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given
$L_1 = \xi_1 + \xi_2$ is symmetric, then $\mu_j = m_K * E_{x_j}$ ($j = 1, 2$) for some
$\alpha$-invariant compact open subgroup $K \le X$ and $x_1, x_2 \in X$. -/
theorem restrictedPrimeSqPrimal_heyde_characterization
    (α : RestrictedPrimeSqPrimal ≃ₜ+ RestrictedPrimeSqPrimal)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → RestrictedPrimeSqPrimal}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hIadd : IsTopAut (fun x : RestrictedPrimeSqPrimal ↦ x + α x))
    (hIsub : IsTopAut (fun x : RestrictedPrimeSqPrimal ↦ x - α x))
    (mX : Measure RestrictedPrimeSqPrimal) [mX.IsAddHaarMeasure]
    (hac : HasNonzeroACPart (P.map ξ₁) mX ∨ HasNonzeroACPart (P.map ξ₂) mX)
    (hsym : IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (K : OpenAddSubgroup RestrictedPrimeSqPrimal)
      (_ : CompactSpace K.toAddSubgroup)
      (x₁ x₂ : RestrictedPrimeSqPrimal),
      P.map ξ₁ = subgroupHaar K.toAddSubgroup ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = subgroupHaar K.toAddSubgroup ∗ Measure.dirac x₂ ∧
      K.toAddSubgroup.map α.toAddMonoidHom = K.toAddSubgroup := by
  have _ : IsProbabilityMeasure (P.map ξ₁) :=
    (Measure.isProbabilityMeasure_map_iff hξ₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map ξ₂) :=
    (Measure.isProbabilityMeasure_map_iff hξ₂.aemeasurable).mpr inferInstance
  have heq : CharFunFunctionalEq α (P.map ξ₁) (P.map ξ₂) :=
    (isSymmetricCondDistrib_linearForms_iff_charFunFunctionalEq α P hξ₁ hξ₂ hindep).mp hsym
  exact restrictedPrimeSqPrimal_haar_shift_of_charFunFunctionalEq α hIadd hIsub mX
    (P.map ξ₁) (P.map ξ₂) hac heq

end RestrictedPrimeSqChar

end Papers.arxiv_2304_00417
