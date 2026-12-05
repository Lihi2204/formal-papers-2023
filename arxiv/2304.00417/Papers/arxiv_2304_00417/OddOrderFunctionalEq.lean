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

public import Papers.arxiv_2304_00417.CondSymmetry
public import Papers.arxiv_2304_00417.DiscreteHeyde
public import Papers.arxiv_2304_00417.OddProfinite

import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Nonnegative Heyde Functional Equation on Odd-Profinite Product Groups

This module combines `DiscreteHeyde` (Lemma 2.4 / Lemma 4.3) and `OddProfinite` (structure, dual
characterization, and closed-subgroup heredity of $\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$)
to prove Lemma 2.5 of Gennadiy Feldman, `arXiv:2304.00417v1`, in Lean with standard
axioms:

1. **Exhaustion of $\widehat{X}$ by finite odd-order characteristic subgroups**:
   `oddOrderAnnihilator`, `oddOrderAnnihilator_map`, and
   `exists_finite_odd_characteristic_subgroup_of_isOddPadicProduct` yield finite odd-order
   characteristic subgroups $Y_N = \{y \in \widehat{X} : N \cdot y = 0\}$ containing any prescribed
   character $y_0 \in \widehat{X}$.
2. **Lemma 2.5**:
   `charFun_eq_and_zero_or_one_of_oddProfinite` reduces the nonnegative Heyde functional equation
   on a compact odd-profinite group $X$ to the finite odd-order quotients $X / A(X, Y_N)$ via
   Pontryagin duality and `charFun_eq_and_zero_or_one_of_finite_no_two_torsion`.

## Main declarations

* `Papers.arxiv_2304_00417.oddOrderAnnihilator`,
  `Papers.arxiv_2304_00417.mem_oddOrderAnnihilator_iff`,
  `Papers.arxiv_2304_00417.oddOrderAnnihilator_map`,
  `Papers.arxiv_2304_00417.exists_finite_odd_characteristic_subgroup_of_isOddPadicProduct`,
  `Papers.arxiv_2304_00417.charFun_eq_and_zero_or_one_of_oddProfinite`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`), Section 2, Lemma 2.5
  (`\label{le2}`, lines 244–279).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators DirectSum ENNReal Pointwise Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Finite Odd-Order Characteristic Subgroups of the Dual -/

section OddCharacteristicSubgroups

/-- Subgroup $\{y \in Y : N \cdot y = 0\}$ of elements annihilated by $N \in \mathbb{N}$. -/
def oddOrderAnnihilator (Y : Type*) [AddCommGroup Y] (N : ℕ) : AddSubgroup Y where
  carrier := {y : Y | N • y = 0}
  zero_mem' := smul_zero N
  add_mem' {a b} ha hb := by change N • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change N • (-a) = 0; rw [smul_neg, ha, neg_zero]

@[simp, grind =]
theorem mem_oddOrderAnnihilator_iff {Y : Type*} [AddCommGroup Y] {N : ℕ} {y : Y} :
    y ∈ oddOrderAnnihilator Y N ↔ N • y = 0 :=
  Iff.rfl

theorem oddOrderAnnihilator_map {Y : Type*} [AddCommGroup Y] (φ : Y ≃+ Y) (N : ℕ) :
    (oddOrderAnnihilator Y N).map φ.toAddMonoidHom = oddOrderAnnihilator Y N := by
  ext y; rw [AddSubgroup.mem_map]; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_oddOrderAnnihilator_iff, ← map_nsmul, mem_oddOrderAnnihilator_iff.mp hw, map_zero]
  · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    rw [mem_oddOrderAnnihilator_iff, ← map_nsmul, mem_oddOrderAnnihilator_iff.mp hy, map_zero]

/-- **Exhaustion of $\widehat{X}$ by finite odd-order characteristic subgroups**: when
`IsOddPadicProduct X`, every character $y_0 \in \widehat{X}$ lies in a finite odd-order
characteristic subgroup $H = \mathrm{oddOrderAnnihilator}(\widehat{X}, N)$ of $\widehat{X}$. -/
theorem exists_finite_odd_characteristic_subgroup_of_isOddPadicProduct {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    (hX : IsOddPadicProduct X) (y₀ : DualGroup X) :
    ∃ N : ℕ, 0 < N ∧ Odd N ∧ y₀ ∈ oddOrderAnnihilator (DualGroup X) N ∧
      Finite (oddOrderAnnihilator (DualGroup X) N) := by
  obtain ⟨htors, hsoc⟩ := (isOddPadicProduct_iff_pontryaginDual X).mp hX
  obtain ⟨N, hN_pos, hN_odd, hN_kill⟩ := htors y₀
  have hfin : Finite (oddOrderAnnihilator (DualGroup X) N) :=
    finite_annihilated_of_finite_pSocle hN_pos fun p hp hpN ↦ by
      have hp2 : 2 < p := by
        rcases hp.eq_two_or_odd' with rfl | hodd
        · exact absurd (even_iff_two_dvd.mpr hpN) (Nat.not_even_iff_odd.mpr hN_odd)
        · have hne2 : p ≠ 2 := fun h2 ↦ Nat.not_odd_iff.mpr rfl (h2 ▸ hodd)
          exact lt_of_le_of_ne hp.two_le hne2.symm
      exact hsoc ⟨p, hp, hp2⟩
  exact ⟨N, hN_pos, hN_odd, hN_kill, hfin⟩

end OddCharacteristicSubgroups

/-! ### 2. Finite-Quotient Reduction and Lemma 2.5 -/

section OddProfiniteHeyde

/-- Let $X$ be a compact Abelian group topologically isomorphic to an odd-profinite product
$\mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$ (`IsOddPadicProduct X`), let
$\alpha \in \mathrm{Aut}(X)$ be a topological automorphism such that $I + \alpha$ is also a
topological automorphism of $X$, and let $\mu_1, \mu_2$ be Borel probability measures on $X$ whose
characteristic functions $\hat{\mu}_j$ are nonnegative real and satisfy the Heyde functional
equation $\hat{\mu}_1(u+v)\hat{\mu}_2(u+\tilde{\alpha}v) =
\hat{\mu}_1(u-v)\hat{\mu}_2(u-\tilde{\alpha}v)$. Then $\hat{\mu}_1 = \hat{\mu}_2$,
$\hat{\mu}_j(y) \in \{0, 1\}$ for all $y \in \widehat{X}$, and $\tilde{\alpha}(E) = E$ for
$E = \{y \in \widehat{X} : \hat{\mu}_1(y) = \hat{\mu}_2(y) = 1\}$. -/
theorem charFun_eq_and_zero_or_one_of_oddProfinite {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (hX : IsOddPadicProduct X)
    (α : X ≃ₜ+ X) (hα_plus : IsTopAut (fun x : X ↦ x + α x))
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnonneg₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun μ₁ y).re ∧ (lcaCharFun μ₁ y).im = 0)
    (hnonneg₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun μ₂ y).re ∧ (lcaCharFun μ₂ y).im = 0)
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    (∀ y : DualGroup X, lcaCharFun μ₁ y = lcaCharFun μ₂ y) ∧
      (∀ y : DualGroup X, lcaCharFun μ₁ y = 0 ∨ lcaCharFun μ₁ y = 1) ∧
      adjointAut α '' {y : DualGroup X | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} =
        {y : DualGroup X | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} := by
  classical
  have hpoint : ∀ y₀ : DualGroup X,
      lcaCharFun μ₁ y₀ = lcaCharFun μ₂ y₀ ∧
        (lcaCharFun μ₁ y₀ = 0 ∨ lcaCharFun μ₁ y₀ = 1) ∧
        ((lcaCharFun μ₁ y₀ = 1 ∧ lcaCharFun μ₂ y₀ = 1) ↔
          (lcaCharFun μ₁ (adjointAut α y₀) = 1 ∧ lcaCharFun μ₂ (adjointAut α y₀) = 1)) := by
    intro y₀
    obtain ⟨N, hN_pos, hN_odd, hy₀_mem, hK_fin⟩ :=
      exists_finite_odd_characteristic_subgroup_of_isOddPadicProduct hX y₀
    let K : AddSubgroup (DualGroup X) := oddOrderAnnihilator (DualGroup X) N
    let _ : Finite K := hK_fin
    have hK_finSet : (K : Set (DualGroup X)).Finite := Set.finite_coe_iff.mp hK_fin
    have hK_closed : IsClosed (K : Set (DualGroup X)) := hK_finSet.isClosed
    have hK_cpt : IsCompact (K : Set (DualGroup X)) := hK_finSet.isCompact
    let G : AddSubgroup X := annihilatorPrimal K
    have hG_closed : IsClosed (G : Set X) := isClosed_annihilatorPrimal K
    have hG_open : IsOpen (G : Set X) := isOpen_annihilatorPrimal_of_isCompact hK_cpt
    have hK_inv : K.map (adjointAut α).toAddMonoidHom = K :=
      oddOrderAnnihilator_map (adjointAut α).toAddEquiv N
    have hG_inv : G.map α.toAddMonoidHom = G :=
      (map_aut_annihilatorPrimal_eq_iff hK_closed α).mpr hK_inv
    have hAddK : K.map (adjointAut hα_plus.equiv).toAddMonoidHom = K :=
      oddOrderAnnihilator_map (adjointAut hα_plus.equiv).toAddEquiv N
    have hG_add : G.map hα_plus.equiv.toAddMonoidHom = G :=
      (map_aut_annihilatorPrimal_eq_iff hK_closed hα_plus.equiv).mpr hAddK
    let αQ : (X ⧸ G) ≃ₜ+ (X ⧸ G) := quotientAut α G hG_inv
    have hαQ_plus : IsTopAut (fun q : X ⧸ G ↦ q + αQ q) :=
      isTopAut_id_add_quotientAut hG_inv hα_plus hG_add
    have _ : DiscreteTopology (X ⧸ G) := QuotientAddGroup.discreteTopology hG_open
    have _ : CompactSpace (X ⧸ G) := inferInstance
    have _ : Finite (X ⧸ G) := finite_of_compact_of_discrete
    have _ : BorelSpace (X ⧸ G) := borelSpace_quotient_of_isOpen hG_open
    have hNoTwo : ∀ q : X ⧸ G, 2 • q = 0 → q = 0 := fun q h2smul ↦ by
      have hkill : N • q = 0 := by
        apply (bidualEquiv (X ⧸ G)).injective
        rw [map_nsmul, map_zero]
        refine dualGroup_ext fun ψ ↦ ?_
        rw [charPair_zero_right, charPair_nsmul_right, charPair_bidualEquiv, ← charPair_nsmul_right]
        let y := (primalQuotientDualEquiv K hK_closed) ψ
        have hyK : N • y.1 = 0 := y.2
        have hψN : N • ψ = 0 := (primalQuotientDualEquiv K hK_closed).injective <| Subtype.ext <| by
          rw [map_nsmul, map_zero]; exact hyK
        rw [hψN, charPair_zero_right]
      have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.mpr hN_odd
      exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥)
        (AddSubgroup.mem_bot.mpr h2smul) (AddSubgroup.mem_bot.mpr hkill) hcop)
    let ν₁ : Measure (X ⧸ G) := μ₁.map (QuotientAddGroup.mk' G)
    let ν₂ : Measure (X ⧸ G) := μ₂.map (QuotientAddGroup.mk' G)
    have hν₁_nonneg : ∀ ψ : DualGroup (X ⧸ G),
        0 ≤ (lcaCharFun ν₁ ψ).re ∧ (lcaCharFun ν₁ ψ).im = 0 := fun ψ ↦ by
      let y := primalQuotientDualEquiv K hK_closed ψ
      have hy_eq : lcaCharFun ν₁ ψ = lcaCharFun μ₁ y.1 := by
        rw [lcaCharFun_map_primalQuotientMk hK_closed μ₁ y,
          (primalQuotientDualEquiv K hK_closed).symm_apply_apply]
      rw [hy_eq]; exact hnonneg₁ y.1
    have hν₂_nonneg : ∀ ψ : DualGroup (X ⧸ G),
        0 ≤ (lcaCharFun ν₂ ψ).re ∧ (lcaCharFun ν₂ ψ).im = 0 := fun ψ ↦ by
      let y := primalQuotientDualEquiv K hK_closed ψ
      have hy_eq : lcaCharFun ν₂ ψ = lcaCharFun μ₂ y.1 := by
        rw [lcaCharFun_map_primalQuotientMk hK_closed μ₂ y,
          (primalQuotientDualEquiv K hK_closed).symm_apply_apply]
      rw [hy_eq]; exact hnonneg₂ y.1
    have hν_eq : CharFunFunctionalEq αQ ν₁ ν₂ := heq.map_quotientMk hG_closed hG_inv
    have hαQ_bij : Bijective (fun q : X ⧸ G ↦ q + αQ.toAddEquiv q) := by
      have hfun : (fun q : X ⧸ G ↦ q + αQ.toAddEquiv q) = hαQ_plus.equiv := by
        ext q; exact (hαQ_plus.equiv_apply q).symm
      rw [hfun]; exact hαQ_plus.equiv.bijective
    have hadj_disc : adjointAut (discreteContinuousAddEquiv αQ.toAddEquiv) = adjointAut αQ := by
      ext ψ q; rfl
    obtain ⟨h12, h01, hE_img⟩ :=
      charFun_eq_and_zero_or_one_of_finite_no_two_torsion (X := X ⧸ G)
        hNoTwo αQ.toAddEquiv hαQ_bij ν₁ ν₂ hν₁_nonneg hν₂_nonneg fun u v ↦ by
          rw [hadj_disc]; exact hν_eq u v
    have hadj : ∀ ψ : DualGroup (X ⧸ G),
        (lcaCharFun ν₁ ψ = 1 ∧ lcaCharFun ν₂ ψ = 1) ↔
          (lcaCharFun ν₁ (adjointAut αQ ψ) = 1 ∧ lcaCharFun ν₂ (adjointAut αQ ψ) = 1) := by
      intro ψ
      have heq_set : ∀ χ : DualGroup (X ⧸ G),
          (lcaCharFun ν₁ χ = 1 ∧ lcaCharFun ν₂ χ = 1) ↔
            (∃ w : DualGroup (X ⧸ G),
              (lcaCharFun ν₁ w = 1 ∧ lcaCharFun ν₂ w = 1) ∧
              adjointAut αQ w = χ) := fun χ ↦ by
        rw [← hadj_disc]
        change χ ∈ {y | lcaCharFun ν₁ y = 1 ∧ lcaCharFun ν₂ y = 1} ↔
          χ ∈ adjointAut (discreteContinuousAddEquiv αQ.toAddEquiv) ''
            {y | lcaCharFun ν₁ y = 1 ∧ lcaCharFun ν₂ y = 1}
        rw [hE_img]
      constructor
      · intro hψ
        exact (heq_set (adjointAut αQ ψ)).mpr ⟨ψ, hψ, rfl⟩
      · intro hψ
        obtain ⟨w, hw, hw_eq⟩ := (heq_set (adjointAut αQ ψ)).mp hψ
        rwa [← (adjointAut αQ).injective hw_eq]
    let ψ₀ : DualGroup (X ⧸ G) := (primalQuotientDualEquiv K hK_closed).symm ⟨y₀, hy₀_mem⟩
    have hμ₁_y₀ : lcaCharFun μ₁ y₀ = lcaCharFun ν₁ ψ₀ :=
      lcaCharFun_map_primalQuotientMk hK_closed μ₁ ⟨y₀, hy₀_mem⟩
    have hμ₂_y₀ : lcaCharFun μ₂ y₀ = lcaCharFun ν₂ ψ₀ :=
      lcaCharFun_map_primalQuotientMk hK_closed μ₂ ⟨y₀, hy₀_mem⟩
    have hy₀_adj_mem : adjointAut α y₀ ∈ K := by
      have hmem : adjointAut α y₀ ∈ K.map (adjointAut α).toAddMonoidHom := ⟨y₀, hy₀_mem, rfl⟩
      rwa [hK_inv] at hmem
    let ψ₁ : DualGroup (X ⧸ G) :=
      (primalQuotientDualEquiv K hK_closed).symm ⟨adjointAut α y₀, hy₀_adj_mem⟩
    have hψ₁_eq : adjointAut αQ ψ₀ = ψ₁ := by
      apply (primalQuotientDualEquiv K hK_closed).injective
      rw [primalQuotientDualEquiv_adjointAut_quotientAut α K hK_closed hK_inv ψ₀,
        (primalQuotientDualEquiv K hK_closed).apply_symm_apply,
        (primalQuotientDualEquiv K hK_closed).apply_symm_apply]
      rfl
    have hμ₁_adj : lcaCharFun μ₁ (adjointAut α y₀) = lcaCharFun ν₁ (adjointAut αQ ψ₀) := by
      rw [hψ₁_eq]; exact lcaCharFun_map_primalQuotientMk hK_closed μ₁ ⟨adjointAut α y₀, hy₀_adj_mem⟩
    have hμ₂_adj : lcaCharFun μ₂ (adjointAut α y₀) = lcaCharFun ν₂ (adjointAut αQ ψ₀) := by
      rw [hψ₁_eq]; exact lcaCharFun_map_primalQuotientMk hK_closed μ₂ ⟨adjointAut α y₀, hy₀_adj_mem⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ₁_y₀, hμ₂_y₀]; exact h12 ψ₀
    · rw [hμ₁_y₀]; exact h01 ψ₀
    · rw [hμ₁_y₀, hμ₂_y₀, hμ₁_adj, hμ₂_adj]; exact hadj ψ₀
  refine ⟨fun y ↦ (hpoint y).1, fun y ↦ (hpoint y).2.1, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ((hpoint w).2.2).mp hw
  · intro hy
    refine ⟨(adjointAut α).symm y, ?_, (adjointAut α).apply_symm_apply y⟩
    exact ((hpoint ((adjointAut α).symm y)).2.2).mpr (by
      rwa [(adjointAut α).apply_symm_apply])

end OddProfiniteHeyde

end Papers.arxiv_2304_00417
