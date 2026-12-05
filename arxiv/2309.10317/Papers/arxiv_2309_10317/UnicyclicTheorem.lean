module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Hong Wang, "Projective
   dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs",
   arXiv:2309.10317v1, https://arxiv.org/abs/2309.10317v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10317.WeightedForestCycle

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Connected Vertex-Weighted Oriented Unicyclic Graphs (`thm:3` / Intro Theorem 1)

This module proves **Theorem 3.4** (`thm:3`, also stated as Theorem 1 in the introduction of
`main.tex`) for connected vertex-weighted oriented unicyclic
graphs:

1. `thm_3_isAttachedUnicyclic`: exact `polyReg` and `polyPd` formulas for any digraph `D`
   satisfying `IsAttachedUnicyclic D C` with weights `w v ≥ 1` and `w v ≥ 2` whenever
   `d(v) ≠ 1`.
2. `isAttachedUnicyclic_cycle_union_rootedForests` and `thm_3_cycle_union_rootedForests`:
   the literal cycle-plus-attached-rooted-forests statement `D = C_n ∪ (⋃ j, T_j)` of `thm:3`
   (`main.tex:917-925`), along with `thm_3_cycle_union_rootedTrees` for `IsRootedTree`
   components.

## Source correspondence (`main.tex`)

* Section 1 (Theorem 1, `main.tex:661-669`) and Section 3 (`thm:3`, `main.tex:917-925`):
  `thm_3_isAttachedUnicyclic`, `thm_3_cycle_union_rootedForests`, `thm_3_cycle_union_rootedTrees`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

universe u

/-! ### 1. Connected attached-unicyclic theorem (`thm:3` core) -/

section Theorem3Core

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem squarefreeFamilyIdeal_eq_span {V k : Type u} [Field k] {r : ℕ}
    (m : Fin r → Finset V) :
    TauCeti.squarefreeFamilyIdeal (k := k) m =
      Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t)) := rfl

private theorem polyReg_of_ideal_eq' {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem polyPd_of_ideal_eq' {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem sum_erase_ge_card_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {C : Finset V} (h3 : 3 ≤ C.card) {v₀ : V} (hv₀ : v₀ ∈ C) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v) (hw_C : ∀ c ∈ C, 2 ≤ w c) :
    (Fintype.card V : ℤ) + 1 ≤ ∑ v ∈ Finset.univ.erase v₀, (w v : ℤ) := by
  classical
  have hpart : Finset.univ.erase v₀ = C.erase v₀ ∪ (Finset.univ \ C) := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff]
    by_cases hv : v ∈ C
    · exact ⟨fun hne ↦ Or.inl ⟨hne, hv⟩, fun h ↦ h.elim And.left (fun h' ↦ absurd hv h'.2)⟩
    · exact ⟨fun _ ↦ Or.inr ⟨trivial, hv⟩, fun _ h ↦ hv (h ▸ hv₀)⟩
  have hdisj : Disjoint (C.erase v₀) (Finset.univ \ C) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
  have hsumC : 2 * ((C.card : ℤ) - 1) ≤ ∑ v ∈ C.erase v₀, (w v : ℤ) := by
    have h1 : ∑ _v ∈ C.erase v₀, (2 : ℤ) ≤ ∑ v ∈ C.erase v₀, (w v : ℤ) :=
      Finset.sum_le_sum fun c hc ↦ by exact_mod_cast hw_C c (Finset.mem_erase.mp hc).2
    have hcard : (C.erase v₀).card = C.card - 1 := Finset.card_erase_of_mem hv₀
    have hcast : ((C.erase v₀).card : ℤ) = (C.card : ℤ) - 1 := by
      rw [hcard, Nat.cast_sub (by omega)]; push_cast; rfl
    rwa [Finset.sum_const, nsmul_eq_mul, hcast, mul_comm] at h1
  have hsumRest : (Fintype.card V : ℤ) - (C.card : ℤ) ≤ ∑ v ∈ Finset.univ \ C, (w v : ℤ) := by
    have h1 : ∑ _v ∈ Finset.univ \ C, (1 : ℤ) ≤ ∑ v ∈ Finset.univ \ C, (w v : ℤ) :=
      Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hw_pos v
    have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    have hcast : ((Finset.univ \ C).card : ℤ) = (Fintype.card V : ℤ) - (C.card : ℤ) := by
      rw [Finset.card_univ] at hcs; omega
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one, hcast] at h1
  rw [hpart, Finset.sum_union hdisj]
  have : (3 : ℤ) ≤ C.card := by exact_mod_cast h3
  linarith

/-- **Theorem 3.4** (`thm:3`, `main.tex:917-925`; Intro Theorem 1, `main.tex:661-669`) for an
attached oriented unicyclic digraph `IsAttachedUnicyclic D C`: if `w v ≥ 1` everywhere and
`w v ≥ 2` whenever `d(v) ≠ 1`, then `reg(I(D)) = ∑ w(x) - |E(D)| + 1` and
`pd(I(D)) = |E(D)| - 1`. -/
theorem thm_3_isAttachedUnicyclic {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} {C : Finset V} (hU : IsAttachedUnicyclic D C) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v)
    (hw_deg : ∀ v : V, D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  classical
  have hor_D : D.IsOriented := hU.isOriented
  have hloop_D : D.IsLoopless := hU.isLoopless
  have harc_D : D.arcCount = Fintype.card V := hU.arcCount_eq_card
  have hw_C : ∀ c ∈ C, 2 ≤ w c := fun c hc ↦
    hw_deg c (by have := hU.two_le_totalDegree_of_mem hc; omega)
  have ⟨h3, ⟨e, he⟩, _, _, _⟩ := hU
  let u₀ : C := e.symm (-1)
  let v₀ : C := e.symm 0
  have huv : D.Adj u₀.1 v₀.1 := (he u₀ v₀).mpr (by simp [u₀, v₀])
  have hu₀v₀_ne : u₀.1 ≠ v₀.1 := hloop_D.ne_of_adj huv
  let D' := D.deleteArc u₀.1 v₀.1
  have hsrc_D' : ∀ v : V, D'.IsSource v ↔ v = v₀.1 := hU.isSource_deleteArc_iff huv
  have hT' : D'.IsRootedTree := hU.isRootedTree_deleteArc u₀ v₀ huv
  have harc' : D'.arcCount + 1 = Fintype.card V :=
    (Digraph.arcCount_deleteArc_add_one huv).trans harc_D
  have hC_le : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have hne' : ∃ x y : V, D'.Adj x y := Digraph.arcCount_pos_iff.mp (by omega)
  let e' := arcEquiv D'
  let m' : Fin D'.arcCount → Finset (MvPolynomial.PolarVar w) :=
    fun t ↦ arcPolarFinset w w (e' t).1.1 (e' t).1.2
  let U : Finset (MvPolynomial.PolarVar w) := arcPolarFinset w w u₀.1 v₀.1
  let K : Ideal (MvPolynomial (MvPolynomial.PolarVar w) k) :=
    Ideal.span {MvPolynomial.monomial (finsetExp U) (1 : k)}
  let J : Ideal (MvPolynomial (MvPolynomial.PolarVar w) k) :=
    TauCeti.squarefreeFamilyIdeal (k := k) m'
  have hJ_pol : MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D' w) = J :=
    polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily hT'.isRootedForest.isOriented.isLoopless
      w w e'
  have hI_split : MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D w) =
      K ⊔ J := by
    have hD_sup : D = (⟨fun x y ↦ x = u₀.1 ∧ y = v₀.1⟩ : Digraph V) ⊔ D' := by
      ext x y
      simp only [Digraph.sup_adj, Digraph.deleteArc_adj, D']
      exact ⟨fun hxy ↦ by by_cases h' : x = u₀.1 ∧ y = v₀.1 <;> simp_all,
        fun h' ↦ h'.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ huv) (fun a ↦ a.1)⟩
    have hK_pol : MvPolynomial.polarizeIdeal k w
        (MvPolynomial.weightedEdgeIdeal k ⟨fun x y ↦ x = u₀.1 ∧ y = v₀.1⟩ w) = K := by
      rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial, MvPolynomial.polarizeIdeal_span_monomial]
      congr 1; ext f
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨x, y, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
        rw [finsetExp_arcPolarFinset_eq hu₀v₀_ne]
      · rintro rfl
        exact ⟨_, ⟨u₀.1, v₀.1, ⟨rfl, rfl⟩, rfl⟩, by rw [finsetExp_arcPolarFinset_eq hu₀v₀_ne]⟩
    have hpol_sup : ∀ D₁ D₂ : Digraph V,
        MvPolynomial.polarizeIdeal k w
            (MvPolynomial.weightedEdgeIdeal k D₁ w ⊔ MvPolynomial.weightedEdgeIdeal k D₂ w) =
          MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D₁ w) ⊔
            MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D₂ w) := by
      intro D₁ D₂
      rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        ← Ideal.span_union, ← Set.image_union,
        MvPolynomial.polarizeIdeal_span_monomial, MvPolynomial.polarizeIdeal_span_monomial,
        MvPolynomial.polarizeIdeal_span_monomial, Set.image_union, Ideal.span_union]
    rw [hD_sup, MvPolynomial.weightedEdgeIdeal_sup, hpol_sup, hK_pol, hJ_pol]
  have hw_v₀ : 2 ≤ w v₀.1 := hw_C v₀.1 v₀.2
  let p₀ : MvPolynomial.PolarVar w :=
    ⟨v₀.1, ⟨1, lt_of_lt_of_le one_lt_two (hw_v₀.trans (le_max_right 1 (w v₀.1)))⟩⟩
  have hp₀U : p₀ ∈ U := by
    dsimp [U, p₀]; rw [mem_arcPolarFinset_iff]; exact Or.inr ⟨rfl, hw_v₀⟩
  have hp₀_not_m' : ∀ t, p₀ ∉ m' t := by
    intro t hmem
    dsimp [m', p₀] at hmem
    rw [mem_arcPolarFinset_iff] at hmem
    dsimp at hmem
    rcases hmem with ⟨_, h0⟩ | ⟨hv, _⟩
    · exact Nat.one_ne_zero h0
    · exact ((hsrc_D' v₀.1).mpr rfl).not_adj (e' t).1.1 (hv ▸ (e' t).2)
  have hJ_span : J = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : k)) ''
      Set.range fun t ↦ finsetExp (m' t)) := by
    rw [show J = TauCeti.squarefreeFamilyIdeal (k := k) m' from rfl, squarefreeFamilyIdeal_eq_span]
    congr 1; ext f
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun t ↦ by rw [monomial_finsetExp_eq_squarefree]
  let m'' : Fin D'.arcCount → Finset (MvPolynomial.PolarVar w) := fun t ↦ m' t \ U
  let L : Ideal (MvPolynomial (MvPolynomial.PolarVar w) k) :=
    TauCeti.squarefreeFamilyIdeal (k := k) m''
  let hp'' : Fin D'.arcCount → MvPolynomial.PolarVar w := fun t ↦
    let y := (e' t).1.2
    ⟨y, ⟨if 2 ≤ w y then 1 else 0, by
      split_ifs with h2
      · exact lt_of_lt_of_le one_lt_two (h2.trans (le_max_right 1 (w y)))
      · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (w y))⟩⟩
  have hp''_m : ∀ t, hp'' t ∈ m'' t := fun t ↦ by
    let y := (e' t).1.2
    have hmem_m' : hp'' t ∈ m' t := by
      dsimp [m', hp'']; rw [mem_arcPolarFinset_iff]; right; refine ⟨rfl, ?_⟩
      dsimp; split_ifs with h2
      · exact h2
      · exact hw_pos _
    refine Finset.mem_sdiff.mpr ⟨hmem_m', ?_⟩
    dsimp [U, hp'']; rw [mem_arcPolarFinset_iff]; dsimp [y]
    by_cases h2 : 2 ≤ w y
    · simp only [y, h2, ↓reduceIte]
      rintro (⟨_, h10⟩ | ⟨hyv, _⟩)
      · exact Nat.one_ne_zero h10
      · exact ((hsrc_D' v₀.1).mpr rfl).not_adj (e' t).1.1 (hyv ▸ (e' t).2)
    · simp only [y, h2, ↓reduceIte]
      have hdeg1 : D.outDegree y + D.inDegree y = 1 := by
        by_contra hne1; exact h2 (hw_deg y hne1)
      have hy_not_C : y ∉ C := fun hyC ↦ by
        have := hU.two_le_totalDegree_of_mem hyC; omega
      rintro (⟨hyu, _⟩ | ⟨hyv, _⟩)
      · exact hy_not_C (by dsimp [y]; rw [hyu]; exact u₀.2)
      · exact hy_not_C (by dsimp [y]; rw [hyv]; exact v₀.2)
  have hαJ : MvPolynomial.monomial (finsetExp U) (1 : k) ∉ J := by
    intro hmem
    rw [hJ_span, MvPolynomial.mem_ideal_span_monomial_image] at hmem
    obtain ⟨_, ⟨t, rfl⟩, hle⟩ := hmem (finsetExp U) (by simp)
    have hsub : m' t ⊆ U := (finsetExp_le_iff_subset _ _).mp hle
    have hmem_sdiff := Finset.mem_sdiff.mp (hp''_m t)
    exact hmem_sdiff.2 (hsub hmem_sdiff.1)
  have hJv₀ : ∀ β ∈ MvPolynomial.minimalMonomialExponents J, β p₀ = 0 := fun β hβ ↦ by
    obtain ⟨t, ht⟩ := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      hJ_span hβ
    rw [← ht, finsetExp_apply]
    exact ite_eq_right_iff.mpr fun hmem ↦ (hp₀_not_m' t hmem).elim
  have hαp₀ : 1 ≤ finsetExp U p₀ := by simp [finsetExp_apply, hp₀U]
  have hJmon : MvPolynomial.IsMonomialIdeal J := TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m'
  have hsplit := lem_1_bettiSplitting_principal (k := k) hJmon hαJ hαp₀ hJv₀
  have hKhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar w) k
    (TauCeti.isMonomialIdeal_span_singleton_monomial (finsetExp U))
  have hJhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar w) k hJmon
  have hKJhom : (K ⊔ J).IsHomogeneous (TauCeti.mvPolynomialGrade (MvPolynomial.PolarVar w) k) :=
    hKhom.sup hJhom
  obtain ⟨hcor_reg, hcor_pd⟩ := cor_1_bettiSplitting_reg_pd hsplit
  -- Evaluate `J` via `lem_8_weightedRootedTree` with `w' v := if v = v₀.1 then 1 else w v`.
  let w' : V → ℕ := fun v ↦ if v = v₀.1 then 1 else w v
  have hw'_pos : ∀ v : V, 1 ≤ w' v := fun v ↦ by
    dsimp [w']; split_ifs <;> [exact le_rfl; exact hw_pos v]
  have hw'_src : ∀ v : V, D'.IsSource v → w' v = 1 := fun v hs ↦ by
    rw [(hsrc_D' v).mp hs]; simp [w']
  have hw'_deg : ∀ v : V, ¬ D'.IsSource v → D'.outDegree v + D'.inDegree v ≠ 1 → 2 ≤ w' v :=
    fun v hns hdeg' ↦ by
      have hnv₀ : v ≠ v₀.1 := fun heq ↦ hns ((hsrc_D' v).mpr heq)
      simp only [w', hnv₀, ↓reduceIte]
      by_cases hvC : v ∈ C
      · exact hw_C v hvC
      · have hnu₀ : v ≠ u₀.1 := fun heq ↦ hvC (heq ▸ u₀.2)
        have hin_eq : D'.inNeighborSet v = D.inNeighborSet v := by
          ext x
          simp only [Digraph.mem_inNeighborSet_iff, Digraph.deleteArc_adj, D',
            and_iff_left_iff_imp]
          exact fun _ ⟨_, h2⟩ ↦ hnv₀ h2
        have hout_eq : D'.outNeighborSet v = D.outNeighborSet v := by
          ext y
          simp only [Digraph.mem_outNeighborSet_iff, Digraph.deleteArc_adj, D',
            and_iff_left_iff_imp]
          exact fun _ ⟨h1, _⟩ ↦ hnu₀ h1
        have hodeg : D'.outDegree v = D.outDegree v := by
          rw [Digraph.outDegree_def, Digraph.outDegree_def, hout_eq]
        have hideg : D'.inDegree v = D.inDegree v := by
          rw [Digraph.inDegree_def, Digraph.inDegree_def, hin_eq]
        rw [hodeg, hideg] at hdeg'
        exact hw_deg v hdeg'
  have hIw' : MvPolynomial.weightedEdgeIdeal k D' w = MvPolynomial.weightedEdgeIdeal k D' w' :=
    MvPolynomial.weightedEdgeIdeal_congr_weight k D' fun v hns ↦ by
      have hne : v ≠ v₀.1 := fun heq ↦ hns ((hsrc_D' v).mpr heq)
      simp [w', hne]
  have ⟨hreg_D'w', hpd_D'w'⟩ := lem_8_weightedRootedTree (k := k) hT' hne' hw'_pos hw'_src hw'_deg
  have hbw : ∀ α ∈ MvPolynomial.minimalMonomialExponents
      (MvPolynomial.weightedEdgeIdeal k D' w), ∀ v : V, α v ≤ max 1 (w v) := by
    rw [MvPolynomial.minimalMonomialExponents_weightedEdgeIdeal k
      hT'.isRootedForest.isOriented hw_pos]
    rintro α ⟨x, y, hxy, rfl⟩ z
    have hnexy : x ≠ y := hT'.isRootedForest.isOriented.isLoopless.ne_of_adj hxy
    rw [MvPolynomial.weightedEdgeExponent_apply]
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact absurd (hxz.trans hyz.symm) hnexy
    · simp only [hxz, hyz, ↓reduceIte, add_zero, le_max_iff, le_refl, true_or]
    · simp only [hxz, hyz, ↓reduceIte, zero_add, le_max_iff, le_refl, or_true]
    · simp [hxz, hyz]
  have ⟨_, hreg_Jpol, hpd_Jpol⟩ := lem_6_polarization_invariance (k := k) w
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D' w) hbw
  have hsum_w' : (∑ v : V, (w' v : ℤ)) = (∑ v : V, (w v : ℤ)) - ((w v₀.1 : ℤ) - 1) := by
    have : (∑ v : V, (w' v : ℤ)) + ((w v₀.1 : ℤ) - 1) = ∑ v : V, (w v : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (w' v : ℤ)) (Finset.mem_univ v₀.1),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ (w v : ℤ)) (Finset.mem_univ v₀.1)]
      have hsum_eq : ∑ v ∈ Finset.univ.erase v₀.1, (w' v : ℤ) =
          ∑ v ∈ Finset.univ.erase v₀.1, (w v : ℤ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [w', (Finset.mem_erase.mp hv).1]
      rw [hsum_eq]; simp [w']; ring
    linarith
  have harc'_Z : (D'.arcCount : ℤ) + 1 = Fintype.card V := by exact_mod_cast harc'
  have hreg_J : TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k J hJhom) =
      ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 3 - (w v₀.1 : ℤ) : ℤ)) : WithBot ℤ) := by
    have h1 := polyReg_of_ideal_eq' (TauCeti.isHomogeneous_polarizeIdeal w _) hJhom hJ_pol
    have hw'hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D' w')
    rw [← h1, hreg_Jpol, polyReg_of_ideal_eq' _ hw'hom hIw', hreg_D'w', hsum_w']
    congr 1; omega
  have hpd_J : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k J hJhom) =
      ((Fintype.card V - 2 : ℕ) : WithBot ℕ) := by
    have h1 := polyPd_of_ideal_eq' (TauCeti.isHomogeneous_polarizeIdeal w _) hJhom hJ_pol
    have hw'hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D' w')
    rw [← h1, hpd_Jpol, polyPd_of_ideal_eq' _ hw'hom hIw', hpd_D'w']
    congr 1; omega
  -- Evaluate `K` and `K ⊓ J = K * L`.
  have hU_card : U.card = 1 + w v₀.1 := by
    dsimp [U]
    let hv0 : 0 < max 1 (w u₀.1) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (w u₀.1))
    let S₂ := (Finset.univ : Finset (Fin (max 1 (w v₀.1)))).filter (fun j ↦ j.val < w v₀.1) |>.map
      ⟨fun j ↦ (⟨v₀.1, j⟩ : MvPolynomial.PolarVar w), fun _ _ h ↦ by cases h; rfl⟩
    have hUeq : arcPolarFinset w w u₀.1 v₀.1 = insert ⟨u₀.1, ⟨0, hv0⟩⟩ S₂ := rfl
    have hnot : (⟨u₀.1, ⟨0, hv0⟩⟩ : MvPolynomial.PolarVar w) ∉ S₂ := by
      simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and]
      intro j _ heq
      exact hu₀v₀_ne (congrArg Sigma.fst heq).symm
    have hS₂_card : S₂.card = w v₀.1 := by
      rw [Finset.card_map]
      have hfilt : (Finset.univ : Finset (Fin (max 1 (w v₀.1)))).filter
          (fun j ↦ j.val < w v₀.1) = Finset.univ := by
        ext j; simp [lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos v₀.1))]
      rw [hfilt, Finset.card_univ, Fintype.card_fin, Nat.max_eq_right (hw_pos v₀.1)]
    rw [hUeq, Finset.card_insert_of_notMem hnot, hS₂_card, add_comm]
  have hLhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar w) k
    (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m'')
  have hKL_hom : (K * L).IsHomogeneous (TauCeti.mvPolynomialGrade (MvPolynomial.PolarVar w) k) :=
    hKhom.mul hLhom
  have hKJ_eq : K ⊓ J = K * L := by
    rw [inf_comm]
    simpa [K, J, L, m'', monomial_finsetExp_eq_squarefree] using
      squarefreeFamilyIdeal_inf_span_squarefreeMonomial (k := k) m' U
  have ⟨hreg_K, hreg_KL, hpd_KL⟩ := lem_5_mul_monomial (k := k) (finsetExp U) hLhom hKhom hKL_hom
  have hp''_priv : ∀ s t, s ≠ t → hp'' t ∉ m'' s := by
    intro s t hst hmem
    let y := (e' t).1.2
    have hs' := (Finset.mem_sdiff.mp hmem).1
    dsimp [m', hp''] at hs'
    rw [mem_arcPolarFinset_iff] at hs'
    dsimp [y] at hs'
    by_cases h2 : 2 ≤ w y
    · simp only [y, h2, ↓reduceIte] at hs'
      rcases hs' with ⟨_, h10⟩ | ⟨hvv, _⟩
      · exact Nat.one_ne_zero h10
      · have huu : (e' t).1.1 = (e' s).1.1 :=
          hT'.isRootedForest.eq_of_adj_right (e' t).2 (hvv ▸ (e' s).2)
        exact hst (e'.injective (Subtype.ext (Prod.ext huu hvv))).symm
    · simp only [y, h2, ↓reduceIte] at hs'
      have hdeg1 : D.outDegree y + D.inDegree y = 1 := by
        by_contra hne1; exact h2 (hw_deg y hne1)
      have hin : 0 < D.inDegree y := Digraph.inDegree_pos_iff.mpr
        ⟨(e' t).1.1, (Digraph.deleteArc_adj D u₀.1 v₀.1 _ _ |>.mp (e' t).2).1⟩
      have hout0 : D.outDegree y = 0 := by omega
      rcases hs' with ⟨hyu, _⟩ | ⟨hvv, _⟩
      · have hadj : D.Adj y (e' s).1.2 := by
          have hsD : D.Adj (e' s).1.1 (e' s).1.2 :=
            (Digraph.deleteArc_adj D u₀.1 v₀.1 _ _ |>.mp (e' s).2).1
          exact show D.Adj (e' t).1.2 (e' s).1.2 from hyu ▸ hsD
        have hout_pos : 0 < D.outDegree y :=
          Digraph.outDegree_pos_iff.mpr ⟨(e' s).1.2, hadj⟩
        omega
      · have huu : (e' t).1.1 = (e' s).1.1 :=
          hT'.isRootedForest.eq_of_adj_right (e' t).2 (hvv ▸ (e' s).2)
        exact hst (e'.injective (Subtype.ext (Prod.ext huu hvv))).symm
  have hbi_m'' : Finset.univ.biUnion m'' = Finset.univ \ U := by
    ext ⟨v, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht⟩; exact (Finset.mem_sdiff.mp ht).2
    · intro hjU
      have hvv₀ : v ≠ v₀.1 := fun heqv ↦ by
        subst heqv
        apply hjU
        dsimp [U]; rw [mem_arcPolarFinset_iff]
        exact Or.inr ⟨rfl, lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos _))⟩
      have hns : ¬ D'.IsSource v := fun hs ↦ hvv₀ ((hsrc_D' v).mp hs)
      rw [Digraph.isSource_iff] at hns; push Not at hns; obtain ⟨u, huv'⟩ := hns
      refine ⟨e'.symm ⟨(u, v), huv'⟩, Finset.mem_sdiff.mpr ⟨?_, hjU⟩⟩
      dsimp [m']; rw [mem_arcPolarFinset_iff, show (e' (e'.symm ⟨(u, v), huv'⟩)).1 = (u, v) by simp]
      exact Or.inr ⟨rfl, lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos _))⟩
  have hcard_m'' : (Finset.univ.biUnion m'').card = (∑ v : V, w v) - (1 + w v₀.1) := by
    have hU_sub : U ⊆ Finset.univ := Finset.subset_univ U
    have hcs := Finset.card_sdiff_add_card_eq_card hU_sub
    have htot : (Finset.univ : Finset (MvPolynomial.PolarVar w)).card = ∑ v : V, w v := by
      rw [Finset.card_univ, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Fintype.card_fin, Nat.max_eq_right (hw_pos v)]
    rw [← hbi_m'', hU_card, htot] at hcs
    omega
  have hr' : 1 ≤ D'.arcCount := Digraph.arcCount_pos_iff.mpr hne'
  have ⟨hpd_L, hreg_L⟩ := TauCeti.polyPd_and_polyReg_ofIdealObj_privateVarSquarefree (k := k)
    hr' m'' hp'' hp''_m hp''_priv
  have hcard_ge_two_more : (Fintype.card V : ℤ) + 1 ≤ ∑ v ∈ Finset.univ.erase v₀.1, (w v : ℤ) :=
    sum_erase_ge_card_add_one h3 v₀.2 hw_pos hw_C
  have hsum_tot : ∑ v : V, (w v : ℤ) = (w v₀.1 : ℤ) + ∑ v ∈ Finset.univ.erase v₀.1, (w v : ℤ) :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ (w v : ℤ)) (Finset.mem_univ v₀.1)).symm
  have hsum_ge : 1 + w v₀.1 ≤ ∑ v : V, w v := by
    have h1 : (1 + w v₀.1 : ℤ) ≤ ∑ v : V, (w v : ℤ) := by
      have : (3 : ℤ) ≤ Fintype.card V := by exact_mod_cast (le_trans h3 hC_le)
      linarith
    exact_mod_cast (by simpa using h1 : ((1 + w v₀.1 : ℕ) : ℤ) ≤ ((∑ v : V, w v : ℕ) : ℤ))
  have hreg_KJ : TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k (K ⊓ J)
      (hKhom.inf hJhom)) =
      ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 : ℤ)) : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq' (hKhom.inf hJhom) hKL_hom hKJ_eq, hreg_KL, hreg_L, hcard_m'',
      finsetExp_degree, hU_card]
    have h1 : (((∑ v : V, w v - (1 + w v₀.1) : ℕ) : ℤ) - (D'.arcCount : ℤ) + 1 : ℤ) +
        ((1 + w v₀.1 : ℕ) : ℤ) = (∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 := by
      rw [Nat.cast_sub hsum_ge, Nat.cast_sum]; push_cast; omega
    change ((((∑ v : V, w v - (1 + w v₀.1) : ℕ) : ℤ) - (D'.arcCount : ℤ) + 1 : ℤ) :
        WithBot ℤ) + ((((1 + w v₀.1 : ℕ) : ℤ)) : WithBot ℤ) = _
    rw [← WithBot.coe_add, WithBot.coe_eq_coe]; exact h1
  have hpd_KJ : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k (K ⊓ J)
      (hKhom.inf hJhom)) = ((Fintype.card V - 2 : ℕ) : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq' (hKhom.inf hJhom) hKL_hom hKJ_eq, hpd_KL, hpd_L]
    congr 1; omega
  have hbw_D : ∀ α ∈ MvPolynomial.minimalMonomialExponents
      (MvPolynomial.weightedEdgeIdeal k D w), ∀ v : V, α v ≤ max 1 (w v) := by
    rw [MvPolynomial.minimalMonomialExponents_weightedEdgeIdeal k hor_D hw_pos]
    rintro α ⟨x, y, hxy, rfl⟩ z
    have hnexy : x ≠ y := hloop_D.ne_of_adj hxy
    rw [MvPolynomial.weightedEdgeExponent_apply]
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact absurd (hxz.trans hyz.symm) hnexy
    · simp only [hxz, hyz, ↓reduceIte, add_zero, le_max_iff, le_refl, true_or]
    · simp only [hxz, hyz, ↓reduceIte, zero_add, le_max_iff, le_refl, or_true]
    · simp [hxz, hyz]
  have ⟨_, hreg_Dpol, hpd_Dpol⟩ := lem_6_polarization_invariance (k := k) w
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w) hbw_D
  refine ⟨?_, ?_⟩
  · rw [← hreg_Dpol, polyReg_of_ideal_eq' _ hKJhom hI_split, hcor_reg, hreg_K, hreg_J, hreg_KJ,
      finsetExp_degree, hU_card, harc_D]
    have hK_coe : ((1 + w v₀.1 : ℕ) : WithBot ℤ) = (((1 + w v₀.1 : ℕ) : ℤ) : WithBot ℤ) := rfl
    have hright : (((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 : ℤ) : WithBot ℤ) +
        ((-1 : ℤ) : WithBot ℤ) =
        ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 1 : ℤ)) : WithBot ℤ) := by
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]; ring
    rw [hK_coe, hright]
    refine max_eq_right (max_le (WithBot.coe_le_coe.mpr ?_) (WithBot.coe_le_coe.mpr ?_))
    · push_cast; omega
    · have := hw_v₀; omega
  · have hK0 : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k K hKhom) = 0 := by
      have hu : MvPolynomial.monomial (finsetExp U) (1 : k) ∈
          TauCeti.mvPolynomialGrade (MvPolynomial.PolarVar w) k ((finsetExp U).degree : ℤ) :=
        TauCeti.monomial_mem_mvPolynomialGrade _ k _ 1
      have hu0 : MvPolynomial.monomial (finsetExp U) (1 : k) ≠ 0 :=
        MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
      exact TauCeti.polyPd_ofIdealObj_span_singleton hu hu0 hKhom
    rw [← hpd_Dpol, polyPd_of_ideal_eq' _ hKJhom hI_split, hcor_pd, hpd_J, hK0, hpd_KJ, harc_D]
    have h1 : (((Fintype.card V - 2 : ℕ) : WithBot ℕ) + 1) =
        ((Fintype.card V - 1 : ℕ) : WithBot ℕ) := by
      rcases hn : Fintype.card V with _ | _ | m
      · omega
      · omega
      · rfl
    rw [h1]
    exact max_eq_right (max_le (WithBot.coe_le_coe.mpr (Nat.zero_le _))
      (WithBot.coe_le_coe.mpr (Nat.sub_le (Fintype.card V - 1) 1)))

end Theorem3Core

/-! ### 2. Literal `C_n ∪ ⋃ T_j` form of Theorem 3 (`thm:3`) -/

section CycleUnionTrees

private lemma exists_cross_out {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : V, G.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ x ∈ p.support.dropLast := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a c b hac q ih =>
    have hcons : (SimpleGraph.Walk.cons hac q).support.dropLast = a :: q.support.dropLast := by
      rw [SimpleGraph.Walk.support_cons]
      cases hqs : q.support with
      | nil => exact absurd hqs (SimpleGraph.Walk.support_ne_nil q)
      | cons d l => rfl
    by_cases hc : c ∈ S
    · obtain ⟨x, y, hxy, hx, hy, hxp⟩ := ih hc hb
      refine ⟨x, y, hxy, hx, hy, ?_⟩
      rw [hcons]
      exact List.mem_cons_of_mem a hxp
    · refine ⟨a, c, hac, ha, hc, ?_⟩
      rw [hcons]
      exact List.mem_cons_self

private lemma exists_cross_in {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (p : G.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ x y : V, G.Adj x y ∧ x ∉ S ∧ y ∈ S ∧ y ∈ p.support.tail := by
  induction p with
  | nil => exact absurd hb ha
  | @cons a c b hac q ih =>
    have htail : (SimpleGraph.Walk.cons hac q).support.tail = q.support := by
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
    by_cases hc : c ∈ S
    · refine ⟨a, c, hac, ha, hc, ?_⟩
      rw [htail]
      exact q.start_mem_support
    · obtain ⟨x, y, hxy, hx, hy, hyp⟩ := ih hc hb
      refine ⟨x, y, hxy, hx, hy, ?_⟩
      rw [htail]
      exact List.mem_of_mem_tail hyp

private def restrictWalk {V : Type*} {G : SimpleGraph V} (S : Set V) {H : SimpleGraph S}
    (hadj : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S), G.Adj x y → H.Adj ⟨x, hx⟩ ⟨y, hy⟩) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S),
      H.Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := c) hac q, hp =>
    have ha : a ∈ S := hp a (SimpleGraph.Walk.start_mem_support _)
    have hc : c ∈ S := hp c (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ q.start_mem_support)
    have hq : ∀ x ∈ q.support, x ∈ S :=
      fun x hx ↦ hp x (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
    .cons (hadj ha hc hac) (restrictWalk S hadj q hq)

private lemma restrictWalk_length {V : Type*} {G : SimpleGraph V} (S : Set V) {H : SimpleGraph S}
    (hadj : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S), G.Adj x y → H.Adj ⟨x, hx⟩ ⟨y, hy⟩) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S),
      (restrictWalk S hadj p hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp only [restrictWalk, SimpleGraph.Walk.length_cons, restrictWalk_length S hadj q]

private lemma restrictWalk_support_map {V : Type*} {G : SimpleGraph V} (S : Set V)
    {H : SimpleGraph S}
    (hadj : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S), G.Adj x y → H.Adj ⟨x, hx⟩ ⟨y, hy⟩) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S),
      (restrictWalk S hadj p hp).support.map Subtype.val = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp only [restrictWalk, SimpleGraph.Walk.support_cons, List.map_cons,
      restrictWalk_support_map S hadj q]

/-- Attaching vertex-disjoint rooted forests `T_j` (each with unique root `r j ∈ C`) at cycle
vertices of a directed cycle `C_n` on `C` yields `IsAttachedUnicyclic (C_n ⊔ digraphUnion T) C`.
-/
theorem isAttachedUnicyclic_cycle_union_rootedForests {V ι : Type*}
    {C : Finset V} {C_n : Digraph V} {T : ι → Digraph V} {V_T : ι → Finset V}
    {r : ι → C}
    (hCn_edges : ∀ u v : V, C_n.Adj u v → u ∈ C ∧ v ∈ C)
    (hCn_cyc : IsDirectedCycle (C_n.induce C))
    (hT_edges : ∀ j (u v : V), (T j).Adj u v → u ∈ V_T j ∧ v ∈ V_T j)
    (hT_forest : ∀ j, ((T j).induce (V_T j)).IsRootedForest)
    (hT_src : ∀ j (v : V_T j), ((T j).induce (V_T j)).IsSource v ↔ v.1 = (r j).1)
    (h_inter_C : ∀ j, (V_T j : Set V) ∩ (C : Set V) = {(r j).1})
    (h_disj : Pairwise fun i j ↦ Disjoint ((V_T i : Set V) \ C) ((V_T j : Set V) \ C))
    (h_cover : ∀ v : V, v ∈ C ∨ ∃ j, v ∈ V_T j) :
    IsAttachedUnicyclic (C_n ⊔ digraphUnion T) C := by
  classical
  have hr_mem : ∀ j, (r j).1 ∈ V_T j := fun j ↦ by
    have hmem : (r j).1 ∈ (V_T j : Set V) ∩ (C : Set V) := by rw [h_inter_C j]; exact rfl
    exact hmem.1
  have hT_not_C_right : ∀ j {u v : V}, (T j).Adj u v → v ∉ C := fun j {u v} huv hvC ↦ by
    have ⟨huV, hvV⟩ := hT_edges j u v huv
    have hv_inter : v ∈ (V_T j : Set V) ∩ (C : Set V) := ⟨hvV, hvC⟩
    rw [h_inter_C j, Set.mem_singleton_iff] at hv_inter
    have hsrc : ((T j).induce (V_T j)).IsSource ⟨v, hvV⟩ := (hT_src j ⟨v, hvV⟩).mpr hv_inter
    exact hsrc.not_adj ⟨u, huV⟩ (Digraph.induce_adj.mpr huv)
  have hdel : deleteSetArcs (C_n ⊔ digraphUnion T) C = digraphUnion T := by
    ext u v
    simp only [deleteSetArcs_adj, Digraph.sup_adj, digraphUnion_adj]
    constructor
    · rintro ⟨hCn | ⟨j, hT⟩, hnot⟩
      · exact (hnot (hCn_edges u v hCn)).elim
      · exact ⟨j, hT⟩
    · rintro ⟨j, hT⟩
      exact ⟨Or.inr ⟨j, hT⟩, fun ⟨_, hvC⟩ ↦ hT_not_C_right j hT hvC⟩
  have h_src_C : ∀ c ∈ C, (digraphUnion T).IsSource c := fun c hc u ⟨j, huj⟩ ↦
    hT_not_C_right j huj hc
  have h_nsrc : ∀ v : V, v ∉ C → ¬ (digraphUnion T).IsSource v := fun v hvC hs ↦ by
    rcases h_cover v with hvC' | ⟨j, hvV⟩
    · exact hvC hvC'
    · have hne : v ≠ (r j).1 := fun heq ↦ hvC (heq ▸ (r j).2)
      have hns : ¬ ((T j).induce (V_T j)).IsSource ⟨v, hvV⟩ := by
        rw [hT_src j ⟨v, hvV⟩]; exact hne
      rw [Digraph.isSource_iff] at hns; push Not at hns
      obtain ⟨u, huv⟩ := hns
      exact hs.not_adj u.1 ⟨j, Digraph.induce_adj.mp huv⟩
  have h_in_unique : ∀ {i j : ι} {u v : V},
      (T i).Adj u v → v ∈ V_T j → i = j := fun {i j u v} huv hvj ↦ by
    by_contra hij
    have ⟨_, hvi⟩ := hT_edges i u v huv
    have hv_not_C : v ∉ C := hT_not_C_right i huv
    exact Set.disjoint_left.mp (h_disj hij) ⟨hvi, hv_not_C⟩ ⟨hvj, hv_not_C⟩
  have h_or : (digraphUnion T).IsOriented := by
    rintro u v ⟨i, hij⟩ ⟨j, hji⟩
    have ⟨hvj, _⟩ := hT_edges j v u hji
    have heq : i = j := h_in_unique hij hvj
    subst heq
    have ⟨hu, hv⟩ := hT_edges i u v hij
    exact (hT_forest i).isOriented
      (show ((T i).induce (V_T i)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from Digraph.induce_adj.mpr hij)
      (show ((T i).induce (V_T i)).Adj ⟨v, hv⟩ ⟨u, hu⟩ from Digraph.induce_adj.mpr hji)
  have h_sub : ∀ v : V, ((digraphUnion T).inNeighborSet v).Subsingleton := by
    intro v x₁ ⟨i, hi⟩ x₂ ⟨j, hj⟩
    have ⟨_, hvj⟩ := hT_edges j x₂ v hj
    have heq : i = j := h_in_unique hi hvj
    subst heq
    have ⟨hx₁, hv⟩ := hT_edges i x₁ v hi
    have ⟨hx₂, _⟩ := hT_edges i x₂ v hj
    exact congrArg Subtype.val ((hT_forest i).eq_of_adj_right
      (show ((T i).induce (V_T i)).Adj ⟨x₁, hx₁⟩ ⟨v, hv⟩ from Digraph.induce_adj.mpr hi)
      (show ((T i).induce (V_T i)).Adj ⟨x₂, hx₂⟩ ⟨v, hv⟩ from Digraph.induce_adj.mpr hj))
  have h_acyc : (digraphUnion T).toSimpleGraphInclusive.IsAcyclic := by
    let G := (digraphUnion T).toSimpleGraphInclusive
    intro a c hc
    have h3len := hc.three_le_length
    rcases c with _ | ⟨hab, q⟩
    · simp at h3len
    rename_i b
    have hG_ab : G.Adj a b := hab
    dsimp [G] at hG_ab
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hG_ab
    have hex : ∃ (j : ι) (u : V), u ∈ V_T j ∧ u ∉ C ∧
        u ∈ (SimpleGraph.Walk.cons hab q).support := by
      rcases hG_ab with ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
      · refine ⟨j, b, (hT_edges j a b hj).2, hT_not_C_right j hj, ?_⟩
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ q.start_mem_support
      · exact ⟨j, a, (hT_edges j b a hj).2, hT_not_C_right j hj,
          SimpleGraph.Walk.start_mem_support _⟩
    obtain ⟨j, u, huV, hu_not_C, hu_supp⟩ := hex
    let c' := (SimpleGraph.Walk.cons hab q).rotate u hu_supp
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hu_supp).mpr hc
    have hc'_exit : ∀ x y : V, G.Adj x y → x ∈ (V_T j : Set V) → y ∉ (V_T j : Set V) →
        x = (r j).1 := by
      intro x y hxy hxV hyV
      dsimp [G] at hxy
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
      rcases hxy with ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
      · have ⟨hxi, hyi⟩ := hT_edges i x y hi
        have hij : i ≠ j := fun h ↦ hyV (h ▸ hyi)
        have hxC : x ∈ C := by
          by_contra hxC'
          exact Set.disjoint_left.mp (h_disj hij) ⟨hxi, hxC'⟩ ⟨hxV, hxC'⟩
        have hmem : x ∈ (V_T j : Set V) ∩ (C : Set V) := ⟨hxV, hxC⟩
        rwa [h_inter_C j, Set.mem_singleton_iff] at hmem
      · have ⟨hyi, hxi⟩ := hT_edges i y x hi
        have hij : i ≠ j := fun h ↦ hyV (h ▸ hyi)
        have hxC : x ∈ C := by
          by_contra hxC'
          exact Set.disjoint_left.mp (h_disj hij) ⟨hxi, hxC'⟩ ⟨hxV, hxC'⟩
        have hmem : x ∈ (V_T j : Set V) ∩ (C : Set V) := ⟨hxV, hxC⟩
        rwa [h_inter_C j, Set.mem_singleton_iff] at hmem
    have hc'_stay : ∀ x ∈ c'.support, x ∈ (V_T j : Set V) := by
      intro z hz
      by_contra hz_not
      have hc'3 := hc'.three_le_length
      rcases hc'eq : c' with _ | ⟨huw, q'⟩
      · rw [hc'eq] at hc'3; simp at hc'3
      rename_i w
      have huw' : G.Adj u w := huw
      have hwV : w ∈ (V_T j : Set V) := by
        by_contra hw_not
        exact hu_not_C ((hc'_exit u w huw' huV hw_not) ▸ (r j).2)
      have hq'_nodup : q'.support.Nodup := by
        have := hc'.support_nodup
        rw [hc'eq, SimpleGraph.Walk.support_cons, List.tail_cons] at this
        exact this
      have hz_q' : z ∈ q'.support := by
        rw [hc'eq, SimpleGraph.Walk.support_cons] at hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact absurd huV hz_not
        · exact hmem
      let q₁ := q'.takeUntil z hz_q'
      let q₂ := q'.dropUntil z hz_q'
      have hq_app : q₁.support ++ q₂.support.tail = q'.support := by
        rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec]
      obtain ⟨x₁, y₁, hx₁y₁, hx₁, hy₁, hx₁_mem⟩ := exists_cross_out (V_T j : Set V) q₁ hwV hz_not
      have hrx₁ : (r j).1 ∈ q₁.support :=
        hc'_exit x₁ y₁ hx₁y₁ hx₁ hy₁ ▸ List.dropLast_subset _ hx₁_mem
      obtain ⟨x₂, y₂, hx₂y₂, hx₂, hy₂, hy₂_mem⟩ := exists_cross_in (V_T j : Set V) q₂ hz_not huV
      have hry₂ : (r j).1 ∈ q₂.support.tail := hc'_exit y₂ x₂ hx₂y₂.symm hy₂ hx₂ ▸ hy₂_mem
      have hnodup' := hq_app ▸ hq'_nodup
      exact (List.nodup_append.mp hnodup').2.2 _ hrx₁ _ hry₂ rfl
    have hhadj : ∀ {x y : V} (hxV : x ∈ (V_T j : Set V)) (hyV : y ∈ (V_T j : Set V)),
        G.Adj x y → ((T j).induce (V_T j)).toSimpleGraphInclusive.Adj ⟨x, hxV⟩ ⟨y, hyV⟩ := by
      intro x y hxV hyV hxy
      dsimp [G] at hxy
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy ⊢
      refine ⟨fun heq ↦ hxy.1 (congrArg Subtype.val heq), ?_⟩
      rcases hxy.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hij' : i = j := h_in_unique hi hyV
        subst hij'; exact Or.inl (Digraph.induce_adj.mpr hi)
      · have hij' : i = j := h_in_unique hi hxV
        subst hij'; exact Or.inr (Digraph.induce_adj.mpr hi)
    let cSub := restrictWalk (V_T j : Set V) hhadj c' hc'_stay
    have hlen : 3 ≤ cSub.length := by
      rw [restrictWalk_length]; exact hc'.three_le_length
    have hmap : cSub.support.map Subtype.val = c'.support :=
      restrictWalk_support_map _ hhadj c' hc'_stay
    have hnodup_sub : cSub.support.tail.Nodup := by
      have h1 : (cSub.support.tail).map Subtype.val = c'.support.tail := by
        rw [List.map_tail, hmap]
      exact List.Nodup.of_map Subtype.val (h1 ▸ hc'.support_nodup)
    have hcSub_cyc : cSub.IsCycle := by
      refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩
      exact SimpleGraph.Walk.IsPath.mk' (by
        rwa [cSub.support_tail_of_not_nil (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))])
    exact (hT_forest j).isOrientedForest.isAcyclic_toSimpleGraphInclusive cSub hcSub_cyc
  have hF : (deleteSetArcs (C_n ⊔ digraphUnion T) C).IsRootedForest := by
    rw [hdel]; exact ⟨⟨h_or, h_acyc⟩, h_sub⟩
  rcases hCn_cyc with ⟨h3, e, he⟩
  have h3' : 3 ≤ C.card := by simpa [Fintype.card_coe] using h3
  let e' : C ≃ ZMod C.card := e.trans (ZMod.ringEquivCongr (Fintype.card_coe C)).toEquiv
  refine ⟨h3', ⟨e', fun u v ↦ ?_⟩, hF,
    fun c hc ↦ by rw [hdel]; exact h_src_C c hc,
    fun v hv ↦ by rw [hdel]; exact h_nsrc v hv⟩
  simp only [Digraph.sup_adj, digraphUnion_adj]
  constructor
  · rintro (hCn | ⟨j, hT⟩)
    · have := (he u v).mp (Digraph.induce_adj.mpr hCn)
      change (ZMod.ringEquivCongr (Fintype.card_coe C)) (e v) =
          (ZMod.ringEquivCongr (Fintype.card_coe C)) (e u) + 1
      rw [this, map_add, map_one]
    · exact absurd v.2 (hT_not_C_right j hT)
  · intro heq
    left
    have heq' : (ZMod.ringEquivCongr (Fintype.card_coe C)) (e v) =
        (ZMod.ringEquivCongr (Fintype.card_coe C)) (e u + 1) := by
      simpa [e', map_add, map_one] using heq
    exact Digraph.induce_adj.mp ((he u v).mpr ((ZMod.ringEquivCongr _).injective heq'))

/-- **Theorem 3.4** (`thm:3`, `main.tex:917-925`; Intro Theorem 1, `main.tex:661-669`) in its
explicit cycle-plus-rooted-forests union form `D = C_n ⊔ digraphUnion T`. -/
theorem thm_3_cycle_union_rootedForests {V k : Type u} {ι : Type*} [Field k] [Fintype V]
    {C : Finset V} {C_n : Digraph V} {T : ι → Digraph V} {V_T : ι → Finset V}
    {r : ι → C}
    (hCn_edges : ∀ u v : V, C_n.Adj u v → u ∈ C ∧ v ∈ C)
    (hCn_cyc : IsDirectedCycle (C_n.induce C))
    (hT_edges : ∀ j (u v : V), (T j).Adj u v → u ∈ V_T j ∧ v ∈ V_T j)
    (hT_forest : ∀ j, ((T j).induce (V_T j)).IsRootedForest)
    (hT_src : ∀ j (v : V_T j), ((T j).induce (V_T j)).IsSource v ↔ v.1 = (r j).1)
    (h_inter_C : ∀ j, (V_T j : Set V) ∩ (C : Set V) = {(r j).1})
    (h_disj : Pairwise fun i j ↦ Disjoint ((V_T i : Set V) \ C) ((V_T j : Set V) \ C))
    (h_cover : ∀ v : V, v ∈ C ∨ ∃ j, v ∈ V_T j)
    {w : V → ℕ} (hw_pos : ∀ v : V, 1 ≤ w v) (hw_C : ∀ c ∈ C, 2 ≤ w c)
    (hw_T : ∀ j (v : V_T j), ((T j).induce (V_T j)).outDegree v +
      ((T j).induce (V_T j)).inDegree v ≠ 1 → 2 ≤ w v.1) :
    let D := C_n ⊔ digraphUnion T
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  classical
  have hU := isAttachedUnicyclic_cycle_union_rootedForests hCn_edges hCn_cyc hT_edges hT_forest
    hT_src h_inter_C h_disj h_cover
  refine thm_3_isAttachedUnicyclic hU hw_pos fun v hdeg ↦ ?_
  by_cases hvC : v ∈ C
  · exact hw_C v hvC
  · rcases h_cover v with hvC' | ⟨j, hvV⟩
    · exact absurd hvC' hvC
    · have h_in_eq : (C_n ⊔ digraphUnion T).inNeighborSet v =
          Subtype.val '' ((T j).induce (V_T j)).inNeighborSet ⟨v, hvV⟩ := by
        ext x
        simp only [Digraph.mem_inNeighborSet_iff, Digraph.sup_adj, digraphUnion_adj,
          Set.mem_image, Subtype.exists]
        constructor
        · rintro (hCn | ⟨i, hi⟩)
          · exact absurd (hCn_edges x v hCn).2 hvC
          · have hij : i = j := by
              by_contra hij'
              have ⟨_, hvi⟩ := hT_edges i x v hi
              exact Set.disjoint_left.mp (h_disj hij') ⟨hvi, hvC⟩ ⟨hvV, hvC⟩
            subst hij
            exact ⟨x, (hT_edges i x v hi).1, Digraph.induce_adj.mpr hi, rfl⟩
        · rintro ⟨x, _, hxv, rfl⟩
          exact Or.inr ⟨j, Digraph.induce_adj.mp hxv⟩
      have h_out_eq : (C_n ⊔ digraphUnion T).outNeighborSet v =
          Subtype.val '' ((T j).induce (V_T j)).outNeighborSet ⟨v, hvV⟩ := by
        ext y
        simp only [Digraph.mem_outNeighborSet_iff, Digraph.sup_adj, digraphUnion_adj,
          Set.mem_image, Subtype.exists]
        constructor
        · rintro (hCn | ⟨i, hi⟩)
          · exact absurd (hCn_edges v y hCn).1 hvC
          · have hij : i = j := by
              by_contra hij'
              have ⟨hvi, _⟩ := hT_edges i v y hi
              exact Set.disjoint_left.mp (h_disj hij') ⟨hvi, hvC⟩ ⟨hvV, hvC⟩
            subst hij
            exact ⟨y, (hT_edges i v y hi).2, Digraph.induce_adj.mpr hi, rfl⟩
        · rintro ⟨y, _, hvy, rfl⟩
          exact Or.inr ⟨j, Digraph.induce_adj.mp hvy⟩
      have hodeg : (C_n ⊔ digraphUnion T).outDegree v =
          ((T j).induce (V_T j)).outDegree ⟨v, hvV⟩ := by
        rw [Digraph.outDegree_def, Digraph.outDegree_def, h_out_eq,
          Set.ncard_image_of_injective _ Subtype.val_injective]
      have hideg : (C_n ⊔ digraphUnion T).inDegree v =
          ((T j).induce (V_T j)).inDegree ⟨v, hvV⟩ := by
        rw [Digraph.inDegree_def, Digraph.inDegree_def, h_in_eq,
          Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [hodeg, hideg] at hdeg
      exact hw_T j ⟨v, hvV⟩ hdeg

/-- Specialization of `thm:3` when each `T_j` is given directly as an `IsRootedTree` with root
`r j ∈ C`. -/
theorem thm_3_cycle_union_rootedTrees {V k : Type u} {ι : Type*} [Field k] [Fintype V]
    {C : Finset V} {C_n : Digraph V} {T : ι → Digraph V} {V_T : ι → Finset V}
    {r : ι → C}
    (hCn_edges : ∀ u v : V, C_n.Adj u v → u ∈ C ∧ v ∈ C)
    (hCn_cyc : IsDirectedCycle (C_n.induce C))
    (hT_edges : ∀ j (u v : V), (T j).Adj u v → u ∈ V_T j ∧ v ∈ V_T j)
    (hT_tree : ∀ j, ((T j).induce (V_T j)).IsRootedTree)
    (hT_root : ∀ j (hr : (r j).1 ∈ V_T j), ((T j).induce (V_T j)).IsSource ⟨(r j).1, hr⟩)
    (h_inter_C : ∀ j, (V_T j : Set V) ∩ (C : Set V) = {(r j).1})
    (h_disj : Pairwise fun i j ↦ Disjoint ((V_T i : Set V) \ C) ((V_T j : Set V) \ C))
    (h_cover : ∀ v : V, v ∈ C ∨ ∃ j, v ∈ V_T j)
    {w : V → ℕ} (hw_pos : ∀ v : V, 1 ≤ w v) (hw_C : ∀ c ∈ C, 2 ≤ w c)
    (hw_T : ∀ j (v : V_T j), ((T j).induce (V_T j)).outDegree v +
      ((T j).induce (V_T j)).inDegree v ≠ 1 → 2 ≤ w v.1) :
    let D := C_n ⊔ digraphUnion T
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  have hT_src : ∀ j (v : V_T j), ((T j).induce (V_T j)).IsSource v ↔ v.1 = (r j).1 := by
    intro j v
    have hrj : (r j).1 ∈ V_T j :=
      (show (r j).1 ∈ (V_T j : Set V) ∩ (C : Set V) by rw [h_inter_C j]; exact rfl).1
    have : Nonempty (V_T j) := ⟨⟨(r j).1, hrj⟩⟩
    obtain ⟨r₀, ⟨hr₀, hreach⟩, _⟩ := (hT_tree j).existsUnique_root
    constructor
    · intro hvs
      have hv_eq : v = r₀ := by
        cases hreach v with
        | refl => rfl
        | tail _ huv => exact absurd huv (hvs.not_adj _)
      have hr_eq : (⟨(r j).1, hrj⟩ : V_T j) = r₀ := by
        cases hreach ⟨(r j).1, hrj⟩ with
        | refl => rfl
        | tail _ huv => exact absurd huv ((hT_root j hrj).not_adj _)
      exact congrArg Subtype.val (hv_eq.trans hr_eq.symm)
    · intro heq
      have : v = ⟨(r j).1, hrj⟩ := Subtype.ext heq
      exact this ▸ hT_root j hrj
  exact thm_3_cycle_union_rootedForests hCn_edges hCn_cyc hT_edges
    (fun j ↦ (hT_tree j).isRootedForest) hT_src h_inter_C h_disj h_cover hw_pos hw_C hw_T

end CycleUnionTrees

end Papers.arxiv_2309_10317
