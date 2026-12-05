module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Papers.arxiv_2308_00385.DeterministicPhaseRetrieval

/-!
# Symmetric Fock Phase Retrieval from Half- and Quarter-Liouville Sets

This module formalizes phase-retrieval uniqueness theorems on the symmetric Fock subclasses
`F_α(ℂ) ∩ S^*` and `F_α(ℂ) ∩ S^*_-` from perturbations of `1/2`-Liouville and `1/4`-Liouville
sets for Philipp Grohs, Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock space and
perturbation of Liouville sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), proved under
standard Lean axioms.

## Main declarations

- Pointwise modulus symmetries on `symConj`, `symEven`, and `symEvenConj`:
  `norm_apply_conj_of_mem_symConj`, `norm_apply_neg_of_mem_symEven`,
  `norm_apply_neg_conj_of_mem_symEvenConj`.
- Phase retrieval in `BargmannFockSpace α ∩ symConj` from perturbed `1/2`-Liouville sets:
  `isFockPhaseRetrievalSet_symConj_of_halfLiouville`,
  `isFockPhaseRetrievalSet_symConj_of_areUniformlyNoncollinear`.
- Phase retrieval in `BargmannFockSpace α ∩ symEvenConj` from perturbed `1/4`-Liouville sets:
  `isFockPhaseRetrievalSet_symEvenConj_of_quarterLiouville`,
  `isFockPhaseRetrievalSet_symEvenConj_of_areUniformlyNoncollinear`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 6.3 (`main.tex:1330-1367`, `\label{prop:1214}`):
  `norm_apply_conj_of_mem_symConj`, `norm_apply_neg_of_mem_symEven`,
  `norm_apply_neg_conj_of_mem_symEvenConj`,
  `isFockPhaseRetrievalSet_symConj_of_halfLiouville`,
  `isFockPhaseRetrievalSet_symEvenConj_of_quarterLiouville`,
  `isFockPhaseRetrievalSet_symConj_of_areUniformlyNoncollinear`,
  `isFockPhaseRetrievalSet_symEvenConj_of_areUniformlyNoncollinear`.

-/

public section

open Complex Set
open scoped ComplexConjugate Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Pointwise Modulus Symmetries -/

/-- Any conjugate-symmetric entire function `F ∈ symConj` has conjugation-invariant modulus
`‖F (conj z)‖ = ‖F z‖`. -/
theorem norm_apply_conj_of_mem_symConj {F : ℂ → ℂ} (hF : F ∈ symConj) (z : ℂ) :
    ‖F (starRingEnd ℂ z)‖ = ‖F z‖ := by
  rw [← (mem_symConj_iff.mp hF).2 z, Complex.norm_conj]

/-- Any even entire function `F ∈ symEven` has negation-invariant modulus `‖F (-z)‖ = ‖F z‖`. -/
theorem norm_apply_neg_of_mem_symEven {F : ℂ → ℂ} (hF : F ∈ symEven) (z : ℂ) :
    ‖F (-z)‖ = ‖F z‖ := by
  rw [(mem_symEven_iff.mp hF).2 z]

/-- Any even conjugate-symmetric entire function `F ∈ symEvenConj` has modulus invariant under
complex conjugation, negation, and negated conjugation. -/
theorem norm_apply_neg_conj_of_mem_symEvenConj {F : ℂ → ℂ} (hF : F ∈ symEvenConj) (z : ℂ) :
    ‖F (starRingEnd ℂ z)‖ = ‖F z‖ ∧ ‖F (-z)‖ = ‖F z‖ ∧
      ‖F (-(starRingEnd ℂ z))‖ = ‖F z‖ := by
  obtain ⟨hd, heven, hconj⟩ := mem_symEvenConj_iff.mp hF
  have hF_even : F ∈ symEven := mem_symEven_iff.mpr ⟨hd, heven⟩
  have hF_conj : F ∈ symConj := mem_symConj_iff.mpr ⟨hd, hconj⟩
  refine ⟨norm_apply_conj_of_mem_symConj hF_conj z, norm_apply_neg_of_mem_symEven hF_even z, ?_⟩
  exact (norm_apply_neg_of_mem_symEven hF_even (starRingEnd ℂ z)).trans
    (norm_apply_conj_of_mem_symConj hF_conj z)

private lemma norm_eq_on_union_conj {F H : ℂ → ℂ} (hF : F ∈ symConj) (hH : H ∈ symConj)
    {U : Set ℂ} (hU : ∀ u ∈ U, ‖F u‖ = ‖H u‖) :
    ∀ v ∈ U ∪ (starRingEnd ℂ '' U), ‖F v‖ = ‖H v‖ := by
  rintro v (hv | ⟨u, hu, rfl⟩)
  · exact hU v hv
  · rw [norm_apply_conj_of_mem_symConj hF u, norm_apply_conj_of_mem_symConj hH u, hU u hu]

private lemma norm_eq_on_quarter_orbit {F H : ℂ → ℂ} (hF : F ∈ symEvenConj)
    (hH : H ∈ symEvenConj) {U : Set ℂ} (hU : ∀ u ∈ U, ‖F u‖ = ‖H u‖) :
    ∀ v ∈ U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U)),
      ‖F v‖ = ‖H v‖ := by
  rintro v (((hv | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
  · exact hU v hv
  · rw [(norm_apply_neg_conj_of_mem_symEvenConj hF u).1,
      (norm_apply_neg_conj_of_mem_symEvenConj hH u).1, hU u hu]
  · rw [(norm_apply_neg_conj_of_mem_symEvenConj hF u).2.1,
      (norm_apply_neg_conj_of_mem_symEvenConj hH u).2.1, hU u hu]
  · rw [(norm_apply_neg_conj_of_mem_symEvenConj hF u).2.2,
      (norm_apply_neg_conj_of_mem_symEvenConj hH u).2.2, hU u hu]

/-! ### 2. Isometric Involution Lifting of Perturbed Sequences -/

private lemma extend_along_involution {α γ : ℝ} {Λ V : Set ℂ} {σ : ℂ → ℂ}
    (hσ_inv : Function.Involutive σ) (hσ_norm : ∀ z : ℂ, ‖σ z‖ = ‖z‖)
    (hσ_sub : ∀ z w : ℂ, ‖σ z - σ w‖ = ‖z - w‖)
    (hσ_ang : ∀ p q r : ℂ, triMiddleAngle (σ p) (σ q) (σ r) = triMiddleAngle p q r)
    (hV : σ '' V ⊆ V) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hang : IsAngleCondition α γ Λ a b c)
    (hrange : Set.range a ∪ Set.range b ∪ Set.range c ⊆ V) :
    ∃ a' b' c' : ↥(Λ ∪ (σ '' Λ)) → ℂ,
      IsFClose a' Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) ∧
      IsFClose b' Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) ∧
      IsFClose c' Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) ∧
      IsAngleCondition α γ (Λ ∪ (σ '' Λ)) a' b' c' ∧
      Set.range a' ∪ Set.range b' ∪ Set.range c' ⊆ V := by
  classical
  let Λ' : Set ℂ := Λ ∪ (σ '' Λ)
  have hw : ∀ {z' : Λ'}, (z' : ℂ) ∉ Λ → σ (z' : ℂ) ∈ Λ := by
    intro z' hz'
    rcases z'.2 with h1 | ⟨w, hwΛ, hw_eq⟩
    · exact absurd h1 hz'
    · rw [← hw_eq, hσ_inv w]
      exact hwΛ
  let extSeq : (Λ → ℂ) → Λ' → ℂ := fun s z' ↦
    if h : (z' : ℂ) ∈ Λ then s ⟨z', h⟩ else σ (s ⟨σ z', hw h⟩)
  have hext_close : ∀ {s : Λ → ℂ},
      IsFClose s Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) →
      IsFClose (extSeq s) Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) := by
    intro s hs
    obtain ⟨κ, hκ_pos, hκ⟩ := isFClose_iff.mp hs
    refine isFClose_iff.mpr ⟨κ, hκ_pos, fun z' ↦ ?_⟩
    dsimp only [extSeq]
    split_ifs with h
    · exact hκ ⟨z', h⟩
    · calc ‖σ (s ⟨σ z', hw h⟩) - (z' : ℂ)‖
          = ‖σ (s ⟨σ z', hw h⟩) - σ (σ (z' : ℂ))‖ := by rw [hσ_inv (z' : ℂ)]
        _ = ‖s ⟨σ z', hw h⟩ - σ (z' : ℂ)‖ := hσ_sub _ _
        _ ≤ κ * Real.exp (-γ * ‖σ (z' : ℂ)‖ ^ 2) := hκ ⟨σ z', hw h⟩
        _ = κ * Real.exp (-γ * ‖(z' : ℂ)‖ ^ 2) := by rw [hσ_norm]
  have hext_range : ∀ {s : Λ → ℂ}, Set.range s ⊆ V → Set.range (extSeq s) ⊆ V := by
    intro s hs
    rintro _ ⟨z', rfl⟩
    dsimp only [extSeq]
    split_ifs with h
    · exact hs ⟨⟨z', h⟩, rfl⟩
    · exact hV ⟨s ⟨σ z', hw h⟩, hs ⟨⟨σ z', hw h⟩, rfl⟩, rfl⟩
  have ha_sub : Set.range a ⊆ V :=
    (Set.subset_union_left.trans Set.subset_union_left).trans hrange
  have hb_sub : Set.range b ⊆ V :=
    (Set.subset_union_right.trans Set.subset_union_left).trans hrange
  have hc_sub : Set.range c ⊆ V := Set.subset_union_right.trans hrange
  refine ⟨extSeq a, extSeq b, extSeq c, hext_close ha, hext_close hb, hext_close hc, ?_,
    Set.union_subset (Set.union_subset (hext_range ha_sub) (hext_range hb_sub))
      (hext_range hc_sub)⟩
  obtain ⟨β, hβ_mem, L, hL_pos, hL⟩ := isAngleCondition_iff.mp hang
  refine isAngleCondition_iff.mpr ⟨β, hβ_mem, L, hL_pos, fun z' ↦ ?_⟩
  dsimp only [extSeq]
  split_ifs with h
  · exact hL ⟨z', h⟩
  · rw [hσ_ang]
    simpa only [hσ_norm (z' : ℂ)] using hL ⟨σ z', hw h⟩

private lemma conj_image_union_conj_subset (U : Set ℂ) :
    starRingEnd ℂ '' (U ∪ (starRingEnd ℂ '' U)) ⊆ U ∪ (starRingEnd ℂ '' U) := by
  rintro _ ⟨v, hv | ⟨u, hu, rfl⟩, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · rw [Complex.conj_conj]
    exact Or.inl hu

private lemma conj_image_quarter_orbit_subset (U : Set ℂ) :
    let V := U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U))
    starRingEnd ℂ '' V ⊆ V := by
  intro V
  rintro _ ⟨v, ((hv | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  · exact Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩))
  · rw [Complex.conj_conj]
    exact Or.inl (Or.inl (Or.inl hu))
  · rw [map_neg]
    exact Or.inr ⟨starRingEnd ℂ u, ⟨u, hu, rfl⟩, rfl⟩
  · rw [map_neg, Complex.conj_conj]
    exact Or.inl (Or.inr ⟨u, hu, rfl⟩)

private lemma neg_image_quarter_orbit_subset (U : Set ℂ) :
    let V := U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U))
    Neg.neg '' V ⊆ V := by
  intro V
  rintro _ ⟨v, ((hv | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
  · exact Or.inr ⟨starRingEnd ℂ u, ⟨u, hu, rfl⟩, rfl⟩
  · rw [neg_neg]
    exact Or.inl (Or.inl (Or.inl hu))
  · rw [neg_neg]
    exact Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩))

/-! ### 3. Phase Retrieval on Symmetric Fock Subclasses -/

/-- If `Λ` is a `1/2`-Liouville set for `BargmannFockSpace (4 * α)` and `a, b, c : Λ → ℂ` are
`exp (-γ ‖z‖²)`-close to `Λ` (`γ > 2 * α`) and satisfy `IsAngleCondition α γ Λ a b c`, then every
`U ⊆ ℂ` with `range a ∪ range b ∪ range c ⊆ U ∪ conj '' U` is a uniqueness set for phase
retrieval in `BargmannFockSpace α ∩ symConj`. -/
theorem isFockPhaseRetrievalSet_symConj_of_halfLiouville {α γ : ℝ} [Fact (0 < α)]
    (hγ : 2 * α < γ) {Λ U : Set ℂ} (hΛ : IsFockHalfLiouvilleSet (4 * α) Λ) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hang : IsAngleCondition α γ Λ a b c)
    (hU : Set.range a ∪ Set.range b ∪ Set.range c ⊆ U ∪ (starRingEnd ℂ '' U)) :
    ∀ F H : Complex.BargmannFockSpace α,
      (F : ℂ → ℂ) ∈ symConj → (H : ℂ → ℂ) ∈ symConj →
      (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by
  obtain ⟨a', b', c', ha', hb', hc', hang', hrange'⟩ :=
    extend_along_involution Complex.conj_conj Complex.norm_conj
      (fun z w ↦ by rw [← map_sub, Complex.norm_conj]) triMiddleAngle_conj
      (conj_image_union_conj_subset U) ha hb hc hang hU
  have hPR : IsFockPhaseRetrievalSet α (U ∪ (starRingEnd ℂ '' U)) :=
    (isFockPhaseRetrievalSet_of_isAngleCondition hγ (isFockHalfLiouvilleSet_iff.mp hΛ)
      ha' hb' hc' hang').mono hrange'
  intro F H hF hH hFH
  exact isFockPhaseRetrievalSet_iff.mp hPR F H (norm_eq_on_union_conj hF hH hFH)

/-- If `Λ` is a `1/4`-Liouville set for `BargmannFockSpace (4 * α)` and `a, b, c : Λ → ℂ` are
`exp (-γ ‖z‖²)`-close to `Λ` (`γ > 2 * α`) and satisfy `IsAngleCondition α γ Λ a b c`, then every
`U ⊆ ℂ` whose Klein-four reflection orbit `U ∪ conj '' U ∪ (-U) ∪ (-conj '' U)` contains
`range a ∪ range b ∪ range c` is a uniqueness set for phase retrieval in
`BargmannFockSpace α ∩ symEvenConj`. -/
theorem isFockPhaseRetrievalSet_symEvenConj_of_quarterLiouville {α γ : ℝ} [Fact (0 < α)]
    (hγ : 2 * α < γ) {Λ U : Set ℂ} (hΛ : IsFockQuarterLiouvilleSet (4 * α) Λ) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hang : IsAngleCondition α γ Λ a b c)
    (hU : Set.range a ∪ Set.range b ∪ Set.range c ⊆
      U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U))) :
    ∀ F H : Complex.BargmannFockSpace α,
      (F : ℂ → ℂ) ∈ symEvenConj → (H : ℂ → ℂ) ∈ symEvenConj →
      (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by
  let V : Set ℂ :=
    U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U))
  obtain ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hang₁, hrange₁⟩ :=
    extend_along_involution Complex.conj_conj Complex.norm_conj
      (fun z w ↦ by rw [← map_sub, Complex.norm_conj]) triMiddleAngle_conj
      (conj_image_quarter_orbit_subset U) ha hb hc hang hU
  obtain ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hang₂, hrange₂⟩ :=
    extend_along_involution neg_neg norm_neg
      (fun z w ↦ by rw [neg_sub_neg, norm_sub_rev]) triMiddleAngle_neg
      (neg_image_quarter_orbit_subset U) ha₁ hb₁ hc₁ hang₁ hrange₁
  have hΛ_eq : (Λ ∪ (starRingEnd ℂ '' Λ)) ∪ (Neg.neg '' (Λ ∪ (starRingEnd ℂ '' Λ))) =
      Λ ∪ (starRingEnd ℂ '' Λ) ∪ (Neg.neg '' Λ) ∪ (Neg.neg '' (starRingEnd ℂ '' Λ)) := by
    rw [Set.image_union, ← Set.union_assoc]
  have hΛ₂ : IsFockLiouvilleSet (4 * α)
      ((Λ ∪ (starRingEnd ℂ '' Λ)) ∪ (Neg.neg '' (Λ ∪ (starRingEnd ℂ '' Λ)))) := by
    rw [hΛ_eq]
    exact isFockQuarterLiouvilleSet_iff.mp hΛ
  have hPR : IsFockPhaseRetrievalSet α V :=
    (isFockPhaseRetrievalSet_of_isAngleCondition hγ hΛ₂ ha₂ hb₂ hc₂ hang₂).mono hrange₂
  intro F H hF hH hFH
  exact isFockPhaseRetrievalSet_iff.mp hPR F H (norm_eq_on_quarter_orbit hF hH hFH)

/-- Uniformly noncollinear perturbations `a, b, c` that are `exp (-γ ‖z‖²)`-close (`γ > 2 * α`)
to a `1/2`-Liouville set `Λ` for `BargmannFockSpace (4 * α)` yield phase-retrieval uniqueness on
`BargmannFockSpace α ∩ symConj` for any `U ⊆ ℂ` with
`range a ∪ range b ∪ range c ⊆ U ∪ conj '' U`. -/
theorem isFockPhaseRetrievalSet_symConj_of_areUniformlyNoncollinear {α γ : ℝ} [Fact (0 < α)]
    (hγ : 2 * α < γ) {Λ U : Set ℂ} (hΛ : IsFockHalfLiouvilleSet (4 * α) Λ) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (huc : AreUniformlyNoncollinear a b c)
    (hU : Set.range a ∪ Set.range b ∪ Set.range c ⊆ U ∪ (starRingEnd ℂ '' U)) :
    ∀ F H : Complex.BargmannFockSpace α,
      (F : ℂ → ℂ) ∈ symConj → (H : ℂ → ℂ) ∈ symConj →
      (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) :=
  isFockPhaseRetrievalSet_symConj_of_halfLiouville hγ hΛ ha hb hc (huc.isAngleCondition hγ) hU

/-- Uniformly noncollinear perturbations `a, b, c` that are `exp (-γ ‖z‖²)`-close (`γ > 2 * α`)
to a `1/4`-Liouville set `Λ` for `BargmannFockSpace (4 * α)` yield phase-retrieval uniqueness on
`BargmannFockSpace α ∩ symEvenConj` for any `U ⊆ ℂ` with
`range a ∪ range b ∪ range c ⊆ U ∪ conj '' U ∪ (-U) ∪ (-conj '' U)`. -/
theorem isFockPhaseRetrievalSet_symEvenConj_of_areUniformlyNoncollinear {α γ : ℝ} [Fact (0 < α)]
    (hγ : 2 * α < γ) {Λ U : Set ℂ} (hΛ : IsFockQuarterLiouvilleSet (4 * α) Λ) {a b c : Λ → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (huc : AreUniformlyNoncollinear a b c)
    (hU : Set.range a ∪ Set.range b ∪ Set.range c ⊆
      U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U))) :
    ∀ F H : Complex.BargmannFockSpace α,
      (F : ℂ → ℂ) ∈ symEvenConj → (H : ℂ → ℂ) ∈ symEvenConj →
      (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) :=
  isFockPhaseRetrievalSet_symEvenConj_of_quarterLiouville hγ hΛ ha hb hc
    (huc.isAngleCondition hγ) hU

end Papers.arxiv_2308_00385
