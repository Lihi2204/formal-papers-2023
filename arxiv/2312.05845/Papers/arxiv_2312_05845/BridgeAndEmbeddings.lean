module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Papers.arxiv_2312_05845.ChainToBunch
public import Papers.arxiv_2312_05845.BunchToChain

import Mathlib.Algebra.Order.Group.Defs

/-!
# Roundtrip Isomorphisms and Odd/Even Preservation (Theorem 3.1(C))

This module formalizes odd/even preservation under `FLeEmbedding`/`FLeIso` and Theorem 3.1(C)
(`BUNCH_X` item `(C)`, lines 870–890) of Sándor Jenei, *"Densification in classes of involutive
commutative residuated lattices"* (`arXiv:2312.05845`): the roundtrip isomorphisms
`bunchIsoChainToBunch` and `fleIsoChainToBunch`. (See `BunchEmbeddings` for `BunchEmbedding`
lifting, Corollary 3.2, and its counterexample.)

## Main declarations

- `isOddFLe_iff_of_fleEmbedding`, `isEvenFLe_of_fleEmbedding`, `isEvenFLe_iff_of_fleEmbedding`,
  `isEvenFLe_iff_of_fleIso`: preservation and reflection of oddness and evenness.
- `skeleton_val_eq`, `ChainCarrier.grp_one_le_iff`, `partOfSkeleton_chainCarrier`,
  `mem_layerSet_chainCarrier_iff`, `invertibleSubPred_chainCarrier_iff`,
  `mem_dotSet_chainCarrier_iff`, `layerGroupCarrier_chainCarrier_prop`: characterizations on
  `ChainCarrier ℬ`.
- `bunchIsoChainToBunch`, `fleIsoChainToBunch`: Theorem 3.1(C) roundtrip isomorphisms.

## Source correspondence

- `IULfp_SSC.tex` (Section 3, lines 870–890):
  - Theorem 3.1(C) (`bunchIsoChainToBunch`, `fleIsoChainToBunch`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

universe u v u' v'

section OddEvenPreservation

/-- An `FLeEmbedding` preserves and reflects oddness ($1' = 1$). -/
theorem isOddFLe_iff_of_fleEmbedding {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (ι : FLeEmbedding X Y) : IsOddFLe X ↔ IsOddFLe Y where
  mp h := ⟨by rw [← ι.map_one, ← ι.map_resCompl, h.resCompl_one, ι.map_one]⟩
  mpr h := ⟨ι.injective (by rw [ι.map_resCompl, ι.map_one, h.resCompl_one])⟩

/-- An `FLeEmbedding` reflects evenness ($x < 1 \iff x \le f$). -/
theorem isEvenFLe_of_fleEmbedding {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (ι : FLeEmbedding X Y) [hY : IsEvenFLe Y] : IsEvenFLe X where
  lt_one_iff_le_falsum x := by
    rw [← ι.map_lt_map_iff, ι.map_one, hY.lt_one_iff_le_falsum, ← ι.map_falsum,
      ι.map_le_map_iff]

/-- Between odd-or-even $\mathrm{FL}_e$-algebras, an `FLeEmbedding` preserves and reflects
evenness. -/
theorem isEvenFLe_iff_of_fleEmbedding {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (ι : FLeEmbedding X Y) (_hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) :
    IsEvenFLe X ↔ IsEvenFLe Y where
  mp hX := by
    rcases hoeY with hoddY | hevenY
    · have hoddX : IsOddFLe X := (isOddFLe_iff_of_fleEmbedding ι).mpr hoddY
      exact False.elim ((@falsum_lt_one X _ hX).ne (@falsum_eq_one X _ hoddX))
    · exact hevenY
  mpr hY := @isEvenFLe_of_fleEmbedding _ _ _ _ ι hY

/-- An `FLeIso` preserves and reflects evenness. -/
theorem isEvenFLe_iff_of_fleIso {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (e : FLeIso X Y) : IsEvenFLe X ↔ IsEvenFLe Y :=
  ⟨fun hX ↦ @isEvenFLe_of_fleEmbedding _ _ _ _ e.symm.toFLeEmbedding hX,
   fun hY ↦ @isEvenFLe_of_fleEmbedding _ _ _ _ e.toFLeEmbedding hY⟩

end OddEvenPreservation

section ChainCarrierHelpers

private lemma chainCarrier_lt_iff {ℬ : BunchOfLayerGroups.{u, v}}
    {x y : ChainCarrier ℬ} :
    x < y ↔
      zeta (le_max_left x.1 y.1) x.2 < zeta (le_max_right x.1 y.1) y.2 ∨
        (zeta (le_max_left x.1 y.1) x.2 = zeta (le_max_right x.1 y.1) y.2 ∧
          ((x.1 < y.1 ∧ y.2.IsGrp) ∨
           (x.1 = y.1 ∧ x.2.IsDot ∧ y.2.IsGrp) ∨
           (y.1 < x.1 ∧ x.2.IsDot))) :=
  Iff.rfl

/-- Multiplication of two elements in the same layer `w` of `ChainCarrier ℬ`. -/
theorem ChainCarrier.mk_mul_mk {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    (e₁ e₂ : LayerElem ℬ w) :
    (⟨w, e₁⟩ : ChainCarrier ℬ) * ⟨w, e₂⟩ = ⟨w, layerMul e₁ e₂⟩ := by
  rw [mul_eq_jenReprMul, jenReprMul_eq_layerMul]
  have hsub : ∀ {m : ℬ.κ} (hm : m = w) (h₁ : w ≤ m) (h₂ : w ≤ m),
      (⟨m, layerMul (rhoLayer ⟨w, e₁⟩ h₁) (rhoLayer ⟨w, e₂⟩ h₂)⟩ : ChainCarrier ℬ) =
        ⟨w, layerMul e₁ e₂⟩ := by
    intro m hm h₁ h₂; subst hm; simp only [rhoLayer_self]
  exact hsub (max_self w) (le_max_left w w) (le_max_right w w)

/-- Multiplication of `⟨u₁, e₁⟩` and `⟨u₂, e₂⟩` in `ChainCarrier ℬ` when `u₁ < u₂`. -/
theorem ChainCarrier.mk_mul_mk_of_lt {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ}
    (h : u₁ < u₂) (e₁ : LayerElem ℬ u₁) (e₂ : LayerElem ℬ u₂) :
    (⟨u₁, e₁⟩ : ChainCarrier ℬ) * ⟨u₂, e₂⟩ = ⟨u₂, layerMul (.grp (zeta h.le e₁)) e₂⟩ := by
  rw [mul_eq_jenReprMul, jenReprMul_eq_layerMul]
  have hsub : ∀ {m : ℬ.κ} (hm : m = u₂) (h₁ : u₁ ≤ m) (h₂ : u₂ ≤ m),
      (⟨m, layerMul (rhoLayer ⟨u₁, e₁⟩ h₁) (rhoLayer ⟨u₂, e₂⟩ h₂)⟩ : ChainCarrier ℬ) =
        ⟨u₂, layerMul (.grp (zeta h.le e₁)) e₂⟩ := by
    intro m hm h₁ h₂; subst hm
    rw [rhoLayer_of_lt h, rhoLayer_self]
  exact hsub (max_eq_right h.le) (le_max_left u₁ u₂) (le_max_right u₁ u₂)

end ChainCarrierHelpers

section BunchRoundtrip

variable {ℬ : BunchOfLayerGroups.{u, v}}

/-- Every layer identity `⟨w, .grp 1⟩` lies in `Skeleton (ChainCarrier ℬ)`. -/
theorem skeletonPred_grp_one (w : ℬ.κ) : skeletonPred (⟨w, .grp 1⟩ : ChainCarrier ℬ) :=
  skeletonPred_iff_exists_himp_self.mpr ⟨⟨w, .grp 1⟩, ChainCarrier.himp_self_eq _⟩

/-- Every skeleton element `v : Skeleton (ChainCarrier ℬ)` has the form `⟨v.val.1, .grp 1⟩`. -/
theorem skeleton_val_eq (v : Skeleton (ChainCarrier ℬ)) : v.val = ⟨v.val.1, .grp 1⟩ := by
  obtain ⟨x, hx⟩ := skeletonPred_iff_exists_himp_self.mp v.prop
  rw [ChainCarrier.himp_self_eq] at hx
  rw [← hx]

/-- Strict order on layer identities `⟨w₁, .grp 1⟩ < ⟨w₂, .grp 1⟩` matches `w₁ < w₂`. -/
theorem ChainCarrier.grp_one_lt_iff {w₁ w₂ : ℬ.κ} :
    (⟨w₁, .grp 1⟩ : ChainCarrier ℬ) < ⟨w₂, .grp 1⟩ ↔ w₁ < w₂ := by
  rw [chainCarrier_lt_iff]
  have hz1 : zeta (le_max_left w₁ w₂) (.grp 1 : LayerElem ℬ w₁) = 1 := by
    simp only [zeta_grp, map_one]
  have hz2 : zeta (le_max_right w₁ w₂) (.grp 1 : LayerElem ℬ w₂) = 1 := by
    simp only [zeta_grp, map_one]
  simp only [hz1, hz2, lt_self_iff_false, LayerElem.isGrp_grp, and_true,
    LayerElem.not_isDot_grp, and_false, or_false, true_and, false_or]

/-- Non-strict order on layer identities `⟨w₁, .grp 1⟩ ≤ ⟨w₂, .grp 1⟩` matches `w₁ ≤ w₂`. -/
theorem ChainCarrier.grp_one_le_iff {w₁ w₂ : ℬ.κ} :
    (⟨w₁, .grp 1⟩ : ChainCarrier ℬ) ≤ ⟨w₂, .grp 1⟩ ↔ w₁ ≤ w₂ := by
  rw [le_iff_lt_or_eq, ChainCarrier.grp_one_lt_iff, le_iff_lt_or_eq]
  exact or_congr_right ⟨fun h ↦ congrArg Sigma.fst h, fun h ↦ by subst h; rfl⟩

private lemma resCompl_skeleton_at_I {v : Skeleton (ChainCarrier ℬ)}
    (hv : ℬ.part v.val.1 = .I) :
    resCompl v.val = ⟨v.val.1, .dot hv 1⟩ := by
  have hsub : ∀ (p : ChainCarrier ℬ) (_ : p = ⟨v.val.1, .grp 1⟩),
      chainResCompl p = ⟨v.val.1, .dot hv 1⟩ := by
    rintro p rfl
    rw [chainResCompl_grp_mem_H hv (Subgroup.one_mem _)]
    congr 2; exact Subtype.ext inv_one
  rw [ChainCarrier.resCompl_eq_chainResCompl]
  exact hsub v.val (skeleton_val_eq v)

/-- The skeleton partition `partOfSkeleton v` on `ChainCarrier ℬ` recovers `ℬ.part v.val.1`. -/
theorem partOfSkeleton_chainCarrier (v : Skeleton (ChainCarrier ℬ)) :
    partOfSkeleton v = ℬ.part v.val.1 := by
  have hv_eq := skeleton_val_eq v
  have hno : ∀ hp : ℬ.part v.val.1 ≠ .o, ¬ (v.val = 1 ∧ IsOddFLe (ChainCarrier ℬ)) := by
    rintro hp ⟨hv1, hodd⟩
    exact hp (congrArg Sigma.fst hv1 ▸ isOddFLe_chainCarrier_iff.mp hodd)
  rcases hp : ℬ.part v.val.1 with _ | _ | _
  · have hbot : v.val.1 = ⊥ := ℬ.kappaO_sub_bot hp
    have hodd : IsOddFLe (ChainCarrier ℬ) := isOddFLe_chainCarrier_iff.mpr (hbot ▸ hp)
    exact partOfSkeleton_eq_o_iff.mpr ⟨by rw [hv_eq, hbot]; rfl, hodd⟩
  · refine partOfSkeleton_eq_J_iff.mpr ⟨hno (by simp [hp]), ?_⟩
    have hres : resCompl v.val = ⟨v.val.1, .grp (lowerNeighbor 1)⟩ := by
      have hsub : ∀ (p : ChainCarrier ℬ) (_ : p = ⟨v.val.1, .grp 1⟩),
          chainResCompl p = ⟨v.val.1, .grp (lowerNeighbor 1)⟩ := by
        rintro p rfl; rw [chainResCompl_grp_kappaJ hp 1, inv_one]
      rw [ChainCarrier.resCompl_eq_chainResCompl]; exact hsub v.val hv_eq
    intro heq
    rw [hres, ChainCarrier.mk_mul_mk] at heq
    have hgam := congrArg LayerElem.gamma (eq_of_heq (Sigma.mk.inj heq).2)
    simp only [gamma_layerMul, LayerElem.gamma_grp] at hgam
    exact (ℬ.discrete_of_kappaJ hp 1).1.ne
      (mul_right_cancel (b := lowerNeighbor (1 : ℬ.G v.val.1)) (hgam.trans (one_mul _).symm))
  · refine partOfSkeleton_eq_I_iff.mpr ⟨hno (by simp [hp]), ?_⟩
    rw [resCompl_skeleton_at_I hp, ChainCarrier.mk_mul_mk]
    congr 1; apply LayerElem.ext_iff.mpr
    exact ⟨by simp, by simp [isDot_layerMul_iff, hp]⟩

/-- Layer `layerSet (ChainCarrier ℬ) v` consists precisely of elements in layer `v.val.1`. -/
theorem mem_layerSet_chainCarrier_iff {v : Skeleton (ChainCarrier ℬ)}
    {x : ChainCarrier ℬ} :
    x ∈ layerSet (ChainCarrier ℬ) v ↔ x.1 = v.val.1 := by
  rw [mem_layerSet_iff, ChainCarrier.himp_self_eq, skeleton_val_eq v]
  refine ⟨congrArg Sigma.fst, fun h ↦ ?_⟩
  cases x with | mk x₁ x₂ => dsimp at h; subst h; rfl

/-- Characterization of `invertibleSubPred` on layer elements `⟨v.val.1, e⟩` when
`ℬ.part v.val.1 = .I`. -/
theorem invertibleSubPred_chainCarrier_mk_iff {v : Skeleton (ChainCarrier ℬ)}
    (hv : ℬ.part v.val.1 = .I) (e : LayerElem ℬ v.val.1) :
    invertibleSubPred (ChainCarrier ℬ) v ⟨v.val.1, e⟩ ↔
      e.IsGrp ∧ e.gamma ∈ ℬ.H v.val.1 hv := by
  rw [invertibleSubPred_iff, mem_layerSet_chainCarrier_iff]
  cases e with
  | grp g =>
    rw [resCompl_skeleton_at_I hv, ChainCarrier.mk_mul_mk, ChainCarrier.lt_same_layer_iff]
    simp [isDot_layerMul_iff, hv]
  | dot hu a =>
    rw [resCompl_skeleton_at_I hv, ChainCarrier.mk_mul_mk, ChainCarrier.lt_same_layer_iff]
    simp

/-- Characterization of `invertibleSubPred` on arbitrary elements of `ChainCarrier ℬ` when
`ℬ.part v.val.1 = .I`. -/
theorem invertibleSubPred_chainCarrier_iff {v : Skeleton (ChainCarrier ℬ)}
    (hv : ℬ.part v.val.1 = .I) {x : ChainCarrier ℬ} :
    invertibleSubPred (ChainCarrier ℬ) v x ↔
      ∃ h : x.1 = v.val.1, x.2.IsGrp ∧ zeta h.le x.2 ∈ ℬ.H v.val.1 hv := by
  cases x with | mk w e =>
  constructor
  · intro hx
    have hw : w = v.val.1 := mem_layerSet_chainCarrier_iff.mp hx.1
    subst hw
    have hm := (invertibleSubPred_chainCarrier_mk_iff hv e).mp hx
    exact ⟨rfl, hm.1, by simpa using hm.2⟩
  · rintro ⟨hw, hgrp, hmem⟩
    dsimp at hw; subst hw
    exact (invertibleSubPred_chainCarrier_mk_iff hv e).mpr ⟨hgrp, by simpa using hmem⟩

/-- Characterization of `dotSet (ChainCarrier ℬ) v` when `ℬ.part v.val.1 = .I`. -/
theorem mem_dotSet_chainCarrier_iff {v : Skeleton (ChainCarrier ℬ)}
    (hv : ℬ.part v.val.1 = .I) {z : ChainCarrier ℬ} :
    z ∈ dotSet (ChainCarrier ℬ) v ↔ z.1 = v.val.1 ∧ z.2.IsDot := by
  rw [mem_dotSet_iff]
  constructor
  · rintro ⟨⟨w, e⟩, ha, rfl⟩
    obtain ⟨hw, _, hmem⟩ := (invertibleSubPred_chainCarrier_iff hv).mp ha
    dsimp at hw; subst hw
    rw [resCompl_skeleton_at_I hv, ChainCarrier.mk_mul_mk]
    refine ⟨rfl, (isDot_layerMul_iff _ _).mpr ⟨hv, ?_, fun ⟨_, ⟨hf, _⟩⟩ ↦ hf⟩⟩
    simpa using hmem
  · rintro ⟨hw, hdot⟩
    cases z with | mk w ez =>
    dsimp at hw; subst hw
    cases ez with
    | grp _ => simp at hdot
    | dot hu b =>
      refine ⟨⟨v.val.1, .grp b.1⟩,
        (invertibleSubPred_chainCarrier_mk_iff hv (.grp b.1)).mpr ⟨trivial, b.2⟩, ?_⟩
      rw [resCompl_skeleton_at_I hv, ChainCarrier.mk_mul_mk]
      congr 1; apply LayerElem.ext_iff.mpr
      refine ⟨by simp, ?_⟩
      rw [isDot_layerMul_iff]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hv, by simp, fun ⟨_, ⟨hf, _⟩⟩ ↦ hf⟩⟩

/-- Every element of `LayerGroupCarrier (ChainCarrier ℬ) v` lives in layer `v.val.1` and is
undotted (`IsGrp`). -/
theorem layerGroupCarrier_chainCarrier_prop {v : Skeleton (ChainCarrier ℬ)}
    (y : LayerGroupCarrier (ChainCarrier ℬ) v) :
    y.val.1 = v.val.1 ∧ y.val.2.IsGrp := by
  have hy1 : y.val.1 = v.val.1 := mem_layerSet_chainCarrier_iff.mp y.mem_layerSet
  refine ⟨hy1, ?_⟩
  by_cases hv : ℬ.part v.val.1 = .I
  · have hnot := y.not_mem_dotSet ((partOfSkeleton_chainCarrier v).trans hv)
    rw [mem_dotSet_chainCarrier_iff hv, not_and] at hnot
    exact LayerElem.not_isDot_iff_isGrp.mp (hnot hy1)
  · exact LayerElem.isGrp_of_part_ne_I (hy1.symm ▸ hv)

private lemma himp_himp_gamma_at_I {v : Skeleton (ChainCarrier ℬ)}
    (hv : ℬ.part v.val.1 = .I) (e : LayerElem ℬ v.val.1) :
    ∃ (e' : LayerElem ℬ v.val.1),
      ((⟨v.val.1, e⟩ ⇨ v.val) ⇨ v.val : ChainCarrier ℬ) = ⟨v.val.1, e'⟩ ∧
      e'.gamma = e.gamma := by
  have step : ∀ (c : LayerElem ℬ v.val.1), ∃ (c' : LayerElem ℬ v.val.1),
      (⟨v.val.1, c⟩ ⇨ v.val : ChainCarrier ℬ) = ⟨v.val.1, c'⟩ ∧ c'.gamma = c.gamma⁻¹ := by
    intro c
    have hres : chainResCompl v.val = ⟨v.val.1, .dot hv 1⟩ := by
      rw [← ChainCarrier.resCompl_eq_chainResCompl]; exact resCompl_skeleton_at_I hv
    have hm_eq : (⟨v.val.1, c⟩ ⇨ v.val : ChainCarrier ℬ) =
        chainResCompl ⟨v.val.1, layerMul c (.dot hv 1)⟩ := by
      change chainResCompl (⟨v.val.1, c⟩ * chainResCompl v.val) = _
      rw [hres, ChainCarrier.mk_mul_mk]
    have hm_gamma : (layerMul c (.dot hv 1)).gamma = c.gamma := by simp
    rw [hm_eq]
    rcases hm : layerMul c (.dot hv 1) with g | ⟨hu, a⟩
    · have hg_eq : g = c.gamma := by rw [← hm_gamma, hm]; rfl
      by_cases hg : g ∈ ℬ.H v.val.1 hv
      · exact ⟨_, chainResCompl_grp_mem_H hv hg, by simp [hg_eq]⟩
      · exact ⟨_, chainResCompl_grp_not_mem_H hv hg, by simp [hg_eq]⟩
    · have ha_eq : a.1 = c.gamma := by rw [← hm_gamma, hm]; rfl
      exact ⟨_, chainResCompl_dot hu a, by simp [ha_eq]⟩
  obtain ⟨c₁, hc₁, hγ₁⟩ := step e
  obtain ⟨c₂, hc₂, hγ₂⟩ := step c₁
  exact ⟨c₂, by rw [hc₁, hc₂], by rw [hγ₂, hγ₁, inv_inv]⟩

/-- Theorem 3.1(C), first direction: for any bunch of layer groups `ℬ`, the bunch constructed from
`ChainCarrier ℬ` is isomorphic to `ℬ`. -/
noncomputable def bunchIsoChainToBunch (ℬ : BunchOfLayerGroups.{u, v}) :
    BunchIso (chainToBunch (ChainCarrier ℬ) (isOddOrEvenFLe_chainCarrier ℬ)) ℬ := by
  let hoe := isOddOrEvenFLe_chainCarrier ℬ
  let _ : Fact (IsOddOrEvenFLe (ChainCarrier ℬ)) := ⟨hoe⟩
  let sk : Skeleton (ChainCarrier ℬ) ≃o ℬ.κ := {
    toFun := fun v ↦ v.val.1
    invFun := fun w ↦ ⟨⟨w, .grp 1⟩, skeletonPred_grp_one w⟩
    left_inv := fun v ↦ Skeleton.ext (skeleton_val_eq v).symm
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {v₁ v₂} ↦ by
      change v₁.val.1 ≤ v₂.val.1 ↔ v₁ ≤ v₂
      rw [Skeleton.le_iff]
      conv_rhs => rw [skeleton_val_eq v₁, skeleton_val_eq v₂]
      exact ChainCarrier.grp_one_le_iff.symm
  }
  let lIso (v : Skeleton (ChainCarrier ℬ)) :
      LayerGroupCarrier (ChainCarrier ℬ) v ≃*o ℬ.G (sk v) := {
    toFun := fun y ↦ zeta (mem_layerSet_chainCarrier_iff.mp y.mem_layerSet).le y.val.2
    invFun := fun g ↦ ⟨⟨v.val.1, .grp g⟩,
      ⟨mem_layerSet_chainCarrier_iff.mpr rfl, fun hvI ↦ by
        rw [partOfSkeleton_chainCarrier] at hvI
        rw [mem_dotSet_chainCarrier_iff hvI]
        rintro ⟨_, hd⟩; exact hd⟩⟩
    left_inv := fun y ↦ by
      apply LayerGroupCarrier.ext
      rcases y with ⟨⟨w, e⟩, hyprop⟩
      rcases layerGroupCarrier_chainCarrier_prop ⟨⟨w, e⟩, hyprop⟩ with ⟨rfl, he⟩
      cases e with | grp _ => simp | dot _ _ => exact False.elim he
    right_inv := fun _ ↦ by simp
    map_mul' := fun x y ↦ by
      rcases x with ⟨⟨wx, ex⟩, hxprop⟩; rcases y with ⟨⟨wy, ey⟩, hyprop⟩
      rcases layerGroupCarrier_chainCarrier_prop ⟨⟨wx, ex⟩, hxprop⟩ with ⟨rfl, _⟩
      rcases layerGroupCarrier_chainCarrier_prop ⟨⟨wy, ey⟩, hyprop⟩ with ⟨rfl, _⟩
      change zeta _ (LayerGroupCarrier.mulCarrier hoe v _ _).val.2 =
        zeta _ ex * zeta _ ey
      by_cases hvI : partOfSkeleton v = .I
      · have hvI' : ℬ.part v.val.1 = .I := (partOfSkeleton_chainCarrier v).symm.trans hvI
        have hmv : (LayerGroupCarrier.mulCarrier hoe v ⟨⟨v.val.1, ex⟩, hxprop⟩
            ⟨⟨v.val.1, ey⟩, hyprop⟩).val =
            ((⟨v.val.1, ex⟩ * ⟨v.val.1, ey⟩) ⇨ v.val) ⇨ v.val :=
          LayerGroupCarrier.mulCarrier_val_of_I hoe hvI _ _
        rw [ChainCarrier.mk_mul_mk] at hmv
        obtain ⟨e', he', hγ'⟩ := himp_himp_gamma_at_I hvI' (layerMul ex ey)
        have hsub : ∀ {p : ChainCarrier ℬ} (_ : p = ⟨v.val.1, e'⟩) (hle : p.1 ≤ v.val.1),
            zeta hle p.2 = e'.gamma := by rintro p rfl _; exact zeta_self e'
        rw [hsub (hmv.trans he') _, hγ', gamma_layerMul, zeta_self, zeta_self]
      · have hmv : (LayerGroupCarrier.mulCarrier hoe v ⟨⟨v.val.1, ex⟩, hxprop⟩
            ⟨⟨v.val.1, ey⟩, hyprop⟩).val = ⟨v.val.1, layerMul ex ey⟩ := by
          rw [LayerGroupCarrier.mulCarrier_val_of_not_I hoe hvI, ChainCarrier.mk_mul_mk]
        have hsub : ∀ {p : ChainCarrier ℬ} (_ : p = ⟨v.val.1, layerMul ex ey⟩)
            (hle : p.1 ≤ v.val.1), zeta hle p.2 = (layerMul ex ey).gamma := by
          rintro p rfl _; exact zeta_self _
        rw [hsub hmv _, gamma_layerMul, zeta_self, zeta_self]
    map_le_map_iff' := fun {x y} ↦ by
      rcases x with ⟨⟨wx, ex⟩, hxprop⟩; rcases y with ⟨⟨wy, ey⟩, hyprop⟩
      rcases layerGroupCarrier_chainCarrier_prop ⟨⟨wx, ex⟩, hxprop⟩ with ⟨rfl, hex⟩
      rcases layerGroupCarrier_chainCarrier_prop ⟨⟨wy, ey⟩, hyprop⟩ with ⟨rfl, hey⟩
      change zeta _ ex ≤ zeta _ ey ↔ (⟨v.val.1, ex⟩ : ChainCarrier ℬ) ≤ ⟨v.val.1, ey⟩
      rw [zeta_self, zeta_self, ChainCarrier.le_same_layer_iff]
      simp only [LayerElem.not_isDot_iff_isGrp.mpr hex, hey, or_true, and_true]
      exact le_iff_lt_or_eq
  }
  exact {
    skIso := sk
    map_part := fun (v : Skeleton (ChainCarrier ℬ)) ↦ (partOfSkeleton_chainCarrier v).symm
    layerIso := lIso
    comm := fun {v₁ v₂ : Skeleton (ChainCarrier ℬ)} hv₁₂
        (x : LayerGroupCarrier (ChainCarrier ℬ) v₁) ↦ by
      have hκ : v₁.val.1 ≤ v₂.val.1 := sk.monotone hv₁₂
      have hmax : max v₂.val.1 x.val.1 ≤ v₂.val.1 :=
        max_le (le_refl v₂.val.1) ((mem_layerSet_chainCarrier_iff.mp x.mem_layerSet).le.trans hκ)
      have h1 : zeta ((le_max_left v₂.val.1 x.val.1).trans hmax) v₂.val.2 = 1 := by
        have hsub : ∀ {p : ChainCarrier ℬ} (_ : p = ⟨v₂.val.1, .grp 1⟩)
            (hle : p.1 ≤ v₂.val.1), zeta hle p.2 = 1 := by
          rintro p rfl _; simp [zeta_self]
        exact hsub (skeleton_val_eq v₂) _
      change zeta ((ChainCarrier.mul_fst v₂.val x.val).le.trans hmax) (v₂.val * x.val).2 =
        ℬ.tr hκ (zeta (mem_layerSet_chainCarrier_iff.mp x.mem_layerSet).le x.val.2)
      rw [ChainCarrier.zeta_mul v₂.val x.val hmax, h1, one_mul,
        tr_zeta (mem_layerSet_chainCarrier_iff.mp x.mem_layerSet).le hκ x.val.2]
    mem_H_iff := fun {v : Skeleton (ChainCarrier ℬ)} hv
        (x : LayerGroupCarrier (ChainCarrier ℬ) v) ↦ by
      have hvI : ℬ.part v.val.1 = .I := (partOfSkeleton_chainCarrier v).symm.trans hv
      have hx := layerGroupCarrier_chainCarrier_prop x
      change _ ↔ invertibleSubPred (ChainCarrier ℬ) v x.val
      rw [invertibleSubPred_chainCarrier_iff hvI]
      exact ⟨fun hmem ↦ ⟨hx.1, hx.2, hmem⟩, fun ⟨_, _, hmem⟩ ↦ hmem⟩
  }

end BunchRoundtrip

section FLeRoundtrip

section FLeRoundtripHelpers

variable {X : Type u} [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]

/-- Every dotted element $a \cdot u'$ ($u \in \kappa_I$, $a \in H_u$) lies in the layer $L_u$. -/
theorem dotSet_subset_layerSet (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (_hu : partOfSkeleton u = .I) {z : X} (hz : z ∈ dotSet X u) : z ∈ layerSet X u := by
  obtain ⟨a, ha, rfl⟩ := hz
  rw [mem_layerSet_iff]
  apply resCompl_injective
  have hres : resCompl (a * resCompl u.val) = a ⇨ u.val := by
    rw [himp_eq_resCompl_mul_resCompl]
  rw [resCompl_himp_self, hres, mul_right_comm,
    mul_himp_eq_self hoe ha.1 (Or.inl ha.2), mul_resCompl_self_of_skeletonPred u.prop]

/-- For $u \in \kappa_I$ and $z \in \accentset{\bullet}H_u$, $((z \to u) \to u) \in H_u$ and
$((z \to u) \to u) \cdot u' = z$. -/
theorem himp_himp_mem_invertible_of_dotSet (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (hu : partOfSkeleton u = .I) {z : X} (hz : z ∈ dotSet X u) :
    invertibleSubPred X u ((z ⇨ u.val) ⇨ u.val) ∧ ((z ⇨ u.val) ⇨ u.val) * resCompl u.val = z := by
  obtain ⟨a, ha, rfl⟩ := hz
  have hz_himp : (a * resCompl u.val) ⇨ u.val = a ⇨ u.val := by
    rw [himp_eq_resCompl_mul_resCompl, himp_eq_resCompl_mul_resCompl, mul_assoc,
      resCompl_mul_resCompl_of_part_eq_I hu]
  rw [hz_himp, himp_himp_eq_of_invertible hoe hu ha]
  exact ⟨ha, rfl⟩

/-- In layer $L_u$ ($u \in \kappa_I$), any undotted $z \in L_u \setminus \accentset{\bullet}H_u$
with $z < a \in H_u$ satisfies $z < a \cdot u'$. -/
theorem lt_mul_resCompl_of_lt (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (hu : partOfSkeleton u = .I) {a z : X} (ha : invertibleSubPred X u a)
    (hzL : z ∈ layerSet X u) (hz : z ∉ dotSet X u) (hza : z < a) :
    z < a * resCompl u.val := by
  apply linearFLe_lt_of_not_ge
  intro hle
  have h1 : a * resCompl u.val ≤ z * resCompl u.val := by
    calc a * resCompl u.val = a * (resCompl u.val * resCompl u.val) := by
          rw [resCompl_mul_resCompl_of_part_eq_I hu]
      _ = (a * resCompl u.val) * resCompl u.val := (mul_assoc _ _ _).symm
      _ ≤ z * resCompl u.val := ResiduatedLattice.mul_mono hle le_rfl
  have heq : z * resCompl u.val = a * resCompl u.val :=
    le_antisymm (ResiduatedLattice.mul_mono hza.le le_rfl) h1
  have hz_eq : z = a := by
    rw [← (not_mem_dotSet_iff_himp_himp_eq hoe hu hzL).mp hz,
      ← himp_himp_eq_of_invertible hoe hu ha, himp_eq_resCompl_mul_resCompl z u.val,
      himp_eq_resCompl_mul_resCompl a u.val, heq]
  exact hza.ne hz_eq

/-- For $u \in \kappa_I$ and $a, b \in H_u$, $a < b \implies a \cdot u' < b \cdot u'$. -/
theorem mul_resCompl_lt_mul_resCompl_of_lt (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (hu : partOfSkeleton u = .I) {a b : X} (ha : invertibleSubPred X u a)
    (hb : invertibleSubPred X u b) (hab : a < b) :
    a * resCompl u.val < b * resCompl u.val := by
  apply lt_of_le_of_ne (ResiduatedLattice.mul_mono hab.le le_rfl)
  intro heq
  have h1 : a = b := by
    rw [← himp_himp_eq_of_invertible hoe hu ha, ← himp_himp_eq_of_invertible hoe hu hb,
      himp_eq_resCompl_mul_resCompl a u.val, himp_eq_resCompl_mul_resCompl b u.val, heq]
  exact hab.ne h1

/-- If $u < v$ in `Skeleton X` and $x \in L_u$, then $x < v \cdot x$. -/
theorem lt_mul_of_skeleton_lt (hoe : IsOddOrEvenFLe X) {u v : Skeleton X}
    (huv : u < v) {x : X} (hx : x ∈ layerSet X u) : x < v.val * x := by
  have hle : x ≤ v.val * x := by
    simpa only [one_mul] using ResiduatedLattice.mul_mono v.one_le (le_refl x)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hvx : v.val * x ∈ layerSet X v := mul_mem_layerSet_of_le hoe huv.le hx
  have huv_eq : u.val = v.val := calc
    u.val = x ⇨ x := (mem_layerSet_iff.mp hx).symm
    _ = (v.val * x) ⇨ (v.val * x) := congrArg (fun t ↦ t ⇨ t) heq
    _ = v.val := mem_layerSet_iff.mp hvx
  exact huv.ne (Skeleton.ext huv_eq)

/-- Forward map of the equivalence `ChainCarrier (chainToBunch X hoe) ≃ X`. -/
noncomputable def chainEquivToFun (hoe : IsOddOrEvenFLe X) :
    ChainCarrier (chainToBunch X hoe) → X
  | ⟨_, .grp g⟩ => g.val
  | ⟨u, .dot _ a⟩ => a.1.val * resCompl u.val

/-- Inverse map of the equivalence `ChainCarrier (chainToBunch X hoe) ≃ X`. -/
noncomputable def chainEquivInvFun (hoe : IsOddOrEvenFLe X) (x : X) :
    ChainCarrier (chainToBunch X hoe) := by
  classical
  let u : Skeleton X := ⟨x ⇨ x, skeletonPred_himp_self x⟩
  exact if h : ∃ hu : partOfSkeleton u = .I, x ∈ dotSet X u then
    let w := (x ⇨ u.val) ⇨ u.val
    have hw := himp_himp_mem_invertible_of_dotSet hoe h.choose h.choose_spec
    ⟨u, .dot h.choose ⟨⟨w, hw.1.1, fun _ ↦ not_mem_dotSet_of_invertible h.choose hw.1⟩, hw.1⟩⟩
  else
    ⟨u, .grp ⟨x, rfl, fun hu hdot ↦ h ⟨hu, hdot⟩⟩⟩

private lemma chainEquiv_inv_of_grp (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (g : LayerGroupCarrier X u) :
    chainEquivInvFun hoe g.val = ⟨u, .grp g⟩ := by
  classical
  have hu : (⟨g.val ⇨ g.val, skeletonPred_himp_self g.val⟩ : Skeleton X) = u :=
    Skeleton.ext g.mem_layerSet
  dsimp only [chainEquivInvFun]
  split_ifs with h
  · obtain ⟨huI, hdot⟩ := h
    rw [hu] at huI hdot
    exact False.elim (g.not_mem_dotSet huI hdot)
  · have hmk : ∀ (u' : Skeleton X) (_ : u' = u)
        (hg' : g.val ∈ layerSet X u' ∧ (partOfSkeleton u' = .I → g.val ∉ dotSet X u')),
        (⟨u', .grp ⟨g.val, hg'⟩⟩ : ChainCarrier (chainToBunch X hoe)) = ⟨u, .grp g⟩ := by
      rintro u' rfl _; rfl
    exact hmk _ hu _

private lemma chainEquiv_inv_of_dot (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (huI : partOfSkeleton u = .I) (a : (chainToBunch X hoe).H u huI) :
    chainEquivInvFun hoe (a.1.val * resCompl u.val) = ⟨u, .dot huI a⟩ := by
  classical
  set x := a.1.val * resCompl u.val
  have hxL : x ∈ layerSet X u := dotSet_subset_layerSet hoe huI ⟨a.1.val, a.2, rfl⟩
  have hu : (⟨x ⇨ x, skeletonPred_himp_self x⟩ : Skeleton X) = u := Skeleton.ext hxL
  have hx_dot : x ∈ dotSet X ⟨x ⇨ x, skeletonPred_himp_self x⟩ := by
    rw [hu]; exact ⟨a.1.val, a.2, rfl⟩
  dsimp only [chainEquivInvFun]
  split_ifs with h
  · have hmk : ∀ (u' : Skeleton X) (_ : u' = u) (huI' : partOfSkeleton u' = .I)
        (w' : (chainToBunch X hoe).H u' huI') (_ : w'.1.val = a.1.val),
        (⟨u', .dot huI' w'⟩ : ChainCarrier (chainToBunch X hoe)) = ⟨u, .dot huI a⟩ := by
      rintro u' rfl _ w' hw'
      exact congrArg (Sigma.mk u')
        (LayerElem.eq_of_gamma_eq_of_isDot (LayerGroupCarrier.ext hw') trivial trivial)
    refine hmk _ hu h.choose _ ?_
    have hu_val : (⟨x ⇨ x, skeletonPred_himp_self x⟩ : Skeleton X).val = u.val :=
      congrArg Skeleton.val hu
    change (x ⇨ (⟨x ⇨ x, skeletonPred_himp_self x⟩ : Skeleton X).val) ⇨
        (⟨x ⇨ x, skeletonPred_himp_self x⟩ : Skeleton X).val = a.1.val
    rw [hu_val]
    have hx_himp : x ⇨ u.val = a.1.val ⇨ u.val := by
      rw [himp_eq_resCompl_mul_resCompl, himp_eq_resCompl_mul_resCompl,
        show x = a.1.val * resCompl u.val from rfl, mul_assoc,
        resCompl_mul_resCompl_of_part_eq_I huI]
    rw [hx_himp, himp_himp_eq_of_invertible hoe huI a.2]
  · exact False.elim (h ⟨hu.symm ▸ huI, hx_dot⟩)

end FLeRoundtripHelpers

/-- Explicit bijection `ChainCarrier (chainToBunch X hoe) ≃ X`. -/
noncomputable def chainEquiv (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) : ChainCarrier (chainToBunch X hoe) ≃ X where
  toFun := chainEquivToFun hoe
  invFun := chainEquivInvFun hoe
  left_inv z := by
    cases z with | mk u e => cases e with
    | grp g => exact chainEquiv_inv_of_grp hoe g
    | dot hu a => exact chainEquiv_inv_of_dot hoe hu a
  right_inv x := by
    classical
    dsimp only [chainEquivToFun, chainEquivInvFun]
    split_ifs with h
    · exact (himp_himp_mem_invertible_of_dotSet hoe h.choose h.choose_spec).2
    · rfl

section FLeRoundtripOps

variable {X : Type u} [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]

private lemma chainEquivToFun_mem_layerSet (hoe : IsOddOrEvenFLe X)
    (z : ChainCarrier (chainToBunch X hoe)) :
    chainEquivToFun hoe z ∈ layerSet X z.1 := by
  cases z with | mk u e => cases e with
  | grp g => exact g.mem_layerSet
  | dot hu a => exact dotSet_subset_layerSet hoe hu ⟨a.1.val, a.2, rfl⟩

private lemma chainEquivToFun_lt_zeta (hoe : IsOddOrEvenFLe X) {u v : (chainToBunch X hoe).κ}
    (huv : u < v) (ex : LayerElem (chainToBunch X hoe) u) :
    chainEquivToFun hoe ⟨u, ex⟩ < (zeta huv.le ex : LayerGroupCarrier X v).val := by
  let u' : Skeleton X := u; let v' : Skeleton X := v
  have hlt : u' < v' := huv
  have hmul : v'.val * chainEquivToFun hoe ⟨u, ex⟩ =
      (zeta huv.le ex : LayerGroupCarrier X v').val := by
    cases ex with
    | grp g => rfl
    | dot hu a =>
      change v'.val * (a.1.val * resCompl u'.val) = v'.val * a.1.val
      rw [mul_left_comm, mul_resCompl_eq_left_of_lt hoe u'.prop v'.prop hlt, mul_comm]
  rw [← hmul]
  exact lt_mul_of_skeleton_lt hoe hlt (chainEquivToFun_mem_layerSet hoe ⟨u, ex⟩)

private lemma zeta_le_chainEquivToFun_of_le (hoe : IsOddOrEvenFLe X)
    {u v : (chainToBunch X hoe).κ} (hvu : v < u)
    (ex : LayerElem (chainToBunch X hoe) u) (ey : LayerElem (chainToBunch X hoe) v)
    (hle : chainEquivToFun hoe ⟨v, ey⟩ ≤ chainEquivToFun hoe ⟨u, ex⟩) :
    (zeta hvu.le ey : LayerGroupCarrier X u).val ≤ chainEquivToFun hoe ⟨u, ex⟩ := by
  let u' : Skeleton X := u; let v' : Skeleton X := v
  have hlt : v' < u' := hvu
  have hmul : u'.val * chainEquivToFun hoe ⟨v, ey⟩ =
      (zeta hvu.le ey : LayerGroupCarrier X u').val := by
    cases ey with
    | grp g => rfl
    | dot hv a =>
      change u'.val * (a.1.val * resCompl v'.val) = u'.val * a.1.val
      rw [mul_left_comm, mul_resCompl_eq_left_of_lt hoe v'.prop u'.prop hlt, mul_comm]
  rw [← hmul]
  calc u'.val * chainEquivToFun hoe ⟨v, ey⟩
      ≤ u'.val * chainEquivToFun hoe ⟨u, ex⟩ := ResiduatedLattice.mul_mono le_rfl hle
    _ = chainEquivToFun hoe ⟨u, ex⟩ :=
      mul_val_eq_of_mem_layerSet (chainEquivToFun_mem_layerSet hoe ⟨u, ex⟩)

private lemma chainEquivToFun_le_gamma (hoe : IsOddOrEvenFLe X) {u : (chainToBunch X hoe).κ}
    (e : LayerElem (chainToBunch X hoe) u) :
    chainEquivToFun hoe ⟨u, e⟩ ≤ (e.gamma : LayerGroupCarrier X u).val := by
  cases e with
  | grp g => exact le_rfl
  | dot _ a => exact (a.2.2).le

private lemma chainEquivToFun_lt_gamma_of_isDot (hoe : IsOddOrEvenFLe X)
    {u : (chainToBunch X hoe).κ} {e : LayerElem (chainToBunch X hoe) u} (he : e.IsDot) :
    chainEquivToFun hoe ⟨u, e⟩ < (e.gamma : LayerGroupCarrier X u).val := by
  cases e with
  | grp _ => exact False.elim he
  | dot _ a => exact a.2.2

omit [IsInvolutiveFLe X] in
private lemma layerG_lt_val {v : Skeleton X}
    {a b : LayerGroupCarrier X v} (h : a < b) : a.val < b.val := h

omit [IsLinearFLe X] [IsInvolutiveFLe X] in
private lemma layerG_val_eq {v : Skeleton X}
    {a b : LayerGroupCarrier X v} (h : a = b) : a.val = b.val :=
  congrArg LayerGroupCarrier.val h

/-- Strict monotonicity of `chainEquivToFun`. -/
theorem chainEquiv_strictMono (hoe : IsOddOrEvenFLe X) :
    StrictMono (chainEquivToFun hoe) := by
  intro x y hxy
  cases x with | mk u ex => cases y with | mk v ey =>
  let u' : Skeleton X := u; let v' : Skeleton X := v
  rw [chainCarrier_lt_iff] at hxy
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hmax : max u v = v := max_eq_right huv.le
    rw [zeta_lt_iff_of_max_eq hmax huv.le (le_refl v),
      zeta_eq_iff_of_max_eq hmax huv.le (le_refl v)] at hxy
    dsimp only at hxy
    rw [zeta_self] at hxy
    have hlt_x := chainEquivToFun_lt_zeta hoe huv ex
    have hζ_le : (zeta huv.le ex : LayerGroupCarrier X v').val ≤
        (ey.gamma : LayerGroupCarrier X v').val := by
      rcases hxy with hlt | ⟨heq, _⟩
      · exact (layerG_lt_val hlt).le
      · exact (layerG_val_eq heq).le
    cases ey with
    | grp gy => exact hlt_x.trans_le hζ_le
    | dot hv ay =>
      have hζ_lt : (zeta huv.le ex : LayerGroupCarrier X v').val <
          (ay.1 : LayerGroupCarrier X v').val := by
        rcases hxy with hlt | ⟨_, ⟨_, hg⟩ | ⟨heq, _, hg⟩ | ⟨hvu', _⟩⟩
        · exact layerG_lt_val hlt
        · exact False.elim hg
        · exact False.elim (huv.ne heq)
        · exact False.elim (lt_asymm huv hvu')
      have hv_ne_o : partOfSkeleton v' ≠ .o := fun ho ↦
        not_lt_of_ge ((Skeleton.ext ((partOfSkeleton_eq_o_iff.mp ho).1.trans
          Skeleton.bot_val.symm)) ▸ bot_le : v' ≤ u') huv
      have hζ_inv : invertibleSubPred X v' (zeta huv.le ex : LayerGroupCarrier X v').val := by
        change invertibleSubPred X v' (v'.val * (ex.gamma : LayerGroupCarrier X u').val)
        exact tr_invertible_of_lt hoe (a := u') (b := v') huv hv_ne_o
          (ex.gamma : LayerGroupCarrier X u').mem_layerSet
      exact hlt_x.trans (lt_mul_resCompl_of_lt hoe (hv : partOfSkeleton v' = .I) ay.2 hζ_inv.1
        (not_mem_dotSet_of_invertible hv hζ_inv) hζ_lt)
  · rw [zeta_lt_iff_of_max_eq (max_self u) (le_refl u) (le_refl u),
      zeta_eq_iff_of_max_eq (max_self u) (le_refl u) (le_refl u)] at hxy
    dsimp only at hxy
    simp only [zeta_self, lt_irrefl, false_and, true_and, false_or, or_false] at hxy
    cases ex with
    | grp gx => cases ey with
      | grp gy =>
        rcases hxy with hlt | ⟨_, hdot, _⟩
        · exact layerG_lt_val hlt
        · exact False.elim hdot
      | dot hv ay =>
        rcases hxy with hlt | ⟨_, hdot, _⟩
        · let gx' : LayerGroupCarrier X u' := gx
          exact lt_mul_resCompl_of_lt hoe (hv : partOfSkeleton u' = .I) ay.2
            gx'.mem_layerSet (gx'.not_mem_dotSet hv) (layerG_lt_val hlt)
        · exact False.elim hdot
    | dot hu ax => cases ey with
      | grp gy =>
        rcases hxy with hlt | ⟨heq, _⟩
        · exact (chainEquivToFun_lt_gamma_of_isDot hoe (LayerElem.isDot_dot hu ax)).trans
            (layerG_lt_val hlt)
        · have heq' : (ax.1 : LayerGroupCarrier X u').val =
              (gy : LayerGroupCarrier X u').val := layerG_val_eq heq
          change (ax.1 : LayerGroupCarrier X u').val * resCompl u'.val <
            (gy : LayerGroupCarrier X u').val
          rw [← heq']; exact ax.2.2
      | dot hv ay =>
        rcases hxy with hlt | ⟨_, _, hgrp⟩
        · exact mul_resCompl_lt_mul_resCompl_of_lt hoe (hu : partOfSkeleton u' = .I)
            ax.2 ay.2 (layerG_lt_val hlt)
        · exact False.elim hgrp
  · have hmax : max u v = u := max_eq_left hvu.le
    rw [zeta_lt_iff_of_max_eq hmax (le_refl u) hvu.le,
      zeta_eq_iff_of_max_eq hmax (le_refl u) hvu.le] at hxy
    dsimp only at hxy
    rw [zeta_self] at hxy
    simp only [lt_asymm hvu, false_and, hvu.ne', true_and, hvu, false_or] at hxy
    apply linearFLe_lt_of_not_ge
    intro hle
    have hmul := zeta_le_chainEquivToFun_of_le hoe hvu ex ey hle
    rcases hxy with hlt | ⟨heq, hdot⟩
    · exact not_lt_of_ge (hmul.trans (chainEquivToFun_le_gamma hoe ex)) (layerG_lt_val hlt)
    · exact not_lt_of_ge hmul
        ((chainEquivToFun_lt_gamma_of_isDot hoe hdot).trans_eq (layerG_val_eq heq))

omit [IsLinearFLe X] [IsInvolutiveFLe X] in
private lemma mul_resCompl_eq_self_of_not_mem_H (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    {g : LayerGroupCarrier X u} (hg : ¬ invertibleSubPred X u g.val) :
    g.val * resCompl u.val = g.val := by
  apply le_antisymm (mul_resCompl_le_self hoe g.val)
  rcases eq_or_lt_of_le (mul_resCompl_le_self hoe g.val) with heq | hlt
  · exact heq.ge
  · exact False.elim (hg ⟨g.mem_layerSet, hlt⟩)

private lemma chainEquiv_resCompl (hoe : IsOddOrEvenFLe X)
    (z : ChainCarrier (chainToBunch X hoe)) :
    chainEquivToFun hoe (chainResCompl z) = resCompl (chainEquivToFun hoe z) := by
  cases z with | mk u e =>
  let u' : Skeleton X := u
  let _ := LayerGroupCarrier.commGroup hoe u'
  let _ := LayerGroupCarrier.isOrderedMonoid hoe u'
  cases e with
  | grp g =>
    let g' : LayerGroupCarrier X u' := g
    rcases hp : partOfSkeleton u' with _ | _ | _
    · rw [chainResCompl_grp_kappaO hp g]
      change g'.val ⇨ u'.val = resCompl g'.val
      obtain ⟨hu1, _⟩ := partOfSkeleton_eq_o_iff.mp hp
      rw [hu1, ← falsum_eq_one, resCompl_def]
    · rw [chainResCompl_grp_kappaJ hp g]
      change (lowerNeighbor (g'⁻¹)).val = resCompl g'.val
      rw [lowerNeighbor_eq_mul_lowerNeighbor_one (g'⁻¹)]
      change (LayerGroupCarrier.mulCarrier hoe u' _ _).val = resCompl g'.val
      rw [LayerGroupCarrier.mulCarrier_val_of_not_I hoe (by simp [hp])]
      change g'⁻¹.val * (@lowerNeighbor (LayerGroupCarrier X u')
          (LayerGroupCarrier.instLinearOrder u').toPartialOrder
          (LayerGroupCarrier.oneCarrier hoe u')).val = resCompl g'.val
      rw [lowerNeighbor_one_of_kappaJ hoe hp]
      change (g'.val ⇨ u'.val) * resCompl u'.val = resCompl g'.val
      apply resCompl_injective
      rw [resCompl_resCompl, ← himp_eq_resCompl_mul_resCompl]
      exact congrArg LayerGroupCarrier.val (inv_inv g')
    · by_cases hg : g ∈ (chainToBunch X hoe).H u hp
      · rw [chainResCompl_grp_mem_H hp hg]
        change (g'.val ⇨ u'.val) * resCompl u'.val = resCompl g'.val
        apply resCompl_injective
        rw [resCompl_resCompl, ← himp_eq_resCompl_mul_resCompl]
        exact congrArg LayerGroupCarrier.val (inv_inv g')
      · rw [chainResCompl_grp_not_mem_H hp hg]
        change (g'.val ⇨ u'.val) = resCompl g'.val
        rw [himp_eq_resCompl_mul_resCompl, mul_resCompl_eq_self_of_not_mem_H hoe hg]
  | dot hu a =>
    rw [chainResCompl_dot hu a]
    exact himp_eq_resCompl_mul_resCompl (a.1 : LayerGroupCarrier X u').val u'.val

private lemma invertibleSubPred_mul (hoe : IsOddOrEvenFLe X) {v : Skeleton X}
    (hv : partOfSkeleton v ≠ .o) {a b : X}
    (ha : invertibleSubPred X v a) (hb : invertibleSubPred X v b) :
    invertibleSubPred X v (a * b) := by
  obtain ⟨haL, a', ha'L, haa'⟩ := (invertibleSubPred_iff_exists_mul_eq hoe hv).mp ha
  obtain ⟨hbL, b', hb'L, hbb'⟩ := (invertibleSubPred_iff_exists_mul_eq hoe hv).mp hb
  exact (invertibleSubPred_iff_exists_mul_eq hoe hv).mpr
    ⟨mul_mem_layerSet hoe haL hbL, a' * b', mul_mem_layerSet hoe ha'L hb'L,
      by rw [mul_mul_mul_comm, haa', hbb', v.mul_self]⟩

private lemma layerMul_eq_dot_of {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    {ex ey : LayerElem ℬ w} (hw : ℬ.part w = .I) {p : ℬ.G w} (hp : p = ex.gamma * ey.gamma)
    (hpH : p ∈ ℬ.H w hw) (hdot : (layerMul ex ey).IsDot) :
    layerMul ex ey = .dot hw ⟨p, hpH⟩ :=
  LayerElem.ext_iff.mpr ⟨by simp [hp], ⟨fun _ ↦ trivial, fun _ ↦ hdot⟩⟩

private lemma layerMul_eq_grp_of {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    {ex ey : LayerElem ℬ w} {p : ℬ.G w} (hp : p = ex.gamma * ey.gamma)
    (hnot : ¬ (layerMul ex ey).IsDot) :
    layerMul ex ey = .grp p :=
  LayerElem.ext_iff.mpr ⟨by simp [hp],
    ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (LayerElem.not_isDot_grp _ h)⟩⟩

private lemma chainEquiv_mul_of_le (hoe : IsOddOrEvenFLe X) {u v : Skeleton X} (huv : u ≤ v)
    (ex : LayerElem (chainToBunch X hoe) u) (ey : LayerElem (chainToBunch X hoe) v) :
    chainEquivToFun hoe ((⟨u, ex⟩ : ChainCarrier (chainToBunch X hoe)) * ⟨v, ey⟩) =
      chainEquivToFun hoe ⟨u, ex⟩ * chainEquivToFun hoe ⟨v, ey⟩ := by
  let _ := LayerGroupCarrier.commGroup hoe u
  let _ := LayerGroupCarrier.commGroup hoe v
  rcases eq_or_lt_of_le huv with rfl | hlt
  · refine (congrArg (chainEquivToFun hoe)
      (ChainCarrier.mk_mul_mk (ℬ := chainToBunch X hoe) ex ey)).trans ?_
    let gx' : LayerGroupCarrier X u := ex.gamma
    let gy' : LayerGroupCarrier X u := ey.gamma
    by_cases huI : partOfSkeleton u = .I
    · let p : LayerGroupCarrier X u := gx' * gy'
      have hp_val : p.val = ((gx'.val * gy'.val) ⇨ u.val) ⇨ u.val :=
        LayerGroupCarrier.mulCarrier_val_of_I hoe huI gx' gy'
      by_cases hdot : (layerMul ex ey).IsDot
      · obtain ⟨huI', hpH, hnot_both⟩ := (isDot_layerMul_iff ex ey).mp hdot
        have hlm := layerMul_eq_dot_of (ℬ := chainToBunch X hoe) huI' rfl hpH hdot
        refine (congrArg (fun t ↦ chainEquivToFun hoe ⟨u, t⟩) hlm).trans ?_
        change p.val * resCompl u.val = _
        rw [hp_val, himp_himp_mul_resCompl]
        cases ex with
        | dot hux ax => cases ey with
          | dot huy ay =>
            change _ = (ax.1.val * resCompl u.val) * (ay.1.val * resCompl u.val)
            rw [mul_mul_mul_comm, resCompl_mul_resCompl_of_part_eq_I huI]; rfl
          | grp gy =>
            change _ = (ax.1.val * resCompl u.val) * gy.val; rw [mul_right_comm]; rfl
        | grp gx => cases ey with
          | dot huy ay =>
            change _ = gx.val * (ay.1.val * resCompl u.val); rw [← mul_assoc]; rfl
          | grp gy =>
            let gx0 : LayerGroupCarrier X u := gx; let gy0 : LayerGroupCarrier X u := gy
            change (gx0.val * gy0.val) * resCompl u.val = gx0.val * gy0.val
            by_cases hgx : invertibleSubPred X u gx0.val
            · have hgy : ¬ invertibleSubPred X u gy0.val :=
                fun hgy ↦ hnot_both ⟨⟨trivial, hgx⟩, ⟨trivial, hgy⟩⟩
              rw [mul_assoc, mul_resCompl_eq_self_of_not_mem_H hoe hgy]
            · rw [mul_right_comm, mul_resCompl_eq_self_of_not_mem_H hoe hgx]
      · have hlm := layerMul_eq_grp_of (ℬ := chainToBunch X hoe) (p := p) rfl hdot
        refine (congrArg (fun t ↦ chainEquivToFun hoe ⟨u, t⟩) hlm).trans ?_
        change p.val = chainEquivToFun hoe ⟨u, ex⟩ * chainEquivToFun hoe ⟨u, ey⟩
        rw [hp_val]
        by_cases hpH : invertibleSubPred X u p.val
        · have hboth : (ex.IsGrp ∧ ex.gamma ∈ (chainToBunch X hoe).H u huI) ∧
              (ey.IsGrp ∧ ey.gamma ∈ (chainToBunch X hoe).H u huI) := by
            by_contra hnot; exact hdot ((isDot_layerMul_iff ex ey).mpr ⟨huI, hpH, hnot⟩)
          cases ex with
          | dot _ _ => exact False.elim hboth.1.1
          | grp gx => cases ey with
            | dot _ _ => exact False.elim hboth.2.1
            | grp gy =>
              have hprod := invertibleSubPred_mul hoe (by simp [huI]) hboth.1.2 hboth.2.2
              exact (not_mem_dotSet_iff_himp_himp_eq hoe huI hprod.1).mp
                (not_mem_dotSet_of_invertible huI hprod)
        · have hndot : gx'.val * gy'.val ∉ dotSet X u := by
            rintro ⟨c, hc, hcz⟩
            have hp_eq : p.val = c := by
              rw [hp_val, ← hcz, himp_eq_resCompl_mul_resCompl (c * resCompl u.val) u.val,
                mul_assoc, resCompl_mul_resCompl_of_part_eq_I huI,
                ← himp_eq_resCompl_mul_resCompl c u.val,
                himp_himp_eq_of_invertible hoe huI hc]
            exact hpH (hp_eq ▸ hc)
          have hxyL := mul_mem_layerSet hoe gx'.mem_layerSet gy'.mem_layerSet
          rw [(not_mem_dotSet_iff_himp_himp_eq hoe huI hxyL).mp hndot]
          cases ex with
          | grp gx => cases ey with
            | grp gy => rfl
            | dot huy ay =>
              let gx0 : LayerGroupCarrier X u := gx; let ay0 : LayerGroupCarrier X u := ay.1
              have hay0 : ay0 ∈ LayerGroupCarrier.invertibleSubgroup hoe u huI := ay.2
              have hgx : ¬ invertibleSubPred X u gx0.val := fun hgx ↦
                hpH (Subgroup.mul_mem (LayerGroupCarrier.invertibleSubgroup hoe u huI) hgx hay0)
              change gx0.val * ay0.val = gx0.val * (ay0.val * resCompl u.val)
              conv_lhs => rw [← mul_resCompl_eq_self_of_not_mem_H hoe hgx]
              ac_rfl
          | dot hux ax => cases ey with
            | grp gy =>
              let gy0 : LayerGroupCarrier X u := gy; let ax0 : LayerGroupCarrier X u := ax.1
              have hax0 : ax0 ∈ LayerGroupCarrier.invertibleSubgroup hoe u huI := ax.2
              have hgy : ¬ invertibleSubPred X u gy0.val := fun hgy ↦
                hpH (Subgroup.mul_mem (LayerGroupCarrier.invertibleSubgroup hoe u huI) hax0 hgy)
              change ax0.val * gy0.val = (ax0.val * resCompl u.val) * gy0.val
              conv_lhs => rw [← mul_resCompl_eq_self_of_not_mem_H hoe hgy]
              ac_rfl
            | dot huy ay =>
              let ax0 : LayerGroupCarrier X u := ax.1; let ay0 : LayerGroupCarrier X u := ay.1
              have hax0 : ax0 ∈ LayerGroupCarrier.invertibleSubgroup hoe u huI := ax.2
              have hay0 : ay0 ∈ LayerGroupCarrier.invertibleSubgroup hoe u huI := ay.2
              exact False.elim (hpH (Subgroup.mul_mem
                (LayerGroupCarrier.invertibleSubgroup hoe u huI) hax0 hay0))
    · cases ex with
      | dot hux _ => exact False.elim (huI hux)
      | grp gx => cases ey with
        | dot huy _ => exact False.elim (huI huy)
        | grp gy =>
          let gx0 : LayerGroupCarrier X u := gx; let gy0 : LayerGroupCarrier X u := gy
          have hlm := layerMul_eq_grp_of (ℬ := chainToBunch X hoe)
            (ex := .grp gx) (ey := .grp gy)
            (p := LayerGroupCarrier.mulCarrier hoe u gx0 gy0) rfl
            (fun hd ↦ huI ((isDot_layerMul_iff _ _).mp hd).1)
          refine (congrArg (fun t ↦ chainEquivToFun hoe ⟨u, t⟩) hlm).trans ?_
          exact LayerGroupCarrier.mulCarrier_val_of_not_I hoe huI gx0 gy0
  · refine (congrArg (chainEquivToFun hoe)
      (ChainCarrier.mk_mul_mk_of_lt (ℬ := chainToBunch X hoe) hlt ex ey)).trans ?_
    let bx : LayerGroupCarrier X v := zeta (show (u : (chainToBunch X hoe).κ) ≤ v from hlt.le) ex
    have hbx_eq : v.val * chainEquivToFun hoe ⟨u, ex⟩ = bx.val := by
      cases ex with
      | grp g => rfl
      | dot hu a =>
        change v.val * (a.1.val * resCompl u.val) = v.val * a.1.val
        rw [mul_left_comm, mul_resCompl_eq_left_of_lt hoe u.prop v.prop hlt, mul_comm]
    have hy_eq : v.val * chainEquivToFun hoe ⟨v, ey⟩ = chainEquivToFun hoe ⟨v, ey⟩ :=
      mul_val_eq_of_mem_layerSet (chainEquivToFun_mem_layerSet hoe ⟨v, ey⟩)
    have hprod_eq : chainEquivToFun hoe ⟨u, ex⟩ * chainEquivToFun hoe ⟨v, ey⟩ =
        bx.val * chainEquivToFun hoe ⟨v, ey⟩ := calc
      chainEquivToFun hoe ⟨u, ex⟩ * chainEquivToFun hoe ⟨v, ey⟩
          = chainEquivToFun hoe ⟨u, ex⟩ * (v.val * chainEquivToFun hoe ⟨v, ey⟩) :=
        congrArg (chainEquivToFun hoe ⟨u, ex⟩ * ·) hy_eq.symm
      _ = v.val * (chainEquivToFun hoe ⟨u, ex⟩ * chainEquivToFun hoe ⟨v, ey⟩) :=
        mul_left_comm (chainEquivToFun hoe ⟨u, ex⟩) v.val (chainEquivToFun hoe ⟨v, ey⟩)
      _ = (v.val * chainEquivToFun hoe ⟨u, ex⟩) * chainEquivToFun hoe ⟨v, ey⟩ :=
        (mul_assoc v.val (chainEquivToFun hoe ⟨u, ex⟩) (chainEquivToFun hoe ⟨v, ey⟩)).symm
      _ = bx.val * chainEquivToFun hoe ⟨v, ey⟩ :=
        congrArg (· * chainEquivToFun hoe ⟨v, ey⟩) hbx_eq
    refine Eq.trans ?_ hprod_eq.symm
    have hv_ne_o : partOfSkeleton v ≠ .o := fun ho ↦
      not_lt_of_ge ((Skeleton.ext ((partOfSkeleton_eq_o_iff.mp ho).1.trans
        Skeleton.bot_val.symm)) ▸ bot_le : v ≤ u) hlt
    by_cases hvI : partOfSkeleton v = .I
    · have hbxH : invertibleSubPred X v bx.val :=
        tr_invertible_of_lt hoe hlt hv_ne_o (ex.gamma : LayerGroupCarrier X u).mem_layerSet
      cases ey with
      | dot hv ay =>
        let bx' : (chainToBunch X hoe).G v := bx
        let ay0 : LayerGroupCarrier X v := ay.1
        have hbxH0 : bx ∈ LayerGroupCarrier.invertibleSubgroup hoe v hvI := hbxH
        have hay0 : ay0 ∈ LayerGroupCarrier.invertibleSubgroup hoe v hvI := ay.2
        have hprod_mem : bx * ay0 ∈ LayerGroupCarrier.invertibleSubgroup hoe v hvI :=
          Subgroup.mul_mem (LayerGroupCarrier.invertibleSubgroup hoe v hvI) hbxH0 hay0
        have hlm := layerMul_eq_dot_of (ℬ := chainToBunch X hoe)
          (ex := .grp bx') (ey := .dot hv ay) hv (p := bx * ay0) rfl hprod_mem
          ((isDot_layerMul_iff _ _).mpr ⟨hv, hprod_mem, fun ⟨_, ⟨hf, _⟩⟩ ↦ hf⟩)
        refine (congrArg (fun t ↦ chainEquivToFun hoe ⟨v, t⟩) hlm).trans ?_
        change (LayerGroupCarrier.mulCarrier hoe v bx ay0).val * resCompl v.val =
          bx.val * (ay0.val * resCompl v.val)
        rw [LayerGroupCarrier.mulCarrier_val_of_I hoe hvI, himp_himp_mul_resCompl, mul_assoc]
      | grp gy =>
        let bx' : (chainToBunch X hoe).G v := bx
        let gy0 : LayerGroupCarrier X v := gy
        have hbxH0 : bx ∈ LayerGroupCarrier.invertibleSubgroup hoe v hvI := hbxH
        have hndot_lm :
            ¬ (layerMul (.grp bx' : LayerElem (chainToBunch X hoe) v) (.grp gy)).IsDot := by
          intro hd
          obtain ⟨hv', hmul, hnot⟩ := (isDot_layerMul_iff _ _).mp hd
          have hmul0 : bx * gy0 ∈ LayerGroupCarrier.invertibleSubgroup hoe v hvI := hmul
          by_cases hgy : invertibleSubPred X v gy0.val
          · exact hnot ⟨⟨trivial, hbxH⟩, ⟨trivial, hgy⟩⟩
          · exact hgy ((Subgroup.mul_mem_cancel_left
              (LayerGroupCarrier.invertibleSubgroup hoe v hvI) hbxH0).mp hmul0)
        have hlm := layerMul_eq_grp_of (ℬ := chainToBunch X hoe)
          (ex := .grp bx') (ey := .grp gy) (p := bx * gy0) rfl hndot_lm
        refine (congrArg (fun t ↦ chainEquivToFun hoe ⟨v, t⟩) hlm).trans ?_
        change (LayerGroupCarrier.mulCarrier hoe v bx gy0).val = bx.val * gy0.val
        rw [LayerGroupCarrier.mulCarrier_val_of_I hoe hvI]
        have hndot : bx.val * gy0.val ∉ dotSet X v := by
          rintro ⟨c, hc, hcz⟩
          obtain ⟨_, bx'', hbx'L, hbb'⟩ :=
            (invertibleSubPred_iff_exists_mul_eq hoe hv_ne_o).mp hbxH
          have hbx'H : invertibleSubPred X v bx'' :=
            (invertibleSubPred_iff_exists_mul_eq hoe hv_ne_o).mpr
              ⟨hbx'L, bx.val, bx.mem_layerSet, mul_comm bx'' bx.val ▸ hbb'⟩
          have hbc := invertibleSubPred_mul hoe hv_ne_o hbx'H hc
          have h1 : bx'' * (bx.val * gy0.val) = gy0.val := by
            rw [← mul_assoc, mul_comm bx'' bx.val, hbb',
              mul_val_eq_of_mem_layerSet gy0.mem_layerSet]
          exact gy0.not_mem_dotSet hvI ⟨bx'' * c, hbc, by rw [mul_assoc, hcz, h1]⟩
        exact (not_mem_dotSet_iff_himp_himp_eq hoe hvI
          (mul_mem_layerSet hoe bx.mem_layerSet gy0.mem_layerSet)).mp hndot
    · cases ey with
      | dot hv _ => exact False.elim (hvI hv)
      | grp gy =>
        let bx' : (chainToBunch X hoe).G v := bx
        let gy0 : LayerGroupCarrier X v := gy
        have hlm := layerMul_eq_grp_of (ℬ := chainToBunch X hoe)
          (ex := .grp bx') (ey := .grp gy)
          (p := LayerGroupCarrier.mulCarrier hoe v bx gy0) rfl
          (fun hd ↦ hvI ((isDot_layerMul_iff _ _).mp hd).1)
        refine (congrArg (fun t ↦ chainEquivToFun hoe ⟨v, t⟩) hlm).trans ?_
        exact LayerGroupCarrier.mulCarrier_val_of_not_I hoe hvI bx gy0

private lemma chainEquiv_mul (hoe : IsOddOrEvenFLe X)
    (x y : ChainCarrier (chainToBunch X hoe)) :
    chainEquivToFun hoe (x * y) = chainEquivToFun hoe x * chainEquivToFun hoe y := by
  cases x with | mk u ex => cases y with | mk v ey =>
  rcases le_total u v with huv | hvu
  · exact chainEquiv_mul_of_le hoe huv ex ey
  · rw [mul_comm, mul_comm (chainEquivToFun hoe ⟨u, ex⟩)]
    exact chainEquiv_mul_of_le hoe hvu ey ex

end FLeRoundtripOps

/-- Theorem 3.1(C), second direction: for any odd or even involutive $\mathrm{FL}_e$-chain $X$,
`ChainCarrier (chainToBunch X hoe)` is isomorphic to `X` as an $\mathrm{FL}_e$-algebra. -/
noncomputable def fleIsoChainToBunch (X : Type u) [FLeAlgebra X] [IsLinearFLe X]
    [IsInvolutiveFLe X] (hoe : IsOddOrEvenFLe X) :
    FLeIso (ChainCarrier (chainToBunch X hoe)) X where
  toEquiv := chainEquiv X hoe
  map_sup' x y := by
    have hmono : Monotone (chainEquivToFun hoe) := (chainEquiv_strictMono hoe).monotone
    change chainEquivToFun hoe (x ⊔ y) = chainEquivToFun hoe x ⊔ chainEquivToFun hoe y
    rcases le_total x y with hxy | hyx
    · rw [sup_eq_right.mpr hxy, sup_eq_right.mpr (hmono hxy)]
    · rw [sup_eq_left.mpr hyx, sup_eq_left.mpr (hmono hyx)]
  map_inf' x y := by
    have hmono : Monotone (chainEquivToFun hoe) := (chainEquiv_strictMono hoe).monotone
    change chainEquivToFun hoe (x ⊓ y) = chainEquivToFun hoe x ⊓ chainEquivToFun hoe y
    rcases le_total x y with hxy | hyx
    · rw [inf_eq_left.mpr hxy, inf_eq_left.mpr (hmono hxy)]
    · rw [inf_eq_right.mpr hyx, inf_eq_right.mpr (hmono hyx)]
  map_mul' x y := by exact chainEquiv_mul hoe x y
  map_himp' x y := by
    change chainEquivToFun hoe (chainResCompl (x * chainResCompl y)) =
      chainEquivToFun hoe x ⇨ chainEquivToFun hoe y
    rw [chainEquiv_resCompl, chainEquiv_mul, chainEquiv_resCompl,
      ← himp_eq_resCompl_mul_resCompl]
  map_one' := rfl
  map_falsum' := by
    change chainEquivToFun hoe (chainResCompl 1) = FLeAlgebra.falsum
    rw [chainEquiv_resCompl]
    change resCompl (1 : X) = FLeAlgebra.falsum
    exact resCompl_one_eq_falsum

@[simp] theorem fleIsoChainToBunch_apply_grp {X : Type u} [FLeAlgebra X] [IsLinearFLe X]
    [IsInvolutiveFLe X] (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (g : LayerGroupCarrier X u) :
    fleIsoChainToBunch X hoe ⟨u, .grp g⟩ = g.val := rfl

@[simp] theorem fleIsoChainToBunch_apply_dot {X : Type u} [FLeAlgebra X] [IsLinearFLe X]
    [IsInvolutiveFLe X] (hoe : IsOddOrEvenFLe X) {u : Skeleton X}
    (hu : partOfSkeleton u = .I) (a : (chainToBunch X hoe).H u hu) :
    fleIsoChainToBunch X hoe ⟨u, .dot hu a⟩ = a.1.val * resCompl u.val := rfl

end FLeRoundtrip

end Papers.arxiv_2312_05845
